# Package B：按根分支独立求解的无计时验收

2026-12-05，从 `c3511be363ee0bb7b6064af24cc8dc48568c3658` 开始。状态 **complete**：两个既有输入实际出现零次／一次局部 MILP；后者在 SciPy 后端入口核对为 **8 个变量**，对应整树模型为 28 个。拼回原始编号的证书经原生 A 接受。本轮只验正确性、路径与实际建模规模，没有端到端计时或加速结论。

## 显式入口和局部建模

```powershell
python tools/tree_budget_fast.py instance.json --method hybrid-root --seconds 2 --max-vars 200000
```

`hybrid-root` 先核对根孩子需求之和等于 m，再逐个根孩子处理。根分支 u 的局部实例保留原根和 u 的完整子树，路线数取 H[u]，预算 T 不变。顶点按原编号升序紧凑重编号，保存双向映射；局部根不必是 0。保留原服务费用 s 和父子关系，并逐顶点精确核对 `linear_weight`，因此不会把服务费用误当成有效费用。升序映射也保留同需求、同费用候选的原编号先后关系。

每个局部实例直接复用 `hybrid-fill-auto`：原预检 → 分组 → 叶序重试 → 自动首选一片叶 → ordered MILP。只尝试一个候选，不启用第二候选或双叶规则。仅快速路径失败的分支建立 MILP；局部变量数为 H[u]·n_u，其中 n_u 不含保留的原根。`max-vars` 分别约束实际局部模型。

每个分支记录原根孩子编号、双向顶点映射、局部路线数、路径、候选原叶编号和预计变量数。`milp_models` 另在实际建成稀疏约束矩阵处记录列数、约束数和后端额度；它不是仅从实例公式计算的估计。验收脚本独立包装 SciPy `milp`，核对收到的目标向量长度、约束矩阵列数和变量边界长度。

## 与已有 Lean 定理的关系

已有 [TreeBudgetRootFactorization](../LeanCompletion/UAV/TreeBudgetRootFactorization.lean) 的 `matrix_iff_branch_matrices` 给出全树与根分支的可行性等价；[TreeBudgetBranchCertificate](../LeanCompletion/UAV/TreeBudgetBranchCertificate.lean) 的 `mergeBranches_checked` 给出证书拼接；[TreeBudgetBranchSearch](../LeanCompletion/UAV/TreeBudgetBranchSearch.lean) 的 `searchByRoot_correct` 已证明按根搜索的正确性。这些是已有成果，本轮未改动或重新编译它们。

Python 的紧凑重编号并非上述 Lean 搜索器的提取代码，因此另做独立验收。其对应构造如下：

1. 全局合法路线只进入一个根分支。选出进入 u 的行并限制到该子树及原根，行数按重数合计为 H[u]，全部父节点仍在局部实例中，逐行有效费用和预算保持。
2. 反向把每个局部模式恢复到原编号，在其他分支坐标补零，保留重数，按根孩子顺序直接拼接。不同分支的非根顶点集合互不相交，因此原始列和分别由各局部证书满足；总重数为各 H[u] 之和，即 m。根坐标仍为零，根分支选择、父节点支持和逐行费用都保持。
3. 还原先精确检查局部证书，再检查提升前后每行费用相等。全部分支成功才调用 `export(original, patterns, 'root_split')`，精确回读完整原始证书。模式按重数拼接，不展开路线，也不做分支间笛卡尔积；最终模式数为各局部模式数之和。

H[u]=0 的局部实例只有在所有非根需求均为零时才输出空证书；有正需求后代则返回 `infeasible_exact / empty_fleet`。负预算不直接视为不可行：负费用路线可能满足它，零路线也不需要满足任何单行预算。原根的需求和服务费用沿用原模型语义。

## 同一次查询的 MILP 预算

`--seconds` 为各分支共享的累计 MILP 额度。一次局部 MILP 的建模、后端求解和结果精确检查均扣除额度；后端收到的是扣掉此前调用和本次建模后的剩余额度。快速分组、局部编号和拼接不消耗这项 MILP 额度，因此它不是整个查询的墙钟上限。

下一次回退开始时，或建模后额度耗尽时，不再启动后端，返回 `solver_limit`。`size_limit`、`numeric_limit`、`solver_limit` 以及求解错误均原样向上传播为未决状态；不改写为不可行，也不导出先前已完成分支的部分全局证书。已有后端返回 `solver_infeasible` 时保持这一状态，不将其写成 Lean 无解证明。

共享预算测试使用可控时钟：两次实际 SciPy 调用的额度依次为 2 秒和 1.25 秒；若首调用已耗尽额度，第二分支不得启动后端。另覆盖建模期间耗尽、局部规模限制、数值限制和后端超时。测试时钟用于验证额度传递，不作为性能测量。

## 两个既有输入的实际结果

| 输入 | 原根分支及实际路径 | 实际 MILP 调用 | 实际建模变量 | 全局模式 |
|---|---|---:|---:|---:|
| `two_branch_control()` | 1：补原叶 3；2：补原叶 5，均 `leaf_fill` | **0** | 无模型 | **4** |
| `shortfall_control()` | 1：原叶 4 容量 5 < 需求 6，走 `ordered`；5：补原叶 6，走 `leaf_fill` | **1** | **8** | **4** |

第二例局部模型为 2 条路线 × 4 个非根顶点；SciPy 实际目标向量、约束矩阵和边界均为 8 列，约束数为 15。整树公式为 4×7=28 个变量；本轮没有为取得这个比较值额外建立整树模型。另确认 `max-vars=7` 时局部模型受限且不调用后端，`max-vars=8` 时成功。

两个输入同时经过 Python 调用和公共 CLI 验收，另反转顶点编号验证非零根。增加一个由两个既有困难分支组成的小型预算共享回归，实际调用两次局部 ordered。该回归只检查共享机制，不作为新增性能基准。

## 小实例穷举、A 回执和测试

固定五种 1–4 顶点形状，包括单根、链、根分叉及带后代的多根分支。枚举非根需求 {0,1,2}，路线数为根孩子需求之和且不超过 3；使用原编号及反序编号、三组零／正／正负有理费用、六个预算 −3、−1/2、0、1/2、2、5。原根需求取 2^70，以核对其不进入非根列和约束。共 **2,466** 项网格查询，加 **7** 项零路线、非法正需求后代、负预算和根总量不符边界，共 **2,473** 项，逐项与独立的有标签矩阵穷举 `oracle_region` 一致。

| 小实例状态 | 次数 |
|---|---:|
| feasible | 961 |
| infeasible_exact | 1,510 |
| solver_infeasible | 2 |
| 未决／异常 | 0 |

计入目标、CLI、非零根和两次局部 MILP 回归，全部成功输出去重为 **960 个不同原始输入上的 960 对实例／证书位串**。实际原生 `bWireVerify` 回执为 **960 accepted, 0 rejected**。A 检查的是原始实例，绝非局部实例代替原始实例。所有不成功输出的状态检查由独立穷举或限额测试负责，A 回执不宣称验证了无解。

**59 项单元／回归测试实际通过**：新增根分支 8 项，容量复用 7 项、预检 7 项、双叶补齐 8 项、第二候选 9 项、自动补叶 8 项、单叶补齐 8 项、原快速求解器 4 项。既有入口继续通过回归。默认入口不变，根分支搜索为显式选项。

本机复用 Lean 4.30.0-rc2 的原生验证器，SHA-256 为 `dcadbd6c04cb99058acc82984ace5e6dfcc9352f617f28e1a280373b12f00752`。证书语料 SHA-256 为 `afe8001b4f517392ef393b057e9e9be523a15a2178bca209f33a3e3aa5159bec`。源码摘要、实际建模记录、穷举状态和 A 对全部原始位串的覆盖另经独立复核。

复现入口：

```powershell
python tools/test_package_b_root.py
lake env python tools/check_package_b_root.py
```

其余回归入口为 `tools/test_package_b_{branch_reuse,branch_precheck,branch_fill,fill_two,fill_auto,leaf_fill}.py` 和 `tools/test_tree_budget_fast.py`，逐一运行即可。原始记录位于本机忽略目录 `verification/runs/package-b-root/accept-lwl02v0n/`；源码、测试、验收脚本和本文进入研究分支。

本轮达到“零次／一次局部 MILP、实际 8 个变量、原始证书通过 A”的完成条件。分解的端到端收益，以及局部 plain 与 ordered 的比较仍待分别实测。
