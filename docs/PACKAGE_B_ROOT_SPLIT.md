# Package B：按根分支独立求解的验收与配对计时

本文先保留 `06754cc` 的无计时验收记录，末节补充同机三入口、两实例、五轮配对计时。历史验收数字不替代末节注明的本轮实际检查。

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

上述初轮达到“零次／一次局部 MILP、实际 8 个变量、原始证书通过 A”的完成条件。当时尚未测量端到端收益和局部 plain／ordered 差异；以下为后续实际计时。

## 三入口配对计时（2026-12-05）

从 PR #27 的 `06754ccf8ea8bcf90f76ee938464cd876e4b4c71` 开始，单代理完成本节。**30 次正式查询全部成功，路径和实际后端规模符合预期，成功证书全部通过原生 A，相关 97 项测试通过。** 不以加速为验收前提；分组完备性证明和 ε×m 图不属于本轮。

### 入口与计时边界

此处 A/B/C 是三个求解入口的标签；“原生 A”专指独立的 Package A `bWireVerify`，入口 C 不是 Package C。

| 标签 | 公共 CLI 参数 | 最终回退 |
|---|---|---|
| A | `--method hybrid-fill-auto` | 整树 ordered |
| B | `--method hybrid-root` | 局部 ordered，保持默认 |
| C | `--method hybrid-root --root-fallback plain` | 同一局部模型的 plain |

新增的 `root_fallback` 只在根拆解的最终局部回退中改变实际 `solve_milp` 的 `ordered` 参数。B/C 的紧凑编号、根孩子顺序、分组、重试、首选补叶、共享预算、证书提升与原始实例导出完全共用。CLI 的 `--method plain` 仍为整树 MILP，不用于本轮 C。

复用 `two_branch_control()` 和 `shortfall_control()`，每例三个入口各五轮；轮次与实例序号均从零开始，入口顺序为 `MODES[(rep + case_index + j) % 3]`。每次目标查询使用新进程；先向同一进程发送共同热身实例（shortfall 的费用及预算都乘 2），但通过**该进程自己的 A/B/C 入口**求解。A 热身实际走整树 ordered，B/C 热身分别走一次局部 ordered/plain 后补另一分支。热身上限 60 秒、MILP 5 秒，不计入目标计时。

正式查询沿用 `bench_package_b_native.trial`：父进程发送原实例位串前开始计时，收到完整结果行时停止，每查询墙钟上限 **4 秒**，MILP 参数 **2 秒**，`max-vars=200000`。A 只调用一次后端；B/C 沿用累计 2 秒共享 MILP 额度，扣除各局部建模、后端求解和精确结果检查，后端只得到余量。计时覆盖实例解析、根拆解（如有）、求解、局部证书提升、原始 `(x,y)` 导出、`export()` 内部的 Python 精确回读和进程管道往返。

进程启动／导入、一次热身、回复后的详细 JSON 写盘、父进程再次精确回读，以及原生 A 验收均在计时之外。实际建模函数与 SciPy 包装追踪只用于无计时路径核对；正式计时不使用这些包装。保留每次查询状态、轮次、入口顺序、原始 `(x,y)`、路径、模型记录、热身结果及墙钟值；超时、限额、错误沿用各自状态，不丢弃失败查询或给未完成配对计算中位数。

正式记录之前发现并修正一次预热协议问题：最初所有入口都用整树 auto 热身，导致根模块首次导入留在 B/C 的目标窗口。该组 30 条完整记录保留在 `verification/runs/package-b-root-timing/run-1cn541vz/`，标为协议诊断，**不纳入以下正式表格**。修正为各自入口预热后，仅执行下述一组五轮；没有按速度筛选轮次，shortfall 第 1 轮的较大波动也保留。

### 机器与输入

Windows 11 `10.0.26300`，Intel Core i7-14650HX（16 核／24 逻辑处理器），64 位 Python 3.13.4，NumPy 2.2.6，SciPy 1.16.3，Lean 4.30.0-rc2。子进程统一设置 `OMP_NUM_THREADS=OPENBLAS_NUM_THREADS=MKL_NUM_THREADS=1`，与此前同机协议一致；未另行改变 HiGHS 配置或 CPU 亲和性。

原生验证器复用本机既有构建，SHA-256 为 `dcadbd6c04cb99058acc82984ace5e6dfcc9352f617f28e1a280373b12f00752`。本轮未修改或重编译 Lean 定理。两输入位串表 SHA-256 为 `712d2cf90b2ec58f5817597d6b6332121be9c4d82b5f4c352833f466d31ef0ee`，热身实例 SHA-256 为 `f3992b7f3b62dc71dbe0c8fa293c04a48f85f65c644e3f7bd4ace6cfebb727c6`。

### 不计时路径与实际模型核对

| 输入 | 入口 | 实际路径 | MILP 调用／查询 | 后端实际列数 | 约束行数 | 全局模式 |
|---|---|---|---:|---:|---:|---:|
| two_branch_control | A | 整树 ordered | 1 | 24 | 32 | 4 |
| two_branch_control | B | leaf_fill + leaf_fill | 0 | 无模型 | 无模型 | 4 |
| two_branch_control | C | leaf_fill + leaf_fill | 0 | 无模型 | 无模型 | 4 |
| shortfall_control | A | 整树 ordered | 1 | **28（实测）** | 37 | 4 |
| shortfall_control | B | 局部 ordered + leaf_fill | 1 | **8** | 15 | 4 |
| shortfall_control | C | 局部 plain + leaf_fill | 1 | **8** | 14 | 4 |

实际列数同时核对 SciPy 收到的目标向量长度、稀疏约束矩阵列数及变量边界长度。B/C 的局部建模函数实际收到 `ordered=True/False`，并非仅凭路径字符串推断。shortfall 的困难分支仍为原根孩子 1：原叶 4 容量 5 < 需求 6，才回退；原根孩子 5 直接补原叶 6。two_branch 两分支分别补原叶 3、5。API 及公共 CLI 六种组合均通过无计时验收。

正式目标阶段 A 总计 10 次后端调用，B/C 各 5 次，总计 20 次；此数字不含热身和路径核对。所有 B/C 目标记录仍满足表中路径与模型规模。

### 正式结果与五轮同轮差值

单位均为 **ms**。B−A 衡量根拆解效果；C−B 衡量局部 plain 相对 ordered 的端到端效果。负值表示前述新入口更快。差值中位数由五个同轮差值计算，不能用两列中位数直接相减。

| 输入 | A 中位数 | B 中位数 | C 中位数 | B−A 同轮中位数 | C−B 同轮中位数 |
|---|---:|---:|---:|---:|---:|
| two_branch_control | 2.1273 | 1.4129 | 1.4012 | **−0.7238** | −0.0229 |
| shortfall_control | 2.3011 | 3.0908 | 2.9270 | **+0.9297** | **−0.1594** |

| 输入 | 轮次 | A | B | C | B−A | C−B |
|---|---:|---:|---:|---:|---:|---:|
| two_branch_control | 1 | 2.0947 | 1.3709 | 1.4070 | −0.7238 | +0.0361 |
| two_branch_control | 2 | 2.1273 | 1.4129 | 1.3772 | −0.7144 | −0.0357 |
| two_branch_control | 3 | 2.2093 | 1.4241 | 1.4012 | −0.7852 | −0.0229 |
| two_branch_control | 4 | 2.4536 | 1.3319 | 1.3382 | −1.1217 | +0.0063 |
| two_branch_control | 5 | 2.1065 | 2.2457 | 1.4271 | +0.1392 | −0.8186 |
| shortfall_control | 1 | 3.8780 | 7.7200 | 2.9270 | +3.8420 | −4.7930 |
| shortfall_control | 2 | 2.2334 | 2.7991 | 2.8866 | +0.5657 | +0.0875 |
| shortfall_control | 3 | 3.1359 | 2.8094 | 2.9526 | −0.3265 | +0.1432 |
| shortfall_control | 4 | 2.3011 | 3.2308 | 2.9202 | +0.9297 | −0.3106 |
| shortfall_control | 5 | 2.1215 | 3.0908 | 2.9314 | +0.9693 | −0.1594 |

每个实例／入口均为 5/5 feasible。全体 **30 feasible，0 wall_limit，0 solver_limit，0 size_limit，0 numeric_limit，0 错误**。

two_branch 的根拆解在四轮更快，但 B/C 均未运行 MILP，它们的差异仅作为运行波动对照。shortfall 的根拆解在四轮更慢，尽管模型由 28 列缩到 8 列，局部调用、回读和拼接开销在这个小实例上没有得到净收益。局部 plain 在三轮更快、两轮更慢，中位差 −0.1594 ms；差值范围跨零且第 1 轮存在明显波动。五轮数据不足以支持一般性的 plain 优势或改变默认策略，**默认仍为局部 ordered**。本节比较的是端到端时间，不把差值冒充纯后端求解耗时。

### 原生 A 回执、回归与复现

不同入口允许输出不同合法证书，按完整原始 `(x,y)` 位串对去重，不要求证书相同。

| 语料 | 去重位串对 | 原生 A 接受 | 拒绝 |
|---|---:|---:|---:|
| API／CLI 无计时核对 | 5 | 5 | 0 |
| 30 次正式目标输出 | 5 | 5 | 0 |
| 30 次热身输出 | 3 | 3 | 0 |
| 上述三类并集 | **8** | **8** | **0** |

目标语料 SHA-256 为 `25c2301f39308e0a05f73d2537955fcba7b66add1d72f257413e33fae35351eb`，三类并集为 `c76f41b3dba2d6849d77c2b31f50991b20a6ff43f463a5ec472262ef2fdf035b`。另逐条核对正式记录的 30 个唯一查询、轮换顺序、同轮差值符号、原始位串的 A 覆盖及计时源文件摘要未变。

本轮**实际重新执行** `check_package_b_root.py` 的默认 B 验收：2,473 项与独立有标签穷举一致（961 feasible、1,510 infeasible_exact、2 solver_infeasible），960 对不同原始实例／证书由原生 A 接受，0 拒绝。该复验独立于上面的 8 对计时语料，不相加宣称新的去重总数。原始记录在 `verification/runs/package-b-root/accept-_c0o8r7u/`。

本轮实际通过 **97 项单元／回归测试**：`test_package_b*.py` 85 项（含根分支 11 项）、`test_bench_package_b*.py` 8 项、`test_tree_budget_fast.py` 4 项。新增覆盖 B/C 实际建模参数与相同分支映射、plain 共享预算与规模限制、无效入口参数，以及计时配对方向、轮次对齐、缺失／重复记录、超时／限额／错误及热身路径门槛。既有根分支、补叶、容量复用、计时协议回归均通过。

在仓库根目录复现：

```powershell
$env:OMP_NUM_THREADS='1'
$env:OPENBLAS_NUM_THREADS='1'
$env:MKL_NUM_THREADS='1'
lake env python tools/bench_package_b_root.py
python -m unittest discover -s tools -p 'test_package_b*.py'
python -m unittest discover -s tools -p 'test_bench_package_b*.py'
python tools/test_tree_budget_fast.py
lake env python tools/check_package_b_root.py
```

三个单次 CLI 入口均可追加 `--seconds 2 --max-vars 200000`；4 秒墙钟上限由计时父进程实施。正式本机记录目录为 `verification/runs/package-b-root-timing/run-_932eo13/`，含全部 `trials.jsonl`、逐查询详细结果、源文件摘要、环境、原始位串验收语料、A 回执和测试日志。正式 `trials.jsonl` SHA-256 为 `121566148c3bcf4175f0af254a309f46d117faa9e182612cc3aff18475ffaefc`。原始日志和生成 JSON 仅保留本地；本次提交限于源码、测试及本报告。
