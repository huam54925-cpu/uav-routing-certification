# Package B：五顶点、固定路线标签的指定补全

本轮仅实现 #25 的 **B0 带标签观察契约与 B2 五顶点构造和分离**。
基线是 main 的 `bfa38dde30a8870e99968dc274ad14b8a74178f9`，本地分支为
`codex/package-b-five-vertex-glue`。保留已有源、冻结输入、工具链和依赖钉选。
本轮不证明通用键充分性、代表数下界或允许路线置换的分类，#25 保持开放。

## 对象与观察契约

新增模块为 `LeanCompletion/UAV/TreeBudgetFiveVertexGlue.lean`，命名空间
`UAVProof.TreeBudgetFiveVertexGlue`。顶点依次为 `(o,h,v,x,y)=(0,1,2,3,4)`，
父表 `[0,0,1,2,1]` 经已有 `ParentArray.validateB` 内核验证后，通过
`toRootedTree` 得到仓库的 `RootedTree (Fin 5)`。

参数为自然数 m、K。`PositiveComposition K c` 表示函数 `c : Fin m → ℕ`
逐项为正且总和为 K。主定理要求 `2 ≤ m` 及两个正组合；由
`composition_length_le` 自动得到 `m ≤ K`。m=0、1 在主定理参数域外。
`no_composition_of_lt` 对所有 m 证明 K<m 时不存在这样的正组合。

在 h-v 边切开，内部负责 `(v,x)`，外部负责 `(o,h,y)`。
内部行是 `(0,0,1,c′ᵢ,0)`，指定外部行是 `(0,1,0,0,K-cᵢ)`；
`glueRow` 从同一个标签 i 的两边取坐标，得到
`(0,1,1,c′ᵢ,K-cᵢ)`。`inside_recovered` 和 `outside_recovered`
分别读回两侧输入；后者使用 cᵢ≤K 保证能从 y 坐标恢复 cᵢ。

需求为 `(0,m,m,K,(m-1)K)`，服务费用为 `(0,0,0,1,1)`，预算为 `(K : ℚ)`。
`gluedCert K c′ c` 的 `size=m`、每行重数均为 1，保留输入行和路线标签。
`GlueFeasible K c′ c` 定义为已有 `TreeBudgetCertificate.Valid` 对这份固定证书成立。
它不重新存在量化另一份矩阵，不调用可重新求解的 `MatrixFeasible` 来表达错配拒绝。

## 一般证明的依赖链

1. 正性、总和 K 与 m≥2 给出每项 cᵢ<K，故 K-cᵢ>0。
   对 `(K-cᵢ)+cᵢ=K` 求和并消去 K，得到补列和 `(m-1)K`。
2. 对任意内部、外部正组合，所有行都满足零根坐标、坐标需求上界、
   `rootCount=1` 与 `AncestorClosed`；总重数为 m，所有列和正确。
   `gluedCert_structure` 不假设两组合相等，也不假设预算检查通过。
3. 从现有 `TreeBudgetPatterns.cost` 推出真实费用为
   `(c′ᵢ : ℚ) + ((K-cᵢ : ℕ) : ℚ)`。显式用 cᵢ≤K 将自然数减法转成有理数减法，
   得到预算成立当且仅当 c′ᵢ≤cᵢ。
4. 全部结构条件已满足，故固定证书有效当且仅当逐项 c′ᵢ≤cᵢ。
   两边有限总和同为 K，逐项≤只能全部取等，再以函数外延得到 c′=c。
5. 通过仓库已有 `checkCertificate_eq_true_iff` 桥接到原布尔检查器。

两个核心公开定理全名为：

- `UAVProof.TreeBudgetFiveVertexGlue.fiveVertex_glue_iff`
- `UAVProof.TreeBudgetFiveVertexGlue.fiveVertex_checkCertificate_iff`

其结论分别为 `GlueFeasible K c′ c ↔ c′=c`，以及
`checkCertificate tree (demand m K) m fees (K : ℚ) (gluedCert K c′ c) = true ↔ c′=c`。
中间接口 `glueFeasible_iff_pointwise` 明确保留了逐项≤这一层；
`gluedRow_cost`、`gluedRow_budget_iff` 与 `gluedCert_structure` 分离费用、预算和结构证明。

## 具体矩阵回归与审计入口

`verification/CheckTreeBudgetFiveVertexGlue.lean` 只导入新模块。
五组检查器值、五组费用和两个拒绝例的结构／列和均直接用 `decide +kernel` 验证，
不使用一般 iff 定理来预测具体检查器结果。

| m,K | 内部 c′ | 指定外部 c | 给定矩阵各行 | 内核核对费用 | 内核核对检查器 |
|---|---|---|---|---|---|
| 2,5 | (1,4) | (1,4) | (0,1,1,1,4)；(0,1,1,4,1) | (5,5) | true |
| 2,5 | (4,1) | (1,4) | (0,1,1,4,4)；(0,1,1,1,1) | (8,2) | false |
| 2,4 | (2,2) | (2,2) | 两行均为 (0,1,1,2,2) | (4,4) | true |
| 3,3 | (1,1,1) | (1,1,1) | 三行均为 (0,1,1,1,2) | (3,3,3) | true |
| 3,10 | (2,3,5) | (1,4,5) | (0,1,1,2,9)；(0,1,1,3,6)；(0,1,1,5,5) | (11,9,10) | false |

交换标签反例的拒绝只针对给定拼接：总和未变、结构合法，但第一行费用 8>5。
它不表示该原始实例无可行解；对角组合仍可给出被接受的证书。
第二个拒绝例中，两个组合总和均为 10、最大分量均为 5，仍有第一行费用 11>10。
另有 `below_length_empty` 检查 m=3、K=2 不可能存在正组合。

复现命令（仓库根目录）：

```powershell
Set-Location 'G:\lean666\uav-package-b-acceptance'
lake build +LeanCompletion.UAV.TreeBudgetFiveVertexGlue
if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
lake env lean verification/CheckTreeBudgetFiveVertexGlue.lean
if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
git diff --check
```

核验文件逐项 `#print axioms` 审计实现模块的公开定理及所有回归定理。
原始编译与公理输出保留在本地忽略目录 `verification/runs/package-b-five-vertex/`。
实际退出码、公理集合和通过结果在下方最终验收记录中列出。

## 本轮实际验收（2026-12-11）

完成线已达到：上面的五组矩阵、费用与检查器值均由本轮 Lean 内核实际核对。
两个拒绝例的列和与结构检查也通过，K<m 的一般排除定理及 m=3、K=2 的具体边界回归通过。
核验文件共 18 个回归定理：5 个完整矩阵等式、5 个检查器值、5 个费用向量、
拒绝例列和、拒绝例结构、无正组合边界各 1 个。

| 实际命令 | 最终退出码 | 本地日志 |
|---|---:|---|
| `lake build +LeanCompletion.UAV.TreeBudgetFiveVertexGlue` | 0 | `verification/runs/package-b-five-vertex/build-final.log` |
| `lake env lean verification/CheckTreeBudgetFiveVertexGlue.lean` | 0 | `verification/runs/package-b-five-vertex/audit-final.log` |
| `git diff --check` | 0 | 另行检查两个新增 Lean 文件无行尾空白 |

工具链实测为 Lean 4.30.0-rc2，`x86_64-w64-windows-gnu`，编译器提交
`3dc1a088b6d2d8eafe25a7cd7ec7b58d731bd7cc`。本轮使用既有本地 mathlib 及依赖环境，
没有改变依赖钉选。开发过程中失败的初次日志仍留在同一个忽略目录，最终结论只取上述两份退出 0 的日志。

公理审计覆盖实现模块 **26 个公开定理**和核验文件 **18 个回归定理**，共 **44 项**，
逐项核对声明名与 `#print axioms` 输出覆盖集合完全相同。
实际集合只有以下两种：

| 公理集合 | 声明数 | 覆盖 |
|---|---:|---|
| `{propext, Quot.sound}` | 4 | `parentArray_checked`、`gluedRow_eq`、`inside_recovered`、`outside_recovered` |
| `{propext, Classical.choice, Quot.sound}` | 40 | 其余 22 个一般定理及全部 18 个回归定理 |

尤其 `gluedCert_structure`、`gluedRow_cost`、`gluedRow_budget_iff`、
`glueFeasible_iff_pointwise`、`fiveVertex_glue_iff` 和 `fiveVertex_checkCertificate_iff`
均为第二组公理集合。没有 `sorryAx`、额外计算公理或新增公理；
两个新源码也无 `sorry`、`admit`、`axiom`、`unsafe`、`native_decide`。
具体例使用的是 `decide +kernel`。原始逐项输出完整保存在 `audit-final.log`，不纳入源码交付。

复核用摘要：

- 一般证明源码 SHA-256：`c60f37ae2264fdc29b1b021e32109dfee93181f80537eca676e7727c34a46ff5`。
- 核验源码 SHA-256：`ed84f1ad9cf587f187a51719ec27952fe6650eb283cc7bd3d5048df24dbb8050`。
- 最终构建日志 SHA-256：`6c6896b0f7a0c797decf88b89ed8d2ab6b2a3bd82a9991252913c62ee09dcae3`。
- 最终公理与回归日志 SHA-256：`1b2cdc41ae74e7483fd90deef907ac4cdaa414c9a988d6b649ef1909ff04c7fe`。

机器生成的完整声明／公理映射与核验摘要留在本地 `acceptance.json`。
本轮交付仅为一般 Lean 模块、核验 Lean 文件和本说明，共三个文件。
GitHub 查询确认 #25 仍为 open；未修改其状态。B1 通用键充分性、B3 代表数下界及 B4 允许路线置换的版本留待后续。
