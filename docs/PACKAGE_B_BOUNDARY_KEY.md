# Package B · B1 固定标签下的边界键充分性

本地基线为 [6db2d76](https://github.com/huam54925-cpu/uav-routing-certification/commit/6db2d76681a80267b29f1301f025d909bd4a1a58)。
[一般定理](../LeanCompletion/UAV/TreeBudgetBoundaryKey.lean) 使用现有的
[子树状态](../LeanCompletion/UAV/TreeBudgetSubtreeCompact.lean) 和
[原始证书检查器](../LeanCompletion/UAV/TreeBudgetCertificate.lean)。
[核验文件](../verification/CheckTreeBudgetBoundaryKey.lean) 另导入五顶点模型。

## 观察契约

固定有限根树 $R$、非根切口 $v$、边列总数 $H$、有理服务费 $s$ 及路线标签 $\mathrm{Fin}\ m$。
令 $S$ 为以 $v$ 为顶点的子树，$p$ 为其父点。给定两个内部矩阵 $N,N'$，分别要求
`PartialValid` 和 `RootChildCap`。前者要求外部坐标为零、内部列和满足 $H$、
子树内部祖先闭合。后者仅在 $p$ 是根时要求各行 $N_{iv}\le 1$。
内部不预设预算可行。允许 $m=0$、负费用和负预算，根坐标的需求与服务费任意。

对任意在 $S$ 内为零的指定外部 $E$ 和任意 $T\in\mathbb Q$，逐行取 $N_i+E_i$，
保留原来的 $m$ 行和重数 1。同一行号的内外坐标分别恢复到原矩阵。
外部列和错误、缺少父点支持等情况仍在比较范围内。

在命名空间 `UAVProof.TreeBudgetBoundaryKey` 中，`boundaryKey_eq_preserves_gluing`
证明同键时两份指定证书的 `Valid` 等价。`boundaryKey_eq_preserves_checkCertificate`
将它转为原始布尔检查结果相等。两条定理都保留指定矩阵，量化所有允许的 $E,T$。

## 逐字段判据

从给定 $N$ 直接构造 `CompactRep` 的见证。记 $q_i=N_{iv}$，键为 $(A,L)$，其中

$$
A=\{i:q_i>0\},\qquad
L_i=\operatorname{subtreeCost}(N_i)+
  \operatorname{parentCharge}(v)\,q_i.
$$

父点为根时补偿为零，否则补偿系数为 $s(p)$。由 `subtreeLinearCost_eq` 得到该式，
所以完整键的穿越次数向量和原始子树费用向量分别相等，足以推出紧凑键相等。

| 全局检查 | 具体条件 | 所需内部字段 |
| --- | --- | --- |
| 外部结构与列和 | 每行根坐标为零、外部祖先闭合，所有外部非根列和等于 $H$ | 无 |
| 切口支持 | 若 $p$ 非根且 $i\in A$，则 $E_{ip}>0$ | 带标签的 $A$ |
| 离根次数 | 外部离根次数加上 $p$ 为根且 $i\in A$ 的指示量，恰为 1 | 根孩子处用 $A$ 和上限 |
| 每行预算 | $\operatorname{cost}(E_i)+L_i\le T$ | 带标签的 $L_i$ |

`valid_suppliedCert_iff_keyAccepts` 证明上表的合取与原证书有效性等价。

1. 两侧零填充和内部列和把全局列约束化为外部列约束。自然数单项不超过列和，得到每行坐标上界。
2. 子树内除顶点以外的父点仍在子树中。顶点的父点由严格秩关系排除在子树外。子树外非根点的父点若在内部，该点也会在内部。因此仅顶点可能需要额外的跨界支持。
3. 子树中唯一可能的根孩子是顶点本身。此时由 `capped_eq_indicator` 将次数换成指示量，深层切口仍允许同一标签多次穿越。
4. 逐项分配有理乘法得到费用可加。内部矩阵在子树外为零，且根在子树外，故内行全局费用等于 $L_i$。不依赖符号或单调性。

对两侧应用相同判据，再改写键等式即可。`checkCertificate_eq_true_iff` 把双向等价接回布尔值。

结论仅涉及固定标签的指定矩阵。若外部还逐行指定穿越次数，应保留 $q$ 或另加匹配条件。
这里没有刻画给定游走片段的顺序、插入位置、键的最小性、任意算法空间或运行时间。

## 2026-12-12 本机验收

五点树取 #29 的父表 `[0,0,1,2,1]`，切在 h–v。除标签对照外，外部每行只有 h 为 1，
错误外部再将首行清零。内部以下仅写 (v,x)。四点树父表为 `[0,0,1,0]`，费用与预算为 0。
具体接受值由 `decide +kernel` 直接计算原检查器，共 22 个布尔断言。
`all_budgets` 另将通用定理实例化到不同穿越次数的两份合法内部矩阵，覆盖任意允许的外部及预算。

| 用例 | 核对内容 | 原检查器实际结果 |
| --- | --- | --- |
| 同键不同矩阵 | (1,2),(2,1) 与反序，顶边向量不同，均全活跃，线性内费 (3,3)，全费 (4,4) | T=4 均接受，T=3 均拒绝 |
| 父点补偿 | (1,0),(3,0) 与 (2,0),(2,0) 全活跃，原始内费均 (0,0)，补偿后键不同，全费 (2,4) 与 (3,3) | T=3 拒绝、接受 |
| 有符号费用 | (1,1),(1,4) 与反序，根费 99，v、x 有效费分别 −2、0，键相同，全费均 (−1,−1) | T=−1 均接受，T=−2 均拒绝 |
| #29 固定标签 | 逐坐标加法等于原拼接，外部索引 (1,4)，内部 (1,4) 与 (4,1) 活跃集和费用多重集相同、键不同，全费 (5,5) 与 (8,2) | T=5 接受、拒绝 |
| 错误外部 | 同键例外部首行清零，仍满足外部零填充 | T=4 均拒绝 |
| 跨切口支持 | 外部两行分别用 h、z，v 列 (1,0) 与 (0,1)，行费用全零，后者第二行缺 h | 接受、拒绝 |
| 根孩子 | 外部仅首行用 h，z 列取 (0,1) 与 (1,0) | 接受、拒绝 |
| 超过上限 | z 列改为 (0,2)，需求同步改为 2，活跃集未变，cap 失败，真实离根次数 (1,2) | 拒绝 |
| 空边界 | m=0 全零需求、m=0 非根需求错误、m=1 仅外部用 h 且内部不活跃 | 接受、拒绝、接受 |

在仓库根目录使用已有 Lean 4.30.0-rc2 和锁定的 mathlib 缓存。以下为定向复现命令。

```powershell
lake env lean --version
lake build +LeanCompletion.UAV.TreeBudgetBoundaryKey
lake env lean verification/CheckTreeBudgetBoundaryKey.lean
git diff --check
```

最终定向构建与核验均退出 0。Lake 回放依赖时报告 89 条既有警告，本轮两个文件均无警告。
`#check` 输出判据、主定理和布尔桥的类型。源码定理、`#print axioms` 指令和实际输出按全名核对，
主文件 15 项、核验文件 33 项，共 48 项，遗漏 0。未计入 #29 的历史审计。

- `row_inside` 仅依赖 `propext`。
- `unequal_crossings` 和 `four_valid` 依赖 `propext`、`Quot.sound`。
- 其余 45 项依赖 `propext`、`Classical.choice`、`Quot.sound`。

原始日志仅留在本机 `verification/runs/package-b-boundary-key/20261212-local/`，
最终记录为 `build-final.log`、`audit-final.log` 和同名 `.exit` 文件。早期开发记录另存。

## B3 第一步，单独验收

[显式代表子集](../LeanCompletion/UAV/TreeBudgetFiveVertexRepresentatives.lean) 只导入 #29 的五顶点证明。
在命名空间 `UAVProof.TreeBudgetFiveVertexRepresentatives` 中，令 `Composition m K` 为
长度 m、总和 K 的正整数向量子类型，D 是它的显式子集。固定外部索引 c。

- `query_iff_mem` 用 `fiveVertex_glue_iff` 得到 D 中存在可行内部见证当且仅当 c 属于 D。
- `preservesQueries_iff_univ` 证明当 $m\ge 2$ 时，保留所有外部查询等价于 $D$ 为全集。
  无需额外假设 $m\le K$，因为 $K<m$ 时组合类型为空，结论仍成立。
- `delete_first14_loses_query` 在 m=2、K=5 时证明全集能回答外部 (1,4)，删去 (1,4) 后该查询失去见证。

```powershell
lake build +LeanCompletion.UAV.TreeBudgetFiveVertexRepresentatives
lake env lean LeanCompletion/UAV/TreeBudgetFiveVertexRepresentatives.lean
```

两条命令均退出 0，新文件无警告，构建时依赖回放有 85 条既有警告。
独立公理审计覆盖 3/3 项，均只依赖 `propext`、`Classical.choice`、`Quot.sound`。
同一日志目录下 `b3-build.log`、`b3-audit.log` 和配套退出码单独存放。

本步已证显式子集不可删减。正组合计数与 $\binom{K-1}{m-1}$ 的数值下界尚未形式化。
允许内部整行置换后的分类与分拆数界留给 B4。
