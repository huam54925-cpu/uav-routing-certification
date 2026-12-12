# Package B4 · 指定外部与内部整行置换

基线 [a4a6226](https://github.com/huam54925-cpu/uav-routing-certification/commit/a4a62264d9bed16ac2a0b5346e670aa7c83fb133)。
[置换判据与轨道覆盖](../LeanCompletion/UAV/TreeBudgetFiveVertexPerm.lean) 复用
[B2 的五顶点证书](../LeanCompletion/UAV/TreeBudgetFiveVertexGlue.lean) 和
[B3 的正组合类型与有限性](../LeanCompletion/UAV/TreeBudgetFiveVertexCount.lean)。

## 同一份外部，允许改变什么

固定 $m\ge 2$、$K\in\mathbb N$，令 $C$ 为长度 $m$、总和 $K$ 的正整数组合。
对每个查询 $(a,c)$ 允许单独选择一个排列 $\sigma$。外部索引始终是 $c$，
内部的新行 $i$ 完整地取自旧行 $\sigma(i)$。拼接后的行和费用分别为

$$
(0,1,1,a_{\sigma(i)},K-c_i),\qquad a_{\sigma(i)}+K-c_i.
$$

`PermGlue` 量化满足原证书有效性的排列，`PermCheck` 量化被原布尔检查器接受的排列。
两侧使用同一份 `gluedCert`。从 B2 的逐行判据得到
$a_{\sigma(i)}\le c_i$，两侧总和均为 $K$，因此所有坐标相等。

给定排列，分量多重集不变。反过来，若多重集相等，每个值在 $c$ 和 $a$ 上的位置数相同。
对每个值从 $c$ 的位置到 $a$ 的位置选双射，合并得到统一的整行排列，重复分量也在此证明范围内。
同时重命名已拼好的整行会保持原费用多重集，无法修复错配。逐列独立排列或重新选择外部均超出契约。

## 代表数的下界和达到下界的构造

记 $B=\{\operatorname{bag}(a):a\in C\}$。所有外部 $c$ 都可以由自身回答。
因此 $D\subseteq C$ 保留全部查询当且仅当 $\operatorname{bag}(D)=B$，
由有限集合的像基数得到 $|B|\le |D|$。同一轨道可以多取代表，故合格子集的大小不必相等。

把组合映到其多重集所在的像子类型，取满射的右逆。右逆是单射，其像恰有 $|B|$ 个元素且覆盖所有轨道。
这是使用选择的存在性构造，空族同样适用。两条路线时较小分量 $t$ 唯一标识每个轨道，
$1\le t\le\lfloor K/2\rfloor$。对应多重集为 $\{t,K-t\}$，
偶数等分点只算一次，$K=0,1$ 时区间为空。

## 一般分拆数与两个加强结论

[分拆和加强结论](../LeanCompletion/UAV/TreeBudgetFiveVertexPartition.lean) 使用
`FixedParts m K := {p : Nat.Partition K // p.parts.card = m}`，
`pExact m K` 定义为该类型的 `Nat.card`。取部件多重集得到单射。
任意正组合的分量多重集都具有 $m$ 个正部且总和为 $K$。
反向用商归纳选一个列表代表，再按位置枚举多重集，由分拆自身的正性和总和恢复有标签组合。
两侧的像完全相同，故 $|B|=p_m(K)$。B3 多重集记录的是减一后各标签的出现次数，
B4 则记录各行原始正部的值。

对 $m\ge 2$ 和所有自然数 $K$，`minimum_perm_representatives` 以 `IsLeast` 同时证明
下界及可达性。$K<m$ 时两侧为空，最小数是 0。

**任意域的秩。** `permMatrix` 由 `PermCheck` 的真假取 1 或 0。把每个组合送到轨道，
沿此映射抽取轨道单位矩阵的行列（允许重复），恰得到兼容矩阵。
反向沿上面的右逆各取一行一列，恢复轨道单位矩阵。两次使用子矩阵秩不增，得到
$\operatorname{rank}_F M=p_m(K)$。证明无须除以轨道大小，适用于任意特征。

**带费用选择。** 给候选赋有理数权重 $w(a)$，权重不随排列变化。
`PreservesWeighted` 比较每个查询在每个有理阈值下能否找到权重不超过阈值的候选。
因为候选集有限，这等价于保留最优值，空集按正无穷处理。

- 先固定 $w$。以轨道的最小权重作为阈值，保留查询必须留下至少一个最小权重成员。
  反向只需将原见证换成同轨道的最小权重成员。`minimum_weighted` 逐轨道选择这样的成员，
  仍以 $p_m(K)$ 为最小显式代表数。
- 要求同一份 $D$ 对所有 $w$ 都有效。对每个 $c$ 令其权重为 0，其余为 1。
  以 0 为阈值，只有 $c$ 自身可用，故 $D=C$。`all_weights_iff_univ` 证明双向等价。

## 与 Package C 的精确对应

[核验文件](../verification/CheckTreeBudgetFiveVertexPerm.lean) 导入原
[TreeBudgetOrbitPrototype](../verification/runs/2026-11-25-package-c-orbit/TreeBudgetOrbitPrototype.lean)。
`c_reindex` 逐行对应 C 的 `reindexMatrix`。在 h–v 切口，B1 的实际 `boundaryKey` 由
`insideRow` 计算得到。每行都活跃，内部线性费用为 $a_i$，所以 `c_type` 给出联合类型
$(\mathrm{true},a_i)$。由 C 的 `jointHist_eq_iff_reindex` 和 `eq_reindex_iff_jointType`，
`c_histogram` 证明存在接受排列当且仅当两份状态的联合直方图相等。

这里的下界限定于五顶点族、给定外部和取自原族的显式代表子集。它不约束通用求解器的时间或空间，
不判定原输入全局不可行，也不覆盖 #19 中给定游走的插入位置与片段顺序。

## 独立计数与原证书回归

下表从两条独立 Python 枚举路径计算。第一条从 $1,\ldots,K-1$ 选 $m-1$ 个切点，
取相邻差得到有标签组合，按排序后的元组分组。第二条用非降正整数元组直接枚举和为 $K$ 的分拆。
两条路径比较完整的分拆集合，并用 B3 二项式复核组合总数。末列是各组大小平方和，
表示有标签行列下的理论真格数。

| m | K | 标签数 | 轨道数 | 真格数 |
|---:|---:|---:|---:|---:|
|2|0|0|0|0|
|2|1|0|0|0|
|3|2|0|0|0|
|3|3|1|1|1|
|2|4|3|2|5|
|2|5|4|2|8|
|3|7|15|4|63|
|3|10|36|8|180|
|4|12|165|15|2409|

其中 $(3,7)$ 的分拆为 $(1,1,5),(1,2,4),(1,3,3),(2,2,3)$，各自的轨道大小是 3、6、3、3。
这些数字仅描述五顶点正组合族。完整 C 切口表还包括其他候选，不能用四类替代全表的键数。

```python
from itertools import combinations, combinations_with_replacement
from collections import Counter
from math import comb
lines=[]
for m,k,expected in [(2,0,0),(2,1,0),(3,2,0),(3,3,1),(2,4,2),(2,5,2),(3,7,4),(3,10,8),(4,12,15)]:
    counts=Counter()
    for cuts in combinations(range(1,k),m-1):
        b=(0,*cuts,k)
        counts[tuple(sorted(y-x for x,y in zip(b,b[1:])))] += 1
    parts={p for p in combinations_with_replacement(range(1,k+1),m) if sum(p)==k}
    assert set(counts)==parts and len(parts)==expected
    assert sum(counts.values())==(comb(k-1,m-1) if k>=m else 0)
    lines.append((m,k,sum(counts.values()),len(parts),sum(x*x for x in counts.values())))
    if (m,k)==(3,7):print(sorted(counts.items()))
print(*lines,sep='\n')
```

[核验文件](../verification/CheckTreeBudgetFiveVertexPerm.lean) 直接用 `decide +kernel` 计算原始检查器。
在 $(2,5)$ 的每一格分别计算恒等和交换内部行，再做布尔或。行是内部组合，列是指定外部索引。
固定标签时仅对角 4 格为真，允许交换后 8 格为真。

| 内部 ＼ 外部 | (1,4) | (2,3) | (3,2) | (4,1) |
| --- | ---: | ---: | ---: | ---: |
| (1,4) | 1 | 0 | 0 | 1 |
| (2,3) | 0 | 1 | 1 | 0 |
| (3,2) | 0 | 1 | 1 | 0 |
| (4,1) | 1 | 0 | 0 | 1 |

- 固定外部 $(1,4)$ 时，内部 $(4,1)$ 的费用从 $(8,2)$ 变为 $(5,5)$。取 $(1,4),(2,3)$ 即可覆盖两个轨道。仅保留第二轨道的两个成员则失去第一个查询。
- 重复部件 $(2,3,2)$ 与 $(2,2,3)$ 直接拼接失败，交换末两行后通过，三行费用均为 7。
- $(2,3,5)$ 与 $(1,4,5)$ 总和及最大分量相同。逐一核验前者的六个排列，全部被拒绝，第一行费用均超过 10。
- 两路线闭式另在 Lean 中核对 $K=0,1,4,5$。

## Lean 接口与本地验收

以下签名省略公共前缀 `UAVProof.`，并打开 `TreeBudgetFiveVertexRepresentatives`、
`TreeBudgetFiveVertexPerm` 和 `TreeBudgetFiveVertexPartition`。

```lean
TreeBudgetFiveVertexPerm.fiveVertex_perm_check_iff_multiset
    {m K : ℕ} (hm : 2 ≤ m) (a c : Composition m K) :
    PermCheck a c ↔ bag a = bag c

TreeBudgetFiveVertexPartition.minimum_perm_representatives
    {m : ℕ} (hm : 2 ≤ m) (K : ℕ) :
    IsLeast {n : ℕ | ∃ D : Set (Composition m K),
      PreservesPermQueries D ∧ D.ncard = n} (pExact m K)
```

2026-12-12 在仓库根目录使用锁定的工具链定向验收。复现时若无 B1 构建缓存，先运行
`lake build +LeanCompletion.UAV.TreeBudgetBoundaryKey`。本次核验导入了已有的 B1 构建产物。

```powershell
lake build +LeanCompletion.UAV.TreeBudgetFiveVertexPerm
lake build +LeanCompletion.UAV.TreeBudgetFiveVertexPartition
lake build +TreeBudgetOrbitPrototype
lake env lean verification/CheckTreeBudgetFiveVertexPerm.lean
git diff --check
git status --short
```

| 阶段 | 最终退出码 | 新增警告 | 依赖回放警告 | 本地日志 |
| --- | ---: | ---: | ---: | --- |
| B4.1、B4.2 置换与覆盖 | 0 | 0 | 85 | `p2.log` |
| C 原模块 | 0 | 0 | 89 | `c-build.log` |
| B4.1、B4.2 分阶段核验 | 0 | 0 | 0 | `check2.log` |
| B4.3 分拆、秩和权重 | 0 | 0 | 85 | `q3.log` |
| 最终核验与公理审计 | 0 | 0 | 0 | `audit-1.log` |

早期构建的二元组合算术目标、核验辅助定义的非计算标注、分拆枚举、秩及权重证明中的未闭合目标或类型问题均已修复。
本地日志和退出码保存在 `verification/runs/package-b-five-vertex-perm/20261212-local/`，不随源码发布。
依赖警告按各次命令分别统计，同一警告可能在不同构建中回放。没有重跑性能实验。

逐名比对定理声明、`#print axioms` 命令与实际输出。最终 44/44 项通过，其中置换模块 16 项、
分拆模块 14 项、核验文件 14 项。先期 28 项检查与 B3 历史审计均不额外计入。
42 项依赖 `propext`、`Classical.choice` 和 `Quot.sound`。
`pairBag_injective` 仅依赖 `propext`、`Quot.sound`，`parts_injective` 仅依赖 `propext`。
