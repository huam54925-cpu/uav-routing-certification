# Package B · B3 固定标签下的显式代表数

基线 [149940d](https://github.com/huam54925-cpu/uav-routing-certification/commit/149940d0c5de276415653e664b3728f0e63ae344)。
[计数与兼容矩阵](../LeanCompletion/UAV/TreeBudgetFiveVertexCount.lean) 复用
[五顶点拼接](../LeanCompletion/UAV/TreeBudgetFiveVertexGlue.lean) 及
[显式子集不可删减引理](../LeanCompletion/UAV/TreeBudgetFiveVertexRepresentatives.lean)。
[独立回归和公理清单](../verification/CheckTreeBudgetFiveVertexCount.lean) 单独执行。

## 哪些对象需要计数

固定 $m\ge 2$，令 $C$ 为长度 $m$、总和 $K$ 的正整数组合。行号是路线标签。
外部索引 $c$ 指定各行的补列 $K-c_i$，内部 $a$ 提供 $a_i$。对给定拼接的每行，
预算 $K$ 等价于 $a_i\le c_i$。两个向量总和相等，故所有坐标同时满足不等式时必有 $a=c$。
这也证明了逐坐标序下的反链性质。

显式代表子集 $D\subseteq C$ 只允许从原族中选取内部矩阵。每个外部查询在全集中的唯一见证是它自身，
故保留全部查询等价于 $D=C$。对这样的 $D$，

$$
|D|=|C|=
\begin{cases}
\binom{K-1}{m-1}, & K\ge m,\\
0, & K<m.
\end{cases}
$$

### 保留标签的隔板法

当 $K\ge m$，减去每个标签上的一个必需单位，得到 $d_i=c_i-1$，其和为 $K-m$。
逆映射逐项加一。用锁定的 mathlib 中 `Sym.equivNatSumOfFintype` 的逆映射，
把 $d$ 送到大小为 $K-m$ 的标签多重集。标签 $i$ 在其中出现 $d_i$ 次。
例如 $(1,4)$ 对应三个标签 1，$(4,1)$ 对应三个标签 0。

`Sym.card_sym_eq_choose` 与二项式对称性给出

$$
\binom{m+(K-m)-1}{K-m}=\binom{K-1}{m-1}.
$$

当 $K<m$，由正性直接得到矛盾 $m\le K$，从而类型为空。Lean 的自然数减法截断到零，
即使 $K=0$，也有 $K-1<m-1$，故统一的 `Nat.choose` 表达式仍为零。
有限性独立地由等价或空性得到。


## 原检查器、秩与带费用查询

矩阵的行对应内部 $a$，列对应指定外部 $c$。每个条目先在 #29 的五顶点树上调用
`checkCertificate tree (demand m K) m fees (K : ℚ) (gluedCert K a.val c.val)`，
再把真、假分别映为 1、0。由 `fiveVertex_checkCertificate_iff` 以及子类型外延性，
对角元均为 1，其余元均为 0。因此在任意域上列向量为标准基，秩为组合数。
空族的矩阵为零阶单位矩阵，秩为 0。Lean 用 `Matrix.rank_one` 证明此结论，
秩接口接受任一给定的 `Fintype` 枚举，有限性由 `composition_finite` 保证。

设候选有有限权重 $w(a)$，取可行候选的权重最小值，约定空集的值为 $+\infty$。
指定外部 $c$ 的可行候选集仅可能是单元素集或空集，故

$$
\operatorname{opt}_D(c)=
\begin{cases}
w(c),&c\in D,\\
+\infty,&c\notin D.
\end{cases}
$$

删除任意 $c$ 都会改变对应的最优值。因此保持全部最优值也要求 $D=C$。
该论证适用于任意有限实权重，Lean 版本用 `WithTop ℚ` 表示有理权重和正无穷。

| Lean 声明（命名空间 `UAVProof.TreeBudgetFiveVertexRepresentatives`） | 结论 |
| --- | --- |
| `lowerOneEquiv`、`compositionEquivSym` | 正组合、弱组合与标签多重集之间的等价 |
| `composition_empty`、`composition_finite`、`composition_card_eq_choose` | 空性、有限性和精确计数 |
| `completionRepresentative_card_eq`、`completionRepresentative_card_lower` | 保留全部指定查询的子集基数与下界 |
| `composition_antichain` | 固定总和下逐坐标可比即相等 |
| `compatibilityMatrix_eq_identity`、`compatibilityMatrix_rank` | 原检查器矩阵为单位矩阵及任意域满秩 |
| `queryOptimum_eq`、`weightedRepresentative_iff_univ`、`weightedRepresentative_card_eq` | 最优值公式、保留全部最优值的充要条件及精确基数 |

范围限于五顶点构造、固定路线标签、指定外部和从原族选取的显式子集。
若有 $N\ge 1$ 种不同行为，区分它们的定长编码至少需要 $\lceil\log_2 N\rceil$ 位。
代表个数不能直接解释为单个摘要所需的位数，也不提供通用算法空间、运行时间或全局不可行性下界。

## 本地验收

| m | K | Lean 的正组合基数 | Python 逐向量穷举 |
|---:|---:|---:|---:|
| 2 | 0 | 0 | 0 |
| 3 | 2 | 0 | 0 |
| 3 | 3 | 1 | 1 |
| 2 | 4 | 3 | 3 |
| 2 | 5 | 4 | 4 |
| 3 | 7 | 15 | 15 |
| 3 | 10 | 36 | 36 |

七条计数回归先实例化一般定理，再由内核核对数值。前两组另核对空类型。
独立穷举按标签枚举 $1$ 到 $K$ 的 $m$ 元组，仅保留总和为 $K$ 的向量。

对 $m=2,K=5$，下表行是内部，列是指定外部索引。`checker_table` 直接用
`decide +kernel` 计算原始检查器，四格真、十二格假。另证四个行向量都是正组合、
互不相同且枚举覆盖全集。

| 内部 ＼ 外部 | (1,4) | (2,3) | (3,2) | (4,1) |
| --- | ---: | ---: | ---: | ---: |
| (1,4) | 1 | 0 | 0 | 0 |
| (2,3) | 0 | 1 | 0 | 0 |
| (3,2) | 0 | 0 | 1 | 0 |
| (4,1) | 0 | 0 | 0 | 1 |

全集保留全部查询。删去 $(2,3)$ 后，外部 $(2,3)$ 失去可行见证，最优值从 $w((2,3))$
变为正无穷。原有删除 $(1,4)$ 的回归保留在上轮模块，未重复计入本轮。


### 复现

2026-12-12 在 Windows 本地 main 工作目录使用 Lean 4.30.0-rc2，
mathlib 锁定为 `5450b53e5ddc75d46418fabb605edbf36bd0beb6`。复用了已有依赖与模块缓存。
在仓库根目录执行以下命令。

```powershell
lake build +LeanCompletion.UAV.TreeBudgetFiveVertexCount
lake env lean verification/CheckTreeBudgetFiveVertexCount.lean
git diff --check
git status --short
```

独立穷举可用以下 Python 代码复算。它检查逐标签的算术判据，原始布尔检查由上述 Lean 文件执行。

```python
from itertools import product

for m, k, want in [(2, 0, 0), (3, 2, 0), (3, 3, 1), (2, 4, 3),
                   (2, 5, 4), (3, 7, 15), (3, 10, 36)]:
    cs = [a for a in product(range(1, k + 1), repeat=m) if sum(a) == k]
    assert len(cs) == want
    if (m, k) == (2, 5):
        for a in cs:
            row = [all(x + k - y <= k for x, y in zip(a, c)) for c in cs]
            assert row == [a == c for c in cs]
```

最终定向构建及核验退出码均为 0。两个新增 Lean 文件无警告，Lake 回放依赖的既有警告共 85 条。
按声明全名比对源码、`#print axioms` 和实际输出，主文件 11 项、核验文件 16 项，合计 27/27，
遗漏 0。仅 `vectors_injective` 使用 `propext`、`Quot.sound` 两项，其余 26 项使用
`propext`、`Classical.choice`、`Quot.sound`。未计入历史模块的审计输出。

原始日志和退出码保存在本地 `verification/runs/package-b-five-vertex-count/20261212-local/`，
最终记录为 `build-final.log`、`audit-final.log` 及同名 `.exit` 文件，独立枚举结果为
`enumeration.log`。本轮止于 B3，允许对内部路线整行置换的 B4 仍开放。
