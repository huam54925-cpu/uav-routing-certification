# Package B 本机验收任务

把下面三项结果交回 #25，即可判断本轮进展。

1. 用原 Lean `TreeBudgetSparseVerifier.verify` 检查首轮留下的 **17 份成功证书和 17 个尾位损坏对照**。再检查两份编码合法、违反预算或根坐标约束的证书。
2. 在本机以同一批实例对比 `hybrid`、`plain`、`ordered` 和编译为原生程序的 Package C `solveOrbitCert`。每份新出现的成功证书都交给同一个 Package A 验证器。
3. 汇报通过项、失败项、每例五轮的完成数、耗时、分组命中与回退、时限或规模限制，并把实际验收记录更新到 PR #27。

## 给本地 AI 的指令

> 由一名本地代理执行。在现有的 Python 和 Lean 环境打开本包或 PR #27 的分支。先做下文的固定证书回放，再做单例冒烟和九例完整比较。若构建或回放失败，定位到第一个出错模块、测试行或实例，在本分支修复驱动、脚本或构建配置并重跑受影响的阶段。保留真实退出码和原始运行记录。在 GitHub 上更新 PR #27 的代码或验收文档，向用户回报提交号、结果表及仍受限的实例。#25 的一般下界仍按纸面结果表述。

## 环境和工作目录

- 推荐 Python 3.12。纯位串复核与 Lean 回放阶段使用 Python 标准库；MILP、原型测试和计时阶段使用 NumPy、SciPy 的 `optimize.milp`。首轮的 SciPy 版本为 1.17.0。先检查已有环境，缺依赖时可在 Python 3.12 虚拟环境中执行 `python -m pip install scipy==1.17.0`。
- 使用 `lean-toolchain` 锁定的 Lean **4.30.0-rc2** 与 Lake，以及 `lake-manifest.json` 中锁定的 mathlib **5450b53e**。已有相同依赖的环境可复用 Lake 缓存。全新目录首次构建需要能获取这些依赖。原生编译使用 Lean 工具链提供的 C 编译/链接工具；本轮没有 Rust 依赖。
- **压缩包路径。** 解压到一个新目录，如 Windows 的短路径 `G:\b25`，进入包含 `lakefile.toml` 和 `tools` 的目录。包内有自有 Lean/Python 源码和固定样本，外部工具链及 mathlib 由本机提供。`SOURCE_REVISION.txt` 记录打包所用的仓库提交，`SHA256SUMS` 记录各文件摘要。包内 `corpus/` 可直接交给已经构建的验证器。
- **Git 路径。** 可以直接在已有 PR 分支的干净检出中执行。若原工作树有自己的修改，在该仓库运行下列命令取得独立工作树。原样本基线为 `adbdf593`，新的驱动随 PR 后续提交提供。

```powershell
git fetch origin refs/heads/research/package-b-fast-witness-20261204
git worktree add --detach ..\uav-b-accept FETCH_HEAD
Set-Location ..\uav-b-accept
```

## 执行顺序

以下命令均从代码根目录运行。Windows 的 Python 启动器也可写成 `py -3.12`。每次调用在 `verification/runs/package-b-local/` 下创建独立目录，程序打印完整路径。可用 `--output-root` 指定存放位置。

```powershell
python tools/package_b_local.py check
python tools/package_b_local.py verify
python tools/package_b_local.py all --case five_2_5 --case indivisible_no --reps 1
python tools/package_b_local.py all --reps 5 --wall 4 --seconds 2
```

| 阶段 | 实际动作 | 应看到的证据 |
|---|---|---|
| `check` | 从固定样本还原 9 个实例、34 行历史语料，做摘要比对和独立 Python 语义回读 | `python_check_complete`，另两份合法编码的语义反例也被拒绝 |
| `verify` | 定向构建 Package A 验证模块，用 `lake env lean --run` 调公开 `verify` | `frozen_package_a_verified`，34 行给出 17 接受、17 拒绝；另 2 行全部拒绝 |
| `all` | 先执行上述复核和两个 Python 测试文件，再用 Lake 构建 `bWireVerify` 与 `bOrbitWire`，最后做配对计时 | 原生 A 再次核对固定语料；每份不同的新阳性位串都有 A 回读。全套应记录 **9 × 4 × 5 = 180** 次尝试 |

`all` 会独立完成前两阶段。时间紧时先交付 `verify` 的实际结果。一次 `lean --run` 的成功回放证明测试使用了经过证明的布尔验证函数；这里没有逐步模拟 TM2。

固定实例 TSV 的 SHA-256 为 `1cf8a8aac6b4a2237c3a2a1be58a4bccbe38069e42aca43553ec6cfdb07d2438`，34 行验证 TSV 的 SHA-256 为 `69afdc314ffecd2b3f72500c390eae71087629543033cc8b647befbe91a4d65d`。不同版本的 MILP 可产生不同合法分解；本机新证书另外计数。两份语义反例分别将同一合法解的预算从 7 改为 6，以及把某行的根坐标从 0 改为 1。

## 计时、验收与故障定位

- 每题每个方法每轮单独启动一个子进程。先发送同一份有可行解的小实例，确认热身证书合法；再发送目标的实际位串 `x`。求解进程只收到 `x`。父进程从发送 `x` 前计时到收到最后一个输出换行。这个口径包含实例解码、该实现自身的校验、求解、证书序列化和传输。进程启动、热身及统一的 A 回读在计时之外。它与首轮 Python 表的口径不同。
- 同一轮轮换四种方法的运行顺序，默认 HiGHS 搜索 2 秒、各目标查询墙钟 4 秒，逐行 MILP 上限为 200,000 个变量。热身使用单独的 60 秒等待上限。脚本记录 SciPy、NumPy、Lean 版本、CPU、两个原生程序的 SHA-256 和设置的线程环境变量。报告若使用 CPU 绑核，请另记实际配置。
- `feasible` 必须有完整证书，既要符合该例的预期，又要通过统一的 A 检查。A 只认证成功见证。负例输出分别保留算术预检、MILP 报无解和 C 返回不可行的来源。超时、规模保护、明确的原生资源限制都单列。未知崩溃、热身失败、验证器拒绝和决策矛盾进入失败统计。
- 报告仅在该方法和混合入口的全部重复都给出一致决定、证书回读成功时计算配对比值。取相同轮次的“对照耗时 / 混合耗时”中位数。数值大于 1 表示混合入口较快。若某个案例只完成部分重复，可查看逐次记录；该格不报倍数。`complete_with_limits` 表示有受限点；若所选实例上原生 C 连一个可核对的决定都未返回，结果为 `native_comparison_incomplete`。
- `package_a_build` 失败先核对当前目录、工具链、manifest 和缺失模块。用 `lake build +LeanCompletion.UAV.TreeBudgetSparseVerifier` 单独定位。`native_build` 失败时分别运行 `lake build bWireVerify`、`lake build bOrbitWire`，保留第一个 Lean/C/链接错误。若找不到旧的平铺 C 模块，核对 `lakefile.toml` 中 `PackageBOrbitModules` 的 `srcDir` 和模块根；这个构建路径由 Lake 解析全部导入。[Lake 可执行目标说明](https://lean-lang.org/doc/reference/latest/Build-Tools-and-Distribution/Lake/)
- `package_a_replay` 失败时查看本轮的 `lean-a-frozen.log` 或 `lean-a-semantic.log`，驱动会报告首个不符的记录行号。原生进程错误见 `worker-logs/`。若受限点需要更长时限，用 `--case 名称 --wall 秒数` 单开一轮，并单独报告其配置。

## 本地结果与上传

`acceptance.json` 记录已通过阶段或失败位置；`paired-trials.jsonl` 保留每个方法、轮次、输入/证书摘要、状态、路径和退出码；`fresh-verify.tsv` 保存本轮不同的阳性位串；`paired.json` 与 `LOCAL_RESULTS.md` 汇总覆盖率和配对结果。完整实验前即可使用 `tools/tree_budget_fast.py instance.json` 独立求一个证书，[输入格式与首轮九例](TREE_BUDGET_FAST_SOLVER.md)中有示例。

本机验收后，将实际命令、环境、A 的计数、原生 C 的完成/限额/异常数、每例配对中位数及限制整理到 `docs/TREE_BUDGET_FAST_SOLVER.md`。若有源码修复一并提交。遵守 `docs/REPOSITORY_POLICY.md`，生成的日志、构建产物和 ZIP 留在本地。下面是仅改验收文档时的发布命令，有源码改动时追加具体路径。

```powershell
git remote get-url origin
git add -- docs/TREE_BUDGET_FAST_SOLVER.md
git diff --cached --check
git diff --cached
git commit -m "Record local Package A replay and native Package C benchmark (#25)"
git push origin HEAD:refs/heads/research/package-b-fast-witness-20261204
git ls-remote origin refs/heads/research/package-b-fast-witness-20261204
```

目标仓库为 `huam54925-cpu/uav-routing-certification`。正常推送会更新现有草案 PR #27。若远端已有新提交，先取回并对齐再做普通推送。若本地 GitHub 权限仍阻塞，保留本地提交，交回 SHA、错误和 `git format-patch -1 HEAD --stdout` 产生的补丁。此轮的验收与上传都可以在 PR 分支完成。

## 九例验收后的留出实验

九例的原生对照已在 `52e8f22` 交付。本轮使用同一版本的四种求解方法，另取 12 个在计时前指定的合成输入。运行时记录的 5 次重复用于同机配对，样本量按不同输入另计。[九例报告](TREE_BUDGET_FAST_SOLVER.md) · [留出实例与构造见证](../verification/fixtures/package_b_holdout_v1.json)

| 输入 | 可行性标签的来源 |
|---|---|
| 4 棵小树，各取紧预算和一个更低的预算 | 用独立的有标签矩阵穷举核对 4 个最优峰值，依次为 −2、6、3、3。实例包含非零编号的根、带符号分数、不可分费用、负费用后代及根分支负载失衡。 |
| 同一棵两分支树，路线数 3、6、24、96 | 同比放大列需求与 3 种基础行的重数。每行费用 4，所有路线总费用为 $4m$，所以每个规模的最优预算都是 4。 |

由一名本地代理在 PR #27 的缓存工作树中运行。第一条命令核对标签、与原九例的互异性及 `holdout-instances.tsv` 的 SHA-256。其值为 `6152f4e2d9be5509e398be2a440f564ed4316b1df03801168a2441357ad194a3`。第二条按原生协议启动 12 × 4 × 5 次目标查询。

```powershell
python tools/package_b_local.py check --suite holdout
if ($LASTEXITCODE -ne 0) { throw 'Holdout check failed' }
python tools/package_b_local.py all --suite holdout --reps 5 --wall 4 --seconds 2 --max-vars 200000
if ($LASTEXITCODE -ne 0) { throw 'Read the failed step in acceptance.json' }
```

核对 240 个不同的实例、方法和轮次组合。原生 A 逐对回读本轮去重的成功证书。使用 `paired.json`、`LOCAL_RESULTS.md` 和本轮逐试次记录，报告各方法完成率、普通 MILP 无解与限时的次数、分组命中率的两个分母以及实际回退的同轮墙钟差。将参数、真实结果与限制整理到研究文档，来源为本机运行目录。每个规模点的倍数取同轮比值的中位数，只在双方全部完成时统计。观察交叉只比较同一规模族中相邻且完整的两个点。若受限或同侧，分别记作证据不足或该区间未观察到换序。
