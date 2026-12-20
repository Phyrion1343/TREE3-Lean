# TREE(3) 的性质 · Lean 4 形式化证明

本项目研究 Friedman 的大写 TREE(3)。树有根、无序，顶点标签从三种颜色中选取。第 i 项至多有 i 个顶点。嵌入保持标签相等和最近公共祖先，根的像可以下移。

## 快速增长层级中的上下界

令 $V=\varphi(1@\omega)$，$\alpha=\varphi(1@\omega,3@0)+V$，$\kappa=V\cdot3=V+V+V$。固定[本项目的基本序列和后继迭代约定](FGH.md)后，[主定理](Phi/Adjacent.lean) `Tree3.tree3_fgh_adjacent` 给出相邻下标的界

$$
\boxed{F_\alpha(F_\kappa(3))<\mathrm{TREE}(3)<F_\alpha(F_{\kappa+1}(3)).}
$$

令 $H(x)=F_\alpha(F_\kappa(x))$，取

$$
U=\left\lfloor\frac{2^{49}}{3}\right\rfloor=187\,649\,984\,473\,770.
$$

[新的输入界](Phi/Linear.lean)结合 [Dstty 的小写树上界](https://github.com/Dstty/weak-tree3/tree/615d64d95d5ed194f5f5c62c6621d34569d80c66)，得到

$$
\boxed{H(U-4)<\mathrm{TREE}(3)<H(U).}
$$

两个输入相差 4。中间只有 $U-3,U-2,U-1$ 三个整数。这里比较的是函数值，没有断言 $\mathrm{TREE}(3)$ 一定是某个整数 $x$ 的 $H(x)$。

[Linear](Phi/Linear.lean) 还证明 $H$ 在整数 $x\ge4$ 上严格递增。旧输入下界为 $17\,233\,161\,839\,417$，旧输入上界为 $2^{2^{58}}$。

对大小为 $s$ 的单色禁树，[新证明](Phi/Narrow.lean)将初始剩余类的描述开销限制在 $5s-3$ 以内。[`mono_linear`](Phi/Linear.lean) 还给出序数范数上界 $40s-24$。这两项都是线性界。通用树编码和后续递归仍保留非多项式估计。

**验证范围**　下界在主库内独立成立。数值上界使用小写 $\mathrm{tree}(3)\le844\,424\,930\,131\,960$。Lean 4.33.1 的 `tree3_fgh_linear_window` 和 `vertex_fgh_linear_window` 将这个[地址树命题](Phi/WeakSpec.lean)列为显式前提。独立内核复验覆盖主库证明和这条条件推导。Lean 4.19.0 的[桥接证明](audit/fgh/WeakLink.lean)单独验证该前提，依赖 Dstty 证明中的 `native_decide` 和 `Lean.ofReduceBool`，见[小写树日志](audit/fgh/weak.log)。

**不使用外部计算时**，设 $m$ 是从大小预算 4 开始的单色树坏序列的最大长度。定义

$$
J(t)=\left\lceil\frac{2\lfloor t/3\rfloor}{3}\right\rceil.
$$

主库的 `tree3_fgh_linear` 和 `tree3_fgh_linear_finite` 分别给出两个无前提定理

$$
\begin{aligned}
H(U-4)&<\mathrm{TREE}(3)<H(J(m+5)),\\
H(U-4)&<\mathrm{TREE}(3)<H(J(F_4(48))).
\end{aligned}
$$

单色树长度满足 $844\,424\,930\,131\,960\le m$ 和 $m+5\le F_4(48)$。代入小写树的上界，得到 $m=3\cdot2^{48}-8$，此时 $J(m+5)=U$。

可查看[证明路线](FGH.md)、[完整命题与公理依赖](audit/fgh/lean.log)及[独立检查器日志](audit/fgh/replay.log)。

## 梅森数与真因子

[Tree3/Mersenne.lean](Tree3/Mersenne.lean) 从 `Tree3.shape` 和 `Tree3.tree3_spec` 直接推出三个无前提的结论。

| Lean 定理 | 结论 |
|---|---|
| `Tree3.tree3_mersenne_shape` | 存在 h ≥ 109，使得 TREE(3) = 2^(T(h) + 2) − 1 |
| `Tree3.tree3_mersenne` | 存在大于 2 的偶数 p，使得 TREE(3) = 2^p − 1 |
| `Tree3.tree3_composite` | 存在自然数 q > 1，使得 TREE(3) = 3q |

这里 T(0) = 1，T(k+1) = 2^T(k)。由 TREE(3) + 1 = 4T(m) 和 m ≥ 110，取 h = m − 1 即可得到第一式。由于 T(h) 是偶数，把指数写成 2k 可得 TREE(3) = 4^k − 1，故 3 是真因子。**TREE(3) 是合数形式的梅森数。** 这个推导不使用十进制末位。

[梅森数复验日志](mersenne.log) 收录了三个命题的类型、公理依赖和检查结果。将单文件版以 `MersenneStandalone` 为模块名编译后，只导出这三个定理及其依赖。Nanoda、`con-ron --verified` 和 `con-leche --verified` 均通过了检查。检查器版本见[复现说明](audit/README.md)。

## 末 100 位

[顶点版定理](Tree3/Specification.lean) 和 [递归版定理](Tree3/Result.lean) 给出同一结果。令 N 为三色树坏序列的最大可达项数。Lean 证明了这个最大值存在，且 N 除以 10¹⁰⁰ 的余数等于

```text
7690275548760900376071959421557083648485131366514498280582114787490400639413352394460301413731794943
```

**先看题意可以读 `Tree3.vertex_result`。先看数字可以读 `Tree3.tree3_mod`。** 两条定理都是闭合命题，使用相同的 100 位十进制字面量。没有待证的数学前提。

这里要求嵌入逐点保持标签相等。若允许颜色按全序增大，合法序列会改变，本文没有求出该版本的末位。详见[定义对照和独立内核复验](audit/README.md)与[直接按第 1 项到第 N 项表述的定理](audit/work/WikiCheck.lean)。

[audit](audit/) 中的两份导出、复验脚本和日志保留了最初的末位证明，新增的梅森数定理可用仓库根目录的最新版源码复验。外部检查器需单独取得，版本和使用方法见[复现说明](audit/README.md)。

## 复验

工程使用 Lean 4.33.1 和标准库 `Std`，无外部包依赖。版本见 [lean-toolchain](lean-toolchain)。命令在解压后的项目根目录运行，需能调用该版本的 `lean` 和 `lake`。

使用下面的命令构建全部模块，打印快速增长层级的定理类型与公理依赖，并在空环境中重放整个导入链。

```sh
lake build
lake env lean FGH.lean
lake env leanchecker --fresh -v FGH
```

末位与梅森数的证明另有一个只导入 `Std` 的单文件版。它不含快速增长层级的新模块。以下命令分别检查单文件版和原模块。

```sh
lean Tree3Standalone.lean
lake env leanchecker --fresh -v Tree3
```

[Tree3.lean](Tree3.lean) 列出关键定理的类型与公理依赖。若增量构建只报告缓存命中，可以再执行 `lake env lean Tree3.lean` 查看输出。初版末位证明的分模块构建、内核重放和单文件检查记录见 [分模块构建日志](build.log)、[重放日志](check.log) 和 [单文件检查日志](standalone.log)。[SHA256SUMS.txt](SHA256SUMS.txt) 列出当前源码、配置、说明和历史日志的校验值。`leanchecker --fresh` 将主模块及其导入的常量在空环境里用 Lean 内核重新检查。它和编译器使用同一内核。

`#print axioms Tree3.tree3_mod` 和 `#print axioms Tree3.vertex_result` 均只报告 `propext`、`Classical.choice`、`Quot.sound`。主库证明源码没有额外公理、`sorry`、`admit` 或 `native_decide`。固定点证书使用 `decide +kernel`。对结论应同时检查定理的完整类型和公理依赖，前者能看出是否仍有显式前提。

## 命题的精确定义

- [Tree.lean](Tree3/Tree.lean) 的 `RT` 是非空有限有根树。每个点有一个 `Fin 3` 标签。孩子以列表存储，等形孩子占据不同位置。[Matches.lean](Tree3/Matches.lean) 对位置要求任意单射，允许交换分支。
- [Vertex.lean](Tree3/Vertex.lean) 的顶点是合法的孩子位置路径，空路径表示根。嵌入单射保持标签和任意两点的最近公共祖先，根可以映到非根。`V.emb_iff` 证明这与递归关系 `Emb` 等价。
- [Ancestor.lean](Tree3/Ancestor.lean) 独立定义含自身的祖先关系，证明 `lca` 的公共祖先性质与最大性。`V.emb_iff_induced` 给出第三种等价描述，目标中有非空、最近公共祖先封闭的顶点子集，其继承的有标签祖先序与源树同构。
- [Card.lean](Tree3/Card.lean) 证明顶点列举无重无漏，长度正好是 `sz`，等大小嵌入是双射。[Specification.lean](Tree3/Specification.lean) 用 `Fin n` 直接写出可达性。下标从 0 开始，第 i 项至多有 i+1 个顶点。任意 i < j 都禁止第 i 项嵌入第 j 项。`vertex_reach_iff` 将其与 [Existence.lean](Tree3/Existence.lean) 的 `Reach` 对接。
- `IsTREE3 N` 同时要求长度 N 可达，且所有可达长度至多为 N。标准数 `TREE3` 由已证明的存在性选出，`IsTREE3.unique` 保证唯一。这里计入第一项。计算中常用的下一个空位是 N+1。

## 证明结构

下表的定理名都在 `Tree3` 命名空间下。定义 T₀ = 1 和 Tₘ₊₁ = 2^Tₘ。

| 步骤 | 关键定理 | 核查位置 |
| --- | --- | --- |
| 最大值存在 | `kruskal`、`lengths_bounded`、`exists_tree3` | [Wqo](Tree3/Wqo.lean)、[Tree](Tree3/Tree.lean)、[Existence](Tree3/Existence.lean) |
| 坐标坏序列的精确界 | `Grid.upper1/2/3` 和 `Grid.lower1/2/3` | [Geometry](Tree3/Geometry.lean)、[Cover](Tree3/Cover.lean)、[Grid](Tree3/Grid.lean) |
| 二叉编码反映嵌入，复制标记互斥 | `Binary.rank_bound`、`Binary.codec_exists`、`Binary.Codec.copy_reflect` | [Rank](Tree3/Rank.lean)、[Spine](Tree3/Spine.lean)、[BinCode](Tree3/BinCode.lean) |
| 最长序列后段的限制 | `restricted_suffix`、`Restrictions.bounded` | [Visits](Tree3/Visits.lean)、[Reduction](Tree3/Reduction.lean)、[Path](Tree3/Path.lean) |
| 有界骨架和梳编码 | `Book.word_bounded`、`Book.good_code`、`Book.inside` | [Words](Tree3/Words.lean)、[WordBound](Tree3/WordBound.lean)、[WordCode](Tree3/WordCode.lean)、[Inside](Tree3/Inside.lean) |
| 保留禁形并抽取坐标 | `Measure.keep`、`Measure.score_order`、`extract_pair`、`extract_triple` | [Harvest](Tree3/Harvest.lean)、[Assign](Tree3/Assign.lean)、[Extract](Tree3/Extract.lean) |
| 从局部结论到完整末段 | `seed_of_skeleton`、`stage_of_seed`、`sparse_of_stage`、`frontier_of_sparse` | [Reduction](Tree3/Reduction.lean)、[Seed](Tree3/Seed.lean)、[Stage](Tree3/Stage.lean)、[Sparse](Tree3/Sparse.lean) |
| 至多两叉梳的最优长度 | `Comb.K_exact`、`Comb.K_shape` | [Layers](Tree3/Layers.lean)、[Compete](Tree3/Compete.lean)、[Tail](Tree3/Tail.lean) |
| 任一最大值满足 N+1 = 4Tₘ，m ≥ 110 | `shape_of_frontier`、`shape` | [Global](Tree3/Global.lean)、[Result](Tree3/Result.lean) |
| 梅森数形式及真因子 3 | `tree3_mersenne_shape`、`tree3_mersenne`、`tree3_composite` | [Mersenne](Tree3/Mersenne.lean) |
| 塔余数稳定与最终数字 | `tower_stable`、`decimal`、`tree3_mod`、`vertex_result` | [Decimal](Tree3/Decimal.lean)、[Result](Tree3/Result.lean)、[Specification](Tree3/Specification.lean) |

### 怎样消去中间前提

[Local.lean](Tree3/Local.lean) 把抽取写成两个命题 `ExtractPair` 和 `ExtractTriple`，使依赖它们的推导可以单独审查。[Extract.lean](Tree3/Extract.lean) 给出这两个命题的证明。[Result.lean](Tree3/Result.lean) 将其代入 `skeleton_of_local`、`digits_of_local`，同时给出完整的结构定理。`shape` 的最大性条件由 `tree3_spec` 提供。

关键的最优性比较是允许不同层的梳任意交错。先证明后出现的外部项足够小，可以在保持预算和坏序的条件下前移。若至多两叉的同色梳从第 k 个位置开始，且这个后缀支配所有同类替换，那么对 k ≥ 2³² 有

```text
k + 后缀长度 = 2^(T_(k−3) + 2) = 4 T_(k−2).
```

左端就是 N+1。这个等式只要求知道塔高足够大。算术部分证明所有 m ≥ 110 的 Tₘ 在模 10¹⁰⁰ 下具有同一个余数 R，再利用 4R = 10¹⁰⁰ + C + 1 和 C < 10¹⁰⁰ 得到最终结果。证明没有展开 TREE(3) 的完整十进制表示。

### 与手稿有差别的构造

本项目依照交接稿的命题和主路线重新组织了证明。以下选择在 Lean 内各自有证明。

1. [Start](Tree3/Start.lean) 用五项开头接三个星形树，从第 9 项接入两叉梳序列。[Rank](Tree3/Rank.lean) 直接用三色的分叉预算证明秩界。
2. 记录允许全部三色的 12 种至多两点小树。所用界包括每点至多 471s 个大小至少 3 的孩子、每条路径至多 27s+18 个分叉，以及记录长度至多 (1000s)^(200s)。[CombCode](Tree3/CombCode.lean) 在每个结构位旁放互补位和对应坐标，额外代价至多 7d+1。
3. 抽取用带有显式预算的递归剪枝。最多七点的见证随各个孩子的匹配一起保留，长单子段与重复组分别用 [Compress](Tree3/Compress.lean) 的压回定理处理。保留的固定部分少于 100 点，各可变份数取 100 的倍数。
4. [Counts](Tree3/Counts.lean) 和 [Moving](Tree3/Moving.lean) 在每个父点按形状统计孩子数。先比较两点形状，再比较单叶，最后比较同色单子段。[Measure](Tree3/Measure.lean) 给分叉和跨过长度阈值的段赋分，证明分数对嵌入单调。累加参数后，在第一个下降处取阈值即可排除嵌入。这允许不同父点在比较中重新配对。三参数情形只需第一参数取 1 和 0 的两片。
5. 末段计数用 [TailCount](Tree3/TailCount.lean) 的 9r² 项和 [Scale](Tree3/Scale.lean) 的 k ≥ 2³² 界。全局增长比较在自然数上完成。

## 范围与来源

本次核查针对上述三色、等标签、根可下移、保持最近公共祖先的定义。Lean 检查覆盖工程中的完整证明。手稿的每句非形式化推导、随附的经验脚本以及学术优先权不在这个结论之内。

参考稿的 SHA-256 如下，便于识别版本。这些文件无需参与构建。

| 文件 | SHA-256 |
| --- | --- |
| TREE3-Lean-handoff.md | `f4d8d0f43dee647560406c8f60a901b632cb288594ed272c14fc3466548e2acd` |
| TREE3-comb.md | `3b4aacc09a877a942b6bfd9fdcfbc75556b8731249cdea394bf9a5f44482f956` |
