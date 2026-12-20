# TREE(3) 在快速增长层级中的上下界

令 $S_j=\varphi(1@\omega,j@0)$，零坐标可省略。取 $V=S_0$，$B=S_3$，$\alpha=B+V$，$\kappa=V\cdot3=V+V+V$。下标采用普通序数运算。固定第 2 节的基本序列后，[相邻下标定理](Phi/Adjacent.lean) 给出

$$
\boxed{F_\alpha(F_\kappa(3))<\mathrm{TREE}(3)<F_\alpha(F_{\kappa+1}(3)).}
$$

还有一组更紧的界。两端都用 $H(x)=F_\alpha(F_\kappa(x))$，只改变传入 $H$ 的自然数。

$$
\boxed{H(5000)<\mathrm{TREE}(3)<H(F_V(F_3(3))).}
$$

## 与平方下标和先前结果的比较

记 $\gamma=\varphi(V+V)$，$\theta=\varphi(V+V+V)$。[Power](Phi/Power.lean) 中的 `block_power_eq` 把它们分别化为 $\omega^{V\cdot2}$ 和 $\omega^{V\cdot3}$。由于 $V=\omega^V$，按序数幂的运算律可分别写成 $V^2$ 和 $V^3$。Lean 使用前述一元 $\varphi$ 写法。下标满足 $\kappa+1<\gamma<\theta$。

下列每个不等号都有固定输入下的自然数比较证明。令 $z_0=F_3(F_\theta(F_\theta(3)))$，则

$$
\begin{aligned}
F_\alpha(F_{V\cdot2}(3)) &< H(3) < H(5000) < \mathrm{TREE}(3) \\
&< H(F_V(F_3(3))) < H(F_{V+1}(3)) \\
&< F_\alpha(F_{\kappa+1}(3)) < F_\alpha(F_\gamma(3)) < F_\alpha(z_0).
\end{aligned}
$$

所以 $V^2$ 作为内层函数的下标已经偏高。$F_{V+1}(3)$ 若直接传入 $F_\alpha$ 则过小，在它外面再作用一次 $F_\kappa$ 即可得到上界。

**固定输入 3 时的适用范围。** 对每个正规下标 $a\le\alpha$，若 $a>\kappa$，则 $F_\alpha(F_a(3))$ 是严格上界。若再限定 $\|a\|\le13$，则有完整的双向判别

$$
\begin{aligned}
F_\alpha(F_a(3))<\mathrm{TREE}(3)&\iff a\le\kappa,\\
\mathrm{TREE}(3)<F_\alpha(F_a(3))&\iff \kappa<a.
\end{aligned}
$$

这里 $13=1+3(3+1)$ 来自固定输入的范数预算。两个相邻下标都满足它。较小下标一侧的证明用到了这个条件。改变基本序列、输入或嵌套方式时，需要重新做比较。

| [Adjacent.lean](Phi/Adjacent.lean) 中的定理，均在 `Tree3` 命名空间 | 结论 |
| --- | --- |
| `tree3_fgh_window` 和 `vertex_fgh_window` | 同一函数 $H$ 的双边界，分别按递归和顶点嵌入表述 |
| `tree3_fgh_adjacent` | 内层下标为 $\kappa,\kappa+1$，输入都为 3 |
| `tree3_fgh_indices` 和 `tree3_fgh_refinement` | 比较下标，另行证明上面的完整数值链 |
| `tree3_fgh_triple_below` 和 `tree3_fgh_triple_above` | 每个 $x\le F_\kappa(5000)$ 都有 $F_\alpha(x)<\mathrm{TREE}(3)$，每个 $x\ge F_\kappa(F_V(F_3(3)))$ 都有反向严格不等式 |
| `tree3_fgh_boundary` 和 `tree3_fgh_above_index` | 固定输入 3 的双向判别及无范数限制的上界方向 |

### 先前的界

令 $\beta=\omega^{V\cdot4+1}$，$z_*=F_3(F_\beta(F_3(3)))$。先前的证明给出

$$
F_\alpha(z_0)<F_\alpha(F_{\theta+1}(3))
<F_\alpha(z_*)<F_\alpha(F_{\beta+1}(3))<F_\alpha(F_{S_1}(3)).
$$

| 定理 | 内容 |
| --- | --- |
| `Tree3.tree3_fgh_interval` 和 `Tree3.vertex_fgh_interval` | $F_\alpha(F_{V\cdot2}(3))<\mathrm{TREE}(3)<F_\alpha(F_{\theta+1}(3))$ |
| `Tree3.tree3_fgh_next_lower` | $F_\alpha(3)<F_\alpha(F_{V+1}(3))<F_\alpha(F_{V\cdot2}(3))<\mathrm{TREE}(3)$ |
| `Tree3.tree3_fgh_below` | 排除所有 $x\le F_{V\cdot2}(3)$ |
| `Tree3.tree3_fgh_floor` | 另一条构造排除所有 $x\le F_V^{500}(3)$，上标表示函数迭代 |
| `Tree3.tree3_fgh_exclusion` | 在 $z_*$ 中改用满足 $\|a\|\le 1+3(F_3(3)+1)$ 的正规形 $a\le V$ 时，所得外层函数值仍低于 TREE(3) |
| `Tree3.tree3_fgh_comparison` | 从 $F_\alpha(z_0)$ 到 $F_\alpha(z_*)$ 的严格比较 |
| `Tree3.tree3_fgh_tighter` | 从 $F_\alpha(z_*)$ 到 $F_\alpha(F_{S_1}(3))$ 的严格比较 |
| `Tree3.tree3_fgh` 和 `Tree3.vertex_fgh` | 原来的 $F_\alpha(3)<\mathrm{TREE}(3)<F_\alpha(F_\alpha(3))$ |

表中最后两组定理见 [Phi.lean](Phi.lean)，其余见 [Interval](Phi/Interval.lean)。

[顶点规格](Tree3/Specification.lean)要求映射单射、逐点保持标签相等并保持任意两点的最近公共祖先。允许根下移和孩子重排。第一项最多一个顶点，第 $i$ 项最多 $i$ 个顶点。上界对所有合法坏序列成立，下界构造其中一条。新上界仅在最外层使用一次 $F_\alpha$。

## 1. 下标怎么得到

本项目在 Lean 标准库中建立了一个递归序数记号系。比较和求值都在该记号系内进行。[Order](Phi/Order.lean) 证明严格序良基、传递、不可自反和三歧性。[Normal](Phi/Normal.lean) 定义正规形及按主项排序的自然和 $\#$。[Index](Phi/Index.lean) 还定义了普通加法，即删除左式末尾会被右式首项吸收的项再拼接。定理 `ordinary_shift` 证明对每个 $t\le V$，$B+t=B\mathbin{\#}t$。

**有限元 φ。** [Veblen](Phi/Veblen.lean) 在元数固定的参数列表上按字典序良基递归。对每一组参数，选择满足闭包条件的最小加法主序数。降低一个坐标时，保留之前的参数，此后的坐标可取任意小于候选值的正规形。

[Fixed](Phi/Fixed.lean) 验证这个定义满足共同不动点枚举递归。对固定的前缀 $p$，记 $E_p$ 为满足下述要求的加法主序数 $\rho$ 的集合。对每个分解 $p=(u,a,l)$ 和每个 $b<a$，要求

$$
\varphi(u,b,\rho,\underbrace{0,\ldots,0}_{|l|})=\rho.
$$

其中 $u,l$ 都是列表。`φ_enumerates` 证明 $\varphi(p,x)$ 是 $E_p$ 中严格超过所有 $\varphi(p,y)$（$y<x$）的最小元素。`φ_range` 验证恰好枚举了 $E_p$。空前缀枚举加法主序数，从 $\varphi(0)=1$ 开始。`φ_zero` 验证前导零可删。

**第 $\omega$ 坐标。** 对每个有限 $k$，令

$$
D_k(x)=\varphi(x,\underbrace{0,\ldots,0}_{k}).
$$

`φω j` 从零开始枚举所有 $D_k$ 的共同不动点。正规形文法中的常数记作 $S_j$。`common_iff` 证明一个正规形是上述共同不动点，当且仅当它等于某个 $S_j$。`φω_eq` 据此推出第 $j$ 个恰好是 $S_j$。两项相加由 `ordinary_Λ` 接到主定理的下标。

## 2. 基本序列与函数递归

固定输入的比较需要同时固定范数、极限步和后继迭代次数。这里给出全部约定。换用别的基本序列时，即使写作同一个下标，也需要另行比较。

正规形中的构造子 `op` 用来表示严格大于每个参数的主项。它与允许不动点的 $\varphi$ 分开定义。`op_minimum` 证明其值是严格大于各参数的最小加法主序数 $\rho$，还要求元数更小或同元数字典序更小、参数都小于 $\rho$ 的其他正规主项也小于 $\rho$。整个定义只用有限列表和上述良序。

* $0$ 和 $S_j$ 的大小各为 1。
* $a\mathbin{\#}b$ 的大小为两部分之和再加 1。
* 一个有 $m\ge1$ 个参数的 `op` 项的大小为 $m$ 加上各参数大小之和。除单参数外省略前导零。
* $\|t\|$ 是表示 $t$ 所需的最小大小。[Norm](Phi/Norm.lean) 证明自然和与后继的估计。`shortest` 证明即使允许在系数中使用未规范化的自然和，正规形也达到这个最小值。

对非零极限，基本序列分为三种情形。

$$
\begin{aligned}
\lambda[n]&=\max\{\eta<\lambda:\|\eta\|\le\|\lambda\|+3(n+1)\}
&& (0<\lambda\le B),\\
(B+\lambda)[n]&=B+\lambda[n] &&(0<\lambda<V),\\
\alpha[n]&=B+D_n(1).
\end{aligned}
$$

[Fund](Phi/Fund.lean) 通过有限枚举证明第一行的最大值存在。[Fixed](Phi/Fixed.lean) 的 `diag_eval` 与 [Index](Phi/Index.lean) 的 `ordinary_fs` 给出最后一行的 φ 等式。[Uniform](Phi/Uniform.lean) 的 `interval` 覆盖 $[B,\alpha]$ 的所有正规形，`full_spec` 对每个适用极限证明每项低于该极限、严格递增、共尾。

[Hierarchy](Phi/Hierarchy.lean) 和 [Uniform](Phi/Uniform.lean) 给出同一个函数的三条递归式。

$$
F_0(n)=n+1,\qquad
F_{\beta+1}(n)=F_\beta^{\,n+1}(n),\qquad
F_\lambda(n)=F_{\lambda[n]}(n).
$$

相应定理是 `f_zero`、`f_succ`、`f_lim`。层级及基本序列的定义不引用 TREE(3)。证明只在控制了较小下标的范数后比较函数值，不需要对所有下标或输入假设单调性。

## 3. 两个方向的证明

### 下界

1. [Partial](Phi/Partial.lean) 与 [Encode](Phi/Encode.lean) 用无序树编码序数。有限元项的孩子包含两个零及从高位到低位的自然部分和。若发生嵌入，统计超过每个阈值的孩子数便能恢复系数的字典序比较。`reflect` 包括根下移的情况。编码大小至多 $2^{4\|t\|^2}$。
2. [Trace](Phi/Trace.lean) 与 [Compute](Phi/Compute.lean) 以两组待求值项模拟整个递归，分别记录 $B$ 以上的偏移和 $B$ 以下的下标。每一步用一段[两叉梳](Tree3/Layers.lean)扩张下一项的大小预算。[FGHFrames](FGHFrames.lean) 与 [FGHBlocks](FGHBlocks.lean) 将状态下降转为原树之间的坏序。
3. [Start](Phi/Start.lean) 与 [Seed](Phi/Seed.lean) 核验前缀及跨段禁嵌入。[FGHSeed](FGHSeed.lean) 的显式序列提供起始预算。原有 $F_\alpha(3)$ 下界的前十棵树参考 [Hyp cos 的原帖](https://googology.fandom.com/wiki/User_blog:Hyp_cos/tree_function_and_TREE`283`29?oldid=234663)。这些下界都使用 [ExactRecursion](ExactRecursion.lean) 和 [ExactTower](ExactTower.lean) 的精确塔高定理。
4. 新构造在[第九项](Phi/Floor.lean)用了两个大小为 4 的标记。第十、十一项各有一个标记，其他孩子分别为五片叶子，以及两条两顶点链和两片叶子。在第十二项开始的第一段，除标记外留三个叶子和一棵可变的单色树。这一段有 262,140 项。之后只用至多三个额外孩子，因此前段的树不能嵌入后段。
5. [Plain](Phi/Plain.lean) 用两份相同的单色序数编码和一棵变化的梳形树模拟 $F_V$。内层的每一步先付清编码大小，再用梳形树序列积累下一步的预算。[Ladder](Phi/Ladder.lean) 在外面放两条等长的链并逐段缩短它们。较早的两条链至多有一条能放进后段的可变位置，因此前段不能嵌入后段。由此得到 $F_V$ 的 500 轮迭代界。
6. [Stack](Phi/Stack.lean) 把分隔各段的两条链换成两个相同的序数编码 $C(u)$。当 $u$ 严格下降时，两份旧编码都不能嵌入新编码，仍然只有一个可变位置。[Twice](Phi/Twice.lean) 的 `downV` 证明在 $V+a$ 的极限步，基本序列落在 $V+b$，其中 $b<a\le V$，且 $\|b\|\le\|a\|+2+3(x+1)$。`runV` 由此逐步模拟 $F_{V+a}$，偏移为零时调用单色模拟。起始编码 $C(D_{20}(1))$ 至多占 200 个顶点。
7. [Triple](Phi/Triple.lean) 让三个位置分别记录 $a,b,c<V$。记 $P(u,v)$ 为有两个孩子 $u,v$ 的单色树，取 $A=C(a)$，$D=P(A,C(b))$，$E=P(D,C(c))$。根下除标记外的三个孩子依次为 $A,D,\operatorname{box}(E,y)$，其中 $\operatorname{box}(E,y)$ 的孩子是 $E,E,y$。三个位置都含有 $A$，所以若发生嵌入，目标的第一个位置也必须容得下它。首计数器相等时消去相同的孩子，再对后两个位置重复计数。`separates` 由此排除向字典序更小的三元组嵌入。若三元组完全相同，嵌入会迫使梳形树 $y$ 嵌入对应的目标。
8. [Offsets](Phi/Offsets.lean) 的 `reduce` 对 $V\cdot j+a$ 的极限步直接使用第 2 节规定的最大值。对 $0<a\le V$ 为极限的情形，得到偏移 $b<a$，满足 $\|b\|\le\|a\|+\|V\cdot j\|+1+3(x+1)$。`climb` 统一处理 $j=0,1,2$ 三层递归，偏移归零时转入下一层。每次下降用一段梳形树坏序列支付下一步的顶点数开销。
9. 对 $x\le5000$，初始计数器取 $D_{6+3(x+1)}(1),0,0$。`diag_size` 给出 $C(D_n(1))$ 的线性大小界 $4n+20$，初始树除梳形树以外的开销至多 $240+48x$。第 4 步留下的预算足以启动模拟。最后对每个 $y\le F_\kappa(x)$，构造继续展开 $F_\alpha(y)$ 的计算，得到严格长于该值的坏序列。5000 是已核验的可用输入，证明没有求出最大可用输入。

### 上界

1. [Rate](Phi/Rate.lean) 与 [Bag](Phi/Bag.lean) 证明禁掉一个对象后的剩余类规则，涵盖不交和、积和多重集。每次同时控制秩和描述大小。转换只要求编码可嵌入能推出原对象可嵌入。
2. [Scheme](Phi/Scheme.lean)、[Poly](Phi/Poly.lean)、[Residual](Phi/Residual.lean) 处理固定元数的递归构造子。失败的孩子被移入数据，最高变化系数严格减小。[Free](Phi/Free.lean) 由此证明自由节点加 $j$ 种终端可用秩 $S_j$ 控制。
3. [Length](Phi/Length.lean) 和 [Rows](Phi/Rows.lean) 将下降转成位置界。对低秩类与 $U_3\times R$ 交错的段，左分量失败的部分并入低秩类，右分量失败则降低 $r(R)$。当 $r(R)<V$ 时，所需的移位下标为 $B+r(R)+1$。
4. [Term](Phi/Term.lean)、[Scene](Phi/Scene.lean)、[Marker](Phi/Marker.lean)、[Deck](Phi/Deck.lean)、[Eighth](Phi/Eighth.lean) 和 [Early](Phi/Early.lean) 覆盖首项到第八项的分支。最紧的情况暂时留下 $U_3\times U_0$。[Pivot](Phi/Pivot.lean) 在第一次使用相关行时拆分，使后续右分量的秩严格低于 $V$。
5. [Prefix](Phi/Prefix.lean) 和 [Eighth](Phi/Eighth.lean) 处理首次拆分前的前缀。设固定标记大小为 4。根与两个标记已经占 9 个顶点。若第九项采用双标记，后面便不再允许双标记。在等待第一次出现至多三个额外同色孩子的过程中，若先出现五个这样的孩子，它们只能是五片叶子，从而使后续额外孩子数至多为四。
6. [Prefix](Phi/Prefix.lean) 的 `pair_forced` 和 `four_length` 细分了四个同色孩子的情形。到第十一项，四棵树总共至多占 6 个顶点。若其中没有三片叶子，就恰好是两条两顶点链和两片叶子。这一情形只能出现在第十一项，先前的五叶子项已排除更多孩子。下一项若还在同一分支，就不能再有两条可匹配的链，因而至少有三片叶子。一旦出现三片叶子和一棵树 $t$，后续四个以上同色孩子的每一个都必须避开 $t$。第九项为单标记加四片叶子的情况另行处理。`low_tail` 将剩余类的秩压到 $V$ 以下。
7. 第一次出现至多三棵树的同色森林后，每个后来的同类森林都必须避开它。[ShortForest](Phi/ShortForest.lean) 和 [Product](Phi/Product.lean) 对每个分支先累加分量秩，最后只取一次幂。匹配失败时，有一个分量的秩严格小于 $V$，因而这一段的秩严格小于 $\theta=\omega^\kappa$。
8. [Descent](Phi/Descent.lean) 的 `Rate.log_length` 是上界下降的关键。对一个非主项的极限正规形 $a>3$，秩小于 `op [a]` 的受控下降可用 $F_a$ 估计。这里 $a=\kappa$，所需的初始预算由 `Rate.log_length` 中的不等式 $16(w+i+1)\le x$ 给出，其中 $w$ 是描述大小上界，$i$ 是起始位置。把秩写成按降序排列的主项列表。若主项 $p$ 的正规形为 `op [b]`，取 $\ell(p)=b+1$，其他主项取 $\ell(p)=p$。`strict` 验证这个变换在主项上严格保序。由右至左为每项分配 $F_{\ell(p)+4}$。当一项被若干较小项替代时，`idx_close` 将新下标控制在 $\ell(p)+3$ 以内，范数预算保证一次后继展开有足够多的迭代。相同的左侧前缀复用原来的中间值。这一步只对 $F_3$ 使用输入单调性。
9. [Launch](Phi/Launch.lean) 设 $w_0=10^6(\operatorname{overhead}(20)+2^{100})$，第一段的位置界是 $r=F_V(w_0)$，第二段是 $p=F_\kappa(F_3(r))$。[Early](Phi/Early.lean) 证明每个 $z\ge F_3(p)$ 都满足 $\mathrm{TREE}(3)<F_\alpha(z)$。`limit_room` 对这里的两个极限下标 $a=V,\kappa$ 给出 $x\ge3,\ y\ge32x+32$ 时 $32F_3(F_a(x))+32\le F_a(y)$。由 $32w_0+32\le F_3(3)$ 连用两次，就能把 $z$ 取成 $F_\kappa(F_V(F_3(3)))$。
10. [Compare](Phi/Compare.lean) 推出 $12x+16\le y\Rightarrow F_\alpha(x)<F_\alpha(y)$。[Adjacent](Phi/Adjacent.lean) 结合 `limit_room`、`index_gap` 和相应的范数估计，把新旧界连成严格不等式链。每次比较都核对了实际输入。

## 4. 复验

在仓库根目录用 Lean 4.33.1 构建。`FGH.lean` 列出要核对的 50 条定理及其公理依赖。

~~~sh
lake build
lake env lean FGH.lean
lake env leanchecker --fresh -v FGH
~~~

[Lean 输出](audit/fgh/lean.log)包含定理类型和两次空环境重放的结果。原版 `leanchecker` 与编译器共用内核。[Lean4Lean](https://github.com/leanprover/lean4lean/tree/8223d223ed98661882e95d9d6a7126df7097cd76) 使用 Lean 编写的检查器重放了含导入库在内的 118,315 个声明。日志保留这 50 个目标及最终计数。安装该检查器后可用 `lake env lean4lean --fresh -v FGH` 重放。

另可用[复验脚本](audit/fgh/replay.py)将这些目标和它们的传递依赖一起导出。需要与工程工具链匹配的 [lean4export](https://github.com/leanprover/lean4export/tree/15f6055e299ad5b89345e533cc2192f4cc00f659) 和包含三个检查器的目录，版本和获取方式见[审计说明](audit/README.md)。按本机情况替换路径。

~~~sh
python -X utf8 audit/fgh/replay.py --exporter /path/to/lean4export --bin /path/to/checkers --negative
~~~

[独立检查日志](audit/fgh/replay.log)记录了程序和导出文件的 SHA-256、目标及证明体编号、公理集合和结果。Nanoda 通过 8,065 条声明，con-ron 与 con-leche 在 `--verified` 下各接受 7,587 条。三者读取同一份导出，计数口径不同。con-ron 与 con-leche 共享设计。导出只含 `propext`、`Classical.choice`、`Quot.sound` 三项公理。反向测试在副本末尾另加声明，复用 `Tree3.tree3_fgh_window` 的证明体而将命题换成 `False`，三者均拒绝。脚本默认在临时目录重建导出，添加 `--keep FGH.ndjson` 可保留一份正例。
