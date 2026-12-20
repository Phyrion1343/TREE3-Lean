# TREE(3) 在快速增长层级中的上下界

记 $S_j=\varphi(1@\omega,j@0)$，零坐标可省略。令 $B=S_3$，$V=S_0$，$\alpha=B+V$。再令

$$
\beta=\varphi(V\cdot4+1)=\omega^{V\cdot4+1},\qquad
z_*=F_3(F_\beta(F_3(3))).
$$

这里使用普通序数运算，$V\cdot4=V+V+V+V$。一元 $\varphi$ 从 1 开始枚举加法主序数。采用下文的基本序列，得到

$$
\boxed{F_\alpha(3)<\mathrm{TREE}(3)<F_\alpha(z_*)}
$$

以及对新旧上界的严格数值比较

$$
F_\alpha(z_*) < F_\alpha(F_{\beta+1}(3)) < F_\alpha(F_{S_1}(3)).
$$

[Phi.lean](Phi.lean) 中的结论使用同一个层级。

| 定理 | 内容 |
| --- | --- |
| `Tree3.tree3_fgh_tighter` | 两侧的严格界，以及新旧上界的严格比较 |
| `Tree3.tree3_fgh_threshold` | 对每个 $z\ge z_*$ 都有 $\mathrm{TREE}(3)<F_\alpha(z)$ |
| `Tree3.vertex_fgh_tighter` | 直接使用顶点上的映射，给出最大长度及上述新界 |
| `Tree3.tree3_fgh_strong` | 对每个 $z\ge F_{S_1}(3)$ 都有 $\mathrm{TREE}(3)<F_\alpha(z)$ |
| `Tree3.tree3_fgh` 和 `Tree3.vertex_fgh` | 原来的 $F_\alpha(3)<\mathrm{TREE}(3)<F_\alpha(F_\alpha(3))$ |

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
3. [Start](Phi/Start.lean) 与 [Seed](Phi/Seed.lean) 核验前缀及跨段禁嵌入。[FGHSeed](FGHSeed.lean) 的显式序列提供起始预算。前十棵树的构造参考 [Hyp cos 的原帖](https://googology.fandom.com/wiki/User_blog:Hyp_cos/tree_function_and_TREE%283%29?oldid=234663)。后续推导使用 [ExactRecursion](ExactRecursion.lean) 和 [ExactTower](ExactTower.lean) 的精确塔高定理。最终得到 `Phi.Seed.lower`。

### 上界

1. [Rate](Phi/Rate.lean) 与 [Bag](Phi/Bag.lean) 证明禁掉一个对象后的剩余类规则，涵盖不交和、积和多重集。每次同时控制秩和描述大小。转换只要求编码可嵌入能推出原对象可嵌入。
2. [Scheme](Phi/Scheme.lean)、[Poly](Phi/Poly.lean)、[Residual](Phi/Residual.lean) 处理固定元数的递归构造子。失败的孩子被移入数据，最高变化系数严格减小。[Free](Phi/Free.lean) 由此证明自由节点加 $j$ 种终端可用秩 $S_j$ 控制。
3. [Length](Phi/Length.lean) 和 [Rows](Phi/Rows.lean) 将下降转成位置界。对低秩类与 $U_3\times R$ 交错的段，左分量失败的部分并入低秩类，右分量失败则降低 $r(R)$。当 $r(R)<V$ 时，所需的移位下标为 $B+r(R)+1$。
4. [Term](Phi/Term.lean)、[Scene](Phi/Scene.lean)、[Marker](Phi/Marker.lean)、[Deck](Phi/Deck.lean)、[Eighth](Phi/Eighth.lean) 和 [Early](Phi/Early.lean) 覆盖首项到第八项的分支。最紧的情况暂时留下 $U_3\times U_0$。[Pivot](Phi/Pivot.lean) 在第一次使用相关行时拆分，使后续右分量的秩严格低于 $V$。
5. [Prefix](Phi/Prefix.lean) 和 [Eighth](Phi/Eighth.lean) 限制第一次使用相关行之前的部分。在最紧的两个分支里，第八项都在根下带一个固定的标记子树，另带三片同色叶子，或一片异色叶子和两片同色叶子。后面每一项都必须避免容纳第八项。后一种情形下，两个大小为 4 的标记加上根已占 9 个顶点。若第九项用了两个标记，后续项便不能再有这种形状。单独出现的标记会结束这一段。因此这段若超过两项，至迟到第十项便出现一个标记加同色森林。扣除标记和根，该森林至多有 5 个顶点。
6. [ShortForest](Phi/ShortForest.lean) 分析后续不能容纳这个森林的同色森林。若禁用森林至多有 4 棵树，逐棵尝试匹配。每个已选中的分量使用秩 $V$，在某一步找不到匹配时，剩余森林所用的秩严格小于 $V$。若它有 5 棵树，大小限制迫使它们全是叶子，后续森林最多有 4 棵树。[Product](Phi/Product.lean) 在选择分量时先累加秩，最后只取一次幂。每个分支的分量秩之和至多为 $V\cdot4$，所以有限并的秩严格小于 $\beta$。[Power](Phi/Power.lean) 的 `multiple_eq` 和 `β_eq` 把这里用到的自然和、严格主项换回通常的序数加法和一元 $\varphi$。
7. [Length](Phi/Length.lean) 对秩 $r$ 只用下标 $r+4$。归纳时 $s<r$ 已保证 $s+4\le r+3$。由于 $\beta$ 是极限，这四步后继仍在 $\beta$ 以下。[Launch](Phi/Launch.lean) 用 $F_3(3)$ 支付初始开销，得到首次拆分的位置至多为 $F_\beta(F_3(3))$。再用一次 $F_3$ 支付该次拆分的开销。[Early](Phi/Early.lean) 对任意合法坏序列证明下一空位至多为 $F_\alpha(z)$，其中 $z\ge z_*$。
8. [Compare](Phi/Compare.lean) 在两个递归区间分别证明带预算的比较引理，推出 $12x+16\le y\Rightarrow F_\alpha(x)<F_\alpha(y)$。`launch` 验证 $12z_*+16\le F_{\beta+1}(3)$。`next_cover` 和 `previous_gap` 经由 $\omega^{\omega^{V+1}}$ 证明 $12F_{\beta+1}(3)+16\le F_{S_1}(3)$。这两次比较均在同一套基本序列下进行。

## 4. 复验

在仓库根目录用 Lean 4.33.1 构建。`FGH.lean` 列出要核对的 27 条定理及其公理依赖。

~~~sh
lake build
lake env lean FGH.lean
lake env leanchecker --fresh -v FGH
~~~

[Lean 输出](audit/fgh/lean.log)包含定理类型和两次空环境重放的结果。原版 `leanchecker` 与编译器共用内核。[Lean4Lean](https://github.com/leanprover/lean4lean/tree/8223d223ed98661882e95d9d6a7126df7097cd76) 使用 Lean 编写的检查器重放了含导入库在内的 117,751 个声明。日志保留这 27 个目标及最终计数。安装该检查器后可用 `lake env lean4lean --fresh -v FGH` 重放。

另可用[复验脚本](audit/fgh/replay.py)将这些目标和它们的传递依赖一起导出。需要与工程工具链匹配的 [lean4export](https://github.com/leanprover/lean4export/tree/15f6055e299ad5b89345e533cc2192f4cc00f659) 和包含三个检查器的目录，版本和获取方式见[审计说明](audit/README.md)。按本机情况替换路径。

~~~sh
python -X utf8 audit/fgh/replay.py --exporter /path/to/lean4export --bin /path/to/checkers --negative
~~~

[独立检查日志](audit/fgh/replay.log)记录了程序和导出文件的 SHA-256、目标及证明体编号、公理集合和结果。Nanoda 通过 7,536 条声明，con-ron 与 con-leche 在 `--verified` 下各接受 7,065 条。三者读取同一份导出，计数口径不同。con-ron 与 con-leche 共享设计。导出只含 `propext`、`Classical.choice`、`Quot.sound` 三项公理。反向测试在副本末尾另加声明，复用 `Tree3.tree3_fgh_tighter` 的证明体而将命题换成 `False`，三者均拒绝。脚本默认在临时目录重建导出，添加 `--keep FGH.ndjson` 可保留一份正例。
