# TREE(3) 末 100 位的独立复验与定义核对

**结论**　采用三种标签、嵌入时逐点保持标签相等的标准大写 TREE 定义，复验通过。没有发现影响结论的额外数学假设。对这一版本，最大长度 N 满足

```text
N mod 10^100 =
7690275548760900376071959421557083648485131366514498280582114787490400639413352394460301413731794943
```

**适用范围**　英文 Wikipedia 图注另给出颜色的全序。若允许标签沿该全序增大，合法序列会改变。这里没有求出全序版本的末位，也没有证明两种最大长度不同。下文区分了网页文字的解释、Lean 里的数学定理和检查器实际接受的证明。

## 1　逐项对照原文

| 来源 | 核对结果 |
| --- | --- |
| [Googology Wiki · TREE sequence，修订 517873](https://googology.fandom.com/wiki/TREE_sequence?oldid=517873#Definition) | 经站点的 [MediaWiki API](https://googology.fandom.com/api.php?action=query&format=json&prop=revisions&rvprop=ids%7Ctimestamp%7Ccontent&rvslots=main&revids=517873) 读取 Definition 中大写 TREE[n]。从第 1 项开始，第 i 棵至多 i 个顶点，禁止任意早项以保持下确界和标签的方式嵌入晚项，取最大长度。按标签逐点相等理解，与本证明一致。小写弱树函数的规模限制不同。 |
| [Friedman 2006 年 3 月 28 日的定义，TREE[k] 段落](https://fomarchive.ugent.be/2006-March/010279.html) | 使用来自 k 元集合的标签，要求保持下确界和标签，长度取最长合法序列的项数。这里引用的是定义。 |
| [MathWorld · TREE Function](https://mathworld.wolfram.com/TREEFunction.html) | 明确要求有限、非空、无序的有根树。顶点映射单射、标签严格相等、保持祖先偏序中的交。根的像可以位于目标树内部。逐项符合。 |
| [英文 Wikipedia · Statement 和 TREE function，修订 1392521013](https://en.wikipedia.org/w/index.php?title=Kruskal%27s_tree_theorem&oldid=1392521013#TREE_function) | 一般嵌入用标签序 ≤ₓ、后代保持、不同直接孩子的像落入不同分支。TREE 正文给定 n 个标签，没有在该句指定标签之间的关系。取离散偏序即相等时完全等价。图注给出 blue < red < green，若按这个全序允许标签变大，嵌入关系有别。 |
| [中文 Wikipedia · 克魯斯卡爾樹定理](https://zh.wikipedia.org/wiki/克魯斯卡爾樹定理) | 一般定义同样引入标签偏序。TREE 段写从 n 种不同标签中取值，明确了规模、比较方向和最长长度，未单独给三种颜色规定比较规则。离散序解释与本证明一致。 |

这些网页只用来核定题意。数字来自下面的形式化证明。

### 会改变问题的最小例子

第 1 项为单个蓝点，第 2 项为单个红点。两棵树都满足顶点预算。唯一的顶点映射是单射，也保持下确界。若标签必须相同，蓝点无法嵌入红点，序列合法。若蓝 ≤ 红，映射满足标签条件，序列非法。

[两种关系和两项序列的证明](work/WikiCheck.lean) 见 `labels_differ`、`two_positions`。由于标签相等蕴涵小于等于，任何在全序下合法的序列在离散序下也合法。定理 `ordered_bound` 因而给出了全序版的上界。嵌入关系不同本身不足以判定最大值或末位是否不同。

## 2　如何排除树的表示、嵌入和计数上的偏差

建议先读 [WikiCheck.lean](work/WikiCheck.lean) 的 `Admissible` 和 `one_based_result`。它们直接使用位置 1 ≤ i ≤ N、自然数的 `Nat.mod` 与 `Nat.pow`。结论断言存在长度 N 的合法序列，每个合法长度 n 都满足 n ≤ N，且 N 有上述余数。定理没有外加前提。逻辑变量 N 是序列的项数，包含第 1 棵树。

| 易出错处 | 本次新增的核对 |
| --- | --- |
| 树的全集 | [WikiOrder.lean](work/WikiOrder.lean) 的 `Rooted` 从任意顶点类型和祖先偏序出发。要求存在根作为最小元，每个顶点的祖先成链。顶点列表无重复且覆盖所有顶点，只用来计数。标签是任意函数到 `Fin 3`，允许重复，无须每棵树用齐三色。没有分叉数、高度或形状上限。 |
| 是否漏掉某种树 | [WikiRepresent.lean](work/WikiRepresent.lean) 的 `fromRT`、`representAt`、`represent` 给出双向表示。反向按直接孩子递归分解，证明任意这种有限树都和原编码的某棵树保标签、保祖先序同构。 `Iso.length` 证明计数相同。相同子树出现在不同孩子位置时保留为不同顶点。 |
| 下确界有没有被预设 | `exists_inf` 从有限性、根和祖先成链推出每对顶点有最大公共祖先。 `inf_lca` 和 `unique` 确定它恰好是原先的最近公共祖先。 |
| 嵌入是否过强或过弱 | `Rooted.wiki_iff` 对任意标签比较规则证明“保后代且不同孩子进入不同分支”等价于“保全部二元下确界”。两边都要求单射。 `embedding_iff` 把离散标签规则连接到原来的递归嵌入 `Tree3.Emb`。允许将边拉长成路径、将根映到内部，且无须保持兄弟顺序。 |
| 编号和极值 | `attain_iff`、`wiki_reach`、`index_iff`、`one_based_iff` 对**每个**自然数 n 证明可达性双向等价。 `maximum_iff` 核对最大值。 `one_based_result` 按网页编号重新陈述并证明完整答案。 |
| 隐含的数学前提 | 原证明有带前提的中间定理，例如 `Tree3.shape` 需要最大性。 `Tree3.tree3_spec` 提供最大性，且最大值存在性已在原项目内证明。主定理没有把最大性、Kruskal 定理、塔高或十进制数证书当作外来假设。 |

[底层表达式](evidence/terms.log) 直接读取导出文件中的变量索引，显示隐式参数并用作用域深度区分同名变量。可以核对 `Child` 两个端点、从早项指向晚项的映射、逐点相等以及最终数字。Nanoda 的简写输出有时将两个绑定变量显示成相同的自动生成名称，显示的下划线也会略去证明体。检查采用包含真实证明体的导出文件。

## 3　独立复验

原单文件的 SHA-256 为 `669c16dff8593b470bd66a60d6f0c559a89cd7582cc4d07d8c0671cced1e5b6d`。[源码核对日志](evidence/source.log) 确认原工程的 79 项散列全部匹配。剥离模块导入和单文件包装后，70 个子模块和入口模块的正文全部吻合。新增审计文件独立放在本目录，原工程未改动。

| 检查路径 | 原证明 | 含新定义及等价证明 |
| --- | --- | --- |
| Lean 4.33.1 | [通过](evidence/lean-433.log) | [通过](evidence/WikiCheck.log) |
| [Lean4Lean](https://github.com/digama0/lean4lean/tree/8223d223ed98661882e95d9d6a7126df7097cd76) 全新环境重放 | [115,714 条](evidence/lean4lean-fresh.log) | [115,817 条](evidence/lean4lean-wiki.log) |
| [Nanoda](https://github.com/ammkrn/nanoda_lib) 0.4.19，Rust | [5,786 条](evidence/nanoda.log) | [5,895 条](evidence/nanoda-wiki.log) |
| [con-ron](https://github.com/leanprover/con-ron)，Rust，`--verified` | [5,381 条](evidence/con-ron.log) | [5,484 条](evidence/con-ron-wiki.log) |
| [con-leche](https://github.com/leanprover/con-leche)，`--verified` | [5,381 条](evidence/con-leche.log) | [5,484 条](evidence/con-leche-wiki.log) |

表内正例退出码均为 0。Lean4Lean 重放包含导入库的环境，其实现源自 Lean 的 C++ 内核。后三项读取指定目标及依赖的同一份 NDJSON，各自的声明计数口径不同。con-ron 移植自 con-leche，二者有共同设计。这里把 Nanoda 和 con-ron 的 Rust 检查作为独立于原 Lean 内核的关键复验。

**公理核对**　[原目标导出检查](evidence/inspect.log) 与 [新目标导出检查](evidence/inspect-wiki.log) 都只含 `propext`、`Classical.choice`、`Quot.sound`。没有自设公理，没有引用 `sorryAx`、`Lean.trustCompiler`、`Lean.ofReduceBool`、`Lean.ofReduceNat`。Nanoda 设置了相同的三项公理白名单。全库重放日志中会出现某些未用公理的声明，实际定理的依赖由导出集合和 `#print axioms` 交叉核定。

**反向测试**　在原导出文件的完整副本末尾追加一条测试定理，复用 `Tree3.tree3_mod` 的原证明项，只把结论中的余数末位由 3 改为 4。[con-ron](evidence/con-ron-wrong.log) 和 [con-leche](evidence/con-leche-wrong.log) 均明确指出 `WrongLastDigit` 类型不匹配，退出码 1。[Nanoda](evidence/nanoda-wrong.log) 的定义相等检查断言失败，退出码 101。三次均为预期拒绝，正例文件未变。

**独立算术抽查**　原证明得到 N + 1 = 4Tₘ，T₀ = 1，Tₖ₊₁ = 2^Tₖ，且 m ≥ 110。另用 Python 将模数分解为 2¹⁰⁰ 与 5¹⁰⁰，独立递归计算 m 为 110、111、200 时的余数，三次吻合。对所有 m ≥ 110 的稳定性由 Lean 的 `tower_stable` 证明。抽查和全新构建结果见 [rebuild.log](evidence/rebuild.log)，两份导出均逐字节复现。

**可信范围**　检查器核验的是形式命题及其证明项。各路径仍涉及编译器、导出器或加载器、检查器实现和硬件，网页文字如何对应数学定义也需要判断。完整裸命题、独立树模型、双向等价证明、底层表达式和反向测试让这些环节可查。

## 4　复现

压缩包包含源码、两个正例导出、日志和脚本。外部可执行文件另取自 [Lean 4.35.0 官方发行版](https://github.com/leanprover/lean4/releases/tag/v4.35.0)，可见[该版本的外部检查器说明](https://lean-lang.org/doc/reference/latest/releases/v4.35.0/)。复验时使用的 `audit/tools` 目录未上传，日志中的本机路径已略去。本次下载的 Windows tar.zst 的 SHA-256 为 `893fde3f52b48c647e3edcf33844cbb61f8ef70fcd88e0536bfc83f29844081e`。3 个可执行文件的散列在 [rebuild.log](evidence/rebuild.log) 开头。

只需复验导出证明时，在 `work` 目录执行以下命令。将示例路径改成存放 `nanoda_bin`、`con-ron`、`con-leche` 三个程序的目录。若把三个程序放在 `audit/tools` 下，可省略 `--bin`。Python 脚本使用标准库，在临时目录生成并检查错位副本。

```powershell
python replay.py --bin D:/lean-4.35.0-windows/bin
```

只看含新定义的正例，也可直接在 `work` 下运行下列命令。若程序未加入 PATH，需指定完整路径。

```powershell
nanoda_bin nanoda-wiki.json
con-ron --verified --jobs=4 WikiCheck.ndjson
con-leche --verified --jobs=4 WikiCheck.ndjson
python check_export.py WikiCheck.ndjson --wiki
python read_terms.py
```

从源码开始时，使用 Lean 4.33.1，提交 `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`。以同一工具链构建 [lean4export](https://github.com/leanprover/lean4export/tree/15f6055e299ad5b89345e533cc2192f4cc00f659) 及可选的 Lean4Lean。原仓库分别标记 4.33.0 和 4.33.0-rc2，本次均用 4.33.1 编译。Lean4Lean 的 [Batteries](https://github.com/leanprover-community/batteries/tree/76e1c118b0700b4ceafe99532e887d6431625e1a) 改用该提交的本地路径，其检查器源码未改。

```powershell
$env:LEAN_PATH = (Get-Location).Path
lean -o Tree3Standalone.olean Tree3Standalone.lean
lean -o WikiOrder.olean WikiOrder.lean
lean -o WikiRepresent.olean WikiRepresent.lean
lean -o WikiCheck.olean WikiCheck.lean
lean4lean --fresh -v WikiCheck
```

[replay.py](work/replay.py) 提供全新构建、导出与复验模式。保持 4.33.1 的 lean 在 PATH 首位，再按本机位置指定导出器和检查器。导出目标由 [check_export.py](work/check_export.py) 中的 ORIGINAL 和 ADDITIONAL 明列。可选参数 `--lean4lean` 后跟该检查器的路径。若有原始多模块工程，还可运行 `python check_source.py 原工程目录` 对照其校验清单和单文件正文。

```powershell
python replay.py --rebuild --exporter D:/tools/lean4export.exe --bin D:/lean-4.35.0-windows/bin
```

