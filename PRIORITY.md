# 逐项查新及优先权边界

核查日期为北京时间 2026 年 12 月 13 日。以下比较以可定位的论文、公开报告、预印本和代码版本为准。这里的“新增”只相对于明确列出的来源。数学问题、证明方法、形式化实现和优先权是四个不同问题。

## 一、问题出处与定义

1. [Gyárfás、Pálvölgyi、Patkós、Wales](https://arxiv.org/abs/1903.04380) 于 2019 年 3 月 11 日提交三角形情形。[Feffer、Fu、Yan](https://arxiv.org/abs/1910.13623) 于 2019 年 10 月 30 日提交改进。Yan 的[单作者预印本](https://arxiv.org/abs/2303.10748)于 2023 年 3 月 19 日提交，9 月 12 日撤回并入双作者稿。本研究不把撤回稿当成有效证明来源。
2. 本次找到的明确问法可追溯到 [Jun Yan 的 Warwick 讲义，第 30–31 页](https://warwick.ac.uk/fac/sci/maths/people/staff/yan/distribution_of_colours_in_rainbow_h-free_colourings.pdf#page=31)。封面署期 2023 年 5 月 19 日。讲义从连通图引入，末页追问所有退化度二图的增长阶。署期不确定文件最早的上网时刻。
3. [Wu、Yan 的提交记录](https://arxiv.org/abs/2309.05606)为 2023 年 9 月 11 日 16:41 UTC。[v1 文章第 1–2 页](https://arxiv.org/pdf/2309.05606v1#page=2)的定义 1.3 和问题 1.5 对一般简单图提问。固定 $H,k$ 后，取最小 $N$，全称量化所有 $n\ge N$ 及所有和正确的有序非负配额，再存在一个恰配的回避染色。只要求普通子图。引理 1.4 给子图单调性。定理 1.7–1.9 给森林、高退化度及退化度二的一般结论。推论 3.2 在[第 5 页](https://arxiv.org/pdf/2309.05606v1#page=5)给一般线性下界。未在这些材料里发现原作者单独提出“含三角形的缺一边图”或本文的三个检验。本文把它们作为母题的具体子问题。

## 二、最近的同题先例

本节涉及的 QingCaiA 公开提交均按链接中固定的版本比较，日期用北京时间。源文件复用范围比比较范围窄，具体见[来源和许可](NOTICE.md)及[逐文件比对](verification/upstream.tsv)。

| 本文结果 | 最近的已有结果 | 可以沿用的部分与需要补的步骤 |
|---|---|---|
| 最后若干列的精确实现，论文 §2 | [嵌套标记，2026-12-13](https://github.com/QingCaiA/rainbow-cone-obstruction/tree/e19cdb01e460b471b49c12adf6e275c7af6a5a81)、[有序行分配](https://github.com/QingCaiA/rainbow-quota-separations/tree/6eb414e5caa0d1c5fb2df77e5ce1b7cbe0cc10ae) | 等成本行、互补内部星、两色拆账、排序和 $2k$ 起点都是旧输入。旧构造把第二色放在开头，按行嵌套，允许未标记列排在多个标记列后面。逐行反转本身很简单。关键增量是固定列内顺序后，能把所有标记排在所有未标记者之后，进而控制各个顶点的可选父点 |
| 缺口一的形状、逆向和检验层面充要条件，论文 §§3–4 | [无三角形分界及一般缺口预算，2026-12-13](https://github.com/QingCaiA/rainbow-defect/tree/b2be428c3744b266f1b0236a9518311f728040b3)，特别是 [Clearing](https://github.com/QingCaiA/rainbow-defect/blob/b2be428c3744b266f1b0236a9518311f728040b3/Rainbow/Clearing.lean) | 原论证依赖末三点至多两边。含三角形后，该理由失效。至多两标记的计数原已给出。新证取最后满点，得到两根都在余图之后，最后一个余点最多支付一次。取等强制根相邻、余点受支配，并将第二根的缺标状态从共同邻点向整个分支传递。反向由两段森林剥点次序构造。这个充要性只属于次序检验 |
| 最小起点的双向判定与割边 | 同一公开版本的 [ForcePairs](https://github.com/QingCaiA/rainbow-defect/blob/b2be428c3744b266f1b0236a9518311f728040b3/Rainbow/ForcePairs.lean)、[单根树锥](https://github.com/QingCaiA/rainbow-cone-trees/tree/5447fd8bfdf435a73db15936f04dc81cf409de5e) | 两根开邻域不交时的 $23/22$、精确配额的层次、含环上界及线性下界全部已有。单根可添加孤立点，也可沿用单根法。含割边时饱和上界和旧缺口预算足以证明，无须末段法。新增双向结果的重点是无指定分离时的线性必要性 |
| 严格最大邻点，论文 §5 | [饱和子图的全邻点](https://github.com/QingCaiA/rainbow-cone-obstruction/tree/e19cdb01e460b471b49c12adf6e275c7af6a5a81)、[固定标记预算](https://github.com/QingCaiA/rainbow-joint-realizations/blob/a052d9db4632a69c561ffe34d10a9b26396a5f16/Rainbow/Deficit.lean)，均为 2026-12-13 | 旧归纳已保留最早行的标记目标。旧结论不比较该目标和块外邻点。末段性质使所有非中心点在母图闭邻域的严格最大点都必须是所选中心。相交密块若要在同一非中心点选两个中心，就有矛盾。母图不需要密度 |
| 两块分类与反例 A、B、C，论文 §§5、7 | [共同次序与联合检验，2026-12-13](https://github.com/QingCaiA/rainbow-joint-realizations/tree/a052d9db4632a69c561ffe34d10a9b26396a5f16)、[书脊端点粘合](https://github.com/QingCaiA/rainbow-book-gluing/tree/25b90c5021e0eb97e23fdc9f39512eaf35f11d05) | 同一配额独立实现、Slot、$8k$ 和饱和块有唯一假点都是旧结果或其直接推论。B 的线性可由此得出。A 通过旧联合检验，需新方法排除。两种限制合用时，只余一个明确的混合角色。旧书图结论允许两书脊端点相粘，不能直接替换成任意非中心点。C 只验证尚有两种检验与现有充分条件之间的空隙 |

## 三、其他公开图族的核对

* 2026 年 12 月 12 日的[含环伪森林](https://github.com/QingCaiA/rainbow-cycle-budgets/tree/f1f600d2068642ab07b578e3c26c176befe33749)、[早期风车](https://github.com/QingCaiA/rainbow-windmill-budgets/tree/45f0090aa2c9331c2f289942dd245c82855d8043)、[一般风车](https://github.com/QingCaiA/rainbow-friendship-order/tree/706e1e1bccb0d3ab5ae3b02979e114d9d438e67c)，以及 13 日的[书图](https://github.com/QingCaiA/rainbow-book-quotas/tree/63770dba3aa99f14d206d3d3ae99503dfb4b5ed1)已有强于单纯超线性的结论。删一点消环的旧例与单根充分条件相容。
* 12 日的[退化度二分离](https://github.com/QingCaiA/rainbow-degeneracy-two/tree/a07deded2c46a91e369bf4df8b7b286421236b9c)、[九点划分障碍](https://github.com/QingCaiA/split-obstructions/tree/dba6fbaf930cb03f786b8169257bb1891f3916f7)，以及 13 日的[强化划分的分离](https://github.com/QingCaiA/rainbow-quota-separations/tree/6eb414e5caa0d1c5fb2df77e5ce1b7cbe0cc10ae)已表明粗划分不足。这里的新九点图 A 有十四边，得到比通过粗划分更强的通过证明。没有声称最小。
* [三角形树](https://github.com/QingCaiA/rainbow-triangle-trees/tree/154a10f63f0315b2ee85d79184d6afc6b8335e7e)、[树锥](https://github.com/QingCaiA/rainbow-cone-trees/tree/5447fd8bfdf435a73db15936f04dc81cf409de5e)与 [2-树](https://github.com/QingCaiA/rainbow-two-tree-orders/tree/50e6d74f98c8a4d3db984a2d5ae6671891903315)研究了满边数下的更精细幂次，含 $k^{5/4}$ 与 $k^{4/3}$。满边数时的全邻点限制不依赖新法，本文只将它扩为闭邻域比较和相交限制。
* [完全二部图](https://github.com/QingCaiA/rainbow-biclique-quotas/tree/29be077db100d260a7fe0ee16b21e1c094341501)、[多路径完整分界](https://github.com/QingCaiA/rainbow-theta-order/tree/db0d63bd24b1065ad6c1060d54777413e96e02c4)、[有根路径转移](https://github.com/QingCaiA/rainbow-path-transfer/tree/34757c4be5f19607a01bd9df0a77bd94a26bc66a)的两极、距离和邻接条件各有不同。本文检查的是存在某个反馈点对，不能把输入图中预先选定的一对极点直接当作唯一候选。
* [仙人掌](https://github.com/QingCaiA/rainbow-cactus-order/tree/6e25c994b5a5d3b9dc554a45c0556e3dd7b4a233)、[七点三角形链](https://github.com/QingCaiA/rainbow-cactus-chains/tree/c63e5d4c37aa4b33aa83ae88769b9818a56e77d0)、[环链](https://github.com/QingCaiA/rainbow-cycle-corridors/tree/ca5cbb778cd7c2cc741b6fe204103fc8d966ec11)、[多级覆盖](https://github.com/QingCaiA/quota-staircases/tree/6a5905791a0aa7bbe87cc65040032f61ff816db0)提供对数修正的例族。本研究不预设全部可能增长阶。七点九边链低于本次十边的密度门槛。
* [固定列与七标签](https://github.com/QingCaiA/rainbow-quota-obstructions/tree/4ba894334073863bfe1d67983500446f28618f86)、[矩形强迫](https://github.com/QingCaiA/rainbow-rectangle-forcing/tree/fb01d80b9f96a39d7b8598a333d893428f4b7fbe)、[团细分](https://github.com/QingCaiA/rainbow-clique-subdivisions/tree/eb2b867ae4748f3f492f00cb0a43c9bb68e7aee9)和[五点细分分界](https://github.com/QingCaiA/rainbow-forest-subdivisions/tree/a60553a2f1ffa507e20d0d59b7fab01b29cf9623)给出不同的细分图结构结论。共同次序前作的三重支撑反例、五标签锐性图、挂私有三角形分离及不同短路的共点角色冲突约束仍然适用。本研究不要求各实现共享同一组标签，不从通过任何模板推出超线性。

## 四、邻近术语、外部结果和形式化

* [Ehrenborg、van Willigenburg，2007 年 6 月 20 日](https://arxiv.org/abs/0706.2918)的 Ferrers 图和[Streinu、Theran，2007 年 3 月 31 日](https://arxiv.org/abs/0704.0002)的稀疏分解提供相关的嵌套与计数背景。初段与末段之间的反射、森林剥点、饱和计数均是基础工具。这里比较的是保持内部星顺序和完整逐色直方图的同时改变标记位置，进而获得跨越多个稠密块的严格不等式。
* [Borowiecki、Drgas-Burchardt、Sidorowicz，2014 年 11 月 6 日](https://doi.org/10.1016/j.tcs.2014.08.016)研究退化度二图的反馈顶点集大小和求解算法。允许一般反馈点集，与本文的相邻双根、分支条件及配额全称量词不同。反馈顶点集与去环问题本身是已有概念。
* [Cao、Lu、Zhang，2026 年 8 月 5 日提交，8 月 20 日修订](https://arxiv.org/abs/2608.04845)研究随机图上的彩虹禁图染色计数与熵转移。在完全图上逐一实现所有指定配额是另一种量词。不能把典型染色或总数的结论用作本题的存在证明。
* [Google DeepMind 公开形式化，固定版本 07aeb63](https://github.com/google-deepmind/formal-papers-2023/tree/07aeb63067d9f2b6e2e31b0f56f66747f4ec7bfc/arxiv/2309.05606)已有[原题阈值定义](https://github.com/google-deepmind/formal-papers-2023/blob/07aeb63067d9f2b6e2e31b0f56f66747f4ec7bfc/arxiv/2309.05606/Papers/arxiv_2309_05606/Defs.lean#L317)和[退化度二一般界](https://github.com/google-deepmind/formal-papers-2023/blob/07aeb63067d9f2b6e2e31b0f56f66747f4ec7bfc/arxiv/2309.05606/Papers/arxiv_2309_05606/DegeneracyTwo.lean#L1408)。本次通过官方接口直接读源码作对照。该项目用扩展自然数编码可能无穷的阈值。本库对相应类别证明合格起点存在，并对实际最小元给出界。未导入其代码，也未声称两个软件接口已形式地等同。

## 五、检索记录与限制

先核实题名、作者、日期和问题量词，证明成形后按每项结论复查。查阅了[作者论文目录](https://warwick.ac.uk/fac/sci/maths/people/staff/yan/)、原文、公开报告、arXiv 论文检索、一般网页、引文数据库和公开 GitHub 版本。检索式组合包括下列方向。

* 原题英文全名、2309.05606、rainbow H-free / rainbow-free edge colourings、prescribed class sizes / colour distribution sequence、Gallai、linear threshold、2-degenerate、2-trees、fan、books，以及中文“彩虹禁图”“退化度”“配额”“颜色分布”。
* feedback vertex set / decycling set、adjacent feedback pair、deletion of edge endpoints、triangle cut、common neighbour、connected feedback vertex set、final segment、nested neighbourhood、sparsity、forest、cone 等结构术语，与原题词交叉搜索。多次命中一般删点或随机图计数，需要单独区分。
* [OpenAlex 原题记录](https://openalex.org/W4386655748)本次的被引数字段为 0。其引文列表与 Semantic Scholar 的引用查询返回 HTTP 429。Crossref 以原题全名检索的前五项均非同题。没有据此得出零被引或无期刊版的结论。
* 在 GitHub 官方代码搜索中核对了 Lean 的 rainbowColorThreshold、2309.05606、rainbow H-free 以及 rainbow 分别搭配 OrderedSplit、ThinRest、OverlapCut、two roots 和 quota，另用 TeX、thy 检索原题短语。此次各查询返回零，连已知的 DeepMind 文件也漏报。因而以直接读取已知公开提交为主，搜索未命中不能作排他证据。未尝试查阅任何未获公开授权的手稿。

**结论**　未检出较早外部结果直接给出末段次序与分支证书的等价、含三角形低缺口逆向、闭邻域共同严格最大点判据、所列两块分类和三个例子的完整分离。反转、反馈点集、森林计数等方法元素已有。对旧判据的推论、原问题本身的形式化以及旧指数不主张创新。未核定全球首创、首次形式化、独立同行评议或期刊标准。付费内容、索引时滞、其他术语与同期工作都可能影响判断。
