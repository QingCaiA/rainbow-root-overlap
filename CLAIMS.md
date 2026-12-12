# 定理、假设和核验位置

下文省略前缀 `Rainbow.Overlap`，另列出需要使用的其他命名空间。纸面证明见[论文](PAPER.md)。每一项公开引理在 [Audit.lean](Audit.lean) 中有完整类型输出命令和公理查询，在[验收记录](verification/check.txt)中可按声明名定位。定义和结构直接打印，所有声明含私有声明、自动生成声明及定义一并审计、重放。

## 量词

| 纸面对象 | Lean 中的精确含义 |
|---|---|
| 带标号的逐色配额 | [Graph.Universal](Rainbow/Graph.lean) 全称量化每个足够大的阶数和每个总和正确的 `Fin k → ℕ`，再存在对称染色。mass 计有向非对角边，故每色为配额的两倍。Graph.Copy 要求点集上单射并把无向边的两种方向视为同边 |
| 最小起点 | [Defect.LinearGrowth、Gap、Superlinear](Rainbow/Boundary.lean) 共同保留合格起点集的 IsLeast。Gap 中下界为 $k^{23/22}<L N$，上界为 $N\le801\sqrt{k^3/\log k}$。Superlinear 对每个自然数倍数 $D$ 要求最终 $Dk<N$ |
| 点数和边数 | $X$ 是任意有限集，邻接给在整个类型上，要求对称且无自环。边数用 [Graph.twiceEdges](Rainbow/Graph.lean) 的两倍计数，$4|X|\le \mathrm{twiceEdges}+8$ 即 $e\ge2|X|-4$ |
| 删环 | [Leaves](Rainbow/Deficit.lean) 在每个非空子集找度至多一的点。[ThinRest](Rainbow/ClearDefs.lean) 删两个根后作同一检验。Apex 为删一个点。Clears 要求相邻的两个点，TwoRoots 要求两点不同且没有共同邻点 |
| 检验结果 | [Decides](Rainbow/Classification.lean#L14) 同时给出三个等价式。线性等价于未通过，超线性等价于通过，Gap 等价于通过 |

## 主结论

| 论文位置 | 形式声明 | 限定与来源 |
|---|---|---|
| §2 末段实现 | [Back、pattern_of_copy、reverse_realization](Rainbow/Reverse.lean#L110) | $k\ge1,n\ge2k$。染色只选一次，之后对任意目标拉回。逐行改成交叉边末段，内部星次序不动。账目沿用 Nested.allocate |
| §3 最后一个满点 | [Defect.peak_cut](Rainbow/Deficit.lean#L373)、[Peak、shape](Rainbow/Roots.lean#L213) | 保留前作选择集的见证。新步骤为两个根都排在余点之后，末余点至多付一边，取等强迫两根相邻 |
| §§3–4 共同邻点的分支 | [Branches、RootCut、extend_branches](Rainbow/Branches.lean)、[build_back](Rainbow/ReturnCut.lean#L214)、[back_iff](Rainbow/Maxima.lean#L11) | 结构等价只需 $m\ge2$ 和密度。由删点结构构造次序不需密度。该充要性只针对 Back |
| 定理 1 | [inverse、no_clear、boundary、clean_boundary](Rainbow/Classification.lean#L95) | $m\ge4$、至少 $2m-4$ 边。逆向只需某个正整数 $k$ 的 $2k$ 起点失败。boundary 假设有相交型证书时另有 SimpleTest。clean_boundary 只在三角形内且端点删环的边上要求余图连通 |
| §6 充分方向 | [apex_gap、bridge_pair](Rainbow/Bridge.lean)、[good_gap](Rainbow/Classification.lean#L53) | 任意含环图。双根直接用 Defect.pair_gap，单根加孤立点。未把伴随子图的同配额强迫当成两根的共同邻点强迫 |
| 割边 | [bridge_apex、bridge_boundary](Rainbow/BridgeCase.lean#L65) | 含割边，大小与密度同定理 1。旧嵌套检验已足够 |
| 定理 3 | [highest、maxima_linear、identify](Rainbow/Maxima.lean#L27) | 母图不限密度，在所有至少三点且 $e(S)\ge2|S|-3$ 的诱导子图上共用排名。严格最大邻点与母图的其余邻点也要比较 |
| 定理 4 必要性 | [slot_centre、glue_slot](Rainbow/GlueSlot.lean#L62)、[together、block_inverse](Rainbow/Blocks.lean#L59) | 各块至少三点，达到饱和密度，交于一点。允许块外附加点及两块之间额外边。第二份实现取自先前的 Joint.synchronize |
| 定理 4 双向 | [glued_boundary、rigid_boundary](Rainbow/Blocks.lean#L83) | 恰为单点粘合、无额外交叉边。前者排除 Mixed 后以删粘合点为检验。后者在粘合点为全邻点时要求其唯一且删后成森林 |
| 两个分离的环集 | [separated_no_clear、glue_obstruction、glue_dense](Rainbow/Gluing.lean) | 两块都不以粘合点为中心时，精确单点粘合可用更好的 $2k$ 起点，合并 no_clear 即得 |
| §7 图 A | [size、triangles、degree、one_common、separation](Rainbow/Example.lean)、[example_linear](Rainbow/Blocks.lean#L128) | 九点十四边，退化度恰二。通过 OrderedSplit 与 Slot，存在只交一点的无边双根，仍线性且不通过 Back |
| §7 图 B | [Variants.data、branches、back、no_slot、linear](Rainbow/Variants.lean#L23) | 参数 false。Back 通过，Slot 失败，给出 $8k$ 起点。这个线性结论可由旧 Slot 判据推出 |
| §7 图 C | [Variants.unresolved_test、remaining](Rainbow/Variants.lean#L149) | 参数 true。满足 Mixed、OverlapCut、Back、OrderedSplit 及 Slot，排除 Positive。未证明实际增长阶 |

`Rainbow.Defect.force_all`、[线性下界](Rainbow/LinearLower.lean)、[含环上界](Rainbow/Threshold.lean)、[嵌套实现](Rainbow/Nested.lean)和[同步实现](Rainbow/Sync.lean)是继承结果。两份旧实现的目标图接口在本库统一为 Graph.Copy。有限演示只供复核定义，程序结果从未送入证明。
