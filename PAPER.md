# Final segments and feedback pairs in colourings with prescribed class sizes

**QingCaiA · 13 December 2026 · research preprint**  
[Formal statements](CLAIMS.md) · [中文说明](README.zh-CN.md) · [Sources and scope](PRIORITY.md) · [Attribution](NOTICE.md)

**Abstract.** For a fixed simple graph $H$ on $m\ge4$ vertices with at least $2m-4$ edges, failure of the prescribed-colour rainbow avoidance bound $2k$ forces an edge whose endpoints meet every cycle. If no vertex alone suffices, there is such an edge $ab$ with a further restriction. Every component of $H-a-b$ meeting the common neighbourhood must lie entirely in the neighbourhood of the **same** endpoint, with at least one component left over. We prove an exact converse for the order condition producing this restriction. This gives a growth dichotomy whenever the indicated one-sided separation is absent, and a second dichotomy for one-vertex unions of tight graphs with an explicit exception. For arbitrary densities we obtain a simultaneous strict-maximum rule on closed neighbourhoods. Two nine-vertex graphs separate the order conditions in opposite directions. A third exhibits a remaining gap.

## 1. Problem and statements

All graphs are finite and simple. In the code the vertex set is a finite subset $X$ of an ambient type, and adjacency is symmetric and irreflexive. Extra edges between images of vertices are allowed. A rainbow copy uses different colours on all its distinct unordered edges.

For a positive integer $k$, let $P(H,k,N)$ mean that for **every** $n\ge N$ and **every** vector $w\in\mathbb N^k$ of sum $\binom n2$, there exists an edge colouring of $K_n$ using colour $i$ on precisely $w_i$ edges for each $i$ and containing no rainbow $H$. Zero entries are allowed. Write $g(H,k)$ for the least such $N$, with the empty case assigned infinity. This is [Wu and Yan, Definition 1.3 and Question 1.5](https://arxiv.org/pdf/2309.05606v1#page=2). All asymptotics hold with $H$ fixed. Our growth statements include existence of the least start for every sufficiently large $k$.

Use $N(v)$ for the open neighbourhood. A forest can equivalently be tested by removing vertices of degree at most one until none remain. A feedback vertex meets every cycle. Call an edge **clearing** if deleting both its endpoints leaves a forest. We use three tests.

* $P_0$ holds if there is a feedback vertex, or if there is a clearing edge in no triangle.
* $P_+$ holds if there is a feedback vertex, or if some distinct $a,b$, adjacent or otherwise, have $N(a)\cap N(b)=\varnothing$ and leave a forest on deletion.
* For an ordered clearing edge $ab$, put $T=V(H)\setminus\{a,b\}$ and $C=N(a)\cap N(b)$. **Condition R** requires a set $U\subseteq T$ satisfying
  1. $T\setminus U\ne\varnothing$ and no edge runs between $U$ and $T\setminus U$.
  2. $T\subseteq N(a)\cup N(b)$ and $C\subseteq U\subseteq N(a)$.
  3. $H[U\cup\{b\}]$ is a forest.

Write $R$ if some ordered edge satisfies this test, and $R^*$ if one can also require $C\ne\varnothing$. For implementation one can start with the components meeting $C$. Any admissible $U$ contains them, and discarding all other components preserves the conditions. Condition 3 tests how many times the second root attaches within a component. Two attachments would close the unique tree path between them. All common-neighbour restrictions are on the chosen edge, not on arbitrary feedback pairs.

**Theorem 1 (inverse and boundary).** Suppose $m\ge4$ and $e(H)\ge2m-4$.

1. If $P(H,k,2k)$ fails for even one positive $k$, there is a clearing edge and $P_0\lor R^*$ holds. In fact a feedback vertex exists or $R$ holds.
2. If $P_+$ holds, then for some $L_H>0$ and all sufficiently large $k$,

   $$
   k^{23/22}< L_H g(H,k),\qquad g(H,k)\le801\sqrt{k^3/\log k}. \tag{1}
   $$

3. Under the condition $R^*\Rightarrow P_0$, $P_0$ is equivalent both to (1) and to $g(H,k)/k\to\infty$. Failure of $P_0$ is then equivalent to $g(H,k)=\Theta_H(k)$. In particular this classification applies if deleting the endpoints of every clearing edge in a triangle leaves a connected graph.

The last connectivity assumption can be checked only on edges passing the forest test. No assumption of connectivity of $H$, a particular construction order, or degeneracy at most two is needed. For degeneracy two this covers the density in question including triangles. The negative conclusion of part 1 gives the actual start $2k$ whenever its necessary conditions fail. Part 2 is inherited, with a padding argument for the single-vertex case. Part 3 does not decide all graphs satisfying $R^*$.

**Theorem 2 (exact order test).** Use the final-segment condition in §2. For $m\ge2$, $e(H)\ge2m-4$, this condition holds exactly when there is a feedback vertex or $R$ holds. The construction from either alternative works with no lower bound on the edge count.

**Theorem 3 (simultaneous maxima).** If $P(H,k,2k)$ fails, one ranking of $V(H)$ works for all sets $S$ of at least three vertices with $e(S)\ge 2|S|-3$. Each such $S$ has a vertex $a$ adjacent to every other vertex in $S$, and for every $x\in S-\{a\}$ the strict maximum in $N[x]$ is $a$. Here the neighbourhood is taken in **all of $H$**. In particular two chosen centres coincide if the sets share a vertex different from both. There is no density hypothesis on $H$.

**Theorem 4 (two pieces).** Let $A,B$ intersect only at $c$, with at least three vertices each and $e(D)\ge 2|D|-3$ for $D=A,B$. A centre of $D$ means a universal vertex in $H[D]$. The exceptional case is

> $c$ is a centre of exactly one piece, and **each** piece has a centre different from $c$.

If $P(H,k,8k)$ fails, then either the exception holds or $c$ is a centre of both pieces and each piece minus $c$ is a forest. This necessity allows extra vertices and edges between pieces. For $V(H)=A\cup B$ with no edges between $A-c$ and $B-c$, outside the exception the following test is exact. Deleting $c$ leaves a forest if and only if (1) holds, equivalently if and only if the growth is superlinear. Otherwise the order is linear. In particular for two cones over trees with unique centres, the joint must be the centre of both for superlinear growth. The theorem applies directly with uniqueness required only on a side where $c$ is a centre, provided deletion of such a centre leaves a forest.

A related classification deals with **bridges**. Under the density and size assumptions of Theorem 1, if $H$ has a bridge, the positive test is simply existence of a feedback vertex. The earlier nested-marking method suffices for this conclusion.

## 2. Turning an exact allocation into final segments

Let $r$ be a natural-number rank and $M_x$ a marked set for each vertex $x$. Ranks can be refined to a total order for counting by breaking ties. The conditions below test even equal ranks as later.

1. If $r(x)\le r(y)$ then $M_x\subseteq M_y$.
2. If $x$ has distinct neighbours $i,j$ with $r(i),r(j)\ge r(x)$, then $x$ belongs to no marked set and exactly one of $i,j$ belongs to $M_x$.
3. If $u\in M_x$ and $v\notin M_x$, then $r(v)<r(u)$.

Conditions 1 and 2 are the [nested test](https://github.com/QingCaiA/rainbow-cone-obstruction/tree/e19cdb01e460b471b49c12adf6e275c7af6a5a81). We call the three together the final-segment test, written [Back](Rainbow/Reverse.lean). A vertex has at most two later neighbours, by the two possibilities for membership.

**Allocation lemma.** For every $k\ge1$, $n\ge2k$ and admissible $w$, a single exact realization exists in which every rainbow copy passes all three conditions.

Here is the budget argument, including the part inherited from the nested test. Split the ordered host into $k$ rows followed by $b=n-k\ge k$ columns, indexing each from zero. Inside either clique the earlier vertex pays for the edge, all its internal payments having a single label. Pair the row star at $i$ with the column star at $b-1-i$. They cost $k-1-i$ and $i$. Reserve also $b$ cross edges per row. The combined charge per pair is $n-1$. Pay every remaining column star greedily from one colour. The unspent total before each such payment is at least $k(n-1)$ and each star costs at most $b-1$.

Now split the residual histogram into $k$ equal portions of size $n-1$, each using at most two colours. At any step the number of positive colours is at most the number of portions remaining. With slack, take a whole portion from a largest colour. At equality, a smallest colour has size at most the portion and a largest one at least the portion. Exhaust the smallest and complete from the largest, handling a single available colour directly. This maintains the invariant. Use the smaller share $d_i\le b$ on the cross edges alone. The other share pays both internal stars and $b-d_i$ cross edges. Since the total per portion is constant, sort by nondecreasing $d_i$ before matching portions to row indices.

The important choice is **where** to put the $d_i$ edges. Reverse each row's cross-edge list while leaving the internal column order unchanged. Thus the secondary label occupies the **last** $d_i$ columns. Each row still contains exactly the same multiset of labels. Mark those last columns from row $i$, and mark all columns from each column. The marked sets increase and each is a final segment. Two later neighbours of a row must use different labels in a rainbow copy. A column has at most one later neighbour. Pulling these facts back along any copy gives the three conditions, including when distinct positions of the construction happen to share labels. See [reverse_realization](Rainbow/Reverse.lean) and the inherited [allocate](Rainbow/Nested.lean).

The original initial-segment choice permits a highest unmarked column to lie after two marked columns. With the final-segment choice both marked columns lie after every unmarked vertex. This changes the possible attachment of a branch even though no quota has changed.

## 3. Proof of the inverse structure

Call a vertex full if it has two neighbours of rank at least its own. If none is full, a minimum-rank vertex in any nonempty subset has at most one neighbour there. The graph is a forest and any vertex will do.

Choose a full vertex $t$ of maximum rank among full vertices, and put $Z=M_t$, restricted to the tested graph. Every full vertex is outside $Z$ and sees a later member of $Z$, by persistence of marks. Consequently $T=V(H)\setminus Z$ induces a forest. There is an unmarked vertex of rank at least $r(t)$, furnished by the unmarked later neighbour of $t$. Every vertex in $Z$ lies strictly later than every vertex of $T$.

Expose vertices in nondecreasing rank. The last vertex of $T$ can pay at most one edge. Indeed all its remaining neighbours are in $Z$ and by then all of $Z$ is marked. Each of the other vertices of $T$ pays at most two. The nonempty set $Z$ induces a forest since its members cannot be full. Hence

$$
 e(H)\le 2|T|-1+|Z|-1=2m-|Z|-2 .
$$

The formal proof uses [peak_cut](Rainbow/Deficit.lean), retaining the witness of the earlier width bound. The last-position calculation above gives a direct proof under condition 3. We have $|Z|\le2$. If there is only one mark it meets every cycle. Otherwise write $Z=\{a,b\}$ with $r(a)\ge r(b)$. Equality is forced throughout. In particular $ab$ is an edge and the last vertex of $T$ has just one spoke to $a$ or $b$. Every earlier vertex $x$ of $T$ has two later neighbours, at least one in $Z$. Its possibilities are

* two spokes, making $x$ common, with no later neighbour in $T$,
* one spoke and a unique later neighbour in $T$, called its parent.

In the first case $b\notin M_x$, since a mark on $b$ also marks $a$. In the second case the parent is unmarked. Indeed the marks at a full row lie in $Z$. Thus the spoke endpoint is marked. **Whenever the parent does not yet mark $b$, neither does its child, and the child's spoke goes to $a$.** This propagation is the essential extra restriction. It is uniform across components.

Read the exposure backwards. Start the last vertex outside $U$. A common vertex starts a new component inside $U$. A vertex with one parent enters the same side as its parent. There is no crossing edge. Inductively all members of $U$ are adjacent to $a$ and do not mark $b$. In $H[U\cup\{b\}]$ each new common vertex attaches only to $b$, and each other new member attaches only to its parent. This proves the last forest condition. The initial vertex still lies outside $U$. The proof with arbitrary tied ranks chooses a current minimum at each step, preserving a vertex of rank at least $r(t)$ until the last step. See [options and peel](Rainbow/Roots.lean) and [extend_branches](Rainbow/Branches.lean).

For $m\ge4$ the density hypothesis guarantees a cycle. A feedback vertex must then have a neighbour, so it also yields a clearing edge. If the chosen edge in R has no common neighbour, it passes $P_0$. Otherwise it supplies $R^*$. A connected remainder cannot have a closed nonempty proper subset of the required kind. This proves the structural part of Theorem 1.

## 4. Converse at the level of orders

A forest has a leaf-removal order ending at any prescribed vertex $b$. To see this with the subset definition, choose a vertex of degree at most one. If it is $b$, remove $b$ temporarily and protect its sole neighbour during the next induction. With only that neighbour left it can be removed directly. If $b$ has no neighbour any leaf in the remainder is available. Thus while another vertex exists, one can always remove a leaf other than $b$.

For a feedback vertex $a$, put it last after such a forest order and mark only $a$ throughout. For R, order $U$ by a forest order on $U\cup\{b\}$ ending at $b$, omitting $b$ for now. Follow it by a forest order on $T\setminus U$, then $b,a$. Mark only $a$ from $U$, and both $a,b$ afterwards. A vertex of $U$ sees at most one later neighbour in $U\cup\{b\}$. A vertex of $T\setminus U$ sees at most one later neighbour there and at most one of the two roots. No edge joins these two parts. Thus any two later neighbours are separated, and both roots are never full. The final segments are nested. This proves [build_back](Rainbow/ReturnCut.lean) and Theorem 2. The converse constructs an order certificate. It supplies no hard histogram.

## 5. Tight pieces and the ambient neighbourhood

**Proof of Theorem 3.** Fix the same final-segment witness on $X$ for the whole argument. On any subset $S$ as in the statement, listing vertices in order shows that equality holds in the edge bound $2|S|-3$. Every vertex before the last two must have two later neighbours within $S$. In particular its first vertex $x$ marks a later neighbour $a$. That mark persists. No full vertex can ever be marked, so $a$ is one of the last two. The later of the last two must be marked by $x$ by the final-segment property. They cannot both be marked since the third-last vertex would see both and have to distinguish them. Hence $a$ is the sole marked point of $S$ at $x$, strictly above every other rank there. Applying the same two-neighbour condition at each full vertex shows that its marked neighbour must be $a$. The last two are adjacent. Thus $a$ is a centre.

Take $i\in S-\{a\}$. If $ij$ is any edge with $j\ne a$ and $r(j)\ge r(a)$ then both $j$ and $a$ are marked at $i$. Both have larger rank than $i$, an impossibility. This proves the ambient assertion. Two different proposed strict maxima of $N[i]$ contradict each other. The Lean proof [highest](Rainbow/Maxima.lean) uses the retained earliest-mark clause of [the old saturation induction](Rainbow/Saturation.lean), then makes the comparison with all of $X$. The same order must serve every tight set. In particular a failed simultaneous system gives $P(H,k,2k)$ for every positive $k$, even for targets far below the density in Theorem 1.

### A second, independent order

For Theorem 4 we combine the preceding rule with [the common-order construction](https://github.com/QingCaiA/rainbow-joint-realizations/tree/a052d9db4632a69c561ffe34d10a9b26396a5f16). Its abstract condition is a Boolean type $s$ and an order. Each earlier endpoint can have at most one later neighbour of each value of $s(x)\land s(y)$. The rank and vertex types in this test can be completely different from those in Theorem 3.

We include the construction to make the use of exact histograms explicit. For $n\ge8k$ take $b=n-4k$ rows of false type and $4k$ columns of true type. Reserve the internal column stars. Pair reflected rows $i,b-1-i$ under one label, including their internal stars and a provisional charge of $2k$ cross edges per row. Each pair costs $n-1$, with half this cost for a central singleton. All these charges can be paid greedily, since the residual $2kb$ alone is at least $kn$. Divide this residual into $2k$ portions of size $b$, using the two-colour argument in §2. For a portion split into $d,b-d$ let two columns pay for suffixes of those lengths. Each row pays its complementary prefixes in the columns. Reflection interchanges one prefix with the complement of the other, so within each pair of columns the total debit of each row label equals one full copy of the row list. This exactly discharges the provisional amounts. Sort columns by prefix length and insert each after that many rows. Its internal star is assigned in this sorted order. An edge is paid by its earlier endpoint. Only for a true-true edge is the internal column label used. This proves the Boolean condition on a rainbow copy. See [Mirror](Rainbow/Mirror.lean), [Staircase](Rainbow/Staircase.lean) and [Sync](Rainbow/Sync.lean).

Failure at $8k$ gives one admissible vector for which **every** realization contains a rainbow target. Both constructions therefore work on that vector. Pull back each copy by its own injection. No matching between host vertices is required.

On a tight set $S$ of size $s_0\ge3$, the edges touching a false vertex form a forest by taking a minimum rank in every subset. The true vertices also induce a forest. There must be a vertex of each type since $2s_0-3>s_0-1$. With $t$ true vertices the count gives

$$
2s_0-3\le (s_0-1)+(t-1).
$$

There is exactly one false vertex. It is a centre, since deleting it leaves a forest. Conversely, for **any** centre, deleting it leaves a forest under this order condition. Otherwise take a nonempty subset with minimum degree at least two in the remainder, and put the centre back. The resulting set has minimum degree at least three, impossible at the first vertex. This is the older test's contribution, formalized in [GlueSlot](Rainbow/GlueSlot.lean) and [centre_leaves](Rainbow/Blocks.lean).

### Proof of Theorem 4

If neither piece has $c$ as a centre then the two strict maxima at $c$ specified by Theorem 3 would have to be different, since the pieces meet only there. Thus $c$ is a centre of at least one piece. If it is a centre of just one, it cannot be false in the Boolean test. Each piece must then have a different-from-$c$ centre. This is exactly the stated exception. If it is a centre of both, the preceding forest argument applies on both sides. This proves [block_inverse](Rainbow/Blocks.lean) without any exclusion of extra edges.

For the union with no extra crossing edges, these forests remain disjoint on deletion of $c$. The combined edge count is at least $2|A\cup B|-4$, so the graph is cyclic. Deletion to a forest implies (1) by §6. Conversely, outside the exception, failure of that forest test makes $8k$ a valid start for every positive $k$. This proves [glued_boundary](Rainbow/Blocks.lean). In a tight piece deleting a non-centre leaves at least as many edges as vertices, hence a cycle. Thus if every centre at the joint is unique and deleting it leaves a forest, the test is equivalently that $c$ be a centre of both.

There is a shorter proof of the $2k$ bound in the no-centre-at-the-joint case for the exact union. Deleting $c$ leaves cyclic subsets on opposite sides with no edge between them. No adjacent pair hits both. Use Theorem 1. This also explains the role of the absence of extra edges in that shorter proof.

### Bridges

Let $ab$ be the only edge of a cut. If both sides have size at least two, the old saturation bound on each would give $e(H)\le2m-5$. If there is a singleton side, remove that leaf. The remainder has at least $2(m-1)-3$ edges. In the old argument choosing the marks of a latest full vertex gives a set of size at most one meeting every cycle at this density, by the [deficit bound](Rainbow/Deficit.lean). Adding back a leaf preserves this property. Consequently under the size and density assumptions of Theorem 1, failure at $2k$ forces a feedback vertex for a graph with a bridge. The positive direction uses §6. [BridgeCase](Rainbow/BridgeCase.lean) uses the old pattern alone for the obstruction. Separately, any bridge whose endpoints clear the graph already passes the disjoint-neighbourhood test.

## 6. Passing from certificates to the least start

The upper constructions apply at **every** order at or above their cutoff. For a linear lower bound one may use [Wu–Yan, Corollary 3.2](https://arxiv.org/pdf/2309.05606v1#page=5) or the included [linear_lower](Rainbow/LinearLower.lean). In brief, take $n$ a sufficiently small fixed multiple of $k$ and distribute the edges as equally as possible. Under any realization, in a random vertex map the chance that a specified pair of images collides is $1/n$. For two distinct edges expose all images except an endpoint belonging only to the first edge. At most $\lceil\binom n2/k\rceil+1$ possibilities produce a colour collision, allowing a diagonal. The union bound over a fixed number of pairs gives an injective rainbow map. The cyclic upper bound in (1) is the included earlier [cyclic_upper](Rainbow/Threshold.lean) construction, applied to a cycle in the target. These inputs already give eventual finiteness in the range of Theorem 1.

The lower bound in (1) uses [the earlier two-anchor theorem](https://github.com/QingCaiA/rainbow-defect/blob/b2be428c3744b266f1b0236a9518311f728040b3/PAPER.md#4-growing-a-forest-with-a-choice-of-anchors). Here are the quantitative details of that input and the precise reason it stops at a common neighbour.

For a size bound $s$ take $d=s^2$. Fix distinct host anchors $x,z$. Depth zero excludes the anchors. Having depth $j+1$ also requires that for each choice $a\in\{x,z\}$ and each forbidden list $F$ of at most $d$ colours, the current vertex $y$ can reach a different vertex $u$ of depth $j$ with $c(au),c(yu)$ different and both outside $F$. Supply requires for each such $a,F$ some vertex of depth $d+1$ seen by $a$ in a colour outside $F$.

Embed the anchors first. Add the rest in reverse leaf-removal order. A vertex needs at most one old forest neighbour and at most one anchor. Use the depth rule at the neighbour or supply for a new component. Forbid all colours between already used vertices, including arbitrary diagonal colours, so new images are fresh. An unused spoke can be requested if no anchor edge is needed. The depth decreases at most once per step. A common neighbour of the anchors would require two spokes at the same image, potentially with an additional parent edge. Supply does not guarantee even that the two spokes have distinct colours. For a single feedback vertex, add an isolated dummy anchor, apply the two-anchor result, then restrict the copy. This is [apex_gap](Rainbow/Bridge.lean).

For completeness, let $A$ bound the number of edges per colour and let $B$ be a collection of colours with cap $b$. Write $\mu_B$ for twice their edge count. Say $x\to y$ is light if $x\ne y$ and its colour has degree at most $M$ at $x$. Put

$$
 D=(d+2)^2(10d+2),\quad q=D+2,\quad R=15q+50 .
$$

Take the largest $t$ with $Rt^{22}\le k$. For sufficiently large $k$ use

$$
 n=t^{23},\quad b=t^{22},\quad A=t^{24},\quad M=t^{13},\quad h=qt^{21},\quad f=t^2 .
$$

Give $\lfloor k/2\rfloor$ colours exactly $b$ edges each, and divide the rest evenly to within one. The cap follows from $n^2/k+1\le A$. The inequalities used below are $A\le M^2$, $2nA\le hM^2$, $h\le b$, $\mu_B>15nh+48b^2$, $n\le fh$, and $DM f^4<h$. They follow by substitution for sufficiently large $t$.

Each vertex has at most $2nA/M^2\le h$ partners where both directions fail lightness. Count at most $n/M$ heavy colours at the vertex and at most $2A/M$ vertices heavy in each. In any induced subgraph, twice the designated edge count is therefore bounded by twice the incoming designated light count plus $h$ times its order. At a vertex where deleting a single designated colour leaves fewer than $2h$ incoming light edges of all other colours, the total incoming light count is at most $3b$. Applying the induced estimate on such vertices with all colours gives at most $8b$ of them. At least $h$ other vertices have at least $6h$ designated incoming light edges, or the global bound on $\mu_B$ would be violated.

At each of these witnesses choose two light sources of the same designated colour if there are $2h$ such sources in a colour, or choose from all the designated incoming light edges otherwise. After choosing the two, there are still $2h$ light sources avoiding their colours. Four successive incidence averages fix two pairs of distinct anchors on a common witness set $Y$ with $|Y|\ge h/f^4>DM$. The two pairs' palettes at each witness are disjoint.

If both pairs lack supply, record at each witness the first failed successor depth for each pair, using a last index for failure of supply. There are at most $(d+2)^2$ index pairs. At a witness $y$ in a fixed class of size $p$, each failure provides one anchor and a list of length at most $d$. For any other member $u$, either its spoke colour is listed at $y$, or $c(yu)$ is listed there, or the two colours agree. This follows since $u$ has the required previous depth. At the supply index the first alternative always holds. By lightness at most $2dM+1$ choices per row are lost to listed spokes and the diagonal. Outside these losses $c(yu)$ must be on the combined list at $y$, by palette separation. Outside both directed losses it is on both lists. Colours on more than $M$ lists contribute at most $(2dp/M)2A$ ordered pairs. Other colours contribute at most $2dpM$. Thus $p^2\le6dpM+2p(2dM+1)$, giving $p\le(10d+2)M$, a contradiction upon summing. See [DoubleView](Rainbow/DoubleView.lean), [Selection](Rainbow/Selection.lean) and [ForcePairs](Rainbow/ForcePairs.lean).

Since $k<R(t+1)^{22}\le 2^{22}Rt^{22}$, this single bad order gives the required lower bound on every universal start. The existence of a least start follows by well-ordering after the cyclic upper bound. Its uniqueness makes the linear and superlinear alternatives incompatible. The main new implication is from failure at a linear cutoff to a restricted arrangement of roots. There is no new exponent asserted here.

## 7. Three examples with the same order and size

![Three labelled graphs with the same left fan](examples.svg)

The common left piece has path $0,1,2,8$ and centre $6$. Each right piece has vertices $3,4,5,7,8$. There are no further edges. The common vertex is $8$. Each graph has nine vertices and fourteen edges.

**A. Two fans joined at path endpoints.** Take path $3,4,5,8$ and centre $7$. The two centres themselves leave a forest, and their only common neighbour is $8$. Yet removing $8$ leaves a cycle on each side, so no edge can meet both surviving cycles. Theorem 1 yields linear order with cutoff $2k$. This disproves the relaxation of disjoint open neighbourhoods to at most one common neighbour, even for two nonadjacent roots in a graph of degeneracy exactly two.

For the Boolean order, take the numerical order and declare exactly $6,7$ false. For the other part of the earlier joint test take $L=\{0,\ldots,5\}$ and $R=\{6,7,8\}$. Both sides are forests. In any nonempty part of $L$, its smallest index has at most one neighbour there and at most two including $R$. Thus the earlier joint test passes. The reverse construction rejects this graph. The strict-maximum rule gives the same obstruction at vertex $8$. See [Example](Rainbow/Example.lean) and [example_linear](Rainbow/Blocks.lean).

**B. The second centre is the joint.** Take path $3,4,5,7$ with centre $8$. Use roots $(6,8)$ and $U=\{0,1,2\}$. Condition R holds with a common neighbour, namely $2$. Thus the final-segment test passes. But $8$ would have to be true in the first piece and false in the second. The Boolean condition fails, giving linear order with cutoff $8k$. In particular neither a clearing edge nor the complete final-segment test alone suffices for superlinear growth.

**C. The second piece is a book.** Keep centre $8$ over a star with centre $7$ and leaves $3,4,5$. The same R certificate works. The earlier joint test passes with the assignment in A. Yet $P_+$ fails. There are two disjoint triangles $016,378$, ruling out a single feedback vertex. A pair hitting all three right triangles $378,478,578$ must use $7$ or $8$. If it uses $7$ without $8$, its other vertex must hit all left triangles, forcing $6$, and $6,7$ share $8$. If it uses $8$, its partner must hit both $016$ and $126$, hence is $1$ or $6$. Each shares a neighbour with $8$. This is [a certified remaining case](Rainbow/Variants.lean). We do not infer the true order of C from these tests.

## 8. What the results leave open

The restricted converse in Theorem 2 isolates exactly what the final-segment argument can extract as an order test at this density. Example B shows why it cannot be substituted for the threshold itself. Example C is a concrete test for a new forcing argument. It requires a joint serving two different roles in overlapping cyclic structures, whereas the inherited recursion chooses a single anchor after the parent is fixed. The role conflict in A also shows why merely counting common neighbours cannot justify such a recursion.

The local strict maximum from §5 is an order constraint that can be used on a sparse host of many dense pieces without guessing a global feedback pair. The independent Boolean assignment and the order constraint can be tested separately before considering a construction for a hard histogram. We have not established a full classification for defect one, a general list of possible growth rates, or exact exponents throughout the superlinear branch. The methods use the existing histogram allocations and general growth estimates credited in [NOTICE](NOTICE.md) and [PRIORITY](PRIORITY.md).
