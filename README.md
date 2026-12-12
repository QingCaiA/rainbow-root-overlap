# Final segments and feedback pairs in colourings with prescribed class sizes

[Paper and proofs](PAPER.md) · [中文成果说明](README.zh-CN.md) · [Lean crosswalk](CLAIMS.md) · [Literature comparison](PRIORITY.md) · [Verification](verification/check.txt)

**When the prescribed-colour avoidance threshold exceeds $2k$, a graph with $m\ge4$ vertices and at least $2m-4$ edges must have an edge whose endpoints hit every cycle.** Triangles are allowed. If no one vertex hits every cycle, the components meeting the two roots' common neighbourhood are constrained in the same direction. This gives an inverse theorem and several growth classifications. A full classification at this density remains open.

## Threshold and main tests

Fix a simple graph $H$ and $k\ge1$. The least start $g(H,k)$ must allow, at every order above or equal to that start, **every** ordered nonnegative histogram of total size $\binom n2$ to be realized by at least one rainbow-$H$-free colouring of $K_n$. Copies need not be induced. See [Wu and Yan, Question 1.5](https://arxiv.org/pdf/2309.05606v1#page=2).

For an ordered edge $ab$ whose removal of endpoints leaves a forest $T$, take $U$ to be the union of the components containing common neighbours. Require that some vertex remains outside $U$, that the roots dominate $T$, that $a$ sees all of $U$, and that $U$ together with $b$ still induces a forest. This test and the one-vertex deletion test together exactly characterize the [final-segment order condition](Rainbow/Maxima.lean#L11) in the stated range.

| Setting | Superlinear exactly when |
|---|---|
| Every edge in a triangle whose endpoints hit every cycle leaves a connected remainder upon their deletion | A vertex hits every cycle, or an edge outside triangles has endpoints hitting every cycle |
| A bridge is present | A vertex hits every cycle |
| Two pieces meeting only at $c$, no other crossing edges, each with $r\ge3$ vertices and at least $2r-3$ edges, outside the exception below | Deleting $c$ leaves a forest |

The exception is that $c$ is universal in exactly one piece, and each piece has a universal vertex other than $c$. The first criterion has a [weaker sufficient hypothesis](Rainbow/Classification.lean#L115). In these classifications the other branch is linear. For arbitrary targets the [simultaneous maximum rule](Rainbow/Maxima.lean#L27) compares the centres of tight sets with neighbours even outside the tested sets.

![Three labelled nine-vertex examples](examples.svg)

The first graph defeats the proposed relaxation to one common neighbour and separates the new test from the previous joint test. The second separates them in reverse. For the third the proved tests do not determine the order. Each graph is formalized, including the precise scope of these comparisons. See [§7](PAPER.md#7-three-examples-with-the-same-order-and-size).

## Verification

Use Lean 4.19.0, Git and Python 3.10 or later. A checkout with Elan and access to the mathlib cache can use

~~~sh
lake exe cache get
python verify.py
~~~

With existing compiled checkouts at the nine revisions in [lake-manifest.json](lake-manifest.json), skip the download and use

~~~sh
python verify.py --packages PATH_TO_PACKAGES
~~~

The driver checks release and dependency revisions and rejects tracked modifications in those dependencies. It compiles all project modules into a new temporary directory with a single Lean thread and warnings as errors. [Audit.lean](Audit.lean) prints definitions, checks every named public theorem and lemma, and collects transitive axioms for all project declarations. [Replay.lean](Replay.lean) starts from the external imports only, rejects project axioms and unsafe or partial declarations, checks repeated names for identical theorem types and proofs, and resubmits all project constants to the kernel. The Lean distribution and the compiled external dependencies are trusted inputs. Mathlib itself is not rebuilt. Use the optional --record flag for a new success log.

The [recorded audit](verification/check.txt) covers 76 project modules, 320 public theorem and lemma commands, and 1,417 distinct declarations including 1,123 theorem declarations. One equation theorem is repeated identically. The transitive axiom union is propext, Classical.choice and Quot.sound. SHA-256 digests follow the replay.

## Finite diagnostics

~~~sh
python inspect_cut.py
python inspect_cut.py graph.json
python draw.py
~~~

The optional input is a simple graph such as {"n":4,"edges":[[0,1],[1,2],[0,2],[2,3]]}. Use zero-based indices and list each edge once. The default [three examples](verification/examples.json) are also drawn by [draw.py](draw.py). Type search is exponential and can be disabled with --skip-slot. The script checks only the displayed deletion and Boolean tests. It does not compute the threshold or exhaust every obstruction. No numerical output enters Lean.

QingCaiA · 13 December 2026. OpenAI Codex contributed to research, formalization, verification and writing. Code [MIT](LICENSE), paper and explanatory material [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). [Credits and provenance](NOTICE.md). No independent peer review or priority determination.
