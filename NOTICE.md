# Attribution and licensing

QingCaiA, *Final segments and feedback pairs in colourings with prescribed class sizes*, 13 December 2026. [Project](https://github.com/QingCaiA/rainbow-root-overlap). Research preprint. OpenAI Codex contributed to the mathematical investigation, formal proofs, software, experiments, literature search, verification and writing.

Copyright © 2026 QingCaiA. The Lean files, code, scripts and build configuration are under [MIT](LICENSE). The paper, explanatory material, reports and diagram are under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode.en)). Give credit, link the licence and indicate changes. No independent peer review, priority certification or journal endorsement is implied.

## Proof dependencies

The [byte comparison](verification/upstream.tsv) identifies the exact source revision, path, SHA-256 at that revision, included SHA-256 and status of every directly retained source or configuration file. Both upstream proof libraries are MIT licensed with the same copyright holder. The complete original permission and disclaimer are in LICENSE. The files build together so verification does not depend on a project-specific binary.

* [rainbow-defect at b2be428](https://github.com/QingCaiA/rainbow-defect/tree/b2be428c3744b266f1b0236a9518311f728040b3) supplies 58 proof modules, of which 56 are byte-identical. Saturation exposes the earlier suffix theorem for reuse. Deficit adds peak_cut to expose the existing choice and its latest witness. The toolchain pin, Lake files, Git attributes and ignores, licence, verify.py and Replay.lean are unchanged. Audit.lean retains the checking logic with an updated declaration inventory. See the [upstream licence and dependency chain](https://github.com/QingCaiA/rainbow-defect/blob/b2be428c3744b266f1b0236a9518311f728040b3/NOTICE.md).
* [rainbow-joint-realizations at a052d9d](https://github.com/QingCaiA/rainbow-joint-realizations/tree/a052d9db4632a69c561ffe34d10a9b26396a5f16) supplies Mirror, Staircase and Slot unchanged. Sync imports Simultaneous and uses Matches and Graph.Copy in place of the equivalent local interfaces. See the [source notice](https://github.com/QingCaiA/rainbow-joint-realizations/blob/a052d9db4632a69c561ffe34d10a9b26396a5f16/NOTICE.md).

The other 13 modules are specific to this project. Reverse adapts Forcing, Nested and PaintRows, changing the positions of the secondary labels. Roots uses the marked-neighbour count and deletion methods of Deficit and Clearing. Bridge and Classification reuse the cycle-transfer and least-start arguments from Boundary and LinearLower. Example and Variants use the ordered deletion and cycle argument in Ordered. GlueSlot uses the existing two-forest observation, with a direct counting proof. Blocks uses the two-realization idea from JointRoot. The order converse, simultaneous maximum argument, branch and cut calculations, and example comparisons are detailed in the paper. The proof distinguishes inherited results from additional deductions. The diagram and the two Python experiment scripts are original to this repository.

## External software

The release uses [Lean 4.19.0](https://github.com/leanprover/lean4/blob/v4.19.0/LICENSE) and its [bundled notices](https://github.com/leanprover/lean4/blob/v4.19.0/LICENSES). The nine package revisions are specified in [lake-manifest.json](lake-manifest.json). No external package source or build directory is redistributed. Their licences remain with their repositories.

| Package | Licence at the pinned revision |
|---|---|
| mathlib | [Apache-2.0](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/LICENSE) |
| plausible | [Apache-2.0](https://github.com/leanprover-community/plausible/blob/77e08eddc486491d7b9e470926b3dbe50319451a/LICENSE) |
| LeanSearchClient | [Apache-2.0](https://github.com/leanprover-community/LeanSearchClient/blob/25078369972d295301f5a1e53c3e5850cf6d9d4c/LICENSE) |
| importGraph | [Apache-2.0](https://github.com/leanprover-community/import-graph/blob/e6a9f0f5ee3ccf7443a0070f92b62f8db12ae82b/LICENSE) |
| ProofWidgets | [Apache-2.0](https://github.com/leanprover-community/ProofWidgets4/blob/c4919189477c3221e6a204008998b0d724f49904/LICENSE) |
| aesop | [Apache-2.0](https://github.com/leanprover-community/aesop/blob/5d50b08dedd7d69b3d9b3176e0d58a23af228884/LICENSE) |
| Qq | [Apache-2.0](https://github.com/leanprover-community/quote4/blob/fa4f7f15d97591a9cf3aa7724ba371c7fc6dda02/LICENSE) |
| batteries | [Apache-2.0](https://github.com/leanprover-community/batteries/blob/f5d04a9c4973d401c8c92500711518f7c656f034/LICENSE) |
| Cli | [MIT](https://github.com/leanprover/lean4-cli/blob/02dbd02bc00ec4916e99b04b2245b30200e200d0/LICENSE) |

No code from the Google DeepMind formalization is incorporated.
