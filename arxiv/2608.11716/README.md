# Chain-of-Thought Shows the Path to a Tree: Realizing Branching Complexity (`arXiv:2608.11716`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 (`v4.36.0`) formalization of Debanjan Dutta, Anish Chakrabarty, and Swagatam Das,
*Chain-of-Thought Shows the Path to a Tree: Realizing Branching Complexity* (`arXiv:2608.11716`),
verified entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with
zero `sorry`s and zero megatheorem axioms.

## Source & Attribution

- **Title**: *Chain-of-Thought Shows the Path to a Tree: Realizing Branching Complexity*
- **Author(s)**: Debanjan Dutta, Anish Chakrabarty, Swagatam Das
- **Copyright**: Copyright © 2026 Debanjan Dutta, Anish Chakrabarty, Swagatam Das (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.11716 (`arXiv:2608.11716v1`); arXiv:2608.11716
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Claim Mapping

Every compiled definition, observation, algorithm, fact, lemma, proposition, and theorem in
`main.tex` (`arXiv:2608.11716`) is formalized inside
`namespace Papers.arxiv_2608_11716` and exported by `Papers/arxiv_2608_11716.lean`.

| Paper item (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Definition 1 (`def:algorelationbycot`, L555–558) | `RealizesViaCoT`, `realizesViaCoT_iff` | `Prelims.lean` |
| Observation 1 (`obs:dynamicwidbfs`, L288–291) | `bfsWidthRun`, `obs_dynamicwidbfs` | `DijkstraDyn.lean` |
| Observation 2 (`obs:dynamicstrdfs`, L451–474) | `strahlerStep`, `strahlerFold`, `strahlerFold_fst_eq_listStrahler`, `strahlerFold_snd_le_one`, `dfsStrahlerAt_correct` | `TreesAndPaths.lean`, `TreeStrahlerDyn.lean` |
| Observation 3 (`obs:strpathtwoMc`, L1184–1187) | `prevSameHeight`, `prevSameHeight_spec`, `pathStrahlerAt`, `pathStrahlerAt_final` | `PathStrahlerDyn.lean` |
| Lemma 1 (`lem:bijectionpathtree`, L478–481, L650–654) | `orderedTreeEquivDyckWord`, `orderedTreeNumNodesEquivDyckWord` | `TreesAndPaths.lean` |
| Proposition 2 (`prop:heightpathtree`, L485–488, L656–672) | `height_eq_dyckMaxOrdinate`, `dyckMaxOrdinate_eq_height_dyckToTree` | `TreesAndPaths.lean` |
| Proposition 3 (`prop:widthpathtree`, L490–493, L674–698) | `width_eq_max_dyckUpStepCount`, `width_dyckToTree_eq_max_all_levels` | `TreesAndPaths.lean` |
| Algorithm 1 (`algo:pathtotree`, L500–520) | `pathToTreeRun`, `pathToTreeAdj`, `dyckTreeGraph_isTree`, `adjToOrderedTree_pathToTreeAdj`, `pathToTreeAdj_injective` | `PathAlgorithms.lean` |
| Appendix C Fact 1 (L702–714) | `affine_as_linear` | `Prelims.lean` |
| Appendix C Fact 2 (L716–737) | `linear_as_bilinear` | `Prelims.lean` |
| Appendix C Lemma (`lem:bilinearstack`, L739–769) | `bilinear_stack`, `BilinProj.exists_homogeneous_bilinear` | `Prelims.lean` |
| Theorem 1 (`thm:cotdfs`, L568–570, L778–812) | `thm_cotdfs` (2L, 2H, `d = 6n + 3`, `2\lvert R(G, s)\rvert - 1 ≤ 2n - 1` steps) | `DfsCoT.lean` |
| Theorem 2 (`thm:cotdijkstra`, L577–579, L817–852) | `thm_cotdijkstra` (2L, 1H, `d = 5n + 1`, `n - 1` steps) | `DijkstraCoT.lean` |
| Theorem 3 (`thm:cotpathtotree`, L591–593, L857–933) | `thm_cotpathtotree` (1L, 2H, `d = m² + 6m`, `2(m - 1)` steps) | `PathToTreeCoT.lean` |
| Theorem 4 (`thm:cotwidoftree`, L607–609, L1340–1354) | `thm_cotwidoftree` (3L, 1H, `d = 5n + 4`, `n - 1` steps) | `TreeWidthCoT.lean` |
| Theorem 5 (`thm:cotwidofpath`, L613–615, L1478–1496) | `thm_cotwidofpath` (2L, 1H, `d = n + n/2 + 4`, `n` steps) | `PathWidthCoT.lean` |
| Theorem 6 (`thm:cottreestrahler`, L596–598, L938–1060) | `thm_cottreestrahler` (4L, 2H, `d = 6n + 14`, `2n - 1` steps) | `TreeStrahlerCoT.lean` |
| Theorem 7 (`thm:cotpathstrahler`, L602–604, L1177–1221) | `thm_cotpathstrahler` (4L, 1H, `d = 3n + 15`, `n` steps) | `PathStrahlerCoT.lean` |
| Lemma `lem:shiftonehot` (L1062–1109) | `exists_ffn_shiftOneHot` | `FFNLemmas.lean` |
| Lemma `lem:mMc` (L1111–1175) | `exists_ffn_gateMc` | `FFNLemmas.lean` |
| Lemma `lem:widsupffn` (L1271–1337) | `exists_ffn_widthUpdate` | `FFNLemmas.lean` |
| Lemma `lem:addonetospecificheight` (L1356–1423) | `exists_ffn_addOneToSpecificHeight` | `FFNLemmas.lean` |
| Lemma `lem:addwidplus1` (L1425–1476) | `addWidPlusOneRealDomain_nonempty`, `not_exists_continuous_addWidPlusOne`, `not_exists_ffn_addWidPlusOne` (literal real-domain disproof); `exists_ffn_addWidPlusOne`, `exists_ffn_addWidPlusOne_nat` (sharp repair; see below) | `FFNLemmas.lean` |
| Intended-domain witnesses | `witness_thm_cotdfs`, `witness_thm_cotdijkstra`, `witness_thm_cotpathtotree`, `witness_thm_cotwidoftree`, `witness_thm_cotwidofpath`, `witness_thm_cottreestrahler`, `witness_thm_cotpathstrahler`, `witness_lem_addwidplus1` | `Witnesses.lean` |

## Formalization Notes

- **Domain hypothesis in Lemma `lem:addwidplus1` (`main.tex:1425–1437`, `arXiv:2608.11716`):**
  The statement of `lem:addwidplus1` is phrased for real vectors
  `v = [p₁ ‖ ⋯ ‖ p_H ‖ wd]ᵀ ∈ ℝ^{H+1}` (with `pᵢ ≤ wd + 1` and at most one index attaining
  `wd + 1`) and requires the last coordinate of the FFN output to be `wd + 1` if some `pᵢ = wd + 1`
  and `wd` otherwise. On the unrestricted real domain `AddWidPlusOneRealDomain H` (inhabited for
  all `H ≥ 1`, witnessed by `Papers.arxiv_2608_11716.addWidPlusOneRealDomain_nonempty`), this
  target map `addWidPlusOneTarget` is discontinuous along the path `t ↦ [t, 0, …, 0, 0]` as
  `t → 1⁻` (jumping from `0` to `1` at `t = 1`), whereas every `ReLUFFN` evaluation is continuous
  (`ReLUFFN.continuous_eval`). We formally prove this obstruction under standard Lean axioms in
  `Papers.arxiv_2608_11716.not_exists_continuous_addWidPlusOne` and
  `Papers.arxiv_2608_11716.not_exists_ffn_addWidPlusOne`.
  The paper's proof (`main.tex:1439–1476`) actually relies on the fact that in Theorem 5
  (`thm:cotwidofpath`) the counts `pᵢ` and running width `wd` are non-negative integers, so every
  coordinate satisfies either `pᵢ ≤ wd` or `pᵢ = wd + 1`. Under this sharp gap condition (and in
  particular for all `ℕ`-valued counts), the exact one-hidden-layer ReLU FFN constructed in the
  proof (`addWidPlusOneFFN`) realizes `addWidPlusOneTarget`, proved in
  `Papers.arxiv_2608_11716.exists_ffn_addWidPlusOne` and
  `Papers.arxiv_2608_11716.exists_ffn_addWidPlusOne_nat`, and Theorem 5 (`thm_cotwidofpath`)
  follows unconditionally.

## Module Structure

- `Papers/arxiv_2608_11716.lean`: top-level umbrella importing all 16 submodules.
- `Papers/arxiv_2608_11716/Prelims.lean`: Transformer decoder semantics, `RealizesViaCoT`, Appendix C facts and `lem:bilinearstack`.
- `Papers/arxiv_2608_11716/FFNLemmas.lean`: all five ReLU FFN lemmas (`lem:shiftonehot`, `lem:mMc`, `lem:widsupffn`, `lem:addonetospecificheight`, `lem:addwidplus1` disproof + sharp repair).
- `Papers/arxiv_2608_11716/TreesAndPaths.lean`: `OrderedTree`, height, width, Strahler number, Observation 2, Lemma 1, Propositions 2–3.
- `Papers/arxiv_2608_11716/PathAlgorithms.lean`: Algorithm 1 (`algo:pathtotree`), tree property, and bijection correctness.
- `Papers/arxiv_2608_11716/PathStrahlerDyn.lean`: Observation 3 (`obs:strpathtwoMc`) dynamic `(M, c)` recurrence along Dyck paths.
- `Papers/arxiv_2608_11716/DfsDyn.lean` & `DfsCoT.lean`: DFS dynamics and Theorem 1 (`thm:cotdfs`).
- `Papers/arxiv_2608_11716/DijkstraDyn.lean` & `DijkstraCoT.lean`: Dijkstra/BFS-width dynamics (Observation 1) and Theorem 2 (`thm:cotdijkstra`).
- `Papers/arxiv_2608_11716/PathToTreeCoT.lean`: Theorem 3 (`thm:cotpathtotree`).
- `Papers/arxiv_2608_11716/TreeWidthCoT.lean`: Theorem 4 (`thm:cotwidoftree`).
- `Papers/arxiv_2608_11716/PathWidthCoT.lean`: Theorem 5 (`thm:cotwidofpath`).
- `Papers/arxiv_2608_11716/TreeStrahlerDyn.lean` & `TreeStrahlerCoT.lean`: rooted tree DFS-Strahler dynamics and Theorem 6 (`thm:cottreestrahler`).
- `Papers/arxiv_2608_11716/PathStrahlerCoT.lean`: Theorem 7 (`thm:cotpathstrahler`).
- `Papers/arxiv_2608_11716/Witnesses.lean`: concrete non-degenerate intended-domain joint-hypothesis witnesses.
