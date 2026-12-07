# P-Stable Degree Sequence Regions for Bipartite and Directed Graphs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *P-stable degree sequence regions for bipartite and directed graphs* by
Péter L. Erdős, Gábor Lippner, Na'ama Nevo, and Lajos Soukup (`arXiv:2610.35777`).

## Formalization Notes

Source: Péter L. Erdős, Gábor Lippner, Na'ama Nevo, and Lajos Soukup, *"P-stable degree sequence
regions for bipartite and directed graphs"*, `arXiv:2610.35777`
(`paper2-arXiv.tex`).

### 1. Adapted Condition `φ₃'` vs Condition `φ₃` for Unequal Class Sizes (`n ≠ m`)

- **Compiled location**: Section 5.2, `paper2-arXiv.tex`, lines 2046–2056 (adapted condition
  `φ₃'`).
- **Source statement**: After recalling condition `φ₃`,
  \[
    (\gamma_1 - \gamma_2)(\delta_1 - \delta_2) \le (2 - |X|) + \max\bigl\{
      \gamma_2(|X| - \delta_1 - 1) + \delta_2 + \gamma_1,\;
      \delta_2(|X| - \gamma_1 - 1) + \gamma_2 + \delta_1
    \bigr\},
  \]
  the adapted condition defines
  \[
    \varphi_3'[(C, D, \mathcal{F})] \equiv (\gamma_1 - \gamma_2)(\delta_1 - \delta_2) \le 2 +
    \max\bigl\{
      \gamma_2(n - \delta_1 - 1) + \delta_2 + \gamma_1 - m,\;
      \delta_2(m - \gamma_1 - 1) + \gamma_2 + \delta_1 - n
    \bigr\},
  \]
  and states that since `|X| = n + m - |F|` (with `n, m ≤ |X|`), the right-hand side of `φ₃'` is at
  most the right-hand side of `φ₃`, so every sequence satisfying `φ₃'` also satisfies `φ₃`.
- **Note**: In branch 1 of `φ₃'`, `(2 - |X|) + \gamma_2(|X| - \delta_1 - 1)` is a
  non-decreasing function of `|X|` only when `\gamma_2 \ge 1` and `|X|` is replaced uniformly by its
  lower bound `n` (`\le |X|`), which yields `2 + \gamma_2(n - \delta_1 - 1) + \delta_2 + \gamma_1 - n`
  (subtracting `n`, not `m`); symmetrically, branch 2 requires subtracting `m` rather than `n`. When
  `m < n` and `|F| = m` (so `|X| = n + m - m = n`), subtracting `m` instead of `n` in branch 1
  increases the right-hand side by `n - m > 0`, so `φ₃'` need not imply `φ₃`.
- **Formalized counterexample (`Papers.arxiv_2610_35777.alakitPrinted_not_imp_pd1_counterexample`
  in `Papers/arxiv-2610.35777/DirectedRegions.lean`)**: On `(n = 6, m = 4, f = 4)` with
  `|X| = n + m - f = 6`, `\gamma_1 = 3`, `\gamma_2 = 1`, `\delta_1 = 3`, `\delta_2 = 1`, and common
  degree sum `s = 8`, all standing region hypotheses (`0 < \gamma_2 < \gamma_1 < m`,
  `0 < \delta_2 < \delta_1 < n`, `f \le \min(n, m)`, and
  `\max(n\gamma_2, m\delta_2) < s < \min(n\gamma_1, m\delta_1)`) hold, and the triple
  `(![2, 2, 1, 1, 1, 1], ![2, 2, 2, 2], canonicalMatching 6 4 4)` lies in
  `verySimpleFFreeRegion 6 3 1 4 3 1 4` and is `F_0`-free graphic. However,
  `satisfiesAlakitPrinted 6 4 3 1 3 1` holds (`4 \le 4`), whereas `satisfiesPD1 6 3 1 3 1` fails
  (`4 \le 2` is false).
- **Formalized repairs (`DirectedRegions.lean`)**:
  1. `Papers.arxiv_2610_35777.satisfiesAlakitRepaired_imp_pd1`: replacing `- m` by `- n` in
     branch 1 and `- n` by `- m` in branch 2 (`satisfiesAlakitRepaired`) implies `satisfiesPD1` for
     all `n, m \le |X|` whenever `0 < \gamma_2` and `0 < \delta_2`.
  2. `Papers.arxiv_2610_35777.satisfiesAlakitPrinted_imp_pd1_of_eq`: when `n = m` (as in the pure
     directed graph setting `n = m = f = |X|`), `satisfiesAlakitPrinted` and
     `satisfiesAlakitRepaired` coincide and imply `satisfiesPD1`.

## Source & Attribution

- **Title**: *P-stable degree sequence regions for bipartite and directed graphs*
- **Author(s)**: Péter L. Erdős, Gábor Lippner, Na'ama Nevo, Lajos Soukup
- **Copyright**: Copyright © 2026 Péter L. Erdős, Gábor Lippner, Na'ama Nevo, Lajos Soukup (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.35777 (`arXiv:2610.35777v1`); arXiv math.CO (2026), `paper2-arXiv.tex`
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate claims, lemmas, propositions, theorems, examples, and remarks in
`paper2-arXiv.tex` (`arXiv:2610.35777`) are formalized and proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero external
`megatheorem` axioms and zero conditional conjecture hypotheses. Every paper-specific declaration
lives inside `namespace Papers.arxiv_2610_35777` and states its results on shared upstream
carriers (`SimpleGraph (U ⊕ W)`, `Matrix U W ℕ`, `Digraph V`, `TauCeti.prefixSum`, and
`Tuple.sortDesc`).

Note on background context in Section 1: the introductory discussion of rapid mixing of the switch
Markov chain cites external results of Jerrum–Sinclair and Erdős–Greenhill–Mezei–Miklós–Soltész–Soukup
motivating `P`-stability; the mathematical theorems proved in Sections 2–5 establish full
graphicality characterizations, the `(n * m)^5` perturbation ratio bound, `P`-stability of fully
graphic regions, and explicit bipartite and directed region families.

## Module Architecture

### Shared Combinatorial Prerequisites (`PaperLib/`)

- `PaperLib/Combinatorics/GaleRyser/DropIndices.lean`: drop-index reduction of the Gale–Ryser
  matrix realization criterion (Zverovich–Zverovich, 1992) for `{0, 1}` matrices with prescribed row
  and column sums (`Matrix.IsDropIndex`,
  `Matrix.exists_isZeroOneValued_antitone_iff_drop_indices`,
  `Matrix.exists_monotoneLineSum_isZeroOneValued_iff_drop_indices`).
- `PaperLib/Combinatorics/Digraph/DegreeSequence.lean`: graphicality of directed degree pairs on
  loopless digraphs (`Digraph.IsDigraphic`), the Fulkerson–Chen–Anstee subset characterization via
  Hoffman circulation (`Digraph.isDigraphic_iff_forall_subset`), and Berger's 2014 prefix/plateau
  characterization (`Digraph.bergerLHS`, `Digraph.IsBergerIndex`, `Digraph.isDigraphic_iff_berger`,
  `Digraph.bergerLHS_antitone_le`).

### Paper Formalization (`Papers/arxiv-2610.35777/`)

- `Defs.lean` (Section 2.1–2.2): bipartite subgraphs `IsBipartiteOn` on `SimpleGraph (U ⊕ W)`,
  biadjacency equivalence `bipartiteEquivZeroOneMatrix`, bidegree realizations
  `bipartiteRealizations` and `IsBipartiteGraphic`, Gale–Ryser (`isBipartiteGraphic_iff_galeRyser`)
  and Zverovich–Zverovich (`isBipartiteGraphic_iff_zverovich`), and Berger's directed criterion
  (`isDigraphic_iff_berger_drop`, `bergerSum_eq_sum_min_sub_card`,
  `isDigraphic_of_antitone_rearrangement`, `berger_antitone_rearrangement_not_necessary_fin3`).
- `PairedBipartite.lean` (Section 2.2): partial matchings `IsPartialMatching`, `F`-free bipartite
  graphs `IsFFreeBipartite`, `PartiallyPairedBipartiteGraph`, digraph representation
  `RepresentsDigraph` (`ppbgToDigraph`, `iso_of_representsDigraph`,
  `exists_representsDigraph_of_isLoopless`, `exists_active_representsDigraph_of_isNoIsolatedDigraph`
  for Lemma 2.6), and `isFFreeGraphic_iff_isDigraphic`.
- `Regions.lean` (Section 2.2–2.3): `basicRegion`, `basicBipartiteRegion`,
  `verySimpleBipartiteRegion`, `basicFFreeRegion`, `simpleFFreeRegion`, `verySimpleFFreeRegion`,
  full graphicality (`IsFullyBipartiteGraphic`, `IsFullyFFreeGraphicOn`, `IsFullyFFreeGraphic`),
  single-entry perturbations `perturbSeq`, `perturbationRatio`, `bipartitePerturbationRatio`, and
  `P`-stability (`IsPolyStableOn`, `IsPolyStableWith`, `IsPStable`).
- `LegCharacterization.lean` (Section 3): canonical partial matching `canonicalMatching` and
  monotonicity (`isFFreeGraphic_of_canonicalMatching`, Lemma 3.3), extremal `LEG` sequence `legSeq`
  and `legTriple` (Section 3, `LEG` definition), automatic regimes and sharpness (Section 3, `LEG`
  automatic-range remark), `hingeFlipLeft` and majorization smoothing
  (`isFFreeGraphic_of_isFFreeGraphic_legSeq_left`,
  `isFFreeGraphic_of_isFFreeGraphic_legSeq_right`, Lemma 3.5), `f`-monotonicity
  (`isFFreeGraphic_legTriple_of_canonicalMatching`, Lemma 3.6), and the `LEG` characterization of
  full graphicality (`isFullyFFreeGraphic_simpleFFreeRegion_iff_leg` and
  `isFullyBipartiteGraphic_basicBipartiteRegion_iff_leg`, Theorem 3.2).
- `AlternatingTrails.lean` (Section 4, Part A): `F`-free non-edge chords, `IsEdgeAbundantAltTrail`,
  `IsEdgeAbundantAltPath`, `IsWitnessTrail`, `IsWitnessPath`, cycle-shortcutting trail-to-path
  reduction (`exists_isEdgeAbundantAltPath_of_trail`), symmetric-difference Eulerian trail
  extraction (`exists_altTrail_and_path_of_realizations`, Proposition 4.3), and
  `BipartiteBlockingConfig` / `not_isFFreeGraphic_of_hasBipartiteBlocking`
  (Definition 4.5, Lemma 4.6).
- `DownwardTwist.lean` (Section 4, Part B): BFS alternating distance layers around `(u_p, w_q)`,
  structural incidence Claims 4.8–4.10, admissible downward twists and `TwistPreserved` (Claim 4.11),
  terminal downward-twist existence (`exists_terminal_downwardTwist`), region retention
  (`claim4_unperturbed_mem_basicRegion`, Claim 4.12), `finalBlockingConfig`, and existence of
  length-`≤ 9` witness paths in fully graphic regions
  (`exists_witnessPath9_of_isFullyFFreeGraphicOn_basicRegion`, Theorem 4.4).
- `PStability.lean` (Section 4, Part B): involutive alternating-path edge toggle `flipAltPath`,
  injective `5`-tuple path padding `padFive` (`padFive_injective`,
  `eq_of_flipAltPath_and_padFive_eq`), the `(n * m)^5` perturbation ratio bound
  (`perturbationRatio_le_of_isFullyFFreeGraphicOn_basicRegion`,
  `perturbationRatio_le_of_isFullyFFreeGraphicOn_basicFFreeRegion`,
  `bipartitePerturbationRatio_le_of_isFullyBipartiteGraphic_basicBipartiteRegion`, Theorem 4.1),
  union extensions to simple, very simple, and `IsPStable` families, and non-degenerate witness
  `tm_main_nonvacuous_fin6_fin5`.
- `BipartiteRegions.lean` (Section 5.1): extremal bipartite `LEG` sufficient conditions
  (`isFullyBipartiteGraphic_basicBipartiteRegion_of_legAlpha` and boundary sharpenings, Lemma 5.2),
  the very simple area-sum theorem
  (`isFullyBipartiteGraphic_verySimpleBipartiteRegion_of_area_sum`, Theorem 5.1), the product bound
  (`isFullyBipartiteGraphic_basicBipartiteRegion_of_mul_le_sum`, Theorem 5.3), the quadratic
  degree-sum criterion (`isFullyBipartiteGraphic_basicBipartiteRegion_of_quadratic`, Theorem 5.4),
  the square-root interval criterion
  (`isFullyBipartiteGraphic_verySimpleBipartiteRegion_of_sqrt_bounds`, Theorem 5.5), strict
  separation witnesses, and end-to-end `(n * m)^5` perturbation corollaries.
- `DirectedRegions.lean` (Section 5.2): analysis of `φ₃` vs `φ₃'` (see `## Formalization Notes`),
  the non-fully-graphic region example (`exampleC1`, `exampleC2`,
  `example_alakit_region_not_fullyFFreeGraphic`), the six-clause extremal directed `LEG` lemma
  (`isFullyFFreeGraphic_simpleFFreeRegion_of_dileg`, Lemma 5.8), the directed area-sum theorem
  (`isFullyFFreeGraphic_verySimpleFFreeRegion_of_elp`, `isDigraphic_of_elp`, Theorem 5.7), both
  directions of the comparison remark between `φ₃''` and `φ₃'`, and end-to-end `(n * m)^5`
  perturbation corollaries.

## Formalization Conventions

- Subtraction-bearing parameter inequalities in Section 5 (Theorem 5.1, Lemma 5.2, Theorem 5.4,
  conditions `φ₃` and `φ₃'`, Theorem 5.7, Lemma 5.8) are stated over `ℤ` via `(· : ℤ)` casts so `-`
  denotes exact integer subtraction rather than truncated natural subtraction.
- In Theorem 5.5, `Real.sqrt` arguments are guarded by explicit nonnegativity
  bounds (`((δ₁ : ℝ) - δ₂) + ((γ₁ : ℝ) - γ₂) ≤ (δ₂ : ℝ) * ((m : ℝ) - γ₁)` and `δ₁ ≤ n`).
- In the Section 5.2 Example (`paper2-arXiv.tex`, lines 2058–2070), `1 ≤ k` is included explicitly
  for `exampleC2` because at `k = 0` the length-`2 * k` blocks vanish and
  `exampleC2 n 0 = exampleC1 n 0` is non-digraphic (`exampleC2_zero_eq_exampleC1`,
  `not_isDigraphic_exampleC2_zero`).
