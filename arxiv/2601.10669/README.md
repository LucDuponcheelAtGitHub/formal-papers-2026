# On Necessary and Sufficient Conditions for Fixed Point Convergence: A Contractive Iteration Principle

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of Vasil Zhelinski's paper *On Necessary and Sufficient Conditions for Fixed Point Convergence: A Contractive Iteration Principle* (`arXiv:2601.10669v1`).

## Source & Attribution

- **Title**: *On Necessary and Sufficient Conditions for Fixed Point Convergence: A Contractive Iteration Principle*
- **Author(s)**: Vasil Zhelinski
- **Copyright**: Copyright © 2026 Vasil Zhelinski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.10669 (`arXiv:2601.10669v1`); arXiv math.FA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all compiled definitions, theorems, lemmas, corollaries, propositions, and worked examples of `arXiv:2601.10669v1` (`Zhelinski.tex`, Sections 1–5) under standard Lean axioms, inside `namespace Papers.arxiv_2601_10669`, using canonical `Mathlib` and `PaperLib` carriers (`MetricSpace`, `CompleteSpace`, `ContractingWith`, `lp (fun _ : ℕ+ ↦ ℝ) 1`, `EuclideanSpace ℝ (Fin 2)`, `IsMeirKeelerContraction`, `IsHardyRogersContraction`, `IsHardyRogersFiveContraction`, `IsKannanContraction`, `IsChatterjeaContraction`):

- **Section 1 (Introduction and Preliminaries)**: Theorem 1 (Hardy–Rogers fixed-point theorem, recalled from `PaperLib.Topology.FixedPoint.HardyRogers`), Theorem 2 (Meir–Keeler fixed-point theorem, recalled from `PaperLib.Topology.FixedPoint.MeirKeeler`), Theorem 3 (Bryant's contractive iterate fixed-point theorem), and Theorem 4 (Sehgal's and Guseman's pointwise contractive iterate fixed-point theorems).
- **Section 2 (Main Result) & Section 4 (Proof of Main Result)**: Definition 1 (`IsUniversalIterativeContraction`, Eqs. (4)–(5)), Theorem 5 (characterization of global orbit convergence to a unique fixed point on nonempty complete metric spaces), Theorem 6 (characterization of pointwise orbit convergence to fixed points via closed $T$-invariant complete covers), and Theorem 7 (quantitative geometric error bounds along the self-contractive subsequence $p_n$ and its tail, proved for arbitrary valid self-step witnesses as well as chosen witnesses).
- **Section 3 (Auxiliary Results)**: Lemma 1 (quantitative tail bound and Cauchy property of orbits), Lemma 2 (existence of a common orbit limit on nonempty complete metric spaces), Lemma 3 (fixed-point property of orbit limits), Corollary 1 (positive distance from any non-limit point to a convergent sequence), and Lemma 4 (sufficiency of global orbit convergence to a fixed point for universal iterative contractivity for every $k \in (0, 1)$).
- **Section 5 (Examples)**:
  - Proposition 1 (iterate contraction via derivative products along orbits on real intervals) and Example 1 (analysis of $T(x) = 1.5 + x - \frac{3}{1 + e^{-x}} + 0.5\cos(x/2)$ on $\mathbb{R}$, contraction constant $k = 0.62$, explicit witness sequence $p_1 = 10, p_2 = 11, \dots, p_n = 9 + n$ starting from $u = 8.5$, and quantitative error estimates via Theorem 7).
  - Example 2 (diagonal affine contraction on $\ell_1(\mathbb{N}_+)$ with constant $k = 1/2$ that fails Meir–Keeler, Hardy–Rogers—both 3-parameter and 5-parameter, hence also Banach, Kannan, and Chatterjea—and Guseman contraction conditions).
  - Example 3 (planar map $T(x, y) = \bigl(\frac{x}{1 + 5xy\cos(\frac{\pi}{2}x)}, y\bigr)$ on $U = [0, 1) \times (0, 1] \subset \mathbb{R}_2^2$ with uncountably many fixed points $(0, y)$, proved convergent from every initial point via Theorem 6 and closed horizontal slices $S^y_r$).
  - Example 4 (self-map $T(x) = x - 2\frac{(x - 1)^2}{2x - 3}\sin\bigl(\frac{\pi}{1 - x}\bigr)$ on $I = [1/2, 1)$ exhibiting the explicit orbit $x_n = \frac{4n - 1}{4n + 1} \to 1 \notin I$, ruling out any closed-in-$I$ complete $T$-invariant cover for every $k \in \mathbb{R}$, and deducing failure of orbit convergence in $I$ via Theorem 6).

## Section-to-Module Map

| Source Item (`Zhelinski.tex`, `arXiv:2601.10669v1`) | Lean Module | Key Declarations (`Papers.arxiv_2601_10669.*`) |
| :--- | :--- | :--- |
| Section 1, Theorem 1 (Hardy–Rogers, Eq. (1)) | `Papers/arxiv_2601_10669/SequenceCounterexample.lean` | `hardyRogers_fixedPt` |
| Section 1, Theorem 2 (Meir–Keeler, Eq. (2)) | `Papers/arxiv_2601_10669/SequenceCounterexample.lean` | `meirKeeler_fixedPt` |
| Section 1, Theorem 3 (Bryant, Eq. (3)) | `Papers/arxiv_2601_10669/SequenceCounterexample.lean` | `bryant_fixedPt` |
| Section 1, Theorem 4 (Sehgal / Guseman) | `Papers/arxiv_2601_10669/SequenceCounterexample.lean` | `IsGusemanContraction`, `guseman_fixedPt`, `sehgal_fixedPt` |
| Section 2, Definition 1 (Eqs. (4)–(5)) | `Papers/arxiv_2601_10669/ContractiveIteration.lean` | `IsUniversalIterativeContraction`, `selfOrbitSeqOf`, `orbitBoundOf`, `IsUniversalIterativeContraction.selfStep`, `IsUniversalIterativeContraction.selfOrbitSequence`, `IsUniversalIterativeContraction.orbitBound` |
| Section 2, Theorem 5 | `Papers/arxiv_2601_10669/ContractiveIteration.lean` | `universalIterativeContraction_iff_existsUnique_fixedPt` |
| Section 2, Theorem 6 | `Papers/arxiv_2601_10669/ContractiveIteration.lean` | `exists_closed_cover_universalIterativeContraction_iff` |
| Section 2, Theorem 7 | `Papers/arxiv_2601_10669/ContractiveIteration.lean` | `dist_fixedPt_selfOrbitSeqOf_le`, `dist_fixedPt_iterate_of_le`, `sSup_dist_fixedPt_iterate_of_le`, `IsUniversalIterativeContraction.dist_fixedPt_selfOrbitSequence_le`, `IsUniversalIterativeContraction.sSup_dist_fixedPt_iterate_le` |
| Section 3, Lemma 1 | `Papers/arxiv_2601_10669/ContractiveIteration.lean` | `dist_selfOrbitSeqOf_add_le`, `sSup_dist_selfOrbitSeqOf_le`, `IsUniversalIterativeContraction.sSup_dist_selfOrbitSequence_le`, `IsUniversalIterativeContraction.cauchySeq_iterate` |
| Section 3, Lemma 2 | `Papers/arxiv_2601_10669/ContractiveIteration.lean` | `IsUniversalIterativeContraction.exists_forall_tendsto_iterate` |
| Section 3, Lemma 3 | `Papers/arxiv_2601_10669/ContractiveIteration.lean` | `IsUniversalIterativeContraction.isFixedPt_of_tendsto_iterate` |
| Section 3, Corollary 1 | `Papers/arxiv_2601_10669/ContractiveIteration.lean` | `sInf_dist_pos_of_tendsto` |
| Section 3, Lemma 4 | `Papers/arxiv_2601_10669/ContractiveIteration.lean` | `isUniversalIterativeContraction_of_tendsto_iterate` |
| Section 5, Proposition 1 | `Papers/arxiv_2601_10669/DifferentiableIterates.lean` | `dist_iterate_le_of_prod_derivWithin_le`, `dist_iterate_le_of_prod_deriv_le` |
| Section 5, Example 1 (Eqs. (10)–(13)) | `Papers/arxiv_2601_10669/DifferentiableIterates.lean` | `exampleOneMap`, `abs_deriv_exampleOneMap_le`, `abs_deriv_exampleOneMap_le_of_mem_Icc`, `exampleOneMap_sub_self_mem_Icc_of_gt_three`, `exampleOneMap_sub_self_mem_Icc_of_lt_neg_one`, `mapsTo_exampleOneMap_Icc` |
| Section 5, Example 1 (Eq. (14) & Theorem 7 bounds) | `Papers/arxiv_2601_10669/ExampleOneError.lean` | `exampleOneEntryStep`, `iterate_exampleOneMap_mem_Icc_neg_one_three`, `isUniversalIterativeContraction_exampleOneMap`, `existsUnique_fixedPt_exampleOneMap`, `exampleOneSelfStep`, `selfOrbitSeqOf_exampleOneMap_eight_point_five`, `dist_fixedPt_exampleOneMap_concrete_le`, `sSup_dist_fixedPt_exampleOneMap_concrete_le`, `orbitBoundOf_exampleOneMap_eight_point_five_le` |
| Section 5, Example 2 (Eq. (15)) | `Papers/arxiv_2601_10669/SequenceCounterexample.lean` | `l1DiagonalFixedPt`, `l1DiagonalMap`, `isUniversalIterativeContraction_l1DiagonalMap`, `not_isMeirKeelerContraction_l1DiagonalMap`, `not_isHardyRogersContraction_l1DiagonalMap`, `not_isHardyRogersFiveContraction_l1DiagonalMap`, `not_contractingWith_l1DiagonalMap`, `not_isKannanContraction_l1DiagonalMap`, `not_isChatterjeaContraction_l1DiagonalMap`, `not_isGusemanContraction_l1DiagonalMap` |
| Section 5, Example 3 (Eqs. (16)–(19)) | `Papers/arxiv_2601_10669/PlanarFixedPoints.lean` | `planarDomain`, `planarMap`, `planarSlice`, `isUniversalIterativeContraction_planarSlice`, `planarMap_tendsto_fixedPt` |
| Section 5, Example 4 | `Papers/arxiv_2601_10669/NonconvergentInterval.lean` | `nonconvergentInterval`, `nonconvergentMap`, `nonconvergentOrbitSeq`, `no_closed_cover_universalIterativeContraction_nonconvergentInterval`, `not_tendsto_fixedPt_nonconvergentMap_three_fifths`, `exists_not_tendsto_fixedPt_nonconvergentMap` |

## Formalization Notes

- **Nonemptiness hypothesis (`[Nonempty X]`)**: Following standard mathematical convention in metric fixed-point theory, the existence statements in Theorems 1–5 and Lemma 2 implicitly assume the ambient complete metric space $(X, \rho)$ is nonempty; in Lean this assumption is stated explicitly via the `[Nonempty X]` typeclass hypothesis.
