# Normalized Orbit Frames and Essential Spectrum, II (`arXiv:2610.19545v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of James Tian, *Normalized Orbit Frames and Essential Spectrum, II* (`arXiv:2610.19545v1`, `orbit2.tex`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no custom axioms. The Bownik–Londner syndetic Riesz selector theorem (`InnerProductSpace.bownikLondner_selector` / `InnerProductSpace.bownikLondner_selector_nat_factor`, corresponding to Marcin Bownik and Itay Londner, *"On syndetic Riesz sequences"*, *Israel Journal of Mathematics* 233 (2019), no. 1, 113–131, Theorem 3.8) is proved inside `PaperLib` (`PaperLib/Analysis/FeichtingerPartition/BownikLondner.lean`) under standard Lean axioms rather than assumed as an external axiom.

## Source & Attribution

- **Title**: *Normalized Orbit Frames and Essential Spectrum, II*
- **Author(s)**: James Tian
- **Copyright**: Copyright © 2026 James Tian (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.19545 (`arXiv:2610.19545v1`); arXiv math.FA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 2 (`FiniteScaling.lean`)**: Finite normalized-orbit identities, tight-frame column-sum necessity (`tightFrame_bound_and_col_sum_of_isTightFrame`), the Section 2 unnumbered Remark diagonal and off-diagonal frame-operator formulas (`inner_single_frameOperator_finiteNormalizedOrbit`, `inner_single_frameOperator_finiteNormalizedOrbit_self`), and existence of positive unit-norm coordinate weights via log-sum-exp minimization (`lem_2_1`, Lemma 2.1).
- **Section 3 (`LimitWeights.lean`)**: Subsequence compactness in $[0, 1]^{\mathbb{N}}$, dominated convergence for nondecreasing radii, and proof that $\sum_{j \ge 0} (1 - r_j^2) = \infty$ forces zero mass defect $1 - \sum_{j \ge 0} g_j^2 = 0$, strict positivity $g_j > 0$, and infinite column sums $\sum_{n \ge 0} g_j^2 r_j^{2n} / m_n = Q$ (`exists_limitWeights_of_subseq`, `prop_3_1`, Proposition 3.1).
- **Section 4 operator/reindexing API, strong column convergence, and `(1) → (2)` necessity (`NormalizedOrbit.lean`, `MonotoneSufficiency.lean`)**: Normalized orbit API (`normalizedOrbit`, `iterate_ne_zero_of_isHilbertFrame_normalizedOrbit`), diagonal normal operator characterization on $\ell^2(\mathbb{N}, \mathbb{C})$ (`isStarNormal_diagonalCLM`, `eq_diagonalCLM_of_apply_single`), permutation reindexing into nondecreasing order (`monotone_reindex_equiv`, `lpPermLinearIsometryEquiv`), strong $\ell^2$ convergence from coordinatewise convergence plus unit norm (`tendsto_lp_two_of_tendsto_coord_of_norm_eq_one`), trace-class necessity (`thm_4_3_diverges_of_isHilbertFrame`), and convergent-radii sharpness (`not_isHilbertFrame_normalizedOrbit_geometric`).
- **Section 4 Fourier angle selection (`AngleSelection.lean`)**: Self-adjoint frame-operator perturbation equivalence (`frameBounds_iff_norm_frameCLM_sub_le`), discrete-Fourier angle selection on $\mathbb{Z}/(QK)\mathbb{Z}$ (`prop_4_1`, `prop_4_1_frameCLM_norm_le`, `exists_finiteNormalizedOrbit_isHilbertFrame`, Proposition 4.1), using `InnerProductSpace.bownikLondner_selector_nat_factor` (proved in `PaperLib/Analysis/FeichtingerPartition/BownikLondner.lean` under standard Lean axioms).
- **Section 4 `(2) → (1)` sufficiency and main theorem (`MonotoneSufficiency.lean`, `MainTheorem.lean`)**: Infinite-orbit sufficiency for nondecreasing and general prescribed radii with uniform integer redundancy $Q = Q(\varepsilon)$ (`exists_normalizedOrbit_frame_of_monotone`, `thm_4_3_uniform`, Equations (4.6)–(4.8) in the proof of Theorem 4.3), the main equivalence and quantitative frame-bound theorem (`thm_4_3`, Theorem 4.3), and an explicit harmonic-defect witness $r_j = 1 - 1 / (j + 2)$ (`exists_normalizedOrbit_frame_harmonic`).
- **Remark 4.2 (literature note)**: Remark 4.2 of the paper is an expository literature remark noting a subsequent selector-theorem improvement reducing the block-size exponent from $\varepsilon^{-4}$ to $\varepsilon^{-2}$ (so $Q$ may be chosen of order $\varepsilon^{-2}$).

## Section-to-Module Mapping

| Source section / statement | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section 2 (Lemma 2.1, unnumbered Remark) | `Papers/arxiv_2610_19545/FiniteScaling.lean` | `finiteNormalizedOrbit`, `tightFrame_bound_and_col_sum_of_isTightFrame`, `inner_single_frameOperator_finiteNormalizedOrbit`, `lem_2_1`, `finiteScalingWeights` |
| Section 3 (Proposition 3.1) | `Papers/arxiv_2610_19545/LimitWeights.lean` | `exists_limitWeights_of_subseq`, `prop_3_1` |
| Section 4 (Theorem 4.3, `(1) → (2)` & reindexing) | `Papers/arxiv_2610_19545/NormalizedOrbit.lean` | `normalizedOrbit`, `isStarNormal_diagonalCLM`, `monotone_reindex_equiv`, `lpPermLinearIsometryEquiv`, `thm_4_3_diverges_of_isHilbertFrame`, `not_isHilbertFrame_normalizedOrbit_geometric` |
| Section 4 (Proposition 4.1) | `Papers/arxiv_2610_19545/AngleSelection.lean` | `finiteModulatedOrbit`, `frameBounds_iff_norm_frameCLM_sub_le`, `prop_4_1`, `prop_4_1_frameCLM_norm_le`, `exists_finiteNormalizedOrbit_isHilbertFrame` |
| Section 4 (Equations (4.6)–(4.8), monotone sufficiency) | `Papers/arxiv_2610_19545/MonotoneSufficiency.lean` | `tendsto_lp_two_of_tendsto_coord_of_norm_eq_one`, `exists_normalizedOrbit_frame_of_monotone` |
| Section 4 (Theorem 4.3) | `Papers/arxiv_2610_19545/MainTheorem.lean` | `thm_4_3_uniform`, `thm_4_3`, `exists_normalizedOrbit_frame_harmonic` |
| Umbrella export | `Papers/arxiv_2610_19545.lean` | Re-exports all six submodules |
