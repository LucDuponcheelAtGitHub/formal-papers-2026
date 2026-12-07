# Quantitative universality for products of i.i.d. random matrices

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Nikita Lvov, *"Quantitative universality for products of i.i.d. random matrices"* (`arXiv:2609.10899`; compiled source `RandomMatrixProducts-FinalDraft.tex`).

## Formalization Notes

The notes below record two minor statement discrepancies identified while formalizing Nikita Lvov, *"Quantitative universality for products of i.i.d. random matrices"* (`arXiv:2609.10899`; compiled source `RandomMatrixProducts-FinalDraft.tex`).

### 1. Remark 2.1.1: Equality Condition in `‖ξ mod 𝔪‖_q ≤ 1` at `q = 1`

- **Source location**: `RandomMatrixProducts-FinalDraft.tex`, Remark 2.1.1 (line 246).
- **Source statement**: For $\ell^q(\xi \bmod \mathfrak{m})$, the remark writes that $\ell^q(\xi \bmod \mathfrak{m}) \le 1$ with equality if and only if $\xi$ is concentrated on a single value modulo $\mathfrak{m}$.
- **Note**: By definition of a probability mass function, $\ell^1(\mu) = \sum_x \mu(x) = 1$ for *every* probability distribution $\mu$, whether or not it is concentrated at a single point. The characterization holds for all $1 < q < \infty$ and for $q = \infty$, but not at $q = 1$.
- **Counterexample**: `Papers.arxiv_2609_10899.residue_pmfLqNorm_one_counterexample` in `Papers/arxiv_2609_10899/SingleMatrixEstimate.lean` (built on `ProbabilityTheory.pmfLqNorm_one_uniformFintype_fin_two` in `PaperLib/Probability/ProbabilityMassFunction/TotalVariation.lean`) exhibits `ξ = PMF.uniformFintype (ZMod 2)` satisfying `pmfLqNorm 1 (ξ.map (IsLocalRing.residue (ZMod 2))) = 1` alongside `NotConcentratedModMaximalIdeal (ZMod 2) ξ` and `NotAffineProperSubring (ZMod 2) ξ`.
- **Amended formalization**: `Papers.arxiv_2609_10899.residue_pmfLqNorm_eq_one_iff` requires `1 < q`, while `Papers.arxiv_2609_10899.residue_pmfLInfNorm_eq_one_iff` treats `q = ∞`.

### 2. Subsection 2.4: Clamped vs. Unclamped Exponent for Wide Rectangular Matrices

- **Source location**: `RandomMatrixProducts-FinalDraft.tex`, Subsection 2.4 (lines 597–611, display on line 605).
- **Source statement**: When specializing equation (2.2) (lines 255–273) to a $k$-tuple of rectangular $m_i \times n_i$ matrices over $\mathbb{Z}/p^a\mathbb{Z}$, line 605 writes the factor $p^{a(m_i - n_i)}$ in place of $p^{\max(a(m_i - n_i), 0)}$.
- **Note**: For wide matrices with $m_i < n_i$, the unclamped factor $p^{a(m_i - n_i)}$ decays exponentially in $n_i$, forcing the right-hand side to vanish as $n_i \to \infty$ even when the total variation distance of a right-invariant statistic remains bounded below. Indeed, for $k = 1$, $R = \mathbb{Z}/5\mathbb{Z}$ ($p = 5$, $a = 1$), $m_1 = 1$, $\varepsilon = 1/2$, and $\xi$ uniform on $\{0, 1\}$, the factor $e^{(1 + n)/2} 5^{1 - n}$ decays faster than $(1/2)^n$, whereas the probability that a $1 \times n$ matrix is identically zero (unique among $1 \times n$ matrices in having cokernel $\mathbb{Z}/5\mathbb{Z}$) is $(1/2)^n$ under $\xi$ versus $(1/5)^n$ under the uniform distribution.
- **Counterexample**: `Papers.arxiv_2609_10899.rect_zmod_unclamped_exponent_counterexample` in `Papers/arxiv_2609_10899/RectangularUniversality.lean` proves unconditionally (under standard Lean axioms) that for $R = \mathbb{Z}/5\mathbb{Z}$, $\xi$ uniform on $\{0, 1\}$ satisfies both `NotConcentratedModMaximalIdeal (ZMod (5 ^ 1)) ξ` and `NotAffineProperSubring (ZMod (5 ^ 1)) ξ`, yet no constant $C \in \mathbb{R}$ makes the unclamped total variation inequality hold for all $n \ge 1$.
- **Amended formalization**: `Papers.arxiv_2609_10899.rectZModErrorBound` uses the clamped exponent $p^{\max(a(m_i - n_i), 0)}$ from equation (2.2), used across `rect_zmod_telescoping_tvDist_lt` and its corollaries; `Papers.arxiv_2609_10899.rect_zmod_tall_tvDist_lt` confirms that the unclamped exponent $p^{a(m_i - n_i)}$ holds verbatim whenever $n_i \le m_i$ for every factor.

## Source & Attribution

- **Title**: *Quantitative universality for products of i.i.d. random matrices*
- **Author(s)**: Nikita Lvov
- **Copyright**: Copyright © 2026 Nikita Lvov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.10899 (`arXiv:2609.10899v1`); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations compile cleanly in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms or `sorry`s:

- **Unconditional results (standard Lean axioms)**: algebraic matrix-product and telescoping identities, Haar invariance and absorption laws, total variation contraction (`pmfTvDist_mul_left_le`, `pmfTvDist_mul_right_le`), inductive telescoping bounds (`heterogeneousMatrixProd_haar_tvDist_lt`, `telescopingTuplePMF_tvDist_lt`, `pmfTvDist_rectTelescopingTuplePMF_lt`), right-invariant deduction steps (`product_rightSLInvariant_tvDist_lt`, `partialProd_rightSLInvariant_tvDist_lt`, `colSpanFlag_partialProd_tvDist_lt`), the projective quotient flag tower, constant monotonicity (`cConstantUpperBound_mono_a`, `kConstantDecayExponent_quotMaxPow_mono`), concrete non-vacuity witnesses (`nonVacuity_zmod_nine`, `nonVacuity_dualNumber_zmod_three`, `nonVacuity_zmod_nine_colSpanFlag_strict`), and the counterexamples in `## Formalization Notes`.
- **Conditional quantitative universality**: the paper derives quantitative multi-matrix product and flag bounds from a single-matrix estimate established in the companion unrefereed preprint Nikita Lvov, *"Universality results for random matrices over finite local rings"* (`arXiv:2601.10821`, 2026, Theorem 1.1(C)). Accordingly, quantitative theorems are stated conditionally either on explicit single-matrix estimate hypotheses (`ProbabilityTheory.SingleMatrixLocalRingEst`, `ProbabilityTheory.SingleMatrixZModRectEst`, `SingleMatrixZModSquareEst`) or on the named hypothesis `ProbabilityTheory.LvovLocalRingUniversalityHypothesis` defined in `PaperLib.Probability.DiscreteRandomMatrix.FiniteLocalRing`.

## Module Map

### Supporting Shared Modules (`PaperLib`)

| Module | Contents |
|:--- |:--- |
| `PaperLib.Probability.ProbabilityMassFunction.TotalVariation` | Discrete `PMF` total variation distance (`pmfTvDist`) bridging `MeasureTheory.tvDist` and `ProbabilityTheory.probTvDist`, finite-sum expansion, triangle inequality, data-processing inequalities, discrete $\ell^q$/$\ell^2$/$\ell^\infty$ norms (`pmfLqNorm`, `pmfL2Norm`, `pmfLInfNorm`), Dirac characterizations, and Cauchy–Schwarz floor. |
| `PaperLib.Probability.DiscreteRandomMatrix.FiniteLocalRing` | `Matrix.specialLinearSubgroup`, `E_n(R) ≤ SL_n(R)`, finite-ring i.i.d./uniform/Haar matrix ensembles (`iidMatrixPMF`, `uniformMatrixPMF`, `haarSubgroupPMF`, `haarElementaryPMF`, `haarSLPMF`), Haar invariance, `ZMod (p ^ a)` residue-field and additive-subgroup structure, non-degeneracy predicates (`NotConcentratedModMaximalIdeal`, `NotAffineProperSubring`), Fourier bounds (`pmfAddCharExpect`, `maxNonUnitFourierNorm`, `kConstantUpperBound`), and `LvovLocalRingUniversalityHypothesis`. |

### Paper Modules (`Papers.arxiv_2609_10899`)

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| `Papers.arxiv_2609_10899.MatrixEnsembles` | Setup (§1.2, §2.2–2.4) | `IsRightSLInvariant`, `IsRightGLInvariant`, `colSpan`, `CokernelMod`, `CokernelIsoClass`, `partialProd`, `colSpanFlag`, `cokernelPartialProdTransition`, `telescopingTuple`, `telescopingTuplePMF`, `RectTuple`, `rectPartialProd`, `rectTelescopingTuple`, `rectColSpanFlag`. |
| `Papers.arxiv_2609_10899.SingleMatrixEstimate` | §2.1, §2.5 | `residue_pmfLqNorm_le_one`, `residue_pmfLqNorm_eq_one_iff`, `residue_pmfLqNorm_one_counterexample`, `singleMatrixLocalRingEst_of_subgroup`, `SingleMatrixZModSquareEst`, `singleMatrixZModRectEst_of_localRing`, `singleMatrixZModSquareEst_of_rect`, `kConstantDecayExponent`, `HasZModFourierDecay`, `cConstantUpperBound`, `exists_cConstant_bound_of_lvov`, `cConstantUpperBound_mono_a`, `zmod_pow_residue_norms_invariant`. |
| `Papers.arxiv_2609_10899.ProductUniversality` | §1.2, §2.2 | `pmfTvDist_mul_left_le`, `pmfTvDist_mul_right_le`, `pmfTvDist_mul_indep_le`, `heterogeneousMatrixProd_haar_tvDist_lt`, `iidMatrixProd_haarSL_tvDist_lt`, `exists_exp_decay_iidMatrixProd_haarSL_tvDist_lt_of_lvov`, `product_rightSLInvariant_tvDist_lt`, `product_cokernelIsoClass_tvDist_lt`, `product_colSpan_tvDist_lt`, `product_det_tvDist_lt`, `extratheorem_localRing_product_haar_tvDist`, `extratheorem_localRing_product_cokernelIsoClass_tvDist`. |
| `Papers.arxiv_2609_10899.FlagUniversality` | §1.2, §2.3 | `telescopingTuplePMF_step_tvDist_le`, `telescopingTuplePMF_tvDist_lt`, `slTelescopingTuplePMF_zmod_tvDist_lt`, `partialProd_rightSLInvariant_tvDist_lt`, `joint_colSpan_cokernel_det_partialProd_tvDist_lt`, `cokernel_partialProd_seq_tvDist_lt`, `colSpanFlag_partialProd_tvDist_lt`, `cokernel_tower_congr_of_colSpanFlag_eq`, `cokernel_seq_tvDist_exp_decay_of_lvov`, `exists_expGrowing_cokernel_seq_universality`. |
| `Papers.arxiv_2609_10899.RectangularUniversality` | §2.4 | `pmfTvDist_rectTelescopingTuplePMF_lt`, `rectZModErrorBound`, `rect_zmod_telescoping_tvDist_lt`, `rect_zmod_partialProd_invariant_tvDist_lt`, `rect_zmod_colSpanFlag_tvDist_lt`, `rect_zmod_prod_cokernel_tvDist_lt`, `rect_zmod_tall_tvDist_lt`, `rect_zmod_unclamped_exponent_counterexample`. |
| `Papers.arxiv_2609_10899.GeneralLocalRingUniversality` | §2.6 | `localRing_square_telescoping_tvDist_lt`, `localRing_square_colSpanFlag_tvDist_lt`, `exists_localRing_square_partialProd_exp_decay_of_lvov`, `rectLocalRingErrorBound`, `localRing_rect_telescoping_tvDist_lt`, `localRing_rect_colSpanFlag_tvDist_lt`, `QuotMaxPow`, `quotMaxPow_residue_norms_invariant`, `kConstantUpperBound_quotMaxPow_mono`, `kConstantDecayExponent_quotMaxPow_mono`, `nonVacuity_zmod_nine`, `nonVacuity_dualNumber_zmod_three`, `nonVacuity_zmod_nine_colSpanFlag_strict`. |
