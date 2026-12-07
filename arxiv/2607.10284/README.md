# Rank-Refined Quantum-Behaved Particle Swarm Optimization for Quantum Molecular Generation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical formulation (Sections 2, 3, and 4.3, Eqs. (1)–(13)) of
*Rank-Refined Quantum-Behaved Particle Swarm Optimization for Quantum Molecular Generation*
(`arXiv:2607.10284`). All definitions and theorems are proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2607_10284`.

> **Scope:** The source paper is an algorithmic and experimental study with no formal theorem
> environments in the compiled TeX. This formalization faithfully captures every mathematical
> definition, objective function, and algorithmic update operator in Sections 2, 3, and 4.3
> (Eqs. (1)–(13)), proves their structural, convex-geometric, metric-projection, Pareto-optimality,
> and exact measure-theoretic transition properties, and verifies non-degenerate 9-heavy-atom
> (`D = 134`, `M = 64` and `M = 128`) benchmark witnesses. Empirical CUDA-Q 0.7.1 GPU simulation
> measurements (Section 4.1–4.3, Table 1, Figures 1–4) are experimental observations and are not
> formalized as theorems.

## Source & Attribution

- **Title**: *Rank-Refined Quantum-Behaved Particle Swarm Optimization for Quantum Molecular Generation*
- **Author(s)**: Sing-Yun Wu, Sheng Yun Wu, I-Min Chiang, Tai-Yue Li
- **Copyright**: Copyright © 2026 Sing-Yun Wu, Sheng Yun Wu, I-Min Chiang, Tai-Yue Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.10284 (`arXiv:2607.10284v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2607_10284.Defs` | Core definitions and carriers for Eqs. (1)–(13): `qmgParamDim`, `validity`, `uniqueness`, `vuFitness`, `ParamBox`, `IsGlobalMaximizer`, `sobolRescale`, `localAttractor`, `qpsoStepCoord`, `qpsoStep`, `meanBest`, `rrCorrection`, `rrMeanBest`, `rrWeight`, `RefinementConfig`, `paperRefinementConfig`, `validityIndicator`, `uniquenessIndicator`, `guidedAttractor`, `boxClip`, `propertyCloseness`, `multiObjectiveFitness`. |
| `Papers.arxiv_2607_10284.QMGObjective` | Integrality, real-valued agreement, `D(9) = 134`, and strict monotonicity of Eq. (1); bounds, telescoping identity `V * U = N_unique / N_sample`, and failure-mode non-identifiability of Eqs. (2)–(3); global maximum at `(HBA, HBD) = (4, 3)`, radial monotonicity, paper-parameter envelope, and Pareto optimality of Eqs. (12)–(13). |
| `Papers.arxiv_2607_10284.RankRefinedMeanBest` | Closed-form rank weights and affine equivariance of Eq. (9); strict rank monotonicity (`ρ > 0`); sharp convex-hull threshold `ρ ≤ 1 / M` with specialization to `ρ = 0.015` (`M ≤ 66` convex vs `M ≥ 67` extrapolative); directional separation theorem; sharp harmonic-number deviation bound `|ρ| * H_{⌊M/2⌋} * R`. |
| `Papers.arxiv_2607_10284.RefinementAndClipping` | Box convexity, bijectivity, and `U(0, 1) → U(ℓ_d, u_d)` pushforward of Eq. (6); convex-hull invariance, four-regime threshold gating, elite-independence guards, and `[0.70, 1]` RR dominance of Eqs. (10)–(11); `1`-Lipschitz non-expansiveness and exact Euclidean metric projection characterization of box clipping. |
| `Papers.arxiv_2607_10284.QPSODynamics` | Convex geometry and exact uniform law, mean, and variance of Eq. (7); exact inverse-transform `Exp(1)` law and exact `Laplace(a, α |m - x|)` transition law of Eq. (8); unbiasedness, variance `2 α^2 (m - x)^2`, `n`-th absolute central moments, exponential tail decay, characteristic function, log-Lyapunov threshold `α < exp γ` across `α ∈ [0.3, 1.2]`, and 9-heavy-atom (`D = 134`) benchmark witnesses. |
| `Papers.arxiv_2607_10284` | Root re-export umbrella for the package. |

## Equation & Result Mapping

| Source Reference (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2607_10284.*`) |
| :--- | :--- |
| §2, Eq. (1), lines 58–61 (`D = 8 + 3(N-2)(N+3)/2`, `N = 9 ⇒ D = 134`) | `qmgParamDim`, `qmgParamDim_even_dvd`, `qmgParamDim_real_eq`, `qmgParamDim_nine`, `qmgParamDim_succ`, `qmgParamDim_strictMonoOn` |
| §2, Eqs. (2)–(3), lines 66–75 (`V`, `U`, `F = V × U`) & §3.4, line 166 | `validity`, `uniqueness`, `vuFitness`, `validity_mem_Icc`, `uniqueness_mem_Icc`, `vuFitness_counts_eq_unique_ratio`, `vuFitness_mem_Icc`, `vuFitness_failure_mode_nonidentifiability` |
| §2, Eq. (4), lines 77–82 (`θ* = argmax_{θ ∈ Ω} F(θ)`) | `ParamBox`, `IsGlobalMaximizer`, `ParamBox.convex_toSet`, `isGlobalMaximizer_multiObjective_pareto_optimal` |
| §3.2, Eq. (6), lines 109–117 (`x_i^0 = ℓ + s_i ⊙ (u - ℓ)`) | `sobolRescale`, `sobolRescale_mem_box`, `sobolRescale_coord_abs_sub`, `sobolRescale_bijOn`, `sobolRescale_coord_uniform_law` |
| §3.3, Eq. (7), lines 124–129 (`a_i^t = φ_i^t ⊙ p_i^t + (1 - φ_i^t) ⊙ g^t`) | `localAttractor`, `localAttractorCoord`, `localAttractor_mem_box`, `localAttractor_dist_le`, `localAttractorCoord_law_of_lt`, `localAttractorCoord_expectation`, `localAttractorCoord_variance` |
| §3.3, Eq. (8), lines 132–146 (`x_i^{t+1} = a_i^t + b_i^t ⊙ α_t |m^t - x_i^t| ⊙ ln(1/r_i^t)`, `α ∈ [0.3, 1.2]`) | `qpsoStepCoord`, `qpsoStep`, `qpsoNoiseMeasure`, `uniformMeasure_map_log_inv`, `qpsoStepCoord_law_eq_laplace`, `qpsoStepCoord_law_eq_dirac`, `qpsoStepCoord_expectation`, `qpsoStepCoord_variance`, `qpsoStepCoord_abs_moment`, `qpsoStepCoord_expected_abs_dev`, `qpsoStepCoord_two_sided_tail`, `qpsoStepCoord_charFun`, `qpsoStep_log_lyapunov`, `qpsoStep_log_lyapunov_neg_iff`, `paper_alpha_schedule_contraction_regimes` |
| §3.3, Eq. (9), lines 148–163 (`m_RR^t`, `ρ = 0.015`) | `meanBest`, `rrCorrection`, `rrMeanBest`, `rrWeight`, `rrMeanBest_eq_weighted_sum`, `sum_rrWeight_eq_one`, `rrMeanBest_eq_affineCombination`, `rrMeanBest_map_affine`, `rrMeanBest_const`, `rrMeanBest_zero_rho`, `rrWeight_strictAnti`, `rrWeight_nonneg_iff`, `rrMeanBest_mem_convexHull`, `rrMeanBest_mem_box`, `rrMeanBest_extrapolates_of_gt_inv`, `paper_rr_convex_and_extrapolative_regimes`, `inner_rrCorrection_nonneg_of_antitone`, `inner_rrMeanBest_gt_meanBest_of_strict_gap`, `norm_rrMeanBest_sub_meanBest_le`, `norm_rrMeanBest_sub_meanBest_sharp` |
| §3.4, Eqs. (10)–(11), lines 168–197 (`m̃^t`, `𝕀_V^t`, `𝕀_U^t`, box clipping) | `RefinementConfig`, `paperRefinementConfig`, `validityIndicator`, `uniquenessIndicator`, `guidedAttractor`, `guidedAttractor_mem_convexHull`, `guidedAttractor_mem_box`, `guidedAttractor_of_neither_active`, `guidedAttractor_indep_xV_of_lt`, `guidedAttractor_indep_xU_of_lt`, `guidedAttractor_of_only_V_active`, `guidedAttractor_of_only_U_active`, `guidedAttractor_of_both_active`, `paperRefinementConfig_of_both_active`, `paperRefinementConfig_primary_weight_bounds`, `boxClip`, `boxClip_mem`, `boxClip_eq_self_of_mem`, `boxClip_idem`, `boxClip_lipschitzWith`, `boxClip_variational_ineq`, `boxClip_nearest_point` |
| §4.3, Eqs. (12)–(13), lines 273–296 (`F_MO`, `C_prop`, `λ = 0.40`, `σ = 1`) | `propertyCloseness`, `multiObjectiveFitness`, `propertyCloseness_pos`, `propertyCloseness_le_one`, `propertyCloseness_eq_one_iff`, `propertyCloseness_lt_of_dist_lt`, `multiObjectiveFitness_zero_lam`, `multiObjectiveFitness_le_vuFitness`, `multiObjectiveFitness_ge_scaled`, `multiObjectiveFitness_gt_scaled_of_pos`, `multiObjectiveFitness_eq_vuFitness_iff`, `multiObjectiveFitness_paper_bounds`, `multiObjectiveFitness_strict_pareto_mono`, `isGlobalMaximizer_multiObjective_pareto_optimal` |
| §§2–4 (9-heavy-atom benchmark witness: `D = 134`, `M = 64` and `M = 128`) | `benchmark_nine_heavy_atom_witness` |

## Formalization Notes

- **Canonical upstream carriers:** Vectors live in `EuclideanSpace ℝ (Fin D)` (`Mathlib.Analysis.InnerProductSpace.PiL2`), box clipping uses `Set.projIcc` (`Mathlib.Order.Interval.Set.ProjIcc`), convex combinations use `convexHull`, `Finset.centerMass`, and `Finset.affineCombination` (`Mathlib.Analysis.Convex.Combination`, `Mathlib.LinearAlgebra.AffineSpace.Combination`), harmonic bounds use `harmonic` (`Mathlib.NumberTheory.Harmonic.Defs`), and probabilistic update laws use `TauCeti.Probability.uniformMeasure`, `TauCeti.Probability.rademacherMeasure`, `ProbabilityTheory.expMeasure`, `TauCeti.Probability.laplaceMeasure`, and `TauCeti.Probability.integral_log_expMeasure`.
- **Rank indexing and tie-breaking in Eq. (9):** The 1-based rank index `k ∈ {1, ..., ⌊M / 2⌋}` in Eq. (9) (`main.tex`, lines 150–162) is represented using 0-based `k : Fin (M / 2)` pairing `pSorted ⟨k.val, _⟩` with `pSorted ⟨M - 1 - k.val, _⟩` and denominator `k.val + 1`. Because the paper leaves sorting tie-breaking unspecified, `rrMeanBest` accepts any fitness-sorted tuple `pSorted : Fin M → EuclideanSpace ℝ (Fin D)`.
- **Convex-hull regime transition at `ρ = 0.015`:** Theorem `rrWeight_nonneg_iff` proves that Eq. (9) yields a convex combination of personal bests if and only if `ρ ≤ 1 / M` (for `M ≥ 2`). At the paper's fixed `ρ = 0.015 = 3 / 200`, `paper_rr_convex_and_extrapolative_regimes` shows that `m_RR^t` remains inside the personal-best convex hull for `M ∈ {16, 32, 48, 64}` (`M ≤ 66`), whereas for `M ∈ {96, 128}` (`M ≥ 67`) the lowest-rank weight becomes negative and `m_RR^t` can extrapolate outside the convex hull (Theorem `rrMeanBest_extrapolates_of_gt_inv`), making the post-update box clipping (`boxClip`, Section 3.4) essential even deterministically.
- **Experimental sections:** Section 4.1–4.3 reports empirical CUDA-Q 0.7.1 quantum circuit simulation results (5,000 shots on NVIDIA V100 GPUs, Table 1, Figures 2–4). These empirical measurements are outside the scope of formal mathematical proof and are noted here for clarity.
