# TR-SSQP: A Trust-Region Method for Constrained Stochastic Optimization under Heavy-Tailed Noise

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *TR-SSQP: A Trust-Region Method for Constrained Stochastic Optimization under Heavy-Tailed Noise* by Haoxuan Wang, Yuchen Fang, and Sen Na (`arXiv:2609.30732` / `arXiv:2609.30732v1`).

## Formalization Notes

Source: Haoxuan Wang, Yuchen Fang, and Sen Na, *TR-SSQP: A Trust-Region Method for Constrained Stochastic Optimization under Heavy-Tailed Noise*, `arXiv:2609.30732` (`arXiv:2609.30732v1`).

None.

## Source & Attribution

- **Title**: *TR-SSQP: A Trust-Region Method for Constrained Stochastic Optimization under Heavy-Tailed Noise*
- **Author(s)**: Haoxuan Wang, Yuchen Fang, Sen Na
- **Copyright**: Copyright © 2026 Haoxuan Wang, Yuchen Fang, Sen Na (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.30732 (`arXiv:2609.30732` / `arXiv:2609.30732v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every mathematical definition, algorithmic construction, remark, intermediate lemma, and main convergence theorem in Sections 1–3 and Appendices A–C of `arXiv:2609.30732v1` is formalized and proved inside `namespace Papers.arxiv_2609_30732` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero imported megatheorems and zero open-conjecture or conditional preprint hypotheses.

Section 4 (*Numerical Experiments*) and Appendix D (*Additional Experimental Details and Results*) report empirical benchmark curves and summary tables on CUTEst problems and constrained logistic regression and contain no mathematical theorems, propositions, lemmas, or corollaries.

## Module Map

### Paper Modules (`Papers/arxiv_2609_30732/`)

- `Papers/arxiv_2609_30732/Defs.lean`: Equality-constrained stochastic optimization problem `EqualityConstrainedStochOpt`, Jacobian matrix conversion `jacobianMatrix`, orthonormal null-space bases `IsNullSpaceBasis`, least-squares dual multiplier `lagrangianMultiplier`, projected optimality residual `optResidual`, stacked KKT vector `kktVector`, exact `ℓ₂` merit function `lyapunovFun`, Byrd–Omojokun normal/tangential step decomposition (`minNormNormalDir`, `relaxationFactor`, `normalStep`, `tangentialRadius`, `tangentialSubQuad`, `tangentialCauchyPoint`, `IsFractionalCauchyDecrease`), polynomial schedules (`scheduleRadius`, `scheduleMomentum`, `scheduleBatch`, `TrSsqpSchedule`, `IsScheduleExponents`), `TR-SSQP` sample-path trajectories (`TrSsqpTrajectory`), regularity assumption `IsRegularity`, and heavy-tailed stochastic oracle assumption `IsHeavyTailedOracle`.
- `Papers/arxiv_2609_30732/CauchyStep.lean`: Constructive existence of an orthonormal null-space basis `canonicalNullSpaceBasis` under uniform Gram bounds, closed-form tangential Cauchy sufficient decrease `tangentialSubQuad_cauchyPoint_le`, strict linear feasibility reduction `norm_add_mulVec_fullStep_sub_norm_neg`, dual-multiplier formulation `tangentialSubQuad_cauchyPoint_le_lagrangianGrad`, and basis invariance of the primal tangential Cauchy step `mulVec_tangentialCauchyPoint_eq_primalTangentialCauchyStep`.
- `Papers/arxiv_2609_30732/LyapunovRecursion.lean`: Normal and tangential reduction estimates `normal_tangent_contribution`, local model reduction bound `localModelReduction_ge`, and pathwise `ℓ₂`-merit Lyapunov recursion `lyapunov_recursion`.
- `Papers/arxiv_2609_30732/ConditionalDropInfo.lean`: Strong measurability and Bochner integrability of trajectory gradients, mini-batch averages, momentum vectors, and tracking errors, together with the Banach-valued conditional expectation drop-information theorem `condExp_eq_of_condIndep_of_stronglyMeasurable_sup`.
- `Papers/arxiv_2609_30732/IntraBatchMartingale.lean`: Euclidean vector martingale-difference moment inequality `vector_mds_inequality` for `p ∈ [1, 2]` (constant `2 * √2`) and the lexicographic intra-batch martingale bound `intraBatch_martingale_bound`.
- `Papers/arxiv_2609_30732/TrackingError.lean`: Momentum tracking-error unrolling `trackingError_unroll`, subharmonic and harmonic polynomial contraction-product rates (`polynomial_product_rate_subharmonic`, `polynomial_product_rate_harmonic`), finite-`p`-th-moment tracking-error expectation bound `trackingError_expectation_bound`, weighted tracking-error summability `trackingError_weighted_summable`, and exponent trade-off equivalences (`isScheduleExponents_iff_split`, `isScheduleExponents_of_large_a3`, `isScheduleExponents_universal_fixed_batch`).
- `Papers/arxiv_2609_30732/GlobalConvergence.lean`: Square-summability and non-summability of trust-region radii, almost-sure summability of `Δ_k ‖e_k‖` and `Δ_k ‖∇ℒ_k‖`, `liminf` KKT stationarity `liminf_kkt_residual_eq_zero_ae`, null-space projector and residual step-Lipschitz bounds (`norm_kerProjector_jacobian_step_le`, `norm_optResidual_step_le`, `norm_constraint_step_le`), and full almost-sure KKT convergence (`tendsto_norm_optResidual_zero_ae`, `tendsto_norm_constraint_zero_ae`, `tendsto_kkt_residual_zero_ae`, `tendsto_norm_kktVector_zero_ae`).
- `Papers/arxiv_2609_30732/CauchyTrajectory.lean`: Constructive `TR-SSQP` Cauchy-point trajectory generator `cauchyTrajectory`, automatic pathwise constraint boundedness `norm_constraint_le_of_lipschitzOnWith` for globally `C^{1,1}` constraints when `a₁ > 1 / 2`, and an explicit symmetric heavy-tailed probability law `heavyTailLaw` on `ℝ` with finite `p = 3 / 2` moment and infinite variance (`not_integrable_sq_heavyTailLaw`).
- `Papers/arxiv_2609_30732/NonVacuity.lean`: Concrete `d = 2, m = 1` nonconvex smooth objective `witnessObj` with a nonlinear curved equality constraint `witnessConstr` on the infinite product probability space `(HeavySampleSpace, heavyMeasure)` driven by i.i.d. heavy-tailed noise (`p = 3 / 2`, `σ₀ > 0`, infinite variance), jointly instantiating all hypotheses and concluding almost-sure KKT convergence (`exists_heavyTailed_nonconvex_trSsqp_convergence`).

### Supporting `PaperLib` Modules

- `PaperLib/Probability/Martingale/VectorMoment.lean`: General Euclidean vector-valued martingale-difference `L¹`–`L^p` moment inequalities (`MeasureTheory.integral_norm_sum_range_rpow_le_of_condExp_eq_zero`, `MeasureTheory.integral_norm_sum_Icc_rpow_le_of_condExp_eq_zero`) proved via smooth `√(‖x‖² + δ²)` regularization and conditional Jensen's inequality under standard Lean axioms.
- `PaperLib/Probability/StochasticApproximation/ContractionRate.lean`: Subharmonic and harmonic polynomial contraction-recursion `limsup` and `O(ν_k^q)` rate bounds (`ProbabilityTheory.limsup_div_rpow_le_of_contraction_subharmonic`, `ProbabilityTheory.limsup_div_rpow_le_of_contraction_harmonic`, `ProbabilityTheory.exists_le_mul_rpow_of_contraction_subharmonic`), stretched-exponential damping summability `ProbabilityTheory.summable_poly_mul_prod_one_sub`, and deterministic `liminf`-to-`lim` promotion `ProbabilityTheory.tendsto_zero_of_summable_mul_of_abs_step_lip` under standard Lean axioms.

## Main Source Correspondence

| Source item (`arXiv:2609.30732v1`) | Lean declaration(s) in `Papers.arxiv_2609_30732` |
|:--- |:--- |
| Algorithm 1 | `TrSsqpSchedule`, `TrSsqpTrajectory`, `cauchyTrajectory` |
| Lemma 2.1 & Remark 2 (Feasibility vs. Optimality, Eq. (9)) | `tangentialSubQuad_cauchyPoint_le`, `norm_add_mulVec_fullStep_sub_norm_neg`, `tangentialSubQuad_cauchyPoint_le_lagrangianGrad` |
| Assumption 1 & Assumption 2 | `IsRegularity`, `IsHeavyTailedOracle` |
| Lemma 3.3 | `normal_tangent_contribution` |
| Lemma 3.4 | `localModelReduction_ge`, `lyapunov_recursion` |
| Lemma 3.5 | `trackingError_unroll`, `trackingError_expectation_bound`, `trackingError_weighted_summable` |
| Theorem 3.6 | `tendsto_norm_optResidual_zero_ae`, `tendsto_norm_constraint_zero_ae`, `tendsto_kkt_residual_zero_ae`, `tendsto_norm_kktVector_zero_ae` |
| Remark 3.7 | `isScheduleExponents_iff_split`, `isScheduleExponents_of_large_a3`, `isScheduleExponents_universal_fixed_batch` |
| Lemma C.1 & intra-batch martingale bound | `vector_mds_inequality`, `intraBatch_martingale_bound` |
| Lemma C.2 | `polynomial_product_rate_subharmonic`, `polynomial_product_rate_harmonic` |
| Infinite-variance nonconvex nonlinearly constrained witness | `exists_heavyTailed_nonconvex_trSsqp_convergence` |
