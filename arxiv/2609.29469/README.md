# A geometric proof of Peck's theorem (`arXiv:2609.29469`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, `module` system) of Kavita Dhanda, Josh Flynn, and Alan Haynes, *A geometric proof of Peck's theorem*.

## Formalization Notes

Preprint: Kavita Dhanda, Josh Flynn, Alan Haynes, *A geometric proof of Peck's theorem* (`arXiv:2609.29469`, compiled LaTeX source `PeckGeomV2.11.tex`).

None.

## Source & Attribution

* **Title**: *A geometric proof of Peck's theorem*
* **Authors / Creators**: Kavita Dhanda, Josh Flynn, Alan Haynes
* **Copyright**: Copyright © 2026 Kavita Dhanda, Josh Flynn, Alan Haynes (retained under CC BY 4.0)
* **Source**: [https://arxiv.org/abs/2609.29469](https://arxiv.org/abs/2609.29469) (`arXiv:2609.29469v1`, `math.NT`, 2026-09-24; compiled LaTeX source `PeckGeomV2.11.tex`, `fig-complex-cubic.tex`, `fig-totally-real-cubic.tex`)
* **License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
* **Disclaimer of warranties**: Provided as-is without any warranties per Section 5 of CC BY 4.0.
* **Modification / Adaptation notice**: The Lean 4 modules under `Papers/arxiv_2609_29469/` and `Papers/arxiv_2609_29469.lean`, together with `README.md`, are an AI-generated Lean 4 formalization adapted from the source preprint.
* **Non-endorsement**: Prepared independently without endorsement by the original authors or arXiv.

## Scope

Every theorem, lemma, corollary, and numbered equation proved in `PeckGeomV2.11.tex` is formalized in Lean under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero extra axioms. Background literature citations (Cassels–Swinnerton-Dyer, de Mathan–Teulié, Bugeaud, de Mathan, Moshchevitin, Bugeaud–de Mathan) and the numerical congruence experiment remark at the end of Section 4 are expository commentary in the preprint rather than formal statements.

All paper-specific declarations live inside `namespace Papers.arxiv_2609_29469`, exported via [Papers/arxiv_2609_29469.lean](Papers/arxiv_2609_29469/).

## Section-to-Module Mapping

| Source section / label | Lean module | Key declarations |
|:--- |:--- |:--- |
| §1 `IsRealNumberFieldBasis`, setup for `1, α₁, ..., α_d` | `RealBasis.lean` | `IsRealNumberFieldBasis`, `IsRealNumberFieldBasis.numberField`, `IsRealNumberFieldBasis.basis`, `IsRealNumberFieldBasis.finrank_eq`, `IsRealNumberFieldBasis.irrational`, `IsRealNumberFieldBasis.of_intermediateField` |
| §1 `thm.Main`, `eqn.Peck`, `eqn.LC` | `PeckTheorem.lean` | `peck_theorem`, `peck_frequently_mul_log_le`, `peck_liminf_lt_top`, `peck_littlewood`, `peck_littlewood_liminf` |
| §1 `thm.Padic`, `eqn.Padic1`, `eqn.Padic2` | `PadicLittlewood.lean` | `padic_littlewood_arithmetic_progression`, `padic_littlewood_liminf`, `padic_littlewood_eq_zero` |
| §1 `thm.Weighted`, `eqn.WeightCond`, `eqn.Weighted` | `WeightedPeck.lean` | `IsAdmissible`, `isAdmissible_equal_rpow`, `weighted_peck`, `weighted_peck_equal_rpow` |
| §1 `thm.Biquad` | `Biquadratic.lean` | `biquad_weighted_peck` |
| §1 `cor.TwoFive` | `Witnesses.lean` | `biquad_two_five_peck` |
| §2 Minkowski embedding `σ` and conjugates `σ₀, ..., σ_d` | `MinkowskiEmbedding.lean` | `realPlace`, `mixedToRealEquiv`, `minkowskiEmb`, `sigmaConj`, `dotProduct_traceSignVec_minkowskiEmb`, `trace_eq_coe_add_sum_sigmaConj`, `norm_eq_coe_mul_prod_sigmaConj_complex` |
| §2 `eqn.DualBasis`, `lem.Frame`, `eqn.FrameAction`, `eqn.StartPoint`, `eqn.BlockForm`, `M_u` | `Frame.lean` | `basisLattice`, `traceDual_basisLattice`, `dualEmbeddingMatrix`, `rectifyingFrame`, `rectifyingFrame_col_zero`, `rectifyingFrame_mulVec_minkowskiEmb`, `rectifyingFrame_mulVec_dualBasis_one`, `isUnit_det_rectifyingFrameSub`, `mulMatrix` |
| §2 `lem.Multiplier`, quotient cardinality | `Multiplier.lean` | `multiplierRing`, `multiplierUnitsSubgroup`, `mul_mem_traceDual_of_mem_multiplierRing`, `unit_smul_traceDual_eq`, `finiteIndex_multiplierUnitsSubgroup`, `isZLattice_logEmbedding_multiplierUnits`, `natCard_quotient_multiplierRing_span_nat` |
| §2 `eqn.Hyperplane`, `λ_k`, `P` | `LambdaCoords.lean` | `torsionOrder_eq_two`, `posMultiplierUnits`, `lambdaCoord`, `sum_lambdaCoord_eq_zero`, `abs_lambdaCoord_last_le` |
| §2 `Γ`, §4 `Γ_U` | `UnitLattice.lean` | `gammaIndexEquiv`, `gammaSublattice`, `gammaLattice`, `logToGammaBase`, `logLinearEquiv` |
| §2 & §4 discreteness, full-lattice structure, covolume of `Γ_U` | `GammaSublattice.lean` | `instDiscreteTopology_gammaLattice`, `instIsZLattice_gammaLattice`, `instIsZLattice_gammaSublattice`, `relIndex_gammaSublattice_le`, `covolume_gammaSublattice_le` |
| §2 `lem.Balance`, `eqn.Balanced`, §4 subgroup balancing | `Balance.lean` | `minkowskiBox`, `volume_minkowskiBox`, `exists_balanced_unit_subgroup`, `exists_balanced_unit` |
| §3 `M_u` split `diag(u, u^{-1/d} I_d) + u^{-1/d} E` and `‖E x‖ ≤ 2 ‖ε‖ ‖x‖` | `UnitDeviation.lean` | `unitDeviation`, `unitDeviationMatrix`, `norm_unitDeviationMatrix_mulVec_le`, `mulMatrix_eq_diag_add_smul_unitDeviationMatrix`, `rectifyingFrame_mulVec_mulMatrix_dualBasis_one_split` |
| §3 `eqn.UnitHyp`, `eqn.KeyEstimate`, §5 `eqn.ExactError` | `ApproxBounds.lean` | `approxDen`, `approxNum`, `approx_error_eq_errorMap`, `approx_den_and_error_bounds`, `approx_den_ne_zero`, `distInt_mul_natAbs_le` |
| §4 `U_m`, `I_m ≤ m^{[K : ℚ]}`, `I_{p^k} ≤ 2 p^{(k + d - 1) rank K}` | `CongruenceSubgroups.lean` | `congQuotHom`, `congSubgroup`, `finiteIndex_congSubgroup`, `index_congSubgroup_le`, `congSubgroup_prime_pow_index_le` |
| §4 `eqn.Divisible`, `eqn.PadicKey`, `eqn.Padic1`, `eqn.Padic2` | `PadicLittlewood.lean` | `congSubgroup_dvd_approxDen`, `congSubgroup_dvd_natAbs_approxDen`, `padic_littlewood_key`, `padic_littlewood_arithmetic_progression`, `padic_littlewood_liminf`, `padic_littlewood_eq_zero` |
| §5 `V_ℝ`, `H`, `ι` | `ConjugateSpace.lean` | `conjugateSpace`, `traceZeroSpace`, `coordRealEquiv`, `finrank_conjugateSpace`, `finrank_traceZeroSpace` |
| §5 `lem.ErrorMap`, `eqn.PsiDef`, `eqn.PsiTrace` | `ErrorMap.lean` | `errorMap`, `errorMapEquiv`, `errorMapTailEquiv`, `errorMap_apply_complex`, `errorMap_apply`, `errorMap_ones`, `exists_bound_errorMap` |
| §5 `lem.BalanceBox`, `Θ` parametrization | `ThetaEquiv.lean` | `thetaIndexEquiv`, `thetaEquiv` |
| §5 `eqn.ZetaDef`, `lem.BalanceBox`, `eqn.LDef`, `eqn.BoxVol`, `eqn.BoxConc` | `BalanceBox.lean` | `isTotallyPositive_iff_realIdx`, `gammaIndexEquiv_inr_val`, `zetaVec`, `zetaVec_exp_eq`, `unitDeviation_eq_exp_zetaVec_sub_one`, `exists_balanced_unit_box_of_bound`, `exists_balanced_unit_box` |
| §5 proof of `thm.Weighted` (`eqn.FminGrows`, `eqn.WeightedErrors`) | `WeightedPeck.lean` | `IsAdmissible`, `weighted_peck`, `weighted_peck_equal_rpow` |
| §5 biquadratic field structure & conjugate sign classification | `BiquadField.lean` | `biquadAlpha`, `isRealNumberFieldBasis_biquad`, `isTotallyReal_biquad`, `biquad_nrComplexPlaces_eq_zero`, `biquad_nrRealPlaces_eq_four`, `exists_biquad_sigmaConj` |
| §5 biquadratic dual basis & `eqn.PsiBiquad` | `BiquadErrorMap.lean` | `biquad_traceDual_eq`, `biquad_traceDual_zero`, `biquad_traceDual_one`, `biquad_traceDual_two`, `biquad_traceDual_three`, `errorMap_biquad_zero`, `errorMap_biquad_one`, `errorMap_biquad_two` |
| §5 `L=1` box `Y`, `eqn.FlatError`, proof of `thm.Biquad` | `Biquadratic.lean` | `biquadY`, `biquadY_norm_bound`, `errorMap_biquad_unitDeviation`, `biquad_weighted_peck` |
| §1 `cor.TwoFive` & concrete witnesses (`ℚ(√2, √5)`, `fig-complex-cubic.tex`) | `Witnesses.lean` | `biquad_two_five_peck`, `isRealNumberFieldBasis_biquad_two_five`, `complexCubicAlpha`, `isRealNumberFieldBasis_complexCubic`, `complexCubic_units_rank_eq_one` |
| `fig-totally-real-cubic.tex` (`ℚ(2 cos(2π/7))`) | `TotallyRealCubic.lean` | `totallyRealCubicAlpha`, `isRealNumberFieldBasis_totallyRealCubic`, `isTotallyReal_totallyRealCubic`, `totallyRealCubic_units_rank_eq_two`, `totallyRealCubic_traceDual_one`, `totallyRealCubic_peck_theorem` |

## Concrete Non-Vacuity Witnesses

The modules `Witnesses.lean` and `TotallyRealCubic.lean` verify joint satisfiability of the hypotheses and instantiate the main theorems on non-degenerate number fields from both real-embedding and mixed-signature regimes:

1. **Totally real biquadratic field $\mathbb{Q}(\sqrt{2}, \sqrt{5})$ (`r = 3, z = 0`)** (`Witnesses.lean`): `isRealNumberFieldBasis_biquad_two_five` establishes `(1, √10, √2, √5)` as a basis, instantiating `peck_theorem`, `weighted_peck`, `biquad_weighted_peck` (`biquad_two_five_peck`), and `padic_littlewood_eq_zero`.
2. **Mixed-signature complex cubic field $\mathbb{Q}(2^{1/3})$ (`r = 0, z = 1`, `rank = 1`)** (`Witnesses.lean`): `isRealNumberFieldBasis_complexCubic` proves irreducibility of $X^3 - 2$ via Eisenstein's criterion and Gauss's lemma, computes `nrRealPlaces = 1` and `nrComplexPlaces = 1`, and instantiates `peck_theorem`, `weighted_peck`, `peck_littlewood`, `padic_littlewood_liminf`, and `padic_littlewood_eq_zero`.
3. **Totally real cubic field $\mathbb{Q}(2\cos(2\pi/7))$ (`r = 2, z = 0`, `rank = 2`)** (`TotallyRealCubic.lean`): `isRealNumberFieldBasis_totallyRealCubic` proves irreducibility of $X^3 + X^2 - 2X - 1$ over $\mathbb{Q}$ and verifies the explicit trace-dual basis element $\alpha_1^* = (-1 + 2\rho + \rho^2)/7$ (`totallyRealCubic_traceDual_one`), computes `nrRealPlaces = 3` and `nrComplexPlaces = 0`, and instantiates `peck_theorem`, `weighted_peck`, `peck_littlewood`, `peck_littlewood_liminf`, `padic_littlewood_liminf`, and `padic_littlewood_eq_zero`.
