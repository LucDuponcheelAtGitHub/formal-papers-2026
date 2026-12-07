# Formalization of `arXiv:2604.10625v2`: Symplectic Widths and Squeezed-State Suppression in Quantum Reaction Dynamics

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of the mathematical definitions, exact expectation formulas, threshold characterizations, monotonicity theorems, and asymptotic suppression results in Stephen Wiggins' paper *Symplectic Widths and Squeezed-State Suppression in Quantum Reaction Dynamics: Covariance Geometry, Quantum Normal Forms, and Transmission Diagnostics* (`arXiv:2604.10625v2`), formalized from `QM_symplectic_camel_Arxiv_resubmission.tex`.

All results are proved inside `namespace Papers.arxiv_2604_10625` strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms and zero `sorry`. Numerical curve plots in Figs. 1 and 2 are accompanied by formal proofs of their analytical properties (positivity below the starvation crossing, unique zero crossing `starveThreshold`, strict monotonicity, exponential decay to `0`, and a concrete non-degenerate parameter-regime witness), while Sections VI–VII present physical interpretation and open problems rather than mathematical theorems.

## Source & Attribution

- **Title**: *Symplectic Widths and Squeezed-State Suppression in Quantum Reaction Dynamics: Covariance Geometry, Quantum Normal Forms, and Transmission Diagnostics*
- **Author(s)**: Stephen Wiggins
- **Copyright**: Copyright © 2026 Stephen Wiggins (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.10625 (`arXiv:2604.10625v2`); arXiv quant-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map & Source Correspondence

The formalization is organized into three Lean 4 modules re-exported by `Papers.arxiv_2604_10625` (`Papers/arxiv_2604_10625.lean`):

### 1. `Papers/arxiv_2604_10625/SqueezedCovariance.lean` (Sections III and IV.B)

Reuses `Matrix.symplecticGroup`, `Matrix.PosDef.symplecticEigenvalues`, `QuantumInformation.GaussianState`, `ProbabilityTheory.gaussianReal`, `TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal`, and `Real.arcosh`:

- **Candidate bottleneck widths** (Section III, Eqs. (4)–(5)):
  - `candidateWidthTwoDof`, `candidateWidthMultiDof`, `candidateWidthMultiDof_one`.
- **Squeezed covariance & symplectic eigenvalue invariance** (Section III, Eq. (6)):
  - `squeezingMatrix`, `squeezedCovMatrix`, `squeezingMatrix_mem_symplecticGroup`, `squeezedCovMatrix_zero`, `squeezedCovMatrix_eq_conj`, `squeezedCovMatrix_posDef`.
  - `symplecticEigenvalues_squeezedCovMatrix`: constant symplectic eigenvalue `ħ / 2` for all squeeze parameters `s`.
  - `squeezedGaussianState`, `squeezedGaussianState_zero`: embedding into `QuantumInformation.GaussianState Unit`.
- **Squeezed Wigner distribution & Wick–Isserlis moments** (Section III, Eq. (7); Section IV.B, Eq. (22)):
  - `squeezedVarQ`, `squeezedVarP`, `squeezedWignerMeasure`, `squeezedWignerDensity`.
  - `squeezedWignerDensity_eq_gaussianPDFReal`, `squeezedWignerMeasure_eq_withDensity`, `integral_squeezedWignerDensity_eq_one`.
  - `integrable_pow_mul_pow_squeezedWigner`, `squeezedWigner_wick_moment`, `squeezedWigner_odd_moment_q`, `squeezedWigner_odd_moment_p`, `integral_q_sq_squeezedWigner`, `integral_p_sq_squeezedWigner`, `integral_q_mul_p_squeezedWigner`.
- **Bath action expectations & thresholds** (Section III, Eqs. (8)–(10); Section III.B, Eqs. (11)–(13); Section IV.B, Eqs. (20)–(21) and (23)):
  - `bathAction`, `bathAction_sq_eq`, `expectedBathAction`, `expectedBathAction_eq` (`ħ / 2 * cosh (2s)`), `actionAreaScale`, `actionAreaScale_eq` (`π * ħ * cosh (2s)`).
  - `expectedBathActionSq`, `integral_alpha_bathAction_sq`, `expectedBathActionSq_eq`, `expectedBathActionSq_eq_quadratic` (`3 ⟨J₂⟩_s² - ħ² / 4`).
  - `geomThreshold`, `actionAreaScale_geomThreshold`, `actionAreaScale_eq_iff`, `quadEffectiveReactiveEnergy`, `depletionThreshold`, `quadEffectiveReactiveEnergy_depletionThreshold`, `quadEffectiveReactiveEnergy_pos_iff`.

### 2. `Papers/arxiv_2604_10625/QuadraticBaseline.lean` (Sections IV.A and V)

Reuses `Real.centralBinomHalf`, `Real.hasSum_centralBinomHalf_mul_pow`, `Real.two_mul_succ_mul_centralBinomHalf_succ`, and `TauCeti.Analysis.SpecialFunctions.Hyperbolic`:

- **Harmonic bath spectrum & Kemble factor** (Section IV.A, Eqs. (14)–(16)):
  - `bathEnergyLevel`, `bathEnergyLevel_strictMono`, `kembleFactor`, `kembleFactor_pos`, `kembleFactor_lt_one`, `kembleFactor_strictMono`, `kembleFactor_le_exp`, `tendsto_kembleFactor_atBot`.
- **Squeezed-vacuum Fock distribution** (Section IV.A, Eq. (17)):
  - `squeezedNumberProb`, `squeezedNumberProb_even`, `squeezedNumberProb_odd`, `squeezedNumberProb_neg`, `squeezedNumberProb_zero`, `squeezedNumberProb_even_pos`.
  - `hasSum_squeezedNumberProb` (normalization to `1`), `hasSum_bathEnergyLevel_mul_squeezedNumberProb` (exact Fock–Wigner energy consistency `ω₂ * expectedBathAction ħ s`).
- **Quadratic separable transmission baseline & suppression** (Section IV.A, Eq. (18); Section V, Eq. (29)):
  - `quadTransmission`, `summable_quadTransmission`, `quadTransmission_pos`, `quadTransmission_lt_one`, `quadTransmission_neg`, `quadTransmission_zero`, `quadTransmission_strictAntiOn`, `tendsto_quadTransmission_atTop`.
  - `relSuppression`, `relSuppressionQuad`, `relSuppressionQuad_strictAntiOn`, `relSuppressionQuad_lt_one_of_ne_zero`, `tendsto_relSuppressionQuad_atTop`.

### 3. `Papers/arxiv_2604_10625/AnharmonicSuppression.lean` (Sections II, IV.B, and V)

Reuses `TauCeti.stdSymplecticForm` and `TauCeti.SymplecticForm.poissonBracket`:

- **Moyal dynamics & QNF Weyl symbols** (Section II, Eqs. (1)–(3); Section IV.B, Eq. (19)):
  - `partialQ`, `partialP`, `partialQPIter`, `symplecticBidiff`, `moyalTerm`, `moyalBracket`, `moyalTerm_eq_sine_form`.
  - `symplecticBidiff_one_eq_poissonBracket`, `moyalBracket_eq_poissonBracket_of_quadratic`, `moyalBracket_bathAction` (exact Moyal–Poisson agreement for quadratic Hamiltonians).
  - `qnfWeylSymbol`, `anharmonicQNF`, `qnfWeylSymbol_twoDof_orderTwo`.
- **Product-state expectation & effective reactive energy** (Section IV.B, Eqs. (24)–(28)):
  - `anharmonicReactiveEnergy`, `integrable_anharmonicQNF_prod`, `integral_prod_bathAction`, `integral_prod_anharmonicQNF`, `integral_prod_anharmonicQNF_eq_iff`, `exists_productState_anharmonicQNF_eq`, `anharmonicReactiveEnergy_linear`.
- **Depletion monotonicity, starvation threshold, & QNF suppression** (Section IV.B, Fig. 1; Section V, Eqs. (30)–(31) and Fig. 2):
  - `anharmonicReactiveEnergy_strictAntiOn`, `anharmonicReactiveEnergy_strictAntiOn_of_nonneg_init`.
  - `starveAction`, `starveThreshold`, `starveThreshold_linear`, `anharmonicReactiveEnergy_starveThreshold`, `anharmonicReactiveEnergy_eq_zero_iff`, `anharmonicReactiveEnergy_pos_iff`, `anharmonicReactiveEnergy_neg_iff`, `tendsto_anharmonicReactiveEnergy_atTop`, `tendsto_anharmonicReactiveEnergy_atTop_of_linear`.
  - `qnfTransmission`, `qnfTransmission_strictAntiOn`, `tendsto_qnfTransmission_atTop`.
  - `relSuppressionQNF`, `relSuppressionQNF_strictAntiOn`, `relSuppressionQNF_lt_one_of_ne_zero`, `tendsto_relSuppressionQNF_atTop`.
  - `anharmonicSuppression_witness`: concrete non-degenerate physical regime verifying joint hypothesis satisfiability, positive starvation crossing `0 < s_starve < 2`, suppression `S_QNF < 1`, and product-state realizability.
