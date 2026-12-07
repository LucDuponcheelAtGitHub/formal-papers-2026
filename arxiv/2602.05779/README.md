# How Controlling the Variance can Improve Training Stability of Sparsely Activated DNNs and CNNs

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, derivations, lemmas, and theorems in
`arXiv:2602.05779v2` by Emily Dent and Jared Tanner, inside `namespace Papers.arxiv_2602_05779`.

## Source & Attribution

- **Title**: *How Controlling the Variance can Improve Training Stability of Sparsely Activated DNNs and CNNs*
- **Author(s)**: Emily Dent, Jared Tanner
- **Copyright**: Copyright © 2026 Emily Dent, Jared Tanner (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.05779 (`arXiv:2602.05779v2`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical coverage**: Covers the mathematical definitions, closed-form Gaussian integrals, derivative identities, correlation-map left-derivative bridge, large-width training stability (Definition 2.1), multi-layer input-output Jacobian chain rule and expected squared Frobenius trace, Edge-of-Chaos stability and fixed-sparsity slope monotonicity, dead-zone Jacobian moment bounds, Appendix D sparsifying activation functions ($\mathrm{HardShrink}_{\tau,\alpha,\epsilon}$, $\mathrm{CHardShrink}_{\tau,\alpha,\epsilon,m}$, $\mathrm{Sawtooth}_{\tau,m}$), and finite-dimensional $1/n$ variance-correction recursions and bounds (Theorem 2.2, Lemmas E.1 and E.2) across Sections 1–2 and Appendices A–E, together with the $\mathrm{CST}_{\tau,m}$ sparsity-threshold formula in Appendix G.2.1 of `arXiv:2602.05779v2`.
- **Empirical evaluations**: Numerical contour heatmaps, custom CUDA MatVec benchmarks, and empirical MNIST / CIFAR-10 / Tiny ImageNet training curves and accuracy tables in Section 3 and Appendices F–H are experimental evaluations outside mathematical theorem scope. Two minor algebraic and indexing discrepancies in Appendix A's backward-vs-forward constant-width error indexing and Appendix E's intermediate closed-form exponent in the proof of Theorem 2.2 are proved under standard Lean axioms and documented with witnesses in [Formalization Notes](#formalization-notes).

## Canonical Shared Carriers

All declarations are stated on upstream `Mathlib`, `TauCeti`, and `PaperLib` carriers:

- Feedforward affine layer evaluation, componentwise activation, and variable-width chains: `NeuralNetwork.AffineLayer`, `NeuralNetwork.AffineLayer.eval`, `NeuralNetwork.multidimAct`, `NeuralNetwork.ANNChain`, `NeuralNetwork.ANNChain.realize` (`PaperLib.NumericalAnalysis.NeuralNetwork.Defs`)
- Standard Gaussian density, measure, and finite product ensembles: `ProbabilityTheory.gaussianPDFReal 0 1`, `ProbabilityTheory.gaussianReal`, and `MeasureTheory.Measure.pi` (`Mathlib.Probability.Distributions.Gaussian.Real`, `Mathlib.MeasureTheory.Constructions.Pi`)
- Gaussian integration by parts and moments: `TauCeti.Probability.integral_mul_eq_integral_deriv_gaussianReal`, `TauCeti.Probability.integral_sq_gaussianReal` (`TauCeti.Probability.Distributions.Gaussian.IntegrationByParts`, `TauCeti.Probability.Distributions.Gaussian.Moments`)
- Standard normal cumulative distribution function and quantile ($\Phi$, $\Phi^{-1}$): `ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)` and `(ProbabilityTheory.gaussianReal 0 1).quantile` (`TauCeti.Probability.Distributions.Gaussian.Cdf`, `TauCeti.Probability.Distributions.Gaussian.Quantile`)
- Gauss error function and inverse: `TauCeti.Real.erf`, `Real.erfInv` (`TauCeti.Analysis.SpecialFunctions.Erf.Basic`)
- Real sign, finite-dimensional layer matrices, linear maps, and trace: `Real.sign`, `Matrix`, `Matrix.mulVecLin`, `Matrix.trace` (`Mathlib.Basic.Real.Sign`, `Mathlib.Data.Matrix.Mul`, `Mathlib.LinearAlgebra.Matrix.ToLin`, `Mathlib.LinearAlgebra.Matrix.Trace`)

## Module Map

| Module | Source Sections (`arXiv:2602.05779v2`) | Key Declarations (`namespace Papers.arxiv_2602_05779`) |
| :--- | :--- | :--- |
| [`Activations.lean`](Papers/arxiv_2602_05779/Activations.lean) | Sec. 1 (`\eqref{crelu_eq}`), Sec. 2 ($\hat{\tau}$), App. C (`\eqref{cst_eq}`, Fig. `fig:cst_fig`), App. G.2.1 | `crelu`, `crelu_eq_min_max`, `cst`, `cst_eq_crelu_sub_crelu_neg`, `cst_sq_eq_crelu_sq_add_crelu_neg_sq`, `creluSparsityThreshold`, `gaussianReal_crelu_eq_zero`, `cstSparsityThreshold`, `gaussianReal_cst_eq_zero` |
| [`EdgeOfChaos.lean`](Papers/arxiv_2602_05779/EdgeOfChaos.lean) | Sec. 2 (`\eqref{eq:vmap_general}`, `\eqref{chi_general_eq}`, Def. 2.1 ), App. A (, `\eqref{eq:moments_of_diag_jacobian_general}`) | `varianceMap`, `exists_pos_tendsto_of_abs_deriv_lt_one`, `chiOne`, `cumChiOne`, `IsTrainingStable`, `isTrainingStable_of_const_eq_one`, `isTrainingStable_eoc`, `not_isTrainingStable_of_lower_bound`, `not_isTrainingStable_of_upper_bound`, `isTrainingStable_const_iff_eq_one`, `diagJacobianMoment`, `eocWeightVar`, `eocBiasVar`, `chiOne_eocWeightVar`, `varianceMap_eocWeightVar_eocBiasVar`, `errorSecondMoment_telescoping`, `errorSecondMoment_product`, `errorSecondMoment_forward_product`, `errorSecondMoment_constWidth`, `errorSecondMoment_constWidth_tail`, `errorSecondMoment_forward_constWidth`, `errorSecondMoment_backward_ne_forward_pow` |
| [`CorrelationKernel.lean`](Papers/arxiv_2602_05779/CorrelationKernel.lean) | Sec. 2 (`\eqref{chi_general_eq}`) | `abs_sub_le_of_finite_deriv_le`, `abs_apply_le_of_finite_deriv`, `hasDerivAt_correlationInner_Ioo` |
| [`CorrelationMap.lean`](Papers/arxiv_2602_05779/CorrelationMap.lean) | Sec. 2 (`\eqref{correlation_map}`, `\eqref{chi_general_eq}`) | `inputCorrelation`, `inputCorrelation_self`, `abs_inputCorrelation_le_one`, `correlationMap`, `correlationMap_eq_integral_gaussianReal`, `correlationMap_one`, `correlationMap_fixedPoint_one`, `hasDerivWithinAt_correlationMap_one`, `derivWithin_correlationMap_Iic_one`, `correlationMap_contraction_near_one_of_chiOne_lt_one`, `correlationMap_expansion_near_one_of_one_lt_chiOne`, `hasDerivWithinAt_correlationMap_of_contDiff`, `hasDerivWithinAt_correlationMap_erf_one`, `hasDerivWithinAt_correlationMap_crelu_one`, `derivWithin_correlationMap_crelu_Iic_one`, `hasDerivWithinAt_correlationMap_cst_one`, `derivWithin_correlationMap_cst_Iic_one` |
| [`JacobianSpectrum.lean`](Papers/arxiv_2602_05779/JacobianSpectrum.lean) | Sec. 2 (`\eqref{hidden_layer}`), App. A (, `\eqref{eq:moments_of_diag_jacobian_general}`) | `networkOutput`, `networkPreActivation`, `layerDiagJacobian`, `layerJacobian`, `inputOutputJacobian`, `hasFDerivAt_networkOutput`, `fderiv_networkOutput`, `annJacobian`, `annDifferentiableAt`, `hasFDerivAt_multidimAct_annChain_realize`, `fderiv_multidimAct_annChain_realize`, `constWidthANNChain`, `networkOutput_eq_multidimAct_constWidthANNChain`, `annJacobian_constWidthANNChain`, `hasFDerivAt_constWidthANNChain`, `integral_normalizedTrace_inputOutputJacobian`, `integral_normalizedTrace_inputOutputJacobian_eq_chiOne_pow`, `integral_normalizedTrace_inputOutputJacobian_eoc`, `sq_diagJacobianMoment_one_le_two`, `one_lt_diagJacobianMoment_ratio_of_deadZone`, `eoc_spectralVariance_algebraic_eq`, `deadZone_spectralVariance_pos_and_strictMono`, `deadZone_spectralVariance_gaussian_pos_and_strictMono`, `deadZone_spectralVariance_orthonormal_pos_and_strictMono` |
| [`VarianceAnalysis.lean`](Papers/arxiv_2602_05779/VarianceAnalysis.lean) | Sec. 2.1 (`\eqref{eq:vprime_crelu}`, `main.tex:370–374`), Sec. 2.3 (`\eqref{eq:chi_crelu}`, `main.tex:450–454`), App. B, App. C | `integral_crelu_sq_mul_gaussianPDFReal`, `varianceMap_crelu_eq`, `deriv_varianceMap_crelu`, `deriv_varianceMap_crelu_pos`, `creluTermA1`–`creluTermA3`, `deriv_deriv_varianceMap_crelu`, `deriv_deriv_varianceMap_crelu_factored`, `diagJacobianMoment_crelu_eq`, `chiOne_crelu_eq`, `deriv_chiOne_crelu`, `deriv_chiOne_crelu_factored`, `varianceMap_cst_eq`, `deriv_varianceMap_cst`, `deriv_deriv_varianceMap_cst`, `diagJacobianMoment_cst_eq`, `chiOne_cst_eq`, `deriv_chiOne_cst` |
| [`FiniteDimCorrection.lean`](Papers/arxiv_2602_05779/FiniteDimCorrection.lean) | Sec. 2 (`main.tex:236`), Sec. 2.2 (Thm. 2.2 , `\eqref{abs_upper_bound_nlo}`, `main.tex:408–426`), App. E (Lemmas E.1 & E.2) | `gaussianOperator`, `gaussianOperator_eq_integral_gaussianReal`, `gaussianOperator_eq_integral_stdGaussian`, `fourthMomentGap`, `fourthMomentGap_nonneg_of_bdd`, `fourthMomentGap_pos_of_two_intervals`, `varSeq_eq_fixedPoint`, `fourthMomentSeq_eq_sum`, `fourthMomentSeq_eq_of_sq_ne_one`, `fourthMomentSeq_eq`, `neg_half_le_deriv_varianceMap_of_fixedPoint`, `fourthMomentSeq_eq_varianceMap_fixedPoint`, `exists_pos_tendsto_varianceMap_of_deriv_lt_one`, `nloVarSeq_two_eq_zero`, `nloVarSeq_eq_sum`, `nloVarSeq_closed_form`, `abs_nloVarSeq_le_at_fixedPoint`, `abs_nloVarSeq_le`, `nloVarSeq_three_ne_unrepaired_formula` |
| [`FurtherActivations.lean`](Papers/arxiv_2602_05779/FurtherActivations.lean) | App. D (, `\eqref{eq:hardshrink}`, `\eqref{eq:hardshrink_cap}`, `\eqref{eq:sawtooth}`, `main.tex:967–1053`) | `hardShrink`, `continuous_hardShrink`, `gaussianReal_hardShrink_eq_zero`, `hasDerivWithinAt_correlationMap_hardShrink_one`, `diagJacobianMoment_hardShrink_eq`, `chiOne_hardShrink_eq`, `eocWeightVar_hardShrink_pos`, `isTrainingStable_hardShrink_eoc`, `deriv_chiOne_hardShrink`, `cHardShrink`, `continuous_cHardShrink`, `gaussianReal_cHardShrink_eq_zero`, `hasDerivWithinAt_correlationMap_cHardShrink_one`, `diagJacobianMoment_cHardShrink_eq`, `chiOne_cHardShrink_eq`, `eocWeightVar_cHardShrink_pos`, `isTrainingStable_cHardShrink_eoc`, `deriv_chiOne_cHardShrink`, `fourthMomentGap_cHardShrink_pos`, `sawtooth`, `sawtooth_eq_max`, `continuous_sawtooth`, `gaussianReal_sawtooth_eq_zero`, `hasDerivWithinAt_correlationMap_sawtooth_one`, `diagJacobianMoment_sawtooth_eq`, `chiOne_sawtooth_eq`, `eocWeightVar_sawtooth_pos`, `isTrainingStable_sawtooth_eoc`, `deriv_chiOne_sawtooth`, `fourthMomentGap_sawtooth_pos`, `one_lt_diagJacobianMoment_ratio_sawtooth` |
| [`StabilitySynthesis.lean`](Papers/arxiv_2602_05779/StabilitySynthesis.lean) | Sec. 2 (Def. 2.1), Sec. 2.2 (Thm. 2.2), App. A, App. C, App. D (`\eqref{chi_vprime_relation_crelu}`), App. E (Lemma E.1) | `chiOne_crelu_eq_deriv_varianceMap_add`, `chiOne_cst_eq_deriv_varianceMap_add`, `deriv_chiOne_crelu_eq_deriv_deriv_varianceMap_add`, `antitoneOn_deriv_chiOne_of_decomposition`, `eocWeightVar_crelu_pos`, `eocBiasVar_crelu_pos`, `eocWeightVar_cst_eq`, `eocWeightVar_cst_pos`, `eocBiasVar_cst_eq`, `eocBiasVar_cst_pos`, `deriv_varianceMap_crelu_eoc_mem_Ioo`, `deriv_varianceMap_cst_eoc_mem_Ioo`, `isTrainingStable_crelu_eoc`, `isTrainingStable_cst_eoc`, `fourthMomentGap_crelu_pos`, `fourthMomentGap_cst_pos`, `fourthMomentSeq_eq_crelu`, `fourthMomentSeq_eq_cst`, `abs_nloVarSeq_le_crelu_eoc`, `abs_nloVarSeq_le_cst_eoc`, `nloVarSeq_three_ne_unrepaired_crelu_eoc`, `errorSecondMoment_backward_ne_forward_pow_crelu` |
| [`SparsityThresholds.lean`](Papers/arxiv_2602_05779/SparsityThresholds.lean) | Sec. 2, Sec. 2.1–2.3, App. A, App. C, App. D, App. G.2.1 | `exists_pos_tendsto_varianceMap_crelu_eoc`, `exists_pos_tendsto_varianceMap_cst_eoc`, `creluSparsityThreshold_nonneg`, `creluSparsityThreshold_pos`, `cstSparsityThreshold_nonneg`, `cstSparsityThreshold_pos`, `crelu_fixedSparsity_eoc_stability`, `cst_fixedSparsity_eoc_stability`, `abs_nloVarSeq_le_crelu_fixedSparsity_eoc`, `abs_nloVarSeq_le_cst_fixedSparsity_eoc`, `strictAntiOn_deriv_varianceMap_crelu_eoc_fixedSparsity`, `strictAntiOn_deriv_varianceMap_cst_eoc_fixedSparsity`, `deriv_chiOne_crelu_eoc_strictAntiOn_of_pos`, `deriv_chiOne_crelu_eoc_pos_and_strictAntiOn_of_highSparsity`, `deriv_chiOne_cst_eoc_strictAntiOn_of_pos`, `deriv_chiOne_cst_eoc_pos_and_strictAntiOn_of_highSparsity`, `eoc_fixedSparsity_scaling_crelu`, `eoc_fixedSparsity_scaling_cst`, `integral_normalizedTrace_inputOutputJacobian_crelu_eoc`, `integral_normalizedTrace_inputOutputJacobian_cst_eoc`, `one_lt_diagJacobianMoment_ratio_crelu`, `one_lt_diagJacobianMoment_ratio_cst`, `one_div_one_sub_lt_diagJacobianMoment_ratio_crelu`, `one_div_one_sub_lt_diagJacobianMoment_ratio_cst`, `crelu_spectralVariance_pos_and_strictMono`, `cst_spectralVariance_pos_and_strictMono` |

## Formalization Notes

This section records two minor indexing discrepancies encountered when formalizing the compiled
LaTeX source (`main.tex`) of Emily Dent and Jared Tanner, *"How Controlling the Variance can Improve
Training Stability of Sparsely Activated DNNs and CNNs"* (`arXiv:2602.05779v2`). Neither affects
the main qualitative conclusions or Theorem 2.2's headline upper bound. Both are proved under
standard Lean axioms in `Papers/arxiv_2602_05779/` and accompanied by unconditional Edge-of-Chaos
witnesses in `StabilitySynthesis.lean` and `EdgeOfChaos.lean`.

---

### 1. Intermediate Closed-Form Numerator Exponent in the Proof of Theorem 2.2 (Appendix E, `main.tex:1144–1152`)

- **Compiled source (`main.tex:1144–1152`, `arXiv:2602.05779v2`)**: In the Appendix E proof of
  Theorem 2.2, substituting $r^{(\ell - i - 1)}$ from Lemma E.1
  (, `main.tex:1094`) into Lemma E.2 (,
  `main.tex:1118`) writes $1 - V'(q^*)^{2(\ell - i - 1)}$ on line 1144, leading to numerator factor
  $(1 - V'(q^*)^{\ell - 2})(1 - V'(q^*)^{\ell + 1})$ on line 1151.
- **Repaired intermediate closed form**: Evaluating Lemma E.1's exponent $2(k - 1)$ at
  $k = \ell - i - 1$ gives $2(\ell - i - 2)$, so summing over $0 \le i \le \ell - 3$ yields the
  closed-form numerator factor $(1 - V'(q^*)^{\ell - 2})(1 - V'(q^*)^{\ell - 1})$:
  $$\tilde{q}^{\{1\}(\ell)} = \frac{\sigma_w^4}{2} \frac{V''(q^*)}{1 - V'(q^*)^2}
    \left( \langle \phi^4(z) \rangle_{q^*} - \langle \phi^2(z) \rangle_{q^*}^2 \right)
    \frac{(1 - V'(q^*)^{\ell - 2})(1 - V'(q^*)^{\ell - 1})}{1 - V'(q^*)}.$$
  For $0 < V'(q^*) < 1$ and $\ell \ge 3$, both $(1 - V'(q^*)^{\ell - 2})$ and
  $(1 - V'(q^*)^{\ell - 1})$ lie in $(0, 1]$, so Theorem 2.2's uniform upper bound
  (`\eqref{abs_upper_bound_nlo}`, `main.tex:423`) holds unchanged as stated.
- **Lean declarations**: Repaired closed form proved in
  `Papers.arxiv_2602_05779.nloVarSeq_closed_form` (`FiniteDimCorrection.lean`); Theorem 2.2's
  headline bound proved in `Papers.arxiv_2602_05779.abs_nloVarSeq_le` (`FiniteDimCorrection.lean`);
  discrepancy at $\ell = 3$ proved in `Papers.arxiv_2602_05779.nloVarSeq_three_ne_unrepaired_formula`
  and witnessed on $\mathrm{CReLU}_{1,2}$ at Edge of Chaos ($q^* = 1$) by
  `Papers.arxiv_2602_05779.nloVarSeq_three_ne_unrepaired_crelu_eoc` (`StabilitySynthesis.lean`).

---

### 2. Constant-Width Error Second-Moment Indexing Direction (Appendix A, `main.tex:674–678`)

- **Compiled source (`main.tex:674–678`, `arXiv:2602.05779v2`)**: Appendix A states the backward
  backpropagation recurrence
  $$\tilde{v}^{(\ell)} = \tilde{v}^{(\ell+1)} \frac{N_{\ell+1}}{N_\ell} \chi_1$$
  and immediately concludes that for constant width $N_\ell = N$,
  $\tilde{v}^{(\ell)} = \tilde{v}^{(0)} (\chi_1)^\ell$.
- **Discrepancy, counterexamples, and corrected statements**: Under the backward recurrence with
  constant nonzero width $N_\ell = N_0 \ne 0$, telescoping across $0 \le \ell \le L$ yields
  $\tilde{v}^{(0)} = \tilde{v}^{(L)} \chi_1^L$ (`errorSecondMoment_constWidth`) and more
  generally $\tilde{v}^{(\ell)} = \tilde{v}^{(L)} \chi_1^{L - \ell}$
  (`errorSecondMoment_constWidth_tail`), whereas forward exponential scaling
  $\tilde{v}^{(\ell)} = \tilde{v}^{(0)} \chi_1^\ell$ holds for the forward recurrence
  $\tilde{v}^{(\ell+1)} = \tilde{v}^{(\ell)} (N_{\ell+1}/N_\ell)\chi_1$
  (`errorSecondMoment_forward_constWidth`, and `errorSecondMoment_forward_product` in the
  layer-varying $q^{(\ell)}$ regime). Literally, the backward recurrence with constant nonzero width
  does not imply $\tilde{v}^{(\ell)} = \tilde{v}^{(0)} \chi_1^\ell$: for
  $\tilde{v}^{(\ell)} = (1/2)^\ell$, $N_\ell = 1$, and $\chi_1 = \mathrm{chiOne}\;\mathrm{id}\;2\;1 = 2$
  (or on $\mathrm{CReLU}_{1,1}$ at $\sigma_w^2 = 2\,\mathrm{eocWeightVar}\;(\mathrm{crelu}\;1\;1)\;1 > 0$,
  $q^* = 1$), the backward recurrence holds at every layer while
  $\tilde{v}^{(1)} = 1/2 \ne 2 = \tilde{v}^{(0)} \chi_1^1$.
- **Lean declarations**: Counterexample disproofs
  `Papers.arxiv_2602_05779.errorSecondMoment_backward_ne_forward_pow` (`EdgeOfChaos.lean`) and
  `Papers.arxiv_2602_05779.errorSecondMoment_backward_ne_forward_pow_crelu`
  (`StabilitySynthesis.lean`), together with `Papers.arxiv_2602_05779.errorSecondMoment_telescoping`,
  `Papers.arxiv_2602_05779.errorSecondMoment_product`,
  `Papers.arxiv_2602_05779.errorSecondMoment_forward_product`,
  `Papers.arxiv_2602_05779.errorSecondMoment_constWidth`,
  `Papers.arxiv_2602_05779.errorSecondMoment_constWidth_tail`, and
  `Papers.arxiv_2602_05779.errorSecondMoment_forward_constWidth` (`EdgeOfChaos.lean`).
