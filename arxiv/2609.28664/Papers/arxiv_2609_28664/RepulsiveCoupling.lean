module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Roberto Castorrini, Stefano Galatolo, and Matteo Tanzi, "Repulsive Mean-Field Couplings and
Self-Consistent Transfer Operators", arXiv:2609.28664 (v1), https://arxiv.org/abs/2609.28664.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2609_28664.ContractionCalculus
public import Papers.arxiv_2609_28664.WassersteinQuantile

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Hausdorff
import TauCeti.Probability.Cdf.Density
import TauCeti.Probability.Density

/-!
# Repulsive Mean-Field Couplings and Self-Consistent Transfer Operators

This module formalizes the one-dimensional resource--congestion model, its repulsive mean-field
coupling $g_{\varepsilon, \mu}(x) = (1 - \varepsilon)x + \varepsilon F_\mu^-(x)$ on the compact
unit interval $I = [0, 1]$, the myopic quadratic relocation game, the nonlinear self-consistent
transfer operator $\mathcal{L}(\mu) = (T \circ g_{\varepsilon, \mu})_* \mu$ and its
Perron--Frobenius action on continuous probability densities, and the `1`-Wasserstein contraction
theory for both the pure coupling pushforward and the full self-consistent dynamics
(`arXiv:2609.28664v1`).

## Main declarations

* `Papers.arxiv_2609_28664.leftPrefixKernel` and
  `Papers.arxiv_2609_28664.integral_leftPrefixKernel`: indicator
  interaction kernel $h(x, z) = \mathbf{1}_{[0, x)}(z)$ integrating against $\mu$ to $F_\mu^-(x)$.
* `Papers.arxiv_2609_28664.excessMass` and
  `Papers.arxiv_2609_28664.excessMass_eq_measureReal_sub`: cumulative
  congestion $\Delta_\mu(x) = F_\mu^-(x) - x = \mu([0, x)) - m([0, x))$.
* `Papers.arxiv_2609_28664.repulsiveCoupling` and
  `Papers.arxiv_2609_28664.repulsiveCouplingOrderIso`: repulsive
  mean-field coupling $g_{\varepsilon, \mu}(x) = (1 - \varepsilon)x + \varepsilon F_\mu^-(x)$,
  together with monotonicity, measurability, left-continuity, continuity and surjectivity for
  atomless measures, strict monotonicity and inverse Lipschitz bounds for $\varepsilon < 1$, and
  the induced order isomorphism of $I$.
* `Papers.arxiv_2609_28664.myopicRelocationCost`,
  `Papers.arxiv_2609_28664.myopicRelocationCost_sub_bestResponse`,
  `Papers.arxiv_2609_28664.firstOrder_myopicRelocationCost`,
  `Papers.arxiv_2609_28664.isLeast_myopicRelocationCost`,
  `Papers.arxiv_2609_28664.forall_myopicRelocationCost_le_iff`, and
  `Papers.arxiv_2609_28664.repulsiveCoupling_sub_coe`:
  quadratic myopic relocation cost $J_{\varepsilon, \mu}(y; x)$, exact completion of squares,
  unique best-response characterization $y^\star = g_{\varepsilon, \mu}(x)$, and congestion-sign
  drift laws $g_{\varepsilon, \mu}(x) - x = \varepsilon \Delta_\mu(x)$.
* `Papers.arxiv_2609_28664.couplingPushforward` and
  `Papers.arxiv_2609_28664.selfConsistentTransfer`: pure coupling
  pushforward $L_{g_{\varepsilon, \mu}}\mu = (g_{\varepsilon, \mu})_* \mu$ and nonlinear
  self-consistent transfer operator $\mathcal{L}(\mu) = (T \circ g_{\varepsilon, \mu})_* \mu$.
* `Papers.arxiv_2609_28664.ae_hasDerivWithinAt_leftCdfI_of_eq_withDensity`,
  `Papers.arxiv_2609_28664.ae_derivWithin_leftCdfI_of_eq_withDensity`,
  `Papers.arxiv_2609_28664.ae_hasDerivWithinAt_repulsiveCoupling_of_eq_withDensity`,
  `Papers.arxiv_2609_28664.ae_unitIntervalDeriv_repulsiveCoupling_of_eq_withDensity`,
  `Papers.arxiv_2609_28664.ae_one_lt_unitIntervalDeriv_repulsiveCoupling_iff_of_eq_withDensity`,
  `Papers.arxiv_2609_28664.ae_derivWithin_leftCdfI_of_mem_acProbMeasures`,
  `Papers.arxiv_2609_28664.ae_unitIntervalDeriv_repulsiveCoupling_of_mem_acProbMeasures`, and
  `ae_one_lt_unitIntervalDeriv_repulsiveCoupling_iff_of_mem_acProbMeasures`:
  Lebesgue-almost-everywhere derivative formulas $(F_\mu^-)'(x) = \rho(x)$ and
  $g_{\varepsilon, \mu}'(x) = (1 - \varepsilon) + \varepsilon\rho(x)$ together with the local
  expansion--contraction thresholds $\rho(x) > 1$ and $\rho(x) < 1$ for general absolutely
  continuous probability measures (without continuity assumptions on $\rho$).
* `Papers.arxiv_2609_28664.densityProbMeasure`,
  `Papers.arxiv_2609_28664.leftCdfI_densityProbMeasure`,
  `Papers.arxiv_2609_28664.contDiffOn_repulsiveCoupling_densityProbMeasure`,
  `Papers.arxiv_2609_28664.unitIntervalDeriv_repulsiveCoupling_densityProbMeasure`,
  `Papers.arxiv_2609_28664.stoDensity`, `Papers.arxiv_2609_28664.stoDensity_eq_chainRule`, and
  `Papers.arxiv_2609_28664.selfConsistentTransfer_densityProbMeasure`: everywhere $C^1$ calculus
  $g_{\varepsilon, \mu}'(x) = (1 - \varepsilon) + \varepsilon\psi(x)$ for continuous probability
  densities $\psi \in C^0(I)$ and the Perron--Frobenius density formula for
  $\mathcal{L}(\psi\,dx)$.
* `Papers.arxiv_2609_28664.quantileI_couplingPushforward_eq_apply`,
  `Papers.arxiv_2609_28664.coe_quantileI_couplingPushforward`,
  `Papers.arxiv_2609_28664.wassersteinDistI_unitLebesgue_couplingPushforward`,
  `Papers.arxiv_2609_28664.wassersteinDistI_unitLebesgue_iterate_couplingPushforward`,
  `Papers.arxiv_2609_28664.tendsto_iterate_couplingPushforward_unitLebesgue`, and
  `Papers.arxiv_2609_28664.wassersteinDistI_couplingPushforward`: quantile equivariance and exact
  $(1 - \varepsilon)$ Wasserstein contraction of the coupling pushforward on atomless measures.
* `Papers.arxiv_2609_28664.mapsTo_selfConsistentTransfer_acProbMeasures`,
  `Papers.arxiv_2609_28664.wassersteinDistI_selfConsistentTransfer_le_of_noAtoms`,
  `Papers.arxiv_2609_28664.wassersteinDistI_selfConsistentTransfer_le`, and
  `Papers.arxiv_2609_28664.mapsTo_and_wassersteinDistI_selfConsistentTransfer_le`: preservation of
  `acProbMeasures` and strict $\lambda^{-1}(1 - \varepsilon)$ Wasserstein contraction of
  $\mathcal{L}$, instantiated on `Papers.arxiv_2609_28664.quadContraction`.

## Source correspondence

Corresponds to `selfrep8.tex` (`arXiv:2609.28664v1`):
* Section 2 (`\label{subsec:repulsive-motivation}`, `\label{eq:excess-mass}`,
  `\label{eq:coupling}`, `\label{eq:myopic-cost}`, `\label{eq:best-response}`,
  `\label{eq:drift}`, `\label{eq:pushforward}`, `\label{eq:derivative}`, lines 107--248):
  `Papers.arxiv_2609_28664.leftPrefixKernel`, `Papers.arxiv_2609_28664.excessMass`,
  `Papers.arxiv_2609_28664.repulsiveCoupling`, `Papers.arxiv_2609_28664.myopicRelocationCost`,
  `Papers.arxiv_2609_28664.myopicRelocationCost_sub_bestResponse`,
  `Papers.arxiv_2609_28664.firstOrder_myopicRelocationCost`,
  `Papers.arxiv_2609_28664.isLeast_myopicRelocationCost`,
  `Papers.arxiv_2609_28664.forall_myopicRelocationCost_le_iff`,
  `Papers.arxiv_2609_28664.repulsiveCoupling_sub_coe`,
  `Papers.arxiv_2609_28664.lt_repulsiveCoupling_iff_excessMass_pos`,
  `Papers.arxiv_2609_28664.repulsiveCoupling_lt_iff_excessMass_neg`,
  `Papers.arxiv_2609_28664.couplingPushforward`,
  `Papers.arxiv_2609_28664.ae_hasDerivWithinAt_leftCdfI_of_eq_withDensity`,
  `Papers.arxiv_2609_28664.ae_derivWithin_leftCdfI_of_eq_withDensity`,
  `Papers.arxiv_2609_28664.ae_hasDerivWithinAt_repulsiveCoupling_of_eq_withDensity`,
  `Papers.arxiv_2609_28664.ae_unitIntervalDeriv_repulsiveCoupling_of_eq_withDensity`,
  `Papers.arxiv_2609_28664.ae_one_lt_unitIntervalDeriv_repulsiveCoupling_iff_of_eq_withDensity`,
  `Papers.arxiv_2609_28664.ae_derivWithin_leftCdfI_of_mem_acProbMeasures`,
  `Papers.arxiv_2609_28664.ae_unitIntervalDeriv_repulsiveCoupling_of_mem_acProbMeasures`,
  `ae_one_lt_unitIntervalDeriv_repulsiveCoupling_iff_of_mem_acProbMeasures`,
  `Papers.arxiv_2609_28664.tendsto_iterate_couplingPushforward_unitLebesgue`.
* Section 3.1 (`Setting`, continuous densities $\psi \in C^0(I)$, lines 280--368):
  `Papers.arxiv_2609_28664.selfConsistentTransfer`,
  `Papers.arxiv_2609_28664.selfConsistentTransfer_eq_map_couplingPushforward`,
  `Papers.arxiv_2609_28664.selfConsistentTransfer_apply`,
  `Papers.arxiv_2609_28664.densityProbMeasure`,
  `Papers.arxiv_2609_28664.leftCdfI_densityProbMeasure`,
  `Papers.arxiv_2609_28664.contDiffOn_repulsiveCoupling_densityProbMeasure`,
  `Papers.arxiv_2609_28664.unitIntervalDeriv_repulsiveCoupling_densityProbMeasure`,
  `Papers.arxiv_2609_28664.stoDensity`, `Papers.arxiv_2609_28664.stoDensity_eq_chainRule`,
  `Papers.arxiv_2609_28664.stoDensity_eq_div_abs_unitIntervalDeriv`,
  `Papers.arxiv_2609_28664.selfConsistentTransfer_densityProbMeasure`.
* Section 3.3 & Section 3.5 (Proposition 3.4 `\label{prop:equil}`, Lemma 3.10
  `\label{lem:coupling-contraction}`, `\label{eq:quantile-coupling}`, `\label{meas3-quant}`,
  `\label{meas4-quant}`, lines 477--493 and 856--1021):
  `Papers.arxiv_2609_28664.quantileI_couplingPushforward_eq_apply`,
  `Papers.arxiv_2609_28664.coe_quantileI_couplingPushforward`,
  `Papers.arxiv_2609_28664.wassersteinDistI_unitLebesgue_couplingPushforward`,
  `Papers.arxiv_2609_28664.wassersteinDistI_unitLebesgue_iterate_couplingPushforward`,
  `Papers.arxiv_2609_28664.wassersteinDistI_couplingPushforward`,
  `Papers.arxiv_2609_28664.mapsTo_selfConsistentTransfer_acProbMeasures`,
  `Papers.arxiv_2609_28664.wassersteinDistI_map_le_inv_lam`,
  `Papers.arxiv_2609_28664.wassersteinDistI_selfConsistentTransfer_le_of_noAtoms`,
  `Papers.arxiv_2609_28664.wassersteinDistI_selfConsistentTransfer_le`,
  `Papers.arxiv_2609_28664.mapsTo_and_wassersteinDistI_selfConsistentTransfer_le`,
  `Papers.arxiv_2609_28664.mapsTo_and_wassersteinDistI_selfConsistentTransfer_quadContraction`.
-/

public section

namespace Papers.arxiv_2609_28664

open Filter MeasureTheory
open scoped unitInterval ENNReal NNReal Topology

/-! ### 1. Resource--Congestion Kernel, Excess Mass, and Repulsive Coupling -/

/-- Left-prefix indicator interaction kernel `h(x, z) = 1_{[0, x)}(z)` on the unit interval `I`. -/
noncomputable def leftPrefixKernel (x z : I) : ℝ :=
  (Set.Iio x).indicator 1 z

/-- Definitional unfolding of `leftPrefixKernel` as the indicator of `Set.Iio x`. -/
theorem leftPrefixKernel_def (x z : I) :
    leftPrefixKernel x z = (Set.Iio x).indicator 1 z := by
  rfl

@[simp]
theorem leftPrefixKernel_of_lt {x z : I} (hzx : z < x) :
    leftPrefixKernel x z = 1 :=
  Set.indicator_of_mem hzx 1

@[simp]
theorem leftPrefixKernel_of_le {x z : I} (hxz : x ≤ z) :
    leftPrefixKernel x z = 0 :=
  Set.indicator_of_notMem (not_lt.mpr hxz) 1

/-- Integrating the left-prefix kernel `leftPrefixKernel x` against a probability measure `μ` on
`I` recovers the left cumulative distribution function `leftCdfI μ x`. -/
theorem integral_leftPrefixKernel (μ : ProbabilityMeasure I) (x : I) :
    ∫ z, leftPrefixKernel x z ∂(μ : Measure I) = leftCdfI μ x := by
  simp_rw [leftPrefixKernel_def]
  rw [integral_indicator_one measurableSet_Iio, leftCdfI_def]

/-- Cumulative congestion (excess population mass relative to uniform resources) on `[0, x)`:
`Δ_μ(x) = F_μ^-(x) - x`. -/
noncomputable def excessMass (μ : ProbabilityMeasure I) (x : I) : ℝ :=
  leftCdfI μ x - (x : ℝ)

/-- Definitional unfolding of `excessMass`. -/
theorem excessMass_def (μ : ProbabilityMeasure I) (x : I) :
    excessMass μ x = leftCdfI μ x - (x : ℝ) := by
  rfl

/-- `excessMass μ x` equals the difference between the `μ`-mass and Lebesgue mass of `[0, x)`. -/
theorem excessMass_eq_measureReal_sub (μ : ProbabilityMeasure I) (x : I) :
    excessMass μ x =
      (μ : Measure I).real (Set.Iio x) - (volume : Measure I).real (Set.Iio x) := by
  have hvol : (volume : Measure I).real (Set.Iio x) = (x : ℝ) := by
    rw [← coe_unitLebesgue, ← leftCdfI_def, leftCdfI_unitLebesgue]
  rw [excessMass_def, leftCdfI_def, hvol]

@[simp, grind =]
theorem excessMass_zero (μ : ProbabilityMeasure I) : excessMass μ 0 = 0 := by
  rw [excessMass_def, leftCdfI_zero]
  simp

@[simp, grind =]
theorem excessMass_unitLebesgue (x : I) : excessMass unitLebesgue x = 0 := by
  rw [excessMass_def, leftCdfI_unitLebesgue, sub_self]

/-- Repulsive mean-field coupling `g_{ε, μ}(x) = (1 - ε) * x + ε * F_μ^-(x)` on `I`, defined via
convex interpolation `unitIntervalMix` between `x` and `leftCdfI μ x`. -/
noncomputable def repulsiveCoupling (ε : ℝ) (μ : ProbabilityMeasure I) (x : I) : I :=
  unitIntervalMix ε x ⟨leftCdfI μ x, ⟨leftCdfI_nonneg μ x, leftCdfI_le_one μ x⟩⟩

/-- Definitional unfolding of `repulsiveCoupling`. -/
theorem repulsiveCoupling_def (ε : ℝ) (μ : ProbabilityMeasure I) (x : I) :
    repulsiveCoupling ε μ x =
      unitIntervalMix ε x ⟨leftCdfI μ x, ⟨leftCdfI_nonneg μ x, leftCdfI_le_one μ x⟩⟩ := by
  rfl

/-- Real-valued formula `(repulsiveCoupling ε μ x : ℝ) = (1 - ε) * x + ε * leftCdfI μ x` for
`ε ∈ [0, 1]`. -/
@[simp, grind =]
theorem coe_repulsiveCoupling {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (μ : ProbabilityMeasure I)
    (x : I) :
    (repulsiveCoupling ε μ x : ℝ) = (1 - ε) * (x : ℝ) + ε * leftCdfI μ x := by
  rw [repulsiveCoupling_def, coe_unitIntervalMix hε0 hε1]

/-- Integral kernel representation `g_{ε, μ}(x) = (1 - ε) * x + ε * ∫ leftPrefixKernel x z dμ(z)`
for `ε ∈ [0, 1]`. -/
theorem coe_repulsiveCoupling_eq_integral {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (μ : ProbabilityMeasure I) (x : I) :
    (repulsiveCoupling ε μ x : ℝ) =
      (1 - ε) * (x : ℝ) + ε * ∫ z, leftPrefixKernel x z ∂(μ : Measure I) := by
  rw [coe_repulsiveCoupling hε0 hε1, integral_leftPrefixKernel]

@[simp, grind =]
theorem repulsiveCoupling_zero {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (μ : ProbabilityMeasure I) :
    repulsiveCoupling ε μ 0 = 0 := by
  apply Subtype.ext
  simp [coe_repulsiveCoupling hε0 hε1]

/-- For an atomless probability measure `μ` and `ε ∈ [0, 1]`, `repulsiveCoupling ε μ` fixes the
right endpoint `1`. -/
theorem repulsiveCoupling_one_of_noAtoms {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (μ : ProbabilityMeasure I) [NullSingletonClass (μ : Measure I)] :
    repulsiveCoupling ε μ 1 = 1 := by
  apply Subtype.ext
  rw [coe_repulsiveCoupling hε0 hε1, leftCdfI_one_of_noAtoms, Set.Icc.coe_one]
  ring

@[simp]
theorem repulsiveCoupling_unitLebesgue {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (x : I) :
    repulsiveCoupling ε unitLebesgue x = x := by
  apply Subtype.ext
  rw [coe_repulsiveCoupling hε0 hε1, leftCdfI_unitLebesgue]
  ring

/-- For `ε ∈ [0, 1]`, the repulsive coupling `repulsiveCoupling ε μ` is monotone on `I`. -/
theorem monotone_repulsiveCoupling {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (μ : ProbabilityMeasure I) :
    Monotone (repulsiveCoupling ε μ) := by
  intro x y hxy
  rw [repulsiveCoupling_def, repulsiveCoupling_def]
  calc
    unitIntervalMix ε x ⟨leftCdfI μ x, ⟨leftCdfI_nonneg μ x, leftCdfI_le_one μ x⟩⟩ ≤
        unitIntervalMix ε y ⟨leftCdfI μ x, ⟨leftCdfI_nonneg μ x, leftCdfI_le_one μ x⟩⟩ :=
      monotone_unitIntervalMix_left hε1 _ hxy
    _ ≤ unitIntervalMix ε y ⟨leftCdfI μ y, ⟨leftCdfI_nonneg μ y, leftCdfI_le_one μ y⟩⟩ :=
      monotone_unitIntervalMix_right hε0 y (Subtype.coe_le_coe.mp (monotone_leftCdfI μ hxy))

/-- The repulsive coupling `repulsiveCoupling ε μ` is Borel measurable on `I` for every `ε : ℝ`. -/
theorem measurable_repulsiveCoupling (ε : ℝ) (μ : ProbabilityMeasure I) :
    Measurable (repulsiveCoupling ε μ) :=
  (continuous_unitIntervalMix ε).measurable.comp
    (measurable_id.prodMk (measurable_leftCdfI μ).subtype_mk)

/-- The repulsive coupling `repulsiveCoupling ε μ` is left-continuous at every point `x ∈ I`. -/
theorem continuousWithinAt_Iic_repulsiveCoupling (ε : ℝ) (μ : ProbabilityMeasure I) (x : I) :
    ContinuousWithinAt (repulsiveCoupling ε μ) (Set.Iic x) x := by
  have hcdf_eq : (fun z : I ↦ (⟨leftCdfI μ z, ⟨leftCdfI_nonneg μ z, leftCdfI_le_one μ z⟩⟩ : I)) =
      fun z : I ↦ Set.projIcc 0 1 zero_le_one (leftCdfI μ z) :=
    funext fun z ↦
      (Set.projIcc_of_mem zero_le_one ⟨leftCdfI_nonneg μ z, leftCdfI_le_one μ z⟩).symm
  have hcdf : ContinuousWithinAt
      (fun z : I ↦ (⟨leftCdfI μ z, ⟨leftCdfI_nonneg μ z, leftCdfI_le_one μ z⟩⟩ : I))
      (Set.Iic x) x := by
    rw [hcdf_eq]
    exact continuous_projIcc.continuousAt.comp_continuousWithinAt
      (continuousWithinAt_Iic_leftCdfI μ x)
  exact (continuous_unitIntervalMix ε).continuousAt.comp_continuousWithinAt
    (continuousWithinAt_id.prodMk hcdf)

/-- For an atomless probability measure `μ`, `repulsiveCoupling ε μ` is continuous on `I`. -/
theorem continuous_repulsiveCoupling_of_noAtoms (ε : ℝ) (μ : ProbabilityMeasure I)
    [NullSingletonClass (μ : Measure I)] :
    Continuous (repulsiveCoupling ε μ) :=
  Continuous.unitIntervalMix continuous_id ((continuous_leftCdfI μ).subtype_mk _)

/-- Lower difference bound `(1 - ε) * (y - x) ≤ g_{ε, μ}(y) - g_{ε, μ}(x)` for `x ≤ y` in `I`
and `ε ∈ [0, 1]`. -/
theorem one_sub_mul_le_repulsiveCoupling_sub {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (μ : ProbabilityMeasure I) {x y : I} (hxy : x ≤ y) :
    (1 - ε) * ((y : ℝ) - (x : ℝ)) ≤
      (repulsiveCoupling ε μ y : ℝ) - (repulsiveCoupling ε μ x : ℝ) := by
  rw [coe_repulsiveCoupling hε0 hε1, coe_repulsiveCoupling hε0 hε1]
  have hcdf : 0 ≤ ε * (leftCdfI μ y - leftCdfI μ x) :=
    mul_nonneg hε0 (sub_nonneg.mpr (monotone_leftCdfI μ hxy))
  linarith

/-- For `0 ≤ ε` and `ε < 1`, `repulsiveCoupling ε μ` is strictly monotone on `I`. -/
theorem strictMono_repulsiveCoupling {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (μ : ProbabilityMeasure I) :
    StrictMono (repulsiveCoupling ε μ) := by
  intro x y hxy
  have hpos : 0 < (1 - ε) * ((y : ℝ) - (x : ℝ)) :=
    mul_pos (sub_pos.mpr hε1) (sub_pos.mpr hxy)
  have hlow := one_sub_mul_le_repulsiveCoupling_sub hε0 hε1.le μ hxy.le
  rw [← Subtype.coe_lt_coe]
  linarith

/-- Inverse Lipschitz bound `|x - y| ≤ (1 - ε)⁻¹ * |g_{ε, μ}(x) - g_{ε, μ}(y)|` for `0 ≤ ε < 1`. -/
theorem antilipschitzWith_repulsiveCoupling {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (μ : ProbabilityMeasure I) :
    AntilipschitzWith (Real.toNNReal (1 - ε)⁻¹) (repulsiveCoupling ε μ) := by
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε1
  refine AntilipschitzWith.of_le_mul_dist fun x y ↦ ?_
  rw [Real.coe_toNNReal _ (inv_nonneg.mpr h1ε.le), Subtype.dist_eq, Subtype.dist_eq,
    Real.dist_eq, Real.dist_eq]
  rcases le_total x y with hxy | hyx
  · have hsub : 0 ≤ (y : ℝ) - (x : ℝ) := sub_nonneg.mpr hxy
    have hlow := one_sub_mul_le_repulsiveCoupling_sub hε0 hε1.le μ hxy
    have hgsub : 0 ≤ (repulsiveCoupling ε μ y : ℝ) - (repulsiveCoupling ε μ x : ℝ) :=
      (mul_nonneg h1ε.le hsub).trans hlow
    rw [abs_sub_comm (x : ℝ) _, abs_of_nonneg hsub,
      abs_sub_comm (repulsiveCoupling ε μ x : ℝ) _, abs_of_nonneg hgsub]
    calc
      (y : ℝ) - (x : ℝ) = (1 - ε)⁻¹ * ((1 - ε) * ((y : ℝ) - (x : ℝ))) := by
        rw [← mul_assoc, inv_mul_cancel₀ h1ε.ne', one_mul]
      _ ≤ (1 - ε)⁻¹ * ((repulsiveCoupling ε μ y : ℝ) - (repulsiveCoupling ε μ x : ℝ)) :=
        mul_le_mul_of_nonneg_left hlow (inv_nonneg.mpr h1ε.le)
  · have hsub : 0 ≤ (x : ℝ) - (y : ℝ) := sub_nonneg.mpr hyx
    have hlow := one_sub_mul_le_repulsiveCoupling_sub hε0 hε1.le μ hyx
    have hgsub : 0 ≤ (repulsiveCoupling ε μ x : ℝ) - (repulsiveCoupling ε μ y : ℝ) :=
      (mul_nonneg h1ε.le hsub).trans hlow
    rw [abs_of_nonneg hsub, abs_of_nonneg hgsub]
    calc
      (x : ℝ) - (y : ℝ) = (1 - ε)⁻¹ * ((1 - ε) * ((x : ℝ) - (y : ℝ))) := by
        rw [← mul_assoc, inv_mul_cancel₀ h1ε.ne', one_mul]
      _ ≤ (1 - ε)⁻¹ * ((repulsiveCoupling ε μ x : ℝ) - (repulsiveCoupling ε μ y : ℝ)) :=
        mul_le_mul_of_nonneg_left hlow (inv_nonneg.mpr h1ε.le)

/-- For an atomless probability measure `μ` and `ε ∈ [0, 1]`, `repulsiveCoupling ε μ` is
surjective onto `I`. -/
theorem surjective_repulsiveCoupling_of_noAtoms {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (μ : ProbabilityMeasure I) [NullSingletonClass (μ : Measure I)] :
    Function.Surjective (repulsiveCoupling ε μ) := by
  intro y
  have hy : y ∈ Set.Icc (repulsiveCoupling ε μ 0) (repulsiveCoupling ε μ 1) := by
    rw [repulsiveCoupling_zero hε0 hε1, repulsiveCoupling_one_of_noAtoms hε0 hε1]
    exact ⟨bot_le, le_top⟩
  obtain ⟨x, _, hxy⟩ := intermediate_value_Icc (zero_le_one : (0 : I) ≤ 1)
    (continuous_repulsiveCoupling_of_noAtoms ε μ).continuousOn hy
  exact ⟨x, hxy⟩

/-- For an atomless probability measure `μ` and `0 ≤ ε < 1`, `repulsiveCoupling ε μ` is a
bijection of `I`. -/
theorem bijective_repulsiveCoupling_of_noAtoms {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (μ : ProbabilityMeasure I) [NullSingletonClass (μ : Measure I)] :
    Function.Bijective (repulsiveCoupling ε μ) :=
  ⟨(strictMono_repulsiveCoupling hε0 hε1 μ).injective,
    surjective_repulsiveCoupling_of_noAtoms hε0 hε1.le μ⟩

/-- Order isomorphism `I ≃o I` induced by `repulsiveCoupling ε μ` for an atomless measure `μ` and
`0 ≤ ε < 1`. -/
noncomputable def repulsiveCouplingOrderIso {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (μ : ProbabilityMeasure I) [NullSingletonClass (μ : Measure I)] : I ≃o I :=
  StrictMono.orderIsoOfSurjective (repulsiveCoupling ε μ)
    (strictMono_repulsiveCoupling hε0 hε1 μ)
    (surjective_repulsiveCoupling_of_noAtoms hε0 hε1.le μ)

@[simp]
theorem repulsiveCouplingOrderIso_apply {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (μ : ProbabilityMeasure I) [NullSingletonClass (μ : Measure I)] (x : I) :
    repulsiveCouplingOrderIso hε0 hε1 μ x = repulsiveCoupling ε μ x := by
  rfl

@[simp]
theorem repulsiveCoupling_symm_apply {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (μ : ProbabilityMeasure I) [NullSingletonClass (μ : Measure I)] (y : I) :
    repulsiveCoupling ε μ ((repulsiveCouplingOrderIso hε0 hε1 μ).symm y) = y :=
  (repulsiveCouplingOrderIso hε0 hε1 μ).apply_symm_apply y

@[simp]
theorem repulsiveCouplingOrderIso_symm_apply_apply {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (μ : ProbabilityMeasure I) [NullSingletonClass (μ : Measure I)] (x : I) :
    (repulsiveCouplingOrderIso hε0 hε1 μ).symm (repulsiveCoupling ε μ x) = x :=
  (repulsiveCouplingOrderIso hε0 hε1 μ).symm_apply_apply x

/-! ### 2. Myopic Quadratic Relocation Game and Congestion Drift -/

/-- Myopic quadratic relocation cost
`J_{ε, μ}(y; x) = ((1 - ε) / 2) * |y - x|^2 + (ε / 2) * |y - F_μ^-(x)|^2`
trading off quadratic moving friction against rank--position misalignment. -/
noncomputable def myopicRelocationCost (ε : ℝ) (μ : ProbabilityMeasure I) (x y : I) : ℝ :=
  (1 - ε) / 2 * |(y : ℝ) - (x : ℝ)| ^ 2 + ε / 2 * |(y : ℝ) - leftCdfI μ x| ^ 2

/-- Definitional unfolding of `myopicRelocationCost`. -/
theorem myopicRelocationCost_def (ε : ℝ) (μ : ProbabilityMeasure I) (x y : I) :
    myopicRelocationCost ε μ x y =
      (1 - ε) / 2 * |(y : ℝ) - (x : ℝ)| ^ 2 + ε / 2 * |(y : ℝ) - leftCdfI μ x| ^ 2 := by
  rfl

/-- Exact completion-of-squares identity around the best response `repulsiveCoupling ε μ x`:
`J_{ε, μ}(y; x) - J_{ε, μ}(g_{ε, μ}(x); x) = (y - g_{ε, μ}(x))^2 / 2` for `ε ∈ [0, 1]`. -/
theorem myopicRelocationCost_sub_bestResponse {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (μ : ProbabilityMeasure I) (x y : I) :
    myopicRelocationCost ε μ x y - myopicRelocationCost ε μ x (repulsiveCoupling ε μ x) =
      ((y : ℝ) - (repulsiveCoupling ε μ x : ℝ)) ^ 2 / 2 := by
  simp only [myopicRelocationCost_def, sq_abs, coe_repulsiveCoupling hε0 hε1]
  ring

/-- First-order optimality equation `(1 - ε)(y - x) + ε(y - F_μ^-(x)) = 0` holds if and only if
`y = repulsiveCoupling ε μ x` for `ε ∈ [0, 1]`. -/
theorem firstOrder_myopicRelocationCost {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (μ : ProbabilityMeasure I) (x y : I) :
    (1 - ε) * ((y : ℝ) - (x : ℝ)) + ε * ((y : ℝ) - leftCdfI μ x) = 0 ↔
      y = repulsiveCoupling ε μ x := by
  rw [← Subtype.coe_inj, coe_repulsiveCoupling hε0 hε1]
  constructor <;> intro h <;> linarith

/-- The best response `repulsiveCoupling ε μ x` achieves the least value of
`myopicRelocationCost ε μ x` over `I` for `ε ∈ [0, 1]`. -/
theorem isLeast_myopicRelocationCost {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (μ : ProbabilityMeasure I) (x : I) :
    IsLeast (Set.range (myopicRelocationCost ε μ x))
      (myopicRelocationCost ε μ x (repulsiveCoupling ε μ x)) := by
  refine ⟨⟨repulsiveCoupling ε μ x, rfl⟩, ?_⟩
  rintro _ ⟨z, rfl⟩
  have hsq := myopicRelocationCost_sub_bestResponse hε0 hε1 μ x z
  have hnn : 0 ≤ ((z : ℝ) - (repulsiveCoupling ε μ x : ℝ)) ^ 2 / 2 := by positivity
  linarith

/-- Uniqueness of the constrained best response on `I`: `y` minimizes `myopicRelocationCost ε μ x`
over `I` if and only if `y = repulsiveCoupling ε μ x` for `ε ∈ [0, 1]`. -/
theorem forall_myopicRelocationCost_le_iff {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (μ : ProbabilityMeasure I) (x y : I) :
    (∀ z : I, myopicRelocationCost ε μ x y ≤ myopicRelocationCost ε μ x z) ↔
      y = repulsiveCoupling ε μ x := by
  constructor
  · intro hy
    have hle := hy (repulsiveCoupling ε μ x)
    have hsq := myopicRelocationCost_sub_bestResponse hε0 hε1 μ x y
    have hnonpos : ((y : ℝ) - (repulsiveCoupling ε μ x : ℝ)) ^ 2 ≤ 0 := by linarith
    have heq : (y : ℝ) - (repulsiveCoupling ε μ x : ℝ) = 0 :=
      sq_eq_zero_iff.mp (le_antisymm hnonpos (sq_nonneg _))
    exact Subtype.ext (sub_eq_zero.mp heq)
  · rintro rfl z
    exact (isLeast_myopicRelocationCost hε0 hε1 μ x).2 ⟨z, rfl⟩

/-- One-step drift identity `g_{ε, μ}(x) - x = ε * Δ_μ(x)` for `ε ∈ [0, 1]`. -/
theorem repulsiveCoupling_sub_coe {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (μ : ProbabilityMeasure I) (x : I) :
    (repulsiveCoupling ε μ x : ℝ) - (x : ℝ) = ε * excessMass μ x := by
  rw [coe_repulsiveCoupling hε0 hε1, excessMass_def]
  ring

/-- For `ε ∈ (0, 1]`, an agent at `x` moves strictly to the right (`x < g_{ε, μ}(x)`) if and only
if the left interval `[0, x)` has strictly positive excess mass (`0 < Δ_μ(x)`). -/
theorem lt_repulsiveCoupling_iff_excessMass_pos {ε : ℝ} (hε : ε ∈ Set.Ioc 0 1)
    (μ : ProbabilityMeasure I) (x : I) :
    x < repulsiveCoupling ε μ x ↔ 0 < excessMass μ x := by
  rw [← Subtype.coe_lt_coe, ← sub_pos, repulsiveCoupling_sub_coe hε.1.le hε.2,
    mul_pos_iff_of_pos_left hε.1]

/-- For `ε ∈ (0, 1]`, an agent at `x` moves strictly to the left (`g_{ε, μ}(x) < x`) if and only
if the left interval `[0, x)` has strictly negative excess mass (`Δ_μ(x) < 0`). -/
theorem repulsiveCoupling_lt_iff_excessMass_neg {ε : ℝ} (hε : ε ∈ Set.Ioc 0 1)
    (μ : ProbabilityMeasure I) (x : I) :
    repulsiveCoupling ε μ x < x ↔ excessMass μ x < 0 := by
  rw [← Subtype.coe_lt_coe, ← sub_neg, repulsiveCoupling_sub_coe hε.1.le hε.2]
  have hε0 := hε.1
  exact ⟨fun h ↦ neg_of_mul_neg_right h hε0.le, fun h ↦ mul_neg_of_pos_of_neg hε0 h⟩

/-! ### 3. Pushforward Operators, Continuous Densities, and Perron--Frobenius Action -/

/-- Pure repulsive-coupling pushforward operator `L_{g_{ε, μ}} μ = (g_{ε, μ})_* μ` on
`ProbabilityMeasure I`. -/
noncomputable def couplingPushforward (ε : ℝ) (μ : ProbabilityMeasure I) : ProbabilityMeasure I :=
  μ.map (repulsiveCoupling ε μ)

/-- Definitional unfolding of `couplingPushforward`. -/
theorem couplingPushforward_def (ε : ℝ) (μ : ProbabilityMeasure I) :
    couplingPushforward ε μ = μ.map (repulsiveCoupling ε μ) := by
  rfl

@[simp, grind =]
theorem coe_couplingPushforward (ε : ℝ) (μ : ProbabilityMeasure I) :
    (couplingPushforward ε μ : Measure I) = (μ : Measure I).map (repulsiveCoupling ε μ) := by
  rfl

/-- Evaluation of `couplingPushforward ε μ` on a Borel set `A ⊆ I`. -/
theorem couplingPushforward_apply (ε : ℝ) (μ : ProbabilityMeasure I) {A : Set I}
    (hA : MeasurableSet A) :
    (couplingPushforward ε μ : Measure I) A = (μ : Measure I) (repulsiveCoupling ε μ ⁻¹' A) := by
  rw [coe_couplingPushforward, Measure.map_apply (measurable_repulsiveCoupling ε μ) hA]

private lemma projIcc_coe_unitInterval (x : I) :
    Set.projIcc 0 1 zero_le_one (x : ℝ) = x :=
  Set.projIcc_of_mem zero_le_one x.2

/-- If a probability measure `μ` on `I` has Lebesgue density `ρ ≥ 0` (without any continuity
assumption on `ρ`), then the clamped extension of `leftCdfI μ` has derivative `ρ(x)` within
`[0, 1]` at Lebesgue-almost-every `x ∈ I`. -/
theorem ae_hasDerivWithinAt_leftCdfI_of_eq_withDensity {μ : ProbabilityMeasure I} {ρ : I → ℝ}
    (hρ_meas : AEMeasurable ρ (volume : Measure I))
    (hρ_nonneg : ∀ᵐ x ∂(volume : Measure I), 0 ≤ ρ x)
    (hμ : (μ : Measure I) = (volume : Measure I).withDensity (fun x ↦ ENNReal.ofReal (ρ x))) :
    ∀ᵐ x : I ∂(volume : Measure I),
      HasDerivWithinAt (Set.IccExtend zero_le_one (leftCdfI μ)) (ρ x) (Set.Icc 0 1) (x : ℝ) := by
  let ρ₁ : I → ℝ := fun x ↦ max (hρ_meas.mk ρ x) 0
  have hρ₁_meas : Measurable ρ₁ := hρ_meas.measurable_mk.max measurable_const
  have hρ₁_nn : ∀ x : I, 0 ≤ ρ₁ x := fun _ ↦ le_max_right _ _
  have hρ₁_ae : ρ =ᵐ[(volume : Measure I)] ρ₁ := by
    filter_upwards [hρ_meas.ae_eq_mk, hρ_nonneg] with x hx h0
    dsimp only [ρ₁]
    rw [← hx, max_eq_left h0]
  have hμ₁ : (μ : Measure I) = (volume : Measure I).withDensity (fun x ↦ ENNReal.ofReal (ρ₁ x)) :=
    hμ.trans (withDensity_congr_ae (hρ₁_ae.mono fun _ hx ↦ congrArg ENNReal.ofReal hx))
  let μR : Measure ℝ := (μ : Measure I).map Subtype.val
  have hμR_prob : IsProbabilityMeasure μR :=
    ⟨by rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ]; simp⟩
  let ρR : ℝ → ℝ := (Set.Icc (0 : ℝ) 1).indicator (fun t ↦ ρ₁ (Set.projIcc 0 1 zero_le_one t))
  have hρR_meas : Measurable ρR :=
    (hρ₁_meas.comp continuous_projIcc.measurable).indicator measurableSet_Icc
  have hρR_nn : 0 ≤ᵐ[(volume : Measure ℝ)] ρR :=
    .of_forall fun t ↦ Set.indicator_nonneg (fun _ _ ↦ hρ₁_nn _) t
  have hμR : μR = (volume : Measure ℝ).withDensity (fun t ↦ ENNReal.ofReal (ρR t)) := by
    ext s hs
    rw [Measure.map_apply measurable_subtype_coe hs, hμ₁,
      withDensity_apply _ (measurable_subtype_coe hs), withDensity_apply _ hs]
    have hdiff : ∫⁻ t in s \ (I : Set ℝ), ENNReal.ofReal (ρR t) ∂(volume : Measure ℝ) = 0 := by
      refine setLIntegral_eq_zero (hs.diff measurableSet_Icc) fun t ht ↦ ?_
      simp [ρR, Set.indicator_of_notMem ht.2]
    rw [← lintegral_inter_add_sdiff _ s measurableSet_Icc, hdiff, add_zero,
      ← Measure.restrict_restrict hs, ← unitInterval.measurePreserving_coe.map_eq,
      setLIntegral_map hs hρR_meas.ennreal_ofReal measurable_subtype_coe]
    refine setLIntegral_congr_fun (measurable_subtype_coe hs) fun x _ ↦ ?_
    dsimp only [ρR]
    rw [Set.indicator_of_mem x.2, projIcc_coe_unitInterval]
  have hae_R : ∀ᵐ t : ℝ ∂(volume : Measure ℝ), HasDerivAt (ProbabilityTheory.cdf μR) (ρR t) t :=
    TauCeti.Probability.ae_hasDerivAt_cdf_of_eq_withDensity hμR hρR_meas.aemeasurable hρR_nn
  have hae_I : ∀ᵐ x : I ∂(volume : Measure I),
      HasDerivAt (ProbabilityTheory.cdf μR) (ρR (x : ℝ)) (x : ℝ) := by
    rw [ae_iff] at hae_R ⊢
    rw [unitInterval.volume_apply]
    refine measure_mono_null ?_ hae_R
    rintro _ ⟨x, hx, rfl⟩
    exact hx
  have hμ_ac : μ ∈ acProbMeasures := by
    rw [mem_acProbMeasures_iff, hμ]
    exact withDensity_absolutelyContinuous _ _
  have hno : NullSingletonClass (μ : Measure I) := noAtoms_of_mem_acProbMeasures hμ_ac
  have heq_cdf : Set.EqOn (Set.IccExtend zero_le_one (leftCdfI μ))
      (ProbabilityTheory.cdf μR) (Set.Icc 0 1) := by
    intro t ht
    rw [Set.IccExtend_of_mem zero_le_one (leftCdfI μ) ht,
      @leftCdfI_eq_cdfI μ hno ⟨t, ht⟩, cdfI_eq_cdf_map μ ⟨t, ht⟩]
  filter_upwards [hae_I, hρ₁_ae] with x hx hρx
  have hρR_x : ρR (x : ℝ) = ρ x := by
    dsimp only [ρR]
    rw [Set.indicator_of_mem x.2, projIcc_coe_unitInterval, ← hρx]
  rw [hρR_x] at hx
  exact hx.hasDerivWithinAt.congr heq_cdf (heq_cdf x.2)

/-- If `μ` on `I` has Lebesgue density `ρ ≥ 0`, then the derivative of `leftCdfI μ` within
`[0, 1]` equals `ρ(x)` for Lebesgue-almost-every `x ∈ I`. -/
theorem ae_derivWithin_leftCdfI_of_eq_withDensity {μ : ProbabilityMeasure I} {ρ : I → ℝ}
    (hρ_meas : AEMeasurable ρ (volume : Measure I))
    (hρ_nonneg : ∀ᵐ x ∂(volume : Measure I), 0 ≤ ρ x)
    (hμ : (μ : Measure I) = (volume : Measure I).withDensity (fun x ↦ ENNReal.ofReal (ρ x))) :
    ∀ᵐ x : I ∂(volume : Measure I),
      derivWithin (Set.IccExtend zero_le_one (leftCdfI μ)) (Set.Icc 0 1) (x : ℝ) = ρ x := by
  filter_upwards [ae_hasDerivWithinAt_leftCdfI_of_eq_withDensity hρ_meas hρ_nonneg hμ] with x hx
  exact hx.derivWithin (uniqueDiffOn_Icc zero_lt_one (x : ℝ) x.2)

/-- If `μ` on `I` has Lebesgue density `ρ ≥ 0` and `ε ∈ [0, 1]`, then `repulsiveCoupling ε μ` has
derivative `(1 - ε) + ε * ρ(x)` within `[0, 1]` at Lebesgue-almost-every `x ∈ I`. -/
theorem ae_hasDerivWithinAt_repulsiveCoupling_of_eq_withDensity {μ : ProbabilityMeasure I}
    {ρ : I → ℝ} (hρ_meas : AEMeasurable ρ (volume : Measure I))
    (hρ_nonneg : ∀ᵐ x ∂(volume : Measure I), 0 ≤ ρ x)
    (hμ : (μ : Measure I) = (volume : Measure I).withDensity (fun x ↦ ENNReal.ofReal (ρ x)))
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ∀ᵐ x : I ∂(volume : Measure I),
      HasDerivWithinAt (unitIntervalRealExt (repulsiveCoupling ε μ))
        ((1 - ε) + ε * ρ x) (Set.Icc 0 1) (x : ℝ) := by
  let G : ℝ → ℝ := fun t ↦ (1 - ε) * t + ε * Set.IccExtend zero_le_one (leftCdfI μ) t
  have heq_G : Set.EqOn (unitIntervalRealExt (repulsiveCoupling ε μ)) G (Set.Icc 0 1) :=
    unitIntervalRealExt_eqOn fun y ↦ by
      dsimp only [G]
      rw [Set.IccExtend_of_mem zero_le_one (leftCdfI μ) y.2, coe_repulsiveCoupling hε0 hε1]
  filter_upwards [ae_hasDerivWithinAt_leftCdfI_of_eq_withDensity hρ_meas hρ_nonneg hμ] with x hx
  have hlin : HasDerivWithinAt (fun t : ℝ ↦ (1 - ε) * t) (1 - ε) (Set.Icc 0 1) (x : ℝ) := by
    simpa using ((hasDerivAt_id (x : ℝ)).const_mul (1 - ε)).hasDerivWithinAt
  exact (hlin.add (hx.const_mul ε)).congr heq_G (heq_G x.2)

/-- Almost-everywhere derivative formula `g'_{ε, μ}(x) = (1 - ε) + ε * ρ(x)` for a probability
measure `μ` on `I` with Lebesgue density `ρ ≥ 0` and `ε ∈ [0, 1]`. -/
theorem ae_unitIntervalDeriv_repulsiveCoupling_of_eq_withDensity {μ : ProbabilityMeasure I}
    {ρ : I → ℝ} (hρ_meas : AEMeasurable ρ (volume : Measure I))
    (hρ_nonneg : ∀ᵐ x ∂(volume : Measure I), 0 ≤ ρ x)
    (hμ : (μ : Measure I) = (volume : Measure I).withDensity (fun x ↦ ENNReal.ofReal (ρ x)))
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ∀ᵐ x : I ∂(volume : Measure I),
      unitIntervalDeriv (repulsiveCoupling ε μ) x = (1 - ε) + ε * ρ x := by
  filter_upwards [ae_hasDerivWithinAt_repulsiveCoupling_of_eq_withDensity
    hρ_meas hρ_nonneg hμ hε0 hε1] with x hx
  rw [unitIntervalDeriv_def]
  exact hx.derivWithin (uniqueDiffOn_Icc zero_lt_one (x : ℝ) x.2)

/-- Local expansion and contraction criteria for `repulsiveCoupling ε μ` when `μ` has Lebesgue
density `ρ ≥ 0` and `ε ∈ (0, 1]`: for Lebesgue-almost-every `x ∈ I`, `g'_{ε, μ}(x) > 1` holds if
and only if `ρ(x) > 1` (crowded region), and `g'_{ε, μ}(x) < 1` holds if and only if `ρ(x) < 1`
(under-populated region). -/
theorem ae_one_lt_unitIntervalDeriv_repulsiveCoupling_iff_of_eq_withDensity
    {μ : ProbabilityMeasure I} {ρ : I → ℝ} (hρ_meas : AEMeasurable ρ (volume : Measure I))
    (hρ_nonneg : ∀ᵐ x ∂(volume : Measure I), 0 ≤ ρ x)
    (hμ : (μ : Measure I) = (volume : Measure I).withDensity (fun x ↦ ENNReal.ofReal (ρ x)))
    {ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) 1) :
    ∀ᵐ x : I ∂(volume : Measure I),
      (1 < unitIntervalDeriv (repulsiveCoupling ε μ) x ↔ 1 < ρ x) ∧
        (unitIntervalDeriv (repulsiveCoupling ε μ) x < 1 ↔ ρ x < 1) := by
  have hε0 := hε.1
  filter_upwards [ae_unitIntervalDeriv_repulsiveCoupling_of_eq_withDensity
    hρ_meas hρ_nonneg hμ hε.1.le hε.2] with x hx
  rw [hx]
  refine ⟨⟨fun h ↦ ?_, fun h ↦ ?_⟩, ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · have hpos : 0 < ε * (ρ x - 1) := by linarith
    have hsub := pos_of_mul_pos_right hpos hε0.le
    linarith
  · have hpos : 0 < ε * (ρ x - 1) := mul_pos hε0 (by linarith)
    linarith
  · have hneg : ε * (ρ x - 1) < 0 := by linarith
    have hsub := neg_of_mul_neg_right hneg hε0.le
    linarith
  · have hneg : ε * (ρ x - 1) < 0 := mul_neg_of_pos_of_neg hε0 (by linarith)
    linarith

private lemma eq_withDensity_toReal_rnDeriv_of_mem_acProbMeasures {μ : ProbabilityMeasure I}
    (hμ : μ ∈ acProbMeasures) :
    (μ : Measure I) = (volume : Measure I).withDensity
      (fun x ↦ ENNReal.ofReal (((μ : Measure I).rnDeriv (volume : Measure I) x).toReal)) := by
  rw [mem_acProbMeasures_iff] at hμ
  symm
  refine (withDensity_congr_ae ?_).trans
    (Measure.withDensity_rnDeriv_eq (μ : Measure I) (volume : Measure I) hμ)
  filter_upwards [Measure.rnDeriv_lt_top (μ : Measure I) (volume : Measure I)] with x hx
  exact ENNReal.ofReal_toReal hx.ne

/-- For any `μ ∈ acProbMeasures`, the derivative of `leftCdfI μ` within `[0, 1]` equals the
Radon--Nikodym density `(μ.rnDeriv volume x).toReal` for Lebesgue-almost-every `x ∈ I`. -/
theorem ae_derivWithin_leftCdfI_of_mem_acProbMeasures {μ : ProbabilityMeasure I}
    (hμ : μ ∈ acProbMeasures) :
    ∀ᵐ x : I ∂(volume : Measure I),
      derivWithin (Set.IccExtend zero_le_one (leftCdfI μ)) (Set.Icc 0 1) (x : ℝ) =
        ((μ : Measure I).rnDeriv (volume : Measure I) x).toReal :=
  ae_derivWithin_leftCdfI_of_eq_withDensity
    (Measure.measurable_rnDeriv (μ : Measure I) (volume : Measure I)).ennreal_toReal.aemeasurable
    (.of_forall fun _ ↦ ENNReal.toReal_nonneg)
    (eq_withDensity_toReal_rnDeriv_of_mem_acProbMeasures hμ)

/-- For any `μ ∈ acProbMeasures` and `ε ∈ [0, 1]`, `unitIntervalDeriv (repulsiveCoupling ε μ) x`
equals `(1 - ε) + ε * (μ.rnDeriv volume x).toReal` for Lebesgue-almost-every `x ∈ I`. -/
theorem ae_unitIntervalDeriv_repulsiveCoupling_of_mem_acProbMeasures {μ : ProbabilityMeasure I}
    (hμ : μ ∈ acProbMeasures) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ∀ᵐ x : I ∂(volume : Measure I),
      unitIntervalDeriv (repulsiveCoupling ε μ) x =
        (1 - ε) + ε * ((μ : Measure I).rnDeriv (volume : Measure I) x).toReal :=
  ae_unitIntervalDeriv_repulsiveCoupling_of_eq_withDensity
    (Measure.measurable_rnDeriv (μ : Measure I) (volume : Measure I)).ennreal_toReal.aemeasurable
    (.of_forall fun _ ↦ ENNReal.toReal_nonneg)
    (eq_withDensity_toReal_rnDeriv_of_mem_acProbMeasures hμ) hε0 hε1

/-- Local expansion and contraction thresholds for any `μ ∈ acProbMeasures` and `ε ∈ (0, 1]` in
terms of the Radon--Nikodym density `(μ.rnDeriv volume x).toReal` at Lebesgue-almost-every
`x ∈ I`. -/
theorem ae_one_lt_unitIntervalDeriv_repulsiveCoupling_iff_of_mem_acProbMeasures
    {μ : ProbabilityMeasure I} (hμ : μ ∈ acProbMeasures)
    {ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) 1) :
    ∀ᵐ x : I ∂(volume : Measure I),
      (1 < unitIntervalDeriv (repulsiveCoupling ε μ) x ↔
          1 < ((μ : Measure I).rnDeriv (volume : Measure I) x).toReal) ∧
        (unitIntervalDeriv (repulsiveCoupling ε μ) x < 1 ↔
          ((μ : Measure I).rnDeriv (volume : Measure I) x).toReal < 1) :=
  ae_one_lt_unitIntervalDeriv_repulsiveCoupling_iff_of_eq_withDensity
    (Measure.measurable_rnDeriv (μ : Measure I) (volume : Measure I)).ennreal_toReal.aemeasurable
    (.of_forall fun _ ↦ ENNReal.toReal_nonneg)
    (eq_withDensity_toReal_rnDeriv_of_mem_acProbMeasures hμ) hε

/-- Nonlinear self-consistent transfer operator `ℒ(μ) = (T ∘ g_{ε, μ})_* μ` associated with a
base map `T : I → I` and repulsive coupling strength `ε`. -/
noncomputable def selfConsistentTransfer (T : I → I) (ε : ℝ) (μ : ProbabilityMeasure I) :
    ProbabilityMeasure I :=
  μ.map (T ∘ repulsiveCoupling ε μ)

/-- Definitional unfolding of `selfConsistentTransfer`. -/
theorem selfConsistentTransfer_def (T : I → I) (ε : ℝ) (μ : ProbabilityMeasure I) :
    selfConsistentTransfer T ε μ = μ.map (T ∘ repulsiveCoupling ε μ) := by
  rfl

@[simp, grind =]
theorem coe_selfConsistentTransfer (T : I → I) (ε : ℝ) (μ : ProbabilityMeasure I) :
    (selfConsistentTransfer T ε μ : Measure I) =
      (μ : Measure I).map (T ∘ repulsiveCoupling ε μ) := by
  rfl

/-- Factorization `ℒ(μ) = L_T (L_{g_{ε, μ}}(μ))` for a measurable base map `T : I → I`. -/
theorem selfConsistentTransfer_eq_map_couplingPushforward {T : I → I} (hT : Measurable T)
    (ε : ℝ) (μ : ProbabilityMeasure I) :
    selfConsistentTransfer T ε μ = (couplingPushforward ε μ).map T := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [coe_selfConsistentTransfer, ProbabilityMeasure.toMeasure_map, coe_couplingPushforward,
    Measure.map_map hT (measurable_repulsiveCoupling ε μ)]

/-- Evaluation of `selfConsistentTransfer T ε μ` on a Borel set `A ⊆ I` as a preimage measure. -/
theorem selfConsistentTransfer_apply {T : I → I} (hT : Measurable T) (ε : ℝ)
    (μ : ProbabilityMeasure I) {A : Set I} (hA : MeasurableSet A) :
    (selfConsistentTransfer T ε μ : Measure I) A =
      (μ : Measure I) ((T ∘ repulsiveCoupling ε μ) ⁻¹' A) := by
  rw [coe_selfConsistentTransfer,
    Measure.map_apply (hT.comp (measurable_repulsiveCoupling ε μ)) hA]

private lemma integrable_continuousMap_unitInterval (ψ : C(I, ℝ)) :
    Integrable ψ (volume : Measure I) :=
  ψ.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)

/-- Probability measure `ψ dx` on `I` associated with a nonnegative continuous density `ψ : C(I, ℝ)`
of unit Lebesgue integral. -/
noncomputable def densityProbMeasure (ψ : C(I, ℝ)) (hψ_nonneg : ∀ x : I, 0 ≤ ψ x)
    (hψ_mass : ∫ x : I, ψ x ∂(volume : Measure I) = 1) : ProbabilityMeasure I :=
  ⟨(volume : Measure I).withDensity (fun x ↦ ENNReal.ofReal (ψ x)),
    ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal (integrable_continuousMap_unitInterval ψ)
          (.of_forall hψ_nonneg),
        hψ_mass, ENNReal.ofReal_one]⟩⟩

/-- Definitional unfolding of `densityProbMeasure` at the measure level. -/
theorem densityProbMeasure_def (ψ : C(I, ℝ)) (hψ_nonneg : ∀ x : I, 0 ≤ ψ x)
    (hψ_mass : ∫ x : I, ψ x ∂(volume : Measure I) = 1) :
    (densityProbMeasure ψ hψ_nonneg hψ_mass : Measure I) =
      (volume : Measure I).withDensity (fun x ↦ ENNReal.ofReal (ψ x)) := by
  rfl

@[simp, grind =]
theorem coe_densityProbMeasure (ψ : C(I, ℝ)) (hψ_nonneg : ∀ x : I, 0 ≤ ψ x)
    (hψ_mass : ∫ x : I, ψ x ∂(volume : Measure I) = 1) :
    (densityProbMeasure ψ hψ_nonneg hψ_mass : Measure I) =
      (volume : Measure I).withDensity (fun x ↦ ENNReal.ofReal (ψ x)) := by
  rfl

/-- Every `densityProbMeasure` belongs to `acProbMeasures`. -/
theorem densityProbMeasure_mem_acProbMeasures (ψ : C(I, ℝ)) (hψ_nonneg : ∀ x : I, 0 ≤ ψ x)
    (hψ_mass : ∫ x : I, ψ x ∂(volume : Measure I) = 1) :
    densityProbMeasure ψ hψ_nonneg hψ_mass ∈ acProbMeasures := by
  rw [mem_acProbMeasures_iff, coe_densityProbMeasure]
  exact withDensity_absolutelyContinuous _ _

/-- Every `densityProbMeasure` is atomless. -/
theorem noAtoms_densityProbMeasure (ψ : C(I, ℝ)) (hψ_nonneg : ∀ x : I, 0 ≤ ψ x)
    (hψ_mass : ∫ x : I, ψ x ∂(volume : Measure I) = 1) :
    NullSingletonClass (densityProbMeasure ψ hψ_nonneg hψ_mass : Measure I) :=
  noAtoms_of_mem_acProbMeasures (densityProbMeasure_mem_acProbMeasures ψ hψ_nonneg hψ_mass)

/-- For `μ = ψ dx` with `ψ ∈ C(I, ℝ)`, the left cumulative distribution function is the indefinite
integral `F_μ^-(x) = ∫_0^x ψ(z) dz`. -/
theorem leftCdfI_densityProbMeasure (ψ : C(I, ℝ)) (hψ_nonneg : ∀ x : I, 0 ≤ ψ x)
    (hψ_mass : ∫ x : I, ψ x ∂(volume : Measure I) = 1) (x : I) :
    leftCdfI (densityProbMeasure ψ hψ_nonneg hψ_mass) x =
      ∫ z in (0 : ℝ)..(x : ℝ), ψ (Set.projIcc 0 1 zero_le_one z) := by
  let ψR : ℝ → ℝ := fun z ↦ ψ (Set.projIcc 0 1 zero_le_one z)
  have hψR_cont : Continuous ψR := ψ.continuous.comp continuous_projIcc
  have hwith :
      ((volume : Measure I).withDensity (fun x ↦ ENNReal.ofReal (ψ x))).real (Set.Iio x) =
        ∫ z in Set.Iio x, ψ z ∂(volume : Measure I) := by
    rw [measureReal_def, withDensity_apply _ measurableSet_Iio,
      ← ofReal_integral_eq_lintegral_ofReal
        (integrable_continuousMap_unitInterval ψ).integrableOn (.of_forall hψ_nonneg),
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iio fun z _ ↦ hψ_nonneg z)]
  rw [leftCdfI_def, coe_densityProbMeasure, hwith]
  have hae_set : (Set.Iio x : Set I) =ᵐ[(volume : Measure I)] Set.Ioc (0 : I) x := by
    have h1 : (Set.Iio x : Set I) =ᵐ[(volume : Measure I)] Set.Iic x := Iio_ae_eq_Iic
    have h2 : (Set.Ioc (0 : I) x : Set I) =ᵐ[(volume : Measure I)] Set.Icc (0 : I) x :=
      Ioc_ae_eq_Icc
    have h3 : Set.Iic x = Set.Icc (0 : I) x := Set.Icc_bot.symm
    exact h1.trans (h3 ▸ h2.symm)
  rw [setIntegral_congr_set hae_set, intervalIntegral.integral_of_le x.2.1]
  have hsub : Set.Ioc (0 : ℝ) (x : ℝ) ⊆ (I : Set ℝ) :=
    fun z hz ↦ ⟨hz.1.le, hz.2.trans x.2.2⟩
  have hpre : (Subtype.val ⁻¹' Set.Ioc (0 : ℝ) (x : ℝ) : Set I) = Set.Ioc (0 : I) x := by
    ext y
    exact Iff.rfl
  rw [← Measure.restrict_restrict_of_subset hsub, ← unitInterval.measurePreserving_coe.map_eq,
    setIntegral_map measurableSet_Ioc hψR_cont.aestronglyMeasurable
      measurable_subtype_coe.aemeasurable,
    hpre]
  refine setIntegral_congr_fun measurableSet_Ioc fun y _ ↦ ?_
  dsimp only [ψR]
  rw [projIcc_coe_unitInterval]

/-- For a continuous probability density `ψ ∈ C(I, ℝ)` and `ε ∈ [0, 1]`, the real extension of
`repulsiveCoupling ε (densityProbMeasure ψ ...)` is $C^1$ on `[0, 1]`. -/
theorem contDiffOn_repulsiveCoupling_densityProbMeasure {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (ψ : C(I, ℝ)) (hψ_nonneg : ∀ x : I, 0 ≤ ψ x)
    (hψ_mass : ∫ x : I, ψ x ∂(volume : Measure I) = 1) :
    ContDiffOn ℝ 1
      (unitIntervalRealExt (repulsiveCoupling ε (densityProbMeasure ψ hψ_nonneg hψ_mass)))
      (Set.Icc 0 1) := by
  let ψR : ℝ → ℝ := fun z ↦ ψ (Set.projIcc 0 1 zero_le_one z)
  have hψR_cont : Continuous ψR := ψ.continuous.comp continuous_projIcc
  let G : ℝ → ℝ := fun t ↦ (1 - ε) * t + ε * ∫ z in (0 : ℝ)..t, ψR z
  have hG_deriv : ∀ t : ℝ, HasDerivAt G ((1 - ε) + ε * ψR t) t := by
    intro t
    have hint : HasDerivAt (fun s : ℝ ↦ ∫ z in (0 : ℝ)..s, ψR z) (ψR t) t :=
      intervalIntegral.integral_hasDerivAt_right (hψR_cont.intervalIntegrable 0 t)
        (hψR_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hψR_cont.continuousAt
    have hlin : HasDerivAt (fun s : ℝ ↦ (1 - ε) * s) (1 - ε) t := by
      simpa using (hasDerivAt_id t).const_mul (1 - ε)
    exact hlin.add (hint.const_mul ε)
  have hG_c1 : ContDiff ℝ 1 G :=
    contDiff_one_iff_deriv.mpr ⟨fun t ↦ (hG_deriv t).differentiableAt,
      by
        have hderiv_eq : deriv G = fun t ↦ (1 - ε) + ε * ψR t :=
          funext fun t ↦ (hG_deriv t).deriv
        rw [hderiv_eq]
        fun_prop⟩
  refine hG_c1.contDiffOn.congr (unitIntervalRealExt_eqOn fun y ↦ ?_)
  dsimp only [G, ψR]
  rw [coe_repulsiveCoupling hε0 hε1, leftCdfI_densityProbMeasure]

/-- Derivative formula `g'_{ε, μ}(x) = (1 - ε) + ε * ψ(x)` for `μ = ψ dx` with `ψ ∈ C(I, ℝ)` and
`ε ∈ [0, 1]`. -/
theorem unitIntervalDeriv_repulsiveCoupling_densityProbMeasure {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (ψ : C(I, ℝ)) (hψ_nonneg : ∀ x : I, 0 ≤ ψ x)
    (hψ_mass : ∫ x : I, ψ x ∂(volume : Measure I) = 1) (x : I) :
    unitIntervalDeriv (repulsiveCoupling ε (densityProbMeasure ψ hψ_nonneg hψ_mass)) x =
      (1 - ε) + ε * ψ x := by
  let ψR : ℝ → ℝ := fun z ↦ ψ (Set.projIcc 0 1 zero_le_one z)
  have hψR_cont : Continuous ψR := ψ.continuous.comp continuous_projIcc
  let G : ℝ → ℝ := fun t ↦ (1 - ε) * t + ε * ∫ z in (0 : ℝ)..t, ψR z
  have hG_deriv : HasDerivAt G ((1 - ε) + ε * ψR (x : ℝ)) (x : ℝ) := by
    have hint : HasDerivAt (fun s : ℝ ↦ ∫ z in (0 : ℝ)..s, ψR z) (ψR (x : ℝ)) (x : ℝ) :=
      intervalIntegral.integral_hasDerivAt_right (hψR_cont.intervalIntegrable 0 (x : ℝ))
        (hψR_cont.stronglyMeasurableAtFilter volume (𝓝 (x : ℝ))) hψR_cont.continuousAt
    have hlin : HasDerivAt (fun s : ℝ ↦ (1 - ε) * s) (1 - ε) (x : ℝ) := by
      simpa using (hasDerivAt_id (x : ℝ)).const_mul (1 - ε)
    exact hlin.add (hint.const_mul ε)
  have hG_eq : ∀ y : I, G (y : ℝ) =
      (repulsiveCoupling ε (densityProbMeasure ψ hψ_nonneg hψ_mass) y : ℝ) := fun y ↦ by
    dsimp only [G, ψR]
    rw [coe_repulsiveCoupling hε0 hε1, leftCdfI_densityProbMeasure]
  rw [unitIntervalDeriv_eq_deriv hG_eq hG_deriv.differentiableAt, hG_deriv.deriv]
  dsimp only [ψR]
  rw [projIcc_coe_unitInterval]

private lemma contDiffOn_comp_unitInterval {T g : I → I}
    (hT_c1 : ContDiffOn ℝ 1 (unitIntervalRealExt T) (Set.Icc 0 1))
    (hg_c1 : ContDiffOn ℝ 1 (unitIntervalRealExt g) (Set.Icc 0 1)) :
    ContDiffOn ℝ 1 (unitIntervalRealExt (T ∘ g)) (Set.Icc 0 1) := by
  have hmaps : Set.MapsTo (unitIntervalRealExt g) (Set.Icc 0 1) (Set.Icc 0 1) := by
    intro t ht
    rw [unitIntervalRealExt_coe g ⟨t, ht⟩]
    exact (g ⟨t, ht⟩).2
  refine (hT_c1.comp hg_c1 hmaps).congr (unitIntervalRealExt_eqOn fun y ↦ ?_)
  simp [Function.comp_apply]

private lemma unitIntervalDeriv_comp {T g : I → I}
    (hT_c1 : ContDiffOn ℝ 1 (unitIntervalRealExt T) (Set.Icc 0 1))
    (hg_c1 : ContDiffOn ℝ 1 (unitIntervalRealExt g) (Set.Icc 0 1)) (y : I) :
    unitIntervalDeriv (T ∘ g) y =
      unitIntervalDeriv T (g y) * unitIntervalDeriv g y := by
  have hmaps : Set.MapsTo (unitIntervalRealExt g) (Set.Icc 0 1) (Set.Icc 0 1) := by
    intro t ht
    rw [unitIntervalRealExt_coe g ⟨t, ht⟩]
    exact (g ⟨t, ht⟩).2
  have hg_d := hasDerivWithinAt_unitIntervalRealExt hg_c1 y
  have hT_d := hasDerivWithinAt_unitIntervalRealExt hT_c1 (g y)
  rw [← unitIntervalRealExt_coe g y] at hT_d
  have hcomp := hT_d.comp (y : ℝ) hg_d hmaps
  have heq : ∀ z : I, ((unitIntervalRealExt T ∘ unitIntervalRealExt g) (z : ℝ)) =
      ((T ∘ g) z : ℝ) := fun z ↦ by
    simp [Function.comp_apply]
  rw [unitIntervalDeriv_eq_of_eqOn heq y]
  exact hcomp.derivWithin (uniqueDiffOn_Icc zero_lt_one (y : ℝ) y.2)

/-- Perron--Frobenius density `(ℒ ψ)(x)` of the pushforward measure `selfConsistentTransfer T ε μ`
for `μ = densityProbMeasure ψ hψ_nonneg hψ_mass`, equal to
`ψ(y) / (T'(g_{ε, μ}(y)) * ((1 - ε) + ε * ψ(y)))` at the preimage `y = (T ∘ g_{ε, μ})⁻¹(x)` for
`x` in the image of `T ∘ g_{ε, μ}` and `0` outside. -/
noncomputable def stoDensity (T : I → I) (ε : ℝ) (ψ : C(I, ℝ)) (hψ_nonneg : ∀ x : I, 0 ≤ ψ x)
    (hψ_mass : ∫ x : I, ψ x ∂(volume : Measure I) = 1) (x : I) : ℝ := by
  classical
  let μ := densityProbMeasure ψ hψ_nonneg hψ_mass
  exact if x ∈ Set.range (T ∘ repulsiveCoupling ε μ) then
    let y := Function.invFun (T ∘ repulsiveCoupling ε μ) x
    ψ y / (unitIntervalDeriv T (repulsiveCoupling ε μ y) * ((1 - ε) + ε * ψ y))
  else 0

/-- Definitional unfolding of `stoDensity` via classical `ite`. -/
theorem stoDensity_def (T : I → I) (ε : ℝ) (ψ : C(I, ℝ)) (hψ_nonneg : ∀ x : I, 0 ≤ ψ x)
    (hψ_mass : ∫ x : I, ψ x ∂(volume : Measure I) = 1) (x : I) :
    stoDensity T ε ψ hψ_nonneg hψ_mass x =
      @ite ℝ (x ∈ Set.range
        (T ∘ repulsiveCoupling ε (densityProbMeasure ψ hψ_nonneg hψ_mass)))
        (Classical.propDecidable _)
        (let y := Function.invFun
          (T ∘ repulsiveCoupling ε (densityProbMeasure ψ hψ_nonneg hψ_mass)) x
         ψ y / (unitIntervalDeriv T
          (repulsiveCoupling ε (densityProbMeasure ψ hψ_nonneg hψ_mass) y) *
          ((1 - ε) + ε * ψ y)))
        0 := by
  rfl

/-- Outside `Set.range T`, `stoDensity` vanishes identically. -/
theorem stoDensity_of_notMem_range {T : I → I} (ε : ℝ) (ψ : C(I, ℝ))
    (hψ_nonneg : ∀ x : I, 0 ≤ ψ x) (hψ_mass : ∫ x : I, ψ x ∂(volume : Measure I) = 1)
    {x : I} (hx : x ∉ Set.range T) :
    stoDensity T ε ψ hψ_nonneg hψ_mass x = 0 := by
  have hx' : x ∉ Set.range (T ∘ repulsiveCoupling ε (densityProbMeasure ψ hψ_nonneg hψ_mass)) :=
    fun ⟨y, hy⟩ ↦ hx ⟨_, hy⟩
  rw [stoDensity_def, ite_eq_right hx']

section PerronFrobenius

variable {T : I → I} {ε : ℝ}
  (hT_c1 : ContDiffOn ℝ 1 (unitIntervalRealExt T) (Set.Icc 0 1))
  (hT_pos : ∀ x : I, 0 < unitIntervalDeriv T x)
  (hε : ε ∈ Set.Ioo 0 1)

include hT_c1 hT_pos hε in
/-- Evaluating `stoDensity` at `T (repulsiveCoupling ε μ y)` gives
`ψ(y) / (T'(g_{ε, μ}(y)) * ((1 - ε) + ε * ψ(y)))`. -/
theorem stoDensity_apply_comp (ψ : C(I, ℝ)) (hψ_nonneg : ∀ x : I, 0 ≤ ψ x)
    (hψ_mass : ∫ x : I, ψ x ∂(volume : Measure I) = 1) (y : I) :
    stoDensity T ε ψ hψ_nonneg hψ_mass
      (T (repulsiveCoupling ε (densityProbMeasure ψ hψ_nonneg hψ_mass) y)) =
      ψ y / (unitIntervalDeriv T
        (repulsiveCoupling ε (densityProbMeasure ψ hψ_nonneg hψ_mass) y) *
        ((1 - ε) + ε * ψ y)) := by
  set μ := densityProbMeasure ψ hψ_nonneg hψ_mass
  let F : I → I := T ∘ repulsiveCoupling ε μ
  have hF_inj : Function.Injective F :=
    (strictMono_of_deriv_pos hT_c1 hT_pos).injective.comp
      (strictMono_repulsiveCoupling hε.1.le hε.2 μ).injective
  have hmem : F y ∈ Set.range F := ⟨y, rfl⟩
  have hinv : Function.invFun F (F y) = y := Function.leftInverse_invFun hF_inj y
  rw [stoDensity_def]
  change @ite ℝ (F y ∈ Set.range F) (Classical.propDecidable _)
    (ψ (Function.invFun F (F y)) /
      (unitIntervalDeriv T (repulsiveCoupling ε μ (Function.invFun F (F y))) *
        ((1 - ε) + ε * ψ (Function.invFun F (F y))))) 0 = _
  rw [ite_eq_left hmem, hinv]

include hT_c1 hT_pos hε in
/-- Chain-rule formula for `stoDensity` on `Set.range T` in terms of `Function.invFun T` and the
inverse coupling `(repulsiveCouplingOrderIso hε.1.le hε.2 μ).symm`:
`(ℒ ψ)(x) = ψ(g_{ε, μ}⁻¹(T⁻¹(x))) / (T'(T⁻¹(x)) * ((1 - ε) + ε * ψ(g_{ε, μ}⁻¹(T⁻¹(x)))))`. -/
theorem stoDensity_eq_chainRule (ψ : C(I, ℝ)) (hψ_nonneg : ∀ x : I, 0 ≤ ψ x)
    (hψ_mass : ∫ x : I, ψ x ∂(volume : Measure I) = 1) {x : I} (hx : x ∈ Set.range T) :
    stoDensity T ε ψ hψ_nonneg hψ_mass x =
      ψ ((@repulsiveCouplingOrderIso ε hε.1.le hε.2 (densityProbMeasure ψ hψ_nonneg hψ_mass)
          (noAtoms_densityProbMeasure ψ hψ_nonneg hψ_mass)).symm (Function.invFun T x)) /
        (unitIntervalDeriv T (Function.invFun T x) *
          ((1 - ε) + ε * ψ ((@repulsiveCouplingOrderIso ε hε.1.le hε.2
            (densityProbMeasure ψ hψ_nonneg hψ_mass)
            (noAtoms_densityProbMeasure ψ hψ_nonneg hψ_mass)).symm (Function.invFun T x)))) := by
  have := noAtoms_densityProbMeasure ψ hψ_nonneg hψ_mass
  set μ := densityProbMeasure ψ hψ_nonneg hψ_mass
  set z := Function.invFun T x
  set y := (repulsiveCouplingOrderIso hε.1.le hε.2 μ).symm z
  have hTz : T z = x := Function.invFun_eq hx
  have hgy : repulsiveCoupling ε μ y = z := repulsiveCoupling_symm_apply hε.1.le hε.2 μ z
  have hxF : T (repulsiveCoupling ε μ y) = x := by rw [hgy, hTz]
  rw [← hxF, stoDensity_apply_comp hT_c1 hT_pos hε ψ hψ_nonneg hψ_mass y, hgy]

include hT_c1 hT_pos hε in
/-- Jacobian form `(ℒ ψ)(x) = ψ(F⁻¹(x)) / |F'(F⁻¹(x))|` for `F = T ∘ g_{ε, μ}` on `Set.range T`. -/
theorem stoDensity_eq_div_abs_unitIntervalDeriv (ψ : C(I, ℝ)) (hψ_nonneg : ∀ x : I, 0 ≤ ψ x)
    (hψ_mass : ∫ x : I, ψ x ∂(volume : Measure I) = 1) {x : I} (hx : x ∈ Set.range T) :
    stoDensity T ε ψ hψ_nonneg hψ_mass x =
      ψ (Function.invFun
          (T ∘ repulsiveCoupling ε (densityProbMeasure ψ hψ_nonneg hψ_mass)) x) /
        |unitIntervalDeriv
          (T ∘ repulsiveCoupling ε (densityProbMeasure ψ hψ_nonneg hψ_mass))
          (Function.invFun
            (T ∘ repulsiveCoupling ε (densityProbMeasure ψ hψ_nonneg hψ_mass)) x)| := by
  have := noAtoms_densityProbMeasure ψ hψ_nonneg hψ_mass
  set μ := densityProbMeasure ψ hψ_nonneg hψ_mass
  set F := T ∘ repulsiveCoupling ε μ
  set y := Function.invFun F x
  have hg_surj := surjective_repulsiveCoupling_of_noAtoms hε.1.le hε.2.le μ
  obtain ⟨z, rfl⟩ := hx
  obtain ⟨y₀, rfl⟩ := hg_surj z
  have hF_inj : Function.Injective F :=
    (strictMono_of_deriv_pos hT_c1 hT_pos).injective.comp
      (strictMono_repulsiveCoupling hε.1.le hε.2 μ).injective
  have hy_eq : y = y₀ := Function.leftInverse_invFun hF_inj y₀
  rw [hy_eq, stoDensity_apply_comp hT_c1 hT_pos hε ψ hψ_nonneg hψ_mass y₀]
  have hg_c1 :=
    contDiffOn_repulsiveCoupling_densityProbMeasure hε.1.le hε.2.le ψ hψ_nonneg hψ_mass
  have hF_deriv : unitIntervalDeriv F y₀ =
      unitIntervalDeriv T (repulsiveCoupling ε μ y₀) * ((1 - ε) + ε * ψ y₀) := by
    rw [unitIntervalDeriv_comp hT_c1 hg_c1 y₀,
      unitIntervalDeriv_repulsiveCoupling_densityProbMeasure hε.1.le hε.2.le ψ hψ_nonneg hψ_mass]
  have hg_pos : 0 < (1 - ε) + ε * ψ y₀ :=
    add_pos_of_pos_of_nonneg (sub_pos.mpr hε.2) (mul_nonneg hε.1.le (hψ_nonneg y₀))
  have hprod_pos : 0 < unitIntervalDeriv T (repulsiveCoupling ε μ y₀) * ((1 - ε) + ε * ψ y₀) :=
    mul_pos (hT_pos _) hg_pos
  rw [hF_deriv, abs_of_pos hprod_pos]

private lemma setLIntegral_unitInterval_eq_image {C : Set I} (hC : MeasurableSet C)
    {w : ℝ → ℝ≥0∞} (hw : Measurable w) :
    ∫⁻ x in C, w (x : ℝ) ∂(volume : Measure I) =
      ∫⁻ r in Subtype.val '' C, w r ∂(volume : Measure ℝ) := by
  have hCm : MeasurableSet (Subtype.val '' C) :=
    unitInterval.measurableEmbedding_coe.measurableSet_image.mpr hC
  have hsub : Subtype.val '' C ⊆ (I : Set ℝ) := fun _ ⟨x, _, hx⟩ ↦ hx ▸ x.2
  rw [← Measure.restrict_restrict_of_subset hsub, ← unitInterval.measurePreserving_coe.map_eq,
    setLIntegral_map hCm hw measurable_subtype_coe,
    Set.preimage_image_eq C Subtype.val_injective]

include hT_c1 hT_pos hε in
/-- Perron--Frobenius action of `selfConsistentTransfer` on continuous probability densities:
for `μ = ψ dx` with `ψ ∈ C(I, ℝ)`, `(selfConsistentTransfer T ε μ : Measure I)` has Lebesgue
density `stoDensity T ε ψ hψ_nonneg hψ_mass`. -/
theorem selfConsistentTransfer_densityProbMeasure (ψ : C(I, ℝ)) (hψ_nonneg : ∀ x : I, 0 ≤ ψ x)
    (hψ_mass : ∫ x : I, ψ x ∂(volume : Measure I) = 1) :
    (selfConsistentTransfer T ε (densityProbMeasure ψ hψ_nonneg hψ_mass) : Measure I) =
      (volume : Measure I).withDensity
        (fun x ↦ ENNReal.ofReal (stoDensity T ε ψ hψ_nonneg hψ_mass x)) := by
  have := noAtoms_densityProbMeasure ψ hψ_nonneg hψ_mass
  set μ := densityProbMeasure ψ hψ_nonneg hψ_mass
  let g := repulsiveCoupling ε μ
  let F := T ∘ g
  let ρ := stoDensity T ε ψ hψ_nonneg hψ_mass
  have hg_c1 := contDiffOn_repulsiveCoupling_densityProbMeasure hε.1.le hε.2.le ψ hψ_nonneg hψ_mass
  have hF_c1 : ContDiffOn ℝ 1 (unitIntervalRealExt F) (Set.Icc 0 1) :=
    contDiffOn_comp_unitInterval hT_c1 hg_c1
  have hF_inj : Function.Injective F :=
    (strictMono_of_deriv_pos hT_c1 hT_pos).injective.comp
      (strictMono_repulsiveCoupling hε.1.le hε.2 μ).injective
  have hrange_F : Set.range F = Set.Icc (T 0) (T 1) := by
    rw [Set.range_comp, (surjective_repulsiveCoupling_of_noAtoms hε.1.le hε.2.le μ).range_eq,
      Set.image_univ, range_eq_Icc_of_deriv_pos hT_c1 hT_pos]
  have hrange_meas : MeasurableSet (Set.range F) := by
    rw [hrange_F]
    exact isClosed_Icc.measurableSet
  have hF_emb : Topology.IsClosedEmbedding F :=
    (continuous_of_c1_unitInterval hF_c1).isClosedEmbedding hF_inj
  have hρ_meas : Measurable ρ := by
    let e : I ≃ₜ Set.range F := hF_emb.toIsEmbedding.toHomeomorph
    let q : I → ℝ := fun y ↦ ψ y / (unitIntervalDeriv T (g y) * ((1 - ε) + ε * ψ y))
    have hq_cont : Continuous q := by
      have hden : ∀ y : I, unitIntervalDeriv T (g y) * ((1 - ε) + ε * ψ y) ≠ 0 := fun y ↦
        (mul_pos (hT_pos (g y))
          (add_pos_of_pos_of_nonneg (sub_pos.mpr hε.2)
            (mul_nonneg hε.1.le (hψ_nonneg y)))).ne'
      have hTd : Continuous (fun y : I ↦ unitIntervalDeriv T (g y)) :=
        (continuous_unitIntervalDeriv hT_c1).comp (continuous_repulsiveCoupling_of_noAtoms ε μ)
      exact ψ.continuous.div (hTd.mul (continuous_const.add (continuous_const.mul ψ.continuous)))
        hden
    let hpiece : Set.range F → ℝ := fun x ↦ q (e.symm x)
    have hh_meas : Measurable hpiece := hq_cont.measurable.comp e.symm.continuous.measurable
    have hρ_eq : ρ = Function.extend (Subtype.val : Set.range F → I) hpiece 0 := by
      ext x
      by_cases hx : x ∈ Set.range F
      · obtain ⟨y, rfl⟩ := hx
        have he : e.symm ⟨F y, ⟨y, rfl⟩⟩ = y := e.symm_apply_apply y
        have h1 : ρ (F y) = q y :=
          stoDensity_apply_comp hT_c1 hT_pos hε ψ hψ_nonneg hψ_mass y
        have h2 : Function.extend (Subtype.val : Set.range F → I) hpiece 0 (F y) =
            hpiece ⟨F y, ⟨y, rfl⟩⟩ :=
          Subtype.val_injective.extend_apply hpiece 0 ⟨F y, ⟨y, rfl⟩⟩
        rw [h1, h2]
        dsimp only [hpiece]
        rw [he]
      · have h1 : ρ x = 0 := by
          dsimp only [ρ]
          rw [stoDensity_def, ite_eq_right hx]
        have h2 : Function.extend (Subtype.val : Set.range F → I) hpiece 0 x = 0 :=
          Function.extend_apply' _ _ _ fun ⟨z, hz⟩ ↦ hx (hz ▸ z.2)
        rw [h1, h2]
    rw [hρ_eq]
    exact (MeasurableEmbedding.subtype_coe hrange_meas).measurable_extend hh_meas measurable_const
  ext A hA
  rw [selfConsistentTransfer_apply (measurable_of_c1_unitInterval hT_c1) ε μ hA,
    coe_densityProbMeasure,
    withDensity_apply _ ((measurable_of_c1_unitInterval hF_c1) hA),
    withDensity_apply _ hA]
  let B : Set I := F ⁻¹' A
  have hBm : MeasurableSet B := (measurable_of_c1_unitInterval hF_c1) hA
  have hFB_eq : F '' B = A ∩ Set.range F := Set.image_preimage_eq_inter_range
  have hFBm : MeasurableSet (F '' B) := by
    rw [hFB_eq]
    exact hA.inter hrange_meas
  have hsplit : ∫⁻ x in A, ENNReal.ofReal (ρ x) ∂(volume : Measure I) =
      ∫⁻ x in F '' B, ENNReal.ofReal (ρ x) ∂(volume : Measure I) := by
    have hdiff : ∫⁻ x in A \ Set.range F, ENNReal.ofReal (ρ x) ∂(volume : Measure I) = 0 := by
      refine setLIntegral_eq_zero (hA.diff hrange_meas) fun x hx ↦ ?_
      have h0 : ρ x = 0 := by
        dsimp only [ρ]
        rw [stoDensity_def, ite_eq_right hx.2]
      simp [h0]
    rw [hFB_eq, ← lintegral_inter_add_sdiff _ A hrange_meas, hdiff, add_zero]
  rw [hsplit]
  let u : ℝ → ℝ≥0∞ := fun r ↦ ENNReal.ofReal (ρ (Set.projIcc 0 1 zero_le_one r))
  have hu_meas : Measurable u :=
    ENNReal.measurable_ofReal.comp (hρ_meas.comp continuous_projIcc.measurable)
  have hLHS_R : ∫⁻ x in F '' B, ENNReal.ofReal (ρ x) ∂(volume : Measure I) =
      ∫⁻ r in Subtype.val '' (F '' B), u r ∂(volume : Measure ℝ) := by
    rw [← setLIntegral_unitInterval_eq_image hFBm hu_meas]
    refine setLIntegral_congr_fun hFBm fun x _ ↦ ?_
    dsimp only [u]
    rw [projIcc_coe_unitInterval]
  rw [hLHS_R]
  let s : Set ℝ := Subtype.val '' B
  have hs_meas : MeasurableSet s := unitInterval.measurableEmbedding_coe.measurableSet_image.mpr hBm
  have hs_sub : s ⊆ Set.Icc 0 1 := fun _ ⟨y, _, hy⟩ ↦ hy ▸ y.2
  let f : ℝ → ℝ := unitIntervalRealExt F
  let f' : ℝ → ℝ := fun t ↦ unitIntervalDeriv F (Set.projIcc 0 1 zero_le_one t)
  have hf_img : f '' s = Subtype.val '' (F '' B) := by
    ext r
    simp only [s, f, Set.mem_image, exists_exists_and_eq_and, unitIntervalRealExt_coe]
  have hf_deriv : ∀ t ∈ s, HasDerivWithinAt f (f' t) s t := by
    rintro _ ⟨y, hy, rfl⟩
    dsimp only [f']
    rw [projIcc_coe_unitInterval]
    exact (hasDerivWithinAt_unitIntervalRealExt hF_c1 y).mono hs_sub
  have hf_inj : Set.InjOn f s := by
    rintro _ ⟨y₁, _, rfl⟩ _ ⟨y₂, _, rfl⟩ heq
    simp only [f, unitIntervalRealExt_coe] at heq
    exact congrArg Subtype.val (hF_inj (Subtype.ext heq))
  have hf'_meas : Measurable (fun t : ℝ ↦ ENNReal.ofReal |f' t| * u (f t)) := by
    have hf_cont : Continuous f := by
      dsimp only [f]
      rw [unitIntervalRealExt_def]
      exact (continuous_subtype_val.comp (continuous_of_c1_unitInterval hF_c1)).comp
        continuous_projIcc
    have hf'_cont : Continuous f' :=
      (continuous_unitIntervalDeriv hF_c1).comp continuous_projIcc
    exact (ENNReal.measurable_ofReal.comp hf'_cont.abs.measurable).mul
      (hu_meas.comp hf_cont.measurable)
  rw [← hf_img, lintegral_image_eq_lintegral_abs_deriv_mul hs_meas hf_deriv hf_inj u,
    ← setLIntegral_unitInterval_eq_image hBm hf'_meas]
  symm
  refine setLIntegral_congr_fun hBm fun y _ ↦ ?_
  dsimp only [f', f, u]
  rw [projIcc_coe_unitInterval, unitIntervalRealExt_coe, projIcc_coe_unitInterval]
  have hF_y : unitIntervalDeriv F y =
      unitIntervalDeriv T (g y) * ((1 - ε) + ε * ψ y) := by
    rw [unitIntervalDeriv_comp hT_c1 hg_c1 y,
      unitIntervalDeriv_repulsiveCoupling_densityProbMeasure hε.1.le hε.2.le ψ hψ_nonneg hψ_mass]
  have hg_pos : 0 < (1 - ε) + ε * ψ y :=
    add_pos_of_pos_of_nonneg (sub_pos.mpr hε.2) (mul_nonneg hε.1.le (hψ_nonneg y))
  have hden_pos : 0 < unitIntervalDeriv T (g y) * ((1 - ε) + ε * ψ y) :=
    mul_pos (hT_pos (g y)) hg_pos
  have hρ_y : ρ (F y) = ψ y / (unitIntervalDeriv T (g y) * ((1 - ε) + ε * ψ y)) :=
    stoDensity_apply_comp hT_c1 hT_pos hε ψ hψ_nonneg hψ_mass y
  rw [hF_y, abs_of_pos hden_pos, hρ_y, ← ENNReal.ofReal_mul hden_pos.le,
    mul_div_cancel₀ _ hden_pos.ne']

end PerronFrobenius

/-! ### 4. Wasserstein Contraction of the Coupling Pushforward and Self-Consistent Transfer -/

/-- For an atomless probability measure `μ` on `I`, composing `repulsiveCoupling ε μ` with
`quantileI μ` reduces to convex interpolation `unitIntervalMix ε (quantileI μ u) u`. -/
theorem repulsiveCoupling_quantileI_of_noAtoms (ε : ℝ) (μ : ProbabilityMeasure I)
    [NullSingletonClass (μ : Measure I)] (u : I) :
    repulsiveCoupling ε μ (quantileI μ u) = unitIntervalMix ε (quantileI μ u) u := by
  rw [repulsiveCoupling_def]
  congr 1
  exact Subtype.ext (leftCdfI_quantileI μ u)

/-- Quantile pushforward identity `Q_{(g_{ε, μ})_* μ}(u) = g_{ε, μ}(Q_μ(u))` for arbitrary
probability measures `μ` on `I`, `ε ∈ [0, 1]`, and positive levels `0 < u`. -/
theorem quantileI_couplingPushforward_of_pos {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (μ : ProbabilityMeasure I) {u : I} (hu : 0 < u) :
    quantileI (couplingPushforward ε μ) u = repulsiveCoupling ε μ (quantileI μ u) := by
  rw [couplingPushforward_def]
  exact quantileI_map_of_monotone_of_leftContinuous
    (monotone_repulsiveCoupling hε0 hε1 μ)
    (continuousWithinAt_Iic_repulsiveCoupling ε μ) μ hu

/-- Quantile equivariance `Q_{(g_{ε, μ})_* μ}(u) = g_{ε, μ}(Q_μ(u))` across all `u ∈ I` for an
atomless probability measure `μ` and `ε ∈ (0, 1)`. -/
theorem quantileI_couplingPushforward_eq_apply {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1)
    (μ : ProbabilityMeasure I) [NullSingletonClass (μ : Measure I)] (u : I) :
    quantileI (couplingPushforward ε μ) u = repulsiveCoupling ε μ (quantileI μ u) := by
  rw [couplingPushforward_def]
  exact quantileI_map_of_monotone_of_continuous
    (monotone_repulsiveCoupling hε.1.le hε.2.le μ)
    (continuous_repulsiveCoupling_of_noAtoms ε μ) μ u

/-- Explicit linear quantile formula `Q_{(g_{ε, μ})_* μ}(u) = (1 - ε) * Q_μ(u) + ε * u` across all
`u ∈ I` for an atomless probability measure `μ` and `ε ∈ (0, 1)`. -/
theorem coe_quantileI_couplingPushforward {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1)
    (μ : ProbabilityMeasure I) [NullSingletonClass (μ : Measure I)] (u : I) :
    (quantileI (couplingPushforward ε μ) u : ℝ) =
      (1 - ε) * (quantileI μ u : ℝ) + ε * (u : ℝ) := by
  rw [quantileI_couplingPushforward_eq_apply hε μ u,
    repulsiveCoupling_quantileI_of_noAtoms ε μ u,
    coe_unitIntervalMix hε.1.le hε.2.le]

/-- For `0 ≤ ε < 1`, `couplingPushforward ε` preserves atomlessness (`NullSingletonClass`). -/
theorem noAtoms_couplingPushforward {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (μ : ProbabilityMeasure I) [NullSingletonClass (μ : Measure I)] :
    NullSingletonClass (couplingPushforward ε μ : Measure I) := by
  refine ⟨fun y ↦ ?_⟩
  rw [couplingPushforward_apply ε μ (measurableSet_singleton y)]
  have hsub : (repulsiveCoupling ε μ ⁻¹' ({y} : Set I)).Subsingleton :=
    fun a ha b hb ↦ (strictMono_repulsiveCoupling hε0 hε1 μ).injective (ha.trans hb.symm)
  exact hsub.measure_zero (μ : Measure I)

private lemma noAtoms_iterate_couplingPushforward {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (μ : ProbabilityMeasure I) [NullSingletonClass (μ : Measure I)] (n : ℕ) :
    NullSingletonClass (((couplingPushforward ε)^[n] μ) : Measure I) := by
  induction n with
  | zero => exact inferInstanceAs (NullSingletonClass (μ : Measure I))
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact @noAtoms_couplingPushforward ε hε0 hε1 ((couplingPushforward ε)^[n] μ) ih

/-- Exact `1`-Wasserstein contraction toward uniform Lebesgue measure under one pure repulsive
coupling step: `d_W(m, L_{g_{ε, μ}} μ) = (1 - ε) * d_W(m, μ)` for atomless `μ` and `ε ∈ (0, 1)`. -/
theorem wassersteinDistI_unitLebesgue_couplingPushforward {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1)
    (μ : ProbabilityMeasure I) [NullSingletonClass (μ : Measure I)] :
    wassersteinDistI unitLebesgue (couplingPushforward ε μ) =
      (1 - ε) * wassersteinDistI unitLebesgue μ := by
  rw [wassersteinDistI_eq_integral_abs_quantileI, wassersteinDistI_eq_integral_abs_quantileI,
    ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  dsimp only
  rw [quantileI_unitLebesgue, coe_quantileI_couplingPushforward hε μ u]
  have hring : (u : ℝ) - ((1 - ε) * (quantileI μ u : ℝ) + ε * (u : ℝ)) =
      (1 - ε) * ((u : ℝ) - (quantileI μ u : ℝ)) := by ring
  rw [hring, abs_mul, abs_of_nonneg (sub_nonneg.mpr hε.2.le)]

/-- Iterated `1`-Wasserstein contraction toward uniform Lebesgue measure under the coupling-only
evolution: `d_W(m, (L_g)^n μ) = (1 - ε)^n * d_W(m, μ)` for atomless `μ` and `ε ∈ (0, 1)`. -/
theorem wassersteinDistI_unitLebesgue_iterate_couplingPushforward {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1)
    (μ : ProbabilityMeasure I) [NullSingletonClass (μ : Measure I)] (n : ℕ) :
    wassersteinDistI unitLebesgue ((couplingPushforward ε)^[n] μ) =
      (1 - ε) ^ n * wassersteinDistI unitLebesgue μ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hno : NullSingletonClass (((couplingPushforward ε)^[n] μ) : Measure I) :=
      noAtoms_iterate_couplingPushforward hε.1.le hε.2 μ n
    rw [Function.iterate_succ_apply',
      @wassersteinDistI_unitLebesgue_couplingPushforward ε hε _ hno, ih, pow_succ', mul_assoc]

/-- Under the coupling-only evolution, every atomless initial probability measure on `I` converges
weakly to `unitLebesgue` for `ε ∈ (0, 1)`. -/
theorem tendsto_iterate_couplingPushforward_unitLebesgue {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1)
    (μ : ProbabilityMeasure I) [NullSingletonClass (μ : Measure I)] :
    Tendsto (fun n ↦ (couplingPushforward ε)^[n] μ) atTop (𝓝 unitLebesgue) := by
  rw [tendsto_iff_wassersteinDistI_tendsto_zero]
  have heq : (fun n ↦ wassersteinDistI ((couplingPushforward ε)^[n] μ) unitLebesgue) =
      fun n ↦ (1 - ε) ^ n * wassersteinDistI unitLebesgue μ := by
    ext n
    rw [wassersteinDistI_comm, wassersteinDistI_unitLebesgue_iterate_couplingPushforward hε μ n]
  rw [heq]
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hε.2.le)
    (sub_lt_self 1 hε.1)).mul_const (wassersteinDistI unitLebesgue μ)

/-- Exact `1`-Wasserstein scaling `d_W(L_{g_{ε, ν}} ν, L_{g_{ε, μ}} μ) = (1 - ε) * d_W(ν, μ)` for
atomless probability measures `μ, ν` on `I` and `ε ∈ (0, 1)`. -/
theorem wassersteinDistI_couplingPushforward {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1)
    (μ ν : ProbabilityMeasure I) [NullSingletonClass μ.toMeasure]
    [NullSingletonClass ν.toMeasure] :
    wassersteinDistI (couplingPushforward ε ν) (couplingPushforward ε μ) =
      (1 - ε) * wassersteinDistI ν μ := by
  rw [wassersteinDistI_eq_integral_abs_quantileI, wassersteinDistI_eq_integral_abs_quantileI,
    ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  dsimp only
  rw [coe_quantileI_couplingPushforward hε ν u, coe_quantileI_couplingPushforward hε μ u]
  have hring : ((1 - ε) * (quantileI ν u : ℝ) + ε * (u : ℝ)) -
      ((1 - ε) * (quantileI μ u : ℝ) + ε * (u : ℝ)) =
      (1 - ε) * ((quantileI ν u : ℝ) - (quantileI μ u : ℝ)) := by ring
  rw [hring, abs_mul, abs_of_nonneg (sub_nonneg.mpr hε.2.le)]

private lemma volume_unitInterval_eq_hausdorffMeasure (s : Set I) :
    (volume : Measure I) s = (μH[1] : Measure I) s := by
  rw [unitInterval.volume_apply, ← hausdorffMeasure_real]
  exact isometry_subtype_coe.hausdorffMeasure_image (Or.inl zero_le_one) s

private lemma mem_acProbMeasures_map_of_antilipschitzWith {F : I → I} {K : ℝ≥0}
    (hF_meas : Measurable F) (hF_anti : AntilipschitzWith K F)
    {μ : ProbabilityMeasure I} (hμ : μ ∈ acProbMeasures) :
    μ.map F ∈ acProbMeasures := by
  rw [mem_acProbMeasures_iff] at hμ ⊢
  intro s hs
  obtain ⟨A, hsA, hAm, hA0⟩ := exists_measurable_superset_of_null hs
  refine measure_mono_null hsA ?_
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply hF_meas hAm]
  apply hμ
  rw [← nonpos_iff_eq_zero, volume_unitInterval_eq_hausdorffMeasure]
  have hA0' : (μH[1] : Measure I) A = 0 := by
    rwa [← volume_unitInterval_eq_hausdorffMeasure]
  calc
    (μH[1] : Measure I) (F ⁻¹' A) ≤ (K : ℝ≥0∞) ^ (1 : ℝ) * (μH[1] : Measure I) A :=
      hF_anti.hausdorffMeasure_preimage_le zero_le_one A
    _ = 0 := by rw [hA0', mul_zero]

/-- For `0 ≤ ε < 1`, the pure coupling pushforward maps `acProbMeasures` into `acProbMeasures`. -/
theorem mapsTo_couplingPushforward_acProbMeasures {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    Set.MapsTo (couplingPushforward ε) acProbMeasures acProbMeasures :=
  fun μ hμ ↦ mem_acProbMeasures_map_of_antilipschitzWith (measurable_repulsiveCoupling ε μ)
    (antilipschitzWith_repulsiveCoupling hε0 hε1 μ) hμ

section STOContraction

variable {T : I → I}
  (hT_c1 : ContDiffOn ℝ 1 (unitIntervalRealExt T) (Set.Icc 0 1))
  (hT_pos : ∀ x : I, 0 < unitIntervalDeriv T x)

include hT_c1 hT_pos in
private lemma antilipschitzWith_of_deriv_pos :
    AntilipschitzWith (Real.toNNReal (minDerivI T)⁻¹) T := by
  have hτ : 0 < minDerivI T := minDerivI_pos hT_c1 hT_pos
  refine AntilipschitzWith.of_le_mul_dist fun x y ↦ ?_
  rw [Real.coe_toNNReal _ (inv_nonneg.mpr hτ.le), Subtype.dist_eq, Subtype.dist_eq,
    Real.dist_eq, Real.dist_eq]
  exact abs_sub_le_inv_minDerivI_mul_abs_apply_sub hT_c1 hT_pos x y

include hT_c1 hT_pos in
/-- For a $C^1$ self-map `T : I → I` with strictly positive derivative and `ε ∈ (0, 1)`, the
self-consistent transfer operator preserves `acProbMeasures`: `ℒ(AC(I)) ⊆ AC(I)`. -/
theorem mapsTo_selfConsistentTransfer_acProbMeasures {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) :
    Set.MapsTo (selfConsistentTransfer T ε) acProbMeasures acProbMeasures := by
  intro μ hμ
  rw [selfConsistentTransfer_def]
  exact mem_acProbMeasures_map_of_antilipschitzWith
    ((measurable_of_c1_unitInterval hT_c1).comp (measurable_repulsiveCoupling ε μ))
    ((antilipschitzWith_of_deriv_pos hT_c1 hT_pos).comp
      (antilipschitzWith_repulsiveCoupling hε.1.le hε.2 μ))
    hμ

include hT_c1 hT_pos in
/-- All iterates of `selfConsistentTransfer T ε` preserve `acProbMeasures` for `ε ∈ (0, 1)`. -/
theorem iterate_selfConsistentTransfer_mem_acProbMeasures {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1)
    {μ : ProbabilityMeasure I} (hμ : μ ∈ acProbMeasures) (n : ℕ) :
    (selfConsistentTransfer T ε)^[n] μ ∈ acProbMeasures := by
  induction n with
  | zero => simpa using hμ
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact mapsTo_selfConsistentTransfer_acProbMeasures hT_c1 hT_pos hε ih

include hT_c1 hT_pos in
/-- Quantile equivariance `Q_{ℒ μ}(u) = T(unitIntervalMix ε (Q_μ(u)) u)` across all `u ∈ I` for an
atomless probability measure `μ` and `ε ∈ (0, 1)`. -/
theorem quantileI_selfConsistentTransfer_of_noAtoms {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1)
    (μ : ProbabilityMeasure I) [NullSingletonClass (μ : Measure I)] (u : I) :
    quantileI (selfConsistentTransfer T ε μ) u = T (unitIntervalMix ε (quantileI μ u) u) := by
  rw [selfConsistentTransfer_eq_map_couplingPushforward (measurable_of_c1_unitInterval hT_c1),
    quantileI_map_of_monotone_of_continuous (strictMono_of_deriv_pos hT_c1 hT_pos).monotone
      (continuous_of_c1_unitInterval hT_c1),
    quantileI_couplingPushforward_eq_apply hε μ u,
    repulsiveCoupling_quantileI_of_noAtoms ε μ u]

include hT_c1 hT_pos in
/-- Pushforward along `T` contracts `wassersteinDistI` by `lam⁻¹` across all probability measures
on `I` whenever `0 < T' ≤ lam⁻¹`. -/
theorem wassersteinDistI_map_le_inv_lam {lam : ℝ}
    (hT_le : ∀ x : I, unitIntervalDeriv T x ≤ lam⁻¹) (μ₁ μ₂ : ProbabilityMeasure I) :
    wassersteinDistI (μ₁.map T) (μ₂.map T) ≤ lam⁻¹ * wassersteinDistI μ₁ μ₂ := by
  have hlam_nn : 0 ≤ lam⁻¹ := (hT_pos 0).le.trans (hT_le 0)
  have hle := wassersteinDistI_map_le (lipschitzWith_of_deriv_le hT_c1 hT_pos hT_le) μ₁ μ₂
  rwa [Real.coe_toNNReal _ hlam_nn] at hle

include hT_c1 hT_pos in
/-- One-step `1`-Wasserstein contraction estimate
`d_W(ℒ μ, ℒ ν) ≤ lam⁻¹ * (1 - ε) * d_W(μ, ν)` for atomless probability measures `μ, ν` on `I`
and `ε ∈ (0, 1)`. -/
theorem wassersteinDistI_selfConsistentTransfer_le_of_noAtoms {lam ε : ℝ}
    (hT_le : ∀ x : I, unitIntervalDeriv T x ≤ lam⁻¹) (hε : ε ∈ Set.Ioo 0 1)
    (μ ν : ProbabilityMeasure I) [NullSingletonClass μ.toMeasure]
    [NullSingletonClass ν.toMeasure] :
    wassersteinDistI (selfConsistentTransfer T ε μ) (selfConsistentTransfer T ε ν) ≤
      lam⁻¹ * (1 - ε) * wassersteinDistI μ ν := by
  rw [selfConsistentTransfer_eq_map_couplingPushforward (measurable_of_c1_unitInterval hT_c1),
    selfConsistentTransfer_eq_map_couplingPushforward (measurable_of_c1_unitInterval hT_c1)]
  calc
    wassersteinDistI ((couplingPushforward ε μ).map T) ((couplingPushforward ε ν).map T) ≤
        lam⁻¹ * wassersteinDistI (couplingPushforward ε μ) (couplingPushforward ε ν) :=
      wassersteinDistI_map_le_inv_lam hT_c1 hT_pos hT_le _ _
    _ = lam⁻¹ * ((1 - ε) * wassersteinDistI μ ν) := by
      rw [wassersteinDistI_couplingPushforward hε ν μ]
    _ = lam⁻¹ * (1 - ε) * wassersteinDistI μ ν := by ring

include hT_c1 hT_pos in
/-- One-step `1`-Wasserstein contraction estimate
`d_W(ℒ μ, ℒ ν) ≤ lam⁻¹ * (1 - ε) * d_W(μ, ν)` on `acProbMeasures` for `ε ∈ (0, 1)`. -/
theorem wassersteinDistI_selfConsistentTransfer_le {lam ε : ℝ}
    (hT_le : ∀ x : I, unitIntervalDeriv T x ≤ lam⁻¹) (hε : ε ∈ Set.Ioo 0 1)
    {μ ν : ProbabilityMeasure I} (hμ : μ ∈ acProbMeasures) (hν : ν ∈ acProbMeasures) :
    wassersteinDistI (selfConsistentTransfer T ε μ) (selfConsistentTransfer T ε ν) ≤
      lam⁻¹ * (1 - ε) * wassersteinDistI μ ν := by
  have hμ_na : NullSingletonClass (μ : Measure I) := noAtoms_of_mem_acProbMeasures hμ
  have hν_na : NullSingletonClass (ν : Measure I) := noAtoms_of_mem_acProbMeasures hν
  exact wassersteinDistI_selfConsistentTransfer_le_of_noAtoms hT_c1 hT_pos hT_le hε μ ν

include hT_c1 hT_pos in
/-- Combined invariance and strict Wasserstein contraction of `selfConsistentTransfer T ε` on
`acProbMeasures` with contraction rate `stoContractionRate lam ε = lam⁻¹ * (1 - ε) ∈ (0, 1)`. -/
theorem mapsTo_and_wassersteinDistI_selfConsistentTransfer_le {lam ε : ℝ} (hlam : 1 < lam)
    (hT_le : ∀ x : I, unitIntervalDeriv T x ≤ lam⁻¹) (hε : ε ∈ Set.Ioo 0 1) :
    Set.MapsTo (selfConsistentTransfer T ε) acProbMeasures acProbMeasures ∧
      stoContractionRate lam ε ∈ Set.Ioo 0 1 ∧
      ∀ μ ∈ acProbMeasures, ∀ ν ∈ acProbMeasures,
        wassersteinDistI (selfConsistentTransfer T ε μ) (selfConsistentTransfer T ε ν) ≤
          stoContractionRate lam ε * wassersteinDistI μ ν := by
  refine ⟨mapsTo_selfConsistentTransfer_acProbMeasures hT_c1 hT_pos hε,
    stoContractionRate_mem_Ioo hlam hε, fun μ hμ ν hν ↦ ?_⟩
  rw [stoContractionRate_def]
  exact wassersteinDistI_selfConsistentTransfer_le hT_c1 hT_pos hT_le hε hμ hν

end STOContraction

/-- Concrete instantiation of `acProbMeasures` invariance and strict Wasserstein contraction of
`selfConsistentTransfer` on the nonlinear quadratic contraction `quadContraction` (`T(x) = x/3 +
x^2/6`, `lam = 3/2`) for every `ε ∈ (0, 1)`. -/
theorem mapsTo_and_wassersteinDistI_selfConsistentTransfer_quadContraction {ε : ℝ}
    (hε : ε ∈ Set.Ioo 0 1) :
    Set.MapsTo (selfConsistentTransfer quadContraction ε) acProbMeasures acProbMeasures ∧
      stoContractionRate (3 / 2) ε ∈ Set.Ioo 0 1 ∧
      ∀ μ ∈ acProbMeasures, ∀ ν ∈ acProbMeasures,
        wassersteinDistI (selfConsistentTransfer quadContraction ε μ)
          (selfConsistentTransfer quadContraction ε ν) ≤
          stoContractionRate (3 / 2) ε * wassersteinDistI μ ν :=
  mapsTo_and_wassersteinDistI_selfConsistentTransfer_le contDiffOn_quadContraction
    unitIntervalDeriv_quadContraction_pos (by norm_num : (1 : ℝ) < 3 / 2)
    unitIntervalDeriv_quadContraction_le hε

end Papers.arxiv_2609_28664
