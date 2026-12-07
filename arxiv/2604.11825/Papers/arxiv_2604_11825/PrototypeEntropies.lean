module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: Shi
Jin, Nana Liu, Maria Lukacova-Medvidova, and Yuhuan Yuan, "Quantum algorithms for Young measures --
applications to nonlinear partial differential equations", arXiv:2604.11825 (v1),
https://arxiv.org/abs/2604.11825. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Analysis.CalculusOfVariations.YoungMeasure
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Prototype Nonlinear PDE Entropies, Energy Defects, and Strict-Jensen Dirac Selection

Lean 4 formalization of Section 2.2 (Examples 1–3, lines 335–390) and Appendices A.1–A.3
(lines 908–916, 1066–1077, and 1162–1220) of Shi Jin, Nana Liu, Maria Lukáčová-Medviďová, and
Yuhuan Yuan, *Quantum algorithms for Young measures -- applications to nonlinear partial
differential equations* (`arXiv:2604.11825v1`, `arXiv1.tex`), verified under standard Lean
axioms:

1. **Bregman strict-Jensen Dirac selection on general convex sets**: `bregmanDivergence`,
   `bregmanDivergence_pos_of_strictConvexOn`, `strictJensen_youngPairing_iff_dirac`,
   `strictJensen_concave_youngPairing_iff_dirac`, and `dirac_unique_maximizer_of_strictConcaveOn`.
2. **Inviscid Burgers equation (Example 1 & Appendix A.1)**: `burgersFlux`, `burgersEntropy`,
   `burgersEntropyFlux`, `burgersEnergy`, `burgersEnergyDefect`, `hasDerivAt_burgersEntropy`,
   `strictConcaveOn_burgersEntropy`, `burgersEntropy_flux_compatibility`,
   `burgersEnergyDefect_eq_variance`, `burgersEnergyDefect_eq_zero_iff_dirac`, and
   `burgers_fixedMean_selection_iff`.
3. **Barotropic Euler system (Example 2 & Appendix A.2)**: `BarotropicState`,
   `finrank_barotropicState`, `barotropicDomain`, `barotropicPressure`, `barotropicFlux`,
   `barotropicEnergyDensity`, `barotropicEntropy`, `barotropicTotalEnergy`,
   `barotropicEnergyDefect`, `strictConvexOn_barotropicEnergyDensity`,
   `hasFDerivAt_barotropicEnergyDensity`, and `barotropicEnergyDefect_eq_zero_iff_dirac`.
4. **Full compressible Euler system (Example 3)**: `FullEulerState`, `finrank_fullEulerState`,
   `fullEulerDomain`, `perfectGasPressure`, `fullEulerSpecificInternalEnergy`, `fullEulerFlux`,
   `fullEulerEnergy_decomp`, `fullEulerEntropy`, `convex_fullEulerDomain`,
   `strictConcaveOn_fullEulerEntropy`, and `fullEulerEntropy_youngPairing_eq_iff_dirac`.
5. **Allen–Cahn double-well vs regularized potential & defects (Appendix A.3)**:
   `allenCahnPotential`, `allenCahnRegPotential`, `allenCahnTwoDiracMeasure`,
   `not_convexOn_allenCahnPotential`, `youngPairing_allenCahnTwoDiracMeasure_lt_dirac`,
   `strictConvexOn_allenCahnRegPotential_iff`, `allenCahnRegPotential_unique_dirac_minimizer`,
   `allenCahnMacroEnergy`, `allenCahnMeasureEnergy`, `allenCahnRegMacroEnergy`,
   `allenCahnRegMeasureEnergy`, `allenCahnFullDefect`, `allenCahnRegFullDefect`,
   `allenCahnRegFullDefect_sub_fullDefect`, and `exists_nonDirac_euler_strict_defect`.

## Main declarations

- `Papers.arxiv_2604_11825.bregmanDivergence`,
  `Papers.arxiv_2604_11825.strictJensen_youngPairing_iff_dirac`,
  `Papers.arxiv_2604_11825.strictJensen_concave_youngPairing_iff_dirac`,
  `Papers.arxiv_2604_11825.dirac_unique_maximizer_of_strictConcaveOn`.
- `Papers.arxiv_2604_11825.burgersEnergyDefect_eq_variance`,
  `Papers.arxiv_2604_11825.burgers_fixedMean_selection_iff`,
  `Papers.arxiv_2604_11825.barotropicFlux`,
  `Papers.arxiv_2604_11825.barotropicTotalEnergy`,
  `Papers.arxiv_2604_11825.strictConvexOn_barotropicEnergyDensity`,
  `Papers.arxiv_2604_11825.barotropicEnergyDefect_eq_zero_iff_dirac`,
  `Papers.arxiv_2604_11825.fullEulerFlux`,
  `Papers.arxiv_2604_11825.fullEulerEnergy_decomp`,
  `Papers.arxiv_2604_11825.strictConcaveOn_fullEulerEntropy`,
  `Papers.arxiv_2604_11825.fullEulerEntropy_youngPairing_eq_iff_dirac`.
- `Papers.arxiv_2604_11825.youngPairing_allenCahnTwoDiracMeasure_lt_dirac`,
  `Papers.arxiv_2604_11825.strictConvexOn_allenCahnRegPotential_iff`,
  `Papers.arxiv_2604_11825.allenCahnRegPotential_unique_dirac_minimizer`,
  `Papers.arxiv_2604_11825.allenCahnRegFullDefect_sub_fullDefect`.

## Source correspondence

- Section 2.2 (lines 338–381), Appendix A.1 (lines 908–915), Appendix A.2
  (lines 1066–1077), and Appendix A.3 (lines 1162–1220).
-/

public section

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2604_11825

/-! ### 1. Bregman Divergence and Strict-Jensen Dirac Selection on Convex Domains -/

section BregmanStrictJensen

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- First-order **Bregman divergence** `W z - W x - L (z - x)` of `W : E → ℝ` around `x : E`. -/
def bregmanDivergence (W : E → ℝ) (L : E →L[ℝ] ℝ) (x z : E) : ℝ := W z - W x - L (z - x)

/-- Pointwise evaluation formula for `bregmanDivergence`. -/
@[simp] theorem bregmanDivergence_apply (W : E → ℝ) (L : E →L[ℝ] ℝ) (x z : E) :
    bregmanDivergence W L x z = W z - W x - L (z - x) := by rfl

/-- The Bregman divergence vanishes at `z = x`. -/
theorem bregmanDivergence_self (W : E → ℝ) (L : E →L[ℝ] ℝ) (x : E) :
    bregmanDivergence W L x x = 0 := by simp [bregmanDivergence]

private lemma lineSegment_mem {U : Set E} (hU : Convex ℝ U) {x z : E} (hx : x ∈ U) (hz : z ∈ U)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : x + t • (z - x) ∈ U := by
  have hc : x + t • (z - x) = (1 - t) • x + t • z := by module
  exact hc ▸ hU hx hz (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)

private lemma lineSegment_comb (x z : E) {s t a b : ℝ} (hab : a + b = 1) :
    x + (a * s + b * t) • (z - x) = a • (x + s • (z - x)) + b • (x + t • (z - x)) := by
  calc x + (a * s + b * t) • (z - x) = (a + b) • x + (a * s + b * t) • (z - x) := by
        rw [hab, one_smul]
    _ = a • (x + s • (z - x)) + b • (x + t • (z - x)) := by module

private lemma hasDerivAt_lineRestriction {W : E → ℝ} {L : E →L[ℝ] ℝ} {x z : E}
    (hL : HasFDerivAt W L x) :
    HasDerivAt (fun t : ℝ ↦ W (x + t • (z - x))) (L (z - x)) 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • (z - x)) (z - x) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (z - x)).const_add x
  exact (by simpa using hL : HasFDerivAt W L (x + (0 : ℝ) • (z - x))).comp_hasDerivAt 0 hline

/-- Supporting-hyperplane nonnegativity of `bregmanDivergence` on an arbitrary convex set `U`. -/
theorem bregmanDivergence_nonneg_of_convexOn {U : Set E} {W : E → ℝ} {L : E →L[ℝ] ℝ} {x z : E}
    (hW : ConvexOn ℝ U W) (hx : x ∈ U) (hz : z ∈ U) (hL : HasFDerivAt W L x) :
    0 ≤ bregmanDivergence W L x z := by
  let φ : ℝ → ℝ := fun t ↦ W (x + t • (z - x))
  have hφ : ConvexOn ℝ (Icc (0 : ℝ) 1) φ := ⟨convex_Icc 0 1, fun s hs t ht a b ha hb hab ↦ by
    simp only [φ, smul_eq_mul]; rw [lineSegment_comb x z hab]
    exact hW.2 (lineSegment_mem hW.1 hx hz hs) (lineSegment_mem hW.1 hx hz ht) ha hb hab⟩
  have hslope := hφ.le_slope_of_hasDerivAt (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one) zero_lt_one (hasDerivAt_lineRestriction hL)
  have hval : slope φ 0 1 = W z - W x := by simp [φ, slope_def_field]
  rw [bregmanDivergence_apply]; linarith [hslope, hval]

/-- Strict supporting-hyperplane positivity of `bregmanDivergence` off the diagonal on `U`. -/
theorem bregmanDivergence_pos_of_strictConvexOn {U : Set E} {W : E → ℝ} {L : E →L[ℝ] ℝ} {x z : E}
    (hW : StrictConvexOn ℝ U W) (hx : x ∈ U) (hz : z ∈ U) (hzx : z ≠ x)
    (hL : HasFDerivAt W L x) : 0 < bregmanDivergence W L x z := by
  let φ : ℝ → ℝ := fun t ↦ W (x + t • (z - x))
  have hφ : StrictConvexOn ℝ (Icc (0 : ℝ) 1) φ :=
    ⟨convex_Icc 0 1, fun s hs t ht hst a b ha hb hab ↦ by
      have hne : x + s • (z - x) ≠ x + t • (z - x) := fun heq ↦ by
        have hsub : (s - t) • (z - x) = 0 := by
          calc (s - t) • (z - x) = (x + s • (z - x)) - (x + t • (z - x)) := by module
            _ = 0 := sub_eq_zero.mpr heq
        exact (smul_eq_zero.mp hsub).elim (hst ∘ sub_eq_zero.mp) (hzx ∘ sub_eq_zero.mp)
      simp only [φ, smul_eq_mul]; rw [lineSegment_comb x z hab]
      exact hW.2 (lineSegment_mem hW.1 hx hz hs) (lineSegment_mem hW.1 hx hz ht) hne ha hb hab⟩
  have hslope := hφ.lt_slope_of_hasDerivAt (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one) zero_lt_one (hasDerivAt_lineRestriction hL)
  have hval : slope φ 0 1 = W z - W x := by simp [φ, slope_def_field]
  rw [bregmanDivergence_apply]; linarith [hslope, hval]

private lemma eq_dirac_of_ae_eq {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {μ : Measure α} [IsProbabilityMeasure μ] {y : α} (hae : ∀ᵐ z ∂μ, z = y) :
    μ = Measure.dirac y := by
  have hmem : ∀ᵐ z ∂μ, z ∈ ({y} : Finset α) := by
    filter_upwards [hae] with z hz using Finset.mem_singleton.mpr hz
  have hsum : μ = μ {y} • Measure.dirac y := by
    simpa only [Finset.sum_singleton] using (Measure.ae_mem_finset_iff (μ := μ) (s := {y})).mp hmem
  have h1 : μ {y} = 1 := by
    simpa only [measure_univ, smul_apply, smul_eq_mul, mul_one] using (congrArg (· univ) hsum).symm
  rw [hsum, h1, one_smul]

/-- Integrating `bregmanDivergence W L (measureBarycenter μ)` against `μ` yields the Jensen gap. -/
theorem youngPairing_bregmanDivergence_measureBarycenter [CompleteSpace E] [MeasurableSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {W : E → ℝ} (L : E →L[ℝ] ℝ)
    (hid : Integrable (id : E → E) μ) (hWi : Integrable W μ) :
    youngPairing μ (bregmanDivergence W L (measureBarycenter μ)) =
      youngPairing μ W - W (measureBarycenter μ) := by
  set u := measureBarycenter μ
  let subU : E → E := fun z ↦ z - u
  have hsub : Integrable subU μ := hid.sub (integrable_const u)
  have hLzero : ∫ z, L (subU z) ∂μ = 0 := by
    rw [L.integral_comp_comm hsub]
    have hint : ∫ z, subU z ∂μ = (∫ z, z ∂μ) - ∫ _, u ∂μ := integral_sub hid (integrable_const u)
    rw [hint]; simp [u, measureBarycenter_def]
  rw [youngPairing_apply, youngPairing_apply]
  simp_rw [bregmanDivergence_apply]
  rw [integral_sub (f := fun z ↦ W z - W u) (g := fun z ↦ L (subU z))
      (hWi.sub (integrable_const (W u))) (L.integrable_comp hsub),
    integral_sub (f := W) (g := fun _ ↦ W u) hWi (integrable_const (W u)), hLzero]
  simp

/-- **Jensen's inequality on general convex sets** via Fréchet differentiability at the
barycenter. -/
theorem apply_measureBarycenter_le_youngPairing_of_hasFDerivAt [CompleteSpace E]
    [MeasurableSpace E] {μ : Measure E} [IsProbabilityMeasure μ] {U : Set E} {W : E → ℝ}
    {L : E →L[ℝ] ℝ} (hW : ConvexOn ℝ U W) (hmem : ∀ᵐ z ∂μ, z ∈ U)
    (hid : Integrable (id : E → E) μ) (hWi : Integrable W μ) (hbar : measureBarycenter μ ∈ U)
    (hL : HasFDerivAt W L (measureBarycenter μ)) :
    W (measureBarycenter μ) ≤ youngPairing μ W := by
  have hint : 0 ≤ youngPairing μ (bregmanDivergence W L (measureBarycenter μ)) :=
    integral_nonneg_of_ae (hmem.mono fun _ hz ↦ bregmanDivergence_nonneg_of_convexOn hW hbar hz hL)
  rw [youngPairing_bregmanDivergence_measureBarycenter L hid hWi] at hint; linarith

/-- **Strict-Jensen Dirac selection theorem on general convex sets**: `W (measureBarycenter μ) ≤
youngPairing μ W`, with equality iff `μ = Measure.dirac (measureBarycenter μ)`. -/
theorem strictJensen_youngPairing_iff_dirac [CompleteSpace E] [MeasurableSpace E]
    [MeasurableSingletonClass E] {μ : Measure E} [IsProbabilityMeasure μ] {U : Set E} {W : E → ℝ}
    {L : E →L[ℝ] ℝ} (hW : StrictConvexOn ℝ U W) (hmem : ∀ᵐ z ∂μ, z ∈ U)
    (hid : Integrable (id : E → E) μ) (hWi : Integrable W μ) (hbar : measureBarycenter μ ∈ U)
    (hL : HasFDerivAt W L (measureBarycenter μ)) :
    W (measureBarycenter μ) ≤ youngPairing μ W ∧
      (youngPairing μ W = W (measureBarycenter μ) ↔
        μ = Measure.dirac (measureBarycenter μ)) := by
  refine ⟨apply_measureBarycenter_le_youngPairing_of_hasFDerivAt hW.convexOn hmem hid hWi hbar hL,
    ⟨fun heq ↦ ?_, fun hμ ↦ ?_⟩⟩
  · set u := measureBarycenter μ
    have hDint : Integrable (bregmanDivergence W L u) μ :=
      (hWi.sub (integrable_const (W u))).sub (L.integrable_comp (hid.sub (integrable_const u)))
    have hDnn := hmem.mono fun _ hz ↦ bregmanDivergence_nonneg_of_convexOn hW.convexOn hbar hz hL
    have hb := youngPairing_bregmanDivergence_measureBarycenter (μ := μ) L hid hWi
    rw [youngPairing_apply] at hb
    have hDae := (integral_eq_zero_iff_of_nonneg_ae hDnn hDint).mp (by linarith [hb, heq])
    refine eq_dirac_of_ae_eq ?_
    filter_upwards [hmem, hDae] with z hz hz0
    by_contra hne
    exact (bregmanDivergence_pos_of_strictConvexOn hW hbar hz hne hL).ne' hz0
  · generalize measureBarycenter μ = u at hμ ⊢; rw [hμ, youngPairing_dirac]

/-- **Dual strict-Jensen Dirac selection for strictly concave entropies**. -/
theorem strictJensen_concave_youngPairing_iff_dirac [CompleteSpace E] [MeasurableSpace E]
    [MeasurableSingletonClass E] {μ : Measure E} [IsProbabilityMeasure μ] {U : Set E} {η : E → ℝ}
    {L : E →L[ℝ] ℝ} (hη : StrictConcaveOn ℝ U η) (hmem : ∀ᵐ z ∂μ, z ∈ U)
    (hid : Integrable (id : E → E) μ) (hηi : Integrable η μ) (hbar : measureBarycenter μ ∈ U)
    (hL : HasFDerivAt η L (measureBarycenter μ)) :
    youngPairing μ η ≤ η (measureBarycenter μ) ∧
      (youngPairing μ η = η (measureBarycenter μ) ↔
        μ = Measure.dirac (measureBarycenter μ)) := by
  obtain ⟨hle, hiff⟩ := strictJensen_youngPairing_iff_dirac hη.neg hmem hid hηi.neg hbar hL.neg
  have hneg : youngPairing μ (fun z ↦ -η z) = -youngPairing μ η := youngPairing_neg μ η
  change (-η) (measureBarycenter μ) ≤ youngPairing μ (fun z ↦ -η z) at hle
  change (youngPairing μ (fun z ↦ -η z) = (-η) (measureBarycenter μ) ↔ _) at hiff
  simp only [Pi.neg_apply, hneg, neg_le_neg_iff, neg_inj] at hle hiff; exact ⟨hle, hiff⟩

/-- **Unique global Dirac maximizer for strictly concave entropies at fixed barycenter `u ∈ U`**. -/
theorem dirac_unique_maximizer_of_strictConcaveOn [CompleteSpace E] [MeasurableSpace E]
    [MeasurableSingletonClass E] {μ : Measure E} [IsProbabilityMeasure μ] {U : Set E} {η : E → ℝ}
    {L : E →L[ℝ] ℝ} {u : E} (hη : StrictConcaveOn ℝ U η) (hu : u ∈ U) (hL : HasFDerivAt η L u)
    (hmem : ∀ᵐ z ∂μ, z ∈ U) (hid : Integrable (id : E → E) μ) (hηi : Integrable η μ)
    (hbar : measureBarycenter μ = u) :
    youngPairing μ η ≤ youngPairing (Measure.dirac u) η ∧
      (youngPairing μ η = youngPairing (Measure.dirac u) η ↔ μ = Measure.dirac u) := by
  obtain ⟨hle, hiff⟩ :=
    strictJensen_concave_youngPairing_iff_dirac hη hmem hid hηi (hbar ▸ hu) (hbar ▸ hL)
  rw [hbar, ← youngPairing_dirac u η] at hle hiff; exact ⟨hle, hiff⟩

end BregmanStrictJensen

/-! ### 2. Inviscid Burgers Equation -/

section InviscidBurgers

/-- Scalar inviscid Burgers flux `f(ξ) = ξ ^ 2 / 2`. -/
noncomputable def burgersFlux (ξ : ℝ) : ℝ := ξ ^ 2 / 2

/-- Concave quadratic Burgers entropy `η(ξ) = -ξ ^ 2`. -/
def burgersEntropy (ξ : ℝ) : ℝ := -ξ ^ 2

/-- Associated Burgers entropy flux `q(ξ) = -(2 / 3) * ξ ^ 3`. -/
noncomputable def burgersEntropyFlux (ξ : ℝ) : ℝ := -(2 / 3 : ℝ) * ξ ^ 3

/-- Expected Young-measure Burgers energy `∫ ξ^2 dμ(ξ)`. -/
noncomputable def burgersEnergy (μ : Measure ℝ) : ℝ := youngPairing μ (fun ξ ↦ ξ ^ 2)

/-- Burgers energy defect `burgersEnergy μ - (measureBarycenter μ)^2`. -/
noncomputable def burgersEnergyDefect (μ : Measure ℝ) : ℝ :=
  burgersEnergy μ - measureBarycenter μ ^ 2

/-- Evaluation of `burgersFlux`. -/
@[simp] theorem burgersFlux_apply (ξ : ℝ) : burgersFlux ξ = ξ ^ 2 / 2 := by rfl

/-- Evaluation of `burgersEntropy`. -/
@[simp] theorem burgersEntropy_apply (ξ : ℝ) : burgersEntropy ξ = -ξ ^ 2 := by rfl

/-- Evaluation of `burgersEntropyFlux`. -/
@[simp] theorem burgersEntropyFlux_apply (ξ : ℝ) :
    burgersEntropyFlux ξ = -(2 / 3 : ℝ) * ξ ^ 3 := by rfl

/-- Definitional formula for `burgersEnergy`. -/
theorem burgersEnergy_def (μ : Measure ℝ) :
    burgersEnergy μ = youngPairing μ (fun ξ ↦ ξ ^ 2) := by rfl

/-- Definitional formula for `burgersEnergyDefect`. -/
theorem burgersEnergyDefect_def (μ : Measure ℝ) :
    burgersEnergyDefect μ = burgersEnergy μ - measureBarycenter μ ^ 2 := by rfl

/-- Strict convexity of `ξ ↦ ξ ^ 2` on `ℝ`. -/
theorem strictConvexOn_sq_real : StrictConvexOn ℝ univ (fun ξ : ℝ ↦ ξ ^ 2) :=
  ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ by
    have hdiff : a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 = a * b * (x - y) ^ 2 := by
      linear_combination -(a * x ^ 2 + b * y ^ 2) * hab
    have hpos := mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))
    simp only [smul_eq_mul]; linarith⟩

/-- Strict concavity of `burgersEntropy` on `ℝ`. -/
theorem strictConcaveOn_burgersEntropy : StrictConcaveOn ℝ univ burgersEntropy :=
  strictConvexOn_sq_real.neg

/-- Derivative formula `HasDerivAt burgersEntropy (-(2 * ξ)) ξ` for `burgersEntropy`. -/
theorem hasDerivAt_burgersEntropy (ξ : ℝ) : HasDerivAt burgersEntropy (-(2 * ξ)) ξ :=
  ((hasDerivAt_pow 2 ξ).neg).congr_deriv (by push_cast; ring)

/-- Entropy–flux compatibility `η'(ξ) * f'(ξ) = q'(ξ)` for the inviscid Burgers equation. -/
theorem burgersEntropy_flux_compatibility (ξ : ℝ) :
    deriv burgersEntropy ξ * deriv burgersFlux ξ = deriv burgersEntropyFlux ξ := by
  have hη := hasDerivAt_burgersEntropy ξ
  have hf : HasDerivAt burgersFlux ξ ξ :=
    ((hasDerivAt_pow 2 ξ).div_const 2).congr_deriv (by push_cast; ring)
  have hq : HasDerivAt burgersEntropyFlux (-(2 * ξ ^ 2)) ξ :=
    ((hasDerivAt_pow 3 ξ).const_mul (-(2 / 3 : ℝ))).congr_deriv (by push_cast; ring)
  rw [hη.deriv, hf.deriv, hq.deriv]; ring

private lemma integrable_id_of_integrable_sq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsq : Integrable (fun ξ : ℝ ↦ ξ ^ 2) μ) : Integrable (id : ℝ → ℝ) μ := by
  refine (hsq.add (integrable_const 1)).mono' measurable_id.aestronglyMeasurable
    (.of_forall fun ξ ↦ ?_)
  simp only [id_eq, Real.norm_eq_abs, Pi.add_apply]; nlinarith [sq_nonneg (|ξ| - 1), sq_abs ξ]

/-- **Exact Burgers variance identity**: `burgersEnergyDefect μ` equals the variance of `μ`. -/
theorem burgersEnergyDefect_eq_variance {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsq : Integrable (fun ξ : ℝ ↦ ξ ^ 2) μ) :
    burgersEnergyDefect μ = ∫ ξ, (ξ - measureBarycenter μ) ^ 2 ∂μ := by
  set u := measureBarycenter μ
  have hlin : Integrable (fun ξ : ℝ ↦ 2 * u * ξ) μ :=
    (integrable_id_of_integrable_sq hsq).const_mul (2 * u)
  have hconst : Integrable (fun _ : ℝ ↦ u ^ 2) μ := integrable_const (u ^ 2)
  have h1 : ∫ ξ, (ξ - u) ^ 2 ∂μ = ∫ ξ, ((ξ ^ 2 - 2 * u * ξ) + u ^ 2) ∂μ :=
    integral_congr_ae (.of_forall fun ξ ↦ by dsimp only; ring)
  have hmu : μ.real univ = 1 := by simp
  have hu : ∫ a, a ∂μ = u := rfl
  rw [h1, integral_add (f := fun ξ ↦ ξ ^ 2 - 2 * u * ξ) (g := fun _ ↦ u ^ 2) (hsq.sub hlin) hconst,
    integral_sub (f := fun ξ ↦ ξ ^ 2) (g := fun ξ ↦ 2 * u * ξ) hsq hlin,
    integral_const_mul, integral_const, hmu, hu, burgersEnergyDefect_def, burgersEnergy_def,
    youngPairing_apply]
  simp only [smul_eq_mul]; ring

/-- Nonnegativity `0 ≤ burgersEnergyDefect μ` of the Burgers energy defect. -/
theorem burgersEnergyDefect_nonneg {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsq : Integrable (fun ξ : ℝ ↦ ξ ^ 2) μ) : 0 ≤ burgersEnergyDefect μ :=
  burgersEnergyDefect_eq_variance hsq ▸ integral_nonneg fun ξ ↦ sq_nonneg (ξ - measureBarycenter μ)

/-- **Burgers Dirac concentration**: `burgersEnergyDefect μ = 0 ↔ μ = δ_{measureBarycenter μ}`. -/
theorem burgersEnergyDefect_eq_zero_iff_dirac {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsq : Integrable (fun ξ : ℝ ↦ ξ ^ 2) μ) :
    burgersEnergyDefect μ = 0 ↔ μ = Measure.dirac (measureBarycenter μ) := by
  obtain ⟨_, hiff⟩ := strictJensen_youngPairing_iff_dirac strictConvexOn_sq_real
    (.of_forall fun _ ↦ mem_univ _) (integrable_id_of_integrable_sq hsq) hsq
    (mem_univ (measureBarycenter μ)) (hasDerivAt_pow 2 (measureBarycenter μ)).hasFDerivAt
  rw [burgersEnergyDefect_def, burgersEnergy_def, sub_eq_zero]; exact hiff

/-- Exact decomposition `⟨μ, burgersEntropy⟩ = -u^2 - burgersEnergyDefect μ` at mean `u`. -/
theorem youngPairing_burgersEntropy_eq {μ : Measure ℝ} {u : ℝ}
    (hbar : measureBarycenter μ = u) :
    youngPairing μ burgersEntropy = -u ^ 2 - burgersEnergyDefect μ := by
  have hneg : youngPairing μ burgersEntropy = -burgersEnergy μ :=
    youngPairing_neg μ (fun ξ ↦ ξ ^ 2)
  rw [hneg, burgersEnergyDefect_def, hbar]; ring

/-- **Fixed-mean selection equivalence**: maximizing Burgers entropy, minimizing Burgers energy, and
minimizing variance are equivalent and uniquely attained at `Measure.dirac u`. -/
theorem burgers_fixedMean_selection_iff {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsq : Integrable (fun ξ : ℝ ↦ ξ ^ 2) μ) {u : ℝ} (hbar : measureBarycenter μ = u) :
    youngPairing μ burgersEntropy ≤ youngPairing (Measure.dirac u) burgersEntropy ∧
      burgersEnergy (Measure.dirac u) ≤ burgersEnergy μ ∧
      (youngPairing μ burgersEntropy = youngPairing (Measure.dirac u) burgersEntropy ↔
        μ = Measure.dirac u) ∧
      (burgersEnergy μ = burgersEnergy (Measure.dirac u) ↔ μ = Measure.dirac u) ∧
      ((∫ ξ, (ξ - u) ^ 2 ∂μ) = 0 ↔ μ = Measure.dirac u) := by
  have hdef_nn := burgersEnergyDefect_nonneg hsq
  have hdef_zero := burgersEnergyDefect_eq_zero_iff_dirac hsq
  have hvar := burgersEnergyDefect_eq_variance hsq
  have hpair := youngPairing_burgersEntropy_eq hbar
  rw [hbar] at hdef_zero hvar
  have hd : burgersEnergyDefect μ = burgersEnergy μ - u ^ 2 := by rw [burgersEnergyDefect_def, hbar]
  have hdiracE : burgersEnergy (Measure.dirac u) = u ^ 2 := by simp [burgersEnergy]
  have hdiracη : youngPairing (Measure.dirac u) burgersEntropy = -u ^ 2 := by simp [burgersEntropy]
  refine ⟨by linarith, by linarith, ?_, ?_, hvar ▸ hdef_zero⟩
  · rw [hpair, hdiracη]
    exact ⟨fun h ↦ hdef_zero.mp (by linarith), fun h ↦ by linarith [hdef_zero.mpr h]⟩
  · rw [hdiracE]
    exact ⟨fun h ↦ hdef_zero.mp (by linarith), fun h ↦ by linarith [hdef_zero.mpr h]⟩

end InviscidBurgers

/-! ### 3. Barotropic Euler System -/

section BarotropicEuler

/-- State vector `(ϱ, m) ∈ ℝ × ℝ^d` of the `d`-dimensional barotropic Euler system. -/
abbrev BarotropicState (d : ℕ) : Type := ℝ × EuclideanSpace ℝ (Fin d)

/-- Vector-space dimension `d + 1` of `BarotropicState d = ℝ × ℝ^d`. -/
theorem finrank_barotropicState (d : ℕ) : Module.finrank ℝ (BarotropicState d) = d + 1 := by
  simp [BarotropicState, Module.finrank_prod, Nat.add_comm]

/-- Positive-density phase space `{z = (ϱ, m) | 0 < ϱ}` of the barotropic Euler system. -/
def barotropicDomain (d : ℕ) : Set (BarotropicState d) := {z : BarotropicState d | 0 < z.1}

/-- Membership characterization for `barotropicDomain`. -/
@[simp] theorem mem_barotropicDomain_iff {d : ℕ} {z : BarotropicState d} :
    z ∈ barotropicDomain d ↔ 0 < z.1 := by rfl

/-- Polytropic barotropic pressure law `p(ϱ) = ϱ ^ γ`. -/
noncomputable def barotropicPressure (γ ρ : ℝ) : ℝ := ρ ^ γ

/-- Barotropic Euler flux `(m, (m ⊗ m) / ϱ + p(ϱ) I_d)` of mass and momentum. -/
noncomputable def barotropicFlux {d : ℕ} (γ : ℝ) (z : BarotropicState d) :
    EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ :=
  (z.2, Matrix.of fun i j ↦
    z.2.ofLp i * z.2.ofLp j / z.1 +
      barotropicPressure γ z.1 * (1 : Matrix (Fin d) (Fin d) ℝ) i j)

/-- Convex mechanical plus internal energy density `‖m‖^2 / (2 * ϱ) + ϱ^γ / (γ - 1)`. -/
noncomputable def barotropicEnergyDensity {d : ℕ} (γ : ℝ) (z : BarotropicState d) : ℝ :=
  ‖z.2‖ ^ 2 / (2 * z.1) + z.1 ^ γ / (γ - 1)

/-- Concave mathematical entropy `-barotropicEnergyDensity γ z` of the barotropic Euler system. -/
noncomputable def barotropicEntropy {d : ℕ} (γ : ℝ) (z : BarotropicState d) : ℝ :=
  -barotropicEnergyDensity γ z

/-- Spatial total energy `∫_{x ∈ Ω} ∫_z (-η)(z) F(t, x, z) dz dx` of the barotropic Euler LP. -/
noncomputable def barotropicTotalEnergy {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (γ : ℝ) (F : ℝ × EuclideanSpace ℝ (Fin d) → BarotropicState d → ℝ) (t : ℝ) : ℝ :=
  ∫ x in Ω, ∫ z, (-barotropicEntropy γ z) * F (t, x) z

/-- Barotropic Euler energy defect between `youngPairing μ` and evaluation at the barycenter. -/
noncomputable def barotropicEnergyDefect {d : ℕ} (γ : ℝ) (μ : Measure (BarotropicState d)) : ℝ :=
  youngPairing μ (barotropicEnergyDensity γ) - barotropicEnergyDensity γ (measureBarycenter μ)

/-- Evaluation of `barotropicPressure`. -/
@[simp] theorem barotropicPressure_apply (γ ρ : ℝ) : barotropicPressure γ ρ = ρ ^ γ := by rfl

/-- Evaluation of `barotropicFlux`. -/
@[simp] theorem barotropicFlux_apply {d : ℕ} (γ : ℝ) (z : BarotropicState d) :
    barotropicFlux γ z = (z.2, Matrix.of fun i j ↦
      z.2.ofLp i * z.2.ofLp j / z.1 +
        barotropicPressure γ z.1 * (1 : Matrix (Fin d) (Fin d) ℝ) i j) := by rfl

/-- Evaluation of `barotropicEnergyDensity`. -/
@[simp] theorem barotropicEnergyDensity_apply {d : ℕ} (γ : ℝ) (z : BarotropicState d) :
    barotropicEnergyDensity γ z = ‖z.2‖ ^ 2 / (2 * z.1) + z.1 ^ γ / (γ - 1) := by rfl

/-- Evaluation of `barotropicEntropy`. -/
@[simp] theorem barotropicEntropy_apply {d : ℕ} (γ : ℝ) (z : BarotropicState d) :
    barotropicEntropy γ z = -barotropicEnergyDensity γ z := by rfl

/-- Evaluation of `barotropicTotalEnergy`, equating `-barotropicEntropy` with
`barotropicEnergyDensity`. -/
@[simp] theorem barotropicTotalEnergy_apply {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (γ : ℝ) (F : ℝ × EuclideanSpace ℝ (Fin d) → BarotropicState d → ℝ) (t : ℝ) :
    barotropicTotalEnergy Ω γ F t =
      ∫ x in Ω, ∫ z, barotropicEnergyDensity γ z * F (t, x) z := by
  simp [barotropicTotalEnergy]

/-- Definitional formula for `barotropicEnergyDefect`. -/
theorem barotropicEnergyDefect_def {d : ℕ} (γ : ℝ) (μ : Measure (BarotropicState d)) :
    barotropicEnergyDefect γ μ =
      youngPairing μ (barotropicEnergyDensity γ) -
        barotropicEnergyDensity γ (measureBarycenter μ) := by rfl

/-- Convexity of the positive-density phase space `barotropicDomain d`. -/
theorem convex_barotropicDomain (d : ℕ) : Convex ℝ (barotropicDomain d) := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab; change 0 < a * z₁.1 + b * z₂.1
  rcases eq_or_lt_of_le ha with rfl | ha'
  · simp only [zero_mul, zero_add] at hab ⊢; exact hab.symm ▸ (one_mul z₂.1).symm ▸ hz₂
  · exact add_pos_of_pos_of_nonneg (mul_pos ha' hz₁) (mul_nonneg hb hz₂.le)

private lemma norm_smul_add_sq {d : ℕ} (c₁ c₂ : ℝ) (m₁ m₂ : EuclideanSpace ℝ (Fin d)) :
    ‖c₁ • m₁ + c₂ • m₂‖ ^ 2 =
      c₁ ^ 2 * ‖m₁‖ ^ 2 + 2 * c₁ * c₂ * ⟪m₁, m₂⟫_ℝ + c₂ ^ 2 * ‖m₂‖ ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    real_inner_smul_left, real_inner_smul_right]
  ring_nf; rw [sq_abs, sq_abs]; ring

private lemma kineticEnergy_convex_gap {d : ℕ} {ρ₁ ρ₂ a b : ℝ}
    {m₁ m₂ : EuclideanSpace ℝ (Fin d)} (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂)
    (hρ : 0 < a * ρ₁ + b * ρ₂) :
    a * (‖m₁‖ ^ 2 / (2 * ρ₁)) + b * (‖m₂‖ ^ 2 / (2 * ρ₂)) -
        ‖a • m₁ + b • m₂‖ ^ 2 / (2 * (a * ρ₁ + b * ρ₂)) =
      a * b * ‖ρ₂ • m₁ - ρ₁ • m₂‖ ^ 2 / (2 * ρ₁ * ρ₂ * (a * ρ₁ + b * ρ₂)) := by
  have hsub : ρ₂ • m₁ - ρ₁ • m₂ = ρ₂ • m₁ + (-ρ₁) • m₂ := by module
  have h1 := hρ₁.ne'; have h2 := hρ₂.ne'; have h3 := hρ.ne'
  rw [norm_smul_add_sq a b m₁ m₂, hsub, norm_smul_add_sq ρ₂ (-ρ₁) m₁ m₂]
  field_simp; ring

private lemma convexOn_barotropicKinetic (d : ℕ) :
    ConvexOn ℝ (barotropicDomain d) (fun z : BarotropicState d ↦ ‖z.2‖ ^ 2 / (2 * z.1)) := by
  refine ⟨convex_barotropicDomain d, fun z₁ hz₁ z₂ hz₂ a b ha hb hab ↦ ?_⟩
  rw [mem_barotropicDomain_iff] at hz₁ hz₂
  have hρ : 0 < a * z₁.1 + b * z₂.1 := convex_barotropicDomain d hz₁ hz₂ ha hb hab
  have hgap := kineticEnergy_convex_gap hz₁ hz₂ hρ (m₁ := z₁.2) (m₂ := z₂.2)
  have hnn : 0 ≤ a * b * ‖z₂.1 • z₁.2 - z₁.1 • z₂.2‖ ^ 2 /
      (2 * z₁.1 * z₂.1 * (a * z₁.1 + b * z₂.1)) :=
    div_nonneg (mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)) (by positivity)
  change ‖a • z₁.2 + b • z₂.2‖ ^ 2 / (2 * (a * z₁.1 + b * z₂.1)) ≤
    a * (‖z₁.2‖ ^ 2 / (2 * z₁.1)) + b * (‖z₂.2‖ ^ 2 / (2 * z₂.1))
  linarith [hgap, hnn]

/-- **Strict convexity of `barotropicEnergyDensity γ`** on `barotropicDomain d` for `1 < γ`. -/
theorem strictConvexOn_barotropicEnergyDensity {d : ℕ} {γ : ℝ} (hγ : 1 < γ) :
    StrictConvexOn ℝ (barotropicDomain d) (barotropicEnergyDensity γ) := by
  have hrpow : StrictConvexOn ℝ (Ioi (0 : ℝ)) (fun ρ : ℝ ↦ ρ ^ γ / (γ - 1)) :=
    ⟨convex_Ioi 0, fun x hx y hy hxy a b ha hb hab ↦ by
      have hb0 := (strictConvexOn_rpow hγ).2 (mem_Ici.mpr hx.le) (mem_Ici.mpr hy.le) hxy ha hb hab
      simp only [smul_eq_mul] at hb0 ⊢
      have hdiv := div_lt_div_of_pos_right hb0 (sub_pos.mpr hγ)
      have hsplit : (a * x ^ γ + b * y ^ γ) / (γ - 1) =
          a * (x ^ γ / (γ - 1)) + b * (y ^ γ / (γ - 1)) := by ring
      linarith [hdiv, hsplit]⟩
  refine ⟨convex_barotropicDomain d, fun z₁ hz₁ z₂ hz₂ hne a b ha hb hab ↦ ?_⟩
  rw [mem_barotropicDomain_iff] at hz₁ hz₂
  have hρ : 0 < a * z₁.1 + b * z₂.1 := convex_barotropicDomain d hz₁ hz₂ ha.le hb.le hab
  have hgap := kineticEnergy_convex_gap hz₁ hz₂ hρ (m₁ := z₁.2) (m₂ := z₂.2)
  change ‖a • z₁.2 + b • z₂.2‖ ^ 2 / (2 * (a * z₁.1 + b * z₂.1)) +
      (a * z₁.1 + b * z₂.1) ^ γ / (γ - 1) <
    a * (‖z₁.2‖ ^ 2 / (2 * z₁.1) + z₁.1 ^ γ / (γ - 1)) +
      b * (‖z₂.2‖ ^ 2 / (2 * z₂.1) + z₂.1 ^ γ / (γ - 1))
  by_cases hρeq : z₁.1 = z₂.1
  · have hvec_ne : z₂.1 • z₁.2 - z₁.1 • z₂.2 ≠ 0 := by
      rw [← hρeq, ← smul_sub]
      exact smul_ne_zero hz₁.ne' (sub_ne_zero.mpr fun hm ↦ hne (Prod.ext hρeq hm))
    have hkin_pos : 0 < a * b * ‖z₂.1 • z₁.2 - z₁.1 • z₂.2‖ ^ 2 /
        (2 * z₁.1 * z₂.1 * (a * z₁.1 + b * z₂.1)) :=
      div_pos (mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hvec_ne)))
        (by positivity)
    have hint_eq : (a * z₁.1 + b * z₂.1) ^ γ / (γ - 1) =
        a * (z₁.1 ^ γ / (γ - 1)) + b * (z₂.1 ^ γ / (γ - 1)) := by
      have hc : a * z₁.1 + b * z₂.1 = z₁.1 := by rw [← hρeq, ← add_mul, hab, one_mul]
      rw [hc, ← hρeq, ← add_mul, hab, one_mul]
    linarith [hgap, hkin_pos, hint_eq]
  · have hkin_nn : 0 ≤ a * b * ‖z₂.1 • z₁.2 - z₁.1 • z₂.2‖ ^ 2 /
        (2 * z₁.1 * z₂.1 * (a * z₁.1 + b * z₂.1)) :=
      div_nonneg (mul_nonneg (mul_nonneg ha.le hb.le) (sq_nonneg _)) (by positivity)
    have hint_lt : (a * z₁.1 + b * z₂.1) ^ γ / (γ - 1) <
        a * (z₁.1 ^ γ / (γ - 1)) + b * (z₂.1 ^ γ / (γ - 1)) := by
      simpa only [smul_eq_mul] using hrpow.2 hz₁ hz₂ hρeq ha hb hab
    linarith [hgap, hkin_nn, hint_lt]

/-- Strict concavity of `barotropicEntropy γ` on `barotropicDomain d` for `1 < γ`. -/
theorem strictConcaveOn_barotropicEntropy {d : ℕ} {γ : ℝ} (hγ : 1 < γ) :
    StrictConcaveOn ℝ (barotropicDomain d) (barotropicEntropy γ) :=
  (strictConvexOn_barotropicEnergyDensity hγ).neg

private lemma hasFDerivAt_barotropicKinetic {d : ℕ} {z : BarotropicState d}
    (hz : z ∈ barotropicDomain d) :
    HasFDerivAt (fun w : BarotropicState d ↦ ‖w.2‖ ^ 2 / (2 * w.1))
      ((-(‖z.2‖ ^ 2 / (2 * z.1 ^ 2))) •
          ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d)) +
        z.1⁻¹ • (innerSL ℝ z.2).comp
          (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d)))) z := by
  let fstL := ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d))
  let sndL := ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d))
  have h2ρ0 : 2 * z.1 ≠ 0 := mul_ne_zero two_ne_zero hz.ne'
  have hmul2 : HasDerivAt (fun ρ : ℝ ↦ 2 * ρ) 2 z.1 :=
    ((hasDerivAt_id z.1).const_mul (2 : ℝ)).congr_deriv (by ring)
  have hinv1 : HasDerivAt (fun ρ : ℝ ↦ (2 * ρ)⁻¹) (-2 / (2 * z.1) ^ 2) z.1 := by
    simpa only [Pi.inv_def] using hmul2.inv h2ρ0
  have hprod := sndL.hasFDerivAt (x := z).norm_sq.mul (hinv1.comp_hasFDerivAt z fstL.hasFDerivAt)
  have hprod' : HasFDerivAt (fun w : BarotropicState d ↦ ‖w.2‖ ^ 2 / (2 * w.1)) _ z :=
    hprod.congr_of_eventuallyEq (.of_forall fun w ↦ by simp [sndL, div_eq_mul_inv])
  refine hprod'.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  have hz0 : z.1 ≠ 0 := hz.ne'; simp [fstL, sndL]; field_simp

/-- **Exact thermodynamic Fréchet derivative of `barotropicEnergyDensity γ`** on
`barotropicDomain d`. -/
theorem hasFDerivAt_barotropicEnergyDensity {d : ℕ} (γ : ℝ) (hγ : γ ≠ 1) {z : BarotropicState d}
    (hz : z ∈ barotropicDomain d) :
    HasFDerivAt (barotropicEnergyDensity γ)
      ((γ * z.1 ^ (γ - 1) / (γ - 1) - ‖z.2‖ ^ 2 / (2 * z.1 ^ 2)) •
          ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d)) +
        z.1⁻¹ • (innerSL ℝ z.2).comp
          (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d)))) z := by
  let fstL := ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d))
  have hrpow := ((Real.hasDerivAt_rpow_const (p := γ) (Or.inl hz.ne')).div_const (γ - 1)
    ).comp_hasFDerivAt z fstL.hasFDerivAt
  refine ((hasFDerivAt_barotropicKinetic hz).add hrpow).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  have hz0 : z.1 ≠ 0 := (mem_barotropicDomain_iff.mp hz).ne'
  simp [fstL]; field_simp [hγ1, hz0]; ring

private lemma integral_pos_of_ae_pos {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf : Integrable f μ) (hpos : ∀ᵐ z ∂μ, 0 < f z) :
    0 < ∫ z, f z ∂μ := by
  have hnn : 0 ≤ᵐ[μ] f := hpos.mono fun _ h ↦ h.le
  refine lt_of_le_of_ne (integral_nonneg_of_ae hnn) fun heq ↦ ?_
  have hzero : f =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg_ae hnn hf).mp heq.symm
  have hfalse : ∀ᵐ _ ∂μ, False := by
    filter_upwards [hpos, hzero] with z hz1 hz0; simp only [Pi.zero_apply] at hz0; linarith
  have hempty : μ univ = 0 := by simp [ae_iff] at hfalse
  exact zero_ne_one (α := ℝ≥0∞) (hempty.symm.trans measure_univ)

/-- Open-domain barycenter invariance for `barotropicDomain d`. -/
theorem measureBarycenter_mem_barotropicDomain {d : ℕ} {μ : Measure (BarotropicState d)}
    [IsProbabilityMeasure μ] (hmem : ∀ᵐ z ∂μ, z ∈ barotropicDomain d)
    (hid : Integrable (id : BarotropicState d → BarotropicState d) μ) :
    measureBarycenter μ ∈ barotropicDomain d := by
  let fstL := ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d))
  have hfst_eq : (measureBarycenter μ).1 = ∫ z, z.1 ∂μ := by
    simpa [fstL, measureBarycenter_def] using (fstL.integral_comp_comm hid).symm
  have hpos := integral_pos_of_ae_pos (fstL.integrable_comp hid) hmem
  exact mem_barotropicDomain_iff.mpr (hfst_eq ▸ hpos)

/-- **Nonnegativity of `barotropicEnergyDefect γ μ`** for `1 < γ`. -/
theorem barotropicEnergyDefect_nonneg {d : ℕ} {γ : ℝ} (hγ : 1 < γ)
    {μ : Measure (BarotropicState d)} [IsProbabilityMeasure μ]
    (hmem : ∀ᵐ z ∂μ, z ∈ barotropicDomain d)
    (hid : Integrable (id : BarotropicState d → BarotropicState d) μ)
    (hEi : Integrable (barotropicEnergyDensity γ) μ) : 0 ≤ barotropicEnergyDefect γ μ := by
  have hbar := measureBarycenter_mem_barotropicDomain hmem hid
  have hle := apply_measureBarycenter_le_youngPairing_of_hasFDerivAt
    (strictConvexOn_barotropicEnergyDensity hγ).convexOn hmem hid hEi hbar
    (hasFDerivAt_barotropicEnergyDensity γ hγ.ne' hbar)
  rw [barotropicEnergyDefect_def]; linarith

/-- **Barotropic Euler Dirac selection** (`1 < γ`): `barotropicEnergyDefect γ μ = 0` iff
`μ = Measure.dirac (measureBarycenter μ)`. -/
theorem barotropicEnergyDefect_eq_zero_iff_dirac {d : ℕ} {γ : ℝ} (hγ : 1 < γ)
    {μ : Measure (BarotropicState d)} [IsProbabilityMeasure μ]
    (hmem : ∀ᵐ z ∂μ, z ∈ barotropicDomain d)
    (hid : Integrable (id : BarotropicState d → BarotropicState d) μ)
    (hEi : Integrable (barotropicEnergyDensity γ) μ) :
    barotropicEnergyDefect γ μ = 0 ↔ μ = Measure.dirac (measureBarycenter μ) := by
  have hbar := measureBarycenter_mem_barotropicDomain hmem hid
  obtain ⟨_, hiff⟩ := strictJensen_youngPairing_iff_dirac
    (strictConvexOn_barotropicEnergyDensity hγ) hmem hid hEi hbar
    (hasFDerivAt_barotropicEnergyDensity γ hγ.ne' hbar)
  rw [barotropicEnergyDefect_def, sub_eq_zero]; exact hiff

end BarotropicEuler

/-! ### 4. Full Compressible Euler System with Perfect Gas Law -/

section FullEuler

/-- State vector `(ϱ, m, E) ∈ ℝ × ℝ^d × ℝ` of the `d`-dimensional full Euler system. -/
abbrev FullEulerState (d : ℕ) : Type := ℝ × EuclideanSpace ℝ (Fin d) × ℝ

/-- Vector-space dimension `d + 2` of `FullEulerState d = ℝ × ℝ^d × ℝ`. -/
theorem finrank_fullEulerState (d : ℕ) : Module.finrank ℝ (FullEulerState d) = d + 2 := by
  simp [FullEulerState, Module.finrank_prod]; omega

/-- Physical phase space `{z = (ϱ, m, E) | 0 < ϱ ∧ ‖m‖^2 / (2 * ϱ) < E}` of positive density and
strictly positive internal energy. -/
def fullEulerDomain (d : ℕ) : Set (FullEulerState d) :=
  {z : FullEulerState d | 0 < z.1 ∧ ‖z.2.1‖ ^ 2 / (2 * z.1) < z.2.2}

/-- Membership characterization for `fullEulerDomain`. -/
@[simp] theorem mem_fullEulerDomain_iff {d : ℕ} {z : FullEulerState d} :
    z ∈ fullEulerDomain d ↔ 0 < z.1 ∧ ‖z.2.1‖ ^ 2 / (2 * z.1) < z.2.2 := by rfl

/-- Specific internal energy `e(ϱ, m, E) = (E - ‖m‖^2 / (2 * ϱ)) / ϱ` of the fluid. -/
noncomputable def fullEulerSpecificInternalEnergy {d : ℕ} (z : FullEulerState d) : ℝ :=
  (z.2.2 - ‖z.2.1‖ ^ 2 / (2 * z.1)) / z.1

/-- Perfect-gas pressure `p(ϱ, m, E) = (γ - 1) * (E - ‖m‖^2 / (2 * ϱ))`. -/
noncomputable def perfectGasPressure {d : ℕ} (γ : ℝ) (z : FullEulerState d) : ℝ :=
  (γ - 1) * (z.2.2 - ‖z.2.1‖ ^ 2 / (2 * z.1))

/-- Full compressible Euler flux `(m, (m ⊗ m) / ϱ + p I_d, ((E + p) / ϱ) • m)`. -/
noncomputable def fullEulerFlux {d : ℕ} (γ : ℝ) (z : FullEulerState d) :
    EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ × EuclideanSpace ℝ (Fin d) :=
  (z.2.1,
    Matrix.of (fun i j ↦ z.2.1.ofLp i * z.2.1.ofLp j / z.1 +
      perfectGasPressure γ z * (1 : Matrix (Fin d) (Fin d) ℝ) i j),
    ((z.2.2 + perfectGasPressure γ z) / z.1) • z.2.1)

/-- Physical perfect-gas mathematical entropy `η(ϱ, m, E) = ϱ * log (p / ϱ^γ)`. -/
noncomputable def fullEulerEntropy {d : ℕ} (γ : ℝ) (z : FullEulerState d) : ℝ :=
  z.1 * Real.log (perfectGasPressure γ z / z.1 ^ γ)

/-- Evaluation of `fullEulerSpecificInternalEnergy`. -/
@[simp] theorem fullEulerSpecificInternalEnergy_apply {d : ℕ} (z : FullEulerState d) :
    fullEulerSpecificInternalEnergy z = (z.2.2 - ‖z.2.1‖ ^ 2 / (2 * z.1)) / z.1 := by rfl

/-- Evaluation of `perfectGasPressure`. -/
@[simp] theorem perfectGasPressure_apply {d : ℕ} (γ : ℝ) (z : FullEulerState d) :
    perfectGasPressure γ z = (γ - 1) * (z.2.2 - ‖z.2.1‖ ^ 2 / (2 * z.1)) := by rfl

/-- Evaluation of `fullEulerFlux`. -/
@[simp] theorem fullEulerFlux_apply {d : ℕ} (γ : ℝ) (z : FullEulerState d) :
    fullEulerFlux γ z =
      (z.2.1,
        Matrix.of (fun i j ↦ z.2.1.ofLp i * z.2.1.ofLp j / z.1 +
          perfectGasPressure γ z * (1 : Matrix (Fin d) (Fin d) ℝ) i j),
        ((z.2.2 + perfectGasPressure γ z) / z.1) • z.2.1) := by rfl

/-- Evaluation of `fullEulerEntropy`. -/
@[simp] theorem fullEulerEntropy_apply {d : ℕ} (γ : ℝ) (z : FullEulerState d) :
    fullEulerEntropy γ z = z.1 * Real.log (perfectGasPressure γ z / z.1 ^ γ) := by rfl

/-- Perfect-gas constitutive identities `0 < e`, `E = (1 / 2) * (‖m‖^2 / ϱ) + ϱ * e`, and
`p = (γ - 1) * ϱ * e` on `fullEulerDomain d`. -/
theorem fullEulerEnergy_decomp {d : ℕ} (γ : ℝ) {z : FullEulerState d}
    (hz : z ∈ fullEulerDomain d) :
    0 < fullEulerSpecificInternalEnergy z ∧
      z.2.2 = (1 / 2 : ℝ) * (‖z.2.1‖ ^ 2 / z.1) + z.1 * fullEulerSpecificInternalEnergy z ∧
      perfectGasPressure γ z = (γ - 1) * z.1 * fullEulerSpecificInternalEnergy z := by
  have hρ0 : z.1 ≠ 0 := hz.1.ne'
  refine ⟨div_pos (sub_pos.mpr hz.2) hz.1, ?_, ?_⟩
  · rw [fullEulerSpecificInternalEnergy_apply]; field_simp; ring
  · rw [perfectGasPressure_apply, fullEulerSpecificInternalEnergy_apply]; field_simp

/-- Strictly positive pressure on `fullEulerDomain d` for `1 < γ`. -/
theorem perfectGasPressure_pos {d : ℕ} {γ : ℝ} (hγ : 1 < γ) {z : FullEulerState d}
    (hz : z ∈ fullEulerDomain d) : 0 < perfectGasPressure γ z :=
  mul_pos (sub_pos.mpr hγ) (sub_pos.mpr hz.2)

/-- Convexity of the full Euler physical phase space `fullEulerDomain d`. -/
theorem convex_fullEulerDomain (d : ℕ) : Convex ℝ (fullEulerDomain d) := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  refine ⟨convex_barotropicDomain d (x := (z₁.1, z₁.2.1)) hz₁.1 (y := (z₂.1, z₂.2.1)) hz₂.1
    ha hb hab, ((convexOn_barotropicKinetic d).2 (x := (z₁.1, z₁.2.1)) hz₁.1
      (y := (z₂.1, z₂.2.1)) hz₂.1 ha hb hab).trans_lt ?_⟩
  rcases eq_or_lt_of_le ha with rfl | ha'
  · simp only [zero_add] at hab; subst hab; simpa using hz₂.2
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hz₁.2 ha')
      (mul_le_mul_of_nonneg_left hz₂.2.le hb)

private lemma fullEulerEntropy_decomp {d : ℕ} {γ : ℝ} (hγ : 1 < γ) {z : FullEulerState d}
    (hz : z ∈ fullEulerDomain d) :
    fullEulerEntropy γ z = z.1 * Real.log (γ - 1) +
        z.1 * Real.log ((z.2.2 - ‖z.2.1‖ ^ 2 / (2 * z.1)) / z.1) +
        (γ - 1) * Real.negMulLog z.1 := by
  set u := z.2.2 - ‖z.2.1‖ ^ 2 / (2 * z.1)
  have hu := sub_pos.mpr hz.2; have hγ1 := sub_pos.mpr hγ
  have hP := mul_pos hγ1 hu; have hrpow := Real.rpow_pos_of_pos hz.1 γ
  rw [fullEulerEntropy_apply, perfectGasPressure_apply, Real.negMulLog_def]
  change z.1 * Real.log (((γ - 1) * u) / z.1 ^ γ) =
    z.1 * Real.log (γ - 1) + z.1 * Real.log (u / z.1) + (γ - 1) * (-z.1 * Real.log z.1)
  rw [Real.log_div hP.ne' hrpow.ne', Real.log_mul hγ1.ne' hu.ne', Real.log_rpow hz.1,
    Real.log_div hu.ne' hz.1.ne']; ring

private lemma perspective_log_ineq {ρ₁ ρ₂ u₁ u₂ a b : ℝ} (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂)
    (hu₁ : 0 < u₁) (hu₂ : 0 < u₂) (ha : 0 < a) (hb : 0 < b) :
    a * (ρ₁ * Real.log (u₁ / ρ₁)) + b * (ρ₂ * Real.log (u₂ / ρ₂)) ≤
        (a * ρ₁ + b * ρ₂) * Real.log ((a * u₁ + b * u₂) / (a * ρ₁ + b * ρ₂)) ∧
      (u₁ / ρ₁ ≠ u₂ / ρ₂ →
        a * (ρ₁ * Real.log (u₁ / ρ₁)) + b * (ρ₂ * Real.log (u₂ / ρ₂)) <
          (a * ρ₁ + b * ρ₂) * Real.log ((a * u₁ + b * u₂) / (a * ρ₁ + b * ρ₂))) := by
  set ρ := a * ρ₁ + b * ρ₂
  have hρ : 0 < ρ := by positivity
  have hw₁ : 0 < a * ρ₁ / ρ := div_pos (mul_pos ha hρ₁) hρ
  have hw₂ : 0 < b * ρ₂ / ρ := div_pos (mul_pos hb hρ₂) hρ
  have hw_sum : a * ρ₁ / ρ + b * ρ₂ / ρ = 1 := by rw [← add_div, div_self hρ.ne']
  have h1 := hρ₁.ne'; have h2 := hρ₂.ne'; have h3 := hρ.ne'
  have hw_comb : (a * ρ₁ / ρ) * (u₁ / ρ₁) + (b * ρ₂ / ρ) * (u₂ / ρ₂) =
      (a * u₁ + b * u₂) / ρ := by field_simp
  have lhs_eq : ρ * (a * ρ₁ / ρ * Real.log (u₁ / ρ₁) + b * ρ₂ / ρ * Real.log (u₂ / ρ₂)) =
      a * (ρ₁ * Real.log (u₁ / ρ₁)) + b * (ρ₂ * Real.log (u₂ / ρ₂)) := by field_simp
  refine ⟨?_, fun hne ↦ ?_⟩
  · have hlog := strictConcaveOn_log_Ioi.concaveOn.2 (div_pos hu₁ hρ₁) (div_pos hu₂ hρ₂)
      hw₁.le hw₂.le hw_sum
    simp only [smul_eq_mul] at hlog; rw [hw_comb] at hlog
    linarith [mul_le_mul_of_nonneg_left hlog hρ.le, lhs_eq]
  · have hlog := strictConcaveOn_log_Ioi.2 (div_pos hu₁ hρ₁) (div_pos hu₂ hρ₂) hne hw₁ hw₂ hw_sum
    simp only [smul_eq_mul] at hlog; rw [hw_comb] at hlog
    linarith [mul_lt_mul_of_pos_left hlog hρ, lhs_eq]

/-- **Strict concavity of `fullEulerEntropy γ`** on `fullEulerDomain d` for `1 < γ`. -/
theorem strictConcaveOn_fullEulerEntropy {d : ℕ} {γ : ℝ} (hγ : 1 < γ) :
    StrictConcaveOn ℝ (fullEulerDomain d) (fullEulerEntropy γ) := by
  refine ⟨convex_fullEulerDomain d, fun z₁ hz₁ z₂ hz₂ hne a b ha hb hab ↦ ?_⟩
  have hz : a • z₁ + b • z₂ ∈ fullEulerDomain d :=
    convex_fullEulerDomain d hz₁ hz₂ ha.le hb.le hab
  set ρ := a * z₁.1 + b * z₂.1
  set u₁ := z₁.2.2 - ‖z₁.2.1‖ ^ 2 / (2 * z₁.1)
  set u₂ := z₂.2.2 - ‖z₂.2.1‖ ^ 2 / (2 * z₂.1)
  set u := (a * z₁.2.2 + b * z₂.2.2) - ‖a • z₁.2.1 + b • z₂.2.1‖ ^ 2 / (2 * ρ)
  have hu₁ := sub_pos.mpr hz₁.2; have hu₂ := sub_pos.mpr hz₂.2; have hρ : 0 < ρ := hz.1
  have hgap : u - (a * u₁ + b * u₂) =
      a * b * ‖z₂.1 • z₁.2.1 - z₁.1 • z₂.2.1‖ ^ 2 / (2 * z₁.1 * z₂.1 * ρ) := by
    have hk := kineticEnergy_convex_gap hz₁.1 hz₂.1 hρ (m₁ := z₁.2.1) (m₂ := z₂.2.1)
    dsimp only [u, u₁, u₂, ρ]; linarith [hk]
  have hu_ge : a * u₁ + b * u₂ ≤ u := by
    have hnn : 0 ≤ a * b * ‖z₂.1 • z₁.2.1 - z₁.1 • z₂.2.1‖ ^ 2 / (2 * z₁.1 * z₂.1 * ρ) :=
      div_nonneg (mul_nonneg (mul_nonneg ha.le hb.le) (sq_nonneg _))
        (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hz₁.1.le) hz₂.1.le) hρ.le)
    linarith [hgap, hnn]
  obtain ⟨hpersp_le, hpersp_lt⟩ := perspective_log_ineq hz₁.1 hz₂.1 hu₁ hu₂ ha hb
  have hlog_mono : ρ * Real.log ((a * u₁ + b * u₂) / ρ) ≤ ρ * Real.log (u / ρ) :=
    mul_le_mul_of_nonneg_left
      (Real.log_le_log (div_pos (by positivity) hρ) (div_le_div_of_nonneg_right hu_ge hρ.le)) hρ.le
  have hlin : a * (z₁.1 * Real.log (γ - 1)) + b * (z₂.1 * Real.log (γ - 1)) =
      ρ * Real.log (γ - 1) := by dsimp only [ρ]; ring
  rw [fullEulerEntropy_decomp hγ hz₁, fullEulerEntropy_decomp hγ hz₂, fullEulerEntropy_decomp hγ hz]
  simp only [smul_eq_mul]
  change a * (z₁.1 * Real.log (γ - 1) + z₁.1 * Real.log (u₁ / z₁.1) +
        (γ - 1) * Real.negMulLog z₁.1) +
      b * (z₂.1 * Real.log (γ - 1) + z₂.1 * Real.log (u₂ / z₂.1) +
        (γ - 1) * Real.negMulLog z₂.1) <
    ρ * Real.log (γ - 1) + ρ * Real.log (u / ρ) + (γ - 1) * Real.negMulLog ρ
  by_cases hρeq : z₁.1 = z₂.1
  · have hnml_eq : a * ((γ - 1) * Real.negMulLog z₁.1) + b * ((γ - 1) * Real.negMulLog z₂.1) =
        (γ - 1) * Real.negMulLog ρ := by
      have hρc : ρ = z₁.1 := by dsimp only [ρ]; rw [← hρeq, ← add_mul, hab, one_mul]
      rw [hρc, ← hρeq, ← add_mul, hab, one_mul]
    by_cases hm_eq : z₁.2.1 = z₂.2.1
    · have hquot_ne : u₁ / z₁.1 ≠ u₂ / z₂.1 := fun hq ↦ by
        have hu_eq : u₁ = u₂ := (div_left_inj₀ hz₁.1.ne').mp (by rwa [← hρeq] at hq)
        dsimp only [u₁, u₂] at hu_eq; rw [hρeq, hm_eq] at hu_eq
        exact hne (Prod.ext hρeq (Prod.ext hm_eq (by linarith)))
      linarith [hpersp_lt hquot_ne, hlog_mono, hnml_eq, hlin]
    · have hvec_ne : z₂.1 • z₁.2.1 - z₁.1 • z₂.2.1 ≠ 0 := by
        rw [← hρeq, ← smul_sub]; exact smul_ne_zero hz₁.1.ne' (sub_ne_zero.mpr hm_eq)
      have hu_lt : a * u₁ + b * u₂ < u := by
        have hpos : 0 < a * b * ‖z₂.1 • z₁.2.1 - z₁.1 • z₂.2.1‖ ^ 2 / (2 * z₁.1 * z₂.1 * ρ) :=
          div_pos (mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hvec_ne)))
            (mul_pos (mul_pos (mul_pos zero_lt_two hz₁.1) hz₂.1) hρ)
        linarith [hgap, hpos]
      have hlog_lt := mul_lt_mul_of_pos_left
        (Real.log_lt_log (div_pos (by positivity) hρ) (div_lt_div_of_pos_right hu_lt hρ)) hρ
      linarith [hpersp_le, hlog_lt, hnml_eq, hlin]
  · have hstrict := Real.strictConcaveOn_negMulLog.2 (mem_Ici.mpr hz₁.1.le)
      (mem_Ici.mpr hz₂.1.le) hρeq ha hb hab
    simp only [smul_eq_mul] at hstrict
    have hmul := mul_lt_mul_of_pos_left hstrict (sub_pos.mpr hγ)
    dsimp only [ρ] at hpersp_le hlog_mono hlin ⊢; linarith [hpersp_le, hlog_mono, hmul, hlin]

private abbrev fullEulerFstCLM (d : ℕ) : FullEulerState d →L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d) × ℝ)

private abbrev fullEulerEnergyCLM (d : ℕ) : FullEulerState d →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d)) ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d) × ℝ))

private abbrev fullEulerProjB (d : ℕ) : FullEulerState d →L[ℝ] BarotropicState d :=
  (fullEulerFstCLM d).prod ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d)) ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d) × ℝ)))

/-- Fréchet differentiability of `fullEulerEntropy γ` on `fullEulerDomain d` for `1 < γ`. -/
theorem differentiableAt_fullEulerEntropy {d : ℕ} {γ : ℝ} (hγ : 1 < γ) {z : FullEulerState d}
    (hz : z ∈ fullEulerDomain d) : DifferentiableAt ℝ (fullEulerEntropy γ) z := by
  have hkin := (hasFDerivAt_barotropicKinetic (z := fullEulerProjB d z) hz.1).comp z
    (fullEulerProjB d).hasFDerivAt
  have hP := ((fullEulerEnergyCLM d).hasFDerivAt (x := z).sub hkin).const_mul (γ - 1)
  have hrpow := (Real.hasDerivAt_rpow_const (p := γ) (Or.inl hz.1.ne')).comp_hasFDerivAt z
    (fullEulerFstCLM d).hasFDerivAt
  have hrpow_pos : 0 < z.1 ^ γ := Real.rpow_pos_of_pos hz.1 γ
  have hquot := hP.mul ((hasDerivAt_inv hrpow_pos.ne').comp_hasFDerivAt z hrpow)
  have hquot_pos : 0 < perfectGasPressure γ z * (z.1 ^ γ)⁻¹ :=
    mul_pos (perfectGasPressure_pos hγ hz) (inv_pos.mpr hrpow_pos)
  have hfull := (fullEulerFstCLM d).hasFDerivAt (x := z).mul
    ((Real.hasDerivAt_log hquot_pos.ne').comp_hasFDerivAt z hquot)
  exact hfull.differentiableAt.congr_of_eventuallyEq (.of_forall fun w ↦ by simp [div_eq_mul_inv])

/-- Open phase-space barycenter invariance for `fullEulerDomain d`. -/
theorem measureBarycenter_mem_fullEulerDomain {d : ℕ} {μ : Measure (FullEulerState d)}
    [IsProbabilityMeasure μ] (hmem : ∀ᵐ z ∂μ, z ∈ fullEulerDomain d)
    (hid : Integrable (id : FullEulerState d → FullEulerState d) μ) :
    measureBarycenter μ ∈ fullEulerDomain d := by
  set zbar := measureBarycenter μ
  have hρ_eq : zbar.1 = ∫ z, z.1 ∂μ := by
    simpa [zbar, measureBarycenter_def] using ((fullEulerFstCLM d).integral_comp_comm hid).symm
  have hρ_pos : 0 < zbar.1 := hρ_eq ▸ integral_pos_of_ae_pos
    ((fullEulerFstCLM d).integrable_comp hid) (hmem.mono fun _ hz ↦ hz.1)
  refine ⟨hρ_pos, ?_⟩
  let wbar : BarotropicState d := fullEulerProjB d zbar
  have hLK := hasFDerivAt_barotropicKinetic (z := wbar) hρ_pos
  set LK := (-(‖wbar.2‖ ^ 2 / (2 * wbar.1 ^ 2))) •
      ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d)) +
    wbar.1⁻¹ • (innerSL ℝ wbar.2).comp (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d)))
  let subZ : FullEulerState d → FullEulerState d := fun z ↦ z - zbar
  have hsubZ : Integrable subZ μ := hid.sub (integrable_const zbar)
  have hEL : Integrable (fun z : FullEulerState d ↦ z.2.2) μ :=
    (fullEulerEnergyCLM d).integrable_comp hid
  have hEsub : Integrable (fun z : FullEulerState d ↦ z.2.2 - ‖wbar.2‖ ^ 2 / (2 * wbar.1)) μ :=
    hEL.sub (integrable_const _)
  have hLsub := (LK.comp (fullEulerProjB d)).integrable_comp hsubZ
  let g : FullEulerState d → ℝ := fun z ↦
    (z.2.2 - ‖wbar.2‖ ^ 2 / (2 * wbar.1)) - (LK.comp (fullEulerProjB d)) (subZ z)
  have hg_pos : ∀ᵐ z ∂μ, 0 < g z := by
    filter_upwards [hmem] with z hz
    have hbreg := bregmanDivergence_nonneg_of_convexOn (convexOn_barotropicKinetic d) hρ_pos
      (z := fullEulerProjB d z) hz.1 hLK
    simp only [bregmanDivergence_apply] at hbreg
    have hklt : ‖(fullEulerProjB d z).2‖ ^ 2 / (2 * (fullEulerProjB d z).1) < z.2.2 := hz.2
    have hlin : LK (fullEulerProjB d (subZ z)) = LK (fullEulerProjB d z - wbar) := by
      rw [show subZ z = z - zbar from rfl, (fullEulerProjB d).map_sub]
    dsimp only [g, ContinuousLinearMap.comp_apply]; linarith [hbreg, hklt, hlin]
  have hg_int_pos : 0 < ∫ z, g z ∂μ := integral_pos_of_ae_pos (hEsub.sub hLsub) hg_pos
  have hE_eq : zbar.2.2 = ∫ z, z.2.2 ∂μ := by
    simpa [zbar, measureBarycenter_def] using ((fullEulerEnergyCLM d).integral_comp_comm hid).symm
  have hlin_zero : ∫ z, (LK.comp (fullEulerProjB d)) (subZ z) ∂μ = 0 := by
    rw [(LK.comp (fullEulerProjB d)).integral_comp_comm hsubZ]
    have hzero : ∫ z, subZ z ∂μ = 0 := by
      rw [show (∫ z, subZ z ∂μ) = (∫ z, z ∂μ) - ∫ _, zbar ∂μ from
        integral_sub hid (integrable_const zbar)]
      simp [zbar, measureBarycenter_def]
    rw [hzero, map_zero]
  have hg_eval : ∫ z, g z ∂μ = zbar.2.2 - ‖zbar.2.1‖ ^ 2 / (2 * zbar.1) := by
    rw [show (∫ z, g z ∂μ) = _ from integral_sub hEsub hLsub,
      integral_sub hEL (integrable_const _), hlin_zero, ← hE_eq]
    simp [wbar]
  linarith [hg_int_pos, hg_eval]

/-- **Full compressible Euler strict-Jensen Dirac selection** (`1 < γ`). -/
theorem fullEulerEntropy_youngPairing_eq_iff_dirac {d : ℕ} {γ : ℝ} (hγ : 1 < γ)
    {μ : Measure (FullEulerState d)} [IsProbabilityMeasure μ]
    (hmem : ∀ᵐ z ∂μ, z ∈ fullEulerDomain d)
    (hid : Integrable (id : FullEulerState d → FullEulerState d) μ)
    (hηi : Integrable (fullEulerEntropy γ) μ) :
    youngPairing μ (fullEulerEntropy γ) ≤ fullEulerEntropy γ (measureBarycenter μ) ∧
      (youngPairing μ (fullEulerEntropy γ) = fullEulerEntropy γ (measureBarycenter μ) ↔
        μ = Measure.dirac (measureBarycenter μ)) := by
  have hbar := measureBarycenter_mem_fullEulerDomain hmem hid
  exact strictJensen_concave_youngPairing_iff_dirac (strictConcaveOn_fullEulerEntropy hγ) hmem hid
    hηi hbar (differentiableAt_fullEulerEntropy hγ hbar).hasFDerivAt

end FullEuler

/-! ### 5. Allen–Cahn Double-Well vs Regularized Convex Potential and Non-Vacuity -/

section AllenCahn

/-- Unregularized Allen–Cahn double-well potential `G(ξ) = (1 - ξ^2)^2 / 4`. -/
noncomputable def allenCahnPotential (ξ : ℝ) : ℝ := (1 - ξ ^ 2) ^ 2 / 4

/-- Regularized Allen–Cahn potential `G(ξ) + (α / 2) * ξ^2`. -/
noncomputable def allenCahnRegPotential (α ξ : ℝ) : ℝ := allenCahnPotential ξ + (α / 2) * ξ ^ 2

/-- Two-Dirac convex mixture `((1 - u) / 2) δ_{-1} + ((1 + u) / 2) δ_1` at `ξ = ±1`. -/
noncomputable def allenCahnTwoDiracMeasure (u : ℝ) : Measure ℝ :=
  ENNReal.ofReal ((1 - u) / 2) • Measure.dirac (-1 : ℝ) +
    ENNReal.ofReal ((1 + u) / 2) • Measure.dirac (1 : ℝ)

/-- Evaluation of `allenCahnPotential`. -/
@[simp] theorem allenCahnPotential_apply (ξ : ℝ) :
    allenCahnPotential ξ = (1 - ξ ^ 2) ^ 2 / 4 := by rfl

/-- Evaluation of `allenCahnRegPotential`. -/
@[simp] theorem allenCahnRegPotential_apply (α ξ : ℝ) :
    allenCahnRegPotential α ξ = allenCahnPotential ξ + (α / 2) * ξ ^ 2 := by rfl

/-- Definitional formula for `allenCahnTwoDiracMeasure`. -/
theorem allenCahnTwoDiracMeasure_def (u : ℝ) :
    allenCahnTwoDiracMeasure u =
      ENNReal.ofReal ((1 - u) / 2) • Measure.dirac (-1 : ℝ) +
        ENNReal.ofReal ((1 + u) / 2) • Measure.dirac (1 : ℝ) := by rfl

/-- The double-well potential `allenCahnPotential` is **not** convex on `ℝ`. -/
theorem not_convexOn_allenCahnPotential : ¬ ConvexOn ℝ univ allenCahnPotential := fun hconv ↦ by
  have hmid := hconv.2 (mem_univ (-1 / 2 : ℝ)) (mem_univ (1 / 2 : ℝ))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  norm_num [allenCahnPotential] at hmid

/-- For every `u ∈ (-1, 1)`, `allenCahnTwoDiracMeasure u` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_allenCahnTwoDiracMeasure {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) :
    IsProbabilityMeasure (allenCahnTwoDiracMeasure u) := by
  have hab : ENNReal.ofReal ((1 - u) / 2) + ENNReal.ofReal ((1 + u) / 2) = 1 := by
    rw [← ENNReal.ofReal_add (by linarith [hu.2]) (by linarith [hu.1])]
    ring_nf; exact ENNReal.ofReal_one
  exact TauCeti.MeasureTheory.isProbabilityMeasure_smul_add_smul hab
    (Measure.dirac (-1 : ℝ)) (Measure.dirac (1 : ℝ))

/-- Evaluation of `youngPairing (allenCahnTwoDiracMeasure u) φ` for `u ∈ (-1, 1)`. -/
theorem youngPairing_allenCahnTwoDiracMeasure {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) (φ : ℝ → ℝ) :
    youngPairing (allenCahnTwoDiracMeasure u) φ =
      ((1 - u) / 2) * φ (-1) + ((1 + u) / 2) * φ 1 := by
  rw [allenCahnTwoDiracMeasure_def,
    youngPairing_smul_add_smul ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
      (integrable_dirac (by simp)) (integrable_dirac (by simp)),
    youngPairing_dirac, youngPairing_dirac,
    ENNReal.toReal_ofReal (by linarith [hu.2]), ENNReal.toReal_ofReal (by linarith [hu.1])]

/-- The barycenter of `allenCahnTwoDiracMeasure u` equals `u` for every `u ∈ (-1, 1)`. -/
theorem measureBarycenter_allenCahnTwoDiracMeasure {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) :
    measureBarycenter (allenCahnTwoDiracMeasure u) = u := by
  rw [measureBarycenter_real_eq_youngPairing, youngPairing_allenCahnTwoDiracMeasure hu]
  simp only [id_eq]; ring

/-- `allenCahnTwoDiracMeasure u` achieves zero unregularized double-well energy on `(-1, 1)`. -/
theorem youngPairing_allenCahnTwoDiracMeasure_potential {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) :
    youngPairing (allenCahnTwoDiracMeasure u) allenCahnPotential = 0 := by
  rw [youngPairing_allenCahnTwoDiracMeasure hu]; norm_num [allenCahnPotential]

/-- **Failure of Dirac selection for unregularized Allen–Cahn**: on `(-1, 1)`, the two-Dirac
mixture at `±1` has strictly lower potential energy than `Measure.dirac u`. -/
theorem youngPairing_allenCahnTwoDiracMeasure_lt_dirac {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) :
    youngPairing (allenCahnTwoDiracMeasure u) allenCahnPotential <
      youngPairing (Measure.dirac u) allenCahnPotential := by
  rw [youngPairing_allenCahnTwoDiracMeasure_potential hu, youngPairing_dirac,
    allenCahnPotential_apply]
  have hpos : 0 < 1 - u ^ 2 := sub_pos.mpr (by nlinarith [hu.1, hu.2])
  positivity

private lemma hasDerivAt_allenCahnRegPotential (α ξ : ℝ) :
    HasDerivAt (allenCahnRegPotential α) (ξ ^ 3 + (α - 1) * ξ) ξ := by
  have heq : allenCahnRegPotential α =
      fun x : ℝ ↦ (1 / 4 : ℝ) * x ^ 4 + ((α - 1) / 2) * x ^ 2 + 1 / 4 := by
    ext x; simp only [allenCahnRegPotential_apply, allenCahnPotential_apply]; ring
  rw [heq]
  exact ((((hasDerivAt_pow 4 ξ).const_mul (1 / 4 : ℝ)).add
    ((hasDerivAt_pow 2 ξ).const_mul ((α - 1) / 2))).add_const (1 / 4 : ℝ)).congr_deriv
    (by push_cast; ring)

/-- **Sharp regularization threshold for Allen–Cahn**: `allenCahnRegPotential α` is strictly convex
on `ℝ` if and only if `1 ≤ α`. -/
theorem strictConvexOn_allenCahnRegPotential_iff (α : ℝ) :
    StrictConvexOn ℝ univ (allenCahnRegPotential α) ↔ 1 ≤ α := by
  refine ⟨fun hsc ↦ ?_, fun hα ↦ ?_⟩
  · by_contra! hlt
    let ε : ℝ := min 1 (1 - α)
    have hε_pos : 0 < ε := lt_min zero_lt_one (sub_pos.mpr hlt)
    have hε2_lt : ε ^ 2 < 2 * (1 - α) := by
      nlinarith [min_le_left 1 (1 - α), min_le_right 1 (1 - α)]
    have hmid := hsc.2 (mem_univ (-ε)) (mem_univ ε) (by linarith)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    simp only [smul_eq_mul, allenCahnRegPotential_apply, allenCahnPotential_apply] at hmid
    rw [show (1 / 2 : ℝ) * -ε + (1 / 2 : ℝ) * ε = 0 by ring] at hmid
    have hval : (1 / 2 : ℝ) * ((1 - (-ε) ^ 2) ^ 2 / 4 + α / 2 * (-ε) ^ 2) +
          (1 / 2 : ℝ) * ((1 - ε ^ 2) ^ 2 / 4 + α / 2 * ε ^ 2) -
        ((1 - (0 : ℝ) ^ 2) ^ 2 / 4 + α / 2 * (0 : ℝ) ^ 2) =
      ε ^ 2 * (ε ^ 2 - 2 * (1 - α)) / 4 := by ring
    have hneg := div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (sq_pos_of_pos hε_pos) (sub_neg.mpr hε2_lt))
      (by norm_num : (0 : ℝ) < 4)
    linarith [hmid, hval, hneg]
  · refine StrictMono.strictConvexOn_univ_of_deriv
      (continuous_iff_continuousAt.mpr fun ξ ↦
        (hasDerivAt_allenCahnRegPotential α ξ).continuousAt) fun x y hxy ↦ ?_
    rw [(hasDerivAt_allenCahnRegPotential α x).deriv,
      (hasDerivAt_allenCahnRegPotential α y).deriv]
    have hq_pos : 0 < x ^ 2 + x * y + y ^ 2 := by
      by_cases hy0 : y = 0
      · subst hy0; simpa using sq_pos_of_ne_zero hxy.ne
      · nlinarith [sq_pos_of_ne_zero hy0, sq_nonneg (x + y / 2)]
    have hfac : (y ^ 3 + (α - 1) * y) - (x ^ 3 + (α - 1) * x) =
        (y - x) * (x ^ 2 + x * y + y ^ 2 + (α - 1)) := by ring
    linarith [mul_pos (sub_pos.mpr hxy) (by linarith : 0 < x ^ 2 + x * y + y ^ 2 + (α - 1)), hfac]

private lemma integrable_sq_of_integrable_pow_four {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h4 : Integrable (fun ξ : ℝ ↦ ξ ^ 4) μ) : Integrable (fun ξ : ℝ ↦ ξ ^ 2) μ := by
  refine (h4.add (integrable_const 1)).mono'
    (measurable_id.pow_const 2).aestronglyMeasurable (.of_forall fun ξ ↦ ?_)
  simp only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ξ), Pi.add_apply]
  nlinarith [sq_nonneg (ξ ^ 2 - 1)]

private lemma integrable_allenCahnRegPotential {μ : Measure ℝ} [IsProbabilityMeasure μ] (α : ℝ)
    (h4 : Integrable (fun ξ : ℝ ↦ ξ ^ 4) μ) : Integrable (allenCahnRegPotential α) μ := by
  have h2 := integrable_sq_of_integrable_pow_four h4
  have heq : allenCahnRegPotential α =
      fun ξ : ℝ ↦ (1 / 4 : ℝ) * ξ ^ 4 + ((α - 1) / 2) * ξ ^ 2 + 1 / 4 := by
    ext ξ; simp only [allenCahnRegPotential_apply, allenCahnPotential_apply]; ring
  rw [heq]
  exact ((h4.const_mul (1 / 4 : ℝ)).add (h2.const_mul ((α - 1) / 2))).add
    (integrable_const (1 / 4 : ℝ))

/-- **Unique global Dirac minimizer for regularized Allen–Cahn** (`1 ≤ α`): among all probability
measures `μ` on `ℝ` with finite fourth moment and barycenter `u`, `Measure.dirac u` uniquely
minimizes `youngPairing · (allenCahnRegPotential α)`. -/
theorem allenCahnRegPotential_unique_dirac_minimizer {α : ℝ} (hα : 1 ≤ α) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (h4 : Integrable (fun ξ : ℝ ↦ ξ ^ 4) μ) {u : ℝ}
    (hbar : measureBarycenter μ = u) :
    youngPairing (Measure.dirac u) (allenCahnRegPotential α) ≤
        youngPairing μ (allenCahnRegPotential α) ∧
      (youngPairing μ (allenCahnRegPotential α) =
          youngPairing (Measure.dirac u) (allenCahnRegPotential α) ↔
        μ = Measure.dirac u) := by
  have hsc := (strictConvexOn_allenCahnRegPotential_iff α).mpr hα
  have hid := integrable_id_of_integrable_sq (integrable_sq_of_integrable_pow_four h4)
  have hGi := integrable_allenCahnRegPotential α h4
  have hL := (hasDerivAt_allenCahnRegPotential α (measureBarycenter μ)).hasFDerivAt
  obtain ⟨hle, hiff⟩ := strictJensen_youngPairing_iff_dirac hsc (.of_forall fun _ ↦ mem_univ _)
    hid hGi (mem_univ _) hL
  rw [hbar, ← youngPairing_dirac u (allenCahnRegPotential α)] at hle hiff
  exact ⟨hle, hiff⟩

/-- Macroscopic Allen–Cahn energy density `E = G(u) + (1 / 2) * ‖gradU‖^2`. -/
noncomputable def allenCahnMacroEnergy {d : ℕ} (u : ℝ) (gradU : EuclideanSpace ℝ (Fin d)) : ℝ :=
  allenCahnPotential u + (1 / 2 : ℝ) * ‖gradU‖ ^ 2

/-- Measure-level Allen–Cahn energy density
`Ê = ∫ ξ, G(ξ) F(ξ) dξ + (1 / 2) * ∫ ξ, ‖gradF(ξ)‖^2 dξ`. -/
noncomputable def allenCahnMeasureEnergy {d : ℕ} (F : ℝ → ℝ)
    (gradF : ℝ → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (∫ ξ, allenCahnPotential ξ * F ξ) + (1 / 2 : ℝ) * ∫ ξ, ‖gradF ξ‖ ^ 2

/-- Regularized macroscopic Allen–Cahn energy density `E^{RE} = G̃(u) + (1 / 2) * ‖gradU‖^2`. -/
noncomputable def allenCahnRegMacroEnergy {d : ℕ} (α u : ℝ)
    (gradU : EuclideanSpace ℝ (Fin d)) : ℝ :=
  allenCahnRegPotential α u + (1 / 2 : ℝ) * ‖gradU‖ ^ 2

/-- Regularized measure-level Allen–Cahn energy density
`Ê^{RE} = ∫ ξ, G̃(ξ) F(ξ) dξ + (1 / 2) * ∫ ξ, ‖gradF(ξ)‖^2 dξ`. -/
noncomputable def allenCahnRegMeasureEnergy {d : ℕ} (α : ℝ) (F : ℝ → ℝ)
    (gradF : ℝ → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (∫ ξ, allenCahnRegPotential α ξ * F ξ) + (1 / 2 : ℝ) * ∫ ξ, ‖gradF ξ‖ ^ 2

/-- Unregularized Allen–Cahn energy defect `𝔈 = Ê - E`. -/
noncomputable def allenCahnFullDefect {d : ℕ} (u : ℝ) (gradU : EuclideanSpace ℝ (Fin d))
    (F : ℝ → ℝ) (gradF : ℝ → EuclideanSpace ℝ (Fin d)) : ℝ :=
  allenCahnMeasureEnergy F gradF - allenCahnMacroEnergy u gradU

/-- Regularized Allen–Cahn energy defect `𝔈^{RE} = Ê^{RE} - E^{RE}`. -/
noncomputable def allenCahnRegFullDefect {d : ℕ} (α u : ℝ) (gradU : EuclideanSpace ℝ (Fin d))
    (F : ℝ → ℝ) (gradF : ℝ → EuclideanSpace ℝ (Fin d)) : ℝ :=
  allenCahnRegMeasureEnergy α F gradF - allenCahnRegMacroEnergy α u gradU

/-- Evaluation of `allenCahnMacroEnergy`. -/
@[simp] theorem allenCahnMacroEnergy_apply {d : ℕ} (u : ℝ)
    (gradU : EuclideanSpace ℝ (Fin d)) :
    allenCahnMacroEnergy u gradU = allenCahnPotential u + (1 / 2 : ℝ) * ‖gradU‖ ^ 2 := by rfl

/-- Evaluation of `allenCahnMeasureEnergy`. -/
@[simp] theorem allenCahnMeasureEnergy_apply {d : ℕ} (F : ℝ → ℝ)
    (gradF : ℝ → EuclideanSpace ℝ (Fin d)) :
    allenCahnMeasureEnergy F gradF =
      (∫ ξ, allenCahnPotential ξ * F ξ) + (1 / 2 : ℝ) * ∫ ξ, ‖gradF ξ‖ ^ 2 := by rfl

/-- Evaluation of `allenCahnRegMacroEnergy`. -/
@[simp] theorem allenCahnRegMacroEnergy_apply {d : ℕ} (α u : ℝ)
    (gradU : EuclideanSpace ℝ (Fin d)) :
    allenCahnRegMacroEnergy α u gradU =
      allenCahnRegPotential α u + (1 / 2 : ℝ) * ‖gradU‖ ^ 2 := by rfl

/-- Evaluation of `allenCahnRegMeasureEnergy`. -/
@[simp] theorem allenCahnRegMeasureEnergy_apply {d : ℕ} (α : ℝ) (F : ℝ → ℝ)
    (gradF : ℝ → EuclideanSpace ℝ (Fin d)) :
    allenCahnRegMeasureEnergy α F gradF =
      (∫ ξ, allenCahnRegPotential α ξ * F ξ) + (1 / 2 : ℝ) * ∫ ξ, ‖gradF ξ‖ ^ 2 := by rfl

/-- Evaluation of `allenCahnFullDefect`. -/
@[simp] theorem allenCahnFullDefect_apply {d : ℕ} (u : ℝ) (gradU : EuclideanSpace ℝ (Fin d))
    (F : ℝ → ℝ) (gradF : ℝ → EuclideanSpace ℝ (Fin d)) :
    allenCahnFullDefect u gradU F gradF =
      allenCahnMeasureEnergy F gradF - allenCahnMacroEnergy u gradU := by rfl

/-- Evaluation of `allenCahnRegFullDefect`. -/
@[simp] theorem allenCahnRegFullDefect_apply {d : ℕ} (α u : ℝ) (gradU : EuclideanSpace ℝ (Fin d))
    (F : ℝ → ℝ) (gradF : ℝ → EuclideanSpace ℝ (Fin d)) :
    allenCahnRegFullDefect α u gradU F gradF =
      allenCahnRegMeasureEnergy α F gradF - allenCahnRegMacroEnergy α u gradU := by rfl

/-- Exact cancellation of spatial-gradient terms between `allenCahnRegFullDefect` and
`allenCahnFullDefect`: `𝔈^{RE} - 𝔈 = (α / 2) * ((∫ ξ, ξ^2 * F ξ) - u^2)`. -/
theorem allenCahnRegFullDefect_sub_fullDefect {d : ℕ} (α u : ℝ)
    (gradU : EuclideanSpace ℝ (Fin d)) {F : ℝ → ℝ} (gradF : ℝ → EuclideanSpace ℝ (Fin d))
    (hG : Integrable (fun ξ : ℝ ↦ allenCahnPotential ξ * F ξ) volume)
    (h2 : Integrable (fun ξ : ℝ ↦ ξ ^ 2 * F ξ) volume) :
    allenCahnRegFullDefect α u gradU F gradF - allenCahnFullDefect u gradU F gradF =
      (α / 2) * ((∫ ξ, ξ ^ 2 * F ξ) - u ^ 2) := by
  have hsplit : (fun ξ : ℝ ↦ allenCahnRegPotential α ξ * F ξ) =
      fun ξ ↦ allenCahnPotential ξ * F ξ + (α / 2) * (ξ ^ 2 * F ξ) := by
    ext ξ; simp only [allenCahnRegPotential_apply]; ring
  rw [allenCahnRegFullDefect_apply, allenCahnFullDefect_apply,
    allenCahnRegMeasureEnergy_apply, allenCahnMeasureEnergy_apply,
    allenCahnRegMacroEnergy_apply, allenCahnMacroEnergy_apply, allenCahnRegPotential_apply α u,
    hsplit, integral_add hG (h2.const_mul (α / 2)), integral_const_mul]
  ring

/-- **Joint non-vacuity witness**: in every spatial dimension `d`, there exist genuine non-Dirac
probability measures on `barotropicDomain d` and `fullEulerDomain d` satisfying all integrability
and phase-space hypotheses with strictly positive energy defect and strict entropy gap. -/
theorem exists_nonDirac_euler_strict_defect (d : ℕ) :
    (∃ μ : Measure (BarotropicState d), IsProbabilityMeasure μ ∧
        (∀ᵐ z ∂μ, z ∈ barotropicDomain d) ∧ Integrable id μ ∧
        Integrable (barotropicEnergyDensity 2) μ ∧ 0 < barotropicEnergyDefect 2 μ) ∧
      ∃ ν : Measure (FullEulerState d), IsProbabilityMeasure ν ∧
        (∀ᵐ z ∂ν, z ∈ fullEulerDomain d) ∧ Integrable id ν ∧
        Integrable (fullEulerEntropy 2) ν ∧
        youngPairing ν (fullEulerEntropy 2) < fullEulerEntropy 2 (measureBarycenter ν) := by
  have hhalf : (1 / 2 : ℝ≥0∞) ≠ ∞ := by norm_num
  refine ⟨?_, ?_⟩
  · let z₁ : BarotropicState d := (1, 0)
    let z₂ : BarotropicState d := (2, 0)
    let μ : Measure (BarotropicState d) := (1 / 2 : ℝ≥0∞) • .dirac z₁ + (1 / 2 : ℝ≥0∞) • .dirac z₂
    have hprob : IsProbabilityMeasure μ :=
      TauCeti.MeasureTheory.isProbabilityMeasure_smul_add_smul (ENNReal.add_halves 1) _ _
    have hid : Integrable (id : BarotropicState d → BarotropicState d) μ :=
      ((integrable_dirac (by simp)).smul_measure hhalf).add_measure
        ((integrable_dirac (by simp)).smul_measure hhalf)
    have hEi : Integrable (barotropicEnergyDensity 2) μ :=
      ((integrable_dirac eNorm_lt_top).smul_measure hhalf).add_measure
        ((integrable_dirac eNorm_lt_top).smul_measure hhalf)
    have hmem : ∀ᵐ z ∂μ, z ∈ barotropicDomain d := by
      rw [ae_iff]; simp [μ, z₁, z₂, barotropicDomain]
    have hne : μ ≠ Measure.dirac (measureBarycenter μ) := fun heq ↦ by
      have h1 : μ {z₁} = 1 / 2 := by
        simp [μ, z₁, z₂, Measure.dirac_apply' _ (measurableSet_singleton z₁)]
      rcases eq_or_ne z₁ (measureBarycenter μ) with h | h
      · rw [heq, Measure.dirac_apply_of_mem (mem_singleton_iff.mpr h.symm)] at h1
        have h2 := congrArg ENNReal.toReal h1; simp at h2
      · rw [heq, Measure.dirac_apply' _ (measurableSet_singleton z₁),
          Set.indicator_of_notMem (mem_singleton_iff.not.mpr h.symm)] at h1
        have h2 := congrArg ENNReal.toReal h1; simp at h2
    exact ⟨μ, hprob, hmem, hid, hEi, lt_of_le_of_ne
      (barotropicEnergyDefect_nonneg one_lt_two hmem hid hEi)
      (Ne.symm ((barotropicEnergyDefect_eq_zero_iff_dirac one_lt_two hmem hid hEi).not.mpr hne))⟩
  · let w₁ : FullEulerState d := (1, 0, 1)
    let w₂ : FullEulerState d := (2, 0, 1)
    let ν : Measure (FullEulerState d) := (1 / 2 : ℝ≥0∞) • .dirac w₁ + (1 / 2 : ℝ≥0∞) • .dirac w₂
    have hprob : IsProbabilityMeasure ν :=
      TauCeti.MeasureTheory.isProbabilityMeasure_smul_add_smul (ENNReal.add_halves 1) _ _
    have hid : Integrable (id : FullEulerState d → FullEulerState d) ν :=
      ((integrable_dirac (by simp)).smul_measure hhalf).add_measure
        ((integrable_dirac (by simp)).smul_measure hhalf)
    have hηi : Integrable (fullEulerEntropy 2) ν :=
      ((integrable_dirac eNorm_lt_top).smul_measure hhalf).add_measure
        ((integrable_dirac eNorm_lt_top).smul_measure hhalf)
    have hmem : ∀ᵐ z ∂ν, z ∈ fullEulerDomain d := by
      rw [ae_iff]; simp [ν, w₁, w₂, fullEulerDomain]
    have hne : ν ≠ Measure.dirac (measureBarycenter ν) := fun heq ↦ by
      have h1 : ν {w₁} = 1 / 2 := by
        simp [ν, w₁, w₂, Measure.dirac_apply' _ (measurableSet_singleton w₁)]
      rcases eq_or_ne w₁ (measureBarycenter ν) with h | h
      · rw [heq, Measure.dirac_apply_of_mem (mem_singleton_iff.mpr h.symm)] at h1
        have h2 := congrArg ENNReal.toReal h1; simp at h2
      · rw [heq, Measure.dirac_apply' _ (measurableSet_singleton w₁),
          Set.indicator_of_notMem (mem_singleton_iff.not.mpr h.symm)] at h1
        have h2 := congrArg ENNReal.toReal h1; simp at h2
    obtain ⟨hle, hiff⟩ := fullEulerEntropy_youngPairing_eq_iff_dirac one_lt_two hmem hid hηi
    exact ⟨ν, hprob, hmem, hid, hηi, lt_of_le_of_ne hle (hiff.not.mpr hne)⟩

end AllenCahn

end Papers.arxiv_2604_11825
