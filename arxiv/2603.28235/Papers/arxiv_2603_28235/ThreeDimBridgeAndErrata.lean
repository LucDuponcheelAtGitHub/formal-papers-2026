module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. V. Ivanov, I. V. Korenev, "Quasi-local
   probability averaging in the context of cutoff regularization", arXiv:2603.28235 (v1),
   https://arxiv.org/abs/2603.28235. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2603_28235.AveragedGreenDeriv
public import Papers.arxiv_2603_28235.ExtremalSphere
public import Papers.arxiv_2603_28235.ThreeDimExample
public import Papers.arxiv_2603_28235.TwoDimCutoff

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.Probability.Distributions.Beta.Uniform

/-!
# Section 4.2 3D Bridge, Source Discrepancy Counterexamples, and Non-Vacuity

Connects the explicit three-dimensional exponential kernel `expKernel3D α` from
`Papers.«arxiv-2603.28235».ThreeDimExample` to the general averaged fundamental solution
`deformedGreen 3` and its negative Laplacian `negLaplacian` (Section 4.2 of
`35-eng.tex`, `arXiv:2603.28235v1`), establishes the closed-form
radial identity `deformedGreenRadial 3 (expKernel3D α) r = g3ExpClosedForm α r` for `α ≠ 0`
and `r > 0`, collects compiling counterexamples for every source erratum documented in
`README.md#formalization-notes`, and records joint intended-domain non-vacuity witnesses for
Theorem 1, Theorem 2, Corollary 1, and Lemma 1.

All proofs in this module use only standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2603.28235».memLp_expKernel3D_weight`,
  `Papers.«arxiv-2603.28235».negLaplacian_deformedGreen_expKernel3D_inner`,
  `Papers.«arxiv-2603.28235».negLaplacian_deformedGreen_expKernel3D_middle`,
  `Papers.«arxiv-2603.28235».negLaplacian_deformedGreen_expKernel3D_outer`,
  `Papers.«arxiv-2603.28235».negLaplacian_deformedGreen_expKernel3D_zero`:
  exact piecewise evaluation of `A_3 G_{3, ω_α}(x)` in terms of `lapR1ThreeD`, `lapR2ThreeD`, and
  `psi3D`.
* `Papers.«arxiv-2603.28235».deformedGreenRadial_expKernel3D_zero`,
  `Papers.«arxiv-2603.28235».deformedGreenRadial_expKernel3D_eq`:
  exact closed-form identification `G_{3, ω_α}(0) = φ_α` and
  `G_{3, ω_α}(r) = g3ExpClosedForm α r`.
* `Papers.«arxiv-2603.28235».erratum_eq_35_06_counterexample`,
  `Papers.«arxiv-2603.28235».erratum_g1_counterexample`,
  `Papers.«arxiv-2603.28235».erratum_thm1_prop3_monotone_counterexample`,
  `Papers.«arxiv-2603.28235».erratum_thm1_prop3_zero_self_counterexample`,
  `Papers.«arxiv-2603.28235».erratum_thm1_prop3_axis_jump_counterexample`,
  `Papers.«arxiv-2603.28235».erratum_thm1_prop4_continuity_self_counterexample`,
  `Papers.«arxiv-2603.28235».erratum_thm1_prop4_continuity_axis_counterexample`,
  `Papers.«arxiv-2603.28235».erratum_thm1_prop4_three_self_counterexample`,
  `Papers.«arxiv-2603.28235».erratum_eq_35_26_sign_counterexample`,
  `Papers.«arxiv-2603.28235».erratum_eq_35_e_10_missing_sphereArea_counterexample`,
  `Papers.«arxiv-2603.28235».erratum_sec4_1_shell_zero_missing_k_sq_counterexample`,
  `Papers.«arxiv-2603.28235».erratum_sec4_2_psi3D_l2_sq_counterexample`,
  `Papers.«arxiv-2603.28235».erratum_sec4_2_asymptotic_factor_counterexample`:
  compiling counterexamples on canonical carriers for the source discrepancies in
  `arXiv:2603.28235v1`.
* `Papers.«arxiv-2603.28235».nonvacuity_theorem_1`,
  `Papers.«arxiv-2603.28235».nonvacuity_theorem_2`,
  `Papers.«arxiv-2603.28235».nonvacuity_corollary_1`,
  `Papers.«arxiv-2603.28235».nonvacuity_lemma_1`:
  joint intended-domain non-vacuity checks for the paper's main theorems.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_28235

open Filter MeasureTheory Metric ProbabilityTheory Set TauCeti.Probability Topology
open scoped ENNReal Real

/-! ### Part 1: Section 4.2 Bridge to `deformedGreen` and `negLaplacian` -/

private abbrev expWeight3D (α : ℝ) : ℝ → ℝ :=
  fun u ↦ rho3D α * Real.exp (α * u) / (2 * Real.pi)

private lemma expKernel3D_eq_fun (α : ℝ) :
    expKernel3D α = kernelOfWeight 3 (1 / 2) (expWeight3D α) :=
  funext (expKernel3D_eq_kernelOfWeight α)

private lemma cond3D : (2 ≤ (3 : ℕ) ∧ (1 / 2 : ℝ) ≤ 1 / 2) ∨ (3 = 1 ∧ (0 : ℝ) ≤ 1 / 2) :=
  Or.inl ⟨by decide, le_rfl⟩

/-- The exponential weight `u ↦ ρ_α e^{α u} / (2 π)` belongs to `L²(0, 1/2)`. -/
theorem memLp_expKernel3D_weight (α : ℝ) :
    MemLp (fun u ↦ rho3D α * Real.exp (α * u) / (2 * Real.pi)) 2
      (volume.restrict radialDomain) := by
  have hcont : Continuous (expWeight3D α) := by fun_prop
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hcont.continuousOn (s := Icc (0 : ℝ) (1 / 2)))
  have hfin : volume radialDomain < ⊤ := by
    rw [radialDomain_eq_Ioo, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top
  have : IsFiniteMeasure (volume.restrict radialDomain) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
  refine MemLp.of_bound hcont.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem measurableSet_radialDomain] with u hu
  rw [radialDomain_eq_Ioo] at hu
  exact hC u (Ioo_subset_Icc_self hu)

private lemma integral_sphere_three_comp_norm {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        f ‖r • (v : EuclideanSpace ℝ (Fin 3)) + s • (u : EuclideanSpace ℝ (Fin 3))‖
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) =
      (2 * r * s)⁻¹ * ∫ t in |r - s|..(r + s), t * f t := by
  have hcast : (((3 : ℕ) : ℝ) - 1) / 2 = 1 := by norm_num
  have h1 := integral_sphere_comp_norm_eq_beta (n := 3) (by decide) v r s
    (by rw [hcast]; exact (hf.comp (by fun_prop)).aestronglyMeasurable)
  rw [hcast, betaMeasure_one_one, uniformMeasure_eq_smul] at h1
  simp only [sub_zero, ENNReal.ofReal_one, inv_one, one_smul] at h1
  rw [h1, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  set a : ℝ := |r - s|
  set b : ℝ := r + s
  have hab : a < b := by dsimp only [a, b]; rw [abs_lt]; constructor <;> linarith
  set φ : ℝ → ℝ := fun t ↦ (t ^ 2 - (r - s) ^ 2) / (4 * r * s)
  have h4rs : 0 < 4 * r * s := by positivity
  have himg : φ '' Ioo a b = Ioo (0 : ℝ) 1 := by
    ext p; constructor
    · rintro ⟨t, ht, rfl⟩
      dsimp only [a] at ht
      have h1' : (r - s) ^ 2 < t ^ 2 := by
        rw [← sq_abs (r - s)]; exact sq_lt_sq' (by linarith [abs_nonneg (r - s), ht.1]) ht.1
      have h2' : t ^ 2 < (r + s) ^ 2 := sq_lt_sq' (by linarith [abs_nonneg (r - s), ht.1]) ht.2
      exact ⟨div_pos (sub_pos.mpr h1') h4rs,
        (div_lt_one h4rs).mpr (by linarith [show (r + s) ^ 2 = (r - s) ^ 2 + 4 * r * s by ring])⟩
    · intro hp
      set t : ℝ := √((r - s) ^ 2 + 4 * r * s * p)
      have harg : 0 ≤ (r - s) ^ 2 + 4 * r * s * p := by nlinarith [sq_nonneg (r - s), hp.1]
      have ht2 : t ^ 2 = (r - s) ^ 2 + 4 * r * s * p := Real.sq_sqrt harg
      refine ⟨t, ⟨?_, ?_⟩, ?_⟩
      · have hsq : a ^ 2 < t ^ 2 := by dsimp only [a]; rw [sq_abs, ht2]; nlinarith [hp.1]
        have hlt := sq_lt_sq.mp hsq
        rwa [abs_of_nonneg (abs_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)] at hlt
      · have hsq : t ^ 2 < b ^ 2 := by dsimp only [b]; rw [ht2]; nlinarith [hp.2]
        have hlt := sq_lt_sq.mp hsq
        rwa [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (by linarith : 0 < b)] at hlt
      · dsimp only [φ]; rw [ht2]; field_simp [h4rs.ne']; ring
  have hderiv : ∀ t ∈ Ioo a b, HasDerivWithinAt φ (t / (2 * r * s)) (Ioo a b) t := fun t _ ↦
    ((((hasDerivAt_pow 2 t).sub_const _).div_const (4 * r * s)).congr_deriv
      (by field_simp [hr.ne', hs.ne']; ring)).hasDerivWithinAt
  have hinj : InjOn φ (Ioo a b) := fun t₁ ht₁ t₂ ht₂ hEq ↦ by
    have h1_pos : 0 < t₁ := lt_of_le_of_lt (abs_nonneg _) ht₁.1
    have h2_pos : 0 < t₂ := lt_of_le_of_lt (abs_nonneg _) ht₂.1
    dsimp only [φ] at hEq
    have hsq : t₁ ^ 2 = t₂ ^ 2 := by have := (div_left_inj₀ h4rs.ne').mp hEq; linarith
    nlinarith
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj,
    intervalIntegral.integral_of_le hab.le, MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  have ht_pos : 0 < t := lt_of_le_of_lt (abs_nonneg _) ht.1
  have hval : (r - s) ^ 2 + 4 * r * s * φ t = t ^ 2 := by
    dsimp only [φ]; field_simp [h4rs.ne']; ring
  rw [hval, Real.sqrt_sq ht_pos.le, smul_eq_mul, abs_of_pos (by positivity : 0 < t / (2 * r * s))]
  ring

private lemma kernelAutoConv_expKernel3D_eq_doubleIntegral (α : ℝ)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : 0 < ‖x‖) :
    kernelAutoConv 3 (expKernel3D α) x =
      (2 * Real.pi / ‖x‖) *
        ∫ s in (0 : ℝ)..(1 / 2),
          (s * expKernel3D α s) * ∫ t in |‖x‖ - s|..(‖x‖ + s), t * expKernel3D α t := by
  set r : ℝ := ‖x‖
  set v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    ⟨firstBasisVec 3 (by decide), firstBasisVec_mem_sphere (by decide)⟩
  have hrv : ‖r • (v : EuclideanSpace ℝ (Fin 3))‖ = r := by
    rw [norm_smul, norm_eq_of_mem_sphere v, mul_one, Real.norm_of_nonneg hx.le]
  rw [kernelAutoConv_eq_of_norm_eq (expKernel3D α) hrv.symm, kernelAutoConv_def]
  have hneg : ∫ y : EuclideanSpace ℝ (Fin 3),
      expKernel3D α ‖r • (v : EuclideanSpace ℝ (Fin 3)) - y‖ * expKernel3D α ‖y‖ =
      ∫ y : EuclideanSpace ℝ (Fin 3),
        expKernel3D α ‖r • (v : EuclideanSpace ℝ (Fin 3)) + y‖ * expKernel3D α ‖y‖ := by
    have hmp := Measure.measurePreserving_neg (volume : Measure (EuclideanSpace ℝ (Fin 3)))
    rw [← hmp.integral_comp (Homeomorph.neg _).measurableEmbedding]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ by simp [sub_eq_add_neg])
  rw [hneg]
  have hmem2 : MemLp (fun y : EuclideanSpace ℝ (Fin 3) ↦ expKernel3D α ‖y‖) 2 volume := by
    simpa only [← expKernel3D_eq_fun α] using
      memLp_kernelOfWeight_norm (n := 3) (by decide) cond3D
        (isNormalizedRadialWeight_expKernel3D α) (memLp_expKernel3D_weight α)
  have hint : Integrable (fun y : EuclideanSpace ℝ (Fin 3) ↦
      expKernel3D α ‖r • (v : EuclideanSpace ℝ (Fin 3)) + y‖ * expKernel3D α ‖y‖) volume :=
    (hmem2.comp_measurePreserving
      (measurePreserving_add_left volume (r • (v : EuclideanSpace ℝ (Fin 3))))).integrable_mul hmem2
  have : Nontrivial (EuclideanSpace ℝ (Fin 3)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; decide)
  rw [TauCeti.integral_eq_integral_Ioi_integral_toSphere _ hint, finrank_euclideanSpace_fin]
  have hmeas_exp : Measurable (expKernel3D α) := by
    rw [show expKernel3D α = radialDomain.indicator
        (fun t ↦ rho3D α * Real.exp (α * t) / (2 * Real.pi * t)) from funext (expKernel3D_def α)]
    exact (by fun_prop : Measurable _).indicator measurableSet_radialDomain
  have htoSphere : (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere =
      ENNReal.ofReal (4 * Real.pi) • uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) := by
    have huniv : (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere univ =
        ENNReal.ofReal (4 * Real.pi) := by
      rw [TauCeti.toSphere_volume_apply_univ, finrank_euclideanSpace_fin,
        ← sphereArea_eq_gamma (by decide), sphereArea_three]
    rw [uniformSphereMeasure_def, smul_smul, huniv,
      ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top,
      one_smul]
  have hinner : ∀ s ∈ Ioi (0 : ℝ),
      s ^ (3 - 1) • ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          expKernel3D α ‖r • (v : EuclideanSpace ℝ (Fin 3)) +
            s • (u : EuclideanSpace ℝ (Fin 3))‖ *
          expKernel3D α ‖s • (u : EuclideanSpace ℝ (Fin 3))‖
          ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere =
        (2 * Real.pi / r) *
          ((s * expKernel3D α s) * ∫ t in |r - s|..(r + s), t * expKernel3D α t) := by
    intro s hs
    have hs_pos : 0 < s := mem_Ioi.mp hs
    have hnorm : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ‖s • (u : EuclideanSpace ℝ (Fin 3))‖ = s := fun u ↦ by
      rw [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg hs_pos.le]
    simp_rw [hnorm, integral_mul_const, htoSphere, integral_smul_measure,
      ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 4 * Real.pi),
      integral_sphere_three_comp_norm hx hs_pos v hmeas_exp, smul_eq_mul]
    rw [show (3 : ℕ) - 1 = 2 by decide]; field_simp [hx.ne', hs_pos.ne']; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_const_mul]
  congr 1
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2),
    MeasureTheory.integral_Ioc_eq_integral_Ioo, ← integral_indicator measurableSet_Ioi,
    ← integral_indicator measurableSet_Ioo]
  congr 1; ext s
  by_cases hs : s ∈ Ioo (0 : ℝ) (1 / 2)
  · rw [Set.indicator_of_mem hs.1, Set.indicator_of_mem hs]
  · rw [Set.indicator_of_notMem hs]
    by_cases hs0 : s ∈ Ioi (0 : ℝ)
    · rw [Set.indicator_of_mem hs0,
        expKernel3D_of_notMem (by rwa [radialDomain_eq_Ioo]), mul_zero, zero_mul]
    · rw [Set.indicator_of_notMem hs0]

private lemma mul_expKernel3D_eq_indicator (α t : ℝ) :
    t * expKernel3D α t = radialDomain.indicator (expWeight3D α) t := by
  by_cases ht : t ∈ radialDomain
  · rw [Set.indicator_of_mem ht, expKernel3D_of_mem ht]
    have ht0 : t ≠ 0 := (mem_radialDomain.mp ht).1.ne'
    dsimp only [expWeight3D]; field_simp [ht0, Real.pi_pos.ne']
  · rw [Set.indicator_of_notMem ht, expKernel3D_of_notMem ht, mul_zero]

private lemma intervalIntegral_mul_expKernel3D_zero_of_ge (α : ℝ) {a b : ℝ}
    (ha : 1 / 2 ≤ a) (hab : a ≤ b) :
    ∫ t in a..b, t * expKernel3D α t = 0 := by
  rw [intervalIntegral.integral_of_le hab, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
  rw [expKernel3D_of_notMem (fun hm ↦ by linarith [(mem_radialDomain.mp hm).2, ht.1]), mul_zero]

private lemma intervalIntegrable_mul_expKernel3D (α : ℝ) (a b : ℝ) :
    IntervalIntegrable (fun t ↦ t * expKernel3D α t) volume a b := by
  have hcont : ContinuousOn (expWeight3D α) (uIcc a b) :=
    (by fun_prop : Continuous (expWeight3D α)).continuousOn
  have hmeas : AEStronglyMeasurable (fun t ↦ t * expKernel3D α t)
      (volume.restrict (uIoc a b)) := by
    rw [show (fun t ↦ t * expKernel3D α t) = radialDomain.indicator (expWeight3D α) from
      funext (mul_expKernel3D_eq_indicator α)]
    exact ((by fun_prop : Continuous (expWeight3D α)).measurable.indicator
      measurableSet_radialDomain).aestronglyMeasurable
  obtain ⟨C, hC⟩ := isCompact_uIcc.exists_bound_of_continuousOn hcont
  refine (intervalIntegrable_const (c := C)).mono_fun' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
  rw [mul_expKernel3D_eq_indicator]
  by_cases hm : t ∈ radialDomain
  · rw [Set.indicator_of_mem hm]; exact hC t (uIoc_subset_uIcc ht)
  · rw [Set.indicator_of_notMem hm, norm_zero]
    exact le_trans (norm_nonneg _) (hC t (uIoc_subset_uIcc ht))

private lemma triangle_swap_expKernel3D (α : ℝ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1 / 2) :
    ∫ s in (0 : ℝ)..(1 / 2 - r),
        (s * expKernel3D α s) * ∫ t in (r + s)..(1 / 2), t * expKernel3D α t =
      ∫ s in r..(1 / 2),
        (s * expKernel3D α s) * ∫ t in (0 : ℝ)..(s - r), t * expKernel3D α t := by
  set g : ℝ → ℝ := fun t ↦ t * expKernel3D α t
  set T : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ p.1 + r < p.2 ∧ p.2 < 1 / 2}
  have hT_meas : MeasurableSet T :=
    (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_lt (measurable_fst.add measurable_const) measurable_snd).inter
        (measurableSet_lt measurable_snd measurable_const))
  have hT_sub : T ⊆ Icc (0 : ℝ) (1 / 2) ×ˢ Icc (0 : ℝ) (1 / 2) := fun p hp ↦
    ⟨⟨hp.1.le, by linarith [hp.2.1, hp.2.2]⟩, ⟨by linarith [hp.1, hp.2.1], hp.2.2.le⟩⟩
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((by fun_prop : Continuous (expWeight3D α)).continuousOn (s := Icc (0 : ℝ) (1 / 2)))
  have hC0 : 0 ≤ C := le_trans (norm_nonneg _) (hC 0 ⟨le_rfl, by norm_num⟩)
  have hg_meas : Measurable g := by
    rw [show g = radialDomain.indicator (expWeight3D α) from
      funext (mul_expKernel3D_eq_indicator α)]
    exact (by fun_prop : Continuous _).measurable.indicator measurableSet_radialDomain
  have hint_T : Integrable (T.indicator fun p : ℝ × ℝ ↦ g p.1 * g p.2) (volume.prod volume) := by
    have hvol : (volume.prod volume) (Icc (0 : ℝ) (1 / 2) ×ˢ Icc (0 : ℝ) (1 / 2)) < ⊤ := by
      rw [Measure.prod_prod, Real.volume_Icc]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    have hbox : Integrable ((Icc (0 : ℝ) (1 / 2) ×ˢ Icc (0 : ℝ) (1 / 2)).indicator
        (fun _ : ℝ × ℝ ↦ C * C)) (volume.prod volume) :=
      (integrableOn_const (hs := hvol.ne)).integrable_indicator
        (measurableSet_Icc.prod measurableSet_Icc)
    refine hbox.mono' (((hg_meas.comp measurable_fst).mul
      (hg_meas.comp measurable_snd)).indicator hT_meas).aestronglyMeasurable
      (Eventually.of_forall fun p ↦ ?_)
    by_cases hp : p ∈ T
    · rw [Set.indicator_of_mem hp, Set.indicator_of_mem (hT_sub hp), norm_mul]
      have hg_le : ∀ t ∈ Icc (0 : ℝ) (1 / 2), ‖g t‖ ≤ C := fun t ht ↦ by
        dsimp only [g]; rw [mul_expKernel3D_eq_indicator]
        by_cases hm : t ∈ radialDomain
        · rw [Set.indicator_of_mem hm]; exact hC t ht
        · rw [Set.indicator_of_notMem hm, norm_zero]; exact hC0
      exact mul_le_mul (hg_le p.1 (hT_sub hp).1) (hg_le p.2 (hT_sub hp).2) (norm_nonneg _) hC0
    · rw [Set.indicator_of_notMem hp, norm_zero]
      exact Set.indicator_nonneg (fun _ _ ↦ mul_nonneg hC0 hC0) _
  have hlhs : (∫ s, ∫ t, T.indicator (fun p : ℝ × ℝ ↦ g p.1 * g p.2) (s, t)) =
      ∫ s in (0 : ℝ)..(1 / 2 - r), g s * ∫ t in (r + s)..(1 / 2), g t := by
    rw [intervalIntegral.integral_of_le (by linarith), MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← integral_indicator measurableSet_Ioo]
    congr 1; ext s
    by_cases hs : s ∈ Ioo (0 : ℝ) (1 / 2 - r)
    · rw [Set.indicator_of_mem hs, intervalIntegral.integral_of_le (by linarith [hs.2]),
        MeasureTheory.integral_Ioc_eq_integral_Ioo, ← integral_const_mul,
        ← integral_indicator measurableSet_Ioo]
      congr 1; ext t
      by_cases ht : t ∈ Ioo (r + s) (1 / 2)
      · rw [Set.indicator_of_mem ht, Set.indicator_of_mem (show (s, t) ∈ T from
          ⟨hs.1, by linarith [ht.1], ht.2⟩)]
      · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem (show (s, t) ∉ T from
          fun hp ↦ ht ⟨by linarith [hp.2.1], hp.2.2⟩)]
    · rw [Set.indicator_of_notMem hs]
      have h0 : ∀ t : ℝ, T.indicator (fun p : ℝ × ℝ ↦ g p.1 * g p.2) (s, t) = 0 := fun t ↦
        Set.indicator_of_notMem (show (s, t) ∉ T from
          fun hp ↦ hs ⟨hp.1, by linarith [hp.2.1, hp.2.2]⟩) _
      simp [h0]
  have hrhs : (∫ t, ∫ s, T.indicator (fun p : ℝ × ℝ ↦ g p.1 * g p.2) (s, t)) =
      ∫ t in r..(1 / 2), g t * ∫ s in (0 : ℝ)..(t - r), g s := by
    rw [intervalIntegral.integral_of_le hr1.le, MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← integral_indicator measurableSet_Ioo]
    congr 1; ext t
    by_cases ht : t ∈ Ioo r (1 / 2)
    · rw [Set.indicator_of_mem ht, intervalIntegral.integral_of_le (by linarith [ht.1]),
        MeasureTheory.integral_Ioc_eq_integral_Ioo, ← integral_const_mul,
        ← integral_indicator measurableSet_Ioo]
      congr 1; ext s
      by_cases hs : s ∈ Ioo (0 : ℝ) (t - r)
      · rw [Set.indicator_of_mem hs, Set.indicator_of_mem (show (s, t) ∈ T from
          ⟨hs.1, by linarith [hs.2], ht.2⟩), mul_comm]
      · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem (show (s, t) ∉ T from
          fun hp ↦ hs ⟨hp.1, by linarith [hp.2.1]⟩)]
    · rw [Set.indicator_of_notMem ht]
      have h0 : ∀ s : ℝ, T.indicator (fun p : ℝ × ℝ ↦ g p.1 * g p.2) (s, t) = 0 := fun s ↦
        Set.indicator_of_notMem (show (s, t) ∉ T from
          fun hp ↦ ht ⟨by linarith [hp.1, hp.2.1], hp.2.2⟩) _
      simp [h0]
  rw [← hlhs, ← integral_prod _ hint_T, integral_prod_symm _ hint_T, hrhs]

private lemma intervalIntegrable_outer_expKernel3D (α : ℝ) {u v : ℝ → ℝ}
    (hu : Continuous u) (hv : Continuous v) (a b : ℝ) :
    IntervalIntegrable
      (fun s ↦ (s * expKernel3D α s) * ∫ t in (u s)..(v s), t * expKernel3D α t) volume a b := by
  have hint_g : ∀ c d, IntervalIntegrable (fun t ↦ t * expKernel3D α t) volume c d :=
    intervalIntegrable_mul_expKernel3D α
  have hF : Continuous (fun x : ℝ ↦ ∫ t in (0 : ℝ)..x, t * expKernel3D α t) :=
    intervalIntegral.continuous_primitive hint_g 0
  have hcont_int : Continuous (fun s ↦ ∫ t in (u s)..(v s), t * expKernel3D α t) := by
    have heq : (fun s ↦ ∫ t in (u s)..(v s), t * expKernel3D α t) =
        fun s ↦ (∫ t in (0 : ℝ)..(v s), t * expKernel3D α t) -
          (∫ t in (0 : ℝ)..(u s), t * expKernel3D α t) := by
      ext s
      rw [← intervalIntegral.integral_add_adjacent_intervals (hint_g 0 (u s)) (hint_g (u s) (v s))]
      ring
    rw [heq]; exact (hF.comp hv).sub (hF.comp hu)
  exact (hint_g a b).mul_continuousOn hcont_int.continuousOn

/-- Exact inner evaluation of `A_3 G_{3, ω_α}(x)` on `0 < ‖x‖ < 1/2`:
`negLaplacian (deformedGreen 3 (expKernel3D α)) x = (4 π)⁻¹ * lapR1ThreeD α ‖x‖`. -/
theorem negLaplacian_deformedGreen_expKernel3D_inner (α : ℝ)
    {x : EuclideanSpace ℝ (Fin 3)} (hx0 : 0 < ‖x‖) (hx1 : ‖x‖ < 1 / 2) :
    negLaplacian (deformedGreen 3 (expKernel3D α)) x = (4 * Real.pi)⁻¹ * lapR1ThreeD α ‖x‖ := by
  set r : ℝ := ‖x‖
  set g : ℝ → ℝ := fun t ↦ t * expKernel3D α t
  rw [expKernel3D_eq_fun α,
    negLaplacian_deformedGreen_eq_autoConv (n := 3) (by decide) cond3D
      (isNormalizedRadialWeight_expKernel3D α) (memLp_expKernel3D_weight α) x,
    ← expKernel3D_eq_fun α, kernelAutoConv_expKernel3D_eq_doubleIntegral α hx0,
    ← lapR1_3D_eq_doubleIntegral α hx0 hx1]
  have hpre : (4 * Real.pi)⁻¹ * (8 * Real.pi ^ 2 / r) = 2 * Real.pi / r := by
    field_simp [Real.pi_pos.ne', hx0.ne']; ring
  rw [← mul_assoc, hpre]
  congr 1
  have hsplit_inner : ∀ s ∈ uIoc (0 : ℝ) (1 / 2),
      g s * ∫ t in |r - s|..(r + s), g t =
        g s * (∫ t in (0 : ℝ)..(1 / 2), g t) -
        g s * (∫ t in (0 : ℝ)..|r - s|, g t) -
        g s * (∫ t in (min (r + s) (1 / 2))..(1 / 2), g t) := by
    intro s _
    have hhi : ∫ t in |r - s|..(r + s), g t = ∫ t in |r - s|..(min (r + s) (1 / 2)), g t := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_mul_expKernel3D α |r - s| (min (r + s) (1 / 2)))
        (intervalIntegrable_mul_expKernel3D α (min (r + s) (1 / 2)) (r + s))]
      have hzero : ∫ t in (min (r + s) (1 / 2))..(r + s), g t = 0 := by
        rcases le_total (r + s) (1 / 2) with hle | hge
        · rw [min_eq_left hle, intervalIntegral.integral_same]
        · rw [min_eq_right hge]; exact intervalIntegral_mul_expKernel3D_zero_of_ge α le_rfl hge
      rw [hzero, add_zero]
    have hsum1 : (∫ t in (0 : ℝ)..|r - s|, g t) +
        (∫ t in |r - s|..(min (r + s) (1 / 2)), g t) +
        (∫ t in (min (r + s) (1 / 2))..(1 / 2), g t) =
        ∫ t in (0 : ℝ)..(1 / 2), g t := by
      rw [intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_mul_expKernel3D α _ _) (intervalIntegrable_mul_expKernel3D α _ _),
        intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_mul_expKernel3D α _ _) (intervalIntegrable_mul_expKernel3D α _ _)]
    rw [hhi]; linear_combination g s * hsum1
  rw [intervalIntegral.integral_congr_ae (ae_of_all _ hsplit_inner)]
  have hi1 := intervalIntegrable_outer_expKernel3D α
    (continuous_const (y := (0 : ℝ))) (continuous_const (y := (1 / 2 : ℝ))) (0 : ℝ) (1 / 2)
  have hi2 := intervalIntegrable_outer_expKernel3D α (continuous_const (y := (0 : ℝ)))
    (by fun_prop : Continuous fun s ↦ |r - s|) (0 : ℝ) (1 / 2)
  have hi3 := intervalIntegrable_outer_expKernel3D α
    (by fun_prop : Continuous fun s ↦ min (r + s) (1 / 2))
    (continuous_const (y := (1 / 2 : ℝ))) (0 : ℝ) (1 / 2)
  rw [intervalIntegral.integral_sub (hi1.sub hi2) hi3, intervalIntegral.integral_sub hi1 hi2]
  have hterm2 : ∫ s in (0 : ℝ)..(1 / 2), g s * ∫ t in (0 : ℝ)..|r - s|, g t =
      (∫ s in (0 : ℝ)..r, g s * ∫ t in (0 : ℝ)..(r - s), g t) +
      (∫ s in r..(1 / 2), g s * ∫ t in (0 : ℝ)..(s - r), g t) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_outer_expKernel3D α continuous_const (by fun_prop) 0 r)
      (intervalIntegrable_outer_expKernel3D α continuous_const (by fun_prop) r (1 / 2))]
    congr 1
    · refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hx0.le] at hs; rw [abs_of_nonneg (sub_nonneg.mpr hs.2)]
    · refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hx1.le] at hs; rw [abs_of_nonpos (sub_nonpos.mpr hs.1), neg_sub]
  have hterm3 : ∫ s in (0 : ℝ)..(1 / 2), g s * ∫ t in (min (r + s) (1 / 2))..(1 / 2), g t =
      ∫ s in r..(1 / 2), g s * ∫ t in (0 : ℝ)..(s - r), g t := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_outer_expKernel3D α (by fun_prop) continuous_const 0 (1 / 2 - r))
      (intervalIntegrable_outer_expKernel3D α (by fun_prop) continuous_const (1 / 2 - r) (1 / 2))]
    have htail : ∫ s in (1 / 2 - r)..(1 / 2),
        g s * ∫ t in (min (r + s) (1 / 2))..(1 / 2), g t = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ ?_,
        intervalIntegral.integral_zero]
      rw [uIcc_of_le (by linarith)] at hs
      rw [min_eq_right (by linarith [hs.1]), intervalIntegral.integral_same, mul_zero]
    have hhead : ∫ s in (0 : ℝ)..(1 / 2 - r),
        g s * ∫ t in (min (r + s) (1 / 2))..(1 / 2), g t =
        ∫ s in (0 : ℝ)..(1 / 2 - r), g s * ∫ t in (r + s)..(1 / 2), g t := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le (by linarith)] at hs; rw [min_eq_left (by linarith [hs.2])]
    rw [htail, add_zero, hhead, triangle_swap_expKernel3D α hx0 hx1]
  rw [hterm2, hterm3]
  simp_rw [intervalIntegral.integral_const_mul]
  ring

/-- Exact middle evaluation of `A_3 G_{3, ω_α}(x)` on `1/2 ≤ ‖x‖ ≤ 1`:
`negLaplacian (deformedGreen 3 (expKernel3D α)) x = (4 π)⁻¹ * lapR2ThreeD α ‖x‖`. -/
theorem negLaplacian_deformedGreen_expKernel3D_middle (α : ℝ)
    {x : EuclideanSpace ℝ (Fin 3)} (hx1 : 1 / 2 ≤ ‖x‖) (hx2 : ‖x‖ ≤ 1) :
    negLaplacian (deformedGreen 3 (expKernel3D α)) x = (4 * Real.pi)⁻¹ * lapR2ThreeD α ‖x‖ := by
  set r : ℝ := ‖x‖
  have hr0 : 0 < r := by linarith
  set g : ℝ → ℝ := fun t ↦ t * expKernel3D α t
  rw [expKernel3D_eq_fun α,
    negLaplacian_deformedGreen_eq_autoConv (n := 3) (by decide) cond3D
      (isNormalizedRadialWeight_expKernel3D α) (memLp_expKernel3D_weight α) x,
    ← expKernel3D_eq_fun α, kernelAutoConv_expKernel3D_eq_doubleIntegral α hr0,
    ← lapR2_3D_eq_doubleIntegral α hx1 hx2]
  have hpre : (4 * Real.pi)⁻¹ * (8 * Real.pi ^ 2 / r) = 2 * Real.pi / r := by
    field_simp [Real.pi_pos.ne', hr0.ne']; ring
  rw [← mul_assoc, hpre]
  congr 1
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_outer_expKernel3D α (by fun_prop) (by fun_prop) 0 (r - 1 / 2))
    (intervalIntegrable_outer_expKernel3D α (by fun_prop) (by fun_prop) (r - 1 / 2) (1 / 2))]
  have hhead : ∫ s in (0 : ℝ)..(r - 1 / 2), g s * ∫ t in |r - s|..(r + s), g t = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ ?_,
      intervalIntegral.integral_zero]
    rw [uIcc_of_le (by linarith)] at hs
    rw [abs_of_nonneg (by linarith [hs.2]),
      intervalIntegral_mul_expKernel3D_zero_of_ge α (by linarith [hs.2]) (by linarith [hs.1]),
      mul_zero]
  rw [hhead, zero_add]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le (by linarith)] at hs
  have htail : ∫ t in (r - s)..(r + s), g t = ∫ t in (r - s)..(1 / 2), g t := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_mul_expKernel3D α (r - s) (1 / 2))
      (intervalIntegrable_mul_expKernel3D α (1 / 2) (r + s)),
      intervalIntegral_mul_expKernel3D_zero_of_ge α le_rfl (by linarith [hs.1]), add_zero]
  rw [abs_of_nonneg (by linarith [hs.2]), htail, ← intervalIntegral.integral_const_mul]

/-- Exact outer vanishing of `A_3 G_{3, ω_α}(x)` for `1 ≤ ‖x‖`. -/
theorem negLaplacian_deformedGreen_expKernel3D_outer (α : ℝ)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : 1 ≤ ‖x‖) :
    negLaplacian (deformedGreen 3 (expKernel3D α)) x = 0 := by
  rw [expKernel3D_eq_fun α]
  exact negLaplacian_deformedGreen_of_one_le (n := 3) (by decide) cond3D
    (isNormalizedRadialWeight_expKernel3D α) (memLp_expKernel3D_weight α) hx

/-- Exact origin value of `A_3 G_{3, ω_α}(0) = ψ_α`. -/
theorem negLaplacian_deformedGreen_expKernel3D_zero (α : ℝ) :
    negLaplacian (deformedGreen 3 (expKernel3D α)) 0 = psi3D α := by
  rw [expKernel3D_eq_fun α,
    negLaplacian_deformedGreen_zero (n := 3) (by decide) cond3D
      (isNormalizedRadialWeight_expKernel3D α) (memLp_expKernel3D_weight α),
    ← l2_sq_expKernel3D α]
  congr 1
  refine setIntegral_congr_fun measurableSet_radialDomain fun s hs ↦ ?_
  obtain ⟨hs0, _⟩ := mem_radialDomain.mp hs
  rw [expKernel3D_of_mem hs, kroneckerOne_of_ne_one (by decide)]
  simp only [sub_zero, sub_self, Real.rpow_zero, one_mul]
  field_simp [hs0.ne', Real.pi_pos.ne']

/-- Exact origin value `G_{3, ω_α}(0) = φ_α`. -/
theorem deformedGreenRadial_expKernel3D_zero (α : ℝ) :
    deformedGreenRadial 3 (expKernel3D α) 0 = phi3D α := by
  rw [expKernel3D_eq_fun α,
    deformedGreenRadial_zero_eq_greenZeroVal2 (n := 3) (by decide) (Or.inl (by norm_num))
      (isNormalizedRadialWeight_expKernel3D α),
    ← expKernel3D_eq_fun α, greenZeroVal2_expKernel3D α]

private lemma eq_of_hasDerivAt_zero_on_Ioo {F : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn F (Icc a b)) (hderiv : ∀ x ∈ Ioo a b, HasDerivAt F 0 x) :
    F a = F b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rfl
  · obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope F hlt hcont
      (fun x hx ↦ (hderiv x hx).differentiableAt.differentiableWithinAt)
    rw [(hderiv c hc).deriv] at hslope
    have hnum := (div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr hlt.ne')
    linarith

private lemma contDiffOn_R1_3D (α : ℝ) : ContDiffOn ℝ 2 (r1ThreeD α) (Ioi 0) := by
  have hfun : r1ThreeD α = fun r ↦ 1 + (2 * (rho3D α) ^ 2 / α ^ 2) *
      (Real.exp α / 2 * (1 - r)
        + Real.exp α / α ^ 2 * (2 - 2 * Real.exp (-α / 2) - (1 - Real.exp (-α * r)) / r)
        - 2 / α ^ 2 * (2 - 2 * Real.exp (α / 2) - (1 - Real.exp (α * r)) / r)
        - 1 / α * (Real.exp (α / 2) - Real.exp (α * r))
        + (3 + α) / α ^ 2 * (-1 - Real.exp α + 2 * Real.exp (α / 2))
        + 1 / α * (Real.exp α - Real.exp (α / 2))
        - 1 / α ^ 2 * (Real.exp α - Real.exp (α / 2) * (2 * α - 4) - α - 5)) :=
    funext (R1_3D_def α)
  rw [hfun]
  have hr : ∀ r ∈ Ioi (0 : ℝ), r ≠ 0 := fun _ h ↦ (mem_Ioi.mp h).ne'
  fun_prop (disch := assumption)

private lemma contDiffOn_R2_3D (α : ℝ) : ContDiffOn ℝ 2 (r2ThreeD α) (Ioi 0) := by
  have hfun : r2ThreeD α = fun r ↦ 1 + (2 * (rho3D α) ^ 2 / α ^ 2) *
      (Real.exp α / 2 * (1 - r)
        + (3 + α) / α ^ 2 * (1 - Real.exp α - (1 - Real.exp (α * r)) / r)
        + 1 / α * (Real.exp α - Real.exp (α * r))
        + (1 - r⁻¹) / α ^ 2 * (Real.exp α - Real.exp (α / 2) * (2 * α - 4) - α - 5)) :=
    funext (R2_3D_def α)
  rw [hfun]
  have hr : ∀ r ∈ Ioi (0 : ℝ), r ≠ 0 := fun _ h ↦ (mem_Ioi.mp h).ne'
  fun_prop (disch := assumption)

private lemma radial_ode_step {u R : ℝ → ℝ} {a b : ℝ} (ha : 0 < a)
    (hu_c2 : ContDiff ℝ 2 u) (hR_c2 : ContDiffOn ℝ 2 R (Ioi 0))
    (hode : ∀ s ∈ Ioo a b,
      deriv (fun t ↦ t ^ 2 * deriv u t) s = (4 * Real.pi)⁻¹ * deriv (fun t ↦ t ^ 2 * deriv R t) s)
    (hval_b : u b = (4 * Real.pi)⁻¹ * R b)
    (hder_b : deriv u b = (4 * Real.pi)⁻¹ * deriv R b) :
    (∀ s ∈ Icc a b, u s = (4 * Real.pi)⁻¹ * R s) ∧
      (∀ s ∈ Icc a b, deriv u s = (4 * Real.pi)⁻¹ * deriv R s) := by
  have hu'_c1 : ContDiff ℝ 1 (deriv u) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((1 : ℕ) + 1) u from hu_c2)).2.2
  have hR'_c1 : ContDiffOn ℝ 1 (deriv R) (Ioi 0) :=
    hR_c2.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hF_zero : ∀ s ∈ Icc a b, s ^ 2 * (deriv u s - (4 * Real.pi)⁻¹ * deriv R s) = 0 := by
    intro s hs
    have hcont : ContinuousOn (fun t ↦ t ^ 2 * (deriv u t - (4 * Real.pi)⁻¹ * deriv R t))
        (Icc s b) :=
      (continuousOn_id.pow 2).mul (hu'_c1.continuous.continuousOn.sub
        (continuousOn_const.mul (hR'_c1.continuousOn.mono fun t ht ↦
          lt_of_lt_of_le ha (hs.1.trans ht.1))))
    have hder0 : ∀ t ∈ Ioo s b,
        HasDerivAt (fun x ↦ x ^ 2 * (deriv u x - (4 * Real.pi)⁻¹ * deriv R x)) 0 t := by
      intro t ht
      have ht0 : 0 < t := lt_of_lt_of_le ha (hs.1.trans ht.1.le)
      have hdu : DifferentiableAt ℝ (fun x ↦ x ^ 2 * deriv u x) t :=
        (differentiableAt_id.pow 2).mul (hu'_c1.differentiable (by decide) t)
      have hdR : DifferentiableAt ℝ (fun x ↦ x ^ 2 * deriv R x) t :=
        (differentiableAt_id.pow 2).mul
          ((hR'_c1.differentiableOn (by decide) t ht0).differentiableAt (isOpen_Ioi.mem_nhds ht0))
      have hsub := hdu.hasDerivAt.sub (hdR.hasDerivAt.const_mul (4 * Real.pi)⁻¹)
      have heq_fn : (fun x ↦ x ^ 2 * (deriv u x - (4 * Real.pi)⁻¹ * deriv R x)) =
          (fun x ↦ x ^ 2 * deriv u x) - fun x ↦ (4 * Real.pi)⁻¹ * (x ^ 2 * deriv R x) := by
        ext x; simp only [Pi.sub_apply]; ring
      rw [heq_fn]
      exact hsub.congr_deriv (sub_eq_zero.mpr (hode t ⟨lt_of_le_of_lt hs.1 ht.1, ht.2⟩))
    have heq := eq_of_hasDerivAt_zero_on_Ioo hs.2 hcont hder0
    rw [heq, hder_b, sub_self, mul_zero]
  have hder_eq : ∀ s ∈ Icc a b, deriv u s = (4 * Real.pi)⁻¹ * deriv R s := fun s hs ↦ by
    have hs0 : 0 < s := lt_of_lt_of_le ha hs.1
    have h0 := (mul_eq_zero.mp (hF_zero s hs)).resolve_left (pow_ne_zero 2 hs0.ne')
    linarith
  refine ⟨fun s hs ↦ ?_, hder_eq⟩
  have hcont : ContinuousOn (fun t ↦ u t - (4 * Real.pi)⁻¹ * R t) (Icc s b) :=
    hu_c2.continuous.continuousOn.sub
      (continuousOn_const.mul (hR_c2.continuousOn.mono fun t ht ↦
        lt_of_lt_of_le ha (hs.1.trans ht.1)))
  have hder0 : ∀ t ∈ Ioo s b, HasDerivAt (fun x ↦ u x - (4 * Real.pi)⁻¹ * R x) 0 t := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le ha (hs.1.trans ht.1.le)
    have hdu : HasDerivAt u (deriv u t) t := (hu_c2.differentiable (by decide) t).hasDerivAt
    have hdR : HasDerivAt R (deriv R t) t :=
      ((hR_c2.differentiableOn (by decide) t ht0).differentiableAt
        (isOpen_Ioi.mem_nhds ht0)).hasDerivAt
    have hsub := hdu.sub (hdR.const_mul (4 * Real.pi)⁻¹)
    have heq_fn : (fun x ↦ u x - (4 * Real.pi)⁻¹ * R x) =
        u - fun x ↦ (4 * Real.pi)⁻¹ * R x := rfl
    rw [heq_fn]
    exact hsub.congr_deriv (sub_eq_zero.mpr (hder_eq t ⟨hs.1.trans ht.1.le, ht.2.le⟩))
  have heq := eq_of_hasDerivAt_zero_on_Ioo hs.2 hcont hder0
  linarith

/-- Closed-form radial identity for `G_{3, ω_α}(r)` (`α ≠ 0`, `r > 0`, lines 576–613):
`deformedGreenRadial 3 (expKernel3D α) r = g3ExpClosedForm α r`. -/
theorem deformedGreenRadial_expKernel3D_eq {α : ℝ} (hα : α ≠ 0) {r : ℝ} (hr : 0 < r) :
    deformedGreenRadial 3 (expKernel3D α) r = g3ExpClosedForm α r := by
  set u := deformedGreenRadial 3 (expKernel3D α)
  have hu_ge : ∀ s ≥ (1 : ℝ), u s = (4 * Real.pi * s)⁻¹ := fun s hs ↦ by
    dsimp only [u]
    rw [expKernel3D_eq_fun α,
      deformedGreenRadial_eq_fundamentalSolution_of_one_le (n := 3) (by decide)
        (Or.inl (by norm_num)) (isNormalizedRadialWeight_expKernel3D α) hs,
      fundamentalSolution_three (lt_of_lt_of_le zero_lt_one hs)]
  by_cases hr1 : 1 ≤ r
  · rw [hu_ge r hr1, G3_exp_closedForm_def,
      ite_eq_right_iff.mpr fun h ↦ absurd (lt_of_lt_of_le h (by norm_num : (1 / 2 : ℝ) ≤ 1))
        (not_lt.mpr hr1)]
    rcases eq_or_lt_of_le hr1 with rfl | hgt
    · rw [ite_eq_left_iff.mpr fun h ↦ (h le_rfl).elim, R2_3D_one α, mul_one, mul_one]
    · rw [ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hgt h).elim]
      field_simp [Real.pi_pos.ne', hr.ne']
  push Not at hr1
  have hu_c2 : ContDiff ℝ 2 u := by
    dsimp only [u]; rw [expKernel3D_eq_fun α]
    exact contDiff_deformedGreenRadial_two (n := 3) (by decide) cond3D
      (isNormalizedRadialWeight_expKernel3D α) (memLp_expKernel3D_weight α)
  have hu'_c1 : ContDiff ℝ 1 (deriv u) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((1 : ℕ) + 1) u from hu_c2)).2.2
  have hu_rad_lap : ∀ s > (0 : ℝ),
      deriv (fun t ↦ t ^ 2 * deriv u t) s =
        -(s ^ 2 * negLaplacian (deformedGreen 3 (expKernel3D α))
          (s • firstBasisVec 3 (by decide))) := by
    intro s hs
    have hprod : HasDerivAt (fun t ↦ t ^ 2 * deriv u t)
        (2 * s * deriv u s + s ^ 2 * deriv (deriv u) s) s := by
      have h1 := (hasDerivAt_pow 2 s).mul ((hu'_c1.differentiable (by decide) s).hasDerivAt)
      exact h1.congr_deriv (by ring)
    rw [hprod.deriv]
    set x : EuclideanSpace ℝ (Fin 3) := s • firstBasisVec 3 (by decide)
    have hx_norm : ‖x‖ = s := by
      rw [norm_smul, norm_firstBasisVec, mul_one, Real.norm_of_nonneg hs.le]
    have hx_ne : x ≠ 0 := norm_pos_iff.mp (hx_norm.symm ▸ hs)
    have hG_eq : deformedGreen 3 (expKernel3D α) = fun y ↦ u ‖y‖ := by
      ext y; dsimp only [u]; rw [expKernel3D_eq_fun α]
      obtain ⟨hw_int, hw_nn, _⟩ :=
        isNormalizedRadialWeight_iff.mp (isNormalizedRadialWeight_expKernel3D α)
      exact deformedGreen_eq_radial (n := 3) (by decide) (Or.inl (by norm_num)) hw_int hw_nn y
    have hlap := (hu_c2.contDiffAt (x := ‖x‖)).laplacian_comp_norm hx_ne
    rw [finrank_euclideanSpace_fin, hx_norm] at hlap
    rw [negLaplacian_def, hG_eq, hlap]; field_simp [hs.ne']; ring
  have hmid : (∀ s ∈ Icc (1 / 2 : ℝ) 1, u s = (4 * Real.pi)⁻¹ * r2ThreeD α s) ∧
      (∀ s ∈ Icc (1 / 2 : ℝ) 1, deriv u s = (4 * Real.pi)⁻¹ * deriv (r2ThreeD α) s) := by
    refine radial_ode_step (by norm_num) hu_c2 (contDiffOn_R2_3D α) ?_ ?_ ?_
    · intro s hs
      have hs0 : 0 < s := by linarith [hs.1]
      have hx_norm : ‖s • firstBasisVec 3 (by decide)‖ = s := by
        rw [norm_smul, norm_firstBasisVec, mul_one, Real.norm_of_nonneg hs0.le]
      rw [hu_rad_lap s hs0, negLaplacian_deformedGreen_expKernel3D_middle α
        (hx_norm.symm ▸ hs.1.le) (hx_norm.symm ▸ hs.2.le), hx_norm]
      have hode := radialLaplacian_R2_3D hα hs0
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hs0.le,
        Real.rpow_natCast] at hode
      have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs0.ne'
      have hR2 : deriv (fun t ↦ t ^ 2 * deriv (r2ThreeD α) t) s =
          -(s ^ 2 * lapR2ThreeD α s) := by
        have := congrArg (fun z ↦ -(s ^ 2) * z) hode
        field_simp [hs2] at this; linarith
      rw [hR2]; ring
    · rw [hu_ge 1 le_rfl, R2_3D_one α, mul_one, mul_one]
    · dsimp only [u]; rw [expKernel3D_eq_fun α,
        deriv_deformedGreenRadial_of_one_le (n := 3) (by decide) cond3D
          (isNormalizedRadialWeight_expKernel3D α) le_rfl,
        sphereArea_three, deriv_R2_3D_one hα]
      simp [div_eq_mul_inv]
  by_cases hr2 : r < 1 / 2
  · have hin := radial_ode_step hr hu_c2 (contDiffOn_R1_3D α)
      (fun s hs ↦ by
        have hs0 : 0 < s := lt_trans hr hs.1
        have hx_norm : ‖s • firstBasisVec 3 (by decide)‖ = s := by
          rw [norm_smul, norm_firstBasisVec, mul_one, Real.norm_of_nonneg hs0.le]
        rw [hu_rad_lap s hs0, negLaplacian_deformedGreen_expKernel3D_inner α
          (hx_norm.symm ▸ hs0) (hx_norm.symm ▸ hs.2), hx_norm]
        have hode := radialLaplacian_R1_3D hα hs0
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hs0.le,
          Real.rpow_natCast] at hode
        have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs0.ne'
        have hR1 : deriv (fun t ↦ t ^ 2 * deriv (r1ThreeD α) t) s =
            -(s ^ 2 * lapR1ThreeD α s) := by
          have := congrArg (fun z ↦ -(s ^ 2) * z) hode
          field_simp [hs2] at this; linarith
        rw [hR1]; ring)
      (by rw [hmid.1 (1 / 2) ⟨le_rfl, by norm_num⟩, R1_3D_half_eq_R2_3D_half hα])
      (by rw [hmid.2 (1 / 2) ⟨le_rfl, by norm_num⟩, deriv_R1_3D_half_eq_deriv_R2_3D_half hα])
    rw [G3_exp_closedForm_def, ite_eq_left_iff.mpr fun h ↦ (h hr2).elim]
    exact hin.1 r ⟨le_rfl, hr2.le⟩
  · push Not at hr2
    rw [G3_exp_closedForm_def, ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr hr2 h).elim,
      ite_eq_left_iff.mpr fun h ↦ (h hr1.le).elim]
    exact hmid.1 r ⟨hr2, hr1.le⟩

/-! ### Part 2: Compiling Counterexamples for `README.md#formalization-notes` -/

/-- Counterexample to the printed scaling factor `Λ^{2 - n}` in Eq. (4) (`35-eng.tex`,
line 123, `arXiv:2603.28235v1`): at `n = 3`, `r = 1`, `Λ = 2`, `G_3(1/2) ≠ 2^{2 - 3} G_3(1)`. -/
theorem erratum_eq_35_06_counterexample :
    fundamentalSolution 3 (1 / 2) ≠ (2 : ℝ) ^ (2 - (3 : ℝ)) * fundamentalSolution 3 1 := by
  rw [fundamentalSolution_three (by norm_num), fundamentalSolution_three one_pos,
    show (2 : ℝ) - 3 = -1 by norm_num, Real.rpow_neg_one]
  intro h
  have : (4 * Real.pi * (1 / 2 : ℝ))⁻¹ = (2 * (4 * Real.pi * 1))⁻¹ := by
    simpa [mul_inv_rev, mul_comm, mul_left_comm, mul_assoc] using h
  have := inv_injective this
  linarith [Real.pi_pos]

/-- Counterexample to the printed formula `g_1(r, s, t) = (r - t - s) / 2` (`35-eng.tex`,
line 181, `arXiv:2603.28235v1`): at `r = s = t = 1`, `k_1(1, 1, 1) ≠ G_1(2) + (1 - 1 - 1)/2`. -/
theorem erratum_g1_counterexample :
    sphereKernel 1 1 1 1 ≠ fundamentalSolution 1 (1 + 1) + ((1 : ℝ) - 1 - 1) / 2 := by
  rw [sphereKernel_one_eq zero_le_one zero_le_one zero_le_one]
  norm_num

/-- Counterexample to the printed monotonicity claim `∂_r k_n(r, s, t)` non-increasing in `r`
in Theorem 1 Property 3 (`35-eng.tex`, line 197, `arXiv:2603.28235v1`): at `n = 3`, `s = t = 1/2`,
`∂_r k_3(2, 1/2, 1/2) < ∂_r k_3(3, 1/2, 1/2)`. -/
theorem erratum_thm1_prop3_monotone_counterexample :
    deriv (fun r ↦ sphereKernel 3 r (1 / 2) (1 / 2)) 2 <
      deriv (fun r ↦ sphereKernel 3 r (1 / 2) (1 / 2)) 3 := by
  have hd : ∀ r > (1 : ℝ), deriv (fun u ↦ sphereKernel 3 u (1 / 2) (1 / 2)) r =
      -(r ^ (1 - (3 : ℝ)) / sphereArea 3) := fun r hr ↦ by
    have hev : (fun u ↦ sphereKernel 3 u (1 / 2) (1 / 2)) =ᶠ[𝓝 r] fundamentalSolution 3 := by
      filter_upwards [isOpen_Ioi.mem_nhds hr] with u hu
      have hu1 : (1 : ℝ) < u := mem_Ioi.mp hu
      rw [sphereKernel_half_half_piecewise (by decide) (by linarith),
        ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hu1 h).elim]
    exact ((hasDerivAt_fundamentalSolution (n := 3) (by decide) (by linarith)).congr_of_eventuallyEq
      hev).deriv
  rw [hd 2 (by norm_num), hd 3 (by norm_num), sphereArea_three]
  rw [show (1 : ℝ) - 3 = -((2 : ℕ) : ℝ) by norm_num,
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3),
    Real.rpow_natCast, Real.rpow_natCast]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hlt : ((3 : ℝ) ^ 2)⁻¹ / (4 * Real.pi) < ((2 : ℝ) ^ 2)⁻¹ / (4 * Real.pi) :=
    div_lt_div_of_pos_right (inv_strictAnti₀ (by norm_num) (by norm_num)) (by positivity)
  linarith

/-- Counterexample to the printed claim `∂_r k_n(0, s, t) = 0` when `s = t > 0` in Theorem 1
Property 3 (`35-eng.tex`, line 199, `arXiv:2603.28235v1`): at `n = 3`, `s = t = 1/2`, the right
derivative at `0` equals `-1 / (4 π) < 0`. -/
theorem erratum_thm1_prop3_zero_self_counterexample :
    HasDerivWithinAt (fun r ↦ sphereKernel 3 r (1 / 2) (1 / 2))
      (-(1 / (4 * Real.pi))) (Ici 0) 0 ∧ -(1 / (4 * Real.pi)) < 0 := by
  have h := hasDerivWithinAt_sphereKernel_zero_self (n := 3) (by decide)
    (t := (1 / 2 : ℝ)) (by norm_num)
  have hval : -(sphereArea (3 - 1) /
      ((((3 : ℕ) : ℝ) - 1) * (sphereArea 3) ^ 2 * (1 / 2) ^ (3 - 1))) =
      -(1 / (4 * Real.pi)) := by
    simp only [show (3 : ℕ) - 1 = 2 by decide, sphereArea_two, sphereArea_three, Nat.cast_ofNat]
    field_simp [Real.pi_pos.ne']; ring
  rw [hval] at h
  exact ⟨h, neg_lt_zero.mpr (div_pos one_pos (by positivity))⟩

/-- Counterexample to continuity of `∂_r k_n(·, s, t)` on `ℝ_+` for boundary-axis pairs
`(s, t) ∈ ℝ_+^2 \ {(0, 0)}` in Theorem 1 Property 3 (`35-eng.tex`, line 197, `arXiv:2603.28235v1`):
at `n = 3`, `(s, t) = (0, 1)`, `∂_r k_3(r, 0, 1)` has left limit `0` and right limit
`-1 / (4 π) ≠ 0` at `r = 1`. -/
theorem erratum_thm1_prop3_axis_jump_counterexample :
    (0, (1 : ℝ)) ∈ nonnegPairDomain ∧
      Tendsto (fun r ↦ deriv (fun u ↦ sphereKernel 3 u 0 1) r) (𝓝[<] 1) (𝓝 0) ∧
      Tendsto (fun r ↦ deriv (fun u ↦ sphereKernel 3 u 0 1) r) (𝓝[>] 1)
        (𝓝 (-(1 / (4 * Real.pi)))) ∧
      (0 : ℝ) ≠ -(1 / (4 * Real.pi)) := by
  refine ⟨mem_nonnegPairDomain.mpr ⟨le_rfl, zero_le_one, Or.inr one_ne_zero⟩, ?_, ?_, ?_⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with r hr
    exact (deriv_sphereKernel_eq_zero_of_lt (by decide) le_rfl zero_le_one hr.1.le
      (by simpa using hr.2)).symm
  · have hcont : ContinuousAt (fun r : ℝ ↦ -(r ^ (1 - (3 : ℝ)) / sphereArea 3)) 1 :=
      ((continuousAt_id.rpow_const (Or.inl one_ne_zero)).div_const _).neg
    have hval : -((1 : ℝ) ^ (1 - (3 : ℝ)) / sphereArea 3) = -(1 / (4 * Real.pi)) := by
      rw [Real.one_rpow, sphereArea_three]
    refine (hval ▸ hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr1 : (1 : ℝ) < r := mem_Ioi.mp hr
    have heq : (fun u ↦ sphereKernel 3 u 0 1) =ᶠ[𝓝 r] fundamentalSolution 3 := by
      filter_upwards [isOpen_Ioi.mem_nhds hr1] with u hu
      exact sphereKernel_eq_of_add_lt (by decide) le_rfl zero_le_one (by linarith [mem_Ioi.mp hu])
    exact ((hasDerivAt_fundamentalSolution (n := 3) (by decide) (by linarith)).congr_of_eventuallyEq
      heq).deriv.symm
  · exact (neg_lt_zero.mpr (div_pos one_pos (by positivity))).ne'

/-- Counterexample to the printed claim of continuity on `ℝ_3` in Theorem 1 Property 4 at
`(0, t, t)` (`35-eng.tex`, line 205, `arXiv:2603.28235v1`): at `n = 4`, `s = t = 1/2`,
`sphereKernelLapExpr 4 r (1/2) (1/2) → +∞` as `r → 0⁺`. -/
theorem erratum_thm1_prop4_continuity_self_counterexample :
    Tendsto (fun r ↦ sphereKernelLapExpr 4 r (1 / 2) (1 / 2)) (𝓝[>] 0) atTop :=
  tendsto_sphereKernelLapExpr_self_zero (n := 4) (by decide) (by norm_num)

/-- Counterexample to the printed claim of continuity on `ℝ_3` in Theorem 1 Property 4 at the
boundary-axis point `(1/2, 0, 1/2)` (`35-eng.tex`, line 205, `arXiv:2603.28235v1`): at `n = 4`,
`sphereKernelLapExpr 4 (1/2) s (1/2) → +∞` as `s → 0⁺`. -/
theorem erratum_thm1_prop4_continuity_axis_counterexample :
    Tendsto (fun s ↦ sphereKernelLapExpr 4 (1 / 2) s (1 / 2)) (𝓝[>] 0) atTop :=
  (tendsto_sphereKernelLapExpr_self_zero (n := 4) (by decide) (by norm_num)).congr
    fun s ↦ sphereKernelLapExpr_symm_left 4 s (1 / 2) (1 / 2)

/-- Counterexample to the printed first-kind break-point claim for `n = 3` at `s = t > 0` in
Theorem 1 Property 4 (`35-eng.tex`, line 205, `arXiv:2603.28235v1`): at `n = 3`, `s = t = 1/2`,
`sphereKernelLapExpr 3 r (1/2) (1/2) → +∞` as `r → 0⁺` (second-kind blow-up). -/
theorem erratum_thm1_prop4_three_self_counterexample :
    Tendsto (fun r ↦ sphereKernelLapExpr 3 r (1 / 2) (1 / 2)) (𝓝[>] 0) atTop :=
  tendsto_sphereKernelLapExpr_self_zero (n := 3) (by decide) (by norm_num)

/-- Counterexample to the printed negative sign in Eq. (15) (`35-eng.tex`, line 210,
`arXiv:2603.28235v1`): at `n = 3`, `s = t = 1/2`, `‖x‖ = 1/2`, `A_3 k_3(‖x‖, 1/2, 1/2) = 1/π > 0`.
-/
theorem erratum_eq_35_26_sign_counterexample :
    0 < negLaplacian (fun y ↦ sphereDoubleAvg 3 y (1 / 2) (1 / 2))
      ((1 / 2 : ℝ) • firstBasisVec 3 (by decide)) := by
  have hnorm : ‖(1 / 2 : ℝ) • firstBasisVec 3 (by decide)‖ = 1 / 2 := by
    rw [norm_smul, norm_firstBasisVec, mul_one, Real.norm_of_nonneg (by norm_num)]
  exact negLaplacian_sphereDoubleAvg_pos_of_mem (n := 3) (by decide)
    (by norm_num) (by norm_num) (by rw [hnorm]; norm_num) (by rw [hnorm]; norm_num)

/-- Counterexample to the missing sphere-area prefactor `S_{n - 1}` in Eq. (20)
(`35-eng.tex`, line 244, `arXiv:2603.28235v1`): at `n = 3`, `ν = 1/2`, `w(s) = 2 / π`,
`A_3 G_{3, ω}(0) = 4 π * ∫_0^{1/2} (2/π)^2 ds ≠ ∫_0^{1/2} (2/π)^2 ds`. -/
theorem erratum_eq_35_e_10_missing_sphereArea_counterexample :
    IsNormalizedRadialWeight 3 (1 / 2) (fun _ ↦ 2 / Real.pi) ∧
      MemLp (fun _ : ℝ ↦ 2 / Real.pi) 2 (volume.restrict radialDomain) ∧
      negLaplacian (deformedGreen 3 (kernelOfWeight 3 (1 / 2) (fun _ ↦ 2 / Real.pi))) 0 ≠
        ∫ s in radialDomain,
          (s ^ ((1 / 2 : ℝ) - (1 - kroneckerOne 3) / 2) * (2 / Real.pi)) ^ 2 := by
  have hw_eq : (fun _ : ℝ ↦ 2 / Real.pi) = expWeight3D 0 := by
    ext _; dsimp only [expWeight3D]; rw [rho3D_zero, zero_mul, Real.exp_zero, mul_one]
    field_simp [Real.pi_pos.ne']; ring
  have hw_norm : IsNormalizedRadialWeight 3 (1 / 2) (fun _ ↦ 2 / Real.pi) :=
    hw_eq ▸ isNormalizedRadialWeight_expKernel3D 0
  have hw_mem : MemLp (fun _ : ℝ ↦ 2 / Real.pi) 2 (volume.restrict radialDomain) :=
    hw_eq ▸ memLp_expKernel3D_weight 0
  refine ⟨hw_norm, hw_mem, ?_⟩
  rw [negLaplacian_deformedGreen_zero (n := 3) (by decide) cond3D hw_norm hw_mem, sphereArea_three]
  have hint_pos : 0 < ∫ s in radialDomain,
      (s ^ ((1 / 2 : ℝ) - (1 - kroneckerOne 3) / 2) * (2 / Real.pi)) ^ 2 := by
    have hcongr : ∫ s in radialDomain,
          (s ^ ((1 / 2 : ℝ) - (1 - kroneckerOne 3) / 2) * (2 / Real.pi)) ^ 2 =
        ∫ _ in radialDomain, (2 / Real.pi) ^ 2 := by
      refine setIntegral_congr_fun measurableSet_radialDomain fun s _ ↦ ?_
      rw [kroneckerOne_of_ne_one (by decide)]
      simp only [sub_zero, sub_self, Real.rpow_zero, one_mul]
    rw [hcongr, setIntegral_const, radialDomain_eq_Ioo, Real.volume_real_Ioo_of_le (by norm_num),
      smul_eq_mul]
    positivity
  intro hEq
  have h4pi : 4 * Real.pi = 1 := by
    have hmul : (4 * Real.pi - 1) * ∫ s in radialDomain,
        (s ^ ((1 / 2 : ℝ) - (1 - kroneckerOne 3) / 2) * (2 / Real.pi)) ^ 2 = 0 := by linarith
    have := (mul_eq_zero.mp hmul).resolve_right hint_pos.ne'
    linarith
  linarith [Real.pi_gt_three]

/-- Counterexample to the missing `k^2` prefactor in the Section 4.1 shell origin formula
(`35-eng.tex`, line 512, `arXiv:2603.28235v1`): at `n = 1`, `k = 4`, the prefactor is `16 / S_0`
rather than `1 / S_0`. -/
theorem erratum_sec4_1_shell_zero_missing_k_sq_counterexample :
    deformedGreenRadial 1 (shellKernel 1 4) 0 ≠
      fundamentalSolution 1 (1 / 2) + (sphereArea 1)⁻¹ *
        ∫ s in ((1 / 2 : ℝ) - (4 : ℝ)⁻¹)..(1 / 2),
          s ^ (1 - (1 : ℝ)) * (s - 1 / 2 + (4 : ℝ)⁻¹) ^ 2 := by
  rw [deformedGreenRadial_shellKernel_zero_eq (n := 1) (k := 4) (by decide) (by decide)]
  have hint_pos : 0 < ∫ s in ((1 / 2 : ℝ) - (4 : ℝ)⁻¹)..(1 / 2),
      s ^ (1 - (1 : ℝ)) * (s - 1 / 2 + (4 : ℝ)⁻¹) ^ 2 := by
    have hcongr : ∫ s in ((1 / 2 : ℝ) - (4 : ℝ)⁻¹)..(1 / 2),
          s ^ (1 - (1 : ℝ)) * (s - 1 / 2 + (4 : ℝ)⁻¹) ^ 2 =
        ∫ s in ((1 / 4 : ℝ))..(1 / 2), (s - 1 / 4) ^ 2 := by
      rw [show (1 / 2 : ℝ) - (4 : ℝ)⁻¹ = 1 / 4 by norm_num]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [sub_self, Real.rpow_zero, one_mul]; ring
    rw [hcongr]
    have hcomp := intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u ^ 2) (1 / 4 : ℝ)
      (a := (1 / 4 : ℝ)) (b := 1 / 2)
    rw [hcomp, integral_pow]; norm_num
  intro hEq
  rw [sphereArea_one] at hEq
  have h1 : (((4 : ℝ) ^ 2 / 2) - (2 : ℝ)⁻¹) *
      ∫ s in ((1 / 2 : ℝ) - (4 : ℝ)⁻¹)..(1 / 2),
        s ^ (1 - (1 : ℝ)) * (s - 1 / 2 + (4 : ℝ)⁻¹) ^ 2 = 0 := by linarith
  have h2 := (mul_eq_zero.mp h1).resolve_right hint_pos.ne'
  norm_num at h2

/-- Counterexample to the printed `L²` norm (rather than squared `L²` norm) identification of
`ψ_α` in Section 4.2 (`35-eng.tex`, line 620, `arXiv:2603.28235v1`): at `α = 0`,
`ψ_0 = 8 / π ≠ √(8 / π) = ‖ω_0‖_{L²(ℝ³)}`. -/
theorem erratum_sec4_2_psi3D_l2_sq_counterexample :
    psi3D 0 ≠ √(∫ x : EuclideanSpace ℝ (Fin 3), (expKernel3D 0 ‖x‖) ^ 2) := by
  have hint : ∫ x : EuclideanSpace ℝ (Fin 3), (expKernel3D 0 ‖x‖) ^ 2 = psi3D 0 := by
    rw [expKernel3D_eq_fun 0,
      integral_sq_kernelOfWeight_norm (n := 3) (by decide) cond3D (memLp_expKernel3D_weight 0),
      ← l2_sq_expKernel3D 0]
    congr 1
    refine setIntegral_congr_fun measurableSet_radialDomain fun s hs ↦ ?_
    obtain ⟨hs0, _⟩ := mem_radialDomain.mp hs
    rw [expKernel3D_of_mem hs, kroneckerOne_of_ne_one (by decide)]
    simp only [sub_zero, sub_self, Real.rpow_zero, one_mul]
    field_simp [hs0.ne', Real.pi_pos.ne']
  rw [hint, psi3D_zero]
  intro h
  have hgt : (1 : ℝ) < 8 / Real.pi := by
    rw [one_lt_div Real.pi_pos]; linarith [Real.pi_lt_four]
  have hsq : (8 / Real.pi) ^ 2 = 8 / Real.pi := by
    calc (8 / Real.pi) ^ 2 = (√(8 / Real.pi)) ^ 2 := by rw [← h]
      _ = 8 / Real.pi := Real.sq_sqrt (by positivity)
  nlinarith

/-- Counterexample to the omitted `(2 π t)⁻¹` prefactor in the large-`α` asymptotic of `ω_α(t)`
in Section 4.2 (`35-eng.tex`, line 635, `arXiv:2603.28235v1`): at `t = 1/4`,
`ω_α(1/4) / (α e^{α (1/4 - 1/2)}) → 2 / π ≠ 1`. -/
theorem erratum_sec4_2_asymptotic_factor_counterexample :
    Tendsto (fun α ↦ expKernel3D α (1 / 4) / (α * Real.exp (α * (1 / 4 - 1 / 2))))
      atTop (𝓝 (2 / Real.pi)) ∧ 2 / Real.pi ≠ 1 := by
  refine ⟨?_, ?_⟩
  · have h := (tendsto_expKernel3D_asymptotic (t := (1 / 4 : ℝ)) (by norm_num)
      (by norm_num)).mul_const (2 / Real.pi)
    rw [one_mul] at h
    refine h.congr fun α ↦ ?_
    field_simp [Real.pi_pos.ne']; ring
  · intro h
    have : (2 : ℝ) = Real.pi := (div_eq_one_iff_eq Real.pi_pos.ne').mp h
    linarith [Real.pi_gt_three]

/-! ### Part 3: Joint Intended-Domain Non-Vacuity Checks -/

/-- Joint intended-domain non-vacuity for Theorem 1: at `n = 3`, `s = t = 1/2`,
`r = 1/2`, the double spherical average kernel is strictly positive, differentiable with negative
derivative, and has strictly positive negative Laplacian `1 / π`. -/
theorem nonvacuity_theorem_1 :
    0 < sphereKernel 3 (1 / 2) (1 / 2) (1 / 2) ∧
      deriv (fun r ↦ sphereKernel 3 r (1 / 2) (1 / 2)) (1 / 2) < 0 ∧
      negLaplacian (fun y ↦ sphereDoubleAvg 3 y (1 / 2) (1 / 2))
        ((1 / 2 : ℝ) • firstBasisVec 3 (by decide)) = (Real.pi)⁻¹ := by
  have hnorm : ‖(1 / 2 : ℝ) • firstBasisVec 3 (by decide)‖ = 1 / 2 := by
    rw [norm_smul, norm_firstBasisVec, mul_one, Real.norm_of_nonneg (by norm_num)]
  refine ⟨sphereKernel_pos (n := 3) (by decide)
      (mem_nonnegTripleDomain.mpr ⟨by norm_num, by norm_num, by norm_num, Or.inl (by norm_num)⟩),
    deriv_sphereKernel_neg_of_gt (n := 3) (by decide) (by norm_num) (by norm_num) (by norm_num),
    ?_⟩
  rw [negLaplacian_sphereDoubleAvg_eq_of_mem (n := 3) (by decide) (by norm_num) (by norm_num)
      (by rw [hnorm]; norm_num) (by rw [hnorm]; norm_num),
    hnorm, sphereKernelLapExpr_three_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  field_simp [Real.pi_pos.ne']; ring

/-- Joint intended-domain non-vacuity for Theorem 2 Points 1–4: for `n = 3`,
`ν = 1/2`, and the exponential weight `w(u) = ρ_1 e^u / (2 π)`, all hypotheses hold simultaneously
and `G_{3, ω_1}` is `C²`, equals `φ_1` at `0`, and satisfies `A_3 G_{3, ω_1}(0) = ψ_1`. -/
theorem nonvacuity_theorem_2 :
    let w : ℝ → ℝ := fun u ↦ rho3D 1 * Real.exp u / (2 * Real.pi)
    IsNormalizedRadialWeight 3 (1 / 2) w ∧
      MemLp w 2 (volume.restrict radialDomain) ∧
      ContDiff ℝ 2 (deformedGreenRadial 3 (kernelOfWeight 3 (1 / 2) w)) ∧
      deformedGreenRadial 3 (kernelOfWeight 3 (1 / 2) w) 0 = phi3D 1 ∧
      negLaplacian (deformedGreen 3 (kernelOfWeight 3 (1 / 2) w)) 0 = psi3D 1 := by
  have hw_eq : (fun u : ℝ ↦ rho3D 1 * Real.exp u / (2 * Real.pi)) = expWeight3D 1 := by
    ext u; simp [expWeight3D]
  dsimp only
  rw [hw_eq]
  refine ⟨isNormalizedRadialWeight_expKernel3D 1, memLp_expKernel3D_weight 1,
    contDiff_deformedGreenRadial_two (n := 3) (by decide) cond3D
      (isNormalizedRadialWeight_expKernel3D 1) (memLp_expKernel3D_weight 1), ?_, ?_⟩
  · rw [← expKernel3D_eq_fun 1]; exact deformedGreenRadial_expKernel3D_zero 1
  · rw [← expKernel3D_eq_fun 1]; exact negLaplacian_deformedGreen_expKernel3D_zero 1

/-- Joint intended-domain non-vacuity for Corollary 1: for `n = 3`, negative
exponent `ν = -2`, cutoff `ε = 1/4`, and `w(u) = u^3 * shellWeight 3 4 u`, all hypotheses of
Corollary 1 hold simultaneously and yield the origin bounds
`G_3(1/2) ≤ G_{3, ω}(0) ≤ G_3(1/4)`. -/
theorem nonvacuity_corollary_1 :
    let w : ℝ → ℝ := fun u ↦ u ^ (3 : ℝ) * shellWeight 3 4 u
    IsNormalizedRadialWeight 3 (-2) w ∧
      (∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) (1 / 4)), w t = 0) ∧
      fundamentalSolution 3 (1 / 2) ≤ deformedGreenRadial 3 (kernelOfWeight 3 (-2) w) 0 ∧
      deformedGreenRadial 3 (kernelOfWeight 3 (-2) w) 0 ≤ fundamentalSolution 3 (1 / 4) := by
  set w : ℝ → ℝ := fun u ↦ u ^ (3 : ℝ) * shellWeight 3 4 u
  have hker : ∀ t : ℝ, kernelOfWeight 3 (-2) w t = kernelOfWeight 3 1 (shellWeight 3 4) t := by
    intro t
    by_cases ht : t ∈ radialDomain
    · obtain ⟨ht0, _⟩ := mem_radialDomain.mp ht
      rw [kernelOfWeight_of_mem ht, kernelOfWeight_of_mem ht]
      dsimp only [w]
      rw [← mul_assoc, ← Real.rpow_add ht0]
      congr 2; ring
    · rw [kernelOfWeight_of_notMem ht, kernelOfWeight_of_notMem ht]
  obtain ⟨hsw_int, hsw_nn, hsw_norm⟩ :=
    isNormalizedRadialWeight_iff.mp (isNormalizedRadialWeight_shellWeight (n := 3) (k := 4)
      (by decide) (by decide))
  have hw_norm : IsNormalizedRadialWeight 3 (-2) w := by
    rw [isNormalizedRadialWeight_iff]
    refine ⟨?_, ?_, ?_⟩
    · have hmeas : AEStronglyMeasurable w (volume.restrict radialDomain) :=
        ((measurable_id.pow_const (3 : ℝ)).aestronglyMeasurable).mul hsw_int.aestronglyMeasurable
      refine hsw_int.norm.mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_radialDomain] with t ht
      obtain ⟨ht0, ht1⟩ := mem_radialDomain.mp ht
      dsimp only [w]
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg ht0.le _)]
      have hle : t ^ (3 : ℝ) ≤ 1 := Real.rpow_le_one ht0.le (by linarith) (by norm_num)
      nlinarith [abs_nonneg (shellWeight 3 4 t)]
    · filter_upwards [ae_restrict_mem measurableSet_radialDomain, hsw_nn] with t ht hnn
      exact mul_nonneg (Real.rpow_nonneg (mem_radialDomain.mp ht).1.le _) hnn
    · simpa only [hker] using hsw_norm
  have hsupp : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) (1 / 4)), w t = 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    dsimp only [w]
    rw [shellWeight_def, ite_eq_right_iff.mpr fun h ↦ by
      have : (1 / 2 : ℝ) - ((4 : ℕ) : ℝ)⁻¹ = 1 / 4 := by norm_num
      linarith [h.1, ht.2], mul_zero]
  have hbounds := cor_1_origin_bounds (n := 3) (by decide) (-2) hw_norm
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1 / 2) hsupp
  exact ⟨hw_norm, hsupp, hbounds.1, hbounds.2⟩

/-- Joint intended-domain non-vacuity for Lemma 1: at `j = 1`, there exist
explicit threshold `N > 1` and positive constants bounding all three parts and total `θ_1^α`, and
`θ_1^α → 0` as `α → +∞`. -/
theorem nonvacuity_lemma_1 :
    (∃ N > (1 : ℝ), ∃ Θ₁ > (0 : ℝ), ∃ Θ₂ > (0 : ℝ), ∃ Θ₃ > (0 : ℝ),
      ∀ α > N,
        |theta2DPart1 1 α| ≤ Θ₁ * Real.log α / α ∧
        |theta2DPart2 1 α| ≤ Θ₂ / √α ∧
        |theta2DPart3 1 α| ≤ Θ₃ * Real.log α / √α ∧
        |theta2D 1 α| ≤ (Θ₁ + Θ₂ + Θ₃) * Real.log α / √α) ∧
      Tendsto (theta2D 1) atTop (𝓝 0) :=
  ⟨lemma_1_theta_bounds 1 le_rfl, tendsto_theta2D_atTop le_rfl⟩

end Papers.arxiv_2603_28235
