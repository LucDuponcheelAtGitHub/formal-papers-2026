module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas R. Harvey, "What Neural Network
   Field Theory Can and Cannot Realise on a Computer", arXiv:2608.21523 (v2),
   https://arxiv.org/abs/2608.21523. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2608_21523.MomentumRepresentation
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

/-!
# Higher-Dimensional Reflection-Positivity No-Go Theorem and Consequences (Steps 3–5)

This module completes the proof of Theorem 2.1 (`\label{thm:main}`) in Appendix A
(`\label{app:proof}`, Steps 3–5) and formalizes Equation `(2.6)` (`\label{eq:floor}`) and
Section 3 (`\label{sec:Consequences}`, all four cells of Table 1 `\label{tab:grid}`) of
Thomas R. Harvey, *What Neural Network Field Theory Can and Cannot Realise on a Computer*
(`arXiv:2608.21523v2`).

## Main declarations

* `Papers.arxiv_2608_21523.integrable_abs_coord_mul_gaussianMomentumWeight`: finiteness of the
  smeared first Euclidean-energy moment `∫ |p₀| w(p_⊥) dν(p) < ∞` in `d = m + 1 ≥ 2`
  (Appendix A, Step 3, Equations `(A.5)`–`(A.9)`).
* `Papers.arxiv_2608_21523.gaussianSmearedTwoPointFn_deriv_zero`: zero derivative at the origin
  `k_w'(0) = 0` by dominated differentiation under the integral sign (Appendix A, Step 4).
* `Papers.arxiv_2608_21523.gaussianSmearedTwoPointFn_eq_const_of_reflectionPositive` and
  `Papers.arxiv_2608_21523.momentumMeasure_ae_coord_zero`: constancy of `k_w` on `ℝ` and
  concentration of `ν` on `{p₀ = 0}` (Appendix A, Step 4).
* `Papers.arxiv_2608_21523.twoPointFn_const_of_reflectionPositive` and
  `Papers.arxiv_2608_21523.ae_eq_of_reflectionPositive`: **Theorem 2.1 (`\label{thm:main}`)**,
  proving that in `d = m + 1 ≥ 2` every pointwise, Euclidean-invariant, mean-square-continuous,
  reflection-positive ensemble has constant two-point function and almost surely spatially
  constant sample paths (Appendix A, Step 5).
* `Papers.arxiv_2608_21523.nonconst_twoPoint_reflectionPositivity_fails`: **Equation `(2.6)`
  (`\label{eq:floor}`)**, showing strict negativity of the reflected two-point form and positive
  defect `δ(A) > 0` for any non-constant ensemble satisfying `(R1)`–`(R3)` in `d ≥ 2`.
* `Papers.arxiv_2608_21523.qft_finiteWidth_noGo`,
  `Papers.arxiv_2608_21523.qft_limit_pointwise_noGo`,
  `Papers.arxiv_2608_21523.eft_finiteWidth_scale_separation`, and
  `Papers.arxiv_2608_21523.eft_limit_truncation_control`: formalization of the four regimes in
  Section 3 (`\label{sec:Consequences}`, Table 1 `\label{tab:grid}`).

## Source correspondence

* Section 2 (`\label{sec:obs}`), Theorem 2.1 (`\label{thm:main}`), Equation `(2.6)`
  (`\label{eq:floor}`).
* Section 3 (`\label{sec:Consequences}`), Subsections 3.1–3.4 and Table 1 (`\label{tab:grid}`).
* Appendix A (`\label{app:proof}`), Steps 3–5 (`\label{eq:firstmoment}`–`\label{eq:I-small-r}`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ComplexConjugate Filter Metric Set
open scoped ENNReal Real RealInnerProductSpace Topology

namespace Papers.arxiv_2608_21523

section Step3

/-- An orthogonal reflection sending the `0`-th standard unit basis vector `e₀` to `u ∈ Sᵐ`. -/
private def alignZeroIsometry {m : ℕ}
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
  Submodule.reflection
    (ℝ ∙ (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ) -
      (u : EuclideanSpace ℝ (Fin (m + 1)))))ᗮ

private lemma alignZeroIsometry_apply_single_zero {m : ℕ}
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    alignZeroIsometry u (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)) =
      (u : EuclideanSpace ℝ (Fin (m + 1))) := by
  have hnorm : ‖EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)‖ =
      ‖(u : EuclideanSpace ℝ (Fin (m + 1)))‖ := by
    rw [PiLp.norm_single, Real.norm_of_nonneg zero_le_one, mem_sphere_zero_iff_norm.mp u.2]
  exact Submodule.reflection_sub hnorm

private lemma alignZeroIsometry_symm_apply_zero {m : ℕ}
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)
    (p : EuclideanSpace ℝ (Fin (m + 1))) :
    (alignZeroIsometry u).symm p 0 = ⟪(u : EuclideanSpace ℝ (Fin (m + 1))), p⟫ := by
  have h0 : (alignZeroIsometry u).symm p 0 =
      ⟪EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ), (alignZeroIsometry u).symm p⟫ := by
    simp [EuclideanSpace.inner_single_left]
  rw [h0, ← LinearIsometryEquiv.inner_map_eq_flip, alignZeroIsometry_apply_single_zero]

private lemma norm_sq_spatialPart_alignZeroIsometry_symm {m : ℕ}
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)
    (p : EuclideanSpace ℝ (Fin (m + 1))) :
    ‖spatialPart ((alignZeroIsometry u).symm p)‖ ^ 2 =
      ‖p‖ ^ 2 - ⟪(u : EuclideanSpace ℝ (Fin (m + 1))), p⟫ ^ 2 := by
  have htot : ‖(alignZeroIsometry u).symm p‖ ^ 2 =
      ((alignZeroIsometry u).symm p 0) ^ 2 + ‖spatialPart ((alignZeroIsometry u).symm p)‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Fin.sum_univ_succ,
      spatialPart_apply]
  rw [(alignZeroIsometry u).symm.norm_map p, alignZeroIsometry_symm_apply_zero] at htot
  linarith

/-- Rotated first-moment integrand `|⟪u, p⟫| πᵐ exp(-2π² (‖p‖² - ⟪u, p⟫²))` on `Sᵐ × ℝᵐ⁺¹`. -/
private def sphereAngularIntegrand (m : ℕ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)
    (p : EuclideanSpace ℝ (Fin (m + 1))) : ℝ :=
  |⟪(u : EuclideanSpace ℝ (Fin (m + 1))), p⟫| * Real.pi ^ (m : ℝ) *
    Real.exp (-2 * Real.pi ^ 2 * (‖p‖ ^ 2 - ⟪(u : EuclideanSpace ℝ (Fin (m + 1))), p⟫ ^ 2))

private lemma sphereAngularIntegrand_nonneg (m : ℕ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)
    (p : EuclideanSpace ℝ (Fin (m + 1))) :
    0 ≤ sphereAngularIntegrand m u p := by
  unfold sphereAngularIntegrand; positivity

private lemma continuous_uncurry_sphereAngularIntegrand (m : ℕ) :
    Continuous (Function.uncurry (sphereAngularIntegrand m)) := by
  unfold Function.uncurry sphereAngularIntegrand; fun_prop

private lemma spatialPart_eq_toLp {m : ℕ} (p : EuclideanSpace ℝ (Fin (m + 1))) :
    spatialPart p = WithLp.toLp 2 (fun i : Fin m => p i.succ) := rfl

private lemma gaussianMomentumWeight_eq_exp (m : ℕ) (q : EuclideanSpace ℝ (Fin m)) :
    gaussianMomentumWeight m q = Real.pi ^ (m : ℝ) * Real.exp (-2 * Real.pi ^ 2 * ‖q‖ ^ 2) := rfl

private lemma coord_mul_weight_alignZeroIsometry_symm {m : ℕ}
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)
    (p : EuclideanSpace ℝ (Fin (m + 1))) :
    |(alignZeroIsometry u).symm p 0| *
        gaussianMomentumWeight m (spatialPart ((alignZeroIsometry u).symm p)) =
      sphereAngularIntegrand m u p := by
  rw [gaussianMomentumWeight_eq_exp]
  unfold sphereAngularIntegrand
  rw [alignZeroIsometry_symm_apply_zero, norm_sq_spatialPart_alignZeroIsometry_symm]; ring

/-- Spherical average identity (`\label{eq:angular-average}`): integrating `sphereAngularIntegrand`
over `Sᵐ` yields the symmetric Beta integral over `(0, 1)`. -/
private lemma sphere_average_eq_beta_integral {m : ℕ} (hm : 1 ≤ m)
    (p : EuclideanSpace ℝ (Fin (m + 1))) :
    ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
        sphereAngularIntegrand m u p
        ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (m + 1)))) =
      (Real.pi ^ (m : ℝ) / ProbabilityTheory.beta ((m : ℝ) / 2) ((m : ℝ) / 2)) *
        ∫ x in Set.Ioo (0 : ℝ) 1,
          ‖p‖ * |2 * x - 1| * (x * (1 - x)) ^ ((m : ℝ) / 2 - 1) *
            Real.exp (-8 * Real.pi ^ 2 * ‖p‖ ^ 2 * x * (1 - x)) := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let a : ℝ := (m : ℝ) / 2
  have ha : 0 < a := by
    have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    dsimp only [a]; linarith
  have hd : 2 ≤ Module.finrank ℝ E := by rw [finrank_euclideanSpace_fin]; omega
  have hfin : ((Module.finrank ℝ E : ℝ) - 1) / 2 = a := by
    rw [finrank_euclideanSpace_fin]; dsimp only [a]; push_cast; ring
  let ψ : ℝ → ℝ := fun y =>
    |y| * Real.pi ^ (m : ℝ) * Real.exp (-2 * Real.pi ^ 2 * (‖p‖ ^ 2 - y ^ 2))
  have hψ_cont : Continuous ψ := by unfold ψ; fun_prop
  have hrew : ∀ u : Metric.sphere (0 : E) 1, sphereAngularIntegrand m u p = ψ ⟪p, (u : E)⟫ :=
    fun u => by simp only [sphereAngularIntegrand, ψ, real_inner_comm (u : E) p]
  simp_rw [hrew]
  have hinner_meas : Measurable (fun u : Metric.sphere (0 : E) 1 => ⟪p, (u : E)⟫) := by fun_prop
  have haff_meas : Measurable (fun x : ℝ => ‖p‖ * (-1 + 2 * x)) := by fun_prop
  rw [← integral_map hinner_meas.aemeasurable hψ_cont.aestronglyMeasurable,
    TauCeti.Probability.map_inner_uniformSphereMeasure hd p, hfin,
    integral_map haff_meas.aemeasurable hψ_cont.aestronglyMeasurable,
    TauCeti.Probability.integral_betaMeasure_eq_one_div_beta_smul ha ha]
  simp only [smul_eq_mul, one_div]
  rw [← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  have hpow : x ^ (a - 1) * (1 - x) ^ (a - 1) = (x * (1 - x)) ^ (a - 1) :=
    (Real.mul_rpow hx.1.le (sub_nonneg.mpr hx.2.le)).symm
  have habs : |‖p‖ * (-1 + 2 * x)| = ‖p‖ * |2 * x - 1| := by
    rw [abs_mul, abs_of_nonneg (norm_nonneg p), show (-1 : ℝ) + 2 * x = 2 * x - 1 by ring]
  have hexp : ‖p‖ ^ 2 - (‖p‖ * (-1 + 2 * x)) ^ 2 = 4 * ‖p‖ ^ 2 * x * (1 - x) := by ring
  have ha_eq : a = (m : ℝ) / 2 := rfl
  dsimp only [ψ]
  rw [habs, hexp, hpow, ha_eq]; ring

private lemma image_quad_Ioo {r : ℝ} (hr : 0 < r) (right : Bool) :
    (fun x : ℝ => r ^ 2 * x * (1 - x)) ''
        (if right then Set.Ioo (1 / 2 : ℝ) 1 else Set.Ioo (0 : ℝ) (1 / 2)) =
      Set.Ioo (0 : ℝ) (r ^ 2 / 4) := by
  ext u
  simp only [Set.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx01 : 0 < x ∧ x < 1 ∧ x ≠ 1 / 2 := by
      cases right <;> simp only [Bool.false_eq_true, ↓reduceIte, Set.mem_Ioo] at hx <;>
        exact ⟨by linarith, by linarith, by linarith⟩
    refine ⟨mul_pos (mul_pos (sq_pos_of_pos hr) hx01.1) (sub_pos.mpr hx01.2.1), ?_⟩
    have hsq : 0 < (x - 1 / 2) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hx01.2.2)
    nlinarith [sq_pos_of_pos hr]
  · rintro ⟨hu0, hu1⟩
    have hdisc_pos : 0 < 1 - 4 * u / r ^ 2 := by
      rw [sub_pos, div_lt_one (sq_pos_of_pos hr)]; linarith
    have hdisc_lt1 : 1 - 4 * u / r ^ 2 < 1 := by
      have : 0 < 4 * u / r ^ 2 := div_pos (by positivity) (sq_pos_of_pos hr); linarith
    let s := Real.sqrt (1 - 4 * u / r ^ 2)
    have hs0 : 0 < s := Real.sqrt_pos.mpr hdisc_pos
    have hs1 : s < 1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hdisc_pos.le hdisc_lt1
    have hssq : s ^ 2 = 1 - 4 * u / r ^ 2 := Real.sq_sqrt hdisc_pos.le
    cases right
    · refine ⟨(1 - s) / 2, ?_, ?_⟩
      · simp only [Bool.false_eq_true, ↓reduceIte, Set.mem_Ioo]; constructor <;> linarith
      · calc r ^ 2 * ((1 - s) / 2) * (1 - (1 - s) / 2) = r ^ 2 * (1 - s ^ 2) / 4 := by ring
          _ = r ^ 2 * (4 * u / r ^ 2) / 4 := by rw [hssq]; ring_nf
          _ = u := by field_simp [hr.ne']
    · refine ⟨(1 + s) / 2, ?_, ?_⟩
      · simp only [↓reduceIte, Set.mem_Ioo]; constructor <;> linarith
      · calc r ^ 2 * ((1 + s) / 2) * (1 - (1 + s) / 2) = r ^ 2 * (1 - s ^ 2) / 4 := by ring
          _ = r ^ 2 * (4 * u / r ^ 2) / 4 := by rw [hssq]; ring_nf
          _ = u := by field_simp [hr.ne']

private lemma hasDerivAt_quad_mul {r : ℝ} (x : ℝ) :
    HasDerivAt (fun t : ℝ => r ^ 2 * t * (1 - t)) (r ^ 2 * (1 - 2 * x)) x := by
  have h1 : HasDerivAt (fun t : ℝ => r ^ 2 * t) (r ^ 2 * 1) x :=
    (hasDerivAt_id x).const_mul (r ^ 2)
  have h2 : HasDerivAt (fun t : ℝ => 1 - t) (0 - 1) x :=
    (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
  convert h1.mul h2 using 1; ring

/-- Folding the Beta-weighted radial integrand over either half `(0, 1/2)` or `(1/2, 1)` onto
`(0, r²/4)` via `u = r² x (1 - x)`. -/
private lemma fold_half_beta_integral {m : ℕ} {r : ℝ} (hr0 : 0 < r) (right : Bool) :
    ∫ x in (if right then Set.Ioo (1 / 2 : ℝ) 1 else Set.Ioo (0 : ℝ) (1 / 2)),
        r * |2 * x - 1| * (x * (1 - x)) ^ ((m : ℝ) / 2 - 1) *
          Real.exp (-8 * Real.pi ^ 2 * r ^ 2 * x * (1 - x)) =
      ∫ u in Set.Ioo (0 : ℝ) (r ^ 2 / 4),
        r ^ (1 - (m : ℝ)) * (Real.exp (-8 * Real.pi ^ 2 * u) * u ^ ((m : ℝ) / 2 - 1)) := by
  let a : ℝ := (m : ℝ) / 2
  let S := if right then Set.Ioo (1 / 2 : ℝ) 1 else Set.Ioo (0 : ℝ) (1 / 2)
  have hS_meas : MeasurableSet S := by cases right <;> exact measurableSet_Ioo
  have hS_mem : ∀ x ∈ S, 0 < x ∧ x < 1 ∧ (if right then 1 / 2 < x else x < 1 / 2) := by
    intro x hx
    cases right <;> simp only [S, Bool.false_eq_true, ↓reduceIte, Set.mem_Ioo] at hx ⊢ <;>
      exact ⟨by linarith, by linarith, by linarith⟩
  rw [← image_quad_Ioo hr0 right,
    integral_image_eq_integral_abs_deriv_smul hS_meas
      (fun x _ => (hasDerivAt_quad_mul x).hasDerivWithinAt)
      (fun x hx y hy hxy => by
        have hfac : r ^ 2 * (x - y) * (1 - (x + y)) = 0 := by linear_combination hxy
        have hne1 : r ^ 2 ≠ 0 := (sq_pos_of_pos hr0).ne'
        have hne2 : 1 - (x + y) ≠ 0 := by
          have hx' := (hS_mem x hx).2.2; have hy' := (hS_mem y hy).2.2
          cases right <;> simp only [Bool.false_eq_true, ↓reduceIte] at hx' hy' <;> linarith
        rcases mul_eq_zero.mp hfac with h1 | h2
        · rcases mul_eq_zero.mp h1 with hr2 | hxy0
          · exact (hne1 hr2).elim
          · linarith
        · exact (hne2 h2).elim)]
  refine setIntegral_congr_fun hS_meas fun x hx => ?_
  obtain ⟨hx0, hx1, hside⟩ := hS_mem x hx
  have hrel : (r ^ 2 * x * (1 - x)) ^ (a - 1) = r ^ (2 * a - 2) * (x * (1 - x)) ^ (a - 1) := by
    rw [show r ^ 2 * x * (1 - x) = r ^ 2 * (x * (1 - x)) by ring,
      Real.mul_rpow (sq_nonneg r) (mul_nonneg hx0.le (sub_nonneg.mpr hx1.le)),
      ← Real.rpow_natCast r 2, ← Real.rpow_mul hr0.le]
    congr 1; push_cast; ring
  have hpow_r : r ^ (1 - (m : ℝ)) * r ^ (2 * a - 2) * r ^ 2 = r := by
    have hm2 : (2 : ℝ) * a = (m : ℝ) := by dsimp only [a]; ring
    rw [← Real.rpow_natCast r 2, ← Real.rpow_add hr0, ← Real.rpow_add hr0]
    have hexp : 1 - (m : ℝ) + (2 * a - 2) + (2 : ℕ) = 1 := by push_cast; linarith
    rw [hexp, Real.rpow_one]
  have habs_eq : |r ^ 2 * (1 - 2 * x)| = r ^ 2 * |2 * x - 1| := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg r), show (1 : ℝ) - 2 * x = -(2 * x - 1) by ring, abs_neg]
  simp only [smul_eq_mul, habs_eq]
  change r * |2 * x - 1| * (x * (1 - x)) ^ (a - 1) *
      Real.exp (-8 * Real.pi ^ 2 * r ^ 2 * x * (1 - x)) =
    r ^ 2 * |2 * x - 1| * (r ^ (1 - (m : ℝ)) *
      (Real.exp (-8 * Real.pi ^ 2 * (r ^ 2 * x * (1 - x))) *
        (r ^ 2 * x * (1 - x)) ^ (a - 1)))
  rw [hrel, show -8 * Real.pi ^ 2 * (r ^ 2 * x * (1 - x)) =
    -8 * Real.pi ^ 2 * r ^ 2 * x * (1 - x) by ring]
  calc r * |2 * x - 1| * (x * (1 - x)) ^ (a - 1) *
          Real.exp (-8 * Real.pi ^ 2 * r ^ 2 * x * (1 - x))
      = (r ^ (1 - (m : ℝ)) * r ^ (2 * a - 2) * r ^ 2) * |2 * x - 1| *
          (x * (1 - x)) ^ (a - 1) * Real.exp (-8 * Real.pi ^ 2 * r ^ 2 * x * (1 - x)) := by
        rw [hpow_r]
    _ = r ^ 2 * |2 * x - 1| * (r ^ (1 - (m : ℝ)) *
          (Real.exp (-8 * Real.pi ^ 2 * r ^ 2 * x * (1 - x)) *
            (r ^ (2 * a - 2) * (x * (1 - x)) ^ (a - 1)))) := by ring

/-- Uniform radial bound on the spherical average (`\label{eq:I-large-r}` and
`\label{eq:I-small-r}`). -/
private lemma radial_beta_integral_uniform_bound {m : ℕ} (hm : 1 ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 ≤ r →
      ∫ x in Set.Ioo (0 : ℝ) 1,
        r * |2 * x - 1| * (x * (1 - x)) ^ ((m : ℝ) / 2 - 1) *
          Real.exp (-8 * Real.pi ^ 2 * r ^ 2 * x * (1 - x)) ≤ C := by
  let a : ℝ := (m : ℝ) / 2
  have ha : 0 < a := by
    have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    dsimp only [a]; linarith
  let C₁ : ℝ := ProbabilityTheory.beta a a
  let C₂ : ℝ := 2 * ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * u ^ (a - 1)
  have hC₁ : 0 ≤ C₁ := (ProbabilityTheory.beta_pos ha ha).le
  have hC₂ : 0 ≤ C₂ := mul_nonneg zero_le_two
    (setIntegral_nonneg measurableSet_Ioi fun u hu =>
      mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (Set.mem_Ioi.mp hu).le _))
  refine ⟨max C₁ C₂, le_trans hC₁ (le_max_left _ _), fun r hr => ?_⟩
  let φ : ℝ → ℝ := fun x =>
    r * |2 * x - 1| * (x * (1 - x)) ^ (a - 1) *
      Real.exp (-8 * Real.pi ^ 2 * r ^ 2 * x * (1 - x))
  have hint_beta : IntegrableOn (fun x : ℝ => x ^ (a - 1) * (1 - x) ^ (a - 1))
      (Set.Ioo (0 : ℝ) 1) :=
    (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff).mpr ⟨ha, ha⟩
  have hφ_le_r : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      φ x ≤ r * (x ^ (a - 1) * (1 - x) ^ (a - 1)) := by
    intro x hx
    obtain ⟨hx0, hx1'⟩ := Set.mem_Ioo.mp hx
    have hx1 : 0 < 1 - x := sub_pos.mpr hx1'
    have habs : |2 * x - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hexp : Real.exp (-8 * Real.pi ^ 2 * r ^ 2 * x * (1 - x)) ≤ 1 := by
      rw [Real.exp_le_one_iff]; have : 0 ≤ 8 * Real.pi ^ 2 * r ^ 2 * x * (1 - x) := by positivity
      linarith
    have hrpow_nonneg : 0 ≤ x ^ (a - 1) * (1 - x) ^ (a - 1) :=
      mul_nonneg (Real.rpow_nonneg hx0.le _) (Real.rpow_nonneg hx1.le _)
    dsimp only [φ]
    rw [Real.mul_rpow hx0.le hx1.le]
    calc r * |2 * x - 1| * (x ^ (a - 1) * (1 - x) ^ (a - 1)) *
          Real.exp (-8 * Real.pi ^ 2 * r ^ 2 * x * (1 - x))
        ≤ r * 1 * (x ^ (a - 1) * (1 - x) ^ (a - 1)) * 1 := by gcongr
      _ = r * (x ^ (a - 1) * (1 - x) ^ (a - 1)) := by ring
  have hint_φ : IntegrableOn φ (Set.Ioo (0 : ℝ) 1) := by
    refine (hint_beta.const_mul r).mono' ?_ ?_
    · have h1 : ContinuousOn (fun x : ℝ => r * |2 * x - 1|) (Set.Ioo 0 1) := by fun_prop
      have h2 : ContinuousOn (fun x : ℝ => (x * (1 - x)) ^ (a - 1)) (Set.Ioo 0 1) :=
        (continuousOn_id.mul (continuousOn_const.sub continuousOn_id)).rpow_const
          fun x hx => Or.inl (mul_pos (Set.mem_Ioo.mp hx).1
            (sub_pos.mpr (Set.mem_Ioo.mp hx).2)).ne'
      have h3 : ContinuousOn
          (fun x : ℝ => Real.exp (-8 * Real.pi ^ 2 * r ^ 2 * x * (1 - x))) (Set.Ioo 0 1) := by
        fun_prop
      exact ((h1.mul h2).mul h3).aestronglyMeasurable measurableSet_Ioo
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      obtain ⟨hx0, hx1'⟩ := Set.mem_Ioo.mp hx
      rw [Real.norm_eq_abs, abs_of_nonneg (by
        dsimp only [φ]; exact mul_nonneg (mul_nonneg (mul_nonneg hr (abs_nonneg _))
          (Real.rpow_nonneg (mul_nonneg hx0.le (sub_nonneg.mpr hx1'.le)) _)) (Real.exp_pos _).le)]
      exact hφ_le_r x hx
  rcases le_or_gt r 1 with hr_small | hr_large
  · calc ∫ x in Set.Ioo (0 : ℝ) 1, φ x
        ≤ ∫ x in Set.Ioo (0 : ℝ) 1, x ^ (a - 1) * (1 - x) ^ (a - 1) := by
          refine setIntegral_mono_on hint_φ hint_beta measurableSet_Ioo fun x hx => ?_
          obtain ⟨hx0, hx1'⟩ := Set.mem_Ioo.mp hx
          have hrpow_nonneg : 0 ≤ x ^ (a - 1) * (1 - x) ^ (a - 1) :=
            mul_nonneg (Real.rpow_nonneg hx0.le _) (Real.rpow_nonneg (sub_nonneg.mpr hx1'.le) _)
          linarith [hφ_le_r x hx, mul_le_mul_of_nonneg_right hr_small hrpow_nonneg]
      _ = C₁ := by
          rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
            TauCeti.integral_rpow_mul_one_sub_rpow ha ha]
      _ ≤ max C₁ C₂ := le_max_left _ _
  · have hr0 : 0 < r := zero_lt_one.trans hr_large
    let ψ : ℝ → ℝ := fun u =>
      r ^ (1 - (m : ℝ)) * (Real.exp (-8 * Real.pi ^ 2 * u) * u ^ (a - 1))
    have hsplit : ∫ x in Set.Ioo (0 : ℝ) 1, φ x =
        (∫ x in Set.Ioo (0 : ℝ) (1 / 2), φ x) + (∫ x in Set.Ioo (1 / 2 : ℝ) 1, φ x) := by
      have hae : Set.Ioo (0 : ℝ) 1 =ᵐ[volume]
          Set.Ioo (0 : ℝ) (1 / 2) ∪ Set.Ioo (1 / 2 : ℝ) 1 := by
        have hdiff : Set.Ioo (0 : ℝ) 1 \ {1 / 2} =
            Set.Ioo (0 : ℝ) (1 / 2) ∪ Set.Ioo (1 / 2 : ℝ) 1 := by
          ext x; simp only [Set.mem_sdiff, Set.mem_Ioo, Set.mem_singleton_iff, Set.mem_union]
          constructor
          · rintro ⟨⟨h0, h1⟩, hne⟩
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · exact Or.inl ⟨h0, hlt⟩
            · exact Or.inr ⟨hgt, h1⟩
          · rintro (⟨h0, hlt⟩ | ⟨hgt, h1⟩)
            · exact ⟨⟨h0, by linarith⟩, by linarith⟩
            · exact ⟨⟨by linarith, h1⟩, by linarith⟩
        rw [← hdiff]
        exact (sdiff_ae_eq_self.mpr
          (measure_mono_null Set.inter_subset_right (measure_singleton (1 / 2 : ℝ)))).symm
      rw [setIntegral_congr_set hae, setIntegral_union _ measurableSet_Ioo
        (hint_φ.mono_set fun x hx =>
          ⟨(Set.mem_Ioo.mp hx).1, by linarith [(Set.mem_Ioo.mp hx).2]⟩)
        (hint_φ.mono_set fun x hx =>
          ⟨by linarith [(Set.mem_Ioo.mp hx).1], (Set.mem_Ioo.mp hx).2⟩)]
      rw [Set.disjoint_left]; intro x hx1 hx2; linarith [hx1.2, hx2.1]
    have hleft : ∫ x in Set.Ioo (0 : ℝ) (1 / 2), φ x =
        ∫ u in Set.Ioo (0 : ℝ) (r ^ 2 / 4), ψ u := by
      simpa [φ, ψ, a] using fold_half_beta_integral (m := m) hr0 false
    have hright : ∫ x in Set.Ioo (1 / 2 : ℝ) 1, φ x =
        ∫ u in Set.Ioo (0 : ℝ) (r ^ 2 / 4), ψ u := by
      simpa [φ, ψ, a] using fold_half_beta_integral (m := m) hr0 true
    have hint_gamma : IntegrableOn (fun u : ℝ => Real.exp (-u) * u ^ (a - 1))
        (Set.Ioi (0 : ℝ)) :=
      Real.GammaIntegral_convergent ha
    have hψ_nonneg : ∀ u ∈ Set.Ioi (0 : ℝ), 0 ≤ ψ u := fun u hu => by
      dsimp only [ψ]
      exact mul_nonneg (Real.rpow_nonneg hr0.le _)
        (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (Set.mem_Ioi.mp hu).le _))
    have hψ_le_gamma : ∀ u ∈ Set.Ioi (0 : ℝ), ψ u ≤ Real.exp (-u) * u ^ (a - 1) := by
      intro u hu
      have hu0 : 0 < u := Set.mem_Ioi.mp hu
      have hr_pow : r ^ (1 - (m : ℝ)) ≤ 1 := by
        have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        exact Real.rpow_le_one_of_one_le_of_nonpos hr_large.le (by linarith)
      have hexp_le : Real.exp (-8 * Real.pi ^ 2 * u) ≤ Real.exp (-u) := by
        rw [Real.exp_le_exp]; have hpi : 2 ≤ Real.pi := Real.two_le_pi
        have hpi_sq : 4 ≤ Real.pi ^ 2 := by nlinarith
        nlinarith
      dsimp only [ψ]
      calc r ^ (1 - (m : ℝ)) * (Real.exp (-8 * Real.pi ^ 2 * u) * u ^ (a - 1))
          ≤ 1 * (Real.exp (-8 * Real.pi ^ 2 * u) * u ^ (a - 1)) :=
            mul_le_mul_of_nonneg_right hr_pow
              (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hu0.le _))
        _ ≤ Real.exp (-u) * u ^ (a - 1) := by
            rw [one_mul]; exact mul_le_mul_of_nonneg_right hexp_le (Real.rpow_nonneg hu0.le _)
    have hint_ψ : IntegrableOn ψ (Set.Ioi (0 : ℝ)) := by
      refine hint_gamma.mono' ?_ ?_
      · have hcont : ContinuousOn ψ (Set.Ioi 0) := by
          unfold ψ
          exact (continuousOn_const.mul ((Real.continuous_exp.comp (by fun_prop)).continuousOn.mul
            (continuousOn_id.rpow_const fun u hu => Or.inl (ne_of_gt (Set.mem_Ioi.mp hu)))))
        exact hcont.aestronglyMeasurable measurableSet_Ioi
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        rw [Real.norm_eq_abs, abs_of_nonneg (hψ_nonneg u hu)]; exact hψ_le_gamma u hu
    have hsub_ioi : Set.Ioo (0 : ℝ) (r ^ 2 / 4) ⊆ Set.Ioi (0 : ℝ) := fun _ hu => hu.1
    have hbound_half : ∫ u in Set.Ioo (0 : ℝ) (r ^ 2 / 4), ψ u ≤
        ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * u ^ (a - 1) :=
      (setIntegral_mono_set hint_ψ
        ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ hψ_nonneg))
        (ae_of_all _ hsub_ioi)).trans
        (setIntegral_mono_on hint_ψ hint_gamma measurableSet_Ioi hψ_le_gamma)
    calc ∫ x in Set.Ioo (0 : ℝ) 1, φ x
        = (∫ u in Set.Ioo (0 : ℝ) (r ^ 2 / 4), ψ u) +
            (∫ u in Set.Ioo (0 : ℝ) (r ^ 2 / 4), ψ u) := by rw [hsplit, hleft, hright]
      _ ≤ C₂ := by dsimp only [C₂]; linarith
      _ ≤ max C₁ C₂ := le_max_right _ _

/-- **First-moment integrability (`\label{eq:firstmoment}`):** In dimension `d = m + 1 ≥ 2`, the
smeared Euclidean-energy first moment `∫ |p₀| w(p_⊥) dν(p)` is finite. -/
theorem integrable_abs_coord_mul_gaussianMomentumWeight {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (hm : 1 ≤ m) {μ : Measure Ω} {f : Ω → EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hf : IsPointwiseEnsemble μ f)
    (hinv : IsEuclideanInvariantTwoPoint μ f)
    (hcont : Continuous (twoPointKernel μ f)) :
    Integrable (fun p : EuclideanSpace ℝ (Fin (m + 1)) =>
      |p 0| * gaussianMomentumWeight m (spatialPart p)) (momentumMeasure μ f) := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let S := Metric.sphere (0 : E) 1
  let σ := TauCeti.Probability.uniformSphereMeasure E
  let ν := momentumMeasure μ f
  let g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun p =>
    |p 0| * gaussianMomentumWeight m (spatialPart p)
  have hg_cont : Continuous g := by
    simp only [g, gaussianMomentumWeight_eq_exp, spatialPart_eq_toLp]; fun_prop
  have : Nontrivial (EuclideanSpace ℝ (Fin (m + 1))) := by
    rw [nontrivial_iff]
    refine ⟨WithLp.toLp 2 (fun _ : Fin (m + 1) => (1 : ℝ)),
      WithLp.toLp 2 (fun _ : Fin (m + 1) => (0 : ℝ)), ?_⟩
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin (m + 1)) => v.ofLp 0) h
    simp at h0
  obtain ⟨C, hC_nonneg, hC_bound⟩ := radial_beta_integral_uniform_bound hm
  let a : ℝ := (m : ℝ) / 2
  have ha : 0 < a := by
    have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    dsimp only [a]; linarith
  let M : ℝ := (Real.pi ^ (m : ℝ) / ProbabilityTheory.beta a a) * C
  have hlint_lt : ∫⁻ p : E, ENNReal.ofReal (g p) ∂ν < ⊤ := by
    have hrot : ∀ u : S, ∫⁻ p : E, ENNReal.ofReal (g p) ∂ν =
        ∫⁻ p : E, ENNReal.ofReal (sphereAngularIntegrand m u p) ∂ν := by
      intro u
      dsimp only [ν]
      conv_lhs =>
        rw [← momentumMeasure_map_linearIsometryEquiv hf hinv hcont (alignZeroIsometry u).symm]
      exact (lintegral_map (ENNReal.measurable_ofReal.comp hg_cont.measurable)
        (alignZeroIsometry u).symm.continuous.measurable).trans
        (lintegral_congr fun p => by
          dsimp only [g, Function.comp_apply]
          rw [coord_mul_weight_alignZeroIsometry_symm])
    have havg : ∫⁻ p : E, ENNReal.ofReal (g p) ∂ν =
        ∫⁻ p : E, ∫⁻ u : S, ENNReal.ofReal (sphereAngularIntegrand m u p) ∂σ ∂ν := by
      calc ∫⁻ p : E, ENNReal.ofReal (g p) ∂ν
          = (∫⁻ p : E, ENNReal.ofReal (g p) ∂ν) * σ Set.univ := by rw [measure_univ, mul_one]
        _ = ∫⁻ _u : S, (∫⁻ p : E, ENNReal.ofReal (g p) ∂ν) ∂σ := (lintegral_const _).symm
        _ = ∫⁻ u : S, ∫⁻ p : E, ENNReal.ofReal (sphereAngularIntegrand m u p) ∂ν ∂σ :=
            lintegral_congr hrot
        _ = ∫⁻ p : E, ∫⁻ u : S, ENNReal.ofReal (sphereAngularIntegrand m u p) ∂σ ∂ν :=
            lintegral_lintegral_swap
              (ENNReal.measurable_ofReal.comp
                (continuous_uncurry_sphereAngularIntegrand m).measurable).aemeasurable
    have hinner_le : ∀ p : E,
        ∫⁻ u : S, ENNReal.ofReal (sphereAngularIntegrand m u p) ∂σ ≤ ENNReal.ofReal M := by
      intro p
      have hint_u : Integrable (fun u : S => sphereAngularIntegrand m u p) σ :=
        ((continuous_uncurry_sphereAngularIntegrand m).comp
          (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [← ofReal_integral_eq_lintegral_ofReal hint_u
        (ae_of_all _ fun u => sphereAngularIntegrand_nonneg m u p)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [sphere_average_eq_beta_integral hm p]
      exact mul_le_mul_of_nonneg_left (hC_bound ‖p‖ (norm_nonneg p))
        (div_nonneg (by positivity) (ProbabilityTheory.beta_pos ha ha).le)
    calc ∫⁻ p : E, ENNReal.ofReal (g p) ∂ν
        ≤ ∫⁻ _p : E, ENNReal.ofReal M ∂ν := by rw [havg]; exact lintegral_mono hinner_le
      _ = ENNReal.ofReal M * ν Set.univ := lintegral_const _
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ν Set.univ)
  have hfin : HasFiniteIntegral g ν := by
    rw [HasFiniteIntegral]
    have hnorm : (fun p : E => ‖g p‖ₑ) = fun p => ENNReal.ofReal (g p) := by
      ext p
      rw [Real.eNorm_eq_ofReal_abs,
        abs_of_nonneg (mul_nonneg (abs_nonneg _) (gaussianMomentumWeight_pos m _).le)]
    rwa [hnorm]
  exact ⟨hg_cont.aestronglyMeasurable, hfin⟩

end Step3

section Step4

private lemma integrable_cos_mul_gaussianMomentumWeight {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (μ : Measure Ω) (f : Ω → EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (r : ℝ) :
    Integrable (fun p : EuclideanSpace ℝ (Fin (m + 1)) =>
      Real.cos (2 * Real.pi * p 0 * r) * gaussianMomentumWeight m (spatialPart p))
      (momentumMeasure μ f) := by
  have hc : Continuous (fun p : EuclideanSpace ℝ (Fin (m + 1)) =>
      Real.cos (2 * Real.pi * p 0 * r) * gaussianMomentumWeight m (spatialPart p)) := by
    simp only [gaussianMomentumWeight_eq_exp, spatialPart_eq_toLp]; fun_prop
  refine (integrable_const (Real.pi ^ (m : ℝ))).mono' hc.aestronglyMeasurable
    (ae_of_all _ fun p => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianMomentumWeight_pos m _).le]
  calc |Real.cos (2 * Real.pi * p 0 * r)| * gaussianMomentumWeight m (spatialPart p)
      ≤ 1 * Real.pi ^ (m : ℝ) :=
        mul_le_mul (Real.abs_cos_le_one _) (gaussianMomentumWeight_le m _)
          (gaussianMomentumWeight_pos m _).le zero_le_one
    _ = Real.pi ^ (m : ℝ) := one_mul _

/-- The Gaussian spatially smeared two-point function `k_w` is differentiable at `t = 0` with
`k_w'(0) = 0`. -/
theorem gaussianSmearedTwoPointFn_deriv_zero {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (hm : 1 ≤ m) {μ : Measure Ω} {f : Ω → EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hf : IsPointwiseEnsemble μ f)
    (hinv : IsEuclideanInvariantTwoPoint μ f)
    (hcont : Continuous (twoPointKernel μ f)) :
    HasDerivAt (gaussianSmearedTwoPointFn (twoPointKernel μ f)) 0 0 := by
  let ν := momentumMeasure μ f
  let F : ℝ → EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun t p =>
    Real.cos (2 * Real.pi * p 0 * t) * gaussianMomentumWeight m (spatialPart p)
  let F' : ℝ → EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun t p =>
    -(2 * Real.pi * p 0 * Real.sin (2 * Real.pi * p 0 * t)) *
      gaussianMomentumWeight m (spatialPart p)
  let bound : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun p =>
    (2 * Real.pi) * (|p 0| * gaussianMomentumWeight m (spatialPart p))
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Set.univ) Filter.univ_mem
    (Filter.Eventually.of_forall fun t => by
      have hc : Continuous (F t) := by
        simp only [F, gaussianMomentumWeight_eq_exp, spatialPart_eq_toLp]; fun_prop
      exact hc.aestronglyMeasurable)
    (integrable_cos_mul_gaussianMomentumWeight μ f 0)
    (by
      have hc : Continuous (F' 0) := by
        simp only [F', gaussianMomentumWeight_eq_exp, spatialPart_eq_toLp]; fun_prop
      exact hc.aestronglyMeasurable)
    (ae_of_all _ fun p t _ => by
      dsimp only [F', bound]
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_mul, abs_mul,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
        abs_of_nonneg (gaussianMomentumWeight_pos m _).le]
      have hsin : |Real.sin (2 * Real.pi * p 0 * t)| ≤ 1 := Real.abs_sin_le_one _
      have hw_nonneg : 0 ≤ gaussianMomentumWeight m (spatialPart p) :=
        (gaussianMomentumWeight_pos m _).le
      calc 2 * Real.pi * |p 0| * |Real.sin (2 * Real.pi * p 0 * t)| *
              gaussianMomentumWeight m (spatialPart p)
          ≤ 2 * Real.pi * |p 0| * 1 * gaussianMomentumWeight m (spatialPart p) := by gcongr
        _ = 2 * Real.pi * (|p 0| * gaussianMomentumWeight m (spatialPart p)) := by ring)
    ((integrable_abs_coord_mul_gaussianMomentumWeight hm hf hinv hcont).const_mul (2 * Real.pi))
    (ae_of_all _ fun p t _ => by
      have hlin : HasDerivAt (fun s : ℝ => 2 * Real.pi * p 0 * s) (2 * Real.pi * p 0) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * Real.pi * p 0)
      have hcos : HasDerivAt (fun s : ℝ => Real.cos (2 * Real.pi * p 0 * s))
          (-Real.sin (2 * Real.pi * p 0 * t) * (2 * Real.pi * p 0)) t :=
        (Real.hasDerivAt_cos (2 * Real.pi * p 0 * t)).comp t hlin
      convert hcos.mul_const (gaussianMomentumWeight m (spatialPart p)) using 1
      dsimp only [F']; ring)
  have hzero_int : ∫ p, F' 0 p ∂ν = 0 := by simp [F']
  rw [hzero_int] at hmain
  have heq : (fun t => ∫ p, F t p ∂ν) = gaussianSmearedTwoPointFn (twoPointKernel μ f) := by
    ext t; exact (gaussianSmearedTwoPointFn_eq_integral_cos hf hinv hcont t).symm
  have hderiv0 := hmain.2
  rwa [heq] at hderiv0

/-- Convexity on `[0, ∞)`, `k_w'(0) = 0`, and the variance upper bound `k_w(t) ≤ k_w(0)` force
`k_w(t) = k_w(0)` for all `t : ℝ`. -/
theorem gaussianSmearedTwoPointFn_eq_const_of_reflectionPositive {Ω : Type*} [MeasurableSpace Ω]
    {m : ℕ} (hm : 1 ≤ m) {μ : Measure Ω} {f : Ω → EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hf : IsPointwiseEnsemble μ f)
    (hinv : IsEuclideanInvariantTwoPoint μ f)
    (hcont : Continuous (twoPointKernel μ f))
    (hrp : IsTwoPointReflectionPositive μ f) (t : ℝ) :
    gaussianSmearedTwoPointFn (twoPointKernel μ f) t =
      gaussianSmearedTwoPointFn (twoPointKernel μ f) 0 := by
  let kw := gaussianSmearedTwoPointFn (twoPointKernel μ f)
  have heven : ∀ s : ℝ, kw (-s) = kw s := fun s => by
    dsimp only [kw]
    rw [gaussianSmearedTwoPointFn_eq_integral_cos hf hinv hcont (-s),
      gaussianSmearedTwoPointFn_eq_integral_cos hf hinv hcont s]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    dsimp only; rw [show 2 * Real.pi * p 0 * -s = -(2 * Real.pi * p 0 * s) by ring, Real.cos_neg]
  have hpos_case : ∀ s : ℝ, 0 < s → kw s = kw 0 := by
    intro s hs
    have hupper : kw s ≤ kw 0 := by
      dsimp only [kw]
      rw [gaussianSmearedTwoPointFn_eq_integral_cos hf hinv hcont s,
        gaussianSmearedTwoPointFn_eq_integral_cos hf hinv hcont 0]
      refine integral_mono (integrable_cos_mul_gaussianMomentumWeight μ f s)
        (integrable_cos_mul_gaussianMomentumWeight μ f 0) fun p => ?_
      dsimp only; rw [mul_zero, Real.cos_zero, one_mul]
      exact mul_le_of_le_one_left (gaussianMomentumWeight_pos m _).le (Real.cos_le_one _)
    have hconv := gaussianSmearedTwoPointFn_convexOn hf hinv hcont hrp
    have hderiv := gaussianSmearedTwoPointFn_deriv_zero hm hf hinv hcont
    have hslope : ∀ u ∈ Set.Ioo (0 : ℝ) s, (kw u - kw 0) / u ≤ (kw s - kw 0) / s := by
      intro u hu
      obtain ⟨hu0, hus⟩ := Set.mem_Ioo.mp hu
      have hcomb : (1 - u / s) * 0 + (u / s) * s = u := by field_simp [hs.ne']; linarith
      have hconv_u := hconv.2 (Set.mem_Ici.mpr le_rfl) (hs.le : s ∈ Set.Ici 0)
        (sub_nonneg.mpr ((div_le_one hs).mpr hus.le)) (div_nonneg hu0.le hs.le)
        (sub_add_cancel 1 (u / s))
      simp only [smul_eq_mul] at hconv_u; rw [hcomb] at hconv_u
      rw [div_le_div_iff₀ hu0 hs]; nlinarith
    have htend : Tendsto (fun u : ℝ => (kw u - kw 0) / u) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      refine (hderiv.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE (0 : ℝ))).congr fun u => ?_
      dsimp only [kw]; rw [zero_add, smul_eq_mul, div_eq_inv_mul]
    have hslope_nonneg : 0 ≤ (kw s - kw 0) / s :=
      le_of_tendsto htend (Filter.eventually_of_mem (Ioo_mem_nhdsGT hs) fun u hu => hslope u hu)
    have hpos_div := (div_nonneg_iff.mp hslope_nonneg).resolve_right (fun h => by linarith [h.2])
    linarith [hpos_div.1]
  change kw t = kw 0
  rcases lt_trichotomy t 0 with hlt | rfl | hgt
  · rw [← heven t]; exact hpos_case (-t) (neg_pos.mpr hlt)
  · rfl
  · exact hpos_case t hgt

/-- Under `(R1)`–`(R4)` in `d = m + 1 ≥ 2`, the Bochner momentum measure `ν` is concentrated on
the hyperplane `{p | p 0 = 0}`. -/
theorem momentumMeasure_ae_coord_zero {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (hm : 1 ≤ m) {μ : Measure Ω} {f : Ω → EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hf : IsPointwiseEnsemble μ f)
    (hinv : IsEuclideanInvariantTwoPoint μ f)
    (hcont : Continuous (twoPointKernel μ f))
    (hrp : IsTwoPointReflectionPositive μ f) :
    ∀ᵐ p ∂(momentumMeasure μ f), p 0 = 0 := by
  let ν := momentumMeasure μ f
  have hcos_ae : ∀ t : ℝ, ∀ᵐ p ∂ν, Real.cos (2 * Real.pi * p 0 * t) = 1 := by
    intro t
    have hkw_eq := gaussianSmearedTwoPointFn_eq_const_of_reflectionPositive hm hf hinv hcont hrp t
    rw [gaussianSmearedTwoPointFn_eq_integral_cos hf hinv hcont t,
      gaussianSmearedTwoPointFn_eq_integral_cos hf hinv hcont 0] at hkw_eq
    have hint0 := integrable_cos_mul_gaussianMomentumWeight μ f 0
    have hintt := integrable_cos_mul_gaussianMomentumWeight μ f t
    have hrew : (fun p : EuclideanSpace ℝ (Fin (m + 1)) =>
        (1 - Real.cos (2 * Real.pi * p 0 * t)) * gaussianMomentumWeight m (spatialPart p)) =
        fun p => Real.cos (2 * Real.pi * p 0 * 0) * gaussianMomentumWeight m (spatialPart p) -
          Real.cos (2 * Real.pi * p 0 * t) * gaussianMomentumWeight m (spatialPart p) := by
      ext p; simp [sub_mul]
    have hdiff_int : ∫ p,
        (1 - Real.cos (2 * Real.pi * p 0 * t)) * gaussianMomentumWeight m (spatialPart p) ∂ν =
        0 := by
      rw [hrew, integral_sub hint0 hintt, hkw_eq, sub_self]
    have hnonneg : 0 ≤ fun p : EuclideanSpace ℝ (Fin (m + 1)) =>
        (1 - Real.cos (2 * Real.pi * p 0 * t)) * gaussianMomentumWeight m (spatialPart p) :=
      fun p => mul_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (gaussianMomentumWeight_pos m _).le
    rw [integral_eq_zero_iff_of_nonneg hnonneg (hrew ▸ hint0.sub hintt)] at hdiff_int
    filter_upwards [hdiff_int] with p hp
    rcases mul_eq_zero.mp hp with h1 | h2
    · linarith
    · exact absurd h2 (gaussianMomentumWeight_pos m _).ne'
  filter_upwards [ae_all_iff.mpr fun q : ℚ => hcos_ae (q : ℝ)] with p hp
  by_contra hp0
  have hall : ∀ t : ℝ, Real.cos (2 * Real.pi * p 0 * t) = 1 := fun t =>
    Rat.denseRange_cast.induction_on t (isClosed_eq (by fun_prop) continuous_const) hp
  have hpi := hall ((2 * p 0)⁻¹)
  have harg : 2 * Real.pi * p 0 * (2 * p 0)⁻¹ = Real.pi := by
    have : 2 * p 0 ≠ 0 := mul_ne_zero two_ne_zero hp0
    calc 2 * Real.pi * p 0 * (2 * p 0)⁻¹ = Real.pi * ((2 * p 0) * (2 * p 0)⁻¹) := by ring
      _ = Real.pi := by rw [mul_inv_cancel₀ this, mul_one]
  rw [harg, Real.cos_pi] at hpi; linarith

end Step4

section Step5

/-- Higher-dimensional no-go theorem (two-point constancy): in `d = m + 1 ≥ 2`, if `(μ, f)`
satisfies `(R1)` pointwise finite variance, `(R2)` Euclidean invariance, `(R3)` continuity of
`S₂`, and `(R4)` two-point reflection positivity across a hyperplane, then `S₂(x, y) = S₂(0, 0)`
for all `x, y ∈ ℝᵐ⁺¹`. -/
theorem twoPointFn_const_of_reflectionPositive {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (hm : 1 ≤ m) {μ : Measure Ω} {f : Ω → EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hf : IsPointwiseEnsemble μ f)
    (hinv : IsEuclideanInvariantTwoPoint μ f)
    (hcont : Continuous (twoPointKernel μ f))
    (hrp : IsTwoPointReflectionPositive μ f)
    (x y : EuclideanSpace ℝ (Fin (m + 1))) :
    twoPointFn μ f x y = twoPointFn μ f 0 0 := by
  let ν := momentumMeasure μ f
  have hae0 := momentumMeasure_ae_coord_zero hm hf hinv hcont hrp
  have hae_coord : ∀ j : Fin (m + 1), ∀ᵐ p ∂ν, p j = 0 := by
    intro j
    let U : EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
      { toLinearEquiv :=
          { toFun := fun p => WithLp.toLp 2 (fun i => p (Equiv.swap 0 j i))
            invFun := fun p => WithLp.toLp 2 (fun i => p (Equiv.swap 0 j i))
            left_inv := fun p => by ext i; simp
            right_inv := fun p => by ext i; simp
            map_add' := fun a b => by ext i; simp
            map_smul' := fun r a => by ext i; simp }
        norm_map' := fun p => by
          rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
            EuclideanSpace.norm_sq_eq]
          exact Equiv.sum_comp (Equiv.swap 0 j) fun i => ‖p i‖ ^ 2 }
    have h0 : ∀ᵐ q ∂(ν.map U), q 0 = 0 := by
      rwa [momentumMeasure_map_linearIsometryEquiv hf hinv hcont U]
    rw [ae_map_iff U.continuous.measurable.aemeasurable
      (measurableSet_eq_fun (PiLp.continuous_apply 2 _ 0).measurable measurable_const)] at h0
    filter_upwards [h0] with p hp
    simpa [U] using hp
  have hae_zero : ∀ᵐ p ∂ν, p = 0 := by
    filter_upwards [ae_all_iff.mpr hae_coord] with p hp; ext j; exact hp j
  have hK_const : ∀ z : EuclideanSpace ℝ (Fin (m + 1)),
      twoPointKernel μ f z = twoPointKernel μ f 0 := fun z => by
    rw [twoPointKernel_eq_integral_cos hf hinv hcont z,
      twoPointKernel_eq_integral_cos hf hinv hcont 0]
    refine integral_congr_ae ?_; filter_upwards [hae_zero] with p hp; simp [hp]
  rw [twoPointFn_eq_twoPointKernel_sub hinv x y, hK_const (x - y)]; rfl

/-- Higher-dimensional no-go theorem (almost-sure triviality): under `(R1)`–`(R4)` in
`d = m + 1 ≥ 2`, `𝔼_μ[(f(x) - f(y))²] = 0` and `f(x) = f(y)` `μ`-almost everywhere for all
`x, y ∈ ℝᵐ⁺¹`. -/
theorem ae_eq_of_reflectionPositive {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (hm : 1 ≤ m) {μ : Measure Ω} {f : Ω → EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hf : IsPointwiseEnsemble μ f)
    (hinv : IsEuclideanInvariantTwoPoint μ f)
    (hcont : Continuous (twoPointKernel μ f))
    (hrp : IsTwoPointReflectionPositive μ f)
    (x y : EuclideanSpace ℝ (Fin (m + 1))) :
    (∫ ω, (f ω x - f ω y) ^ 2 ∂μ = 0) ∧ (∀ᵐ ω ∂μ, f ω x = f ω y) := by
  have h1_int : Integrable (fun ω => f ω x * f ω x - 2 * (f ω x * f ω y)) μ :=
    (hf.integrable_mul x x).sub ((hf.integrable_mul x y).const_mul 2)
  have hrew : (fun ω => (f ω x - f ω y) ^ 2) =
      fun ω => (f ω x * f ω x - 2 * (f ω x * f ω y)) + f ω y * f ω y := by ext ω; ring
  have hint_zero : ∫ ω, (f ω x - f ω y) ^ 2 ∂μ = 0 := by
    rw [hrew, integral_add h1_int (hf.integrable_mul y y),
      integral_sub (hf.integrable_mul x x) ((hf.integrable_mul x y).const_mul 2),
      integral_const_mul]
    have hxx := twoPointFn_const_of_reflectionPositive hm hf hinv hcont hrp x x
    have hxy := twoPointFn_const_of_reflectionPositive hm hf hinv hcont hrp x y
    have hyy := twoPointFn_const_of_reflectionPositive hm hf hinv hcont hrp y y
    rw [twoPointFn_def] at hxx hxy hyy; linarith
  refine ⟨hint_zero, ?_⟩
  have hae := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg (f ω x - f ω y))
    ((hf x).sub (hf y)).integrable_sq).mp hint_zero
  filter_upwards [hae] with ω hω
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hω)

end Step5

section Consequences

/-- In `d = m + 1 ≥ 2`, any pointwise, Euclidean-invariant, mean-square-continuous ensemble with a
non-constant two-point function fails two-point reflection positivity: there exist `n : ℕ`,
positive-half-space points `x_a` (`x_a 0 > 0`), and a nonzero real vector `c ≠ 0` such that the
reflected two-point Gram matrix `A_{ab} = S₂(Θ x_a, x_b)` satisfies `cᵀ A c < 0` and
`δ(A) > 0`. -/
theorem nonconst_twoPoint_reflectionPositivity_fails {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (hm : 1 ≤ m) {μ : Measure Ω} {f : Ω → EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hf : IsPointwiseEnsemble μ f)
    (hinv : IsEuclideanInvariantTwoPoint μ f)
    (hcont : Continuous (twoPointKernel μ f))
    (hnonconst : ∃ x y : EuclideanSpace ℝ (Fin (m + 1)),
      twoPointFn μ f x y ≠ twoPointFn μ f 0 0) :
    ¬ IsTwoPointReflectionPositive μ f ∧
      ∃ (n : ℕ) (x : Fin n → EuclideanSpace ℝ (Fin (m + 1))) (c : Fin n → ℝ),
        (∀ a, 0 < x a 0) ∧ c ≠ 0 ∧
          let A : Matrix (Fin n) (Fin n) ℝ := fun a b =>
            twoPointFn μ f (hyperplaneReflect (m + 1) (x a)) (x b)
          (∑ a, ∑ b, c a * c b * A a b < 0) ∧ 0 < reflectionPositivityDefect A := by
  have hnot_rp : ¬ IsTwoPointReflectionPositive μ f := fun hrp => by
    obtain ⟨x, y, hxy⟩ := hnonconst
    exact hxy (twoPointFn_const_of_reflectionPositive hm hf hinv hcont hrp x y)
  refine ⟨hnot_rp, ?_⟩
  have hnot_rp' : ¬ ∀ (n : ℕ) (c : Fin n → ℂ) (x : Fin n → EuclideanSpace ℝ (Fin (m + 1))),
      (∀ a, 0 < x a 0) →
      0 ≤ (∑ a, ∑ b, conj (c a) * c b *
        (twoPointFn μ f (hyperplaneReflect (m + 1) (x a)) (x b) : ℂ)).re := hnot_rp
  push Not at hnot_rp'
  obtain ⟨n, z, x, hx_pos, hneg_c⟩ := hnot_rp'
  let A : Matrix (Fin n) (Fin n) ℝ := fun a b =>
    twoPointFn μ f (hyperplaneReflect (m + 1) (x a)) (x b)
  have hre_split : (∑ a, ∑ b, conj (z a) * z b * (A a b : ℂ)).re =
      (∑ a, ∑ b, (z a).re * (z b).re * A a b) +
        (∑ a, ∑ b, (z a).im * (z b).im * A a b) := by
    rw [Complex.re_sum]; simp_rw [Complex.re_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp [Complex.mul_re]; ring
  rw [hre_split] at hneg_c
  have hor : (∑ a, ∑ b, (z a).re * (z b).re * A a b < 0) ∨
      (∑ a, ∑ b, (z a).im * (z b).im * A a b < 0) := by
    by_contra hboth; push Not at hboth; linarith
  rcases hor with hre_neg | him_neg
  · have hc_ne : (fun a => (z a).re) ≠ 0 := fun h0 => by
      have h0a : ∀ a, (z a).re = 0 := congrFun h0; simp [h0a] at hre_neg
    have hform : ∑ a, ∑ b, (z a).re * A a b * (z b).re < 0 := by
      convert hre_neg using 2 with a; refine Finset.sum_congr rfl fun b _ => by ring
    exact ⟨n, x, fun a => (z a).re, hx_pos, hc_ne, hre_neg,
      reflectionPositivityDefect_pos_of_neg A hc_ne hform⟩
  · have hc_ne : (fun a => (z a).im) ≠ 0 := fun h0 => by
      have h0a : ∀ a, (z a).im = 0 := congrFun h0; simp [h0a] at him_neg
    have hform : ∑ a, ∑ b, (z a).im * A a b * (z b).im < 0 := by
      convert him_neg using 2 with a; refine Finset.sum_congr rfl fun b _ => by ring
    exact ⟨n, x, fun a => (z a).im, hx_pos, hc_ne, him_neg,
      reflectionPositivityDefect_pos_of_neg A hc_ne hform⟩

/-- QFT finite-`N` regime: in `d = m + 1 ≥ 2`, if a width-`N` network ensemble has finite
pointwise variance, Euclidean-invariant two-point function, and continuous non-constant two-point
kernel, then reflection positivity fails at that width `N`. -/
theorem qft_finiteWidth_noGo {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} (hm : 1 ≤ m)
    (μ : ℕ → Measure Ω) (f : ℕ → Ω → EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (N : ℕ)
    (hf : IsPointwiseEnsemble (μ N) (f N))
    (hinv : IsEuclideanInvariantTwoPoint (μ N) (f N))
    (hcont : Continuous (twoPointKernel (μ N) (f N)))
    (hnonconst : ∃ x y : EuclideanSpace ℝ (Fin (m + 1)),
      twoPointFn (μ N) (f N) x y ≠ twoPointFn (μ N) (f N) 0 0) :
    ¬ IsTwoPointReflectionPositive (μ N) (f N) ∧
      ∃ (n : ℕ) (x : Fin n → EuclideanSpace ℝ (Fin (m + 1))) (c : Fin n → ℝ),
        (∀ a, 0 < x a 0) ∧ c ≠ 0 ∧
          0 < reflectionPositivityDefect (fun a b =>
            twoPointFn (μ N) (f N) (hyperplaneReflect (m + 1) (x a)) (x b)) := by
  obtain ⟨hnot_rp, n, x, c, hx, hc, _, hdef⟩ :=
    nonconst_twoPoint_reflectionPositivity_fails hm hf hinv hcont hnonconst
  exact ⟨hnot_rp, n, x, c, hx, hc, hdef⟩

/-- QFT infinite-width limit regime: in `d = m + 1 ≥ 2`, if an infinite-width limit ensemble
`(μ_∞, f_∞)` of Euclidean-invariant ensembles is reflection positive with a continuous,
non-constant two-point function, then `(μ_∞, f_∞)` cannot remain a pointwise ensemble (its
coincident variance cannot stay finite everywhere). -/
theorem qft_limit_pointwise_noGo {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} (hm : 1 ≤ m)
    {μ : ℕ → Measure Ω} {f : ℕ → Ω → EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hinv_seq : ∀ N, IsEuclideanInvariantTwoPoint (μ N) (f N))
    {μ_inf : Measure Ω} {f_inf : Ω → EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hlim : ∀ x y : EuclideanSpace ℝ (Fin (m + 1)),
      Tendsto (fun N => twoPointFn (μ N) (f N) x y) atTop
        (𝓝 (twoPointFn μ_inf f_inf x y)))
    (hcont : Continuous (twoPointKernel μ_inf f_inf))
    (hrp : IsTwoPointReflectionPositive μ_inf f_inf)
    (hnonconst : ∃ x y : EuclideanSpace ℝ (Fin (m + 1)),
      twoPointFn μ_inf f_inf x y ≠ twoPointFn μ_inf f_inf 0 0) :
    ¬ IsPointwiseEnsemble μ_inf f_inf := by
  have hinv_inf : IsEuclideanInvariantTwoPoint μ_inf f_inf := fun g x y => by
    have hseq : (fun N => twoPointFn (μ N) (f N) (g x) (g y)) =
        fun N => twoPointFn (μ N) (f N) x y := funext fun N => hinv_seq N g x y
    have hl1 := hlim (g x) (g y); rw [hseq] at hl1
    exact tendsto_nhds_unique hl1 (hlim x y)
  intro hf_inf; obtain ⟨x, y, hxy⟩ := hnonconst
  exact hxy (twoPointFn_const_of_reflectionPositive hm hf_inf hinv_inf hcont hrp x y)

/-- EFT finite-`N` parametric scale separation versus noise collapse (Section 3.3): in
`d = m + 1 ≥ 2`, a pointwise, Euclidean-invariant, continuous width-`N` ensemble with non-constant
two-point function still fails reflection positivity (`¬ IsTwoPointReflectionPositive`). Because
Section 3.3 models the EFT regime abstractly without fixing a specific Lagrangian, the scaling
parameters `(C_int, C_rp, k, α, ε, p, scale)` are taken as explicit hypotheses: when the
reflection-positivity defect on test points `x` satisfies `δ(A_N) ≤ (C_rp / N^α) (p / scale)^k`
(`C_rp ≥ 0`, `k > 0`, `α ≥ 1`) while interactions scale as `C_int / N` (`C_int > 0`),
`(p / scale)^k C_rp ≤ ε C_int` guarantees `0 ≤ (p / scale)^k C_rp` and `δ(A_N) ≤ ε (C_int / N)`.
Conversely, without scale separation (`c_rp (C_int / N) ≤ δ_N`), enforcing `δ_N ≤ ε` pushes the
`O(1/N)` interaction below `ε / c_rp`. -/
theorem eft_finiteWidth_scale_separation {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} (hm : 1 ≤ m)
    (μ : ℕ → Measure Ω) (f : ℕ → Ω → EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (N : ℕ)
    (hN : 1 ≤ N)
    (hf : IsPointwiseEnsemble (μ N) (f N))
    (hinv : IsEuclideanInvariantTwoPoint (μ N) (f N))
    (hcont : Continuous (twoPointKernel (μ N) (f N)))
    (hnonconst : ∃ x y : EuclideanSpace ℝ (Fin (m + 1)),
      twoPointFn (μ N) (f N) x y ≠ twoPointFn (μ N) (f N) 0 0)
    {n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin (m + 1)))
    {C_int C_rp k α ε p scale : ℝ}
    (hC_int : 0 < C_int) (hC_rp : 0 ≤ C_rp) (hk : 0 < k) (hα : 1 ≤ α)
    (hscale : 0 < scale) (hp : 0 ≤ p) (hε : 0 < ε)
    (hdefect : reflectionPositivityDefect (fun a b =>
      twoPointFn (μ N) (f N) (hyperplaneReflect (m + 1) (x a)) (x b)) ≤
      C_rp / (N : ℝ) ^ α * (p / scale) ^ k)
    (hsep : (p / scale) ^ k * C_rp ≤ ε * C_int) :
    ¬ IsTwoPointReflectionPositive (μ N) (f N) ∧
      0 ≤ (p / scale) ^ k * C_rp ∧
      reflectionPositivityDefect (fun a b =>
        twoPointFn (μ N) (f N) (hyperplaneReflect (m + 1) (x a)) (x b)) ≤
        ε * (C_int / (N : ℝ)) ∧
      (∀ {c_rp δ_N : ℝ}, 0 < c_rp → c_rp * (C_int / (N : ℝ)) ≤ δ_N → δ_N ≤ ε →
        C_int / (N : ℝ) ≤ ε / c_rp) := by
  have hnot_rp := (nonconst_twoPoint_reflectionPositivity_fails hm hf hinv hcont hnonconst).1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    exact_mod_cast (Nat.zero_lt_of_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one hN))
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pow : (N : ℝ) ≤ (N : ℝ) ^ α := by
    simpa using Real.rpow_le_rpow_of_exponent_le hN_ge1 hα
  have hratio_nonneg : 0 ≤ (p / scale) ^ k := by
    rcases eq_or_lt_of_le hp with rfl | hp_pos
    · rw [zero_div, Real.zero_rpow hk.ne']
    · exact (Real.rpow_pos_of_pos (div_pos hp_pos hscale) k).le
  refine ⟨hnot_rp, mul_nonneg hratio_nonneg hC_rp, ?_, fun hc_pos hlower hδ_le => ?_⟩
  · calc reflectionPositivityDefect (fun a b =>
            twoPointFn (μ N) (f N) (hyperplaneReflect (m + 1) (x a)) (x b))
        ≤ C_rp / (N : ℝ) ^ α * (p / scale) ^ k := hdefect
      _ = ((p / scale) ^ k * C_rp) / (N : ℝ) ^ α := by ring_nf
      _ ≤ (ε * C_int) / (N : ℝ) ^ α := div_le_div_of_nonneg_right hsep (by positivity)
      _ ≤ (ε * C_int) / (N : ℝ) :=
          div_le_div_of_nonneg_left (mul_nonneg hε.le hC_int.le) hN_pos hN_pow
      _ = ε * (C_int / (N : ℝ)) := by ring_nf
  · rw [le_div_iff₀ hc_pos, mul_comm]; exact hlower.trans hδ_le

/-- EFT infinite-width limit truncation control (Section 3.4): for a regulated
Euclidean-invariant pointwise ensemble `(μ, f)` in `d = m + 1 ≥ 2` with non-constant two-point
function, reflection positivity still fails (`¬ IsTwoPointReflectionPositive`). Because Section 3.4
states the truncation-vs-cutoff criterion abstractly for any observable `O`, the target value
`O_qft` and error bounds `ε_N, ε_reg` are taken as explicit hypotheses: if the finite-width
expectation `∫ ω, O (f_N ω) ∂μ_N` approximates the regulated expectation `∫ ω, O (f ω) ∂μ` within
`ε_N` and the regulated expectation approximates `O_qft` within `ε_reg > 0`, then
`|∫ ω, O (f_N ω) ∂μ_N - O_qft| ≤ ε_N + ε_reg` (and `0 < 2 * ε_reg` with error `≤ 2 * ε_reg` once
`ε_N ≤ ε_reg`). -/
theorem eft_limit_truncation_control {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} (hm : 1 ≤ m)
    {μ μ_N : Measure Ω} {f f_N : Ω → EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hf : IsPointwiseEnsemble μ f)
    (hinv : IsEuclideanInvariantTwoPoint μ f)
    (hcont : Continuous (twoPointKernel μ f))
    (hnonconst : ∃ x y : EuclideanSpace ℝ (Fin (m + 1)),
      twoPointFn μ f x y ≠ twoPointFn μ f 0 0)
    (O : (EuclideanSpace ℝ (Fin (m + 1)) → ℝ) → ℝ)
    {O_qft ε_N ε_reg : ℝ} (hε_reg : 0 < ε_reg)
    (hN : |∫ ω, O (f_N ω) ∂μ_N - ∫ ω, O (f ω) ∂μ| ≤ ε_N)
    (hreg : |∫ ω, O (f ω) ∂μ - O_qft| ≤ ε_reg) :
    ¬ IsTwoPointReflectionPositive μ f ∧
      |∫ ω, O (f_N ω) ∂μ_N - O_qft| ≤ ε_N + ε_reg ∧
      (ε_N ≤ ε_reg → 0 < 2 * ε_reg ∧ |∫ ω, O (f_N ω) ∂μ_N - O_qft| ≤ 2 * ε_reg) := by
  have hnot_rp := (nonconst_twoPoint_reflectionPositivity_fails hm hf hinv hcont hnonconst).1
  have htri : |∫ ω, O (f_N ω) ∂μ_N - O_qft| ≤ ε_N + ε_reg := by
    calc |∫ ω, O (f_N ω) ∂μ_N - O_qft|
        = |(∫ ω, O (f_N ω) ∂μ_N - ∫ ω, O (f ω) ∂μ) +
            (∫ ω, O (f ω) ∂μ - O_qft)| := by ring_nf
      _ ≤ |∫ ω, O (f_N ω) ∂μ_N - ∫ ω, O (f ω) ∂μ| +
            |∫ ω, O (f ω) ∂μ - O_qft| := abs_add_le _ _
      _ ≤ ε_N + ε_reg := add_le_add hN hreg
  exact ⟨hnot_rp, htri, fun hle => ⟨mul_pos two_pos hε_reg, by linarith⟩⟩

end Consequences

end Papers.arxiv_2608_21523
