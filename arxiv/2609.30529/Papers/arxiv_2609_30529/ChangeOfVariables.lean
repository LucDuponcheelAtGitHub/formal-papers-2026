module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge P. Arpasi, "The importance of the
   change-of-variables integration technique in deriving the PDFs of important probability
   distributions", arXiv:2609.30529 (v1), https://arxiv.org/abs/2609.30529. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Probability.Density
public import Mathlib.Probability.HasLaw
public import TauCeti.Probability.Density

import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Change-of-Variables Formulas and Planar Density Transformation

Formalization of the change-of-variables integration formulas (`eq:change`, `change1`,
Example 1, `eq:change2`, `eq:polar`, `fig:polar`, `eq:change3`) and the planar probability
density transformation identity (`eq:independent` setup) from Jorge Pedraza Arpasi, *The
importance of the change-of-variables integration technique in deriving the PDFs of important
probability distributions* (`arXiv:2609.30529v1`).

All results are proved in Lean 4 under standard Lean axioms.

## Main declarations and source correspondence

- General `n`-dimensional change of variables (`eq:change`, `change.tex:55-70`):
  `changeOfVariables_euclidean`, `changeOfVariables_pi`, `det_transpose_eq_det`,
  `det_jacobian_transpose_eq_det`.
- Unidimensional case (`change1`, `change.tex:72-90`) and errata counterexamples:
  `changeOfVariables_unidim_abs`, `changeOfVariables_unidim_pos`,
  `changeOfVariables_unidim_neg`, `changeOfVariables_unidim_neg_eq_neg`,
  `unidim_bijective_deriv_zero_counterexample`, `unidim_neg_orientation_counterexample`.
- First substitution example (`change.tex:91-98`): `example1_integral_Ioo`,
  `example1_intervalIntegral`.
- Planar case, polar transformation, and disk integral (`eq:change2`, `eq:polar`, `fig:polar`,
  `change.tex:100-160`) with ray errata counterexamples: `changeOfVariables_planar`, `polarMap`,
  `polarMap_def`, `polarMap_apply`, `uncurry_polarMap_eq_polarCoord_symm`,
  `hasFDerivAt_polarMap`, `fderiv_polarMap`, `det_fderiv_polarMap`, `polarMap_circle`,
  `polarMap_ray_quarter_pi`, `polarMap_ray_three_quarter_pi`, `polarMap_ray_pi_div_two`,
  `polarMap_ray_three_pi_div_two`, `polarMap_ray_pi_div_two_counterexample`,
  `polarMap_ray_three_pi_div_two_counterexample`, `integral_disk_polar`.
- Tridimensional case (`eq:change3`, `change.tex:162-179`): `changeOfVariables_spatial`.
- Planar density transformation (`eq:independent`, `change.tex:458-469`):
  `hasLaw_map_of_diffeo_prod`, `hasPDF_map_of_diffeo_prod`, `pdf_map_of_diffeo_prod`,
  `hasLaw_map_of_diffeo_indep`, `hasPDF_map_of_diffeo_indep`, `pdf_map_of_diffeo_indep`.
-/

public section

namespace Papers.arxiv_2609_30529

noncomputable section

open MeasureTheory Measure ProbabilityTheory Set Filter
open scoped ENNReal Real Topology Interval Matrix

/-! ## General n-Dimensional Change of Variables -/

/-- General `n`-dimensional change-of-variables formula on Euclidean space. -/
theorem changeOfVariables_euclidean {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : MeasurableSet S)
    {T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {DT : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hDT : ∀ u ∈ S, HasFDerivWithinAt T (DT u) S u) (hT : Set.InjOn T S)
    (g : EuclideanSpace ℝ (Fin n) → E) :
    ∫ x in T '' S, g x = ∫ u in S, |(DT u).det| • g (T u) :=
  integral_image_eq_integral_abs_det_fderiv_smul volume hS hDT hT g

/-- General `n`-dimensional change-of-variables formula on `Fin n → ℝ`. -/
theorem changeOfVariables_pi {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set (Fin n → ℝ)} (hS : MeasurableSet S) {T : (Fin n → ℝ) → (Fin n → ℝ)}
    {DT : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)}
    (hDT : ∀ u ∈ S, HasFDerivWithinAt T (DT u) S u) (hT : Set.InjOn T S) (g : (Fin n → ℝ) → E) :
    ∫ x in T '' S, g x = ∫ u in S, |(DT u).det| • g (T u) :=
  integral_image_eq_integral_abs_det_fderiv_smul volume hS hDT hT g

/-- The determinant of the transposed matrix representation of a linear operator on `Fin n → ℝ`
agrees with `L.det`. -/
theorem det_transpose_eq_det {n : ℕ} (L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) :
    (LinearMap.toMatrix' (L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)))ᵀ.det = L.det := by
  rw [Matrix.det_transpose, LinearMap.det_toMatrix']

private theorem hasDerivAt_update_single {n : ℕ} (u : Fin n → ℝ) (i : Fin n) :
    HasDerivAt (fun t ↦ Function.update u i t) (Pi.single i (1 : ℝ)) (u i) := by
  have hlin : (fun t : ℝ ↦ Function.update u i t) =
      fun t ↦ u + (t - u i) • Pi.single i (1 : ℝ) := by
    ext t j
    by_cases hij : j = i
    · subst hij; simp
    · simp [Function.update_of_ne hij, Pi.single_eq_of_ne hij]
  rw [hlin]
  simpa using (((hasDerivAt_id (u i)).sub_const (u i)).smul_const
    (Pi.single i (1 : ℝ))).const_add u

/-- The transpose Jacobian matrix `(∂T_j/∂u_i)_{i,j}` has determinant equal to `(DT).det`. -/
theorem det_jacobian_transpose_eq_det {n : ℕ} {T : (Fin n → ℝ) → (Fin n → ℝ)}
    {DT : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)} {u : Fin n → ℝ} (hT : HasFDerivAt T DT u) :
    (Matrix.of fun i j ↦ deriv (fun t ↦ T (Function.update u i t) j) (u i)).det = DT.det := by
  have hmat : (Matrix.of fun i j ↦ deriv (fun t ↦ T (Function.update u i t) j) (u i)) =
      (LinearMap.toMatrix' (DT : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)))ᵀ := by
    ext i j
    have hupd : HasDerivAt (fun t ↦ T (Function.update u i t)) (DT (Pi.single i 1)) (u i) :=
      (by simpa using hT : HasFDerivAt T DT (Function.update u i (u i))).comp_hasDerivAt (u i)
        (hasDerivAt_update_single u i)
    have hc : HasDerivAt (fun t ↦ T (Function.update u i t) j) (DT (Pi.single i 1) j) (u i) :=
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin n)
        (φ := fun _ ↦ ℝ) j).hasFDerivAt.comp_hasDerivAt (u i) hupd
    rw [Matrix.of_apply, hc.deriv, Matrix.transpose_apply, LinearMap.toMatrix'_apply]
    rfl
  rw [hmat, det_transpose_eq_det]

/-! ## Unidimensional Change of Variables and Errata -/

/-- General `1`-dimensional change-of-variables formula with `|T'(u)|`. -/
theorem changeOfVariables_unidim_abs {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {J : Set ℝ} (hJ : MeasurableSet J) {T T' : ℝ → ℝ}
    (hT' : ∀ u ∈ J, HasDerivWithinAt T (T' u) J u) (hT : Set.InjOn T J) (g : ℝ → E) :
    ∫ x in T '' J, g x = ∫ u in J, |T' u| • g (T u) :=
  integral_image_eq_integral_abs_deriv_smul hJ hT' hT g

/-- Oriented `1`-dimensional change of variables for a nondecreasing substitution (`T' ≥ 0`). -/
theorem changeOfVariables_unidim_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T T' : ℝ → ℝ} {g : ℝ → E} {a b c d : ℝ} (hcd : c ≤ d)
    (hT : ContinuousOn T (Set.Icc c d)) (hT' : ∀ u ∈ Set.Ioo c d, HasDerivAt T (T' u) u)
    (hpos : ∀ u ∈ Set.Ioo c d, 0 ≤ T' u) (hca : T c = a) (hdb : T d = b) :
    ∫ x in a..b, g x = ∫ u in c..d, T' u • g (T u) := by
  have h := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg (g := g)
    (by rwa [Set.uIcc_of_le hcd])
    (by simpa [min_eq_left hcd, max_eq_right hcd] using hT')
    (by simpa [min_eq_left hcd, max_eq_right hcd] using hpos)
  simpa [hca, hdb] using h.symm

/-- Repaired oriented `1`-dimensional change of variables for a nonincreasing substitution
(`T' ≤ 0`): `∫_{T d}^{T c} g(x) dx = ∫_d^c T'(u) • g(T(u)) du`. -/
theorem changeOfVariables_unidim_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T T' : ℝ → ℝ} {g : ℝ → E} {a b c d : ℝ} (hcd : c ≤ d)
    (hT : ContinuousOn T (Set.Icc c d)) (hT' : ∀ u ∈ Set.Ioo c d, HasDerivAt T (T' u) u)
    (hneg : ∀ u ∈ Set.Ioo c d, T' u ≤ 0) (hcb : T c = b) (hda : T d = a) :
    ∫ x in a..b, g x = ∫ u in d..c, T' u • g (T u) := by
  have h := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonpos (g := g)
    (by rwa [Set.uIcc_of_ge hcd])
    (by simpa [min_eq_right hcd, max_eq_left hcd] using hT')
    (by simpa [min_eq_right hcd, max_eq_left hcd] using hneg)
  simpa [hda, hcb] using h.symm

/-- Equivalent negated-limits form for a nonincreasing substitution (`T' ≤ 0`):
`∫_{T d}^{T c} g(x) dx = - ∫_c^d T'(u) • g(T(u)) du`. -/
theorem changeOfVariables_unidim_neg_eq_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T T' : ℝ → ℝ} {g : ℝ → E} {a b c d : ℝ} (hcd : c ≤ d)
    (hT : ContinuousOn T (Set.Icc c d)) (hT' : ∀ u ∈ Set.Ioo c d, HasDerivAt T (T' u) u)
    (hneg : ∀ u ∈ Set.Ioo c d, T' u ≤ 0) (hcb : T c = b) (hda : T d = a) :
    ∫ x in a..b, g x = - ∫ u in c..d, T' u • g (T u) := by
  rw [changeOfVariables_unidim_neg hcd hT hT' hneg hcb hda, intervalIntegral.integral_symm]

/-- Erratum counterexample: a smooth bijection `T : ℝ → ℝ` (`T u = u ^ 3`) can have
`deriv T 0 = 0`, refuting the claim that bijectivity forces a nonvanishing derivative. -/
theorem unidim_bijective_deriv_zero_counterexample :
    ∃ T : ℝ → ℝ, Function.Bijective T ∧ Differentiable ℝ T ∧ deriv T 0 = 0 := by
  refine ⟨fun u ↦ u ^ 3, ⟨(Odd.strictMono_pow (by decide : Odd 3)).injective, fun y ↦ ?_⟩,
    fun u ↦ (hasDerivAt_pow 3 u).differentiableAt, ?_⟩
  · by_cases hy : 0 ≤ y
    · refine ⟨y ^ (1 / 3 : ℝ), ?_⟩
      dsimp only
      rw [← Real.rpow_natCast (y ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul hy]
      norm_num
    · push Not at hy
      refine ⟨-((-y) ^ (1 / 3 : ℝ)), ?_⟩
      dsimp only
      have hpow : ((-y) ^ (1 / 3 : ℝ)) ^ 3 = -y := by
        rw [← Real.rpow_natCast ((-y) ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul (by linarith)]
        norm_num
      have hneg : (-((-y) ^ (1 / 3 : ℝ))) ^ 3 = -(((-y) ^ (1 / 3 : ℝ)) ^ 3) := by ring
      rw [hneg, hpow]
      ring
  · have hd : HasDerivAt (fun u : ℝ ↦ u ^ 3) (3 * (0 : ℝ) ^ 2) 0 := by
      simpa using hasDerivAt_pow 3 (0 : ℝ)
    simp [hd.deriv]

/-- Erratum counterexample: for `g = 1`, `[a, b] = [0, 1]`, and `T u = 1 - u`, the true integral
equals `1`, whereas `- ∫_{T⁻¹(0)}^{T⁻¹(1)} g(T(u)) T'(u) du` and
`∫_{T⁻¹(1)}^{T⁻¹(0)} g(T(u)) T'(u) du` both equal `-1`. -/
theorem unidim_neg_orientation_counterexample :
    let T : ℝ → ℝ := fun u ↦ 1 - u
    let T' : ℝ → ℝ := fun _ ↦ -1
    let g : ℝ → ℝ := fun _ ↦ 1
    (∀ u, HasDerivAt T (T' u) u) ∧ (∀ u, T' u < 0) ∧ T 0 = 1 ∧ T 1 = 0 ∧
      (∫ x in (0 : ℝ)..1, g x) = 1 ∧
      -(∫ u in (1 : ℝ)..0, g (T u) * T' u) = -1 ∧
      (∫ u in (0 : ℝ)..1, g (T u) * T' u) = -1 ∧
      (∫ x in (0 : ℝ)..1, g x) ≠ -(∫ u in (1 : ℝ)..0, g (T u) * T' u) := by
  refine ⟨fun u ↦ ?_, fun _ ↦ by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · simpa using (hasDerivAt_id u).const_sub (1 : ℝ)
  · simp
  · rw [intervalIntegral.integral_symm]; simp
  · simp
  · rw [intervalIntegral.integral_symm]; simp; norm_num

/-! ## Unidimensional Substitution Example -/

private theorem sin_sq_image_Ioo :
    (fun u : ℝ ↦ (Real.sin u) ^ 2) '' Set.Ioo 0 (Real.pi / 2) = Set.Ioo 0 1 := by
  ext x
  constructor
  · rintro ⟨u, ⟨hu0, huπ⟩, rfl⟩
    have hs0 : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu0 (by linarith [Real.pi_pos])
    have hs1 : Real.sin u < 1 := by
      rw [← Real.sin_pi_div_two]
      exact Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], huπ.le⟩
        ⟨by linarith [Real.pi_pos], le_rfl⟩ huπ
    exact ⟨sq_pos_of_pos hs0, by nlinarith⟩
  · rintro ⟨hx0, hx1⟩
    refine ⟨Real.arcsin (Real.sqrt x), ⟨Real.arcsin_pos.mpr (Real.sqrt_pos.mpr hx0),
      Real.arcsin_lt_pi_div_two.mpr ((Real.sqrt_lt' zero_lt_one).mpr (by simpa using hx1))⟩, ?_⟩
    dsimp only
    rw [Real.sin_arcsin (by linarith [Real.sqrt_nonneg x]) (Real.sqrt_le_one.mpr hx1.le),
      Real.sq_sqrt hx0.le]

private theorem sin_sq_injOn_Ioo :
    Set.InjOn (fun u : ℝ ↦ (Real.sin u) ^ 2) (Set.Ioo 0 (Real.pi / 2)) := by
  intro u hu v hv huv
  have hu_mem : u ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos, hu.1], hu.2.le⟩
  have hv_mem : v ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos, hv.1], hv.2.le⟩
  have hus : 0 ≤ Real.sin u :=
    (Real.sin_pos_of_pos_of_lt_pi hu.1 (by linarith [Real.pi_pos, hu.2])).le
  have hvs : 0 ≤ Real.sin v :=
    (Real.sin_pos_of_pos_of_lt_pi hv.1 (by linarith [Real.pi_pos, hv.2])).le
  have hsq : Real.sin u = Real.sin v := by nlinarith [sq_nonneg (Real.sin u - Real.sin v)]
  exact Real.strictMonoOn_sin.injOn hu_mem hv_mem hsq

/-- Evaluation of `∫_{(0,1)} (√(x (1 - x)))⁻¹ dx = π` via the substitution `T u = (sin u) ^ 2`
on `(0, π / 2)`. -/
theorem example1_integral_Ioo :
    ∫ x in Set.Ioo (0 : ℝ) 1, (Real.sqrt (x * (1 - x)))⁻¹ = Real.pi := by
  let T : ℝ → ℝ := fun u ↦ (Real.sin u) ^ 2
  let T' : ℝ → ℝ := fun u ↦ 2 * Real.sin u * Real.cos u
  have hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) (Real.pi / 2), HasDerivWithinAt T (T' u)
      (Set.Ioo (0 : ℝ) (Real.pi / 2)) u := fun u _ ↦ by
    have heq : 2 * Real.sin u ^ 1 * Real.cos u = T' u := by ring
    exact (heq ▸ (Real.hasDerivAt_sin u).pow 2).hasDerivWithinAt
  have hchg := changeOfVariables_unidim_abs measurableSet_Ioo hderiv sin_sq_injOn_Ioo
    (fun x ↦ (Real.sqrt (x * (1 - x)))⁻¹)
  rw [sin_sq_image_Ioo] at hchg
  rw [hchg]
  have hcongr : Set.EqOn (fun u ↦ |T' u| • (Real.sqrt (T u * (1 - T u)))⁻¹) (fun _ ↦ (2 : ℝ))
      (Set.Ioo (0 : ℝ) (Real.pi / 2)) := by
    intro u hu
    have hs : 0 < Real.sin u :=
      Real.sin_pos_of_pos_of_lt_pi hu.1 (by linarith [Real.pi_pos, hu.2])
    have hc : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hu.1], hu.2⟩
    have hsq : Real.sqrt (T u * (1 - T u)) = Real.sin u * Real.cos u := by
      change Real.sqrt ((Real.sin u) ^ 2 * (1 - (Real.sin u) ^ 2)) = _
      have h1ms : 1 - (Real.sin u) ^ 2 = (Real.cos u) ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq u]
      rw [h1ms, ← mul_pow, Real.sqrt_sq (mul_pos hs hc).le]
    simp only [smul_eq_mul, T']
    rw [abs_of_pos (mul_pos (mul_pos zero_lt_two hs) hc), hsq]
    have hne : Real.sin u * Real.cos u ≠ 0 := (mul_pos hs hc).ne'
    field_simp [hne]
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, setIntegral_const, smul_eq_mul,
    Measure.real_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
  ring

/-- Evaluation of `∫ x in (0 : ℝ)..1, (√(x (1 - x)))⁻¹ = π` as an interval integral. -/
theorem example1_intervalIntegral :
    ∫ x in (0 : ℝ)..1, (Real.sqrt (x * (1 - x)))⁻¹ = Real.pi := by
  rw [intervalIntegral.integral_of_le zero_le_one,
    ← setIntegral_congr_set (Ioo_ae_eq_Ioc (a := (0 : ℝ)) (b := 1))]
  exact example1_integral_Ioo

/-! ## Planar Case, Polar Transformation, and Ray Errata -/

/-- Planar change-of-variables formula on `ℝ × ℝ`. -/
theorem changeOfVariables_planar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) {T : ℝ × ℝ → ℝ × ℝ}
    {DT : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ × ℝ}
    (hDT : ∀ u ∈ S, HasFDerivWithinAt T (DT u) S u) (hT : Set.InjOn T S) (g : ℝ × ℝ → E) :
    ∫ x in T '' S, g x = ∫ u in S, |(DT u).det| • g (T u) :=
  integral_image_eq_integral_abs_det_fderiv_smul volume hS hDT hT g

/-- Polar coordinate map `T(r, θ) = (r cos θ, r sin θ)`. -/
@[nolint defsWithUnderscore]
def polarMap (r θ : ℝ) : ℝ × ℝ :=
  (r * Real.cos θ, r * Real.sin θ)

theorem polarMap_def : polarMap = fun r θ ↦ (r * Real.cos θ, r * Real.sin θ) := by rfl

@[simp]
theorem polarMap_apply (r θ : ℝ) : polarMap r θ = (r * Real.cos θ, r * Real.sin θ) := by rfl

/-- Uncurried `polarMap` coincides with Mathlib's `polarCoord.symm`. -/
theorem uncurry_polarMap_eq_polarCoord_symm : Function.uncurry polarMap = polarCoord.symm := by
  ext p <;> rfl

/-- Fréchet derivative of `Function.uncurry polarMap`. -/
theorem hasFDerivAt_polarMap (p : ℝ × ℝ) :
    HasFDerivAt (Function.uncurry polarMap) (fderivPolarCoordSymm p) p := by
  rw [uncurry_polarMap_eq_polarCoord_symm]
  exact hasFDerivAt_polarCoord_symm p

/-- Exact `fderiv` of `Function.uncurry polarMap`. -/
theorem fderiv_polarMap (p : ℝ × ℝ) :
    fderiv ℝ (Function.uncurry polarMap) p = fderivPolarCoordSymm p :=
  (hasFDerivAt_polarMap p).fderiv

/-- Jacobian determinant of the polar transformation: `det DT(r, θ) = r`. -/
theorem det_fderiv_polarMap (r θ : ℝ) :
    (fderiv ℝ (Function.uncurry polarMap) (r, θ)).det = r := by
  rw [fderiv_polarMap (r, θ), det_fderivPolarCoordSymm]

/-- Constant-radius curve `polarMap r ·` lies on the circle `x ^ 2 + y ^ 2 = r ^ 2`. -/
theorem polarMap_circle (r θ : ℝ) : (polarMap r θ).1 ^ 2 + (polarMap r θ).2 ^ 2 = r ^ 2 := by
  simp only [polarMap_apply]
  calc (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2
      = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
    _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]

/-- Repaired ray identity: `θ = π / 4` maps to `(r * √2 / 2, r * √2 / 2)` on `y = x`. -/
theorem polarMap_ray_quarter_pi (r : ℝ) :
    polarMap r (Real.pi / 4) = (r * Real.sqrt 2 / 2, r * Real.sqrt 2 / 2) := by
  simp only [polarMap_apply, Real.cos_pi_div_four, Real.sin_pi_div_four]
  ext <;> ring

/-- Repaired ray identity: `θ = 3 * π / 4` maps to `(-(r * √2 / 2), r * √2 / 2)` on `y = -x`. -/
theorem polarMap_ray_three_quarter_pi (r : ℝ) :
    polarMap r (3 * Real.pi / 4) = (-(r * Real.sqrt 2 / 2), r * Real.sqrt 2 / 2) := by
  have h34 : 3 * Real.pi / 4 = Real.pi - Real.pi / 4 := by ring
  simp only [polarMap_apply, h34, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_four,
    Real.sin_pi_div_four]
  ext <;> ring

/-- Exact value of `polarMap` at `θ = π / 2`: `(0, r)`. -/
theorem polarMap_ray_pi_div_two (r : ℝ) : polarMap r (Real.pi / 2) = (0, r) := by
  simp [Real.cos_pi_div_two, Real.sin_pi_div_two]

/-- Exact value of `polarMap` at `θ = 3 * π / 2`: `(0, -r)`. -/
theorem polarMap_ray_three_pi_div_two (r : ℝ) : polarMap r (3 * Real.pi / 2) = (0, -r) := by
  have h32 : 3 * Real.pi / 2 = Real.pi + Real.pi / 2 := by ring
  simp [h32, Real.cos_add, Real.sin_add, Real.cos_pi_div_two, Real.sin_pi_div_two]

private theorem ne_zero_of_mul_sqrt_two_div_two {r c : ℝ} (hc : c = 1 ∨ c = -1)
    (h : 0 = c * (r * Real.sqrt 2 / 2)) : r = 0 := by
  have hsqrt : Real.sqrt 2 ≠ 0 := by positivity
  rcases hc with rfl | rfl
  · have h2 : r * Real.sqrt 2 = 0 := by linarith
    exact (mul_eq_zero.mp h2).resolve_right hsqrt
  · have h2 : r * Real.sqrt 2 = 0 := by linarith
    exact (mul_eq_zero.mp h2).resolve_right hsqrt

/-- Erratum counterexample: for any `r ≠ 0`, `polarMap r (π / 2)` does not equal
`(r * √2 / 2, r * √2 / 2)`. -/
theorem polarMap_ray_pi_div_two_counterexample :
    ∀ r : ℝ, r ≠ 0 → polarMap r (Real.pi / 2) ≠ (r * Real.sqrt 2 / 2, r * Real.sqrt 2 / 2) := by
  intro r hr h
  rw [polarMap_ray_pi_div_two] at h
  exact hr (ne_zero_of_mul_sqrt_two_div_two (Or.inl rfl) (by simpa using congrArg Prod.fst h))

/-- Erratum counterexample: for any `r ≠ 0`, `polarMap r (3 * π / 2)` does not equal
`(-(r * √2 / 2), r * √2 / 2)`. -/
theorem polarMap_ray_three_pi_div_two_counterexample :
    ∀ r : ℝ, r ≠ 0 →
      polarMap r (3 * Real.pi / 2) ≠ (-(r * Real.sqrt 2 / 2), r * Real.sqrt 2 / 2) := by
  intro r hr h
  rw [polarMap_ray_three_pi_div_two] at h
  exact hr (ne_zero_of_mul_sqrt_two_div_two (Or.inr rfl)
    (by simpa [neg_div] using congrArg Prod.fst h))

/-- Disk integral in polar coordinates: for `0 ≤ a` and `g` integrable on the closed disk
`x ^ 2 + y ^ 2 ≤ a ^ 2`,
`∫ p in {x ^ 2 + y ^ 2 ≤ a ^ 2}, g p = ∫ θ in 0..2 * π, ∫ r in 0..a, r • g (polarMap r θ)`. -/
theorem integral_disk_polar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : ℝ} (ha : 0 ≤ a) {g : ℝ × ℝ → E}
    (hg : IntegrableOn g {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ a ^ 2}) :
    ∫ p in {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ a ^ 2}, g p =
      ∫ θ in (0 : ℝ)..2 * Real.pi, ∫ r in (0 : ℝ)..a, r • g (polarMap r θ) := by
  let D : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ a ^ 2}
  have hD_meas : MeasurableSet D :=
    measurableSet_le ((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2))
      measurable_const
  let f : ℝ × ℝ → E := D.indicator g
  have hf_int : Integrable f volume := (integrable_indicator_iff hD_meas).mpr hg
  rw [(integral_indicator hD_meas).symm, ← integral_comp_polarCoord_symm f]
  let R : Set (ℝ × ℝ) := Set.Ioc 0 a ×ˢ Set.Ioo (-Real.pi) Real.pi
  have hR_sub : R ⊆ polarCoord.target := fun p hp ↦ ⟨hp.1.1, hp.2⟩
  have hR_meas : MeasurableSet R := measurableSet_Ioc.prod measurableSet_Ioo
  have hcirc_symm : ∀ p : ℝ × ℝ,
      (polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2 = p.1 ^ 2 := fun p ↦ by
    rw [← uncurry_polarMap_eq_polarCoord_symm, Function.uncurry_apply_pair, polarMap_circle]
  have hind : Set.EqOn (fun p : ℝ × ℝ ↦ p.1 • f (polarCoord.symm p))
      (R.indicator (fun p ↦ p.1 • g (polarMap p.1 p.2))) polarCoord.target := by
    intro p hp
    by_cases hpR : p ∈ R
    · have hpD : polarCoord.symm p ∈ D := by
        change (polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2 ≤ a ^ 2
        rw [hcirc_symm p]
        exact sq_le_sq' (by linarith [hpR.1.1]) hpR.1.2
      simp only [Set.indicator_of_mem hpR, f, Set.indicator_of_mem hpD]; rfl
    · have hp_not_D : polarCoord.symm p ∉ D := fun hpD ↦ hpR ⟨⟨hp.1, by
        change (polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2 ≤ a ^ 2 at hpD
        rw [hcirc_symm p] at hpD
        nlinarith [sq_nonneg (p.1 - a)]⟩, hp.2⟩
      simp only [Set.indicator_of_notMem hpR, f, Set.indicator_of_notMem hp_not_D, smul_zero]
  have htarget_meas : MeasurableSet polarCoord.target := polarCoord.open_target.measurableSet
  rw [setIntegral_congr_fun htarget_meas hind,
    setIntegral_indicator hR_meas, inter_eq_self_of_subset_right hR_sub]
  have h_abs_int :
      IntegrableOn (fun p : ℝ × ℝ ↦ |(fderivPolarCoordSymm p).det| • f (polarCoord.symm p))
        polarCoord.target := by
    rw [← integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume htarget_meas
      (fun p _ ↦ (hasFDerivAt_polarCoord_symm p).hasFDerivWithinAt) polarCoord.symm.injOn]
    exact hf_int.integrableOn
  have hR_int : IntegrableOn (fun p : ℝ × ℝ ↦ p.1 • g (polarMap p.1 p.2)) R := by
    refine (h_abs_int.mono_set hR_sub).congr_fun (fun p hp ↦ ?_) hR_meas
    have hpD : polarCoord.symm p ∈ D := by
      change (polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2 ≤ a ^ 2
      rw [hcirc_symm p]; exact sq_le_sq' (by linarith [hp.1.1]) hp.1.2
    dsimp only
    rw [det_fderivPolarCoordSymm, abs_of_pos hp.1.1]
    simp only [f, Set.indicator_of_mem hpD]
    rfl
  have h_fub : ∫ p in R, p.1 • g (polarMap p.1 p.2) =
      ∫ θ in Set.Ioo (-Real.pi) Real.pi, ∫ r in Set.Ioc 0 a, r • g (polarMap r θ) := by
    have hR' : R = Set.Ioc 0 a ×ˢ Set.Ioo (-Real.pi) Real.pi := rfl
    rw [hR', Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact integral_prod_symm (fun p : ℝ × ℝ ↦ p.1 • g (polarMap p.1 p.2))
      (by rwa [Measure.prod_restrict, ← Measure.volume_eq_prod])
  rw [h_fub]
  have h_inner : (fun θ ↦ ∫ r in Set.Ioc 0 a, r • g (polarMap r θ)) =
      fun θ ↦ ∫ r in (0 : ℝ)..a, r • g (polarMap r θ) :=
    funext fun θ ↦ (intervalIntegral.integral_of_le ha).symm
  rw [h_inner, setIntegral_congr_set (Ioo_ae_eq_Ioc (a := -Real.pi) (b := Real.pi)),
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  let H : ℝ → E := fun θ ↦ ∫ r in (0 : ℝ)..a, r • g (polarMap r θ)
  have hper : Function.Periodic H (2 * Real.pi) := fun θ ↦
    intervalIntegral.integral_congr fun r _ ↦ by
      simp only [polarMap_apply, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hshift := hper.intervalIntegral_add_eq (-Real.pi) 0
  rw [(by ring : -Real.pi + 2 * Real.pi = Real.pi),
    (by ring : (0 : ℝ) + 2 * Real.pi = 2 * Real.pi)] at hshift
  exact hshift

/-! ## Tridimensional (Spatial) Case -/

/-- Tridimensional (spatial) change-of-variables formula on `ℝ × ℝ × ℝ`. -/
theorem changeOfVariables_spatial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set (ℝ × ℝ × ℝ)} (hS : MeasurableSet S) {T : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    {DT : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ}
    (hDT : ∀ u ∈ S, HasFDerivWithinAt T (DT u) S u) (hT : Set.InjOn T S) (g : ℝ × ℝ × ℝ → E) :
    ∫ x in T '' S, g x = ∫ u in S, |(DT u).det| • g (T u) := by
  have : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  exact integral_image_eq_integral_abs_det_fderiv_smul volume hS hDT hT g

/-! ## Planar Probability Density Transformation -/

private theorem aemeasurable_jacobian_density {S R : Set (ℝ × ℝ)} (hS : MeasurableSet S)
    (hR : MeasurableSet R) {T : ℝ × ℝ → ℝ × ℝ} {DT : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ × ℝ}
    (hDT : ∀ p ∈ S, HasFDerivWithinAt T (DT p) S p) (hT : Set.InjOn T S)
    (hMaps : Set.MapsTo T S R) {fXY : ℝ × ℝ → ℝ}
    (hfXY : AEMeasurable fXY (volume.restrict R)) :
    AEMeasurable (Set.indicator S (fun p ↦ ENNReal.ofReal (fXY (T p) * |(DT p).det|)))
      volume := by
  let f' : ℝ × ℝ → ℝ := hfXY.mk fXY
  have hN_null : volume.restrict R {q | fXY q ≠ f' q} = 0 := ae_iff.mp hfXY.ae_eq_mk
  obtain ⟨M, hM_sub, hM_meas, hM_zero⟩ := exists_measurable_superset_of_null hN_null
  have hMN : volume (R ∩ M) = 0 := by
    rwa [Measure.restrict_apply hM_meas, Set.inter_comm] at hM_zero
  have hT_cont : ContinuousOn T S :=
    fun p hp ↦ (hDT p hp).differentiableWithinAt.continuousWithinAt
  let T₀ : ℝ × ℝ → ℝ × ℝ := by classical exact S.piecewise T 0
  have hT₀ : Measurable T₀ := by
    classical exact ContinuousOn.measurable_piecewise hT_cont continuous_zero.continuousOn hS
  have hpre_eq : S ∩ T ⁻¹' (R ∩ M) = S ∩ T₀ ⁻¹' (R ∩ M) := by
    ext p
    by_cases hp : p ∈ S
    · have hp0 : T₀ p = T p := by classical exact Set.piecewise_eq_of_mem S T 0 hp
      simp [hp, hp0]
    · simp [hp]
  have hpre_meas : MeasurableSet (S ∩ T ⁻¹' (R ∩ M)) :=
    hpre_eq ▸ hS.inter (hT₀ (hR.inter hM_meas))
  have hDT_sub : ∀ p ∈ S ∩ T ⁻¹' (R ∩ M),
      HasFDerivWithinAt T (DT p) (S ∩ T ⁻¹' (R ∩ M)) p :=
    fun p hp ↦ (hDT p hp.1).mono inter_subset_left
  have hint : ∫⁻ p in S ∩ T ⁻¹' (R ∩ M), ENNReal.ofReal |(DT p).det| = 0 := by
    rw [lintegral_abs_det_fderiv_eq_addHaar_image volume hpre_meas hDT_sub
      (hT.mono inter_subset_left)]
    have himg : T '' (S ∩ T ⁻¹' (R ∩ M)) ⊆ R ∩ M :=
      (Set.image_mono inter_subset_right).trans (Set.image_preimage_subset T (R ∩ M))
    exact le_antisymm ((measure_mono himg).trans hMN.le) zero_le
  have hdet_zero := (lintegral_eq_zero_iff'
    (aemeasurable_ofReal_abs_det_fderivWithin volume hpre_meas hDT_sub)).mp hint
  have hdet_ae : ∀ᵐ p ∂volume, p ∈ S ∩ T ⁻¹' (R ∩ M) → (DT p).det = 0 := by
    filter_upwards [(ae_restrict_iff' hpre_meas).mp hdet_zero] with p hp hmem
    have h0 := hp hmem
    rw [Pi.zero_apply, ENNReal.ofReal_eq_zero] at h0
    exact abs_nonpos_iff.mp h0
  have hae : Set.indicator S (fun p ↦ ENNReal.ofReal (f' (T₀ p) * |(DT p).det|)) =ᵐ[volume]
      Set.indicator S (fun p ↦ ENNReal.ofReal (fXY (T p) * |(DT p).det|)) := by
    filter_upwards [hdet_ae] with p hp
    by_cases hpS : p ∈ S
    · simp only [Set.indicator_of_mem hpS]
      have hp0 : T₀ p = T p := by classical exact Set.piecewise_eq_of_mem S T 0 hpS
      rw [hp0]
      by_cases hpM : T p ∈ R ∩ M
      · simp [hp ⟨hpS, hpM⟩]
      · have hnotM : T p ∉ M := fun h ↦ hpM ⟨hMaps hpS, h⟩
        rw [show fXY (T p) = f' (T p) by by_contra hne; exact hnotM (hM_sub hne)]
    · simp [hpS]
  have h_restr :
      AEMeasurable (fun p ↦ ENNReal.ofReal (f' (T₀ p) * |(DT p).det|)) (volume.restrict S) := by
    have h2 : AEMeasurable (fun p ↦ |(DT p).det|) (volume.restrict S) :=
      ((aemeasurable_ofReal_abs_det_fderivWithin volume hS hDT).ennreal_toReal).congr
        (ae_of_all _ fun p ↦ ENNReal.toReal_ofReal (abs_nonneg _))
    exact ((hfXY.measurable_mk.comp hT₀).aemeasurable.mul h2).ennreal_ofReal
  exact ((aemeasurable_indicator_iff hS).mpr h_restr).congr hae

/-- Pushforward law of `Φ(X, Y)` under a planar diffeomorphism `T : S → R` with inverse `Φ`. -/
theorem hasLaw_map_of_diffeo_prod {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {fXY : ℝ × ℝ → ℝ} {S R : Set (ℝ × ℝ)}
    (hS : MeasurableSet S) (hR : MeasurableSet R)
    {T Φ : ℝ × ℝ → ℝ × ℝ} {DT : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ × ℝ}
    (hBij : Set.BijOn T S R) (hPhiT : ∀ p ∈ S, Φ (T p) = p)
    (hDT : ∀ p ∈ S, HasFDerivWithinAt T (DT p) S p)
    (hfXY_meas : AEMeasurable fXY (volume.restrict R)) (hfXY_nonneg : ∀ q ∈ R, 0 ≤ fXY q)
    (hΦ_meas : AEMeasurable Φ (volume.restrict R))
    (hXY : HasLaw (fun ω ↦ (X ω, Y ω))
      (volume.withDensity (Set.indicator R (fun q ↦ ENNReal.ofReal (fXY q)))) P) :
    HasLaw (fun ω ↦ Φ (X ω, Y ω))
      (volume.withDensity
        (Set.indicator S (fun p ↦ ENNReal.ofReal (fXY (T p) * |(DT p).det|)))) P := by
  let ρ : ℝ × ℝ → ℝ≥0∞ := Set.indicator R (fun q ↦ ENNReal.ofReal (fXY q))
  have hρ_ae : AEMeasurable ρ volume :=
    (aemeasurable_indicator_iff hR).mpr hfXY_meas.ennreal_ofReal
  have h_ac : volume.withDensity ρ ≪ volume.restrict R := by
    refine Measure.AbsolutelyContinuous.mk fun A hA hA0 ↦ ?_
    rw [withDensity_apply _ hA]
    have hA_inter : volume (A ∩ R) = 0 := by rwa [Measure.restrict_apply hA] at hA0
    have hind : (fun q ↦ ρ q) =ᵐ[volume.restrict A] 0 := by
      refine (ae_restrict_iff' hA).mpr (ae_iff.mpr (measure_mono_null (fun q hq ↦ ?_) hA_inter))
      simp only [Set.mem_ofPred_eq, not_imp] at hq
      refine ⟨hq.1, ?_⟩
      by_contra hqR
      exact hq.2 (Set.indicator_of_notMem hqR _)
    simp [lintegral_congr_ae hind]
  have hΦ_wd : AEMeasurable Φ (volume.withDensity ρ) := hΦ_meas.mono_ac h_ac
  refine ⟨(hXY.map_eq ▸ hΦ_wd).comp_aemeasurable hXY.aemeasurable, ?_⟩
  have hmap : P.map (fun ω ↦ Φ (X ω, Y ω)) = (volume.withDensity ρ).map Φ := by
    rw [← Function.comp_def Φ (fun ω ↦ (X ω, Y ω)),
      ← AEMeasurable.map_map_of_aemeasurable (hXY.map_eq ▸ hΦ_wd) hXY.aemeasurable, hXY.map_eq]
  rw [hmap]
  ext B hB
  have hρ_lt : ∀ᵐ q ∂volume, ρ q < ∞ := ae_of_all _ fun q ↦ by
    by_cases hq : q ∈ R <;> simp [ρ, hq, ENNReal.ofReal_lt_top]
  rw [← lintegral_indicator_one hB,
    lintegral_map' (f := B.indicator 1) (measurable_const.indicator hB).aemeasurable hΦ_wd,
    lintegral_withDensity_eq_lintegral_mul_non_measurable₀ volume hρ_ae hρ_lt]
  simp only [Pi.mul_apply]
  have h1 : (∫⁻ q, ρ q * B.indicator 1 (Φ q)) =
      ∫⁻ q in R, ENNReal.ofReal (fXY q) * B.indicator 1 (Φ q) := by
    rw [← lintegral_indicator hR]
    exact lintegral_congr fun q ↦ by by_cases hq : q ∈ R <;> simp [ρ, hq]
  rw [h1, ← hBij.image_eq,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS hDT hBij.injOn]
  have h2 : ∫⁻ p in S,
      ENNReal.ofReal |(DT p).det| * (ENNReal.ofReal (fXY (T p)) * B.indicator 1 (Φ (T p))) =
      ∫⁻ p in S, ENNReal.ofReal (fXY (T p) * |(DT p).det|) * B.indicator 1 p := by
    refine setLIntegral_congr_fun hS fun p hp ↦ ?_
    rw [hPhiT p hp, ← mul_assoc,
      mul_comm (ENNReal.ofReal |(DT p).det|) (ENNReal.ofReal (fXY (T p))),
      ← ENNReal.ofReal_mul (hfXY_nonneg (T p) (hBij.mapsTo hp))]
  rw [h2, ← lintegral_indicator hS, withDensity_apply _ hB, ← lintegral_indicator hB]
  exact lintegral_congr fun p ↦ by by_cases hp : p ∈ S <;> by_cases hpB : p ∈ B <;> simp [hp, hpB]

/-- Existence of a PDF for `Φ(X, Y)` against `volume : Measure (ℝ × ℝ)` from the joint law of
`(X, Y)`. -/
theorem hasPDF_map_of_diffeo_prod {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {fXY : ℝ × ℝ → ℝ} {S R : Set (ℝ × ℝ)}
    (hS : MeasurableSet S) (hR : MeasurableSet R)
    {T Φ : ℝ × ℝ → ℝ × ℝ} {DT : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ × ℝ}
    (hBij : Set.BijOn T S R) (hPhiT : ∀ p ∈ S, Φ (T p) = p)
    (hDT : ∀ p ∈ S, HasFDerivWithinAt T (DT p) S p)
    (hfXY_meas : AEMeasurable fXY (volume.restrict R)) (hfXY_nonneg : ∀ q ∈ R, 0 ≤ fXY q)
    (hΦ_meas : AEMeasurable Φ (volume.restrict R))
    (hXY : HasLaw (fun ω ↦ (X ω, Y ω))
      (volume.withDensity (Set.indicator R (fun q ↦ ENNReal.ofReal (fXY q)))) P) :
    HasPDF (fun ω ↦ Φ (X ω, Y ω)) P volume :=
  TauCeti.Probability.hasPDF_of_hasLaw_withDensity
    (aemeasurable_jacobian_density hS hR hDT hBij.injOn hBij.mapsTo hfXY_meas)
    (hasLaw_map_of_diffeo_prod hS hR hBij hPhiT hDT hfXY_meas hfXY_nonneg hΦ_meas hXY)

/-- Exact planar PDF change-of-variables formula (`pdf` a.e. equality). -/
theorem pdf_map_of_diffeo_prod {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {fXY : ℝ × ℝ → ℝ} {S R : Set (ℝ × ℝ)}
    (hS : MeasurableSet S) (hR : MeasurableSet R)
    {T Φ : ℝ × ℝ → ℝ × ℝ} {DT : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ × ℝ}
    (hBij : Set.BijOn T S R) (hPhiT : ∀ p ∈ S, Φ (T p) = p)
    (hDT : ∀ p ∈ S, HasFDerivWithinAt T (DT p) S p)
    (hfXY_meas : AEMeasurable fXY (volume.restrict R)) (hfXY_nonneg : ∀ q ∈ R, 0 ≤ fXY q)
    (hΦ_meas : AEMeasurable Φ (volume.restrict R))
    (hXY : HasLaw (fun ω ↦ (X ω, Y ω))
      (volume.withDensity (Set.indicator R (fun q ↦ ENNReal.ofReal (fXY q)))) P) :
    pdf (fun ω ↦ Φ (X ω, Y ω)) P volume =ᵐ[volume]
      Set.indicator S (fun p ↦ ENNReal.ofReal (fXY (T p) * |(DT p).det|)) :=
  TauCeti.Probability.pdf_eq_of_hasLaw_withDensity
    (aemeasurable_jacobian_density hS hR hDT hBij.injOn hBij.mapsTo hfXY_meas)
    (hasLaw_map_of_diffeo_prod hS hR hBij hPhiT hDT hfXY_meas hfXY_nonneg hΦ_meas hXY)

private theorem aemeasurable_of_pdf_ae_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {f : ℝ → ℝ} (hf_nonneg : ∀ x, 0 ≤ f x)
    (hpdf : pdf X P volume =ᵐ[volume] fun x ↦ ENNReal.ofReal (f x)) :
    AEMeasurable f volume := by
  refine ⟨fun x ↦ (pdf X P volume x).toReal, (measurable_pdf X P volume).ennreal_toReal, ?_⟩
  filter_upwards [hpdf] with x hx
  rw [hx, ENNReal.toReal_ofReal (hf_nonneg x)]

private theorem aemeasurable_prod_mul_of_pdf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {fX fY : ℝ → ℝ} {R : Set (ℝ × ℝ)}
    (hX_pdf : pdf X P volume =ᵐ[volume] fun x ↦ ENNReal.ofReal (fX x))
    (hY_pdf : pdf Y P volume =ᵐ[volume] fun y ↦ ENNReal.ofReal (fY y))
    (hfX_nonneg : ∀ x, 0 ≤ fX x) (hfY_nonneg : ∀ y, 0 ≤ fY y) :
    AEMeasurable (fun q : ℝ × ℝ ↦ fX q.1 * fY q.2) (volume.restrict R) := by
  have h1 : AEMeasurable (fun q : ℝ × ℝ ↦ fX q.1) volume := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    exact (aemeasurable_of_pdf_ae_eq hfX_nonneg hX_pdf).comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst
  have h2 : AEMeasurable (fun q : ℝ × ℝ ↦ fY q.2) volume := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    exact (aemeasurable_of_pdf_ae_eq hfY_nonneg hY_pdf).comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_snd
  exact (h1.mul h2).restrict

private theorem hasLaw_prod_of_indep_hasPDF {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X Y : Ω → ℝ} (hX : HasPDF X P volume) (hY : HasPDF Y P volume)
    (hIndep : IndepFun X Y P) {fX fY : ℝ → ℝ} {R : Set (ℝ × ℝ)} (hR : MeasurableSet R)
    (hX_pdf : pdf X P volume =ᵐ[volume] fun x ↦ ENNReal.ofReal (fX x))
    (hY_pdf : pdf Y P volume =ᵐ[volume] fun y ↦ ENNReal.ofReal (fY y))
    (hfX_nonneg : ∀ x, 0 ≤ fX x)
    (hSupp : ∀ᵐ q ∂volume.restrict Rᶜ, fX q.1 * fY q.2 = 0) :
    HasLaw (fun ω ↦ (X ω, Y ω))
      (volume.withDensity (Set.indicator R (fun q ↦ ENNReal.ofReal (fX q.1 * fY q.2)))) P := by
  have hX_law : HasLaw X (volume.withDensity (fun x ↦ ENNReal.ofReal (fX x))) P := by
    let _ := hX
    have h := HasPDF.hasLaw (X := X) (P := P) (μ := volume)
    rwa [withDensity_congr_ae hX_pdf] at h
  have hY_law : HasLaw Y (volume.withDensity (fun y ↦ ENNReal.ofReal (fY y))) P := by
    let _ := hY
    have h := HasPDF.hasLaw (X := Y) (P := P) (μ := volume)
    rwa [withDensity_congr_ae hY_pdf] at h
  have hprod := hIndep.hasLaw_prod hX_law hY_law
  have hX_ae : AEMeasurable (fun x ↦ ENNReal.ofReal (fX x)) volume :=
    (measurable_pdf X P volume).aemeasurable.congr hX_pdf
  have hY_ae : AEMeasurable (fun y ↦ ENNReal.ofReal (fY y)) volume :=
    (measurable_pdf Y P volume).aemeasurable.congr hY_pdf
  have hdens :
      (volume.withDensity (fun x ↦ ENNReal.ofReal (fX x))).prod
          (volume.withDensity (fun y ↦ ENNReal.ofReal (fY y))) =
        volume.withDensity (Set.indicator R (fun q ↦ ENNReal.ofReal (fX q.1 * fY q.2))) := by
    rw [prod_withDensity₀ hX_ae hY_ae, ← Measure.volume_eq_prod ℝ ℝ]
    refine withDensity_congr_ae ?_
    have hmul : (fun q : ℝ × ℝ ↦ ENNReal.ofReal (fX q.1) * ENNReal.ofReal (fY q.2)) =
        fun q : ℝ × ℝ ↦ ENNReal.ofReal (fX q.1 * fY q.2) :=
      funext fun q ↦ (ENNReal.ofReal_mul (hfX_nonneg q.1)).symm
    rw [hmul]
    have hcompl : ∀ᵐ q ∂volume, q ∈ Rᶜ → ENNReal.ofReal (fX q.1 * fY q.2) = 0 := by
      filter_upwards [(ae_restrict_iff' hR.compl).mp hSupp] with q hq hmem
      simp [hq hmem]
    filter_upwards [hcompl] with q hq
    by_cases hqR : q ∈ R
    · simp [hqR]
    · rw [Set.indicator_of_notMem hqR, hq hqR]
  rwa [hdens] at hprod

/-- Joint law of `Φ(X, Y)` for independent real random variables `X, Y` with densities
`fX, fY`. -/
theorem hasLaw_map_of_diffeo_indep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X Y : Ω → ℝ} (hX : HasPDF X P volume) (hY : HasPDF Y P volume)
    (hIndep : IndepFun X Y P) {fX fY : ℝ → ℝ} {S R : Set (ℝ × ℝ)}
    (hS : MeasurableSet S) (hR : MeasurableSet R)
    {T Φ : ℝ × ℝ → ℝ × ℝ} {DT : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ × ℝ}
    (hBij : Set.BijOn T S R) (hPhiT : ∀ p ∈ S, Φ (T p) = p)
    (hDT : ∀ p ∈ S, HasFDerivWithinAt T (DT p) S p)
    (hX_pdf : pdf X P volume =ᵐ[volume] fun x ↦ ENNReal.ofReal (fX x))
    (hY_pdf : pdf Y P volume =ᵐ[volume] fun y ↦ ENNReal.ofReal (fY y))
    (hfX_nonneg : ∀ x, 0 ≤ fX x) (hfY_nonneg : ∀ y, 0 ≤ fY y)
    (hSupp : ∀ᵐ q ∂volume.restrict Rᶜ, fX q.1 * fY q.2 = 0)
    (hΦ_meas : AEMeasurable Φ (volume.restrict R)) :
    HasLaw (fun ω ↦ Φ (X ω, Y ω))
      (volume.withDensity
        (Set.indicator S (fun p ↦ ENNReal.ofReal (fX (T p).1 * fY (T p).2 * |(DT p).det|))))
      P :=
  hasLaw_map_of_diffeo_prod (fXY := fun q ↦ fX q.1 * fY q.2) hS hR hBij hPhiT hDT
    (aemeasurable_prod_mul_of_pdf (R := R) hX_pdf hY_pdf hfX_nonneg hfY_nonneg)
    (fun q _ ↦ mul_nonneg (hfX_nonneg q.1) (hfY_nonneg q.2)) hΦ_meas
    (hasLaw_prod_of_indep_hasPDF hX hY hIndep hR hX_pdf hY_pdf hfX_nonneg hSupp)

/-- Existence of a PDF for `Φ(X, Y)` when `X, Y` are independent with densities `fX, fY`. -/
theorem hasPDF_map_of_diffeo_indep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X Y : Ω → ℝ} (hX : HasPDF X P volume) (hY : HasPDF Y P volume)
    (hIndep : IndepFun X Y P) {fX fY : ℝ → ℝ} {S R : Set (ℝ × ℝ)}
    (hS : MeasurableSet S) (hR : MeasurableSet R)
    {T Φ : ℝ × ℝ → ℝ × ℝ} {DT : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ × ℝ}
    (hBij : Set.BijOn T S R) (hPhiT : ∀ p ∈ S, Φ (T p) = p)
    (hDT : ∀ p ∈ S, HasFDerivWithinAt T (DT p) S p)
    (hX_pdf : pdf X P volume =ᵐ[volume] fun x ↦ ENNReal.ofReal (fX x))
    (hY_pdf : pdf Y P volume =ᵐ[volume] fun y ↦ ENNReal.ofReal (fY y))
    (hfX_nonneg : ∀ x, 0 ≤ fX x) (hfY_nonneg : ∀ y, 0 ≤ fY y)
    (hSupp : ∀ᵐ q ∂volume.restrict Rᶜ, fX q.1 * fY q.2 = 0)
    (hΦ_meas : AEMeasurable Φ (volume.restrict R)) :
    HasPDF (fun ω ↦ Φ (X ω, Y ω)) P volume :=
  hasPDF_map_of_diffeo_prod (fXY := fun q ↦ fX q.1 * fY q.2) hS hR hBij hPhiT hDT
    (aemeasurable_prod_mul_of_pdf (R := R) hX_pdf hY_pdf hfX_nonneg hfY_nonneg)
    (fun q _ ↦ mul_nonneg (hfX_nonneg q.1) (hfY_nonneg q.2)) hΦ_meas
    (hasLaw_prod_of_indep_hasPDF hX hY hIndep hR hX_pdf hY_pdf hfX_nonneg hSupp)

/-- Exact planar density formula for independent random variables:
`pdf (fun ω ↦ Φ (X ω, Y ω)) P volume =ᵐ[volume]` of the Jacobian-transformed product density. -/
theorem pdf_map_of_diffeo_indep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X Y : Ω → ℝ} (hX : HasPDF X P volume) (hY : HasPDF Y P volume)
    (hIndep : IndepFun X Y P) {fX fY : ℝ → ℝ} {S R : Set (ℝ × ℝ)}
    (hS : MeasurableSet S) (hR : MeasurableSet R)
    {T Φ : ℝ × ℝ → ℝ × ℝ} {DT : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ × ℝ}
    (hBij : Set.BijOn T S R) (hPhiT : ∀ p ∈ S, Φ (T p) = p)
    (hDT : ∀ p ∈ S, HasFDerivWithinAt T (DT p) S p)
    (hX_pdf : pdf X P volume =ᵐ[volume] fun x ↦ ENNReal.ofReal (fX x))
    (hY_pdf : pdf Y P volume =ᵐ[volume] fun y ↦ ENNReal.ofReal (fY y))
    (hfX_nonneg : ∀ x, 0 ≤ fX x) (hfY_nonneg : ∀ y, 0 ≤ fY y)
    (hSupp : ∀ᵐ q ∂volume.restrict Rᶜ, fX q.1 * fY q.2 = 0)
    (hΦ_meas : AEMeasurable Φ (volume.restrict R)) :
    pdf (fun ω ↦ Φ (X ω, Y ω)) P volume =ᵐ[volume]
      Set.indicator S (fun p ↦ ENNReal.ofReal (fX (T p).1 * fY (T p).2 * |(DT p).det|)) :=
  pdf_map_of_diffeo_prod (fXY := fun q ↦ fX q.1 * fY q.2) hS hR hBij hPhiT hDT
    (aemeasurable_prod_mul_of_pdf (R := R) hX_pdf hY_pdf hfX_nonneg hfY_nonneg)
    (fun q _ ↦ mul_nonneg (hfX_nonneg q.1) (hfY_nonneg q.2)) hΦ_meas
    (hasLaw_prod_of_indep_hasPDF hX hY hIndep hR hX_pdf hY_pdf hfX_nonneg hSupp)

end

end Papers.arxiv_2609_30529

end
