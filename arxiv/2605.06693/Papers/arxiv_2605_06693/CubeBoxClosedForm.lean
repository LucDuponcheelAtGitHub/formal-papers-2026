module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Irshadullah Khan, Bilal Khan, "A
   Quadratic-Form Representation of the Scalar Casimir Trace from Codimension-Three Riesz
   Reduction", arXiv:2605.06693 (v2), https://arxiv.org/abs/2605.06693. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Bailey–Borwein–Crandall Closed Form of the Reduced Cube Box Integral

Self-contained evaluation of the reduced three-dimensional unit-cube box integral
$$\int_{[-1,1]^3} \frac{(1-|r_1|)(1-|r_2|)(1-|r_3|)}{\sqrt{r_1^2 + r_2^2 + r_3^2}}\,d^3r$$
used in `Papers.arxiv_2605_06693.GreenEnergyCalibration` to prove
`cubeBoxIntegral = cubeBoxIntegralClosedForm`.
-/

public section

open Filter MeasureTheory Set

namespace Papers.arxiv_2605_06693

/-! ### 1. Integrability on $[0, 1]^3$ and $[-1, 1]^3$ -/

private lemma inv_sqrt_sum_sq_le {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    (Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2))⁻¹ ≤
      x ^ (-(1 / 3 : ℝ)) * y ^ (-(1 / 3 : ℝ)) * z ^ (-(1 / 3 : ℝ)) := by
  set u := x ^ (2 / 3 : ℝ)
  set v := y ^ (2 / 3 : ℝ)
  set w := z ^ (2 / 3 : ℝ)
  have hu : 0 < u := Real.rpow_pos_of_pos hx _
  have hv : 0 < v := Real.rpow_pos_of_pos hy _
  have hw : 0 < w := Real.rpow_pos_of_pos hz _
  have hu3 : u ^ 3 = x ^ 2 := by
    dsimp [u]; rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hx.le]; norm_num
  have hv3 : v ^ 3 = y ^ 2 := by
    dsimp [v]; rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hy.le]; norm_num
  have hw3 : w ^ 3 = z ^ 2 := by
    dsimp [w]; rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hz.le]; norm_num
  have ham : 3 * (u * v * w) ≤ x ^ 2 + y ^ 2 + z ^ 2 := by
    have hdiff : 0 ≤ (u + v + w) * ((u - v) ^ 2 + (v - w) ^ 2 + (w - u) ^ 2) := by positivity
    linarith [hu3, hv3, hw3]
  have h1 : u * v * w ≤ x ^ 2 + y ^ 2 + z ^ 2 := by
    linarith [show 0 ≤ u * v * w by positivity]
  have hsq : Real.sqrt (u * v * w) ≤ Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2) := Real.sqrt_le_sqrt h1
  have hpos : 0 < Real.sqrt (u * v * w) := Real.sqrt_pos.mpr (by positivity)
  have hinv : (Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2))⁻¹ ≤ (Real.sqrt (u * v * w))⁻¹ :=
    inv_anti₀ hpos hsq
  have hrew : (Real.sqrt (u * v * w))⁻¹ =
      x ^ (-(1 / 3 : ℝ)) * y ^ (-(1 / 3 : ℝ)) * z ^ (-(1 / 3 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity),
      Real.mul_rpow (by positivity) hw.le, Real.mul_rpow hu.le hv.le]
    dsimp [u, v, w]
    rw [← Real.rpow_mul hx.le, ← Real.rpow_mul hy.le, ← Real.rpow_mul hz.le]
    norm_num
  exact hinv.trans_eq hrew

private lemma integrableOn_abs_rpow_symm :
    IntegrableOn (fun x : ℝ ↦ |x| ^ (-(1 / 3 : ℝ))) (Icc (-1 : ℝ) 1) := by
  have h01 : IntegrableOn (fun x : ℝ ↦ x ^ (-(1 / 3 : ℝ))) (Icc (0 : ℝ) 1) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc,
      ← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hpos : IntegrableOn (fun x : ℝ ↦ |x| ^ (-(1 / 3 : ℝ))) (Icc (0 : ℝ) 1) := by
    refine h01.congr_fun (fun x hx ↦ ?_) measurableSet_Icc
    rw [abs_of_nonneg hx.1]
  have hneg : IntegrableOn (fun x : ℝ ↦ |x| ^ (-(1 / 3 : ℝ))) (Icc (-1 : ℝ) 0) := by
    have hcomp : IntegrableOn (fun x : ℝ ↦ (-x) ^ (-(1 / 3 : ℝ))) (Icc (-1 : ℝ) 0) := by
      have h : IntervalIntegrable (fun x : ℝ ↦ x ^ (-(1 / 3 : ℝ))) volume 0 1 := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
        exact h01.mono_set Ioc_subset_Icc_self
      rw [integrableOn_Icc_iff_integrableOn_Ioc,
        ← intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1 : ℝ) ≤ 0),
        IntervalIntegrable.iff_comp_neg]
      simpa using h.symm
    refine hcomp.congr_fun (fun x hx ↦ ?_) measurableSet_Icc
    rw [abs_of_nonpos hx.2]
  have hunion : Icc (-1 : ℝ) 1 = Icc (-1 : ℝ) 0 ∪ Icc (0 : ℝ) 1 := by
    ext x; simp only [mem_Icc, mem_union]; constructor
    · intro ⟨h1, h2⟩; exact (le_total x 0).imp (fun h ↦ ⟨h1, h⟩) (fun h ↦ ⟨h, h2⟩)
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith
  rw [hunion]
  exact hneg.union hpos

private lemma integrableOn_inv_sqrt_symm_cube :
    IntegrableOn (fun r : ℝ × ℝ × ℝ ↦ (Real.sqrt (r.1 ^ 2 + r.2.1 ^ 2 + r.2.2 ^ 2))⁻¹)
      (Icc (-1 : ℝ) 1 ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) := by
  have h1d := integrableOn_abs_rpow_symm
  have h2d : IntegrableOn (fun q : ℝ × ℝ ↦ |q.1| ^ (-(1 / 3 : ℝ)) * |q.2| ^ (-(1 / 3 : ℝ)))
      (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
    change Integrable _ ((volume.prod volume).restrict (Icc (-1) 1 ×ˢ Icc (-1) 1))
    rw [← Measure.prod_restrict]; exact h1d.mul_prod h1d
  have h3d : IntegrableOn (fun r : ℝ × ℝ × ℝ ↦
        |r.1| ^ (-(1 / 3 : ℝ)) * (|r.2.1| ^ (-(1 / 3 : ℝ)) * |r.2.2| ^ (-(1 / 3 : ℝ))))
      (Icc (-1 : ℝ) 1 ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) := by
    change Integrable _ ((volume.prod (volume.prod volume)).restrict _)
    rw [← Measure.prod_restrict]; exact h1d.mul_prod h2d
  have hm : Measurable fun r : ℝ × ℝ × ℝ ↦ (Real.sqrt (r.1 ^ 2 + r.2.1 ^ 2 + r.2.2 ^ 2))⁻¹ :=
    (by fun_prop : Measurable fun r : ℝ × ℝ × ℝ ↦
      Real.sqrt (r.1 ^ 2 + r.2.1 ^ 2 + r.2.2 ^ 2)).inv
  refine h3d.mono' hm.aestronglyMeasurable ?_
  have h1 : (Icc (-1 : ℝ) 1 \ ({0} : Set ℝ) : Set ℝ) =ᵐ[volume] Icc (-1 : ℝ) 1 :=
    sdiff_null_ae_eq_self (measure_singleton (0 : ℝ))
  have hI_ae : (Icc (-1 : ℝ) 1 ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) =ᵐ[volume]
      ((Icc (-1 : ℝ) 1 \ {0}) ×ˢ ((Icc (-1 : ℝ) 1 \ {0}) ×ˢ (Icc (-1 : ℝ) 1 \ {0}))) := by
    simpa [Measure.volume_eq_prod] using
      (Measure.set_prod_ae_eq h1 (Measure.set_prod_ae_eq h1 h1)).symm
  rw [Measure.restrict_congr_set hI_ae]
  have hm_set : MeasurableSet (Icc (-1 : ℝ) 1 \ ({0} : Set ℝ)) :=
    measurableSet_Icc.diff (measurableSet_singleton 0)
  filter_upwards [ae_restrict_mem (hm_set.prod (hm_set.prod hm_set))] with r hr
  rw [Real.norm_of_nonneg (by positivity)]
  have hx : 0 < |r.1| := abs_pos.mpr (by simpa using hr.1.2)
  have hy : 0 < |r.2.1| := abs_pos.mpr (by simpa using hr.2.1.2)
  have hz : 0 < |r.2.2| := abs_pos.mpr (by simpa using hr.2.2.2)
  calc (Real.sqrt (r.1 ^ 2 + r.2.1 ^ 2 + r.2.2 ^ 2))⁻¹
      = (Real.sqrt (|r.1| ^ 2 + |r.2.1| ^ 2 + |r.2.2| ^ 2))⁻¹ := by simp only [sq_abs]
    _ ≤ |r.1| ^ (-(1 / 3 : ℝ)) * |r.2.1| ^ (-(1 / 3 : ℝ)) * |r.2.2| ^ (-(1 / 3 : ℝ)) :=
        inv_sqrt_sum_sq_le hx hy hz
    _ = _ := by ring

private lemma integrableOn_inv_sqrt_cube :
    IntegrableOn (fun r : ℝ × ℝ × ℝ ↦ (Real.sqrt (r.1 ^ 2 + r.2.1 ^ 2 + r.2.2 ^ 2))⁻¹)
      (Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) :=
  integrableOn_inv_sqrt_symm_cube.mono_set
    (prod_mono (Icc_subset_Icc_left (by norm_num))
      (prod_mono (Icc_subset_Icc_left (by norm_num)) (Icc_subset_Icc_left (by norm_num))))

/-! ### 2. Elementary One-Dimensional Integrals -/

private lemma hasDerivAt_sqrt_add_const (c x : ℝ) (hc : 0 < c) :
    HasDerivAt (fun t ↦ Real.sqrt (t ^ 2 + c)) (x / Real.sqrt (x ^ 2 + c)) x := by
  have h1 : HasDerivAt (fun t ↦ t ^ 2 + c) (2 * x) x := by
    convert (hasDerivAt_pow 2 x).add_const c using 1; ring
  have h2 := h1.rpow_const (p := (1 / 2 : ℝ)) (Or.inl (by positivity : x ^ 2 + c ≠ 0))
  simp_rw [Real.sqrt_eq_rpow]
  convert h2 using 1
  rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (by positivity)]; ring

private lemma add_sqrt_sq_add_pos {c : ℝ} (hc : 0 < c) (x : ℝ) :
    0 < x + Real.sqrt (x ^ 2 + c) := by
  have h1 : x ^ 2 < x ^ 2 + c := lt_add_of_pos_right _ hc
  have h2 : |x| < Real.sqrt (x ^ 2 + c) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) h1
  linarith [neg_abs_le x]

private lemma add_sqrt_deriv_ratio {c x : ℝ} (hc : 0 < c) :
    (1 + x / Real.sqrt (x ^ 2 + c)) / (x + Real.sqrt (x ^ 2 + c)) =
      (Real.sqrt (x ^ 2 + c))⁻¹ := by
  have hsq : Real.sqrt (x ^ 2 + c) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hadd : x + Real.sqrt (x ^ 2 + c) ≠ 0 := (add_sqrt_sq_add_pos hc x).ne'
  field_simp; ring

private lemma integral_01_mul_add_const_rpow {c p : ℝ} (hc : 0 < c) (hp : p ≠ -1) :
    ∫ x in (0 : ℝ)..1, x * (x ^ 2 + c) ^ p =
      ((1 + c) ^ (p + 1) - c ^ (p + 1)) / (2 * (p + 1)) := by
  have hp1 : p + 1 ≠ 0 := fun h ↦ hp (by linarith)
  have hd : ∀ x ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ (t ^ 2 + c) ^ (p + 1) / (2 * (p + 1))) (x * (x ^ 2 + c) ^ p) x := by
    intro x _
    have h1 : HasDerivAt (fun t ↦ t ^ 2 + c) (2 * x) x := by
      convert (hasDerivAt_pow 2 x).add_const c using 1; ring
    convert (h1.rpow_const (Or.inl (by positivity : x ^ 2 + c ≠ 0))).div_const (2 * (p + 1))
      using 1
    rw [add_sub_cancel_right]; field_simp
  have hint : Continuous fun x : ℝ ↦ x * (x ^ 2 + c) ^ p :=
    continuous_id.mul (Continuous.rpow_const (by fun_prop) fun x ↦ Or.inl (by positivity))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint.continuousOn.intervalIntegrable]
  norm_num; field_simp

private lemma integral_01_inv_one_add_sq :
    ∫ x in (0 : ℝ)..1, (1 + x ^ 2)⁻¹ = Real.pi / 4 := by
  have hd : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt Real.arctan (1 + x ^ 2)⁻¹ x := fun x _ ↦
    Real.hasDerivAt_arctan' x
  have hint : Continuous fun x : ℝ ↦ (1 + x ^ 2)⁻¹ :=
    Continuous.inv₀ (by fun_prop) fun _ ↦ by positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint.continuousOn.intervalIntegrable,
    Real.arctan_one, Real.arctan_zero, sub_zero]

private lemma integral_01_inv_sqrt_sq_add {c : ℝ} (hc : 0 < c) :
    ∫ x in (0 : ℝ)..1, (Real.sqrt (x ^ 2 + c))⁻¹ =
      Real.log (1 + Real.sqrt (1 + c)) - Real.log (Real.sqrt c) := by
  have hd : ∀ x ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t ↦ Real.log (t + Real.sqrt (t ^ 2 + c))) (Real.sqrt (x ^ 2 + c))⁻¹ x := by
    intro x _
    have hsum : HasDerivAt (fun t ↦ t + Real.sqrt (t ^ 2 + c))
        (1 + x / Real.sqrt (x ^ 2 + c)) x :=
      (hasDerivAt_id' x).fun_add (hasDerivAt_sqrt_add_const c x hc)
    convert hsum.log (add_sqrt_sq_add_pos hc x).ne' using 1
    exact (add_sqrt_deriv_ratio hc).symm
  have hint : Continuous fun x : ℝ ↦ (Real.sqrt (x ^ 2 + c))⁻¹ :=
    Continuous.inv₀ (by fun_prop) fun x ↦ (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint.continuousOn.intervalIntegrable]
  simp

private noncomputable def sqrtPrimitive (c t : ℝ) : ℝ :=
  (t * Real.sqrt (t ^ 2 + c)) / 2 + (c / 2) * Real.log (t + Real.sqrt (t ^ 2 + c))

private lemma hasDerivAt_sqrtPrimitive {c : ℝ} (hc : 0 < c) (x : ℝ) :
    HasDerivAt (sqrtPrimitive c) (Real.sqrt (x ^ 2 + c)) x := by
  change HasDerivAt (fun t ↦ (t * Real.sqrt (t ^ 2 + c)) / 2 +
    (c / 2) * Real.log (t + Real.sqrt (t ^ 2 + c))) (Real.sqrt (x ^ 2 + c)) x
  have h1 := ((hasDerivAt_id' x).fun_mul (hasDerivAt_sqrt_add_const c x hc)).div_const 2
  have hsum : HasDerivAt (fun t ↦ t + Real.sqrt (t ^ 2 + c))
      (1 + x / Real.sqrt (x ^ 2 + c)) x :=
    (hasDerivAt_id' x).fun_add (hasDerivAt_sqrt_add_const c x hc)
  have h2 := (hsum.log (add_sqrt_sq_add_pos hc x).ne').const_mul (c / 2)
  convert h1.fun_add h2 using 1
  rw [add_sqrt_deriv_ratio hc]
  have hsq : Real.sqrt (x ^ 2 + c) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hsq2 : Real.sqrt (x ^ 2 + c) ^ 2 = x ^ 2 + c := Real.sq_sqrt (by positivity)
  field_simp; rw [hsq2]; ring

private lemma integral_01_sqrt_sq_add {c : ℝ} (hc : 0 < c) :
    ∫ x in (0 : ℝ)..1, Real.sqrt (x ^ 2 + c) =
      Real.sqrt (1 + c) / 2 +
        (c / 2) * (Real.log (1 + Real.sqrt (1 + c)) - Real.log (Real.sqrt c)) := by
  have hd : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt (sqrtPrimitive c) (Real.sqrt (x ^ 2 + c)) x :=
    fun x _ ↦ hasDerivAt_sqrtPrimitive hc x
  have hint : Continuous fun x : ℝ ↦ Real.sqrt (x ^ 2 + c) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint.continuousOn.intervalIntegrable]
  simp only [sqrtPrimitive, one_mul, one_pow, zero_mul, zero_div, zero_pow two_ne_zero, zero_add]
  ring

private lemma integral_01_rpow_three_halves_sq_add {c : ℝ} (hc : 0 < c) :
    ∫ x in (0 : ℝ)..1, (x ^ 2 + c) ^ (3 / 2 : ℝ) =
      ((2 + 5 * c) / 8) * Real.sqrt (1 + c) +
        (3 * c ^ 2 / 8) * (Real.log (1 + Real.sqrt (1 + c)) - Real.log (Real.sqrt c)) := by
  let G : ℝ → ℝ := fun t ↦
    t * (t ^ 2 + c) * Real.sqrt (t ^ 2 + c) / 4 + (3 * c / 4) * sqrtPrimitive c t
  have hd : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt G ((x ^ 2 + c) ^ (3 / 2 : ℝ)) x := fun x _ ↦ by
    have hpoly : HasDerivAt (fun t ↦ t * (t ^ 2 + c)) (3 * x ^ 2 + c) x := by
      convert (hasDerivAt_id' x).fun_mul ((hasDerivAt_pow 2 x).add_const c) using 1; ring
    have hA := (hpoly.mul (hasDerivAt_sqrt_add_const c x hc)).div_const 4
    have hB := (hasDerivAt_sqrtPrimitive hc x).const_mul (3 * c / 4)
    convert hA.fun_add hB using 1
    have hsq : Real.sqrt (x ^ 2 + c) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hsq2 : Real.sqrt (x ^ 2 + c) ^ 2 = x ^ 2 + c := Real.sq_sqrt (by positivity)
    have hrp : (x ^ 2 + c) ^ (3 / 2 : ℝ) = (x ^ 2 + c) * Real.sqrt (x ^ 2 + c) := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by positivity),
        Real.rpow_one, Real.sqrt_eq_rpow]
    rw [hrp]; field_simp; rw [hsq2]; ring
  have hint : Continuous fun x : ℝ ↦ (x ^ 2 + c) ^ (3 / 2 : ℝ) :=
    Continuous.rpow_const (by fun_prop) fun x ↦ Or.inl (by positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint.continuousOn.intervalIntegrable]
  simp only [G, sqrtPrimitive, one_mul, one_pow, zero_mul, zero_div, zero_pow two_ne_zero,
    zero_add]
  ring

private lemma integral_01_inv_one_add_sq_mul_sqrt_add_two :
    ∫ t in (0 : ℝ)..1, ((1 + t ^ 2) * Real.sqrt (t ^ 2 + 2))⁻¹ = Real.pi / 6 := by
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ Real.arctan (s / Real.sqrt (s ^ 2 + 2)))
        (((1 + t ^ 2) * Real.sqrt (t ^ 2 + 2))⁻¹) t := by
    intro t _
    have hsq : Real.sqrt (t ^ 2 + 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hsq2 : Real.sqrt (t ^ 2 + 2) ^ 2 = t ^ 2 + 2 := Real.sq_sqrt (by positivity)
    have hu : HasDerivAt (fun s ↦ s / Real.sqrt (s ^ 2 + 2))
        ((1 * Real.sqrt (t ^ 2 + 2) - t * (t / Real.sqrt (t ^ 2 + 2))) /
          Real.sqrt (t ^ 2 + 2) ^ 2) t :=
      (hasDerivAt_id' t).fun_div (hasDerivAt_sqrt_add_const 2 t zero_lt_two) hsq
    have hcomp := (Real.hasDerivAt_arctan (t / Real.sqrt (t ^ 2 + 2))).comp t hu
    dsimp only [Function.comp_def] at hcomp
    convert hcomp using 1
    have h1 : 1 + (t / Real.sqrt (t ^ 2 + 2)) ^ 2 ≠ 0 := by positivity
    have h2 : 1 + t ^ 2 ≠ 0 := by positivity
    field_simp; rw [hsq2]; ring
  have hint : Continuous fun t : ℝ ↦ ((1 + t ^ 2) * Real.sqrt (t ^ 2 + 2))⁻¹ :=
    Continuous.inv₀ (by fun_prop) fun t ↦ mul_ne_zero (by positivity)
      (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint.continuousOn.intervalIntegrable]
  norm_num [Real.arctan_inv_sqrt_three]

/-! ### 3. Polar-Free Two-Dimensional Radial Identity -/

private lemma integral_01_sq_radial {g : ℝ → ℝ} (hg : Continuous g) :
    ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, g (y ^ 2 + z ^ 2) =
      ∫ t in (0 : ℝ)..1, (1 + t ^ 2)⁻¹ * ∫ u in (0 : ℝ)..(1 + t ^ 2), g u := by
  have hint_prod : IntegrableOn (fun p : ℝ × ℝ ↦ g (p.1 ^ 2 + p.2 ^ 2))
      (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1) :=
    ((hg.comp (by fun_prop : Continuous fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2 ^ 2)).continuousOn
      |>.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hint_tri : IntegrableOn (fun p : ℝ × ℝ ↦
      if p.1 ≤ p.2 then g (p.1 ^ 2 + p.2 ^ 2) else 0) (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1) := by
    refine IntegrableOn.mono_set ?_ (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    have hbdd : ∃ C : ℝ, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
        |if p.1 ≤ p.2 then g (p.1 ^ 2 + p.2 ^ 2) else 0| ≤ C := by
      have hcont : ContinuousOn (fun p : ℝ × ℝ ↦ g (p.1 ^ 2 + p.2 ^ 2))
          (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
        (hg.comp (by fun_prop : Continuous fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2 ^ 2)).continuousOn
      rcases (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hcont with ⟨C, hC⟩
      refine ⟨max C 0, fun p hp ↦ ?_⟩
      by_cases h : p.1 ≤ p.2
      · simp only [h, ↓reduceIte]; exact (hC p hp).trans (le_max_left _ _)
      · simp only [h, ↓reduceIte, abs_zero, le_max_right]
    rcases hbdd with ⟨C, hC⟩
    have hm : Measurable (fun p : ℝ × ℝ ↦ if p.1 ≤ p.2 then g (p.1 ^ 2 + p.2 ^ 2) else 0) :=
      Measurable.ite (measurableSet_le measurable_fst measurable_snd)
        (hg.measurable.comp (by fun_prop)) measurable_const
    have hfin : volume (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ≠ ⊤ :=
      (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne
    refine (integrableOn_const hfin : IntegrableOn (fun _ : ℝ × ℝ ↦ C) _).mono'
      hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with p hp
    rw [Real.norm_eq_abs]; exact hC p hp
  have hsplit : ∀ y ∈ Icc (0 : ℝ) 1,
      (∫ z in (0 : ℝ)..1, g (y ^ 2 + z ^ 2)) =
        (∫ z in (0 : ℝ)..y, g (y ^ 2 + z ^ 2)) + (∫ z in y..1, g (y ^ 2 + z ^ 2)) := by
    intro y _
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hg.comp (by fun_prop)).continuousOn.intervalIntegrable
      (hg.comp (by fun_prop)).continuousOn.intervalIntegrable).symm
  have hL_split : (∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, g (y ^ 2 + z ^ 2)) =
      2 * ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..y, g (y ^ 2 + z ^ 2) := by
    rw [intervalIntegral.integral_congr (fun y hy ↦
      hsplit y (by simpa [uIcc_of_le zero_le_one] using hy))]
    have hIoc1 : IntegrableOn (fun p : ℝ × ℝ ↦
        if p.2 ≤ p.1 then g (p.1 ^ 2 + p.2 ^ 2) else 0) (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1) := by
      refine IntegrableOn.mono_set ?_ (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
      have hcont : ContinuousOn (fun p : ℝ × ℝ ↦ g (p.1 ^ 2 + p.2 ^ 2))
          (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
        (hg.comp (by fun_prop : Continuous fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2 ^ 2)).continuousOn
      rcases (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hcont with ⟨C, hC⟩
      have hm : Measurable (fun p : ℝ × ℝ ↦ if p.2 ≤ p.1 then g (p.1 ^ 2 + p.2 ^ 2) else 0) :=
        Measurable.ite (measurableSet_le measurable_snd measurable_fst)
          (hg.measurable.comp (by fun_prop)) measurable_const
      have hfin : volume (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ≠ ⊤ :=
        (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne
      refine (integrableOn_const hfin : IntegrableOn (fun _ : ℝ × ℝ ↦ max C 0) _).mono'
        hm.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with p hp
      rw [Real.norm_eq_abs]
      by_cases h : p.2 ≤ p.1
      · simp only [h, ↓reduceIte]; exact (hC p hp).trans (le_max_left _ _)
      · simp only [h, ↓reduceIte, abs_zero, le_max_right]
    have hIoc_low : ∀ y ∈ Ioc (0 : ℝ) 1,
        (∫ z in Ioc (0 : ℝ) 1, if z ≤ y then g (y ^ 2 + z ^ 2) else 0) =
          ∫ z in (0 : ℝ)..y, g (y ^ 2 + z ^ 2) := fun y hy ↦ by
      rw [intervalIntegral.integral_of_le hy.1.le]
      have hsub : (fun z : ℝ ↦ if z ≤ y then g (y ^ 2 + z ^ 2) else 0) =
          (Iic y).indicator (fun z ↦ g (y ^ 2 + z ^ 2)) := by
        ext z; by_cases hz : z ≤ y <;> simp [hz]
      rw [hsub, setIntegral_indicator measurableSet_Iic,
        show Ioc (0 : ℝ) 1 ∩ Iic y = Ioc 0 y by
          ext z; simp only [mem_inter_iff, mem_Ioc, mem_Iic]
          exact ⟨fun ⟨⟨h0, _⟩, hzy⟩ ↦ ⟨h0, hzy⟩, fun ⟨h0, hzy⟩ ↦ ⟨⟨h0, hzy.trans hy.2⟩, hzy⟩⟩]
    have hIoc_upp : ∀ y ∈ Ioc (0 : ℝ) 1,
        (∫ z in Ioc (0 : ℝ) 1, if y ≤ z then g (y ^ 2 + z ^ 2) else 0) =
          ∫ z in y..1, g (y ^ 2 + z ^ 2) := fun y hy ↦ by
      rw [intervalIntegral.integral_of_le hy.2]
      have hsub : (fun z : ℝ ↦ if y ≤ z then g (y ^ 2 + z ^ 2) else 0) =
          (Ici y).indicator (fun z ↦ g (y ^ 2 + z ^ 2)) := by
        ext z; by_cases hz : y ≤ z <;> simp [hz]
      rw [hsub, setIntegral_indicator measurableSet_Ici,
        show Ioc (0 : ℝ) 1 ∩ Ici y = Icc y 1 by
          ext z; simp only [mem_inter_iff, mem_Ioc, mem_Ici, mem_Icc]
          exact ⟨fun ⟨⟨_, hz1⟩, hyz⟩ ↦ ⟨hyz, hz1⟩,
            fun ⟨hyz, hz1⟩ ↦ ⟨⟨hy.1.trans_le hyz, hz1⟩, hyz⟩⟩,
        integral_Icc_eq_integral_Ioc]
    have h1_eq : (∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..y, g (y ^ 2 + z ^ 2)) =
        ∫ p in Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1,
          if p.2 ≤ p.1 then g (p.1 ^ 2 + p.2 ^ 2) else 0 := by
      rw [Measure.volume_eq_prod,
        setIntegral_prod _ (by simpa [Measure.volume_eq_prod] using hIoc1),
        intervalIntegral.integral_of_le zero_le_one]
      exact setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ (hIoc_low y hy).symm
    have h2_eq : (∫ y in (0 : ℝ)..1, ∫ z in y..1, g (y ^ 2 + z ^ 2)) =
        ∫ p in Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1,
          if p.1 ≤ p.2 then g (p.1 ^ 2 + p.2 ^ 2) else 0 := by
      rw [Measure.volume_eq_prod,
        setIntegral_prod _ (by simpa [Measure.volume_eq_prod] using hint_tri),
        intervalIntegral.integral_of_le zero_le_one]
      exact setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ (hIoc_upp y hy).symm
    have hswap : (∫ p in Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1,
          if p.1 ≤ p.2 then g (p.1 ^ 2 + p.2 ^ 2) else 0) =
        ∫ p in Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1,
          if p.2 ≤ p.1 then g (p.1 ^ 2 + p.2 ^ 2) else 0 := by
      rw [Measure.volume_eq_prod, ← setIntegral_prod_swap (Ioc (0 : ℝ) 1) (Ioc (0 : ℝ) 1)]
      refine setIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_Ioc) fun p _ ↦ ?_
      simp only [Prod.swap, add_comm]
    have hI1 : IntervalIntegrable
        (fun y : ℝ ↦ ∫ z in (0 : ℝ)..y, g (y ^ 2 + z ^ 2)) volume 0 1 := by
      have hIoc1' : Integrable (fun p : ℝ × ℝ ↦ if p.2 ≤ p.1 then g (p.1 ^ 2 + p.2 ^ 2) else 0)
          ((volume.restrict (Ioc 0 1)).prod (volume.restrict (Ioc 0 1))) := by
        rw [Measure.prod_restrict]; simpa [IntegrableOn, Measure.volume_eq_prod] using hIoc1
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      exact hIoc1'.integral_prod_left.congr
        (ae_restrict_of_forall_mem measurableSet_Ioc fun y hy ↦ hIoc_low y hy)
    have hI2 : IntervalIntegrable (fun y : ℝ ↦ ∫ z in y..1, g (y ^ 2 + z ^ 2)) volume 0 1 := by
      have hint_tri' : Integrable (fun p : ℝ × ℝ ↦ if p.1 ≤ p.2 then g (p.1 ^ 2 + p.2 ^ 2) else 0)
          ((volume.restrict (Ioc 0 1)).prod (volume.restrict (Ioc 0 1))) := by
        rw [Measure.prod_restrict]; simpa [IntegrableOn, Measure.volume_eq_prod] using hint_tri
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      exact hint_tri'.integral_prod_left.congr
        (ae_restrict_of_forall_mem measurableSet_Ioc fun y hy ↦ hIoc_upp y hy)
    rw [intervalIntegral.integral_add hI1 hI2, h1_eq, h2_eq, hswap, ← h1_eq, ← two_mul]
  rw [hL_split]
  have hterm1 : (∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..y, g (y ^ 2 + z ^ 2)) =
      ∫ t in (0 : ℝ)..1, (1 / 2 : ℝ) * (1 + t ^ 2)⁻¹ * ∫ u in (0 : ℝ)..(1 + t ^ 2), g u := by
    have hscale : ∀ y : ℝ, (∫ z in (0 : ℝ)..y, g (y ^ 2 + z ^ 2)) =
        ∫ t in (0 : ℝ)..1, y * g ((1 + t ^ 2) * y ^ 2) := fun y ↦ by
      have hcomp := intervalIntegral.smul_integral_comp_mul_left
        (fun z : ℝ ↦ g (y ^ 2 + z ^ 2)) y (a := (0 : ℝ)) (b := 1)
      rw [mul_zero, mul_one, smul_eq_mul] at hcomp
      rw [← hcomp, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      congr 2; ring
    have hF_cont : Continuous fun p : ℝ × ℝ ↦ p.1 * g ((1 + p.2 ^ 2) * p.1 ^ 2) :=
      continuous_fst.mul (hg.comp (by fun_prop))
    have hF_int : IntegrableOn (Function.uncurry fun x t : ℝ ↦ x * g ((1 + t ^ 2) * x ^ 2))
        (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1) :=
      (hF_cont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    rw [intervalIntegral.integral_congr (fun y _ ↦ hscale y),
      MeasureTheory.intervalIntegral_intervalIntegral_swap
        (by rw [uIoc_of_le zero_le_one]; exact hF_int)]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    let F : ℝ → ℝ := fun y ↦ ∫ u in (0 : ℝ)..((1 + t ^ 2) * y ^ 2), g u
    have hF_deriv : ∀ y ∈ uIcc (0 : ℝ) 1,
        HasDerivAt F (2 * (1 + t ^ 2) * (y * g ((1 + t ^ 2) * y ^ 2))) y := fun y _ ↦ by
      have h1 : HasDerivAt (fun u : ℝ ↦ ∫ v in (0 : ℝ)..u, g v)
          (g ((1 + t ^ 2) * y ^ 2)) ((1 + t ^ 2) * y ^ 2) :=
        intervalIntegral.integral_hasDerivAt_right
          (hg.continuousOn.intervalIntegrable) (hg.stronglyMeasurableAtFilter _ _)
          hg.continuousAt
      have h2 : HasDerivAt (fun s : ℝ ↦ (1 + t ^ 2) * s ^ 2) (2 * (1 + t ^ 2) * y) y := by
        convert (hasDerivAt_pow 2 y).const_mul (1 + t ^ 2) using 1; ring
      have hcomp := h1.comp y h2
      dsimp only [Function.comp_def] at hcomp
      convert hcomp using 1; ring
    have hint_y : IntervalIntegrable (fun y : ℝ ↦ y * g ((1 + t ^ 2) * y ^ 2)) volume 0 1 :=
      (continuous_id.mul (hg.comp (by fun_prop))).continuousOn.intervalIntegrable
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
      (hint_y.const_mul (2 * (1 + t ^ 2)))
    rw [intervalIntegral.integral_const_mul] at hftc
    have hF0 : F 0 = 0 := by simp [F]
    have hF1 : F 1 = ∫ u in (0 : ℝ)..(1 + t ^ 2), g u := by simp [F]
    have h1t : (1 + t ^ 2) ≠ 0 := by positivity
    rw [hF0, hF1, sub_zero] at hftc
    have hsol : (∫ y in (0 : ℝ)..1, y * g ((1 + t ^ 2) * y ^ 2)) =
        (2 * (1 + t ^ 2))⁻¹ * ∫ u in (0 : ℝ)..(1 + t ^ 2), g u := by
      rw [← hftc, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    rw [hsol]; field_simp
  rw [hterm1, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  ring

/-! ### 4. Four Basic Octant Integrals -/

private noncomputable def cubeI111 : ℝ :=
  ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1,
    x * y * z * (Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2))⁻¹

private noncomputable def cubeI110 : ℝ :=
  ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1,
    y * z * (Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2))⁻¹

private noncomputable def cubeI100 : ℝ :=
  ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1,
    x * (Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2))⁻¹

private noncomputable def cubeI000 : ℝ :=
  ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1,
    (Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2))⁻¹

private lemma cubeI111_eq : cubeI111 = (1 - 4 * Real.sqrt 2 + 3 * Real.sqrt 3) / 5 := by
  unfold cubeI111
  have hinner : ∀ x ∈ Ioc (0 : ℝ) 1,
      (∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1,
          x * y * z * (Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2))⁻¹) =
        x * (((x ^ 2 + 2) ^ (3 / 2 : ℝ) - 2 * (x ^ 2 + 1) ^ (3 / 2 : ℝ) + x ^ 3) / 3) := by
    rintro x ⟨hx, _hx1⟩
    have hy_step : ∀ y ∈ Ioc (0 : ℝ) 1,
        (∫ z in (0 : ℝ)..1, x * y * z * (Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2))⁻¹) =
          x * y * ((x ^ 2 + y ^ 2 + 1) ^ (1 / 2 : ℝ) - (x ^ 2 + y ^ 2) ^ (1 / 2 : ℝ)) := by
      rintro y ⟨hy, _hy1⟩
      have hc : 0 < x ^ 2 + y ^ 2 := by positivity
      have hrew : (fun z : ℝ ↦ x * y * z * (Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2))⁻¹) =
          fun z : ℝ ↦ (x * y) * (z * (z ^ 2 + (x ^ 2 + y ^ 2)) ^ (-(1 / 2 : ℝ))) := by
        ext z
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity : 0 ≤ x ^ 2 + y ^ 2 + z ^ 2)]
        ring_nf
      rw [hrew, intervalIntegral.integral_const_mul,
        integral_01_mul_add_const_rpow hc (by norm_num),
        show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num,
        show 1 + (x ^ 2 + y ^ 2) = x ^ 2 + y ^ 2 + 1 by ring]
      ring
    rw [intervalIntegral.integral_of_le zero_le_one,
      setIntegral_congr_fun measurableSet_Ioc hy_step,
      ← intervalIntegral.integral_of_le zero_le_one]
    have hrew2 : (fun y : ℝ ↦
          x * y * ((x ^ 2 + y ^ 2 + 1) ^ (1 / 2 : ℝ) - (x ^ 2 + y ^ 2) ^ (1 / 2 : ℝ))) =
        fun y : ℝ ↦ x * (y * (y ^ 2 + (x ^ 2 + 1)) ^ (1 / 2 : ℝ) -
          y * (y ^ 2 + x ^ 2) ^ (1 / 2 : ℝ)) := by
      ext y; ring_nf
    have hA : IntervalIntegrable (fun y : ℝ ↦ y * (y ^ 2 + (x ^ 2 + 1)) ^ (1 / 2 : ℝ))
        volume 0 1 :=
      (continuous_id.mul (Continuous.rpow_const (by fun_prop) fun _ ↦
        Or.inl (by positivity))).continuousOn.intervalIntegrable
    have hB : IntervalIntegrable (fun y : ℝ ↦ y * (y ^ 2 + x ^ 2) ^ (1 / 2 : ℝ))
        volume 0 1 :=
      (continuous_id.mul (Continuous.rpow_const (by fun_prop) fun _ ↦
        Or.inl (by positivity : _ ^ 2 + x ^ 2 ≠ 0))).continuousOn.intervalIntegrable
    rw [hrew2, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hA hB,
      integral_01_mul_add_const_rpow (by positivity : 0 < x ^ 2 + 1) (by norm_num),
      integral_01_mul_add_const_rpow (by positivity : 0 < x ^ 2) (by norm_num)]
    have hx3 : (x ^ 2) ^ (1 / 2 + 1 : ℝ) = x ^ 3 := by
      rw [show (1 / 2 + 1 : ℝ) = (3 : ℕ) / 2 by norm_num,
        ← Real.rpow_natCast x 2, ← Real.rpow_mul hx.le]
      norm_num
    rw [hx3, show (1 / 2 + 1 : ℝ) = 3 / 2 by norm_num,
      show 1 + (x ^ 2 + 1) = x ^ 2 + 2 by ring,
      show 1 + x ^ 2 = x ^ 2 + 1 by ring]
    ring
  rw [intervalIntegral.integral_of_le zero_le_one,
    setIntegral_congr_fun measurableSet_Ioc hinner,
    ← intervalIntegral.integral_of_le zero_le_one]
  have hrew3 : (fun x : ℝ ↦
        x * (((x ^ 2 + 2) ^ (3 / 2 : ℝ) - 2 * (x ^ 2 + 1) ^ (3 / 2 : ℝ) + x ^ 3) / 3)) =
      fun x : ℝ ↦ (1 / 3 : ℝ) * (x * (x ^ 2 + 2) ^ (3 / 2 : ℝ) -
        2 * (x * (x ^ 2 + 1) ^ (3 / 2 : ℝ)) + x ^ 4) := by
    ext x; ring
  have hint2 : IntervalIntegrable (fun x : ℝ ↦ x * (x ^ 2 + 2) ^ (3 / 2 : ℝ)) volume 0 1 :=
    (continuous_id.mul (Continuous.rpow_const (by fun_prop) fun _ ↦
      Or.inl (by positivity))).continuousOn.intervalIntegrable
  have hint1 : IntervalIntegrable (fun x : ℝ ↦ x * (x ^ 2 + 1) ^ (3 / 2 : ℝ)) volume 0 1 :=
    (continuous_id.mul (Continuous.rpow_const (by fun_prop) fun _ ↦
      Or.inl (by positivity))).continuousOn.intervalIntegrable
  have hint4 : IntervalIntegrable (fun x : ℝ ↦ x ^ 4) volume 0 1 :=
    (continuous_pow 4).continuousOn.intervalIntegrable
  rw [hrew3, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add ((hint2.sub (hint1.const_mul 2))) hint4,
    intervalIntegral.integral_sub hint2 (hint1.const_mul 2),
    intervalIntegral.integral_const_mul,
    integral_01_mul_add_const_rpow zero_lt_two (by norm_num),
    integral_01_mul_add_const_rpow zero_lt_one (by norm_num),
    integral_pow]
  have h1r : (1 : ℝ) ^ (3 / 2 + 1 : ℝ) = 1 := Real.one_rpow _
  have h2r : (2 : ℝ) ^ (3 / 2 + 1 : ℝ) = 4 * Real.sqrt 2 := by
    rw [show (3 / 2 + 1 : ℝ) = 2 + 1 / 2 by norm_num, Real.rpow_add zero_lt_two,
      Real.rpow_two, ← Real.sqrt_eq_rpow]; norm_num
  have h3r : (3 : ℝ) ^ (3 / 2 + 1 : ℝ) = 9 * Real.sqrt 3 := by
    rw [show (3 / 2 + 1 : ℝ) = 2 + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
      Real.rpow_two, ← Real.sqrt_eq_rpow]; norm_num
  rw [show (1 + 2 : ℝ) = 3 by norm_num, show (1 + 1 : ℝ) = 2 by norm_num, h1r, h2r, h3r]
  norm_num; ring

private lemma cubeI110_eq : cubeI110 =
    1 / 12 + Real.sqrt 3 / 2 - 7 * Real.sqrt 2 / 12 +
      Real.log (1 + Real.sqrt 3) / 2 - Real.log 2 / 4 - Real.log (1 + Real.sqrt 2) / 4 := by
  unfold cubeI110
  have hinner : ∀ x ∈ Ioc (0 : ℝ) 1,
      (∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1,
          y * z * (Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2))⁻¹) =
        ((x ^ 2 + 2) ^ (3 / 2 : ℝ) - 2 * (x ^ 2 + 1) ^ (3 / 2 : ℝ) + x ^ 3) / 3 := by
    rintro x ⟨hx, _hx1⟩
    have hy_step : ∀ y ∈ Ioc (0 : ℝ) 1,
        (∫ z in (0 : ℝ)..1, y * z * (Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2))⁻¹) =
          y * ((x ^ 2 + y ^ 2 + 1) ^ (1 / 2 : ℝ) - (x ^ 2 + y ^ 2) ^ (1 / 2 : ℝ)) := by
      rintro y ⟨hy, _hy1⟩
      have hc : 0 < x ^ 2 + y ^ 2 := by positivity
      have hrew : (fun z : ℝ ↦ y * z * (Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2))⁻¹) =
          fun z : ℝ ↦ y * (z * (z ^ 2 + (x ^ 2 + y ^ 2)) ^ (-(1 / 2 : ℝ))) := by
        ext z
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity : 0 ≤ x ^ 2 + y ^ 2 + z ^ 2)]
        ring_nf
      rw [hrew, intervalIntegral.integral_const_mul,
        integral_01_mul_add_const_rpow hc (by norm_num),
        show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num,
        show 1 + (x ^ 2 + y ^ 2) = x ^ 2 + y ^ 2 + 1 by ring]
      ring
    rw [intervalIntegral.integral_of_le zero_le_one,
      setIntegral_congr_fun measurableSet_Ioc hy_step,
      ← intervalIntegral.integral_of_le zero_le_one]
    have hrew2 : (fun y : ℝ ↦
          y * ((x ^ 2 + y ^ 2 + 1) ^ (1 / 2 : ℝ) - (x ^ 2 + y ^ 2) ^ (1 / 2 : ℝ))) =
        fun y : ℝ ↦ y * (y ^ 2 + (x ^ 2 + 1)) ^ (1 / 2 : ℝ) -
          y * (y ^ 2 + x ^ 2) ^ (1 / 2 : ℝ) := by
      ext y; ring_nf
    have hA : IntervalIntegrable (fun y : ℝ ↦ y * (y ^ 2 + (x ^ 2 + 1)) ^ (1 / 2 : ℝ))
        volume 0 1 :=
      (continuous_id.mul (Continuous.rpow_const (by fun_prop) fun _ ↦
        Or.inl (by positivity))).continuousOn.intervalIntegrable
    have hB : IntervalIntegrable (fun y : ℝ ↦ y * (y ^ 2 + x ^ 2) ^ (1 / 2 : ℝ))
        volume 0 1 :=
      (continuous_id.mul (Continuous.rpow_const (by fun_prop) fun _ ↦
        Or.inl (by positivity : _ ^ 2 + x ^ 2 ≠ 0))).continuousOn.intervalIntegrable
    rw [hrew2, intervalIntegral.integral_sub hA hB,
      integral_01_mul_add_const_rpow (by positivity : 0 < x ^ 2 + 1) (by norm_num),
      integral_01_mul_add_const_rpow (by positivity : 0 < x ^ 2) (by norm_num)]
    have hx3 : (x ^ 2) ^ (1 / 2 + 1 : ℝ) = x ^ 3 := by
      rw [show (1 / 2 + 1 : ℝ) = (3 : ℕ) / 2 by norm_num,
        ← Real.rpow_natCast x 2, ← Real.rpow_mul hx.le]
      norm_num
    rw [hx3, show (1 / 2 + 1 : ℝ) = 3 / 2 by norm_num,
      show 1 + (x ^ 2 + 1) = x ^ 2 + 2 by ring,
      show 1 + x ^ 2 = x ^ 2 + 1 by ring]
    ring
  rw [intervalIntegral.integral_of_le zero_le_one,
    setIntegral_congr_fun measurableSet_Ioc hinner,
    ← intervalIntegral.integral_of_le zero_le_one]
  have hrew3 : (fun x : ℝ ↦
        ((x ^ 2 + 2) ^ (3 / 2 : ℝ) - 2 * (x ^ 2 + 1) ^ (3 / 2 : ℝ) + x ^ 3) / 3) =
      fun x : ℝ ↦ (1 / 3 : ℝ) * ((x ^ 2 + 2) ^ (3 / 2 : ℝ) -
        2 * (x ^ 2 + 1) ^ (3 / 2 : ℝ) + x ^ 3) := by
    ext x; ring
  have hint2 : IntervalIntegrable (fun x : ℝ ↦ (x ^ 2 + 2) ^ (3 / 2 : ℝ)) volume 0 1 :=
    (Continuous.rpow_const (by fun_prop) fun _ ↦
      Or.inl (by positivity)).continuousOn.intervalIntegrable
  have hint1 : IntervalIntegrable (fun x : ℝ ↦ (x ^ 2 + 1) ^ (3 / 2 : ℝ)) volume 0 1 :=
    (Continuous.rpow_const (by fun_prop) fun _ ↦
      Or.inl (by positivity)).continuousOn.intervalIntegrable
  have hint3 : IntervalIntegrable (fun x : ℝ ↦ x ^ 3) volume 0 1 :=
    (continuous_pow 3).continuousOn.intervalIntegrable
  rw [hrew3, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hint2.sub (hint1.const_mul 2)) hint3,
    intervalIntegral.integral_sub hint2 (hint1.const_mul 2),
    intervalIntegral.integral_const_mul,
    integral_01_rpow_three_halves_sq_add zero_lt_two,
    integral_01_rpow_three_halves_sq_add zero_lt_one,
    integral_pow]
  have hlog_sq2 : Real.log (Real.sqrt 2) = Real.log 2 / 2 := by
    rw [Real.sqrt_eq_rpow, Real.log_rpow zero_lt_two]; ring
  rw [show (1 + 2 : ℝ) = 3 by norm_num, show (1 + 1 : ℝ) = 2 by norm_num,
    Real.sqrt_one, Real.log_one, hlog_sq2]
  norm_num; ring

private lemma log_two_add_sqrt_three :
    2 * Real.log (1 + Real.sqrt 3) - Real.log 2 = Real.log (2 + Real.sqrt 3) := by
  have hpos : 0 < 1 + Real.sqrt 3 := by positivity
  have hsq : 2 * Real.log (1 + Real.sqrt 3) = Real.log ((1 + Real.sqrt 3) ^ 2) := by
    rw [Real.log_pow]; norm_num
  rw [hsq, ← Real.log_div (pow_ne_zero 2 hpos.ne') two_ne_zero]
  congr 1
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  linarith [show (1 + Real.sqrt 3) ^ 2 = 1 + 2 * Real.sqrt 3 + Real.sqrt 3 ^ 2 by ring]

private lemma cubeI100_eq : cubeI100 =
    (Real.sqrt 3 - Real.sqrt 2) / 3 - Real.pi / 18 +
      2 * Real.log (2 + Real.sqrt 3) / 3 - Real.log (1 + Real.sqrt 2) / 3 := by
  unfold cubeI100
  have hinner : ∀ p : ℝ × ℝ, p ∈ Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1 →
      (∫ x in (0 : ℝ)..1, x * (Real.sqrt (x ^ 2 + p.1 ^ 2 + p.2 ^ 2))⁻¹) =
        Real.sqrt (1 + (p.1 ^ 2 + p.2 ^ 2)) - Real.sqrt (p.1 ^ 2 + p.2 ^ 2) := by
    intro p hp
    have hc : 0 < p.1 ^ 2 + p.2 ^ 2 := by
      rcases hp with ⟨⟨hy, _⟩, _⟩; positivity
    have hrew : (fun x : ℝ ↦ x * (Real.sqrt (x ^ 2 + p.1 ^ 2 + p.2 ^ 2))⁻¹) =
        fun x : ℝ ↦ x * (x ^ 2 + (p.1 ^ 2 + p.2 ^ 2)) ^ (-(1 / 2 : ℝ)) := by
      ext x
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity : 0 ≤ x ^ 2 + p.1 ^ 2 + p.2 ^ 2)]
      ring_nf
    rw [hrew, integral_01_mul_add_const_rpow hc (by norm_num)]
    have hsimp : (-(1 / 2 : ℝ) + 1) = 1 / 2 := by norm_num
    rw [hsimp, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
    norm_num
  have heq_y : (∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1,
        ∫ x in (0 : ℝ)..1, x * (Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2))⁻¹) =
      ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1,
        (Real.sqrt (1 + max (y ^ 2 + z ^ 2) 0) - Real.sqrt (max (y ^ 2 + z ^ 2) 0)) := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_congr_fun measurableSet_Ioc fun z hz ↦ ?_
    have h1 := hinner (y, z) ⟨hy, hz⟩
    dsimp only at h1
    rw [h1, max_eq_left (by positivity : 0 ≤ y ^ 2 + z ^ 2)]
  have hrad := integral_01_sq_radial (g := fun r ↦ Real.sqrt (1 + max r 0) - Real.sqrt (max r 0))
    (by fun_prop)
  rw [heq_y, hrad]
  have hrhs_fn : ∀ t ∈ uIcc (0 : ℝ) 1,
      ((1 + t ^ 2)⁻¹ * ∫ u in (0 : ℝ)..(1 + t ^ 2),
          (Real.sqrt (1 + max u 0) - Real.sqrt (max u 0))) =
        (2 / 3 : ℝ) * (Real.sqrt (t ^ 2 + 2) + (Real.sqrt (t ^ 2 + 2))⁻¹ +
          ((1 + t ^ 2) * Real.sqrt (t ^ 2 + 2))⁻¹ - (1 + t ^ 2)⁻¹ - Real.sqrt (t ^ 2 + 1)) := by
    intro t _
    have hc1 : ∀ u ∈ uIcc (0 : ℝ) (1 + t ^ 2),
        Real.sqrt (1 + max u 0) = Real.sqrt (1 + u) := fun u hu ↦ by
      rw [uIcc_of_le (by positivity)] at hu; rw [max_eq_left hu.1]
    have hc2 : ∀ u ∈ uIcc (0 : ℝ) (1 + t ^ 2),
        Real.sqrt (max u 0) = Real.sqrt u := fun u hu ↦ by
      rw [uIcc_of_le (by positivity)] at hu; rw [max_eq_left hu.1]
    have hu1 : ∫ u in (0 : ℝ)..(1 + t ^ 2), Real.sqrt (1 + max u 0) =
        (2 / 3 : ℝ) * ((t ^ 2 + 2) ^ (3 / 2 : ℝ) - 1) := by
      rw [intervalIntegral.integral_congr hc1]
      have hd : ∀ u ∈ uIcc (0 : ℝ) (1 + t ^ 2),
          HasDerivAt (fun v ↦ (2 / 3 : ℝ) * (1 + v) ^ (3 / 2 : ℝ)) (Real.sqrt (1 + u)) u := by
        intro u hu
        rw [uIcc_of_le (by positivity)] at hu
        have h1 : HasDerivAt (fun v : ℝ ↦ 1 + v) 1 u := (hasDerivAt_id' u).const_add 1
        have h2 := h1.rpow_const (p := (3 / 2 : ℝ)) (Or.inl (by linarith [hu.1] : 1 + u ≠ 0))
        convert h2.const_mul (2 / 3 : ℝ) using 1
        rw [show (3 / 2 - 1 : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]; ring
      have hint : ContinuousOn (fun u : ℝ ↦ Real.sqrt (1 + u)) (uIcc 0 (1 + t ^ 2)) :=
        (by fun_prop : Continuous fun u : ℝ ↦ Real.sqrt (1 + u)).continuousOn
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint.intervalIntegrable]
      norm_num; ring_nf
    have hu2 : ∫ u in (0 : ℝ)..(1 + t ^ 2), Real.sqrt (max u 0) =
        (2 / 3 : ℝ) * (1 + t ^ 2) ^ (3 / 2 : ℝ) := by
      rw [intervalIntegral.integral_congr hc2]
      have hsq : (fun u : ℝ ↦ Real.sqrt u) = fun u : ℝ ↦ u ^ (1 / 2 : ℝ) := by
        ext u; exact Real.sqrt_eq_rpow u
      rw [hsq, integral_rpow (Or.inl (by norm_num))]
      norm_num; ring
    rw [intervalIntegral.integral_sub
        (by fun_prop : Continuous fun u ↦ Real.sqrt (1 + max u 0)).continuousOn.intervalIntegrable
        (by fun_prop : Continuous fun u ↦ Real.sqrt (max u 0)).continuousOn.intervalIntegrable,
      hu1, hu2]
    have hsq1 : (1 + t ^ 2) ^ (3 / 2 : ℝ) = (1 + t ^ 2) * Real.sqrt (t ^ 2 + 1) := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by positivity),
        Real.rpow_one, ← Real.sqrt_eq_rpow, add_comm 1 (t ^ 2)]
    have hsq2 : (t ^ 2 + 2) ^ (3 / 2 : ℝ) = (t ^ 2 + 2) * Real.sqrt (t ^ 2 + 2) := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by positivity),
        Real.rpow_one, ← Real.sqrt_eq_rpow]
    have h1t : 1 + t ^ 2 ≠ 0 := by positivity
    have hrt : Real.sqrt (t ^ 2 + 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hrt2 : Real.sqrt (2 + t ^ 2) ^ 2 = 2 + t ^ 2 := Real.sq_sqrt (by positivity)
    rw [hsq1, hsq2]
    field_simp
    ring_nf; rw [hrt2]; ring
  rw [intervalIntegral.integral_congr hrhs_fn, intervalIntegral.integral_const_mul]
  have hc_s2 : IntervalIntegrable (fun t : ℝ ↦ Real.sqrt (t ^ 2 + 2)) volume 0 1 :=
    (by fun_prop : Continuous _).continuousOn.intervalIntegrable
  have hc_i2 : IntervalIntegrable (fun t : ℝ ↦ (Real.sqrt (t ^ 2 + 2))⁻¹) volume 0 1 :=
    (Continuous.inv₀ (by fun_prop) fun _ ↦
      (Real.sqrt_pos.mpr (by positivity)).ne').continuousOn.intervalIntegrable
  have hc_mix : IntervalIntegrable (fun t : ℝ ↦ ((1 + t ^ 2) * Real.sqrt (t ^ 2 + 2))⁻¹)
      volume 0 1 :=
    (Continuous.inv₀ (by fun_prop) fun _ ↦ mul_ne_zero (by positivity)
      (Real.sqrt_pos.mpr (by positivity)).ne').continuousOn.intervalIntegrable
  have hc_1t : IntervalIntegrable (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) volume 0 1 :=
    (Continuous.inv₀ (by fun_prop) fun _ ↦ by positivity).continuousOn.intervalIntegrable
  have hc_s1 : IntervalIntegrable (fun t : ℝ ↦ Real.sqrt (t ^ 2 + 1)) volume 0 1 :=
    (by fun_prop : Continuous _).continuousOn.intervalIntegrable
  rw [intervalIntegral.integral_sub (((hc_s2.add hc_i2).add hc_mix).sub hc_1t) hc_s1,
    intervalIntegral.integral_sub ((hc_s2.add hc_i2).add hc_mix) hc_1t,
    intervalIntegral.integral_add (hc_s2.add hc_i2) hc_mix,
    intervalIntegral.integral_add hc_s2 hc_i2,
    integral_01_sqrt_sq_add zero_lt_two,
    integral_01_inv_sqrt_sq_add zero_lt_two,
    integral_01_inv_one_add_sq_mul_sqrt_add_two,
    integral_01_inv_one_add_sq,
    integral_01_sqrt_sq_add zero_lt_one]
  have hlog_sq2 : Real.log (Real.sqrt 2) = Real.log 2 / 2 := by
    rw [Real.sqrt_eq_rpow, Real.log_rpow zero_lt_two]; ring
  rw [show (1 + 2 : ℝ) = 3 by norm_num, show (1 + 1 : ℝ) = 2 by norm_num,
    Real.sqrt_one, Real.log_one, hlog_sq2]
  have hl := log_two_add_sqrt_three
  linarith

private lemma mul_le_one_of_nonneg {a b : ℝ} (ha : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    a * b ≤ 1 :=
  (mul_le_mul ha hb1 hb0 zero_le_one).trans_eq (one_mul 1)

private lemma inv_sqrt_cube_integrableOn_of_bound (g : ℝ × ℝ × ℝ → ℝ) (hm : Measurable g)
    {C : ℝ} (_hC : 0 ≤ C)
    (hbd : ∀ r ∈ Ioc (0 : ℝ) 1 ×ˢ (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1),
      |g r| ≤ C * (Real.sqrt (r.1 ^ 2 + r.2.1 ^ 2 + r.2.2 ^ 2))⁻¹) :
    IntegrableOn g (Ioc (0 : ℝ) 1 ×ˢ (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1)) := by
  have hint : IntegrableOn (fun r : ℝ × ℝ × ℝ ↦
      C * (Real.sqrt (r.1 ^ 2 + r.2.1 ^ 2 + r.2.2 ^ 2))⁻¹)
      (Ioc (0 : ℝ) 1 ×ˢ (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1)) :=
    (integrableOn_inv_sqrt_cube.mono_set (prod_mono Ioc_subset_Icc_self
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self))).const_mul C
  refine hint.mono' hm.aestronglyMeasurable ?_
  filter_upwards
    [ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_Ioc.prod measurableSet_Ioc))]
    with r hr
  rw [Real.norm_eq_abs]; exact hbd r hr

private lemma slice2d_integrableOn_of_bound (g : ℝ × ℝ × ℝ → ℝ) (hm : Measurable g)
    {C : ℝ} (hC : 0 ≤ C)
    (hbd : ∀ r ∈ Ioc (0 : ℝ) 1 ×ˢ (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1),
      |g r| ≤ C * (Real.sqrt (r.1 ^ 2 + r.2.1 ^ 2 + r.2.2 ^ 2))⁻¹)
    {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    IntegrableOn (fun q : ℝ × ℝ ↦ g (x, q.1, q.2)) (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1) := by
  have hm2 : Measurable fun q : ℝ × ℝ ↦ g (x, q.1, q.2) :=
    hm.comp (measurable_const.prodMk (measurable_fst.prodMk measurable_snd))
  have hfin : volume (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1) ≠ ⊤ :=
    ne_top_of_le_ne_top (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne
      (measure_mono (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self))
  refine (integrableOn_const hfin
    : IntegrableOn (fun _ : ℝ × ℝ ↦ C * x⁻¹) _).mono' hm2.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with q hq
  rw [Real.norm_eq_abs]
  refine (hbd (x, q.1, q.2) ⟨hx, hq.1, hq.2⟩).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ hC
  refine inv_anti₀ hx.1 ?_
  exact Real.le_sqrt_of_sq_le (by linarith [sq_nonneg q.1, sq_nonneg q.2])

private lemma to_iter_cube (g : ℝ × ℝ × ℝ → ℝ) (hm : Measurable g) {C : ℝ} (hC : 0 ≤ C)
    (hbd : ∀ r ∈ Ioc (0 : ℝ) 1 ×ˢ (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1),
      |g r| ≤ C * (Real.sqrt (r.1 ^ 2 + r.2.1 ^ 2 + r.2.2 ^ 2))⁻¹) :
    (∫ r in Ioc (0 : ℝ) 1 ×ˢ (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1), g r) =
      ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, g (x, y, z) := by
  have hg := inv_sqrt_cube_integrableOn_of_bound g hm hC hbd
  rw [IntegrableOn, Measure.volume_eq_prod] at hg
  rw [Measure.volume_eq_prod, setIntegral_prod _ hg, intervalIntegral.integral_of_le zero_le_one]
  refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
  have h2 : IntegrableOn (Function.uncurry fun y z ↦ g (x, y, z))
      (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact slice2d_integrableOn_of_bound g hm hC hbd hx
  rw [Measure.volume_eq_prod]
  change (∫ p in Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1,
      Function.uncurry (fun y z ↦ g (x, y, z)) p ∂volume.prod volume) = _
  rw [setIntegral_prod _ h2, intervalIntegral.integral_of_le zero_le_one]
  refine setIntegral_congr_fun measurableSet_Ioc fun y _ ↦ ?_
  rw [intervalIntegral.integral_of_le zero_le_one]; rfl

private lemma swap_yz_cube (g : ℝ × ℝ × ℝ → ℝ) (hm : Measurable g) {C : ℝ} (hC : 0 ≤ C)
    (hbd : ∀ r ∈ Ioc (0 : ℝ) 1 ×ˢ (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1),
      |g r| ≤ C * (Real.sqrt (r.1 ^ 2 + r.2.1 ^ 2 + r.2.2 ^ 2))⁻¹)
    {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    (∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, g (x, y, z)) =
      ∫ z in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, g (x, y, z) :=
  MeasureTheory.intervalIntegral_intervalIntegral_swap
    (by rw [uIoc_of_le zero_le_one]; exact slice2d_integrableOn_of_bound g hm hC hbd hx)

private lemma swap_xy_cube (g : ℝ × ℝ × ℝ → ℝ) (hm : Measurable g) {C : ℝ} (hC : 0 ≤ C)
    (hbd : ∀ r ∈ Ioc (0 : ℝ) 1 ×ˢ (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1),
      |g r| ≤ C * (Real.sqrt (r.1 ^ 2 + r.2.1 ^ 2 + r.2.2 ^ 2))⁻¹) :
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, g (x, y, z)) =
      ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, g (x, y, z) := by
  have h1d : IntegrableOn (fun x : ℝ ↦ x ^ (-(1 / 3 : ℝ))) (Ioc (0 : ℝ) 1) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have h2d : IntegrableOn (fun q : ℝ × ℝ ↦ q.1 ^ (-(1 / 3 : ℝ)) * q.2 ^ (-(1 / 3 : ℝ)))
      (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact h1d.mul_prod h1d
  have h3d_maj : IntegrableOn (fun p : (ℝ × ℝ) × ℝ ↦
        C * (p.1.1 ^ (-(1 / 3 : ℝ)) * p.1.2 ^ (-(1 / 3 : ℝ)) * p.2 ^ (-(1 / 3 : ℝ))))
      ((Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1) ×ˢ Ioc (0 : ℝ) 1) := by
    have h : Integrable (fun p : (ℝ × ℝ) × ℝ ↦
          C * ((p.1.1 ^ (-(1 / 3 : ℝ)) * p.1.2 ^ (-(1 / 3 : ℝ))) * p.2 ^ (-(1 / 3 : ℝ))))
        ((volume.restrict (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1)).prod
          (volume.restrict (Ioc (0 : ℝ) 1))) :=
      (h2d.mul_prod h1d).const_mul C
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact h.congr (Eventually.of_forall fun p ↦ by ring)
  have hm_assoc : Measurable fun p : (ℝ × ℝ) × ℝ ↦ g (p.1.1, p.1.2, p.2) :=
    hm.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  have h3d_int : IntegrableOn (fun p : (ℝ × ℝ) × ℝ ↦ g (p.1.1, p.1.2, p.2))
      ((Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1) ×ˢ Ioc (0 : ℝ) 1) := by
    refine h3d_maj.mono' hm_assoc.aestronglyMeasurable ?_
    filter_upwards
      [ae_restrict_mem ((measurableSet_Ioc.prod measurableSet_Ioc).prod measurableSet_Ioc)]
      with p hp
    rw [Real.norm_eq_abs]
    refine (hbd (p.1.1, p.1.2, p.2) ⟨hp.1.1, hp.1.2, hp.2⟩).trans ?_
    exact mul_le_mul_of_nonneg_left (inv_sqrt_sum_sq_le hp.1.1.1 hp.1.2.1 hp.2.1) hC
  have h2d_slice : IntegrableOn (fun q : ℝ × ℝ ↦ ∫ z in (0 : ℝ)..1, g (q.1, q.2, z))
      (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1) := by
    rw [IntegrableOn]
    have hprod : Integrable (fun p : (ℝ × ℝ) × ℝ ↦ g (p.1.1, p.1.2, p.2))
        ((volume.restrict (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1)).prod
          (volume.restrict (Ioc (0 : ℝ) 1))) := by
      simpa [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] using h3d_int
    exact hprod.integral_prod_left.congr (Eventually.of_forall fun q ↦ by
      dsimp only; rw [← intervalIntegral.integral_of_le zero_le_one])
  exact MeasureTheory.intervalIntegral_intervalIntegral_swap
    (by rw [uIoc_of_le zero_le_one]; exact h2d_slice)

private lemma cubeI000_eq :
    cubeI000 = -Real.pi / 4 + 3 * Real.log (2 + Real.sqrt 3) / 2 := by
  unfold cubeI000
  let f : ℝ × ℝ × ℝ → ℝ := fun r ↦ (Real.sqrt (r.1 ^ 2 + r.2.1 ^ 2 + r.2.2 ^ 2))⁻¹
  have hf_meas : Measurable f :=
    (by fun_prop :
      Measurable fun r : ℝ × ℝ × ℝ ↦ Real.sqrt (r.1 ^ 2 + r.2.1 ^ 2 + r.2.2 ^ 2)).inv
  have hf_nn : ∀ q : ℝ × ℝ × ℝ, 0 ≤ f q := fun q ↦ inv_nonneg.mpr (Real.sqrt_nonneg _)
  let f1 : ℝ × ℝ × ℝ → ℝ := fun r ↦ if r.2.1 ≤ r.1 ∧ r.2.2 ≤ r.1 then f r else 0
  let f2 : ℝ × ℝ × ℝ → ℝ := fun r ↦ if r.1 < r.2.1 ∧ r.2.2 ≤ r.2.1 then f r else 0
  let f3 : ℝ × ℝ × ℝ → ℝ := fun r ↦ if r.1 < r.2.2 ∧ r.2.1 < r.2.2 then f r else 0
  have hf1_meas : Measurable f1 := Measurable.ite
    ((measurableSet_le measurable_snd.fst measurable_fst).inter
      (measurableSet_le measurable_snd.snd measurable_fst)) hf_meas measurable_const
  have hf2_meas : Measurable f2 := Measurable.ite
    ((measurableSet_lt measurable_fst measurable_snd.fst).inter
      (measurableSet_le measurable_snd.snd measurable_snd.fst)) hf_meas measurable_const
  have hf3_meas : Measurable f3 := Measurable.ite
    ((measurableSet_lt measurable_fst measurable_snd.snd).inter
      (measurableSet_lt measurable_snd.fst measurable_snd.snd)) hf_meas measurable_const
  have hbd_ite : ∀ (P : ℝ × ℝ × ℝ → Prop) [DecidablePred P],
      ∀ r ∈ Ioc (0 : ℝ) 1 ×ˢ (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1),
        |(if P r then f r else 0)| ≤ 1 * (Real.sqrt (r.1 ^ 2 + r.2.1 ^ 2 + r.2.2 ^ 2))⁻¹ := by
    intro P _ r _; split_ifs
    · rw [one_mul, abs_of_nonneg (hf_nn r)]
    · rw [abs_zero, one_mul]; exact hf_nn r
  have hbd_f : ∀ r ∈ Ioc (0 : ℝ) 1 ×ˢ (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1),
      |f r| ≤ 1 * (Real.sqrt (r.1 ^ 2 + r.2.1 ^ 2 + r.2.2 ^ 2))⁻¹ := fun r _ ↦ by
    rw [one_mul, abs_of_nonneg (hf_nn r)]
  have hbd_f1 := hbd_ite (fun r ↦ r.2.1 ≤ r.1 ∧ r.2.2 ≤ r.1)
  have hbd_f2 := hbd_ite (fun r ↦ r.1 < r.2.1 ∧ r.2.2 ≤ r.2.1)
  have hbd_f3 := hbd_ite (fun r ↦ r.1 < r.2.2 ∧ r.2.1 < r.2.2)
  have hpart : ∀ r : ℝ × ℝ × ℝ, f r = (f1 r + f2 r) + f3 r := fun ⟨x, y, z⟩ ↦ by
    dsimp only [f1, f2, f3]
    by_cases h1 : y ≤ x ∧ z ≤ x
    · have h2 : ¬(x < y ∧ z ≤ y) := fun ⟨h, _⟩ ↦ (not_lt_of_ge h1.1) h
      have h3 : ¬(x < z ∧ y < z) := fun ⟨h, _⟩ ↦ (not_lt_of_ge h1.2) h
      simp [h1, h2, h3]
    · by_cases hxy : x < y
      · by_cases hzy : z ≤ y
        · have h3 : ¬(x < z ∧ y < z) := fun ⟨_, h⟩ ↦ (not_lt_of_ge hzy) h
          simp [h1, hxy, hzy, h3]
        · have hyz : y < z := lt_of_not_ge hzy
          have hxz : x < z := hxy.trans hyz
          simp [h1, hxy, hzy, hxz, hyz]
      · have hyx : y ≤ x := le_of_not_gt hxy
        have hxz : x < z := by by_contra hzx; exact h1 ⟨hyx, le_of_not_gt hzx⟩
        have hyz : y < z := hyx.trans_lt hxz
        simp [h1, hxy, hxz, hyz]
  have hf1_int := inv_sqrt_cube_integrableOn_of_bound f1 hf1_meas zero_le_one hbd_f1
  have hf2_int := inv_sqrt_cube_integrableOn_of_bound f2 hf2_meas zero_le_one hbd_f2
  have hf3_int := inv_sqrt_cube_integrableOn_of_bound f3 hf3_meas zero_le_one hbd_f3
  have hsum_int : (∫ r in Ioc (0 : ℝ) 1 ×ˢ (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1), f r) =
      (∫ r in Ioc (0 : ℝ) 1 ×ˢ (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1), f1 r) +
        (∫ r in Ioc (0 : ℝ) 1 ×ˢ (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1), f2 r) +
        (∫ r in Ioc (0 : ℝ) 1 ×ˢ (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1), f3 r) := by
    have hf12 : IntegrableOn (fun r ↦ f1 r + f2 r)
        (Ioc (0 : ℝ) 1 ×ˢ (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1)) := hf1_int.add hf2_int
    rw [setIntegral_congr_fun (measurableSet_Ioc.prod (measurableSet_Ioc.prod measurableSet_Ioc))
        (fun r _ ↦ hpart r),
      integral_add hf12 hf3_int, integral_add hf1_int hf2_int]
  have hf1_eval : (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, f1 (x, y, z)) =
      (1 / 2 : ℝ) * ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, (Real.sqrt (1 + u ^ 2 + v ^ 2))⁻¹ := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    have hx_fn : ∀ x ∈ Ioc (0 : ℝ) 1,
        (∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, f1 (x, y, z)) =
          x * ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, (Real.sqrt (1 + u ^ 2 + v ^ 2))⁻¹ := by
      rintro x ⟨hx, hx1⟩
      have hy_fn : ∀ y ∈ Ioc (0 : ℝ) 1,
          (∫ z in (0 : ℝ)..1, f1 (x, y, z)) =
            if y ≤ x then x * ∫ v in (0 : ℝ)..1,
              (Real.sqrt (x ^ 2 + y ^ 2 + (x * v) ^ 2))⁻¹ else 0 := by
        intro y hy
        by_cases hyx : y ≤ x
        · simp only [hyx, ↓reduceIte]
          rw [intervalIntegral.integral_of_le zero_le_one]
          have hsub : (fun z : ℝ ↦ f1 (x, y, z)) =
              (Iic x).indicator (fun z ↦ f (x, y, z)) := by
            ext z; by_cases hzx : z ≤ x <;> simp [f1, hyx, hzx]
          rw [hsub, setIntegral_indicator measurableSet_Iic,
            show Ioc (0 : ℝ) 1 ∩ Iic x = Ioc 0 x by
              ext z; simp only [mem_inter_iff, mem_Ioc, mem_Iic]
              exact ⟨fun ⟨⟨h0, _⟩, hzx⟩ ↦ ⟨h0, hzx⟩,
                fun ⟨h0, hzx⟩ ↦ ⟨⟨h0, hzx.trans hx1⟩, hzx⟩⟩,
            ← intervalIntegral.integral_of_le hx.le]
          have hcomp := intervalIntegral.smul_integral_comp_mul_left
            (fun z : ℝ ↦ f (x, y, z)) x (a := (0 : ℝ)) (b := 1)
          rw [mul_zero, mul_one, smul_eq_mul] at hcomp
          rw [← hcomp]
        · simp only [hyx, ↓reduceIte]
          refine (intervalIntegral.integral_congr fun z _ ↦ ?_).trans intervalIntegral.integral_zero
          simp [f1, hyx]
      rw [intervalIntegral.integral_of_le zero_le_one,
        setIntegral_congr_fun measurableSet_Ioc hy_fn]
      have hsub_y : (fun y : ℝ ↦ if y ≤ x then
            x * ∫ v in (0 : ℝ)..1, (Real.sqrt (x ^ 2 + y ^ 2 + (x * v) ^ 2))⁻¹ else 0) =
          (Iic x).indicator (fun y ↦
            x * ∫ v in (0 : ℝ)..1, (Real.sqrt (x ^ 2 + y ^ 2 + (x * v) ^ 2))⁻¹) := by
        ext y; by_cases hyx : y ≤ x <;> simp [hyx]
      rw [hsub_y, setIntegral_indicator measurableSet_Iic,
        show Ioc (0 : ℝ) 1 ∩ Iic x = Ioc 0 x by
          ext y; simp only [mem_inter_iff, mem_Ioc, mem_Iic]
          exact ⟨fun ⟨⟨h0, _⟩, hyx⟩ ↦ ⟨h0, hyx⟩,
            fun ⟨h0, hyx⟩ ↦ ⟨⟨h0, hyx.trans hx1⟩, hyx⟩⟩,
        ← intervalIntegral.integral_of_le hx.le]
      have hcomp_y := intervalIntegral.smul_integral_comp_mul_left
        (fun y : ℝ ↦ x * ∫ v in (0 : ℝ)..1, (Real.sqrt (x ^ 2 + y ^ 2 + (x * v) ^ 2))⁻¹)
        x (a := (0 : ℝ)) (b := 1)
      rw [mul_zero, mul_one, smul_eq_mul] at hcomp_y
      have hrew : (fun u : ℝ ↦ x * ∫ v in (0 : ℝ)..1,
            (Real.sqrt (x ^ 2 + (x * u) ^ 2 + (x * v) ^ 2))⁻¹) =
          fun u : ℝ ↦ ∫ v in (0 : ℝ)..1, (Real.sqrt (1 + u ^ 2 + v ^ 2))⁻¹ := by
        ext u; rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun v _ ↦ ?_
        have hsq : Real.sqrt (x ^ 2 + (x * u) ^ 2 + (x * v) ^ 2) =
            x * Real.sqrt (1 + u ^ 2 + v ^ 2) := by
          rw [show x ^ 2 + (x * u) ^ 2 + (x * v) ^ 2 = x ^ 2 * (1 + u ^ 2 + v ^ 2) by ring,
            Real.sqrt_mul (sq_nonneg x), Real.sqrt_sq hx.le]
        rw [hsq, mul_inv]; field_simp [hx.ne']
      rw [← hcomp_y]
      congr 1
      exact intervalIntegral.integral_congr fun u _ ↦ congrFun hrew u
    rw [setIntegral_congr_fun measurableSet_Ioc hx_fn,
      ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_mul_const, show ∫ x in (0 : ℝ)..1, x = 1 / 2 by norm_num]
  have hf2_eq : (∫ r in Ioc (0 : ℝ) 1 ×ˢ (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1), f2 r) =
      ∫ r in Ioc (0 : ℝ) 1 ×ˢ (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1), f1 r := by
    rw [to_iter_cube f2 hf2_meas zero_le_one hbd_f2,
      to_iter_cube f1 hf1_meas zero_le_one hbd_f1,
      swap_xy_cube f2 hf2_meas zero_le_one hbd_f2]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
    have hne : ∀ᵐ x ∂volume, x ≠ y := ae_iff.mpr (by simp)
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    filter_upwards [hne] with x hxy _
    refine intervalIntegral.integral_congr fun z _ ↦ ?_
    dsimp only [f1, f2, f]
    have hiff : (x < y ∧ z ≤ y) ↔ (x ≤ y ∧ z ≤ y) :=
      ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.le, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨lt_of_le_of_ne h1 hxy, h2⟩⟩
    simp only [hiff]
    split_ifs <;> [congr 2; rfl]; ring
  have hf3_eq : (∫ r in Ioc (0 : ℝ) 1 ×ˢ (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1), f3 r) =
      ∫ r in Ioc (0 : ℝ) 1 ×ˢ (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1), f1 r := by
    rw [to_iter_cube f3 hf3_meas zero_le_one hbd_f3,
      to_iter_cube f1 hf1_meas zero_le_one hbd_f1]
    have hsw1 : (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, f3 (x, y, z)) =
        ∫ x in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, f3 (x, y, z) := by
      rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
      refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦
        swap_yz_cube f3 hf3_meas zero_le_one hbd_f3 hx
    rw [hsw1]
    have hsw2 : (∫ x in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, f3 (x, y, z)) =
        ∫ z in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, f3 (x, y, z) := by
      let f3' : ℝ × ℝ × ℝ → ℝ := fun r ↦ f3 (r.1, r.2.2, r.2.1)
      have hf3'_meas : Measurable f3' :=
        hf3_meas.comp (measurable_fst.prodMk (measurable_snd.snd.prodMk measurable_snd.fst))
      have hbd3' : ∀ r ∈ Ioc (0 : ℝ) 1 ×ˢ (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1),
          |f3' r| ≤ 1 * (Real.sqrt (r.1 ^ 2 + r.2.1 ^ 2 + r.2.2 ^ 2))⁻¹ := fun r hr ↦ by
        have h := hbd_f3 (r.1, r.2.2, r.2.1) ⟨hr.1, hr.2.2, hr.2.1⟩
        dsimp only [f3']
        exact h.trans_eq (by ring_nf)
      exact swap_xy_cube f3' hf3'_meas zero_le_one hbd3'
    rw [hsw2]
    refine intervalIntegral.integral_congr fun z _ ↦ ?_
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
    have hne : ∀ᵐ x ∂volume, x ≠ z := ae_iff.mpr (by simp)
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    filter_upwards [hne] with x hxz _
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    filter_upwards [hne] with y hyz _
    dsimp only [f1, f3, f]
    have hiff : (x < z ∧ y < z) ↔ (x ≤ z ∧ y ≤ z) :=
      ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.le, h2.le⟩,
       fun ⟨h1, h2⟩ ↦ ⟨lt_of_le_of_ne h1 hxz, lt_of_le_of_ne h2 hyz⟩⟩
    simp only [hiff]
    split_ifs <;> [congr 2; rfl]; ring
  rw [← to_iter_cube f hf_meas zero_le_one hbd_f, hsum_int, hf2_eq, hf3_eq,
    to_iter_cube f1 hf1_meas zero_le_one hbd_f1, hf1_eval]
  have h2d_rad : (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
        (Real.sqrt (1 + u ^ 2 + v ^ 2))⁻¹) =
      ∫ t in (0 : ℝ)..1, 2 * ((Real.sqrt (t ^ 2 + 2))⁻¹ +
        ((1 + t ^ 2) * Real.sqrt (t ^ 2 + 2))⁻¹ - (1 + t ^ 2)⁻¹) := by
    have hcongr_in : (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, (Real.sqrt (1 + u ^ 2 + v ^ 2))⁻¹) =
        ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, (Real.sqrt (1 + max (u ^ 2 + v ^ 2) 0))⁻¹ := by
      refine intervalIntegral.integral_congr fun u _ ↦
        intervalIntegral.integral_congr fun v _ ↦ by
          rw [max_eq_left (by positivity : 0 ≤ u ^ 2 + v ^ 2), add_assoc]
    have hrad := integral_01_sq_radial (g := fun r ↦ (Real.sqrt (1 + max r 0))⁻¹)
      (Continuous.inv₀ (by fun_prop) fun r ↦
        (Real.sqrt_pos.mpr (by linarith [le_max_right r 0])).ne')
    rw [hcongr_in, hrad]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hc : ∀ w ∈ uIcc (0 : ℝ) (1 + t ^ 2),
        (Real.sqrt (1 + max w 0))⁻¹ = (Real.sqrt (1 + w))⁻¹ := fun w hw ↦ by
      rw [uIcc_of_le (by positivity)] at hw; rw [max_eq_left hw.1]
    have hu : ∫ w in (0 : ℝ)..(1 + t ^ 2), (Real.sqrt (1 + max w 0))⁻¹ =
        2 * (Real.sqrt (t ^ 2 + 2) - 1) := by
      rw [intervalIntegral.integral_congr hc]
      have hd : ∀ w ∈ uIcc (0 : ℝ) (1 + t ^ 2),
          HasDerivAt (fun v ↦ 2 * Real.sqrt (1 + v)) (Real.sqrt (1 + w))⁻¹ w := fun w hw ↦ by
        rw [uIcc_of_le (by positivity)] at hw
        have h1 : HasDerivAt (fun v : ℝ ↦ 1 + v) 1 w := (hasDerivAt_id' w).const_add 1
        have h2 := h1.rpow_const (p := (1 / 2 : ℝ)) (Or.inl (by linarith [hw.1] : 1 + w ≠ 0))
        simp_rw [Real.sqrt_eq_rpow]
        convert h2.const_mul 2 using 1
        rw [show (1 / 2 - 1 : ℝ) = -(1 / 2 : ℝ) by norm_num,
          Real.rpow_neg (by linarith [hw.1])]; ring
      have hint : ContinuousOn (fun w : ℝ ↦ (Real.sqrt (1 + w))⁻¹) (uIcc 0 (1 + t ^ 2)) := by
        intro w hw
        rw [uIcc_of_le (by positivity)] at hw
        exact ((by fun_prop : Continuous fun v : ℝ ↦ Real.sqrt (1 + v)).continuousAt.inv₀
          (Real.sqrt_pos.mpr (by linarith [hw.1])).ne').continuousWithinAt
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint.intervalIntegrable]
      norm_num; ring_nf
    rw [hu]
    have h1t : 1 + t ^ 2 ≠ 0 := by positivity
    have hrt : Real.sqrt (t ^ 2 + 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hrt2 : Real.sqrt (2 + t ^ 2) ^ 2 = 2 + t ^ 2 := Real.sq_sqrt (by positivity)
    field_simp
    ring_nf; rw [hrt2]; ring
  rw [h2d_rad, intervalIntegral.integral_const_mul]
  have hc_i2 : IntervalIntegrable (fun t : ℝ ↦ (Real.sqrt (t ^ 2 + 2))⁻¹) volume 0 1 :=
    (Continuous.inv₀ (by fun_prop) fun _ ↦
      (Real.sqrt_pos.mpr (by positivity)).ne').continuousOn.intervalIntegrable
  have hc_mix : IntervalIntegrable (fun t : ℝ ↦ ((1 + t ^ 2) * Real.sqrt (t ^ 2 + 2))⁻¹)
      volume 0 1 :=
    (Continuous.inv₀ (by fun_prop) fun _ ↦ mul_ne_zero (by positivity)
      (Real.sqrt_pos.mpr (by positivity)).ne').continuousOn.intervalIntegrable
  have hc_1t : IntervalIntegrable (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) volume 0 1 :=
    (Continuous.inv₀ (by fun_prop) fun _ ↦ by positivity).continuousOn.intervalIntegrable
  rw [intervalIntegral.integral_sub (hc_i2.add hc_mix) hc_1t,
    intervalIntegral.integral_add hc_i2 hc_mix,
    integral_01_inv_sqrt_sq_add zero_lt_two,
    integral_01_inv_one_add_sq_mul_sqrt_add_two,
    integral_01_inv_one_add_sq]
  have hlog_sq2 : Real.log (Real.sqrt 2) = Real.log 2 / 2 := by
    rw [Real.sqrt_eq_rpow, Real.log_rpow zero_lt_two]; ring
  rw [show (1 + 2 : ℝ) = 3 by norm_num, hlog_sq2]
  have hl := log_two_add_sqrt_three
  linarith

/-! ### 5. Reduced Cube Box Integral Closed Form -/

private lemma integral_neg_one_one_even {h : ℝ → ℝ} (h_int : IntervalIntegrable h volume (-1) 1)
    (heven : ∀ t : ℝ, h (-t) = h t) :
    ∫ t in (-1 : ℝ)..1, h t = 2 * ∫ t in (0 : ℝ)..1, h t := by
  have h1 : IntervalIntegrable h volume (-1) 0 := h_int.mono_set (by
    rw [uIcc_of_le (by norm_num), uIcc_of_le (by norm_num)]
    exact Icc_subset_Icc_right (by norm_num))
  have h2 : IntervalIntegrable h volume 0 1 := h_int.mono_set (by
    rw [uIcc_of_le zero_le_one, uIcc_of_le (by norm_num)]; exact Icc_subset_Icc_left (by norm_num))
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have hneg : ∫ t in (-1 : ℝ)..0, h t = ∫ t in (0 : ℝ)..1, h t := by
    have hcomp := intervalIntegral.integral_comp_neg (f := h) (a := (0 : ℝ)) (b := 1)
    simp only [heven, neg_zero] at hcomp
    exact hcomp.symm
  rw [hneg, two_mul]

private lemma cubeReduced_symm_eq_eight :
    (∫ r in Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
        ((1 - |r.1|) * (1 - |r.2.1|) * (1 - |r.2.2|)) /
          Real.sqrt (r.1 ^ 2 + r.2.1 ^ 2 + r.2.2 ^ 2)) =
      8 * ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1,
        ((1 - x) * (1 - y) * (1 - z)) * (Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2))⁻¹ := by
  let gR : ℝ × ℝ × ℝ → ℝ := fun r ↦
    ((1 - |r.1|) * (1 - |r.2.1|) * (1 - |r.2.2|)) *
      (Real.sqrt (r.1 ^ 2 + r.2.1 ^ 2 + r.2.2 ^ 2))⁻¹
  have hgR_meas : Measurable gR :=
    (by fun_prop : Measurable fun r : ℝ × ℝ × ℝ ↦
        (1 - |r.1|) * (1 - |r.2.1|) * (1 - |r.2.2|)).mul
      (by fun_prop : Measurable fun r : ℝ × ℝ × ℝ ↦
        Real.sqrt (r.1 ^ 2 + r.2.1 ^ 2 + r.2.2 ^ 2)).inv
  have hgR_int : IntegrableOn gR (Icc (-1 : ℝ) 1 ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) := by
    refine integrableOn_inv_sqrt_symm_cube.mono' hgR_meas.aestronglyMeasurable ?_
    filter_upwards
      [ae_restrict_mem (measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc))]
      with r hr
    rw [Real.norm_eq_abs]
    dsimp only [gR]
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    have hbd_s : ∀ {t : ℝ}, |t| ≤ 1 → abs (1 - |t|) ≤ 1 := fun {t} ht ↦ by
      rw [abs_of_nonneg (sub_nonneg.mpr ht)]; linarith [abs_nonneg t]
    have hmul : abs ((1 - |r.1|) * (1 - |r.2.1|) * (1 - |r.2.2|)) ≤ 1 := by
      rw [abs_mul, abs_mul]
      exact mul_le_one_of_nonneg
        (mul_le_one_of_nonneg (hbd_s (abs_le.mpr hr.1)) (abs_nonneg _) (hbd_s (abs_le.mpr hr.2.1)))
        (abs_nonneg _) (hbd_s (abs_le.mpr hr.2.2))
    exact (mul_le_mul_of_nonneg_right hmul (by positivity)).trans_eq (one_mul _)
  have hIoc_ae : (Icc (-1 : ℝ) 1 ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) =ᵐ[volume]
      (Ioc (-1 : ℝ) 1 ×ˢ (Ioc (-1 : ℝ) 1 ×ˢ Ioc (-1 : ℝ) 1)) := by
    have h1 : (Ioc (-1 : ℝ) 1 : Set ℝ) =ᵐ[volume] Icc (-1 : ℝ) 1 := Ioc_ae_eq_Icc
    simpa [Measure.volume_eq_prod] using
      (Measure.set_prod_ae_eq h1 (Measure.set_prod_ae_eq h1 h1)).symm
  have hgR_Ioc : IntegrableOn gR (Ioc (-1 : ℝ) 1 ×ˢ (Ioc (-1 : ℝ) 1 ×ˢ Ioc (-1 : ℝ) 1)) := by
    rwa [IntegrableOn, ← Measure.restrict_congr_set hIoc_ae]
  have hx_int : IntervalIntegrable (fun x : ℝ ↦
      ∫ q in Ioc (-1 : ℝ) 1 ×ˢ Ioc (-1 : ℝ) 1, gR (x, q.1, q.2)) volume (-1) 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    have hgR_prod : Integrable gR
        ((volume.restrict (Ioc (-1 : ℝ) 1)).prod
          ((volume.restrict (Ioc (-1 : ℝ) 1)).prod (volume.restrict (Ioc (-1 : ℝ) 1)))) := by
      simpa [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] using hgR_Ioc
    simpa [IntegrableOn, Measure.prod_restrict, ← Measure.volume_eq_prod] using
      hgR_prod.integral_prod_left
  have h2d_symm : ∀ {x : ℝ}, x ≠ 0 →
      (∫ q in Ioc (-1 : ℝ) 1 ×ˢ Ioc (-1 : ℝ) 1, gR (x, q.1, q.2)) =
        4 * ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, gR (x, y, z) := by
    intro x hx
    have h2d_int : IntegrableOn (fun q : ℝ × ℝ ↦ gR (x, q.1, q.2))
        (Ioc (-1 : ℝ) 1 ×ˢ Ioc (-1 : ℝ) 1) := by
      have hcont : ContinuousOn (fun q : ℝ × ℝ ↦ gR (x, q.1, q.2))
          (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
        refine Continuous.continuousOn ?_
        unfold gR
        refine Continuous.mul (by fun_prop) (Continuous.inv₀ (by fun_prop) fun q ↦ ?_)
        exact (Real.sqrt_pos.mpr (by positivity [sq_pos_iff.mpr hx])).ne'
      exact (hcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    have hy_int : IntervalIntegrable (fun y : ℝ ↦ ∫ z in (-1 : ℝ)..1, gR (x, y, z))
        volume (-1) 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
      have hp : Integrable (fun q : ℝ × ℝ ↦ gR (x, q.1, q.2))
          ((volume.restrict (Ioc (-1 : ℝ) 1)).prod (volume.restrict (Ioc (-1 : ℝ) 1))) := by
        simpa [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] using h2d_int
      refine hp.integral_prod_left.congr (Eventually.of_forall fun y ↦ by
        dsimp only; rw [← intervalIntegral.integral_of_le (by norm_num)])
    have hcongr_y : (∫ y in Ioc (-1 : ℝ) 1, ∫ z in Ioc (-1 : ℝ) 1, gR (x, y, z)) =
        ∫ y in (-1 : ℝ)..1, ∫ z in (-1 : ℝ)..1, gR (x, y, z) := by
      rw [intervalIntegral.integral_of_le (by norm_num)]
      refine setIntegral_congr_fun measurableSet_Ioc fun y _ ↦ ?_
      rw [intervalIntegral.integral_of_le (by norm_num)]
    have hsplit_y : (∫ y in (-1 : ℝ)..1, ∫ z in (-1 : ℝ)..1, gR (x, y, z)) =
        2 * ∫ y in (0 : ℝ)..1, ∫ z in (-1 : ℝ)..1, gR (x, y, z) :=
      integral_neg_one_one_even hy_int fun y ↦ by
        refine intervalIntegral.integral_congr fun z _ ↦ ?_
        simp only [gR, abs_neg, neg_sq]
    have hsplit_z : ∀ y : ℝ,
        (∫ z in (-1 : ℝ)..1, gR (x, y, z)) = 2 * ∫ z in (0 : ℝ)..1, gR (x, y, z) := fun y ↦ by
      have hz_int : IntervalIntegrable (fun z : ℝ ↦ gR (x, y, z)) volume (-1) 1 :=
        (Continuous.mul (by fun_prop) (Continuous.inv₀ (by fun_prop) fun z ↦
          (Real.sqrt_pos.mpr
            (by positivity [sq_pos_iff.mpr hx])).ne')).continuousOn.intervalIntegrable
      exact integral_neg_one_one_even hz_int fun z ↦ by simp only [gR, abs_neg, neg_sq]
    rw [IntegrableOn, Measure.volume_eq_prod] at h2d_int
    rw [Measure.volume_eq_prod, setIntegral_prod _ h2d_int]
    calc (∫ y in Ioc (-1 : ℝ) 1, ∫ z in Ioc (-1 : ℝ) 1, gR (x, y, z))
        = ∫ y in (-1 : ℝ)..1, ∫ z in (-1 : ℝ)..1, gR (x, y, z) := hcongr_y
      _ = 2 * ∫ y in (0 : ℝ)..1, ∫ z in (-1 : ℝ)..1, gR (x, y, z) := hsplit_y
      _ = 2 * ∫ y in (0 : ℝ)..1, 2 * ∫ z in (0 : ℝ)..1, gR (x, y, z) := by
          rw [intervalIntegral.integral_congr fun y _ ↦ hsplit_z y]
      _ = 4 * ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, gR (x, y, z) := by
          rw [intervalIntegral.integral_const_mul]; ring
  have hrew : (∫ r in Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
        ((1 - |r.1|) * (1 - |r.2.1|) * (1 - |r.2.2|)) /
          Real.sqrt (r.1 ^ 2 + r.2.1 ^ 2 + r.2.2 ^ 2)) =
      ∫ r in Ioc (-1 : ℝ) 1 ×ˢ (Ioc (-1 : ℝ) 1 ×ˢ Ioc (-1 : ℝ) 1), gR r := by
    rw [Measure.restrict_congr_set hIoc_ae]
    refine setIntegral_congr_fun
      (measurableSet_Ioc.prod (measurableSet_Ioc.prod measurableSet_Ioc))
      fun r _ ↦ by simp only [gR, div_eq_mul_inv]
  have hgR_prod_int := hgR_Ioc
  rw [IntegrableOn, Measure.volume_eq_prod] at hgR_prod_int
  rw [hrew, Measure.volume_eq_prod, setIntegral_prod _ hgR_prod_int]
  have hfold_x : (∫ x in Ioc (-1 : ℝ) 1,
        ∫ q in Ioc (-1 : ℝ) 1 ×ˢ Ioc (-1 : ℝ) 1, gR (x, q.1, q.2)) =
      2 * ∫ x in (0 : ℝ)..1, ∫ q in Ioc (-1 : ℝ) 1 ×ˢ Ioc (-1 : ℝ) 1, gR (x, q.1, q.2) := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact integral_neg_one_one_even hx_int fun x ↦ by
      refine setIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_Ioc) fun q _ ↦ ?_
      simp only [gR, abs_neg, neg_sq]
  rw [hfold_x, intervalIntegral.integral_of_le zero_le_one]
  have hne0 : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := ae_iff.mpr (by simp)
  have hcongr_2d : (∫ x in Ioc (0 : ℝ) 1,
        ∫ q in Ioc (-1 : ℝ) 1 ×ˢ Ioc (-1 : ℝ) 1, gR (x, q.1, q.2)) =
      ∫ x in Ioc (0 : ℝ) 1,
        4 * ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1,
          ((1 - x) * (1 - y) * (1 - z)) * (Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2))⁻¹ := by
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    filter_upwards [hne0] with x hx0 hxI
    rw [h2d_symm hx0]; congr 1
    refine intervalIntegral.integral_congr fun y hy ↦
      intervalIntegral.integral_congr fun z hz ↦ ?_
    rw [uIcc_of_le zero_le_one] at hy hz
    simp only [gR, abs_of_nonneg hxI.1.le, abs_of_nonneg hy.1, abs_of_nonneg hz.1]
  rw [hcongr_2d, integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one]; ring

private noncomputable def cubeInvSqrt (r : ℝ × ℝ × ℝ) : ℝ :=
  (Real.sqrt (r.1 ^ 2 + r.2.1 ^ 2 + r.2.2 ^ 2))⁻¹

private lemma cubeInvSqrt_meas : Measurable cubeInvSqrt := by
  unfold cubeInvSqrt; fun_prop

private lemma cubeInvSqrt_nn (r : ℝ × ℝ × ℝ) : 0 ≤ cubeInvSqrt r :=
  inv_nonneg.mpr (Real.sqrt_nonneg _)

private lemma cube_int_mon (m : ℝ × ℝ × ℝ → ℝ) (hm : Measurable m)
    (hmb : ∀ r ∈ Ioc (0 : ℝ) 1 ×ˢ (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1), |m r| ≤ 1) :
    IntegrableOn (fun r ↦ m r * cubeInvSqrt r)
      (Ioc (0 : ℝ) 1 ×ˢ (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1)) :=
  inv_sqrt_cube_integrableOn_of_bound (fun r ↦ m r * cubeInvSqrt r) (hm.mul cubeInvSqrt_meas)
    zero_le_one fun r hr ↦ by
      rw [abs_mul, abs_of_nonneg (cubeInvSqrt_nn r)]
      exact mul_le_mul_of_nonneg_right (hmb r hr) (cubeInvSqrt_nn r)

private lemma cube_int_100_x :
    (∫ r in Ioc (0 : ℝ) 1 ×ˢ (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1), r.1 * cubeInvSqrt r) =
      cubeI100 := by
  rw [to_iter_cube (fun r ↦ r.1 * cubeInvSqrt r) (measurable_fst.mul cubeInvSqrt_meas)
    zero_le_one fun r hr ↦ by
      rw [abs_mul, abs_of_nonneg (cubeInvSqrt_nn r), abs_of_nonneg hr.1.1.le]
      exact mul_le_mul_of_nonneg_right hr.1.2 (cubeInvSqrt_nn r)]
  rw [swap_xy_cube (fun r ↦ r.1 * cubeInvSqrt r) (measurable_fst.mul cubeInvSqrt_meas)
    zero_le_one fun r hr ↦ by
      rw [abs_mul, abs_of_nonneg (cubeInvSqrt_nn r), abs_of_nonneg hr.1.1.le]
      exact mul_le_mul_of_nonneg_right hr.1.2 (cubeInvSqrt_nn r)]
  have hsw : ∀ y ∈ Ioc (0 : ℝ) 1,
      (∫ x in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, x * cubeInvSqrt (x, y, z)) =
        ∫ z in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, x * cubeInvSqrt (x, y, z) := fun y hy ↦ by
    let gy : ℝ × ℝ × ℝ → ℝ := fun r ↦ r.2.1 * cubeInvSqrt (r.2.1, r.1, r.2.2)
    exact swap_yz_cube gy (measurable_snd.fst.mul (cubeInvSqrt_meas.comp
      (measurable_snd.fst.prodMk (measurable_fst.prodMk measurable_snd.snd)))) zero_le_one
      (fun r hr ↦ by
        have hf_eq : cubeInvSqrt (r.2.1, r.1, r.2.2) = cubeInvSqrt r := by
          dsimp only [cubeInvSqrt]; congr 2; ring
        dsimp only [gy]
        rw [abs_mul, abs_of_nonneg (cubeInvSqrt_nn _), abs_of_nonneg hr.2.1.1.le, hf_eq]
        exact mul_le_mul_of_nonneg_right hr.2.1.2 (cubeInvSqrt_nn r)) hy
  rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_congr_fun measurableSet_Ioc hsw,
    ← intervalIntegral.integral_of_le zero_le_one]; rfl

private lemma cube_int_100_y :
    (∫ r in Ioc (0 : ℝ) 1 ×ˢ (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1), r.2.1 * cubeInvSqrt r) =
      cubeI100 := by
  rw [to_iter_cube (fun r ↦ r.2.1 * cubeInvSqrt r) (measurable_snd.fst.mul cubeInvSqrt_meas)
    zero_le_one fun r hr ↦ by
      rw [abs_mul, abs_of_nonneg (cubeInvSqrt_nn r), abs_of_nonneg hr.2.1.1.le]
      exact mul_le_mul_of_nonneg_right hr.2.1.2 (cubeInvSqrt_nn r)]
  have hsw : ∀ x ∈ Ioc (0 : ℝ) 1,
      (∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, y * cubeInvSqrt (x, y, z)) =
        ∫ z in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, y * cubeInvSqrt (x, y, z) := fun x hx ↦
    swap_yz_cube (fun r ↦ r.2.1 * cubeInvSqrt r) (measurable_snd.fst.mul cubeInvSqrt_meas)
      zero_le_one (fun r hr ↦ by
        rw [abs_mul, abs_of_nonneg (cubeInvSqrt_nn r), abs_of_nonneg hr.2.1.1.le]
        exact mul_le_mul_of_nonneg_right hr.2.1.2 (cubeInvSqrt_nn r)) hx
  rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_congr_fun measurableSet_Ioc hsw,
    ← intervalIntegral.integral_of_le zero_le_one]
  refine intervalIntegral.integral_congr fun x _ ↦
    intervalIntegral.integral_congr fun z _ ↦ intervalIntegral.integral_congr fun y _ ↦ ?_
  simp only [cubeInvSqrt]; congr 3; ring

private lemma cube_int_110_xz :
    (∫ r in Ioc (0 : ℝ) 1 ×ˢ (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1),
      r.1 * r.2.2 * cubeInvSqrt r) = cubeI110 := by
  rw [to_iter_cube (fun r ↦ r.1 * r.2.2 * cubeInvSqrt r)
    ((measurable_fst.mul measurable_snd.snd).mul cubeInvSqrt_meas) zero_le_one fun r hr ↦ by
      rw [abs_mul, abs_of_nonneg (cubeInvSqrt_nn r),
        abs_of_nonneg (mul_nonneg hr.1.1.le hr.2.2.1.le)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_one_of_nonneg hr.1.2 hr.2.2.1.le hr.2.2.2) (cubeInvSqrt_nn r)]
  rw [swap_xy_cube (fun r ↦ r.1 * r.2.2 * cubeInvSqrt r)
    ((measurable_fst.mul measurable_snd.snd).mul cubeInvSqrt_meas) zero_le_one fun r hr ↦ by
      rw [abs_mul, abs_of_nonneg (cubeInvSqrt_nn r),
        abs_of_nonneg (mul_nonneg hr.1.1.le hr.2.2.1.le)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_one_of_nonneg hr.1.2 hr.2.2.1.le hr.2.2.2) (cubeInvSqrt_nn r)]
  refine intervalIntegral.integral_congr fun y _ ↦
    intervalIntegral.integral_congr fun x _ ↦ intervalIntegral.integral_congr fun z _ ↦ ?_
  simp only [cubeInvSqrt]; congr 3; ring

private lemma cube_int_110_xy :
    (∫ r in Ioc (0 : ℝ) 1 ×ˢ (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1),
      r.1 * r.2.1 * cubeInvSqrt r) = cubeI110 := by
  rw [to_iter_cube (fun r ↦ r.1 * r.2.1 * cubeInvSqrt r)
    ((measurable_fst.mul measurable_snd.fst).mul cubeInvSqrt_meas) zero_le_one fun r hr ↦ by
      rw [abs_mul, abs_of_nonneg (cubeInvSqrt_nn r),
        abs_of_nonneg (mul_nonneg hr.1.1.le hr.2.1.1.le)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_one_of_nonneg hr.1.2 hr.2.1.1.le hr.2.1.2) (cubeInvSqrt_nn r)]
  have hsw1 : (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1,
        x * y * cubeInvSqrt (x, y, z)) =
      ∫ x in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
        x * y * cubeInvSqrt (x, y, z) := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦
      swap_yz_cube (fun r ↦ r.1 * r.2.1 * cubeInvSqrt r)
        ((measurable_fst.mul measurable_snd.fst).mul cubeInvSqrt_meas) zero_le_one (fun r hr ↦ by
          rw [abs_mul, abs_of_nonneg (cubeInvSqrt_nn r),
            abs_of_nonneg (mul_nonneg hr.1.1.le hr.2.1.1.le)]
          exact mul_le_mul_of_nonneg_right
            (mul_le_one_of_nonneg hr.1.2 hr.2.1.1.le hr.2.1.2) (cubeInvSqrt_nn r)) hx
  rw [hsw1]
  let gxy : ℝ × ℝ × ℝ → ℝ := fun r ↦ r.1 * r.2.2 * cubeInvSqrt (r.1, r.2.2, r.2.1)
  have hsw2 := swap_xy_cube gxy
    ((measurable_fst.mul measurable_snd.snd).mul (cubeInvSqrt_meas.comp
      (measurable_fst.prodMk (measurable_snd.snd.prodMk measurable_snd.fst))))
    zero_le_one (fun r hr ↦ by
      have hf_eq : cubeInvSqrt (r.1, r.2.2, r.2.1) = cubeInvSqrt r := by
        dsimp only [cubeInvSqrt]; congr 2; ring
      dsimp only [gxy]
      rw [abs_mul, abs_of_nonneg (cubeInvSqrt_nn _),
        abs_of_nonneg (mul_nonneg hr.1.1.le hr.2.2.1.le), hf_eq]
      exact mul_le_mul_of_nonneg_right
        (mul_le_one_of_nonneg hr.1.2 hr.2.2.1.le hr.2.2.2) (cubeInvSqrt_nn r))
  rw [hsw2]
  refine intervalIntegral.integral_congr fun z _ ↦
    intervalIntegral.integral_congr fun x _ ↦ intervalIntegral.integral_congr fun y _ ↦ ?_
  simp only [gxy, cubeInvSqrt]; congr 3; ring

/-- Exact Bailey–Borwein–Crandall closed form for the reduced unit-cube box integral (Appendix B):
$\int_{[-1,1]^3} \frac{(1-|r_1|)(1-|r_2|)(1-|r_3|)}{\sqrt{r_1^2+r_2^2+r_3^2}}\,d^3r =
\frac{2}{5}(1+\sqrt{2}-2\sqrt{3}) - \frac{2\pi}{3} - 6\ln 2 + 2\ln(1+\sqrt{2}) +
12\ln(1+\sqrt{3}) - 4\ln(2+\sqrt{3})$. -/
theorem cubeReducedIntegral_eq_closedForm :
    (∫ r in Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
        ((1 - |r.1|) * (1 - |r.2.1|) * (1 - |r.2.2|)) /
          Real.sqrt (r.1 ^ 2 + r.2.1 ^ 2 + r.2.2 ^ 2)) =
      (2 / 5 : ℝ) * (1 + Real.sqrt 2 - 2 * Real.sqrt 3) - 2 * Real.pi / 3 - 6 * Real.log 2 +
        2 * Real.log (1 + Real.sqrt 2) + 12 * Real.log (1 + Real.sqrt 3) -
        4 * Real.log (2 + Real.sqrt 3) := by
  have hI100_z : (∫ r in Ioc (0 : ℝ) 1 ×ˢ (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1),
      r.2.2 * cubeInvSqrt r) = cubeI100 := by
    rw [to_iter_cube (fun r ↦ r.2.2 * cubeInvSqrt r) (measurable_snd.snd.mul cubeInvSqrt_meas)
      zero_le_one fun r hr ↦ by
        rw [abs_mul, abs_of_nonneg (cubeInvSqrt_nn r), abs_of_nonneg hr.2.2.1.le]
        exact mul_le_mul_of_nonneg_right hr.2.2.2 (cubeInvSqrt_nn r)]
    refine intervalIntegral.integral_congr fun x _ ↦
      intervalIntegral.integral_congr fun y _ ↦ intervalIntegral.integral_congr fun z _ ↦ ?_
    simp only [cubeInvSqrt]; congr 3; ring
  have hI110_yz : (∫ r in Ioc (0 : ℝ) 1 ×ˢ (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1),
      r.2.1 * r.2.2 * cubeInvSqrt r) = cubeI110 := by
    rw [to_iter_cube (fun r ↦ r.2.1 * r.2.2 * cubeInvSqrt r)
      ((measurable_snd.fst.mul measurable_snd.snd).mul cubeInvSqrt_meas) zero_le_one fun r hr ↦ by
        rw [abs_mul, abs_of_nonneg (cubeInvSqrt_nn r),
          abs_of_nonneg (mul_nonneg hr.2.1.1.le hr.2.2.1.le)]
        exact mul_le_mul_of_nonneg_right
          (mul_le_one_of_nonneg hr.2.1.2 hr.2.2.1.le hr.2.2.2) (cubeInvSqrt_nn r)]
    rfl
  have hI000_r : (∫ r in Ioc (0 : ℝ) 1 ×ˢ (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1),
      cubeInvSqrt r) = cubeI000 :=
    to_iter_cube cubeInvSqrt cubeInvSqrt_meas zero_le_one fun r _ ↦ by
      rw [one_mul, abs_of_nonneg (cubeInvSqrt_nn r)]; exact le_rfl
  have hI111_r : (∫ r in Ioc (0 : ℝ) 1 ×ˢ (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1),
      r.1 * r.2.1 * r.2.2 * cubeInvSqrt r) = cubeI111 :=
    to_iter_cube (fun r ↦ r.1 * r.2.1 * r.2.2 * cubeInvSqrt r)
      (((measurable_fst.mul measurable_snd.fst).mul measurable_snd.snd).mul cubeInvSqrt_meas)
      zero_le_one fun r hr ↦ by
        rw [abs_mul, abs_of_nonneg (cubeInvSqrt_nn r),
          abs_of_nonneg (mul_nonneg (mul_nonneg hr.1.1.le hr.2.1.1.le) hr.2.2.1.le)]
        exact mul_le_mul_of_nonneg_right
          (mul_le_one_of_nonneg (mul_le_one_of_nonneg hr.1.2 hr.2.1.1.le hr.2.1.2)
            hr.2.2.1.le hr.2.2.2) (cubeInvSqrt_nn r)
  have hto_3d : (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1,
        ((1 - x) * (1 - y) * (1 - z)) * (Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2))⁻¹) =
      ∫ r in Ioc (0 : ℝ) 1 ×ˢ (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1),
        ((1 - r.1) * (1 - r.2.1) * (1 - r.2.2)) * cubeInvSqrt r := by
    refine (to_iter_cube (fun r ↦ ((1 - r.1) * (1 - r.2.1) * (1 - r.2.2)) * cubeInvSqrt r)
      ((by fun_prop : Measurable fun r : ℝ × ℝ × ℝ ↦
        (1 - r.1) * (1 - r.2.1) * (1 - r.2.2)).mul cubeInvSqrt_meas) zero_le_one fun r hr ↦ ?_).symm
    rw [abs_mul, abs_of_nonneg (cubeInvSqrt_nn r)]
    have hb : ∀ {t : ℝ}, t ∈ Ioc (0 : ℝ) 1 → |1 - t| ≤ 1 := fun ht ↦ by
      rw [abs_of_nonneg (by linarith [ht.2])]; linarith [ht.1]
    have hmul : |(1 - r.1) * (1 - r.2.1) * (1 - r.2.2)| ≤ 1 := by
      rw [abs_mul, abs_mul]
      exact mul_le_one_of_nonneg
        (mul_le_one_of_nonneg (hb hr.1) (abs_nonneg _) (hb hr.2.1)) (abs_nonneg _) (hb hr.2.2)
    exact mul_le_mul_of_nonneg_right hmul (cubeInvSqrt_nn r)
  have hb1 : ∀ {t : ℝ}, t ∈ Ioc (0 : ℝ) 1 → |t| ≤ 1 := fun ht ↦
    (abs_of_nonneg ht.1.le).trans_le ht.2
  have hb2 : ∀ {a b : ℝ}, a ∈ Ioc (0 : ℝ) 1 → b ∈ Ioc (0 : ℝ) 1 → |a * b| ≤ 1 := fun ha hb ↦ by
    rw [abs_mul]; exact mul_le_one_of_nonneg (hb1 ha) (abs_nonneg _) (hb1 hb)
  have h0' : IntegrableOn cubeInvSqrt (Ioc (0 : ℝ) 1 ×ˢ (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1)) := by
    simpa only [one_mul] using cube_int_mon (fun _ ↦ 1) measurable_const fun _ _ ↦ by simp
  have hx := cube_int_mon (fun r ↦ r.1) measurable_fst fun _ hr ↦ hb1 hr.1
  have hy := cube_int_mon (fun r ↦ r.2.1) measurable_snd.fst fun _ hr ↦ hb1 hr.2.1
  have hz := cube_int_mon (fun r ↦ r.2.2) measurable_snd.snd fun _ hr ↦ hb1 hr.2.2
  have hxy := cube_int_mon (fun r ↦ r.1 * r.2.1) (measurable_fst.mul measurable_snd.fst)
    fun _ hr ↦ hb2 hr.1 hr.2.1
  have hxz := cube_int_mon (fun r ↦ r.1 * r.2.2) (measurable_fst.mul measurable_snd.snd)
    fun _ hr ↦ hb2 hr.1 hr.2.2
  have hyz := cube_int_mon (fun r ↦ r.2.1 * r.2.2) (measurable_snd.fst.mul measurable_snd.snd)
    fun _ hr ↦ hb2 hr.2.1 hr.2.2
  have hxyz := cube_int_mon (fun r ↦ r.1 * r.2.1 * r.2.2)
    ((measurable_fst.mul measurable_snd.fst).mul measurable_snd.snd) fun r hr ↦ by
      rw [abs_mul]; exact mul_le_one_of_nonneg (hb2 hr.1 hr.2.1) (abs_nonneg _) (hb1 hr.2.2)
  have i1 : IntegrableOn (fun r ↦ cubeInvSqrt r - r.1 * cubeInvSqrt r) _ := h0'.sub hx
  have i2 : IntegrableOn (fun r ↦ (cubeInvSqrt r - r.1 * cubeInvSqrt r) - r.2.1 * cubeInvSqrt r)
      _ := i1.sub hy
  have i3 : IntegrableOn (fun r ↦ ((cubeInvSqrt r - r.1 * cubeInvSqrt r) - r.2.1 * cubeInvSqrt r)
      - r.2.2 * cubeInvSqrt r) _ := i2.sub hz
  have i4 : IntegrableOn (fun r ↦ (((cubeInvSqrt r - r.1 * cubeInvSqrt r) - r.2.1 * cubeInvSqrt r)
      - r.2.2 * cubeInvSqrt r) + r.1 * r.2.1 * cubeInvSqrt r) _ := i3.add hxy
  have i5 : IntegrableOn (fun r ↦ ((((cubeInvSqrt r - r.1 * cubeInvSqrt r) - r.2.1 * cubeInvSqrt r)
      - r.2.2 * cubeInvSqrt r) + r.1 * r.2.1 * cubeInvSqrt r) + r.1 * r.2.2 * cubeInvSqrt r) _ :=
    i4.add hxz
  have i6 : IntegrableOn (fun r ↦ (((((cubeInvSqrt r - r.1 * cubeInvSqrt r) - r.2.1 * cubeInvSqrt r)
      - r.2.2 * cubeInvSqrt r) + r.1 * r.2.1 * cubeInvSqrt r) + r.1 * r.2.2 * cubeInvSqrt r) +
      r.2.1 * r.2.2 * cubeInvSqrt r) _ := i5.add hyz
  have hexp : ∀ r : ℝ × ℝ × ℝ, ((1 - r.1) * (1 - r.2.1) * (1 - r.2.2)) * cubeInvSqrt r =
      ((((((cubeInvSqrt r - r.1 * cubeInvSqrt r) - r.2.1 * cubeInvSqrt r) - r.2.2 * cubeInvSqrt r)
        + r.1 * r.2.1 * cubeInvSqrt r) + r.1 * r.2.2 * cubeInvSqrt r) +
        r.2.1 * r.2.2 * cubeInvSqrt r) - r.1 * r.2.1 * r.2.2 * cubeInvSqrt r := fun r ↦ by ring
  rw [cubeReduced_symm_eq_eight, hto_3d,
    setIntegral_congr_fun (measurableSet_Ioc.prod (measurableSet_Ioc.prod measurableSet_Ioc))
      fun r _ ↦ hexp r,
    integral_sub i6 hxyz, integral_add i5 hyz, integral_add i4 hxz, integral_add i3 hxy,
    integral_sub i2 hz, integral_sub i1 hy, integral_sub h0' hx, hI000_r, cube_int_100_x,
    cube_int_100_y, hI100_z, cube_int_110_xy, cube_int_110_xz, hI110_yz, hI111_r,
    cubeI000_eq, cubeI100_eq, cubeI110_eq, cubeI111_eq]
  ring

end Papers.arxiv_2605_06693
