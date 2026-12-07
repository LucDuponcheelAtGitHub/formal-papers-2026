module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandru F. Radu, "Uniqueness in Lorentz
   Spaces of the 2d Navier-Stokes equation", arXiv:2603.02354v1, https://arxiv.org/abs/2603.02354.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_02354.PeriodicTorus
public import TauCeti.Analysis.PDE.HeatKernel.Derivatives

import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Basic
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Whole-Space and Periodic 2D Oseen Tensor Kernels and Lemma 2.1

This module constructs the whole-space two-dimensional Oseen tensor kernel `oseenKernel2D`
and its `ℤ²`-periodization `periodicOseenKernel` (`Eq. (8)` / `eq:kernel-form`), establishes the
pointwise `(‖x‖ + √t)⁻³` scale-invariant bound (`Eq. (13)` / `eq:Oseen-pointwise`) and `t⁻¹/²`
`L¹(ℝ²)` bound, and proves Lemma 2.1 (`lem:Kper-bounds`):
`‖K_{per}(t)‖_{L¹(𝕋²)} ≤ C t⁻¹/²` and `‖K_{per}(t)‖_{L∞(𝕋²)} ≤ C (1 + t⁻³/²)`.

## Main declarations

* `Papers.arxiv_2603_02354.oseenKernel2D`,
  `Papers.arxiv_2603_02354.measurable_oseenKernel2D`,
  `Papers.arxiv_2603_02354.exists_abs_oseenKernel2D_le`,
  `Papers.arxiv_2603_02354.integrable_oseenKernel2D`,
  `Papers.arxiv_2603_02354.exists_integral_abs_oseenKernel2D_le`:
  the whole-space 2D Oseen tensor kernel, its `(‖x‖ + √t)⁻³` pointwise decay
  (`Eq. (13)` / `eq:Oseen-pointwise`), and its `t⁻¹/²` `L¹(ℝ²)` bound.
* `Papers.arxiv_2603_02354.periodicOseenKernel`,
  `Papers.arxiv_2603_02354.integrable_periodicOseenKernel`,
  `Papers.arxiv_2603_02354.exists_periodicOseenKernel_bounds`:
  the periodic 2D Oseen kernel (`Eq. (8)` / `eq:kernel-form`), its integrability, and its
  `L¹(𝕋²) ≤ C t⁻¹/²` and `L∞(𝕋²) ≤ C (1 + t⁻³/²)` bounds (Lemma 2.1, `lem:Kper-bounds`).

## Source correspondence

* `Uniqueness_in_Lorentz_Spaces_of_the_2d_NSE_tex_file.tex`
  (`arXiv:2603.02354v1`, Section 2.2–2.3):
  * `Eq. (8)` (`eq:kernel-form`): `periodicOseenKernel`.
  * Lemma 2.1 (`lem:Kper-bounds`), `Eq. (13)` (`eq:Oseen-pointwise`):
    `oseenKernel2D`, `exists_abs_oseenKernel2D_le`, `exists_integral_abs_oseenKernel2D_le`,
    `exists_periodicOseenKernel_bounds`.

-/

public section

noncomputable section

namespace Papers.arxiv_2603_02354

open Filter MeasureTheory Metric Module Set
open scoped ENNReal NNReal Real

/-! ### Section 1: Whole-space 2D Oseen tensor kernel and pointwise / `L¹(ℝ²)` decay -/

private lemma finrank_vec2 : Module.finrank ℝ Vec2 = 2 := by
  rw [finrank_euclideanSpace, Fintype.card_fin]

private lemma norm_single_vec2 (i : Fin 2) :
    ‖(EuclideanSpace.single i (1 : ℝ) : Vec2)‖ = 1 := by
  simp

/-- The whole-space 2D Oseen tensor kernel (`Eq. (8)` / `eq:kernel-form`):
`K_{jkl}(x, t) = δ_{jk} ∂_l W_t(x) + ∫_t^∞ ∂_l ∂_j ∂_k W_s(x) ds` for `j, k, l ∈ Fin 2`. -/
@[nolint defsWithUnderscore]
def oseenKernel2D (j k l : Fin 2) (t : ℝ) (x : Vec2) : ℝ :=
  (if j = k then fderiv ℝ (TauCeti.heatKernel t) x (EuclideanSpace.single l 1) else 0) +
    ∫ s in Ioi t, iteratedFDeriv ℝ 3 (TauCeti.heatKernel s) x
      ![EuclideanSpace.single l 1, EuclideanSpace.single j 1, EuclideanSpace.single k 1]

/-- Pointwise expansion of the whole-space 2D Oseen tensor kernel. -/
theorem oseenKernel2D_apply (j k l : Fin 2) (t : ℝ) (x : Vec2) :
    oseenKernel2D j k l t x =
      (if j = k then fderiv ℝ (TauCeti.heatKernel t) x (EuclideanSpace.single l 1) else 0) +
        ∫ s in Ioi t, iteratedFDeriv ℝ 3 (TauCeti.heatKernel s) x
          ![EuclideanSpace.single l 1, EuclideanSpace.single j 1, EuclideanSpace.single k 1] := by
  simp [oseenKernel2D]

private def oseenKernel2DPos (j k l : Fin 2) (p : ℝ × Vec2) : ℝ :=
  (if j = k then p.1 ^ (-(((2 : ℕ) : ℝ) + ((1 : ℕ) : ℝ)) / 2) *
    iteratedFDeriv ℝ 1 (TauCeti.heatKernel 1) (p.1 ^ (-1 / 2 : ℝ) • p.2)
      ![EuclideanSpace.single l 1] else 0) +
    ∫ s in Ioi (0 : ℝ), {q : (ℝ × Vec2) × ℝ | q.1.1 < q.2}.indicator
      (fun q ↦ q.2 ^ (-(((2 : ℕ) : ℝ) + ((3 : ℕ) : ℝ)) / 2) *
        iteratedFDeriv ℝ 3 (TauCeti.heatKernel 1) (q.2 ^ (-1 / 2 : ℝ) • q.1.2)
          ![EuclideanSpace.single l 1, EuclideanSpace.single j 1, EuclideanSpace.single k 1]) (p, s)

private lemma stronglyMeasurable_oseenKernel2DPos (j k l : Fin 2) :
    StronglyMeasurable (oseenKernel2DPos j k l) := by
  have hmeas_iter (m : ℕ) (w : Fin m → Vec2) :
      Measurable (fun p : ℝ × Vec2 ↦
        p.1 ^ (-(((2 : ℕ) : ℝ) + (m : ℝ)) / 2) *
          iteratedFDeriv ℝ m (TauCeti.heatKernel 1) (p.1 ^ (-1 / 2 : ℝ) • p.2) w) := by
    have hcont : Continuous (fun x : Vec2 ↦
        iteratedFDeriv ℝ m (TauCeti.heatKernel 1) x w) :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ Vec2) ℝ w).continuous.comp
        ((TauCeti.contDiff_heatKernel (E := Vec2) (k := m) 1).continuous_iteratedFDeriv le_rfl)
    exact (measurable_fst.pow_const _).mul
      (hcont.measurable.comp ((measurable_fst.pow_const (-1 / 2 : ℝ)).smul measurable_snd))
  set v : Fin 3 → Vec2 :=
    ![EuclideanSpace.single l 1, EuclideanSpace.single j 1, EuclideanSpace.single k 1]
  have hm1 : StronglyMeasurable (fun p : ℝ × Vec2 ↦
      if j = k then p.1 ^ (-(((2 : ℕ) : ℝ) + ((1 : ℕ) : ℝ)) / 2) *
        iteratedFDeriv ℝ 1 (TauCeti.heatKernel 1) (p.1 ^ (-1 / 2 : ℝ) • p.2)
          ![EuclideanSpace.single l 1] else 0) := by
    split_ifs
    · exact (hmeas_iter 1 ![EuclideanSpace.single l 1]).stronglyMeasurable
    · exact stronglyMeasurable_const
  have hS : MeasurableSet {q : (ℝ × Vec2) × ℝ | q.1.1 < q.2} :=
    (isOpen_lt (continuous_fst.comp continuous_fst) continuous_snd).measurableSet
  have hG : StronglyMeasurable (fun q : (ℝ × Vec2) × ℝ ↦
      {q : (ℝ × Vec2) × ℝ | q.1.1 < q.2}.indicator
        (fun q ↦ q.2 ^ (-(((2 : ℕ) : ℝ) + ((3 : ℕ) : ℝ)) / 2) *
          iteratedFDeriv ℝ 3 (TauCeti.heatKernel 1) (q.2 ^ (-1 / 2 : ℝ) • q.1.2) v) q) :=
    (((hmeas_iter 3 v).comp
      (measurable_snd.prodMk (measurable_snd.comp measurable_fst))).indicator hS).stronglyMeasurable
  exact hm1.add (hG.integral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ))))

private lemma oseenKernel2DPos_eq_of_pos (j k l : Fin 2) {t : ℝ} (ht : 0 < t) (x : Vec2) :
    oseenKernel2DPos j k l (t, x) = oseenKernel2D j k l t x := by
  set v : Fin 3 → Vec2 :=
    ![EuclideanSpace.single l 1, EuclideanSpace.single j 1, EuclideanSpace.single k 1]
  rw [oseenKernel2DPos, oseenKernel2D]; congr 1
  · split_ifs
    · have h := congrArg (fun L ↦ L ![EuclideanSpace.single l 1])
        (TauCeti.iteratedFDeriv_heatKernel_eq_rpow_smul (E := Vec2) ht.le 1 x)
      simpa [finrank_vec2, iteratedFDeriv_one_apply] using h.symm
    · rfl
  · have heq : ∀ s ∈ Ioi (0 : ℝ),
        {q : (ℝ × Vec2) × ℝ | q.1.1 < q.2}.indicator
          (fun q ↦ q.2 ^ (-(((2 : ℕ) : ℝ) + ((3 : ℕ) : ℝ)) / 2) *
            iteratedFDeriv ℝ 3 (TauCeti.heatKernel 1) (q.2 ^ (-1 / 2 : ℝ) • q.1.2) v) ((t, x), s) =
        (Ioi t).indicator (fun s ↦ iteratedFDeriv ℝ 3 (TauCeti.heatKernel s) x v) s := by
      intro s hs
      by_cases hts : t < s
      · rw [indicator_of_mem (show t < s from hts), indicator_of_mem (show s ∈ Ioi t from hts)]
        have h := congrArg (fun L ↦ L v)
          (TauCeti.iteratedFDeriv_heatKernel_eq_rpow_smul (E := Vec2) (mem_Ioi.mp hs).le 3 x)
        simpa [finrank_vec2] using h.symm
      · simp [hts]
    rw [setIntegral_congr_fun measurableSet_Ioi heq, setIntegral_indicator measurableSet_Ioi,
      inter_eq_self_of_subset_right (Ioi_subset_Ioi ht.le)]

/-- Borel measurability of `x ↦ oseenKernel2D j k l t x` for `t > 0`. -/
theorem measurable_oseenKernel2D (j k l : Fin 2) {t : ℝ} (ht : 0 < t) :
    Measurable (oseenKernel2D j k l t) := by
  have heq : oseenKernel2D j k l t = fun x : Vec2 ↦ oseenKernel2DPos j k l (t, x) :=
    funext fun x ↦ (oseenKernel2DPos_eq_of_pos j k l ht x).symm
  rw [heq]
  exact (stronglyMeasurable_oseenKernel2DPos j k l).measurable.comp
    (measurable_const.prodMk measurable_id)

/-- Pointwise scale-invariant bound for the 2D Oseen kernel (`Eq. (13)` / `eq:Oseen-pointwise`):
there exists `C > 0` such that `|oseenKernel2D j k l t x| ≤ C * (‖x‖ + √t) ^ (-3 : ℝ)` for all
`j, k, l`, `t > 0`, and `x ∈ ℝ²`. -/
theorem exists_abs_oseenKernel2D_le :
    ∃ C > 0, ∀ (j k l : Fin 2) {t : ℝ}, 0 < t → ∀ x : Vec2,
      |oseenKernel2D j k l t x| ≤ C * (‖x‖ + Real.sqrt t) ^ (-3 : ℝ) := by
  obtain ⟨C₁, hC₁⟩ := TauCeti.exists_norm_iteratedFDeriv_heatKernel_le_rpow_mul_exp (E := Vec2) 1
  obtain ⟨C₃, hC₃⟩ := TauCeti.exists_norm_iteratedFDeriv_heatKernel_le_rpow_mul_exp (E := Vec2) 3
  set M₁ : ℝ := max C₁ 1
  set M₃ : ℝ := max C₃ 1
  have hM₁ : 0 < M₁ := by positivity
  have hM₃ : 0 < M₃ := by positivity
  set C_γ : ℝ := 8 ^ (3 / 2 : ℝ) * Real.Gamma (3 / 2)
  have hC_γ : 0 < C_γ := mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
    (Real.Gamma_pos_of_pos (by norm_num))
  set K : ℝ := max (M₁ + (2 / 3) * M₃) (128 * M₁ + C_γ * M₃)
  refine ⟨8 * K, by positivity, fun j k l {t} ht x ↦ ?_⟩
  set v : Fin 3 → Vec2 :=
    ![EuclideanSpace.single l 1, EuclideanSpace.single j 1, EuclideanSpace.single k 1]
  have hv1 : ∏ i : Fin 3, ‖v i‖ = 1 := by simp [v, Fin.prod_univ_three]
  have h3bound (s : ℝ) (hs : 0 < s) :
      |iteratedFDeriv ℝ 3 (TauCeti.heatKernel s) x v| ≤
        M₃ * s ^ (-5 / 2 : ℝ) * Real.exp (-‖x‖ ^ 2 / (8 * s)) := by
    have hnorm := (iteratedFDeriv ℝ 3 (TauCeti.heatKernel s) x).le_opNorm v
    rw [hv1, mul_one, Real.norm_eq_abs] at hnorm
    have hb := hC₃ s hs x
    rw [finrank_vec2, show -(((2 : ℕ) : ℝ) + ((3 : ℕ) : ℝ)) / 2 = (-5 / 2 : ℝ) by norm_num] at hb
    refine hnorm.trans (hb.trans ?_)
    gcongr
    exact le_max_left C₃ 1
  have h1bound : |fderiv ℝ (TauCeti.heatKernel t) x (EuclideanSpace.single l 1)| ≤
      M₁ * t ^ (-3 / 2 : ℝ) * Real.exp (-‖x‖ ^ 2 / (8 * t)) := by
    have hnorm := (fderiv ℝ (TauCeti.heatKernel t) x).le_opNorm (EuclideanSpace.single l 1)
    rw [norm_single_vec2, mul_one, Real.norm_eq_abs] at hnorm
    have hb := hC₁ t ht x
    rw [finrank_vec2, norm_iteratedFDeriv_one,
      show -(((2 : ℕ) : ℝ) + ((1 : ℕ) : ℝ)) / 2 = (-3 / 2 : ℝ) by norm_num] at hb
    refine hnorm.trans (hb.trans ?_)
    gcongr
    exact le_max_left C₁ 1
  rcases le_total ‖x‖ (Real.sqrt t) with hx | hx
  · have htime : |oseenKernel2D j k l t x| ≤ (M₁ + (2 / 3) * M₃) * t ^ (-3 / 2 : ℝ) := by
      rw [oseenKernel2D]; refine (abs_add_le _ _).trans ?_
      have hterm1 : |if j = k then fderiv ℝ (TauCeti.heatKernel t) x (EuclideanSpace.single l 1)
          else 0| ≤ M₁ * t ^ (-3 / 2 : ℝ) := by
        split_ifs
        · exact h1bound.trans (mul_le_of_le_one_right (by positivity)
            (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith)
              (by positivity))))
        · rw [abs_zero]; positivity
      have hint_t : ∫ s in Ioi t, M₃ * s ^ (-5 / 2 : ℝ) = ((2 / 3) * M₃) * t ^ (-3 / 2 : ℝ) := by
        rw [integral_const_mul, integral_Ioi_rpow_of_lt (a := -5 / 2) (by norm_num) ht,
          show (-5 / 2 : ℝ) + 1 = -3 / 2 by norm_num]
        ring
      have hterm2 : |∫ s in Ioi t, iteratedFDeriv ℝ 3 (TauCeti.heatKernel s) x v| ≤
          ((2 / 3) * M₃) * t ^ (-3 / 2 : ℝ) := by
        rw [← hint_t, ← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le
          ((integrableOn_Ioi_rpow_of_lt (a := -5 / 2) (by norm_num) ht).const_mul M₃)
          ((ae_restrict_mem measurableSet_Ioi).mono fun s hs ↦ ?_)
        have hspos : 0 < s := ht.trans hs; rw [Real.norm_eq_abs]
        exact (h3bound s hspos).trans (mul_le_of_le_one_right (by positivity)
          (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith)
            (by positivity))))
      linarith
    have h2sq : (2 * Real.sqrt t) ^ (-3 : ℝ) = (8 : ℝ)⁻¹ * t ^ (-3 / 2 : ℝ) := by
      rw [Real.mul_rpow zero_le_two (Real.sqrt_nonneg t), Real.sqrt_eq_rpow,
        ← Real.rpow_mul ht.le, show (1 / 2 : ℝ) * (-3) = -3 / 2 by norm_num,
        Real.rpow_neg zero_le_two]
      norm_num
    calc |oseenKernel2D j k l t x|
        ≤ K * t ^ (-3 / 2 : ℝ) := htime.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
            (by positivity))
      _ = 8 * K * (2 * Real.sqrt t) ^ (-3 : ℝ) := by rw [h2sq]; ring
      _ ≤ 8 * K * (‖x‖ + Real.sqrt t) ^ (-3 : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num))
            (by positivity)
  · have hxpos : 0 < ‖x‖ := (Real.sqrt_pos.mpr ht).trans_le hx
    have h2x : (2 * ‖x‖) ^ (-3 : ℝ) = (8 : ℝ)⁻¹ * ‖x‖ ^ (-3 : ℝ) := by
      rw [Real.mul_rpow zero_le_two hxpos.le, Real.rpow_neg zero_le_two]; norm_num
    have hspace : |oseenKernel2D j k l t x| ≤ (128 * M₁ + C_γ * M₃) * ‖x‖ ^ (-3 : ℝ) := by
      rw [oseenKernel2D]; refine (abs_add_le _ _).trans ?_
      have hterm1 : |if j = k then fderiv ℝ (TauCeti.heatKernel t) x (EuclideanSpace.single l 1)
          else 0| ≤ 128 * M₁ * ‖x‖ ^ (-3 : ℝ) := by
        split_ifs
        · refine h1bound.trans ?_
          set u : ℝ := ‖x‖ ^ 2 / (8 * t); have hu : 0 < u := by positivity
          have hexp_le : Real.exp (-u) ≤ 2 * u ^ (-2 : ℝ) := by
            have hpoly : u ^ 2 / 2 ≤ Real.exp u := by
              have h := Real.sum_le_exp_of_nonneg hu.le 3
              simp [Finset.sum_range_succ, Nat.factorial] at h; linarith
            rw [Real.exp_neg, Real.rpow_neg hu.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
              Real.rpow_natCast, inv_le_iff_one_le_mul₀' (Real.exp_pos u)]
            have hdiv : 1 ≤ Real.exp u / (u ^ 2 / 2) := (one_le_div (by positivity)).mpr hpoly
            have heq : Real.exp u / (u ^ 2 / 2) = Real.exp u * (2 * (u ^ 2)⁻¹) := by
              field_simp [hu.ne']
            linarith
          rw [show -‖x‖ ^ 2 / (8 * t) = -u by simp only [u, neg_div]]
          have hu2 : u ^ (-2 : ℝ) = 64 * t ^ (2 : ℝ) * ‖x‖ ^ (-4 : ℝ) := by
            simp only [u]
            rw [Real.div_rpow (sq_nonneg ‖x‖) (by positivity),
              Real.mul_rpow (by positivity : (0 : ℝ) ≤ 8) ht.le,
              ← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul hxpos.le,
              show ((2 : ℕ) : ℝ) * (-2 : ℝ) = -4 by norm_num,
              show (8 : ℝ) ^ (-2 : ℝ) = (64 : ℝ)⁻¹ by rw [Real.rpow_neg (by positivity)]; norm_num,
              Real.rpow_neg ht.le]
            field_simp [(Real.rpow_pos_of_pos ht (2 : ℝ)).ne']
          have hsqt_le : t ^ (1 / 2 : ℝ) ≤ ‖x‖ := by
            simpa only [Real.sqrt_eq_rpow] using hx
          have ht_comb : t ^ (-3 / 2 : ℝ) * t ^ (2 : ℝ) = t ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_add ht]; norm_num
          have hx_comb : ‖x‖ ^ (1 : ℝ) * ‖x‖ ^ (-4 : ℝ) = ‖x‖ ^ (-3 : ℝ) := by
            rw [← Real.rpow_add hxpos]; norm_num
          have hstep1 : M₁ * t ^ (-3 / 2 : ℝ) * Real.exp (-u) ≤
              M₁ * (128 * (t ^ (1 / 2 : ℝ) * ‖x‖ ^ (-4 : ℝ))) := by
            calc M₁ * t ^ (-3 / 2 : ℝ) * Real.exp (-u)
                ≤ M₁ * t ^ (-3 / 2 : ℝ) * (2 * u ^ (-2 : ℝ)) :=
                  mul_le_mul_of_nonneg_left hexp_le (by positivity)
              _ = M₁ * (128 * ((t ^ (-3 / 2 : ℝ) * t ^ (2 : ℝ)) * ‖x‖ ^ (-4 : ℝ))) := by
                  rw [hu2]; ring
              _ = M₁ * (128 * (t ^ (1 / 2 : ℝ) * ‖x‖ ^ (-4 : ℝ))) := by rw [ht_comb]
          have hstep2 : M₁ * (128 * (t ^ (1 / 2 : ℝ) * ‖x‖ ^ (-4 : ℝ))) ≤
              M₁ * (128 * (‖x‖ * ‖x‖ ^ (-4 : ℝ))) := by
            gcongr
          calc M₁ * t ^ (-3 / 2 : ℝ) * Real.exp (-u)
              ≤ M₁ * (128 * (‖x‖ * ‖x‖ ^ (-4 : ℝ))) := hstep1.trans hstep2
            _ = M₁ * (128 * (‖x‖ ^ (1 : ℝ) * ‖x‖ ^ (-4 : ℝ))) := by rw [Real.rpow_one]
            _ = 128 * M₁ * ‖x‖ ^ (-3 : ℝ) := by rw [hx_comb]; ring
        · rw [abs_zero]; positivity
      have hr : 0 < ‖x‖ ^ 2 / 8 := by positivity
      have hdom0 : IntegrableOn (fun s : ℝ ↦ s ^ (-5 / 2 : ℝ) * Real.exp (-(‖x‖ ^ 2 / 8 / s)))
          (Ioi 0) :=
        (TauCeti.integrableOn_rpow_mul_exp_neg_div_Ioi (a := 3 / 2) (by norm_num) hr).congr_fun
          (fun _ _ ↦ by norm_num) measurableSet_Ioi
      have hint_x : ∫ s in Ioi t, M₃ * (s ^ (-5 / 2 : ℝ) * Real.exp (-(‖x‖ ^ 2 / 8 / s))) ≤
          C_γ * M₃ * ‖x‖ ^ (-3 : ℝ) := by
        rw [integral_const_mul]
        have hle0 := setIntegral_mono_set hdom0
          ((ae_restrict_mem measurableSet_Ioi).mono fun s hs ↦
            mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp hs).le _) (Real.exp_pos _).le)
          (ae_of_all _ fun _ hs ↦ Ioi_subset_Ioi ht.le hs)
        have heval : ∫ s in Ioi (0 : ℝ), s ^ (-5 / 2 : ℝ) * Real.exp (-(‖x‖ ^ 2 / 8 / s)) =
            C_γ * ‖x‖ ^ (-3 : ℝ) := by
          have h := TauCeti.integral_rpow_mul_exp_neg_div_Ioi (a := 3 / 2) (by norm_num) hr
          rw [show -((3 / 2 : ℝ) + 1) = -5 / 2 by norm_num] at h
          rw [h, show (1 / (‖x‖ ^ 2 / 8)) = 8 * (‖x‖ ^ 2)⁻¹ by field_simp,
            Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow (sq_nonneg _),
            ← Real.rpow_neg (sq_nonneg _), ← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul hxpos.le,
            show ((2 : ℕ) : ℝ) * (-(3 / 2 : ℝ)) = -3 by norm_num]
          simp only [C_γ]
          ring
        rw [heval] at hle0
        nlinarith [hM₃]
      have hterm2 : |∫ s in Ioi t, iteratedFDeriv ℝ 3 (TauCeti.heatKernel s) x v| ≤
          C_γ * M₃ * ‖x‖ ^ (-3 : ℝ) := by
        rw [← Real.norm_eq_abs]
        refine (norm_integral_le_of_norm_le ((hdom0.mono_set (Ioi_subset_Ioi ht.le)).const_mul M₃)
          ((ae_restrict_mem measurableSet_Ioi).mono fun s hs ↦ ?_)).trans hint_x
        rw [Real.norm_eq_abs, ← mul_assoc, show -(‖x‖ ^ 2 / 8 / s) = -‖x‖ ^ 2 / (8 * s) by ring]
        exact h3bound s (ht.trans hs)
      linarith
    calc |oseenKernel2D j k l t x|
        ≤ K * ‖x‖ ^ (-3 : ℝ) := hspace.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
            (by positivity))
      _ = 8 * K * (2 * ‖x‖) ^ (-3 : ℝ) := by rw [h2x]; ring
      _ ≤ 8 * K * (‖x‖ + Real.sqrt t) ^ (-3 : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num))
            (by positivity)

private lemma abs_oseenKernel2D_le_quadratic_dom {C t : ℝ} (hC : 0 ≤ C) (ht : 0 < t) (x : Vec2) :
    C * (‖x‖ + Real.sqrt t) ^ (-3 : ℝ) ≤
      (2 ^ (3 / 2 : ℝ) * C) * ((Real.sqrt t) ^ 2 + ‖x‖ ^ 2) ^ (-3 / 2 : ℝ) := by
  have hsq : (Real.sqrt t) ^ 2 + ‖x‖ ^ 2 ≤ 2 * (‖x‖ + Real.sqrt t) ^ 2 := by
    nlinarith [norm_nonneg x, (Real.sqrt_pos.mpr ht).le, sq_nonneg (‖x‖ - Real.sqrt t)]
  have hrpow : (2 * (‖x‖ + Real.sqrt t) ^ 2) ^ (-3 / 2 : ℝ) ≤
      ((Real.sqrt t) ^ 2 + ‖x‖ ^ 2) ^ (-3 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hsq (by norm_num)
  have hsimp : (2 * (‖x‖ + Real.sqrt t) ^ 2) ^ (-3 / 2 : ℝ) =
      (2 ^ (3 / 2 : ℝ))⁻¹ * (‖x‖ + Real.sqrt t) ^ (-3 : ℝ) := by
    rw [Real.mul_rpow zero_le_two (sq_nonneg _),
      show (-3 / 2 : ℝ) = -(3 / 2 : ℝ) by norm_num, Real.rpow_neg zero_le_two,
      ← Real.rpow_natCast (‖x‖ + Real.sqrt t) 2, ← Real.rpow_mul (by positivity),
      show ((2 : ℕ) : ℝ) * (-(3 / 2 : ℝ)) = -3 by norm_num]
  calc C * (‖x‖ + Real.sqrt t) ^ (-3 : ℝ)
      = (2 ^ (3 / 2 : ℝ) * C) * ((2 ^ (3 / 2 : ℝ))⁻¹ * (‖x‖ + Real.sqrt t) ^ (-3 : ℝ)) := by
        have h2 : (2 : ℝ) ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two _).ne'
        field_simp [h2]
    _ = (2 ^ (3 / 2 : ℝ) * C) * (2 * (‖x‖ + Real.sqrt t) ^ 2) ^ (-3 / 2 : ℝ) := by rw [hsimp]
    _ ≤ (2 ^ (3 / 2 : ℝ) * C) * ((Real.sqrt t) ^ 2 + ‖x‖ ^ 2) ^ (-3 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left hrpow (by positivity)

/-- Spatial `L¹(ℝ²)` integrability of `oseenKernel2D j k l t` for `t > 0`. -/
theorem integrable_oseenKernel2D (j k l : Fin 2) {t : ℝ} (ht : 0 < t) :
    Integrable (oseenKernel2D j k l t) (volume : Measure Vec2) := by
  obtain ⟨C, hC, hK⟩ := exists_abs_oseenKernel2D_le
  have hdom : Integrable (fun x : Vec2 ↦
      (2 ^ (3 / 2 : ℝ) * C) * ((Real.sqrt t) ^ 2 + ‖x‖ ^ 2) ^ (-(3 : ℝ) / 2)) volume :=
    (TauCeti.integrable_rpow_neg_sq_add_norm_sq (volume : Measure Vec2)
      (Real.sqrt_pos.mpr ht).ne' (r := 3) (by rw [finrank_vec2]; norm_num)).const_mul _
  refine hdom.mono' (measurable_oseenKernel2D j k l ht).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, show -(3 : ℝ) / 2 = (-3 / 2 : ℝ) by norm_num]
  exact (hK j k l ht x).trans (abs_oseenKernel2D_le_quadratic_dom hC.le ht x)

/-- Whole-space `L¹(ℝ²)` bound `∫ x : Vec2, |oseenKernel2D j k l t x| ≤ C * t ^ (-1 / 2 : ℝ)`. -/
theorem exists_integral_abs_oseenKernel2D_le :
    ∃ C > 0, ∀ (j k l : Fin 2) {t : ℝ}, 0 < t →
      ∫ x : Vec2, |oseenKernel2D j k l t x| ≤ C * t ^ (-1 / 2 : ℝ) := by
  obtain ⟨C₀, hC₀, hK⟩ := exists_abs_oseenKernel2D_le
  set I₁ : ℝ := ∫ y : Vec2, (1 + ‖y‖ ^ 2) ^ (-3 / 2 : ℝ)
  have hint1 : Integrable (fun y : Vec2 ↦ (1 + ‖y‖ ^ 2) ^ (-3 / 2 : ℝ)) volume := by
    have h := TauCeti.integrable_rpow_neg_sq_add_norm_sq (volume : Measure Vec2)
      one_ne_zero (r := 3) (by rw [finrank_vec2]; norm_num)
    simpa [show (1 : ℝ) ^ 2 = 1 by norm_num,
      show -(3 : ℝ) / 2 = (-3 / 2 : ℝ) by norm_num] using h
  have hpos_base (y : Vec2) : 0 < 1 + ‖y‖ ^ 2 :=
    add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)
  have hcont1 : Continuous (fun y : Vec2 ↦ (1 + ‖y‖ ^ 2) ^ (-3 / 2 : ℝ)) :=
    (continuous_const.add (continuous_norm.pow 2)).rpow_const fun y ↦ Or.inl (hpos_base y).ne'
  have hI₁_pos : 0 < I₁ :=
    integral_pos_of_integrable_nonneg_ne_zero hcont1 hint1 (fun _ ↦ by positivity) (x := 0)
      (by simp)
  set C₁ : ℝ := 2 ^ (3 / 2 : ℝ) * C₀ * I₁
  refine ⟨C₁, by positivity, fun j k l {t} ht ↦ ?_⟩
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hint_dom : Integrable (fun x : Vec2 ↦
      (2 ^ (3 / 2 : ℝ) * C₀) * ((Real.sqrt t) ^ 2 + ‖x‖ ^ 2) ^ (-3 / 2 : ℝ)) volume := by
    have h := (TauCeti.integrable_rpow_neg_sq_add_norm_sq (volume : Measure Vec2)
      hst.ne' (r := 3) (by rw [finrank_vec2]; norm_num)).const_mul (2 ^ (3 / 2 : ℝ) * C₀)
    simpa [show -(3 : ℝ) / 2 = (-3 / 2 : ℝ) by norm_num] using h
  have hmono : ∫ x : Vec2, |oseenKernel2D j k l t x| ≤
      ∫ x : Vec2, (2 ^ (3 / 2 : ℝ) * C₀) * ((Real.sqrt t) ^ 2 + ‖x‖ ^ 2) ^ (-3 / 2 : ℝ) :=
    integral_mono (integrable_oseenKernel2D j k l ht).abs hint_dom fun x ↦
      (hK j k l ht x).trans (abs_oseenKernel2D_le_quadratic_dom hC₀.le ht x)
  have hscale : ∫ x : Vec2, ((Real.sqrt t) ^ 2 + ‖x‖ ^ 2) ^ (-3 / 2 : ℝ) =
      t ^ (-1 / 2 : ℝ) * I₁ := by
    have heq : (fun x : Vec2 ↦ ((Real.sqrt t) ^ 2 + ‖x‖ ^ 2) ^ (-3 / 2 : ℝ)) =
        fun x ↦ (Real.sqrt t) ^ (-3 : ℝ) * (1 + ‖(Real.sqrt t)⁻¹ • x‖ ^ 2) ^ (-3 / 2 : ℝ) := by
      ext x
      have hsq_eq : (Real.sqrt t) ^ 2 + ‖x‖ ^ 2 =
          (Real.sqrt t) ^ 2 * (1 + ‖(Real.sqrt t)⁻¹ • x‖ ^ 2) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hst), mul_pow, inv_pow]
        have hsq : (Real.sqrt t) ^ 2 ≠ 0 := (sq_pos_of_pos hst).ne'
        field_simp [hsq]
      rw [hsq_eq, Real.mul_rpow (sq_nonneg _) (by positivity),
        ← Real.rpow_natCast (Real.sqrt t) 2, ← Real.rpow_mul hst.le,
        show ((2 : ℕ) : ℝ) * (-3 / 2 : ℝ) = -3 by norm_num]
    rw [heq, integral_const_mul,
      Measure.integral_comp_inv_smul_of_nonneg (μ := (volume : Measure Vec2))
        (fun y : Vec2 ↦ (1 + ‖y‖ ^ 2) ^ (-3 / 2 : ℝ)) hst.le,
      finrank_vec2, smul_eq_mul, ← mul_assoc]
    congr 1
    rw [← Real.rpow_natCast (Real.sqrt t) 2, ← Real.rpow_add hst,
      show (-3 : ℝ) + ((2 : ℕ) : ℝ) = -1 by norm_num, Real.sqrt_eq_rpow,
      ← Real.rpow_mul ht.le, show (1 / 2 : ℝ) * (-1) = -1 / 2 by norm_num]
  calc ∫ x : Vec2, |oseenKernel2D j k l t x|
      ≤ (2 ^ (3 / 2 : ℝ) * C₀) * ∫ x : Vec2, ((Real.sqrt t) ^ 2 + ‖x‖ ^ 2) ^ (-3 / 2 : ℝ) := by
        simpa only [integral_const_mul] using hmono
    _ = C₁ * t ^ (-1 / 2 : ℝ) := by rw [hscale]; simp only [C₁]; ring

/-! ### Section 2: Periodic 2D Oseen kernel and Lemma 2.1 (`lem:Kper-bounds`) -/

/-- The periodic 2D Oseen tensor kernel `K_{per, jkl}(x, t) = ∑_{n ∈ ℤ²} K_{jkl}(rep(x) + n, t)`
on `𝕋²` (`Eq. (8)` / `eq:kernel-form`). -/
@[nolint defsWithUnderscore]
def periodicOseenKernel (j k l : Fin 2) (t : ℝ) (x : Torus2) : ℝ :=
  periodize2D (oseenKernel2D j k l t) x

/-- Definitional unfolding of `periodicOseenKernel`. -/
theorem periodicOseenKernel_apply (j k l : Fin 2) (t : ℝ) (x : Torus2) :
    periodicOseenKernel j k l t x = periodize2D (oseenKernel2D j k l t) x := by
  simp [periodicOseenKernel]

/-- Spatial `L¹(𝕋²)` integrability of `periodicOseenKernel j k l t` for `t > 0`. -/
theorem integrable_periodicOseenKernel (j k l : Fin 2) {t : ℝ} (ht : 0 < t) :
    Integrable (periodicOseenKernel j k l t) μT2 :=
  integrable_periodize2D (measurable_oseenKernel2D j k l ht) (integrable_oseenKernel2D j k l ht)

/-- **Lemma 2.1** (`lem:Kper-bounds`): for `t > 0`, the periodic 2D Oseen kernel satisfies
`‖K_{per}(t)‖_{L¹(𝕋²)} ≤ C t⁻¹/²` and `‖K_{per}(t)‖_{L∞(𝕋²)} ≤ C (1 + t⁻³/²)` uniformly in
`j, k, l ∈ Fin 2` and `x ∈ 𝕋²`. -/
theorem exists_periodicOseenKernel_bounds :
    ∃ C > 0, ∀ (j k l : Fin 2) {t : ℝ}, 0 < t →
      (∫ x : Torus2, |periodicOseenKernel j k l t x| ∂μT2 ≤ C * t ^ (-1 / 2 : ℝ)) ∧
        (∀ x : Torus2, |periodicOseenKernel j k l t x| ≤ C * (1 + t ^ (-3 / 2 : ℝ))) := by
  obtain ⟨C_pt, hC_pt, hpt⟩ := exists_abs_oseenKernel2D_le
  obtain ⟨C_L1, hC_L1, hL1⟩ := exists_integral_abs_oseenKernel2D_le
  set C_inf : ℝ := C_pt * max 1 latticeCubicTailBound
  have hC_inf : 0 < C_inf := mul_pos hC_pt (lt_max_of_lt_left zero_lt_one)
  refine ⟨max C_L1 C_inf, by positivity, fun j k l {t} ht ↦ ⟨?_, ?_⟩⟩
  · calc ∫ x : Torus2, |periodicOseenKernel j k l t x| ∂μT2
        ≤ ∫ z : Vec2, |oseenKernel2D j k l t z| :=
          integral_abs_periodize2D_le (measurable_oseenKernel2D j k l ht)
            (integrable_oseenKernel2D j k l ht)
      _ ≤ C_L1 * t ^ (-1 / 2 : ℝ) := hL1 j k l ht
      _ ≤ max C_L1 C_inf * t ^ (-1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · intro x
    let g : (Fin 2 → ℤ) → ℝ := fun n ↦
      if n = 0 then C_pt * t ^ (-3 / 2 : ℝ)
      else C_pt * ‖repVec2 x + latticeVec2 n‖ ^ (-3 : ℝ)
    have h0 : Summable (fun n : Fin 2 → ℤ ↦ if n = 0 then C_pt * t ^ (-3 / 2 : ℝ) else 0) :=
      (hasSum_ite_eq (0 : Fin 2 → ℤ) (C_pt * t ^ (-3 / 2 : ℝ))).summable
    have h1 : Summable (fun n : Fin 2 → ℤ ↦
        if n = 0 then (0 : ℝ) else C_pt * ‖repVec2 x + latticeVec2 n‖ ^ (-3 : ℝ)) := by
      simpa only [mul_ite, mul_zero] using
        (summable_norm_repVec2_add_latticeVec2_rpow_neg_three x).mul_left C_pt
    have hg_sum : Summable g := by
      refine (h0.add h1).congr fun n ↦ ?_
      by_cases hn : n = 0 <;> simp [g, hn]
    have hterm_le (n : Fin 2 → ℤ) :
        |oseenKernel2D j k l t (repVec2 x + latticeVec2 n)| ≤ g n := by
      refine (hpt j k l ht (repVec2 x + latticeVec2 n)).trans ?_
      by_cases hn : n = 0
      · subst hn
        simp only [g, ↓reduceIte, latticeVec2_zero, add_zero]
        have hsqt : (Real.sqrt t) ^ (-3 : ℝ) = t ^ (-3 / 2 : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht.le]; norm_num
        rw [← hsqt]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (Real.sqrt_pos.mpr ht)
            (le_add_of_nonneg_left (norm_nonneg _)) (by norm_num)) hC_pt.le
      · simp only [g, hn, ↓reduceIte]
        have hpos : 0 < ‖repVec2 x + latticeVec2 n‖ := by
          have hhalf := half_max_abs_le_norm_repVec2_add_latticeVec2 x n
          obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
          have h1 : (1 : ℝ) ≤ |(n i : ℝ)| := by exact_mod_cast Int.one_le_abs hi
          have hmax : (1 : ℝ) ≤ max |(n 0 : ℝ)| |(n 1 : ℝ)| := by
            fin_cases i
            · exact h1.trans (le_max_left _ _)
            · exact h1.trans (le_max_right _ _)
          linarith
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hpos
            (le_add_of_nonneg_right (Real.sqrt_nonneg t)) (by norm_num)) hC_pt.le
    have habs_sum : Summable (fun n : Fin 2 → ℤ ↦
        |oseenKernel2D j k l t (repVec2 x + latticeVec2 n)|) :=
      Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hterm_le hg_sum
    have habs_norm : Summable (fun n : Fin 2 → ℤ ↦
        ‖oseenKernel2D j k l t (repVec2 x + latticeVec2 n)‖) := by
      simpa only [Real.norm_eq_abs] using habs_sum
    have htsum_le : |periodicOseenKernel j k l t x| ≤ ∑' n : Fin 2 → ℤ, g n := by
      rw [periodicOseenKernel, periodize2D_apply]
      have h1 : |∑' n : Fin 2 → ℤ, oseenKernel2D j k l t (repVec2 x + latticeVec2 n)| ≤
          ∑' n : Fin 2 → ℤ, |oseenKernel2D j k l t (repVec2 x + latticeVec2 n)| := by
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm habs_norm
      exact h1.trans (Summable.tsum_le_tsum hterm_le habs_sum hg_sum)
    have hsplit : ∑' n : Fin 2 → ℤ, g n =
        C_pt * t ^ (-3 / 2 : ℝ) +
          C_pt * ∑' n : Fin 2 → ℤ,
            if n = 0 then (0 : ℝ) else ‖repVec2 x + latticeVec2 n‖ ^ (-3 : ℝ) := by
      have heq : g = fun n : Fin 2 → ℤ ↦
          (if n = 0 then C_pt * t ^ (-3 / 2 : ℝ) else 0) +
            (if n = 0 then (0 : ℝ) else C_pt * ‖repVec2 x + latticeVec2 n‖ ^ (-3 : ℝ)) := by
        ext n; by_cases hn : n = 0 <;> simp [g, hn]
      rw [heq, Summable.tsum_add h0 h1,
        tsum_ite_eq (0 : Fin 2 → ℤ) (fun _ ↦ C_pt * t ^ (-3 / 2 : ℝ))]
      congr 1
      have hmul : (fun n : Fin 2 → ℤ ↦
          if n = 0 then (0 : ℝ) else C_pt * ‖repVec2 x + latticeVec2 n‖ ^ (-3 : ℝ)) =
          fun n : Fin 2 → ℤ ↦
            C_pt * (if n = 0 then (0 : ℝ) else ‖repVec2 x + latticeVec2 n‖ ^ (-3 : ℝ)) := by
        ext n; split_ifs <;> ring
      rw [hmul, tsum_mul_left]
    have hbound_inf : ∑' n : Fin 2 → ℤ, g n ≤ C_inf * (1 + t ^ (-3 / 2 : ℝ)) := by
      rw [hsplit]
      have htail := tsum_norm_repVec2_add_latticeVec2_rpow_neg_three_le x
      have h1 : C_pt * t ^ (-3 / 2 : ℝ) ≤ C_inf * t ^ (-3 / 2 : ℝ) := by
        calc C_pt * t ^ (-3 / 2 : ℝ) = (C_pt * 1) * t ^ (-3 / 2 : ℝ) := by ring
          _ ≤ C_inf * t ^ (-3 / 2 : ℝ) := by
              dsimp only [C_inf]
              gcongr
              exact le_max_left (1 : ℝ) latticeCubicTailBound
      have h2 : C_pt * ∑' n : Fin 2 → ℤ,
          (if n = 0 then (0 : ℝ) else ‖repVec2 x + latticeVec2 n‖ ^ (-3 : ℝ)) ≤
          C_inf * 1 := by
        calc C_pt * _ ≤ C_pt * latticeCubicTailBound :=
              mul_le_mul_of_nonneg_left htail hC_pt.le
          _ ≤ C_inf * 1 := by
              dsimp only [C_inf]
              rw [mul_one]
              exact mul_le_mul_of_nonneg_left (le_max_right (1 : ℝ) latticeCubicTailBound) hC_pt.le
      linarith
    exact htsum_le.trans (hbound_inf.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))

end Papers.arxiv_2603_02354
