module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paata Ivanisvili, "The Hayman--Wu constant
   is $\pi^2$", arXiv:2608.12844v2, https://arxiv.org/abs/2608.12844v2. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Papers.arxiv_2608_12844.OymaRotStep

import PaperLib.MeasureTheory.Geometric.CurveArcLength
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.CircleIntegral
import TauCeti.Topology.Circle.Metric

/-!
# Interval Subdivision, Angle Perturbation, and Ball Distortion for Mushroom Waves

This module supplies the reusable geometric and analytic wave estimates for the iterated mushroom
construction in `Papers.«arxiv-2608.12844».OymaWaveStep`:

1. **Equal-scale interval subdivision**: `oymaSubdivideInterval` partitions `[a, b]` into
   `oymaSubdivideCount s a b` equal subintervals of length in `(s / 2, s]` whenever `s ≤ b - a`.
2. **Circle chord and lift perturbation**: `circleExp_dist_ge_of_mem_Icc`,
   `circleLift_sub_angle_le`, and `circleExp_image_Ioo_length_le`.
3. **Convex ball distortion**: `oymaRotG_convex_ball_distort`, proving both relative radius
   stability and `μH[1]` non-compression on `closedBall p r ∩ closedBall 0 1`.
4. **Harmonic and elementary bounds**: `sum_inv_le_two_pow_add_one`, `sum_inv_sq_le_two`,
   `arctan_ge_sub_cube`, and finite product bounds `list_prod_one_sub_ge` and
   `list_prod_one_add_le_exp`.

## Main declarations

* `Papers.«arxiv-2608.12844».oymaSubdivideInterval`
* `Papers.«arxiv-2608.12844».oymaSubdivideInterval_properties`
* `Papers.«arxiv-2608.12844».circleExp_dist_ge_of_mem_Icc`
* `Papers.«arxiv-2608.12844».circleLift_sub_angle_le`
* `Papers.«arxiv-2608.12844».circleExp_image_Ioo_length_le`
* `Papers.«arxiv-2608.12844».oymaRotG_convex_ball_distort`

## Source correspondence

Supports Section 1 and Section 4 (`\label{thm:main}`, `\cite{OymaConstant}`) of
`S-V3.tex`.

-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2608_12844

/-! ### Section 1: Equal-scale interval subdivision -/

/-- Number of equal subintervals into which `[a, b]` is split at target scale `s`. -/
def oymaSubdivideCount (s a b : ℝ) : ℕ := max 1 (Nat.ceil ((b - a) / s))

/-- Partition `[a, b]` into `oymaSubdivideCount s a b` equal consecutive pairs `(lo, hi)`. -/
def oymaSubdivideInterval (s a b : ℝ) : List (ℝ × ℝ) :=
  let n := oymaSubdivideCount s a b
  (List.range n).map fun i : ℕ ↦
    (a + (i : ℝ) * ((b - a) / n), a + ((i : ℝ) + 1) * ((b - a) / n))

/-- Structural, scale, ordering, total-length, and union properties of `oymaSubdivideInterval`. -/
theorem oymaSubdivideInterval_properties {s a b : ℝ} (hs : 0 < s) (hle : s ≤ b - a) :
    let ps := oymaSubdivideInterval s a b
    let n := oymaSubdivideCount s a b
    ps.length = n ∧ 1 ≤ n ∧ (n : ℝ) ≤ 2 * ((b - a) / s) ∧
      ps ≠ [] ∧
      (∀ p ∈ ps, a ≤ p.1 ∧ p.2 ≤ b ∧ s / 2 < p.2 - p.1 ∧ p.2 - p.1 ≤ s ∧ p.1 < p.2) ∧
      (ps.map fun p ↦ p.2 - p.1).sum = b - a ∧
      ps.Pairwise (fun p q ↦ p.2 ≤ q.1) ∧
      (⋃ p ∈ ps, Icc p.1 p.2) = Icc a b ∧
      (∃ p₀, ps.head? = some p₀ ∧ p₀.1 = a) ∧
      (∃ p₁, ps.getLast? = some p₁ ∧ p₁.2 = b) := by
  intro ps n
  have hlen_ps : ps.length = n := by
    dsimp [ps, oymaSubdivideInterval]; rw [List.length_map, List.length_range]
  have hn_ge1 : 1 ≤ n := le_max_left 1 _
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn_ge1
  have hdiv_ge1 : 1 ≤ (b - a) / s := (one_le_div hs).mpr hle
  have hdiv_pos : 0 < (b - a) / s := zero_lt_one.trans_le hdiv_ge1
  have hn_eq_ceil : n = Nat.ceil ((b - a) / s) :=
    max_eq_right (Nat.one_le_ceil_iff.mpr hdiv_pos)
  have hle_n : (b - a) / s ≤ n := hn_eq_ceil ▸ Nat.le_ceil _
  have hn_le_two : (n : ℝ) ≤ 2 * ((b - a) / s) := by
    rcases le_or_gt (Nat.ceil ((b - a) / s)) 1 with hc1 | hc2
    · have : n = 1 := by omega
      rw [this]; push_cast; linarith
    · have hceil_lt := Nat.ceil_lt_add_one hdiv_pos.le
      have h2 : (2 : ℝ) ≤ Nat.ceil ((b - a) / s) := by exact_mod_cast hc2
      rw [hn_eq_ceil]; linarith
  have hstep_pos : 0 < (b - a) / n := div_pos (lt_of_lt_of_le hs hle) hn_pos
  have hstep_gt : s / 2 < (b - a) / n := by
    rw [div_lt_div_iff₀ two_pos hn_pos]
    rcases eq_or_lt_of_le hdiv_ge1 with h1 | h1
    · have hba_eq : b - a = s := by
        have h := congrArg (· * s) h1.symm
        rwa [one_mul, div_mul_cancel₀ _ hs.ne'] at h
      have hn1 : n = 1 := by rw [hn_eq_ceil, ← h1]; norm_num
      rw [hn1]; push_cast; nlinarith
    · have hn_lt : (n : ℝ) < 2 * ((b - a) / s) := by
        rcases le_or_gt (Nat.ceil ((b - a) / s)) 1 with hc1 | hc2
        · have : n = 1 := by omega
          rw [this]; push_cast; linarith
        · have hceil_lt := Nat.ceil_lt_add_one hdiv_pos.le
          have h2 : (2 : ℝ) ≤ Nat.ceil ((b - a) / s) := by exact_mod_cast hc2
          rw [hn_eq_ceil]; linarith
      have hmul := mul_lt_mul_of_pos_right hn_lt hs
      rw [mul_assoc, div_mul_cancel₀ _ hs.ne'] at hmul
      linarith
  have hstep_le : (b - a) / n ≤ s := by
    rw [div_le_iff₀ hn_pos]
    have hmul := mul_le_mul_of_nonneg_right hle_n hs.le
    rw [div_mul_cancel₀ _ hs.ne'] at hmul
    linarith
  have hne : ps ≠ [] := by
    intro h; rw [h, List.length_nil] at hlen_ps; omega
  have hmem : ∀ p ∈ ps,
      a ≤ p.1 ∧ p.2 ≤ b ∧ s / 2 < p.2 - p.1 ∧ p.2 - p.1 ≤ s ∧ p.1 < p.2 := by
    intro p hp
    simp only [ps, oymaSubdivideInterval, List.mem_map, List.mem_range] at hp
    obtain ⟨i, hi, rfl⟩ := hp
    have hi_le : (i : ℝ) + 1 ≤ oymaSubdivideCount s a b := by exact_mod_cast hi
    have hi_nn : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have hdiff : (a + ((i : ℝ) + 1) * ((b - a) / oymaSubdivideCount s a b)) -
        (a + (i : ℝ) * ((b - a) / oymaSubdivideCount s a b)) = (b - a) / n := by
      dsimp [n]; ring
    refine ⟨by nlinarith, ?_, by rw [hdiff]; exact hstep_gt, by rw [hdiff]; exact hstep_le,
      by linarith⟩
    calc a + ((i : ℝ) + 1) * ((b - a) / n)
        ≤ a + (n : ℝ) * ((b - a) / n) := by gcongr
      _ = b := by field_simp [hn_pos.ne']; ring
  have hsum : (ps.map fun p ↦ p.2 - p.1).sum = b - a := by
    have hmap : (ps.map fun p ↦ p.2 - p.1) = List.replicate n ((b - a) / n) := by
      apply List.ext_getElem
      · simp [hlen_ps]
      · intro i hi1 hi2
        simp [ps, oymaSubdivideInterval]; ring
    rw [hmap, List.sum_replicate, nsmul_eq_mul]
    field_simp [hn_pos.ne']
  have hpair : ps.Pairwise (fun p q ↦ p.2 ≤ q.1) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [ps, oymaSubdivideInterval, List.getElem_map, List.getElem_range]
    have hij' : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
    nlinarith
  have hunion : (⋃ p ∈ ps, Icc p.1 p.2) = Icc a b := by
    refine Subset.antisymm (iUnion₂_subset fun p hp ↦ Icc_subset_Icc (hmem p hp).1 (hmem p hp).2.1)
      fun x hx ↦ ?_
    rcases eq_or_lt_of_le hx.2 with hx_eq | hxb
    · refine mem_iUnion₂.mpr ⟨(a + ((n - 1 : ℕ) : ℝ) * ((b - a) / n),
        a + (((n - 1 : ℕ) : ℝ) + 1) * ((b - a) / n)), ?_, ?_⟩
      · simp only [ps, oymaSubdivideInterval, List.mem_map, List.mem_range]
        exact ⟨n - 1, Nat.sub_lt hn_ge1 zero_lt_one, rfl⟩
      · have hn1 : ((n - 1 : ℕ) : ℝ) + 1 = n := by exact_mod_cast Nat.sub_add_cancel hn_ge1
        rw [hn1, mul_div_cancel₀ _ hn_pos.ne', hx_eq]
        refine ⟨?_, by linarith⟩
        have hstep_nn : 0 ≤ (b - a) / n := hstep_pos.le
        nlinarith [show ((n - 1 : ℕ) : ℝ) ≤ n by exact_mod_cast Nat.sub_le n 1,
          show a + (n : ℝ) * ((b - a) / n) = b by field_simp [hn_pos.ne']; ring]
    · let q : ℝ := (x - a) / ((b - a) / n)
      have hq_nn : 0 ≤ q := div_nonneg (sub_nonneg.mpr hx.1) hstep_pos.le
      have hq_lt : q < n := by
        dsimp [q]
        rw [div_lt_iff₀ hstep_pos]
        have : (n : ℝ) * ((b - a) / n) = b - a := by field_simp [hn_pos.ne']
        linarith
      let i : ℕ := Nat.floor q
      have hi_lt : i < n := Nat.floor_lt hq_nn |>.mpr hq_lt
      have hi_le_q : (i : ℝ) ≤ q := Nat.floor_le hq_nn
      have hq_lt_i1 : q < (i : ℝ) + 1 := Nat.lt_floor_add_one q
      refine mem_iUnion₂.mpr ⟨(a + (i : ℝ) * ((b - a) / n),
        a + ((i : ℝ) + 1) * ((b - a) / n)), ?_, ?_⟩
      · simp only [ps, oymaSubdivideInterval, List.mem_map, List.mem_range]
        exact ⟨i, hi_lt, rfl⟩
      · refine ⟨?_, ?_⟩
        · have h := mul_le_mul_of_nonneg_right hi_le_q hstep_pos.le
          dsimp [q] at h; rw [div_mul_cancel₀ _ hstep_pos.ne'] at h; linarith
        · have h := mul_le_mul_of_nonneg_right hq_lt_i1.le hstep_pos.le
          dsimp [q] at h; rw [div_mul_cancel₀ _ hstep_pos.ne'] at h; linarith
  have hhead : ∃ p₀, ps.head? = some p₀ ∧ p₀.1 = a := by
    refine ⟨(a + (0 : ℕ) * ((b - a) / n), a + ((0 : ℕ) + 1) * ((b - a) / n)), ?_, by simp⟩
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by rw [hlen_ps]; exact hn_ge1)]
    simp [ps, n, oymaSubdivideInterval]
  have hlast : ∃ p₁, ps.getLast? = some p₁ ∧ p₁.2 = b := by
    refine ⟨(a + ((n - 1 : ℕ) : ℝ) * ((b - a) / n),
      a + (((n - 1 : ℕ) : ℝ) + 1) * ((b - a) / n)), ?_, ?_⟩
    · rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by rw [hlen_ps]; omega)]
      simp [ps, n, oymaSubdivideInterval]
    · have hn1 : ((n - 1 : ℕ) : ℝ) + 1 = n := by exact_mod_cast Nat.sub_add_cancel hn_ge1
      rw [hn1, mul_div_cancel₀ _ hn_pos.ne']; ring
  exact ⟨hlen_ps, hn_ge1, hn_le_two, hne, hmem, hsum, hpair, hunion, hhead, hlast⟩

/-! ### Section 2: Circle chord and lift perturbation bounds -/

/-- Lower chord bound for two angles inside `[η, 2π - η]`: either `|t₁ - t₂| ≤ π` and the chord
is at least `(2 / π) * |t₁ - t₂|`, or `π < |t₁ - t₂|` and the chord is at least `(4 / π) * η`. -/
theorem circleExp_dist_ge_of_mem_Icc {η t₁ t₂ : ℝ} (hη : 0 ≤ η)
    (ht₁ : t₁ ∈ Icc η (2 * π - η)) (ht₂ : t₂ ∈ Icc η (2 * π - η)) :
    (|t₁ - t₂| ≤ π → (2 / π) * |t₁ - t₂| ≤ ‖(Circle.exp t₁ : ℂ) - (Circle.exp t₂ : ℂ)‖) ∧
      (π < |t₁ - t₂| → (4 / π) * η ≤ ‖(Circle.exp t₁ : ℂ) - (Circle.exp t₂ : ℂ)‖) := by
  have hs := TauCeti.dist_circleExp_eq_two_mul_abs_sin t₁ t₂
  have hsd : dist (Circle.exp t₁) (Circle.exp t₂) =
      ‖(Circle.exp t₁ : ℂ) - (Circle.exp t₂ : ℂ)‖ :=
    (Subtype.dist_eq (Circle.exp t₁) (Circle.exp t₂)).trans (Complex.dist_eq _ _)
  rw [hsd] at hs
  have hle_two_pi : |t₁ - t₂| ≤ 2 * π - 2 * η := abs_sub_le_iff.mpr
    ⟨by linarith [ht₁.2, ht₂.1], by linarith [ht₁.1, ht₂.2]⟩
  have hsin_eq : |Real.sin ((t₁ - t₂) / 2)| = Real.sin (|t₁ - t₂| / 2) := by
    have hnn : 0 ≤ Real.sin (|t₁ - t₂| / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith)
    rcases le_or_gt 0 (t₁ - t₂) with h | h
    · have hsin_pos : Real.sin ((t₁ - t₂) / 2) = Real.sin (|t₁ - t₂| / 2) := by
        rw [abs_of_nonneg h]
      rw [hsin_pos, abs_of_nonneg hnn]
    · have hsin_neg : Real.sin ((t₁ - t₂) / 2) = -Real.sin (|t₁ - t₂| / 2) := by
        rw [abs_of_neg h, neg_div, Real.sin_neg, neg_neg]
      rw [hsin_neg, abs_neg, abs_of_nonneg hnn]
  rw [hs, hsin_eq]
  refine ⟨fun hle ↦ ?_, fun hgt ↦ ?_⟩
  · have hmul := Real.mul_le_sin (by positivity : 0 ≤ |t₁ - t₂| / 2) (by linarith)
    linarith
  · rw [← Real.sin_pi_sub]
    have h1 : η ≤ π - |t₁ - t₂| / 2 := by linarith
    have h2 : π - |t₁ - t₂| / 2 ≤ π / 2 := by linarith
    have hmul := Real.mul_le_sin (by linarith : 0 ≤ π - |t₁ - t₂| / 2) h2
    have h2_lb : (2 / π) * η ≤ (2 / π) * (π - |t₁ - t₂| / 2) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith [show (4 / π) * η = 2 * ((2 / π) * η) by ring]

/-- If `t ∈ [η, 2π - η]` and `‖(ζ : ℂ) - (Circle.exp t : ℂ)‖ ≤ d < (2 / π) * η`, then
`ζ ≠ 1` and `|circleLift ζ - t| ≤ (π / 2) * d`. -/
theorem circleLift_sub_angle_le {η t d : ℝ} {ζ : Circle}
    (ht : t ∈ Icc η (2 * π - η)) (hdη : d < (2 / π) * η)
    (hdist : ‖(ζ : ℂ) - (Circle.exp t : ℂ)‖ ≤ d) :
    ζ ≠ 1 ∧ |circleLift ζ - t| ≤ (π / 2) * d := by
  have hη : 0 < η := by
    have hd_nn : 0 ≤ d := (norm_nonneg _).trans hdist
    have h0 : 0 < (2 / π) * η := hd_nn.trans_lt hdη
    exact (mul_pos_iff_of_pos_left (div_pos two_pos Real.pi_pos)).mp h0
  have h1_dist : (2 / π) * η ≤ ‖(1 : ℂ) - (Circle.exp t : ℂ)‖ := by
    have hs := TauCeti.dist_circleExp_eq_two_mul_abs_sin 0 t
    have hsd : dist (Circle.exp 0) (Circle.exp t) = ‖(1 : ℂ) - (Circle.exp t : ℂ)‖ :=
      (Subtype.dist_eq (Circle.exp 0) (Circle.exp t)).trans (by simp [Complex.dist_eq])
    rw [hsd, zero_sub, neg_div, Real.sin_neg, abs_neg] at hs
    rw [hs]
    have hsin_nn : 0 ≤ Real.sin (t / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) (by linarith [ht.2])
    rw [abs_of_nonneg hsin_nn]
    rcases le_or_gt (t / 2) (π / 2) with ht2 | ht2
    · have hsin := Real.mul_le_sin (by linarith [ht.1] : 0 ≤ t / 2) ht2
      have h2_lb : (2 / π) * (η / 2) ≤ (2 / π) * (t / 2) :=
        mul_le_mul_of_nonneg_left (by linarith [ht.1]) (by positivity)
      linarith
    · rw [← Real.sin_pi_sub]
      have hsin := Real.mul_le_sin (by linarith [ht.2] : 0 ≤ π - t / 2) (by linarith)
      have h2_lb : (2 / π) * (η / 2) ≤ (2 / π) * (π - t / 2) :=
        mul_le_mul_of_nonneg_left (by linarith [ht.2]) (by positivity)
      linarith
  have hζ_ne1 : ζ ≠ 1 := fun h1 ↦ by
    rw [h1, Circle.coe_one] at hdist; linarith
  obtain ⟨hlift_mem, hexp_lift⟩ := circleLift_properties.2.1 ζ hζ_ne1
  let t' := circleLift ζ
  have hnorm_eq : ‖(Circle.exp t' : ℂ) - (Circle.exp t : ℂ)‖ = 2 * Real.sin (|t' - t| / 2) := by
    have hs := TauCeti.dist_circleExp_eq_two_mul_abs_sin t' t
    have hsd : dist (Circle.exp t') (Circle.exp t) =
        ‖(Circle.exp t' : ℂ) - (Circle.exp t : ℂ)‖ :=
      (Subtype.dist_eq (Circle.exp t') (Circle.exp t)).trans (Complex.dist_eq _ _)
    rw [hsd] at hs
    have hle2pi : |t' - t| ≤ 2 * π := abs_sub_le_iff.mpr
      ⟨by linarith [hlift_mem.2, ht.1], by linarith [hlift_mem.1, ht.2]⟩
    have hnn : 0 ≤ Real.sin (|t' - t| / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith)
    rcases le_or_gt 0 (t' - t) with h | h
    · have hsin_pos : Real.sin ((t' - t) / 2) = Real.sin (|t' - t| / 2) := by
        rw [abs_of_nonneg h]
      rw [hs, hsin_pos, abs_of_nonneg hnn]
    · have hsin_neg : Real.sin ((t' - t) / 2) = -Real.sin (|t' - t| / 2) := by
        rw [abs_of_neg h, neg_div, Real.sin_neg, neg_neg]
      rw [hs, hsin_neg, abs_neg, abs_of_nonneg hnn]
  have hdist' : ‖(Circle.exp t' : ℂ) - (Circle.exp t : ℂ)‖ ≤ d := by
    rwa [show Circle.exp t' = ζ from hexp_lift]
  have hle_pi : |t' - t| ≤ π := by
    by_contra! hgt
    have h2pi_sub : η / 2 < π - |t' - t| / 2 := by
      have h1 : |t' - t| < 2 * π - η := abs_sub_lt_iff.mpr
        ⟨by linarith [hlift_mem.2, ht.1], by linarith [hlift_mem.1, ht.2]⟩
      linarith
    have hsin_lb : (2 / π) * (π - |t' - t| / 2) ≤ Real.sin (|t' - t| / 2) := by
      rw [← Real.sin_pi_sub]
      exact Real.mul_le_sin (by linarith) (by linarith)
    have h2_lb : (2 / π) * (η / 2) < (2 / π) * (π - |t' - t| / 2) :=
      mul_lt_mul_of_pos_left h2pi_sub (by positivity)
    rw [hnorm_eq] at hdist'
    linarith
  have hchord : (2 / π) * |t' - t| ≤ ‖(Circle.exp t' : ℂ) - (Circle.exp t : ℂ)‖ := by
    rw [hnorm_eq]
    have := Real.mul_le_sin (by positivity : 0 ≤ |t' - t| / 2) (by linarith)
    linarith
  refine ⟨hζ_ne1, ?_⟩
  have hpi_pos : 0 < π := Real.pi_pos
  have h1 : (2 / π) * |t' - t| ≤ d := hchord.trans hdist'
  calc |t' - t| = (π / 2) * ((2 / π) * |t' - t|) := by field_simp [hpi_pos.ne']
    _ ≤ (π / 2) * d := mul_le_mul_of_nonneg_left h1 (by positivity)

/-- Upper bound on the lifted image length under a holomorphic map satisfying
`‖deriv f - 1‖ ≤ ε` along the open arc `Circle.exp '' Ioo a b`. -/
theorem circleExp_image_Ioo_length_le {f : ℂ → ℂ} {W : Set ℂ} {a b a' b' ε : ℝ}
    (hab : a < b) (hb2a : b - a ≤ 2 * π) (hb2a' : b' - a' ≤ 2 * π)
    (hε0 : 0 ≤ 1 + ε)
    (hW_open : IsOpen W) (harc_sub : ((↑) : Circle → ℂ) '' (Circle.exp '' Icc a b) ⊆ W)
    (hf_diff : DifferentiableOn ℂ f W)
    (hf_inj : InjOn f (((↑) : Circle → ℂ) '' (Circle.exp '' Ioo a b)))
    (himg : f '' (((↑) : Circle → ℂ) '' (Circle.exp '' Ioo a b)) =
      (((↑) : Circle → ℂ) '' (Circle.exp '' Ioo a' b')))
    (hf_deriv : ∀ t ∈ Ioo a b, ‖deriv f (Circle.exp t : ℂ) - 1‖ ≤ ε) :
    b' - a' ≤ (1 + ε) * (b - a) := by
  let γ : ℝ → ℂ := fun t ↦ f (circleMap (0 : ℂ) 1 t)
  have hcmap : ∀ t : ℝ, circleMap (0 : ℂ) 1 t = (Circle.exp t : ℂ) := fun t ↦ by
    simp [circleMap, Circle.coe_exp]
  have hγ_img : γ '' Ioo a b = f '' (((↑) : Circle → ℂ) '' (Circle.exp '' Ioo a b)) := by
    ext z; simp only [mem_image]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨(Circle.exp t : ℂ), ⟨Circle.exp t, ⟨t, ht, rfl⟩, rfl⟩, by simp [γ, hcmap]⟩
    · rintro ⟨_, ⟨_, ⟨t, ht, rfl⟩, rfl⟩, rfl⟩
      exact ⟨t, ht, by simp [γ, hcmap]⟩
  have hγ_hd : ∀ t ∈ Ioo a b,
      HasDerivAt γ ((circleMap (0 : ℂ) 1 t * I) * deriv f (circleMap (0 : ℂ) 1 t)) t := by
    intro t ht
    have ht_W : circleMap (0 : ℂ) 1 t ∈ W := by
      rw [hcmap]; exact harc_sub ⟨Circle.exp t, ⟨t, Ioo_subset_Icc_self ht, rfl⟩, rfl⟩
    have hf_at := (hf_diff.differentiableAt (hW_open.mem_nhds ht_W)).hasDerivAt
    exact (hf_at.scomp t (hasDerivAt_circleMap 0 1 t)).congr_deriv (smul_eq_mul _ _)
  have hγ_diff : DifferentiableOn ℝ γ (Ioo a b) := fun t ht ↦
    (hγ_hd t ht).differentiableAt.differentiableWithinAt
  have hγ_deriv : EqOn (deriv γ)
      (fun t ↦ (circleMap (0 : ℂ) 1 t * I) * deriv f (circleMap (0 : ℂ) 1 t)) (Ioo a b) :=
    fun t ht ↦ (hγ_hd t ht).deriv
  have hγ_cont : ContinuousOn (deriv γ) (Ioo a b) := by
    refine ContinuousOn.congr ?_ hγ_deriv
    have hcm_cont : Continuous (circleMap (0 : ℂ) 1) := continuous_circleMap 0 1
    have hdf_cont : ContinuousOn (deriv f) W := (hf_diff.deriv hW_open).continuousOn
    exact (hcm_cont.continuousOn.mul continuousOn_const).mul
      (hdf_cont.comp hcm_cont.continuousOn fun t ht ↦ by
        rw [hcmap]; exact harc_sub ⟨Circle.exp t, ⟨t, Ioo_subset_Icc_self ht, rfl⟩, rfl⟩)
  have hγ_inj : InjOn γ (Ioo a b) := fun t₁ ht₁ t₂ ht₂ heq ↦ by
    have hinj_c : InjOn (circleMap (0 : ℂ) 1) (Ioo a b) :=
      (injOn_circleMap_of_abs_sub_le' (c := (0 : ℂ)) one_ne_zero hb2a).mono Ioo_subset_Ico_self
    have hf_eq := hf_inj
      (by rw [hcmap]; exact ⟨Circle.exp t₁, ⟨t₁, ht₁, rfl⟩, rfl⟩)
      (by rw [hcmap]; exact ⟨Circle.exp t₂, ⟨t₂, ht₂, rfl⟩, rfl⟩)
      heq
    exact hinj_c ht₁ ht₂ hf_eq
  have hmeas_le : μH[1] (γ '' Ioo a b) ≤ ENNReal.ofReal ((1 + ε) * (b - a)) := by
    rw [MeasureTheory.hausdorffMeasure_one_image_Ioo hγ_diff hγ_cont hγ_inj]
    calc ∫⁻ t in Ioo a b, ‖deriv γ t‖ₑ
        ≤ ∫⁻ _ in Ioo a b, ENNReal.ofReal (1 + ε) := by
            refine setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_
            rw [hγ_deriv ht, eNorm_mul, ← ofReal_norm, ← ofReal_norm, norm_mul, Complex.norm_I,
              mul_one, norm_circleMap_zero, abs_one, ENNReal.ofReal_one, one_mul, hcmap]
            refine ENNReal.ofReal_le_ofReal ?_
            have htri := norm_add_le (deriv f (Circle.exp t : ℂ) - 1) 1
            rw [sub_add_cancel, norm_one] at htri
            linarith [hf_deriv t ht]
      _ = ENNReal.ofReal ((1 + ε) * (b - a)) := by
            rw [setLIntegral_const, Real.volume_Ioo, mul_comm,
              ← ENNReal.ofReal_mul (sub_nonneg.mpr hab.le), mul_comm (b - a) (1 + ε)]
  have hmeas_eq : μH[1] (γ '' Ioo a b) = ENNReal.ofReal (b' - a') := by
    rw [hγ_img, himg, circleExp_image_Ioo_hausdorffMeasure_one hb2a']
  rw [hmeas_eq, ENNReal.ofReal_le_ofReal_iff (mul_nonneg hε0 (sub_nonneg.mpr hab.le))] at hmeas_le
  exact hmeas_le

/-! ### Section 3: Convex ball distortion and finite product/series helpers -/

/-- Relative ball containment and `μH[1]` non-compression under `oymaRotG (Circle.exp t₀) θ a` on a
convex lens `closedBall p r ∩ closedBall 0 1` separated from `Circle.exp t₀`. -/
theorem oymaRotG_convex_ball_distort {t₀ θ a d r : ℝ} {p : ℂ} {S : Set ℂ}
    (hθ : θ ∈ Ioo 0 (π / 2)) (ha : 0 < a) (ha_le : a ≤ Real.tan (θ / 2) / 2) (ha_half : a ≤ 1 / 2)
    (hr0 : 0 ≤ r) (h4a : 4 * a ≤ d - r) (hd_p : d ≤ ‖(Circle.exp t₀ : ℂ) - p‖)
    (hp1 : ‖p‖ ≤ 1) (hS_sub : S ⊆ closedBall p r ∩ closedBall (0 : ℂ) 1)
    (hS_comp : IsCompact S) :
    let ζ₀ := Circle.exp t₀
    let g := oymaRotG ζ₀ θ a
    let ε := 8 * a ^ 2 / (d - r) + 16 * a ^ 2 / (d - r) ^ 2
    (hε : ε < 1) →
    IsCompact (g '' S) ∧
      g '' S ⊆ closedBall (g p) ((1 + ε) * r) ∧
      ENNReal.ofReal (1 - ε) * μH[1] S ≤ μH[1] (g '' S) := by
  intro ζ₀ g ε hε
  obtain ⟨_, ⟨W, hW_open, hUW, hg_diff⟩, _⟩ := oymaRotG_properties ζ₀ hθ ha
  let B : Set ℂ := closedBall p r ∩ closedBall (0 : ℂ) 1
  have hB_conv : Convex ℝ B := (convex_closedBall p r).inter (convex_closedBall 0 1)
  have hdr_pos : 0 < d - r := by linarith
  have hB_dist : ∀ w ∈ B, d - r ≤ ‖(ζ₀ : ℂ) - w‖ := fun w hw ↦ by
    have hw_p : ‖w - p‖ ≤ r := mem_closedBall_iff_norm.mp hw.1
    have htri := norm_add_le ((ζ₀ : ℂ) - w) (w - p)
    rw [show ((ζ₀ : ℂ) - w) + (w - p) = (ζ₀ : ℂ) - p by ring] at htri
    linarith
  have hB_sub_W : B ⊆ W := fun w hw ↦ by
    rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp hw.2) with hlt | heq
    · exact hUW (Or.inl (mem_ball_zero_iff.mpr hlt))
    · let ξ : Circle := ⟨w, mem_sphere_zero_iff_norm.mpr heq⟩
      have hdw : d - r ≤ ‖(ζ₀ : ℂ) - (ξ : ℂ)‖ := hB_dist w hw
      have hξ_arc : ξ ∈ oymaRotArc ζ₀ a := by
        rw [oymaRotArc_def, mem_ofPred_eq]
        have hsin : Real.sin (Real.arctan a) ≤ a :=
          (Real.sin_le (Real.arctan_nonneg.mpr ha.le)).trans (Real.arctan_le_self ha.le)
        linarith
      exact hUW (Or.inr ⟨ξ, hξ_arc, rfl⟩)
  have hB_diff : ∀ w ∈ B, DifferentiableAt ℂ g w := fun w hw ↦
    hg_diff.differentiableAt (hW_open.mem_nhds (hB_sub_W hw))
  have hB_bd : ∀ w ∈ B, ‖deriv g w - 1‖ ≤ ε := fun w hw ↦
    (oymaRotG_c1_stability ζ₀ hθ ha ha_le ha_half hdr_pos h4a
      (mem_closedBall_zero_iff.mp hw.2) (hB_dist w hw)).2
  have hg_inj : InjOn g B := fun x hx y hy heq ↦ by
    let h : ℂ → ℂ := fun w ↦ g w - w
    have hh_diff : ∀ w ∈ B, DifferentiableAt ℂ h w := fun w hw ↦
      (hB_diff w hw).sub differentiableAt_id
    have hh_bd : ∀ w ∈ B, ‖deriv h w‖ ≤ ε := fun w hw ↦ by
      rw [show deriv h w = deriv g w - 1 from ((hB_diff w hw).hasDerivAt.sub
        (hasDerivAt_id w)).deriv]
      exact hB_bd w hw
    have hmv := Convex.norm_image_sub_le_of_norm_deriv_le hh_diff hh_bd hB_conv hy hx
    have hsub_eq : h x - h y = -(x - y) := by dsimp [h]; rw [heq]; ring
    rw [hsub_eq, norm_neg] at hmv
    by_contra hne
    have hnorm_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    nlinarith
  have hp_mem : p ∈ B := ⟨mem_closedBall_self hr0, mem_closedBall_zero_iff.mpr hp1⟩
  have hg_comp : IsCompact (g '' S) := hS_comp.image_of_continuousOn
    (hg_diff.continuousOn.mono (hS_sub.trans hB_sub_W))
  have hg_ball : g '' S ⊆ closedBall (g p) ((1 + ε) * r) := by
    rintro _ ⟨z, hz, rfl⟩
    rw [mem_closedBall_iff_norm]
    let h : ℂ → ℂ := fun w ↦ g w - w
    have hh_diff : ∀ w ∈ B, DifferentiableAt ℂ h w := fun w hw ↦
      (hB_diff w hw).sub differentiableAt_id
    have hh_bd : ∀ w ∈ B, ‖deriv h w‖ ≤ ε := fun w hw ↦ by
      rw [show deriv h w = deriv g w - 1 from ((hB_diff w hw).hasDerivAt.sub
        (hasDerivAt_id w)).deriv]
      exact hB_bd w hw
    have hmv := Convex.norm_image_sub_le_of_norm_deriv_le hh_diff hh_bd hB_conv hp_mem (hS_sub hz)
    have htri := norm_add_le (h z - h p) (z - p)
    rw [show (h z - h p) + (z - p) = g z - g p by dsimp [h]; ring] at htri
    have hzp : ‖z - p‖ ≤ r := mem_closedBall_iff_norm.mp (hS_sub hz).1
    calc ‖g z - g p‖ ≤ ‖h z - h p‖ + ‖z - p‖ := htri
      _ ≤ ε * ‖z - p‖ + ‖z - p‖ := add_le_add hmv le_rfl
      _ = (1 + ε) * ‖z - p‖ := by ring
      _ ≤ (1 + ε) * r := mul_le_mul_of_nonneg_left hzp (by positivity)
  have hmeas := hausdorffMeasure_one_image_ge_of_norm_deriv_sub_one_le hε hB_conv hS_sub hB_diff
    hB_bd (hg_inj.mono hS_sub)
  exact ⟨hg_comp, hg_ball, hmeas⟩

/-- Partial harmonic sum bound `∑ n ∈ Icc 1 (2^K), 1 / n ≤ K + 1`. -/
theorem sum_inv_le_two_pow_add_one (K : ℕ) :
    ∑ n ∈ Finset.Icc (1 : ℕ) (2 ^ K), (1 : ℝ) / n ≤ K + 1 := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hsplit : Finset.Icc (1 : ℕ) (2 ^ (K + 1)) =
        Finset.Icc (1 : ℕ) (2 ^ K) ∪ Finset.Icc (2 ^ K + 1 : ℕ) (2 ^ (K + 1)) := by
      ext n; simp only [Finset.mem_union, Finset.mem_Icc]
      have : 2 ^ K ≤ 2 ^ (K + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ K)
      omega
    have hdisj : Disjoint (Finset.Icc (1 : ℕ) (2 ^ K))
        (Finset.Icc (2 ^ K + 1 : ℕ) (2 ^ (K + 1))) :=
      Finset.disjoint_left.mpr fun n h1 h2 ↦ by
        simp only [Finset.mem_Icc] at h1 h2; omega
    have htail : ∑ n ∈ Finset.Icc (2 ^ K + 1 : ℕ) (2 ^ (K + 1)), (1 : ℝ) / n ≤ 1 := by
      have hpow : 2 ^ (K + 1) = 2 * 2 ^ K := by ring
      have hcard : (Finset.Icc (2 ^ K + 1 : ℕ) (2 ^ (K + 1))).card = 2 ^ K := by
        rw [Nat.card_Icc]; omega
      calc ∑ n ∈ Finset.Icc (2 ^ K + 1 : ℕ) (2 ^ (K + 1)), (1 : ℝ) / n
          ≤ ∑ _ ∈ Finset.Icc (2 ^ K + 1 : ℕ) (2 ^ (K + 1)), (1 : ℝ) / (2 ^ K : ℕ) := by
            refine Finset.sum_le_sum fun n hn ↦ ?_
            simp only [Finset.mem_Icc] at hn
            exact one_div_le_one_div_of_le (by positivity)
              (by exact_mod_cast (by omega : 2 ^ K ≤ n))
        _ = (2 ^ K : ℝ) * ((1 : ℝ) / (2 ^ K : ℕ)) := by simp [hcard]
        _ = 1 := by push_cast; exact mul_one_div_cancel (by positivity)
    rw [hsplit, Finset.sum_union hdisj, Nat.cast_succ]; linarith

/-- Partial inverse-square sum bound `∑ n ∈ Icc 1 M, 1 / n^2 ≤ 2`. -/
theorem sum_inv_sq_le_two (M : ℕ) :
    ∑ n ∈ Finset.Icc (1 : ℕ) M, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 2 := by
  have hbound : ∀ m : ℕ, 1 ≤ m →
      ∑ n ∈ Finset.Icc (1 : ℕ) m, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 2 - 1 / (m : ℝ) := by
    intro m hm; induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
      rw [Finset.sum_Icc_succ_top (by omega)]
      have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
      have hstep : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
        push_cast
        have hdiff : 1 / (m : ℝ) - 1 / ((m : ℝ) + 1) = 1 / ((m : ℝ) * ((m : ℝ) + 1)) := by
          field_simp [hm_pos.ne', (by linarith : (m : ℝ) + 1 ≠ 0)]; ring
        rw [hdiff]; exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)
      linarith
  rcases Nat.eq_zero_or_pos M with rfl | hpos
  · simp
  · have hM : (0 : ℝ) < M := by exact_mod_cast hpos
    linarith [hbound M hpos, one_div_pos.mpr hM]

/-- Polynomial lower bound `x - x ^ 3 / 3 ≤ Real.arctan x` for `0 ≤ x`. -/
theorem arctan_ge_sub_cube {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 3 ≤ Real.arctan x := by
  let g : ℝ → ℝ := fun t ↦ Real.arctan t - (t - t ^ 3 / 3)
  have hg_mono : MonotoneOn g (Icc 0 x) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
      ((Real.continuous_arctan.sub (continuous_id.sub
        ((continuous_id.pow 3).div_const 3))).continuousOn)
      ((Real.differentiable_arctan.sub (differentiable_id.sub
        ((differentiable_id.pow 3).div_const 3))).differentiableOn)
      fun t _ ↦ ?_
    have hd : HasDerivAt g (1 / (1 + t ^ 2) - (1 - t ^ 2)) t := by
      have h1 := Real.hasDerivAt_arctan t
      have h2 := (hasDerivAt_id t).sub (((hasDerivAt_pow 3 t).div_const 3))
      refine (h1.sub h2).congr_deriv ?_
      simp [one_div]
    rw [hd.deriv, sub_nonneg, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (t ^ 2)]
  have h0 := hg_mono (left_mem_Icc.mpr hx) (right_mem_Icc.mpr hx) hx
  dsimp [g] at h0; simp only [Real.arctan_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div, sub_zero] at h0
  linarith

/-- List product lower bound: `1 - l.sum ≤ (l.map (1 - ·)).prod` when `l` takes values in
`[0, 1]`. -/
theorem list_prod_one_sub_ge (l : List ℝ) (hl : ∀ x ∈ l, 0 ≤ x ∧ x ≤ 1) :
    1 - l.sum ≤ (l.map (1 - ·)).prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha := hl a (by simp)
    have ht := ih fun x hx ↦ hl x (by simp [hx])
    have hprod_nn : 0 ≤ (t.map (1 - ·)).prod := List.prod_nonneg fun y hy ↦ by
      rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
      linarith [(hl x (by simp [hx])).2]
    rw [List.map_cons, List.prod_cons, List.sum_cons]
    have h1 : (1 - a) * (1 - t.sum) ≤ (1 - a) * (t.map (1 - ·)).prod :=
      mul_le_mul_of_nonneg_left ht (by linarith)
    have ht_nn : 0 ≤ t.sum := List.sum_nonneg fun x hx ↦ (hl x (by simp [hx])).1
    nlinarith

/-- List product upper bound: `(l.map (1 + ·)).prod ≤ Real.exp l.sum` for nonnegative `l`. -/
theorem list_prod_one_add_le_exp (l : List ℝ) (hl : ∀ x ∈ l, 0 ≤ x) :
    (l.map (1 + ·)).prod ≤ Real.exp l.sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ht := ih fun x hx ↦ hl x (by simp [hx])
    have ha_exp : 1 + a ≤ Real.exp a := by linarith [Real.add_one_le_exp a]
    have h1a_nn : 0 ≤ 1 + a := by linarith [hl a (by simp)]
    rw [List.map_cons, List.prod_cons, List.sum_cons, Real.exp_add]
    exact mul_le_mul ha_exp ht (List.prod_nonneg fun y hy ↦ by
      rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩; linarith [hl x (by simp [hx])])
      (Real.exp_pos a).le

end Papers.arxiv_2608_12844
