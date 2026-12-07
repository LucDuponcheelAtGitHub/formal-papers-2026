module

public import Papers.arxiv_2604_02925.Defs
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Piecewise-Linear Curve Infrastructure and Explicit Barrel Geometry

Supporting geometric and analytic infrastructure for `Papers/arxiv_2604_02925`:

1. **Piecewise-Linear 1-Lipschitz Curve Infrastructure**: clamped segment coordinates
   (`Papers.arxiv_2604_02925.segClamp`), piecewise-linear coordinate interpolation
   (`Papers.arxiv_2604_02925.plCoord`), knot evaluation
   (`Papers.arxiv_2604_02925.plCoord_apply_knot`), nonnegativity
   (`Papers.arxiv_2604_02925.plCoord_nonneg`), and the Euclidean $1$-Lipschitz arc-length bound
   (`Papers.arxiv_2604_02925.plCoord_sq_diff_le`).
2. **Fubini Volume Integration Helpers**: linear isometry equivalence
   `Papers.arxiv_2604_02925.finTwoProdRealEquiv`, cylindrical slice volume integration
   (`Papers.arxiv_2604_02925.volume_real_slice_closedBall`,
   `Papers.arxiv_2604_02925.volume_real_finTwo_cylinder`), and quadratic affine integration
   (`Papers.arxiv_2604_02925.integral_affine_sq`).
3. **Explicit Convex and Non-Convex Dimpled Barrels**: the piecewise-linear convex barrel
   `Papers.arxiv_2604_02925.convexBarrel` (of volume strictly exceeding $4\pi/3$) and the
   star-convex non-convex dimpled barrel `Papers.arxiv_2604_02925.nonConvexBarrel` (still of volume
   strictly exceeding $4\pi/3$, yet strictly smaller than `Papers.arxiv_2604_02925.convexBarrel`).

## Main declarations

- `Papers.arxiv_2604_02925.segClamp`, `Papers.arxiv_2604_02925.plCoord`,
  `Papers.arxiv_2604_02925.plCoord_apply_knot`, `Papers.arxiv_2604_02925.plCoord_eq_const_of_ge`,
  `Papers.arxiv_2604_02925.plCoord_nonneg`, `Papers.arxiv_2604_02925.plCoord_sq_diff_le`.
- `Papers.arxiv_2604_02925.finTwoProdRealEquiv`,
  `Papers.arxiv_2604_02925.volume_real_slice_closedBall`,
  `Papers.arxiv_2604_02925.volume_real_finTwo_cylinder`,
  `Papers.arxiv_2604_02925.integral_affine_sq`.
- `Papers.arxiv_2604_02925.barrelLine0`, `Papers.arxiv_2604_02925.barrelLine1`,
  `Papers.arxiv_2604_02925.barrelLine2`, `Papers.arxiv_2604_02925.barrelLine3`,
  `Papers.arxiv_2604_02925.barrelRadius`, `Papers.arxiv_2604_02925.projXY`,
  `Papers.arxiv_2604_02925.convexBarrel`, `Papers.arxiv_2604_02925.openDimpleCone`,
  `Papers.arxiv_2604_02925.nonConvexBarrel`.
- `Papers.arxiv_2604_02925.isSolid_convexBarrel`, `Papers.arxiv_2604_02925.convex_convexBarrel`,
  `Papers.arxiv_2604_02925.volume_real_convexBarrel_eq`,
  `Papers.arxiv_2604_02925.volume_real_convexBarrel_gt`,
  `Papers.arxiv_2604_02925.isOpen_openDimpleCone`,
  `Papers.arxiv_2604_02925.starConvex_nonConvexBarrel`,
  `Papers.arxiv_2604_02925.isSolid_nonConvexBarrel`,
  `Papers.arxiv_2604_02925.not_convex_nonConvexBarrel`,
  `Papers.arxiv_2604_02925.volume_real_nonConvexBarrel_ge`,
  `Papers.arxiv_2604_02925.volume_real_nonConvexBarrel_gt`,
  `Papers.arxiv_2604_02925.volume_real_nonConvexBarrel_lt_convexBarrel`.

## Source correspondence

- `wrapping.tex`, Section 4 (`lines 90–113`): explicit axisymmetric
  barrel constructions for resolving the unit-sphere disk-wrapping question.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal Interval

namespace Papers.arxiv_2604_02925

/-! ### 1. Piecewise-Linear 1-Lipschitz Curve Infrastructure -/

/-- Clamped progress of `r` along the segment `[a, b]`: `max 0 (min r b - a)`. -/
noncomputable def segClamp (a b r : ℝ) : ℝ := max 0 (min r b - a)

/-- Definitional unfolding of `Papers.arxiv_2604_02925.segClamp`. -/
theorem segClamp_def (a b r : ℝ) : segClamp a b r = max 0 (min r b - a) := by
  unfold segClamp; rfl

/-- `segClamp` is always nonnegative. -/
theorem segClamp_nonneg (a b r : ℝ) : 0 ≤ segClamp a b r :=
  le_max_left 0 _

/-- `segClamp a b r` never exceeds `b - a` when `a ≤ b`. -/
theorem segClamp_le_sub {a b : ℝ} (hab : a ≤ b) (r : ℝ) : segClamp a b r ≤ b - a :=
  max_le (sub_nonneg.mpr hab) (sub_le_sub_right (min_le_right r b) a)

/-- `segClamp a b r` vanishes for `r ≤ a`. -/
theorem segClamp_eq_zero_of_le {a b r : ℝ} (hra : r ≤ a) (hab : a ≤ b) :
    segClamp a b r = 0 := by
  rw [segClamp_def, min_eq_left (hra.trans hab)]
  exact max_eq_left (sub_nonpos.mpr hra)

/-- `segClamp a b r` saturates at `b - a` when `b ≤ r` and `a ≤ b`. -/
theorem segClamp_eq_sub_of_le {a b r : ℝ} (hbr : b ≤ r) (hab : a ≤ b) :
    segClamp a b r = b - a := by
  rw [segClamp_def, min_eq_right hbr]
  exact max_eq_right (sub_nonneg.mpr hab)

/-- `segClamp a b r` equals `r - a` on the closed interval `[a, b]`. -/
theorem segClamp_eq_sub_of_mem {a b r : ℝ} (hr : r ∈ Set.Icc a b) :
    segClamp a b r = r - a := by
  rw [segClamp_def, min_eq_left hr.2]
  exact max_eq_right (sub_nonneg.mpr hr.1)

/-- `segClamp a b` is monotone in `r`. -/
theorem segClamp_mono {a b : ℝ} : Monotone (segClamp a b) := by
  intro r₁ r₂ hr
  exact max_le_max le_rfl (sub_le_sub_right (min_le_min hr le_rfl) a)

/-- Adjacent segment clamps add up when `a ≤ b ≤ c`. -/
theorem segClamp_add {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (r : ℝ) :
    segClamp a b r + segClamp b c r = segClamp a c r := by
  simp only [segClamp_def, min_def, max_def]
  split_ifs <;> linarith

private theorem segClamp_sub_le_sub {a b r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    segClamp a b r₂ - segClamp a b r₁ ≤ r₂ - r₁ := by
  have h1 : 0 ≤ segClamp a b r₁ + (r₂ - r₁) := by linarith [segClamp_nonneg a b r₁]
  have h2 : min r₂ b - a ≤ segClamp a b r₁ + (r₂ - r₁) := by
    have hmin : min r₂ b ≤ min r₁ b + (r₂ - r₁) := by
      simp only [min_def]
      split_ifs <;> linarith
    have hle : min r₁ b - a ≤ segClamp a b r₁ := le_max_right 0 _
    linarith
  have hmax : segClamp a b r₂ ≤ segClamp a b r₁ + (r₂ - r₁) := max_le h1 h2
  linarith

private theorem sum_segClamp_eq {n : ℕ} (knotsR : Fin (n + 1) → ℝ)
    (hmono : ∀ k : Fin n, knotsR k.castSucc ≤ knotsR k.succ) (r : ℝ) :
    ∑ k : Fin n, segClamp (knotsR k.castSucc) (knotsR k.succ) r =
      segClamp (knotsR 0) (knotsR (Fin.last n)) r := by
  induction n with
  | zero =>
    simp [segClamp_def]
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hsucc_idx : ∀ k : Fin m, k.castSucc.succ = k.succ.castSucc := fun k ↦
      Fin.ext (by simp [Fin.val_castSucc])
    have hmono' : ∀ k : Fin m,
        (knotsR ∘ Fin.castSucc) k.castSucc ≤ (knotsR ∘ Fin.castSucc) k.succ :=
      fun k ↦ by
        simp only [Function.comp_apply, ← hsucc_idx k]
        exact hmono k.castSucc
    have ih' := ih (knotsR ∘ Fin.castSucc) hmono'
    simp only [Function.comp_apply] at ih'
    have hsum : ∑ k : Fin m,
        segClamp (knotsR (Fin.castSucc k).castSucc) (knotsR (Fin.castSucc k).succ) r =
        segClamp (knotsR 0) (knotsR (Fin.last m).castSucc) r := by
      rw [show (0 : Fin (m + 2)) = Fin.castSucc 0 from rfl, ← ih']
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hsucc_idx k]
    rw [hsum]
    have hmono_all : Monotone knotsR := Fin.monotone_iff_le_succ.mpr hmono
    have hle1 : knotsR 0 ≤ knotsR (Fin.last m).castSucc := hmono_all (Fin.zero_le _)
    have hle2 : knotsR (Fin.last m).castSucc ≤ knotsR (Fin.last (m + 1)) := by
      simpa [Fin.succ_last] using hmono (Fin.last m)
    simpa [Fin.succ_last] using segClamp_add hle1 hle2 r

/-- Piecewise-linear interpolation along monotone radius knots `knotsR` with coordinate values
`knotsX`, constant outside `[knotsR 0, knotsR (Fin.last n)]`. -/
noncomputable def plCoord {n : ℕ} (knotsR knotsX : Fin (n + 1) → ℝ) (r : ℝ) : ℝ :=
  knotsX 0 + ∑ k : Fin n,
    (segClamp (knotsR k.castSucc) (knotsR k.succ) r /
      (knotsR k.succ - knotsR k.castSucc)) *
      (knotsX k.succ - knotsX k.castSucc)

/-- Definitional unfolding of `Papers.arxiv_2604_02925.plCoord`. -/
theorem plCoord_def {n : ℕ} (knotsR knotsX : Fin (n + 1) → ℝ) (r : ℝ) :
    plCoord knotsR knotsX r =
      knotsX 0 + ∑ k : Fin n,
        (segClamp (knotsR k.castSucc) (knotsR k.succ) r /
          (knotsR k.succ - knotsR k.castSucc)) *
          (knotsX k.succ - knotsX k.castSucc) := by
  unfold plCoord; rfl

private theorem plCoord_term_of_le_castSucc {n : ℕ} {knotsR knotsX : Fin (n + 1) → ℝ}
    (hr : StrictMono knotsR) {k : Fin n} {r : ℝ} (hle : r ≤ knotsR k.castSucc) :
    (segClamp (knotsR k.castSucc) (knotsR k.succ) r /
      (knotsR k.succ - knotsR k.castSucc)) * (knotsX k.succ - knotsX k.castSucc) = 0 := by
  have hlt : knotsR k.castSucc ≤ knotsR k.succ := (hr Fin.castSucc_lt_succ).le
  rw [segClamp_eq_zero_of_le hle hlt, zero_div, zero_mul]

private theorem plCoord_term_of_succ_le {n : ℕ} {knotsR knotsX : Fin (n + 1) → ℝ}
    (hr : StrictMono knotsR) {k : Fin n} {r : ℝ} (hle : knotsR k.succ ≤ r) :
    (segClamp (knotsR k.castSucc) (knotsR k.succ) r /
      (knotsR k.succ - knotsR k.castSucc)) * (knotsX k.succ - knotsX k.castSucc) =
      knotsX k.succ - knotsX k.castSucc := by
  have hlt : knotsR k.castSucc < knotsR k.succ := hr Fin.castSucc_lt_succ
  rw [segClamp_eq_sub_of_le hle hlt.le, div_self (sub_ne_zero.mpr hlt.ne'), one_mul]

/-- Evaluating `plCoord` at any knot `knotsR i` recovers `knotsX i`. -/
theorem plCoord_apply_knot {n : ℕ} {knotsR knotsX : Fin (n + 1) → ℝ}
    (hr : StrictMono knotsR) (i : Fin (n + 1)) :
    plCoord knotsR knotsX (knotsR i) = knotsX i := by
  induction i using Fin.induction with
  | zero =>
    rw [plCoord_def]
    have hzero : ∀ k : Fin n,
        (segClamp (knotsR k.castSucc) (knotsR k.succ) (knotsR 0) /
          (knotsR k.succ - knotsR k.castSucc)) * (knotsX k.succ - knotsX k.castSucc) = 0 :=
      fun k ↦ plCoord_term_of_le_castSucc hr (hr.monotone (Fin.zero_le k.castSucc))
    simp [hzero]
  | succ j ih =>
    have hdiff : plCoord knotsR knotsX (knotsR j.succ) -
        plCoord knotsR knotsX (knotsR j.castSucc) = knotsX j.succ - knotsX j.castSucc := by
      simp only [plCoord_def, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      have hterm : ∀ k : Fin n,
          (segClamp (knotsR k.castSucc) (knotsR k.succ) (knotsR j.succ) /
            (knotsR k.succ - knotsR k.castSucc)) * (knotsX k.succ - knotsX k.castSucc) -
          (segClamp (knotsR k.castSucc) (knotsR k.succ) (knotsR j.castSucc) /
            (knotsR k.succ - knotsR k.castSucc)) * (knotsX k.succ - knotsX k.castSucc) =
          if k = j then knotsX j.succ - knotsX j.castSucc else 0 := by
        intro k
        rcases lt_trichotomy k j with hlt | rfl | hgt
        · have h1 : knotsR k.succ ≤ knotsR j.castSucc :=
            hr.monotone (Nat.succ_le_of_lt hlt)
          have h2 : knotsR k.succ ≤ knotsR j.succ :=
            h1.trans (hr Fin.castSucc_lt_succ).le
          rw [plCoord_term_of_succ_le hr h2, plCoord_term_of_succ_le hr h1, sub_self,
            ite_eq_right hlt.ne]
        · rw [plCoord_term_of_succ_le hr le_rfl, plCoord_term_of_le_castSucc hr le_rfl,
            sub_zero, ite_eq_left rfl]
        · have h1 : knotsR j.succ ≤ knotsR k.castSucc :=
            hr.monotone (Nat.succ_le_of_lt hgt)
          have h2 : knotsR j.castSucc ≤ knotsR k.castSucc :=
            (hr Fin.castSucc_lt_succ).le.trans h1
          rw [plCoord_term_of_le_castSucc hr h1, plCoord_term_of_le_castSucc hr h2,
            sub_self, ite_eq_right hgt.ne']
      simp [hterm]
    linarith

/-- For `r ≥ knotsR (Fin.last n)`, `plCoord` stays constant at `knotsX (Fin.last n)`. -/
theorem plCoord_eq_const_of_ge {n : ℕ} {knotsR knotsX : Fin (n + 1) → ℝ}
    (hr : StrictMono knotsR) {r : ℝ} (hle : knotsR (Fin.last n) ≤ r) :
    plCoord knotsR knotsX r = knotsX (Fin.last n) := by
  have heq : plCoord knotsR knotsX r = plCoord knotsR knotsX (knotsR (Fin.last n)) := by
    simp only [plCoord_def]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : knotsR k.succ ≤ knotsR (Fin.last n) := hr.monotone (Fin.le_last k.succ)
    have hlt : knotsR k.castSucc ≤ knotsR k.succ := (hr Fin.castSucc_lt_succ).le
    rw [segClamp_eq_sub_of_le (hk.trans hle) hlt, segClamp_eq_sub_of_le hk hlt]
  rw [heq, plCoord_apply_knot hr (Fin.last n)]

/-- If all knot values `knotsX i` are nonnegative, then `plCoord` is everywhere nonnegative. -/
theorem plCoord_nonneg {n : ℕ} {knotsR knotsX : Fin (n + 1) → ℝ}
    (hr : StrictMono knotsR) (hx : ∀ i, 0 ≤ knotsX i) (r : ℝ) :
    0 ≤ plCoord knotsR knotsX r := by
  by_cases hle0 : r ≤ knotsR 0
  · rw [plCoord_def]
    have hzero : ∀ k : Fin n,
        (segClamp (knotsR k.castSucc) (knotsR k.succ) r /
          (knotsR k.succ - knotsR k.castSucc)) * (knotsX k.succ - knotsX k.castSucc) = 0 :=
      fun k ↦ plCoord_term_of_le_castSucc hr (hle0.trans (hr.monotone (Fin.zero_le k.castSucc)))
    simp [hzero, hx 0]
  · push Not at hle0
    by_cases hge : knotsR (Fin.last n) ≤ r
    · rw [plCoord_eq_const_of_ge hr hge]
      exact hx (Fin.last n)
    · push Not at hge
      let S : Finset (Fin (n + 1)) := Finset.univ.filter (fun i ↦ knotsR i ≤ r)
      have h0S : (0 : Fin (n + 1)) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle0.le⟩
      let i : Fin (n + 1) := S.max' ⟨0, h0S⟩
      have hi_mem : i ∈ S := S.max'_mem ⟨0, h0S⟩
      have hi_le : knotsR i ≤ r := (Finset.mem_filter.mp hi_mem).2
      have hi_ne_last : i ≠ Fin.last n := by
        intro heq
        rw [heq] at hi_le
        exact absurd hi_le hge.not_ge
      have hi_lt : (i : ℕ) < n := lt_of_le_of_ne (Fin.is_le i) (by
        intro hval
        exact hi_ne_last (Fin.ext hval))
      let k : Fin n := ⟨i, hi_lt⟩
      have hk_cast : k.castSucc = i := Fin.ext rfl
      have hk_succ_gt : r < knotsR k.succ := by
        by_contra hnot
        push Not at hnot
        have hmem : k.succ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩
        have hle_max : k.succ ≤ i := S.le_max' k.succ hmem
        have hlt_k : i < k.succ := by rw [← hk_cast]; exact Fin.castSucc_lt_succ
        exact (not_le_of_gt hlt_k) hle_max
      have hr_mem : r ∈ Set.Icc (knotsR k.castSucc) (knotsR k.succ) :=
        ⟨hk_cast ▸ hi_le, hk_succ_gt.le⟩
      let t : ℝ := (r - knotsR k.castSucc) / (knotsR k.succ - knotsR k.castSucc)
      have hden_pos : 0 < knotsR k.succ - knotsR k.castSucc :=
        sub_pos.mpr (hr Fin.castSucc_lt_succ)
      have ht_nonneg : 0 ≤ t := div_nonneg (sub_nonneg.mpr hr_mem.1) hden_pos.le
      have ht_le_one : t ≤ 1 := (div_le_one hden_pos).mpr (sub_le_sub_right hr_mem.2 _)
      have hdiff : plCoord knotsR knotsX r - plCoord knotsR knotsX (knotsR k.castSucc) =
          t * (knotsX k.succ - knotsX k.castSucc) := by
        simp only [plCoord_def, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
        have hterm : ∀ j : Fin n,
            (segClamp (knotsR j.castSucc) (knotsR j.succ) r /
              (knotsR j.succ - knotsR j.castSucc)) * (knotsX j.succ - knotsX j.castSucc) -
            (segClamp (knotsR j.castSucc) (knotsR j.succ) (knotsR k.castSucc) /
              (knotsR j.succ - knotsR j.castSucc)) * (knotsX j.succ - knotsX j.castSucc) =
            if j = k then t * (knotsX k.succ - knotsX k.castSucc) else 0 := by
          intro j
          rcases lt_trichotomy j k with hlt | rfl | hgt
          · have h1 : knotsR j.succ ≤ knotsR k.castSucc :=
              hr.monotone (Nat.succ_le_of_lt hlt)
            have h2 : knotsR j.succ ≤ r := h1.trans hr_mem.1
            rw [plCoord_term_of_succ_le hr h2, plCoord_term_of_succ_le hr h1, sub_self,
              ite_eq_right hlt.ne]
          · rw [segClamp_eq_sub_of_mem hr_mem, plCoord_term_of_le_castSucc hr le_rfl, sub_zero,
              ite_eq_left rfl]
          · have h1 : knotsR k.succ ≤ knotsR j.castSucc :=
              hr.monotone (Nat.succ_le_of_lt hgt)
            have h2 : r ≤ knotsR j.castSucc := hr_mem.2.trans h1
            have h3 : knotsR k.castSucc ≤ knotsR j.castSucc :=
              (hr Fin.castSucc_lt_succ).le.trans h1
            rw [plCoord_term_of_le_castSucc hr h2, plCoord_term_of_le_castSucc hr h3, sub_self,
              ite_eq_right hgt.ne']
        simp [hterm]
      rw [plCoord_apply_knot hr] at hdiff
      have hval : plCoord knotsR knotsX r =
          (1 - t) * knotsX k.castSucc + t * knotsX k.succ := by
        linarith
      rw [hval]
      have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht_le_one
      exact add_nonneg (mul_nonneg h1t (hx k.castSucc)) (mul_nonneg ht_nonneg (hx k.succ))

/-- If every piecewise-linear segment has Euclidean arc-length step at most `knotsR.succ -
knotsR.castSucc`, then the parametric curve `(plCoord knotsR knotsRho, plCoord knotsR knotsZ)` is
$1$-Lipschitz everywhere on `ℝ`. -/
theorem plCoord_sq_diff_le {n : ℕ} {knotsR knotsRho knotsZ : Fin (n + 1) → ℝ}
    (hr : StrictMono knotsR)
    (hstep : ∀ k : Fin n,
      (knotsRho k.succ - knotsRho k.castSucc) ^ 2 +
        (knotsZ k.succ - knotsZ k.castSucc) ^ 2 ≤
        (knotsR k.succ - knotsR k.castSucc) ^ 2)
    (r₁ r₂ : ℝ) :
    (plCoord knotsR knotsRho r₁ - plCoord knotsR knotsRho r₂) ^ 2 +
      (plCoord knotsR knotsZ r₁ - plCoord knotsR knotsZ r₂) ^ 2 ≤ (r₁ - r₂) ^ 2 := by
  wlog hr12 : r₁ ≤ r₂ generalizing r₁ r₂
  · have hle : r₂ ≤ r₁ := le_of_not_ge hr12
    have hw := this r₂ r₁ hle
    have h1 : (plCoord knotsR knotsRho r₁ - plCoord knotsR knotsRho r₂) ^ 2 =
        (plCoord knotsR knotsRho r₂ - plCoord knotsR knotsRho r₁) ^ 2 := by ring
    have h2 : (plCoord knotsR knotsZ r₁ - plCoord knotsR knotsZ r₂) ^ 2 =
        (plCoord knotsR knotsZ r₂ - plCoord knotsR knotsZ r₁) ^ 2 := by ring
    have h3 : (r₁ - r₂) ^ 2 = (r₂ - r₁) ^ 2 := by ring
    rw [h1, h2, h3]
    exact hw
  let w : Fin n → ℝ := fun k ↦
    (segClamp (knotsR k.castSucc) (knotsR k.succ) r₂ -
      segClamp (knotsR k.castSucc) (knotsR k.succ) r₁) /
      (knotsR k.succ - knotsR k.castSucc)
  let v : Fin n → EuclideanSpace ℝ (Fin 2) := fun k ↦
    WithLp.toLp 2 ![knotsRho k.succ - knotsRho k.castSucc, knotsZ k.succ - knotsZ k.castSucc]
  let S : EuclideanSpace ℝ (Fin 2) := ∑ k : Fin n, w k • v k
  have hS0 : S 0 = plCoord knotsR knotsRho r₂ - plCoord knotsR knotsRho r₁ := by
    simp only [S, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, v,
      Matrix.cons_val_zero, plCoord_def, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [w]
    ring
  have hS1 : S 1 = plCoord knotsR knotsZ r₂ - plCoord knotsR knotsZ r₁ := by
    simp only [S, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, v,
      Matrix.cons_val_one, Matrix.cons_val_zero, plCoord_def, add_sub_add_left_eq_sub,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [w]
    ring
  have hnorm_S_sq : ‖S‖ ^ 2 =
      (plCoord knotsR knotsRho r₁ - plCoord knotsR knotsRho r₂) ^ 2 +
        (plCoord knotsR knotsZ r₁ - plCoord knotsR knotsZ r₂) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs, hS0, hS1]
    ring
  have hw_nonneg : ∀ k : Fin n, 0 ≤ w k := by
    intro k
    have hden : 0 < knotsR k.succ - knotsR k.castSucc :=
      sub_pos.mpr (hr Fin.castSucc_lt_succ)
    have hnum : 0 ≤ segClamp (knotsR k.castSucc) (knotsR k.succ) r₂ -
        segClamp (knotsR k.castSucc) (knotsR k.succ) r₁ :=
      sub_nonneg.mpr (segClamp_mono hr12)
    exact div_nonneg hnum hden.le
  have hv_norm : ∀ k : Fin n, ‖v k‖ ≤ knotsR k.succ - knotsR k.castSucc := by
    intro k
    have hden : 0 ≤ knotsR k.succ - knotsR k.castSucc :=
      (sub_pos.mpr (hr Fin.castSucc_lt_succ)).le
    have hsq : ‖v k‖ ^ 2 ≤ (knotsR k.succ - knotsR k.castSucc) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simpa [v, Real.norm_eq_abs, sq_abs] using hstep k
    exact le_of_sq_le_sq hsq hden
  have hnorm_S : ‖S‖ ≤ r₂ - r₁ := by
    calc ‖S‖
        ≤ ∑ k : Fin n, ‖w k • v k‖ := norm_sum_le Finset.univ (fun k ↦ w k • v k)
      _ = ∑ k : Fin n, w k * ‖v k‖ := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [norm_smul, Real.norm_of_nonneg (hw_nonneg k)]
      _ ≤ ∑ k : Fin n, w k * (knotsR k.succ - knotsR k.castSucc) := by
          refine Finset.sum_le_sum fun k _ ↦
            mul_le_mul_of_nonneg_left (hv_norm k) (hw_nonneg k)
      _ = ∑ k : Fin n, (segClamp (knotsR k.castSucc) (knotsR k.succ) r₂ -
            segClamp (knotsR k.castSucc) (knotsR k.succ) r₁) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hne : knotsR k.succ - knotsR k.castSucc ≠ 0 :=
            (sub_pos.mpr (hr Fin.castSucc_lt_succ)).ne'
          simp only [w, div_mul_cancel₀ _ hne]
      _ = (∑ k : Fin n, segClamp (knotsR k.castSucc) (knotsR k.succ) r₂) -
            (∑ k : Fin n, segClamp (knotsR k.castSucc) (knotsR k.succ) r₁) :=
          Finset.sum_sub_distrib _ _
      _ = segClamp (knotsR 0) (knotsR (Fin.last n)) r₂ -
            segClamp (knotsR 0) (knotsR (Fin.last n)) r₁ := by
          have hmono : ∀ k : Fin n, knotsR k.castSucc ≤ knotsR k.succ :=
            fun k ↦ (hr Fin.castSucc_lt_succ).le
          rw [sum_segClamp_eq knotsR hmono r₂, sum_segClamp_eq knotsR hmono r₁]
      _ ≤ r₂ - r₁ := segClamp_sub_le_sub hr12
  rw [← hnorm_S_sq]
  have hr_sq : ‖S‖ ^ 2 ≤ (r₂ - r₁) ^ 2 := by
    nlinarith [norm_nonneg S, sub_nonneg.mpr hr12]
  have hcomm : (r₂ - r₁) ^ 2 = (r₁ - r₂) ^ 2 := by ring
  linarith

/-! ### 2. Fubini Volume Integration Helper for Solids of Revolution -/

/-- Canonical linear isometry equivalence between `WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)`
and `EuclideanSpace ℝ (Fin 3)`. -/
def finTwoProdRealEquiv :
    WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun x := WithLp.toLp 2 ![((WithLp.ofLp x).1 0), ((WithLp.ofLp x).1 1), (WithLp.ofLp x).2]
  invFun p := WithLp.toLp 2 (WithLp.toLp 2 ![p 0, p 1], p 2)
  left_inv x := by
    apply WithLp.ofLp_injective
    apply Prod.ext
    · ext i
      fin_cases i <;> rfl
    · rfl
  right_inv p := by
    ext i
    fin_cases i <;> rfl
  map_add' x y := by
    ext i
    fin_cases i <;> simp
  map_smul' c x := by
    ext i
    fin_cases i <;> simp
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
      WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    rw [Fin.sum_univ_three, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]

@[simp]
theorem finTwoProdRealEquiv_apply (w : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    finTwoProdRealEquiv (WithLp.toLp 2 (w, z)) = WithLp.toLp 2 ![w 0, w 1, z] := by
  unfold finTwoProdRealEquiv; rfl

@[simp]
theorem finTwoProdRealEquiv_symm_apply (p : EuclideanSpace ℝ (Fin 3)) :
    finTwoProdRealEquiv.symm p = WithLp.toLp 2 (WithLp.toLp 2 ![p 0, p 1], p 2) := by
  unfold finTwoProdRealEquiv; rfl

/-- Volume of a measurable solid of revolution in `ℝ³` whose horizontal cross-section at height
`z ∈ [a, b]` is a closed disk of continuous nonnegative radius `R z`. -/
theorem volume_real_slice_closedBall {s : Set (EuclideanSpace ℝ (Fin 3))} (hs : MeasurableSet s)
    {a b : ℝ} (hab : a ≤ b) {R : ℝ → ℝ} (hR_cont : ContinuousOn R (Set.Icc a b))
    (hR_nonneg : ∀ z ∈ Set.Icc a b, 0 ≤ R z)
    (hmem : ∀ (w : EuclideanSpace ℝ (Fin 2)) (z : ℝ),
      finTwoProdRealEquiv (WithLp.toLp 2 (w, z)) ∈ s ↔
        z ∈ Set.Icc a b ∧ w ∈ Metric.closedBall 0 (R z)) :
    volume.real s = Real.pi * ∫ z in a..b, (R z) ^ 2 := by
  let φ : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun p ↦ finTwoProdRealEquiv (WithLp.toLp 2 p)
  have hmp : MeasurePreserving φ
      (volume : Measure (EuclideanSpace ℝ (Fin 2) × ℝ))
      (volume : Measure (EuclideanSpace ℝ (Fin 3))) :=
    finTwoProdRealEquiv.measurePreserving.comp
      (WithLp.volume_preserving_toLp (EuclideanSpace ℝ (Fin 2)) ℝ)
  have hvol_pre : volume.real s = volume.real (φ ⁻¹' s) := by
    simp only [Measure.real_def]
    rw [hmp.measure_preimage hs.nullMeasurableSet]
  have hpre_meas : MeasurableSet (φ ⁻¹' s) := hmp.measurable hs
  have hpre_lt_top : volume (φ ⁻¹' s) < ⊤ := by
    obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hR_cont
    let M0 := max M 0
    have hsub : φ ⁻¹' s ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) M0 ×ˢ Set.Icc a b := by
      rintro ⟨w, z⟩ hwz
      have hm := (hmem w z).mp hwz
      refine ⟨?_, hm.1⟩
      have hRz : R z ≤ M0 := (hM (mem_image_of_mem R hm.1)).trans (le_max_left M 0)
      exact Metric.closedBall_subset_closedBall hRz hm.2
    have hbox_lt_top : volume
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) M0 ×ˢ Set.Icc a b) < ⊤ := by
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_lt_top (isCompact_closedBall _ _).measure_lt_top
        isCompact_Icc.measure_lt_top
    exact lt_of_le_of_lt (measure_mono hsub) hbox_lt_top
  have hint_pre : Integrable ((φ ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)))
      ((volume : Measure (EuclideanSpace ℝ (Fin 2))).prod (volume : Measure ℝ)) := by
    rw [← Measure.volume_eq_prod]
    exact (integrable_indicator_iff hpre_meas).mpr
      (integrableOn_const (C := (1 : ℝ)) (hs := hpre_lt_top.ne) (hC := by simp))
  have hvol_int : volume.real (φ ⁻¹' s) =
      ∫ p : EuclideanSpace ℝ (Fin 2) × ℝ,
        (φ ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) p
        ∂((volume : Measure (EuclideanSpace ℝ (Fin 2))).prod (volume : Measure ℝ)) := by
    rw [← Measure.volume_eq_prod, integral_indicator hpre_meas, setIntegral_const, smul_eq_mul,
      mul_one]
  rw [hvol_pre, hvol_int, MeasureTheory.integral_prod_symm _ hint_pre]
  have hslice : ∀ z : ℝ,
      (∫ w : EuclideanSpace ℝ (Fin 2), (φ ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) (w, z)) =
        (Set.Icc a b).indicator (fun z ↦ Real.pi * (R z) ^ 2) z := by
    intro z
    by_cases hz : z ∈ Set.Icc a b
    · have heq : (fun w : EuclideanSpace ℝ (Fin 2) ↦
          (φ ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) (w, z)) =
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (R z)).indicator (fun _ ↦ (1 : ℝ)) := by
        ext w
        by_cases hw : w ∈ Metric.closedBall 0 (R z)
        · have hw' : (w, z) ∈ φ ⁻¹' s := (hmem w z).mpr ⟨hz, hw⟩
          rw [Set.indicator_of_mem hw', Set.indicator_of_mem hw]
        · have hw' : (w, z) ∉ φ ⁻¹' s := fun hm ↦ hw ((hmem w z).mp hm).2
          rw [Set.indicator_of_notMem hw', Set.indicator_of_notMem hw]
      rw [heq, integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul, mul_one,
        Set.indicator_of_mem hz, Measure.real_def, EuclideanSpace.volume_closedBall_fin_two,
        ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal (hR_nonneg z hz), ENNReal.toReal_ofReal Real.pi_pos.le]
      ring
    · have heq : (fun w : EuclideanSpace ℝ (Fin 2) ↦
          (φ ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) (w, z)) = 0 := by
        ext w
        have hm : (w, z) ∉ φ ⁻¹' s := fun hm ↦ hz ((hmem w z).mp hm).1
        exact Set.indicator_of_notMem hm _
      rw [heq]
      simp only [Pi.zero_def, integral_zero, Set.indicator_of_notMem hz]
  simp_rw [hslice]
  rw [integral_indicator measurableSet_Icc, MeasureTheory.integral_const_mul,
    integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hab]

/-- Volume of a right circular cylinder `{p | p 2 ∈ [a, b] ∧ ‖(p 0, p 1)‖ ≤ r}` in `ℝ³`. -/
theorem volume_real_finTwo_cylinder {a b r : ℝ} (hab : a ≤ b) (hr : 0 ≤ r) :
    volume.real {p : EuclideanSpace ℝ (Fin 3) |
      p 2 ∈ Set.Icc a b ∧ WithLp.toLp 2 ![p 0, p 1] ∈ Metric.closedBall (0 : _) r} =
      Real.pi * r ^ 2 * (b - a) := by
  let s : Set (EuclideanSpace ℝ (Fin 3)) :=
    {p | p 2 ∈ Set.Icc a b ∧ WithLp.toLp 2 ![p 0, p 1] ∈ Metric.closedBall (0 : _) r}
  have hs_meas : MeasurableSet s := by
    have hs_eq : s =
        (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 2) ⁻¹' Set.Icc a b ∩
        (fun p : EuclideanSpace ℝ (Fin 3) ↦ WithLp.fst (finTwoProdRealEquiv.symm p)) ⁻¹'
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r := by
      ext p
      simp [s]
    rw [hs_eq]
    have hcont1 : Continuous (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 2) :=
      PiLp.continuous_apply 2 _ 2
    have hcont2 : Continuous
        (fun p : EuclideanSpace ℝ (Fin 3) ↦ WithLp.fst (finTwoProdRealEquiv.symm p)) :=
      (WithLp.continuous_fst 2 (EuclideanSpace ℝ (Fin 2)) ℝ).comp
        finTwoProdRealEquiv.symm.continuous
    exact (isClosed_Icc.preimage hcont1).measurableSet.inter
      (isClosed_closedBall.preimage hcont2).measurableSet
  have hmem : ∀ (w : EuclideanSpace ℝ (Fin 2)) (z : ℝ),
      finTwoProdRealEquiv (WithLp.toLp 2 (w, z)) ∈ s ↔
        z ∈ Set.Icc a b ∧ w ∈ Metric.closedBall 0 r := by
    intro w z
    have hz : (finTwoProdRealEquiv (WithLp.toLp 2 (w, z))) 2 = z := rfl
    have hxy : WithLp.toLp 2
        ![(finTwoProdRealEquiv (WithLp.toLp 2 (w, z))) 0,
          (finTwoProdRealEquiv (WithLp.toLp 2 (w, z))) 1] = w := by
      ext i
      fin_cases i <;> rfl
    simp only [s, Set.mem_ofPred_eq, hz, hxy]
  rw [volume_real_slice_closedBall hs_meas hab continuousOn_const (fun _ _ ↦ hr) hmem,
    intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- Exact interval integral of `(a * z + b) ^ 2` for `a ≠ 0`. -/
theorem integral_affine_sq (a b c d : ℝ) (ha : a ≠ 0) :
    ∫ z in c..d, (a * z + b) ^ 2 = ((a * d + b) ^ 3 - (a * c + b) ^ 3) / (3 * a) := by
  let F : ℝ → ℝ := fun z ↦ (a * z + b) ^ 3 / (3 * a)
  have hderiv : ∀ z ∈ Set.uIcc c d, HasDerivAt F ((a * z + b) ^ 2) z := by
    intro z _
    have h1 : HasDerivAt (fun x : ℝ ↦ a * x + b) a z := by
      simpa using ((hasDerivAt_id z).const_mul a).add_const b
    have h2 : HasDerivAt (fun x : ℝ ↦ (a * x + b) ^ 3 / (3 * a))
        ((3 * (a * z + b) ^ 2 * a) / (3 * a)) z :=
      (h1.pow 3).div_const (3 * a)
    have h3 : (3 * (a * z + b) ^ 2 * a) / (3 * a) = (a * z + b) ^ 2 := by
      field_simp [ha]
    simpa [F, h3] using h2
  have hint : IntervalIntegrable (fun z ↦ (a * z + b) ^ 2) volume c d :=
    (Continuous.intervalIntegrable (by fun_prop) c d)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [F, sub_div]

/-! ### 3. Explicit Convex Barrel and Non-Convex Dimpled Barrel -/

/-- Upper taper affine bounding line for `z ∈ [27/50, 19/25]`. -/
noncomputable def barrelLine0 (z : ℝ) : ℝ := (-93 / 22 : ℝ) * z + 1767 / 550

/-- Definitional unfolding of `Papers.arxiv_2604_02925.barrelLine0`. -/
theorem barrelLine0_def (z : ℝ) : barrelLine0 z = (-93 / 22 : ℝ) * z + 1767 / 550 := by
  unfold barrelLine0; rfl

/-- Upper central affine bounding line for `z ∈ [0, 27/50]`. -/
noncomputable def barrelLine1 (z : ℝ) : ℝ := (-13 / 27 : ℝ) * z + 119 / 100

/-- Definitional unfolding of `Papers.arxiv_2604_02925.barrelLine1`. -/
theorem barrelLine1_def (z : ℝ) : barrelLine1 z = (-13 / 27 : ℝ) * z + 119 / 100 := by
  unfold barrelLine1; rfl

/-- Lower central affine bounding line for `z ∈ [-27/50, 0]`. -/
noncomputable def barrelLine2 (z : ℝ) : ℝ := (13 / 27 : ℝ) * z + 119 / 100

/-- Definitional unfolding of `Papers.arxiv_2604_02925.barrelLine2`. -/
theorem barrelLine2_def (z : ℝ) : barrelLine2 z = (13 / 27 : ℝ) * z + 119 / 100 := by
  unfold barrelLine2; rfl

/-- Lower taper affine bounding line for `z ∈ [-3/4, -27/50]`. -/
noncomputable def barrelLine3 (z : ℝ) : ℝ := (73 / 21 : ℝ) * z + 393 / 140

/-- Definitional unfolding of `Papers.arxiv_2604_02925.barrelLine3`. -/
theorem barrelLine3_def (z : ℝ) : barrelLine3 z = (73 / 21 : ℝ) * z + 393 / 140 := by
  unfold barrelLine3; rfl

/-- Piecewise-linear concave radius profile of the convex barrel. -/
noncomputable def barrelRadius (z : ℝ) : ℝ :=
  min (min (barrelLine0 z) (barrelLine1 z)) (min (barrelLine2 z) (barrelLine3 z))

/-- Definitional unfolding of `Papers.arxiv_2604_02925.barrelRadius`. -/
theorem barrelRadius_def (z : ℝ) :
    barrelRadius z =
      min (min (barrelLine0 z) (barrelLine1 z)) (min (barrelLine2 z) (barrelLine3 z)) := by
  unfold barrelRadius; rfl

private theorem continuous_barrelRadius : Continuous barrelRadius := by
  have h0 : Continuous barrelLine0 := by
    change Continuous (fun z ↦ (-93 / 22 : ℝ) * z + 1767 / 550)
    fun_prop
  have h1 : Continuous barrelLine1 := by
    change Continuous (fun z ↦ (-13 / 27 : ℝ) * z + 119 / 100)
    fun_prop
  have h2 : Continuous barrelLine2 := by
    change Continuous (fun z ↦ (13 / 27 : ℝ) * z + 119 / 100)
    fun_prop
  have h3 : Continuous barrelLine3 := by
    change Continuous (fun z ↦ (73 / 21 : ℝ) * z + 393 / 140)
    fun_prop
  change Continuous (fun z ↦
    min (min (barrelLine0 z) (barrelLine1 z)) (min (barrelLine2 z) (barrelLine3 z)))
  exact (h0.min h1).min (h2.min h3)

/-- Orthogonal projection of a point in `ℝ³` onto its first two coordinates in `ℝ²`. -/
def projXY (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![p 0, p 1]

/-- Definitional unfolding of `Papers.arxiv_2604_02925.projXY`. -/
theorem projXY_def (p : EuclideanSpace ℝ (Fin 3)) :
    projXY p = WithLp.toLp 2 ![p 0, p 1] := by
  unfold projXY; rfl

private theorem projXY_zero : projXY 0 = 0 := by
  ext i
  fin_cases i <;> simp [projXY_def]

private theorem projXY_add (p q : EuclideanSpace ℝ (Fin 3)) :
    projXY (p + q) = projXY p + projXY q := by
  ext i
  fin_cases i <;> simp [projXY_def]

private theorem projXY_smul (c : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    projXY (c • p) = c • projXY p := by
  ext i
  fin_cases i <;> simp [projXY_def]

private theorem continuous_projXY : Continuous projXY := by
  have heq : projXY =
      fun p : EuclideanSpace ℝ (Fin 3) ↦ WithLp.fst (finTwoProdRealEquiv.symm p) := by
    ext p i
    fin_cases i <;> rfl
  rw [heq]
  exact (WithLp.continuous_fst 2 (EuclideanSpace ℝ (Fin 2)) ℝ).comp
    finTwoProdRealEquiv.symm.continuous

private theorem norm_sq_eq_projXY_sq_add_sq (p : EuclideanSpace ℝ (Fin 3)) :
    ‖p‖ ^ 2 = ‖projXY p‖ ^ 2 + (p 2) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three, Fin.sum_univ_two]
  simp [projXY_def, Real.norm_eq_abs, sq_abs]

/-- Axisymmetric piecewise-linear convex barrel in `ℝ³` with height `z ∈ [-3/4, 19/25]` and
cross-sectional radius `barrelRadius z`. -/
def convexBarrel : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | -3 / 4 ≤ p 2 ∧ p 2 ≤ 19 / 25 ∧ ‖projXY p‖ ≤ barrelRadius (p 2)}

/-- Definitional unfolding of `Papers.arxiv_2604_02925.convexBarrel`. -/
theorem convexBarrel_def :
    convexBarrel = {p | -3 / 4 ≤ p 2 ∧ p 2 ≤ 19 / 25 ∧ ‖projXY p‖ ≤ barrelRadius (p 2)} := by
  unfold convexBarrel; rfl

private theorem convex_cone_le (a b : ℝ) :
    Convex ℝ {p : EuclideanSpace ℝ (Fin 3) | ‖projXY p‖ ≤ a * p 2 + b} := by
  intro p hp q hq u v hu hv huv
  simp only [Set.mem_ofPred_eq] at hp hq ⊢
  rw [projXY_add, projXY_smul, projXY_smul]
  calc ‖u • projXY p + v • projXY q‖
      ≤ ‖u • projXY p‖ + ‖v • projXY q‖ := norm_add_le _ _
    _ = u * ‖projXY p‖ + v * ‖projXY q‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hu, Real.norm_of_nonneg hv]
    _ ≤ u * (a * p 2 + b) + v * (a * q 2 + b) :=
        add_le_add (mul_le_mul_of_nonneg_left hp hu) (mul_le_mul_of_nonneg_left hq hv)
    _ = a * (u • p + v • q) 2 + b := by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        rw [show u * (a * p 2 + b) + v * (a * q 2 + b) =
            a * (u * p 2 + v * q 2) + (u + v) * b by ring, huv, one_mul]

/-- `convexBarrel` is convex in `ℝ³`. -/
theorem convex_convexBarrel : Convex ℝ convexBarrel := by
  have heq : convexBarrel =
      {p : EuclideanSpace ℝ (Fin 3) | -3 / 4 ≤ p 2} ∩
      {p : EuclideanSpace ℝ (Fin 3) | p 2 ≤ 19 / 25} ∩
      {p : EuclideanSpace ℝ (Fin 3) | ‖projXY p‖ ≤ (-93 / 22 : ℝ) * p 2 + 1767 / 550} ∩
      {p : EuclideanSpace ℝ (Fin 3) | ‖projXY p‖ ≤ (-13 / 27 : ℝ) * p 2 + 119 / 100} ∩
      {p : EuclideanSpace ℝ (Fin 3) | ‖projXY p‖ ≤ (13 / 27 : ℝ) * p 2 + 119 / 100} ∩
      {p : EuclideanSpace ℝ (Fin 3) | ‖projXY p‖ ≤ (73 / 21 : ℝ) * p 2 + 393 / 140} := by
    ext p
    simp only [convexBarrel_def, barrelRadius_def, barrelLine0_def, barrelLine1_def,
      barrelLine2_def, barrelLine3_def, Set.mem_inter_iff, Set.mem_ofPred_eq, le_min_iff]
    tauto
  rw [heq]
  have hlow : Convex ℝ {p : EuclideanSpace ℝ (Fin 3) | -3 / 4 ≤ p 2} := by
    intro p hp q hq u v hu hv huv
    simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hp hq ⊢
    nlinarith
  have hhigh : Convex ℝ {p : EuclideanSpace ℝ (Fin 3) | p 2 ≤ 19 / 25} := by
    intro p hp q hq u v hu hv huv
    simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hp hq ⊢
    nlinarith
  exact ((((hlow.inter hhigh).inter (convex_cone_le _ _)).inter (convex_cone_le _ _)).inter
    (convex_cone_le _ _)).inter (convex_cone_le _ _)

private theorem barrelRadius_nonneg_of_mem {z : ℝ} (hz : z ∈ Set.Icc (-3 / 4 : ℝ) (19 / 25)) :
    0 ≤ barrelRadius z := by
  simp only [barrelRadius_def, barrelLine0_def, barrelLine1_def, barrelLine2_def,
    barrelLine3_def, le_min_iff]
  rcases hz with ⟨hz1, hz2⟩
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

private theorem zero_mem_convexBarrel : (0 : EuclideanSpace ℝ (Fin 3)) ∈ convexBarrel := by
  simp only [convexBarrel_def, Set.mem_ofPred_eq, PiLp.zero_apply, projXY_zero, norm_zero]
  refine ⟨by norm_num, by norm_num, ?_⟩
  exact barrelRadius_nonneg_of_mem ⟨by norm_num, by norm_num⟩

private theorem isCompact_convexBarrel : IsCompact convexBarrel := by
  have hclosed : IsClosed convexBarrel := by
    have heq : convexBarrel =
        (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 2) ⁻¹' Set.Icc (-3 / 4) (19 / 25) ∩
        {p : EuclideanSpace ℝ (Fin 3) | ‖projXY p‖ ≤ barrelRadius (p 2)} := by
      ext p
      simp [convexBarrel_def, Set.mem_Icc, and_assoc]
    rw [heq]
    have hcontZ : Continuous (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 2) :=
      PiLp.continuous_apply 2 _ 2
    have hcontL : Continuous (fun p : EuclideanSpace ℝ (Fin 3) ↦ ‖projXY p‖) :=
      continuous_projXY.norm
    have hcontR : Continuous (fun p : EuclideanSpace ℝ (Fin 3) ↦ barrelRadius (p 2)) :=
      continuous_barrelRadius.comp hcontZ
    exact (isClosed_Icc.preimage hcontZ).inter (isClosed_le hcontL hcontR)
  have hbdd : Bornology.IsBounded convexBarrel := by
    refine isBounded_iff_forall_norm_le.mpr ⟨3, fun p hp ↦ ?_⟩
    rcases hp with ⟨hp1, hp2, hpr⟩
    have hline1 : barrelRadius (p 2) ≤ barrelLine1 (p 2) :=
      (min_le_left _ _).trans (min_le_right _ _)
    have hrad : ‖projXY p‖ ≤ 2 := by
      have : barrelLine1 (p 2) ≤ 2 := by
        simp only [barrelLine1_def]
        linarith
      exact hpr.trans (hline1.trans this)
    have hp2_sq : (p 2) ^ 2 ≤ 1 := by nlinarith
    have hsq : ‖p‖ ^ 2 ≤ 3 ^ 2 := by
      rw [norm_sq_eq_projXY_sq_add_sq]
      nlinarith [norm_nonneg (projXY p)]
    exact le_of_sq_le_sq hsq (by norm_num)
  exact isCompact_iff_isClosed_bounded.mpr ⟨hclosed, hbdd⟩

/-- `convexBarrel` is a compact connected solid in `ℝ³`. -/
theorem isSolid_convexBarrel : IsSolid convexBarrel :=
  IsSolid.of_convex_isCompact isCompact_convexBarrel convex_convexBarrel ⟨0, zero_mem_convexBarrel⟩

private theorem barrelRadius_eq_line3 {z : ℝ} (hz : z ∈ Set.Icc (-3 / 4 : ℝ) (-27 / 50)) :
    barrelRadius z = barrelLine3 z := by
  simp only [barrelRadius_def, barrelLine0_def, barrelLine1_def, barrelLine2_def, barrelLine3_def]
  rcases hz with ⟨_, hz2⟩
  have h32 : (73 / 21 : ℝ) * z + 393 / 140 ≤ (13 / 27 : ℝ) * z + 119 / 100 := by linarith
  have h31 : (73 / 21 : ℝ) * z + 393 / 140 ≤ (-13 / 27 : ℝ) * z + 119 / 100 := by linarith
  have h30 : (73 / 21 : ℝ) * z + 393 / 140 ≤ (-93 / 22 : ℝ) * z + 1767 / 550 := by linarith
  simp [min_eq_right h32, le_min h30 h31]

private theorem barrelRadius_eq_line2 {z : ℝ} (hz : z ∈ Set.Icc (-27 / 50 : ℝ) 0) :
    barrelRadius z = barrelLine2 z := by
  simp only [barrelRadius_def, barrelLine0_def, barrelLine1_def, barrelLine2_def, barrelLine3_def]
  rcases hz with ⟨hz1, hz2⟩
  have h23 : (13 / 27 : ℝ) * z + 119 / 100 ≤ (73 / 21 : ℝ) * z + 393 / 140 := by linarith
  have h21 : (13 / 27 : ℝ) * z + 119 / 100 ≤ (-13 / 27 : ℝ) * z + 119 / 100 := by linarith
  have h20 : (13 / 27 : ℝ) * z + 119 / 100 ≤ (-93 / 22 : ℝ) * z + 1767 / 550 := by linarith
  simp [min_eq_left h23, le_min h20 h21]

private theorem barrelRadius_eq_line1 {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) (27 / 50)) :
    barrelRadius z = barrelLine1 z := by
  simp only [barrelRadius_def, barrelLine0_def, barrelLine1_def, barrelLine2_def, barrelLine3_def]
  rcases hz with ⟨hz1, hz2⟩
  have h10 : (-13 / 27 : ℝ) * z + 119 / 100 ≤ (-93 / 22 : ℝ) * z + 1767 / 550 := by linarith
  have h12 : (-13 / 27 : ℝ) * z + 119 / 100 ≤ (13 / 27 : ℝ) * z + 119 / 100 := by linarith
  have h13 : (-13 / 27 : ℝ) * z + 119 / 100 ≤ (73 / 21 : ℝ) * z + 393 / 140 := by linarith
  simp [min_eq_right h10, le_min h12 h13]

private theorem barrelRadius_eq_line0 {z : ℝ} (hz : z ∈ Set.Icc (27 / 50 : ℝ) (19 / 25)) :
    barrelRadius z = barrelLine0 z := by
  simp only [barrelRadius_def, barrelLine0_def, barrelLine1_def, barrelLine2_def, barrelLine3_def]
  rcases hz with ⟨hz1, _⟩
  have h01 : (-93 / 22 : ℝ) * z + 1767 / 550 ≤ (-13 / 27 : ℝ) * z + 119 / 100 := by linarith
  have h02 : (-93 / 22 : ℝ) * z + 1767 / 550 ≤ (13 / 27 : ℝ) * z + 119 / 100 := by linarith
  have h03 : (-93 / 22 : ℝ) * z + 1767 / 550 ≤ (73 / 21 : ℝ) * z + 393 / 140 := by linarith
  simp [min_eq_left h01, le_min h02 h03]

/-- Exact volume of `convexBarrel`: `(4078083 / 3000000) * π`. -/
theorem volume_real_convexBarrel_eq :
    volume.real convexBarrel = (4078083 / 3000000 : ℝ) * Real.pi := by
  have hs_meas : MeasurableSet convexBarrel := isCompact_convexBarrel.isClosed.measurableSet
  have hmem : ∀ (w : EuclideanSpace ℝ (Fin 2)) (z : ℝ),
      finTwoProdRealEquiv (WithLp.toLp 2 (w, z)) ∈ convexBarrel ↔
        z ∈ Set.Icc (-3 / 4 : ℝ) (19 / 25) ∧ w ∈ Metric.closedBall 0 (barrelRadius z) := by
    intro w z
    have hproj : projXY (finTwoProdRealEquiv (WithLp.toLp 2 (w, z))) = w := by
      ext i
      fin_cases i <;> rfl
    simp only [convexBarrel_def, Set.mem_ofPred_eq, Set.mem_Icc, Metric.mem_closedBall,
      dist_zero_right, hproj]
    have hz : (finTwoProdRealEquiv (WithLp.toLp 2 (w, z))) 2 = z := rfl
    rw [hz]
    tauto
  rw [volume_real_slice_closedBall hs_meas (by norm_num) continuous_barrelRadius.continuousOn
    (fun z hz ↦ barrelRadius_nonneg_of_mem hz) hmem]
  have hint_all : ∀ c d : ℝ, IntervalIntegrable (fun z ↦ (barrelRadius z) ^ 2) volume c d :=
    fun c d ↦ (continuous_barrelRadius.pow 2).intervalIntegrable c d
  have hsplit : ∫ z in (-3 / 4 : ℝ)..(19 / 25), (barrelRadius z) ^ 2 =
      (∫ z in (-3 / 4 : ℝ)..(-27 / 50), (barrelRadius z) ^ 2) +
      (∫ z in (-27 / 50 : ℝ)..0, (barrelRadius z) ^ 2) +
      (∫ z in (0 : ℝ)..(27 / 50), (barrelRadius z) ^ 2) +
      (∫ z in (27 / 50 : ℝ)..(19 / 25), (barrelRadius z) ^ 2) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hint_all (-3 / 4) (-27 / 50)) (hint_all (-27 / 50) (19 / 25))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hint_all (-27 / 50) 0) (hint_all 0 (19 / 25))
    have h3 := intervalIntegral.integral_add_adjacent_intervals
      (hint_all 0 (27 / 50)) (hint_all (27 / 50) (19 / 25))
    linarith
  have hi3 : ∫ z in (-3 / 4 : ℝ)..(-27 / 50), (barrelRadius z) ^ 2 = 76363 / 1000000 := by
    have heq : ∫ z in (-3 / 4 : ℝ)..(-27 / 50), (barrelRadius z) ^ 2 =
        ∫ z in (-3 / 4 : ℝ)..(-27 / 50), ((73 / 21 : ℝ) * z + 393 / 140) ^ 2 := by
      refine intervalIntegral.integral_congr fun z hz ↦ ?_
      rw [Set.uIcc_of_le (by norm_num)] at hz
      rw [barrelRadius_eq_line3 hz, barrelLine3_def]
    rw [heq, integral_affine_sq (73 / 21) (393 / 140) (-3 / 4) (-27 / 50) (by norm_num)]
    norm_num
  have hi2 : ∫ z in (-27 / 50 : ℝ)..0, (barrelRadius z) ^ 2 = 609786 / 1000000 := by
    have heq : ∫ z in (-27 / 50 : ℝ)..0, (barrelRadius z) ^ 2 =
        ∫ z in (-27 / 50 : ℝ)..0, ((13 / 27 : ℝ) * z + 119 / 100) ^ 2 := by
      refine intervalIntegral.integral_congr fun z hz ↦ ?_
      rw [Set.uIcc_of_le (by norm_num)] at hz
      rw [barrelRadius_eq_line2 hz, barrelLine2_def]
    rw [heq, integral_affine_sq (13 / 27) (119 / 100) (-27 / 50) 0 (by norm_num)]
    norm_num
  have hi1 : ∫ z in (0 : ℝ)..(27 / 50), (barrelRadius z) ^ 2 = 609786 / 1000000 := by
    have heq : ∫ z in (0 : ℝ)..(27 / 50), (barrelRadius z) ^ 2 =
        ∫ z in (0 : ℝ)..(27 / 50), ((-13 / 27 : ℝ) * z + 119 / 100) ^ 2 := by
      refine intervalIntegral.integral_congr fun z hz ↦ ?_
      rw [Set.uIcc_of_le (by norm_num)] at hz
      rw [barrelRadius_eq_line1 hz, barrelLine1_def]
    rw [heq, integral_affine_sq (-13 / 27) (119 / 100) 0 (27 / 50) (by norm_num)]
    norm_num
  have hi0 : ∫ z in (27 / 50 : ℝ)..(19 / 25), (barrelRadius z) ^ 2 = 63426 / 1000000 := by
    have heq : ∫ z in (27 / 50 : ℝ)..(19 / 25), (barrelRadius z) ^ 2 =
        ∫ z in (27 / 50 : ℝ)..(19 / 25), ((-93 / 22 : ℝ) * z + 1767 / 550) ^ 2 := by
      refine intervalIntegral.integral_congr fun z hz ↦ ?_
      rw [Set.uIcc_of_le (by norm_num)] at hz
      rw [barrelRadius_eq_line0 hz, barrelLine0_def]
    rw [heq, integral_affine_sq (-93 / 22) (1767 / 550) (27 / 50) (19 / 25) (by norm_num)]
    norm_num
  rw [hsplit, hi3, hi2, hi1, hi0]
  ring

/-- The volume of `convexBarrel` strictly exceeds `4 * π / 3`. -/
theorem volume_real_convexBarrel_gt : 4 * Real.pi / 3 < volume.real convexBarrel := by
  rw [volume_real_convexBarrel_eq]
  nlinarith [Real.pi_pos]

/-- Open conical dimple carved from the bottom cap of `convexBarrel` to obtain a non-convex
star-convex solid. -/
def openDimpleCone : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p 2 < -7 / 10 ∧ ‖projXY p‖ < 4 * (-7 / 10 - p 2)}

/-- Definitional unfolding of `Papers.arxiv_2604_02925.openDimpleCone`. -/
theorem openDimpleCone_def :
    openDimpleCone = {p | p 2 < -7 / 10 ∧ ‖projXY p‖ < 4 * (-7 / 10 - p 2)} := by
  unfold openDimpleCone; rfl

/-- `openDimpleCone` is open in `ℝ³`. -/
theorem isOpen_openDimpleCone : IsOpen openDimpleCone := by
  have heq : openDimpleCone =
      {p : EuclideanSpace ℝ (Fin 3) | p 2 < -7 / 10} ∩
      {p : EuclideanSpace ℝ (Fin 3) | ‖projXY p‖ < 4 * (-7 / 10 - p 2)} := by
    unfold openDimpleCone; rfl
  rw [heq]
  have hcontZ : Continuous (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 2) :=
    PiLp.continuous_apply 2 _ 2
  have hcontL : Continuous (fun p : EuclideanSpace ℝ (Fin 3) ↦ ‖projXY p‖) :=
    continuous_projXY.norm
  have hcontR : Continuous (fun p : EuclideanSpace ℝ (Fin 3) ↦ 4 * (-7 / 10 - p 2)) :=
    continuous_const.mul (continuous_const.sub hcontZ)
  exact (isOpen_lt hcontZ continuous_const).inter (isOpen_lt hcontL hcontR)

/-- Non-convex dimpled barrel obtained by removing `openDimpleCone` from `convexBarrel`. -/
def nonConvexBarrel : Set (EuclideanSpace ℝ (Fin 3)) :=
  convexBarrel \ openDimpleCone

/-- Definitional unfolding of `Papers.arxiv_2604_02925.nonConvexBarrel`. -/
theorem nonConvexBarrel_def : nonConvexBarrel = convexBarrel \ openDimpleCone := by
  unfold nonConvexBarrel; rfl

/-- `nonConvexBarrel` is star-convex about the origin. -/
theorem starConvex_nonConvexBarrel :
    StarConvex ℝ (0 : EuclideanSpace ℝ (Fin 3)) nonConvexBarrel := by
  intro p hp a b ha hb hab
  have hb_le : b ≤ 1 := by linarith
  have hconv : a • (0 : EuclideanSpace ℝ (Fin 3)) + b • p ∈ convexBarrel :=
    convex_convexBarrel zero_mem_convexBarrel hp.1 ha hb hab
  refine ⟨hconv, fun hdimple ↦ hp.2 ?_⟩
  simp only [smul_zero, zero_add] at hdimple
  rcases hdimple with ⟨hz, hrad⟩
  simp only [PiLp.smul_apply, smul_eq_mul, projXY_smul, norm_smul,
    Real.norm_of_nonneg hb] at hz hrad
  have hb_pos : 0 < b := lt_of_le_of_ne hb fun hb0 ↦ by subst hb0; linarith
  have hp2 : p 2 < -7 / 10 := by nlinarith
  have hrad_p : b * ‖projXY p‖ < b * (4 * (-7 / 10 - p 2)) := by nlinarith
  exact ⟨hp2, lt_of_mul_lt_mul_left hrad_p hb_pos.le⟩

/-- `nonConvexBarrel` is a compact connected solid in `ℝ³`. -/
theorem isSolid_nonConvexBarrel : IsSolid nonConvexBarrel := by
  have hcomp : IsCompact nonConvexBarrel :=
    isCompact_convexBarrel.diff isOpen_openDimpleCone
  have h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ nonConvexBarrel := by
    refine ⟨zero_mem_convexBarrel, ?_⟩
    simp only [openDimpleCone_def, Set.mem_ofPred_eq, PiLp.zero_apply, not_and]
    intro hz
    exfalso
    linarith
  exact ⟨hcomp, (starConvex_nonConvexBarrel.isPathConnected h0).isConnected⟩

/-- `nonConvexBarrel` is not convex, witnessed by two opposite rim points at `z = -3/4` whose
midpoint lies inside `openDimpleCone`. -/
theorem not_convex_nonConvexBarrel : ¬ Convex ℝ nonConvexBarrel := by
  intro hconv
  let p₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1 / 5, 0, -3 / 4]
  let p₂ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-1 / 5, 0, -3 / 4]
  have hp₁_norm : ‖projXY p₁‖ = 1 / 5 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    norm_num [p₁, projXY_def, PiLp.toLp_apply]
  have hp₂_norm : ‖projXY p₂‖ = 1 / 5 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    norm_num [p₂, projXY_def, PiLp.toLp_apply]
  have hp₁_z : p₁ 2 = -3 / 4 := rfl
  have hp₂_z : p₂ 2 = -3 / 4 := rfl
  have hrad_bot : barrelRadius (-3 / 4) = 1 / 5 := by
    rw [barrelRadius_eq_line3 ⟨le_rfl, by norm_num⟩, barrelLine3_def]
    norm_num
  have hp₁_mem : p₁ ∈ nonConvexBarrel := by
    refine ⟨⟨by norm_num [hp₁_z], by norm_num [hp₁_z], ?_⟩, ?_⟩
    · rw [hp₁_z, hrad_bot, hp₁_norm]
    · simp only [openDimpleCone_def, Set.mem_ofPred_eq, not_and, not_lt]
      intro _
      rw [hp₁_z, hp₁_norm]
      norm_num
  have hp₂_mem : p₂ ∈ nonConvexBarrel := by
    refine ⟨⟨by norm_num [hp₂_z], by norm_num [hp₂_z], ?_⟩, ?_⟩
    · rw [hp₂_z, hrad_bot, hp₂_norm]
    · simp only [openDimpleCone_def, Set.mem_ofPred_eq, not_and, not_lt]
      intro _
      rw [hp₂_z, hp₂_norm]
      norm_num
  have hmid : (1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂ ∈ nonConvexBarrel :=
    hconv hp₁_mem hp₂_mem (by norm_num) (by norm_num) (by norm_num)
  have hmid_eq : (1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂ = WithLp.toLp 2 ![0, 0, -3 / 4] := by
    ext i
    fin_cases i <;> norm_num [p₁, p₂, PiLp.toLp_apply]
  rw [hmid_eq] at hmid
  refine hmid.2 ⟨by norm_num [PiLp.toLp_apply], ?_⟩
  have hz : ‖projXY (WithLp.toLp 2 ![0, 0, -3 / 4])‖ = 0 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) le_rfl, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp [projXY_def, PiLp.toLp_apply]
  rw [hz]
  norm_num [PiLp.toLp_apply]

private theorem volume_real_split_dimple :
    volume.real (convexBarrel ∩ openDimpleCone) + volume.real nonConvexBarrel =
      volume.real convexBarrel := by
  have hsum : volume (convexBarrel ∩ openDimpleCone) + volume nonConvexBarrel =
      volume convexBarrel := by
    rw [nonConvexBarrel_def, add_comm]
    exact measure_sdiff_add_inter convexBarrel isOpen_openDimpleCone.measurableSet
  have hfin1 : volume (convexBarrel ∩ openDimpleCone) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono Set.inter_subset_left)
      isCompact_convexBarrel.measure_lt_top).ne
  have hfin2 : volume nonConvexBarrel ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono Set.sdiff_subset)
      isCompact_convexBarrel.measure_lt_top).ne
  simp only [Measure.real_def, ← ENNReal.toReal_add hfin1 hfin2, hsum]

/-- Lower bound on the volume of `nonConvexBarrel`: `(4072083 / 3000000) * π`. -/
theorem volume_real_nonConvexBarrel_ge :
    (4072083 / 3000000 : ℝ) * Real.pi ≤ volume.real nonConvexBarrel := by
  let cyl : Set (EuclideanSpace ℝ (Fin 3)) :=
    {p | p 2 ∈ Set.Icc (-3 / 4 : ℝ) (-7 / 10) ∧
      WithLp.toLp 2 ![p 0, p 1] ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 5)}
  have hsub : convexBarrel ∩ openDimpleCone ⊆ cyl := by
    intro p ⟨hp_cb, hp_dc⟩
    have hz_mem : p 2 ∈ Set.Icc (-3 / 4 : ℝ) (-7 / 10) := ⟨hp_cb.1, hp_dc.1.le⟩
    have hrad : ‖projXY p‖ ≤ 1 / 5 := by
      have h1 : ‖projXY p‖ < 4 * (-7 / 10 - p 2) := hp_dc.2
      linarith [hp_cb.1]
    exact ⟨hz_mem, by simpa [projXY_def, Metric.mem_closedBall, dist_zero_right] using hrad⟩
  have hcyl_vol : volume.real cyl = Real.pi / 500 := by
    rw [volume_real_finTwo_cylinder (a := -3 / 4) (b := -7 / 10) (r := 1 / 5)
      (by norm_num) (by norm_num)]
    ring
  have hcyl_lt_top : volume cyl ≠ ⊤ := by
    have hsub_ball : cyl ⊆ Metric.closedBall 0 1 := by
      intro p hp
      rw [Metric.mem_closedBall, dist_zero_right]
      have hsq : ‖p‖ ^ 2 ≤ 1 ^ 2 := by
        rw [norm_sq_eq_projXY_sq_add_sq]
        have hp1 : ‖projXY p‖ ≤ 1 / 5 := by
          simpa [projXY_def, Metric.mem_closedBall, dist_zero_right] using hp.2
        have hp2 : (p 2) ^ 2 ≤ (3 / 4) ^ 2 := by
          rcases hp.1 with ⟨h1, h2⟩
          nlinarith
        nlinarith [norm_nonneg (projXY p)]
      exact le_of_sq_le_sq hsq zero_le_one
    exact (lt_of_le_of_lt (measure_mono hsub_ball) (isCompact_closedBall _ _).measure_lt_top).ne
  have hdimple_le : volume.real (convexBarrel ∩ openDimpleCone) ≤ Real.pi / 500 := by
    rw [← hcyl_vol]
    exact MeasureTheory.measureReal_mono hsub hcyl_lt_top
  linarith [volume_real_split_dimple, volume_real_convexBarrel_eq]

/-- The volume of `nonConvexBarrel` strictly exceeds `4 * π / 3`. -/
theorem volume_real_nonConvexBarrel_gt : 4 * Real.pi / 3 < volume.real nonConvexBarrel := by
  have hge := volume_real_nonConvexBarrel_ge
  nlinarith [Real.pi_pos]

/-- `nonConvexBarrel` has strictly smaller volume than `convexBarrel`. -/
theorem volume_real_nonConvexBarrel_lt_convexBarrel :
    volume.real nonConvexBarrel < volume.real convexBarrel := by
  let c : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, -73 / 100]
  have hball_sub : Metric.ball c (1 / 100) ⊆ convexBarrel ∩ openDimpleCone := by
    intro p hp
    rw [Metric.mem_ball, dist_eq_norm] at hp
    have hp_c_sq : ‖projXY (p - c)‖ ^ 2 + (p 2 - c 2) ^ 2 < (1 / 100) ^ 2 := by
      rw [← PiLp.sub_apply, ← norm_sq_eq_projXY_sq_add_sq]
      nlinarith [norm_nonneg (p - c)]
    have hproj_c : projXY c = 0 := by
      ext i
      fin_cases i <;> simp [c, projXY_def]
    have hproj_eq : projXY (p - c) = projXY p := by
      have hneg : projXY (p + (-1 : ℝ) • c) = projXY p + (-1 : ℝ) • projXY c := by
        rw [projXY_add, projXY_smul]
      simpa [sub_eq_add_neg, neg_one_smul, hproj_c] using hneg
    have hc2 : c 2 = -73 / 100 := by simp [c]
    rw [hproj_eq, hc2] at hp_c_sq
    have hp_xy : ‖projXY p‖ < 1 / 100 := by
      have hsq : ‖projXY p‖ ^ 2 < (1 / 100) ^ 2 := by linarith [sq_nonneg (p 2 - -73 / 100)]
      nlinarith [norm_nonneg (projXY p)]
    have hp_z_sq : (p 2 + 73 / 100) ^ 2 < (1 / 100) ^ 2 := by
      have : (p 2 - -73 / 100) ^ 2 < (1 / 100) ^ 2 := by linarith [sq_nonneg ‖projXY p‖]
      linarith
    have hp_z1 : -74 / 100 < p 2 := by nlinarith
    have hp_z2 : p 2 < -72 / 100 := by nlinarith
    have hrad_ge : 1 / 5 ≤ barrelRadius (p 2) := by
      simp only [barrelRadius_def, barrelLine0_def, barrelLine1_def, barrelLine2_def,
        barrelLine3_def, le_min_iff]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith
    refine ⟨⟨by linarith, by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hball_pos : 0 < volume (Metric.ball c (1 / 100)) := by
    rw [EuclideanSpace.volume_ball_fin_three]
    positivity
  have hdimple_pos : 0 < volume (convexBarrel ∩ openDimpleCone) :=
    lt_of_lt_of_le hball_pos (measure_mono hball_sub)
  have hdimple_ne_top : volume (convexBarrel ∩ openDimpleCone) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono Set.inter_subset_left)
      isCompact_convexBarrel.measure_lt_top).ne
  have hreal_pos : 0 < volume.real (convexBarrel ∩ openDimpleCone) :=
    ENNReal.toReal_pos hdimple_pos.ne' hdimple_ne_top
  linarith [volume_real_split_dimple]

end Papers.arxiv_2604_02925
