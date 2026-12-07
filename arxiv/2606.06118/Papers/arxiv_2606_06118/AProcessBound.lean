module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Ding, Liangxun Li, "On a conjecture
   on Romanoff type sumsets", arXiv:2606.06118, https://arxiv.org/abs/2606.06118. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ExponentialSum.ExponentPair
public import PaperLib.NumberTheory.ExponentialSum.KusminLandau
public import PaperLib.NumberTheory.ExponentialSum.VanDerCorput

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Weyl–van der Corput $A$-Process and Derivative-Scale Exponent Pairs

Weyl–van der Corput $A$-process step for derivative-scale exponent pairs
(`IsDerivScaleExponentPair`) on smooth derivative-scale phases (`HasSmoothDerivScaleAt`),
covering both Graham–Kolesnik $s$-monomial phases (`IsDerivScaleExponentPair.to_isExponentPair`)
and non-integer power phases $c x^{r_1}$ ($r_1 > 1$, $r_1 \notin \mathbb{N}$), supporting
Lemma 3.4 and Lemma 3.5 in Yuchen Ding and Liangxun Li, *On a conjecture on Romanoff type
sumsets* (`arXiv:2606.06118v2`).

## Main declarations

- `Papers.arxiv_2606_06118.HasSmoothDerivScaleAt`: interior-$C^\infty$ smooth derivative-scale
  condition on $[B, B + h]$ closed under Weyl forward differencing.
- `Papers.arxiv_2606_06118.hasSmoothDerivScaleAt_const_mul_rpow_of_not_nat`: verification of
  `HasSmoothDerivScaleAt` for $x \mapsto c x^{r_1}$ when $r_1 > 1$ is not a natural number.
- `Papers.arxiv_2606_06118.IsDerivScaleExponentPair`: exponent-pair predicate on
  `HasSmoothDerivScaleAt`, with base pairs `(0, 1)`, `(1 / 2, 1 / 2)`, $A$-process closure
  (`IsDerivScaleExponentPair.aProcess`), $q$-fold family `isDerivScaleExponentPair_aProcess_pow`,
  and bridge `IsDerivScaleExponentPair.to_isExponentPair` to `CircleMethod.IsExponentPair`.
- `Papers.arxiv_2606_06118.norm_sum_stdExp_le_aProcess`: exact $q$-fold Weyl–van der Corput
  $A$-process exponential sum bound with exponents $\kappa_q = \frac{1}{4 \cdot 2^q - 2}$ and
  $\lambda_q = 1 - \frac{q + 1}{4 \cdot 2^q - 2}$.

## Source correspondence

- `Ding-Li.tex`:
  - Lemma 3.4 (`Ding-Li.tex:390-396`) and Lemma 3.5 (`Ding-Li.tex:400-505`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_06118

open Finset

section AProcess

/-- Smooth derivative-scale condition on $[B, B + h]$ with $C^\infty$ regularity on an open
neighborhood of every point of $[B, B + h]$. -/
@[expose]
def HasSmoothDerivScaleAt (g : ℝ → ℝ) (B h A : ℝ) (c₁ c₂ : ℕ → ℝ) : Prop :=
  (∀ x ∈ Set.Icc B (B + h), ContDiffAt ℝ ⊤ g x) ∧
    ∀ j : ℕ, 1 ≤ j → 0 < c₁ j ∧ c₁ j ≤ c₂ j ∧
      ∀ x ∈ Set.Icc B (B + h), c₁ j * (A * B ^ (1 - (j : ℤ))) ≤ |iteratedDeriv j g x| ∧
        |iteratedDeriv j g x| ≤ c₂ j * (A * B ^ (1 - (j : ℤ)))

lemma HasSmoothDerivScaleAt.hasSmoothDerivScale {g : ℝ → ℝ} {B h A : ℝ} {c₁ c₂ : ℕ → ℝ}
    (hg : HasSmoothDerivScaleAt g B h A c₁ c₂) :
    CircleMethod.HasSmoothDerivScale g B h A c₁ c₂ :=
  CircleMethod.hasSmoothDerivScale_iff.mpr ⟨fun x hx ↦ (hg.1 x hx).contDiffWithinAt, hg.2⟩

private lemma contDiffAt_iteratedDeriv_top {g : ℝ → ℝ} {x : ℝ} (hcd : ContDiffAt ℝ ⊤ g x) :
    ∀ j : ℕ, ContDiffAt ℝ ⊤ (iteratedDeriv j g) x
  | 0 => by simpa [iteratedDeriv_zero] using hcd
  | j + 1 => by
    rw [iteratedDeriv_succ]
    exact ContDiffAt.derivWithin (m := ⊤) (contDiffAt_iteratedDeriv_top hcd j) (by simp)

private lemma contDiffAt_iteratedDeriv_one {g : ℝ → ℝ} {x : ℝ} (hcd : ContDiffAt ℝ ⊤ g x) (j : ℕ) :
    ContDiffAt ℝ 1 (iteratedDeriv j g) x :=
  (contDiffAt_iteratedDeriv_top hcd j).of_le le_top

private lemma iteratedDeriv_sub_shift (g : ℝ → ℝ) (r : ℝ) :
    ∀ (j : ℕ) (x : ℝ), ContDiffAt ℝ ⊤ g x → ContDiffAt ℝ ⊤ g (x + r) →
      iteratedDeriv j (fun t : ℝ ↦ g (t + r) - g t) x =
        iteratedDeriv j g (x + r) - iteratedDeriv j g x
  | 0, _, _, _ => by simp
  | j + 1, x, hx, hxr => by
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hcont_add : ContinuousAt (fun t : ℝ ↦ t + r) x :=
      (continuous_id.add continuous_const).continuousAt
    have hev_x : ∀ᶠ t in nhds x, ContDiffAt ℝ ⊤ g t := hx.eventually (by simp)
    have hev_xr : ∀ᶠ t in nhds x, ContDiffAt ℝ ⊤ g (t + r) :=
      hcont_add.preimage_mem_nhds (hxr.eventually (by simp))
    have hev : iteratedDeriv j (fun t : ℝ ↦ g (t + r) - g t) =ᶠ[nhds x]
        fun t : ℝ ↦ iteratedDeriv j g (t + r) - iteratedDeriv j g t := by
      filter_upwards [hev_x, hev_xr] with t ht htr
      exact iteratedDeriv_sub_shift g r j t ht htr
    rw [hev.deriv_eq]
    have hd1 : DifferentiableAt ℝ (iteratedDeriv j g) (x + r) :=
      (contDiffAt_iteratedDeriv_one hxr j).differentiableAt (by simp)
    have hd2 : DifferentiableAt ℝ (iteratedDeriv j g) x :=
      (contDiffAt_iteratedDeriv_one hx j).differentiableAt (by simp)
    have hcomp : HasDerivAt (fun t : ℝ ↦ iteratedDeriv j g (t + r))
        (deriv (iteratedDeriv j g) (x + r)) x := by
      have hcomp0 := (hd1.hasDerivAt).comp x ((hasDerivAt_id x).add_const r)
      rw [mul_one] at hcomp0
      exact hcomp0
    exact (hcomp.sub hd2.hasDerivAt).deriv

lemma HasSmoothDerivScaleAt.fwdDiff {g : ℝ → ℝ} {B h A : ℝ} {c₁ c₂ : ℕ → ℝ}
    (hg : HasSmoothDerivScaleAt g B h A c₁ c₂) (hB : 1 ≤ B) (_hA : 0 < A)
    {r : ℕ} (hr : 1 ≤ r) (_hhr : 0 < h - (r : ℝ)) :
    HasSmoothDerivScaleAt (fun x ↦ g (x + (r : ℝ)) - g x) B (h - (r : ℝ))
      ((r : ℝ) * A / B) (fun j ↦ c₁ (j + 1)) (fun j ↦ c₂ (j + 1)) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hB_pos : 0 < B := by linarith
  refine ⟨fun x hx ↦ ?_, fun j hj ↦ ?_⟩
  · have hx1 : x ∈ Set.Icc B (B + h) := ⟨hx.1, by linarith [hx.2]⟩
    have hx2 : x + (r : ℝ) ∈ Set.Icc B (B + h) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hcont_add : ContDiffAt ℝ ⊤ (fun t : ℝ ↦ t + (r : ℝ)) x :=
      contDiffAt_id.add contDiffAt_const
    exact ((hg.1 (x + (r : ℝ)) hx2).comp x hcont_add).sub (hg.1 x hx1)
  · obtain ⟨hc1_pos, hc1_le_c2, hd_bd⟩ := hg.2 (j + 1) (by omega)
    refine ⟨hc1_pos, hc1_le_c2, fun x hx ↦ ?_⟩
    have hx1 : x ∈ Set.Icc B (B + h) := ⟨hx.1, by linarith [hx.2]⟩
    have hx2 : x + (r : ℝ) ∈ Set.Icc B (B + h) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [iteratedDeriv_sub_shift g (r : ℝ) j x (hg.1 x hx1) (hg.1 (x + (r : ℝ)) hx2)]
    have hcont_on : ContinuousOn (iteratedDeriv j g) (Set.Icc x (x + (r : ℝ))) := fun t ht ↦
      (contDiffAt_iteratedDeriv_one (hg.1 t ⟨hx.1.trans ht.1, by linarith [ht.2, hx.2]⟩)
        j).continuousAt.continuousWithinAt
    have hdiff_on : DifferentiableOn ℝ (iteratedDeriv j g) (Set.Ioo x (x + (r : ℝ))) :=
      fun t ht ↦
        ((contDiffAt_iteratedDeriv_one (hg.1 t ⟨hx.1.trans ht.1.le, by linarith [ht.2, hx.2]⟩)
          j).differentiableAt (by simp)).differentiableWithinAt
    obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope (iteratedDeriv j g)
      (by linarith : x < x + (r : ℝ)) hcont_on hdiff_on
    rw [add_sub_cancel_left, ← iteratedDeriv_succ] at hslope
    have hdiff_eq : iteratedDeriv j g (x + (r : ℝ)) - iteratedDeriv j g x =
        iteratedDeriv (j + 1) g ξ * (r : ℝ) :=
      ((eq_div_iff hr_pos.ne').mp hslope).symm
    have hξ_mem : ξ ∈ Set.Icc B (B + h) := ⟨hx.1.trans hξ.1.le, by linarith [hξ.2, hx.2]⟩
    obtain ⟨hlo, hhi⟩ := hd_bd ξ hξ_mem
    have hscale_eq : ((r : ℝ) * A / B) * B ^ (1 - (j : ℤ)) =
        (r : ℝ) * (A * B ^ (1 - ((j + 1 : ℕ) : ℤ))) := by
      have hzpow : B ^ (1 - ((j + 1 : ℕ) : ℤ)) = B⁻¹ * B ^ (1 - (j : ℤ)) := by
        rw [← zpow_neg_one, ← zpow_add₀ hB_pos.ne']
        congr 1; push_cast; omega
      rw [hzpow, div_eq_mul_inv]; ring
    rw [hdiff_eq, abs_mul, abs_of_pos hr_pos, hscale_eq]
    exact ⟨by nlinarith, by nlinarith⟩

private lemma iteratedDeriv_const_mul_rpow_pos (c r : ℝ) :
    ∀ (j : ℕ) (x : ℝ), 0 < x →
      iteratedDeriv j (fun t : ℝ ↦ c * t ^ r) x =
        c * (∏ i ∈ Finset.range j, (r - (i : ℝ))) * x ^ (r - (j : ℝ))
  | 0, _, _ => by simp
  | j + 1, x, hx => by
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv j (fun t : ℝ ↦ c * t ^ r) =ᶠ[nhds x]
        fun t : ℝ ↦ c * (∏ i ∈ Finset.range j, (r - (i : ℝ))) * t ^ (r - (j : ℝ)) := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
      exact iteratedDeriv_const_mul_rpow_pos c r j t ht
    rw [hev.deriv_eq,
      (((Real.hasDerivAt_rpow_const (p := r - (j : ℝ)) (Or.inl hx.ne')).const_mul _)).deriv,
      Finset.prod_range_succ, Nat.cast_succ]
    ring_nf

lemma hasSmoothDerivScaleAt_const_mul_rpow_of_not_nat {c r B h : ℝ}
    (hr1 : 1 < r) (hr_not_nat : ∀ n : ℕ, r ≠ (n : ℝ)) (hc : c ≠ 0)
    (hB : 1 ≤ B) (_hh1 : 1 ≤ h) (hhB : h ≤ B) :
    HasSmoothDerivScaleAt (fun x ↦ c * x ^ r) B h (|c| * B ^ (r - 1))
      (fun j ↦ (2 : ℝ) ^ (-(r + (j : ℝ))) * ∏ i ∈ Finset.range j, |r - (i : ℝ)|)
      (fun j ↦ (2 : ℝ) ^ r * ∏ i ∈ Finset.range j, |r - (i : ℝ)|) := by
  have hB_pos : 0 < B := by linarith
  refine ⟨fun x hx ↦ contDiffAt_const.mul
      (Real.contDiffAt_rpow_const_of_ne (lt_of_lt_of_le hB_pos hx.1).ne'), fun j hj ↦ ?_⟩
  have hprod_pos : 0 < ∏ i ∈ Finset.range j, |r - (i : ℝ)| :=
    Finset.prod_pos fun i _ ↦ abs_pos.mpr (sub_ne_zero.mpr (hr_not_nat i))
  have hc1_le_c2 :
      (2 : ℝ) ^ (-(r + (j : ℝ))) * (∏ i ∈ Finset.range j, |r - (i : ℝ)|) ≤
        (2 : ℝ) ^ r * (∏ i ∈ Finset.range j, |r - (i : ℝ)|) :=
    mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith [Nat.cast_nonneg (α := ℝ) j]))
      hprod_pos.le
  refine ⟨by positivity, hc1_le_c2, fun x hx ↦ ?_⟩
  have hx_pos : 0 < x := lt_of_lt_of_le hB_pos hx.1
  have hx_le_2B : x ≤ 2 * B := by linarith [hx.2]
  rw [iteratedDeriv_const_mul_rpow_pos c r j x hx_pos, abs_mul, abs_mul, Finset.abs_prod,
    abs_of_pos (Real.rpow_pos_of_pos hx_pos _),
    show |c| * B ^ (r - 1) * B ^ (1 - (j : ℤ)) = |c| * B ^ (r - (j : ℝ)) by
      rw [mul_assoc, ← Real.rpow_intCast B (1 - (j : ℤ)), ← Real.rpow_add hB_pos]
      congr 2; push_cast; ring]
  rcases le_or_gt r (j : ℝ) with hrj | hrj
  · have hnonpos : r - (j : ℝ) ≤ 0 := by linarith
    have hx_ge : (2 * B) ^ (r - (j : ℝ)) ≤ x ^ (r - (j : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hx_pos hx_le_2B hnonpos
    have hx_le : x ^ (r - (j : ℝ)) ≤ B ^ (r - (j : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hB_pos hx.1 hnonpos
    have h2B_eq : (2 * B) ^ (r - (j : ℝ)) = (2 : ℝ) ^ (-(r + (j : ℝ))) *
        ((2 : ℝ) ^ (2 * r) * B ^ (r - (j : ℝ))) := by
      rw [Real.mul_rpow zero_le_two hB_pos.le, ← mul_assoc, ← Real.rpow_add two_pos]
      congr 2; ring
    have h2r_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * r) := Real.one_le_rpow one_le_two (by linarith)
    have h2r_le : (1 : ℝ) ≤ (2 : ℝ) ^ r := Real.one_le_rpow one_le_two (by linarith)
    refine ⟨?_, ?_⟩
    · have hB_le_2r : B ^ (r - (j : ℝ)) ≤ (2 : ℝ) ^ (2 * r) * B ^ (r - (j : ℝ)) := by
        have := mul_le_mul_of_nonneg_right h2r_ge1 (by positivity : 0 ≤ B ^ (r - (j : ℝ)))
        linarith
      calc (2 : ℝ) ^ (-(r + (j : ℝ))) * (∏ i ∈ Finset.range j, |r - (i : ℝ)|) *
              (|c| * B ^ (r - (j : ℝ)))
          ≤ (2 : ℝ) ^ (-(r + (j : ℝ))) * (∏ i ∈ Finset.range j, |r - (i : ℝ)|) *
              (|c| * ((2 : ℝ) ^ (2 * r) * B ^ (r - (j : ℝ)))) := by gcongr
        _ = |c| * (∏ i ∈ Finset.range j, |r - (i : ℝ)|) * (2 * B) ^ (r - (j : ℝ)) := by
              rw [h2B_eq]; ring
        _ ≤ |c| * (∏ i ∈ Finset.range j, |r - (i : ℝ)|) * x ^ (r - (j : ℝ)) := by gcongr
    · calc |c| * (∏ i ∈ Finset.range j, |r - (i : ℝ)|) * x ^ (r - (j : ℝ))
          ≤ |c| * (∏ i ∈ Finset.range j, |r - (i : ℝ)|) * B ^ (r - (j : ℝ)) := by gcongr
        _ ≤ (2 : ℝ) ^ r * (∏ i ∈ Finset.range j, |r - (i : ℝ)|) *
              (|c| * B ^ (r - (j : ℝ))) := by
              have : 1 * (|c| * (∏ i ∈ Finset.range j, |r - (i : ℝ)|) * B ^ (r - (j : ℝ))) ≤
                  (2 : ℝ) ^ r * (|c| * (∏ i ∈ Finset.range j, |r - (i : ℝ)|) * B ^ (r - (j : ℝ))) :=
                mul_le_mul_of_nonneg_right h2r_le (by positivity)
              linarith
  · have hpos_exp : 0 ≤ r - (j : ℝ) := by linarith
    have hx_ge : B ^ (r - (j : ℝ)) ≤ x ^ (r - (j : ℝ)) :=
      Real.rpow_le_rpow hB_pos.le hx.1 hpos_exp
    have hx_le : x ^ (r - (j : ℝ)) ≤ (2 * B) ^ (r - (j : ℝ)) :=
      Real.rpow_le_rpow hx_pos.le hx_le_2B hpos_exp
    have h2_le1 : (2 : ℝ) ^ (-(r + (j : ℝ))) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith [Nat.cast_nonneg (α := ℝ) j])
    have h2B_le : (2 * B) ^ (r - (j : ℝ)) ≤ (2 : ℝ) ^ r * B ^ (r - (j : ℝ)) := by
      rw [Real.mul_rpow zero_le_two hB_pos.le]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith [Nat.cast_nonneg (α := ℝ) j]))
        (by positivity)
    refine ⟨?_, ?_⟩
    · calc (2 : ℝ) ^ (-(r + (j : ℝ))) * (∏ i ∈ Finset.range j, |r - (i : ℝ)|) *
              (|c| * B ^ (r - (j : ℝ)))
          ≤ 1 * (∏ i ∈ Finset.range j, |r - (i : ℝ)|) * (|c| * B ^ (r - (j : ℝ))) := by gcongr
        _ = |c| * (∏ i ∈ Finset.range j, |r - (i : ℝ)|) * B ^ (r - (j : ℝ)) := by ring
        _ ≤ |c| * (∏ i ∈ Finset.range j, |r - (i : ℝ)|) * x ^ (r - (j : ℝ)) := by gcongr
    · calc |c| * (∏ i ∈ Finset.range j, |r - (i : ℝ)|) * x ^ (r - (j : ℝ))
          ≤ |c| * (∏ i ∈ Finset.range j, |r - (i : ℝ)|) * (2 * B) ^ (r - (j : ℝ)) := by gcongr
        _ ≤ |c| * (∏ i ∈ Finset.range j, |r - (i : ℝ)|) *
              ((2 : ℝ) ^ r * B ^ (r - (j : ℝ))) := by gcongr
        _ = (2 : ℝ) ^ r * (∏ i ∈ Finset.range j, |r - (i : ℝ)|) *
              (|c| * B ^ (r - (j : ℝ))) := by ring

private lemma norm_sum_stdExp_le_kusmin_small_A_pos_d2 {g : ℝ → ℝ} {B h A : ℝ}
    {c₁ c₂ : ℕ → ℝ} (_hB : 1 ≤ B) (hA : 0 < A)
    (hA_small : c₂ 1 * A ≤ 1 / 4) (hscale : HasSmoothDerivScaleAt g B h A c₁ c₂)
    {M N : ℕ} (hMN : M + 2 < N) (hsub_Icc : Set.Icc (M : ℝ) (N : ℝ) ⊆ Set.Icc B (B + h))
    (hd2_pos : ∀ x ∈ Set.Icc (M : ℝ) (N : ℝ), 0 < iteratedDeriv 2 g x) :
    ‖∑ n ∈ Finset.Ioc M N, CircleMethod.stdExp (g n)‖ ≤ 1 + (1 / c₁ 1) * A⁻¹ := by
  obtain ⟨hc1_1_pos, hc1_le_c2_1, hd1_bd⟩ := hscale.2 1 le_rfl
  have hc2_1_pos : 0 < c₂ 1 := lt_of_lt_of_le hc1_1_pos hc1_le_c2_1
  have hd1_pos_abs : ∀ x ∈ Set.Icc (M : ℝ) (N : ℝ),
      c₁ 1 * A ≤ |iteratedDeriv 1 g x| ∧ |iteratedDeriv 1 g x| ≤ c₂ 1 * A := fun x hx ↦ by
    simpa [Nat.cast_one, sub_self, zpow_zero, mul_one] using hd1_bd x (hsub_Icc hx)
  have hd1_cont : ContinuousOn (iteratedDeriv 1 g) (Set.Icc (M : ℝ) (N : ℝ)) := fun x hx ↦
    (contDiffAt_iteratedDeriv_one (hscale.1 x (hsub_Icc hx)) 1).continuousAt.continuousWithinAt
  have hMN_lt : (M : ℝ) < (N : ℝ) := by exact_mod_cast (show M < N by omega)
  have hd1_sign : (∀ x ∈ Set.Icc (M : ℝ) (N : ℝ),
      c₁ 1 * A ≤ iteratedDeriv 1 g x ∧ iteratedDeriv 1 g x ≤ c₂ 1 * A) ∨
      (∀ x ∈ Set.Icc (M : ℝ) (N : ℝ),
        -(c₂ 1 * A) ≤ iteratedDeriv 1 g x ∧ iteratedDeriv 1 g x ≤ -(c₁ 1 * A)) := by
    by_cases hM1 : 0 < iteratedDeriv 1 g (M : ℝ)
    · left
      intro x hx
      have hx_pos : 0 < iteratedDeriv 1 g x := by
        rcases eq_or_lt_of_le hx.1 with rfl | hx_gt
        · exact hM1
        · by_contra hle; push Not at hle
          obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hx_gt.le
            (hd1_cont.mono (Set.Icc_subset_Icc le_rfl hx.2)) ⟨hle, hM1.le⟩
          have := (hd1_pos_abs z ⟨hz.1, hz.2.trans hx.2⟩).1
          rw [hz0, abs_zero] at this; linarith [mul_pos hc1_1_pos hA]
      obtain ⟨hlo, hhi⟩ := hd1_pos_abs x hx
      rw [abs_of_pos hx_pos] at hlo hhi
      exact ⟨hlo, hhi⟩
    · right
      have hM1_neg : iteratedDeriv 1 g (M : ℝ) < 0 := by
        rcases lt_or_eq_of_le (not_lt.mp hM1) with hlt | h0
        · exact hlt
        · have := (hd1_pos_abs (M : ℝ) ⟨le_rfl, hMN_lt.le⟩).1
          rw [h0, abs_zero] at this; linarith [mul_pos hc1_1_pos hA]
      intro x hx
      have hx_neg : iteratedDeriv 1 g x < 0 := by
        rcases eq_or_lt_of_le hx.1 with rfl | hx_gt
        · exact hM1_neg
        · by_contra hge; push Not at hge
          obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc hx_gt.le
            (hd1_cont.mono (Set.Icc_subset_Icc le_rfl hx.2)) ⟨hM1_neg.le, hge⟩
          have := (hd1_pos_abs z ⟨hz.1, hz.2.trans hx.2⟩).1
          rw [hz0, abs_zero] at this; linarith [mul_pos hc1_1_pos hA]
      obtain ⟨hlo, hhi⟩ := hd1_pos_abs x hx
      rw [abs_of_neg hx_neg] at hlo hhi
      exact ⟨by linarith, by linarith⟩
  have hΔ_mvt : ∀ n ∈ Finset.Ico (M + 1) N,
      ∃ ξ ∈ Set.Icc (M : ℝ) (N : ℝ),
        g ((n + 1 : ℕ) : ℝ) - g (n : ℝ) = iteratedDeriv 1 g ξ := fun n hn ↦ by
    rw [Finset.mem_Ico] at hn
    have hlt : (n : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self n
    have hsub : Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ) ⊆ Set.Icc (M : ℝ) (N : ℝ) :=
      Set.Icc_subset_Icc (by exact_mod_cast (show M ≤ n by omega))
        (by exact_mod_cast (show n + 1 ≤ N by omega))
    obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope g hlt
      (fun t ht ↦ (hscale.1 t (hsub_Icc (hsub ht))).continuousAt.continuousWithinAt)
      (fun t ht ↦ (ContDiffAt.differentiableAt (hscale.1 t (hsub_Icc (hsub ⟨ht.1.le, ht.2.le⟩)))
        (by simp)).differentiableWithinAt)
    rw [show ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 by push_cast; ring, div_one,
      ← iteratedDeriv_one] at hslope
    exact ⟨ξ, hsub ⟨hξ.1.le, hξ.2.le⟩, hslope.symm⟩
  have hstep_Δ : ∀ n ∈ Finset.Ico (M + 1) (N - 1),
      g ((n + 1 : ℕ) : ℝ) - g (n : ℝ) ≤ g ((n + 2 : ℕ) : ℝ) - g ((n + 1 : ℕ) : ℝ) := by
    intro n hn
    rw [Finset.mem_Ico] at hn
    have hsub : Set.Icc (n : ℝ) ((n + 2 : ℕ) : ℝ) ⊆ Set.Icc (M : ℝ) (N : ℝ) :=
      Set.Icc_subset_Icc (by exact_mod_cast (show M ≤ n by omega))
        (by exact_mod_cast (show n + 2 ≤ N by omega))
    have hlt1 : (n : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self n
    have hlt2 : ((n + 1 : ℕ) : ℝ) < ((n + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self (n + 1)
    obtain ⟨ξ₁, hξ₁, hs₁⟩ := exists_deriv_eq_slope g hlt1
      (fun t ht ↦ (hscale.1 t (hsub_Icc (hsub ⟨ht.1,
        ht.2.trans (by push_cast; linarith)⟩))).continuousAt.continuousWithinAt)
      (fun t ht ↦ (ContDiffAt.differentiableAt (hscale.1 t (hsub_Icc (hsub ⟨ht.1.le,
        ht.2.le.trans (by push_cast; linarith)⟩))) (by simp)).differentiableWithinAt)
    have hn_le : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
    obtain ⟨ξ₂, hξ₂, hs₂⟩ := exists_deriv_eq_slope g hlt2
      (fun t ht ↦ (hscale.1 t (hsub_Icc (hsub ⟨hn_le.trans ht.1,
        ht.2⟩))).continuousAt.continuousWithinAt)
      (fun t ht ↦ (ContDiffAt.differentiableAt (hscale.1 t (hsub_Icc (hsub ⟨hn_le.trans ht.1.le,
        ht.2.le⟩))) (by simp)).differentiableWithinAt)
    rw [show ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 by push_cast; ring, div_one,
      ← iteratedDeriv_one] at hs₁
    rw [show ((n + 2 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ) = 1 by push_cast; ring, div_one,
      ← iteratedDeriv_one] at hs₂
    have hξ₁_lt_ξ₂ : ξ₁ < ξ₂ := lt_trans hξ₁.2 hξ₂.1
    obtain ⟨ζ, hζ, hs_d2⟩ := exists_deriv_eq_slope (iteratedDeriv 1 g) hξ₁_lt_ξ₂
      (fun t ht ↦ (contDiffAt_iteratedDeriv_one
        (hscale.1 t (hsub_Icc (hsub ⟨hξ₁.1.le.trans ht.1, ht.2.trans hξ₂.2.le⟩)))
        1).continuousAt.continuousWithinAt)
      (fun t ht ↦ ((contDiffAt_iteratedDeriv_one
        (hscale.1 t (hsub_Icc (hsub ⟨hξ₁.1.le.trans ht.1.le, ht.2.le.trans hξ₂.2.le⟩)))
        1).differentiableAt (by simp)).differentiableWithinAt)
    rw [← iteratedDeriv_succ] at hs_d2
    have hζ_mem : ζ ∈ Set.Icc (M : ℝ) (N : ℝ) :=
      hsub ⟨hξ₁.1.le.trans hζ.1.le, hζ.2.le.trans hξ₂.2.le⟩
    have hnonneg : 0 ≤ (iteratedDeriv 1 g ξ₂ - iteratedDeriv 1 g ξ₁) / (ξ₂ - ξ₁) := by
      rw [← hs_d2]; exact (hd2_pos ζ hζ_mem).le
    rw [div_nonneg_iff] at hnonneg
    rcases hnonneg with ⟨hnum, _⟩ | ⟨_, hden⟩
    · linarith
    · linarith
  have hmono_Δ : ∀ n₁ ∈ Finset.Ico (M + 1) N, ∀ n₂ ∈ Finset.Ico (M + 1) N, n₁ ≤ n₂ →
      g ((n₁ + 1 : ℕ) : ℝ) - g (n₁ : ℝ) ≤ g ((n₂ + 1 : ℕ) : ℝ) - g (n₂ : ℝ) := by
    intro n₁ hn₁ n₂ hn₂ hle
    rw [Finset.mem_Ico] at hn₁ hn₂
    induction n₂, hle using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih =>
        have hk_mem : k ∈ Finset.Ico (M + 1) (N - 1) :=
          Finset.mem_Ico.mpr ⟨hn₁.1.trans hk, by omega⟩
        exact (ih (by omega)).trans (hstep_Δ k hk_mem)
  have hθ_pos : 0 < c₁ 1 * A := mul_pos hc1_1_pos hA
  have hθ_half : c₁ 1 * A ≤ 1 / 2 := by nlinarith
  have hkl : ‖∑ n ∈ Finset.Ioc M N, CircleMethod.stdExp (g n)‖ ≤ 1 + 1 / (c₁ 1 * A) := by
    rcases hd1_sign with hd1_pos | hd1_neg
    · refine CircleMethod.norm_sum_Ioc_stdExp_le_kusminLandau (k := 0) hθ_pos hθ_half
        (fun n hn ↦ ?_) (Or.inl hmono_Δ)
      obtain ⟨ξ, hξ, hξeq⟩ := hΔ_mvt n hn; obtain ⟨h1, h2⟩ := hd1_pos ξ hξ
      rw [hξeq, Int.cast_zero, zero_add, zero_add]; exact ⟨h1, by linarith⟩
    · refine CircleMethod.norm_sum_Ioc_stdExp_le_kusminLandau (k := -1) hθ_pos hθ_half
        (fun n hn ↦ ?_) (Or.inl hmono_Δ)
      obtain ⟨ξ, hξ, hξeq⟩ := hΔ_mvt n hn; obtain ⟨h1, h2⟩ := hd1_neg ξ hξ
      rw [hξeq, Int.cast_neg, Int.cast_one]; exact ⟨by linarith, by linarith⟩
  have hinv_eq : 1 / (c₁ 1 * A) = (1 / c₁ 1) * A⁻¹ := by field_simp [hc1_1_pos.ne', hA.ne']
  linarith

private lemma norm_sum_stdExp_le_kusmin_small_A {g : ℝ → ℝ} {B h A : ℝ}
    {c₁ c₂ : ℕ → ℝ} (hB : 1 ≤ B) (hh1 : 1 ≤ h) (hA : 0 < A)
    (hA_small : c₂ 1 * A ≤ 1 / 4) (hscale : HasSmoothDerivScaleAt g B h A c₁ c₂) :
    ‖∑ n ∈ Finset.Ioc ⌊B⌋₊ ⌊B + h⌋₊, CircleMethod.stdExp (g n)‖ ≤
      3 + (1 / c₁ 1) * A⁻¹ := by
  obtain ⟨hc1_1_pos, hc1_le_c2_1, _⟩ := hscale.2 1 le_rfl
  obtain ⟨hc1_2_pos, hc1_le_c2_2, hd2_bd⟩ := hscale.2 2 (by decide)
  have hB_pos : 0 < B := by linarith
  set M₀ : ℕ := ⌊B⌋₊; set N : ℕ := ⌊B + h⌋₊; set M : ℕ := M₀ + 1
  by_cases hMN : N ≤ M + 2
  · have hcard : ((Finset.Ioc M₀ N).card : ℝ) ≤ 3 := by
      rw [Nat.card_Ioc]; exact_mod_cast (show N - M₀ ≤ 3 by dsimp [M] at hMN; omega)
    calc ‖∑ n ∈ Finset.Ioc M₀ N, CircleMethod.stdExp (g n)‖
        ≤ 3 := ((norm_sum_le _ _).trans_eq (by simp)).trans hcard
      _ ≤ 3 + (1 / c₁ 1) * A⁻¹ := by
          have : 0 ≤ (1 / c₁ 1) * A⁻¹ := by positivity
          linarith
  push Not at hMN
  have hM_ge_B : B ≤ (M : ℝ) := by dsimp [M, M₀]; push_cast; exact (Nat.lt_floor_add_one B).le
  have hN_le_Bh : (N : ℝ) ≤ B + h := Nat.floor_le (by linarith)
  have hsub_Icc : Set.Icc (M : ℝ) (N : ℝ) ⊆ Set.Icc B (B + h) := Set.Icc_subset_Icc hM_ge_B hN_le_Bh
  rw [show Finset.Ioc M₀ N = insert M (Finset.Ioc M N) by
    ext n; simp only [Finset.mem_Ioc, Finset.mem_insert]; dsimp [M]; omega,
    Finset.sum_insert (by simp)]
  have htri_M : ‖CircleMethod.stdExp (g M) + ∑ n ∈ Finset.Ioc M N, CircleMethod.stdExp (g n)‖ ≤
      1 + ‖∑ n ∈ Finset.Ioc M N, CircleMethod.stdExp (g n)‖ :=
    (norm_add_le _ _).trans_eq (by rw [CircleMethod.norm_stdExp])
  have hd2_pos : ∀ x ∈ Set.Icc (M : ℝ) (N : ℝ), 0 < |iteratedDeriv 2 g x| := fun x hx ↦
    lt_of_lt_of_le (mul_pos hc1_2_pos (mul_pos hA (zpow_pos hB_pos _))) (hd2_bd x (hsub_Icc hx)).1
  have hd2_cont : ContinuousOn (iteratedDeriv 2 g) (Set.Icc (M : ℝ) (N : ℝ)) := fun x hx ↦
    (contDiffAt_iteratedDeriv_one (hscale.1 x (hsub_Icc hx)) 2).continuousAt.continuousWithinAt
  have hMN_lt : (M : ℝ) < (N : ℝ) := by exact_mod_cast (show M < N by omega)
  have hsign : (∀ x ∈ Set.Icc (M : ℝ) (N : ℝ), 0 < iteratedDeriv 2 g x) ∨
      (∀ x ∈ Set.Icc (M : ℝ) (N : ℝ), iteratedDeriv 2 g x < 0) := by
    by_cases hM_pos : 0 < iteratedDeriv 2 g (M : ℝ)
    · left
      intro x hx
      rcases eq_or_lt_of_le hx.1 with rfl | hx_gt
      · exact hM_pos
      · by_contra hle; push Not at hle
        rcases eq_or_lt_of_le hle with h0 | hneg
        · have := hd2_pos x hx; rw [h0, abs_zero] at this; linarith
        · obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hx_gt.le
            (hd2_cont.mono (Set.Icc_subset_Icc le_rfl hx.2)) ⟨hneg.le, hM_pos.le⟩
          have := hd2_pos z ⟨hz.1, hz.2.trans hx.2⟩; rw [hz0, abs_zero] at this; linarith
    · right
      have hM_neg : iteratedDeriv 2 g (M : ℝ) < 0 := by
        rcases lt_or_eq_of_le (not_lt.mp hM_pos) with hlt | h0
        · exact hlt
        · have := hd2_pos (M : ℝ) ⟨le_rfl, hMN_lt.le⟩; rw [h0, abs_zero] at this; linarith
      intro x hx
      rcases eq_or_lt_of_le hx.1 with rfl | hx_gt
      · exact hM_neg
      · by_contra hge; push Not at hge
        rcases eq_or_lt_of_le hge with h0 | hpos
        · have := hd2_pos x hx; rw [← h0, abs_zero] at this; linarith
        · obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc hx_gt.le
            (hd2_cont.mono (Set.Icc_subset_Icc le_rfl hx.2)) ⟨hM_neg.le, hpos.le⟩
          have := hd2_pos z ⟨hz.1, hz.2.trans hx.2⟩; rw [hz0, abs_zero] at this; linarith
  have hkl : ‖∑ n ∈ Finset.Ioc M N, CircleMethod.stdExp (g n)‖ ≤ 1 + (1 / c₁ 1) * A⁻¹ := by
    rcases hsign with hp | hneg
    · exact norm_sum_stdExp_le_kusmin_small_A_pos_d2 hB hA hA_small hscale hMN hsub_Icc hp
    · have hneg_scale : HasSmoothDerivScaleAt (-g) B h A c₁ c₂ :=
        ⟨fun x hx ↦ (hscale.1 x hx).neg, fun j hj ↦ by
          obtain ⟨hc1, hc2, hbd⟩ := hscale.2 j hj
          refine ⟨hc1, hc2, fun x hx ↦ ?_⟩
          rw [iteratedDeriv_neg, abs_neg]; exact hbd x hx⟩
      rw [show ‖∑ n ∈ Finset.Ioc M N, CircleMethod.stdExp (g n)‖ =
          ‖∑ n ∈ Finset.Ioc M N, CircleMethod.stdExp ((-g) n)‖ by
        rw [← norm_star, star_sum]; congr 1
        exact Finset.sum_congr rfl fun n _ ↦ CircleMethod.star_stdExp (g n)]
      exact norm_sum_stdExp_le_kusmin_small_A_pos_d2 hB hA hA_small hneg_scale hMN hsub_Icc
        fun x hx ↦ by
          rw [iteratedDeriv_neg]; linarith [hneg x hx]
  linarith

private lemma aProcess_offDiag_term {C_ih κ lam B h A : ℝ} {c₁ c₂ : ℕ → ℝ} {g : ℝ → ℝ}
    (hC_ih_pos : 0 < C_ih) (hB : 1 ≤ B) (hh1 : 1 ≤ h) (hhB : h ≤ B) (hA : 0 < A)
    (hscale : HasSmoothDerivScaleAt g B h A c₁ c₂)
    (h_ih : ∀ {B' h' A' : ℝ} {g' : ℝ → ℝ},
      1 ≤ B' → 1 ≤ h' → h' ≤ B' → 0 < A' →
        HasSmoothDerivScaleAt g' B' h' A' (fun j ↦ c₁ (j + 1)) (fun j ↦ c₂ (j + 1)) →
          ‖∑ n ∈ Finset.Ioc ⌊B'⌋₊ ⌊B' + h'⌋₊, CircleMethod.stdExp (g' n)‖ ≤
            C_ih * (A' ^ κ * B' ^ lam + A'⁻¹))
    {r : ℕ} (hr1 : 1 ≤ r) :
    ‖∑ m ∈ Finset.Ioc ⌊B⌋₊ (⌊B + h⌋₊ - r), CircleMethod.stdExp (g (m + r) - g m)‖ ≤
      C_ih * ((r : ℝ) ^ κ * (A ^ κ * B ^ (lam - κ)) + (B / A) * (r : ℝ)⁻¹) +
        if r = ⌊h⌋₊ then 1 else 0 := by
  have hB_pos : 0 < B := by linarith
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
  by_cases hhr : h - (r : ℝ) < 1
  · by_cases hr_eq : r = ⌊h⌋₊
    · rw [ite_eq_left hr_eq]
      have hcard1 : (Finset.Ioc ⌊B⌋₊ (⌊B + h⌋₊ - r)).card ≤ 1 := by
        rw [Nat.card_Ioc]
        by_contra hgt; push Not at hgt
        have h1 : (⌊B⌋₊ + 2 + r : ℝ) ≤ (⌊B + h⌋₊ : ℝ) := by
          exact_mod_cast (show ⌊B⌋₊ + 2 + r ≤ ⌊B + h⌋₊ by omega)
        have h2 : B < (⌊B⌋₊ + 1 : ℝ) := Nat.lt_floor_add_one B
        have h3 : (⌊B + h⌋₊ : ℝ) ≤ B + h := Nat.floor_le (by linarith)
        linarith
      have hnorm_le1 :
          ‖∑ m ∈ Finset.Ioc ⌊B⌋₊ (⌊B + h⌋₊ - r), CircleMethod.stdExp (g (m + r) - g m)‖ ≤ 1 := by
        calc ‖∑ m ∈ Finset.Ioc ⌊B⌋₊ (⌊B + h⌋₊ - r), CircleMethod.stdExp (g (m + r) - g m)‖
            ≤ ∑ m ∈ Finset.Ioc ⌊B⌋₊ (⌊B + h⌋₊ - r), ‖CircleMethod.stdExp (g (m + r) - g m)‖ :=
              norm_sum_le _ _
          _ = ((Finset.Ioc ⌊B⌋₊ (⌊B + h⌋₊ - r)).card : ℝ) := by simp [CircleMethod.norm_stdExp]
          _ ≤ 1 := by exact_mod_cast hcard1
      have hnonneg :
          0 ≤ C_ih * ((r : ℝ) ^ κ * (A ^ κ * B ^ (lam - κ)) + (B / A) * (r : ℝ)⁻¹) := by
        positivity
      linarith
    · have hr_gt : ⌊h⌋₊ < r := by
        have hle : (⌊h⌋₊ : ℝ) ≤ h := Nat.floor_le (by linarith)
        have : (⌊h⌋₊ : ℝ) < (r : ℝ) + 1 := by linarith
        have : ⌊h⌋₊ < r + 1 := by exact_mod_cast this
        omega
      have hempty : Finset.Ioc ⌊B⌋₊ (⌊B + h⌋₊ - r) = ∅ := by
        rw [Finset.Ioc_eq_empty_iff, not_lt]
        by_contra hlt; push Not at hlt
        have h1 : (⌊B⌋₊ + 1 + r : ℝ) ≤ (⌊B + h⌋₊ : ℝ) := by
          exact_mod_cast (show ⌊B⌋₊ + 1 + r ≤ ⌊B + h⌋₊ by omega)
        have h2 : B < (⌊B⌋₊ + 1 : ℝ) := Nat.lt_floor_add_one B
        have h3 : (⌊B + h⌋₊ : ℝ) ≤ B + h := Nat.floor_le (by linarith)
        have h4 : h < (⌊h⌋₊ + 1 : ℝ) := Nat.lt_floor_add_one h
        have h5 : ((⌊h⌋₊ + 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_gt
        push_cast at h5; linarith
      rw [hempty, Finset.sum_empty, norm_zero]
      split_ifs; positivity
  · push Not at hhr
    have hfl_eq : ⌊B + h⌋₊ - r = ⌊B + (h - (r : ℝ))⌋₊ := by
      rw [show B + (h - (r : ℝ)) = (B + h) - (r : ℝ) by ring, Nat.floor_sub_natCast]
    rw [hfl_eq]
    have hih_r := h_ih hB hhr (by linarith) (by positivity)
      (hscale.fwdDiff hB hA hr1 (by linarith))
    have hpow_eq : ((r : ℝ) * A / B) ^ κ * B ^ lam =
        (r : ℝ) ^ κ * (A ^ κ * B ^ (lam - κ)) := by
      rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow hr_pos.le hA.le, Real.inv_rpow hB_pos.le]
      calc (r : ℝ) ^ κ * A ^ κ * (B ^ κ)⁻¹ * B ^ lam
          = (r : ℝ) ^ κ * (A ^ κ * (B ^ (-κ) * B ^ lam)) := by
              rw [Real.rpow_neg hB_pos.le]; ring
        _ = (r : ℝ) ^ κ * (A ^ κ * B ^ (lam - κ)) := by
              rw [← Real.rpow_add hB_pos]; congr 3; ring
    have hinv_eq : ((r : ℝ) * A / B)⁻¹ = (B / A) * (r : ℝ)⁻¹ := by
      field_simp [hr_pos.ne', hA.ne', hB_pos.ne']
    rw [hpow_eq, hinv_eq] at hih_r
    have h0_le : 0 ≤ (if r = ⌊h⌋₊ then (1 : ℝ) else 0) := by split_ifs <;> norm_num
    linarith

private lemma sum_Ico_inv_le_one_add_log {H : ℕ} (hH : 1 ≤ H) :
    (∑ r ∈ Finset.Ico 1 H, (r : ℝ)⁻¹) ≤ 1 + Real.log (H : ℝ) := by
  have hIcc : ∀ n : ℕ, 1 ≤ n →
      (∑ r ∈ Finset.Icc 1 n, (r : ℝ)⁻¹) ≤ 1 + Real.log (n : ℝ) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      rw [Finset.sum_Icc_succ_top (by omega)]
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hlog := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
      rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at hlog
      have hdiff : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -((k + 1 : ℕ) : ℝ)⁻¹ := by
        push_cast; field_simp [hk1_pos.ne']; ring
      linarith
  exact (Finset.sum_le_sum_of_subset_of_nonneg Finset.Ico_subset_Icc_self
    fun _ _ _ ↦ by positivity).trans (hIcc H hH)

private lemma aProcess_huge_A_sq_bound {A B κ lam κ' lam' : ℝ}
    (hB : 1 ≤ B) (hA : 0 < A) (hκ_pos : 0 < κ)
    (hκ_step : 2 * κ' = κ / (1 + κ)) (hlam_step : 2 * lam' = (κ + lam + 1) / (1 + κ))
    (hA_huge : B ^ ((1 + κ - lam) / κ) ≤ A) :
    B ^ 2 ≤ (A ^ κ' * B ^ lam') ^ 2 := by
  have hB_pos : 0 < B := by linarith
  have hA_pow : B ^ (1 + κ - lam) ≤ A ^ κ := by
    calc B ^ (1 + κ - lam) = (B ^ ((1 + κ - lam) / κ)) ^ κ := by
          rw [← Real.rpow_mul hB_pos.le, div_mul_cancel₀ _ hκ_pos.ne']
      _ ≤ A ^ κ := Real.rpow_le_rpow (by positivity) hA_huge hκ_pos.le
  have hstep1 : B ^ (2 * (1 + κ)) ≤ (A ^ κ' * B ^ lam') ^ (2 * (1 + κ)) := by
    rw [Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hA.le, ← Real.rpow_mul hB_pos.le,
      show κ' * (2 * (1 + κ)) = (2 * κ') * (1 + κ) by ring,
      show lam' * (2 * (1 + κ)) = (2 * lam') * (1 + κ) by ring,
      hκ_step, hlam_step,
      div_mul_cancel₀ _ (by positivity), div_mul_cancel₀ _ (by positivity)]
    calc B ^ (2 * (1 + κ))
        = B ^ (1 + κ - lam) * B ^ (κ + lam + 1) := by
          rw [← Real.rpow_add hB_pos]; congr 2; ring
      _ ≤ A ^ κ * B ^ (κ + lam + 1) :=
          mul_le_mul_of_nonneg_right hA_pow (by positivity)
  have hexp2 : 2 * (1 + κ) * (1 / (1 + κ)) = (2 : ℝ) := by
    field_simp [show 1 + κ ≠ 0 by positivity]
  have hAB_nn : 0 ≤ A ^ κ' * B ^ lam' :=
    mul_nonneg (Real.rpow_nonneg hA.le κ') (Real.rpow_nonneg hB_pos.le lam')
  have hpow_B : (B ^ (2 * (1 + κ))) ^ (1 / (1 + κ)) = B ^ (2 : ℝ) := by
    rw [← Real.rpow_mul hB_pos.le, hexp2]
  have hpow_AB : ((A ^ κ' * B ^ lam') ^ (2 * (1 + κ))) ^ (1 / (1 + κ)) =
      (A ^ κ' * B ^ lam') ^ (2 : ℝ) := by
    rw [← Real.rpow_mul hAB_nn, hexp2]
  have hrpow_le : (B ^ (2 * (1 + κ))) ^ (1 / (1 + κ)) ≤
      ((A ^ κ' * B ^ lam') ^ (2 * (1 + κ))) ^ (1 / (1 + κ)) :=
    Real.rpow_le_rpow (Real.rpow_nonneg hB_pos.le (2 * (1 + κ))) hstep1
      (div_nonneg zero_le_one (by linarith))
  rw [hpow_B, hpow_AB] at hrpow_le
  rwa [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast, Real.rpow_natCast] at hrpow_le

private lemma norm_sum_stdExp_le_aProcess_medium_A
    {C_ih κ lam κ' lam' K_A M_log C_tot B h A : ℝ} {c₁ c₂ : ℕ → ℝ} {g : ℝ → ℝ}
    (hC_ih_pos : 0 < C_ih) (hB : 1 ≤ B) (hh1 : 1 ≤ h) (hhB : h ≤ B) (hA : 0 < A)
    (hscale : HasSmoothDerivScaleAt g B h A c₁ c₂)
    (h_ih : ∀ {B' h' A' : ℝ} {g' : ℝ → ℝ},
      1 ≤ B' → 1 ≤ h' → h' ≤ B' → 0 < A' →
        HasSmoothDerivScaleAt g' B' h' A' (fun j ↦ c₁ (j + 1)) (fun j ↦ c₂ (j + 1)) →
          ‖∑ n ∈ Finset.Ioc ⌊B'⌋₊ ⌊B' + h'⌋₊, CircleMethod.stdExp (g' n)‖ ≤
            C_ih * (A' ^ κ * B' ^ lam + A'⁻¹))
    (hκ_pos : 0 < κ) (hlam_half : 1 / 2 ≤ lam) (_hlam_le1 : lam ≤ 1)
    (hκ_step : 2 * κ' = κ / (1 + κ)) (hlam_step : 2 * lam' = (κ + lam + 1) / (1 + κ))
    (hKA_ge1 : 1 ≤ K_A) (hA_inv_le : A⁻¹ ≤ K_A)
    (hM_log_def : M_log = 2 * (1 + Real.log K_A) + 1)
    (hC_tot_ge_half :
      ((18 * c₂ 2 + 112 * c₂ 1) / Real.sqrt (c₁ 2) + 1 / c₁ 1 + 3) *
        max ((M_log * (2 * Real.sqrt 2)) ^ (1 / (2 * (1 + κ)))) 1 ≤ C_tot)
    (hC_tot_ge_sq : (4 + K_A) * (4 * C_ih + 4) + 1 ≤ C_tot)
    (hA_huge : A < B ^ ((1 + κ - lam) / κ)) :
    ‖∑ n ∈ Finset.Ioc ⌊B⌋₊ ⌊B + h⌋₊, CircleMethod.stdExp (g n)‖ ≤
      C_tot * (A ^ κ' * B ^ lam' + A⁻¹) := by
  have hB_pos : 0 < B := by linarith
  obtain ⟨hc1_1_pos, hc1_le_c2_1, _⟩ := hscale.2 1 le_rfl
  obtain ⟨hc1_2_pos, hc1_le_c2_2, _⟩ := hscale.2 2 (by decide)
  have hc2_1_pos : 0 < c₂ 1 := lt_of_lt_of_le hc1_1_pos hc1_le_c2_1
  have hc2_2_pos : 0 < c₂ 2 := lt_of_lt_of_le hc1_2_pos hc1_le_c2_2
  have hM_log_pos : 0 < M_log := by
    rw [hM_log_def]; have : 0 ≤ Real.log K_A := Real.log_nonneg hKA_ge1; linarith
  by_cases hA_log : A ≤ M_log * Real.log (2 * B)
  · have hhalf := CircleMethod.norm_sum_stdExp_le_half_half_of_hasSmoothDerivScale
      hB hh1 hhB hA hscale.hasSmoothDerivScale
    let C₀ := (18 * c₂ 2 + 112 * c₂ 1) / Real.sqrt (c₁ 2) + 1 / c₁ 1 + 3
    have hC₀_pos : 0 < C₀ := by dsimp [C₀]; positivity
    have hlog2B : Real.log (2 * B) ≤ 2 * Real.sqrt 2 * B ^ (1 / 2 : ℝ) := by
      have h1 : Real.log ((2 * B) ^ (1 / 2 : ℝ)) ≤ (2 * B) ^ (1 / 2 : ℝ) :=
        (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (by linarith) _)).trans (by linarith)
      rw [Real.log_rpow (by linarith), Real.mul_rpow zero_le_two hB_pos.le,
        ← Real.sqrt_eq_rpow 2] at h1
      linarith
    have hA_le_Bhalf : A ≤ (M_log * (2 * Real.sqrt 2)) * B ^ (1 / 2 : ℝ) := by
      calc A ≤ M_log * Real.log (2 * B) := hA_log
        _ ≤ M_log * (2 * Real.sqrt 2 * B ^ (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog2B hM_log_pos.le
        _ = (M_log * (2 * Real.sqrt 2)) * B ^ (1 / 2 : ℝ) := by ring
    have hexp_pos : 0 < 1 / (2 * (1 + κ)) := by positivity
    have hA_rpow : A ^ (1 / (2 * (1 + κ))) ≤
        (M_log * (2 * Real.sqrt 2)) ^ (1 / (2 * (1 + κ))) * B ^ (1 / (4 * (1 + κ))) := by
      calc A ^ (1 / (2 * (1 + κ)))
          ≤ ((M_log * (2 * Real.sqrt 2)) * B ^ (1 / 2 : ℝ)) ^ (1 / (2 * (1 + κ))) :=
            Real.rpow_le_rpow hA.le hA_le_Bhalf hexp_pos.le
        _ = (M_log * (2 * Real.sqrt 2)) ^ (1 / (2 * (1 + κ))) *
              (B ^ (1 / 2 : ℝ)) ^ (1 / (2 * (1 + κ))) :=
            Real.mul_rpow (by positivity) (by positivity)
        _ = (M_log * (2 * Real.sqrt 2)) ^ (1 / (2 * (1 + κ))) * B ^ (1 / (4 * (1 + κ))) := by
            rw [← Real.rpow_mul hB_pos.le]; congr 2
            field_simp [show 1 + κ ≠ 0 by positivity]; ring
    have hlam_diff : 1 / (4 * (1 + κ)) ≤ lam' - 1 / 2 := by
      have hlam'_eq : lam' = (κ + lam + 1) / (2 * (1 + κ)) := by
        linarith [hlam_step, show 2 * ((κ + lam + 1) / (2 * (1 + κ))) = (κ + lam + 1) / (1 + κ) by
          field_simp [show 1 + κ ≠ 0 by positivity]]
      rw [hlam'_eq, show (κ + lam + 1) / (2 * (1 + κ)) - 1 / 2 = lam / (2 * (1 + κ)) by
        field_simp [show 1 + κ ≠ 0 by positivity]; ring]
      rw [show 1 / (4 * (1 + κ)) = (1 / 2) / (2 * (1 + κ)) by
        field_simp [show 1 + κ ≠ 0 by positivity]; ring]
      exact div_le_div_of_nonneg_right hlam_half (by positivity)
    have hB_rpow : B ^ (1 / (4 * (1 + κ))) ≤ B ^ (lam' - 1 / 2) :=
      Real.rpow_le_rpow_of_exponent_le hB hlam_diff
    have hAB_half : A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ) ≤
        max ((M_log * (2 * Real.sqrt 2)) ^ (1 / (2 * (1 + κ)))) 1 * (A ^ κ' * B ^ lam') := by
      have hκ'_id : κ' + 1 / (2 * (1 + κ)) = 1 / 2 := by
        have : κ' = κ / (2 * (1 + κ)) := by
          linarith [hκ_step, show 2 * (κ / (2 * (1 + κ))) = κ / (1 + κ) by
            field_simp [show 1 + κ ≠ 0 by positivity]]
        rw [this]; field_simp [show 1 + κ ≠ 0 by positivity]; ring
      have hA_split : A ^ (1 / 2 : ℝ) = A ^ κ' * A ^ (1 / (2 * (1 + κ))) := by
        rw [← Real.rpow_add hA, hκ'_id]
      have hB_split : B ^ (1 / 2 : ℝ) * B ^ (lam' - 1 / 2) = B ^ lam' := by
        rw [← Real.rpow_add hB_pos]; congr 1; ring
      calc A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ)
          = (A ^ κ' * A ^ (1 / (2 * (1 + κ)))) * B ^ (1 / 2 : ℝ) := by rw [hA_split]
        _ ≤ (A ^ κ' * ((M_log * (2 * Real.sqrt 2)) ^ (1 / (2 * (1 + κ))) *
              B ^ (lam' - 1 / 2))) * B ^ (1 / 2 : ℝ) := by
            have h1 : A ^ (1 / (2 * (1 + κ))) ≤
                (M_log * (2 * Real.sqrt 2)) ^ (1 / (2 * (1 + κ))) * B ^ (lam' - 1 / 2) :=
              hA_rpow.trans (mul_le_mul_of_nonneg_left hB_rpow (by positivity))
            gcongr
        _ = (M_log * (2 * Real.sqrt 2)) ^ (1 / (2 * (1 + κ))) *
              (A ^ κ' * (B ^ (1 / 2 : ℝ) * B ^ (lam' - 1 / 2))) := by ring
        _ = (M_log * (2 * Real.sqrt 2)) ^ (1 / (2 * (1 + κ))) * (A ^ κ' * B ^ lam') := by
            rw [hB_split]
        _ ≤ max ((M_log * (2 * Real.sqrt 2)) ^ (1 / (2 * (1 + κ)))) 1 * (A ^ κ' * B ^ lam') := by
            gcongr; exact le_max_left _ _
    let K := max ((M_log * (2 * Real.sqrt 2)) ^ (1 / (2 * (1 + κ)))) 1
    have hK_ge1 : 1 ≤ K := le_max_right _ _
    calc ‖∑ n ∈ Finset.Ioc ⌊B⌋₊ ⌊B + h⌋₊, CircleMethod.stdExp (g n)‖
        ≤ C₀ * (A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ) + A⁻¹) := hhalf
      _ ≤ C₀ * (K * (A ^ κ' * B ^ lam') + K * A⁻¹) := by
          gcongr
          exact le_mul_of_one_le_left (inv_nonneg.mpr hA.le) hK_ge1
      _ = (C₀ * K) * (A ^ κ' * B ^ lam' + A⁻¹) := by ring
      _ ≤ C_tot * (A ^ κ' * B ^ lam' + A⁻¹) :=
          mul_le_mul_of_nonneg_right hC_tot_ge_half (by positivity)
  push Not at hA_log
  have h2lam'_ge1 : 1 ≤ 2 * lam' := by
    rw [hlam_step, one_le_div (by positivity)]; linarith
  have h2κ'_le1 : 2 * κ' ≤ 1 := by
    rw [hκ_step, div_le_one (by positivity)]; linarith
  set M₁ : ℕ := ⌊B⌋₊
  set M₂ : ℕ := ⌊B + h⌋₊
  have hM_diff_le : ((M₂ - M₁ : ℕ) : ℝ) ≤ 2 * B := by
    have hM₂_le : (M₂ : ℝ) ≤ B + h := Nat.floor_le (by linarith)
    have hsub : ((M₂ - M₁ : ℕ) : ℝ) ≤ (M₂ : ℝ) := by exact_mod_cast Nat.sub_le M₂ M₁
    linarith
  have h1_le_KA_A : 1 ≤ K_A * A ^ (2 * κ') := by
    have hKA_inv_le : K_A⁻¹ ≤ A := (inv_le_comm₀ (by positivity) hA).mpr hA_inv_le
    have h2κ'_nn : 0 ≤ 2 * κ' := by rw [hκ_step]; positivity
    have h1 : 1 ≤ (K_A * A) ^ (2 * κ') :=
      Real.one_le_rpow ((inv_le_iff_one_le_mul₀' (by positivity)).mp hKA_inv_le) h2κ'_nn
    rw [Real.mul_rpow (by positivity) hA.le] at h1
    have hKA_pow : K_A ^ (2 * κ') ≤ K_A := by
      calc K_A ^ (2 * κ') ≤ K_A ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hKA_ge1 h2κ'_le1
        _ = K_A := Real.rpow_one K_A
    exact h1.trans (mul_le_mul_of_nonneg_right hKA_pow (by positivity))
  obtain ⟨T, hT_def⟩ : ∃ T : ℝ, T = (B ^ (1 + κ - lam) * A ^ (-κ)) ^ (1 / (1 + κ)) := ⟨_, rfl⟩
  have hT_pos : 0 < T := by rw [hT_def]; positivity
  have hT_gt1 : 1 < T := by
    rw [hT_def]
    refine Real.one_lt_rpow ?_ (by positivity)
    have hA_lt : A ^ κ < B ^ (1 + κ - lam) := by
      calc A ^ κ < (B ^ ((1 + κ - lam) / κ)) ^ κ :=
            Real.rpow_lt_rpow hA.le hA_huge hκ_pos
        _ = B ^ (1 + κ - lam) := by
            rw [← Real.rpow_mul hB_pos.le, div_mul_cancel₀ _ hκ_pos.ne']
    rw [Real.rpow_neg hA.le, ← div_eq_mul_inv, one_lt_div (by positivity)]
    exact hA_lt
  have hT_le_KAB : T ≤ K_A * B := by
    rw [hT_def, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hB_pos.le, ← Real.rpow_mul hA.le]
    have hB_exp_le1 : (1 + κ - lam) * (1 / (1 + κ)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]; linarith
    have hB_part : B ^ ((1 + κ - lam) * (1 / (1 + κ))) ≤ B :=
      (Real.rpow_le_rpow_of_exponent_le hB hB_exp_le1).trans_eq (Real.rpow_one B)
    have hA_part : A ^ (-κ * (1 / (1 + κ))) ≤ K_A := by
      have h2κ'_nn : 0 ≤ 2 * κ' := by rw [hκ_step]; positivity
      rw [show -κ * (1 / (1 + κ)) = -(2 * κ') by rw [hκ_step]; ring,
        Real.rpow_neg hA.le, ← Real.inv_rpow hA.le]
      calc (A⁻¹) ^ (2 * κ') ≤ K_A ^ (2 * κ') :=
            Real.rpow_le_rpow (by positivity) hA_inv_le h2κ'_nn
        _ ≤ K_A ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hKA_ge1 h2κ'_le1
        _ = K_A := Real.rpow_one K_A
    calc B ^ ((1 + κ - lam) * (1 / (1 + κ))) * A ^ (-κ * (1 / (1 + κ)))
        ≤ B * K_A := mul_le_mul hB_part hA_part (by positivity) hB_pos.le
      _ = K_A * B := mul_comm _ _
  have hT_pow : T ^ (1 + κ) = B ^ (1 + κ - lam) * A ^ (-κ) := by
    rw [hT_def, ← Real.rpow_mul (by positivity), one_div_mul_cancel (by positivity), Real.rpow_one]
  have hB2_div_T : B ^ 2 / T = A ^ (2 * κ') * B ^ (2 * lam') := by
    have hT_inv : T⁻¹ = B ^ (-((1 + κ - lam) / (1 + κ))) * A ^ (κ / (1 + κ)) := by
      rw [hT_def, ← Real.rpow_neg_one, ← Real.rpow_mul (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul hB_pos.le, ← Real.rpow_mul hA.le]
      congr 2 <;> ring
    rw [div_eq_mul_inv, hT_inv, ← Real.rpow_natCast B 2, Nat.cast_ofNat, hκ_step, hlam_step]
    calc B ^ (2 : ℝ) * (B ^ (-((1 + κ - lam) / (1 + κ))) * A ^ (κ / (1 + κ)))
        = A ^ (κ / (1 + κ)) * (B ^ (2 : ℝ) * B ^ (-((1 + κ - lam) / (1 + κ)))) := by ring
      _ = A ^ (κ / (1 + κ)) * B ^ ((κ + lam + 1) / (1 + κ)) := by
          rw [← Real.rpow_add hB_pos]
          congr 2; field_simp [show 1 + κ ≠ 0 by positivity]; ring
  set H : ℕ := ⌊T⌋₊
  have hH_ge1 : 1 ≤ H := Nat.le_floor (by exact_mod_cast hT_gt1.le)
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH_ge1
  have hH_le_T : (H : ℝ) ≤ T := Nat.floor_le (by positivity)
  have hT_lt_2H : T < 2 * (H : ℝ) := by
    have hH_real1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH_ge1
    have : T < (H : ℝ) + 1 := Nat.lt_floor_add_one T
    linarith
  have hw := CircleMethod.norm_sum_Ioc_nat_sq_le_weylVanDerCorput
    (M₁ := M₁) (M₂ := M₂) (ξ := fun m ↦ CircleMethod.stdExp (g m)) hH_ge1
  simp only [Nat.cast_add] at hw
  have hratio_le : (((M₂ - M₁ : ℕ) : ℝ) + (H : ℝ)) / (H : ℝ) ≤ 4 * B / T + 1 := by
    rw [add_div, div_self hH_pos.ne', add_le_add_iff_right]
    calc ((M₂ - M₁ : ℕ) : ℝ) / (H : ℝ) ≤ (2 * B) / (H : ℝ) :=
          div_le_div_of_nonneg_right hM_diff_le hH_pos.le
      _ ≤ (4 * B) / T := by
          rw [div_le_div_iff₀ hH_pos hT_pos]
          calc (2 * B) * T ≤ (2 * B) * (2 * (H : ℝ)) :=
                mul_le_mul_of_nonneg_left hT_lt_2H.le (by positivity)
            _ = (4 * B) * (H : ℝ) := by ring
  have hB_le_KA : B ≤ K_A * (A ^ (2 * κ') * B ^ (2 * lam')) := by
    have hB_pow : B ≤ B ^ (2 * lam') :=
      (Real.rpow_one B).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hB h2lam'_ge1)
    calc B = 1 * B := (one_mul B).symm
      _ ≤ (K_A * A ^ (2 * κ')) * B ^ (2 * lam') :=
          mul_le_mul h1_le_KA_A hB_pow hB_pos.le (by positivity)
      _ = K_A * (A ^ (2 * κ') * B ^ (2 * lam')) := by ring
  have hoff_term : ∀ r ∈ Finset.Ico 1 H,
      ‖∑ m ∈ Finset.Ioc M₁ (M₂ - r), CircleMethod.stdExp (g (m + r) - g m)‖ ≤
        C_ih * ((r : ℝ) ^ κ * (A ^ κ * B ^ (lam - κ)) + (B / A) * (r : ℝ)⁻¹) +
          if r = ⌊h⌋₊ then 1 else 0 := fun r hr ↦
    aProcess_offDiag_term hC_ih_pos hB hh1 hhB hA hscale h_ih (Finset.mem_Ico.mp hr).1
  have hoff_sum1 : (∑ r ∈ Finset.Ico 1 H, (r : ℝ) ^ κ) ≤ B ^ (1 + κ - lam) * A ^ (-κ) := by
    calc (∑ r ∈ Finset.Ico 1 H, (r : ℝ) ^ κ)
        ≤ ∑ _r ∈ Finset.Ico 1 H, T ^ κ := Finset.sum_le_sum fun r hr ↦ by
          rw [Finset.mem_Ico] at hr
          exact Real.rpow_le_rpow (Nat.cast_nonneg r)
            ((Nat.cast_le.mpr hr.2.le).trans hH_le_T) hκ_pos.le
      _ = ((H - 1 : ℕ) : ℝ) * T ^ κ := by simp [Nat.card_Ico]
      _ ≤ T * T ^ κ := by
          have : ((H - 1 : ℕ) : ℝ) ≤ T :=
            (Nat.cast_le.mpr (Nat.sub_le H 1)).trans hH_le_T
          gcongr
      _ = T ^ (1 : ℝ) * T ^ κ := by rw [Real.rpow_one]
      _ = T ^ (1 + κ) := (Real.rpow_add hT_pos 1 κ).symm
      _ = B ^ (1 + κ - lam) * A ^ (-κ) := hT_pow
  have hoff_sum2_le_A : (∑ r ∈ Finset.Ico 1 H, (r : ℝ)⁻¹) ≤ A := by
    have hlog_KAB : 1 + Real.log (K_A * B) ≤ M_log * Real.log (2 * B) := by
      rw [Real.log_mul (by positivity) hB_pos.ne', hM_log_def]
      have hlogB_le : Real.log B ≤ Real.log (2 * B) := Real.log_le_log hB_pos (by linarith)
      have h1_le_log2B : 1 ≤ 2 * Real.log (2 * B) := by
        have := Real.log_two_gt_d9
        have : Real.log 2 ≤ Real.log (2 * B) := Real.log_le_log two_pos (by linarith)
        linarith
      have h0_le : 0 ≤ 1 + Real.log K_A := by linarith [Real.log_nonneg hKA_ge1]
      nlinarith
    calc (∑ r ∈ Finset.Ico 1 H, (r : ℝ)⁻¹)
        ≤ 1 + Real.log (H : ℝ) := sum_Ico_inv_le_one_add_log hH_ge1
      _ ≤ 1 + Real.log (K_A * B) := by
          gcongr; exact hH_le_T.trans hT_le_KAB
      _ ≤ M_log * Real.log (2 * B) := hlog_KAB
      _ ≤ A := hA_log.le
  have hdiag : (∑ m ∈ Finset.Ioc M₁ M₂, ‖CircleMethod.stdExp (g m)‖ ^ 2) ≤ 2 * B := by
    calc (∑ m ∈ Finset.Ioc M₁ M₂, ‖CircleMethod.stdExp (g m)‖ ^ 2)
        = ((M₂ - M₁ : ℕ) : ℝ) := by simp [CircleMethod.norm_stdExp, Nat.card_Ioc]
      _ ≤ 2 * B := hM_diff_le
  have hoff_total :
      (∑ r ∈ Finset.Ico 1 H,
        ‖∑ m ∈ Finset.Ioc M₁ (M₂ - r), CircleMethod.stdExp (g (m + r) - g m)‖) ≤
        (2 * C_ih + 1) * B := by
    have hsum_ite1 : (∑ r ∈ Finset.Ico 1 H, if r = ⌊h⌋₊ then (1 : ℝ) else 0) ≤ B := by
      have h1 : (∑ r ∈ Finset.Ico 1 H, if r = ⌊h⌋₊ then (1 : ℝ) else 0) ≤ 1 := by
        rw [Finset.sum_ite_eq']; split_ifs <;> norm_num
      exact h1.trans hB
    have hA_cancel : A ^ (-κ) * A ^ κ = 1 := by
      rw [← Real.rpow_add hA, neg_add_cancel, Real.rpow_zero]
    have hB_comb : B ^ (1 + κ - lam) * B ^ (lam - κ) = B := by
      rw [← Real.rpow_add hB_pos, show 1 + κ - lam + (lam - κ) = 1 by ring, Real.rpow_one]
    calc (∑ r ∈ Finset.Ico 1 H,
          ‖∑ m ∈ Finset.Ioc M₁ (M₂ - r), CircleMethod.stdExp (g (m + r) - g m)‖)
        ≤ ∑ r ∈ Finset.Ico 1 H,
            (C_ih * ((r : ℝ) ^ κ * (A ^ κ * B ^ (lam - κ)) + (B / A) * (r : ℝ)⁻¹) +
              if r = ⌊h⌋₊ then 1 else 0) :=
          Finset.sum_le_sum hoff_term
      _ = C_ih * ((∑ r ∈ Finset.Ico 1 H, (r : ℝ) ^ κ) * (A ^ κ * B ^ (lam - κ)) +
            (B / A) * (∑ r ∈ Finset.Ico 1 H, (r : ℝ)⁻¹)) +
            (∑ r ∈ Finset.Ico 1 H, if r = ⌊h⌋₊ then (1 : ℝ) else 0) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
            ← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ C_ih * ((B ^ (1 + κ - lam) * A ^ (-κ)) * (A ^ κ * B ^ (lam - κ)) +
            (B / A) * A) + B := by gcongr
      _ = (2 * C_ih + 1) * B := by
          have hBA : (B / A) * A = B := div_mul_cancel₀ B hA.ne'
          calc C_ih * (B ^ (1 + κ - lam) * A ^ (-κ) * (A ^ κ * B ^ (lam - κ)) +
                B / A * A) + B
              = C_ih * ((B ^ (1 + κ - lam) * B ^ (lam - κ)) * (A ^ (-κ) * A ^ κ) +
                  B / A * A) + B := by ring
            _ = (2 * C_ih + 1) * B := by rw [hB_comb, hA_cancel, hBA]; ring
  let Y : ℝ := (A ^ κ' * B ^ lam') ^ 2
  have hY_eq : Y = A ^ (2 * κ') * B ^ (2 * lam') := by
    dsimp [Y]
    rw [mul_pow, ← Real.rpow_natCast (_ ^ κ') 2, ← Real.rpow_natCast (_ ^ lam') 2,
      ← Real.rpow_mul hA.le, ← Real.rpow_mul hB_pos.le, Nat.cast_ofNat]
    congr 2 <;> ring
  have hoff_re_le :
      (∑ r ∈ Finset.Ico 1 H, (1 - (r : ℝ) / (H : ℝ)) *
        (∑ m ∈ Finset.Ioc M₁ (M₂ - r),
          CircleMethod.stdExp (g (m + r)) * star (CircleMethod.stdExp (g m))).re) ≤
      ∑ r ∈ Finset.Ico 1 H,
        ‖∑ m ∈ Finset.Ioc M₁ (M₂ - r), CircleMethod.stdExp (g (m + r) - g m)‖ := by
    refine Finset.sum_le_sum fun r hr ↦ ?_
    rw [Finset.mem_Ico] at hr
    have hr_le : (r : ℝ) ≤ (H : ℝ) := Nat.cast_le.mpr hr.2.le
    have hwt_nn : 0 ≤ 1 - (r : ℝ) / (H : ℝ) := sub_nonneg.mpr ((div_le_one hH_pos).mpr hr_le)
    have hwt_le1 : 1 - (r : ℝ) / (H : ℝ) ≤ 1 := sub_le_self 1 (by positivity)
    have hre_le :
        (∑ m ∈ Finset.Ioc M₁ (M₂ - r),
          CircleMethod.stdExp (g (m + r)) * star (CircleMethod.stdExp (g m))).re ≤
        ‖∑ m ∈ Finset.Ioc M₁ (M₂ - r), CircleMethod.stdExp (g (m + r) - g m)‖ := by
      have hsum_eq :
          ∑ m ∈ Finset.Ioc M₁ (M₂ - r),
            CircleMethod.stdExp (g (m + r)) * star (CircleMethod.stdExp (g m)) =
          ∑ m ∈ Finset.Ioc M₁ (M₂ - r), CircleMethod.stdExp (g (m + r) - g m) :=
        Finset.sum_congr rfl fun m _ ↦ by
          rw [CircleMethod.star_stdExp, ← CircleMethod.stdExp_add, ← sub_eq_add_neg]
      rw [hsum_eq]
      exact Complex.re_le_norm _
    calc (1 - (r : ℝ) / (H : ℝ)) *
          (∑ m ∈ Finset.Ioc M₁ (M₂ - r),
            CircleMethod.stdExp (g (m + r)) * star (CircleMethod.stdExp (g m))).re
        ≤ (1 - (r : ℝ) / (H : ℝ)) *
            ‖∑ m ∈ Finset.Ioc M₁ (M₂ - r), CircleMethod.stdExp (g (m + r) - g m)‖ :=
          mul_le_mul_of_nonneg_left hre_le hwt_nn
      _ ≤ 1 * ‖∑ m ∈ Finset.Ioc M₁ (M₂ - r), CircleMethod.stdExp (g (m + r) - g m)‖ :=
          mul_le_mul_of_nonneg_right hwt_le1 (norm_nonneg _)
      _ = ‖∑ m ∈ Finset.Ioc M₁ (M₂ - r), CircleMethod.stdExp (g (m + r) - g m)‖ := one_mul _
  have hw_factored : ‖∑ m ∈ Finset.Ioc M₁ M₂, CircleMethod.stdExp (g m)‖ ^ 2 ≤
      (((M₂ - M₁ : ℕ) + H : ℝ) / (H : ℝ)) *
        (∑ m ∈ Finset.Ioc M₁ M₂, ‖CircleMethod.stdExp (g m)‖ ^ 2 +
          2 * ∑ r ∈ Finset.Ico 1 H,
            ‖∑ m ∈ Finset.Ioc M₁ (M₂ - r), CircleMethod.stdExp (g (m + r) - g m)‖) := by
    have hcoeff_nn : 0 ≤ 2 * ((M₂ - M₁ : ℕ) + H : ℝ) / (H : ℝ) := by positivity
    calc ‖∑ m ∈ Finset.Ioc M₁ M₂, CircleMethod.stdExp (g m)‖ ^ 2
        ≤ (((M₂ - M₁ : ℕ) + H : ℝ) / (H : ℝ)) *
            ∑ m ∈ Finset.Ioc M₁ M₂, ‖CircleMethod.stdExp (g m)‖ ^ 2 +
            (2 * ((M₂ - M₁ : ℕ) + H : ℝ) / (H : ℝ)) *
              ∑ r ∈ Finset.Ico 1 H, (1 - (r : ℝ) / (H : ℝ)) *
                (∑ m ∈ Finset.Ioc M₁ (M₂ - r),
                  CircleMethod.stdExp (g (m + r)) * star (CircleMethod.stdExp (g m))).re := hw
      _ ≤ (((M₂ - M₁ : ℕ) + H : ℝ) / (H : ℝ)) *
            ∑ m ∈ Finset.Ioc M₁ M₂, ‖CircleMethod.stdExp (g m)‖ ^ 2 +
            (2 * ((M₂ - M₁ : ℕ) + H : ℝ) / (H : ℝ)) *
              ∑ r ∈ Finset.Ico 1 H,
                ‖∑ m ∈ Finset.Ioc M₁ (M₂ - r), CircleMethod.stdExp (g (m + r) - g m)‖ :=
          add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hoff_re_le hcoeff_nn)
      _ = (((M₂ - M₁ : ℕ) + H : ℝ) / (H : ℝ)) *
            (∑ m ∈ Finset.Ioc M₁ M₂, ‖CircleMethod.stdExp (g m)‖ ^ 2 +
              2 * ∑ r ∈ Finset.Ico 1 H,
                ‖∑ m ∈ Finset.Ioc M₁ (M₂ - r), CircleMethod.stdExp (g (m + r) - g m)‖) := by ring
  have hmain_sq : ‖∑ m ∈ Finset.Ioc M₁ M₂, CircleMethod.stdExp (g m)‖ ^ 2 ≤
      ((4 + K_A) * (4 * C_ih + 4)) * Y := by
    have hinner : (∑ m ∈ Finset.Ioc M₁ M₂, ‖CircleMethod.stdExp (g m)‖ ^ 2 +
          2 * ∑ r ∈ Finset.Ico 1 H,
            ‖∑ m ∈ Finset.Ioc M₁ (M₂ - r), CircleMethod.stdExp (g (m + r) - g m)‖) ≤
        (4 * C_ih + 4) * B := by
      linarith [hdiag, hoff_total]
    calc ‖∑ m ∈ Finset.Ioc M₁ M₂, CircleMethod.stdExp (g m)‖ ^ 2
        ≤ (4 * B / T + 1) * ((4 * C_ih + 4) * B) :=
          hw_factored.trans (mul_le_mul hratio_le hinner (by positivity) (by positivity))
      _ = (4 * (B ^ 2 / T) + B) * (4 * C_ih + 4) := by ring
      _ ≤ (4 * Y + K_A * Y) * (4 * C_ih + 4) := by
          rw [← hY_eq] at hB_le_KA
          rw [hB2_div_T, ← hY_eq]
          gcongr
      _ = ((4 + K_A) * (4 * C_ih + 4)) * Y := by ring
  have hcoeff_ge1 : (1 : ℝ) ≤ (4 + K_A) * (4 * C_ih + 4) :=
    one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  have hCtot_ge1 : 1 ≤ C_tot := hcoeff_ge1.trans (by linarith)
  have hsq_coeff : (4 + K_A) * (4 * C_ih + 4) ≤ C_tot ^ 2 := by
    calc (4 + K_A) * (4 * C_ih + 4) ≤ C_tot := by linarith
      _ ≤ C_tot * C_tot := le_mul_of_one_le_left (by positivity) hCtot_ge1
      _ = C_tot ^ 2 := (sq C_tot).symm
  have hY_sum : Y ≤ (A ^ κ' * B ^ lam' + A⁻¹) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith [inv_nonneg.mpr hA.le]) 2
  have hsq_final : ‖∑ n ∈ Finset.Ioc M₁ M₂, CircleMethod.stdExp (g n)‖ ^ 2 ≤
      (C_tot * (A ^ κ' * B ^ lam' + A⁻¹)) ^ 2 := by
    calc ‖∑ n ∈ Finset.Ioc M₁ M₂, CircleMethod.stdExp (g n)‖ ^ 2
        ≤ ((4 + K_A) * (4 * C_ih + 4)) * Y := hmain_sq
      _ ≤ C_tot ^ 2 * (A ^ κ' * B ^ lam' + A⁻¹) ^ 2 :=
          mul_le_mul hsq_coeff hY_sum (by positivity) (sq_nonneg C_tot)
      _ = (C_tot * (A ^ κ' * B ^ lam' + A⁻¹)) ^ 2 := (mul_pow _ _ 2).symm
  exact (abs_le_of_sq_le_sq' hsq_final (mul_nonneg (by positivity) (by positivity))).2

/-- Derivative-scale exponent pair predicate on `HasSmoothDerivScaleAt`:
$(\kappa, \lambda) \in [0, 1/2] \times [1/2, 1]$ satisfies `IsDerivScaleExponentPair κ lam` if
for every positive lower/upper derivative-scale sequence $(c_1, c_2)$ with $0 < c_1(j) \le c_2(j)$
for all $j \ge 1$, there exists $C > 0$ such that for all $B \ge 1$, $1 \le h \le B$, $A > 0$,
and $g$ satisfying `HasSmoothDerivScaleAt g B h A c₁ c₂`,
$$\Bigl|\sum_{\lfloor B \rfloor < n \le \lfloor B + h \rfloor} e(g(n))\Bigr| \le
  C\bigl(A^\kappa B^\lambda + A^{-1}\bigr).$$ -/
@[expose]
def IsDerivScaleExponentPair (κ lam : ℝ) : Prop :=
  0 ≤ κ ∧ κ ≤ 1 / 2 ∧ 1 / 2 ≤ lam ∧ lam ≤ 1 ∧
    ∀ c₁ c₂ : ℕ → ℝ, (∀ j : ℕ, 1 ≤ j → 0 < c₁ j ∧ c₁ j ≤ c₂ j) →
      ∃ C : ℝ, 0 < C ∧ ∀ {B h A : ℝ} {g : ℝ → ℝ},
        1 ≤ B → 1 ≤ h → h ≤ B → 0 < A → HasSmoothDerivScaleAt g B h A c₁ c₂ →
          ‖∑ n ∈ Finset.Ioc ⌊B⌋₊ ⌊B + h⌋₊, CircleMethod.stdExp (g n)‖ ≤
            C * (A ^ κ * B ^ lam + A⁻¹)

/-- Trivial derivative-scale exponent pair $(0, 1)$. -/
theorem isDerivScaleExponentPair_zero_one : IsDerivScaleExponentPair 0 1 := by
  refine ⟨le_rfl, by norm_num, by norm_num, le_rfl, fun c₁ c₂ _ ↦ ⟨2, two_pos, ?_⟩⟩
  intro B h A g hB hh1 hhB hA _
  have hcard : ((Finset.Ioc ⌊B⌋₊ ⌊B + h⌋₊).card : ℝ) ≤ 2 * B := by
    rw [Nat.card_Ioc]
    have h1 : (⌊B + h⌋₊ : ℝ) ≤ B + h := Nat.floor_le (by linarith)
    have h2 : B < (⌊B⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one B
    rw [Nat.cast_sub (Nat.floor_mono (by linarith))]
    linarith
  calc ‖∑ n ∈ Finset.Ioc ⌊B⌋₊ ⌊B + h⌋₊, CircleMethod.stdExp (g n)‖
      ≤ ∑ _n ∈ Finset.Ioc ⌊B⌋₊ ⌊B + h⌋₊, 1 := by
        simpa [CircleMethod.norm_stdExp] using
          norm_sum_le (Finset.Ioc ⌊B⌋₊ ⌊B + h⌋₊) (fun n ↦ CircleMethod.stdExp (g n))
    _ = ((Finset.Ioc ⌊B⌋₊ ⌊B + h⌋₊).card : ℝ) := by simp
    _ ≤ 2 * B := hcard
    _ ≤ 2 * (A ^ (0 : ℝ) * B ^ (1 : ℝ) + A⁻¹) := by
        rw [Real.rpow_zero, Real.rpow_one, one_mul]
        linarith [inv_nonneg.mpr hA.le]

/-- Van der Corput's derivative-scale exponent pair $(1/2, 1/2)$. -/
theorem isDerivScaleExponentPair_half_half : IsDerivScaleExponentPair (1 / 2) (1 / 2) := by
  refine ⟨by norm_num, le_rfl, le_rfl, by norm_num, fun c₁ c₂ hc ↦ ?_⟩
  obtain ⟨hc1_1, hc12_1⟩ := hc 1 le_rfl
  obtain ⟨hc1_2, hc12_2⟩ := hc 2 (by decide)
  have hc2_1 : 0 < c₂ 1 := lt_of_lt_of_le hc1_1 hc12_1
  have hc2_2 : 0 < c₂ 2 := lt_of_lt_of_le hc1_2 hc12_2
  let C₀ : ℝ := (18 * c₂ 2 + 112 * c₂ 1) / Real.sqrt (c₁ 2) + 1 / c₁ 1 + 3
  refine ⟨C₀, by positivity, fun {B h A g} hB hh1 hhB hA hscale ↦ ?_⟩
  exact CircleMethod.norm_sum_stdExp_le_half_half_of_hasSmoothDerivScale hB hh1 hhB hA
    hscale.hasSmoothDerivScale

private lemma iteratedDeriv_const_mul_inv_of_pos (c : ℝ) :
    ∀ (j : ℕ) (x : ℝ), 0 < x →
      iteratedDeriv j (fun t : ℝ ↦ c * t⁻¹) x =
        c * ((-1 : ℝ) ^ j * (j.factorial : ℝ) * x ^ (-1 - (j : ℤ)))
  | 0, x, _ => by simp
  | j + 1, x, hx => by
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv j (fun t : ℝ ↦ c * t⁻¹) =ᶠ[nhds x]
        fun t : ℝ ↦ (c * ((-1 : ℝ) ^ j * (j.factorial : ℝ))) * t ^ (-1 - (j : ℤ)) := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
      simpa [mul_assoc] using iteratedDeriv_const_mul_inv_of_pos c j t ht
    rw [hev.deriv_eq, (HasDerivAt.const_mul (c * ((-1 : ℝ) ^ j * (j.factorial : ℝ)))
      (hasDerivAt_zpow (-1 - (j : ℤ)) x (Or.inl hx.ne'))).deriv]
    rw [show (-1 - (j : ℤ) - 1 : ℤ) = -1 - ((j + 1 : ℕ) : ℤ) by omega,
      Nat.factorial_succ, pow_succ]
    push_cast
    ring

/-- Any derivative-scale exponent pair $(\kappa, \lambda)$ satisfies $\kappa > 0$ or $\lambda = 1$
(proved via the rational-phase family $g_N(x) = (2N)! / x$ on $[N, 2N]$). -/
lemma IsDerivScaleExponentPair.pos_or_eq_one {κ lam : ℝ}
    (hpair : IsDerivScaleExponentPair κ lam) : 0 < κ ∨ lam = 1 := by
  rcases eq_or_lt_of_le hpair.1 with rfl | hκ_pos
  swap
  · exact Or.inl hκ_pos
  right
  by_contra hlam_ne1
  have hlam_lt1 : lam < 1 := lt_of_le_of_ne hpair.2.2.2.1 hlam_ne1
  let c₁ : ℕ → ℝ := fun j ↦ (2 : ℝ) ^ (-1 - (j : ℤ)) * (j.factorial : ℝ)
  let c₂ : ℕ → ℝ := fun j ↦ (j.factorial : ℝ)
  have hc : ∀ j : ℕ, 1 ≤ j → 0 < c₁ j ∧ c₁ j ≤ c₂ j := fun j hj ↦ by
    dsimp [c₁, c₂]
    have hpow_le : (2 : ℝ) ^ (-1 - (j : ℤ)) ≤ 1 := by
      rw [← Real.rpow_intCast (2 : ℝ) (-1 - (j : ℤ))]
      exact Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by push_cast; linarith)
    refine ⟨mul_pos (zpow_pos two_pos _) (by exact_mod_cast Nat.factorial_pos j), ?_⟩
    exact mul_le_of_le_one_left (by positivity) hpow_le
  obtain ⟨C, hC_pos, hbound⟩ := hpair.2.2.2.2 c₁ c₂ hc
  have hexp_pos : 0 < 1 - lam := sub_pos.mpr hlam_lt1
  let N : ℕ := ⌈(2 * C + 1) ^ (1 / (1 - lam))⌉₊ + 3
  have hN3 : 3 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  let M : ℕ := (2 * N).factorial
  have hM_ge_sq : N ^ 2 ≤ M := by
    have hfac_ge : (2 * N) * (2 * N - 1) ≤ M := by
      have h1 : 2 * N ≥ 2 := by omega
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' h1
      dsimp [M]
      rw [show 2 * N = k + 2 by omega, Nat.factorial_succ, Nat.factorial_succ,
        show (k + 2 - 1 : ℕ) = k + 1 by omega]
      exact Nat.mul_le_mul_left (k + 2) (Nat.le_mul_of_pos_right (k + 1) (Nat.factorial_pos k))
    zify [show 1 ≤ 2 * N by omega] at hfac_ge ⊢
    nlinarith
  let A : ℝ := (M : ℝ) / (N : ℝ) ^ 2
  have hA_ge1 : 1 ≤ A := by
    dsimp [A]; rw [one_le_div (by positivity)]; exact_mod_cast hM_ge_sq
  have hA_pos : 0 < A := zero_lt_one.trans_le hA_ge1
  let g : ℝ → ℝ := fun x ↦ (M : ℝ) * x⁻¹
  have hscale : HasSmoothDerivScaleAt g (N : ℝ) (N : ℝ) A c₁ c₂ := by
    refine ⟨fun x hx ↦ contDiffAt_const.mul (contDiffAt_id.inv (show id x ≠ 0 by
      dsimp; linarith [hx.1])), fun j hj ↦ ?_⟩
    refine ⟨(hc j hj).1, (hc j hj).2, fun x hx ↦ ?_⟩
    have hx_pos : 0 < x := by linarith [hx.1]
    have hx_le : x ≤ 2 * (N : ℝ) := by linarith [hx.2]
    have hid : iteratedDeriv j g x = (M : ℝ) * ((-1 : ℝ) ^ j * (j.factorial : ℝ) *
        x ^ (-1 - (j : ℤ))) :=
      iteratedDeriv_const_mul_inv_of_pos (M : ℝ) j x hx_pos
    have habs : |iteratedDeriv j g x| =
        (M : ℝ) * (j.factorial : ℝ) * x ^ (-1 - (j : ℤ)) := by
      rw [hid, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (Nat.cast_nonneg M), abs_of_nonneg (Nat.cast_nonneg j.factorial),
        abs_of_pos (zpow_pos hx_pos _)]
      ring
    have hA_eq : A * (N : ℝ) ^ (1 - (j : ℤ)) = (M : ℝ) * (N : ℝ) ^ (-1 - (j : ℤ)) := by
      dsimp [A]
      rw [div_eq_mul_inv, show ((N : ℝ) ^ 2)⁻¹ = (N : ℝ) ^ (-2 : ℤ) by norm_num [zpow_neg],
        mul_assoc, ← zpow_add₀ hN_pos.ne']
      congr 2; omega
    have hpow_nonpos : ((-1 - (j : ℤ) : ℤ) : ℝ) ≤ 0 := by push_cast; linarith
    have hx_lo : (2 * (N : ℝ)) ^ (-1 - (j : ℤ)) ≤ x ^ (-1 - (j : ℤ)) := by
      rw [← Real.rpow_intCast (2 * (N : ℝ)), ← Real.rpow_intCast x]
      exact Real.rpow_le_rpow_of_nonpos hx_pos hx_le hpow_nonpos
    have hx_hi : x ^ (-1 - (j : ℤ)) ≤ (N : ℝ) ^ (-1 - (j : ℤ)) := by
      rw [← Real.rpow_intCast x, ← Real.rpow_intCast (N : ℝ)]
      exact Real.rpow_le_rpow_of_nonpos hN_pos hx.1 hpow_nonpos
    rw [habs, hA_eq]
    refine ⟨?_, ?_⟩
    · dsimp [c₁]
      rw [show (2 : ℝ) ^ (-1 - (j : ℤ)) * (j.factorial : ℝ) *
            ((M : ℝ) * (N : ℝ) ^ (-1 - (j : ℤ))) =
          (M : ℝ) * (j.factorial : ℝ) *
            ((2 : ℝ) ^ (-1 - (j : ℤ)) * (N : ℝ) ^ (-1 - (j : ℤ))) by ring,
        ← mul_zpow]
      exact mul_le_mul_of_nonneg_left hx_lo (by positivity)
    · dsimp [c₂]
      rw [show (j.factorial : ℝ) * ((M : ℝ) * (N : ℝ) ^ (-1 - (j : ℤ))) =
          (M : ℝ) * (j.factorial : ℝ) * (N : ℝ) ^ (-1 - (j : ℤ)) by ring]
      exact mul_le_mul_of_nonneg_left hx_hi (by positivity)
  have hb := hbound hN_ge1 hN_ge1 le_rfl hA_pos hscale
  have hsum_eq : ∑ n ∈ Finset.Ioc ⌊(N : ℝ)⌋₊ ⌊(N : ℝ) + (N : ℝ)⌋₊,
      CircleMethod.stdExp (g n) = (N : ℂ) := by
    have hfl1 : ⌊(N : ℝ)⌋₊ = N := Nat.floor_natCast N
    have hfl2 : ⌊(N : ℝ) + (N : ℝ)⌋₊ = 2 * N := by
      rw [show (N : ℝ) + (N : ℝ) = ((2 * N : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]
    rw [hfl1, hfl2]
    have hterm : ∀ n ∈ Finset.Ioc N (2 * N), CircleMethod.stdExp (g n) = 1 := fun n hn ↦ by
      rw [Finset.mem_Ioc] at hn
      have hdvd : n ∣ M := Nat.dvd_factorial (by omega) hn.2
      have hg_nat : g n = ((M / n : ℕ) : ℝ) := by
        dsimp [g]
        rw [Nat.cast_div hdvd (Nat.cast_ne_zero.mpr (by omega)), div_eq_mul_inv]
      rw [hg_nat, CircleMethod.stdExp_natCast]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Ioc,
      show 2 * N - N = N by omega, nsmul_eq_mul, mul_one]
  have hnorm_sum : ‖∑ n ∈ Finset.Ioc ⌊(N : ℝ)⌋₊ ⌊(N : ℝ) + (N : ℝ)⌋₊,
      CircleMethod.stdExp (g n)‖ = (N : ℝ) := by
    rw [hsum_eq, Complex.norm_natCast]
  have hN_le : (N : ℝ) ≤ 2 * C * (N : ℝ) ^ lam := by
    have hA_inv : A⁻¹ ≤ (N : ℝ) ^ lam := by
      have h1 : A⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hA_ge1
      have h2 : (1 : ℝ) ≤ (N : ℝ) ^ lam := Real.one_le_rpow hN_ge1 (by linarith [hpair.2.2.1])
      linarith
    rw [hnorm_sum, Real.rpow_zero, one_mul] at hb
    calc (N : ℝ) ≤ C * ((N : ℝ) ^ lam + A⁻¹) := hb
      _ ≤ C * ((N : ℝ) ^ lam + (N : ℝ) ^ lam) := by gcongr
      _ = 2 * C * (N : ℝ) ^ lam := by ring
  have hN_rpow_le : (N : ℝ) ^ (1 - lam) ≤ 2 * C := by
    have hlam_pos : 0 < (N : ℝ) ^ lam := Real.rpow_pos_of_pos hN_pos lam
    rw [Real.rpow_sub hN_pos, Real.rpow_one, div_le_iff₀ hlam_pos]
    exact hN_le
  have hN_gt : (2 * C + 1) ^ (1 / (1 - lam)) < (N : ℝ) := by
    have h1 : (2 * C + 1) ^ (1 / (1 - lam)) ≤ (⌈(2 * C + 1) ^ (1 / (1 - lam))⌉₊ : ℝ) :=
      Nat.le_ceil _
    have h2 : (⌈(2 * C + 1) ^ (1 / (1 - lam))⌉₊ : ℝ) < (N : ℝ) := by
      dsimp [N]; push_cast; linarith
    exact lt_of_le_of_lt h1 h2
  have hcontra : 2 * C + 1 < (N : ℝ) ^ (1 - lam) := by
    have h1 : ((2 * C + 1) ^ (1 / (1 - lam))) ^ (1 - lam) < (N : ℝ) ^ (1 - lam) :=
      Real.rpow_lt_rpow (by positivity) hN_gt hexp_pos
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hexp_pos.ne', Real.rpow_one] at h1
  linarith

/-- One step of the Weyl–van der Corput $A$-process on derivative-scale exponent pairs:
$$A(\kappa, \lambda) = \Bigl(\frac{\kappa}{2(1 + \kappa)},\,
  \frac{\kappa + \lambda + 1}{2(1 + \kappa)}\Bigr).$$ -/
theorem IsDerivScaleExponentPair.aProcess {κ lam : ℝ}
    (hpair : IsDerivScaleExponentPair κ lam) :
    IsDerivScaleExponentPair (κ / (2 * (1 + κ))) ((κ + lam + 1) / (2 * (1 + κ))) := by
  have hκ0 : 0 ≤ κ := hpair.1
  have hκhalf : κ ≤ 1 / 2 := hpair.2.1
  have hlamhalf : 1 / 2 ≤ lam := hpair.2.2.1
  have hlam1 : lam ≤ 1 := hpair.2.2.2.1
  refine ⟨by positivity, ?_, ?_, ?_, fun c₁ c₂ hc ↦ ?_⟩
  · rw [div_le_div_iff₀ (by positivity) two_pos]; linarith
  · rw [div_le_div_iff₀ two_pos (by positivity)]; linarith
  · rw [div_le_one (by positivity)]; linarith
  rcases eq_or_lt_of_le hκ0 with rfl | hκ_pos
  · have hlam_eq1 : lam = 1 := by
      rcases hpair.pos_or_eq_one with hlt | h1
      · linarith
      · exact h1
    rw [hlam_eq1]
    norm_num
    simpa [Real.rpow_zero, Real.rpow_one] using isDerivScaleExponentPair_zero_one.2.2.2.2 c₁ c₂ hc
  obtain ⟨hc1_1_pos, hc1_le_c2_1⟩ := hc 1 le_rfl
  obtain ⟨hc1_2_pos, hc1_le_c2_2⟩ := hc 2 (by decide)
  have hc2_1_pos : 0 < c₂ 1 := lt_of_lt_of_le hc1_1_pos hc1_le_c2_1
  have hc2_2_pos : 0 < c₂ 2 := lt_of_lt_of_le hc1_2_pos hc1_le_c2_2
  obtain ⟨C_ih, hC_ih_pos, h_ih⟩ :=
    hpair.2.2.2.2 (fun j ↦ c₁ (j + 1)) (fun j ↦ c₂ (j + 1)) (fun j hj ↦ hc (j + 1) (by omega))
  let κ' : ℝ := κ / (2 * (1 + κ))
  let lam' : ℝ := (κ + lam + 1) / (2 * (1 + κ))
  have hκ_step : 2 * κ' = κ / (1 + κ) := by dsimp [κ']; field_simp
  have hlam_step : 2 * lam' = (κ + lam + 1) / (1 + κ) := by dsimp [lam']; field_simp
  let K_A : ℝ := max (4 * c₂ 1) 1
  have hKA_ge1 : 1 ≤ K_A := le_max_right _ _
  let M_log : ℝ := 2 * (1 + Real.log K_A) + 1
  let C_half : ℝ :=
    ((18 * c₂ 2 + 112 * c₂ 1) / Real.sqrt (c₁ 2) + 1 / c₁ 1 + 3) *
      max ((M_log * (2 * Real.sqrt 2)) ^ (1 / (2 * (1 + κ)))) 1
  let C_sq : ℝ := (4 + K_A) * (4 * C_ih + 4) + 1
  let C_small : ℝ := 2 / c₁ 1
  let C_tot : ℝ := max (max (max C_half C_sq) C_small) 2
  have hC_tot_pos : 0 < C_tot := lt_of_lt_of_le two_pos (le_max_right _ _)
  refine ⟨C_tot, hC_tot_pos, fun {B h A g} hB hh1 hhB hA hscale ↦ ?_⟩
  have hB_pos : 0 < B := by linarith
  by_cases hA_small : c₂ 1 * A ≤ 1 / 4
  · have hkl := norm_sum_stdExp_le_kusmin_small_A hB hh1 hA hA_small hscale
    have hc1A_le : c₁ 1 * A ≤ 1 / 4 := (mul_le_mul_of_nonneg_right hc1_le_c2_1 hA.le).trans hA_small
    have h4_le : 4 ≤ (1 / c₁ 1) * A⁻¹ := by
      have hpos_prod : 0 < c₁ 1 * A := mul_pos hc1_1_pos hA
      have h1 : 4 ≤ (c₁ 1 * A)⁻¹ := by
        rw [le_inv_comm₀ (by positivity) hpos_prod]; linarith
      rwa [mul_inv, ← one_div] at h1
    have hkl2 : 3 + (1 / c₁ 1) * A⁻¹ ≤ C_small * (A ^ κ' * B ^ lam' + A⁻¹) := by
      have hCsmall_le : 3 + (1 / c₁ 1) * A⁻¹ ≤ (2 / c₁ 1) * A⁻¹ := by
        have : (3 : ℝ) ≤ (1 / c₁ 1) * A⁻¹ := by linarith
        nlinarith [show (2 / c₁ 1) * A⁻¹ = (1 / c₁ 1) * A⁻¹ + (1 / c₁ 1) * A⁻¹ by ring]
      have hAB_nn : 0 ≤ A ^ κ' * B ^ lam' :=
        mul_nonneg (Real.rpow_nonneg hA.le κ') (Real.rpow_nonneg hB_pos.le lam')
      calc 3 + (1 / c₁ 1) * A⁻¹
          ≤ (2 / c₁ 1) * A⁻¹ := hCsmall_le
        _ ≤ C_small * (A ^ κ' * B ^ lam' + A⁻¹) := by
            dsimp [C_small]
            exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hAB_nn) (by positivity)
    have hC_small_le : C_small ≤ C_tot :=
      (le_max_right _ _).trans (le_max_left _ _)
    exact hkl.trans (hkl2.trans (mul_le_mul_of_nonneg_right hC_small_le (by positivity)))
  push Not at hA_small
  have hA_inv_le : A⁻¹ ≤ K_A := by
    have h1 : A⁻¹ < 4 * c₂ 1 := by
      rw [inv_lt_comm₀ hA (by positivity), inv_eq_one_div, div_lt_iff₀ (by positivity)]
      linarith
    exact h1.le.trans (le_max_left _ _)
  by_cases hA_huge : B ^ ((1 + κ - lam) / κ) ≤ A
  · have hsq := aProcess_huge_A_sq_bound hB hA hκ_pos hκ_step hlam_step hA_huge
    have hB_le : B ≤ A ^ κ' * B ^ lam' := by
      have hAB_nn : 0 ≤ A ^ κ' * B ^ lam' :=
        mul_nonneg (Real.rpow_nonneg hA.le κ') (Real.rpow_nonneg hB_pos.le lam')
      exact (abs_le_of_sq_le_sq' (by simpa [sq] using hsq) hAB_nn).2
    have hcard : ((Finset.Ioc ⌊B⌋₊ ⌊B + h⌋₊).card : ℝ) ≤ 2 * B := by
      rw [Nat.card_Ioc]
      have h1 : (⌊B + h⌋₊ : ℝ) ≤ B + h := Nat.floor_le (by linarith)
      have h2 : B < (⌊B⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one B
      rw [Nat.cast_sub (Nat.floor_mono (by linarith))]
      linarith
    have htriv : ‖∑ n ∈ Finset.Ioc ⌊B⌋₊ ⌊B + h⌋₊, CircleMethod.stdExp (g n)‖ ≤ 2 * B := by
      calc ‖∑ n ∈ Finset.Ioc ⌊B⌋₊ ⌊B + h⌋₊, CircleMethod.stdExp (g n)‖
          ≤ ∑ _n ∈ Finset.Ioc ⌊B⌋₊ ⌊B + h⌋₊, 1 := by
            simpa [CircleMethod.norm_stdExp] using
              norm_sum_le (Finset.Ioc ⌊B⌋₊ ⌊B + h⌋₊) (fun n ↦ CircleMethod.stdExp (g n))
        _ = ((Finset.Ioc ⌊B⌋₊ ⌊B + h⌋₊).card : ℝ) := by simp
        _ ≤ 2 * B := hcard
    have h2_le : (2 : ℝ) ≤ C_tot := le_max_right _ _
    calc ‖∑ n ∈ Finset.Ioc ⌊B⌋₊ ⌊B + h⌋₊, CircleMethod.stdExp (g n)‖
        ≤ 2 * B := htriv
      _ ≤ 2 * (A ^ κ' * B ^ lam' + A⁻¹) := by linarith [inv_nonneg.mpr hA.le]
      _ ≤ C_tot * (A ^ κ' * B ^ lam' + A⁻¹) :=
          mul_le_mul_of_nonneg_right h2_le (by positivity)
  push Not at hA_huge
  have hC_half_le : C_half ≤ C_tot :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hC_sq_le : C_sq ≤ C_tot :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  exact norm_sum_stdExp_le_aProcess_medium_A hC_ih_pos hB hh1 hhB hA hscale h_ih
    hκ_pos hlamhalf hlam1 hκ_step hlam_step hKA_ge1 hA_inv_le rfl hC_half_le hC_sq_le hA_huge

/-- The $q$-fold Weyl–van der Corput $A^q B$-process family
$$\bigl(\kappa_q, \lambda_q\bigr) = \Bigl(\frac{1}{4 \cdot 2^q - 2},\,
  1 - \frac{q + 1}{4 \cdot 2^q - 2}\Bigr)$$
is a derivative-scale exponent pair for every $q \in \mathbb{N}$. -/
theorem isDerivScaleExponentPair_aProcess_pow (q : ℕ) :
    IsDerivScaleExponentPair
      (1 / (4 * (2 : ℝ) ^ q - 2))
      (1 - ((q : ℝ) + 1) / (4 * (2 : ℝ) ^ q - 2)) := by
  induction q with
  | zero =>
    norm_num
    exact isDerivScaleExponentPair_half_half
  | succ q ih =>
    have hQ_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ q := one_le_pow₀ one_le_two
    have hD_pos : 0 < 4 * (2 : ℝ) ^ q - 2 := by linarith
    have hD1_pos : 0 < 4 * (2 : ℝ) ^ q - 1 := by linarith
    have hD2_pos : 0 < 4 * (2 : ℝ) ^ (q + 1) - 2 := by rw [pow_succ]; linarith
    have hstep := ih.aProcess
    have h1_rw :
        1 + 1 / (4 * (2 : ℝ) ^ q - 2) = (4 * (2 : ℝ) ^ q - 1) / (4 * (2 : ℝ) ^ q - 2) := by
      field_simp [hD_pos.ne']; ring
    have hκ_eq :
        (1 / (4 * (2 : ℝ) ^ q - 2)) / (2 * (1 + 1 / (4 * (2 : ℝ) ^ q - 2))) =
          1 / (4 * (2 : ℝ) ^ (q + 1) - 2) := by
      rw [h1_rw, pow_succ]
      have hD2' : 4 * ((2 : ℝ) ^ q * 2) - 2 ≠ 0 := by rw [← pow_succ]; exact hD2_pos.ne'
      field_simp [hD_pos.ne', hD1_pos.ne', hD2']
    have hlam_eq :
        (1 / (4 * (2 : ℝ) ^ q - 2) + (1 - ((q : ℝ) + 1) / (4 * (2 : ℝ) ^ q - 2)) + 1) /
            (2 * (1 + 1 / (4 * (2 : ℝ) ^ q - 2))) =
          1 - (((q + 1 : ℕ) : ℝ) + 1) / (4 * (2 : ℝ) ^ (q + 1) - 2) := by
      rw [h1_rw, pow_succ, Nat.cast_succ]
      have hD2' : 4 * ((2 : ℝ) ^ q * 2) - 2 ≠ 0 := by rw [← pow_succ]; exact hD2_pos.ne'
      field_simp [hD_pos.ne', hD1_pos.ne', hD2']
      ring
    rwa [hκ_eq, hlam_eq] at hstep

/-- Every derivative-scale exponent pair $(\kappa, \lambda)$ yields a Graham--Kolesnik exponent
pair `CircleMethod.IsExponentPair κ lam`. -/
theorem IsDerivScaleExponentPair.to_isExponentPair {κ lam : ℝ}
    (hpair : IsDerivScaleExponentPair κ lam) :
    CircleMethod.IsExponentPair κ lam := by
  have hκ0 : 0 ≤ κ := hpair.1
  have hκhalf : κ ≤ 1 / 2 := hpair.2.1
  have hlamhalf : 1 / 2 ≤ lam := hpair.2.2.1
  have hlam1 : lam ≤ 1 := hpair.2.2.2.1
  refine CircleMethod.isExponentPair_iff.mpr ⟨hκ0, hκhalf, hlamhalf, hlam1, fun s hs ↦ ?_⟩
  refine ⟨1 / 4, by norm_num, by norm_num, ?_⟩
  let c₁ : ℕ → ℝ := fun j ↦
    (1 - (1 / 4 : ℝ)) * (2 : ℝ) ^ (-(s + ((j - 1 : ℕ) : ℝ))) *
      ∏ i ∈ Finset.range (j - 1), (s + (i : ℝ))
  let c₂ : ℕ → ℝ := fun j ↦
    (2 : ℝ) ^ (j - 1) * ((1 + (1 / 4 : ℝ)) * ∏ i ∈ Finset.range (j - 1), (s + (i : ℝ)))
  have hc : ∀ j : ℕ, 1 ≤ j → 0 < c₁ j ∧ c₁ j ≤ c₂ j := fun j _ ↦ by
    dsimp [c₁, c₂]
    have hprod_pos : 0 < ∏ i ∈ Finset.range (j - 1), (s + (i : ℝ)) :=
      Finset.prod_pos fun i _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) i]
    have hpow_le1 : (2 : ℝ) ^ (-(s + ((j - 1 : ℕ) : ℝ))) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos one_le_two
        (by linarith [Nat.cast_nonneg (α := ℝ) (j - 1)])
    have h2_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (j - 1) := one_le_pow₀ one_le_two
    refine ⟨by positivity, ?_⟩
    calc (1 - (1 / 4 : ℝ)) * (2 : ℝ) ^ (-(s + ((j - 1 : ℕ) : ℝ))) *
          ∏ i ∈ Finset.range (j - 1), (s + (i : ℝ))
        ≤ (1 - (1 / 4 : ℝ)) * 1 * ∏ i ∈ Finset.range (j - 1), (s + (i : ℝ)) := by gcongr
      _ ≤ 1 * ((1 + (1 / 4 : ℝ)) * ∏ i ∈ Finset.range (j - 1), (s + (i : ℝ))) := by
          nlinarith [hprod_pos]
      _ ≤ (2 : ℝ) ^ (j - 1) * ((1 + (1 / 4 : ℝ)) * ∏ i ∈ Finset.range (j - 1), (s + (i : ℝ))) := by
          gcongr
  obtain ⟨C₀, hC₀_pos, hbound⟩ := hpair.2.2.2.2 c₁ c₂ hc
  refine ⟨max (2 * C₀ + 2) 2, lt_of_lt_of_le two_pos (le_max_right _ _),
    fun B h A g hB hh1 hhB hA hg ↦ ?_⟩
  have hB_pos : 0 < B := by linarith
  have h1_le_rhs : 1 ≤ A ^ κ * B ^ lam + A⁻¹ := by
    by_cases hA1 : 1 ≤ A
    · have h1 : 1 ≤ A ^ κ := Real.one_le_rpow hA1 hκ0
      have h2 : 1 ≤ B ^ lam := Real.one_le_rpow hB (by linarith)
      have h3 : 1 ≤ A ^ κ * B ^ lam := one_le_mul_of_one_le_of_one_le h1 h2
      linarith [inv_nonneg.mpr hA.le]
    · push Not at hA1
      have h1 : 1 ≤ A⁻¹ := (one_le_inv₀ hA).mpr hA1.le
      have h2 : 0 ≤ A ^ κ * B ^ lam :=
        mul_nonneg (Real.rpow_nonneg hA.le κ) (Real.rpow_nonneg hB_pos.le lam)
      linarith
  set M : ℕ := ⌊B⌋₊
  set N : ℕ := ⌊B + h⌋₊
  by_cases hMN : N ≤ M + 2
  · have hcard : ((Finset.Ioc M N).card : ℝ) ≤ 2 := by
      rw [Nat.card_Ioc]; exact_mod_cast (show N - M ≤ 2 by omega)
    calc ‖∑ n ∈ Finset.Ioc M N, CircleMethod.stdExp (g n)‖
        ≤ 2 := ((norm_sum_le _ _).trans_eq (by simp [CircleMethod.norm_stdExp])).trans hcard
      _ ≤ 2 * (A ^ κ * B ^ lam + A⁻¹) := by linarith
      _ ≤ max (2 * C₀ + 2) 2 * (A ^ κ * B ^ lam + A⁻¹) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  push Not at hMN
  set B' : ℝ := ((M + 1 : ℕ) : ℝ)
  set h' : ℝ := ((N - 1 : ℕ) : ℝ) - B'
  have hB'_eq : B' + h' = ((N - 1 : ℕ) : ℝ) := by dsimp [h']; ring
  have hB_lt_B' : B < B' := by
    dsimp [B', M]; push_cast; exact Nat.lt_floor_add_one B
  have hBh'_lt : B' + h' < B + h := by
    rw [hB'_eq]
    have hN_le : (N : ℝ) ≤ B + h := Nat.floor_le (by linarith)
    have h1N : 1 ≤ N := by omega
    rw [Nat.cast_sub h1N, Nat.cast_one]
    linarith
  have hB'_ge1 : 1 ≤ B' := by dsimp [B']; exact_mod_cast (by omega : 1 ≤ M + 1)
  have hB'_le_2B : B' ≤ 2 * B := by
    have hM_le : (M : ℝ) ≤ B := Nat.floor_le hB_pos.le
    dsimp [B']; push_cast; linarith
  have hh'_ge1 : 1 ≤ h' := by
    dsimp [h', B']
    have : ((M + 1 : ℕ) : ℝ) + 1 ≤ ((N - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : (M + 1) + 1 ≤ N - 1)
    linarith
  have hh'_le_B' : h' ≤ B' := by
    have hN_le : (N : ℝ) ≤ B + h := Nat.floor_le (by linarith)
    have h1N : 1 ≤ N := by omega
    dsimp [h', B']
    rw [Nat.cast_sub h1N, Nat.cast_one]
    linarith
  have hsub_Ioo : Set.Icc B' (B' + h') ⊆ Set.Ioo B (B + h) := fun x hx ↦
    ⟨lt_of_lt_of_le hB_lt_B' hx.1, lt_of_le_of_lt hx.2 hBh'_lt⟩
  have hsds := hg.hasSmoothDerivScale hB hhB hA.le (by norm_num) (by norm_num)
  have hscale' : HasSmoothDerivScaleAt g B' h' A c₁ c₂ := by
    refine ⟨fun x hx ↦ ?_, fun j hj ↦ ?_⟩
    · have hx_oo := hsub_Ioo hx
      exact (CircleMethod.hasMonomialSmoothScale_iff.mp hg).2.1.contDiffAt
        (Icc_mem_nhds hx_oo.1 hx_oo.2)
    · obtain ⟨_, _, hbd⟩ := (CircleMethod.hasSmoothDerivScale_iff.mp hsds).2 j hj
      refine ⟨(hc j hj).1, (hc j hj).2, fun x hx ↦ ?_⟩
      have hx_cc : x ∈ Set.Icc B (B + h) :=
        Set.Ioo_subset_Icc_self (hsub_Ioo hx)
      obtain ⟨hlo, hhi⟩ := hbd x hx_cc
      have hzpow_le : B' ^ (1 - (j : ℤ)) ≤ B ^ (1 - (j : ℤ)) := by
        have hexp : ((1 - (j : ℤ) : ℤ) : ℝ) ≤ 0 := by
          push_cast; linarith [show (1 : ℝ) ≤ j by exact_mod_cast hj]
        rw [← Real.rpow_intCast B', ← Real.rpow_intCast B]
        exact Real.rpow_le_rpow_of_nonpos hB_pos hB_lt_B'.le hexp
      have hB_pow_le : B ^ (1 - (j : ℤ)) ≤ (2 : ℝ) ^ (j - 1) * B' ^ (1 - (j : ℤ)) := by
        have hinv1 : B ^ (1 - (j : ℤ)) = ((B : ℝ) ^ (j - 1))⁻¹ := by
          rw [← zpow_natCast B (j - 1), ← zpow_neg]; congr 1; omega
        have hinv2 : B' ^ (1 - (j : ℤ)) = ((B' : ℝ) ^ (j - 1))⁻¹ := by
          rw [← zpow_natCast B' (j - 1), ← zpow_neg]; congr 1; omega
        rw [hinv1, hinv2, ← div_eq_mul_inv, le_div_iff₀ (pow_pos (by linarith) _),
          inv_mul_le_iff₀ (pow_pos hB_pos _)]
        calc B' ^ (j - 1) ≤ (2 * B) ^ (j - 1) :=
              pow_le_pow_left₀ (by linarith) hB'_le_2B (j - 1)
          _ = (2 : ℝ) ^ (j - 1) * B ^ (j - 1) := mul_pow 2 B (j - 1)
          _ = B ^ (j - 1) * (2 : ℝ) ^ (j - 1) := mul_comm _ _
      refine ⟨?_, ?_⟩
      · calc c₁ j * (A * B' ^ (1 - (j : ℤ)))
            ≤ c₁ j * (A * B ^ (1 - (j : ℤ))) := by gcongr
          _ ≤ |iteratedDeriv j g x| := hlo
      · calc |iteratedDeriv j g x|
            ≤ ((1 + (1 / 4 : ℝ)) * ∏ i ∈ Finset.range (j - 1), (s + (i : ℝ))) *
                (A * B ^ (1 - (j : ℤ))) := hhi
          _ ≤ ((1 + (1 / 4 : ℝ)) * ∏ i ∈ Finset.range (j - 1), (s + (i : ℝ))) *
                (A * ((2 : ℝ) ^ (j - 1) * B' ^ (1 - (j : ℤ)))) := by gcongr
          _ = c₂ j * (A * B' ^ (1 - (j : ℤ))) := by dsimp [c₂]; ring
  have hb' := hbound hB'_ge1 hh'_ge1 hh'_le_B' hA hscale'
  have hflB' : ⌊B'⌋₊ = M + 1 := by dsimp [B']; exact Nat.floor_natCast _
  have hflBh' : ⌊B' + h'⌋₊ = N - 1 := by rw [hB'_eq]; exact Nat.floor_natCast _
  rw [hflB', hflBh'] at hb'
  have hsplit : ∑ n ∈ Finset.Ioc M N, CircleMethod.stdExp (g n) =
      CircleMethod.stdExp (g (M + 1)) + CircleMethod.stdExp (g N) +
        ∑ n ∈ Finset.Ioc (M + 1) (N - 1), CircleMethod.stdExp (g n) := by
    have hset : Finset.Ioc M N = insert (M + 1) (insert N (Finset.Ioc (M + 1) (N - 1))) := by
      ext n; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    rw [hset, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega)]
    simp only [Nat.cast_add, Nat.cast_one]; ring
  have hnorm_split : ‖∑ n ∈ Finset.Ioc M N, CircleMethod.stdExp (g n)‖ ≤
      2 + ‖∑ n ∈ Finset.Ioc (M + 1) (N - 1), CircleMethod.stdExp (g n)‖ := by
    rw [hsplit]
    calc ‖CircleMethod.stdExp (g (M + 1)) + CircleMethod.stdExp (g N) +
            ∑ n ∈ Finset.Ioc (M + 1) (N - 1), CircleMethod.stdExp (g n)‖
        ≤ ‖CircleMethod.stdExp (g (M + 1)) + CircleMethod.stdExp (g N)‖ +
            ‖∑ n ∈ Finset.Ioc (M + 1) (N - 1), CircleMethod.stdExp (g n)‖ := norm_add_le _ _
      _ ≤ (‖CircleMethod.stdExp (g (M + 1))‖ + ‖CircleMethod.stdExp (g N)‖) +
            ‖∑ n ∈ Finset.Ioc (M + 1) (N - 1), CircleMethod.stdExp (g n)‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ = 2 + ‖∑ n ∈ Finset.Ioc (M + 1) (N - 1), CircleMethod.stdExp (g n)‖ := by
          rw [CircleMethod.norm_stdExp, CircleMethod.norm_stdExp]; ring
  have hB'_lam : B' ^ lam ≤ 2 * B ^ lam := by
    calc B' ^ lam ≤ (2 * B) ^ lam := Real.rpow_le_rpow (by linarith) hB'_le_2B (by linarith)
      _ = (2 : ℝ) ^ lam * B ^ lam := Real.mul_rpow zero_le_two hB_pos.le
      _ ≤ (2 : ℝ) ^ (1 : ℝ) * B ^ lam :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le one_le_two hlam1)
            (Real.rpow_nonneg hB_pos.le _)
      _ = 2 * B ^ lam := by rw [Real.rpow_one]
  calc ‖∑ n ∈ Finset.Ioc M N, CircleMethod.stdExp (g n)‖
      ≤ 2 + C₀ * (A ^ κ * B' ^ lam + A⁻¹) := hnorm_split.trans (add_le_add le_rfl hb')
    _ ≤ 2 * (A ^ κ * B ^ lam + A⁻¹) + C₀ * (A ^ κ * (2 * B ^ lam) + 2 * A⁻¹) := by
        gcongr
        · linarith
        · linarith [inv_nonneg.mpr hA.le]
    _ = (2 * C₀ + 2) * (A ^ κ * B ^ lam + A⁻¹) := by ring
    _ ≤ max (2 * C₀ + 2) 2 * (A ^ κ * B ^ lam + A⁻¹) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

/-- Exact $q$-fold Weyl–van der Corput $A^q B$-process exponential sum bound without $+\varepsilon$
loss: for every $q \in \mathbb{N}$ and positive derivative-scale sequences $0 < c_1(j) \le c_2(j)$
($j \ge 1$), there exists $C > 0$ such that for all $B \ge 1$, $1 \le h \le B$, $A > 0$, and $g$
satisfying `HasSmoothDerivScaleAt g B h A c₁ c₂`,
$$\Bigl|\sum_{\lfloor B \rfloor < n \le \lfloor B + h \rfloor} e(g(n))\Bigr| \le
  C\Bigl(A^{\frac{1}{4 \cdot 2^q - 2}} B^{1 - \frac{q + 1}{4 \cdot 2^q - 2}} + A^{-1}\Bigr).$$ -/
theorem norm_sum_stdExp_le_aProcess (q : ℕ)
    (c₁ c₂ : ℕ → ℝ) (hc : ∀ j : ℕ, 1 ≤ j → 0 < c₁ j ∧ c₁ j ≤ c₂ j) :
    ∃ C : ℝ, 0 < C ∧ ∀ {B h A : ℝ} {g : ℝ → ℝ},
      1 ≤ B → 1 ≤ h → h ≤ B → 0 < A → HasSmoothDerivScaleAt g B h A c₁ c₂ →
        ‖∑ n ∈ Finset.Ioc ⌊B⌋₊ ⌊B + h⌋₊, CircleMethod.stdExp (g n)‖ ≤
          C * (A ^ (1 / (4 * (2 : ℝ) ^ q - 2)) *
              B ^ (1 - ((q : ℝ) + 1) / (4 * (2 : ℝ) ^ q - 2)) + A⁻¹) :=
  (isDerivScaleExponentPair_aProcess_pow q).2.2.2.2 c₁ c₂ hc

end AProcess

end Papers.arxiv_2606_06118

