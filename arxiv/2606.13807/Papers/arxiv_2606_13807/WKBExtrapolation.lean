module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juliane Rosemeier, Rupert Klein, "A
   WKB-related time-stepping scheme for differential equations describing oscillatory systems",
   arXiv:2606.13807, https://arxiv.org/abs/2606.13807. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_13807.WeaklyNonlinear
public import Papers.arxiv_2606_13807.ZeroEigenvalueSystem
public import Papers.arxiv_2606_13807.VanDerPolSystem
public import Papers.arxiv_2606_13807.FittingAndRK4

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Short-Time Grids, Polar Extrapolation, and Sensitivity Bounds

This module formalizes the short-time uniform grid, polar WKB extrapolation operators,
least-squares and RK4 stability estimates, and unwrapped phase perturbation bounds for the
WKB-related time-stepping scheme of Rosemeier and Klein (`arXiv:2606.13807`), under standard
Lean axioms.

## Main declarations

* `shortTimeGrid`, `shortWindowIcc`, `linearFitVariance_shortTimeGrid_pos`.
* `rk4StagesIn`, `rk4Integrate_sub_le_on`.
* `abs_sub_taylor_at_le`, `abs_sub_euler_le_of_contDiffOn`,
  `abs_linearFit_extrapolate_sub_val_le_of_contDiffOn`,
  `abs_linearFit_extrapolate_shortTimeGrid_sub_le`, `findPhi_perturbation_bounds`,
  `phiAdj_perturbation_bounds`, `phiAdj_perturbation_bounds_at`, `abs_findAmplitude_sub_le`.
* `extrapolateVdp`, `extrapolateVdp_eq_vdpAnsatz`, `findAmplitude_extrapolateVdp`,
  `extrapolateVdp_phase_add_two_pi_mul`, `norm_extrapolateVdp_sub_le`,
  `norm_extrapolateVdp_fit_sub_euler_le`.
* `extrapolateZeroEig`, `extrapolateZeroEig_eq_zeroEigAnsatz`,
  `findAmplitude_extrapolateZeroEig`, `extrapolateZeroEig_phase_add_two_pi_mul`,
  `norm_extrapolateZeroEig_sub_le`, `norm_extrapolateZeroEig_fit_sub_euler_le`.

## Source correspondence

* Section 4.1 (`Short time simulations`): `shortTimeGrid`, `shortWindowIcc`.
* Section 4.5 (`Extrapolation`, `Remark 4.1`, `Algorithms 1, 2, 9`): `extrapolateVdp`,
  `extrapolateZeroEig`, `extrapolateVdp_eq_vdpAnsatz`, `extrapolateZeroEig_eq_zeroEigAnsatz`.
-/

public section

noncomputable section

open Set
open scoped Topology

namespace Papers.arxiv_2606_13807

/-! ### 1. Short-Time Window and Uniform Fine Grid -/

section ShortTimeGrid

/-- Uniform fine grid node `t₀ + j * dt` on the short simulation window. -/
@[expose]
def shortTimeGrid (t₀ dt : ℝ) (j : ℕ) : ℝ :=
  t₀ + (j : ℝ) * dt

/-- Definitional equation for `shortTimeGrid`. -/
theorem shortTimeGrid_def (t₀ dt : ℝ) :
    shortTimeGrid t₀ dt = fun j : ℕ ↦ t₀ + (j : ℝ) * dt := rfl

/-- Pointwise evaluation of `shortTimeGrid`. -/
@[simp, grind =]
theorem shortTimeGrid_apply (t₀ dt : ℝ) (j : ℕ) :
    shortTimeGrid t₀ dt j = t₀ + (j : ℝ) * dt := rfl

/-- Initial node `shortTimeGrid t₀ dt 0 = t₀`. -/
theorem shortTimeGrid_zero (t₀ dt : ℝ) : shortTimeGrid t₀ dt 0 = t₀ := by
  simp

/-- Successor recurrence `shortTimeGrid t₀ dt (j + 1) = shortTimeGrid t₀ dt j + dt`. -/
theorem shortTimeGrid_succ (t₀ dt : ℝ) (j : ℕ) :
    shortTimeGrid t₀ dt (j + 1) = shortTimeGrid t₀ dt j + dt := by
  simp only [shortTimeGrid_apply, Nat.cast_add, Nat.cast_one]
  ring

/-- Short simulation window `[t₀, t₀ + L]`. -/
@[expose]
def shortWindowIcc (t₀ L : ℝ) : Set ℝ :=
  Set.Icc t₀ (t₀ + L)

/-- Definitional equation for `shortWindowIcc`. -/
theorem shortWindowIcc_def (t₀ L : ℝ) :
    shortWindowIcc t₀ L = Set.Icc t₀ (t₀ + L) := rfl

/-- Membership characterization for `shortWindowIcc`. -/
@[simp, grind =]
theorem shortWindowIcc_iff (t₀ L t : ℝ) :
    t ∈ shortWindowIcc t₀ L ↔ t₀ ≤ t ∧ t ≤ t₀ + L := Iff.rfl

/-- Membership of `shortTimeGrid t₀ dt j` in `shortWindowIcc t₀ L` when `0 ≤ dt` and
`j * dt ≤ L`. -/
theorem shortTimeGrid_mem_shortWindowIcc {t₀ dt L : ℝ} (hdt : 0 ≤ dt) {j : ℕ}
    (hj : (j : ℝ) * dt ≤ L) :
    shortTimeGrid t₀ dt j ∈ shortWindowIcc t₀ L := by
  rw [shortWindowIcc_iff, shortTimeGrid_apply]
  exact ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg j) hdt), by linarith⟩

/-- Strict positivity of `linearFitVariance` on a uniform fine grid with `0 < K` and `dt ≠ 0`. -/
theorem linearFitVariance_shortTimeGrid_pos {t₀ dt : ℝ} {K : ℕ} (hK : 0 < K) (hdt : dt ≠ 0) :
    0 < linearFitVariance (fun j : Fin (K + 1) ↦ shortTimeGrid t₀ dt j) := by
  refine linearFitVariance_pos_of_ne ⟨⟨0, Nat.succ_pos K⟩, ⟨1, Nat.succ_lt_succ hK⟩, ?_⟩
  simp [hdt]

end ShortTimeGrid

/-! ### 2. Taylor, Least-Squares, RK4, and Phase Perturbation Estimates -/

section PerturbationAndStability

private lemma abs_arctan_le_abs (x : ℝ) : |Real.arctan x| ≤ |x| := by
  have hbound : ∀ y ∈ (Set.univ : Set ℝ), ‖deriv Real.arctan y‖ ≤ (1 : ℝ) := fun y _ ↦ by
    rw [(Real.hasDerivAt_arctan y).deriv, Real.norm_eq_abs, one_div, abs_of_pos (by positivity)]
    exact inv_le_one_of_one_le₀ (by linarith [sq_nonneg y])
  have h := convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun y _ ↦ Real.differentiable_arctan y) hbound (Set.mem_univ 0) (Set.mem_univ x)
  simpa [Real.norm_eq_abs, Real.arctan_zero] using h

/-- Quantitative linear Taylor remainder bound on `[u, v]` (`u < v`) for `ContDiffOn ℝ 2 f`. -/
theorem abs_sub_taylor_at_le {f : ℝ → ℝ} {u v a x M₂ : ℝ} (huv : u < v)
    (hf : ContDiffOn ℝ 2 f (Set.Icc u v))
    (hM₂ : ∀ s ∈ Set.Icc u v, |iteratedDerivWithin 2 f (Set.Icc u v) s| ≤ M₂)
    (ha : a ∈ Set.Icc u v) (hx : x ∈ Set.Icc u v) :
    |f x - (f a + (x - a) * iteratedDerivWithin 1 f (Set.Icc u v) a)| ≤
      M₂ * (x - a) ^ 2 / 2 := by
  let I : Set ℝ := Set.Icc u v
  let f₁ : ℝ → ℝ := iteratedDerivWithin 1 f I
  let γ : ℝ → ℝ := fun s ↦ a + s * (x - a)
  let h : ℝ → ℝ := fun s ↦ f (γ s) - f a - s * (x - a) * f₁ a
  let B : ℝ → ℝ := fun s ↦ M₂ * (x - a) ^ 2 * s ^ 2 / 2
  have hU : UniqueDiffOn ℝ I := uniqueDiffOn_Icc huv
  have hγ_mem : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ s ∈ I := fun s hs ↦ by
    rw [show γ s = (1 - s) • a + s • x by dsimp only [γ, smul_eq_mul]; ring]
    exact (convex_Icc u v) ha hx (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)
  have hh_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt h ((x - a) * (f₁ (γ s) - f₁ a)) (Set.Icc (0 : ℝ) 1) s := fun s hs ↦ by
    have hf_d : HasDerivWithinAt f (f₁ (γ s)) I (γ s) := by
      dsimp only [f₁]
      rw [iteratedDerivWithin_one]
      exact (hf.differentiableOn (by norm_num) (γ s) (hγ_mem s hs)).hasDerivWithinAt
    have hγ_d : HasDerivWithinAt γ (x - a) (Set.Icc (0 : ℝ) 1) s := by
      simpa [γ] using ((hasDerivWithinAt_id s (Set.Icc (0 : ℝ) 1)).mul_const (x - a)).const_add a
    have hsub_d : HasDerivWithinAt (fun w : ℝ ↦ w * (x - a) * f₁ a) ((x - a) * f₁ a)
        (Set.Icc (0 : ℝ) 1) s := by
      simpa using ((hasDerivWithinAt_id s (Set.Icc (0 : ℝ) 1)).mul_const (x - a)).mul_const (f₁ a)
    exact (((hf_d.comp s hγ_d hγ_mem).sub_const (f a)).sub hsub_d).congr_deriv (by ring)
  have hB_deriv : ∀ s : ℝ, HasDerivAt B (M₂ * (x - a) ^ 2 * s) s := fun s ↦
    (((hasDerivAt_pow 2 s).const_mul (M₂ * (x - a) ^ 2)).div_const 2).congr_deriv (by ring)
  have hdiff1 : DifferentiableOn ℝ f₁ I :=
    hf.differentiableOn_iteratedDerivWithin (by norm_num) hU
  have hbound1 : ∀ y ∈ I, ‖derivWithin f₁ I y‖ ≤ M₂ := fun y hy ↦ by
    dsimp only [f₁]
    rw [← iteratedDerivWithin_succ, Real.norm_eq_abs]
    exact hM₂ y hy
  have hle : ∀ s ∈ Set.Ico (0 : ℝ) 1,
      ‖(x - a) * (f₁ (γ s) - f₁ a)‖ ≤ M₂ * (x - a) ^ 2 * s := fun s hs ↦ by
    rw [Real.norm_eq_abs, abs_mul]
    have hd : |f₁ (γ s) - f₁ a| ≤ M₂ * |γ s - a| := by
      simpa [Real.norm_eq_abs] using (convex_Icc u v).norm_image_sub_le_of_norm_derivWithin_le
        hdiff1 hbound1 ha (hγ_mem s (Set.Ico_subset_Icc_self hs))
    have hγ_sub : |γ s - a| = s * |x - a| := by
      rw [show γ s - a = s * (x - a) by dsimp only [γ]; ring, abs_mul, abs_of_nonneg hs.1]
    rw [hγ_sub] at hd
    calc
      |x - a| * |f₁ (γ s) - f₁ a| ≤ |x - a| * (M₂ * (s * |x - a|)) :=
        mul_le_mul_of_nonneg_left hd (abs_nonneg _)
      _ = M₂ * (x - a) ^ 2 * s := by rw [← sq_abs (x - a)]; ring
  have hbound := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun s hs ↦ (hh_deriv s hs).continuousWithinAt)
    (fun s hs ↦ (hh_deriv s (Set.Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hs))
    (by simp [h, B, γ]) hB_deriv hle ⟨zero_le_one, le_rfl⟩
  rw [show ‖h 1‖ = |f x - (f a + (x - a) * f₁ a)| by
      simp [h, γ, Real.norm_eq_abs, sub_sub],
    show B 1 = M₂ * (x - a) ^ 2 / 2 by simp [B]] at hbound
  exact hbound

/-- Explicit Euler remainder bound `|f (t₀ + dT) - (f t₀ + dT * deriv f t₀)| ≤ M₂ * dT ^ 2 / 2`
for `ContDiffOn ℝ 2 f (Set.Icc t₀ (t₀ + dT))`. -/
theorem abs_sub_euler_le_of_contDiffOn {f : ℝ → ℝ} {t₀ dT M₂ : ℝ} (hdT : 0 ≤ dT)
    (hf : ContDiffOn ℝ 2 f (Set.Icc t₀ (t₀ + dT))) (hf0 : DifferentiableAt ℝ f t₀)
    (hM₂ : ∀ s ∈ Set.Icc t₀ (t₀ + dT),
      |iteratedDerivWithin 2 f (Set.Icc t₀ (t₀ + dT)) s| ≤ M₂) :
    |f (t₀ + dT) - (f t₀ + dT * deriv f t₀)| ≤ M₂ * dT ^ 2 / 2 := by
  rcases eq_or_lt_of_le hdT with rfl | hdT_pos
  · simp
  · have hU : UniqueDiffOn ℝ (Set.Icc t₀ (t₀ + dT)) := uniqueDiffOn_Icc (by linarith)
    have hle : t₀ ≤ t₀ + dT := by linarith
    have ht := abs_sub_taylor_at_le (by linarith : t₀ < t₀ + dT) hf hM₂
      (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle)
    have hf1 : iteratedDerivWithin 1 f (Set.Icc t₀ (t₀ + dT)) t₀ = deriv f t₀ := by
      rw [iteratedDerivWithin_one]
      exact hf0.derivWithin (hU t₀ (left_mem_Icc.mpr hle))
    rwa [hf1, show t₀ + dT - t₀ = dT by ring] at ht

/-- Combined $O(L^2 + L \Delta T + \Delta T^2)$ bound comparing an extrapolated linear
least-squares fit on `[t₀, t₀ + L]` directly against `f (t₀ + dT)` assuming only
`ContDiffOn ℝ 2 f (Set.Icc t₀ (t₀ + max L dT))`. -/
theorem abs_linearFit_extrapolate_sub_val_le_of_contDiffOn {M : ℕ} {f : ℝ → ℝ}
    {t : Fin M → ℝ} {t₀ L dT M₂ : ℝ}
    (hL : 0 < L) (hdT : 0 ≤ dT) (hvar : 0 < linearFitVariance t)
    (ht : ∀ j : Fin M, t j ∈ Set.Icc t₀ (t₀ + L))
    (hf : ContDiffOn ℝ 2 f (Set.Icc t₀ (t₀ + max L dT)))
    (hM₂ : ∀ s ∈ Set.Icc t₀ (t₀ + max L dT),
      |iteratedDerivWithin 2 f (Set.Icc t₀ (t₀ + max L dT)) s| ≤ M₂) :
    |(linearFitIntercept t (fun j ↦ f (t j)) +
        linearFitSlope t (fun j ↦ f (t j)) * (t₀ + dT)) - f (t₀ + dT)| ≤
      (5 / 2 : ℝ) * M₂ * L ^ 2 + (3 / 2 : ℝ) * M₂ * L * dT + (1 / 2 : ℝ) * M₂ * dT ^ 2 := by
  let b : ℝ := t₀ + max L dT
  have hb_lt : t₀ < b := by dsimp only [b]; linarith [le_max_left L dT]
  let J : Set ℝ := Set.Icc t₀ (t₀ + L)
  let I : Set ℝ := Set.Icc t₀ b
  have hJI : J ⊆ I := Set.Icc_subset_Icc_right (by dsimp only [b]; linarith [le_max_left L dT])
  have hUJ : UniqueDiffOn ℝ J := uniqueDiffOn_Icc (by linarith)
  have hUI : UniqueDiffOn ℝ I := uniqueDiffOn_Icc hb_lt
  have hd1 : ∀ s ∈ J, derivWithin f J s = derivWithin f I s := fun s hs ↦
    ((hf.differentiableOn (by norm_num) s (hJI hs)).hasDerivWithinAt.mono hJI).derivWithin
      (hUJ s hs)
  have hdiff1 : DifferentiableOn ℝ (iteratedDerivWithin 1 f I) I :=
    hf.differentiableOn_iteratedDerivWithin (by norm_num) hUI
  have hd2 : ∀ s ∈ J, iteratedDerivWithin 2 f J s = iteratedDerivWithin 2 f I s := fun s hs ↦ by
    conv_lhs => rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
    conv_rhs => rw [iteratedDerivWithin_succ]
    exact (((hdiff1 s (hJI hs)).hasDerivWithinAt.mono hJI).congr
      (fun x hx ↦ by rw [iteratedDerivWithin_one]; exact hd1 x hx)
      (by rw [iteratedDerivWithin_one]; exact hd1 s hs)).derivWithin (hUJ s hs)
  let d₀ : ℝ := derivWithin f I t₀
  let g : ℝ → ℝ := fun x ↦ if x ≤ t₀ then f t₀ + (x - t₀) * d₀ else f x
  have hg_eq_I : Set.EqOn g f I := fun x hx ↦ by
    dsimp only [g]
    split_ifs with hle
    · have hx0 : x = t₀ := le_antisymm hle hx.1; subst hx0; ring
    · rfl
  have hg_c2 : ContDiffOn ℝ 2 g J := (hf.mono hJI).congr (hg_eq_I.mono hJI)
  have hg_d0 : HasDerivAt g d₀ t₀ := by
    have hleft : HasDerivWithinAt g d₀ (Set.Iic t₀) t₀ := by
      have hlin : HasDerivWithinAt (fun x ↦ f t₀ + (x - t₀) * d₀) d₀ (Set.Iic t₀) t₀ := by
        simpa using (((hasDerivWithinAt_id t₀ (Set.Iic t₀)).sub_const t₀).mul_const d₀).const_add
          (f t₀)
      exact hlin.congr (fun x (hx : x ≤ t₀) ↦ by simp [g, hx]) (by simp [g])
    have hright : HasDerivWithinAt g d₀ (Set.Ici t₀) t₀ := by
      have hf_r : HasDerivWithinAt f d₀ I t₀ :=
        (hf.differentiableOn (by norm_num) t₀ ⟨le_rfl, hb_lt.le⟩).hasDerivWithinAt
      have hsub : I ∈ nhdsWithin t₀ (Set.Ici t₀) := Icc_mem_nhdsGE hb_lt
      exact (hf_r.mono_of_mem_nhdsWithin hsub).congr_of_eventuallyEq
        (Filter.eventually_of_mem hsub fun x hx ↦ hg_eq_I hx) (hg_eq_I ⟨le_rfl, hb_lt.le⟩)
    have hunion := hleft.union hright
    rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion
  have hg_M2 : ∀ s ∈ J, |iteratedDerivWithin 2 g J s| ≤ M₂ := fun s hs ↦ by
    rw [iteratedDerivWithin_congr (hg_eq_I.mono hJI) hs, hd2 s hs]
    exact hM₂ s (hJI hs)
  have hfit_g := abs_linearFit_extrapolate_sub_euler_le
    (t_next := t₀ + dT) hL hvar ht hg_c2 hg_d0.differentiableAt hg_M2
  have hfn_t : (fun j : Fin M ↦ g (t j)) = fun j ↦ f (t j) :=
    funext fun j ↦ hg_eq_I (hJI (ht j))
  rw [hfn_t, hg_eq_I ⟨le_rfl, hb_lt.le⟩, hg_d0.deriv,
    show (t₀ + dT) - t₀ = dT by ring, abs_of_nonneg hdT] at hfit_g
  have htay_end : |(f t₀ + dT * d₀) - f (t₀ + dT)| ≤ M₂ * dT ^ 2 / 2 := by
    rw [abs_sub_comm]
    have ht := abs_sub_taylor_at_le (a := t₀) (x := t₀ + dT) hb_lt hf hM₂ ⟨le_rfl, hb_lt.le⟩
      ⟨by linarith, by dsimp only [b]; linarith [le_max_right L dT]⟩
    simpa [iteratedDerivWithin_one, d₀, show (t₀ + dT) - t₀ = dT by ring] using ht
  have htot := abs_sub_le
    (linearFitIntercept t (fun j ↦ f (t j)) + linearFitSlope t (fun j ↦ f (t j)) * (t₀ + dT))
    (f t₀ + dT * d₀) (f (t₀ + dT))
  linarith

private lemma abs_linearFit_extrapolate_sub_le {M : ℕ} {t y z : Fin M → ℝ} (t_next : ℝ) {δ : ℝ}
    (hvar : 0 < linearFitVariance t) (hyz : ∀ j : Fin M, |y j - z j| ≤ δ) :
    |(linearFitIntercept t y + linearFitSlope t y * t_next) -
        (linearFitIntercept t z + linearFitSlope t z * t_next)| ≤
      (1 + |t_next - sampleMean t| * (∑ j : Fin M, |t j - sampleMean t|) /
        linearFitVariance t) * δ := by
  have hM : 0 < M := by
    by_contra hle
    have hM0 : M = 0 := Nat.eq_zero_of_not_pos hle
    subst hM0
    simp [linearFitVariance_def] at hvar
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (hyz ⟨0, hM⟩)
  have hsum_t_zero : ∑ j : Fin M, (t j - sampleMean t) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      sampleMean_def, mul_div_cancel₀ _ hM_pos.ne', sub_self]
  have hcov_eq : ∀ w : Fin M → ℝ,
      linearFitCovariance t w = ∑ j : Fin M, (t j - sampleMean t) * w j := fun w ↦ by
    rw [linearFitCovariance_def]
    calc
      ∑ j : Fin M, (t j - sampleMean t) * (w j - sampleMean w)
          = ∑ j : Fin M, ((t j - sampleMean t) * w j - (t j - sampleMean t) * sampleMean w) :=
            Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (∑ j : Fin M, (t j - sampleMean t) * w j) -
            (∑ j : Fin M, (t j - sampleMean t)) * sampleMean w := by
            rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
      _ = ∑ j : Fin M, (t j - sampleMean t) * w j := by rw [hsum_t_zero, zero_mul, sub_zero]
  have hcov_diff : (∑ j : Fin M, (t j - sampleMean t) * (y j - z j)) =
      linearFitCovariance t y - linearFitCovariance t z := by
    rw [hcov_eq y, hcov_eq z, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hsplit :
      (linearFitIntercept t y + linearFitSlope t y * t_next) -
        (linearFitIntercept t z + linearFitSlope t z * t_next) =
      (∑ j : Fin M, (y j - z j)) / (M : ℝ) +
        ((t_next - sampleMean t) / linearFitVariance t) *
          ∑ j : Fin M, (t j - sampleMean t) * (y j - z j) := by
    have hy_mean : sampleMean y = (∑ j : Fin M, y j) / (M : ℝ) := sampleMean_def y
    have hz_mean : sampleMean z = (∑ j : Fin M, z j) / (M : ℝ) := sampleMean_def z
    rw [linearFitIntercept_def, linearFitIntercept_def, linearFitSlope_def, linearFitSlope_def,
      hy_mean, hz_mean, hcov_eq y, hcov_eq z]
    have hsub_y : (∑ j : Fin M, y j) - (∑ j : Fin M, z j) = ∑ j : Fin M, (y j - z j) := by
      rw [Finset.sum_sub_distrib]
    have hsub_cov : (∑ j : Fin M, (t j - sampleMean t) * y j) -
        (∑ j : Fin M, (t j - sampleMean t) * z j) =
        ∑ j : Fin M, (t j - sampleMean t) * (y j - z j) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    linear_combination (1 / (M : ℝ)) * hsub_y +
      ((t_next - sampleMean t) / linearFitVariance t) * hsub_cov
  have hmean_le : |(∑ j : Fin M, (y j - z j)) / (M : ℝ)| ≤ δ := by
    rw [abs_div, abs_of_pos hM_pos, div_le_iff₀ hM_pos]
    calc
      |∑ j : Fin M, (y j - z j)| ≤ ∑ j : Fin M, |y j - z j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin M, δ := Finset.sum_le_sum fun j _ ↦ hyz j
      _ = δ * (M : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  have hcov_le :
      |((t_next - sampleMean t) / linearFitVariance t) *
          ∑ j : Fin M, (t j - sampleMean t) * (y j - z j)| ≤
        (|t_next - sampleMean t| * (∑ j : Fin M, |t j - sampleMean t|) /
          linearFitVariance t) * δ := by
    rw [abs_mul, abs_div, abs_of_pos hvar]
    have hsum_le : |∑ j : Fin M, (t j - sampleMean t) * (y j - z j)| ≤
        (∑ j : Fin M, |t j - sampleMean t|) * δ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hyz j) (abs_nonneg _)
    calc
      (|t_next - sampleMean t| / linearFitVariance t) *
          |∑ j : Fin M, (t j - sampleMean t) * (y j - z j)|
          ≤ (|t_next - sampleMean t| / linearFitVariance t) *
              ((∑ j : Fin M, |t j - sampleMean t|) * δ) :=
            mul_le_mul_of_nonneg_left hsum_le (div_nonneg (abs_nonneg _) hvar.le)
      _ = (|t_next - sampleMean t| * (∑ j : Fin M, |t j - sampleMean t|) /
            linearFitVariance t) * δ := by ring
  rw [hsplit]
  exact (abs_add_le _ _).trans (by linarith)

private lemma sum_range_cast_eq (K : ℕ) :
    (∑ j ∈ Finset.range (K + 1), (j : ℝ)) = (K : ℝ) * ((K : ℝ) + 1) / 2 := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma sum_range_centered_sq_eq (K : ℕ) :
    (∑ j ∈ Finset.range (K + 1), (2 * (j : ℝ) - (K : ℝ)) ^ 2) =
      (K : ℝ) * ((K : ℝ) + 1) * ((K : ℝ) + 2) / 3 := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hdecomp :
        (∑ j ∈ Finset.range (k + 1), (2 * (j : ℝ) - ((k + 1 : ℕ) : ℝ)) ^ 2) =
          (∑ j ∈ Finset.range (k + 1), (2 * (j : ℝ) - (k : ℝ)) ^ 2) -
            2 * (∑ j ∈ Finset.range (k + 1), (2 * (j : ℝ) - (k : ℝ))) +
            (∑ _j ∈ Finset.range (k + 1), (1 : ℝ)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      push_cast
      ring
    have h2j : (∑ j ∈ Finset.range (k + 1), 2 * (j : ℝ)) =
        2 * ∑ j ∈ Finset.range (k + 1), (j : ℝ) := by
      rw [Finset.mul_sum]
    have hlin : (∑ j ∈ Finset.range (k + 1), (2 * (j : ℝ) - (k : ℝ))) = 0 := by
      rw [Finset.sum_sub_distrib, h2j, sum_range_cast_eq,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast
      ring
    rw [hdecomp, ih, hlin, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, mul_zero,
      sub_zero]
    push_cast
    ring

private lemma sampleMean_shortTimeGrid (t₀ dt : ℝ) (K : ℕ) :
    sampleMean (fun j : Fin (K + 1) ↦ shortTimeGrid t₀ dt j) = t₀ + (K : ℝ) * dt / 2 := by
  have hK1 : ((K + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero K)
  rw [sampleMean_def, Fin.sum_univ_eq_sum_range]
  simp_rw [shortTimeGrid_apply, Finset.sum_add_distrib, ← Finset.sum_mul, sum_range_cast_eq,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp [hK1]
  push_cast
  ring

private lemma linearFitVariance_shortTimeGrid_eq (t₀ dt : ℝ) (K : ℕ) :
    linearFitVariance (fun j : Fin (K + 1) ↦ shortTimeGrid t₀ dt j) =
      (K : ℝ) * ((K : ℝ) + 1) * ((K : ℝ) + 2) * dt ^ 2 / 12 := by
  rw [linearFitVariance_def, sampleMean_shortTimeGrid t₀ dt K]
  simp_rw [shortTimeGrid_apply]
  rw [Fin.sum_univ_eq_sum_range
    (fun j : ℕ ↦ (t₀ + (j : ℝ) * dt - (t₀ + (K : ℝ) * dt / 2)) ^ 2) (K + 1)]
  have hsum :
      (∑ j ∈ Finset.range (K + 1), (t₀ + (j : ℝ) * dt - (t₀ + (K : ℝ) * dt / 2)) ^ 2) =
        (dt ^ 2 / 4) * ∑ j ∈ Finset.range (K + 1), (2 * (j : ℝ) - (K : ℝ)) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum, sum_range_centered_sq_eq]
  ring

/-- Uniform-grid linear least-squares extrapolation sensitivity bound with explicit amplification
factor `1 + 6 * |t_next - (t₀ + L / 2)| / L`. -/
theorem abs_linearFit_extrapolate_shortTimeGrid_sub_le {t₀ dt : ℝ} (t_next : ℝ) {δ : ℝ} {K : ℕ}
    (hK : 0 < K) (hdt : 0 < dt) {y z : Fin (K + 1) → ℝ}
    (hyz : ∀ j : Fin (K + 1), |y j - z j| ≤ δ) :
    let t : Fin (K + 1) → ℝ := fun j ↦ shortTimeGrid t₀ dt j
    let L : ℝ := (K : ℝ) * dt
    |(linearFitIntercept t y + linearFitSlope t y * t_next) -
        (linearFitIntercept t z + linearFitSlope t z * t_next)| ≤
      (1 + 6 * |t_next - (t₀ + L / 2)| / L) * δ := by
  intro t L
  have hvar : 0 < linearFitVariance t := linearFitVariance_shortTimeGrid_pos hK hdt.ne'
  have hbase := abs_linearFit_extrapolate_sub_le t_next hvar hyz
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (hyz ⟨0, Nat.succ_pos K⟩)
  have hmean : sampleMean t = t₀ + L / 2 := sampleMean_shortTimeGrid t₀ dt K
  have hL_pos : 0 < L := mul_pos (Nat.cast_pos.mpr hK) hdt
  have hsum_abs : (∑ j : Fin (K + 1), |t j - sampleMean t|) ≤
      ((K + 1 : ℕ) : ℝ) * (L / 2) := by
    have hterm : ∀ j : Fin (K + 1), |t j - sampleMean t| ≤ L / 2 := fun j ↦ by
      rw [hmean]
      dsimp only [t, L]
      rw [shortTimeGrid_apply, show t₀ + (j : ℝ) * dt - (t₀ + (K : ℝ) * dt / 2) =
        ((j : ℝ) - (K : ℝ) / 2) * dt by ring]
      have hj_le : (j : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.le_of_lt_succ j.2
      have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j.1
      have hlo : -((K : ℝ) * dt / 2) ≤ ((j : ℝ) - (K : ℝ) / 2) * dt := by
        rw [show -((K : ℝ) * dt / 2) = -((K : ℝ) / 2) * dt by ring]
        exact mul_le_mul_of_nonneg_right (by linarith) hdt.le
      have hhi : ((j : ℝ) - (K : ℝ) / 2) * dt ≤ (K : ℝ) * dt / 2 := by
        rw [show (K : ℝ) * dt / 2 = ((K : ℝ) / 2) * dt by ring]
        exact mul_le_mul_of_nonneg_right (by linarith) hdt.le
      exact abs_le.mpr ⟨hlo, hhi⟩
    calc
      ∑ j : Fin (K + 1), |t j - sampleMean t|
          ≤ ∑ _j : Fin (K + 1), (L / 2) := Finset.sum_le_sum fun j _ ↦ hterm j
      _ = ((K + 1 : ℕ) : ℝ) * (L / 2) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hvar_ge : ((K + 1 : ℕ) : ℝ) * L ^ 2 / 12 ≤ linearFitVariance t := by
    dsimp only [t, L]
    rw [linearFitVariance_shortTimeGrid_eq]
    have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
    have hK2 : (K : ℝ) ≤ (K : ℝ) + 2 := by linarith
    have h1 : ((K + 1 : ℕ) : ℝ) * ((K : ℝ) * dt) ^ 2 * (K : ℝ) ≤
        ((K + 1 : ℕ) : ℝ) * ((K : ℝ) * dt) ^ 2 * ((K : ℝ) + 2) :=
      mul_le_mul_of_nonneg_left hK2 (by positivity)
    have h3 : ((K + 1 : ℕ) : ℝ) * ((K : ℝ) * dt) ^ 2 * (K : ℝ) ≤
        ((K : ℝ) * ((K : ℝ) + 1) * ((K : ℝ) + 2) * dt ^ 2) * (K : ℝ) := by
      calc
        ((K + 1 : ℕ) : ℝ) * ((K : ℝ) * dt) ^ 2 * (K : ℝ)
            ≤ ((K + 1 : ℕ) : ℝ) * ((K : ℝ) * dt) ^ 2 * ((K : ℝ) + 2) := h1
        _ = ((K : ℝ) * ((K : ℝ) + 1) * ((K : ℝ) + 2) * dt ^ 2) * (K : ℝ) := by
              push_cast; ring
    linarith [le_of_mul_le_mul_right h3 hK_pos]
  have hratio : (∑ j : Fin (K + 1), |t j - sampleMean t|) / linearFitVariance t ≤ 6 / L := by
    rw [div_le_div_iff₀ hvar hL_pos]
    calc
      (∑ j : Fin (K + 1), |t j - sampleMean t|) * L
          ≤ (((K + 1 : ℕ) : ℝ) * (L / 2)) * L :=
            mul_le_mul_of_nonneg_right hsum_abs hL_pos.le
      _ = 6 * (((K + 1 : ℕ) : ℝ) * L ^ 2 / 12) := by ring
      _ ≤ 6 * linearFitVariance t := mul_le_mul_of_nonneg_left hvar_ge (by norm_num)
  have hcoef :
      1 + |t_next - sampleMean t| * (∑ j : Fin (K + 1), |t j - sampleMean t|) /
          linearFitVariance t ≤
        1 + 6 * |t_next - (t₀ + L / 2)| / L := by
    have hratio' : (∑ j : Fin (K + 1), |t j - (t₀ + L / 2)|) / linearFitVariance t ≤ 6 / L := by
      rwa [← hmean]
    rw [hmean, mul_div_assoc]
    have hmul : |t_next - (t₀ + L / 2)| *
        ((∑ j : Fin (K + 1), |t j - (t₀ + L / 2)|) / linearFitVariance t) ≤
        6 * |t_next - (t₀ + L / 2)| / L := by
      calc
        |t_next - (t₀ + L / 2)| *
            ((∑ j : Fin (K + 1), |t j - (t₀ + L / 2)|) / linearFitVariance t)
            ≤ |t_next - (t₀ + L / 2)| * (6 / L) :=
              mul_le_mul_of_nonneg_left hratio' (abs_nonneg _)
        _ = 6 * |t_next - (t₀ + L / 2)| / L := by ring
    exact add_le_add_right hmul 1
  exact hbase.trans (mul_le_mul_of_nonneg_right hcoef hδ)

private lemma two_pi_pos_local : (0 : ℝ) < 2 * Real.pi := by positivity

private lemma findWrappedAngle_polar_mod_local {r θ : ℝ} (hr : 0 < r) :
    ∃ m : ℤ, findWrappedAngle (r * Real.cos θ) (r * Real.sin θ) =
      θ + (m : ℝ) * (2 * Real.pi) := by
  let θw : ℝ := toIocMod two_pi_pos_local (-Real.pi) θ
  let q : ℤ := toIocDiv two_pi_pos_local (-Real.pi) θ
  have hmem : θw ∈ Set.Ioc (-Real.pi) Real.pi := by
    simpa [θw, show -Real.pi + 2 * Real.pi = Real.pi by ring] using
      toIocMod_mem_Ioc two_pi_pos_local (-Real.pi) θ
  have hdecomp : θ = θw + (q : ℝ) * (2 * Real.pi) := by
    have h := (toIocMod_add_toIocDiv_zsmul two_pi_pos_local (-Real.pi) θ).symm
    rwa [zsmul_eq_mul] at h
  refine ⟨-q, ?_⟩
  rw [findWrappedAngle_apply,
    show Real.cos θ = Real.cos θw by rw [hdecomp, Real.cos_add_int_mul_two_pi],
    show Real.sin θ = Real.sin θw by rw [hdecomp, Real.sin_add_int_mul_two_pi],
    Real.arctan2_mul_sin_cos hr hmem]
  push_cast
  linarith

private lemma polar_perturbation_rep {u v r θ δ : ℝ}
    (hdist : Real.sqrt ((u - r * Real.cos θ) ^ 2 + (v - r * Real.sin θ) ^ 2) ≤ δ)
    (hr : 2 * δ < r) :
    ∃ R α : ℝ, 0 < R ∧ u = R * Real.cos (θ + α) ∧ v = R * Real.sin (θ + α) ∧
      |α| ≤ 2 * δ / r := by
  have hδ : 0 ≤ δ := (Real.sqrt_nonneg _).trans hdist
  have hr_pos : 0 < r := by linarith
  let du : ℝ := u - r * Real.cos θ
  let dv : ℝ := v - r * Real.sin θ
  let c : ℝ := u * Real.cos θ + v * Real.sin θ
  let s : ℝ := -u * Real.sin θ + v * Real.cos θ
  have hc_sub : c - r = du * Real.cos θ + dv * Real.sin θ := by
    dsimp only [c, du, dv]
    have hcs := Real.cos_sq_add_sin_sq θ
    calc
      u * Real.cos θ + v * Real.sin θ - r
          = u * Real.cos θ + v * Real.sin θ - r * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by
            rw [hcs, mul_one]
      _ = (u - r * Real.cos θ) * Real.cos θ + (v - r * Real.sin θ) * Real.sin θ := by ring
  have hs_eq : s = -du * Real.sin θ + dv * Real.cos θ := by
    dsimp only [s, du, dv]
    ring
  have hsq_le : du ^ 2 + dv ^ 2 ≤ δ ^ 2 := by
    have hsq := Real.sq_sqrt (add_nonneg (sq_nonneg du) (sq_nonneg dv))
    nlinarith [sq_le_sq' (by linarith [Real.sqrt_nonneg (du ^ 2 + dv ^ 2)]) hdist]
  have hcs_id : (du * Real.cos θ + dv * Real.sin θ) ^ 2 ≤ du ^ 2 + dv ^ 2 := by
    have hcs := Real.cos_sq_add_sin_sq θ
    have hnonneg : 0 ≤ (du * Real.sin θ - dv * Real.cos θ) ^ 2 := sq_nonneg _
    nlinarith
  have hsc_id : (-du * Real.sin θ + dv * Real.cos θ) ^ 2 ≤ du ^ 2 + dv ^ 2 := by
    have hcs := Real.cos_sq_add_sin_sq θ
    have hnonneg : 0 ≤ (du * Real.cos θ + dv * Real.sin θ) ^ 2 := sq_nonneg _
    nlinarith
  have hc_abs : |c - r| ≤ δ := by
    rw [hc_sub, ← Real.sqrt_sq_eq_abs]
    exact (Real.sqrt_le_sqrt (hcs_id.trans hsq_le)).trans_eq (Real.sqrt_sq hδ)
  have hs_abs : |s| ≤ δ := by
    rw [hs_eq, ← Real.sqrt_sq_eq_abs]
    exact (Real.sqrt_le_sqrt (hsc_id.trans hsq_le)).trans_eq (Real.sqrt_sq hδ)
  have hc_ge : r / 2 < c := by linarith [(abs_le.mp hc_abs).1]
  have hc_pos : 0 < c := by linarith
  let R : ℝ := Real.sqrt (c ^ 2 + s ^ 2)
  let α : ℝ := Real.arctan (s / c)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have h1sc : Real.sqrt (1 + (s / c) ^ 2) = R / c := by
    rw [show 1 + (s / c) ^ 2 = (c ^ 2 + s ^ 2) / c ^ 2 by field_simp [hc_pos.ne'],
      Real.sqrt_div (by positivity), Real.sqrt_sq hc_pos.le]
  have hRcos : R * Real.cos α = c := by
    dsimp only [α]
    rw [Real.cos_arctan, h1sc]
    field_simp [hc_pos.ne', hR_pos.ne']
  have hRsin : R * Real.sin α = s := by
    dsimp only [α]
    rw [Real.sin_arctan, h1sc]
    field_simp [hc_pos.ne', hR_pos.ne']
  refine ⟨R, α, hR_pos, ?_, ?_, ?_⟩
  · symm
    rw [Real.cos_add, mul_sub,
      show R * (Real.cos θ * Real.cos α) = (R * Real.cos α) * Real.cos θ by ring,
      show R * (Real.sin θ * Real.sin α) = (R * Real.sin α) * Real.sin θ by ring, hRcos, hRsin]
    dsimp only [c, s]
    have hcs := Real.cos_sq_add_sin_sq θ
    calc
      (u * Real.cos θ + v * Real.sin θ) * Real.cos θ -
          (-u * Real.sin θ + v * Real.cos θ) * Real.sin θ
          = u * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = u := by rw [hcs, mul_one]
  · symm
    rw [Real.sin_add, mul_add,
      show R * (Real.sin θ * Real.cos α) = (R * Real.cos α) * Real.sin θ by ring,
      show R * (Real.cos θ * Real.sin α) = (R * Real.sin α) * Real.cos θ by ring, hRcos, hRsin]
    dsimp only [c, s]
    have hcs := Real.cos_sq_add_sin_sq θ
    calc
      (u * Real.cos θ + v * Real.sin θ) * Real.sin θ +
          (-u * Real.sin θ + v * Real.cos θ) * Real.cos θ
          = v * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = v := by rw [hcs, mul_one]
  · refine (abs_arctan_le_abs (s / c)).trans ?_
    rw [abs_div, abs_of_pos hc_pos, div_le_div_iff₀ hc_pos hr_pos]
    calc
      |s| * r ≤ δ * r := mul_le_mul_of_nonneg_right hs_abs hr_pos.le
      _ = 2 * δ * (r / 2) := by ring
      _ ≤ 2 * δ * c := mul_le_mul_of_nonneg_left hc_ge.le (by positivity)

/-- Quantitative unwrapped phase perturbation bounds under bounded Cartesian trajectory error `δ`
when the exact amplitude is bounded below by `r_min > 2 * δ`. -/
theorem findPhi_perturbation_bounds {u_ex v_ex u_num v_num r_ex θ_ex : ℕ → ℝ}
    {eps r_min δ : ℝ} {K : ℕ}
    (heps : 0 < eps) (hr_min : 0 < r_min) (hδ_r : 2 * δ < r_min)
    (hex : ∀ j ≤ K, u_ex j = r_ex j * Real.cos (θ_ex j) ∧ v_ex j = r_ex j * Real.sin (θ_ex j) ∧
      r_min ≤ r_ex j)
    (hdist : ∀ j ≤ K, Real.sqrt ((u_num j - u_ex j) ^ 2 + (v_num j - v_ex j) ^ 2) ≤ δ)
    (hstep : ∀ j < K, |θ_ex (j + 1) - θ_ex j| + 4 * δ / r_min < Real.pi) :
    (∀ j ≤ K,
      |(findPhi u_num v_num eps j - findPhi u_num v_num eps 0) -
          (eps * (θ_ex j - θ_ex 0))| ≤
        4 * eps * δ / r_min) ∧
    (|findWrappedAngle (u_ex 0) (v_ex 0)| + 2 * δ / r_min < Real.pi →
      ∀ j ≤ K,
        |findPhi u_num v_num eps j -
            eps * (findWrappedAngle (u_ex 0) (v_ex 0) + (θ_ex j - θ_ex 0))| ≤
          2 * eps * δ / r_min) := by
  have hδ : 0 ≤ δ := (Real.sqrt_nonneg _).trans (hdist 0 (Nat.zero_le K))
  have hpert : ∀ j : ℕ, ∃ R α : ℝ, j ≤ K →
      0 < R ∧ u_num j = R * Real.cos (θ_ex j + α) ∧ v_num j = R * Real.sin (θ_ex j + α) ∧
        |α| ≤ 2 * δ / r_min := by
    intro j
    by_cases hj : j ≤ K
    · obtain ⟨hu, hv, hrj⟩ := hex j hj
      have hd := hdist j hj
      rw [hu, hv] at hd
      obtain ⟨R, α, hR, hu_n, hv_n, hα⟩ := polar_perturbation_rep hd (lt_of_lt_of_le hδ_r hrj)
      refine ⟨R, α, fun _ ↦ ⟨hR, hu_n, hv_n, ?_⟩⟩
      exact hα.trans (div_le_div_of_nonneg_left (by positivity) hr_min hrj)
    · exact ⟨1, 0, fun h ↦ False.elim (hj h)⟩
  choose R α hRα using hpert
  let w : ℕ → ℝ := fun j ↦ findWrappedAngle (u_num j) (v_num j)
  let θ_num : ℕ → ℝ := fun j ↦ θ_ex j + α j
  have h0_prop := hRα 0 (Nat.zero_le K)
  obtain ⟨m₀, hm₀⟩ := findWrappedAngle_polar_mod_local (θ := θ_num 0) h0_prop.1
  have hw0 : w 0 = θ_num 0 + (m₀ : ℝ) * (2 * Real.pi) := by
    dsimp only [w, θ_num]
    rw [h0_prop.2.1, h0_prop.2.2.1]
    exact hm₀
  let θ_shift : ℕ → ℝ := fun j ↦ θ_num j + (m₀ : ℝ) * (2 * Real.pi)
  have hmod : ∀ j ≤ K, ∃ m : ℤ, w j = θ_shift j + (m : ℝ) * (2 * Real.pi) := fun j hj ↦ by
    have hj_prop := hRα j hj
    obtain ⟨mj, hmj⟩ := findWrappedAngle_polar_mod_local (θ := θ_num j) hj_prop.1
    refine ⟨mj - m₀, ?_⟩
    dsimp only [w, θ_shift, θ_num]
    rw [hj_prop.2.1, hj_prop.2.2.1, hmj]
    push_cast
    ring
  have hstep_shift : ∀ j < K, |θ_shift (j + 1) - θ_shift j| < Real.pi := fun j hj ↦ by
    have hα1 := (hRα (j + 1) (Nat.succ_le_of_lt hj)).2.2.2
    have hα0 := (hRα j hj.le).2.2.2
    have hdiff : θ_shift (j + 1) - θ_shift j = (θ_ex (j + 1) - θ_ex j) + (α (j + 1) - α j) := by
      dsimp only [θ_shift, θ_num]
      ring
    rw [hdiff]
    have htri : |θ_ex (j + 1) - θ_ex j + (α (j + 1) - α j)| ≤
        |θ_ex (j + 1) - θ_ex j| + (|α (j + 1) - 0| + |0 - α j|) :=
      (abs_add_le (θ_ex (j + 1) - θ_ex j) (α (j + 1) - α j)).trans
        (add_le_add le_rfl (abs_sub_le (α (j + 1)) 0 (α j)))
    rw [sub_zero, zero_sub, abs_neg] at htri
    have hα_sum : |α (j + 1)| + |α j| ≤ 4 * δ / r_min := by
      calc
        |α (j + 1)| + |α j| ≤ 2 * δ / r_min + 2 * δ / r_min := add_le_add hα1 hα0
        _ = 4 * δ / r_min := by ring
    linarith [hstep j hj]
  have hunwrap := unwrapAngles_recover_le hw0 hmod hstep_shift
  refine ⟨fun j hj ↦ ?_, fun hw0_cut j hj ↦ ?_⟩
  · have hj_eq : findPhi u_num v_num eps j = eps * θ_shift j := by
      rw [findPhi_apply]
      exact congrArg (eps * ·) (hunwrap j hj)
    have h0_eq : findPhi u_num v_num eps 0 = eps * θ_shift 0 := by
      rw [findPhi_apply]
      exact congrArg (eps * ·) (hunwrap 0 (Nat.zero_le K))
    have hsub_eq : (findPhi u_num v_num eps j - findPhi u_num v_num eps 0) -
        (eps * (θ_ex j - θ_ex 0)) = eps * (α j - α 0) := by
      rw [hj_eq, h0_eq]
      dsimp only [θ_shift, θ_num]
      ring
    rw [hsub_eq, abs_mul, abs_of_pos heps]
    have hαj := (hRα j hj).2.2.2
    have hα0 := h0_prop.2.2.2
    have hα_sub : |α j - α 0| ≤ 4 * δ / r_min := by
      calc
        |α j - α 0| ≤ |α j - 0| + |0 - α 0| := abs_sub_le (α j) 0 (α 0)
        _ = |α j| + |α 0| := by rw [sub_zero, zero_sub, abs_neg]
        _ ≤ 2 * δ / r_min + 2 * δ / r_min := add_le_add hαj hα0
        _ = 4 * δ / r_min := by ring
    calc
      eps * |α j - α 0| ≤ eps * (4 * δ / r_min) := mul_le_mul_of_nonneg_left hα_sub heps.le
      _ = 4 * eps * δ / r_min := by ring
  · let w₀ : ℝ := findWrappedAngle (u_ex 0) (v_ex 0)
    have hex0 := hex 0 (Nat.zero_le K)
    have hr0_pos : 0 < r_ex 0 := lt_of_lt_of_le hr_min hex0.2.2
    obtain ⟨m_ex, hm_ex⟩ := findWrappedAngle_polar_mod_local (θ := θ_ex 0) hr0_pos
    have hw₀_eq : w₀ = θ_ex 0 + (m_ex : ℝ) * (2 * Real.pi) := by
      dsimp only [w₀]
      rw [hex0.1, hex0.2.1]
      exact hm_ex
    have hα0 := h0_prop.2.2.2
    have hw0_plus_mem : w₀ + α 0 ∈ Set.Ioc (-Real.pi) Real.pi := by
      have hlt : |w₀ + α 0| < Real.pi := (abs_add_le w₀ (α 0)).trans_lt (by
        change |findWrappedAngle (u_ex 0) (v_ex 0)| + |α 0| < Real.pi
        linarith)
      exact ⟨(abs_lt.mp hlt).1, (abs_lt.mp hlt).2.le⟩
    have hw0_num_eq : w 0 = w₀ + α 0 := by
      dsimp only [w]
      have hcos0 : Real.cos (θ_ex 0 + α 0) = Real.cos (w₀ + α 0) := by
        rw [show θ_ex 0 + α 0 = (w₀ + α 0) + ((-m_ex : ℤ) : ℝ) * (2 * Real.pi) by
          rw [hw₀_eq]; push_cast; ring, Real.cos_add_int_mul_two_pi]
      have hsin0 : Real.sin (θ_ex 0 + α 0) = Real.sin (w₀ + α 0) := by
        rw [show θ_ex 0 + α 0 = (w₀ + α 0) + ((-m_ex : ℤ) : ℝ) * (2 * Real.pi) by
          rw [hw₀_eq]; push_cast; ring, Real.sin_add_int_mul_two_pi]
      rw [h0_prop.2.1, h0_prop.2.2.1, hcos0, hsin0,
        findWrappedAngle_apply, Real.arctan2_mul_sin_cos h0_prop.1 hw0_plus_mem]
    have hbase0 : θ_ex 0 + (m₀ : ℝ) * (2 * Real.pi) = w₀ := by
      have h0_eq : θ_ex 0 + α 0 + (m₀ : ℝ) * (2 * Real.pi) = w₀ + α 0 := by
        simpa [θ_num] using hw0.symm.trans hw0_num_eq
      linarith
    have hj_eq : findPhi u_num v_num eps j = eps * (w₀ + (θ_ex j - θ_ex 0) + α j) := by
      rw [findPhi_apply, hunwrap j hj]
      dsimp only [θ_shift, θ_num]
      rw [show θ_ex j + α j + (m₀ : ℝ) * (2 * Real.pi) =
        (θ_ex 0 + (m₀ : ℝ) * (2 * Real.pi)) + (θ_ex j - θ_ex 0) + α j by ring, hbase0]
    rw [hj_eq, show eps * (w₀ + (θ_ex j - θ_ex 0) + α j) - eps * (w₀ + (θ_ex j - θ_ex 0)) =
      eps * α j by ring, abs_mul, abs_of_pos heps]
    calc
      eps * |α j| ≤ eps * (2 * δ / r_min) :=
        mul_le_mul_of_nonneg_left (hRα j hj).2.2.2 heps.le
      _ = 2 * eps * δ / r_min := by ring

/-- Explicit-winding phase-adjustment perturbation bound tracking the specific winding integer
`mz : ℤ` from `hphase_init` (needed when smoothing `phiAdj` on discrete grids where the kernel
mass differs slightly from `1`). -/
theorem phiAdj_perturbation_bounds_at {u_ex v_ex u_num v_num r_ex phi_ex : ℕ → ℝ}
    {eps a_min δ δ_prev phiPrev : ℝ} {K stepIdx : ℕ} {mz : ℤ}
    (heps : 0 < eps) (ha_min : 0 < a_min) (hδ_r : 2 * δ < Real.sqrt 2 * a_min)
    (hex : ∀ j ≤ K,
      u_ex j = r_ex j * Real.cos (phi_ex j / eps) ∧
      v_ex j = r_ex j * Real.sin (phi_ex j / eps) ∧
      Real.sqrt 2 * a_min ≤ r_ex j)
    (hdist : ∀ j ≤ K, Real.sqrt ((u_num j - u_ex j) ^ 2 + (v_num j - v_ex j) ^ 2) ≤ δ)
    (hstep : ∀ j < K,
      |phi_ex (j + 1) - phi_ex j| / eps + 2 * Real.sqrt 2 * δ / a_min < Real.pi)
    (hphase_init :
      (stepIdx = 0 ∧
        phi_ex 0 / eps + (mz : ℝ) * (2 * Real.pi) ∈ Set.Ioc (-Real.pi) Real.pi ∧
        |findWrappedAngle (u_ex 0) (v_ex 0)| + Real.sqrt 2 * δ / a_min < Real.pi) ∨
      (stepIdx ≠ 0 ∧ 0 ≤ δ_prev ∧
        |phiPrev - (phi_ex 0 + (mz : ℝ) * (2 * Real.pi * eps))| ≤ δ_prev)) :
    let phiRaw := findPhi u_num v_num eps
    let phiAdj : ℕ → ℝ := fun j ↦ if stepIdx = 0 then phiRaw j else phiRaw j - phiRaw 0 + phiPrev
    let δ_phi := if stepIdx = 0 then Real.sqrt 2 * δ / a_min
      else 2 * Real.sqrt 2 * δ / a_min + δ_prev / eps
    ∀ j ≤ K, |phiAdj j - (phi_ex j + (mz : ℝ) * (2 * Real.pi * eps))| ≤ eps * δ_phi := by
  intro phiRaw phiAdj δ_phi
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := by positivity
  have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h4_eq : 4 * δ / (Real.sqrt 2 * a_min) = 2 * Real.sqrt 2 * δ / a_min := by
    calc
      4 * δ / (Real.sqrt 2 * a_min)
          = 2 * (Real.sqrt 2 ^ 2) * δ / (Real.sqrt 2 * a_min) := by rw [hsqrt2_sq]; ring
      _ = 2 * Real.sqrt 2 * δ / a_min := by field_simp [hsqrt2_ne, ha_min.ne']
  have h2_eq : 2 * δ / (Real.sqrt 2 * a_min) = Real.sqrt 2 * δ / a_min := by
    calc
      2 * δ / (Real.sqrt 2 * a_min)
          = Real.sqrt 2 ^ 2 * δ / (Real.sqrt 2 * a_min) := by rw [hsqrt2_sq]
      _ = Real.sqrt 2 * δ / a_min := by field_simp [hsqrt2_ne, ha_min.ne']
  let θ_ex : ℕ → ℝ := fun j ↦ phi_ex j / eps
  have hstep_θ : ∀ j < K, |θ_ex (j + 1) - θ_ex j| + 4 * δ / (Real.sqrt 2 * a_min) < Real.pi :=
    fun j hj ↦ by
      have hdiff : |θ_ex (j + 1) - θ_ex j| = |phi_ex (j + 1) - phi_ex j| / eps := by
        dsimp only [θ_ex]
        rw [← sub_div, abs_div, abs_of_pos heps]
      rw [hdiff, h4_eq]
      exact hstep j hj
  obtain ⟨hsub_b, habs_b⟩ := findPhi_perturbation_bounds heps (by positivity) hδ_r
    hex hdist hstep_θ
  rcases hphase_init with ⟨rfl, hmem_mz, hcut⟩ | ⟨hstep_ne, _, hprev_b⟩
  · intro j hj
    have hex0 := hex 0 (Nat.zero_le K)
    have hr0_pos : 0 < r_ex 0 := lt_of_lt_of_le (by positivity) hex0.2.2
    let θw : ℝ := phi_ex 0 / eps + (mz : ℝ) * (2 * Real.pi)
    have hw₀_eq : findWrappedAngle (u_ex 0) (v_ex 0) = θw := by
      rw [hex0.1, hex0.2.1, findWrappedAngle_apply,
        show Real.cos (phi_ex 0 / eps) = Real.cos θw by simp [θw],
        show Real.sin (phi_ex 0 / eps) = Real.sin θw by simp [θw],
        Real.arctan2_mul_sin_cos hr0_pos hmem_mz]
    have hcut' : |findWrappedAngle (u_ex 0) (v_ex 0)| +
        2 * δ / (Real.sqrt 2 * a_min) < Real.pi := by
      rwa [h2_eq]
    have hj_b := habs_b hcut' j hj
    have harg_eq : eps * (findWrappedAngle (u_ex 0) (v_ex 0) + (θ_ex j - θ_ex 0)) =
        phi_ex j + (mz : ℝ) * (2 * Real.pi * eps) := by
      rw [hw₀_eq]
      dsimp only [θw, θ_ex]
      field_simp [heps.ne']
      ring
    have hphi_eq : phiAdj j = phiRaw j := by simp [phiAdj]
    have hδ_eq : eps * δ_phi = 2 * eps * δ / (Real.sqrt 2 * a_min) := by
      simp only [δ_phi, ↓reduceIte]
      rw [← h2_eq]
      ring
    rw [hphi_eq, hδ_eq, ← harg_eq]
    exact hj_b
  · intro j hj
    have hj_b := hsub_b j hj
    have harg_eq : eps * (θ_ex j - θ_ex 0) = phi_ex j - phi_ex 0 := by
      dsimp only [θ_ex]
      field_simp [heps.ne']
    rw [harg_eq] at hj_b
    have hphi_eq : phiAdj j = (phiRaw j - phiRaw 0) + phiPrev := by
      simp [phiAdj, hstep_ne]
    have hsplit : phiAdj j - (phi_ex j + (mz : ℝ) * (2 * Real.pi * eps)) =
        ((phiRaw j - phiRaw 0) - (phi_ex j - phi_ex 0)) +
          (phiPrev - (phi_ex 0 + (mz : ℝ) * (2 * Real.pi * eps))) := by
      rw [hphi_eq]
      ring
    have hδ_eq : eps * δ_phi = 4 * eps * δ / (Real.sqrt 2 * a_min) + δ_prev := by
      dsimp only [δ_phi]
      by_cases h0 : stepIdx = 0
      · exact False.elim (hstep_ne h0)
      · simp only [h0, ↓reduceIte]
        rw [← h4_eq]
        field_simp [heps.ne']
    rw [hsplit, hδ_eq]
    exact (abs_add_le _ _).trans (add_le_add hj_b hprev_b)

/-- Unified step-0 and continuation phase-adjustment perturbation bound for `wkbStepZeroEig` and
`wkbStepVdp`. -/
theorem phiAdj_perturbation_bounds {u_ex v_ex u_num v_num r_ex phi_ex : ℕ → ℝ}
    {eps a_min δ δ_prev phiPrev : ℝ} {K stepIdx : ℕ}
    (heps : 0 < eps) (ha_min : 0 < a_min) (hδ_r : 2 * δ < Real.sqrt 2 * a_min)
    (hex : ∀ j ≤ K,
      u_ex j = r_ex j * Real.cos (phi_ex j / eps) ∧
      v_ex j = r_ex j * Real.sin (phi_ex j / eps) ∧
      Real.sqrt 2 * a_min ≤ r_ex j)
    (hdist : ∀ j ≤ K, Real.sqrt ((u_num j - u_ex j) ^ 2 + (v_num j - v_ex j) ^ 2) ≤ δ)
    (hstep : ∀ j < K,
      |phi_ex (j + 1) - phi_ex j| / eps + 2 * Real.sqrt 2 * δ / a_min < Real.pi)
    (hphase_init :
      (stepIdx = 0 ∧
        |findWrappedAngle (u_ex 0) (v_ex 0)| + Real.sqrt 2 * δ / a_min < Real.pi) ∨
      (stepIdx ≠ 0 ∧ 0 ≤ δ_prev ∧ ∃ m : ℤ,
        |phiPrev - (phi_ex 0 + (m : ℝ) * (2 * Real.pi * eps))| ≤ δ_prev)) :
    let phiRaw := findPhi u_num v_num eps
    let phiAdj : ℕ → ℝ := fun j ↦ if stepIdx = 0 then phiRaw j else phiRaw j - phiRaw 0 + phiPrev
    let δ_phi := if stepIdx = 0 then Real.sqrt 2 * δ / a_min
      else 2 * Real.sqrt 2 * δ / a_min + δ_prev / eps
    ∃ mz : ℤ, ∀ j ≤ K,
      |phiAdj j - (phi_ex j + (mz : ℝ) * (2 * Real.pi * eps))| ≤ eps * δ_phi := by
  intro phiRaw phiAdj δ_phi
  rcases hphase_init with ⟨rfl, hcut⟩ | ⟨hstep_ne, h0_prev, m_prev, hprev_b⟩
  · let q : ℤ := toIocDiv two_pi_pos_local (-Real.pi) (phi_ex 0 / eps)
    have hdecomp : toIocMod two_pi_pos_local (-Real.pi) (phi_ex 0 / eps) =
        phi_ex 0 / eps + ((-q : ℤ) : ℝ) * (2 * Real.pi) := by
      have h := (toIocMod_add_toIocDiv_zsmul two_pi_pos_local (-Real.pi) (phi_ex 0 / eps)).symm
      rw [zsmul_eq_mul] at h
      push_cast
      linarith
    have hmem : phi_ex 0 / eps + ((-q : ℤ) : ℝ) * (2 * Real.pi) ∈ Set.Ioc (-Real.pi) Real.pi := by
      rw [← hdecomp]
      simpa [show -Real.pi + 2 * Real.pi = Real.pi by ring] using
        toIocMod_mem_Ioc two_pi_pos_local (-Real.pi) (phi_ex 0 / eps)
    exact ⟨-q, phiAdj_perturbation_bounds_at heps ha_min hδ_r hex hdist hstep
      (Or.inl ⟨rfl, hmem, hcut⟩)⟩
  · exact ⟨m_prev, phiAdj_perturbation_bounds_at heps ha_min hδ_r hex hdist hstep
      (Or.inr ⟨hstep_ne, h0_prev, hprev_b⟩)⟩

/-- Lipschitz continuity of `findAmplitude` with constant `1 / √2`. -/
theorem abs_findAmplitude_sub_le (u₀ u₁ v₀ v₁ : ℝ) :
    |findAmplitude u₀ u₁ - findAmplitude v₀ v₁| ≤
      (1 / Real.sqrt 2) * Real.sqrt ((u₀ - v₀) ^ 2 + (u₁ - v₁) ^ 2) := by
  let x : EuclideanSpace ℝ (Fin 2) := toEuclid ![u₀, u₁]
  let y : EuclideanSpace ℝ (Fin 2) := toEuclid ![v₀, v₁]
  have hx : Real.sqrt (u₀ ^ 2 + u₁ ^ 2) = ‖x‖ := by
    rw [← Real.sqrt_sq (norm_nonneg x), PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp [x, Real.norm_eq_abs, sq_abs]
  have hy : Real.sqrt (v₀ ^ 2 + v₁ ^ 2) = ‖y‖ := by
    rw [← Real.sqrt_sq (norm_nonneg y), PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp [y, Real.norm_eq_abs, sq_abs]
  have hxy : ‖x - y‖ = Real.sqrt ((u₀ - v₀) ^ 2 + (u₁ - v₁) ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg (x - y)), PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp [x, y, Real.norm_eq_abs, sq_abs]
  rw [findAmplitude_apply, findAmplitude_apply, ← mul_sub, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt 2), hx, hy, ← hxy]
  exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le x y) (by positivity)

private lemma polar2_norm_sub_le (a phi a' phi' : ℝ) {eps : ℝ} (heps : eps ≠ 0) :
    ‖(toEuclid ![Real.sqrt 2 * a * Real.cos (phi / eps),
        -(Real.sqrt 2 * a * Real.sin (phi / eps))] : EuclideanSpace ℝ (Fin 2)) -
      toEuclid ![Real.sqrt 2 * a' * Real.cos (phi' / eps),
        -(Real.sqrt 2 * a' * Real.sin (phi' / eps))]‖ ≤
      Real.sqrt 2 * |a - a'| + Real.sqrt 2 * |a'| * (|phi - phi'| / |eps|) := by
  let p : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) := fun r θ ↦
    toEuclid ![Real.sqrt 2 * r * Real.cos θ, -(Real.sqrt 2 * r * Real.sin θ)]
  let θ : ℝ := phi / eps
  let θ' : ℝ := phi' / eps
  have h2_eq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h1 : ‖p a θ - p a' θ‖ = Real.sqrt 2 * |a - a'| := by
    have hsq : ‖p a θ - p a' θ‖ ^ 2 = (Real.sqrt 2 * |a - a'|) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp only [p, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs,
        sq_abs]
      have hcs := Real.cos_sq_add_sin_sq θ
      calc
        (Real.sqrt 2 * a * Real.cos θ - Real.sqrt 2 * a' * Real.cos θ) ^ 2 +
            (-(Real.sqrt 2 * a * Real.sin θ) - -(Real.sqrt 2 * a' * Real.sin θ)) ^ 2
            = Real.sqrt 2 ^ 2 * (a - a') ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
        _ = Real.sqrt 2 ^ 2 * |a - a'| ^ 2 := by rw [hcs, sq_abs]; ring
        _ = (Real.sqrt 2 * |a - a'|) ^ 2 := by ring
    rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq (by positivity)]
  have h2 : ‖p a' θ - p a' θ'‖ ≤ Real.sqrt 2 * |a'| * |θ - θ'| := by
    have hsin : Real.sin ((θ - θ') / 2) ^ 2 ≤ ((θ - θ') / 2) ^ 2 := by
      have habs : |Real.sin ((θ - θ') / 2)| ≤ |(θ - θ') / 2| := Real.abs_sin_le_abs
      rw [← sq_abs (Real.sin ((θ - θ') / 2)), ← sq_abs ((θ - θ') / 2)]
      exact sq_le_sq' (by linarith [abs_nonneg (Real.sin ((θ - θ') / 2))]) habs
    have htrig : (Real.cos θ - Real.cos θ') ^ 2 + (Real.sin θ - Real.sin θ') ^ 2 =
        4 * Real.sin ((θ - θ') / 2) ^ 2 := by
      have hcos_sub := Real.cos_sub θ θ'
      have hcos2 := Real.cos_two_mul ((θ - θ') / 2)
      rw [show 2 * ((θ - θ') / 2) = θ - θ' by ring] at hcos2
      have hcs_half := Real.cos_sq_add_sin_sq ((θ - θ') / 2)
      calc
        (Real.cos θ - Real.cos θ') ^ 2 + (Real.sin θ - Real.sin θ') ^ 2
            = (Real.cos θ ^ 2 + Real.sin θ ^ 2) + (Real.cos θ' ^ 2 + Real.sin θ' ^ 2) -
                2 * (Real.cos θ * Real.cos θ' + Real.sin θ * Real.sin θ') := by ring
        _ = 1 + 1 - 2 * Real.cos (θ - θ') := by
              rw [Real.cos_sq_add_sin_sq θ, Real.cos_sq_add_sin_sq θ', hcos_sub]
        _ = 4 * Real.sin ((θ - θ') / 2) ^ 2 := by linarith
    have hsq : ‖p a' θ - p a' θ'‖ ^ 2 ≤ (Real.sqrt 2 * |a'| * |θ - θ'|) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp only [p, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs,
        sq_abs]
      calc
        (Real.sqrt 2 * a' * Real.cos θ - Real.sqrt 2 * a' * Real.cos θ') ^ 2 +
            (-(Real.sqrt 2 * a' * Real.sin θ) - -(Real.sqrt 2 * a' * Real.sin θ')) ^ 2
            = Real.sqrt 2 ^ 2 * a' ^ 2 *
                ((Real.cos θ - Real.cos θ') ^ 2 + (Real.sin θ - Real.sin θ') ^ 2) := by ring
        _ = 2 * a' ^ 2 * (4 * Real.sin ((θ - θ') / 2) ^ 2) := by rw [h2_eq, htrig]
        _ ≤ 2 * a' ^ 2 * (4 * ((θ - θ') / 2) ^ 2) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsin (by norm_num))
                (by positivity)
        _ = (Real.sqrt 2 * |a'| * |θ - θ'|) ^ 2 := by
              rw [mul_pow, mul_pow, h2_eq, sq_abs, sq_abs]; ring
    rw [← Real.sqrt_sq (norm_nonneg _)]
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
  have htri : ‖p a θ - p a' θ'‖ ≤ ‖p a θ - p a' θ‖ + ‖p a' θ - p a' θ'‖ :=
    norm_sub_le_norm_sub_add_norm_sub _ _ _
  have hθ : |θ - θ'| = |phi - phi'| / |eps| := by
    have heps_abs : |eps| ≠ 0 := abs_ne_zero.mpr heps
    rw [eq_div_iff heps_abs, ← abs_mul,
      show (θ - θ') * eps = phi - phi' by dsimp only [θ, θ']; field_simp [heps]]
  change ‖p a θ - p a' θ'‖ ≤ _
  exact htri.trans (add_le_add h1.le (h2.trans_eq (by rw [hθ])))

/-- Predicate stating that `x` and all four explicit RK4 stage evaluations of `rhs` with step `dt`
remain inside `S`. -/
@[expose]
def rk4StagesIn {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (rhs : E → E) (dt : ℝ) (S : Set E) (x : E) : Prop :=
  let k₁ := rhs x
  let k₂ := rhs (x + (dt / 2) • k₁)
  let k₃ := rhs (x + (dt / 2) • k₂)
  x ∈ S ∧ x + (dt / 2) • k₁ ∈ S ∧ x + (dt / 2) • k₂ ∈ S ∧ x + dt • k₃ ∈ S

/-- Definitional equation for `rk4StagesIn`. -/
theorem rk4StagesIn_def {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (rhs : E → E) (dt : ℝ) (S : Set E) (x : E) :
    rk4StagesIn rhs dt S x =
      (let k₁ := rhs x
       let k₂ := rhs (x + (dt / 2) • k₁)
       let k₃ := rhs (x + (dt / 2) • k₂)
       x ∈ S ∧ x + (dt / 2) • k₁ ∈ S ∧ x + (dt / 2) • k₂ ∈ S ∧ x + dt • k₃ ∈ S) := rfl

private lemma norm_stage_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v du dv : E} {h L c d : ℝ} (hh : 0 ≤ h) (hL : 0 ≤ L)
    (hduv : ‖du - dv‖ ≤ L * c * ‖u - v‖) (hc : c ≤ d) :
    ‖(u + h • du) - (v + h • dv)‖ ≤ (1 + h * L * d) * ‖u - v‖ := by
  rw [show (u + h • du) - (v + h • dv) = (u - v) + h • (du - dv) by rw [smul_sub]; abel]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hh]
  have h1 : h * ‖du - dv‖ ≤ h * (L * c * ‖u - v‖) := mul_le_mul_of_nonneg_left hduv hh
  have h2 : h * L * c * ‖u - v‖ ≤ h * L * d * ‖u - v‖ := by gcongr
  nlinarith [norm_nonneg (u - v)]

private lemma rk4Step_sub_le_on {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {rhs : E → E} {S : Set E} {L dt : ℝ} (hL : 0 ≤ L) (hdt : 0 ≤ dt)
    (hrhs : ∀ a ∈ S, ∀ b ∈ S, ‖rhs a - rhs b‖ ≤ L * ‖a - b‖)
    {u v : E} (hu : rk4StagesIn rhs dt S u) (hv : rk4StagesIn rhs dt S v) :
    ‖rk4Step rhs dt u - rk4Step rhs dt v‖ ≤
      (1 + dt * (L * (1 + dt * L) ^ 3)) * ‖u - v‖ := by
  rw [rk4Step_eq_explicit, rk4Step_eq_explicit]
  rcases hu with ⟨hu0, hu1, hu2, hu3⟩
  rcases hv with ⟨hv0, hv1, hv2, hv3⟩
  set r : ℝ := dt * L
  have hr : 0 ≤ r := mul_nonneg hdt hL
  have h1r : 1 ≤ 1 + r := by linarith
  have hdt2 : 0 ≤ dt / 2 := by positivity
  have hk1 : ‖rhs u - rhs v‖ ≤ L * 1 * ‖u - v‖ := by simpa using hrhs u hu0 v hv0
  have hy1 : ‖(u + (dt / 2) • rhs u) - (v + (dt / 2) • rhs v)‖ ≤ (1 + r) * ‖u - v‖ :=
    (norm_stage_sub_le hdt2 hL hk1 (by norm_num : (1 : ℝ) ≤ 2)).trans_eq (by ring)
  have hk2 : ‖rhs (u + (dt / 2) • rhs u) - rhs (v + (dt / 2) • rhs v)‖ ≤
      L * (1 + r) * ‖u - v‖ :=
    (hrhs _ hu1 _ hv1).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hy1 hL)
  have hy2 : ‖(u + (dt / 2) • rhs (u + (dt / 2) • rhs u)) -
      (v + (dt / 2) • rhs (v + (dt / 2) • rhs v))‖ ≤ (1 + r) ^ 2 * ‖u - v‖ := by
    have hle := norm_stage_sub_le hdt2 hL hk2
      (by linarith : 1 + r ≤ 2 * (1 + r))
    have halg : (1 + (dt / 2) * L * (2 * (1 + r))) * ‖u - v‖ ≤ (1 + r) ^ 2 * ‖u - v‖ := by
      have hnn : 0 ≤ ‖u - v‖ := norm_nonneg _
      dsimp only [r]
      nlinarith
    exact hle.trans halg
  have hk3 : ‖rhs (u + (dt / 2) • rhs (u + (dt / 2) • rhs u)) -
      rhs (v + (dt / 2) • rhs (v + (dt / 2) • rhs v))‖ ≤ L * (1 + r) ^ 2 * ‖u - v‖ :=
    (hrhs _ hu2 _ hv2).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hy2 hL)
  have hy3 : ‖(u + dt • rhs (u + (dt / 2) • rhs (u + (dt / 2) • rhs u))) -
      (v + dt • rhs (v + (dt / 2) • rhs (v + (dt / 2) • rhs v)))‖ ≤ (1 + r) ^ 3 * ‖u - v‖ := by
    have hle := norm_stage_sub_le hdt hL hk3 (le_refl ((1 + r) ^ 2))
    have halg : (1 + dt * L * (1 + r) ^ 2) * ‖u - v‖ ≤ (1 + r) ^ 3 * ‖u - v‖ := by
      have hp : 1 ≤ (1 + r) ^ 2 := one_le_pow₀ h1r
      have hnn : 0 ≤ ‖u - v‖ := norm_nonneg _
      nlinarith
    exact hle.trans halg
  have hk4 : ‖rhs (u + dt • rhs (u + (dt / 2) • rhs (u + (dt / 2) • rhs u))) -
      rhs (v + dt • rhs (v + (dt / 2) • rhs (v + (dt / 2) • rhs v)))‖ ≤
      L * (1 + r) ^ 3 * ‖u - v‖ :=
    (hrhs _ hu3 _ hv3).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hy3 hL)
  set k1u := rhs u
  set k1v := rhs v
  set k2u := rhs (u + (dt / 2) • k1u)
  set k2v := rhs (v + (dt / 2) • k1v)
  set k3u := rhs (u + (dt / 2) • k2u)
  set k3v := rhs (v + (dt / 2) • k2v)
  set k4u := rhs (u + dt • k3u)
  set k4v := rhs (v + dt • k3v)
  have hsplit :
      (u + (dt / 6) • (k1u + (2 : ℝ) • k2u + (2 : ℝ) • k3u + k4u)) -
        (v + (dt / 6) • (k1v + (2 : ℝ) • k2v + (2 : ℝ) • k3v + k4v)) =
      (u - v) + (dt / 6) •
        ((k1u - k1v) + (2 : ℝ) • (k2u - k2v) + (2 : ℝ) • (k3u - k3v) + (k4u - k4v)) := by
    simp only [smul_add, smul_sub]
    abel
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hsum :
      ‖(k1u - k1v) + (2 : ℝ) • (k2u - k2v) + (2 : ℝ) • (k3u - k3v) + (k4u - k4v)‖ ≤
        6 * (L * (1 + r) ^ 3 * ‖u - v‖) := by
    have htri1 := norm_add_le ((k1u - k1v) + (2 : ℝ) • (k2u - k2v) + (2 : ℝ) • (k3u - k3v))
      (k4u - k4v)
    have htri2 := norm_add_le ((k1u - k1v) + (2 : ℝ) • (k2u - k2v)) ((2 : ℝ) • (k3u - k3v))
    have htri3 := norm_add_le (k1u - k1v) ((2 : ℝ) • (k2u - k2v))
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos zero_lt_two] at htri2 htri3
    have hp1 : 1 ≤ (1 + r) ^ 3 := one_le_pow₀ h1r
    have hp2 : 1 + r ≤ (1 + r) ^ 3 := by nlinarith
    have hp3 : (1 + r) ^ 2 ≤ (1 + r) ^ 3 := by nlinarith
    have hLnn : 0 ≤ L * ‖u - v‖ := mul_nonneg hL (norm_nonneg _)
    nlinarith
  have hmul : (dt / 6) *
      ‖(k1u - k1v) + (2 : ℝ) • (k2u - k2v) + (2 : ℝ) • (k3u - k3v) + (k4u - k4v)‖ ≤
      (dt / 6) * (6 * (L * (1 + r) ^ 3 * ‖u - v‖)) :=
    mul_le_mul_of_nonneg_left hsum (by positivity)
  nlinarith

/-- Discrete Gronwall error bound for `rk4Integrate` on an invariant set `S`. -/
theorem rk4Integrate_sub_le_on {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {rhs : E → E} {y : ℝ → E} {S : Set E} {L dt t₀ δ_loc : ℝ} {K : ℕ}
    (x₀ : E) (hL : 0 ≤ L) (hdt : 0 < dt) (hδ : 0 ≤ δ_loc)
    (hrhs : ∀ a ∈ S, ∀ b ∈ S, ‖rhs a - rhs b‖ ≤ L * ‖a - b‖)
    (hstages_num : ∀ m < K, rk4StagesIn rhs dt S (rk4Integrate rhs x₀ dt m))
    (hstages_ex : ∀ m < K, rk4StagesIn rhs dt S (y (shortTimeGrid t₀ dt m)))
    (hloc : ∀ m < K, ‖rk4Step rhs dt (y (shortTimeGrid t₀ dt m)) -
      y (shortTimeGrid t₀ dt (m + 1))‖ ≤ δ_loc) :
    let Λ : ℝ := L * (1 + dt * L) ^ 3
    ∀ j ≤ K, ‖rk4Integrate rhs x₀ dt j - y (shortTimeGrid t₀ dt j)‖ ≤
      Real.exp (Λ * (j * dt)) * ‖x₀ - y t₀‖ +
        (δ_loc / dt) * gronwallEnvelope Λ (j * dt) := by
  intro Λ j hj
  have hΛ : 0 ≤ Λ := mul_nonneg hL (by positivity)
  have hgeom : ∀ n ≤ K, ‖rk4Integrate rhs x₀ dt n - y (shortTimeGrid t₀ dt n)‖ ≤
      (1 + dt * Λ) ^ n * ‖x₀ - y t₀‖ +
        δ_loc * ∑ m ∈ Finset.range n, (1 + dt * Λ) ^ m := by
    intro n hn
    induction n with
    | zero => simp
    | succ m ih =>
      have hmK : m < K := Nat.lt_of_succ_le hn
      have ihm := ih hmK.le
      rw [rk4Integrate_succ]
      have hsplit : rk4Step rhs dt (rk4Integrate rhs x₀ dt m) -
          y (shortTimeGrid t₀ dt (m + 1)) =
          (rk4Step rhs dt (rk4Integrate rhs x₀ dt m) -
            rk4Step rhs dt (y (shortTimeGrid t₀ dt m))) +
          (rk4Step rhs dt (y (shortTimeGrid t₀ dt m)) -
            y (shortTimeGrid t₀ dt (m + 1))) := by
        abel
      have hstep := rk4Step_sub_le_on hL hdt.le hrhs (hstages_num m hmK) (hstages_ex m hmK)
      calc
        ‖rk4Step rhs dt (rk4Integrate rhs x₀ dt m) - y (shortTimeGrid t₀ dt (m + 1))‖
            ≤ ‖rk4Step rhs dt (rk4Integrate rhs x₀ dt m) -
                  rk4Step rhs dt (y (shortTimeGrid t₀ dt m))‖ +
                ‖rk4Step rhs dt (y (shortTimeGrid t₀ dt m)) -
                  y (shortTimeGrid t₀ dt (m + 1))‖ := hsplit ▸ norm_add_le _ _
        _ ≤ (1 + dt * Λ) * ‖rk4Integrate rhs x₀ dt m - y (shortTimeGrid t₀ dt m)‖ + δ_loc :=
              add_le_add hstep (hloc m hmK)
        _ ≤ (1 + dt * Λ) * ((1 + dt * Λ) ^ m * ‖x₀ - y t₀‖ +
              δ_loc * ∑ i ∈ Finset.range m, (1 + dt * Λ) ^ i) + δ_loc :=
              add_le_add (mul_le_mul_of_nonneg_left ihm (by positivity)) le_rfl
        _ = (1 + dt * Λ) ^ (m + 1) * ‖x₀ - y t₀‖ +
              δ_loc * ∑ i ∈ Finset.range (m + 1), (1 + dt * Λ) ^ i := by
              rw [Finset.sum_range_succ']
              simp_rw [pow_succ', ← Finset.mul_sum, pow_zero]
              ring
  have hpow : (1 + dt * Λ) ^ j ≤ Real.exp (Λ * (j * dt)) := by
    calc
      (1 + dt * Λ) ^ j ≤ (Real.exp (dt * Λ)) ^ j :=
        pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (dt * Λ)]) j
      _ = Real.exp (Λ * (j * dt)) := by rw [← Real.exp_nat_mul]; ring_nf
  have hsum : δ_loc * ∑ m ∈ Finset.range j, (1 + dt * Λ) ^ m ≤
      (δ_loc / dt) * gronwallEnvelope Λ (j * dt) := by
    rw [show (δ_loc / dt) * gronwallEnvelope Λ (j * dt) =
      δ_loc * (gronwallEnvelope Λ (j * dt) / dt) by ring]
    refine mul_le_mul_of_nonneg_left ?_ hδ
    rw [le_div_iff₀ hdt, mul_comm _ dt]
    rcases hΛ.eq_or_lt with hΛ0 | hΛ_pos
    · rw [← hΛ0]
      simp [mul_comm]
    · have hdtΛ : 0 < dt * Λ := mul_pos hdt hΛ_pos
      rw [geom_sum_eq (by linarith), gronwallEnvelope_of_ne_zero hΛ_pos.ne']
      have hident : dt * (((1 + dt * Λ) ^ j - 1) / (1 + dt * Λ - 1)) =
          ((1 + dt * Λ) ^ j - 1) / Λ := by
        have hdt_ne := hdt.ne'
        have hΛ_ne := hΛ_pos.ne'
        field_simp
        ring
      rw [hident]
      exact div_le_div_of_nonneg_right (by linarith) hΛ_pos.le
  exact (hgeom j hj).trans (add_le_add (mul_le_mul_of_nonneg_right hpow (norm_nonneg _)) hsum)

end PerturbationAndStability

/-! ### 3. Polar Extrapolation and Euler-Bridge Bounds -/

section Extrapolation

/-- Polar WKB extrapolation operator for two-dimensional systems:
`t ↦ (√2 (a₀ + a₁ t) cos((phi₀ + phi₁ t) / eps), -√2 (a₀ + a₁ t) sin((phi₀ + phi₁ t) / eps))`. -/
@[expose]
def extrapolateVdp (a₀ a₁ phi₀ phi₁ eps t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  toEuclid ![Real.sqrt 2 * (a₀ + a₁ * t) * Real.cos ((phi₀ + phi₁ * t) / eps),
    -(Real.sqrt 2 * (a₀ + a₁ * t) * Real.sin ((phi₀ + phi₁ * t) / eps))]

/-- Definitional equation for `extrapolateVdp`. -/
theorem extrapolateVdp_def (a₀ a₁ phi₀ phi₁ eps t : ℝ) :
    extrapolateVdp a₀ a₁ phi₀ phi₁ eps t =
      toEuclid ![Real.sqrt 2 * (a₀ + a₁ * t) * Real.cos ((phi₀ + phi₁ * t) / eps),
        -(Real.sqrt 2 * (a₀ + a₁ * t) * Real.sin ((phi₀ + phi₁ * t) / eps))] := rfl

/-- First coordinate of `extrapolateVdp`. -/
@[simp, grind =]
theorem extrapolateVdp_zero (a₀ a₁ phi₀ phi₁ eps t : ℝ) :
    extrapolateVdp a₀ a₁ phi₀ phi₁ eps t 0 =
      Real.sqrt 2 * (a₀ + a₁ * t) * Real.cos ((phi₀ + phi₁ * t) / eps) := rfl

/-- Second coordinate of `extrapolateVdp`. -/
@[simp, grind =]
theorem extrapolateVdp_one (a₀ a₁ phi₀ phi₁ eps t : ℝ) :
    extrapolateVdp a₀ a₁ phi₀ phi₁ eps t 1 =
      -(Real.sqrt 2 * (a₀ + a₁ * t) * Real.sin ((phi₀ + phi₁ * t) / eps)) := rfl

/-- Bridge identifying `extrapolateVdp` with `vdpAnsatz` on affine amplitude and phase. -/
theorem extrapolateVdp_eq_vdpAnsatz (a₀ a₁ phi₀ phi₁ eps t : ℝ) :
    extrapolateVdp a₀ a₁ phi₀ phi₁ eps t =
      vdpAnsatz eps (fun s ↦ a₀ + a₁ * s) (fun s ↦ phi₀ + phi₁ * s) t := by
  have h0 : extrapolateVdp a₀ a₁ phi₀ phi₁ eps t 0 =
      vdpAnsatz eps (fun s ↦ a₀ + a₁ * s) (fun s ↦ phi₀ + phi₁ * s) t 0 := by
    rw [extrapolateVdp_zero, vdpAnsatz_zero]
  have h1 : extrapolateVdp a₀ a₁ phi₀ phi₁ eps t 1 =
      vdpAnsatz eps (fun s ↦ a₀ + a₁ * s) (fun s ↦ phi₀ + phi₁ * s) t 1 := by
    rw [extrapolateVdp_one, vdpAnsatz_one]
    ring
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- Exact recovery of the extrapolated amplitude `a₀ + a₁ * t` from `extrapolateVdp` whenever
`0 ≤ a₀ + a₁ * t`. -/
theorem findAmplitude_extrapolateVdp {a₀ a₁ : ℝ} (phi₀ phi₁ eps t : ℝ)
    (ha : 0 ≤ a₀ + a₁ * t) :
    findAmplitude (extrapolateVdp a₀ a₁ phi₀ phi₁ eps t 0)
      (extrapolateVdp a₀ a₁ phi₀ phi₁ eps t 1) = a₀ + a₁ * t := by
  rw [extrapolateVdp_zero, extrapolateVdp_one]
  exact findAmplitude_polar_neg (a₀ + a₁ * t) ((phi₀ + phi₁ * t) / eps) ha

/-- Exact $2\pi\varepsilon$ phase-shift invariance of `extrapolateVdp`. -/
theorem extrapolateVdp_phase_add_two_pi_mul (a₀ a₁ phi₀ phi₁ eps t : ℝ) (m : ℤ) :
    extrapolateVdp a₀ a₁ (phi₀ + (m : ℝ) * (2 * Real.pi * eps)) phi₁ eps t =
      extrapolateVdp a₀ a₁ phi₀ phi₁ eps t := by
  by_cases heps : eps = 0
  · subst heps
    simp
  · have harg : (phi₀ + (m : ℝ) * (2 * Real.pi * eps) + phi₁ * t) / eps =
        (phi₀ + phi₁ * t) / eps + (m : ℝ) * (2 * Real.pi) := by
      field_simp [heps]
      ring
    have h0 : extrapolateVdp a₀ a₁ (phi₀ + (m : ℝ) * (2 * Real.pi * eps)) phi₁ eps t 0 =
        extrapolateVdp a₀ a₁ phi₀ phi₁ eps t 0 := by
      rw [extrapolateVdp_zero, extrapolateVdp_zero, harg, Real.cos_add_int_mul_two_pi]
    have h1 : extrapolateVdp a₀ a₁ (phi₀ + (m : ℝ) * (2 * Real.pi * eps)) phi₁ eps t 1 =
        extrapolateVdp a₀ a₁ phi₀ phi₁ eps t 1 := by
      rw [extrapolateVdp_one, extrapolateVdp_one, harg, Real.sin_add_int_mul_two_pi]
    ext i
    fin_cases i
    · exact h0
    · exact h1

/-- Polar WKB extrapolation operator for the three-dimensional zero-eigenvalue system. -/
@[expose]
def extrapolateZeroEig (a0₀ a0₁ a1₀ a1₁ phi1₀ phi1₁ eps t : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  toEuclid ![Real.sqrt 2 * (a1₀ + a1₁ * t) * Real.cos ((phi1₀ + phi1₁ * t) / eps),
    -(Real.sqrt 2 * (a1₀ + a1₁ * t) * Real.sin ((phi1₀ + phi1₁ * t) / eps)),
    a0₀ + a0₁ * t]

/-- Definitional equation for `extrapolateZeroEig`. -/
theorem extrapolateZeroEig_def (a0₀ a0₁ a1₀ a1₁ phi1₀ phi1₁ eps t : ℝ) :
    extrapolateZeroEig a0₀ a0₁ a1₀ a1₁ phi1₀ phi1₁ eps t =
      toEuclid ![Real.sqrt 2 * (a1₀ + a1₁ * t) * Real.cos ((phi1₀ + phi1₁ * t) / eps),
        -(Real.sqrt 2 * (a1₀ + a1₁ * t) * Real.sin ((phi1₀ + phi1₁ * t) / eps)),
        a0₀ + a0₁ * t] := rfl

/-- First coordinate of `extrapolateZeroEig`. -/
@[simp, grind =]
theorem extrapolateZeroEig_zero (a0₀ a0₁ a1₀ a1₁ phi1₀ phi1₁ eps t : ℝ) :
    extrapolateZeroEig a0₀ a0₁ a1₀ a1₁ phi1₀ phi1₁ eps t 0 =
      Real.sqrt 2 * (a1₀ + a1₁ * t) * Real.cos ((phi1₀ + phi1₁ * t) / eps) := rfl

/-- Second coordinate of `extrapolateZeroEig`. -/
@[simp, grind =]
theorem extrapolateZeroEig_one (a0₀ a0₁ a1₀ a1₁ phi1₀ phi1₁ eps t : ℝ) :
    extrapolateZeroEig a0₀ a0₁ a1₀ a1₁ phi1₀ phi1₁ eps t 1 =
      -(Real.sqrt 2 * (a1₀ + a1₁ * t) * Real.sin ((phi1₀ + phi1₁ * t) / eps)) := rfl

/-- Third coordinate of `extrapolateZeroEig`. -/
@[simp, grind =]
theorem extrapolateZeroEig_two (a0₀ a0₁ a1₀ a1₁ phi1₀ phi1₁ eps t : ℝ) :
    extrapolateZeroEig a0₀ a0₁ a1₀ a1₁ phi1₀ phi1₁ eps t 2 = a0₀ + a0₁ * t := rfl

/-- Bridge identifying `extrapolateZeroEig` with `zeroEigAnsatz` for `eps ≠ 0`. -/
theorem extrapolateZeroEig_eq_zeroEigAnsatz (a0₀ a0₁ a1₀ a1₁ phi1₀ phi1₁ : ℝ)
    {eps : ℝ} (heps : eps ≠ 0) (t : ℝ) :
    extrapolateZeroEig a0₀ a0₁ a1₀ a1₁ phi1₀ phi1₁ eps t =
      zeroEigAnsatz eps (fun s ↦ a0₀ + a0₁ * s) (fun s ↦ a1₀ + a1₁ * s)
        (fun s ↦ (phi1₀ + phi1₁ * s - s) / eps) t := by
  have harg : (phi1₀ + phi1₁ * t) / eps = t / eps + (phi1₀ + phi1₁ * t - t) / eps := by
    field_simp [heps]
    ring
  have h0 : extrapolateZeroEig a0₀ a0₁ a1₀ a1₁ phi1₀ phi1₁ eps t 0 =
      zeroEigAnsatz eps (fun s ↦ a0₀ + a0₁ * s) (fun s ↦ a1₀ + a1₁ * s)
        (fun s ↦ (phi1₀ + phi1₁ * s - s) / eps) t 0 := by
    rw [extrapolateZeroEig_zero, zeroEigAnsatz_zero, harg]
  have h1 : extrapolateZeroEig a0₀ a0₁ a1₀ a1₁ phi1₀ phi1₁ eps t 1 =
      zeroEigAnsatz eps (fun s ↦ a0₀ + a0₁ * s) (fun s ↦ a1₀ + a1₁ * s)
        (fun s ↦ (phi1₀ + phi1₁ * s - s) / eps) t 1 := by
    rw [extrapolateZeroEig_one, zeroEigAnsatz_one, harg]
  have h2 : extrapolateZeroEig a0₀ a0₁ a1₀ a1₁ phi1₀ phi1₁ eps t 2 =
      zeroEigAnsatz eps (fun s ↦ a0₀ + a0₁ * s) (fun s ↦ a1₀ + a1₁ * s)
        (fun s ↦ (phi1₀ + phi1₁ * s - s) / eps) t 2 := by
    rw [extrapolateZeroEig_two, zeroEigAnsatz_two]
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- Exact recovery of the oscillatory amplitude `a1₀ + a1₁ * t` from `extrapolateZeroEig` whenever
`0 ≤ a1₀ + a1₁ * t`. -/
theorem findAmplitude_extrapolateZeroEig (a0₀ a0₁ : ℝ) {a1₀ a1₁ : ℝ}
    (phi1₀ phi1₁ eps t : ℝ) (ha1 : 0 ≤ a1₀ + a1₁ * t) :
    findAmplitude (extrapolateZeroEig a0₀ a0₁ a1₀ a1₁ phi1₀ phi1₁ eps t 0)
      (extrapolateZeroEig a0₀ a0₁ a1₀ a1₁ phi1₀ phi1₁ eps t 1) = a1₀ + a1₁ * t := by
  rw [extrapolateZeroEig_zero, extrapolateZeroEig_one]
  exact findAmplitude_polar_neg (a1₀ + a1₁ * t) ((phi1₀ + phi1₁ * t) / eps) ha1

/-- Exact $2\pi\varepsilon$ phase-shift invariance of `extrapolateZeroEig`. -/
theorem extrapolateZeroEig_phase_add_two_pi_mul (a0₀ a0₁ a1₀ a1₁ phi1₀ phi1₁ eps t : ℝ)
    (m : ℤ) :
    extrapolateZeroEig a0₀ a0₁ a1₀ a1₁ (phi1₀ + (m : ℝ) * (2 * Real.pi * eps)) phi1₁ eps t =
      extrapolateZeroEig a0₀ a0₁ a1₀ a1₁ phi1₀ phi1₁ eps t := by
  by_cases heps : eps = 0
  · subst heps
    simp
  · have harg : (phi1₀ + (m : ℝ) * (2 * Real.pi * eps) + phi1₁ * t) / eps =
        (phi1₀ + phi1₁ * t) / eps + (m : ℝ) * (2 * Real.pi) := by
      field_simp [heps]
      ring
    have h0 : extrapolateZeroEig a0₀ a0₁ a1₀ a1₁
        (phi1₀ + (m : ℝ) * (2 * Real.pi * eps)) phi1₁ eps t 0 =
        extrapolateZeroEig a0₀ a0₁ a1₀ a1₁ phi1₀ phi1₁ eps t 0 := by
      rw [extrapolateZeroEig_zero, extrapolateZeroEig_zero, harg, Real.cos_add_int_mul_two_pi]
    have h1 : extrapolateZeroEig a0₀ a0₁ a1₀ a1₁
        (phi1₀ + (m : ℝ) * (2 * Real.pi * eps)) phi1₁ eps t 1 =
        extrapolateZeroEig a0₀ a0₁ a1₀ a1₁ phi1₀ phi1₁ eps t 1 := by
      rw [extrapolateZeroEig_one, extrapolateZeroEig_one, harg, Real.sin_add_int_mul_two_pi]
    have h2 : extrapolateZeroEig a0₀ a0₁ a1₀ a1₁
        (phi1₀ + (m : ℝ) * (2 * Real.pi * eps)) phi1₁ eps t 2 =
        extrapolateZeroEig a0₀ a0₁ a1₀ a1₁ phi1₀ phi1₁ eps t 2 := by
      rw [extrapolateZeroEig_two, extrapolateZeroEig_two]
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2

/-- Quantitative Lipschitz bound for `extrapolateVdp` with respect to evaluated amplitude and
phase (`eps ≠ 0`). -/
theorem norm_extrapolateVdp_sub_le (a₀ a₁ phi₀ phi₁ a₀' a₁' phi₀' phi₁' : ℝ)
    {eps : ℝ} (heps : eps ≠ 0) (t : ℝ) :
    ‖extrapolateVdp a₀ a₁ phi₀ phi₁ eps t - extrapolateVdp a₀' a₁' phi₀' phi₁' eps t‖ ≤
      Real.sqrt 2 * |(a₀ + a₁ * t) - (a₀' + a₁' * t)| +
        Real.sqrt 2 * |a₀' + a₁' * t| * (|(phi₀ + phi₁ * t) - (phi₀' + phi₁' * t)| / |eps|) :=
  polar2_norm_sub_le (a₀ + a₁ * t) (phi₀ + phi₁ * t) (a₀' + a₁' * t) (phi₀' + phi₁' * t) heps

/-- Quantitative Lipschitz bound for `extrapolateZeroEig` with respect to evaluated amplitudes and
phase (`eps ≠ 0`). -/
theorem norm_extrapolateZeroEig_sub_le
    (a0₀ a0₁ a1₀ a1₁ phi1₀ phi1₁ a0₀' a0₁' a1₀' a1₁' phi1₀' phi1₁' : ℝ)
    {eps : ℝ} (heps : eps ≠ 0) (t : ℝ) :
    ‖extrapolateZeroEig a0₀ a0₁ a1₀ a1₁ phi1₀ phi1₁ eps t -
        extrapolateZeroEig a0₀' a0₁' a1₀' a1₁' phi1₀' phi1₁' eps t‖ ≤
      |(a0₀ + a0₁ * t) - (a0₀' + a0₁' * t)| +
        Real.sqrt 2 * |(a1₀ + a1₁ * t) - (a1₀' + a1₁' * t)| +
        Real.sqrt 2 * |a1₀' + a1₁' * t| *
          (|(phi1₀ + phi1₁ * t) - (phi1₀' + phi1₁' * t)| / |eps|) := by
  let u2 : EuclideanSpace ℝ (Fin 2) := extrapolateVdp a1₀ a1₁ phi1₀ phi1₁ eps t
  let v2 : EuclideanSpace ℝ (Fin 2) := extrapolateVdp a1₀' a1₁' phi1₀' phi1₁' eps t
  have h2 : ‖u2 - v2‖ ≤
      Real.sqrt 2 * |(a1₀ + a1₁ * t) - (a1₀' + a1₁' * t)| +
        Real.sqrt 2 * |a1₀' + a1₁' * t| *
          (|(phi1₀ + phi1₁ * t) - (phi1₀' + phi1₁' * t)| / |eps|) :=
    norm_extrapolateVdp_sub_le a1₀ a1₁ phi1₀ phi1₁ a1₀' a1₁' phi1₀' phi1₁' heps t
  have h3sq :
      ‖extrapolateZeroEig a0₀ a0₁ a1₀ a1₁ phi1₀ phi1₁ eps t -
          extrapolateZeroEig a0₀' a0₁' a1₀' a1₁' phi1₀' phi1₁' eps t‖ ^ 2 =
        ‖u2 - v2‖ ^ 2 + |(a0₀ + a0₁ * t) - (a0₀' + a0₁' * t)| ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three, Fin.sum_univ_two]
    simp only [u2, v2, PiLp.sub_apply, extrapolateZeroEig_zero, extrapolateZeroEig_one,
      extrapolateZeroEig_two, extrapolateVdp_zero, extrapolateVdp_one, Real.norm_eq_abs, sq_abs]
  have h3 :
      ‖extrapolateZeroEig a0₀ a0₁ a1₀ a1₁ phi1₀ phi1₁ eps t -
          extrapolateZeroEig a0₀' a0₁' a1₀' a1₁' phi1₀' phi1₁' eps t‖ ≤
        |(a0₀ + a0₁ * t) - (a0₀' + a0₁' * t)| + ‖u2 - v2‖ := by
    rw [← Real.sqrt_sq (norm_nonneg _), h3sq]
    have hsq_le : ‖u2 - v2‖ ^ 2 + |(a0₀ + a0₁ * t) - (a0₀' + a0₁' * t)| ^ 2 ≤
        (|(a0₀ + a0₁ * t) - (a0₀' + a0₁' * t)| + ‖u2 - v2‖) ^ 2 := by
      have hnn1 : 0 ≤ |(a0₀ + a0₁ * t) - (a0₀' + a0₁' * t)| := abs_nonneg _
      have hnn2 : 0 ≤ ‖u2 - v2‖ := norm_nonneg _
      nlinarith
    exact (Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq (by positivity))
  linarith

/-- Euler-bridge error bound for `extrapolateVdp`: comparing extrapolated linear least-squares
fits of $C^2$ trajectories `(a, phi)` on `[t₀, t₀ + L]` against the explicit Euler update of
`(a, phi)` at `t_next` (`eps ≠ 0`). -/
theorem norm_extrapolateVdp_fit_sub_euler_le {M : ℕ} {a phi : ℝ → ℝ}
    {t : Fin M → ℝ} {t₀ L Ma Mphi eps : ℝ} (heps : eps ≠ 0) (t_next : ℝ)
    (hL : 0 < L) (hvar : 0 < linearFitVariance t)
    (ht : ∀ j : Fin M, t j ∈ shortWindowIcc t₀ L)
    (ha : ContDiffOn ℝ 2 a (shortWindowIcc t₀ L)) (ha0 : DifferentiableAt ℝ a t₀)
    (hphi : ContDiffOn ℝ 2 phi (shortWindowIcc t₀ L)) (hphi0 : DifferentiableAt ℝ phi t₀)
    (hMa : ∀ s ∈ shortWindowIcc t₀ L,
      |iteratedDerivWithin 2 a (shortWindowIcc t₀ L) s| ≤ Ma)
    (hMphi : ∀ s ∈ shortWindowIcc t₀ L,
      |iteratedDerivWithin 2 phi (shortWindowIcc t₀ L) s| ≤ Mphi) :
    let a0 := linearFitIntercept t (fun j ↦ a (t j))
    let a1 := linearFitSlope t (fun j ↦ a (t j))
    let phi0 := linearFitIntercept t (fun j ↦ phi (t j))
    let phi1 := linearFitSlope t (fun j ↦ phi (t j))
    let a_eul := a t₀ + (t_next - t₀) * deriv a t₀
    ‖extrapolateVdp a0 a1 phi0 phi1 eps t_next -
        extrapolateVdp (a t₀ - t₀ * deriv a t₀) (deriv a t₀)
          (phi t₀ - t₀ * deriv phi t₀) (deriv phi t₀) eps t_next‖ ≤
      Real.sqrt 2 * ((5 / 2 : ℝ) * Ma * L ^ 2 + (3 / 2 : ℝ) * Ma * L * |t_next - t₀|) +
        Real.sqrt 2 * |a_eul| *
          (((5 / 2 : ℝ) * Mphi * L ^ 2 + (3 / 2 : ℝ) * Mphi * L * |t_next - t₀|) / |eps|) := by
  intro a0 a1 phi0 phi1 a_eul
  have ha_fit := abs_linearFit_extrapolate_sub_euler_le
    (t_next := t_next) hL hvar ht ha ha0 hMa
  have hphi_fit := abs_linearFit_extrapolate_sub_euler_le
    (t_next := t_next) hL hvar ht hphi hphi0 hMphi
  have hlip := norm_extrapolateVdp_sub_le a0 a1 phi0 phi1
    (a t₀ - t₀ * deriv a t₀) (deriv a t₀) (phi t₀ - t₀ * deriv phi t₀) (deriv phi t₀) heps t_next
  have ha_eq : (a t₀ - t₀ * deriv a t₀) + deriv a t₀ * t_next = a_eul := by
    dsimp only [a_eul]
    ring
  have hphi_eq : (phi t₀ - t₀ * deriv phi t₀) + deriv phi t₀ * t_next =
      phi t₀ + (t_next - t₀) * deriv phi t₀ := by ring
  rw [ha_eq, hphi_eq] at hlip
  refine hlip.trans (add_le_add ?_ ?_)
  · exact mul_le_mul_of_nonneg_left ha_fit (Real.sqrt_nonneg 2)
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact div_le_div_of_nonneg_right hphi_fit (abs_nonneg eps)

/-- Euler-bridge error bound for `extrapolateZeroEig`: comparing extrapolated linear least-squares
fits of $C^2$ trajectories `(a0, a1, phi1)` on `[t₀, t₀ + L]` against the explicit Euler update
at `t_next` (`eps ≠ 0`). -/
theorem norm_extrapolateZeroEig_fit_sub_euler_le {M : ℕ} {a0 a1 phi1 : ℝ → ℝ}
    {t : Fin M → ℝ} {t₀ L Ma0 Ma1 Mphi1 eps : ℝ} (heps : eps ≠ 0) (t_next : ℝ)
    (hL : 0 < L) (hvar : 0 < linearFitVariance t)
    (ht : ∀ j : Fin M, t j ∈ shortWindowIcc t₀ L)
    (ha0 : ContDiffOn ℝ 2 a0 (shortWindowIcc t₀ L)) (ha0_0 : DifferentiableAt ℝ a0 t₀)
    (ha1 : ContDiffOn ℝ 2 a1 (shortWindowIcc t₀ L)) (ha1_0 : DifferentiableAt ℝ a1 t₀)
    (hphi1 : ContDiffOn ℝ 2 phi1 (shortWindowIcc t₀ L)) (hphi1_0 : DifferentiableAt ℝ phi1 t₀)
    (hMa0 : ∀ s ∈ shortWindowIcc t₀ L,
      |iteratedDerivWithin 2 a0 (shortWindowIcc t₀ L) s| ≤ Ma0)
    (hMa1 : ∀ s ∈ shortWindowIcc t₀ L,
      |iteratedDerivWithin 2 a1 (shortWindowIcc t₀ L) s| ≤ Ma1)
    (hMphi1 : ∀ s ∈ shortWindowIcc t₀ L,
      |iteratedDerivWithin 2 phi1 (shortWindowIcc t₀ L) s| ≤ Mphi1) :
    let c0 := linearFitIntercept t (fun j ↦ a0 (t j))
    let s0 := linearFitSlope t (fun j ↦ a0 (t j))
    let c1 := linearFitIntercept t (fun j ↦ a1 (t j))
    let s1 := linearFitSlope t (fun j ↦ a1 (t j))
    let cp := linearFitIntercept t (fun j ↦ phi1 (t j))
    let sp := linearFitSlope t (fun j ↦ phi1 (t j))
    let a1_eul := a1 t₀ + (t_next - t₀) * deriv a1 t₀
    ‖extrapolateZeroEig c0 s0 c1 s1 cp sp eps t_next -
        extrapolateZeroEig (a0 t₀ - t₀ * deriv a0 t₀) (deriv a0 t₀)
          (a1 t₀ - t₀ * deriv a1 t₀) (deriv a1 t₀)
          (phi1 t₀ - t₀ * deriv phi1 t₀) (deriv phi1 t₀) eps t_next‖ ≤
      ((5 / 2 : ℝ) * Ma0 * L ^ 2 + (3 / 2 : ℝ) * Ma0 * L * |t_next - t₀|) +
        Real.sqrt 2 * ((5 / 2 : ℝ) * Ma1 * L ^ 2 + (3 / 2 : ℝ) * Ma1 * L * |t_next - t₀|) +
        Real.sqrt 2 * |a1_eul| *
          (((5 / 2 : ℝ) * Mphi1 * L ^ 2 + (3 / 2 : ℝ) * Mphi1 * L * |t_next - t₀|) / |eps|) := by
  intro c0 s0 c1 s1 cp sp a1_eul
  have ha0_fit := abs_linearFit_extrapolate_sub_euler_le
    (t_next := t_next) hL hvar ht ha0 ha0_0 hMa0
  have ha1_fit := abs_linearFit_extrapolate_sub_euler_le
    (t_next := t_next) hL hvar ht ha1 ha1_0 hMa1
  have hphi_fit := abs_linearFit_extrapolate_sub_euler_le
    (t_next := t_next) hL hvar ht hphi1 hphi1_0 hMphi1
  have hlip := norm_extrapolateZeroEig_sub_le c0 s0 c1 s1 cp sp
    (a0 t₀ - t₀ * deriv a0 t₀) (deriv a0 t₀)
    (a1 t₀ - t₀ * deriv a1 t₀) (deriv a1 t₀)
    (phi1 t₀ - t₀ * deriv phi1 t₀) (deriv phi1 t₀) heps t_next
  have ha0_eq : (a0 t₀ - t₀ * deriv a0 t₀) + deriv a0 t₀ * t_next =
      a0 t₀ + (t_next - t₀) * deriv a0 t₀ := by ring
  have ha1_eq : (a1 t₀ - t₀ * deriv a1 t₀) + deriv a1 t₀ * t_next = a1_eul := by
    dsimp only [a1_eul]
    ring
  have hphi_eq : (phi1 t₀ - t₀ * deriv phi1 t₀) + deriv phi1 t₀ * t_next =
      phi1 t₀ + (t_next - t₀) * deriv phi1 t₀ := by ring
  rw [ha0_eq, ha1_eq, hphi_eq] at hlip
  refine hlip.trans (add_le_add (add_le_add ha0_fit ?_) ?_)
  · exact mul_le_mul_of_nonneg_left ha1_fit (Real.sqrt_nonneg 2)
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact div_le_div_of_nonneg_right hphi_fit (abs_nonneg eps)

end Extrapolation

attribute [nolint defsWithUnderscore]
  extrapolateVdp extrapolateZeroEig rk4StagesIn shortTimeGrid shortWindowIcc

end Papers.arxiv_2606_13807
