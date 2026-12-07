module

/- Source paper attribution (adapted work):
Title: A Non-Autonomous Model for Parabolic Implosion
Authors: Katelynn Huneycutt, Samantha Sandberg-Clark, Liz Vivas
Source: arXiv:2601.16311 (v1), https://arxiv.org/abs/2601.16311
Copyright: Copyright (c) 2026 Katelynn Huneycutt, Samantha Sandberg-Clark, Liz Vivas
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2601_16311.ChebyshevRecurrence

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Trigonometric Taylor Bounds and Additive Parabolic Implosion

This module establishes the fourth- and third-order trigonometric Taylor bounds and proves
additive non-autonomous parabolic implosion (`ρ = 1`) for cubic and paired `1 / N^2` perturbation
regimes in `arXiv:2601.16311v1`.

## Main declarations

* Trigonometric Taylor bounds (`abs_two_sub_sq_sub_two_cos_le`, `abs_two_mul_sin_half_sub_le`).
* Additive convergence (`tendsto_addPertQ_R_of_additive_cubic`,
  `tendsto_addPertQ_R_of_additive_paired`) for `addPertQ 2` and `addPertR 2`.

## Source correspondence

* `arxiv_version-3.tex`:
  Theorem B(4)–(5) (L868–872) and Theorem C(2) (L952, L960–974).

## Formalization Notes

* None.
-/

@[expose] public section

namespace Papers.arxiv_2601_16311

open Filter Topology

/-! ### Section 4: Trigonometric Taylor Bounds -/

/-- Fourth-order Taylor bound for `2 * cos t`: `|2 - t^2 - 2 * cos t| ≤ t^4 / 12`
for all `t : ℝ`. -/
theorem abs_two_sub_sq_sub_two_cos_le (t : ℝ) :
    |2 - t ^ 2 - 2 * Real.cos t| ≤ t ^ 4 / 12 := by
  wlog ht : 0 ≤ t
  · have h := this (-t) (by linarith)
    have h4 : (-t) ^ 4 = t ^ 4 := by ring
    simpa [Real.cos_neg, h4] using h
  have hupper : 0 ≤ 2 * Real.cos t - (2 - t ^ 2) := by
    have h := Real.one_sub_sq_div_two_le_cos (x := t); linarith
  have hlower : 2 * Real.cos t - (2 - t ^ 2) ≤ t ^ 4 / 12 := by
    let g : ℝ → ℝ := fun u ↦ u ^ 4 / 12 - (2 * Real.cos u - (2 - u ^ 2))
    have hg' : ∀ u : ℝ, deriv g u = u ^ 3 / 3 - (2 * u - 2 * Real.sin u) := by
      intro u
      have hderiv : HasDerivAt g (u ^ 3 / 3 - (2 * u - 2 * Real.sin u)) u := by
        have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 4 / 12) ((4 * u ^ 3) / 12) u :=
          (hasDerivAt_pow 4 u).div_const 12
        have h2 : HasDerivAt (fun x : ℝ ↦ 2 * Real.cos x) (2 * (-Real.sin u)) u :=
          (Real.hasDerivAt_cos u).const_mul 2
        have h3 : HasDerivAt (fun x : ℝ ↦ 2 - x ^ 2) (0 - (2 : ℕ) * u ^ (2 - 1)) u :=
          (hasDerivAt_const u (2 : ℝ)).sub (hasDerivAt_pow 2 u)
        convert h1.sub (h2.sub h3) using 1; ring
      exact hderiv.deriv
    have hmono : MonotoneOn g (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun u hu ↦ ?_
      rw [interior_Ici] at hu; rw [hg' u]
      have hsin := Real.sin_ge_sub_cube hu.le; linarith
    have hg0 : g 0 ≤ g t := hmono (by simp) ht ht
    have hg_zero : g 0 = 0 := by simp [g]
    dsimp [g] at hg0 hg_zero; linarith
  rw [abs_sub_comm, abs_of_nonneg hupper]; exact hlower

/-- Third-order Taylor bound for `2 * sin (t / 2)`:
`|2 * sin (t / 2) - t| ≤ t^3 / 24` for `0 ≤ t`. -/
theorem abs_two_mul_sin_half_sub_le {t : ℝ} (ht : 0 ≤ t) :
    |2 * Real.sin (t / 2) - t| ≤ t ^ 3 / 24 := by
  have h := Real.abs_sub_sin_le (t / 2)
  have hle : t / 2 - Real.sin (t / 2) ≤ (t / 2) ^ 3 / 6 := by
    have h1 := le_of_abs_le h
    rwa [abs_of_nonneg (by linarith)] at h1
  have hge : Real.sin (t / 2) ≤ t / 2 := Real.sin_le (by linarith)
  have hdiff : |2 * Real.sin (t / 2) - t| = 2 * (t / 2 - Real.sin (t / 2)) := by
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]; ring
  rw [hdiff]; linarith

/-! ### Section 5: Additive Convergence (`ρ = 1`) -/

private lemma addPertQ_eq_real_rec (N : ℕ) (ε : ℕ → ℂ) (k : ℕ) :
    addPertQ (2 * Real.cos (Real.pi / N) : ℂ)
      (fun j ↦ (2 - (ε j) ^ 2) - 2 * Real.cos (Real.pi / N)) k =
      addPertQ 2 (fun j ↦ -(ε j) ^ 2) k := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih0 ih1 => simp only [addPertQ_add_two, ih0, ih1]; ring

private lemma addPertR_eq_real_rec (N : ℕ) (ε : ℕ → ℂ) (k : ℕ) :
    addPertR (2 * Real.cos (Real.pi / N) : ℂ)
      (fun j ↦ (2 - (ε j) ^ 2) - 2 * Real.cos (Real.pi / N)) k =
      addPertR 2 (fun j ↦ -(ε j) ^ 2) k := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih0 ih1 => simp only [addPertR_add_two, ih0, ih1]; ring

private lemma tendsto_addPertQ_R_of_endpoint_diff (ε : ℕ → ℕ → ℂ)
    (h0N : Tendsto (fun N : ℕ ↦
      addPertQ (2 * Real.cos (Real.pi / N) : ℂ)
        (fun j ↦ (2 - (ε N j) ^ 2) - 2 * Real.cos (Real.pi / N)) N -
        chebUC (2 * Real.cos (Real.pi / N) : ℂ) N) atTop (𝓝 0))
    (h0N1 : Tendsto (fun N : ℕ ↦
      addPertQ (2 * Real.cos (Real.pi / N) : ℂ)
        (fun j ↦ (2 - (ε N j) ^ 2) - 2 * Real.cos (Real.pi / N)) (N + 1) -
        chebUC (2 * Real.cos (Real.pi / N) : ℂ) (N + 1)) atTop (𝓝 0))
    (h1Nsub : Tendsto (fun N : ℕ ↦
      addPertQ (2 * Real.cos (Real.pi / N) : ℂ)
        (fun j ↦ (2 - (ε N (j + 1)) ^ 2) - 2 * Real.cos (Real.pi / N)) (N - 1) -
        chebUC (2 * Real.cos (Real.pi / N) : ℂ) (N - 1)) atTop (𝓝 0))
    (h1N : Tendsto (fun N : ℕ ↦
      addPertQ (2 * Real.cos (Real.pi / N) : ℂ)
        (fun j ↦ (2 - (ε N (j + 1)) ^ 2) - 2 * Real.cos (Real.pi / N)) N -
        chebUC (2 * Real.cos (Real.pi / N) : ℂ) N) atTop (𝓝 0)) :
    Tendsto (fun N ↦ addPertQ 2 (fun k ↦ -(ε N k) ^ 2) N) atTop (𝓝 0) ∧
    Tendsto (fun N ↦ addPertQ 2 (fun k ↦ -(ε N k) ^ 2) (N + 1)) atTop (𝓝 (-1)) ∧
    Tendsto (fun N ↦ addPertR 2 (fun k ↦ -(ε N k) ^ 2) N) atTop (𝓝 (-1)) ∧
    Tendsto (fun N ↦ addPertR 2 (fun k ↦ -(ε N k) ^ 2) (N + 1)) atTop (𝓝 (-1)) := by
  have hq_N : Tendsto (fun N ↦ addPertQ 2 (fun k ↦ -(ε N k) ^ 2) N) atTop (𝓝 0) := by
    refine h0N.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with N hN
    rw [chebUC_pi_div_N hN, sub_zero, addPertQ_eq_real_rec]
  have hq_N1 : Tendsto (fun N ↦ addPertQ 2 (fun k ↦ -(ε N k) ^ 2) (N + 1)) atTop (𝓝 (-1)) := by
    have h := h0N1.sub_const (1 : ℂ)
    rw [zero_sub] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with N hN
    rw [chebUC_pi_div_N_add_one hN, sub_neg_eq_add, add_sub_cancel_right, addPertQ_eq_real_rec]
  have hs_N1 : Tendsto (fun N : ℕ ↦
      addPertQ (2 * Real.cos (Real.pi / N) : ℂ)
        (fun j ↦ (2 - (ε N (j + 1)) ^ 2) - 2 * Real.cos (Real.pi / N)) (N - 1)) atTop (𝓝 1) := by
    have h := h1Nsub.add_const (1 : ℂ)
    rw [zero_add] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with N hN
    rw [chebUC_pi_div_N_sub_one hN, sub_add_cancel]
  have hs_N : Tendsto (fun N : ℕ ↦
      addPertQ (2 * Real.cos (Real.pi / N) : ℂ)
        (fun j ↦ (2 - (ε N (j + 1)) ^ 2) - 2 * Real.cos (Real.pi / N)) N) atTop (𝓝 0) := by
    refine h1N.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with N hN
    rw [chebUC_pi_div_N hN, sub_zero]
  have hr_N : Tendsto (fun N ↦ addPertR 2 (fun k ↦ -(ε N k) ^ 2) N) atTop (𝓝 (-1)) := by
    have hlim := hq_N.sub hs_N1
    rw [show (0 : ℂ) - 1 = -1 by norm_num] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have h := addPertR_eq_sub_shifted (2 * Real.cos (Real.pi / N) : ℂ)
      (fun j ↦ (2 - (ε N j) ^ 2) - 2 * Real.cos (Real.pi / N)) hN
    rw [addPertR_eq_real_rec, addPertQ_eq_real_rec] at h; exact h.symm
  have hr_N1 : Tendsto (fun N ↦ addPertR 2 (fun k ↦ -(ε N k) ^ 2) (N + 1)) atTop (𝓝 (-1)) := by
    have hlim := hq_N1.sub hs_N
    rw [show (-1 : ℂ) - 0 = -1 by norm_num] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N _
    have h := addPertR_eq_sub_shifted (2 * Real.cos (Real.pi / N) : ℂ)
      (fun j ↦ (2 - (ε N j) ^ 2) - 2 * Real.cos (Real.pi / N)) (by omega : 1 ≤ N + 1)
    rw [addPertR_eq_real_rec, addPertQ_eq_real_rec] at h; simpa using h.symm
  exact ⟨hq_N, hq_N1, hr_N, hr_N1⟩

private lemma norm_two_sub_sq_sub_two_cos_le_cubic {C : ℝ} (_hC : 0 ≤ C) {N : ℕ} (hN : 2 ≤ N)
    {z : ℂ} (hz : ‖z - Real.pi / N‖ ≤ C / (N : ℝ) ^ 3) :
    ‖(2 - z ^ 2) - 2 * Real.cos (Real.pi / N)‖ ≤
      ((Real.pi ^ 4 / 12 + 2 * Real.pi * C + C ^ 2) / (N : ℝ) ^ 4) := by
  set α : ℂ := z - ((Real.pi / N : ℝ) : ℂ)
  have hα : ‖α‖ ≤ C / (N : ℝ) ^ 3 := by simpa [α, Complex.ofReal_div] using hz
  have hz_eq : z = (Real.pi / N : ℝ) + α := by simp [α]
  have hid : (2 - z ^ 2) - 2 * (Real.cos (Real.pi / N) : ℂ) =
      ((2 - (Real.pi / N : ℝ) ^ 2 - 2 * Real.cos (Real.pi / N) : ℝ) : ℂ) -
        (2 * (Real.pi / N : ℝ) * α + α ^ 2) := by rw [hz_eq]; push_cast; ring
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have h1 : ‖((2 - (Real.pi / N : ℝ) ^ 2 - 2 * Real.cos (Real.pi / N) : ℝ) : ℂ)‖ ≤
      (Real.pi ^ 4 / 12) / (N : ℝ) ^ 4 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    simpa [div_pow, div_div, mul_comm (12 : ℝ)] using abs_two_sub_sq_sub_two_cos_le (Real.pi / N)
  have h2 : ‖2 * (Real.pi / N : ℝ) * α‖ ≤ 2 * Real.pi * C / (N : ℝ) ^ 4 := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (div_pos Real.pi_pos hNpos)]
    calc 2 * (Real.pi / N) * ‖α‖ ≤ 2 * (Real.pi / N) * (C / (N : ℝ) ^ 3) := by gcongr
      _ = 2 * Real.pi * C / (N : ℝ) ^ 4 := by ring
  have h3 : ‖α ^ 2‖ ≤ C ^ 2 / (N : ℝ) ^ 4 := by
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    have hN6 : (N : ℝ) ^ 4 ≤ (N : ℝ) ^ 6 := pow_le_pow_right₀ hN1 (by omega)
    calc ‖α ^ 2‖ = ‖α‖ ^ 2 := norm_pow α 2
      _ ≤ (C / (N : ℝ) ^ 3) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hα 2
      _ = C ^ 2 / (N : ℝ) ^ 6 := by ring
      _ ≤ C ^ 2 / (N : ℝ) ^ 4 := div_le_div_of_nonneg_left (sq_nonneg C) (by positivity) hN6
  rw [hid]
  calc ‖((2 - (Real.pi / N : ℝ) ^ 2 - 2 * Real.cos (Real.pi / N) : ℝ) : ℂ) -
        (2 * (Real.pi / N : ℝ) * α + α ^ 2)‖
    ≤ ‖((2 - (Real.pi / N : ℝ) ^ 2 - 2 * Real.cos (Real.pi / N) : ℝ) : ℂ)‖ +
        ‖2 * (Real.pi / N : ℝ) * α + α ^ 2‖ := norm_sub_le _ _
    _ ≤ ‖((2 - (Real.pi / N : ℝ) ^ 2 - 2 * Real.cos (Real.pi / N) : ℝ) : ℂ)‖ +
        (‖2 * (Real.pi / N : ℝ) * α‖ + ‖α ^ 2‖) := add_le_add le_rfl (norm_add_le _ _)
    _ ≤ (Real.pi ^ 4 / 12) / (N : ℝ) ^ 4 + (2 * Real.pi * C / (N : ℝ) ^ 4 + C ^ 2 / (N : ℝ) ^ 4) :=
        add_le_add h1 (add_le_add h2 h3)
    _ = (Real.pi ^ 4 / 12 + 2 * Real.pi * C + C ^ 2) / (N : ℝ) ^ 4 := by ring

private lemma tendsto_diff_cubic_at {ε : ℕ → ℕ → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hε : ∀ᶠ N : ℕ in atTop, ∀ k ∈ Finset.Icc 1 N, ‖ε N k - Real.pi / N‖ ≤ C / (N : ℝ) ^ 3)
    (sh : ℕ) (hsh : sh = 0 ∨ sh = 1) (m : ℕ → ℕ) (hm : ∀ N, m N ≤ N + 1 - sh) :
    Tendsto (fun N : ℕ ↦
      addPertQ (2 * Real.cos (Real.pi / N) : ℂ)
        (fun j ↦ (2 - (ε N (j + sh)) ^ 2) - 2 * Real.cos (Real.pi / N)) (m N) -
        chebUC (2 * Real.cos (Real.pi / N) : ℂ) (m N)) atTop (𝓝 0) := by
  let K : ℝ := Real.pi ^ 4 / 12 + 2 * Real.pi * C + C ^ 2
  have hK : 0 ≤ K := by positivity
  let M : ℝ := (Real.exp (K / 2) / 2) * (K / 2)
  have hM : 0 ≤ M := by positivity
  have hlim : Tendsto (fun N : ℕ ↦ M / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  refine squeeze_zero' (by filter_upwards with N; exact norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop 2, hε] with N hN2 hεN
  rw [sub_zero]
  set x : ℂ := 2 * Real.cos (Real.pi / N)
  set d : ℕ → ℂ := fun j ↦ (2 - (ε N (j + sh)) ^ 2) - x
  have hd_bound : ∀ j ∈ Finset.Icc 1 (N - sh), ‖d j‖ ≤ K / (N : ℝ) ^ 4 := by
    intro j hj
    have hj1 : j + sh ∈ Finset.Icc 1 N := by
      rw [Finset.mem_Icc] at hj ⊢; rcases hsh with rfl | rfl <;> omega
    simpa [d, x, Complex.ofReal_div, Complex.ofReal_natCast] using
      norm_two_sub_sq_sub_two_cos_le_cubic hC hN2 (hεN (j + sh) hj1)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hNpos : (0 : ℝ) < N := by linarith
  have hN24 : (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 4 := pow_le_pow_right₀ hN1 (by omega)
  let d' : ℕ → ℂ := fun j ↦ if j ≤ N - sh then d j else 0
  have hq_eq : ∀ k ≤ N + 1 - sh, addPertQ x d k = addPertQ x d' k := by
    intro k hk
    induction k using Nat.twoStepInduction with
    | zero => simp
    | one => simp
    | more k ih0 ih1 =>
      simp only [addPertQ_add_two]
      have hk1 : k + 1 ≤ N - sh := by omega
      have hdeq : d (k + 1) = d' (k + 1) := by simp [d', hk1]
      rw [hdeq, ih0 (by omega), ih1 (by omega)]
  have hd'_bound : ∀ j ∈ Finset.Icc 1 N, ‖d' j‖ ≤ K / (N : ℝ) ^ (2 + (0 : ℝ)) := by
    intro j hj
    rw [add_zero, Real.rpow_two]
    by_cases hle : j ≤ N - sh
    · have hjmem : j ∈ Finset.Icc 1 (N - sh) :=
        Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, hle⟩
      calc ‖d' j‖ = ‖d j‖ := by simp [d', hle]
        _ ≤ K / (N : ℝ) ^ 4 := hd_bound j hjmem
        _ ≤ K / (N : ℝ) ^ 2 := div_le_div_of_nonneg_left hK (by positivity) hN24
    · dsimp only [d']; split_ifs; rw [norm_zero]; positivity
  have hq_norm : ∀ j ∈ Finset.Icc 1 (N + 1),
      ‖addPertQ x d' j‖ ≤ (Real.exp (K / 2) / 2) * N := fun j hj ↦
    norm_addPertQ_le_C_mul_N hN2 hK le_rfl d' hd'_bound (Finset.mem_Icc.mp hj).2
  have hsin_pos := sin_pi_div_pos hN2
  have hJ := two_div_le_sin_pi_div hN2
  have hsum_le : ∑ j ∈ Finset.Icc 1 (N + 1 - sh - 1),
      ‖d' j * addPertQ x d' j‖ ≤ (M / (N : ℝ)) * Real.sin (Real.pi / N) := by
    have hsub1 : Finset.Icc 1 (N + 1 - sh - 1) ⊆ Finset.Icc 1 (N - sh) :=
      Finset.Icc_subset_Icc_right (by omega)
    calc ∑ j ∈ Finset.Icc 1 (N + 1 - sh - 1), ‖d' j * addPertQ x d' j‖
      ≤ ∑ j ∈ Finset.Icc 1 (N - sh), (K / (N : ℝ) ^ 4) * ((Real.exp (K / 2) / 2) * N) := by
          refine (Finset.sum_le_sum_of_subset_of_nonneg hsub1 fun _ _ _ ↦ norm_nonneg _).trans
            (Finset.sum_le_sum fun j hj ↦ ?_)
          rw [norm_mul]
          have hle : j ≤ N - sh := (Finset.mem_Icc.mp hj).2
          have h1 : ‖d' j‖ ≤ K / (N : ℝ) ^ 4 := by simpa [d', hle] using hd_bound j hj
          have h2 : ‖addPertQ x d' j‖ ≤ (Real.exp (K / 2) / 2) * N :=
            hq_norm j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, by omega⟩)
          exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = ((Finset.Icc 1 (N - sh)).card : ℝ) *
            ((K / (N : ℝ) ^ 4) * ((Real.exp (K / 2) / 2) * N)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) * ((K / (N : ℝ) ^ 4) * ((Real.exp (K / 2) / 2) * N)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast (by rw [Nat.card_Icc]; omega : (Finset.Icc 1 (N - sh)).card ≤ N)
      _ = (M / (N : ℝ)) * (2 / N) := by dsimp [M]; field_simp [hNpos.ne']
      _ ≤ (M / (N : ℝ)) * Real.sin (Real.pi / N) :=
          mul_le_mul_of_nonneg_left hJ (by positivity)
  rw [hq_eq (m N) (hm N)]
  exact abs_addPertQ_sub_chebUC_le_of_sum_le hsin_pos d' hsum_le (hm N)

/-- Convergence of the additive recurrence (`Theorem B(4)`):
if `‖ε N k - π / N‖ ≤ C / N^3` uniformly for `1 ≤ k ≤ N`, then `q_N → 0`, `q_{N+1} → -1`,
`r_N → -1`, and `r_{N+1} → -1`. -/
theorem tendsto_addPertQ_R_of_additive_cubic (ε : ℕ → ℕ → ℂ)
    (hε : ∃ C ≥ 0, ∀ᶠ N : ℕ in atTop,
      ∀ k ∈ Finset.Icc 1 N, ‖ε N k - Real.pi / N‖ ≤ C / (N : ℝ) ^ 3) :
    Tendsto (fun N ↦ addPertQ 2 (fun k ↦ -(ε N k) ^ 2) N) atTop (𝓝 0) ∧
    Tendsto (fun N ↦ addPertQ 2 (fun k ↦ -(ε N k) ^ 2) (N + 1)) atTop (𝓝 (-1)) ∧
    Tendsto (fun N ↦ addPertR 2 (fun k ↦ -(ε N k) ^ 2) N) atTop (𝓝 (-1)) ∧
    Tendsto (fun N ↦ addPertR 2 (fun k ↦ -(ε N k) ^ 2) (N + 1)) atTop (𝓝 (-1)) := by
  rcases hε with ⟨C, hC, hNε⟩
  refine tendsto_addPertQ_R_of_endpoint_diff ε
    (tendsto_diff_cubic_at hC hNε 0 (Or.inl rfl) id fun N ↦ by dsimp; omega)
    (tendsto_diff_cubic_at hC hNε 0 (Or.inl rfl) (· + 1) fun N ↦ by dsimp; omega)
    (tendsto_diff_cubic_at hC hNε 1 (Or.inr rfl) (· - 1) fun N ↦ by dsimp; omega)
    (tendsto_diff_cubic_at hC hNε 1 (Or.inr rfl) id fun N ↦ by dsimp; omega)

private lemma norm_two_sub_sq_paired_decomp {N : ℕ} (hN : 2 ≤ N) (cVal : ℂ) :
    ‖(2 - ((Real.pi / N : ℂ) + cVal / (N : ℂ) ^ 2) ^ 2) - 2 * Real.cos (Real.pi / N) -
      (-2 * Real.pi * cVal / (N : ℂ) ^ 3)‖ ≤
      (Real.pi ^ 4 / 12 + ‖cVal‖ ^ 2) / (N : ℝ) ^ 4 := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hid : (2 - ((Real.pi / N : ℂ) + cVal / (N : ℂ) ^ 2) ^ 2) -
      2 * (Real.cos (Real.pi / N) : ℂ) - (-2 * Real.pi * cVal / (N : ℂ) ^ 3) =
      ((2 - (Real.pi / N : ℝ) ^ 2 - 2 * Real.cos (Real.pi / N) : ℝ) : ℂ) -
        cVal ^ 2 / (N : ℂ) ^ 4 := by
    have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast; field_simp [hNc]; ring
  rw [hid]
  have h1 : ‖((2 - (Real.pi / N : ℝ) ^ 2 - 2 * Real.cos (Real.pi / N) : ℝ) : ℂ)‖ ≤
      (Real.pi ^ 4 / 12) / (N : ℝ) ^ 4 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    simpa [div_pow, div_div, mul_comm (12 : ℝ)] using abs_two_sub_sq_sub_two_cos_le (Real.pi / N)
  have h2 : ‖cVal ^ 2 / (N : ℂ) ^ 4‖ = ‖cVal‖ ^ 2 / (N : ℝ) ^ 4 := by
    rw [norm_div, norm_pow, norm_pow, Complex.norm_natCast]
  calc ‖((2 - (Real.pi / N : ℝ) ^ 2 - 2 * Real.cos (Real.pi / N) : ℝ) : ℂ) -
        cVal ^ 2 / (N : ℂ) ^ 4‖
    ≤ ‖((2 - (Real.pi / N : ℝ) ^ 2 - 2 * Real.cos (Real.pi / N) : ℝ) : ℂ)‖ +
        ‖cVal ^ 2 / (N : ℂ) ^ 4‖ := norm_sub_le _ _
    _ ≤ (Real.pi ^ 4 / 12) / (N : ℝ) ^ 4 + ‖cVal‖ ^ 2 / (N : ℝ) ^ 4 := add_le_add h1 (le_of_eq h2)
    _ = (Real.pi ^ 4 / 12 + ‖cVal‖ ^ 2) / (N : ℝ) ^ 4 := by ring

private lemma norm_sum_c_mul_U_pair {N : ℕ} (hN : 4 ≤ N) {C : ℝ} (hC : 0 ≤ C)
    (c : ℕ → ℂ) (k_ex : ℕ)
    (hc_bd : ∀ k ∈ Finset.Icc 1 N, ‖c k‖ ≤ C)
    (hc_pair : ∀ k ∈ Finset.Icc 1 (N - 1), k ≠ k_ex → ‖c k + c (N - k)‖ ≤ C / N)
    (sh : ℕ) (hsh : sh = 0 ∨ sh = 1) (m : ℕ) (hm : m = N - 1 ∨ m = N) :
    ‖∑ j ∈ Finset.Icc 1 (m - sh),
      c (j + sh) * chebUC (2 * Real.cos (Real.pi / N) : ℂ) j *
        chebUC (2 * Real.cos (Real.pi / N) : ℂ) (m - j)‖ ≤ (9 * C) * (N : ℝ) ^ 2 := by
  have hN2 : 2 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  set U : ℕ → ℂ := fun j ↦ chebUC (2 * Real.cos (Real.pi / N) : ℂ) j
  have hU_bd : ∀ j, ‖U j‖ ≤ (N : ℝ) / 2 := fun j ↦ norm_chebUC_pi_div_le hN2 j
  have hU_sym : ∀ j ≤ N, U (N - j) = U j := by
    intro j hj
    have h := congrArg ((↑) : ℝ → ℂ) (chebU_pi_div_sub hN2 hj)
    have hx : ((2 * Real.cos (Real.pi / N) : ℝ) : ℂ) = 2 * Real.cos (Real.pi / N) := by
      push_cast; rfl
    simpa [U, chebU_ofReal, hx] using h
  have hU_diff : ∀ j ∈ Finset.Icc 1 N, ‖U j - U (j - 1)‖ ≤ 2 := fun j hj ↦
    norm_chebUC_pi_div_sub_prev_le hN2 (Finset.mem_Icc.mp hj).1
  have hS_U : ‖∑ j ∈ Finset.Icc 1 (N - 1), c j * U j ^ 2‖ ≤ 3 * C * (N : ℝ) ^ 2 := by
    let f : ℕ → ℂ := fun j ↦ c j * U j ^ 2
    have h2S : (2 : ℂ) * ∑ j ∈ Finset.Icc 1 (N - 1), f j =
        ∑ j ∈ Finset.Icc 1 (N - 1), (f j + f (N - j)) := by
      rw [two_mul, Finset.sum_add_distrib]; congr 1
      refine Finset.sum_bij (fun j _ ↦ N - j) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
      · intro j1 hj1 j2 hj2 h; rw [Finset.mem_Icc] at hj1 hj2; omega
      · intro j hj; rw [Finset.mem_Icc] at hj
        exact ⟨N - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j hj; rw [Finset.mem_Icc] at hj; rw [Nat.sub_sub_self (by omega)]
    have hpair_bd : ∀ j ∈ Finset.Icc 1 (N - 1),
        ‖f j + f (N - j)‖ ≤
          if j = k_ex ∨ j = N - k_ex then 2 * C * ((N : ℝ) / 2) ^ 2
          else (C / N) * ((N : ℝ) / 2) ^ 2 := by
      intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hjN : j ≤ N - 1 := (Finset.mem_Icc.mp hj).2
      have hUeq : U (N - j) ^ 2 = U j ^ 2 := by rw [hU_sym j (by omega)]
      have hsum_f : f j + f (N - j) = (c j + c (N - j)) * U j ^ 2 := by
        dsimp [f]; rw [hUeq]; ring
      have hU2 : ‖U j ^ 2‖ ≤ ((N : ℝ) / 2) ^ 2 := by
        rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hU_bd j) 2
      split_ifs with hex
      · rw [hsum_f, norm_mul]
        have hc2 : ‖c j + c (N - j)‖ ≤ 2 * C := by
          have h1 := hc_bd j (Finset.mem_Icc.mpr ⟨hj1, by omega⟩)
          have h2 := hc_bd (N - j) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          exact (norm_add_le _ _).trans (by linarith)
        exact mul_le_mul hc2 hU2 (norm_nonneg _) (by positivity)
      · rw [hsum_f, norm_mul]
        exact mul_le_mul (hc_pair j hj fun h ↦ hex (Or.inl h)) hU2 (norm_nonneg _) (by positivity)
    have hsum_2S : ‖(2 : ℂ) * ∑ j ∈ Finset.Icc 1 (N - 1), f j‖ ≤ 6 * C * (N : ℝ) ^ 2 := by
      rw [h2S]
      have htri : ‖∑ j ∈ Finset.Icc 1 (N - 1), (f j + f (N - j))‖ ≤
          ∑ j ∈ Finset.Icc 1 (N - 1),
            (if j = k_ex ∨ j = N - k_ex then 2 * C * ((N : ℝ) / 2) ^ 2
             else (C / N) * ((N : ℝ) / 2) ^ 2) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum hpair_bd)
      have h1 : ∀ j ∈ Finset.Icc 1 (N - 1),
          (if j = k_ex ∨ j = N - k_ex then 2 * C * ((N : ℝ) / 2) ^ 2
           else (C / N) * ((N : ℝ) / 2) ^ 2) ≤
          (C / N) * ((N : ℝ) / 2) ^ 2 +
            (if j = k_ex then 2 * C * ((N : ℝ) / 2) ^ 2 else 0) +
            (if j = N - k_ex then 2 * C * ((N : ℝ) / 2) ^ 2 else 0) := by
        intro j _
        have hA0 : 0 ≤ C / (N : ℝ) * ((N : ℝ) / 2) ^ 2 := by positivity
        have hB0 : 0 ≤ 2 * C * ((N : ℝ) / 2) ^ 2 := by positivity
        split_ifs <;> first | linarith | tauto
      have hite1 : ∑ j ∈ Finset.Icc 1 (N - 1),
          (if j = k_ex then 2 * C * ((N : ℝ) / 2) ^ 2 else (0 : ℝ)) ≤
          2 * C * ((N : ℝ) / 2) ^ 2 := by
        rw [Finset.sum_ite_eq']; split_ifs
        · exact le_rfl
        · positivity
      have hite2 : ∑ j ∈ Finset.Icc 1 (N - 1),
          (if j = N - k_ex then 2 * C * ((N : ℝ) / 2) ^ 2 else (0 : ℝ)) ≤
          2 * C * ((N : ℝ) / 2) ^ 2 := by
        rw [Finset.sum_ite_eq']; split_ifs
        · exact le_rfl
        · positivity
      have hmain : ∑ j ∈ Finset.Icc 1 (N - 1), (C / N) * ((N : ℝ) / 2) ^ 2 ≤
          C * (N : ℝ) ^ 2 / 4 := by
        rw [Finset.sum_const, nsmul_eq_mul]
        have hcard : ((Finset.Icc 1 (N - 1)).card : ℝ) ≤ N := by
          rw [Nat.card_Icc]; exact_mod_cast (by omega : N - 1 ≤ N)
        calc ((Finset.Icc 1 (N - 1)).card : ℝ) * ((C / N) * ((N : ℝ) / 2) ^ 2)
          ≤ N * ((C / N) * ((N : ℝ) / 2) ^ 2) := mul_le_mul_of_nonneg_right hcard (by positivity)
          _ = C * (N : ℝ) ^ 2 / 4 := by field_simp [hNpos.ne']; ring
      have hsum_ite := Finset.sum_le_sum h1
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum_ite
      have hhalf_sq : 2 * C * ((N : ℝ) / 2) ^ 2 = C * (N : ℝ) ^ 2 / 2 := by ring
      calc ‖∑ j ∈ Finset.Icc 1 (N - 1), (f j + f (N - j))‖
        ≤ C * (N : ℝ) ^ 2 / 4 + 2 * C * ((N : ℝ) / 2) ^ 2 + 2 * C * ((N : ℝ) / 2) ^ 2 :=
            htri.trans (hsum_ite.trans (add_le_add (add_le_add hmain hite1) hite2))
        _ = (5 / 4 : ℝ) * C * (N : ℝ) ^ 2 := by rw [hhalf_sq]; ring
        _ ≤ 6 * C * (N : ℝ) ^ 2 := by nlinarith [sq_nonneg (N : ℝ)]
    rw [norm_mul, Complex.norm_ofNat] at hsum_2S; linarith
  have hdiff_sum :
      ‖∑ j ∈ Finset.Icc 1 (m - sh), c (j + sh) * U j * U (m - j) -
        ∑ j ∈ Finset.Icc 1 (N - 1), c j * U j ^ 2‖ ≤ 6 * C * (N : ℝ) ^ 2 := by
    have herr_step : ∀ j ∈ Finset.Icc 1 (N - 2),
        ‖U j * U (m - j) - U (j + sh) ^ 2‖ ≤ 3 * (N : ℝ) := by
      intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hjN : j ≤ N - 2 := (Finset.mem_Icc.mp hj).2
      have hUm : ‖U (m - j) - U j‖ ≤ 2 := by
        rcases hm with rfl | rfl
        · have hsym := hU_sym (N - 1 - j) (by omega)
          rw [show N - (N - 1 - j) = j + 1 by omega] at hsym
          rw [← hsym]
          simpa using hU_diff (j + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        · rw [hU_sym j (by omega), sub_self, norm_zero]; norm_num
      have hUjsh : ‖U (j + sh) - U j‖ ≤ 2 := by
        rcases hsh with rfl | rfl
        · simp
        · simpa using hU_diff (j + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      have hid : U j * U (m - j) - U (j + sh) ^ 2 =
          U j * (U (m - j) - U j) - (U (j + sh) - U j) * (U (j + sh) + U j) := by ring
      rw [hid]
      calc ‖U j * (U (m - j) - U j) - (U (j + sh) - U j) * (U (j + sh) + U j)‖
        ≤ ‖U j‖ * ‖U (m - j) - U j‖ + ‖U (j + sh) - U j‖ * (‖U (j + sh)‖ + ‖U j‖) :=
          (norm_sub_le _ _).trans (add_le_add (by rw [norm_mul])
            (by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)))
        _ ≤ ((N : ℝ) / 2) * 2 + 2 * ((N : ℝ) / 2 + (N : ℝ) / 2) := by gcongr <;> apply hU_bd
        _ = 3 * (N : ℝ) := by ring
    have hcore_m : ∑ j ∈ Finset.Icc 1 (m - sh), c (j + sh) * U j * U (m - j) =
        ∑ j ∈ Finset.Icc 1 (N - 2), c (j + sh) * U j * U (m - j) +
          ∑ j ∈ Finset.Icc (N - 1) (m - sh), c (j + sh) * U j * U (m - j) := by
      have hIcc : Finset.Icc 1 (m - sh) =
          Finset.Icc 1 (N - 2) ∪ Finset.Icc (N - 1) (m - sh) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_union]
        rcases hm with rfl | rfl <;> rcases hsh with rfl | rfl <;> omega
      rw [hIcc, Finset.sum_union]
      rw [Finset.disjoint_left]; intro j hj1 hj2; rw [Finset.mem_Icc] at hj1 hj2; omega
    have hreidx : ∑ j ∈ Finset.Icc 1 (N - 2), c (j + sh) * U (j + sh) ^ 2 =
        ∑ r ∈ Finset.Icc (1 + sh) (N - 2 + sh), c r * U r ^ 2 := by
      refine Finset.sum_bij (fun j _ ↦ j + sh) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
      · intro a _ b _ h; omega
      · intro r hr; rw [Finset.mem_Icc] at hr
        exact ⟨r - sh, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro _ _; rfl
    have hdiff_core :
        ‖∑ j ∈ Finset.Icc 1 (N - 2), c (j + sh) * U j * U (m - j) -
          ∑ j ∈ Finset.Icc 1 (N - 2), c (j + sh) * U (j + sh) ^ 2‖ ≤ 3 * C * (N : ℝ) ^ 2 := by
      rw [← Finset.sum_sub_distrib]
      calc ‖∑ j ∈ Finset.Icc 1 (N - 2),
            (c (j + sh) * U j * U (m - j) - c (j + sh) * U (j + sh) ^ 2)‖
        ≤ ∑ j ∈ Finset.Icc 1 (N - 2),
            ‖c (j + sh) * (U j * U (m - j) - U (j + sh) ^ 2)‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦
            le_of_eq (congrArg norm (by ring)))
        _ ≤ ∑ j ∈ Finset.Icc 1 (N - 2), C * (3 * (N : ℝ)) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_; rw [norm_mul]
            have hjmem : j + sh ∈ Finset.Icc 1 N := by
              rw [Finset.mem_Icc] at hj ⊢; rcases hsh with rfl | rfl <;> omega
            exact mul_le_mul (hc_bd (j + sh) hjmem) (herr_step j hj) (norm_nonneg _) hC
        _ = ((Finset.Icc 1 (N - 2)).card : ℝ) * (3 * C * N) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ (N : ℝ) * (3 * C * N) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact_mod_cast (by rw [Nat.card_Icc]; omega : (Finset.Icc 1 (N - 2)).card ≤ N)
        _ = 3 * C * (N : ℝ) ^ 2 := by ring
    have htail_m : ‖∑ j ∈ Finset.Icc (N - 1) (m - sh), c (j + sh) * U j * U (m - j)‖ ≤
        2 * C * ((N : ℝ) / 2) ^ 2 := by
      calc ‖∑ j ∈ Finset.Icc (N - 1) (m - sh), c (j + sh) * U j * U (m - j)‖
        ≤ ∑ j ∈ Finset.Icc (N - 1) (m - sh), ‖c (j + sh) * U j * U (m - j)‖ := norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.Icc (N - 1) (m - sh), C * ((N : ℝ) / 2) * ((N : ℝ) / 2) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_; rw [norm_mul, norm_mul]
            have hjmem : j + sh ∈ Finset.Icc 1 N := by
              rw [Finset.mem_Icc] at hj ⊢
              rcases hm with rfl | rfl <;> rcases hsh with rfl | rfl <;> omega
            exact mul_le_mul (mul_le_mul (hc_bd _ hjmem) (hU_bd j) (norm_nonneg _) hC)
              (hU_bd (m - j)) (norm_nonneg _) (by positivity)
        _ = ((Finset.Icc (N - 1) (m - sh)).card : ℝ) * (C * ((N : ℝ) / 2) ^ 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ 2 * (C * ((N : ℝ) / 2) ^ 2) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hcard : (Finset.Icc (N - 1) (m - sh)).card ≤ 2 := by
              rw [Nat.card_Icc]; rcases hm with rfl | rfl <;> rcases hsh with rfl | rfl <;> omega
            exact_mod_cast hcard
        _ = 2 * C * ((N : ℝ) / 2) ^ 2 := by ring
    have htail_r : ‖∑ r ∈ Finset.Icc (1 + sh) (N - 2 + sh), c r * U r ^ 2 -
        ∑ j ∈ Finset.Icc 1 (N - 1), c j * U j ^ 2‖ ≤ 2 * C * ((N : ℝ) / 2) ^ 2 := by
      rcases hsh with rfl | rfl
      · have hIcc : Finset.Icc 1 (N - 1) = insert (N - 1) (Finset.Icc (1 + 0) (N - 2 + 0)) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), sub_add_cancel_right,
          norm_neg, norm_mul, norm_pow]
        have h1 := mul_le_mul (hc_bd (N - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
          (pow_le_pow_left₀ (norm_nonneg _) (hU_bd (N - 1)) 2) (by positivity) hC
        nlinarith [sq_nonneg ((N : ℝ) / 2)]
      · have hIcc : Finset.Icc 1 (N - 1) = insert 1 (Finset.Icc (1 + 1) (N - 2 + 1)) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), sub_add_cancel_right,
          norm_neg, norm_mul, norm_pow]
        have h1 := mul_le_mul (hc_bd 1 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
          (pow_le_pow_left₀ (norm_nonneg _) (hU_bd 1) 2) (by positivity) hC
        nlinarith [sq_nonneg ((N : ℝ) / 2)]
    have hid_sum : ∑ j ∈ Finset.Icc 1 (m - sh), c (j + sh) * U j * U (m - j) -
        ∑ j ∈ Finset.Icc 1 (N - 1), c j * U j ^ 2 =
        (∑ j ∈ Finset.Icc 1 (N - 2), c (j + sh) * U j * U (m - j) -
          ∑ j ∈ Finset.Icc 1 (N - 2), c (j + sh) * U (j + sh) ^ 2) +
          ∑ j ∈ Finset.Icc (N - 1) (m - sh), c (j + sh) * U j * U (m - j) +
          (∑ r ∈ Finset.Icc (1 + sh) (N - 2 + sh), c r * U r ^ 2 -
            ∑ j ∈ Finset.Icc 1 (N - 1), c j * U j ^ 2) := by
      rw [hcore_m, ← hreidx]; ring
    rw [hid_sum]
    have htri3 := (norm_add_le
      ((∑ j ∈ Finset.Icc 1 (N - 2), c (j + sh) * U j * U (m - j) -
          ∑ j ∈ Finset.Icc 1 (N - 2), c (j + sh) * U (j + sh) ^ 2) +
        ∑ j ∈ Finset.Icc (N - 1) (m - sh), c (j + sh) * U j * U (m - j))
      (∑ r ∈ Finset.Icc (1 + sh) (N - 2 + sh), c r * U r ^ 2 -
        ∑ j ∈ Finset.Icc 1 (N - 1), c j * U j ^ 2)).trans
      (add_le_add (norm_add_le _ _) le_rfl)
    nlinarith [htri3, hdiff_core, htail_m, htail_r, sq_nonneg (N : ℝ)]
  calc ‖∑ j ∈ Finset.Icc 1 (m - sh), c (j + sh) * U j * U (m - j)‖
    = ‖(∑ j ∈ Finset.Icc 1 (m - sh), c (j + sh) * U j * U (m - j) -
          ∑ j ∈ Finset.Icc 1 (N - 1), c j * U j ^ 2) +
        ∑ j ∈ Finset.Icc 1 (N - 1), c j * U j ^ 2‖ := by congr 1; ring
    _ ≤ ‖∑ j ∈ Finset.Icc 1 (m - sh), c (j + sh) * U j * U (m - j) -
          ∑ j ∈ Finset.Icc 1 (N - 1), c j * U j ^ 2‖ +
        ‖∑ j ∈ Finset.Icc 1 (N - 1), c j * U j ^ 2‖ := norm_add_le _ _
    _ ≤ 6 * C * (N : ℝ) ^ 2 + 3 * C * (N : ℝ) ^ 2 := add_le_add hdiff_sum hS_U
    _ = 9 * C * (N : ℝ) ^ 2 := by ring

private lemma paired_diff_at_N_sub_one_or_N {ε c : ℕ → ℕ → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hε : ∀ N k, ε N k = (Real.pi / N : ℂ) + c N k / (N : ℂ) ^ 2)
    (hc : ∀ᶠ N : ℕ in atTop, ∃ k_ex : ℕ,
      (∀ k ∈ Finset.Icc 1 N, ‖c N k‖ ≤ C) ∧
      (∀ k ∈ Finset.Icc 1 (N - 1), k ≠ k_ex → ‖c N k + c N (N - k)‖ ≤ C / N))
    (sh : ℕ) (hsh : sh = 0 ∨ sh = 1) (m : ℕ → ℕ) (hm : ∀ N, m N = N - 1 ∨ m N = N) :
    Tendsto (fun N : ℕ ↦
      addPertQ (2 * Real.cos (Real.pi / N) : ℂ)
        (fun j ↦ (2 - (ε N (j + sh)) ^ 2) - 2 * Real.cos (Real.pi / N)) (m N) -
        chebUC (2 * Real.cos (Real.pi / N) : ℂ) (m N)) atTop (𝓝 0) := by
  let A : ℝ := Real.pi ^ 4 / 12 + 2 * Real.pi * C + C ^ 2
  have hA : 0 ≤ A := by positivity
  let B : ℝ := (Real.exp (A / 2) / 2) * (A / 2)
  have hB : 0 ≤ B := by positivity
  let M : ℝ :=
    (Real.pi ^ 4 / 12 + C ^ 2) * (Real.exp (A / 2) / 2) / 2 + Real.pi * C * B + 18 * Real.pi * C
  have hM : 0 ≤ M := by positivity
  have hlim : Tendsto (fun N : ℕ ↦ M / N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  refine squeeze_zero' (by filter_upwards with N; exact norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop 4, hc] with N hN4 ⟨k_ex, hc_bd, hc_pair⟩
  rw [sub_zero]
  have hN2 : 2 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hsin_pos := sin_pi_div_pos hN2
  have hJ := two_div_le_sin_pi_div hN2
  set x : ℂ := 2 * Real.cos (Real.pi / N)
  set d : ℕ → ℂ := fun j ↦ (2 - (ε N (j + sh)) ^ 2) - x
  let d' : ℕ → ℂ := fun j ↦ if j ≤ N - sh then d j else 0
  have hd_bd : ∀ j ∈ Finset.Icc 1 (N - sh), ‖d j‖ ≤ A / (N : ℝ) ^ 3 := by
    intro j hj
    have hj1 : j + sh ∈ Finset.Icc 1 N := by
      rw [Finset.mem_Icc] at hj ⊢; rcases hsh with rfl | rfl <;> omega
    have h4 : (N : ℝ) ^ 3 ≤ (N : ℝ) ^ 4 := pow_le_pow_right₀ hN1 (by omega)
    have hdecomp := norm_two_sub_sq_paired_decomp hN2 (c N (j + sh))
    have hc_le := hc_bd _ hj1
    have hlead : ‖(-2 * Real.pi * c N (j + sh) / (N : ℂ) ^ 3)‖ ≤
        2 * Real.pi * C / (N : ℝ) ^ 3 := by
      rw [norm_div, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos, norm_pow, Complex.norm_natCast]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hc_le (by positivity)) (by positivity)
    have hrem : (Real.pi ^ 4 / 12 + ‖c N (j + sh)‖ ^ 2) / (N : ℝ) ^ 4 ≤
        (Real.pi ^ 4 / 12 + C ^ 2) / (N : ℝ) ^ 3 := by
      calc (Real.pi ^ 4 / 12 + ‖c N (j + sh)‖ ^ 2) / (N : ℝ) ^ 4
        ≤ (Real.pi ^ 4 / 12 + C ^ 2) / (N : ℝ) ^ 4 := by gcongr
        _ ≤ (Real.pi ^ 4 / 12 + C ^ 2) / (N : ℝ) ^ 3 :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) h4
    calc ‖d j‖
      = ‖(d j - (-2 * Real.pi * c N (j + sh) / (N : ℂ) ^ 3)) +
          (-2 * Real.pi * c N (j + sh) / (N : ℂ) ^ 3)‖ := by congr 1; ring
      _ ≤ ‖d j - (-2 * Real.pi * c N (j + sh) / (N : ℂ) ^ 3)‖ +
          ‖-2 * Real.pi * c N (j + sh) / (N : ℂ) ^ 3‖ := norm_add_le _ _
      _ ≤ (Real.pi ^ 4 / 12 + ‖c N (j + sh)‖ ^ 2) / (N : ℝ) ^ 4 +
            2 * Real.pi * C / (N : ℝ) ^ 3 := by
          gcongr
          simpa [d, x, hε, Complex.ofReal_div, Complex.ofReal_natCast] using hdecomp
      _ ≤ (Real.pi ^ 4 / 12 + C ^ 2) / (N : ℝ) ^ 3 + 2 * Real.pi * C / (N : ℝ) ^ 3 :=
          add_le_add hrem le_rfl
      _ = A / (N : ℝ) ^ 3 := by dsimp [A]; ring
  have hd'_bd : ∀ j ∈ Finset.Icc 1 N, ‖d' j‖ ≤ A / (N : ℝ) ^ (2 + (0 : ℝ)) := by
    intro j hj
    rw [add_zero, Real.rpow_two]
    have h23 : (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 3 := pow_le_pow_right₀ hN1 (by omega)
    by_cases hle : j ≤ N - sh
    · have hjmem : j ∈ Finset.Icc 1 (N - sh) :=
        Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, hle⟩
      calc ‖d' j‖ = ‖d j‖ := by simp [d', hle]
        _ ≤ A / (N : ℝ) ^ 3 := hd_bd j hjmem
        _ ≤ A / (N : ℝ) ^ 2 := div_le_div_of_nonneg_left hA (by positivity) h23
    · dsimp only [d']; split_ifs; rw [norm_zero]; positivity
  have hq_agree : ∀ k ≤ N + 1 - sh, addPertQ x d k = addPertQ x d' k := by
    intro k hk
    induction k using Nat.twoStepInduction with
    | zero => simp
    | one => simp
    | more k ih0 ih1 =>
      simp only [addPertQ_add_two]
      have hk1 : k + 1 ≤ N - sh := by omega
      have hdeq : d (k + 1) = d' (k + 1) := by simp [d', hk1]
      rw [hdeq, ih0 (by omega), ih1 (by omega)]
  have hq'_bd : ∀ k ≤ N + 1, ‖addPertQ x d' k‖ ≤ (Real.exp (A / 2) / 2) * N :=
    fun k hk ↦ norm_addPertQ_le_C_mul_N hN2 hA le_rfl d' hd'_bd hk
  have hq'_diff : ∀ k ≤ N + 1 - sh, ‖addPertQ x d' k - chebUC x k‖ ≤ B := by
    intro k hk
    have hsum_le : ∑ j ∈ Finset.Icc 1 (N + 1 - sh - 1),
        ‖d' j * addPertQ x d' j‖ ≤ B * Real.sin (Real.pi / N) := by
      have hsub1 : Finset.Icc 1 (N + 1 - sh - 1) ⊆ Finset.Icc 1 (N - sh) :=
        Finset.Icc_subset_Icc_right (by omega)
      calc ∑ j ∈ Finset.Icc 1 (N + 1 - sh - 1), ‖d' j * addPertQ x d' j‖
        ≤ ∑ j ∈ Finset.Icc 1 (N - sh), ‖d' j * addPertQ x d' j‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub1 fun _ _ _ ↦ norm_nonneg _
        _ ≤ ∑ j ∈ Finset.Icc 1 (N - sh),
              (A / (N : ℝ) ^ 3) * ((Real.exp (A / 2) / 2) * N) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          rw [norm_mul]
          have hle : j ≤ N - sh := (Finset.mem_Icc.mp hj).2
          have h1 : ‖d' j‖ ≤ A / (N : ℝ) ^ 3 := by simpa [d', hle] using hd_bd j hj
          have h2 : ‖addPertQ x d' j‖ ≤ (Real.exp (A / 2) / 2) * N := hq'_bd j (by omega)
          exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
        _ = ((Finset.Icc 1 (N - sh)).card : ℝ) *
              ((A / (N : ℝ) ^ 3) * ((Real.exp (A / 2) / 2) * N)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (N : ℝ) * ((A / (N : ℝ) ^ 3) * ((Real.exp (A / 2) / 2) * N)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact_mod_cast (by rw [Nat.card_Icc]; omega : (Finset.Icc 1 (N - sh)).card ≤ N)
        _ = B * (2 / N) := by dsimp [B]; field_simp [hNpos.ne']
        _ ≤ B * Real.sin (Real.pi / N) := mul_le_mul_of_nonneg_left hJ hB
    exact abs_addPertQ_sub_chebUC_le_of_sum_le hsin_pos d' hsum_le hk
  have hm_le : m N ≤ N + 1 - sh := by
    rcases hm N with hm_eq | hm_eq <;> rcases hsh with rfl | rfl <;> omega
  rw [hq_agree (m N) hm_le, addPertQ_sub_chebUC_eq_sum]
  set S : ℂ := ∑ j ∈ Finset.Icc 1 (m N - 1), d' j * addPertQ x d' j * chebUC x (m N - j)
  have hS_decomp :
      S = ∑ j ∈ Finset.Icc 1 (m N - 1),
          (d' j - (-2 * Real.pi * c N (j + sh) / (N : ℂ) ^ 3)) *
            addPertQ x d' j * chebUC x (m N - j) +
        (-2 * Real.pi / (N : ℂ) ^ 3) *
          ∑ j ∈ Finset.Icc 1 (m N - 1),
            c N (j + sh) * (addPertQ x d' j - chebUC x j) * chebUC x (m N - j) +
        (-2 * Real.pi / (N : ℂ) ^ 3) *
          ∑ j ∈ Finset.Icc 1 (m N - 1),
            c N (j + sh) * chebUC x j * chebUC x (m N - j) := by
    dsimp [S]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
  have hterm1 : ‖∑ j ∈ Finset.Icc 1 (m N - 1),
        (d' j - (-2 * Real.pi * c N (j + sh) / (N : ℂ) ^ 3)) *
          addPertQ x d' j * chebUC x (m N - j)‖ ≤
      ((Real.pi ^ 4 / 12 + C ^ 2) * (Real.exp (A / 2) / 2) / 2) / N := by
    have hmul_S : Real.sin (Real.pi / N) *
        ‖∑ j ∈ Finset.Icc 1 (m N - 1),
          (d' j - (-2 * Real.pi * c N (j + sh) / (N : ℂ) ^ 3)) *
            addPertQ x d' j * chebUC x (m N - j)‖ =
        ‖∑ j ∈ Finset.Icc 1 (m N - 1),
          (d' j - (-2 * Real.pi * c N (j + sh) / (N : ℂ) ^ 3)) *
            addPertQ x d' j * ((Real.sin (Real.pi / N) : ℂ) * chebUC x (m N - j))‖ := by
      conv_lhs => rw [← Real.norm_of_nonneg hsin_pos.le, ← Complex.norm_real, ← norm_mul,
        Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
    have hprod : Real.sin (Real.pi / N) *
        ‖∑ j ∈ Finset.Icc 1 (m N - 1),
          (d' j - (-2 * Real.pi * c N (j + sh) / (N : ℂ) ^ 3)) *
            addPertQ x d' j * chebUC x (m N - j)‖ ≤
        (((Real.pi ^ 4 / 12 + C ^ 2) * (Real.exp (A / 2) / 2) / 2) / N) *
          Real.sin (Real.pi / N) := by
      rw [hmul_S]
      calc ‖∑ j ∈ Finset.Icc 1 (m N - 1),
            (d' j - (-2 * Real.pi * c N (j + sh) / (N : ℂ) ^ 3)) *
              addPertQ x d' j * ((Real.sin (Real.pi / N) : ℂ) * chebUC x (m N - j))‖
        ≤ ∑ j ∈ Finset.Icc 1 (m N - 1),
            ‖(d' j - (-2 * Real.pi * c N (j + sh) / (N : ℂ) ^ 3)) *
              addPertQ x d' j * ((Real.sin (Real.pi / N) : ℂ) * chebUC x (m N - j))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.Icc 1 (m N - 1),
              ((Real.pi ^ 4 / 12 + C ^ 2) / (N : ℝ) ^ 4) * ((Real.exp (A / 2) / 2) * N) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hj_le : j ≤ N - sh := by
              have := (Finset.mem_Icc.mp hj).2
              rcases hm N with hm_eq | hm_eq <;> rcases hsh with rfl | rfl <;> omega
            have hj1 : j + sh ∈ Finset.Icc 1 N := by
              have := (Finset.mem_Icc.mp hj).1
              rw [Finset.mem_Icc]; rcases hsh with rfl | rfl <;> omega
            have hsin_eq : ‖(Real.sin (Real.pi / N) : ℂ) * chebUC x (m N - j)‖ ≤ 1 := by
              have h := chebUC_two_mul_cos ((Real.pi / N : ℝ) : ℂ) (m N - j)
              have hx' : (2 * Complex.cos ((Real.pi / N : ℝ) : ℂ)) = x := by
                simp only [x, Complex.ofReal_cos]
              rw [mul_comm, hx', ← Complex.ofReal_sin] at h
              rw [h, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
                ← Complex.ofReal_sin, Complex.norm_real, Real.norm_eq_abs]
              exact Real.abs_sin_le_one _
            rw [norm_mul, norm_mul]
            refine (mul_le_of_le_one_right (by positivity) hsin_eq).trans ?_
            have h1 : ‖d' j - (-2 * Real.pi * c N (j + sh) / (N : ℂ) ^ 3)‖ ≤
                (Real.pi ^ 4 / 12 + C ^ 2) / (N : ℝ) ^ 4 := by
              have hd1 := norm_two_sub_sq_paired_decomp hN2 (c N (j + sh))
              have hle : ‖c N (j + sh)‖ ≤ C := hc_bd _ hj1
              calc ‖d' j - (-2 * Real.pi * c N (j + sh) / (N : ℂ) ^ 3)‖
                ≤ (Real.pi ^ 4 / 12 + ‖c N (j + sh)‖ ^ 2) / (N : ℝ) ^ 4 := by
                    simpa [d', d, x, hj_le, hε, Complex.ofReal_div,
                      Complex.ofReal_natCast] using hd1
                _ ≤ (Real.pi ^ 4 / 12 + C ^ 2) / (N : ℝ) ^ 4 := by gcongr
            exact mul_le_mul h1 (hq'_bd j (by omega)) (norm_nonneg _) (by positivity)
        _ = ((Finset.Icc 1 (m N - 1)).card : ℝ) *
              (((Real.pi ^ 4 / 12 + C ^ 2) / (N : ℝ) ^ 4) * ((Real.exp (A / 2) / 2) * N)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (N : ℝ) *
              (((Real.pi ^ 4 / 12 + C ^ 2) / (N : ℝ) ^ 4) * ((Real.exp (A / 2) / 2) * N)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hcard : (Finset.Icc 1 (m N - 1)).card ≤ N := by
              rw [Nat.card_Icc]; rcases hm N with hm_eq | hm_eq <;> omega
            exact_mod_cast hcard
        _ = (((Real.pi ^ 4 / 12 + C ^ 2) * (Real.exp (A / 2) / 2) / 2) / N) * (2 / N) := by
            field_simp [hNpos.ne']
        _ ≤ (((Real.pi ^ 4 / 12 + C ^ 2) * (Real.exp (A / 2) / 2) / 2) / N) *
              Real.sin (Real.pi / N) := mul_le_mul_of_nonneg_left hJ (by positivity)
    nlinarith
  have hpref : ‖(-2 * (Real.pi : ℂ) / (N : ℂ) ^ 3)‖ = 2 * Real.pi / (N : ℝ) ^ 3 := by
    rw [norm_div, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, norm_pow, Complex.norm_natCast]
  have hterm2 : ‖(-2 * Real.pi / (N : ℂ) ^ 3) *
        ∑ j ∈ Finset.Icc 1 (m N - 1),
          c N (j + sh) * (addPertQ x d' j - chebUC x j) * chebUC x (m N - j)‖ ≤
      (Real.pi * C * B) / N := by
    have hinner : ‖∑ j ∈ Finset.Icc 1 (m N - 1),
          c N (j + sh) * (addPertQ x d' j - chebUC x j) * chebUC x (m N - j)‖ ≤
        (N : ℝ) * (C * B * ((N : ℝ) / 2)) := by
      calc ‖∑ j ∈ Finset.Icc 1 (m N - 1),
            c N (j + sh) * (addPertQ x d' j - chebUC x j) * chebUC x (m N - j)‖
        ≤ ∑ j ∈ Finset.Icc 1 (m N - 1),
            ‖c N (j + sh) * (addPertQ x d' j - chebUC x j) * chebUC x (m N - j)‖ := norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.Icc 1 (m N - 1), C * B * ((N : ℝ) / 2) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_; rw [norm_mul, norm_mul]
            have hj_le : j ≤ N - sh := by
              have := (Finset.mem_Icc.mp hj).2
              rcases hm N with hm_eq | hm_eq <;> rcases hsh with rfl | rfl <;> omega
            have hj1 : j + sh ∈ Finset.Icc 1 N := by
              have := (Finset.mem_Icc.mp hj).1
              rw [Finset.mem_Icc]; rcases hsh with rfl | rfl <;> omega
            exact mul_le_mul (mul_le_mul (hc_bd _ hj1) (hq'_diff j (by omega))
              (norm_nonneg _) hC) (norm_chebUC_pi_div_le hN2 (m N - j))
              (norm_nonneg _) (by positivity)
        _ = ((Finset.Icc 1 (m N - 1)).card : ℝ) * (C * B * ((N : ℝ) / 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (N : ℝ) * (C * B * ((N : ℝ) / 2)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hcard : (Finset.Icc 1 (m N - 1)).card ≤ N := by
              rw [Nat.card_Icc]; rcases hm N with hm_eq | hm_eq <;> omega
            exact_mod_cast hcard
    rw [norm_mul, hpref]
    calc (2 * Real.pi / (N : ℝ) ^ 3) *
          ‖∑ j ∈ Finset.Icc 1 (m N - 1),
            c N (j + sh) * (addPertQ x d' j - chebUC x j) * chebUC x (m N - j)‖
      ≤ (2 * Real.pi / (N : ℝ) ^ 3) * ((N : ℝ) * (C * B * ((N : ℝ) / 2))) :=
          mul_le_mul_of_nonneg_left hinner (by positivity)
      _ = (Real.pi * C * B) / N := by field_simp [hNpos.ne']
  have hterm3 : ‖(-2 * Real.pi / (N : ℂ) ^ 3) *
        ∑ j ∈ Finset.Icc 1 (m N - 1),
          c N (j + sh) * chebUC x j * chebUC x (m N - j)‖ ≤
      (18 * Real.pi * C) / N := by
    have heq_sum : ∑ j ∈ Finset.Icc 1 (m N - 1),
        c N (j + sh) * chebUC x j * chebUC x (m N - j) =
        ∑ j ∈ Finset.Icc 1 (m N - sh),
          c N (j + sh) * chebUC x j * chebUC x (m N - j) := by
      rcases hsh with rfl | rfl
      · have hm_pos : 1 ≤ m N := by rcases hm N with h | h <;> omega
        have hIcc_eq : Finset.Icc 1 (m N - 0) = insert (m N) (Finset.Icc 1 (m N - 1)) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert, Nat.sub_zero]; omega
        rw [hIcc_eq, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
          Nat.sub_self, chebUC_zero, mul_zero, zero_add]
      · rfl
    have hpair : ‖∑ j ∈ Finset.Icc 1 (m N - 1),
        c N (j + sh) * chebUC x j * chebUC x (m N - j)‖ ≤ 9 * C * (N : ℝ) ^ 2 := by
      rw [heq_sum]; exact norm_sum_c_mul_U_pair hN4 hC (c N) k_ex hc_bd hc_pair sh hsh (m N) (hm N)
    rw [norm_mul, hpref]
    calc (2 * Real.pi / (N : ℝ) ^ 3) *
          ‖∑ j ∈ Finset.Icc 1 (m N - 1),
            c N (j + sh) * chebUC x j * chebUC x (m N - j)‖
      ≤ (2 * Real.pi / (N : ℝ) ^ 3) * (9 * C * (N : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hpair (by positivity)
      _ = (18 * Real.pi * C) / N := by field_simp [hNpos.ne']; ring
  rw [hS_decomp]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  calc ‖∑ j ∈ Finset.Icc 1 (m N - 1),
          (d' j - (-2 * Real.pi * c N (j + sh) / (N : ℂ) ^ 3)) *
            addPertQ x d' j * chebUC x (m N - j)‖ +
        ‖(-2 * Real.pi / (N : ℂ) ^ 3) *
          ∑ j ∈ Finset.Icc 1 (m N - 1),
            c N (j + sh) * (addPertQ x d' j - chebUC x j) * chebUC x (m N - j)‖ +
        ‖(-2 * Real.pi / (N : ℂ) ^ 3) *
          ∑ j ∈ Finset.Icc 1 (m N - 1),
            c N (j + sh) * chebUC x j * chebUC x (m N - j)‖
    ≤ ((Real.pi ^ 4 / 12 + C ^ 2) * (Real.exp (A / 2) / 2) / 2) / N +
        (Real.pi * C * B) / N + (18 * Real.pi * C) / N :=
      add_le_add (add_le_add hterm1 hterm2) hterm3
    _ = M / N := by dsimp [M]; ring

/-- Convergence of the additive recurrence under paired `1 / N^2` cancellation (`Theorem B(5)` and
`Theorem C(2)`): if `ε N k = π / N + c N k / N^2` with `‖c N k‖ ≤ C` and at most one
exceptional index `k_ex` where `‖c N k + c N (N - k)‖ ≤ C / N` fails, then `q_N → 0`,
`q_{N+1} → -1`, `r_N → -1`, and `r_{N+1} → -1`. -/
theorem tendsto_addPertQ_R_of_additive_paired (ε c : ℕ → ℕ → ℂ)
    (hε : ∀ N k, ε N k = (Real.pi / N : ℂ) + c N k / (N : ℂ) ^ 2)
    (hc : ∃ C ≥ 0, ∀ᶠ N : ℕ in atTop, ∃ k_ex : ℕ,
      (∀ k ∈ Finset.Icc 1 N, ‖c N k‖ ≤ C) ∧
      (∀ k ∈ Finset.Icc 1 (N - 1), k ≠ k_ex → ‖c N k + c N (N - k)‖ ≤ C / N)) :
    Tendsto (fun N ↦ addPertQ 2 (fun k ↦ -(ε N k) ^ 2) N) atTop (𝓝 0) ∧
    Tendsto (fun N ↦ addPertQ 2 (fun k ↦ -(ε N k) ^ 2) (N + 1)) atTop (𝓝 (-1)) ∧
    Tendsto (fun N ↦ addPertR 2 (fun k ↦ -(ε N k) ^ 2) N) atTop (𝓝 (-1)) ∧
    Tendsto (fun N ↦ addPertR 2 (fun k ↦ -(ε N k) ^ 2) (N + 1)) atTop (𝓝 (-1)) := by
  rcases hc with ⟨C, hC, hNc⟩
  have h0N := paired_diff_at_N_sub_one_or_N hC hε hNc 0 (Or.inl rfl) id fun _ ↦ Or.inr rfl
  have h0Nsub := paired_diff_at_N_sub_one_or_N hC hε hNc 0 (Or.inl rfl) (· - 1) fun _ ↦ Or.inl rfl
  have h1N := paired_diff_at_N_sub_one_or_N hC hε hNc 1 (Or.inr rfl) id fun _ ↦ Or.inr rfl
  have h1Nsub := paired_diff_at_N_sub_one_or_N hC hε hNc 1 (Or.inr rfl) (· - 1) fun _ ↦ Or.inl rfl
  have hq_N : Tendsto (fun N ↦ addPertQ 2 (fun k ↦ -(ε N k) ^ 2) N) atTop (𝓝 0) := by
    refine h0N.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with N hN
    change addPertQ _ _ N - chebUC _ N = _
    rw [chebUC_pi_div_N hN, sub_zero]
    simpa using addPertQ_eq_real_rec N (ε N) N
  have hq_Nsub : Tendsto (fun N ↦ addPertQ 2 (fun k ↦ -(ε N k) ^ 2) (N - 1)) atTop (𝓝 1) := by
    have h := h0Nsub.add_const (1 : ℂ)
    rw [zero_add] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with N hN
    rw [chebUC_pi_div_N_sub_one hN, sub_add_cancel]
    simpa using addPertQ_eq_real_rec N (ε N) (N - 1)
  have hq_N1 : Tendsto (fun N ↦ addPertQ 2 (fun k ↦ -(ε N k) ^ 2) (N + 1)) atTop (𝓝 (-1)) := by
    have hrec : ∀ᶠ N : ℕ in atTop,
        addPertQ 2 (fun k ↦ -(ε N k) ^ 2) (N + 1) =
          (2 - (ε N N) ^ 2) * addPertQ 2 (fun k ↦ -(ε N k) ^ 2) N -
            addPertQ 2 (fun k ↦ -(ε N k) ^ 2) (N - 1) := by
      filter_upwards [eventually_ge_atTop 1] with N hN
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
      simp [addPertQ_add_two, sub_eq_add_neg]
    have hcoeff : Tendsto (fun N ↦ (2 : ℂ) - (ε N N) ^ 2) atTop (𝓝 2) := by
      have hε_tend : Tendsto (fun N ↦ ε N N) atTop (𝓝 0) := by
        refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
        have h1 : Tendsto (fun N : ℕ ↦ Real.pi / (N : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        have h2 : Tendsto (fun N : ℕ ↦ C / (N : ℝ) ^ 2) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            ((tendsto_pow_atTop (by omega : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop)
        have hlim : Tendsto (fun N : ℕ ↦ Real.pi / (N : ℝ) + C / (N : ℝ) ^ 2) atTop (𝓝 0) := by
          simpa using h1.add h2
        refine squeeze_zero' (by filter_upwards with N; exact norm_nonneg _) ?_ hlim
        filter_upwards [eventually_ge_atTop 1, hNc] with N hN1 ⟨_, hc_bd, _⟩
        have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
        rw [sub_zero, hε N N]
        calc ‖(Real.pi / N : ℂ) + c N N / (N : ℂ) ^ 2‖
          ≤ ‖(Real.pi / N : ℂ)‖ + ‖c N N / (N : ℂ) ^ 2‖ := norm_add_le _ _
          _ ≤ Real.pi / N + C / (N : ℝ) ^ 2 := by
              rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
                Complex.norm_natCast, norm_div, norm_pow, Complex.norm_natCast]
              exact add_le_add le_rfl (div_le_div_of_nonneg_right
                (hc_bd N (Finset.mem_Icc.mpr ⟨hN1, le_rfl⟩)) (by positivity))
      simpa using (tendsto_const_nhds (x := (2 : ℂ))).sub (hε_tend.pow 2)
    have hlim := (hcoeff.mul hq_N).sub hq_Nsub
    rw [mul_zero, zero_sub] at hlim
    exact hlim.congr' (by filter_upwards [hrec] with N h; exact h.symm)
  have h0N1 : Tendsto (fun N : ℕ ↦
      addPertQ (2 * Real.cos (Real.pi / N) : ℂ)
        (fun j ↦ (2 - (ε N j) ^ 2) - 2 * Real.cos (Real.pi / N)) (N + 1) -
        chebUC (2 * Real.cos (Real.pi / N) : ℂ) (N + 1)) atTop (𝓝 0) := by
    have h := hq_N1.add_const (1 : ℂ)
    rw [neg_add_cancel] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with N hN
    rw [chebUC_pi_div_N_add_one hN, sub_neg_eq_add, addPertQ_eq_real_rec]
  exact tendsto_addPertQ_R_of_endpoint_diff ε h0N h0N1 h1Nsub h1N

end Papers.arxiv_2601_16311

end
