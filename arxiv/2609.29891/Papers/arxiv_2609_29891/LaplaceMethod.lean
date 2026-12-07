module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jens Scholten,
   "Long Time Behaviour of the Two-Component Becker--Döring System",
   arXiv:2609.29891 (v2), https://arxiv.org/abs/2609.29891v2.
   Original paper copyright (c) 2026 Jens Scholten, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original author is implied.
   See README.md. -/

public import Mathlib.Topology.Separation.Hausdorff
public import Papers.arxiv_2609_29891.CutoffIndices

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Discrete Laplace's Method and Analytic Regularity of the Gibbs Potential

This module proves the discrete Laplace concentration inequality (`cbarDirac`) on homogeneous
cluster-size slices $r + s = n$ together with geometric step-decay bounds away from the level
maximizers, and establishes the boundary derivative limits, continuous boundary extensions, and
strict monotonicity/concavity estimates for the Gibbs chemical potential factors $\varphi, \psi$
from Section 3.2 (`MainTheorem.tex`, `lemmas/cbarDirac.tex`, `proofs/cbarDirac.tex`) of
Jens Scholten, *Long Time Behaviour of the Two-Component Becker--Döring System*,
`arXiv:2609.29891v2`.

## Main declarations

* `equil_step_left_le`, `equil_step_right_le`, `cbarDirac_level`, `cbarDirac`: geometric step
  decay away from $r_m(n), r^m(n)$ and discrete Laplace tail-to-peak concentration bounds.
* `xiPhiGibbs`, `oneSubPsiGibbs`: continuous extensions of $\xi \varphi(\xi)$ and
  $(1 - \xi) \psi(\xi)$ to $[0, 1]$.
* `HasGibbsFreeEnergyDecomp.tendsto_one_sub_mul_deriv`,
  `HasGibbsFreeEnergyDecomp.tendsto_mul_deriv`,
  `HasGibbsFreeEnergyDecomp.continuousOn_phiGibbs`,
  `HasGibbsFreeEnergyDecomp.continuousOn_psiGibbs`,
  `HasGibbsFreeEnergyDecomp.continuousOn_xiPhiGibbs`,
  `HasGibbsFreeEnergyDecomp.continuousOn_oneSubPsiGibbs`: boundary derivative vanishing and
  continuity of $\varphi, \psi, \xi\varphi, (1-\xi)\psi$.
* `HasGibbsFreeEnergyDecomp.deriv_add_one_sub_mul_deriv`,
  `HasGibbsFreeEnergyDecomp.deriv_sub_mul_deriv`,
  `HasGibbsFreeEnergyDecomp.exists_concavity_bounds`,
  `HasGibbsFreeEnergyDecomp.exists_gibbs_exp_bounds`,
  `HasGibbsFreeEnergyDecomp.strictAntiOn_phiGibbs_and_strictMonoOn_psiGibbs`,
  `HasGibbsFreeEnergyDecomp.exists_qSecondDeriv`: derivative identities, concavity bounds,
  exponential mean-value bounds, strict monotonicity on $(0, 1)$, and the asymptotic discrete
  second-difference lower bound.

## Source correspondence

* Discrete Laplace's method (`cbarDirac`, Lemma 3.4) and geometric step-decay helper:
  `MainTheorem.tex` lines 30--35, `lemmas/cbarDirac.tex`, `proofs/cbarDirac.tex`,
  `proofs/massConcentrationOnCritDirection.tex` lines 7--9.
* Boundary derivative limits $\lim_{\xi \to 1} (1 - \xi)\Phi'(\xi) = 0 =
  \lim_{\xi \to 0} \xi \Phi'(\xi)$, continuity of $\xi \varphi(\xi)$ and $(1 - \xi) \psi(\xi)$ on
  $[0, 1]$, and derivative/concavity bounds on $(0, 1)$: `MainTheorem.tex` lines 37--38,
  `proofs/mainAssumptions.tex` lines 42--59.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_29891

/-! ### Discrete Laplace's Method and Geometric Step Decay -/

private lemma equil_pos_on_level {Q : ℕ × ℕ → ℝ} (hQ : ∀ p ∈ Omega, 0 < Q p)
    {z w : ℝ} (hz : 0 < z) (hw : 0 < w) {n r : ℕ} (hn : 1 ≤ n) (hr : r ≤ n) :
    0 < equil Q z w (r, n - r) := by
  rw [equil_apply]
  have hQpos : 0 < Q (r, n - r) := hQ (r, n - r) (mem_Omega_iff.mpr (by omega))
  positivity

private lemma equil_second_diff_le_rpow {Q : ℕ × ℕ → ℝ} {c : ℝ}
    (hQ : ∀ p ∈ Omega, 0 < Q p) (hc : 0 < c) {n k : ℕ} (hk0 : 0 < k) (hkn : k < n)
    (hSec : 1 + c ≤ (Q (k, n - k) * Q (k, n - k) /
      (Q (k + 1, n - k - 1) * Q (k - 1, n - k + 1))) ^ n)
    {z w : ℝ} (hz : 0 < z) (hw : 0 < w) :
    equil Q z w (k + 1, n - k - 1) * equil Q z w (k - 1, n - k + 1) /
      (equil Q z w (k, n - k) * equil Q z w (k, n - k)) ≤ (1 / (1 + c)) ^ (1 / (n : ℝ)) := by
  have hQk : 0 < Q (k, n - k) := hQ (k, n - k) (mem_Omega_iff.mpr (by omega))
  have hQp : 0 < Q (k + 1, n - k - 1) := hQ (k + 1, n - k - 1) (mem_Omega_iff.mpr (by omega))
  have hQm : 0 < Q (k - 1, n - k + 1) := hQ (k - 1, n - k + 1) (mem_Omega_iff.mpr (by omega))
  have hcancel : equil Q z w (k + 1, n - k - 1) * equil Q z w (k - 1, n - k + 1) /
      (equil Q z w (k, n - k) * equil Q z w (k, n - k)) =
      Q (k + 1, n - k - 1) * Q (k - 1, n - k + 1) / (Q (k, n - k) * Q (k, n - k)) := by
    simp only [equil_apply]
    have hz_pow : z ^ (k + 1) * z ^ (k - 1) = z ^ k * z ^ k := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have hw_pow : w ^ (n - k - 1) * w ^ (n - k + 1) = w ^ (n - k) * w ^ (n - k) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have hnum : z ^ (k + 1) * w ^ (n - k - 1) * Q (k + 1, n - k - 1) *
        (z ^ (k - 1) * w ^ (n - k + 1) * Q (k - 1, n - k + 1)) =
        (z ^ k * z ^ k * (w ^ (n - k) * w ^ (n - k))) *
          (Q (k + 1, n - k - 1) * Q (k - 1, n - k + 1)) := by
      calc z ^ (k + 1) * w ^ (n - k - 1) * Q (k + 1, n - k - 1) *
            (z ^ (k - 1) * w ^ (n - k + 1) * Q (k - 1, n - k + 1))
          = (z ^ (k + 1) * z ^ (k - 1)) * (w ^ (n - k - 1) * w ^ (n - k + 1)) *
              (Q (k + 1, n - k - 1) * Q (k - 1, n - k + 1)) := by ring
        _ = (z ^ k * z ^ k * (w ^ (n - k) * w ^ (n - k))) *
              (Q (k + 1, n - k - 1) * Q (k - 1, n - k + 1)) := by rw [hz_pow, hw_pow]
    have hden : z ^ k * w ^ (n - k) * Q (k, n - k) * (z ^ k * w ^ (n - k) * Q (k, n - k)) =
        (z ^ k * z ^ k * (w ^ (n - k) * w ^ (n - k))) * (Q (k, n - k) * Q (k, n - k)) := by ring
    rw [hnum, hden, mul_div_mul_left _ _ (by positivity)]
  rw [hcancel]
  set R := Q (k + 1, n - k - 1) * Q (k - 1, n - k + 1) / (Q (k, n - k) * Q (k, n - k))
  have hR_pos : 0 < R := by positivity
  have hpow : R ^ n ≤ 1 / (1 + c) := by
    have h1 : 1 + c ≤ (R ^ n)⁻¹ := by
      rw [← inv_pow, inv_div]; exact hSec
    have h2 : (1 + c) * R ^ n ≤ 1 := by
      have := mul_le_mul_of_nonneg_right h1 (pow_pos hR_pos n).le
      rwa [inv_mul_cancel₀ (pow_pos hR_pos n).ne'] at this
    exact (le_div_iff₀' (by linarith : 0 < 1 + c)).mpr h2
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  calc R = (R ^ (n : ℝ)) ^ (1 / (n : ℝ)) := by
        rw [← Real.rpow_mul hR_pos.le, mul_one_div_cancel hn_pos.ne', Real.rpow_one]
    _ = ((R ^ n : ℝ)) ^ (1 / (n : ℝ)) := by rw [Real.rpow_natCast]
    _ ≤ (1 / (1 + c)) ^ (1 / (n : ℝ)) :=
        Real.rpow_le_rpow (by positivity) hpow (by positivity)

private lemma equil_left_ratio_pow_bound {Q : ℕ × ℕ → ℝ} {c : ℝ}
    (hQ : ∀ p ∈ Omega, 0 < Q p) (hc : 0 < c) {n : ℕ}
    (hSec : ∀ k : ℕ, 0 < k → k < n →
      1 + c ≤ (Q (k, n - k) * Q (k, n - k) /
        (Q (k + 1, n - k - 1) * Q (k - 1, n - k + 1))) ^ n)
    {z w : ℝ} (hz : 0 < z) (hw : 0 < w) {m : ℕ} (hm : m < rMaxLeft (equil Q z w) n) :
    let d := equil Q z w
    let rm := rMaxLeft d n
    d (m, n - m) / d (m + 1, n - m - 1) ≤
      ((1 / (1 + c)) ^ (1 / (n : ℝ))) ^ (rm - 1 - m) := by
  intro d rm
  have hrm_le : rm ≤ n := rMaxLeft_le d n
  have hm_lt : m < rm := hm
  have hn1 : 1 ≤ n := by omega
  set α := (1 / (1 + c)) ^ (1 / (n : ℝ))
  have hα_pos : 0 < α := by positivity
  obtain ⟨t, ht⟩ : ∃ t, m + t = rm - 1 := ⟨rm - 1 - m, by omega⟩
  rw [show rm - 1 - m = t by omega]
  induction t generalizing m with
  | zero =>
    rw [pow_zero, show m + 1 = rm by omega, show n - m - 1 = n - rm by omega]
    exact (div_le_one (equil_pos_on_level hQ hz hw hn1 hrm_le)).mpr (lt_at_rMaxLeft_of_lt hm_lt).le
  | succ t ih =>
    have hm1_lt : m + 1 < rm := by omega
    have hprev := ih hm1_lt hm1_lt (by omega)
    have hsec := equil_second_diff_le_rpow hQ hc (by omega : 0 < m + 1) (by omega : m + 1 < n)
      (hSec (m + 1) (by omega) (by omega)) hz hw
    change d (m + 1 + 1, n - (m + 1) - 1) * d (m + 1 - 1, n - (m + 1) + 1) /
      (d (m + 1, n - (m + 1)) * d (m + 1, n - (m + 1))) ≤ α at hsec
    rw [show m + 1 - 1 = m by omega, show n - (m + 1) + 1 = n - m by omega,
      show n - (m + 1) = n - m - 1 by omega] at hsec
    have hd1 : 0 < d (m + 1, n - m - 1) := by
      rw [show n - m - 1 = n - (m + 1) by omega]
      exact equil_pos_on_level hQ hz hw hn1 (r := m + 1) (by omega)
    have hd2 : 0 < d (m + 1 + 1, n - m - 1 - 1) := by
      rw [show m + 1 + 1 = m + 2 by omega, show n - m - 1 - 1 = n - (m + 2) by omega]
      exact equil_pos_on_level hQ hz hw hn1 (r := m + 2) (by omega)
    have hstep1 : d (m, n - m) / d (m + 1, n - m - 1) ≤
        α * (d (m + 1, n - m - 1) / d (m + 1 + 1, n - m - 1 - 1)) := by
      rw [← div_le_iff₀ (div_pos hd1 hd2), show (d (m, n - m) / d (m + 1, n - m - 1)) /
        (d (m + 1, n - m - 1) / d (m + 1 + 1, n - m - 1 - 1)) =
        d (m + 1 + 1, n - m - 1 - 1) * d (m, n - m) /
          (d (m + 1, n - m - 1) * d (m + 1, n - m - 1)) by field_simp]
      exact hsec
    have hprev' : d (m + 1, n - m - 1) / d (m + 1 + 1, n - m - 1 - 1) ≤ α ^ t := by
      simpa [show n - (m + 1) = n - m - 1 by omega] using hprev
    exact hstep1.trans ((mul_le_mul_of_nonneg_left hprev' hα_pos.le).trans_eq (pow_succ' α t).symm)

/-- Geometric step-decay estimate to the left of $r_m(n) - \delta n - 1$ on level $n$. -/
theorem equil_step_left_le {Q : ℕ × ℕ → ℝ} {c δ z w : ℝ} {n r : ℕ}
    (hQ : ∀ p ∈ Omega, 0 < Q p) (hc : 0 < c)
    (hSec : ∀ k : ℕ, 0 < k → k < n →
      1 + c ≤ (Q (k, n - k) * Q (k, n - k) /
        (Q (k + 1, n - k - 1) * Q (k - 1, n - k + 1))) ^ n)
    (hz : 0 < z) (hw : 0 < w) (hδ : 0 < δ) (hrn : r < n)
    (hr : (r : ℝ) < (rMaxLeft (equil Q z w) n : ℝ) - δ * (n : ℝ) - 1) :
    equil Q z w (r, n - r) / equil Q z w (r + 1, n - r - 1) ≤ (1 / (1 + c)) ^ δ := by
  set rm := rMaxLeft (equil Q z w) n
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hδn_pos : 0 < δ * (n : ℝ) := mul_pos hδ hn_pos
  have hr_lt_rm : r + 1 < rm := by
    have : ((r + 1 : ℕ) : ℝ) < (rm : ℝ) := by push_cast; linarith
    exact Nat.cast_lt.mp this
  have hpow := equil_left_ratio_pow_bound hQ hc hSec hz hw (show r < rm by omega)
  have h1c_pos : 0 < 1 / (1 + c) := by positivity
  have h1c_le : 1 / (1 + c) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  have hpow' : equil Q z w (r, n - r) / equil Q z w (r + 1, n - r - 1) ≤
      (1 / (1 + c)) ^ (((rm - 1 - r : ℕ) : ℝ) / (n : ℝ)) := by
    have hexp : ((1 / (1 + c)) ^ (1 / (n : ℝ))) ^ (rm - 1 - r) =
        (1 / (1 + c)) ^ (((rm - 1 - r : ℕ) : ℝ) / (n : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h1c_pos.le, one_div_mul_eq_div]
    exact hpow.trans_eq hexp
  have hsub_gt : δ < ((rm - 1 - r : ℕ) : ℝ) / (n : ℝ) := by
    rw [lt_div_iff₀ hn_pos]
    have hcast : ((rm - 1 - r : ℕ) : ℝ) = (rm : ℝ) - 1 - (r : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    linarith
  exact hpow'.trans (Real.rpow_le_rpow_of_exponent_ge h1c_pos h1c_le hsub_gt.le)

private lemma qSwap_pos {Q : ℕ × ℕ → ℝ} (hQ : ∀ p ∈ Omega, 0 < Q p) :
    ∀ p ∈ Omega, 0 < Q p.swap :=
  fun ⟨s, r⟩ hp ↦ hQ (r, s) (mem_Omega_iff.mpr (by have := mem_Omega_iff.mp hp; omega))

private lemma qSwap_sec {Q : ℕ × ℕ → ℝ} {c : ℝ} {n : ℕ}
    (hSec : ∀ k : ℕ, 0 < k → k < n →
      1 + c ≤ (Q (k, n - k) * Q (k, n - k) /
        (Q (k + 1, n - k - 1) * Q (k - 1, n - k + 1))) ^ n) :
    ∀ s : ℕ, 0 < s → s < n →
      1 + c ≤ (Q (s, n - s).swap * Q (s, n - s).swap /
        (Q (s + 1, n - s - 1).swap * Q (s - 1, n - s + 1).swap)) ^ n := by
  intro s hs0 hsn
  have h := hSec (n - s) (by omega) (by omega)
  simp only [Prod.swap]
  have e1 : n - (n - s) = s := by omega
  rw [e1] at h
  rwa [mul_comm (Q (n - s - 1, s + 1))]

private lemma rMaxLeft_equil_swap (Q : ℕ × ℕ → ℝ) (z w : ℝ) (n : ℕ) :
    rMaxLeft (equil (fun p ↦ Q p.swap) w z) n = n - rMaxRight (equil Q z w) n := by
  have heq : equil (fun p ↦ Q p.swap) w z = fun p ↦ equil Q z w p.swap := by
    ext ⟨s, r⟩; simp only [equil_apply, Prod.swap]; ring
  rw [heq, ← sMaxLeft_eq_rMaxLeft_swap, sMaxLeft_eq_sub_rMaxRight]

/-- Geometric step-decay estimate to the right of $r^m(n) + \delta n + 1$ on level $n$. -/
theorem equil_step_right_le {Q : ℕ × ℕ → ℝ} {c δ z w : ℝ} {n r : ℕ}
    (hQ : ∀ p ∈ Omega, 0 < Q p) (hc : 0 < c)
    (hSec : ∀ k : ℕ, 0 < k → k < n →
      1 + c ≤ (Q (k, n - k) * Q (k, n - k) /
        (Q (k + 1, n - k - 1) * Q (k - 1, n - k + 1))) ^ n)
    (hz : 0 < z) (hw : 0 < w) (hδ : 0 < δ) (hr1 : 1 ≤ r) (hrn : r ≤ n)
    (hr : (rMaxRight (equil Q z w) n : ℝ) + δ * (n : ℝ) + 1 < (r : ℝ)) :
    equil Q z w (r, n - r) / equil Q z w (r - 1, n - r + 1) ≤ (1 / (1 + c)) ^ δ := by
  have hrM_le : rMaxRight (equil Q z w) n ≤ n := rMaxRight_le (equil Q z w) n
  have hs_lt : ((n - r : ℕ) : ℝ) <
      (rMaxLeft (equil (fun p ↦ Q p.swap) w z) n : ℝ) - δ * (n : ℝ) - 1 := by
    rw [rMaxLeft_equil_swap, Nat.cast_sub hrn, Nat.cast_sub hrM_le]; linarith
  have hstep := equil_step_left_le (Q := fun p ↦ Q p.swap)
    (qSwap_pos hQ) hc (qSwap_sec hSec) hw hz hδ (by omega : n - r < n) hs_lt
  simp only [equil_apply, Prod.swap] at hstep ⊢
  rw [show n - (n - r) = r by omega] at hstep
  convert hstep using 2 <;> ring

private lemma rMaxRight_le_rMaxLeft_add_one {Q : ℕ × ℕ → ℝ} {c : ℝ}
    (hQ : ∀ p ∈ Omega, 0 < Q p) (hc : 0 < c) {n : ℕ} (hn : 1 ≤ n)
    (hSec : ∀ k : ℕ, 0 < k → k < n →
      1 + c ≤ (Q (k, n - k) * Q (k, n - k) /
        (Q (k + 1, n - k - 1) * Q (k - 1, n - k + 1))) ^ n)
    {z w : ℝ} (hz : 0 < z) (hw : 0 < w) :
    rMaxRight (equil Q z w) n ≤ rMaxLeft (equil Q z w) n + 1 := by
  set d := equil Q z w
  set rm := rMaxLeft d n
  set rM := rMaxRight d n
  by_contra hgt
  push Not at hgt
  have hrM_le : rM ≤ n := rMaxRight_le d n
  have hα_lt : (1 / (1 + c)) ^ (1 / (n : ℝ)) < 1 :=
    Real.rpow_lt_one (by positivity) ((div_lt_one (by linarith)).mpr (by linarith)) (by positivity)
  have hlt_sq : ∀ k : ℕ, 0 < k → k < n →
      d (k + 1, n - (k + 1)) * d (k - 1, n - (k - 1)) < d (k, n - k) * d (k, n - k) := by
    intro k hk0 hkn
    have hsec := (equil_second_diff_le_rpow hQ hc hk0 hkn (hSec k hk0 hkn) hz hw).trans_lt hα_lt
    change d (k + 1, n - k - 1) * d (k - 1, n - k + 1) / (d (k, n - k) * d (k, n - k)) < 1 at hsec
    have pk : 0 < d (k, n - k) := equil_pos_on_level hQ hz hw hn hkn.le
    have h1 := (div_lt_one (mul_pos pk pk)).mp hsec
    rwa [show n - k - 1 = n - (k + 1) by omega, show n - k + 1 = n - (k - 1) by omega] at h1
  have hdown : ∀ t : ℕ, rm + 1 + t < n →
      d (rm + 2 + t, n - (rm + 2 + t)) < d (rm + 1 + t, n - (rm + 1 + t)) := by
    intro t ht
    induction t with
    | zero =>
      have hsq := hlt_sq (rm + 1) (by omega) (by omega)
      have hmax : d (rm + 1, n - (rm + 1)) ≤ d (rm, n - rm) := le_at_rMaxLeft d (by omega)
      have p0 : 0 < d (rm, n - rm) := equil_pos_on_level hQ hz hw hn (by omega)
      have p1 : 0 < d (rm + 1, n - (rm + 1)) := equil_pos_on_level hQ hz hw hn (by omega)
      simp only [Nat.add_zero] at *
      rw [show rm + 1 + 1 = rm + 2 by omega, show rm + 1 - 1 = rm by omega] at hsq
      nlinarith
    | succ t ih =>
      have hprev := ih (by omega)
      have hsq := hlt_sq (rm + 2 + t) (by omega) (by omega)
      have p1 : 0 < d (rm + 1 + t, n - (rm + 1 + t)) := equil_pos_on_level hQ hz hw hn (by omega)
      have p2 : 0 < d (rm + 2 + t, n - (rm + 2 + t)) := equil_pos_on_level hQ hz hw hn (by omega)
      rw [show rm + 2 + t + 1 = rm + 2 + (t + 1) by omega,
        show rm + 2 + t - 1 = rm + 1 + t by omega] at hsq
      rw [show rm + 1 + (t + 1) = rm + 2 + t by omega]
      nlinarith
  have hchain : ∀ u : ℕ, rm + 2 + u ≤ n →
      d (rm + 2 + u, n - (rm + 2 + u)) < d (rm + 1, n - (rm + 1)) := by
    intro u hu
    induction u with
    | zero => simpa using hdown 0 (by omega)
    | succ u ih =>
      have h1 := ih (by omega)
      have h2 := hdown (u + 1) (by omega)
      rw [show rm + 2 + (u + 1) = rm + 2 + u + 1 by omega,
        show rm + 1 + (u + 1) = rm + 2 + u by omega] at h2
      rw [show rm + 2 + (u + 1) = rm + 2 + u + 1 by omega]
      exact h2.trans h1
  have hlt_rM := hchain (rM - (rm + 2)) (by omega)
  rw [show rm + 2 + (rM - (rm + 2)) = rM by omega] at hlt_rM
  linarith [le_at_rMaxLeft d (show rm + 1 ≤ n by omega), at_rMaxLeft_eq_at_rMaxRight d n]

private lemma left_tail_ratio_le {Q : ℕ × ℕ → ℝ} {c δ z w : ℝ} {n : ℕ}
    (hQ : ∀ p ∈ Omega, 0 < Q p) (hc : 0 < c) (hn : 1 ≤ n)
    (hSec : ∀ k : ℕ, 0 < k → k < n →
      1 + c ≤ (Q (k, n - k) * Q (k, n - k) /
        (Q (k + 1, n - k - 1) * Q (k - 1, n - k + 1))) ^ n)
    (hz : 0 < z) (hw : 0 < w) (hδ : 0 < δ) :
    let d := equil Q z w
    let rm := rMaxLeft d n
    let qδ := (1 / (1 + c)) ^ δ
    (∑ r ∈ @Finset.filter ℕ (fun r : ℕ ↦ (r : ℝ) < (rm : ℝ) - δ * (n : ℝ))
        (Classical.decPred _) (Finset.range (n + 1)), d (r, n - r)) /
      (∑ r ∈ @Finset.filter ℕ (fun r : ℕ ↦ (rm : ℝ) - δ * (n : ℝ) ≤ (r : ℝ) ∧ r ≤ rm)
          (Classical.decPred _) (Finset.range (n + 1)), d (r, n - r)) ≤
      (1 / (δ * (1 - qδ))) / (n : ℝ) := by
  intro d rm qδ
  have h1c_pos : 0 < 1 / (1 + c) := by positivity
  have h1c_lt : 1 / (1 + c) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hq_pos : 0 < qδ := Real.rpow_pos_of_pos h1c_pos δ
  have hq_lt : qδ < 1 := Real.rpow_lt_one h1c_pos.le h1c_lt hδ
  have h1q_pos : 0 < 1 - qδ := sub_pos.mpr hq_lt
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  set S_left := @Finset.filter ℕ (fun r : ℕ ↦ (r : ℝ) < (rm : ℝ) - δ * (n : ℝ))
    (Classical.decPred _) (Finset.range (n + 1))
  set S_mid := @Finset.filter ℕ (fun r : ℕ ↦ (rm : ℝ) - δ * (n : ℝ) ≤ (r : ℝ) ∧ r ≤ rm)
    (Classical.decPred _) (Finset.range (n + 1))
  by_cases hne : S_left.Nonempty
  · set k := S_left.max' hne
    have hk_mem : k ∈ S_left := Finset.max'_mem S_left hne
    obtain ⟨hk_rng, hk_lt⟩ := Finset.mem_filter.mp hk_mem
    have hk_le_n : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_rng)
    have hrm_le : rm ≤ n := rMaxLeft_le d n
    have hk_lt_rm : k < rm := by
      have hk_lt' : (k : ℝ) < (rm : ℝ) := by linarith [mul_pos hδ hn_pos, hk_lt]
      exact Nat.cast_lt.mp hk_lt'
    have hk1_ge : (rm : ℝ) - δ * (n : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
      by_contra hlt; push Not at hlt
      have hk1_mem : k + 1 ∈ S_left :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hlt⟩
      exact absurd (Finset.le_max' S_left (k + 1) hk1_mem) (by omega)
    have hS_left_eq : S_left = Finset.range (k + 1) := by
      ext r; simp only [S_left, Finset.mem_filter, Finset.mem_range]
      refine ⟨fun ⟨h1, hr⟩ ↦ Nat.lt_succ_iff.mpr (Finset.le_max' S_left r
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h1, hr⟩)), fun hr ↦ ⟨by omega, ?_⟩⟩
      linarith [show (r : ℝ) ≤ (k : ℝ) from Nat.cast_le.mpr (by omega), hk_lt]
    have hgeom : ∀ r ≤ k, d (r, n - r) ≤ qδ ^ (k - r) * d (k, n - k) := by
      intro r hrk
      obtain ⟨t, ht⟩ : ∃ t, r + t = k := ⟨k - r, by omega⟩
      rw [show k - r = t by omega]
      induction t generalizing r with
      | zero => rw [show r = k by omega, pow_zero, one_mul]
      | succ t ih =>
        have hprev := ih (r := r + 1) (by omega) (by omega)
        have hr_bound : (r : ℝ) < (rm : ℝ) - δ * (n : ℝ) - 1 := by
          have : ((r + 1 : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (by omega)
          push_cast at this; linarith [hk_lt]
        have hstep := equil_step_left_le hQ hc hSec hz hw hδ (by omega) hr_bound
        have hd1 : 0 < d (r + 1, n - (r + 1)) :=
          equil_pos_on_level hQ hz hw hn (r := r + 1) (by omega)
        rw [show n - r - 1 = n - (r + 1) by omega] at hstep
        calc d (r, n - r) ≤ qδ * d (r + 1, n - (r + 1)) := (div_le_iff₀ hd1).mp hstep
          _ ≤ qδ * (qδ ^ t * d (k, n - k)) := mul_le_mul_of_nonneg_left hprev hq_pos.le
          _ = qδ ^ (t + 1) * d (k, n - k) := by rw [pow_succ', mul_assoc]
    have hdk : 0 < d (k, n - k) := equil_pos_on_level hQ hz hw hn (by omega)
    have hsum_left : ∑ r ∈ S_left, d (r, n - r) ≤ d (k, n - k) / (1 - qδ) := by
      rw [hS_left_eq]
      have hgeom_sum : ∑ j ∈ Finset.range (k + 1), qδ ^ j ≤ (1 - qδ)⁻¹ := by
        rw [geom_sum_eq hq_lt.ne]
        have hnum : 1 - qδ ^ (k + 1) ≤ 1 := by linarith [pow_nonneg hq_pos.le (k + 1)]
        calc (qδ ^ (k + 1) - 1) / (qδ - 1) = (1 - qδ ^ (k + 1)) / (1 - qδ) := by
              rw [← neg_div_neg_eq, neg_sub, neg_sub]
          _ ≤ 1 / (1 - qδ) := div_le_div_of_nonneg_right hnum h1q_pos.le
          _ = (1 - qδ)⁻¹ := one_div _
      calc ∑ r ∈ Finset.range (k + 1), d (r, n - r)
          ≤ ∑ r ∈ Finset.range (k + 1), qδ ^ (k - r) * d (k, n - k) :=
            Finset.sum_le_sum fun r hr ↦ hgeom r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))
        _ = (∑ r ∈ Finset.range (k + 1), qδ ^ (k - r)) * d (k, n - k) := by rw [Finset.sum_mul]
        _ = (∑ j ∈ Finset.range (k + 1), qδ ^ j) * d (k, n - k) := by
            congr 1; exact Finset.sum_range_reflect (fun j ↦ qδ ^ j) (k + 1)
        _ ≤ (1 - qδ)⁻¹ * d (k, n - k) := mul_le_mul_of_nonneg_right hgeom_sum hdk.le
        _ = d (k, n - k) / (1 - qδ) := by rw [div_eq_inv_mul]
    have hup_to_rm : ∀ m < rm, d (m, n - m) ≤ d (m + 1, n - (m + 1)) := by
      intro m hm
      have hpow : d (m, n - m) / d (m + 1, n - m - 1) ≤
          ((1 / (1 + c)) ^ (1 / (n : ℝ))) ^ (rm - 1 - m) :=
        equil_left_ratio_pow_bound hQ hc hSec hz hw hm
      have h1 : ((1 / (1 + c)) ^ (1 / (n : ℝ))) ^ (rm - 1 - m) ≤ 1 :=
        pow_le_one₀ (by positivity) (Real.rpow_le_one h1c_pos.le h1c_lt.le (by positivity))
      have hle1 : d (m, n - m) / d (m + 1, n - (m + 1)) ≤ 1 := by
        rw [show n - (m + 1) = n - m - 1 by omega]; exact hpow.trans h1
      have hd1 : 0 < d (m + 1, n - (m + 1)) :=
        equil_pos_on_level hQ hz hw hn (r := m + 1) (by omega)
      exact (div_le_one hd1).mp hle1
    have hmono_k : ∀ r : ℕ, k ≤ r → r ≤ rm → d (k, n - k) ≤ d (r, n - r) := by
      intro r hkr hrrm
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hkr
      induction t with
      | zero => simp
      | succ t ih => exact (ih (by omega) (by omega)).trans (hup_to_rm (k + t) (by omega))
    have hI_sub : Finset.Icc (k + 1) rm ⊆ S_mid := by
      intro r hr; simp only [Finset.mem_Icc] at hr
      refine (@Finset.mem_filter ℕ _ (Classical.decPred _) _ _).mpr
        ⟨Finset.mem_range.mpr (by omega), ?_, hr.2⟩
      linarith [show ((k + 1 : ℕ) : ℝ) ≤ (r : ℝ) from Nat.cast_le.mpr hr.1]
    have hsum_mid : δ * (n : ℝ) * d (k, n - k) ≤ ∑ r ∈ S_mid, d (r, n - r) := by
      have hdiff : δ * (n : ℝ) ≤ ((rm - k : ℕ) : ℝ) := by
        rw [Nat.cast_sub hk_lt_rm.le]; linarith [hk_lt]
      calc δ * (n : ℝ) * d (k, n - k)
          ≤ ((rm - k : ℕ) : ℝ) * d (k, n - k) := mul_le_mul_of_nonneg_right hdiff hdk.le
        _ = ∑ _r ∈ Finset.Icc (k + 1) rm, d (k, n - k) := by
            rw [Finset.sum_const, Nat.card_Icc, show rm + 1 - (k + 1) = rm - k by omega,
              nsmul_eq_mul]
        _ ≤ ∑ r ∈ Finset.Icc (k + 1) rm, d (r, n - r) :=
            Finset.sum_le_sum fun r hr ↦
              hmono_k r (by linarith [(Finset.mem_Icc.mp hr).1]) (Finset.mem_Icc.mp hr).2
        _ ≤ ∑ r ∈ S_mid, d (r, n - r) :=
            Finset.sum_le_sum_of_subset_of_nonneg hI_sub fun r hr _ ↦ by
              have hr' := (@Finset.mem_filter ℕ _ (Classical.decPred _) _ _).mp hr
              exact (equil_pos_on_level hQ hz hw hn
                (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr'.1))).le
    have hmid_pos : 0 < ∑ r ∈ S_mid, d (r, n - r) := lt_of_lt_of_le (by positivity) hsum_mid
    rw [div_le_iff₀ hmid_pos]
    calc ∑ r ∈ S_left, d (r, n - r)
        ≤ d (k, n - k) / (1 - qδ) := hsum_left
      _ = (1 / (δ * (1 - qδ)) / (n : ℝ)) * (δ * (n : ℝ) * d (k, n - k)) := by field_simp
      _ ≤ (1 / (δ * (1 - qδ)) / (n : ℝ)) * ∑ r ∈ S_mid, d (r, n - r) :=
          mul_le_mul_of_nonneg_left hsum_mid (by positivity)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, zero_div]; positivity

private lemma sum_filter_range_reflect (n : ℕ) (P Q_pred : ℕ → Prop)
    [DecidablePred P] [DecidablePred Q_pred] (f g : ℕ → ℝ)
    (hPQ : ∀ r ≤ n, P r ↔ Q_pred (n - r)) (hfg : ∀ r ≤ n, f r = g (n - r)) :
    ∑ r ∈ (Finset.range (n + 1)).filter P, f r =
      ∑ s ∈ (Finset.range (n + 1)).filter Q_pred, g s := by
  refine Finset.sum_bij (fun r _ ↦ n - r) ?_ ?_ ?_ ?_
  · intro r hr
    obtain ⟨hr1, hr2⟩ := Finset.mem_filter.mp hr
    have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr1)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), (hPQ r hrn).mp hr2⟩
  · intro r₁ hr₁ r₂ hr₂ heq
    have h1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hr₁).1)
    have h2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hr₂).1)
    omega
  · intro s hs
    obtain ⟨hs1, hs2⟩ := Finset.mem_filter.mp hs
    have hsn : s ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs1)
    refine ⟨n - s, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, by omega⟩
    rw [hPQ (n - s) (by omega), show n - (n - s) = s by omega]
    exact hs2
  · intro r hr
    exact hfg r (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hr).1))

/-- Single-level discrete Laplace concentration inequality on level $n \ge 1$ under the discrete
second-difference bound on level $n$. -/
theorem cbarDirac_level {Q : ℕ × ℕ → ℝ} {c δ : ℝ} (hQ : ∀ p ∈ Omega, 0 < Q p) (hc : 0 < c)
    (hδ : 0 < δ) {n : ℕ} (hn : 1 ≤ n)
    (hSec : ∀ r : ℕ, 0 < r → r < n →
      1 + c ≤ (Q (r, n - r) * Q (r, n - r) /
        (Q (r + 1, n - r - 1) * Q (r - 1, n - r + 1))) ^ n)
    {z w : ℝ} (hz : 0 ≤ z) (hw : 0 ≤ w) (hzw : 0 < max z w) :
    let Cδ := 1 / (δ * (1 - (1 / (1 + c)) ^ δ))
    let d := equil Q z w
    let rm := rMaxLeft d n
    let rM := rMaxRight d n
    0 < Cδ ∧
      (∑ r ∈ @Finset.filter ℕ (fun r : ℕ ↦ (r : ℝ) < (rm : ℝ) - δ * (n : ℝ))
          (Classical.decPred _) (Finset.range (n + 1)), d (r, n - r)) /
        (∑ r ∈ @Finset.filter ℕ (fun r : ℕ ↦ (rm : ℝ) - δ * (n : ℝ) ≤ (r : ℝ) ∧ r ≤ rm)
            (Classical.decPred _) (Finset.range (n + 1)), d (r, n - r)) ≤ Cδ / (n : ℝ) ∧
      (∑ r ∈ @Finset.filter ℕ (fun r : ℕ ↦ (rM : ℝ) + δ * (n : ℝ) < (r : ℝ))
          (Classical.decPred _) (Finset.range (n + 1)), d (r, n - r)) /
        (∑ r ∈ @Finset.filter ℕ (fun r : ℕ ↦ rM ≤ r ∧ (r : ℝ) ≤ (rM : ℝ) + δ * (n : ℝ))
            (Classical.decPred _) (Finset.range (n + 1)), d (r, n - r)) ≤ Cδ / (n : ℝ) ∧
      (∑ r ∈ @Finset.filter ℕ (fun r : ℕ ↦ (rM : ℝ) + δ * (n : ℝ) < (r : ℝ))
          (Classical.decPred _) (Finset.range (n + 1)), d (r, n - r)) /
        (∑ r ∈ @Finset.filter ℕ (fun r : ℕ ↦ rm ≤ r ∧ (r : ℝ) ≤ (rm : ℝ) + δ * (n : ℝ))
            (Classical.decPred _) (Finset.range (n + 1)), d (r, n - r)) ≤ Cδ / (n : ℝ) := by
  intro Cδ d rm rM
  have h1c_pos : 0 < 1 / (1 + c) := by positivity
  have h1c_lt : 1 / (1 + c) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hq_lt : (1 / (1 + c)) ^ δ < 1 := Real.rpow_lt_one h1c_pos.le h1c_lt hδ
  have hCδ_pos : 0 < Cδ := div_pos one_pos (mul_pos hδ (sub_pos.mpr hq_lt))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  refine ⟨hCδ_pos, ?_⟩
  rcases eq_or_lt_of_le hz with rfl | hz_pos
  · have hw_pos : 0 < w := by simpa using hzw
    have hd_zero : ∀ r : ℕ, 1 ≤ r → d (r, n - r) = 0 := fun r hr1 ↦ by
      simp only [d, equil_apply, zero_pow (by omega : r ≠ 0), zero_mul]
    have hd0_pos : 0 < d (0, n - 0) := by
      simp only [d, equil_apply, pow_zero, one_mul, Nat.sub_zero]
      exact mul_pos (pow_pos hw_pos n) (hQ (0, n) (mem_Omega_iff.mpr (by omega)))
    have hrM_zero : rM = 0 := by
      by_contra hne
      have hle := le_at_rMaxRight d (Nat.zero_le n)
      rw [hd_zero rM (by omega)] at hle; linarith
    have hrm_zero : rm = 0 := by have := rMaxLeft_le_rMaxRight d n; omega
    have hleft_zero : ∑ r ∈ @Finset.filter ℕ (fun r : ℕ ↦ (r : ℝ) < (rm : ℝ) - δ * (n : ℝ))
        (Classical.decPred _) (Finset.range (n + 1)), d (r, n - r) = 0 :=
      Finset.sum_eq_zero fun r hr ↦ by
        have h := (Finset.mem_filter.mp hr).2
        rw [hrm_zero, Nat.cast_zero, zero_sub] at h
        linarith [Nat.cast_nonneg (α := ℝ) r, mul_pos hδ hn_pos]
    have hright_zero : ∑ r ∈ @Finset.filter ℕ (fun r : ℕ ↦ (rM : ℝ) + δ * (n : ℝ) < (r : ℝ))
        (Classical.decPred _) (Finset.range (n + 1)), d (r, n - r) = 0 :=
      Finset.sum_eq_zero fun r hr ↦ by
        have h := (Finset.mem_filter.mp hr).2
        rw [hrM_zero, Nat.cast_zero, zero_add] at h
        exact hd_zero r (Nat.cast_pos.mp (lt_trans (mul_pos hδ hn_pos) h))
    rw [hleft_zero, hright_zero, zero_div, zero_div, zero_div]
    exact ⟨by positivity, by positivity, by positivity⟩
  · rcases eq_or_lt_of_le hw with rfl | hw_pos
    · have hd_lt : ∀ r : ℕ, r < n → d (r, n - r) = 0 := fun r hrn ↦ by
        simp only [d, equil_apply, zero_pow (by omega : n - r ≠ 0), mul_zero, zero_mul]
      have hdn_pos : 0 < d (n, n - n) := by
        simp only [d, equil_apply, Nat.sub_self, pow_zero, mul_one]
        exact mul_pos (pow_pos hz_pos n) (hQ (n, 0) (mem_Omega_iff.mpr (by omega)))
      have hrm_eq : rm = n := by
        have hrm_le := rMaxLeft_le d n
        by_contra hne
        have hle := le_at_rMaxLeft d (le_rfl : n ≤ n)
        rw [hd_lt rm (by omega)] at hle; linarith
      have hrM_eq : rM = n := by
        have := rMaxLeft_le_rMaxRight d n; have := rMaxRight_le d n; omega
      have hleft_zero : ∑ r ∈ @Finset.filter ℕ (fun r : ℕ ↦ (r : ℝ) < (rm : ℝ) - δ * (n : ℝ))
          (Classical.decPred _) (Finset.range (n + 1)), d (r, n - r) = 0 :=
        Finset.sum_eq_zero fun r hr ↦ by
          have h := (Finset.mem_filter.mp hr).2; rw [hrm_eq] at h
          have hr_lt : (r : ℝ) < (n : ℝ) := by linarith [mul_pos hδ hn_pos]
          exact hd_lt r (Nat.cast_lt.mp hr_lt)
      have hright_zero : ∑ r ∈ @Finset.filter ℕ (fun r : ℕ ↦ (rM : ℝ) + δ * (n : ℝ) < (r : ℝ))
          (Classical.decPred _) (Finset.range (n + 1)), d (r, n - r) = 0 :=
        Finset.sum_eq_zero fun r hr ↦ by
          obtain ⟨hr1, hr2⟩ := Finset.mem_filter.mp hr
          have hrn : (r : ℝ) ≤ (n : ℝ) :=
            Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr1))
          rw [hrM_eq] at hr2; linarith [mul_pos hδ hn_pos]
      rw [hleft_zero, hright_zero, zero_div, zero_div, zero_div]
      exact ⟨by positivity, by positivity, by positivity⟩
    · have hleft := left_tail_ratio_le hQ hc hn hSec hz_pos hw_pos hδ
      have hright_swap := left_tail_ratio_le (Q := fun p ↦ Q p.swap)
        (qSwap_pos hQ) hc hn (qSwap_sec hSec) hw_pos hz_pos hδ
      set d' := equil (fun p ↦ Q p.swap) w z
      have hd'_eq : ∀ r ≤ n, d (r, n - r) = d' (n - r, n - (n - r)) := fun r hrn ↦ by
        simp only [d', d, equil_apply, Prod.swap, show n - (n - r) = r by omega]; ring
      have hrm_swap : rMaxLeft d' n = n - rM := rMaxLeft_equil_swap Q z w n
      have hrM_le : rM ≤ n := rMaxRight_le d n
      have hnum_eq := @sum_filter_range_reflect n
        (fun r : ℕ ↦ (rM : ℝ) + δ * (n : ℝ) < (r : ℝ))
        (fun s : ℕ ↦ (s : ℝ) < (rMaxLeft d' n : ℝ) - δ * (n : ℝ))
        (Classical.decPred _) (Classical.decPred _)
        (fun r ↦ d (r, n - r)) (fun s ↦ d' (s, n - s))
        (fun r hrn ↦ by rw [hrm_swap, Nat.cast_sub hrn, Nat.cast_sub hrM_le]; constructor <;>
          (intro h; linarith)) hd'_eq
      have hden_eq := @sum_filter_range_reflect n
        (fun r : ℕ ↦ rM ≤ r ∧ (r : ℝ) ≤ (rM : ℝ) + δ * (n : ℝ))
        (fun s : ℕ ↦ (rMaxLeft d' n : ℝ) - δ * (n : ℝ) ≤ (s : ℝ) ∧ s ≤ rMaxLeft d' n)
        (Classical.decPred _) (Classical.decPred _)
        (fun r ↦ d (r, n - r)) (fun s ↦ d' (s, n - s))
        (fun r hrn ↦ by
          rw [hrm_swap, Nat.cast_sub hrn, Nat.cast_sub hrM_le]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by omega⟩, fun ⟨h1, h2⟩ ↦ ⟨by omega, by linarith⟩⟩)
        hd'_eq
      have hright_rM :
          (∑ r ∈ @Finset.filter ℕ (fun r : ℕ ↦ (rM : ℝ) + δ * (n : ℝ) < (r : ℝ))
              (Classical.decPred _) (Finset.range (n + 1)), d (r, n - r)) /
            (∑ r ∈ @Finset.filter ℕ (fun r : ℕ ↦ rM ≤ r ∧ (r : ℝ) ≤ (rM : ℝ) + δ * (n : ℝ))
                (Classical.decPred _) (Finset.range (n + 1)), d (r, n - r)) ≤ Cδ / (n : ℝ) := by
        rw [hnum_eq, hden_eq]; exact hright_swap
      have hrM_gap : rM ≤ rm + 1 := rMaxRight_le_rMaxLeft_add_one hQ hc hn hSec hz_pos hw_pos
      set S_rM := @Finset.filter ℕ (fun r : ℕ ↦ rM ≤ r ∧ (r : ℝ) ≤ (rM : ℝ) + δ * (n : ℝ))
        (Classical.decPred _) (Finset.range (n + 1))
      set S_rm := @Finset.filter ℕ (fun r : ℕ ↦ rm ≤ r ∧ (r : ℝ) ≤ (rm : ℝ) + δ * (n : ℝ))
        (Classical.decPred _) (Finset.range (n + 1))
      have hden_le : ∑ r ∈ S_rM, d (r, n - r) ≤ ∑ r ∈ S_rm, d (r, n - r) := by
        rcases eq_or_lt_of_le (rMaxLeft_le_rMaxRight d n) with h_eq | h_lt
        · have hrm_rM : rm = rM := h_eq
          have hS_eq : S_rM = S_rm := by
            ext r; simp only [S_rM, S_rm, Finset.mem_filter, hrm_rM]
          rw [hS_eq]
        · have hrM_succ : rM = rm + 1 := by omega
          have hdown_rM : ∀ r : ℕ, rM ≤ r → r ≤ n → d (r, n - r) ≤ d (r - 1, n - (r - 1)) := by
            intro r hrrM hrn
            rcases eq_or_lt_of_le hrrM with rfl | hgt
            · rw [show rM - 1 = rm by omega, at_rMaxLeft_eq_at_rMaxRight d n]
            · have hs_lt : n - r < rMaxLeft d' n := by rw [hrm_swap]; omega
              have hpow := equil_left_ratio_pow_bound (qSwap_pos hQ) hc (qSwap_sec hSec)
                hw_pos hz_pos hs_lt
              have h1 : ((1 / (1 + c)) ^ (1 / (n : ℝ))) ^ (rMaxLeft d' n - 1 - (n - r)) ≤ 1 :=
                pow_le_one₀ (by positivity) (Real.rpow_le_one h1c_pos.le h1c_lt.le (by positivity))
              have hd1 : 0 < d' (n - r + 1, n - (n - r) - 1) := by
                rw [show n - (n - r) - 1 = n - (n - r + 1) by omega]
                exact equil_pos_on_level (qSwap_pos hQ) hw_pos hz_pos hn (r := n - r + 1) (by omega)
              have hle : d' (n - r, n - (n - r)) ≤ d' (n - r + 1, n - (n - r) - 1) :=
                (div_le_one hd1).mp (hpow.trans h1)
              rw [show n - (n - r) - 1 = n - (n - (r - 1)) by omega,
                show n - r + 1 = n - (r - 1) by omega] at hle
              rwa [hd'_eq r hrn, hd'_eq (r - 1) (by omega)]
          have himg_sub : S_rM.image (fun r ↦ r - 1) ⊆ S_rm := by
            intro u hu; obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hu
            have hr' := (@Finset.mem_filter ℕ _ (Classical.decPred _) _ _).mp hr
            have hr1 : r < n + 1 := Finset.mem_range.mp hr'.1
            have hr2 : rM ≤ r := hr'.2.1
            have hr3 : (r : ℝ) ≤ (rM : ℝ) + δ * (n : ℝ) := hr'.2.2
            refine (@Finset.mem_filter ℕ _ (Classical.decPred _) _ _).mpr
              ⟨Finset.mem_range.mpr (by omega), by omega, ?_⟩
            rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
            have : (rM : ℝ) = (rm : ℝ) + 1 := by rw [hrM_succ]; push_cast; ring
            linarith
          have hinj : Set.InjOn (fun r : ℕ ↦ r - 1) ↑S_rM := fun r₁ hr₁ r₂ hr₂ heq ↦ by
            have h1 : rM ≤ r₁ := ((@Finset.mem_filter ℕ _ (Classical.decPred _) _ _).mp hr₁).2.1
            have h2 : rM ≤ r₂ := ((@Finset.mem_filter ℕ _ (Classical.decPred _) _ _).mp hr₂).2.1
            dsimp only at heq
            omega
          calc ∑ r ∈ S_rM, d (r, n - r)
              ≤ ∑ r ∈ S_rM, d (r - 1, n - (r - 1)) := Finset.sum_le_sum fun r hr ↦ by
                have hr' := (@Finset.mem_filter ℕ _ (Classical.decPred _) _ _).mp hr
                exact hdown_rM r hr'.2.1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr'.1))
            _ = ∑ u ∈ S_rM.image (fun r ↦ r - 1), d (u, n - u) :=
                (Finset.sum_image (f := fun u ↦ d (u, n - u)) hinj).symm
            _ ≤ ∑ u ∈ S_rm, d (u, n - u) := Finset.sum_le_sum_of_subset_of_nonneg himg_sub
                fun u hu _ ↦ by
                  have hu' := (@Finset.mem_filter ℕ _ (Classical.decPred _) _ _).mp hu
                  exact (equil_pos_on_level hQ hz_pos hw_pos hn
                    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hu'.1))).le
      have hrM_mem : rM ∈ S_rM := (@Finset.mem_filter ℕ _ (Classical.decPred _) _ _).mpr
        ⟨Finset.mem_range.mpr (by omega), le_rfl, by linarith [mul_pos hδ hn_pos]⟩
      have hS_rM_pos : 0 < ∑ r ∈ S_rM, d (r, n - r) :=
        lt_of_lt_of_le (equil_pos_on_level hQ hz_pos hw_pos hn hrM_le)
          (Finset.single_le_sum (fun r hr ↦ by
            have hr' := (@Finset.mem_filter ℕ _ (Classical.decPred _) _ _).mp hr
            exact (equil_pos_on_level hQ hz_pos hw_pos hn
              (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr'.1))).le) hrM_mem)
      have hnum_nn : 0 ≤ ∑ r ∈ @Finset.filter ℕ
          (fun r : ℕ ↦ (rM : ℝ) + δ * (n : ℝ) < (r : ℝ))
          (Classical.decPred _) (Finset.range (n + 1)), d (r, n - r) :=
        Finset.sum_nonneg fun r hr ↦ (equil_pos_on_level hQ hz_pos hw_pos hn
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hr).1))).le
      exact ⟨hleft, hright_rM,
        (div_le_div_of_nonneg_left hnum_nn hS_rM_pos hden_le).trans hright_rM⟩

/-- Discrete Laplace concentration inequality on homogeneous slices $r + s = n$ under a uniform
discrete second-difference lower bound on $Q$. -/
theorem cbarDirac {Q : ℕ × ℕ → ℝ} {c : ℝ} (hQ : ∀ p ∈ Omega, 0 < Q p) (hc : 0 < c)
    (hSec : ∀ n : ℕ, ∀ r : ℕ, 0 < r → r < n →
      1 + c ≤ (Q (r, n - r) * Q (r, n - r) /
        (Q (r + 1, n - r - 1) * Q (r - 1, n - r + 1))) ^ n)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ Cδ > 0, ∀ n : ℕ, 1 ≤ n → ∀ z w : ℝ, 0 ≤ z → 0 ≤ w → 0 < max z w →
      let d := equil Q z w
      let rm := rMaxLeft d n
      let rM := rMaxRight d n
      (∑ r ∈ @Finset.filter ℕ (fun r : ℕ ↦ (r : ℝ) < (rm : ℝ) - δ * (n : ℝ))
          (Classical.decPred _) (Finset.range (n + 1)), d (r, n - r)) /
        (∑ r ∈ @Finset.filter ℕ (fun r : ℕ ↦ (rm : ℝ) - δ * (n : ℝ) ≤ (r : ℝ) ∧ r ≤ rm)
            (Classical.decPred _) (Finset.range (n + 1)), d (r, n - r)) ≤ Cδ / (n : ℝ) ∧
      (∑ r ∈ @Finset.filter ℕ (fun r : ℕ ↦ (rM : ℝ) + δ * (n : ℝ) < (r : ℝ))
          (Classical.decPred _) (Finset.range (n + 1)), d (r, n - r)) /
        (∑ r ∈ @Finset.filter ℕ (fun r : ℕ ↦ rM ≤ r ∧ (r : ℝ) ≤ (rM : ℝ) + δ * (n : ℝ))
            (Classical.decPred _) (Finset.range (n + 1)), d (r, n - r)) ≤ Cδ / (n : ℝ) ∧
      (∑ r ∈ @Finset.filter ℕ (fun r : ℕ ↦ (rM : ℝ) + δ * (n : ℝ) < (r : ℝ))
          (Classical.decPred _) (Finset.range (n + 1)), d (r, n - r)) /
        (∑ r ∈ @Finset.filter ℕ (fun r : ℕ ↦ rm ≤ r ∧ (r : ℝ) ≤ (rm : ℝ) + δ * (n : ℝ))
            (Classical.decPred _) (Finset.range (n + 1)), d (r, n - r)) ≤ Cδ / (n : ℝ) := by
  have h1c_pos : 0 < 1 / (1 + c) := by positivity
  have h1c_lt : 1 / (1 + c) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  refine ⟨1 / (δ * (1 - (1 / (1 + c)) ^ δ)),
    div_pos one_pos (mul_pos hδ (sub_pos.mpr (Real.rpow_lt_one h1c_pos.le h1c_lt hδ))),
    fun n hn z w hz hw hzw ↦ (cbarDirac_level hQ hc hδ hn (hSec n) hz hw hzw).2⟩

/-! ### Gibbs Potential Boundary Limits, Continuity, and Concavity -/

/-- Continuous extension of $\xi \varphi(\xi)$ to $[0, 1]$, taking the right-hand limit at
$\xi = 0$. -/
@[expose]
noncomputable def xiPhiGibbs (Φ : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  if ξ = 0 then Filter.limUnder (nhdsWithin 0 (Set.Ioi 0)) (fun t ↦ t * phiGibbs Φ t)
  else ξ * phiGibbs Φ ξ

lemma xiPhiGibbs_def (Φ : ℝ → ℝ) (ξ : ℝ) :
    xiPhiGibbs Φ ξ =
      if ξ = 0 then Filter.limUnder (nhdsWithin 0 (Set.Ioi 0)) (fun t ↦ t * phiGibbs Φ t)
      else ξ * phiGibbs Φ ξ := rfl

lemma xiPhiGibbs_of_ne_zero (Φ : ℝ → ℝ) {ξ : ℝ} (hξ : ξ ≠ 0) :
    xiPhiGibbs Φ ξ = ξ * phiGibbs Φ ξ :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hξ

@[simp]
lemma xiPhiGibbs_one (Φ : ℝ → ℝ) : xiPhiGibbs Φ 1 = Real.exp (Φ 1) := by
  simp [xiPhiGibbs_def, phiGibbs_def]

/-- Continuous extension of $(1 - \xi) \psi(\xi)$ to $[0, 1]$, taking the left-hand limit at
$\xi = 1$. -/
@[expose]
noncomputable def oneSubPsiGibbs (Φ : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  if ξ = 1 then Filter.limUnder (nhdsWithin 1 (Set.Iio 1)) (fun t ↦ (1 - t) * psiGibbs Φ t)
  else (1 - ξ) * psiGibbs Φ ξ

lemma oneSubPsiGibbs_def (Φ : ℝ → ℝ) (ξ : ℝ) :
    oneSubPsiGibbs Φ ξ =
      if ξ = 1 then Filter.limUnder (nhdsWithin 1 (Set.Iio 1)) (fun t ↦ (1 - t) * psiGibbs Φ t)
      else (1 - ξ) * psiGibbs Φ ξ := rfl

lemma oneSubPsiGibbs_of_ne_one (Φ : ℝ → ℝ) {ξ : ℝ} (hξ : ξ ≠ 1) :
    oneSubPsiGibbs Φ ξ = (1 - ξ) * psiGibbs Φ ξ :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hξ

@[simp]
lemma oneSubPsiGibbs_zero (Φ : ℝ → ℝ) : oneSubPsiGibbs Φ 0 = Real.exp (Φ 0) := by
  simp [oneSubPsiGibbs_def, psiGibbs_def]

private lemma hasDerivAt_one_sub (x : ℝ) : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := by
  have h := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
  rw [zero_sub] at h
  exact h

private lemma limit_one_sub_mul_deriv_nonpos {Φ : ℝ → ℝ} {l : ℝ}
    (hCont : ContinuousOn Φ (Set.Icc 0 1))
    (hDiff : ∀ ξ ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ Φ ξ)
    (hl : Filter.Tendsto (fun ξ ↦ (1 - ξ) * deriv Φ ξ) (nhdsWithin 1 (Set.Iio 1)) (nhds l)) :
    l ≤ 0 := by
  by_contra hpos; push Not at hpos
  have hev : ∀ᶠ ξ in nhdsWithin 1 (Set.Iio 1), l / 2 < (1 - ξ) * deriv Φ ξ :=
    hl.eventually (Ioi_mem_nhds (by linarith : l / 2 < l))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ_pos, hδ⟩ := hev
  set a := max (1 / 2 : ℝ) (1 - δ / 2)
  have ha_lo : (1 / 2 : ℝ) ≤ a := le_max_left _ _
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hCont
  set H : ℝ → ℝ := fun ξ ↦ Φ ξ + (l / 2) * Real.log (1 - ξ)
  have hH_gt : ∀ x ∈ Set.Ioo a 1, H a < H x := by
    intro x hx
    have hH_deriv : ∀ ξ ∈ Set.Icc a x, HasDerivAt H (deriv Φ ξ - (l / 2) / (1 - ξ)) ξ := by
      intro ξ hξ
      have hξ_Ioo : ξ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hξ.1], by linarith [hξ.2, hx.2]⟩
      have h3 : HasDerivAt (fun t : ℝ ↦ Real.log (1 - t)) (-1 / (1 - ξ)) ξ :=
        HasDerivAt.log (hasDerivAt_one_sub ξ) (by linarith [hξ_Ioo.2] : 1 - ξ ≠ 0)
      convert (hDiff ξ hξ_Ioo).hasDerivAt.add (h3.const_mul (l / 2)) using 1; ring
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope H
      (fun ξ ↦ deriv Φ ξ - (l / 2) / (1 - ξ)) hx.1
      (fun ξ hξ ↦ (hH_deriv ξ hξ).continuousAt.continuousWithinAt)
      (fun ξ hξ ↦ hH_deriv ξ (Set.Ioo_subset_Icc_self hξ))
    have hc_lt1 : c < 1 := lt_trans hc_mem.2 hx.2
    have hc_dist : dist c 1 < δ := by
      rw [Real.dist_eq, abs_of_neg (by linarith)]
      linarith [le_max_right (1 / 2 : ℝ) (1 - δ / 2), hc_mem.1]
    have hc_pos : 0 < deriv Φ c - (l / 2) / (1 - c) := by
      have : (l / 2) / (1 - c) < deriv Φ c :=
        (div_lt_iff₀ (by linarith)).mpr (by linarith [hδ hc_dist hc_lt1])
      linarith
    have hslope : (H x - H a) / (x - a) = deriv Φ c - (l / 2) / (1 - c) := hc_eq.symm
    rw [div_eq_iff (by linarith [hx.1] : x - a ≠ 0)] at hslope
    linarith [mul_pos hc_pos (by linarith [hx.1] : 0 < x - a)]
  set K := max 0 ((M - H a + 1) / (l / 2))
  have ha_lt1 : a < 1 := max_lt (by norm_num) (by linarith)
  set x := max ((a + 1) / 2) (1 - Real.exp (-K))
  have hx_mem : x ∈ Set.Ioo a 1 := ⟨lt_of_lt_of_le (by linarith) (le_max_left _ _),
    max_lt (by linarith) (by linarith [Real.exp_pos (-K)])⟩
  have hlog_le : Real.log (1 - x) ≤ -K :=
    (Real.log_le_log (by linarith [hx_mem.2])
      (by linarith [le_max_right ((a + 1) / 2) (1 - Real.exp (-K))])).trans_eq (Real.log_exp (-K))
  have hΦx : Φ x ≤ M := (le_abs_self _).trans (hM x ⟨by linarith [hx_mem.1], hx_mem.2.le⟩)
  have hMK : M - H a + 1 ≤ (l / 2) * K := by
    have := mul_le_mul_of_nonneg_left (le_max_right 0 ((M - H a + 1) / (l / 2))) (half_pos hpos).le
    rwa [mul_div_cancel₀ _ (half_pos hpos).ne'] at this
  have hmul : (l / 2) * Real.log (1 - x) ≤ -(l / 2 * K) := by
    linarith [mul_le_mul_of_nonneg_left hlog_le (half_pos hpos).le]
  have hHx_eq : H x = Φ x + (l / 2) * Real.log (1 - x) := rfl
  linarith [hH_gt x hx_mem]

private lemma limit_one_sub_mul_deriv_eq_zero {Φ : ℝ → ℝ} {l : ℝ}
    (hCont : ContinuousOn Φ (Set.Icc 0 1))
    (hDiff : ∀ ξ ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ Φ ξ)
    (hl : Filter.Tendsto (fun ξ ↦ (1 - ξ) * deriv Φ ξ) (nhdsWithin 1 (Set.Iio 1)) (nhds l)) :
    l = 0 := by
  have hle : l ≤ 0 := limit_one_sub_mul_deriv_nonpos hCont hDiff hl
  have hl_neg : Filter.Tendsto (fun ξ ↦ (1 - ξ) * deriv (-Φ) ξ)
      (nhdsWithin 1 (Set.Iio 1)) (nhds (-l)) := by
    simpa [deriv.neg] using hl.neg
  linarith [limit_one_sub_mul_deriv_nonpos hCont.neg (fun ξ hξ ↦ (hDiff ξ hξ).neg) hl_neg]

/-- Under `HasGibbsFreeEnergyDecomp Q Φ f g`, $(1 - \xi)\Phi'(\xi) \to 0$ as $\xi \to 1^-$. -/
theorem HasGibbsFreeEnergyDecomp.tendsto_one_sub_mul_deriv {Q : ℕ × ℕ → ℝ} {Φ : ℝ → ℝ}
    {f g : ℕ × ℕ → ℝ} (hG : HasGibbsFreeEnergyDecomp Q Φ f g) :
    Filter.Tendsto (fun ξ ↦ (1 - ξ) * deriv Φ ξ) (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
  obtain ⟨_, hC2, hCont, ⟨l₁, hl₁⟩, _⟩ := hasGibbsFreeEnergyDecomp_def.mp hG
  have hDiff : ∀ ξ ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ Φ ξ := fun ξ hξ ↦
    (hC2.contDiffAt (isOpen_Ioo.mem_nhds hξ)).differentiableAt (by norm_num)
  rwa [limit_one_sub_mul_deriv_eq_zero hCont hDiff hl₁] at hl₁

/-- Under `HasGibbsFreeEnergyDecomp Q Φ f g`, $\xi \Phi'(\xi) \to 0$ as $\xi \to 0^+$. -/
theorem HasGibbsFreeEnergyDecomp.tendsto_mul_deriv {Q : ℕ × ℕ → ℝ} {Φ : ℝ → ℝ}
    {f g : ℕ × ℕ → ℝ} (hG : HasGibbsFreeEnergyDecomp Q Φ f g) :
    Filter.Tendsto (fun ξ ↦ ξ * deriv Φ ξ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  obtain ⟨_, hC2, hCont, _, ⟨l₀, hl₀⟩, _⟩ := hasGibbsFreeEnergyDecomp_def.mp hG
  have hDiff : ∀ ξ ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ Φ ξ := fun ξ hξ ↦
    (hC2.contDiffAt (isOpen_Ioo.mem_nhds hξ)).differentiableAt (by norm_num)
  set Ψ : ℝ → ℝ := fun η ↦ Φ (1 - η)
  have hContΨ : ContinuousOn Ψ (Set.Icc 0 1) :=
    hCont.comp (continuousOn_const.sub continuousOn_id)
      fun η hη ↦ ⟨by linarith [hη.2], by linarith [hη.1]⟩
  have hDiffΨ : ∀ η ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ Ψ η := fun η hη ↦
    (hDiff (1 - η) ⟨by linarith [hη.2], by linarith [hη.1]⟩).comp η
      ((differentiableAt_const (1 : ℝ)).sub differentiableAt_id)
  have hsub_tendsto : Filter.Tendsto (fun η : ℝ ↦ 1 - η)
      (nhdsWithin 1 (Set.Iio 1)) (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h0 : Filter.Tendsto (fun η : ℝ ↦ 1 - η) (nhds 1) (nhds (1 - 1)) :=
        (continuous_const.sub continuous_id).tendsto 1
      rw [sub_self] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with η hη
      exact sub_pos.mpr hη
  have hlΨ : Filter.Tendsto (fun η ↦ (1 - η) * deriv Ψ η)
      (nhdsWithin 1 (Set.Iio 1)) (nhds (-l₀)) := by
    refine ((hl₀.comp hsub_tendsto).neg).congr' ?_
    have hev_Ioo : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (1 : ℝ) (Set.Iio 1) :=
      mem_nhdsWithin.mpr ⟨Set.Ioi 0, isOpen_Ioi, zero_lt_one, fun _ h ↦ h⟩
    filter_upwards [hev_Ioo] with η hη
    have h1 := (hDiff (1 - η) ⟨by linarith [hη.2], by linarith [hη.1]⟩).hasDerivAt
    have hd : deriv Ψ η = -deriv Φ (1 - η) := by
      have hcomp : HasDerivAt (Φ ∘ fun t : ℝ ↦ 1 - t) (deriv Φ (1 - η) * -1) η :=
        HasDerivAt.comp η h1 (hasDerivAt_one_sub η)
      change deriv (Φ ∘ fun t : ℝ ↦ 1 - t) η = -deriv Φ (1 - η)
      rw [hcomp.deriv]; ring
    dsimp only [Function.comp_apply]
    rw [hd]; ring
  have hl₀_eq : l₀ = 0 := by linarith [limit_one_sub_mul_deriv_eq_zero hContΨ hDiffΨ hlΨ]
  rwa [hl₀_eq] at hl₀

private lemma contDiffOn_deriv_Ioo {Φ : ℝ → ℝ} (hC2 : ContDiffOn ℝ 2 Φ (Set.Ioo 0 1)) :
    ContDiffOn ℝ 1 (deriv Φ) (Set.Ioo 0 1) :=
  hC2.deriv_of_isOpen isOpen_Ioo (by norm_num)

/-- Continuity of the Gibbs factor $\varphi(\xi)$ on $(0, 1]$. -/
theorem HasGibbsFreeEnergyDecomp.continuousOn_phiGibbs {Q : ℕ × ℕ → ℝ} {Φ : ℝ → ℝ}
    {f g : ℕ × ℕ → ℝ} (hG : HasGibbsFreeEnergyDecomp Q Φ f g) :
    ContinuousOn (phiGibbs Φ) (Set.Ioc 0 1) := by
  obtain ⟨_, hC2, hCont, _⟩ := hasGibbsFreeEnergyDecomp_def.mp hG
  have hCont_deriv : ContinuousOn (deriv Φ) (Set.Ioo 0 1) := (contDiffOn_deriv_Ioo hC2).continuousOn
  have hCont_inner : ContinuousOn (fun t ↦ Real.exp (Φ t + (1 - t) * deriv Φ t))
      (Set.Ioo 0 1) :=
    Real.continuous_exp.comp_continuousOn ((hCont.mono Set.Ioo_subset_Icc_self).add
      ((continuousOn_const.sub continuousOn_id).mul hCont_deriv))
  intro ξ hξ
  rcases eq_or_lt_of_le hξ.2 with rfl | hlt
  · have h_ins : Set.Ioc (0 : ℝ) 1 = insert 1 (Set.Ioo 0 1) := by
      ext t; simp only [Set.mem_Ioc, Set.mem_insert_iff, Set.mem_Ioo]
      constructor
      · rintro ⟨h1, h2⟩; rcases eq_or_lt_of_le h2 with rfl | hlt; · exact Or.inl rfl
        · exact Or.inr ⟨h1, hlt⟩
      · rintro (rfl | ⟨h1, h2⟩); · exact ⟨zero_lt_one, le_rfl⟩
        · exact ⟨h1, h2.le⟩
    rw [h_ins, continuousWithinAt_insert_self, ContinuousWithinAt]
    have hval : phiGibbs Φ 1 = Real.exp (Φ 1) := by simp [phiGibbs_def]
    rw [hval]
    have hΦ1 := (hCont 1 ⟨zero_le_one, le_rfl⟩).mono Set.Ioo_subset_Icc_self
    have hl₁' : Filter.Tendsto (fun t ↦ (1 - t) * deriv Φ t)
        (nhdsWithin 1 (Set.Ioo 0 1)) (nhds 0) :=
      hG.tendsto_one_sub_mul_deriv.mono_left (nhdsWithin_mono 1 Set.Ioo_subset_Iio_self)
    have htend : Filter.Tendsto (fun t ↦ Real.exp (Φ t + (1 - t) * deriv Φ t))
        (nhdsWithin 1 (Set.Ioo 0 1)) (nhds (Real.exp (Φ 1))) := by
      simpa [Function.comp_def] using
        (Real.continuous_exp.tendsto (Φ 1 + 0)).comp (hΦ1.tendsto.add hl₁')
    refine htend.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [phiGibbs_def, ite_eq_right_iff.mpr fun h ↦ absurd h ht.2.ne]
  · have hmem : ξ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hξ.1, hlt⟩
    refine (((hCont_inner ξ hmem).continuousAt (isOpen_Ioo.mem_nhds hmem)).congr ?_
      ).continuousWithinAt
    filter_upwards [isOpen_Ioo.mem_nhds hmem] with t ht
    rw [phiGibbs_def, ite_eq_right_iff.mpr fun h ↦ absurd h ht.2.ne]

/-- Continuity of the Gibbs factor $\psi(\xi)$ on $[0, 1)$. -/
theorem HasGibbsFreeEnergyDecomp.continuousOn_psiGibbs {Q : ℕ × ℕ → ℝ} {Φ : ℝ → ℝ}
    {f g : ℕ × ℕ → ℝ} (hG : HasGibbsFreeEnergyDecomp Q Φ f g) :
    ContinuousOn (psiGibbs Φ) (Set.Ico 0 1) := by
  obtain ⟨_, hC2, hCont, _⟩ := hasGibbsFreeEnergyDecomp_def.mp hG
  have hCont_deriv : ContinuousOn (deriv Φ) (Set.Ioo 0 1) := (contDiffOn_deriv_Ioo hC2).continuousOn
  have hCont_inner : ContinuousOn (fun t ↦ Real.exp (Φ t - t * deriv Φ t)) (Set.Ioo 0 1) :=
    Real.continuous_exp.comp_continuousOn
      ((hCont.mono Set.Ioo_subset_Icc_self).sub (continuousOn_id.mul hCont_deriv))
  intro ξ hξ
  rcases eq_or_lt_of_le hξ.1 with h0 | hgt
  · subst h0
    have h_ins : Set.Ico (0 : ℝ) 1 = insert 0 (Set.Ioo 0 1) := by
      ext t; simp only [Set.mem_Ico, Set.mem_insert_iff, Set.mem_Ioo]
      constructor
      · rintro ⟨h1, h2⟩; rcases eq_or_lt_of_le h1 with rfl | hgt; · exact Or.inl rfl
        · exact Or.inr ⟨hgt, h2⟩
      · rintro (rfl | ⟨h1, h2⟩); · exact ⟨le_rfl, zero_lt_one⟩
        · exact ⟨h1.le, h2⟩
    rw [h_ins, continuousWithinAt_insert_self, ContinuousWithinAt]
    have hval : psiGibbs Φ 0 = Real.exp (Φ 0) := by simp [psiGibbs_def]
    rw [hval]
    have hΦ0 := (hCont 0 ⟨le_rfl, zero_le_one⟩).mono Set.Ioo_subset_Icc_self
    have hl₀' : Filter.Tendsto (fun t ↦ t * deriv Φ t)
        (nhdsWithin 0 (Set.Ioo 0 1)) (nhds 0) :=
      hG.tendsto_mul_deriv.mono_left (nhdsWithin_mono 0 Set.Ioo_subset_Ioi_self)
    have htend : Filter.Tendsto (fun t ↦ Real.exp (Φ t - t * deriv Φ t))
        (nhdsWithin 0 (Set.Ioo 0 1)) (nhds (Real.exp (Φ 0))) := by
      simpa [Function.comp_def] using
        (Real.continuous_exp.tendsto (Φ 0 - 0)).comp (hΦ0.tendsto.sub hl₀')
    refine htend.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [psiGibbs_def, ite_eq_right_iff.mpr fun h ↦ absurd h ht.1.ne']
  · have hmem : ξ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hgt, hξ.2⟩
    refine (((hCont_inner ξ hmem).continuousAt (isOpen_Ioo.mem_nhds hmem)).congr ?_
      ).continuousWithinAt
    filter_upwards [isOpen_Ioo.mem_nhds hmem] with t ht
    rw [psiGibbs_def, ite_eq_right_iff.mpr fun h ↦ absurd h ht.1.ne']

/-- Right-hand limit specification of `xiPhiGibbs Φ` at $0$. -/
theorem HasGibbsFreeEnergyDecomp.tendsto_xiPhiGibbs_zero {Q : ℕ × ℕ → ℝ} {Φ : ℝ → ℝ}
    {f g : ℕ × ℕ → ℝ} (hG : HasGibbsFreeEnergyDecomp Q Φ f g) :
    Filter.Tendsto (fun ξ ↦ ξ * phiGibbs Φ ξ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (xiPhiGibbs Φ 0)) := by
  obtain ⟨_, _, _, _, _, _, _, _, ⟨b₀, hb₀⟩, _⟩ := hasGibbsFreeEnergyDecomp_def.mp hG
  have hlim : xiPhiGibbs Φ 0 = b₀ := by
    rw [xiPhiGibbs_def, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]; exact hb₀.limUnder_eq
  rwa [hlim]

/-- Left-hand limit specification of `oneSubPsiGibbs Φ` at $1$. -/
theorem HasGibbsFreeEnergyDecomp.tendsto_oneSubPsiGibbs_one {Q : ℕ × ℕ → ℝ} {Φ : ℝ → ℝ}
    {f g : ℕ × ℕ → ℝ} (hG : HasGibbsFreeEnergyDecomp Q Φ f g) :
    Filter.Tendsto (fun ξ ↦ (1 - ξ) * psiGibbs Φ ξ)
      (nhdsWithin 1 (Set.Iio 1)) (nhds (oneSubPsiGibbs Φ 1)) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, ⟨b₁, hb₁⟩, _⟩ := hasGibbsFreeEnergyDecomp_def.mp hG
  have hlim : oneSubPsiGibbs Φ 1 = b₁ := by
    rw [oneSubPsiGibbs_def, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]; exact hb₁.limUnder_eq
  rwa [hlim]

/-- Continuity of the boundary-extended function `xiPhiGibbs Φ` on $[0, 1]$. -/
theorem HasGibbsFreeEnergyDecomp.continuousOn_xiPhiGibbs {Q : ℕ × ℕ → ℝ} {Φ : ℝ → ℝ}
    {f g : ℕ × ℕ → ℝ} (hG : HasGibbsFreeEnergyDecomp Q Φ f g) :
    ContinuousOn (xiPhiGibbs Φ) (Set.Icc 0 1) := by
  intro ξ hξ
  rcases eq_or_lt_of_le hξ.1 with h0 | hgt
  · subst h0
    have h_ins : Set.Icc (0 : ℝ) 1 = insert 0 (Set.Ioc 0 1) := by
      ext t; simp only [Set.mem_Icc, Set.mem_insert_iff, Set.mem_Ioc]
      constructor
      · rintro ⟨h1, h2⟩; rcases eq_or_lt_of_le h1 with rfl | hgt; · exact Or.inl rfl
        · exact Or.inr ⟨hgt, h2⟩
      · rintro (rfl | ⟨h1, h2⟩); · exact ⟨le_rfl, zero_le_one⟩
        · exact ⟨h1.le, h2⟩
    rw [h_ins, continuousWithinAt_insert_self, ContinuousWithinAt]
    refine (hG.tendsto_xiPhiGibbs_zero.mono_left
      (nhdsWithin_mono 0 Set.Ioc_subset_Ioi_self)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (xiPhiGibbs_of_ne_zero Φ ht.1.ne').symm
  · have hnhds : nhdsWithin ξ (Set.Icc 0 1) = nhdsWithin ξ (Set.Ioc 0 1) :=
      nhdsWithin_eq_nhdsWithin' (isOpen_Ioi.mem_nhds hgt) (by
        ext t; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ioi, Set.mem_Ioc]
        exact ⟨fun ⟨⟨_, h2⟩, h1⟩ ↦ ⟨⟨h1, h2⟩, h1⟩, fun ⟨⟨_, h2⟩, h1⟩ ↦ ⟨⟨h1.le, h2⟩, h1⟩⟩)
    rw [ContinuousWithinAt, hnhds, xiPhiGibbs_of_ne_zero Φ hgt.ne']
    refine (((continuousOn_id.mul hG.continuousOn_phiGibbs) ξ ⟨hgt, hξ.2⟩).tendsto).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (xiPhiGibbs_of_ne_zero Φ ht.1.ne').symm

/-- Continuity of the boundary-extended function `oneSubPsiGibbs Φ` on $[0, 1]$. -/
theorem HasGibbsFreeEnergyDecomp.continuousOn_oneSubPsiGibbs {Q : ℕ × ℕ → ℝ} {Φ : ℝ → ℝ}
    {f g : ℕ × ℕ → ℝ} (hG : HasGibbsFreeEnergyDecomp Q Φ f g) :
    ContinuousOn (oneSubPsiGibbs Φ) (Set.Icc 0 1) := by
  intro ξ hξ
  rcases eq_or_lt_of_le hξ.2 with rfl | hlt
  · have h_ins : Set.Icc (0 : ℝ) 1 = insert 1 (Set.Ico 0 1) := by
      ext t; simp only [Set.mem_Icc, Set.mem_insert_iff, Set.mem_Ico]
      constructor
      · rintro ⟨h1, h2⟩; rcases eq_or_lt_of_le h2 with rfl | hlt; · exact Or.inl rfl
        · exact Or.inr ⟨h1, hlt⟩
      · rintro (rfl | ⟨h1, h2⟩); · exact ⟨zero_le_one, le_rfl⟩
        · exact ⟨h1, h2.le⟩
    rw [h_ins, continuousWithinAt_insert_self, ContinuousWithinAt]
    refine (hG.tendsto_oneSubPsiGibbs_one.mono_left
      (nhdsWithin_mono 1 Set.Ico_subset_Iio_self)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (oneSubPsiGibbs_of_ne_one Φ ht.2.ne).symm
  · have hnhds : nhdsWithin ξ (Set.Icc 0 1) = nhdsWithin ξ (Set.Ico 0 1) :=
      nhdsWithin_eq_nhdsWithin' (isOpen_Iio.mem_nhds hlt) (by
        ext t; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Iio, Set.mem_Ico]
        exact ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨⟨h1, h2⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨⟨h1, h2.le⟩, h2⟩⟩)
    rw [ContinuousWithinAt, hnhds, oneSubPsiGibbs_of_ne_one Φ hlt.ne]
    refine ((((continuousOn_const.sub continuousOn_id).mul hG.continuousOn_psiGibbs) ξ
      ⟨hξ.1, hlt⟩).tendsto).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (oneSubPsiGibbs_of_ne_one Φ ht.2.ne).symm

/-- Uniform continuity of `xiPhiGibbs Φ` on $[0, 1]$. -/
theorem HasGibbsFreeEnergyDecomp.uniformContinuousOn_xiPhiGibbs {Q : ℕ × ℕ → ℝ} {Φ : ℝ → ℝ}
    {f g : ℕ × ℕ → ℝ} (hG : HasGibbsFreeEnergyDecomp Q Φ f g) :
    UniformContinuousOn (xiPhiGibbs Φ) (Set.Icc 0 1) :=
  isCompact_Icc.uniformContinuousOn_of_continuous hG.continuousOn_xiPhiGibbs

/-- Uniform continuity of `oneSubPsiGibbs Φ` on $[0, 1]$. -/
theorem HasGibbsFreeEnergyDecomp.uniformContinuousOn_oneSubPsiGibbs {Q : ℕ × ℕ → ℝ} {Φ : ℝ → ℝ}
    {f g : ℕ × ℕ → ℝ} (hG : HasGibbsFreeEnergyDecomp Q Φ f g) :
    UniformContinuousOn (oneSubPsiGibbs Φ) (Set.Icc 0 1) :=
  isCompact_Icc.uniformContinuousOn_of_continuous hG.continuousOn_oneSubPsiGibbs

lemma phiGibbs_pos (Φ : ℝ → ℝ) (ξ : ℝ) : 0 < phiGibbs Φ ξ := by
  rw [phiGibbs_def]; split_ifs <;> exact Real.exp_pos _

lemma psiGibbs_pos (Φ : ℝ → ℝ) (ξ : ℝ) : 0 < psiGibbs Φ ξ := by
  rw [psiGibbs_def]; split_ifs <;> exact Real.exp_pos _

/-- Non-negativity and uniform upper bound for `xiPhiGibbs Φ` and `oneSubPsiGibbs Φ` on $[0, 1]$. -/
theorem HasGibbsFreeEnergyDecomp.exists_bound_boundary_gibbs {Q : ℕ × ℕ → ℝ} {Φ : ℝ → ℝ}
    {f g : ℕ × ℕ → ℝ} (hG : HasGibbsFreeEnergyDecomp Q Φ f g) :
    (∀ ξ ∈ Set.Icc (0 : ℝ) 1, 0 ≤ xiPhiGibbs Φ ξ ∧ 0 ≤ oneSubPsiGibbs Φ ξ) ∧
      ∃ M > 0, ∀ ξ ∈ Set.Icc (0 : ℝ) 1, xiPhiGibbs Φ ξ ≤ M ∧ oneSubPsiGibbs Φ ξ ≤ M := by
  have hnn : ∀ ξ ∈ Set.Icc (0 : ℝ) 1, 0 ≤ xiPhiGibbs Φ ξ ∧ 0 ≤ oneSubPsiGibbs Φ ξ := by
    intro ξ hξ; constructor
    · rcases eq_or_lt_of_le hξ.1 with h0 | hgt
      · subst h0; refine ge_of_tendsto hG.tendsto_xiPhiGibbs_zero ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        exact mul_nonneg ht.le (phiGibbs_pos Φ t).le
      · rw [xiPhiGibbs_of_ne_zero Φ hgt.ne']; exact mul_nonneg hgt.le (phiGibbs_pos Φ ξ).le
    · rcases eq_or_lt_of_le hξ.2 with rfl | hlt
      · refine ge_of_tendsto hG.tendsto_oneSubPsiGibbs_one ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        exact mul_nonneg (sub_nonneg.mpr (le_of_lt ht)) (psiGibbs_pos Φ t).le
      · rw [oneSubPsiGibbs_of_ne_one Φ hlt.ne]
        exact mul_nonneg (by linarith [hξ.2]) (psiGibbs_pos Φ ξ).le
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hG.continuousOn_xiPhiGibbs
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hG.continuousOn_oneSubPsiGibbs
  refine ⟨hnn, max 1 (max M₁ M₂), by positivity, fun ξ hξ ↦ ⟨?_, ?_⟩⟩
  · exact (le_abs_self _).trans ((hM₁ ξ hξ).trans ((le_max_left M₁ M₂).trans (le_max_right _ _)))
  · exact (le_abs_self _).trans ((hM₂ ξ hξ).trans ((le_max_right M₁ M₂).trans (le_max_right _ _)))

/-- Derivative identity $(\Phi(\xi) + (1 - \xi)\Phi'(\xi))' = (1 - \xi)\Phi''(\xi)$ on $(0, 1)$. -/
theorem HasGibbsFreeEnergyDecomp.deriv_add_one_sub_mul_deriv {Q : ℕ × ℕ → ℝ} {Φ : ℝ → ℝ}
    {f g : ℕ × ℕ → ℝ} (hG : HasGibbsFreeEnergyDecomp Q Φ f g) {ξ : ℝ}
    (hξ : ξ ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (fun t ↦ Φ t + (1 - t) * deriv Φ t) ξ = (1 - ξ) * deriv (deriv Φ) ξ := by
  obtain ⟨_, hC2, _⟩ := hasGibbsFreeEnergyDecomp_def.mp hG
  have h1 := ((hC2.contDiffAt (isOpen_Ioo.mem_nhds hξ)).differentiableAt (by norm_num)).hasDerivAt
  have hC1 := contDiffOn_deriv_Ioo hC2
  have h2 := ((hC1.contDiffAt (isOpen_Ioo.mem_nhds hξ)).differentiableAt (by norm_num)).hasDerivAt
  have h4 : HasDerivAt (fun t ↦ Φ t + (1 - t) * deriv Φ t)
      (deriv Φ ξ + ((-1) * deriv Φ ξ + (1 - ξ) * deriv (deriv Φ) ξ)) ξ :=
    h1.add ((hasDerivAt_one_sub ξ).mul h2)
  rw [h4.deriv]; ring

/-- Derivative identity $(\Phi(\xi) - \xi\Phi'(\xi))' = -\xi\Phi''(\xi)$ on $(0, 1)$. -/
theorem HasGibbsFreeEnergyDecomp.deriv_sub_mul_deriv {Q : ℕ × ℕ → ℝ} {Φ : ℝ → ℝ}
    {f g : ℕ × ℕ → ℝ} (hG : HasGibbsFreeEnergyDecomp Q Φ f g) {ξ : ℝ}
    (hξ : ξ ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (fun t ↦ Φ t - t * deriv Φ t) ξ = -ξ * deriv (deriv Φ) ξ := by
  obtain ⟨_, hC2, _⟩ := hasGibbsFreeEnergyDecomp_def.mp hG
  have h1 := ((hC2.contDiffAt (isOpen_Ioo.mem_nhds hξ)).differentiableAt (by norm_num)).hasDerivAt
  have hC1 := contDiffOn_deriv_Ioo hC2
  have h2 := ((hC1.contDiffAt (isOpen_Ioo.mem_nhds hξ)).differentiableAt (by norm_num)).hasDerivAt
  have h4 : HasDerivAt (fun t ↦ Φ t - t * deriv Φ t)
      (deriv Φ ξ - (1 * deriv Φ ξ + ξ * deriv (deriv Φ) ξ)) ξ :=
    h1.sub ((hasDerivAt_id ξ).mul h2)
  rw [h4.deriv]; ring

/-- Strict monotonicity and uniform concavity derivative bounds on $(0, 1)$. -/
theorem HasGibbsFreeEnergyDecomp.exists_concavity_bounds {Q : ℕ × ℕ → ℝ} {Φ : ℝ → ℝ}
    {f g : ℕ × ℕ → ℝ} (hG : HasGibbsFreeEnergyDecomp Q Φ f g) :
    ∃ γ > 0, ∀ ξ ∈ Set.Ioo (0 : ℝ) 1,
      deriv (fun t ↦ Φ t + (1 - t) * deriv Φ t) ξ ≤ -γ ∧
      γ ≤ deriv (fun t ↦ Φ t - t * deriv Φ t) ξ ∧
      deriv (deriv Φ) ξ ≤ -2 * γ := by
  obtain ⟨_, _, _, _, _, _, _, ⟨γ, hγ, hConc⟩, _⟩ := hasGibbsFreeEnergyDecomp_def.mp hG
  refine ⟨γ, hγ, fun ξ hξ ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hConc ξ hξ
  rw [hG.deriv_add_one_sub_mul_deriv hξ, hG.deriv_sub_mul_deriv hξ]
  exact ⟨h1, by linarith, by linarith⟩

private lemma mvt_upper_on_Ioo {G : ℝ → ℝ} {C : ℝ}
    (hDiff : ∀ t ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ G t)
    (hBnd : ∀ t ∈ Set.Ioo (0 : ℝ) 1, deriv G t ≤ C)
    {a b : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hb : b ∈ Set.Ioo (0 : ℝ) 1) (hab : a ≤ b) :
    G b - G a ≤ C * (b - a) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · have hsub : Set.Icc a b ⊆ Set.Ioo (0 : ℝ) 1 :=
      fun t ht ↦ ⟨by linarith [ht.1, ha.1], by linarith [ht.2, hb.2]⟩
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope G (deriv G) hlt
      (fun t ht ↦ (hDiff t (hsub ht)).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hDiff t (hsub (Set.Ioo_subset_Icc_self ht))).hasDerivAt)
    have hle := hBnd c (hsub (Set.Ioo_subset_Icc_self hc_mem))
    have hslope : (G b - G a) / (b - a) = deriv G c := hc_eq.symm
    rw [div_eq_iff (by linarith : b - a ≠ 0)] at hslope
    nlinarith [mul_le_mul_of_nonneg_right hle (by linarith : 0 ≤ b - a)]

/-- Exponential mean-value decay of $\varphi$ on $(0, 1]$ and growth of $\psi$ on $[0, 1)$,
together with strict concavity of $\Phi'$ on $(0, 1)$. -/
theorem HasGibbsFreeEnergyDecomp.exists_gibbs_exp_bounds {Q : ℕ × ℕ → ℝ} {Φ : ℝ → ℝ}
    {f g : ℕ × ℕ → ℝ} (hG : HasGibbsFreeEnergyDecomp Q Φ f g) :
    ∃ γ > 0,
      (∀ a ∈ Set.Ioc (0 : ℝ) 1, ∀ b ∈ Set.Ioc (0 : ℝ) 1, a ≤ b →
        phiGibbs Φ b ≤ Real.exp (-γ * (b - a)) * phiGibbs Φ a) ∧
      (∀ a ∈ Set.Ico (0 : ℝ) 1, ∀ b ∈ Set.Ico (0 : ℝ) 1, a ≤ b →
        Real.exp (γ * (b - a)) * psiGibbs Φ a ≤ psiGibbs Φ b) ∧
      (∀ a ∈ Set.Ioo (0 : ℝ) 1, ∀ b ∈ Set.Ioo (0 : ℝ) 1, a ≤ b →
        deriv Φ b - deriv Φ a ≤ -2 * γ * (b - a)) := by
  obtain ⟨γ, hγ, hBds⟩ := hG.exists_concavity_bounds
  obtain ⟨_, hC2, _⟩ := hasGibbsFreeEnergyDecomp_def.mp hG
  have hC1 := contDiffOn_deriv_Ioo hC2
  have hd1 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ Φ t := fun t ht ↦
    (hC2.contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt (by norm_num)
  have hd2 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ (deriv Φ) t := fun t ht ↦
    (hC1.contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt (by norm_num)
  have hF_Ioo : ∀ a ∈ Set.Ioo (0 : ℝ) 1, ∀ b ∈ Set.Ioo (0 : ℝ) 1, a ≤ b →
      phiGibbs Φ b ≤ Real.exp (-γ * (b - a)) * phiGibbs Φ a := by
    intro a ha b hb hab
    have h := mvt_upper_on_Ioo (G := fun t ↦ Φ t + (1 - t) * deriv Φ t) (C := -γ)
      (fun t ht ↦ (hd1 t ht).add
        (((differentiableAt_const (1 : ℝ)).sub differentiableAt_id).mul (hd2 t ht)))
      (fun t ht ↦ (hBds t ht).1) ha hb hab
    rw [phiGibbs_def, ite_eq_right_iff.mpr fun e ↦ absurd e hb.2.ne,
      phiGibbs_def, ite_eq_right_iff.mpr fun e ↦ absurd e ha.2.ne, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hP_Ioo : ∀ a ∈ Set.Ioo (0 : ℝ) 1, ∀ b ∈ Set.Ioo (0 : ℝ) 1, a ≤ b →
      Real.exp (γ * (b - a)) * psiGibbs Φ a ≤ psiGibbs Φ b := by
    intro a ha b hb hab
    have h := mvt_upper_on_Ioo (G := fun t ↦ -(Φ t - t * deriv Φ t)) (C := -γ)
      (fun t ht ↦ ((hd1 t ht).sub (differentiableAt_id.mul (hd2 t ht))).neg)
      (fun t ht ↦ by
        have hneg : deriv (fun s ↦ -(Φ s - s * deriv Φ s)) t =
            -deriv (fun s ↦ Φ s - s * deriv Φ s) t := deriv.neg
        linarith [(hBds t ht).2.1]) ha hb hab
    rw [psiGibbs_def, ite_eq_right_iff.mpr fun e ↦ absurd e ha.1.ne',
      psiGibbs_def, ite_eq_right_iff.mpr fun e ↦ absurd e hb.1.ne', ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  refine ⟨γ, hγ, ?_, ?_, fun a ha b hb hab ↦
    mvt_upper_on_Ioo hd2 (fun t ht ↦ (hBds t ht).2.2) ha hb hab⟩
  · intro a ha b hb hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · rcases eq_or_lt_of_le hb.2 with rfl | hb_lt
      · have hne_bot : (nhdsWithin (1 : ℝ) (Set.Ioo a 1)).NeBot :=
          mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hlt.ne]; exact ⟨hlt.le, le_rfl⟩)
        have hphi_lim : Filter.Tendsto (phiGibbs Φ)
            (nhdsWithin 1 (Set.Ioo a 1)) (nhds (phiGibbs Φ 1)) :=
          (hG.continuousOn_phiGibbs 1 ⟨zero_lt_one, le_rfl⟩).mono
            (show Set.Ioo a 1 ⊆ Set.Ioc 0 1 from fun t ht ↦ ⟨by linarith [ht.1, ha.1], ht.2.le⟩)
        refine le_of_tendsto_of_tendsto hphi_lim
          ((((Real.continuous_exp.comp (continuous_const.mul
            (continuous_id.sub continuous_const))).mul continuous_const).tendsto 1).mono_left
            nhdsWithin_le_nhds) ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        exact hF_Ioo a ⟨ha.1, hlt⟩ t ⟨by linarith [ht.1, ha.1], ht.2⟩ ht.1.le
      · exact hF_Ioo a ⟨ha.1, hlt.trans hb_lt⟩ b ⟨hb.1, hb_lt⟩ hab
  · intro a ha b hb hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · rcases eq_or_lt_of_le ha.1 with h0 | ha_gt
      · subst h0
        have hne_bot : (nhdsWithin (0 : ℝ) (Set.Ioo 0 b)).NeBot :=
          mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hlt.ne]; exact ⟨le_rfl, hlt.le⟩)
        have hpsi_lim : Filter.Tendsto (psiGibbs Φ)
            (nhdsWithin 0 (Set.Ioo 0 b)) (nhds (psiGibbs Φ 0)) :=
          (hG.continuousOn_psiGibbs 0 ⟨le_rfl, zero_lt_one⟩).mono
            (show Set.Ioo 0 b ⊆ Set.Ico 0 1 from fun t ht ↦ ⟨ht.1.le, by linarith [ht.2, hb.2]⟩)
        refine le_of_tendsto (((((Real.continuous_exp.comp (continuous_const.mul
          (continuous_const.sub continuous_id))).tendsto 0).mono_left nhdsWithin_le_nhds).mul
          hpsi_lim)) ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        exact hP_Ioo t ⟨ht.1, by linarith [ht.2, hb.2]⟩ b ⟨hlt, hb.2⟩ ht.2.le
      · exact hP_Ioo a ⟨ha_gt, ha.2⟩ b ⟨ha_gt.trans hlt, hb.2⟩ hab

lemma phiGibbs_div_psiGibbs (Φ : ℝ → ℝ) {ξ : ℝ} (hξ : ξ ∈ Set.Ioo (0 : ℝ) 1) :
    phiGibbs Φ ξ / psiGibbs Φ ξ = Real.exp (deriv Φ ξ) := by
  rw [phiGibbs_def, ite_eq_right_iff.mpr fun h ↦ absurd h hξ.2.ne,
    psiGibbs_def, ite_eq_right_iff.mpr fun h ↦ absurd h hξ.1.ne', ← Real.exp_sub]
  congr 1; ring

/-- Strict antitone property of $\varphi$ on $(0, 1]$ and strict monotone property of $\psi$ on
$[0, 1)$. -/
theorem HasGibbsFreeEnergyDecomp.strictAntiOn_phiGibbs_and_strictMonoOn_psiGibbs
    {Q : ℕ × ℕ → ℝ} {Φ : ℝ → ℝ} {f g : ℕ × ℕ → ℝ} (hG : HasGibbsFreeEnergyDecomp Q Φ f g) :
    StrictAntiOn (phiGibbs Φ) (Set.Ioc 0 1) ∧ StrictMonoOn (psiGibbs Φ) (Set.Ico 0 1) := by
  obtain ⟨γ, hγ, hphi, hpsi, _⟩ := hG.exists_gibbs_exp_bounds
  refine ⟨fun a ha b hb hab ↦ ?_, fun a ha b hb hab ↦ ?_⟩
  · have hexp_lt : Real.exp (-γ * (b - a)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    exact lt_of_le_of_lt (hphi a ha b hb hab.le)
      (by simpa using mul_lt_mul_of_pos_right hexp_lt (phiGibbs_pos Φ a))
  · have hexp_gt : 1 < Real.exp (γ * (b - a)) := Real.one_lt_exp_iff.mpr (by nlinarith)
    exact lt_of_lt_of_le (by simpa using mul_lt_mul_of_pos_right hexp_gt (psiGibbs_pos Φ a))
      (hpsi a ha b hb hab.le)

/-- Asymptotic discrete second-difference lower bound `(Q_{r,s}^2 / (Q_{r+1,s-1} Q_{r-1,s+1}))^n ≥
1 + c` for all large levels $n$ under `HasGibbsFreeEnergyDecomp Q Φ f g`. -/
theorem HasGibbsFreeEnergyDecomp.exists_qSecondDeriv {Q : ℕ × ℕ → ℝ} {Φ : ℝ → ℝ}
    {f g : ℕ × ℕ → ℝ} (hG : HasGibbsFreeEnergyDecomp Q Φ f g) :
    ∃ c > 0, ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ r : ℕ, 0 < r → r < n →
      1 + c ≤ (Q (r, n - r) * Q (r, n - r) /
        (Q (r + 1, n - r - 1) * Q (r - 1, n - r + 1))) ^ n := by
  obtain ⟨hQ, _, _, _, _, hRatio, hfg_lim, _, _, _, hf_pow, hg_pow⟩ :=
    hasGibbsFreeEnergyDecomp_def.mp hG
  obtain ⟨γ, hγ, _, _, hderiv_le⟩ := hG.exists_gibbs_exp_bounds
  have hexp_gt1 : 1 < Real.exp (γ / 2) := Real.one_lt_exp_iff.mpr (by linarith)
  have hf_eps : 0 < Real.exp (γ / 2) - 1 := sub_pos.mpr hexp_gt1
  obtain ⟨N₁, hN₁⟩ := hf_pow (Real.exp (γ / 2) - 1) hf_eps
  have hg_eps : 0 < 1 - Real.exp (-(γ / 2)) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  obtain ⟨N₂, hN₂⟩ := hg_pow (1 - Real.exp (-(γ / 2))) hg_eps
  obtain ⟨N₃, hN₃⟩ := hfg_lim (1 / 2) (by norm_num)
  obtain ⟨N₄, hN₄⟩ : ∃ N₄ : ℕ, ∀ n ≥ N₄, (3 / 4 : ℝ) ≤ (n : ℝ) / ((n + 1 : ℕ) : ℝ) := by
    refine ⟨3, fun n hn ↦ ?_⟩
    rw [le_div_iff₀ (Nat.cast_pos.mpr (by omega))]
    have : (3 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    push_cast; linarith
  refine ⟨Real.exp (γ / 2) - 1, sub_pos.mpr hexp_gt1, max 1 (max N₁ (max N₂ (max N₃ N₄))),
    le_max_left _ _, fun n hn r hr0 hrn ↦ ?_⟩
  have hn1 : N₁ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hn2 : N₂ ≤ n :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  have hn3 : N₃ ≤ n := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn)))
  have hn4 : N₄ ≤ n := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn)))
  have hQ0 : 0 < Q (r, n - r) := hQ (r, n - r) (mem_Omega_iff.mpr (by omega))
  have hQp : 0 < Q (r + 1, n - r - 1) := hQ (r + 1, n - r - 1) (mem_Omega_iff.mpr (by omega))
  have hQm : 0 < Q (r - 1, n - r + 1) := hQ (r - 1, n - r + 1) (mem_Omega_iff.mpr (by omega))
  have hQrp : 0 < Q (r + 1, n - r) := hQ (r + 1, n - r) (mem_Omega_iff.mpr (by omega))
  have hQsp : 0 < Q (r, n - r + 1) := hQ (r, n - r + 1) (mem_Omega_iff.mpr (by omega))
  have hr1 := (hRatio (r, n - r) (mem_Omega_iff.mpr (by omega))).1
  have hr2 := (hRatio (r, n - r) (mem_Omega_iff.mpr (by omega))).2
  have hr3 := (hRatio (r + 1, n - r - 1) (mem_Omega_iff.mpr (by omega))).2
  have hr4 := (hRatio (r - 1, n - r + 1) (mem_Omega_iff.mpr (by omega))).1
  simp only [show r + (n - r) + 1 = n + 1 by omega, show (r + 1) + (n - r - 1) + 1 = n + 1 by omega,
    show n - r - 1 + 1 = n - r by omega, show (r - 1) + 1 = r by omega,
    show (r - 1) + (n - r + 1) + 1 = n + 1 by omega] at hr1 hr2 hr3 hr4
  have hfr_pos : 0 < f (r, n - r) := by
    have := (hN₃ (r, n - r) (mem_Omega_iff.mpr (by omega)) (by omega)).1
    linarith [(abs_lt.mp this).2]
  have hfm_pos : 0 < f (r - 1, n - r + 1) := by
    have := (hN₃ (r - 1, n - r + 1) (mem_Omega_iff.mpr (by omega)) (by omega)).1
    linarith [(abs_lt.mp this).2]
  have hgr_pos : 0 < g (r, n - r) := by
    have := (hN₃ (r, n - r) (mem_Omega_iff.mpr (by omega)) (by omega)).2
    linarith [(abs_lt.mp this).2]
  have hgp_pos : 0 < g (r + 1, n - r - 1) := by
    have := (hN₃ (r + 1, n - r - 1) (mem_Omega_iff.mpr (by omega)) (by omega)).2
    linarith [(abs_lt.mp this).2]
  set ξ₀ : ℝ := (r : ℝ) / ((n + 1 : ℕ) : ℝ)
  set ξ₁ : ℝ := ((r + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)
  have hξ₀_Ioo : ξ₀ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos (Nat.cast_pos.mpr hr0) (Nat.cast_pos.mpr (by omega)),
      (div_lt_one (Nat.cast_pos.mpr (by omega))).mpr (Nat.cast_lt.mpr (by omega))⟩
  have hξ₁_Ioo : ξ₁ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega)),
      (div_lt_one (Nat.cast_pos.mpr (by omega))).mpr (Nat.cast_lt.mpr (by omega))⟩
  have hφ₀_pos := phiGibbs_pos Φ ξ₀
  have hφ₁_pos := phiGibbs_pos Φ ξ₁
  have hψ₀_pos := psiGibbs_pos Φ ξ₀
  have hψ₁_pos := psiGibbs_pos Φ ξ₁
  have hratio_eq : Q (r, n - r) * Q (r, n - r) / (Q (r + 1, n - r - 1) * Q (r - 1, n - r + 1)) =
      (phiGibbs Φ ξ₀ / psiGibbs Φ ξ₀) / (phiGibbs Φ ξ₁ / psiGibbs Φ ξ₁) *
        ((f (r - 1, n - r + 1) / f (r, n - r)) * (g (r + 1, n - r - 1) / g (r, n - r))) := by
    have hsplit : Q (r, n - r) * Q (r, n - r) / (Q (r + 1, n - r - 1) * Q (r - 1, n - r + 1)) =
        (Q (r, n - r + 1) / Q (r - 1, n - r + 1)) * (Q (r + 1, n - r) / Q (r + 1, n - r - 1)) /
          ((Q (r + 1, n - r) / Q (r, n - r)) * (Q (r, n - r + 1) / Q (r, n - r))) := by
      field_simp
    rw [hsplit, hr1, hr2, hr3, hr4]
    change (phiGibbs Φ ξ₀ * f (r - 1, n - r + 1)) * (psiGibbs Φ ξ₁ * g (r + 1, n - r - 1)) /
      ((phiGibbs Φ ξ₁ * f (r, n - r)) * (psiGibbs Φ ξ₀ * g (r, n - r))) = _
    field_simp
  rw [hratio_eq, phiGibbs_div_psiGibbs Φ hξ₀_Ioo, phiGibbs_div_psiGibbs Φ hξ₁_Ioo, ← Real.exp_sub]
  have hξ_diff : ξ₁ - ξ₀ = 1 / ((n + 1 : ℕ) : ℝ) := by
    simp only [ξ₀, ξ₁]; rw [← sub_div]; congr 1; push_cast; ring
  have hderiv_ge : 2 * γ / ((n + 1 : ℕ) : ℝ) ≤ deriv Φ ξ₀ - deriv Φ ξ₁ := by
    have hpos : (0 : ℝ) < 1 / ((n + 1 : ℕ) : ℝ) := by positivity
    have h := hderiv_le ξ₀ hξ₀_Ioo ξ₁ hξ₁_Ioo (by linarith [hξ_diff, hpos])
    rw [hξ_diff, mul_one_div, neg_mul, neg_div] at h; linarith
  have hexp_lb : Real.exp (3 * γ / 2) ≤ Real.exp (deriv Φ ξ₀ - deriv Φ ξ₁) ^ n := by
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.mpr ?_
    calc 3 * γ / 2 = 2 * γ * (3 / 4) := by ring
      _ ≤ 2 * γ * ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (hN₄ n hn4) (by linarith)
      _ = (n : ℝ) * (2 * γ / ((n + 1 : ℕ) : ℝ)) := by ring
      _ ≤ (n : ℝ) * (deriv Φ ξ₀ - deriv Φ ξ₁) :=
          mul_le_mul_of_nonneg_left hderiv_ge (Nat.cast_nonneg n)
  have hf_lb : Real.exp (-(γ / 2)) ≤ (f (r - 1, n - r + 1) / f (r, n - r)) ^ n := by
    have h1 : (f (r, n - r) / f (r - 1, n - r + 1)) ^ (n + 1) ≤ Real.exp (γ / 2) := by
      have := hN₁ n hn1 r hr0 hrn.le; linarith
    have hinv : Real.exp (-(γ / 2)) ≤ (f (r - 1, n - r + 1) / f (r, n - r)) ^ (n + 1) := by
      rw [Real.exp_neg, show (f (r - 1, n - r + 1) / f (r, n - r)) ^ (n + 1) =
        ((f (r, n - r) / f (r - 1, n - r + 1)) ^ (n + 1))⁻¹ by rw [← inv_pow, inv_div]]
      exact (inv_le_inv₀ (Real.exp_pos _) (by positivity)).mpr h1
    have hge_exp : Real.exp (-(γ / 2)) ≤
        ((f (r - 1, n - r + 1) / f (r, n - r)) ^ (n + 1)) ^ ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
      calc Real.exp (-(γ / 2))
          ≤ Real.exp (-(γ / 2)) ^ ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
            have hle1 : Real.exp (-(γ / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
            have hexp_le : (n : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ 1 :=
              (div_le_one (Nat.cast_pos.mpr (by omega))).mpr (Nat.cast_le.mpr (by omega))
            simpa using Real.rpow_le_rpow_of_exponent_ge (Real.exp_pos _) hle1 hexp_le
        _ ≤ ((f (r - 1, n - r + 1) / f (r, n - r)) ^ (n + 1)) ^ ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) :=
            Real.rpow_le_rpow (Real.exp_pos _).le hinv (by positivity)
    have hrpow_eq : ((f (r - 1, n - r + 1) / f (r, n - r)) ^ (n + 1)) ^
        ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) = (f (r - 1, n - r + 1) / f (r, n - r)) ^ n := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_natCast]
    rwa [hrpow_eq] at hge_exp
  have hg_lb : Real.exp (-(γ / 2)) ≤ (g (r + 1, n - r - 1) / g (r, n - r)) ^ n := by
    have h1 : Real.exp (-(γ / 2)) ≤ (g (r + 1, n - r - 1) / g (r, n - r)) ^ (n + 1) := by
      have := hN₂ n hn2 r hrn; linarith
    have hge_exp : Real.exp (-(γ / 2)) ≤
        ((g (r + 1, n - r - 1) / g (r, n - r)) ^ (n + 1)) ^ ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
      calc Real.exp (-(γ / 2))
          ≤ Real.exp (-(γ / 2)) ^ ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
            have hle1 : Real.exp (-(γ / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
            have hexp_le : (n : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ 1 :=
              (div_le_one (Nat.cast_pos.mpr (by omega))).mpr (Nat.cast_le.mpr (by omega))
            simpa using Real.rpow_le_rpow_of_exponent_ge (Real.exp_pos _) hle1 hexp_le
        _ ≤ ((g (r + 1, n - r - 1) / g (r, n - r)) ^ (n + 1)) ^ ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) :=
            Real.rpow_le_rpow (Real.exp_pos _).le h1 (by positivity)
    have hrpow_eq : ((g (r + 1, n - r - 1) / g (r, n - r)) ^ (n + 1)) ^
        ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) = (g (r + 1, n - r - 1) / g (r, n - r)) ^ n := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_natCast]
    rwa [hrpow_eq] at hge_exp
  rw [mul_pow, mul_pow]
  calc 1 + (Real.exp (γ / 2) - 1) = Real.exp (γ / 2) := by ring
    _ = Real.exp (3 * γ / 2) * (Real.exp (-(γ / 2)) * Real.exp (-(γ / 2))) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (deriv Φ ξ₀ - deriv Φ ξ₁) ^ n *
          ((f (r - 1, n - r + 1) / f (r, n - r)) ^ n *
            (g (r + 1, n - r - 1) / g (r, n - r)) ^ n) :=
        mul_le_mul hexp_lb (mul_le_mul hf_lb hg_lb (Real.exp_pos _).le (by positivity))
          (by positivity) (by positivity)

end Papers.arxiv_2609_29891
