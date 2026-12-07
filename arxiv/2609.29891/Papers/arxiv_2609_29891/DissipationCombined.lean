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

public import Papers.arxiv_2609_29891.SupercriticalDissipation

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Supercritical and Combined Uniform Dissipation Lower Bounds

This module formalizes the supercritical dissipation estimate (`dissipationSupercritical`,
Theorem 2.28) from Section 2.4.3 (`Supercriticality.tex`) and the full combined dissipation
estimate (`dissipationEstimate`, Theorem 3.1) from Section 3.1 (`MainTheorem.tex`) of Jens
Scholten, *Long Time Behaviour of the Two-Component Becker--Döring System*, `arXiv:2609.29891v2`.

## Main declarations

* `dissipationSupercritical`: uniform lower bound $D^{N,1}(c) \ge 1 / K$ for supercritical monomer
  densities $q_\infty(c_{1,0}, c_{0,1}) > e^{-\delta_3}$ with $\min(c_{1,0}, c_{0,1}) \ge \eta$,
  handling all four boundary-regime cases via $\hat{c}$, $\mathring{c}$, $\hat{c} + \mathring{c}$,
  and finite-level truncation on $\Omega_{\le M}$.
* `dissipationEstimate`: full uniform dissipation lower bound $D^{N,1}(c) \ge 1 / K$ for all
  $c \in X^+_{\rho,\sigma}$ with small tail mass and $H[c \mid \bar{c}^{z,w}] > \delta$, combining
  small-monomer, subcritical, and supercritical estimates.

## Source correspondence

* Supercritical dissipation lower bound (`dissipationSupercritical`, Theorem 2.28):
  `Supercriticality.tex`, `theorems/dissipationSupercritical.tex`,
  `proofs/dissipationSupercritical.tex`.
* Combined dissipation estimate (`dissipationEstimate`, Theorem 3.1):
  `MainTheorem.tex` line 11, `theorems/dissipationEstimate.tex`, `proofs/dissipationEstimate.tex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_29891

open scoped ENNReal

/-! ### Auxiliary Unimodality, Monotonicity, and Level-Sum Bounds -/

private lemma dnlin_mono {Q c : ℕ × ℕ → ℝ} {M N : ℕ} (hMN : M ≤ N) :
    dnlin Q M c ≤ dnlin Q N c := by
  rw [dnlin_def, dnlin_def]
  exact Finset.sum_le_sum_of_subset fun p hp ↦
    mem_omegaLe_iff.mpr (by have := mem_omegaLe_iff.mp hp; omega)

private lemma unimodal_min_le {d : ℕ × ℕ → ℝ} {n a r b : ℕ}
    (hConc : IsLogConcaveLevel d n) (hd : ∀ p ∈ Omega, 0 < d p) (hn : 1 ≤ n)
    (har : a ≤ r) (hrb : r ≤ b) (hbn : b ≤ n) :
    min (d (a, n - a)) (d (b, n - b)) ≤ d (r, n - r) := by
  have huni := hConc.unimodal_self hd hn
  rcases le_or_gt r (rMaxRight d n) with hle | hgt
  · exact (min_le_left _ _).trans (huni.1 a r har hle)
  · rcases eq_or_lt_of_le hrb with rfl | hlt
    · exact min_le_right _ _
    · exact (min_le_right _ _).trans (huni.2.1 r b hgt.le hlt hbn).le

private lemma cbar_lt_exp_of_log_rpow_lt {x δ₁ : ℝ} {n : ℕ} (hx : 0 < x) (hn : 1 ≤ n)
    (hlog : Real.log (x ^ (1 / (n : ℝ))) < -δ₁) : x < Real.exp (-δ₁ * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  rw [Real.log_rpow hx] at hlog
  have h1 : Real.log x < -δ₁ * (n : ℝ) := by
    have hmul := mul_lt_mul_of_pos_right hlog hn_pos
    have hid : 1 / (n : ℝ) * Real.log x * (n : ℝ) = Real.log x := by field_simp [hn_pos.ne']
    linarith
  exact (Real.exp_log hx).symm.trans_lt (Real.exp_lt_exp.mpr h1)

private lemma equil_fst_axis_gt {Q : ℕ × ℕ → ℝ} {qInf : ℝ → ℝ → ℝ} {z δ₁ : ℝ} {n : ℕ} (w : ℝ)
    (hQ : ∀ p ∈ Omega, 0 < Q p) (hz : 0 < z) (hn : 1 ≤ n)
    (hq_gt : Real.exp (-(3 / 4 * δ₁)) < qInf z 0)
    (habs : |(levelMax Q z 0 n) ^ (1 / (n : ℝ)) - qInf z 0| ≤
      (1 - Real.exp (-(δ₁ / 4))) * qInf z 0) :
    Real.exp (-δ₁ * (n : ℝ)) < equil Q z w (n, 0) := by
  have hmax_eq : levelMax Q z 0 n = equil Q z w (n, 0) := by
    refine le_antisymm ?_ ?_
    · rw [levelMax_def]; refine Finset.sup'_le _ _ fun p hp ↦ ?_
      have hps := mem_omegaEq_iff.mp hp
      rcases Nat.eq_zero_or_pos p.2 with hs0 | hs_pos
      · have hp_eq : p = (n, 0) := Prod.ext (by omega) hs0
        rw [hp_eq]; simp [equil_apply]
      · rw [equil_apply, zero_pow hs_pos.ne', mul_zero, zero_mul]
        simp only [equil_apply, pow_zero, mul_one]
        exact mul_nonneg (pow_nonneg hz.le n) (hQ (n, 0) (mem_Omega_iff.mpr (by omega))).le
    · rw [levelMax_def]
      have h1 : equil Q z w (n, 0) = equil Q z 0 (n, 0) := by simp [equil_apply]
      rw [h1]; exact Finset.le_sup' (equil Q z 0) (mem_omegaEq_iff.mpr (by omega))
  have h1 : Real.exp (-δ₁) < (levelMax Q z 0 n) ^ (1 / (n : ℝ)) := by
    have hlo : Real.exp (-(δ₁ / 4)) * qInf z 0 ≤ (levelMax Q z 0 n) ^ (1 / (n : ℝ)) := by
      linarith [(abs_le.mp habs).1]
    calc Real.exp (-δ₁) = Real.exp (-(δ₁ / 4)) * Real.exp (-(3 / 4 * δ₁)) := by
          rw [← Real.exp_add]; congr 1; ring
      _ < Real.exp (-(δ₁ / 4)) * qInf z 0 := mul_lt_mul_of_pos_left hq_gt (Real.exp_pos _)
      _ ≤ (levelMax Q z 0 n) ^ (1 / (n : ℝ)) := hlo
  have hpow := pow_lt_pow_left₀ h1 (Real.exp_pos _).le (by omega : n ≠ 0)
  have hL : Real.exp (-δ₁) ^ n = Real.exp (-δ₁ * (n : ℝ)) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hR : ((levelMax Q z 0 n) ^ (1 / (n : ℝ))) ^ n = equil Q z w (n, 0) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hm_pos : 0 < levelMax Q z 0 n :=
      levelMax_pos hQ (hz.trans_le (le_max_left _ _)) hn
    rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le, one_div_mul_cancel hn_pos.ne',
      Real.rpow_one, hmax_eq]
  rwa [hL, hR] at hpow

private lemma equil_snd_axis_gt {Q : ℕ × ℕ → ℝ} {qInf : ℝ → ℝ → ℝ} {w δ₁ : ℝ} {n : ℕ} (z : ℝ)
    (hQ : ∀ p ∈ Omega, 0 < Q p) (hw : 0 < w) (hn : 1 ≤ n)
    (hq_gt : Real.exp (-(3 / 4 * δ₁)) < qInf 0 w)
    (habs : |(levelMax Q 0 w n) ^ (1 / (n : ℝ)) - qInf 0 w| ≤
      (1 - Real.exp (-(δ₁ / 4))) * qInf 0 w) :
    Real.exp (-δ₁ * (n : ℝ)) < equil Q z w (0, n) := by
  have hmax_eq : levelMax Q 0 w n = equil Q z w (0, n) := by
    refine le_antisymm ?_ ?_
    · rw [levelMax_def]; refine Finset.sup'_le _ _ fun p hp ↦ ?_
      have hps := mem_omegaEq_iff.mp hp
      rcases Nat.eq_zero_or_pos p.1 with hr0 | hr_pos
      · have hp_eq : p = (0, n) := Prod.ext hr0 (by omega)
        rw [hp_eq]; simp [equil_apply]
      · rw [equil_apply, zero_pow hr_pos.ne', zero_mul, zero_mul]
        simp only [equil_apply, pow_zero, one_mul]
        exact mul_nonneg (pow_nonneg hw.le n) (hQ (0, n) (mem_Omega_iff.mpr (by omega))).le
    · rw [levelMax_def]
      have h1 : equil Q z w (0, n) = equil Q 0 w (0, n) := by simp [equil_apply]
      rw [h1]; exact Finset.le_sup' (equil Q 0 w) (mem_omegaEq_iff.mpr (by omega))
  have h1 : Real.exp (-δ₁) < (levelMax Q 0 w n) ^ (1 / (n : ℝ)) := by
    have hlo : Real.exp (-(δ₁ / 4)) * qInf 0 w ≤ (levelMax Q 0 w n) ^ (1 / (n : ℝ)) := by
      linarith [(abs_le.mp habs).1]
    calc Real.exp (-δ₁) = Real.exp (-(δ₁ / 4)) * Real.exp (-(3 / 4 * δ₁)) := by
          rw [← Real.exp_add]; congr 1; ring
      _ < Real.exp (-(δ₁ / 4)) * qInf 0 w := mul_lt_mul_of_pos_left hq_gt (Real.exp_pos _)
      _ ≤ (levelMax Q 0 w n) ^ (1 / (n : ℝ)) := hlo
  have hpow := pow_lt_pow_left₀ h1 (Real.exp_pos _).le (by omega : n ≠ 0)
  have hL : Real.exp (-δ₁) ^ n = Real.exp (-δ₁ * (n : ℝ)) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hR : ((levelMax Q 0 w n) ^ (1 / (n : ℝ))) ^ n = equil Q z w (0, n) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hm_pos : 0 < levelMax Q 0 w n :=
      levelMax_pos hQ (hw.trans_le (le_max_right _ _)) hn
    rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le, one_div_mul_cancel hn_pos.ne',
      Real.rpow_one, hmax_eq]
  rwa [hL, hR] at hpow

private lemma levelSumRatio_le_crude {Q : ℕ × ℕ → ℝ} {M n : ℕ} {z w : ℝ}
    (hQ : ∀ p ∈ Omega, 0 < Q p) (hz : 0 < z) (hw : 0 < w) (hM : 1 ≤ M) (hn2 : 2 ≤ n) (hnM : n ≤ M) :
    levelSumRatio Q z w n ≤
      (z + w) * (omegaLe M).sup' ⟨(1, 0), mem_omegaLe_iff.mpr ⟨by omega, hM⟩⟩
        (fun p ↦ max (Q (p.1 + 1, p.2) / Q p) (Q (p.1, p.2 + 1) / Q p)) := by
  let C_low := (omegaLe M).sup' ⟨(1, 0), mem_omegaLe_iff.mpr ⟨by omega, hM⟩⟩
    (fun p ↦ max (Q (p.1 + 1, p.2) / Q p) (Q (p.1, p.2 + 1) / Q p))
  let d := equil Q z w
  have hd_pos : ∀ p ∈ Omega, 0 < d p := fun p hp ↦ by
    change 0 < equil Q z w p; rw [equil_apply]; positivity [hQ p hp]
  have hden_pos : 0 < ∑ q ∈ omegaEq (n - 1), d q :=
    Finset.sum_pos (fun q hq ↦ hd_pos q (mem_Omega_iff.mpr
      (by have := mem_omegaEq_iff.mp hq; omega))) (omegaEq_nonempty _)
  rw [levelSumRatio_def, div_le_iff₀ hden_pos]
  have h1 : ∑ p ∈ omegaEq n, d p ≤
      ∑ q ∈ omegaEq (n - 1), (d (q.1 + 1, q.2) + d (q.1, q.2 + 1)) := by
    rw [sum_omegaEq, sum_omegaEq, Finset.sum_add_distrib]
    have hsplit : ∑ k ∈ Finset.range (n + 1), d (k, n - k) =
        d (0, n) + ∑ k ∈ Finset.range n, d (k + 1, n - (k + 1)) := by
      rw [Finset.sum_range_succ', Nat.sub_zero]; ring
    have h0_le : d (0, n) ≤ ∑ k ∈ Finset.range n, d (k, n - 1 - k + 1) := by
      have hmem : 0 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
      have hsing := Finset.single_le_sum (f := fun k ↦ d (k, n - 1 - k + 1))
        (fun k hk ↦ (hd_pos _ (mem_Omega_iff.mpr (by omega))).le) hmem
      rwa [Nat.sub_zero, show n - 1 + 1 = n by omega] at hsing
    have hshift : ∑ k ∈ Finset.range n, d (k + 1, n - (k + 1)) =
        ∑ k ∈ Finset.range n, d (k + 1, n - 1 - k) :=
      Finset.sum_congr rfl fun k _ ↦ by rw [show n - (k + 1) = n - 1 - k by omega]
    have hlen : n - 1 + 1 = n := by omega
    rw [hsplit, hshift, hlen]; linarith
  have h2 : ∑ q ∈ omegaEq (n - 1), (d (q.1 + 1, q.2) + d (q.1, q.2 + 1)) ≤
      (z + w) * C_low * ∑ q ∈ omegaEq (n - 1), d q := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun q hq ↦ ?_
    have hqs := mem_omegaEq_iff.mp hq
    have hq_om : q ∈ Omega := mem_Omega_iff.mpr (by omega)
    have hq_le : q ∈ omegaLe M := mem_omegaLe_iff.mpr ⟨hq_om, by omega⟩
    have hsup := Finset.le_sup' (f := fun u ↦
      max (Q (u.1 + 1, u.2) / Q u) (Q (u.1, u.2 + 1) / Q u)) hq_le
    have hR : d (q.1 + 1, q.2) = z * (Q (q.1 + 1, q.2) / Q q) * d q := by
      dsimp only [d]; rw [equil_apply, equil_apply]; simp only [pow_succ]
      field_simp [(hQ q hq_om).ne']
    have hS : d (q.1, q.2 + 1) = w * (Q (q.1, q.2 + 1) / Q q) * d q := by
      dsimp only [d]; rw [equil_apply, equil_apply]; simp only [pow_succ]
      field_simp [(hQ q hq_om).ne']
    have hR_le : d (q.1 + 1, q.2) ≤ z * C_low * d q := by
      rw [hR]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        ((le_max_left _ _).trans hsup) hz.le) (hd_pos q hq_om).le
    have hS_le : d (q.1, q.2 + 1) ≤ w * C_low * d q := by
      rw [hS]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        ((le_max_right _ _).trans hsup) hw.le) (hd_pos q hq_om).le
    linarith
  exact h1.trans h2

private lemma relEntropyOn_le_sum_V2 {Q c d : ℕ × ℕ → ℝ} {Γ : Finset (ℕ × ℕ)} {N : ℕ}
    (hQ10 : Q (1, 0) = 1) (hQ01 : Q (0, 1) = 1)
    (hc1 : 0 < c (1, 0)) (hc2 : 0 < c (0, 1))
    (hΓ_sub : Γ ⊆ omegaLe N) (hd_nn : ∀ p ∈ omegaLe N, 0 ≤ d p)
    (hdom : ∀ p ∈ Γ, 2 ≤ p.1 + p.2 → cbar Q c p ≤ d p) :
    relEntropyOn Γ c (cbar Q c) ≤
      ∑ p ∈ (omegaLe N).filter (fun q ↦ 2 ≤ q.1 + q.2), d p * psi (c p / cbar Q c p) := by
  have hpsi_mon : ∀ p ∈ Γ, ¬ (2 ≤ p.1 + p.2) → psi (c p / cbar Q c p) = 0 := by
    intro p hp hnot2
    have hp1 : 1 ≤ p.1 + p.2 := (mem_omegaLe_iff.mp (hΓ_sub hp)).1
    rcases p with ⟨r, s⟩
    rcases (by omega : r = 1 ∧ s = 0 ∨ r = 0 ∧ s = 1) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [show c (1, 0) / cbar Q c (1, 0) = 1 by
        rw [cbar_apply, pow_one, pow_zero, mul_one, hQ10, mul_one, div_self hc1.ne'], psi_one]
    · rw [show c (0, 1) / cbar Q c (0, 1) = 1 by
        rw [cbar_apply, pow_zero, one_mul, pow_one, hQ01, mul_one, div_self hc2.ne'], psi_one]
  rw [relEntropyOn_def]
  have h1 : ∑ p ∈ Γ, cbar Q c p * psi (c p / cbar Q c p) ≤
      ∑ p ∈ Γ.filter (fun q ↦ 2 ≤ q.1 + q.2), d p * psi (c p / cbar Q c p) := by
    have hfilt : ∑ p ∈ Γ, cbar Q c p * psi (c p / cbar Q c p) =
        ∑ p ∈ Γ.filter (fun q ↦ 2 ≤ q.1 + q.2), cbar Q c p * psi (c p / cbar Q c p) := by
      symm; rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun p hp ↦ ?_
      split_ifs with h2
      · rfl
      · rw [hpsi_mon p hp h2, mul_zero]
    rw [hfilt]; refine Finset.sum_le_sum fun p hp ↦ ?_
    rcases Finset.mem_filter.mp hp with ⟨hpΓ, hp2⟩
    exact mul_le_mul_of_nonneg_right (hdom p hpΓ hp2) (psi_nonneg _)
  exact h1.trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset_filter _ hΓ_sub) fun p hp _ ↦
      mul_nonneg (hd_nn p (Finset.mem_filter.mp hp).1) (psi_nonneg _))

private lemma cutoff_ratio_le_two {ε : ℝ} (hε : 0 ≤ ε) (d : ℕ) :
    Real.exp (-ε) * ((d + 2 : ℕ) : ℝ) / ((d + 1 : ℕ) : ℝ) ≤ 2 := by
  have hd_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
  have h2 : ((d + 2 : ℕ) : ℝ) / ((d + 1 : ℕ) : ℝ) ≤ 2 := by
    rw [div_le_iff₀ hd_pos]; push_cast; linarith
  have hexp : Real.exp (-ε) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  rw [mul_div_assoc]; nlinarith [Real.exp_pos (-ε)]

/-! ### Theorem 2.28: Supercritical Dissipation Estimate (`dissipationSupercritical`) -/

/-- **Theorem 2.28 (`dissipationSupercritical`)**: Under root bounds, monomer normalization
$Q_{1,0} = Q_{0,1} = 1$, combinatorial boundary bounds, uniform level-maximum ratio convergence
`HasLevelMaxRatioLimit Q qInf`, and level log-concavity for $n \ge L$, there exist $K > 0$,
$\delta_2 > 0$, $\delta_3 > 0$, and $M \in \mathbb{N}$ such that every $c \in X^+_{\rho,\sigma}$
with $q_\infty(c_{1,0}, c_{0,1}) > e^{-\delta_3}$, $\min(c_{1,0}, c_{0,1}) \ge \eta$,
$\mathrm{tailMass}_{N+1}(c) \le \delta_2$, and $H[c \mid \bar{c}^{z,w}] > \delta$ satisfies
$D^{N,1}(c) \ge 1 / K$ for all $N \ge M$. -/
theorem dissipationSupercritical {Q : ℕ × ℕ → ℝ} {qInf : ℝ → ℝ → ℝ} {L : ℕ}
    {lam mu ρ σ z w η δ : ℝ}
    (hRoot : HasRootBounds Q) (hQ10 : Q (1, 0) = 1) (hQ01 : Q (0, 1) = 1)
    (hComb : HasBoundaryCombBounds Q lam mu) (hq : HasLevelMaxRatioLimit Q qInf)
    (hL : 1 ≤ L) (hConc : ∀ n ≥ L, IsLogConcaveLevel Q n)
    (hρ : 0 < ρ) (hσ : 0 < σ) (hLim : IsSteadyStateLimit Q ρ σ z w)
    (hη : 0 < η) (hδ : 0 < δ) :
    ∃ K > 0, ∃ δ₂ > 0, ∃ δ₃ > 0, ∃ M : ℕ, ∀ (N : ℕ) (c : ℕ × ℕ → ℝ),
      M ≤ N → InXPlusMass ρ σ c → Real.exp (-δ₃) < qInf (c (1, 0)) (c (0, 1)) →
      η ≤ min (c (1, 0)) (c (0, 1)) → tailMass (N + 1) c ≤ δ₂ →
      δ < relEntropy c (equil Q z w) → ENNReal.ofReal (1 / K) ≤ dnlin Q N c := by
  have hQ := (hasRootBounds_def.mp hRoot).1
  obtain ⟨q₁, _, hq₁, _, _, hq₁_le⟩ := hRoot.exists_geom_bounds
  obtain ⟨M₁, hM₁, δ₁, hδ₁, δ₂, hδ₂, hSemicont⟩ :=
    relativeEntropySemicontinuity_le hRoot hρ hσ hLim (ε := δ / 2) (by positivity)
  obtain ⟨M₂, hM₂, g, hg, hApp1, hApp2⟩ :=
    supercritIsApplicable hRoot hL hConc hq hComb hη hδ₁ hρ hσ
  obtain ⟨M₃, hM₃⟩ := maxcbarLimit hRoot hq hη (by positivity : 0 < ρ + σ)
    (ε := 1 - Real.exp (-(δ₁ / 4))) (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))
  let M := max (max M₁ M₂) M₃
  have hM1 : 1 ≤ M := by omega
  have hLM : L ≤ M := by omega
  obtain ⟨C_hat, hChat_pos, hMN_hat⟩ := constructionMNEstimate ρ σ δ₁ hQ hM1
    (fun n hn ↦ hConc n (by omega)) (ε := δ₁ / 4) (by positivity) (by linarith) hg
  obtain ⟨C_circ, hCcirc_pos, hMN_circ⟩ := constructionMNEstimateCirc ρ σ δ₁ hQ hM1
    (fun n hn ↦ hConc n (by omega)) (ε := δ₁ / 4) (by positivity) (by linarith) hg
  let C_low := (omegaLe M).sup' ⟨(1, 0), mem_omegaLe_iff.mpr ⟨by omega, hM1⟩⟩
    (fun p ↦ max (Q (p.1 + 1, p.2) / Q p) (Q (p.1, p.2 + 1) / Q p))
  let B₄ := max 1 ((ρ + σ) * C_low)
  let C_case4 := ((M + 1 : ℕ) : ℝ) * B₄ ^ M
  have hB4_ge1 : 1 ≤ B₄ := le_max_left _ _
  have hC4_pos : 0 < C_case4 := mul_pos (by positivity) (pow_pos (by linarith) M)
  let L_w := psiLogWeight (max 1 (ρ + σ) / min 1 (η * q₁))
  let C_mn := mnEstimatesConst Q M defaultLowEr
  let C_tot1 := 4 * (C_mn * C_hat) ^ 2 * max C_low (2 / η) * L_w
  let C_tot2 := 4 * (C_mn * C_circ) ^ 2 * max C_low (2 / η) * L_w
  let C_tot4 := 4 * (C_mn * C_case4) ^ 2 * max C_low (0 / η) * L_w
  have hCmn_pos : 0 < C_mn :=
    (MNEstimates_with_const hM1 hQ (fun n hn ↦ hConc n (by omega))
      (fun m hm2 _ ↦ defaultLowEr_bdry m hm2) (fun p hr hs _ ↦ defaultLowEr_interior hr hs)).1
  have hLw_pos : 0 < L_w := psiLogWeight_pos (div_pos (lt_of_lt_of_le one_pos (le_max_left _ _))
    (lt_min one_pos (mul_pos hη hq₁)))
  have hC1_pos : 0 < C_tot1 := mul_pos (mul_pos (mul_pos (by norm_num)
    (sq_pos_of_pos (mul_pos hCmn_pos hChat_pos))) ((by positivity : 0 < 2 / η).trans_le
      (le_max_right _ _))) hLw_pos
  have hC2_pos : 0 < C_tot2 := mul_pos (mul_pos (mul_pos (by norm_num)
    (sq_pos_of_pos (mul_pos hCmn_pos hCcirc_pos))) ((by positivity : 0 < 2 / η).trans_le
      (le_max_right _ _))) hLw_pos
  let C_tot := max (C_tot1 + C_tot2) C_tot4
  have hCtot_pos : 0 < C_tot := (add_pos hC1_pos hC2_pos).trans_le (le_max_left _ _)
  refine ⟨2 * C_tot / δ, by positivity, δ₂, hδ₂, δ₁ / 2, by positivity, M,
    fun N c hMN hcMass hq_gt hmin htail hH ↦ ?_⟩
  have hc1_ge : η ≤ c (1, 0) := hmin.trans (min_le_left _ _)
  have hc2_ge : η ≤ c (0, 1) := hmin.trans (min_le_right _ _)
  have hc1_pos : 0 < c (1, 0) := hη.trans_le hc1_ge
  have hc2_pos : 0 < c (0, 1) := hη.trans_le hc2_ge
  have hc1_le : c (1, 0) ≤ ρ := hcMass.2.1 ▸ monomer_fst_le_typeIMass hcMass.1
  have hc2_le : c (0, 1) ≤ σ := hcMass.2.2 ▸ monomer_snd_le_typeIIMass hcMass.1
  have hcb_pos : ∀ p ∈ Omega, 0 < equil Q (c (1, 0)) (c (0, 1)) p := fun p hp ↦ by
    rw [equil_apply]; exact mul_pos (mul_pos (pow_pos hc1_pos _) (pow_pos hc2_pos _)) (hQ p hp)
  obtain ⟨_, _, hH_semi⟩ := hSemicont N c hcMass hc1_pos hc2_pos htail
  let Γ := semicontGamma Q c M₁ N δ₁
  have hH_ge : δ / 2 ≤ relEntropyOn Γ c (cbar Q c) := by linarith
  have hΓ_sub : Γ ⊆ omegaLe N := fun p hp ↦ by
    rcases mem_semicontGamma_iff.mp hp with ⟨hp_om, hleM | ⟨hleN, _⟩⟩
    · exact mem_omegaLe_iff.mpr ⟨hp_om, by omega⟩
    · exact mem_omegaLe_iff.mpr ⟨hp_om, hleN⟩
  have hΓ_lt : ∀ p ∈ Γ, M < p.1 + p.2 →
      equil Q (c (1, 0)) (c (0, 1)) p < Real.exp (-δ₁ * ((p.1 + p.2 : ℕ) : ℝ)) := fun p hp hgt ↦ by
    rcases mem_semicontGamma_iff.mp hp with ⟨hp_om, hleM | ⟨_, hlog⟩⟩
    · omega
    · have hcb_eq : cbar Q c p = equil Q (c (1, 0)) (c (0, 1)) p := by
        simp [cbar_apply, equil_apply]
      rw [← hcb_eq]
      exact cbar_lt_exp_of_log_rpow_lt (hcb_eq ▸ hcb_pos p hp_om) (mem_Omega_iff.mp hp_om) hlog
  have hChat_est : qInf 0 (c (0, 1)) ≤ Real.exp (-(3 / 4 * δ₁)) →
      ENNReal.ofReal (∑ p ∈ (omegaLe N).filter (fun q ↦ 2 ≤ q.1 + q.2),
        chat Q (c (1, 0)) (c (0, 1)) δ₁ M p * psi (c p / cbar Q c p)) ≤
      ENNReal.ofReal C_tot1 * dnlin Q N c := by
    intro hq0_le
    obtain ⟨hSup, hGro, hSma, hWid⟩ := hApp1 c hcMass hmin hq_gt.le hq0_le
    have hSupM : ∀ n ≥ M, HasSuperThreshold (equil Q (c (1, 0)) (c (0, 1))) δ₁ n :=
      fun n hn ↦ hSup n (by omega)
    have hGroM : ∀ n > M, 0 < rStarLower (equil Q (c (1, 0)) (c (0, 1))) δ₁ n →
        Real.exp (-δ₁) ≤ equil Q (c (1, 0)) (c (0, 1))
            (rStarLower (equil Q (c (1, 0)) (c (0, 1))) δ₁ n,
              n - rStarLower (equil Q (c (1, 0)) (c (0, 1))) δ₁ n) /
          equil Q (c (1, 0)) (c (0, 1))
            (rStarLower (equil Q (c (1, 0)) (c (0, 1))) δ₁ n - 1,
              n - rStarLower (equil Q (c (1, 0)) (c (0, 1))) δ₁ n) :=
      fun n hn hr ↦ hGro n (by omega) hr
    have hSmaM : ∀ n ≥ M,
        equil Q (c (1, 0)) (c (0, 1))
            (rStarLower (equil Q (c (1, 0)) (c (0, 1))) δ₁ n,
              n - rStarLower (equil Q (c (1, 0)) (c (0, 1))) δ₁ n + 1) /
          equil Q (c (1, 0)) (c (0, 1))
            (rStarLower (equil Q (c (1, 0)) (c (0, 1))) δ₁ n,
              n - rStarLower (equil Q (c (1, 0)) (c (0, 1))) δ₁ n) ≤
            Real.exp (-(δ₁ / 4)) := fun n hn ↦ hSma n (by omega)
    have hWidM : ∀ n ≥ M, (g n : ℤ) ≤
        (rMaxRight (equil Q (c (1, 0)) (c (0, 1))) n : ℤ) -
          (rStarLower (equil Q (c (1, 0)) (c (0, 1))) δ₁ n : ℤ) := fun n hn ↦ hWid n (by omega)
    obtain ⟨hpos, hLC, _, hLe, _, _, _⟩ := constructionIsConcave hQ hc1_pos hc2_pos hM1
      (fun n hn ↦ hConc n (by omega)) hSupM hGroM
    let Qhat : ℕ × ℕ → ℝ := fun p ↦
      chat Q (c (1, 0)) (c (0, 1)) δ₁ M p / (c (1, 0) ^ p.1 * c (0, 1) ^ p.2)
    have heq_hat : equil Qhat (c (1, 0)) (c (0, 1)) = chat Q (c (1, 0)) (c (0, 1)) δ₁ M := by
      ext p; rw [equil_apply]; dsimp [Qhat]
      exact mul_div_cancel₀ _ (mul_pos (pow_pos hc1_pos _) (pow_pos hc2_pos _)).ne'
    have hratio_hat : ∀ n, levelSumRatio Qhat (c (1, 0)) (c (0, 1)) n =
        levelSumRatio (chat Q (c (1, 0)) (c (0, 1)) δ₁ M) 1 1 n := fun n ↦ by
      rw [levelSumRatio_def, levelSumRatio_def, heq_hat]
      simp only [equil_apply, one_pow, one_mul]
    have hbr := ofReal_sum_weighted_psi_le_dnlin (Q := Q) (Q' := Qhat) (L' := M) (N := N)
      (C_m := 2) (C_sum := C_hat) hQ hQ10 hQ01 hq₁ (fun p hp ↦ (hq₁_le p hp).1)
      (fun p hp ↦ div_pos (hpos p hp) (mul_pos (pow_pos hc1_pos _) (pow_pos hc2_pos _))) hM1
      (fun n hn ↦ (isLogConcaveLevel_equil_iff hc1_pos hc2_pos).mp (heq_hat.symm ▸ hLC n hn))
      (fun p hp ↦ by
        dsimp [Qhat]; rw [chat_of_le Q _ _ δ₁ (mem_omegaLe_iff.mp hp).2, equil_apply]
        exact mul_div_cancel_left₀ _ (mul_pos (pow_pos hc1_pos _) (pow_pos hc2_pos _)).ne')
      (fun p hp ↦ (div_le_iff₀ (mul_pos (pow_pos hc1_pos _) (pow_pos hc2_pos _))).mpr
        (by rw [mul_comm, ← equil_apply]; exact hLe p hp))
      hη hcMass hmin (by norm_num) hChat_pos.le
      (fun n hnM _ ↦ by
        rw [hratio_hat n, show n = n - 1 + 1 by omega]
        exact (constructionmnBound hQ hc1_pos hc2_pos hM1 (fun k hk ↦ hConc k (by omega))
          hSupM hGroM (by linarith) hSmaM (n := n - 1) (by omega)).trans
          (cutoff_ratio_le_two (by positivity) _))
      (fun p hp ↦ by
        simpa only [hratio_hat] using hMN_hat (c (1, 0)) (c (0, 1)) hc1_pos hc2_pos hc1_le hc2_le
          hSupM hGroM hSmaM hWidM N (mem_Omega_of_mem_omegaLe hp))
    simpa only [heq_hat] using hbr
  have hCcirc_est : qInf (c (1, 0)) 0 ≤ Real.exp (-(3 / 4 * δ₁)) →
      ENNReal.ofReal (∑ p ∈ (omegaLe N).filter (fun q ↦ 2 ≤ q.1 + q.2),
        ccirc Q (c (1, 0)) (c (0, 1)) δ₁ M p * psi (c p / cbar Q c p)) ≤
      ENNReal.ofReal C_tot2 * dnlin Q N c := by
    intro hq0_le
    obtain ⟨hSup, hGro, hSma, hWid⟩ := hApp2 c hcMass hmin hq_gt.le hq0_le
    have hSupM : ∀ n ≥ M, HasSuperThreshold (equil Q (c (1, 0)) (c (0, 1))) δ₁ n :=
      fun n hn ↦ hSup n (by omega)
    have hGroM : ∀ n > M, 0 < sStarLower (equil Q (c (1, 0)) (c (0, 1))) δ₁ n →
        Real.exp (-δ₁) ≤ equil Q (c (1, 0)) (c (0, 1))
            (n - sStarLower (equil Q (c (1, 0)) (c (0, 1))) δ₁ n,
              sStarLower (equil Q (c (1, 0)) (c (0, 1))) δ₁ n) /
          equil Q (c (1, 0)) (c (0, 1))
            (n - sStarLower (equil Q (c (1, 0)) (c (0, 1))) δ₁ n,
              sStarLower (equil Q (c (1, 0)) (c (0, 1))) δ₁ n - 1) :=
      fun n hn hs ↦ hGro n (by omega) hs
    have hSmaM : ∀ n ≥ M,
        equil Q (c (1, 0)) (c (0, 1))
            (n - sStarLower (equil Q (c (1, 0)) (c (0, 1))) δ₁ n + 1,
              sStarLower (equil Q (c (1, 0)) (c (0, 1))) δ₁ n) /
          equil Q (c (1, 0)) (c (0, 1))
            (n - sStarLower (equil Q (c (1, 0)) (c (0, 1))) δ₁ n,
              sStarLower (equil Q (c (1, 0)) (c (0, 1))) δ₁ n) ≤
            Real.exp (-(δ₁ / 4)) := fun n hn ↦ hSma n (by omega)
    have hWidM : ∀ n ≥ M, (g n : ℤ) ≤
        (sMaxRight (equil Q (c (1, 0)) (c (0, 1))) n : ℤ) -
          (sStarLower (equil Q (c (1, 0)) (c (0, 1))) δ₁ n : ℤ) := fun n hn ↦ hWid n (by omega)
    obtain ⟨hpos, hLC, _, hLe, _, _, _⟩ := constructionIsConcaveCirc hQ hc1_pos hc2_pos hM1
      (fun n hn ↦ hConc n (by omega)) hSupM hGroM
    let Qcirc : ℕ × ℕ → ℝ := fun p ↦
      ccirc Q (c (1, 0)) (c (0, 1)) δ₁ M p / (c (1, 0) ^ p.1 * c (0, 1) ^ p.2)
    have heq_circ : equil Qcirc (c (1, 0)) (c (0, 1)) = ccirc Q (c (1, 0)) (c (0, 1)) δ₁ M := by
      ext p; rw [equil_apply]; dsimp [Qcirc]
      exact mul_div_cancel₀ _ (mul_pos (pow_pos hc1_pos _) (pow_pos hc2_pos _)).ne'
    have hratio_circ : ∀ n, levelSumRatio Qcirc (c (1, 0)) (c (0, 1)) n =
        levelSumRatio (ccirc Q (c (1, 0)) (c (0, 1)) δ₁ M) 1 1 n := fun n ↦ by
      rw [levelSumRatio_def, levelSumRatio_def, heq_circ]
      simp only [equil_apply, one_pow, one_mul]
    have hbr := ofReal_sum_weighted_psi_le_dnlin (Q := Q) (Q' := Qcirc) (L' := M) (N := N)
      (C_m := 2) (C_sum := C_circ) hQ hQ10 hQ01 hq₁ (fun p hp ↦ (hq₁_le p hp).1)
      (fun p hp ↦ div_pos (hpos p hp) (mul_pos (pow_pos hc1_pos _) (pow_pos hc2_pos _))) hM1
      (fun n hn ↦ (isLogConcaveLevel_equil_iff hc1_pos hc2_pos).mp (heq_circ.symm ▸ hLC n hn))
      (fun p hp ↦ by
        dsimp [Qcirc]; rw [ccirc_of_le Q _ _ δ₁ (mem_omegaLe_iff.mp hp).2, equil_apply]
        exact mul_div_cancel_left₀ _ (mul_pos (pow_pos hc1_pos _) (pow_pos hc2_pos _)).ne')
      (fun p hp ↦ (div_le_iff₀ (mul_pos (pow_pos hc1_pos _) (pow_pos hc2_pos _))).mpr
        (by rw [mul_comm, ← equil_apply]; exact hLe p hp))
      hη hcMass hmin (by norm_num) hCcirc_pos.le
      (fun n hnM _ ↦ by
        rw [hratio_circ n, show n = n - 1 + 1 by omega]
        exact (constructionmnBoundCirc hQ hc1_pos hc2_pos hM1 (fun k hk ↦ hConc k (by omega))
          hSupM hGroM (by linarith) hSmaM (n := n - 1) (by omega)).trans
          (cutoff_ratio_le_two (by positivity) _))
      (fun p hp ↦ by
        simpa only [hratio_circ] using hMN_circ (c (1, 0)) (c (0, 1)) hc1_pos hc2_pos hc1_le hc2_le
          hSupM hGroM hSmaM hWidM N (mem_Omega_of_mem_omegaLe hp))
    simpa only [heq_circ] using hbr
  have hmain : ENNReal.ofReal (δ / 2) ≤ ENNReal.ofReal C_tot * dnlin Q N c := by
    rcases le_or_gt (qInf 0 (c (0, 1))) (Real.exp (-(3 / 4 * δ₁))) with h0_le | h0_gt
    · rcases le_or_gt (qInf (c (1, 0)) 0) (Real.exp (-(3 / 4 * δ₁))) with h1_le | h1_gt
      · -- Case 3: both boundary axes subcritical; bound cbar ≤ chat + ccirc on Γ
        obtain ⟨hSup1, hGro1, _, _⟩ := hApp1 c hcMass hmin hq_gt.le h0_le
        obtain ⟨hSup2, hGro2, _, _⟩ := hApp2 c hcMass hmin hq_gt.le h1_le
        obtain ⟨hpos1, _, _, _, hEq1, _, _⟩ := constructionIsConcave hQ hc1_pos hc2_pos hM1
          (fun n hn ↦ hConc n (by omega)) (fun n hn ↦ hSup1 n (by omega))
          (fun n hn hr ↦ hGro1 n (by omega) hr)
        obtain ⟨hpos2, _, _, _, hEq2, _, _⟩ := constructionIsConcaveCirc hQ hc1_pos hc2_pos hM1
          (fun n hn ↦ hConc n (by omega)) (fun n hn ↦ hSup2 n (by omega))
          (fun n hn hs ↦ hGro2 n (by omega) hs)
        have hdom : ∀ p ∈ Γ, 2 ≤ p.1 + p.2 →
            cbar Q c p ≤ chat Q (c (1, 0)) (c (0, 1)) δ₁ M p +
              ccirc Q (c (1, 0)) (c (0, 1)) δ₁ M p := fun p hp _ ↦ by
          have hp_om := (mem_semicontGamma_iff.mp hp).1
          have h1_pos := hpos1 p hp_om; have h2_pos := hpos2 p hp_om
          have hcb_eq : cbar Q c p = equil Q (c (1, 0)) (c (0, 1)) p := by
            simp [cbar_apply, equil_apply]
          by_cases hleM : p.1 + p.2 ≤ M
          · rw [hEq1 p (Or.inl hleM), hcb_eq]; linarith
          · have hgtM : M < p.1 + p.2 := not_le.mp hleM
            have hlt := hΓ_lt p hp hgtM
            let n := p.1 + p.2
            by_cases hr_lt : p.1 < rStarLower (equil Q (c (1, 0)) (c (0, 1))) δ₁ n
            · rw [hEq1 p (Or.inr hr_lt), hcb_eq]; linarith
            · have hs_lt : p.2 < sStarLower (equil Q (c (1, 0)) (c (0, 1))) δ₁ n := by
                rw [sStarLower_eq_sub_rStarUpper]
                have hsup_n := hSup1 n (by omega)
                obtain ⟨_, hlo_ge, _⟩ := rStarLower_spec hsup_n
                obtain ⟨hhi_le, hhi_ge, _⟩ := rStarUpper_spec hsup_n
                by_contra hnot
                have hle_u : p.1 ≤ rStarUpper (equil Q (c (1, 0)) (c (0, 1))) δ₁ n := by omega
                have hmin_le := unimodal_min_le ((isLogConcaveLevel_equil_iff hc1_pos hc2_pos).mpr
                  (hConc n (by omega))) hcb_pos (by omega) (not_lt.mp hr_lt) hle_u hhi_le
                have hp_eq : (p.1, n - p.1) = p := Prod.ext rfl (by omega)
                rw [hp_eq] at hmin_le; linarith [le_min hlo_ge hhi_ge]
              rw [hEq2 p (Or.inr hs_lt), hcb_eq]; linarith
        have hsum_le := hH_ge.trans (relEntropyOn_le_sum_V2 hQ10 hQ01 hc1_pos hc2_pos hΓ_sub
          (fun p hp ↦ add_nonneg (hpos1 p (mem_Omega_of_mem_omegaLe hp)).le
            (hpos2 p (mem_Omega_of_mem_omegaLe hp)).le) hdom)
        have hsum_split : ∑ p ∈ (omegaLe N).filter (fun q ↦ 2 ≤ q.1 + q.2),
              (chat Q (c (1, 0)) (c (0, 1)) δ₁ M p + ccirc Q (c (1, 0)) (c (0, 1)) δ₁ M p) *
                psi (c p / cbar Q c p) =
            (∑ p ∈ (omegaLe N).filter (fun q ↦ 2 ≤ q.1 + q.2),
                chat Q (c (1, 0)) (c (0, 1)) δ₁ M p * psi (c p / cbar Q c p)) +
            (∑ p ∈ (omegaLe N).filter (fun q ↦ 2 ≤ q.1 + q.2),
                ccirc Q (c (1, 0)) (c (0, 1)) δ₁ M p * psi (c p / cbar Q c p)) := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        have hnn1 : 0 ≤ ∑ p ∈ (omegaLe N).filter (fun q ↦ 2 ≤ q.1 + q.2),
            chat Q (c (1, 0)) (c (0, 1)) δ₁ M p * psi (c p / cbar Q c p) :=
          Finset.sum_nonneg fun p hp ↦ mul_nonneg
            (hpos1 p (mem_Omega_of_mem_omegaLe (Finset.mem_filter.mp hp).1)).le (psi_nonneg _)
        have hnn2 : 0 ≤ ∑ p ∈ (omegaLe N).filter (fun q ↦ 2 ≤ q.1 + q.2),
            ccirc Q (c (1, 0)) (c (0, 1)) δ₁ M p * psi (c p / cbar Q c p) :=
          Finset.sum_nonneg fun p hp ↦ mul_nonneg
            (hpos2 p (mem_Omega_of_mem_omegaLe (Finset.mem_filter.mp hp).1)).le (psi_nonneg _)
        rw [hsum_split] at hsum_le
        calc ENNReal.ofReal (δ / 2)
            ≤ ENNReal.ofReal ((∑ p ∈ (omegaLe N).filter (fun q ↦ 2 ≤ q.1 + q.2),
                  chat Q (c (1, 0)) (c (0, 1)) δ₁ M p * psi (c p / cbar Q c p)) +
                (∑ p ∈ (omegaLe N).filter (fun q ↦ 2 ≤ q.1 + q.2),
                  ccirc Q (c (1, 0)) (c (0, 1)) δ₁ M p * psi (c p / cbar Q c p))) :=
              ENNReal.ofReal_le_ofReal hsum_le
          _ = ENNReal.ofReal _ + ENNReal.ofReal _ := ENNReal.ofReal_add hnn1 hnn2
          _ ≤ ENNReal.ofReal C_tot1 * dnlin Q N c + ENNReal.ofReal C_tot2 * dnlin Q N c :=
              add_le_add (hChat_est h0_le) (hCcirc_est h1_le)
          _ = ENNReal.ofReal (C_tot1 + C_tot2) * dnlin Q N c := by
              rw [← add_mul, ENNReal.ofReal_add hC1_pos.le hC2_pos.le]
          _ ≤ ENNReal.ofReal C_tot * dnlin Q N c :=
              mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _
      · -- Case 1: only (0, n) axis subcritical; cbar = chat on Γ
        obtain ⟨hSup1, hGro1, _, _⟩ := hApp1 c hcMass hmin hq_gt.le h0_le
        obtain ⟨hpos1, _, _, _, hEq1, _, _⟩ := constructionIsConcave hQ hc1_pos hc2_pos hM1
          (fun n hn ↦ hConc n (by omega)) (fun n hn ↦ hSup1 n (by omega))
          (fun n hn hr ↦ hGro1 n (by omega) hr)
        have hdom : ∀ p ∈ Γ, 2 ≤ p.1 + p.2 →
            cbar Q c p ≤ chat Q (c (1, 0)) (c (0, 1)) δ₁ M p := fun p hp _ ↦ by
          have hcb_eq : cbar Q c p = equil Q (c (1, 0)) (c (0, 1)) p := by
            simp [cbar_apply, equil_apply]
          by_cases hleM : p.1 + p.2 ≤ M
          · rw [hEq1 p (Or.inl hleM), hcb_eq]
          · have hgtM : M < p.1 + p.2 := not_le.mp hleM
            have hlt := hΓ_lt p hp hgtM
            let n := p.1 + p.2
            have hr_lt : p.1 < rStarLower (equil Q (c (1, 0)) (c (0, 1))) δ₁ n := by
              by_contra hnot
              obtain ⟨_, hlo_ge, _⟩ := rStarLower_spec (hSup1 n (by omega))
              have hax := equil_fst_axis_gt (c (0, 1)) hQ hc1_pos (by omega) h1_gt
                (hM₃ n (by omega) (c (1, 0)) 0 hc1_pos.le le_rfl (hc1_ge.trans (le_max_left _ _))
                  (max_le (by linarith) (by positivity)))
              have hmin_le := unimodal_min_le ((isLogConcaveLevel_equil_iff hc1_pos hc2_pos).mpr
                (hConc n (by omega))) hcb_pos (by omega) (not_lt.mp hnot)
                (by omega : p.1 ≤ n) le_rfl
              rw [Nat.sub_self, show (p.1, n - p.1) = p from Prod.ext rfl (by omega)] at hmin_le
              linarith [le_min hlo_ge hax.le]
            rw [hEq1 p (Or.inr hr_lt), hcb_eq]
        have hsum_le := hH_ge.trans (relEntropyOn_le_sum_V2 hQ10 hQ01 hc1_pos hc2_pos hΓ_sub
          (fun p hp ↦ (hpos1 p (mem_Omega_of_mem_omegaLe hp)).le) hdom)
        exact ((ENNReal.ofReal_le_ofReal hsum_le).trans (hChat_est h0_le)).trans
          (mul_le_mul_left (ENNReal.ofReal_le_ofReal
            ((le_add_of_nonneg_right hC2_pos.le).trans (le_max_left _ _))) _)
    · rcases le_or_gt (qInf (c (1, 0)) 0) (Real.exp (-(3 / 4 * δ₁))) with h1_le | h1_gt
      · -- Case 2: only (n, 0) axis subcritical; cbar = ccirc on Γ
        obtain ⟨hSup2, hGro2, _, _⟩ := hApp2 c hcMass hmin hq_gt.le h1_le
        obtain ⟨hpos2, _, _, _, hEq2, _, _⟩ := constructionIsConcaveCirc hQ hc1_pos hc2_pos hM1
          (fun n hn ↦ hConc n (by omega)) (fun n hn ↦ hSup2 n (by omega))
          (fun n hn hs ↦ hGro2 n (by omega) hs)
        have hdom : ∀ p ∈ Γ, 2 ≤ p.1 + p.2 →
            cbar Q c p ≤ ccirc Q (c (1, 0)) (c (0, 1)) δ₁ M p := fun p hp _ ↦ by
          have hcb_eq : cbar Q c p = equil Q (c (1, 0)) (c (0, 1)) p := by
            simp [cbar_apply, equil_apply]
          by_cases hleM : p.1 + p.2 ≤ M
          · rw [hEq2 p (Or.inl hleM), hcb_eq]
          · have hgtM : M < p.1 + p.2 := not_le.mp hleM
            have hlt := hΓ_lt p hp hgtM
            let n := p.1 + p.2
            have hs_lt : p.2 < sStarLower (equil Q (c (1, 0)) (c (0, 1))) δ₁ n := by
              rw [sStarLower_eq_sub_rStarUpper]
              obtain ⟨hhi_le, hhi_ge, _⟩ := rStarUpper_spec (hSup2 n (by omega))
              by_contra hnot
              have hax := equil_snd_axis_gt (c (1, 0)) hQ hc2_pos (by omega) h0_gt
                (hM₃ n (by omega) 0 (c (0, 1)) le_rfl hc2_pos.le (hc2_ge.trans (le_max_right _ _))
                  (max_le (by positivity) (by linarith)))
              have hmin_le := unimodal_min_le ((isLogConcaveLevel_equil_iff hc1_pos hc2_pos).mpr
                (hConc n (by omega))) hcb_pos (by omega) (Nat.zero_le p.1) (by omega) hhi_le
              rw [Nat.sub_zero, show (p.1, n - p.1) = p from Prod.ext rfl (by omega)] at hmin_le
              linarith [le_min hax.le hhi_ge]
            rw [hEq2 p (Or.inr hs_lt), hcb_eq]
        have hsum_le := hH_ge.trans (relEntropyOn_le_sum_V2 hQ10 hQ01 hc1_pos hc2_pos hΓ_sub
          (fun p hp ↦ (hpos2 p (mem_Omega_of_mem_omegaLe hp)).le) hdom)
        exact ((ENNReal.ofReal_le_ofReal hsum_le).trans (hCcirc_est h1_le)).trans
          (mul_le_mul_left (ENNReal.ofReal_le_ofReal
            ((le_add_of_nonneg_left hC1_pos.le).trans (le_max_left _ _))) _)
      · -- Case 4: both axes supercritical; Γ ⊆ omegaLe M
        have hΓ_M : Γ ⊆ omegaLe M := fun p hp ↦ by
          have hp_om := (mem_semicontGamma_iff.mp hp).1
          by_contra hnot
          have hgtM : M < p.1 + p.2 := by
            have : ¬ (1 ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ M) := by rwa [mem_omegaLe_iff] at hnot
            have := mem_Omega_iff.mp hp_om; omega
          let n := p.1 + p.2
          have hlt := hΓ_lt p hp hgtM
          have hax1 := equil_fst_axis_gt (c (0, 1)) hQ hc1_pos (by omega) h1_gt
            (hM₃ n (by omega) (c (1, 0)) 0 hc1_pos.le le_rfl (hc1_ge.trans (le_max_left _ _))
              (max_le (by linarith) (by positivity)))
          have hax2 := equil_snd_axis_gt (c (1, 0)) hQ hc2_pos (by omega) h0_gt
            (hM₃ n (by omega) 0 (c (0, 1)) le_rfl hc2_pos.le (hc2_ge.trans (le_max_right _ _))
              (max_le (by positivity) (by linarith)))
          have hmin_le := unimodal_min_le ((isLogConcaveLevel_equil_iff hc1_pos hc2_pos).mpr
            (hConc n (by omega))) hcb_pos (by omega) (Nat.zero_le p.1) (by omega : p.1 ≤ n) le_rfl
          rw [Nat.sub_zero, Nat.sub_self,
            show (p.1, n - p.1) = p from Prod.ext rfl (by omega)] at hmin_le
          linarith [le_min hax2.le hax1.le]
        have hsum_le := hH_ge.trans (relEntropyOn_le_sum_V2 hQ10 hQ01 hc1_pos hc2_pos hΓ_M
          (fun p hp ↦ (hcb_pos p (mem_Omega_of_mem_omegaLe hp)).le)
          (fun p _ _ ↦ by simp [cbar_apply, equil_apply]))
        have hm_crude : ∀ n, 2 ≤ n → n ≤ M →
            levelSumRatio Q (c (1, 0)) (c (0, 1)) n ≤ B₄ := fun n hn2 hnM ↦ by
          have h1 := levelSumRatio_le_crude hQ hc1_pos hc2_pos hM1 hn2 hnM
          have hC_nn : 0 ≤ C_low := ((div_pos (hQ (2, 0) (mem_Omega_iff.mpr (by omega)))
            (hQ (1, 0) one_zero_mem_Omega)).le.trans (le_max_left _ _)).trans
            (Finset.le_sup' (f := fun p ↦ max (Q (p.1 + 1, p.2) / Q p) (Q (p.1, p.2 + 1) / Q p))
              (mem_omegaLe_iff.mpr ⟨one_zero_mem_Omega, hM1⟩))
          exact (h1.trans (mul_le_mul_of_nonneg_right (by linarith) hC_nn)).trans (le_max_right _ _)
        have hprod_le : ∀ k₁ k₂ : ℕ, 2 ≤ k₁ → k₂ ≤ M →
            ∏ n ∈ Finset.Icc k₁ k₂, levelSumRatio Q (c (1, 0)) (c (0, 1)) n ≤ B₄ ^ M := by
          intro k₁ k₂ hk₁ hk₂
          have h1 : ∏ n ∈ Finset.Icc k₁ k₂, levelSumRatio Q (c (1, 0)) (c (0, 1)) n ≤
              ∏ _n ∈ Finset.Icc k₁ k₂, B₄ := Finset.prod_le_prod₀
            (fun n hn ↦ by
              have hn2 : 2 ≤ n := hk₁.trans (Finset.mem_Icc.mp hn).1
              rw [levelSumRatio_def]
              exact div_nonneg (Finset.sum_nonneg fun q hq ↦ (hcb_pos q (mem_Omega_iff.mpr
                (by have := mem_omegaEq_iff.mp hq; omega))).le)
                (Finset.sum_nonneg fun q hq ↦ (hcb_pos q (mem_Omega_iff.mpr
                (by have := mem_omegaEq_iff.mp hq; omega))).le))
            (fun n hn ↦ hm_crude n (hk₁.trans (Finset.mem_Icc.mp hn).1)
              ((Finset.mem_Icc.mp hn).2.trans hk₂))
          rw [Finset.prod_const] at h1
          exact h1.trans (pow_le_pow_right₀ hB4_ge1 (by rw [Nat.card_Icc]; omega))
        have hSum4 : ∀ p ∈ omegaLe M,
            (∑ m ∈ Finset.Icc (p.1 + p.2) M,
              ∏ n ∈ Finset.Icc (p.1 + p.2 + 1) m, levelSumRatio Q (c (1, 0)) (c (0, 1)) n ≤
                C_case4) ∧
            (∑ m ∈ Finset.Icc 2 (p.1 + p.2),
              ∏ n ∈ Finset.Icc (m + 1) (p.1 + p.2), levelSumRatio Q (c (1, 0)) (c (0, 1)) n ≤
                C_case4) := fun p hp ↦ by
          have hb := mem_omegaLe_iff.mp hp
          constructor
          · refine (Finset.sum_le_sum fun m hm ↦
              hprod_le (p.1 + p.2 + 1) m (by omega) (Finset.mem_Icc.mp hm).2).trans ?_
            rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right
              (by exact_mod_cast (show (Finset.Icc (p.1 + p.2) M).card ≤ M + 1 by
                rw [Nat.card_Icc]; omega)) (pow_nonneg (by linarith) M)
          · refine (Finset.sum_le_sum fun m hm ↦
              hprod_le (m + 1) (p.1 + p.2) (by have := (Finset.mem_Icc.mp hm).1; omega)
                hb.2).trans ?_
            rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right
              (by exact_mod_cast (show (Finset.Icc 2 (p.1 + p.2)).card ≤ M + 1 by
                rw [Nat.card_Icc]; omega)) (pow_nonneg (by linarith) M)
        have hbr4 := ofReal_sum_weighted_psi_le_dnlin (Q := Q) (Q' := Q) (L' := M) (N := M)
          (C_m := 0) (C_sum := C_case4) hQ hQ10 hQ01 hq₁ (fun p hp ↦ (hq₁_le p hp).1) hQ hM1
          (fun n hn ↦ hConc n (by omega)) (fun _ _ ↦ rfl) (fun _ _ ↦ le_rfl) hη hcMass hmin
          le_rfl hC4_pos.le (fun n hgt hle ↦ by omega) hSum4
        exact ((ENNReal.ofReal_le_ofReal hsum_le).trans hbr4).trans
          (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right _ _)) (dnlin_mono hMN))
  calc ENNReal.ofReal (1 / (2 * C_tot / δ))
      = ENNReal.ofReal C_tot⁻¹ * ENNReal.ofReal (δ / 2) := by
        rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hCtot_pos.le)]; congr 1
        field_simp [hCtot_pos.ne', hδ.ne']
    _ ≤ ENNReal.ofReal C_tot⁻¹ * (ENNReal.ofReal C_tot * dnlin Q N c) := mul_le_mul_right hmain _
    _ = dnlin Q N c := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hCtot_pos.le),
          inv_mul_cancel₀ hCtot_pos.ne', ENNReal.ofReal_one, one_mul]

/-! ### Theorem 3.1: Combined Uniform Dissipation Estimate (`dissipationEstimate`) -/

/-- **Theorem 3.1 (`dissipationEstimate`)**: Combining the small-monomer, subcritical, and
supercritical lower bounds with $m_\infty = q_\infty$, there exist uniform constants $K > 0$,
$\delta_2 > 0$, and $M \in \mathbb{N}$ such that every $c \in X^+_{\rho,\sigma}$ with
$\mathrm{tailMass}_{N+1}(c) \le \delta_2$ and $H[c \mid \bar{c}^{z,w}] > \delta$ satisfies
$D^{N,1}(c) \ge 1 / K$ for all $N \ge M$. -/
theorem dissipationEstimate {Q : ℕ × ℕ → ℝ} {mInf qInf : ℝ → ℝ → ℝ} {L : ℕ}
    {lam mu ρ σ z w δ : ℝ}
    (hRoot : HasRootBounds Q) (hQ10 : Q (1, 0) = 1) (hQ01 : Q (0, 1) = 1)
    (hComb : HasBoundaryCombBounds Q lam mu)
    (hm : HasLevelSumRatioLimit Q mInf) (hq : HasLevelMaxRatioLimit Q qInf)
    (hL : 1 ≤ L) (hConc : ∀ n ≥ L, IsLogConcaveLevel Q n)
    (hρ : 0 < ρ) (hσ : 0 < σ) (hLim : IsSteadyStateLimit Q ρ σ z w) (hδ : 0 < δ) :
    ∃ K > 0, ∃ δ₂ > 0, ∃ M : ℕ, ∀ (N : ℕ) (c : ℕ × ℕ → ℝ),
      M ≤ N → InXPlusMass ρ σ c → tailMass (N + 1) c ≤ δ₂ →
      δ < relEntropy c (equil Q z w) → ENNReal.ofReal (1 / K) ≤ dnlin Q N c := by
  have hQ := (hasRootBounds_def.mp hRoot).1
  obtain ⟨η, hη, K₁, hK₁, hSmallMon⟩ := exists_dnlin_ge_of_small_monomer hQ hComb hρ hσ
  obtain ⟨K₂, hK₂, δ₂_sup, hδ₂_sup, δ₃, hδ₃, M₂, hSuper⟩ :=
    dissipationSupercritical hRoot hQ10 hQ01 hComb hq hL hConc hρ hσ hLim hη hδ
  obtain ⟨K₃, hK₃, δ₂_sub, hδ₂_sub, M₃, hSub⟩ :=
    dissipationSubcritical hRoot hQ10 hQ01 hm hL hConc hρ hσ hLim hδ hδ₃ hη
  let K := max K₁ (max K₂ K₃)
  have hK_pos : 0 < K := hK₁.trans_le (le_max_left _ _)
  let δ₂ := min (min (ρ / 2) (σ / 2)) (min δ₂_sup δ₂_sub)
  have hδ₂_pos : 0 < δ₂ := lt_min (lt_min (by positivity) (by positivity)) (lt_min hδ₂_sup hδ₂_sub)
  refine ⟨K, hK_pos, δ₂, hδ₂_pos, max M₂ M₃, fun N c hMN hcMass htail hH ↦ ?_⟩
  rcases le_or_gt (min (c (1, 0)) (c (0, 1))) η with hmin_le | hmin_gt
  · have hρN_le : typeIMassTrunc N c ≤ ρ := by
      rw [← hcMass.2.1, typeIMassTrunc_def, ← sum_omegaSubFinset N (fun p ↦ (p.1 : ℝ) * c p),
        typeIMass_def]
      exact hcMass.1.summable_fst.sum_le_tsum (omegaSubFinset N) fun p _ ↦
        mul_nonneg (Nat.cast_nonneg _) (hcMass.1.nonneg p.2)
    have hσN_le : typeIIMassTrunc N c ≤ σ := by
      rw [← hcMass.2.2, typeIIMassTrunc_def, ← sum_omegaSubFinset N (fun p ↦ (p.2 : ℝ) * c p),
        typeIIMass_def]
      exact hcMass.1.summable_snd.sum_le_tsum (omegaSubFinset N) fun p _ ↦
        mul_nonneg (Nat.cast_nonneg _) (hcMass.1.nonneg p.2)
    have hnorm := bdNorm_eq_trunc_add_tail hcMass.1 N
    rw [bdNorm_eq_add_masses hcMass.1, hcMass.2.1, hcMass.2.2] at hnorm
    have htail_ρ : tailMass (N + 1) c ≤ ρ / 2 :=
      htail.trans ((min_le_left _ _).trans (min_le_left _ _))
    have htail_σ : tailMass (N + 1) c ≤ σ / 2 :=
      htail.trans ((min_le_left _ _).trans (min_le_right _ _))
    exact (ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le hK₁ (le_max_left _ _))).trans
      (hSmallMon N c hcMass (by linarith) (by linarith) hmin_le)
  · have hc1_pos : 0 < c (1, 0) := hη.trans (hmin_gt.trans_le (min_le_left _ _))
    have hc2_pos : 0 < c (0, 1) := hη.trans (hmin_gt.trans_le (min_le_right _ _))
    have hmax_pos : 0 < max (c (1, 0)) (c (0, 1)) := hc1_pos.trans_le (le_max_left _ _)
    have hm_eq_q := mInf_eq_qInf hQ hm hq hc1_pos.le hc2_pos.le hmax_pos
    rcases le_or_gt (qInf (c (1, 0)) (c (0, 1))) (Real.exp (-δ₃)) with hsub | hsup
    · exact (ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le hK₃
        ((le_max_right _ _).trans (le_max_right _ _)))).trans
        (hSub N c ((le_max_right _ _).trans hMN) hcMass (hm_eq_q.trans_le hsub) hmin_gt.le
          (htail.trans ((min_le_right _ _).trans (min_le_right _ _))) hH)
    · exact (ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le hK₂
        ((le_max_left _ _).trans (le_max_right _ _)))).trans
        (hSuper N c ((le_max_left _ _).trans hMN) hcMass hsup hmin_gt.le
          (htail.trans ((min_le_right _ _).trans (min_le_left _ _))) hH)

end Papers.arxiv_2609_29891
