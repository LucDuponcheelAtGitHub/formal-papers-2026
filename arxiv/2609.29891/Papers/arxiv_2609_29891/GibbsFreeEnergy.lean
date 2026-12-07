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

public import Papers.arxiv_2609_29891.GibbsAssumptions

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Proposition 3.5: Reduction from Gibbs Free-Energy Assumptions to Direct $Q$ Assumptions

This module formalizes Proposition 3.5 (`propositions/mainAssumptions.tex` and
`proofs/mainAssumptions.tex`) of Jens Scholten, *Long Time Behaviour of the Two-Component
Becker--Döring System*, `arXiv:2609.29891v2`, deriving the direct hypotheses on $Q$ (root bounds,
combinatorial boundary bounds, eventual discrete log-concavity, uniform relative convergence of
$m_n(z, w)$ and $q_n(z, w)$ to $m_\infty(z, w)$, and the binding-energy supremum formula) from
`HasGibbsFreeEnergyDecomp Q Φ f g`.

## Main declarations

* `hasRootBounds_of_gibbs`: Claim 1 — exponential root bounds `HasRootBounds Q`.
* `hasBoundaryCombBounds_of_gibbs`: Claim 2 — combinatorial boundary bounds
  `HasBoundaryCombBounds Q lam mu`.
* `eventually_isLogConcaveLevel_of_gibbs`: Claim 3 — eventual discrete log-concavity
  `∃ L ≥ 1, ∀ n ≥ L, IsLogConcaveLevel Q n`.
* `hasLevelSumRatioLimit_of_gibbs`: Claims 4--5 — uniform relative convergence
  `HasLevelSumRatioLimit Q (gibbsRateLimit Φ)`.
* `hasLevelMaxRatioLimit_of_gibbs`: Claim 6 — uniform relative convergence
  `HasLevelMaxRatioLimit Q (gibbsRateLimit Φ)`.
* `mainAssumptions`: Proposition 3.5 combining Claims 1--6 and the binding-energy supremum identity.

## Source correspondence

* Proposition 3.5 (`mainAssumptions`): `propositions/mainAssumptions.tex`,
  `proofs/mainAssumptions.tex` lines 1--189.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_29891

/-! ### Auxiliary Global Bounds on the Error Factors $f, g$ -/

private lemma exists_fg_pos_bounds {Q : ℕ × ℕ → ℝ} {Φ : ℝ → ℝ} {f g : ℕ × ℕ → ℝ}
    (hG : HasGibbsFreeEnergyDecomp Q Φ f g) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ p ∈ Omega, c ≤ f p ∧ f p ≤ C ∧ c ≤ g p ∧ g p ≤ C := by
  obtain ⟨hQ, _, _, _, _, hRatio, hfg_lim, _⟩ := hasGibbsFreeEnergyDecomp_def.mp hG
  have hfg_pos : ∀ p ∈ Omega, 0 < f p ∧ 0 < g p := by
    intro p hp
    have hQp : 0 < Q p := hQ p hp
    have hQr : 0 < Q (p.1 + 1, p.2) :=
      hQ _ (mem_Omega_iff.mpr (by have := mem_Omega_iff.mp hp; omega))
    have hQs : 0 < Q (p.1, p.2 + 1) :=
      hQ _ (mem_Omega_iff.mpr (by have := mem_Omega_iff.mp hp; omega))
    obtain ⟨hr1, hr2⟩ := hRatio p hp
    have hf : 0 < f p := by
      have h := div_pos hQr hQp; rw [hr1] at h
      exact pos_of_mul_pos_right h (phiGibbs_pos Φ _).le
    have hg : 0 < g p := by
      have h := div_pos hQs hQp; rw [hr2] at h
      exact pos_of_mul_pos_right h (psiGibbs_pos Φ _).le
    exact ⟨hf, hg⟩
  obtain ⟨N, hN⟩ := hfg_lim (1 / 2) (by norm_num)
  set S : Finset (ℕ × ℕ) := (Finset.range (N + 2) ×ˢ Finset.range (N + 2)).filter
    fun p ↦ 1 ≤ p.1 + p.2
  have h10_mem : (1, 0) ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩,
      by simp⟩
  have hS_ne : S.Nonempty := ⟨(1, 0), h10_mem⟩
  have hS_mem : ∀ p ∈ Omega, p.1 + p.2 < N → p ∈ S := by
    intro p hp hlt
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, mem_Omega_iff.mp hp⟩
  have hS_omega : ∀ p ∈ S, p ∈ Omega := fun p hp ↦
    mem_Omega_iff.mpr (Finset.mem_filter.mp hp).2
  set c_fin : ℝ := S.inf' hS_ne fun p ↦ min (f p) (g p)
  set C_fin : ℝ := S.sup' hS_ne fun p ↦ max (f p) (g p)
  have hc_fin_pos : 0 < c_fin := by
    rw [show c_fin = S.inf' hS_ne (fun p ↦ min (f p) (g p)) from rfl, Finset.lt_inf'_iff]
    intro p hp
    obtain ⟨hf, hg⟩ := hfg_pos p (hS_omega p hp)
    exact lt_min hf hg
  have hC_fin_pos : 0 < C_fin :=
    lt_of_lt_of_le (lt_of_lt_of_le (hfg_pos (1, 0) (hS_omega _ h10_mem)).1 (le_max_left _ _))
      (Finset.le_sup' (fun p ↦ max (f p) (g p)) h10_mem)
  refine ⟨min (1 / 2) c_fin, max (3 / 2) C_fin, lt_min (by norm_num) hc_fin_pos,
    lt_of_lt_of_le (by norm_num) (le_max_left _ _), fun p hp ↦ ?_⟩
  by_cases hbig : N ≤ p.1 + p.2
  · obtain ⟨hf, hg⟩ := hN p hp hbig
    have hf1 := abs_lt.mp hf
    have hg1 := abs_lt.mp hg
    exact ⟨(min_le_left _ _).trans (by linarith),
      (by linarith : f p ≤ 3 / 2).trans (le_max_left _ _),
      (min_le_left _ _).trans (by linarith),
      (by linarith : g p ≤ 3 / 2).trans (le_max_left _ _)⟩
  · have hmem : p ∈ S := hS_mem p hp (Nat.lt_of_not_ge hbig)
    have hlo : c_fin ≤ min (f p) (g p) := Finset.inf'_le (fun p ↦ min (f p) (g p)) hmem
    have hhi : max (f p) (g p) ≤ C_fin := Finset.le_sup' (fun p ↦ max (f p) (g p)) hmem
    exact ⟨(min_le_right _ _).trans (hlo.trans (min_le_left _ _)),
      ((le_max_left _ _).trans hhi).trans (le_max_right _ _),
      (min_le_right _ _).trans (hlo.trans (min_le_right _ _)),
      ((le_max_right _ _).trans hhi).trans (le_max_right _ _)⟩

/-! ### Claim 1: Root Bounds (`HasRootBounds Q`) -/

/-- Claim 1 of Proposition 3.5: `HasGibbsFreeEnergyDecomp Q Φ f g` implies `HasRootBounds Q`. -/
theorem hasRootBounds_of_gibbs {Q : ℕ × ℕ → ℝ} {Φ : ℝ → ℝ} {f g : ℕ × ℕ → ℝ}
    (hG : HasGibbsFreeEnergyDecomp Q Φ f g) : HasRootBounds Q := by
  obtain ⟨hQ, _, hCont, _, _, hRatio, _⟩ := hasGibbsFreeEnergyDecomp_def.mp hG
  obtain ⟨c, C, hc, hC, hfg⟩ := exists_fg_pos_bounds hG
  obtain ⟨MΦ, hMΦ⟩ := isCompact_Icc.exists_bound_of_continuousOn hCont
  have hMΦ_nn : 0 ≤ MΦ := (abs_nonneg _).trans (hMΦ 0 ⟨le_rfl, zero_le_one⟩)
  have hmin_phi_psi : ∀ ξ ∈ Set.Ioo (0 : ℝ) 1,
      min (phiGibbs Φ ξ) (psiGibbs Φ ξ) ≤ Real.exp MΦ ∧
      Real.exp (-MΦ) ≤ max (phiGibbs Φ ξ) (psiGibbs Φ ξ) := by
    intro ξ hξ
    have hΦ_lo : -MΦ ≤ Φ ξ := (abs_le.mp (hMΦ ξ (Set.Ioo_subset_Icc_self hξ))).1
    have hΦ_hi : Φ ξ ≤ MΦ := (abs_le.mp (hMΦ ξ (Set.Ioo_subset_Icc_self hξ))).2
    have hφ : phiGibbs Φ ξ = Real.exp (Φ ξ + (1 - ξ) * deriv Φ ξ) := by
      rw [phiGibbs_def, ite_eq_right_iff.mpr fun h ↦ absurd h hξ.2.ne]
    have hψ : psiGibbs Φ ξ = Real.exp (Φ ξ - ξ * deriv Φ ξ) := by
      rw [psiGibbs_def, ite_eq_right_iff.mpr fun h ↦ absurd h hξ.1.ne']
    rcases le_total (deriv Φ ξ) 0 with hd | hd
    · have h1 : (1 - ξ) * deriv Φ ξ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith [hξ.2]) hd
      have h2 : 0 ≤ -(ξ * deriv Φ ξ) := by nlinarith [hξ.1]
      exact ⟨(min_le_left _ _).trans (by rw [hφ]; exact Real.exp_le_exp.mpr (by linarith)),
        (Real.exp_le_exp.mpr (by linarith) : Real.exp (-MΦ) ≤ Real.exp (Φ ξ - ξ * deriv Φ ξ)).trans
          (by rw [← hψ]; exact le_max_right _ _)⟩
    · have h1 : 0 ≤ (1 - ξ) * deriv Φ ξ := mul_nonneg (by linarith [hξ.2]) hd
      have h2 : -(ξ * deriv Φ ξ) ≤ 0 := by nlinarith [hξ.1]
      have hlb : Real.exp (-MΦ) ≤ Real.exp (Φ ξ + (1 - ξ) * deriv Φ ξ) :=
        Real.exp_le_exp.mpr (by linarith)
      exact ⟨(min_le_right _ _).trans (by rw [hψ]; exact Real.exp_le_exp.mpr (by linarith)),
        hlb.trans (by rw [← hφ]; exact le_max_left _ _)⟩
  set K_hi : ℝ := C * Real.exp MΦ
  set K_lo : ℝ := c * Real.exp (-MΦ)
  have hK_hi_pos : 0 < K_hi := by positivity
  have hK_lo_pos : 0 < K_lo := by positivity
  set q1_hi : ℝ := max (Q (1, 0)) (Q (0, 1))
  set q1_lo : ℝ := min (Q (1, 0)) (Q (0, 1))
  have hq1_hi_pos : 0 < q1_hi := lt_of_lt_of_le (hQ (1, 0) (mem_Omega_iff.mpr (by omega)))
    (le_max_left _ _)
  have hq1_lo_pos : 0 < q1_lo := lt_min (hQ (1, 0) (mem_Omega_iff.mpr (by omega)))
    (hQ (0, 1) (mem_Omega_iff.mpr (by omega)))
  have hind : ∀ n : ℕ, 1 ≤ n → ∀ r s : ℕ, r + s = n →
      K_lo ^ (n - 1) * q1_lo ≤ Q (r, s) ∧ Q (r, s) ≤ K_hi ^ (n - 1) * q1_hi := by
    intro n hn
    induction n with
    | zero => omega
    | succ m ih =>
      rcases eq_or_ne m 0 with rfl | hm0
      · intro r s hrs
        have hcases : (r = 1 ∧ s = 0) ∨ (r = 0 ∧ s = 1) := by omega
        rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp only [Nat.sub_self, pow_zero, one_mul]
          exact ⟨min_le_left _ _, le_max_left _ _⟩
        · simp only [Nat.sub_self, pow_zero, one_mul]
          exact ⟨min_le_right _ _, le_max_right _ _⟩
      · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
        intro r s hrs
        have hpow_lo : K_lo ^ (m + 1 - 1) * q1_lo = K_lo * (K_lo ^ (m - 1) * q1_lo) := by
          rw [show m + 1 - 1 = (m - 1) + 1 by omega, pow_succ', mul_assoc]
        have hpow_hi : K_hi ^ (m + 1 - 1) * q1_hi = K_hi * (K_hi ^ (m - 1) * q1_hi) := by
          rw [show m + 1 - 1 = (m - 1) + 1 by omega, pow_succ', mul_assoc]
        rw [hpow_lo, hpow_hi]
        by_cases hr0 : r = 0
        · subst hr0
          have hprev := ih hm1 0 (s - 1) (by omega)
          have hrat := (hRatio (0, s - 1) (mem_Omega_iff.mpr (by omega))).2
          simp only [show s - 1 + 1 = s by omega, Nat.cast_zero, zero_div, psiGibbs_def,
            ↓reduceIte] at hrat
          have hQp : 0 < Q (0, s - 1) := hQ (0, s - 1) (mem_Omega_iff.mpr (by omega))
          have hQeq : Q (0, s) = Real.exp (Φ 0) * g (0, s - 1) * Q (0, s - 1) := by
            rw [← hrat, div_mul_cancel₀ _ hQp.ne']
          obtain ⟨_, _, hg_lo, hg_hi⟩ := hfg (0, s - 1) (mem_Omega_iff.mpr (by omega))
          have hΦ0 := abs_le.mp (hMΦ 0 ⟨le_rfl, zero_le_one⟩)
          have hlo_f : K_lo ≤ Real.exp (Φ 0) * g (0, s - 1) := by
            calc K_lo = Real.exp (-MΦ) * c := by ring
              _ ≤ Real.exp (Φ 0) * g (0, s - 1) :=
                  mul_le_mul (Real.exp_le_exp.mpr hΦ0.1) hg_lo hc.le (Real.exp_pos _).le
          have hhi_f : Real.exp (Φ 0) * g (0, s - 1) ≤ K_hi := by
            calc Real.exp (Φ 0) * g (0, s - 1)
                ≤ Real.exp MΦ * C :=
                  mul_le_mul (Real.exp_le_exp.mpr hΦ0.2) hg_hi (by linarith) (Real.exp_pos _).le
              _ = K_hi := by ring
          rw [hQeq]
          exact ⟨mul_le_mul hlo_f hprev.1 (by positivity) (hK_lo_pos.le.trans hlo_f),
            mul_le_mul hhi_f hprev.2 hQp.le hK_hi_pos.le⟩
        · by_cases hs0 : s = 0
          · subst hs0
            have hprev := ih hm1 (r - 1) 0 (by omega)
            have hrat := (hRatio (r - 1, 0) (mem_Omega_iff.mpr (by omega))).1
            simp only [show r - 1 + 1 = r by omega, Nat.add_zero] at hrat
            rw [div_self (Nat.cast_ne_zero.mpr (by omega : r ≠ 0)), phiGibbs_def] at hrat
            simp only [↓reduceIte] at hrat
            have hQp : 0 < Q (r - 1, 0) := hQ (r - 1, 0) (mem_Omega_iff.mpr (by omega))
            have hQeq : Q (r, 0) = Real.exp (Φ 1) * f (r - 1, 0) * Q (r - 1, 0) := by
              rw [← hrat, div_mul_cancel₀ _ hQp.ne']
            obtain ⟨hf_lo, hf_hi, _, _⟩ := hfg (r - 1, 0) (mem_Omega_iff.mpr (by omega))
            have hΦ1 := abs_le.mp (hMΦ 1 ⟨zero_le_one, le_rfl⟩)
            have hlo_f : K_lo ≤ Real.exp (Φ 1) * f (r - 1, 0) := by
              calc K_lo = Real.exp (-MΦ) * c := by ring
                _ ≤ Real.exp (Φ 1) * f (r - 1, 0) :=
                    mul_le_mul (Real.exp_le_exp.mpr hΦ1.1) hf_lo hc.le (Real.exp_pos _).le
            have hhi_f : Real.exp (Φ 1) * f (r - 1, 0) ≤ K_hi := by
              calc Real.exp (Φ 1) * f (r - 1, 0)
                  ≤ Real.exp MΦ * C :=
                    mul_le_mul (Real.exp_le_exp.mpr hΦ1.2) hf_hi (by linarith) (Real.exp_pos _).le
                _ = K_hi := by ring
            rw [hQeq]
            exact ⟨mul_le_mul hlo_f hprev.1 (by positivity) (hK_lo_pos.le.trans hlo_f),
              mul_le_mul hhi_f hprev.2 hQp.le hK_hi_pos.le⟩
          · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
            have hs1 : 1 ≤ s := Nat.pos_of_ne_zero hs0
            have hprev_r := ih hm1 (r - 1) s (by omega)
            have hprev_s := ih hm1 r (s - 1) (by omega)
            have hrat_r := (hRatio (r - 1, s) (mem_Omega_iff.mpr (by omega))).1
            have hrat_s := (hRatio (r, s - 1) (mem_Omega_iff.mpr (by omega))).2
            simp only [show r - 1 + 1 = r by omega, show r - 1 + s + 1 = r + s by omega,
              show s - 1 + 1 = s by omega, show r + (s - 1) + 1 = r + s by omega] at hrat_r hrat_s
            set ξ : ℝ := (r : ℝ) / ((r + s : ℕ) : ℝ)
            have hξ_Ioo : ξ ∈ Set.Ioo (0 : ℝ) 1 :=
              ⟨div_pos (Nat.cast_pos.mpr hr1) (Nat.cast_pos.mpr (by omega)),
                (div_lt_one (Nat.cast_pos.mpr (by omega))).mpr (Nat.cast_lt.mpr (by omega))⟩
            obtain ⟨hmin_le, hmax_ge⟩ := hmin_phi_psi ξ hξ_Ioo
            have hQr_pos : 0 < Q (r - 1, s) := hQ (r - 1, s) (mem_Omega_iff.mpr (by omega))
            have hQs_pos : 0 < Q (r, s - 1) := hQ (r, s - 1) (mem_Omega_iff.mpr (by omega))
            have hEq_r : Q (r, s) = phiGibbs Φ ξ * f (r - 1, s) * Q (r - 1, s) := by
              rw [← hrat_r, div_mul_cancel₀ _ hQr_pos.ne']
            have hEq_s : Q (r, s) = psiGibbs Φ ξ * g (r, s - 1) * Q (r, s - 1) := by
              rw [← hrat_s, div_mul_cancel₀ _ hQs_pos.ne']
            obtain ⟨hf_lo, hf_hi, _, _⟩ := hfg (r - 1, s) (mem_Omega_iff.mpr (by omega))
            obtain ⟨_, _, hg_lo, hg_hi⟩ := hfg (r, s - 1) (mem_Omega_iff.mpr (by omega))
            constructor
            · rcases le_total (phiGibbs Φ ξ) (psiGibbs Φ ξ) with hle | hle
              · have hψ_ge : Real.exp (-MΦ) ≤ psiGibbs Φ ξ := by rwa [max_eq_right hle] at hmax_ge
                rw [hEq_s]
                have hfac : K_lo ≤ psiGibbs Φ ξ * g (r, s - 1) := by
                  calc K_lo = Real.exp (-MΦ) * c := by ring
                    _ ≤ psiGibbs Φ ξ * g (r, s - 1) :=
                        mul_le_mul hψ_ge hg_lo hc.le (psiGibbs_pos Φ ξ).le
                exact mul_le_mul hfac hprev_s.1 (by positivity) (hK_lo_pos.le.trans hfac)
              · have hφ_ge : Real.exp (-MΦ) ≤ phiGibbs Φ ξ := by rwa [max_eq_left hle] at hmax_ge
                rw [hEq_r]
                have hfac : K_lo ≤ phiGibbs Φ ξ * f (r - 1, s) := by
                  calc K_lo = Real.exp (-MΦ) * c := by ring
                    _ ≤ phiGibbs Φ ξ * f (r - 1, s) :=
                        mul_le_mul hφ_ge hf_lo hc.le (phiGibbs_pos Φ ξ).le
                exact mul_le_mul hfac hprev_r.1 (by positivity) (hK_lo_pos.le.trans hfac)
            · rcases le_total (phiGibbs Φ ξ) (psiGibbs Φ ξ) with hle | hle
              · have hφ_le : phiGibbs Φ ξ ≤ Real.exp MΦ := by rwa [min_eq_left hle] at hmin_le
                rw [hEq_r]
                have hfac : phiGibbs Φ ξ * f (r - 1, s) ≤ K_hi := by
                  calc phiGibbs Φ ξ * f (r - 1, s) ≤ Real.exp MΦ * C :=
                        mul_le_mul hφ_le hf_hi (by linarith) (Real.exp_pos _).le
                    _ = K_hi := by ring
                exact mul_le_mul hfac hprev_r.2 hQr_pos.le hK_hi_pos.le
              · have hψ_le : psiGibbs Φ ξ ≤ Real.exp MΦ := by rwa [min_eq_right hle] at hmin_le
                rw [hEq_s]
                have hfac : psiGibbs Φ ξ * g (r, s - 1) ≤ K_hi := by
                  calc psiGibbs Φ ξ * g (r, s - 1) ≤ Real.exp MΦ * C :=
                        mul_le_mul hψ_le hg_hi (by linarith) (Real.exp_pos _).le
                    _ = K_hi := by ring
                exact mul_le_mul hfac hprev_s.2 hQs_pos.le hK_hi_pos.le
  rw [hasRootBounds_def]
  refine ⟨hQ, ?_, ?_⟩
  · refine ⟨min K_lo q1_lo, lt_min hK_lo_pos hq1_lo_pos, 1, fun ⟨r, s⟩ hp _ ↦ ?_⟩
    set n := r + s
    have hn1 : 1 ≤ n := mem_Omega_iff.mp hp
    have hlo := (hind n hn1 r s rfl).1
    set b := min K_lo q1_lo
    have hb_pos : 0 < b := lt_min hK_lo_pos hq1_lo_pos
    have hbn : b ^ n ≤ Q (r, s) := by
      calc b ^ n = b ^ (n - 1) * b := by rw [← pow_succ]; congr 1; omega
        _ ≤ K_lo ^ (n - 1) * q1_lo :=
            mul_le_mul (pow_le_pow_left₀ hb_pos.le (min_le_left _ _) _) (min_le_right _ _)
              hb_pos.le (by positivity)
        _ ≤ Q (r, s) := hlo
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    calc b = (b ^ (n : ℝ)) ^ (1 / (n : ℝ)) := by
          rw [← Real.rpow_mul hb_pos.le, mul_one_div_cancel hn_pos.ne', Real.rpow_one]
      _ = ((b ^ n : ℝ)) ^ (1 / (n : ℝ)) := by rw [Real.rpow_natCast]
      _ ≤ Q (r, s) ^ (1 / (n : ℝ)) := Real.rpow_le_rpow (by positivity) hbn (by positivity)
  · refine ⟨max K_hi q1_hi, lt_of_lt_of_le hK_hi_pos (le_max_left _ _), 1, fun ⟨r, s⟩ hp _ ↦ ?_⟩
    set n := r + s
    have hn1 : 1 ≤ n := mem_Omega_iff.mp hp
    have hhi := (hind n hn1 r s rfl).2
    set B := max K_hi q1_hi
    have hB_pos : 0 < B := lt_of_lt_of_le hK_hi_pos (le_max_left _ _)
    have hBn : Q (r, s) ≤ B ^ n := by
      calc Q (r, s) ≤ K_hi ^ (n - 1) * q1_hi := hhi
        _ ≤ B ^ (n - 1) * B :=
            mul_le_mul (pow_le_pow_left₀ hK_hi_pos.le (le_max_left _ _) _) (le_max_right _ _)
              hq1_hi_pos.le (by positivity)
        _ = B ^ n := by rw [← pow_succ]; congr 1; omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    calc Q (r, s) ^ (1 / (n : ℝ)) ≤ ((B ^ n : ℝ)) ^ (1 / (n : ℝ)) :=
          Real.rpow_le_rpow (hQ (r, s) hp).le hBn (by positivity)
      _ = (B ^ (n : ℝ)) ^ (1 / (n : ℝ)) := by rw [Real.rpow_natCast]
      _ = B := by rw [← Real.rpow_mul hB_pos.le, mul_one_div_cancel hn_pos.ne', Real.rpow_one]

/-! ### Claim 2: Combinatorial Boundary Bounds (`HasBoundaryCombBounds`) -/

/-- Claim 2 of Proposition 3.5: `HasGibbsFreeEnergyDecomp Q Φ f g` implies
`∃ lam mu, HasBoundaryCombBounds Q lam mu`. -/
theorem hasBoundaryCombBounds_of_gibbs {Q : ℕ × ℕ → ℝ} {Φ : ℝ → ℝ} {f g : ℕ × ℕ → ℝ}
    (hG : HasGibbsFreeEnergyDecomp Q Φ f g) :
    ∃ lam mu : ℝ, HasBoundaryCombBounds Q lam mu := by
  obtain ⟨hQ, _, _, _, _, hRatio, _⟩ := hasGibbsFreeEnergyDecomp_def.mp hG
  obtain ⟨c, C, hc, hC, hfg⟩ := exists_fg_pos_bounds hG
  obtain ⟨_, M, hM, hMbnd⟩ := hG.exists_bound_boundary_gibbs
  refine ⟨C * M, C * M, hasBoundaryCombBounds_def.mpr ⟨by positivity, by positivity, ?_⟩⟩
  intro p hp
  obtain ⟨hr1, hr2⟩ := hRatio p hp
  obtain ⟨hf_lo, hf_hi, hg_lo, hg_hi⟩ := hfg p hp
  have hQp : 0 < Q p := hQ p hp
  have hQr : 0 < Q (p.1 + 1, p.2) :=
    hQ _ (mem_Omega_iff.mpr (by have := mem_Omega_iff.mp hp; omega))
  have hQs : 0 < Q (p.1, p.2 + 1) :=
    hQ _ (mem_Omega_iff.mpr (by have := mem_Omega_iff.mp hp; omega))
  have hden_pos : (0 : ℝ) < ((p.1 + p.2 + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  constructor
  · set ξ : ℝ := ((p.1 + 1 : ℕ) : ℝ) / ((p.1 + p.2 + 1 : ℕ) : ℝ)
    have hξ_pos : 0 < ξ := div_pos (Nat.cast_pos.mpr (by omega)) hden_pos
    have hξ_le1 : ξ ≤ 1 := (div_le_one hden_pos).mpr (Nat.cast_le.mpr (by omega))
    have hξ_phi_le : ξ * phiGibbs Φ ξ ≤ M := by
      rw [← xiPhiGibbs_of_ne_zero Φ hξ_pos.ne']
      exact (hMbnd ξ ⟨hξ_pos.le, hξ_le1⟩).1
    have hprod_le : f p * (ξ * phiGibbs Φ ξ) ≤ C * M :=
      mul_le_mul hf_hi hξ_phi_le (mul_nonneg hξ_pos.le (phiGibbs_pos Φ ξ).le) hC.le
    have hprod_pos : 0 < f p * (ξ * phiGibbs Φ ξ) :=
      mul_pos (lt_of_lt_of_le hc hf_lo) (mul_pos hξ_pos (phiGibbs_pos Φ ξ))
    have hinv_eq : Q p / Q (p.1 + 1, p.2) = ξ / (f p * (ξ * phiGibbs Φ ξ)) := by
      have h1 : Q p / Q (p.1 + 1, p.2) = (Q (p.1 + 1, p.2) / Q p)⁻¹ := (inv_div _ _).symm
      rw [h1, hr1]
      have hφ_ne : phiGibbs Φ ξ ≠ 0 := (phiGibbs_pos Φ ξ).ne'
      have hf_ne : f p ≠ 0 := (lt_of_lt_of_le hc hf_lo).ne'
      field_simp [hξ_pos.ne', hφ_ne, hf_ne]
    rw [hinv_eq]
    calc 1 / (C * M) * ((p.1 + 1 : ℕ) : ℝ) / ((p.1 + p.2 + 1 : ℕ) : ℝ)
        = ξ / (C * M) := by simp only [ξ]; ring
      _ ≤ ξ / (f p * (ξ * phiGibbs Φ ξ)) :=
          div_le_div_of_nonneg_left hξ_pos.le hprod_pos hprod_le
  · set ξ : ℝ := (p.1 : ℝ) / ((p.1 + p.2 + 1 : ℕ) : ℝ)
    have hξ_nn : 0 ≤ ξ := div_nonneg (Nat.cast_nonneg _) hden_pos.le
    have hξ_lt1 : ξ < 1 := (div_lt_one hden_pos).mpr (Nat.cast_lt.mpr (by omega))
    have h1sub : 1 - ξ = ((p.2 + 1 : ℕ) : ℝ) / ((p.1 + p.2 + 1 : ℕ) : ℝ) := by
      simp only [ξ]; rw [one_sub_div hden_pos.ne']; congr 1; push_cast; ring
    have h1sub_pos : 0 < 1 - ξ := sub_pos.mpr hξ_lt1
    have hξ_psi_le : (1 - ξ) * psiGibbs Φ ξ ≤ M := by
      rw [← oneSubPsiGibbs_of_ne_one Φ hξ_lt1.ne]
      exact (hMbnd ξ ⟨hξ_nn, hξ_lt1.le⟩).2
    have hprod_le : g p * ((1 - ξ) * psiGibbs Φ ξ) ≤ C * M :=
      mul_le_mul hg_hi hξ_psi_le (mul_nonneg h1sub_pos.le (psiGibbs_pos Φ ξ).le) hC.le
    have hprod_pos : 0 < g p * ((1 - ξ) * psiGibbs Φ ξ) :=
      mul_pos (lt_of_lt_of_le hc hg_lo) (mul_pos h1sub_pos (psiGibbs_pos Φ ξ))
    have hinv_eq : Q p / Q (p.1, p.2 + 1) = (1 - ξ) / (g p * ((1 - ξ) * psiGibbs Φ ξ)) := by
      have h1 : Q p / Q (p.1, p.2 + 1) = (Q (p.1, p.2 + 1) / Q p)⁻¹ := (inv_div _ _).symm
      rw [h1, hr2]
      have hψ_ne : psiGibbs Φ ξ ≠ 0 := (psiGibbs_pos Φ ξ).ne'
      have hg_ne : g p ≠ 0 := (lt_of_lt_of_le hc hg_lo).ne'
      field_simp [h1sub_pos.ne', hψ_ne, hg_ne]
    rw [hinv_eq]
    calc 1 / (C * M) * ((p.2 + 1 : ℕ) : ℝ) / ((p.1 + p.2 + 1 : ℕ) : ℝ)
        = (1 - ξ) / (C * M) := by rw [h1sub]; ring
      _ ≤ (1 - ξ) / (g p * ((1 - ξ) * psiGibbs Φ ξ)) :=
          div_le_div_of_nonneg_left h1sub_pos.le hprod_pos hprod_le

/-! ### Claim 3: Eventual Discrete Log-Concavity (`IsLogConcaveLevel`) -/

/-- Claim 3 of Proposition 3.5: `HasGibbsFreeEnergyDecomp Q Φ f g` implies eventual discrete
log-concavity `∃ L ≥ 1, ∀ n ≥ L, IsLogConcaveLevel Q n`. -/
theorem eventually_isLogConcaveLevel_of_gibbs {Q : ℕ × ℕ → ℝ} {Φ : ℝ → ℝ} {f g : ℕ × ℕ → ℝ}
    (hG : HasGibbsFreeEnergyDecomp Q Φ f g) :
    ∃ L : ℕ, 1 ≤ L ∧ ∀ n ≥ L, IsLogConcaveLevel Q n := by
  obtain ⟨hQ, _, _, _, _, hRatio, _, _, _, _, hf_pow, hg_pow⟩ :=
    hasGibbsFreeEnergyDecomp_def.mp hG
  obtain ⟨γ, hγ, hphi_exp, hpsi_exp, _⟩ := hG.exists_gibbs_exp_bounds
  obtain ⟨c, _, hc, _, hfg⟩ := exists_fg_pos_bounds hG
  obtain ⟨N₁, hN₁⟩ := hf_pow (Real.exp γ - 1) (sub_pos.mpr (Real.one_lt_exp_iff.mpr hγ))
  obtain ⟨N₂, hN₂⟩ := hg_pow (1 - Real.exp (-γ))
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hγ)))
  refine ⟨max 1 (max N₁ N₂), le_max_left _ _, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
  have hN1_le : N₁ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hN2_le : N₂ ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  rw [isLogConcaveLevel_iff_concavityAss hQ hn1]
  have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  constructor
  · intro r hrn
    have hr1 := (hRatio (r + 1, n - r - 1) (mem_Omega_iff.mpr (by omega))).2
    have hr2 := (hRatio (r, n - r) (mem_Omega_iff.mpr (by omega))).2
    simp only [show (r + 1) + (n - r - 1) + 1 = n + 1 by omega, show n - r - 1 + 1 = n - r by omega,
      show r + (n - r) + 1 = n + 1 by omega] at hr1 hr2
    have hQ0 : 0 < Q (r, n - r) := hQ (r, n - r) (mem_Omega_iff.mpr (by omega))
    have hQp : 0 < Q (r + 1, n - r - 1) := hQ (r + 1, n - r - 1) (mem_Omega_iff.mpr (by omega))
    have hQsp : 0 < Q (r, n - r + 1) := hQ (r, n - r + 1) (mem_Omega_iff.mpr (by omega))
    set ξ₀ : ℝ := (r : ℝ) / ((n + 1 : ℕ) : ℝ)
    set ξ₁ : ℝ := ((r + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)
    have hξ₀ : ξ₀ ∈ Set.Ico (0 : ℝ) 1 :=
      ⟨div_nonneg (Nat.cast_nonneg _) hn1_pos.le,
        (div_lt_one hn1_pos).mpr (Nat.cast_lt.mpr (by omega))⟩
    have hξ₁ : ξ₁ ∈ Set.Ico (0 : ℝ) 1 :=
      ⟨div_nonneg (Nat.cast_nonneg _) hn1_pos.le,
        (div_lt_one hn1_pos).mpr (Nat.cast_lt.mpr (by omega))⟩
    have hdiff : ξ₁ - ξ₀ = 1 / ((n + 1 : ℕ) : ℝ) := by
      simp only [ξ₀, ξ₁]; rw [← sub_div]; congr 1; push_cast; ring
    have hpsi_ge : Real.exp (γ / ((n + 1 : ℕ) : ℝ)) ≤ psiGibbs Φ ξ₁ / psiGibbs Φ ξ₀ := by
      rw [le_div_iff₀ (psiGibbs_pos Φ ξ₀)]
      have hpos : (0 : ℝ) < 1 / ((n + 1 : ℕ) : ℝ) := by positivity
      have h := hpsi_exp ξ₀ hξ₀ ξ₁ hξ₁ (by linarith [hdiff, hpos])
      rwa [hdiff, mul_one_div] at h
    have hgr_pos : 0 < g (r, n - r) :=
      lt_of_lt_of_le hc (hfg (r, n - r) (mem_Omega_iff.mpr (by omega))).2.2.1
    have hgp_pos : 0 < g (r + 1, n - r - 1) :=
      lt_of_lt_of_le hc (hfg (r + 1, n - r - 1) (mem_Omega_iff.mpr (by omega))).2.2.1
    have hg_ge : Real.exp (-γ / ((n + 1 : ℕ) : ℝ)) ≤ g (r + 1, n - r - 1) / g (r, n - r) := by
      have hpow : Real.exp (-γ) ≤ (g (r + 1, n - r - 1) / g (r, n - r)) ^ (n + 1) := by
        have := hN₂ n hN2_le r hrn; linarith
      calc Real.exp (-γ / ((n + 1 : ℕ) : ℝ))
          = Real.exp (-γ) ^ (1 / ((n + 1 : ℕ) : ℝ)) := by rw [← Real.exp_mul, mul_one_div]
        _ ≤ ((g (r + 1, n - r - 1) / g (r, n - r)) ^ (n + 1)) ^ (1 / ((n + 1 : ℕ) : ℝ)) :=
            Real.rpow_le_rpow (Real.exp_pos _).le hpow (by positivity)
        _ = ((g (r + 1, n - r - 1) / g (r, n - r)) ^ ((n + 1 : ℕ) : ℝ)) ^
              (1 / ((n + 1 : ℕ) : ℝ)) := by rw [Real.rpow_natCast]
        _ = g (r + 1, n - r - 1) / g (r, n - r) := by
            rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hn1_pos.ne', Real.rpow_one]
    have hprod_ge : 1 ≤ (Q (r + 1, n - r) / Q (r + 1, n - r - 1)) /
        (Q (r, n - r + 1) / Q (r, n - r)) := by
      rw [hr1, hr2]
      calc 1 = Real.exp (γ / ((n + 1 : ℕ) : ℝ)) * Real.exp (-γ / ((n + 1 : ℕ) : ℝ)) := by
            rw [← Real.exp_add, neg_div, add_neg_cancel, Real.exp_zero]
        _ ≤ (psiGibbs Φ ξ₁ / psiGibbs Φ ξ₀) * (g (r + 1, n - r - 1) / g (r, n - r)) :=
            mul_le_mul hpsi_ge hg_ge (Real.exp_pos _).le
              (div_pos (psiGibbs_pos Φ ξ₁) (psiGibbs_pos Φ ξ₀)).le
        _ = psiGibbs Φ ξ₁ * g (r + 1, n - r - 1) / (psiGibbs Φ ξ₀ * g (r, n - r)) := by ring
    have h1 := (one_le_div (div_pos hQsp hQ0)).mp hprod_ge
    have h2 : Q (r, n - r + 1) * Q (r + 1, n - r - 1) ≤ Q (r + 1, n - r) * Q (r, n - r) := by
      have h1' := (div_le_div_iff₀ hQ0 hQp).mp h1
      linarith
    rw [show n + 1 - r = n - r + 1 by omega, div_le_div_iff₀ hQ0 hQsp]
    linarith
  · intro r hr1_le hrn
    have hr0 : 0 < r := hr1_le
    have hr1 := (hRatio (r, n - r) (mem_Omega_iff.mpr (by omega))).1
    have hr2 := (hRatio (r - 1, n - r + 1) (mem_Omega_iff.mpr (by omega))).1
    simp only [show r + (n - r) + 1 = n + 1 by omega, show (r - 1) + 1 = r by omega,
      show (r - 1) + (n - r + 1) + 1 = n + 1 by omega] at hr1 hr2
    have hQ0 : 0 < Q (r, n - r) := hQ (r, n - r) (mem_Omega_iff.mpr (by omega))
    have hQm : 0 < Q (r - 1, n - r + 1) := hQ (r - 1, n - r + 1) (mem_Omega_iff.mpr (by omega))
    have hQsp : 0 < Q (r, n - r + 1) := hQ (r, n - r + 1) (mem_Omega_iff.mpr (by omega))
    set ξ₀ : ℝ := (r : ℝ) / ((n + 1 : ℕ) : ℝ)
    set ξ₁ : ℝ := ((r + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)
    have hξ₀ : ξ₀ ∈ Set.Ioc (0 : ℝ) 1 :=
      ⟨div_pos (Nat.cast_pos.mpr hr0) hn1_pos,
        (div_le_one hn1_pos).mpr (Nat.cast_le.mpr (by omega))⟩
    have hξ₁ : ξ₁ ∈ Set.Ioc (0 : ℝ) 1 :=
      ⟨div_pos (Nat.cast_pos.mpr (by omega)) hn1_pos,
        (div_le_one hn1_pos).mpr (Nat.cast_le.mpr (by omega))⟩
    have hdiff : ξ₁ - ξ₀ = 1 / ((n + 1 : ℕ) : ℝ) := by
      simp only [ξ₀, ξ₁]; rw [← sub_div]; congr 1; push_cast; ring
    have hphi_le : phiGibbs Φ ξ₁ / phiGibbs Φ ξ₀ ≤ Real.exp (-γ / ((n + 1 : ℕ) : ℝ)) := by
      rw [div_le_iff₀ (phiGibbs_pos Φ ξ₀)]
      have hpos : (0 : ℝ) < 1 / ((n + 1 : ℕ) : ℝ) := by positivity
      have h := hphi_exp ξ₀ hξ₀ ξ₁ hξ₁ (by linarith [hdiff, hpos])
      rwa [hdiff, mul_one_div] at h
    have hfm_pos : 0 < f (r - 1, n - r + 1) :=
      lt_of_lt_of_le hc (hfg (r - 1, n - r + 1) (mem_Omega_iff.mpr (by omega))).1
    have hfr_pos : 0 < f (r, n - r) :=
      lt_of_lt_of_le hc (hfg (r, n - r) (mem_Omega_iff.mpr (by omega))).1
    have hf_le : f (r, n - r) / f (r - 1, n - r + 1) ≤ Real.exp (γ / ((n + 1 : ℕ) : ℝ)) := by
      have hpow : (f (r, n - r) / f (r - 1, n - r + 1)) ^ (n + 1) ≤ Real.exp γ := by
        have := hN₁ n hN1_le r hr0 hrn; linarith
      calc f (r, n - r) / f (r - 1, n - r + 1)
          = ((f (r, n - r) / f (r - 1, n - r + 1)) ^ ((n + 1 : ℕ) : ℝ)) ^
              (1 / ((n + 1 : ℕ) : ℝ)) := by
            rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hn1_pos.ne', Real.rpow_one]
        _ = ((f (r, n - r) / f (r - 1, n - r + 1)) ^ (n + 1)) ^ (1 / ((n + 1 : ℕ) : ℝ)) := by
            rw [Real.rpow_natCast]
        _ ≤ Real.exp γ ^ (1 / ((n + 1 : ℕ) : ℝ)) :=
            Real.rpow_le_rpow (by positivity) hpow (by positivity)
        _ = Real.exp (γ / ((n + 1 : ℕ) : ℝ)) := by
            rw [← Real.exp_mul, mul_one_div]
    have hprod_le : (Q (r + 1, n - r) / Q (r, n - r)) /
        (Q (r, n - r + 1) / Q (r - 1, n - r + 1)) ≤ 1 := by
      rw [hr1, hr2]
      calc phiGibbs Φ ξ₁ * f (r, n - r) / (phiGibbs Φ ξ₀ * f (r - 1, n - r + 1))
          = (phiGibbs Φ ξ₁ / phiGibbs Φ ξ₀) * (f (r, n - r) / f (r - 1, n - r + 1)) := by ring
        _ ≤ Real.exp (-γ / ((n + 1 : ℕ) : ℝ)) * Real.exp (γ / ((n + 1 : ℕ) : ℝ)) :=
            mul_le_mul hphi_le hf_le (by positivity) (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, neg_div, neg_add_cancel, Real.exp_zero]
    have h1 := (div_le_one (div_pos hQsp hQm)).mp hprod_le
    have h2 : Q (r + 1, n - r) * Q (r - 1, n - r + 1) ≤ Q (r, n - r) * Q (r, n - r + 1) := by
      have h1' := (div_le_div_iff₀ hQ0 hQm).mp h1
      linarith
    rw [show n + 1 - r = n - r + 1 by omega, div_le_div_iff₀ hQsp hQm]
    linarith

/-! ### Claims 4 and 5: Uniform Relative Convergence of `levelSumRatio` -/

/-- Decomposition of $\sum_{p \in \Omega_{n+1}} \bar c_p$ over level $n$ (Claim 4 identity). -/
private lemma sum_omegaEq_succ_eq_weighted_pos {Q : ℕ × ℕ → ℝ} (hQ : ∀ p ∈ Omega, 0 < Q p)
    (z w : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ∑ p ∈ omegaEq (n + 1), equil Q z w p =
      ∑ r ∈ Finset.range (n + 1),
        (z * ((r + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) * (Q (r + 1, n - r) / Q (r, n - r)) +
          w * ((n - r + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) * (Q (r, n - r + 1) / Q (r, n - r))) *
        equil Q z w (r, n - r) := by
  have hterm : ∀ r ∈ Finset.range (n + 1),
      (z * ((r + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) * (Q (r + 1, n - r) / Q (r, n - r)) +
        w * ((n - r + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) * (Q (r, n - r + 1) / Q (r, n - r))) *
      equil Q z w (r, n - r) =
      ((r + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) * equil Q z w (r + 1, n - r) +
      ((n - r + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) * equil Q z w (r, n - r + 1) := by
    intro r hr
    have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hQp : Q (r, n - r) ≠ 0 := (hQ (r, n - r) (mem_Omega_iff.mpr (by omega))).ne'
    simp only [equil_apply, pow_succ]
    field_simp [hQp]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, sum_omegaEq]
  have hsum1 : ∑ r ∈ Finset.range (n + 1),
      ((r + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) * equil Q z w (r + 1, n - r) =
      ∑ k ∈ Finset.range (n + 2), (k : ℝ) / ((n + 1 : ℕ) : ℝ) * equil Q z w (k, n + 1 - k) := by
    symm
    rw [show n + 2 = (n + 1) + 1 by omega, Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_div, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [show n + 1 - (r + 1) = n - r by omega]
  have hsum2 : ∑ r ∈ Finset.range (n + 1),
      ((n - r + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) * equil Q z w (r, n - r + 1) =
      ∑ k ∈ Finset.range (n + 2),
        ((n + 1 - k : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) * equil Q z w (k, n + 1 - k) := by
    symm
    rw [show n + 2 = (n + 1) + 1 by omega, Finset.sum_range_succ]
    simp only [Nat.sub_self, Nat.cast_zero, zero_div, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [show n + 1 - r = n - r + 1 by omega]
  rw [hsum1, hsum2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hcoeff : (k : ℝ) / ((n + 1 : ℕ) : ℝ) + ((n + 1 - k : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) = 1 := by
    rw [← add_div, ← Nat.cast_add, show k + (n + 1 - k) = n + 1 by omega,
      div_self (Nat.cast_ne_zero.mpr (by omega))]
  calc equil Q z w (k, n + 1 - k) = 1 * equil Q z w (k, n + 1 - k) := (one_mul _).symm
    _ = ((k : ℝ) / ((n + 1 : ℕ) : ℝ) + ((n + 1 - k : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) *
          equil Q z w (k, n + 1 - k) := by rw [hcoeff]
    _ = _ := by ring

/-- Claims 4 and 5 of Proposition 3.5: uniform relative convergence of `levelSumRatio Q z w n` to
`gibbsRateLimit Φ z w` on compact monomer-density annuli. -/
theorem hasLevelSumRatioLimit_of_gibbs {Q : ℕ × ℕ → ℝ} {Φ : ℝ → ℝ} {f g : ℕ × ℕ → ℝ}
    (hG : HasGibbsFreeEnergyDecomp Q Φ f g) :
    HasLevelSumRatioLimit Q (gibbsRateLimit Φ) := by
  rw [hasLevelSumRatioLimit_def]
  refine ⟨fun z w hz hw hzw ↦ gibbsRateLimit_pos Φ hz hw hzw, ?_⟩
  obtain ⟨hQ, _, _, _, _, hRatio, hfg_lim, _⟩ := hasGibbsFreeEnergyDecomp_def.mp hG
  obtain ⟨_, M, hM_pos, hMbnd⟩ := hG.exists_bound_boundary_gibbs
  obtain ⟨c_sec, hc_sec, N_sec, hN_sec1, hSec⟩ := hG.exists_qSecondDeriv
  intro η R ε hη hR hε
  obtain ⟨mLo, _, hmLo_pos, _, hmLo⟩ := exists_bounds_gibbsRateLimit hG hη hR
  set ε₁ : ℝ := ε * mLo / (8 * R * (M + 1))
  have hε₁_pos : 0 < ε₁ := by positivity
  have hUC_φ := Metric.uniformContinuousOn_iff.mp hG.uniformContinuousOn_xiPhiGibbs ε₁ hε₁_pos
  have hUC_ψ := Metric.uniformContinuousOn_iff.mp hG.uniformContinuousOn_oneSubPsiGibbs ε₁ hε₁_pos
  obtain ⟨δ_φ, hδ_φ_pos, hδ_φ⟩ := hUC_φ
  obtain ⟨δ_ψ, hδ_ψ_pos, hδ_ψ⟩ := hUC_ψ
  set δ : ℝ := min (δ_φ / 5) (δ_ψ / 5)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have h3δ_lt_φ : 3 * δ < δ_φ := by have : δ ≤ δ_φ / 5 := min_le_left _ _; linarith
  have h4δ_lt_ψ : 4 * δ < δ_ψ := by have : δ ≤ δ_ψ / 5 := min_le_right _ _; linarith
  obtain ⟨N_loc, hN_loc1, hN_loc⟩ := rMax_localization_uniform hG hδ_pos
  obtain ⟨N_fg, hN_fg⟩ := hfg_lim (min ε₁ ε) (lt_min hε₁_pos hε)
  set Cδ : ℝ := 1 / (δ * (1 - (1 / (1 + c_sec)) ^ δ))
  have hCδ_pos : 0 < Cδ := by
    have h1c_pos : 0 < 1 / (1 + c_sec) := by positivity
    have h1c_lt : 1 / (1 + c_sec) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    exact div_pos one_pos (mul_pos hδ_pos (sub_pos.mpr (Real.rpow_lt_one h1c_pos.le h1c_lt hδ_pos)))
  obtain ⟨N_lap, hN_lap⟩ := exists_nat_gt (max (Cδ / ε₁) (1 / δ))
  set N₀ : ℕ := max 2 (max N_sec (max N_loc (max N_fg N_lap)))
  refine ⟨N₀ + 1, fun m hm z w hz hw hlo hhi ↦ ?_⟩
  set n := m - 1
  have hm_eq : m = n + 1 := by omega
  have hn_ge : N₀ ≤ n := by omega
  have hn1 : 1 ≤ n := (show 1 ≤ 2 by omega).trans ((le_max_left _ _).trans hn_ge)
  have hn_sec : N_sec ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn_ge)
  have hn_loc : N_loc ≤ n :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn_ge))
  have hn_fg : N_fg ≤ n := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn_ge)))
  have hn_lap : N_lap ≤ n := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn_ge)))
  have hCδ_div_le : Cδ / (n : ℝ) ≤ ε₁ := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_le_iff₀ hn_pos]
    have hgt : Cδ / ε₁ < (n : ℝ) :=
      lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hN_lap (Nat.cast_le.mpr hn_lap))
    have := (div_lt_iff₀ hε₁_pos).mp hgt
    linarith
  have hinv_le_δ : 1 / ((n + 1 : ℕ) : ℝ) ≤ δ := by
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_le_iff₀ hn1_pos]
    have hgt : 1 / δ < ((n + 1 : ℕ) : ℝ) := by
      have h1 : 1 / δ < (n : ℝ) :=
        lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hN_lap (Nat.cast_le.mpr hn_lap))
      push_cast; linarith
    have := (div_lt_iff₀ hδ_pos).mp hgt
    linarith
  have hmInf_ge : mLo ≤ gibbsRateLimit Φ z w := (hmLo z w hz hw hlo hhi).1
  have hzw_pos : 0 < max z w := lt_of_lt_of_le hη hlo
  rw [hm_eq, levelSumRatio_def, show n + 1 - 1 = n by omega]
  rcases eq_or_lt_of_le hz with rfl | hz_pos
  · have hw_pos : 0 < w := by simpa using hzw_pos
    have hsum_k : ∀ k : ℕ, ∑ p ∈ omegaEq k, equil Q 0 w p = w ^ k * Q (0, k) := by
      intro k; rw [sum_omegaEq, Finset.sum_eq_single 0]
      · simp [equil_apply]
      · intro r _ hr0; simp [equil_apply, zero_pow hr0]
      · intro h0; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ k)) h0
    rw [hsum_k (n + 1), hsum_k n, gibbsRateLimit_of_z_zero]
    have hQn_pos : 0 < Q (0, n) := hQ (0, n) (mem_Omega_iff.mpr (by omega))
    have hrat := (hRatio (0, n) (mem_Omega_iff.mpr (by omega))).2
    simp only [Nat.cast_zero, zero_div, psiGibbs_def, ↓reduceIte] at hrat
    have hdiv_eq : w ^ (n + 1) * Q (0, n + 1) / (w ^ n * Q (0, n)) =
        w * Real.exp (Φ 0) * g (0, n) := by
      rw [pow_succ, show w ^ n * w * Q (0, n + 1) / (w ^ n * Q (0, n)) =
        w * (Q (0, n + 1) / Q (0, n)) by field_simp [hQn_pos.ne', hw_pos.ne'], hrat]; ring
    rw [hdiv_eq, show w * Real.exp (Φ 0) * g (0, n) - w * Real.exp (Φ 0) =
      -(w * Real.exp (Φ 0) * (1 - g (0, n))) by ring, abs_neg, abs_mul,
      abs_of_pos (mul_pos hw_pos (Real.exp_pos _))]
    have hg_err : |1 - g (0, n)| < ε :=
      lt_of_lt_of_le (hN_fg (0, n) (mem_Omega_iff.mpr (by omega)) (by omega)).2 (min_le_right _ _)
    have hle := mul_le_mul_of_nonneg_left hg_err.le (mul_pos hw_pos (Real.exp_pos (Φ 0))).le
    linarith
  · rcases eq_or_lt_of_le hw with rfl | hw_pos
    · have hsum_k : ∀ k : ℕ, ∑ p ∈ omegaEq k, equil Q z 0 p = z ^ k * Q (k, 0) := by
        intro k; rw [sum_omegaEq, Finset.sum_eq_single k]
        · simp [equil_apply]
        · intro r hr hrk
          have hlt : r < k := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)) hrk
          simp [equil_apply, zero_pow (by omega : k - r ≠ 0)]
        · intro hk; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) hk
      rw [hsum_k (n + 1), hsum_k n, gibbsRateLimit_of_w_zero Φ hz_pos]
      have hQn_pos : 0 < Q (n, 0) := hQ (n, 0) (mem_Omega_iff.mpr (by omega))
      have hrat := (hRatio (n, 0) (mem_Omega_iff.mpr (by omega))).1
      simp only [Nat.add_zero] at hrat
      rw [div_self (Nat.cast_ne_zero.mpr (by omega : n + 1 ≠ 0)), phiGibbs_def] at hrat
      simp only [↓reduceIte] at hrat
      have hdiv_eq : z ^ (n + 1) * Q (n + 1, 0) / (z ^ n * Q (n, 0)) =
          z * Real.exp (Φ 1) * f (n, 0) := by
        rw [pow_succ, show z ^ n * z * Q (n + 1, 0) / (z ^ n * Q (n, 0)) =
          z * (Q (n + 1, 0) / Q (n, 0)) by field_simp [hQn_pos.ne', hz_pos.ne'], hrat]; ring
      rw [hdiv_eq, show z * Real.exp (Φ 1) * f (n, 0) - z * Real.exp (Φ 1) =
        -(z * Real.exp (Φ 1) * (1 - f (n, 0))) by ring, abs_neg, abs_mul,
        abs_of_pos (mul_pos hz_pos (Real.exp_pos (Φ 1)))]
      have hf_err : |1 - f (n, 0)| < ε :=
        lt_of_lt_of_le (hN_fg (n, 0) (mem_Omega_iff.mpr (by omega)) (by omega)).1 (min_le_right _ _)
      have hle := mul_le_mul_of_nonneg_left hf_err.le (mul_pos hz_pos (Real.exp_pos (Φ 1))).le
      linarith
    · set d := equil Q z w
      set rm := rMaxLeft d n
      set rM := rMaxRight d n
      set ξc := xiCrit Φ z w
      obtain ⟨hξc_mem, _⟩ := xiCrit_spec hG hz_pos hw_pos
      have hd_pos : ∀ r ≤ n, 0 < d (r, n - r) := fun r hr ↦ by
        simp only [d, equil_apply]; exact mul_pos (mul_pos (pow_pos hz_pos _) (pow_pos hw_pos _))
          (hQ (r, n - r) (mem_Omega_iff.mpr (by omega)))
      set S_tot : ℝ := ∑ r ∈ Finset.range (n + 1), d (r, n - r)
      have hS_tot_pos : 0 < S_tot :=
        Finset.sum_pos (fun r hr ↦ hd_pos r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)))
          ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ n)⟩
      have hLap := cbarDirac_level hQ hc_sec hδ_pos hn1 (hSec n hn_sec) hz_pos.le hw_pos.le hzw_pos
      set S_L := @Finset.filter ℕ (fun r : ℕ ↦ (r : ℝ) < (rm : ℝ) - δ * (n : ℝ))
        (Classical.decPred _) (Finset.range (n + 1))
      set S_R := @Finset.filter ℕ (fun r : ℕ ↦ (rM : ℝ) + δ * (n : ℝ) < (r : ℝ))
        (Classical.decPred _) (Finset.range (n + 1))
      set S_M := @Finset.filter ℕ
        (fun r : ℕ ↦ (rm : ℝ) - δ * (n : ℝ) ≤ (r : ℝ) ∧ (r : ℝ) ≤ (rM : ℝ) + δ * (n : ℝ))
        (Classical.decPred _) (Finset.range (n + 1))
      have hSL_le : ∑ r ∈ S_L, d (r, n - r) ≤ ε₁ * S_tot := by
        set S_Lm := @Finset.filter ℕ (fun r : ℕ ↦ (rm : ℝ) - δ * (n : ℝ) ≤ (r : ℝ) ∧ r ≤ rm)
          (Classical.decPred _) (Finset.range (n + 1))
        have hsub : S_Lm ⊆ Finset.range (n + 1) :=
          @Finset.filter_subset ℕ _ (Classical.decPred _) _
        have hLm_le : ∑ r ∈ S_Lm, d (r, n - r) ≤ S_tot :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub
            fun r hr _ ↦ (hd_pos r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))).le
        have hLm_pos : 0 < ∑ r ∈ S_Lm, d (r, n - r) := by
          have hrm_le := rMaxLeft_le d n
          have hrm_mem : rm ∈ S_Lm := (@Finset.mem_filter ℕ _ (Classical.decPred _) _ _).mpr
            ⟨Finset.mem_range.mpr (by omega),
              by linarith [mul_pos hδ_pos (Nat.cast_pos.mpr hn1 : (0 : ℝ) < (n : ℝ))], le_rfl⟩
          exact lt_of_lt_of_le (hd_pos rm hrm_le) (Finset.single_le_sum (fun r hr ↦
            (hd_pos r (Nat.lt_succ_iff.mp (Finset.mem_range.mp
              ((@Finset.mem_filter ℕ _ (Classical.decPred _) _ _).mp hr).1))).le) hrm_mem)
        have h1 : ∑ r ∈ S_L, d (r, n - r) ≤ (Cδ / (n : ℝ)) * ∑ r ∈ S_Lm, d (r, n - r) :=
          (div_le_iff₀ hLm_pos).mp hLap.2.1
        calc ∑ r ∈ S_L, d (r, n - r)
            ≤ (Cδ / (n : ℝ)) * ∑ r ∈ S_Lm, d (r, n - r) := h1
          _ ≤ ε₁ * S_tot := mul_le_mul hCδ_div_le hLm_le hLm_pos.le hε₁_pos.le
      have hSR_le : ∑ r ∈ S_R, d (r, n - r) ≤ ε₁ * S_tot := by
        set S_Rm := @Finset.filter ℕ (fun r : ℕ ↦ rM ≤ r ∧ (r : ℝ) ≤ (rM : ℝ) + δ * (n : ℝ))
          (Classical.decPred _) (Finset.range (n + 1))
        have hsub : S_Rm ⊆ Finset.range (n + 1) :=
          @Finset.filter_subset ℕ _ (Classical.decPred _) _
        have hRm_le : ∑ r ∈ S_Rm, d (r, n - r) ≤ S_tot :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub
            fun r hr _ ↦ (hd_pos r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))).le
        have hRm_pos : 0 < ∑ r ∈ S_Rm, d (r, n - r) := by
          have hrM_le := rMaxRight_le d n
          have hrM_mem : rM ∈ S_Rm := (@Finset.mem_filter ℕ _ (Classical.decPred _) _ _).mpr
            ⟨Finset.mem_range.mpr (by omega), le_rfl,
              by linarith [mul_pos hδ_pos (Nat.cast_pos.mpr hn1 : (0 : ℝ) < (n : ℝ))]⟩
          exact lt_of_lt_of_le (hd_pos rM hrM_le) (Finset.single_le_sum (fun r hr ↦
            (hd_pos r (Nat.lt_succ_iff.mp (Finset.mem_range.mp
              ((@Finset.mem_filter ℕ _ (Classical.decPred _) _ _).mp hr).1))).le) hrM_mem)
        have h1 : ∑ r ∈ S_R, d (r, n - r) ≤ (Cδ / (n : ℝ)) * ∑ r ∈ S_Rm, d (r, n - r) :=
          (div_le_iff₀ hRm_pos).mp hLap.2.2.1
        calc ∑ r ∈ S_R, d (r, n - r)
            ≤ (Cδ / (n : ℝ)) * ∑ r ∈ S_Rm, d (r, n - r) := h1
          _ ≤ ε₁ * S_tot := mul_le_mul hCδ_div_le hRm_le hRm_pos.le hε₁_pos.le
      have hrm_le_rM : (rm : ℝ) ≤ (rM : ℝ) := Nat.cast_le.mpr (rMaxLeft_le_rMaxRight d n)
      have hdisj_LM : Disjoint S_L S_M := Finset.disjoint_left.mpr fun r hrL hrM ↦ by
        have h1 := (Finset.mem_filter.mp hrL).2
        have h2 := ((@Finset.mem_filter ℕ _ (Classical.decPred _) _ _).mp hrM).2.1
        linarith
      have hdisj_LMR : Disjoint (S_L ∪ S_M) S_R := Finset.disjoint_left.mpr fun r hrLM hrR ↦ by
        have hR := (Finset.mem_filter.mp hrR).2
        rcases Finset.mem_union.mp hrLM with hrL | hrM
        · have h1 := (Finset.mem_filter.mp hrL).2
          linarith [mul_pos hδ_pos (Nat.cast_pos.mpr hn1 : (0 : ℝ) < (n : ℝ))]
        · have h2 := ((@Finset.mem_filter ℕ _ (Classical.decPred _) _ _).mp hrM).2.2
          linarith
      have hunion : S_L ∪ S_M ∪ S_R = Finset.range (n + 1) := by
        ext r; simp only [Finset.mem_union]
        constructor
        · rintro ((hr | hr) | hr)
          · exact (Finset.mem_filter.mp hr).1
          · exact ((@Finset.mem_filter ℕ _ (Classical.decPred _) _ _).mp hr).1
          · exact (Finset.mem_filter.mp hr).1
        · intro hr
          by_cases h1 : (r : ℝ) < (rm : ℝ) - δ * (n : ℝ)
          · exact Or.inl (Or.inl (Finset.mem_filter.mpr ⟨hr, h1⟩))
          · push Not at h1
            by_cases h2 : (rM : ℝ) + δ * (n : ℝ) < (r : ℝ)
            · exact Or.inr (Finset.mem_filter.mpr ⟨hr, h2⟩)
            · push Not at h2
              exact Or.inl (Or.inr ((@Finset.mem_filter ℕ _ (Classical.decPred _) _ _).mpr
                ⟨hr, h1, h2⟩))
      have havg_bound : ∀ (A E : ℕ → ℝ) (L : ℝ),
          0 ≤ L → L ≤ M →
          (∀ r ≤ n, 0 ≤ A r ∧ A r ≤ M) →
          (∀ r ≤ n, |1 - E r| < ε₁) →
          (∀ r ∈ S_M, |A r - L| < ε₁) →
          |∑ r ∈ Finset.range (n + 1), (A r * E r - L) * d (r, n - r)| ≤
            (3 * M + 1) * ε₁ * S_tot := by
        intro A E L hL_nn hL_le hA_bnd hE_bnd hAM
        have htri : ∀ r ≤ n, |(A r * E r - L) * d (r, n - r)| ≤
            |A r * (E r - 1)| * d (r, n - r) + |A r - L| * d (r, n - r) := by
          intro r hr
          have hd := (hd_pos r hr).le
          rw [abs_mul, abs_of_nonneg hd, ← add_mul]
          refine mul_le_mul_of_nonneg_right ?_ hd
          have heq : A r * E r - L = A r * (E r - 1) + (A r - L) := by ring
          rw [heq]; exact abs_add_le _ _
        have hsum_abs : |∑ r ∈ Finset.range (n + 1), (A r * E r - L) * d (r, n - r)| ≤
            ∑ r ∈ Finset.range (n + 1), |A r * (E r - 1)| * d (r, n - r) +
            ∑ r ∈ Finset.range (n + 1), |A r - L| * d (r, n - r) := by
          calc _ ≤ ∑ r ∈ Finset.range (n + 1), |(A r * E r - L) * d (r, n - r)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ r ∈ Finset.range (n + 1),
                  (|A r * (E r - 1)| * d (r, n - r) + |A r - L| * d (r, n - r)) :=
                Finset.sum_le_sum fun r hr ↦ htri r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))
            _ = _ := Finset.sum_add_distrib
        have hpart1 : ∑ r ∈ Finset.range (n + 1), |A r * (E r - 1)| * d (r, n - r) ≤
            M * ε₁ * S_tot := by
          calc _ ≤ ∑ r ∈ Finset.range (n + 1), (M * ε₁) * d (r, n - r) := by
                refine Finset.sum_le_sum fun r hr ↦ ?_
                have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
                refine mul_le_mul_of_nonneg_right ?_ (hd_pos r hrn).le
                rw [abs_mul, abs_of_nonneg (hA_bnd r hrn).1, abs_sub_comm]
                exact mul_le_mul (hA_bnd r hrn).2 (hE_bnd r hrn).le (abs_nonneg _) hM_pos.le
            _ = M * ε₁ * S_tot := by rw [← Finset.mul_sum]
        have hpart2 : ∑ r ∈ Finset.range (n + 1), |A r - L| * d (r, n - r) ≤
            (2 * M + 1) * ε₁ * S_tot := by
          rw [← hunion, Finset.sum_union hdisj_LMR, Finset.sum_union hdisj_LM]
          have hdiff_le_M : ∀ r ≤ n, |A r - L| ≤ M := fun r hr ↦ by
            rw [abs_le]; exact ⟨by linarith [(hA_bnd r hr).1], by linarith [(hA_bnd r hr).2]⟩
          have hSL : ∑ r ∈ S_L, |A r - L| * d (r, n - r) ≤ M * (ε₁ * S_tot) := by
            calc _ ≤ ∑ r ∈ S_L, M * d (r, n - r) := Finset.sum_le_sum fun r hr ↦ by
                  have hrn : r ≤ n :=
                    Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hr).1)
                  exact mul_le_mul_of_nonneg_right (hdiff_le_M r hrn) (hd_pos r hrn).le
              _ = M * ∑ r ∈ S_L, d (r, n - r) := (Finset.mul_sum _ _ _).symm
              _ ≤ M * (ε₁ * S_tot) := mul_le_mul_of_nonneg_left hSL_le hM_pos.le
          have hSR : ∑ r ∈ S_R, |A r - L| * d (r, n - r) ≤ M * (ε₁ * S_tot) := by
            calc _ ≤ ∑ r ∈ S_R, M * d (r, n - r) := Finset.sum_le_sum fun r hr ↦ by
                  have hrn : r ≤ n :=
                    Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hr).1)
                  exact mul_le_mul_of_nonneg_right (hdiff_le_M r hrn) (hd_pos r hrn).le
              _ = M * ∑ r ∈ S_R, d (r, n - r) := (Finset.mul_sum _ _ _).symm
              _ ≤ M * (ε₁ * S_tot) := mul_le_mul_of_nonneg_left hSR_le hM_pos.le
          have hSM : ∑ r ∈ S_M, |A r - L| * d (r, n - r) ≤ ε₁ * S_tot := by
            have hM_le_tot : ∑ r ∈ S_M, d (r, n - r) ≤ S_tot :=
              Finset.sum_le_sum_of_subset_of_nonneg
                (@Finset.filter_subset ℕ _ (Classical.decPred _) _) fun r hr _ ↦
                  (hd_pos r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))).le
            calc _ ≤ ∑ r ∈ S_M, ε₁ * d (r, n - r) := Finset.sum_le_sum fun r hr ↦ by
                  have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp
                    ((@Finset.mem_filter ℕ _ (Classical.decPred _) _ _).mp hr).1)
                  exact mul_le_mul_of_nonneg_right (hAM r hr).le (hd_pos r hrn).le
              _ = ε₁ * ∑ r ∈ S_M, d (r, n - r) := (Finset.mul_sum _ _ _).symm
              _ ≤ ε₁ * S_tot := mul_le_mul_of_nonneg_left hM_le_tot hε₁_pos.le
          linarith
        linarith
      set A₁ : ℕ → ℝ := fun r ↦ xiPhiGibbs Φ (((r + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ))
      set A₂ : ℕ → ℝ := fun r ↦ oneSubPsiGibbs Φ ((r : ℝ) / ((n + 1 : ℕ) : ℝ))
      set E₁ : ℕ → ℝ := fun r ↦ f (r, n - r)
      set E₂ : ℕ → ℝ := fun r ↦ g (r, n - r)
      have hloc_n := (hN_loc n hn_loc z w hz_pos hw_pos).1
      have hbound1 : |∑ r ∈ Finset.range (n + 1), (A₁ r * E₁ r - xiPhiGibbs Φ ξc) * d (r, n - r)| ≤
          (3 * M + 1) * ε₁ * S_tot := by
        refine havg_bound A₁ E₁ (xiPhiGibbs Φ ξc)
          (hG.exists_bound_boundary_gibbs.1 ξc hξc_mem).1 (hMbnd ξc hξc_mem).1
          (fun r hr ↦ ?_) (fun r hr ↦ ?_) (fun r hr ↦ ?_)
        · have hmem : ((r + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨by positivity, (div_le_one (Nat.cast_pos.mpr (by omega))).mpr
              (Nat.cast_le.mpr (by omega))⟩
          exact ⟨(hG.exists_bound_boundary_gibbs.1 _ hmem).1, (hMbnd _ hmem).1⟩
        · exact lt_of_lt_of_le (hN_fg (r, n - r) (mem_Omega_iff.mpr (by omega)) (by omega)).1
            (min_le_left _ _)
        · have hr' := (@Finset.mem_filter ℕ _ (Classical.decPred _) _ _).mp hr
          have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr'.1)
          have hmem : ((r + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨by positivity, (div_le_one (Nat.cast_pos.mpr (by omega))).mpr
              (Nat.cast_le.mpr (by omega))⟩
          have hdist : dist (((r + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) ξc < δ_φ := by
            rw [Real.dist_eq]
            exact (hloc_n r hrn hr'.2.1 hr'.2.2).trans_lt h3δ_lt_φ
          have hres := hδ_φ _ hmem ξc hξc_mem hdist
          rw [Real.dist_eq] at hres; exact hres
      have hbound2 : |∑ r ∈ Finset.range (n + 1),
          (A₂ r * E₂ r - oneSubPsiGibbs Φ ξc) * d (r, n - r)| ≤
          (3 * M + 1) * ε₁ * S_tot := by
        refine havg_bound A₂ E₂ (oneSubPsiGibbs Φ ξc)
          (hG.exists_bound_boundary_gibbs.1 ξc hξc_mem).2 (hMbnd ξc hξc_mem).2
          (fun r hr ↦ ?_) (fun r hr ↦ ?_) (fun r hr ↦ ?_)
        · have hmem : (r : ℝ) / ((n + 1 : ℕ) : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨by positivity, (div_le_one (Nat.cast_pos.mpr (by omega))).mpr
              (Nat.cast_le.mpr (by omega))⟩
          exact ⟨(hG.exists_bound_boundary_gibbs.1 _ hmem).2, (hMbnd _ hmem).2⟩
        · exact lt_of_lt_of_le (hN_fg (r, n - r) (mem_Omega_iff.mpr (by omega)) (by omega)).2
            (min_le_left _ _)
        · have hr' := (@Finset.mem_filter ℕ _ (Classical.decPred _) _ _).mp hr
          have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr'.1)
          have hmem : (r : ℝ) / ((n + 1 : ℕ) : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨by positivity, (div_le_one (Nat.cast_pos.mpr (by omega))).mpr
              (Nat.cast_le.mpr (by omega))⟩
          have hdist : dist ((r : ℝ) / ((n + 1 : ℕ) : ℝ)) ξc < δ_ψ := by
            rw [Real.dist_eq]
            have hstep : ((r + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) - (r : ℝ) / ((n + 1 : ℕ) : ℝ) =
                1 / ((n + 1 : ℕ) : ℝ) := by
              rw [← sub_div]; push_cast; ring
            have htri : |(r : ℝ) / ((n + 1 : ℕ) : ℝ) - ξc| ≤
                |((r + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) - ξc| + 1 / ((n + 1 : ℕ) : ℝ) := by
              rw [abs_le]
              have hpos : (0 : ℝ) ≤ 1 / ((n + 1 : ℕ) : ℝ) := by positivity
              have h2 := le_abs_self (((r + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) - ξc)
              have h3 := neg_le_abs (((r + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) - ξc)
              exact ⟨by linarith, by linarith⟩
            have hloc_r := hloc_n r hrn hr'.2.1 hr'.2.2
            linarith
          have hres := hδ_ψ _ hmem ξc hξc_mem hdist
          rw [Real.dist_eq] at hres; exact hres
      -- Combine the two bounds
      have hnum_eq : ∑ p ∈ omegaEq (n + 1), equil Q z w p -
          gibbsRateLimit Φ z w * S_tot =
          z * (∑ r ∈ Finset.range (n + 1), (A₁ r * E₁ r - xiPhiGibbs Φ ξc) * d (r, n - r)) +
          w * (∑ r ∈ Finset.range (n + 1),
            (A₂ r * E₂ r - oneSubPsiGibbs Φ ξc) * d (r, n - r)) := by
        rw [sum_omegaEq_succ_eq_weighted_pos hQ z w hn1, gibbsRateLimit_eq_linear hG hz hw,
          Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        obtain ⟨hr1, hr2⟩ := hRatio (r, n - r) (mem_Omega_iff.mpr (by omega))
        simp only [show r + (n - r) + 1 = n + 1 by omega] at hr1 hr2
        have hξ1_ne : (((r + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) ≠ 0 :=
          (div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))).ne'
        have hξ2_lt : (r : ℝ) / ((n + 1 : ℕ) : ℝ) < 1 :=
          (div_lt_one (Nat.cast_pos.mpr (by omega))).mpr (Nat.cast_lt.mpr (by omega))
        have h1sub : 1 - (r : ℝ) / ((n + 1 : ℕ) : ℝ) =
            ((n - r + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) := by
          rw [one_sub_div (Nat.cast_ne_zero.mpr (by omega))]
          congr 1; rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub hrn]; ring
        have hA1 : A₁ r = (((r + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) *
            phiGibbs Φ (((r + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) :=
          xiPhiGibbs_of_ne_zero Φ hξ1_ne
        have hA2 : A₂ r = (((n - r + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) *
            psiGibbs Φ ((r : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
          rw [show A₂ r = oneSubPsiGibbs Φ ((r : ℝ) / ((n + 1 : ℕ) : ℝ)) from rfl,
            oneSubPsiGibbs_of_ne_one Φ hξ2_lt.ne, h1sub]
        rw [hr1, hr2, hA1, hA2]
        simp only [E₁, E₂, d, ξc]
        ring
      have hden_eq : ∑ p ∈ omegaEq n, equil Q z w p = S_tot := sum_omegaEq _ _
      rw [hden_eq]
      have hdiff_eq : (∑ p ∈ omegaEq (n + 1), equil Q z w p) / S_tot - gibbsRateLimit Φ z w =
          (∑ p ∈ omegaEq (n + 1), equil Q z w p - gibbsRateLimit Φ z w * S_tot) / S_tot := by
        field_simp [hS_tot_pos.ne']
      rw [hdiff_eq, abs_div, abs_of_pos hS_tot_pos, div_le_iff₀ hS_tot_pos, hnum_eq]
      have hz_le : z ≤ R := (le_max_left z w).trans hhi
      have hw_le : w ≤ R := (le_max_right z w).trans hhi
      calc |z * ∑ r ∈ Finset.range (n + 1), (A₁ r * E₁ r - xiPhiGibbs Φ ξc) * d (r, n - r) +
            w * ∑ r ∈ Finset.range (n + 1),
              (A₂ r * E₂ r - oneSubPsiGibbs Φ ξc) * d (r, n - r)|
          ≤ z * |∑ r ∈ Finset.range (n + 1), (A₁ r * E₁ r - xiPhiGibbs Φ ξc) * d (r, n - r)| +
            w * |∑ r ∈ Finset.range (n + 1),
              (A₂ r * E₂ r - oneSubPsiGibbs Φ ξc) * d (r, n - r)| := by
            refine (abs_add_le _ _).trans_eq ?_
            rw [abs_mul, abs_mul, abs_of_pos hz_pos, abs_of_pos hw_pos]
        _ ≤ R * ((3 * M + 1) * ε₁ * S_tot) + R * ((3 * M + 1) * ε₁ * S_tot) := by
            refine add_le_add (mul_le_mul hz_le hbound1 (abs_nonneg _) hR.le)
              (mul_le_mul hw_le hbound2 (abs_nonneg _) hR.le)
        _ = (2 * R * (3 * M + 1) * ε₁) * S_tot := by ring
        _ ≤ (ε * mLo) * S_tot := by
            refine mul_le_mul_of_nonneg_right ?_ hS_tot_pos.le
            have hcoef : 2 * R * (3 * M + 1) ≤ 8 * R * (M + 1) := by nlinarith
            have h1 : 2 * R * (3 * M + 1) * ε₁ ≤ 8 * R * (M + 1) * ε₁ :=
              mul_le_mul_of_nonneg_right hcoef hε₁_pos.le
            have h2 : 8 * R * (M + 1) * ε₁ = ε * mLo := by
              simp only [ε₁]; field_simp
            linarith
        _ ≤ ε * gibbsRateLimit Φ z w * S_tot := by
            refine mul_le_mul_of_nonneg_right ?_ hS_tot_pos.le
            exact mul_le_mul_of_nonneg_left hmInf_ge hε.le

/-! ### Claim 6: Uniform Relative Convergence of `levelMaxRatio` -/

private lemma levelMax_eq_at_rMaxRight (Q : ℕ × ℕ → ℝ) (z w : ℝ) (n : ℕ) :
    levelMax Q z w n = equil Q z w (rMaxRight (equil Q z w) n, n - rMaxRight (equil Q z w) n) := by
  rw [levelMax_def]
  set d := equil Q z w
  set rM := rMaxRight d n
  refine le_antisymm ?_ ?_
  · rw [Finset.sup'_le_iff]
    intro p hp
    have hsum : p.1 + p.2 = n := (mem_omegaEq_iff.mp hp)
    have hpeq : p = (p.1, n - p.1) := Prod.ext rfl (by omega)
    rw [hpeq]; exact le_at_rMaxRight d (by omega)
  · exact Finset.le_sup' d (mem_omegaEq_iff.mpr (by have := rMaxRight_le d n; omega))

private lemma gibbs_prod_lower {z R A L E M ε₁ : ℝ}
    (hz : 0 ≤ z) (hzR : z ≤ R) (hA0 : 0 ≤ A) (hAM : A ≤ M) (hε : 0 ≤ ε₁)
    (hAL : L - ε₁ ≤ A) (hE : 1 - ε₁ ≤ E) :
    z * L - R * (M + 1) * ε₁ ≤ z * A * E := by
  have h1 : z * A * (1 - ε₁) ≤ z * A * E := mul_le_mul_of_nonneg_left hE (mul_nonneg hz hA0)
  have h2 : z * (L - ε₁) ≤ z * A := mul_le_mul_of_nonneg_left hAL hz
  have h3 : z * A * ε₁ ≤ R * M * ε₁ :=
    mul_le_mul_of_nonneg_right (mul_le_mul hzR hAM hA0 (hz.trans hzR)) hε
  have h4 : z * ε₁ ≤ R * ε₁ := mul_le_mul_of_nonneg_right hzR hε
  linarith

private lemma gibbs_prod_upper {z R A L E M ε₁ : ℝ}
    (hz : 0 ≤ z) (hzR : z ≤ R) (hA0 : 0 ≤ A) (hAM : A ≤ M) (hε : 0 ≤ ε₁)
    (hAL : A ≤ L + ε₁) (hE : E ≤ 1 + ε₁) :
    z * A * E ≤ z * L + R * (M + 1) * ε₁ := by
  have h1 : z * A * E ≤ z * A * (1 + ε₁) := mul_le_mul_of_nonneg_left hE (mul_nonneg hz hA0)
  have h2 : z * A ≤ z * (L + ε₁) := mul_le_mul_of_nonneg_left hAL hz
  have h3 : z * A * ε₁ ≤ R * M * ε₁ :=
    mul_le_mul_of_nonneg_right (mul_le_mul hzR hAM hA0 (hz.trans hzR)) hε
  have h4 : z * ε₁ ≤ R * ε₁ := mul_le_mul_of_nonneg_right hzR hε
  linarith

private lemma levelMaxRatio_pos_bounds {Q : ℕ × ℕ → ℝ} {Φ : ℝ → ℝ} {f g : ℕ × ℕ → ℝ}
    (hG : HasGibbsFreeEnergyDecomp Q Φ f g)
    {M R ε ε₁ : ℝ} {n : ℕ} {z w : ℝ}
    (hM_bnd : ∀ ξ ∈ Set.Icc (0 : ℝ) 1, xiPhiGibbs Φ ξ ≤ M ∧ oneSubPsiGibbs Φ ξ ≤ M)
    (hε : 0 < ε) (hε₁ : 0 < ε₁) (hε₁_le : ε₁ ≤ ε / 4)
    (hM_err_le : (2 * R * (M + 1)) * ε₁ ≤ (ε / 4) * gibbsRateLimit Φ z w)
    (hn1 : 1 ≤ n) (hinv : 1 / ((n + 2 : ℕ) : ℝ) ≤ ε / 2)
    (hz : 0 < z) (hw : 0 < w) (hzR : z ≤ R) (hwR : w ≤ R)
    (hLC : IsLogConcaveLevel Q n)
    (hfg : ∀ r ≤ n, |1 - f (r, n - r)| < ε₁ ∧ |1 - g (r, n - r)| < ε₁)
    (hφ_err1 : |xiPhiGibbs Φ (((rMaxRight (equil Q z w) n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) -
      xiPhiGibbs Φ (xiCrit Φ z w)| < ε₁)
    (hφ_err0 : |xiPhiGibbs Φ ((rMaxRight (equil Q z w) n : ℝ) / ((n + 1 : ℕ) : ℝ)) -
      xiPhiGibbs Φ (xiCrit Φ z w)| < ε₁)
    (hψ_err1 : |oneSubPsiGibbs Φ (((rMaxRight (equil Q z w) n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) -
      oneSubPsiGibbs Φ (xiCrit Φ z w)| < ε₁)
    (hψ_err0 : |oneSubPsiGibbs Φ ((rMaxRight (equil Q z w) n : ℝ) / ((n + 1 : ℕ) : ℝ)) -
      oneSubPsiGibbs Φ (xiCrit Φ z w)| < ε₁) :
    |levelMax Q z w (n + 1) / levelMax Q z w n - gibbsRateLimit Φ z w| ≤
      ε * gibbsRateLimit Φ z w := by
  obtain ⟨hQ, _, _, _, _, hRatio, _, _⟩ := hasGibbsFreeEnergyDecomp_def.mp hG
  set d := equil Q z w
  set r := rMaxRight d n
  set ξc := xiCrit Φ z w
  have hr_le : r ≤ n := rMaxRight_le d n
  have hzw_pos : 0 < max z w := lt_of_lt_of_le hz (le_max_left z w)
  have hm_pos : 0 < gibbsRateLimit Φ z w := gibbsRateLimit_pos Φ hz.le hw.le hzw_pos
  have hd_pos_all : ∀ p ∈ Omega, 0 < d p := fun p hp ↦ by
    simp only [d, equil_apply]
    exact mul_pos (mul_pos (pow_pos hz _) (pow_pos hw _)) (hQ p hp)
  have hLC_d : IsLogConcaveLevel d n := (isLogConcaveLevel_equil_iff hz hw).mpr hLC
  have hstep := hLC_d.rMaxRight_step hd_pos_all hn1
  have hmax_n : levelMax Q z w n = d (r, n - r) := levelMax_eq_at_rMaxRight Q z w n
  have hmax_n1 : levelMax Q z w (n + 1) =
      d (rMaxRight d (n + 1), n + 1 - rMaxRight d (n + 1)) :=
    levelMax_eq_at_rMaxRight Q z w (n + 1)
  have hdn_pos : 0 < d (r, n - r) := hd_pos_all (r, n - r) (mem_Omega_iff.mpr (by omega))
  have hξ1_mem : ((r + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one (Nat.cast_pos.mpr (by omega))).mpr (Nat.cast_le.mpr (by omega))⟩
  have hξ0_mem : (r : ℝ) / ((n + 1 : ℕ) : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one (Nat.cast_pos.mpr (by omega))).mpr (Nat.cast_le.mpr (by omega))⟩
  have hequil_r : ∀ k : ℕ, k ≤ n →
      d (k + 1, n - k) / d (k, n - k) =
        z * phiGibbs Φ (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) * f (k, n - k) := by
    intro k hk
    have hQ0 : 0 < Q (k, n - k) := hQ (k, n - k) (mem_Omega_iff.mpr (by omega))
    have hr1 := (hRatio (k, n - k) (mem_Omega_iff.mpr (by omega))).1
    simp only [show k + (n - k) + 1 = n + 1 by omega] at hr1
    simp only [d, equil_apply, pow_succ]
    rw [show z ^ k * z * w ^ (n - k) * Q (k + 1, n - k) /
      (z ^ k * w ^ (n - k) * Q (k, n - k)) = z * (Q (k + 1, n - k) / Q (k, n - k)) by
      field_simp [hQ0.ne', hz.ne', hw.ne'], hr1]; ring
  have hequil_s : ∀ k : ℕ, k ≤ n →
      d (k, n - k + 1) / d (k, n - k) =
        w * psiGibbs Φ ((k : ℝ) / ((n + 1 : ℕ) : ℝ)) * g (k, n - k) := by
    intro k hk
    have hQ0 : 0 < Q (k, n - k) := hQ (k, n - k) (mem_Omega_iff.mpr (by omega))
    have hr2 := (hRatio (k, n - k) (mem_Omega_iff.mpr (by omega))).2
    simp only [show k + (n - k) + 1 = n + 1 by omega] at hr2
    simp only [d, equil_apply, pow_succ]
    rw [show z ^ k * (w ^ (n - k) * w) * Q (k, n - k + 1) /
      (z ^ k * w ^ (n - k) * Q (k, n - k)) = w * (Q (k, n - k + 1) / Q (k, n - k)) by
      field_simp [hQ0.ne', hz.ne', hw.ne'], hr2]; ring
  have hlin : gibbsRateLimit Φ z w =
      z * xiPhiGibbs Φ ξc + w * oneSubPsiGibbs Φ ξc := gibbsRateLimit_eq_linear hG hz.le hw.le
  have h1sub_r : 1 - (r : ℝ) / ((n + 1 : ℕ) : ℝ) =
      ((n - r + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) := by
    rw [one_sub_div (Nat.cast_ne_zero.mpr (by omega))]
    congr 1; rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub hr_le]; ring
  -- Lower bound
  have hlower : gibbsRateLimit Φ z w * (1 - ε) ≤ levelMax Q z w (n + 1) / levelMax Q z w n := by
    have hge_rp : d (r + 1, n - r) ≤ levelMax Q z w (n + 1) := by
      rw [levelMax_def]; exact Finset.le_sup' d (mem_omegaEq_iff.mpr (by omega))
    have hge_sp : d (r, n - r + 1) ≤ levelMax Q z w (n + 1) := by
      rw [levelMax_def]; exact Finset.le_sup' d (mem_omegaEq_iff.mpr (by omega))
    have hcomb : ((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) *
        (((r + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) * (d (r + 1, n - r) / d (r, n - r)) +
          ((n - r + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) * (d (r, n - r + 1) / d (r, n - r))) ≤
        levelMax Q z w (n + 1) / d (r, n - r) := by
      have hw_sum : ((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) *
          (((r + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) +
            ((n - r + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) = 1 := by
        have h1 : ((r + 1 : ℕ) : ℝ) + ((n - r + 1 : ℕ) : ℝ) = ((n + 2 : ℕ) : ℝ) := by
          rw [← Nat.cast_add]; congr 1; omega
        rw [← add_div, h1]
        field_simp [Nat.cast_ne_zero.mpr (by omega : n + 1 ≠ 0),
          Nat.cast_ne_zero.mpr (by omega : n + 2 ≠ 0)]
      calc _ ≤ ((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) *
            (((r + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) * (levelMax Q z w (n + 1) / d (r, n - r)) +
              ((n - r + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) *
                (levelMax Q z w (n + 1) / d (r, n - r))) := by
            refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
            · exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hge_rp hdn_pos.le)
                (by positivity)
            · exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hge_sp hdn_pos.le)
                (by positivity)
        _ = (((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) *
              (((r + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) +
                ((n - r + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ))) *
              (levelMax Q z w (n + 1) / d (r, n - r)) := by ring
        _ = levelMax Q z w (n + 1) / d (r, n - r) := by rw [hw_sum, one_mul]
    rw [hmax_n]
    have hinner_eq : ((r + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) * (d (r + 1, n - r) / d (r, n - r)) +
        ((n - r + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) * (d (r, n - r + 1) / d (r, n - r)) =
        z * xiPhiGibbs Φ (((r + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) * f (r, n - r) +
        w * oneSubPsiGibbs Φ ((r : ℝ) / ((n + 1 : ℕ) : ℝ)) * g (r, n - r) := by
      rw [hequil_r r hr_le, hequil_s r hr_le]
      have hξ1_ne : (((r + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) ≠ 0 :=
        (div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))).ne'
      have hξ0_lt : (r : ℝ) / ((n + 1 : ℕ) : ℝ) < 1 :=
        (div_lt_one (Nat.cast_pos.mpr (by omega))).mpr (Nat.cast_lt.mpr (by omega))
      rw [xiPhiGibbs_of_ne_zero Φ hξ1_ne, oneSubPsiGibbs_of_ne_one Φ hξ0_lt.ne, h1sub_r]; ring
    have h1 := gibbs_prod_lower (L := xiPhiGibbs Φ ξc) (E := f (r, n - r))
      hz.le hzR (hG.exists_bound_boundary_gibbs.1 _ hξ1_mem).1
      (hM_bnd _ hξ1_mem).1 hε₁.le (by linarith [(abs_lt.mp hφ_err1).1])
      (by linarith [(abs_lt.mp (hfg r hr_le).1).2])
    have h2 := gibbs_prod_lower (L := oneSubPsiGibbs Φ ξc) (E := g (r, n - r))
      hw.le hwR (hG.exists_bound_boundary_gibbs.1 _ hξ0_mem).2
      (hM_bnd _ hξ0_mem).2 hε₁.le (by linarith [(abs_lt.mp hψ_err0).1])
      (by linarith [(abs_lt.mp (hfg r hr_le).2).2])
    have hinner_ge : gibbsRateLimit Φ z w * (1 - ε / 4) ≤
        z * xiPhiGibbs Φ (((r + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) * f (r, n - r) +
        w * oneSubPsiGibbs Φ ((r : ℝ) / ((n + 1 : ℕ) : ℝ)) * g (r, n - r) := by
      linarith
    have hfrac_ge : 1 - ε / 2 ≤ ((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) := by
      have hn2_pos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hsub : ((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) = 1 - 1 / ((n + 2 : ℕ) : ℝ) := by
        rw [one_sub_div hn2_pos.ne']; congr 1; push_cast; ring
      linarith
    have hprod_ge : 1 - ε ≤ ((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) * (1 - ε / 4) := by
      rcases le_total 1 (ε / 4) with hge1 | hle1
      · have hle : ((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) ≤ 1 :=
          (div_le_one (Nat.cast_pos.mpr (by omega))).mpr (Nat.cast_le.mpr (by omega))
        have hmul : 1 * (1 - ε / 4) ≤ ((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) * (1 - ε / 4) :=
          mul_le_mul_of_nonpos_right hle (by linarith)
        linarith
      · have hmul : (1 - ε / 2) * (1 - ε / 4) ≤
            ((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) * (1 - ε / 4) :=
          mul_le_mul_of_nonneg_right hfrac_ge (by linarith)
        have hsq : 0 ≤ ε * ε / 8 := by positivity
        linarith
    calc gibbsRateLimit Φ z w * (1 - ε)
        ≤ gibbsRateLimit Φ z w *
            (((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) * (1 - ε / 4)) :=
          mul_le_mul_of_nonneg_left hprod_ge hm_pos.le
      _ = ((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) * (gibbsRateLimit Φ z w * (1 - ε / 4)) := by ring
      _ ≤ ((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) *
            (((r + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) * (d (r + 1, n - r) / d (r, n - r)) +
              ((n - r + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) * (d (r, n - r + 1) / d (r, n - r))) := by
          rw [hinner_eq]; exact mul_le_mul_of_nonneg_left hinner_ge (by positivity)
      _ ≤ levelMax Q z w (n + 1) / d (r, n - r) := hcomb
  -- Upper bound
  have hupper : levelMax Q z w (n + 1) / levelMax Q z w n ≤ gibbsRateLimit Φ z w * (1 + ε) := by
    rw [hmax_n1, hmax_n]
    have hcases : rMaxRight d (n + 1) = r + 1 ∨ rMaxRight d (n + 1) = r := by omega
    rcases hcases with hr_succ | hr_same
    · rw [hr_succ, show n + 1 - (r + 1) = n - r by omega]
      by_cases hrn : r = n
      · rw [hrn, hequil_r n le_rfl, Nat.sub_self,
          div_self (Nat.cast_ne_zero.mpr (by omega : n + 1 ≠ 0)), phiGibbs_def]
        simp only [↓reduceIte]
        have hbound1 : z * Real.exp (Φ 1) ≤ gibbsRateLimit Φ z w := by
          rw [gibbsRateLimit_eq_exp_bindingEnergy hG hz hw]
          obtain ⟨_, hmax, _⟩ := xiCrit_spec hG hz hw
          have hle : bindingEnergy Φ z w 1 ≤ bindingEnergy Φ z w ξc := by
            by_cases h1 : (1 : ℝ) = ξc
            · rw [h1]
            · exact (hmax 1 ⟨zero_le_one, le_rfl⟩ h1).le
          calc z * Real.exp (Φ 1) = Real.exp (bindingEnergy Φ z w 1) := by
                rw [bindingEnergy_apply, one_mul, sub_self, zero_mul, add_zero,
                  Real.exp_add, Real.exp_log hz]
            _ ≤ Real.exp (bindingEnergy Φ z w ξc) := Real.exp_le_exp.mpr hle
        have hfg_n := (hfg n le_rfl).1
        rw [Nat.sub_self] at hfg_n
        have hf_hi : f (n, 0) ≤ 1 + ε := by linarith [(abs_lt.mp hfg_n).1]
        rcases le_or_gt 0 (f (n, 0)) with hf_lo | hf_neg
        · exact mul_le_mul hbound1 hf_hi hf_lo hm_pos.le
        · have hle0 : z * Real.exp (Φ 1) * f (n, 0) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (mul_pos hz (Real.exp_pos _)).le hf_neg.le
          have hrhs : 0 ≤ gibbsRateLimit Φ z w * (1 + ε) := by positivity
          linarith
      · have hr_lt : r < n := lt_of_le_of_ne hr_le hrn
        have hle_rp : d (r + 1, n - (r + 1)) ≤ d (r, n - r) :=
          le_at_rMaxRight d (show r + 1 ≤ n by omega)
        have hpos_rp : 0 < d (r + 1, n - (r + 1)) :=
          hd_pos_all (r + 1, n - (r + 1)) (mem_Omega_iff.mpr (by omega))
        have hsplit : d (r + 1, n - r) / d (r, n - r) ≤
            ((r + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) * (d (r + 1, n - r) / d (r, n - r)) +
            ((n - r : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) *
              (d (r + 1, n - r) / d (r + 1, n - (r + 1))) := by
          have hsum1 : ((r + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) +
              ((n - r : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) = 1 := by
            rw [← add_div, ← Nat.cast_add, show r + 1 + (n - r) = n + 1 by omega,
              div_self (Nat.cast_ne_zero.mpr (by omega))]
          have hdiv_le : d (r + 1, n - r) / d (r, n - r) ≤
              d (r + 1, n - r) / d (r + 1, n - (r + 1)) :=
            div_le_div_of_nonneg_left
              (hd_pos_all (r + 1, n - r) (mem_Omega_iff.mpr (by omega))).le hpos_rp hle_rp
          calc d (r + 1, n - r) / d (r, n - r)
              = (((r + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) +
                  ((n - r : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) *
                  (d (r + 1, n - r) / d (r, n - r)) := by rw [hsum1, one_mul]
            _ = ((r + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) * (d (r + 1, n - r) / d (r, n - r)) +
                ((n - r : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) * (d (r + 1, n - r) / d (r, n - r)) := by
                ring
            _ ≤ ((r + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) * (d (r + 1, n - r) / d (r, n - r)) +
                ((n - r : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) *
                  (d (r + 1, n - r) / d (r + 1, n - (r + 1))) :=
                add_le_add le_rfl (mul_le_mul_of_nonneg_left hdiv_le (by positivity))
        have hterm2 : ((n - r : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) *
            (d (r + 1, n - r) / d (r + 1, n - (r + 1))) =
            w * oneSubPsiGibbs Φ (((r + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) *
              g (r + 1, n - (r + 1)) := by
          have h := hequil_s (r + 1) (by omega)
          rw [show n - (r + 1) + 1 = n - r by omega] at h
          rw [h]
          have hξ1_lt : ((r + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) < 1 :=
            (div_lt_one (Nat.cast_pos.mpr (by omega))).mpr (Nat.cast_lt.mpr (by omega))
          have h1sub : 1 - ((r + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) =
              ((n - r : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) := by
            rw [one_sub_div (Nat.cast_ne_zero.mpr (by omega))]
            congr 1; rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub hr_le]; ring
          rw [oneSubPsiGibbs_of_ne_one Φ hξ1_lt.ne, h1sub]; ring
        have hterm1 : ((r + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) *
            (d (r + 1, n - r) / d (r, n - r)) =
            z * xiPhiGibbs Φ (((r + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) * f (r, n - r) := by
          rw [hequil_r r hr_le]
          have hξ1_ne : (((r + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) ≠ 0 :=
            (div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))).ne'
          rw [xiPhiGibbs_of_ne_zero Φ hξ1_ne]; ring
        have h1 := gibbs_prod_upper (L := xiPhiGibbs Φ ξc) (E := f (r, n - r))
          hz.le hzR (hG.exists_bound_boundary_gibbs.1 _ hξ1_mem).1
          (hM_bnd _ hξ1_mem).1 hε₁.le (by linarith [(abs_lt.mp hφ_err1).2])
          (by linarith [(abs_lt.mp (hfg r hr_le).1).1])
        have h2 := gibbs_prod_upper (L := oneSubPsiGibbs Φ ξc) (E := g (r + 1, n - (r + 1)))
          hw.le hwR (hG.exists_bound_boundary_gibbs.1 _ hξ1_mem).2
          (hM_bnd _ hξ1_mem).2 hε₁.le (by linarith [(abs_lt.mp hψ_err1).2])
          (by linarith [(abs_lt.mp (hfg (r + 1) (by omega)).2).1])
        have hq : (ε / 4) * gibbsRateLimit Φ z w ≤ ε * gibbsRateLimit Φ z w :=
          mul_le_mul_of_nonneg_right (by linarith) hm_pos.le
        rw [hterm1, hterm2] at hsplit
        linarith
    · rw [hr_same, show n + 1 - r = n - r + 1 by omega]
      by_cases hr0 : r = 0
      · rw [hr0, hequil_s 0 (Nat.zero_le n), Nat.sub_zero, Nat.cast_zero, zero_div, psiGibbs_def]
        simp only [↓reduceIte]
        have hbound0 : w * Real.exp (Φ 0) ≤ gibbsRateLimit Φ z w := by
          rw [gibbsRateLimit_eq_exp_bindingEnergy hG hz hw]
          obtain ⟨_, hmax, _⟩ := xiCrit_spec hG hz hw
          have hle : bindingEnergy Φ z w 0 ≤ bindingEnergy Φ z w ξc := by
            by_cases h0 : (0 : ℝ) = ξc
            · rw [h0]
            · exact (hmax 0 ⟨le_rfl, zero_le_one⟩ h0).le
          calc w * Real.exp (Φ 0) = Real.exp (bindingEnergy Φ z w 0) := by
                rw [bindingEnergy_apply, zero_mul, zero_add, sub_zero, one_mul,
                  Real.exp_add, Real.exp_log hw]
            _ ≤ Real.exp (bindingEnergy Φ z w ξc) := Real.exp_le_exp.mpr hle
        have hfg_0 := (hfg 0 (Nat.zero_le n)).2
        rw [Nat.sub_zero] at hfg_0
        have hg_hi : g (0, n) ≤ 1 + ε := by linarith [(abs_lt.mp hfg_0).1]
        rcases le_or_gt 0 (g (0, n)) with hg_lo | hg_neg
        · exact mul_le_mul hbound0 hg_hi hg_lo hm_pos.le
        · have hle0 : w * Real.exp (Φ 0) * g (0, n) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (mul_pos hw (Real.exp_pos _)).le hg_neg.le
          have hrhs : 0 ≤ gibbsRateLimit Φ z w * (1 + ε) := by positivity
          linarith
      · have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
        have hle_rm : d (r - 1, n - (r - 1)) ≤ d (r, n - r) := le_at_rMaxRight d (by omega)
        have hpos_rm : 0 < d (r - 1, n - (r - 1)) :=
          hd_pos_all (r - 1, n - (r - 1)) (mem_Omega_iff.mpr (by omega))
        have hsplit : d (r, n - r + 1) / d (r, n - r) ≤
            (r : ℝ) / ((n + 1 : ℕ) : ℝ) * (d (r, n - r + 1) / d (r - 1, n - (r - 1))) +
            ((n - r + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) * (d (r, n - r + 1) / d (r, n - r)) := by
          have hsum1 : (r : ℝ) / ((n + 1 : ℕ) : ℝ) +
              ((n - r + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) = 1 := by
            rw [← add_div, ← Nat.cast_add, show r + (n - r + 1) = n + 1 by omega,
              div_self (Nat.cast_ne_zero.mpr (by omega))]
          have hdiv_le : d (r, n - r + 1) / d (r, n - r) ≤
              d (r, n - r + 1) / d (r - 1, n - (r - 1)) :=
            div_le_div_of_nonneg_left
              (hd_pos_all (r, n - r + 1) (mem_Omega_iff.mpr (by omega))).le hpos_rm hle_rm
          calc d (r, n - r + 1) / d (r, n - r)
              = ((r : ℝ) / ((n + 1 : ℕ) : ℝ) +
                  ((n - r + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) *
                  (d (r, n - r + 1) / d (r, n - r)) := by rw [hsum1, one_mul]
            _ = (r : ℝ) / ((n + 1 : ℕ) : ℝ) * (d (r, n - r + 1) / d (r, n - r)) +
                ((n - r + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) *
                  (d (r, n - r + 1) / d (r, n - r)) := by ring
            _ ≤ (r : ℝ) / ((n + 1 : ℕ) : ℝ) * (d (r, n - r + 1) / d (r - 1, n - (r - 1))) +
                ((n - r + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) *
                  (d (r, n - r + 1) / d (r, n - r)) :=
                add_le_add (mul_le_mul_of_nonneg_left hdiv_le (by positivity)) le_rfl
        have hterm1 : (r : ℝ) / ((n + 1 : ℕ) : ℝ) *
            (d (r, n - r + 1) / d (r - 1, n - (r - 1))) =
            z * xiPhiGibbs Φ ((r : ℝ) / ((n + 1 : ℕ) : ℝ)) * f (r - 1, n - (r - 1)) := by
          have h := hequil_r (r - 1) (by omega)
          rw [show r - 1 + 1 = r by omega, show n - (r - 1) = n - r + 1 by omega] at h
          rw [show n - (r - 1) = n - r + 1 by omega, h]
          have hξ0_ne : ((r : ℝ) / ((n + 1 : ℕ) : ℝ)) ≠ 0 :=
            (div_pos (Nat.cast_pos.mpr hr_pos) (Nat.cast_pos.mpr (by omega))).ne'
          rw [xiPhiGibbs_of_ne_zero Φ hξ0_ne]; ring
        have hterm2 : ((n - r + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) *
            (d (r, n - r + 1) / d (r, n - r)) =
            w * oneSubPsiGibbs Φ ((r : ℝ) / ((n + 1 : ℕ) : ℝ)) * g (r, n - r) := by
          rw [hequil_s r hr_le]
          have hξ0_lt : (r : ℝ) / ((n + 1 : ℕ) : ℝ) < 1 :=
            (div_lt_one (Nat.cast_pos.mpr (by omega))).mpr (Nat.cast_lt.mpr (by omega))
          rw [oneSubPsiGibbs_of_ne_one Φ hξ0_lt.ne, h1sub_r]; ring
        have h1 := gibbs_prod_upper (L := xiPhiGibbs Φ ξc) (E := f (r - 1, n - (r - 1)))
          hz.le hzR (hG.exists_bound_boundary_gibbs.1 _ hξ0_mem).1
          (hM_bnd _ hξ0_mem).1 hε₁.le (by linarith [(abs_lt.mp hφ_err0).2])
          (by linarith [(abs_lt.mp (hfg (r - 1) (by omega)).1).1])
        have h2 := gibbs_prod_upper (L := oneSubPsiGibbs Φ ξc) (E := g (r, n - r))
          hw.le hwR (hG.exists_bound_boundary_gibbs.1 _ hξ0_mem).2
          (hM_bnd _ hξ0_mem).2 hε₁.le (by linarith [(abs_lt.mp hψ_err0).2])
          (by linarith [(abs_lt.mp (hfg r hr_le).2).1])
        have hq : (ε / 4) * gibbsRateLimit Φ z w ≤ ε * gibbsRateLimit Φ z w :=
          mul_le_mul_of_nonneg_right (by linarith) hm_pos.le
        rw [hterm1, hterm2] at hsplit
        linarith
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-- Claim 6 of Proposition 3.5: uniform relative convergence of `levelMaxRatio Q z w n` to
`gibbsRateLimit Φ z w` on compact monomer-density annuli. -/
theorem hasLevelMaxRatioLimit_of_gibbs {Q : ℕ × ℕ → ℝ} {Φ : ℝ → ℝ} {f g : ℕ × ℕ → ℝ}
    (hG : HasGibbsFreeEnergyDecomp Q Φ f g) :
    HasLevelMaxRatioLimit Q (gibbsRateLimit Φ) := by
  rw [hasLevelMaxRatioLimit_def]
  refine ⟨fun z w hz hw hzw ↦ gibbsRateLimit_pos Φ hz hw hzw, ?_⟩
  obtain ⟨hQ, _, _, _, _, hRatio, hfg_lim, _⟩ := hasGibbsFreeEnergyDecomp_def.mp hG
  obtain ⟨_, M, hM_pos, hMbnd⟩ := hG.exists_bound_boundary_gibbs
  obtain ⟨L_lc, _, hLC⟩ := eventually_isLogConcaveLevel_of_gibbs hG
  intro η R ε hη hR hε
  obtain ⟨mLo, _, hmLo_pos, _, hmLo⟩ := exists_bounds_gibbsRateLimit hG hη hR
  set ε₁ : ℝ := min (ε / 4) (ε * mLo / (8 * R * (M + 1)))
  have hε₁_pos : 0 < ε₁ := lt_min (by positivity) (by positivity)
  have hUC_φ := Metric.uniformContinuousOn_iff.mp hG.uniformContinuousOn_xiPhiGibbs ε₁ hε₁_pos
  have hUC_ψ := Metric.uniformContinuousOn_iff.mp hG.uniformContinuousOn_oneSubPsiGibbs ε₁ hε₁_pos
  obtain ⟨δ_φ, hδ_φ_pos, hδ_φ⟩ := hUC_φ
  obtain ⟨δ_ψ, hδ_ψ_pos, hδ_ψ⟩ := hUC_ψ
  set δ : ℝ := min (δ_φ / 3) (δ_ψ / 3)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have h2δ_lt_φ : 2 * δ < δ_φ := by have : δ ≤ δ_φ / 3 := min_le_left _ _; linarith
  have h2δ_lt_ψ : 2 * δ < δ_ψ := by have : δ ≤ δ_ψ / 3 := min_le_right _ _; linarith
  obtain ⟨N_loc, _, hN_loc⟩ := rMax_localization_uniform hG hδ_pos
  obtain ⟨N_fg, hN_fg⟩ := hfg_lim ε₁ hε₁_pos
  obtain ⟨N_inv, hN_inv⟩ := exists_nat_gt (2 / ε)
  set N₀ : ℕ := max 2 (max L_lc (max N_loc (max N_fg N_inv)))
  refine ⟨N₀ + 1, fun m hm z w hz hw hlo hhi ↦ ?_⟩
  set n := m - 1
  have hm_eq : m = n + 1 := by omega
  have hn_ge : N₀ ≤ n := by omega
  have hn1 : 1 ≤ n := (show 1 ≤ 2 by omega).trans ((le_max_left _ _).trans hn_ge)
  have hn_lc : L_lc ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn_ge)
  have hn_loc : N_loc ≤ n :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn_ge))
  have hn_fg : N_fg ≤ n := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn_ge)))
  have hn_inv : N_inv ≤ n := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn_ge)))
  have hmInf_ge : mLo ≤ gibbsRateLimit Φ z w := (hmLo z w hz hw hlo hhi).1
  have hzw_pos : 0 < max z w := lt_of_lt_of_le hη hlo
  rw [hm_eq, levelMaxRatio_def, show n + 1 - 1 = n by omega]
  rcases eq_or_lt_of_le hz with rfl | hz_pos
  · have hw_pos : 0 < w := by simpa using hzw_pos
    have hmax_k : ∀ k : ℕ, 1 ≤ k → levelMax Q 0 w k = w ^ k * Q (0, k) := by
      intro k hk; rw [levelMax_def]
      refine le_antisymm ?_ ?_
      · rw [Finset.sup'_le_iff]; intro p hp
        have hsum := mem_omegaEq_iff.mp hp
        by_cases hr0 : p.1 = 0
        · have hpeq : p = (0, k) := Prod.ext hr0 (by omega)
          rw [hpeq, equil_apply, pow_zero, one_mul]
        · rw [equil_apply, zero_pow hr0, zero_mul, zero_mul]
          exact mul_nonneg (pow_nonneg hw_pos.le k) (hQ (0, k) (mem_Omega_iff.mpr (by omega))).le
      · have h0k : (0, k) ∈ omegaEq k := mem_omegaEq_iff.mpr (by omega)
        calc w ^ k * Q (0, k) = equil Q 0 w (0, k) := by simp [equil_apply]
          _ ≤ _ := Finset.le_sup' (equil Q 0 w) h0k
    rw [hmax_k (n + 1) (by omega), hmax_k n hn1, gibbsRateLimit_of_z_zero]
    have hQn_pos : 0 < Q (0, n) := hQ (0, n) (mem_Omega_iff.mpr (by omega))
    have hrat := (hRatio (0, n) (mem_Omega_iff.mpr (by omega))).2
    simp only [Nat.cast_zero, zero_div, psiGibbs_def, ↓reduceIte] at hrat
    have hdiv_eq : w ^ (n + 1) * Q (0, n + 1) / (w ^ n * Q (0, n)) =
        w * Real.exp (Φ 0) * g (0, n) := by
      rw [pow_succ, show w ^ n * w * Q (0, n + 1) / (w ^ n * Q (0, n)) =
        w * (Q (0, n + 1) / Q (0, n)) by field_simp [hQn_pos.ne', hw_pos.ne'], hrat]; ring
    rw [hdiv_eq, show w * Real.exp (Φ 0) * g (0, n) - w * Real.exp (Φ 0) =
      -(w * Real.exp (Φ 0) * (1 - g (0, n))) by ring, abs_neg, abs_mul,
      abs_of_pos (mul_pos hw_pos (Real.exp_pos (Φ 0)))]
    have hg_err : |1 - g (0, n)| < ε :=
      lt_of_lt_of_le (hN_fg (0, n) (mem_Omega_iff.mpr (by omega)) (by omega)).2
        ((min_le_left _ _).trans (by linarith))
    have := mul_le_mul_of_nonneg_left hg_err.le (mul_pos hw_pos (Real.exp_pos (Φ 0))).le
    linarith
  · rcases eq_or_lt_of_le hw with rfl | hw_pos
    · have hmax_k : ∀ k : ℕ, 1 ≤ k → levelMax Q z 0 k = z ^ k * Q (k, 0) := by
        intro k hk; rw [levelMax_def]
        refine le_antisymm ?_ ?_
        · rw [Finset.sup'_le_iff]; intro p hp
          have hsum := mem_omegaEq_iff.mp hp
          by_cases hs0 : p.2 = 0
          · have hpeq : p = (k, 0) := Prod.ext (by omega) hs0
            rw [hpeq, equil_apply, pow_zero, mul_one]
          · rw [equil_apply, zero_pow hs0, mul_zero, zero_mul]
            exact mul_nonneg (pow_nonneg hz_pos.le k) (hQ (k, 0) (mem_Omega_iff.mpr (by omega))).le
        · have hk0 : (k, 0) ∈ omegaEq k := mem_omegaEq_iff.mpr (by omega)
          calc z ^ k * Q (k, 0) = equil Q z 0 (k, 0) := by simp [equil_apply]
            _ ≤ _ := Finset.le_sup' (equil Q z 0) hk0
      rw [hmax_k (n + 1) (by omega), hmax_k n hn1, gibbsRateLimit_of_w_zero Φ hz_pos]
      have hQn_pos : 0 < Q (n, 0) := hQ (n, 0) (mem_Omega_iff.mpr (by omega))
      have hrat := (hRatio (n, 0) (mem_Omega_iff.mpr (by omega))).1
      simp only [Nat.add_zero] at hrat
      rw [div_self (Nat.cast_ne_zero.mpr (by omega : n + 1 ≠ 0)), phiGibbs_def] at hrat
      simp only [↓reduceIte] at hrat
      have hdiv_eq : z ^ (n + 1) * Q (n + 1, 0) / (z ^ n * Q (n, 0)) =
          z * Real.exp (Φ 1) * f (n, 0) := by
        rw [pow_succ, show z ^ n * z * Q (n + 1, 0) / (z ^ n * Q (n, 0)) =
          z * (Q (n + 1, 0) / Q (n, 0)) by field_simp [hQn_pos.ne', hz_pos.ne'], hrat]; ring
      rw [hdiv_eq, show z * Real.exp (Φ 1) * f (n, 0) - z * Real.exp (Φ 1) =
        -(z * Real.exp (Φ 1) * (1 - f (n, 0))) by ring, abs_neg, abs_mul,
        abs_of_pos (mul_pos hz_pos (Real.exp_pos (Φ 1)))]
      have hf_err : |1 - f (n, 0)| < ε :=
        lt_of_lt_of_le (hN_fg (n, 0) (mem_Omega_iff.mpr (by omega)) (by omega)).1
          ((min_le_left _ _).trans (by linarith))
      have := mul_le_mul_of_nonneg_left hf_err.le (mul_pos hz_pos (Real.exp_pos (Φ 1))).le
      linarith
    · set r := rMaxRight (equil Q z w) n
      set ξc := xiCrit Φ z w
      have hr_le : r ≤ n := rMaxRight_le (equil Q z w) n
      obtain ⟨hξc_mem, _⟩ := xiCrit_spec hG hz_pos hw_pos
      have hloc_rM := hN_loc n hn_loc z w hz_pos hw_pos
      have hξ1_mem : ((r + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one (Nat.cast_pos.mpr (by omega))).mpr
          (Nat.cast_le.mpr (by omega))⟩
      have hξ0_mem : (r : ℝ) / ((n + 1 : ℕ) : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one (Nat.cast_pos.mpr (by omega))).mpr
          (Nat.cast_le.mpr (by omega))⟩
      have hM_err_le : (2 * R * (M + 1)) * ε₁ ≤ (ε / 4) * gibbsRateLimit Φ z w := by
        have h1 : ε₁ ≤ ε * mLo / (8 * R * (M + 1)) := min_le_right _ _
        have h2 : (2 * R * (M + 1)) * ε₁ ≤ (ε / 4) * mLo := by
          have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * R * (M + 1))
          have heq : (2 * R * (M + 1)) * (ε * mLo / (8 * R * (M + 1))) = (ε / 4) * mLo := by
            field_simp; ring
          linarith
        exact h2.trans (mul_le_mul_of_nonneg_left hmInf_ge (by positivity))
      have hinv : 1 / ((n + 2 : ℕ) : ℝ) ≤ ε / 2 := by
        have hn2_pos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        rw [div_le_iff₀ hn2_pos]
        have hgt : 2 / ε < ((n + 2 : ℕ) : ℝ) := by
          have : (N_inv : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn_inv
          push_cast; linarith
        have := (div_lt_iff₀ hε).mp hgt
        linarith
      refine levelMaxRatio_pos_bounds hG hMbnd hε hε₁_pos (min_le_left _ _) hM_err_le hn1 hinv
        hz_pos hw_pos ((le_max_left z w).trans hhi) ((le_max_right z w).trans hhi)
        (hLC n hn_lc)
        (fun k hk ↦ hN_fg (k, n - k) (mem_Omega_iff.mpr (by omega)) (by omega)) ?_ ?_ ?_ ?_
      · have h := hδ_φ _ hξ1_mem ξc hξc_mem
          (by rw [Real.dist_eq]; exact hloc_rM.2.1.trans_lt h2δ_lt_φ)
        rw [Real.dist_eq] at h; exact h
      · have h := hδ_φ _ hξ0_mem ξc hξc_mem
          (by rw [Real.dist_eq]; exact hloc_rM.2.2.trans_lt h2δ_lt_φ)
        rw [Real.dist_eq] at h; exact h
      · have h := hδ_ψ _ hξ1_mem ξc hξc_mem
          (by rw [Real.dist_eq]; exact hloc_rM.2.1.trans_lt h2δ_lt_ψ)
        rw [Real.dist_eq] at h; exact h
      · have h := hδ_ψ _ hξ0_mem ξc hξc_mem
          (by rw [Real.dist_eq]; exact hloc_rM.2.2.trans_lt h2δ_lt_ψ)
        rw [Real.dist_eq] at h; exact h

/-! ### Proposition 3.5 (`mainAssumptions`) -/

/-- Proposition 3.5 (`propositions/mainAssumptions.tex`): under the Gibbs free-energy decomposition
`HasGibbsFreeEnergyDecomp Q Φ f g`, the equilibrium coefficients $Q$ satisfy the root bounds,
combinatorial boundary bounds, eventual discrete log-concavity, uniform relative convergence of
both $m_n$ and $q_n$ to `gibbsRateLimit Φ`, and the binding-energy supremum formula on
$(0, \infty)^2$. -/
theorem mainAssumptions {Q : ℕ × ℕ → ℝ} {Φ : ℝ → ℝ} {f g : ℕ × ℕ → ℝ}
    (hG : HasGibbsFreeEnergyDecomp Q Φ f g) :
    HasRootBounds Q ∧
      (∃ lam mu : ℝ, HasBoundaryCombBounds Q lam mu) ∧
      (∃ L : ℕ, 1 ≤ L ∧ ∀ n ≥ L, IsLogConcaveLevel Q n) ∧
      HasLevelSumRatioLimit Q (gibbsRateLimit Φ) ∧
      HasLevelMaxRatioLimit Q (gibbsRateLimit Φ) ∧
      ∀ z w : ℝ, 0 < z → 0 < w →
        gibbsRateLimit Φ z w = Real.exp (sSup (bindingEnergy Φ z w '' Set.Icc 0 1)) :=
  ⟨hasRootBounds_of_gibbs hG,
    hasBoundaryCombBounds_of_gibbs hG,
    eventually_isLogConcaveLevel_of_gibbs hG,
    hasLevelSumRatioLimit_of_gibbs hG,
    hasLevelMaxRatioLimit_of_gibbs hG,
    fun _ _ hz hw ↦ gibbsRateLimit_of_pos Φ hz hw⟩

end Papers.arxiv_2609_29891
