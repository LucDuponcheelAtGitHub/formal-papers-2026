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

public import Papers.arxiv_2609_29891.EntropySemicontinuity
public import Papers.arxiv_2609_29891.MultiplicativeCoefficients
public import Papers.arxiv_2609_29891.StandardCoefficients

/-!
# Critical-Direction Mass Loss and Off-Ray Concentration

This module proves that under `HasGibbsFreeEnergyDecomp`, any steady-state limit $(z, w) \in
\mathcal{E}$ selected by initial masses $(\rho, \sigma) \in (0, \infty)^2$ either conserves both
component masses or loses mass strictly along a zero of the binding energy $G_{z,w}$ (which
coincides with the unique maximizer `xiCrit Φ z w`), and that every relative-entropy minimizing
sequence concentrates its excess cluster mass asymptotically around the critical composition ray
`r / (r + s) ≈ xiCrit Φ z w`, for Jens Scholten,
*Long Time Behaviour of the Two-Component Becker--Döring System*, `arXiv:2609.29891v2`.

## Main declarations

* `criticalDirection`: dichotomy between full component mass conservation and vanishing binding
  energy at the lost-mass ratio $(\rho - \rho(\bar{c}^{z,w})) /
  (\rho + \sigma - \rho(\bar{c}^{z,w}) - \sigma(\bar{c}^{z,w}))$.
* `criticalDirection_eq_xiCrit`: identification of the lost-mass ratio with `xiCrit Φ z w` and
  `gibbsRateLimit Φ z w = 1` whenever mass loss occurs.
* `critDirectionGamma`, `massConcentrationOnCritDirection`,
  `massConcentrationOnCritDirection_ball`: weighted $\ell^1$ convergence to $\bar{c}^{z,w}$ outside
  any $\delta$-cone around `xiCrit Φ z w` (and on all clusters up to size $M$) for minimizing
  sequences on $X^+_{\rho,\sigma}$.

## Source correspondence

* Lost-mass critical direction (`criticalDirection`, Proposition 3.8): `MainTheorem.tex` line 59,
  `propositions/criticalDirection.tex`, `proofs/criticalDirection.tex`.
* Mass concentration on the critical direction (`massConcentrationOnCritDirection`,
  Proposition 3.9): `MainTheorem.tex` line 65, `propositions/massConcentrationOnCritDirection.tex`,
  `proofs/massConcentrationOnCritDirection.tex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_29891

open Filter Topology

/-! ### Critical Direction of Excess Mass Loss -/

private lemma exists_competitor_of_bindingEnergy_neg {Q : ℕ × ℕ → ℝ} {Φ : ℝ → ℝ}
    {f g : ℕ × ℕ → ℝ} (hG : HasGibbsFreeEnergyDecomp Q Φ f g) {z w ξ₀ : ℝ}
    (hξ₀ : ξ₀ ∈ Set.Icc (0 : ℝ) 1) (hlt0 : bindingEnergy Φ z w ξ₀ < 0) :
    ∃ u > 0, ∃ v > 0, gibbsRateLimit Φ u v < 1 ∧
      bindingEnergy Φ z w ξ₀ < bindingEnergy Φ u v ξ₀ := by
  rcases eq_or_lt_of_le hξ₀.1 with h0 | hgt0
  · subst h0
    have hw_neg : Real.log w + Φ 0 < 0 := by simpa [bindingEnergy_apply] using hlt0
    set g₀ : ℝ := (Real.log w + Φ 0) / 2
    set v : ℝ := Real.exp (g₀ - Φ 0)
    have hv_pos : 0 < v := Real.exp_pos _
    have hrate0 : gibbsRateLimit Φ 0 v < 1 := by
      rw [gibbsRateLimit_of_z_zero, show v * Real.exp (Φ 0) = Real.exp g₀ by
        dsimp [v]; rw [← Real.exp_add, sub_add_cancel], Real.exp_lt_one_iff]
      dsimp only [g₀]; linarith
    obtain ⟨η, hη_pos, hη⟩ := exists_nhds_nonneg_gibbsRateLimit_lt_one hG le_rfl hv_pos.le hrate0
    refine ⟨η, hη_pos, v, hv_pos,
      hη η v hη_pos.le hv_pos.le (by linarith) (by linarith), ?_⟩
    simp only [bindingEnergy_apply, zero_mul, zero_add, sub_zero, one_mul]
    rw [show Real.log v = g₀ - Φ 0 from Real.log_exp _]; dsimp only [g₀]; linarith
  · rcases eq_or_lt_of_le hξ₀.2 with rfl | hlt1
    · have hz_neg : Real.log z + Φ 1 < 0 := by simpa [bindingEnergy_apply] using hlt0
      set g₀ : ℝ := (Real.log z + Φ 1) / 2
      set u : ℝ := Real.exp (g₀ - Φ 1)
      have hu_pos : 0 < u := Real.exp_pos _
      have hrate1 : gibbsRateLimit Φ u 0 < 1 := by
        rw [gibbsRateLimit_of_w_zero Φ hu_pos, show u * Real.exp (Φ 1) = Real.exp g₀ by
          dsimp [u]; rw [← Real.exp_add, sub_add_cancel], Real.exp_lt_one_iff]
        dsimp only [g₀]; linarith
      obtain ⟨η, hη_pos, hη⟩ := exists_nhds_nonneg_gibbsRateLimit_lt_one hG hu_pos.le le_rfl hrate1
      refine ⟨u, hu_pos, η, hη_pos,
        hη u η hu_pos.le hη_pos.le (by linarith) (by linarith), ?_⟩
      simp only [bindingEnergy_apply, one_mul, sub_self, zero_mul, add_zero]
      rw [show Real.log u = g₀ - Φ 1 from Real.log_exp _]; dsimp only [g₀]; linarith
    · have hIoo : ξ₀ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hgt0, hlt1⟩
      set g₀ : ℝ := bindingEnergy Φ z w ξ₀ / 2
      have hg₀_neg : g₀ < 0 := by dsimp only [g₀]; linarith
      set v : ℝ := Real.exp (g₀ + ξ₀ * deriv Φ ξ₀ - Φ ξ₀)
      have hv_pos : 0 < v := Real.exp_pos _
      set u : ℝ := v * Real.exp (-deriv Φ ξ₀)
      have hu_pos : 0 < u := mul_pos hv_pos (Real.exp_pos _)
      have hbal : u * phiGibbs Φ ξ₀ = v * psiGibbs Φ ξ₀ := by
        have hdiv := (div_eq_iff (psiGibbs_pos Φ ξ₀).ne').mp (phiGibbs_div_psiGibbs Φ hIoo)
        dsimp [u]
        rw [hdiv, show v * Real.exp (-deriv Φ ξ₀) * (Real.exp (deriv Φ ξ₀) * psiGibbs Φ ξ₀) =
          v * psiGibbs Φ ξ₀ * (Real.exp (-deriv Φ ξ₀) * Real.exp (deriv Φ ξ₀)) by ring,
          ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      have hxi : xiCrit Φ u v = ξ₀ := xiCrit_eq_of_balance hG hu_pos hv_pos hIoo hbal
      have hlv : Real.log v = g₀ + ξ₀ * deriv Φ ξ₀ - Φ ξ₀ := Real.log_exp _
      have hlu : Real.log u = g₀ + ξ₀ * deriv Φ ξ₀ - Φ ξ₀ - deriv Φ ξ₀ := by
        dsimp [u]; rw [Real.log_mul hv_pos.ne' (Real.exp_pos _).ne', hlv, Real.log_exp]; ring
      have hbind_uv : bindingEnergy Φ u v ξ₀ = g₀ := by
        rw [bindingEnergy_apply, hlu, hlv]; ring
      have hrate_lt : gibbsRateLimit Φ u v < 1 := by
        rw [gibbsRateLimit_eq_exp_bindingEnergy hG hu_pos hv_pos, hxi, hbind_uv,
          Real.exp_lt_one_iff]
        exact hg₀_neg
      exact ⟨u, hu_pos, v, hv_pos, hrate_lt, by rw [hbind_uv]; dsimp only [g₀]; linarith⟩

/-- Under `HasGibbsFreeEnergyDecomp Q Φ f g` and `IsSteadyStateLimit Q ρ σ z w`, either the
equilibrium $(z, w)$ conserves both Type I and Type II mass, or total mass is strictly lost and the
binding energy $G_{z,w}$ vanishes at the lost-mass ratio
$(\rho - \rho(\bar{c}^{z,w})) / (\rho + \sigma - \rho(\bar{c}^{z,w}) - \sigma(\bar{c}^{z,w}))$. -/
theorem criticalDirection {Q : ℕ × ℕ → ℝ} {Φ : ℝ → ℝ} {f g : ℕ × ℕ → ℝ}
    (hG : HasGibbsFreeEnergyDecomp Q Φ f g) {ρ σ z w : ℝ} (_hρ : 0 < ρ) (_hσ : 0 < σ)
    (hLim : IsSteadyStateLimit Q ρ σ z w) :
    (typeIMass (equil Q z w) = ρ ∧ typeIIMass (equil Q z w) = σ) ∨
      (0 < ρ + σ - typeIMass (equil Q z w) - typeIIMass (equil Q z w) ∧
        bindingEnergy Φ z w ((ρ - typeIMass (equil Q z w)) /
          (ρ + σ - typeIMass (equil Q z w) - typeIIMass (equil Q z w))) = 0) := by
  obtain ⟨hz, hw, hzw, hvar⟩ := isSteadyStateLimit_def.mp hLim
  obtain ⟨hρ_le, hσ_le⟩ := hLim.masses_le
  set Δρ : ℝ := ρ - typeIMass (equil Q z w)
  set Δσ : ℝ := σ - typeIIMass (equil Q z w)
  set Δ : ℝ := ρ + σ - typeIMass (equil Q z w) - typeIIMass (equil Q z w)
  have hΔ_eq : Δ = Δρ + Δσ := by dsimp [Δ, Δρ, Δσ]; ring
  rcases eq_or_lt_of_le (by linarith : 0 ≤ Δ) with hΔ0 | hΔ_pos
  · exact Or.inl ⟨by linarith, by linarith⟩
  · refine Or.inr ⟨hΔ_pos, ?_⟩
    set ξ₀ : ℝ := Δρ / Δ
    have hξ₀_mem : ξ₀ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith) hΔ_pos.le, (div_le_one hΔ_pos).mpr (by linarith)⟩
    have h1sub : 1 - ξ₀ = Δσ / Δ := by dsimp [ξ₀]; rw [one_sub_div hΔ_pos.ne', hΔ_eq]; ring
    have hle0 := bindingEnergy_nonpos_of_mem_regionOfExistence hG hz hw hzw ξ₀ hξ₀_mem
    rcases eq_or_lt_of_le hle0 with heq0 | hlt0
    · exact heq0
    · exfalso
      obtain ⟨u, hu, v, hv, hrate_lt, hbind_gt⟩ :=
        exists_competitor_of_bindingEnergy_neg hG hξ₀_mem hlt0
      have huv := mem_regionOfExistence_of_gibbsRateLimit_lt_one hG hu.le hv.le (Or.inr hrate_lt)
      have hvi := div_nonneg (hvar u v hu hv huv) hΔ_pos.le
      have hid : (Real.log (z / u) * Δρ + Real.log (w / v) * Δσ) / Δ =
          bindingEnergy Φ z w ξ₀ - bindingEnergy Φ u v ξ₀ := by
        rw [Real.log_div hz.ne' hu.ne', Real.log_div hw.ne' hv.ne',
          bindingEnergy_apply, bindingEnergy_apply, add_div, mul_div_assoc, mul_div_assoc,
          show Δρ / Δ = ξ₀ from rfl, ← h1sub]
        ring
      rw [hid] at hvi
      linarith

/-- Whenever total mass loss occurs under `HasGibbsFreeEnergyDecomp` and `IsSteadyStateLimit`, the
lost-mass ratio equals `xiCrit Φ z w` and `gibbsRateLimit Φ z w = 1`. -/
theorem criticalDirection_eq_xiCrit {Q : ℕ × ℕ → ℝ} {Φ : ℝ → ℝ} {f g : ℕ × ℕ → ℝ}
    (hG : HasGibbsFreeEnergyDecomp Q Φ f g) {ρ σ z w : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ)
    (hLim : IsSteadyStateLimit Q ρ σ z w)
    (hloss : 0 < ρ + σ - typeIMass (equil Q z w) - typeIIMass (equil Q z w)) :
    (ρ - typeIMass (equil Q z w)) /
        (ρ + σ - typeIMass (equil Q z w) - typeIIMass (equil Q z w)) = xiCrit Φ z w ∧
      gibbsRateLimit Φ z w = 1 := by
  obtain ⟨hz, hw, hzw, _⟩ := isSteadyStateLimit_def.mp hLim
  obtain ⟨hρ_le, hσ_le⟩ := hLim.masses_le
  have hzero : bindingEnergy Φ z w ((ρ - typeIMass (equil Q z w)) /
      (ρ + σ - typeIMass (equil Q z w) - typeIIMass (equil Q z w))) = 0 := by
    rcases criticalDirection hG hρ hσ hLim with ⟨he1, he2⟩ | ⟨_, h0⟩
    · linarith
    · exact h0
  set ξ₀ := (ρ - typeIMass (equil Q z w)) /
    (ρ + σ - typeIMass (equil Q z w) - typeIIMass (equil Q z w))
  have hξ₀_mem : ξ₀ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith) hloss.le, (div_le_one hloss).mpr (by linarith)⟩
  obtain ⟨hξc_mem, hmax, _⟩ := xiCrit_spec hG hz hw
  have hξc_le0 := bindingEnergy_nonpos_of_mem_regionOfExistence hG hz hw hzw _ hξc_mem
  have heq_xi : ξ₀ = xiCrit Φ z w := by
    by_contra hne
    linarith [hmax ξ₀ hξ₀_mem hne]
  refine ⟨heq_xi, ?_⟩
  rw [gibbsRateLimit_eq_exp_bindingEnergy hG hz hw, ← heq_xi, hzero, Real.exp_zero]

/-! ### Off-Ray Subcritical Decay and Concentration on the Critical Direction -/

private lemma equil_chain_left {Q : ℕ × ℕ → ℝ} {c z w δ₂ : ℝ} {n : ℕ}
    (hQ : ∀ p ∈ Omega, 0 < Q p) (hc : 0 < c)
    (hsec : ∀ r : ℕ, 0 < r → r < n →
      1 + c ≤ (Q (r, n - r) * Q (r, n - r) / (Q (r + 1, n - r - 1) * Q (r - 1, n - r + 1))) ^ n)
    (hz : 0 < z) (hw : 0 < w) (hδ₂ : 0 < δ₂) :
    let q := (1 / (1 + c)) ^ δ₂
    ∀ k u : ℕ, u + k ≤ n →
      (∀ j < k, (u + j : ℝ) < (rMaxLeft (equil Q z w) n : ℝ) - δ₂ * (n : ℝ) - 1) →
      equil Q z w (u, n - u) ≤ q ^ k * equil Q z w (u + k, n - (u + k)) := by
  intro q k
  have hq_nn : 0 ≤ q := (Real.rpow_pos_of_pos (by positivity) δ₂).le
  induction k with
  | zero => intro u _ _; simp
  | succ k ih =>
    intro u huk hlt_j
    have h0 := equil_step_left_le hQ hc hsec hz hw hδ₂ (by omega : u < n)
      (by simpa using hlt_j 0 (by omega))
    have hd_p : 0 < equil Q z w (u + 1, n - u - 1) := by
      rw [equil_apply]
      exact mul_pos (mul_pos (pow_pos hz _) (pow_pos hw _))
        (hQ _ (mem_Omega_iff.mpr (by dsimp; omega)))
    have h1 : equil Q z w (u, n - u) ≤ q * equil Q z w (u + 1, n - (u + 1)) := by
      rw [show n - (u + 1) = n - u - 1 by omega]; exact (div_le_iff₀ hd_p).mp h0
    have h2 := ih (u + 1) (by omega) fun j hj ↦ by
      have h := hlt_j (j + 1) (by omega); push_cast at h ⊢; linarith
    calc equil Q z w (u, n - u)
        ≤ q * (q ^ k * equil Q z w (u + 1 + k, n - (u + 1 + k))) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 hq_nn)
      _ = q ^ (k + 1) * equil Q z w (u + (k + 1), n - (u + (k + 1))) := by
          rw [pow_succ, show u + 1 + k = u + (k + 1) by omega]; ring

private lemma equil_chain_right {Q : ℕ × ℕ → ℝ} {c z w δ₂ : ℝ} {n : ℕ}
    (hQ : ∀ p ∈ Omega, 0 < Q p) (hc : 0 < c)
    (hsec : ∀ r : ℕ, 0 < r → r < n →
      1 + c ≤ (Q (r, n - r) * Q (r, n - r) / (Q (r + 1, n - r - 1) * Q (r - 1, n - r + 1))) ^ n)
    (hz : 0 < z) (hw : 0 < w) (hδ₂ : 0 < δ₂) :
    let q := (1 / (1 + c)) ^ δ₂
    ∀ k u : ℕ, k ≤ u → u ≤ n →
      (∀ j < k, (rMaxRight (equil Q z w) n : ℝ) + δ₂ * (n : ℝ) + 1 < ((u - j : ℕ) : ℝ)) →
      equil Q z w (u, n - u) ≤ q ^ k * equil Q z w (u - k, n - (u - k)) := by
  intro q k
  have hq_nn : 0 ≤ q := (Real.rpow_pos_of_pos (by positivity) δ₂).le
  induction k with
  | zero => intro u _ _ _; simp
  | succ k ih =>
    intro u hku hun hgt_j
    have h0 := equil_step_right_le hQ hc hsec hz hw hδ₂ (by omega : 1 ≤ u) hun
      (by simpa using hgt_j 0 (by omega))
    have hd_p : 0 < equil Q z w (u - 1, n - u + 1) := by
      rw [equil_apply]
      exact mul_pos (mul_pos (pow_pos hz _) (pow_pos hw _))
        (hQ _ (mem_Omega_iff.mpr (by dsimp; omega)))
    have h1 : equil Q z w (u, n - u) ≤ q * equil Q z w (u - 1, n - (u - 1)) := by
      rw [show n - (u - 1) = n - u + 1 by omega]; exact (div_le_iff₀ hd_p).mp h0
    have h2 := ih (u - 1) (by omega) (by omega) fun j hj ↦ by
      simpa [Nat.sub_sub, add_comm 1 j] using hgt_j (j + 1) (by omega)
    calc equil Q z w (u, n - u)
        ≤ q * (q ^ k * equil Q z w (u - 1 - k, n - (u - 1 - k))) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 hq_nn)
      _ = q ^ (k + 1) * equil Q z w (u - (k + 1), n - (u - (k + 1))) := by
          rw [pow_succ, show u - 1 - k = u - (k + 1) by omega]; ring

private lemma exists_log_equil_off_xiCrit_le {Q : ℕ × ℕ → ℝ} {Φ : ℝ → ℝ} {f g : ℕ × ℕ → ℝ}
    (hG : HasGibbsFreeEnergyDecomp Q Φ f g) {z w δ : ℝ} (hz : 0 < z) (hw : 0 < w)
    (hmem : (z, w) ∈ regionOfExistence Q) (hδ : 0 < δ) :
    ∃ ε > 0, ∃ K₀ : ℕ, ∀ p ∈ Omega, K₀ < p.1 + p.2 →
      |(p.1 : ℝ) / ((p.1 + p.2 : ℕ) : ℝ) - xiCrit Φ z w| ≥ δ →
      Real.log (equil Q z w p) / ((p.1 + p.2 : ℕ) : ℝ) ≤ -ε := by
  have hQ := (hasGibbsFreeEnergyDecomp_def.mp hG).1
  have heq := (mem_regionOfExistence_iff.mp hmem).2.2
  set d := equil Q z w
  set δ₁ : ℝ := δ / 12
  set δ₂ : ℝ := δ / 4
  set δ₃ : ℝ := δ / 4
  have hδ₁ : 0 < δ₁ := by positivity
  have hδ₂ : 0 < δ₂ := by positivity
  have hδ₃ : 0 < δ₃ := by positivity
  obtain ⟨N_loc, hN_loc⟩ := rMax_localization hG hz hw hδ₁
  obtain ⟨c, hc, N_sec, _, hN_sec⟩ := hG.exists_qSecondDeriv
  set q : ℝ := (1 / (1 + c)) ^ δ₂
  have h1c_pos : 0 < 1 / (1 + c) := by positivity
  have hq_pos : 0 < q := Real.rpow_pos_of_pos h1c_pos _
  have hq_lt1 : q < 1 :=
    Real.rpow_lt_one h1c_pos.le ((div_lt_one (by linarith)).mpr (by linarith)) hδ₂
  have hlogq_neg : Real.log q < 0 := Real.log_neg hq_pos hq_lt1
  set ε : ℝ := δ₃ * (-Real.log q)
  have hε_pos : 0 < ε := mul_pos hδ₃ (neg_pos.mpr hlogq_neg)
  set K₀ : ℕ := max (max N_loc N_sec)
    (max (Nat.ceil ((16 + δ) / δ) + 2) (Nat.ceil (bdNorm d) + 2))
  refine ⟨ε, hε_pos, K₀, fun ⟨r, s⟩ hp hgt habs ↦ ?_⟩
  set n : ℕ := r + s
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_loc : N_loc ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hgt.le
  have hn_sec : N_sec ≤ n := ((le_max_right _ _).trans (le_max_left _ _)).trans hgt.le
  have hn_gap : ((16 + δ) / δ : ℝ) + 2 < (n : ℝ) := by
    have h1 : ((Nat.ceil ((16 + δ) / δ) + 2 : ℕ) : ℝ) < (n : ℝ) :=
      Nat.cast_lt.mpr (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hgt)
    push_cast at h1; linarith [Nat.le_ceil ((16 + δ) / δ)]
  have hn_bd : bdNorm d ≤ (n : ℝ) := (Nat.le_ceil (bdNorm d)).trans <| by
    exact_mod_cast (Nat.le_add_right _ 2).trans
      (((le_max_right _ _).trans (le_max_right _ _)).trans hgt.le)
  have hd_le1 : ∀ k : ℕ, k ≤ n → d (k, n - k) ≤ 1 := fun k hk ↦ by
    have hk_om : (k, n - k) ∈ Omega := mem_Omega_iff.mpr (by change 1 ≤ k + (n - k); omega)
    have hw_le := weighted_le_bdNorm heq hk_om
    rw [show (k + (n - k) : ℕ) = n by omega] at hw_le
    exact (mul_le_iff_le_one_right hn_pos).mp (hw_le.trans hn_bd)
  obtain ⟨hξc_mem, _⟩ := xiCrit_spec hG hz hw
  have hδ₁n_nn : 0 ≤ δ₁ * (n : ℝ) := mul_nonneg hδ₁.le hn_pos.le
  have hLR : (rMaxLeft d n : ℝ) ≤ (rMaxRight d n : ℝ) := Nat.cast_le.mpr (rMaxLeft_le_rMaxRight d n)
  have hloc_L := hN_loc n hn_loc (rMaxLeft d n) (rMaxLeft_le d n) (by linarith) (by linarith)
  have hloc_R := hN_loc n hn_loc (rMaxRight d n) (rMaxRight_le d n) (by linarith) (by linarith)
  set m : ℕ := Nat.ceil (δ₃ * (n : ℝ))
  have hm_ge : δ₃ * (n : ℝ) ≤ (m : ℝ) := Nat.le_ceil _
  have hm_lt : (m : ℝ) < δ₃ * (n : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hδn_gt : 3 + δ / 4 < (δ / 4) * (n : ℝ) := by
    have hmul := mul_lt_mul_of_pos_left hn_gap hδ
    have hid : δ * ((16 + δ) / δ + 2) = 16 + 3 * δ := by field_simp [hδ.ne']; ring
    linarith
  have hd_qm : d (r, s) ≤ q ^ m := by
    rw [show s = n - r by omega]
    rcases le_or_gt δ (xiCrit Φ z w - (r : ℝ) / (n : ℝ)) with hleft | hnot_left
    · have hr_hi : (r : ℝ) ≤ (xiCrit Φ z w - δ) * (n : ℝ) := by
        have hle_div : (r : ℝ) / (n : ℝ) ≤ xiCrit Φ z w - δ := by linarith
        simpa [div_mul_cancel₀ _ hn_pos.ne'] using mul_le_mul_of_nonneg_right hle_div hn_pos.le
      have hrm_lo : (xiCrit Φ z w - 3 * δ₁) * ((n + 1 : ℕ) : ℝ) ≤
          ((rMaxLeft d n + 1 : ℕ) : ℝ) := by
        have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        exact (le_div_iff₀ hn1_pos).mp (by linarith [(abs_le.mp hloc_L).1])
      have hstep_all : ((r + m : ℕ) : ℝ) < (rMaxLeft d n : ℝ) - δ₂ * (n : ℝ) - 1 := by
        push_cast at hrm_lo ⊢; dsimp [δ₁, δ₂, δ₃] at hrm_lo hm_lt ⊢; linarith [hξc_mem.1]
      have hrm_le_n : (rMaxLeft d n : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (rMaxLeft_le d n)
      have hrm_nat : r + m ≤ n := by
        have : ((r + m : ℕ) : ℝ) < (n : ℝ) := by linarith [mul_nonneg hδ₂.le hn_pos.le]
        exact (Nat.cast_lt.mp this).le
      exact (equil_chain_left hQ hc (hN_sec n hn_sec) hz hw hδ₂ m r hrm_nat fun j hj ↦ by
        have : (j : ℝ) < (m : ℝ) := Nat.cast_lt.mpr hj
        push_cast at hstep_all; linarith).trans
        (mul_le_of_le_one_right (pow_nonneg hq_pos.le m) (hd_le1 (r + m) hrm_nat))
    · have hright : δ ≤ (r : ℝ) / (n : ℝ) - xiCrit Φ z w := by
        rcases le_abs.mp habs with h1 | h2 <;> linarith
      have hr_lo : (xiCrit Φ z w + δ) * (n : ℝ) ≤ (r : ℝ) := by
        simpa [div_mul_cancel₀ _ hn_pos.ne'] using
          mul_le_mul_of_nonneg_right (by linarith : xiCrit Φ z w + δ ≤ (r : ℝ) / (n : ℝ)) hn_pos.le
      have hrM_hi :
          ((rMaxRight d n + 1 : ℕ) : ℝ) ≤ (xiCrit Φ z w + 3 * δ₁) * ((n + 1 : ℕ) : ℝ) := by
        have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        exact (div_le_iff₀ hn1_pos).mp (by linarith [(abs_le.mp hloc_R).2])
      have hstep_all : (rMaxRight d n : ℝ) + δ₂ * (n : ℝ) + 1 < (r : ℝ) - (m : ℝ) := by
        push_cast at hrM_hi; dsimp [δ₁, δ₂, δ₃] at hrM_hi hm_lt ⊢; linarith [hξc_mem.2]
      have hm_le_r : m ≤ r := by
        have hrM_nn : (0 : ℝ) ≤ (rMaxRight d n : ℝ) := Nat.cast_nonneg _
        have : (m : ℝ) < (r : ℝ) := by linarith [mul_nonneg hδ₂.le hn_pos.le]
        exact (Nat.cast_lt.mp this).le
      exact (equil_chain_right hQ hc (hN_sec n hn_sec) hz hw hδ₂ m r hm_le_r (by omega)
        fun j hj ↦ by
          rw [Nat.cast_sub (by omega : j ≤ r)]
          have : (j : ℝ) < (m : ℝ) := Nat.cast_lt.mpr hj
          linarith).trans
        (mul_le_of_le_one_right (pow_nonneg hq_pos.le m) (hd_le1 (r - m) (by omega)))
  have hd_pos : 0 < d (r, s) := by
    change 0 < equil Q z w (r, s); rw [equil_apply]
    exact mul_pos (mul_pos (pow_pos hz _) (pow_pos hw _)) (hQ _ hp)
  refine (div_le_iff₀ hn_pos).mpr ?_
  calc Real.log (d (r, s)) ≤ Real.log (q ^ m) := Real.log_le_log hd_pos hd_qm
    _ = (m : ℝ) * Real.log q := Real.log_pow q m
    _ ≤ (δ₃ * (n : ℝ)) * Real.log q := mul_le_mul_of_nonpos_right hm_ge hlogq_neg.le
    _ = -ε * (n : ℝ) := by dsimp [ε]; ring

/-- Off-ray truncation set $\Gamma_{M,\delta} = \{(r, s) \in \Omega \mid r + s \le M \text{ or }
|r / (r + s) - \xi_{\mathrm{crit}}(z, w)| \ge \delta\}$. -/
@[expose]
def critDirectionGamma (Φ : ℝ → ℝ) (z w : ℝ) (M : ℕ) (δ : ℝ) : Set (ℕ × ℕ) :=
  {p : ℕ × ℕ | p ∈ Omega ∧ (p.1 + p.2 ≤ M ∨ |(p.1 : ℝ) / ((p.1 + p.2 : ℕ) : ℝ) - xiCrit Φ z w| ≥ δ)}

lemma critDirectionGamma_def (Φ : ℝ → ℝ) (z w : ℝ) (M : ℕ) (δ : ℝ) :
    critDirectionGamma Φ z w M δ =
      {p : ℕ × ℕ | p ∈ Omega ∧
        (p.1 + p.2 ≤ M ∨ |(p.1 : ℝ) / ((p.1 + p.2 : ℕ) : ℝ) - xiCrit Φ z w| ≥ δ)} := rfl

@[simp]
lemma mem_critDirectionGamma_iff {Φ : ℝ → ℝ} {z w : ℝ} {M : ℕ} {δ : ℝ} {p : ℕ × ℕ} :
    p ∈ critDirectionGamma Φ z w M δ ↔
      p ∈ Omega ∧ (p.1 + p.2 ≤ M ∨ |(p.1 : ℝ) / ((p.1 + p.2 : ℕ) : ℝ) - xiCrit Φ z w| ≥ δ) :=
  Iff.rfl

/-- Equivalence between the absolute-value cone complement and `∉ Metric.ball (xiCrit Φ z w) δ`. -/
lemma critDirectionGamma_eq_notMem_ball (Φ : ℝ → ℝ) (z w : ℝ) (M : ℕ) (δ : ℝ) :
    critDirectionGamma Φ z w M δ =
      {p : ℕ × ℕ | p ∈ Omega ∧
        (p.1 + p.2 ≤ M ∨ (p.1 : ℝ) / ((p.1 + p.2 : ℕ) : ℝ) ∉ Metric.ball (xiCrit Φ z w) δ)} := by
  ext p; simp only [mem_critDirectionGamma_iff, Metric.mem_ball, Real.dist_eq, not_lt]; rfl

private lemma tsum_subtype_mono {α : Type*} {S₁ S₂ : Set α} (hsub : S₁ ⊆ S₂)
    {g : α → ℝ} (hnn : ∀ x ∈ S₂, 0 ≤ g x) (hsum₂ : Summable (fun q : S₂ ↦ g q.1)) :
    ∑' p : S₁, g p.1 ≤ ∑' q : S₂, g q.1 := by
  let emb : S₁ ↪ S₂ := ⟨Set.inclusion hsub, Set.inclusion_injective hsub⟩
  have hsum₁ : Summable (fun p : S₁ ↦ g p.1) := hsum₂.comp_injective emb.injective
  refine le_of_tendsto hsum₁.hasSum (eventually_atTop.mpr ⟨∅, fun F _ ↦ ?_⟩)
  rw [show ∑ p ∈ F, g p.1 = ∑ q ∈ F.map emb, g q.1 by rw [Finset.sum_map]; rfl]
  exact hsum₂.sum_le_tsum (F.map emb) fun q _ ↦ hnn q.1 q.2

/-- Concentration of excess cluster mass on the critical direction: for any minimizing sequence
$(c^n) \subset X^+_{\rho,\sigma}$ of $H[\cdot \mid \bar{c}^{z,w}]$, every $M \in \mathbb{N}$, and
every $\delta > 0$, the weighted $\ell^1$ error outside the $\delta$-cone around `xiCrit Φ z w` (and
up to size $M$) converges to $0$. -/
theorem massConcentrationOnCritDirection {Q : ℕ × ℕ → ℝ} {Φ : ℝ → ℝ} {f g : ℕ × ℕ → ℝ}
    (hG : HasGibbsFreeEnergyDecomp Q Φ f g) {ρ σ z w : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ)
    (hLim : IsSteadyStateLimit Q ρ σ z w)
    {cSeq : ℕ → ℕ × ℕ → ℝ} (hcSeq : ∀ n, InXPlusMass ρ σ (cSeq n))
    (hH : Tendsto (fun n ↦ relEntropy (cSeq n) (equil Q z w)) atTop (nhds 0))
    (M : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    let critGamma := {p : ℕ × ℕ | p ∈ Omega ∧
      (p.1 + p.2 ≤ M ∨ |(p.1 : ℝ) / ((p.1 + p.2 : ℕ) : ℝ) - xiCrit Φ z w| ≥ δ)}
    Tendsto (fun n ↦ ∑' p : critGamma,
      ((p.1.1 + p.1.2 : ℕ) : ℝ) * |cSeq n p.1 - equil Q z w p.1|) atTop (nhds 0) := by
  intro critGamma
  obtain ⟨hz, hw, hzw, _⟩ := isSteadyStateLimit_def.mp hLim
  have heq := (mem_regionOfExistence_iff.mp hzw).2.2
  obtain ⟨ε, hε_pos, K₀, hK₀⟩ := exists_log_equil_off_xiCrit_le hG hz hw hzw hδ
  let M' : ℕ := max M K₀
  let subGamma : Set (ℕ × ℕ) := {p : ℕ × ℕ | p ∈ Omega ∧
    (p.1 + p.2 ≤ M' ∨ Real.log (equil Q z w p) / ((p.1 + p.2 : ℕ) : ℝ) ≤ -ε)}
  have hsub : critGamma ⊆ subGamma := fun p ⟨hp_om, hcond⟩ ↦ by
    refine ⟨hp_om, ?_⟩
    by_cases hle : p.1 + p.2 ≤ M'
    · exact Or.inl hle
    · have hgtK : K₀ < p.1 + p.2 := lt_of_le_of_lt (le_max_right M K₀) (Nat.lt_of_not_ge hle)
      have hnotM : ¬ (p.1 + p.2 ≤ M) := fun hm ↦ hle (hm.trans (le_max_left M K₀))
      exact Or.inr (hK₀ p hp_om hgtK (hcond.resolve_left hnotM))
  have htend_sub : Tendsto (fun n ↦ ∑' q : subGamma,
      ((q.1.1 + q.1.2 : ℕ) : ℝ) * |cSeq n q.1 - equil Q z w q.1|) atTop (nhds 0) :=
    ((steadyStateMinimising (hasRootBounds_of_gibbs hG) hρ hσ hLim).2 cSeq hcSeq hH).2 M' hε_pos
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_sub
    (fun _ ↦ tsum_nonneg fun _ ↦ mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)) fun n ↦ ?_
  have hsum_sub : Summable (fun q : subGamma ↦
      ((q.1.1 + q.1.2 : ℕ) : ℝ) * |cSeq n q.1 - equil Q z w q.1|) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))
      (fun q ↦ ?_) (((hcSeq n).1.summable_weighted.add heq.summable_weighted).comp_injective
        (Set.inclusion_injective (s := subGamma) (t := Omega) fun r hr ↦ hr.1))
    have hle : |cSeq n q.1 - equil Q z w q.1| ≤ cSeq n q.1 + equil Q z w q.1 := by
      linarith [abs_sub (cSeq n q.1) (equil Q z w q.1),
        abs_of_nonneg ((hcSeq n).1.nonneg q.2.1), abs_of_nonneg (heq.nonneg q.2.1)]
    simpa [Set.inclusion, mul_add] using
      mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg (q.1.1 + q.1.2))
  exact tsum_subtype_mono (S₁ := critGamma) (S₂ := subGamma)
    (g := fun p ↦ ((p.1 + p.2 : ℕ) : ℝ) * |cSeq n p - equil Q z w p|) hsub
    (fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)) hsum_sub

/-- Ball-complement formulation of `massConcentrationOnCritDirection` over
$\{(r, s) \in \Omega \mid r + s \le M \text{ or } r / (r + s) \notin
B_\delta(\xi_{\mathrm{crit}})\}$. -/
theorem massConcentrationOnCritDirection_ball {Q : ℕ × ℕ → ℝ} {Φ : ℝ → ℝ} {f g : ℕ × ℕ → ℝ}
    (hG : HasGibbsFreeEnergyDecomp Q Φ f g) {ρ σ z w : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ)
    (hLim : IsSteadyStateLimit Q ρ σ z w)
    {cSeq : ℕ → ℕ × ℕ → ℝ} (hcSeq : ∀ n, InXPlusMass ρ σ (cSeq n))
    (hH : Tendsto (fun n ↦ relEntropy (cSeq n) (equil Q z w)) atTop (nhds 0))
    (M : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    let critGammaBall := {p : ℕ × ℕ | p ∈ Omega ∧
      (p.1 + p.2 ≤ M ∨ (p.1 : ℝ) / ((p.1 + p.2 : ℕ) : ℝ) ∉ Metric.ball (xiCrit Φ z w) δ)}
    Tendsto (fun n ↦ ∑' p : critGammaBall,
      ((p.1.1 + p.1.2 : ℕ) : ℝ) * |cSeq n p.1 - equil Q z w p.1|) atTop (nhds 0) := by
  intro critGammaBall
  have heq : critGammaBall = {p : ℕ × ℕ | p ∈ Omega ∧
      (p.1 + p.2 ≤ M ∨ |(p.1 : ℝ) / ((p.1 + p.2 : ℕ) : ℝ) - xiCrit Φ z w| ≥ δ)} := by
    have h := (critDirectionGamma_eq_notMem_ball Φ z w M δ).symm
    rwa [critDirectionGamma_def] at h
  have ht := massConcentrationOnCritDirection hG hρ hσ hLim hcSeq hH M hδ
  dsimp only at ht
  rwa [heq]

end Papers.arxiv_2609_29891
