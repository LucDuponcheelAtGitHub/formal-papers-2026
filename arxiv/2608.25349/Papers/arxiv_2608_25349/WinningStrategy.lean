module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mumtaz Hussain, David Simmons, "Well and
   badly approximable sets, and rapid winning", arXiv:2608.25349v2,
   https://arxiv.org/abs/2608.25349v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Papers.arxiv_2608_25349.CantorSchedule
public import Papers.arxiv_2608_25349.Defs

import Papers.arxiv_2608_25349.CombinedStrategy
import Papers.arxiv_2608_25349.Dimension
import Papers.arxiv_2608_25349.Khintchine

/-!
# Strong $\Psi$-Rapid Winning and the Jarník--Besicovitch Dimension Theorem

This module proves the main strong $\Psi$-rapid winning theorems (Subsection 4.3,
`\label{subsec:completion}`, Theorem 1.9 `\label{thm:main}`) and deduces the Hausdorff dimension
of $\mathcal{W}(\tau) \cap \Bad^\gamma$ (Section 5, `\label{sec:dimension}`, Theorem 1.3
`\label{cor:jb}`) from `arXiv:2608.25349`.

## Main declarations

- `isStrongPsiRapidWinningOn_of_le_gauge`: monotonicity of strong $\Psi$-rapid winning under
  asymptotic gauge comparison $c \Psi_2(\rho) \le \Psi_1(\rho)$ on $(0, \rho_1]$.
- `theorem_main_fixed_beta`: fixed-$(\alpha, \beta)$ strong $\Psi_\psi$-rapid winning of
  $\mathcal{W}(\psi) \cap \Bad^\gamma$ for every nonzero $\gamma \in \mathbb{R}/\mathbb{Z}$
  and every positive $\psi : \mathbb{N} \to (0, \infty)$.
- `theorem_main_window_comparable`: eventual strong $\Psi_\psi$-rapid winning for any
  window-comparable positive approximation function $\psi$.
- `theorem_main_rpow` and `theorem_main_rpowGauge`: eventual strong rapid winning of
  $\mathcal{W}(\tau) \cap \Bad^\gamma$ for $\tau \ge 1$ under both the denominator-window gauge
  and the power-law gauge $\rho^{(\tau - 1) / 2}$.
- `theorem_jarnik_besicovitch_inter_inhomBad`: Hausdorff dimension identity
  $\dim_{\mathrm{H}}(\mathcal{W}(\tau) \cap \Bad^\gamma) = 2 / (\tau + 1)$ for all
  $\gamma \in (\mathbb{R}/\mathbb{Z}) \setminus \{0\}$ and $\tau \ge 1$.
- `theorem_main_and_jb_nonvacuous`: concrete joint non-vacuity witness at
  $\gamma = 1/2 \bmod 1$, $\tau = 2$, and $I_0 = [0, 1]$.

## Source correspondence

- Theorem 1.9 (`\label{thm:main}`, Subsection 4.3 `\label{subsec:completion}`):
  `theorem_main_fixed_beta`, `theorem_main_window_comparable`, `theorem_main_rpow`,
  `theorem_main_rpowGauge`.
- Theorem 1.3 (`\label{cor:jb}`, Section 5 `\label{sec:dimension}`):
  `theorem_jarnik_besicovitch_inter_inhomBad`.

## Axioms

All results in this module are proved under standard Lean axioms.

## Formalization notes

See `Papers/arxiv-2608.25349/MainErrata.lean` for the exact sharpness boundaries of Theorem 1.9 at
$\gamma = 0$ and for non-window-comparable lacunary $\psi$ with fixed $(a, b)$ across all $\beta$.
-/

public section

open Filter Metric Set Topology

namespace Papers.arxiv_2608_25349

/-! ### Gauge Comparison Monotonicity and Circle Lifting -/

section GaugeComparison

/-- Monotonicity of strong $\Psi$-rapid winning under asymptotic gauge comparison: if
$0 < \Psi_2(\rho)$ and $c \Psi_2(\rho) \le \Psi_1(\rho)$ on $(0, \rho_1]$ with $c > 0$, then
every strong $(\Psi_1, \alpha, \beta)$-rapid winning set is strong $(\Psi_2, \alpha, \beta)$-rapid
winning. -/
theorem isStrongPsiRapidWinningOn_of_le_gauge {Ψ₁ Ψ₂ : ℝ → ℝ} {α β c ρ₁ : ℝ} {I₀ S : Set ℝ}
    (hc : 0 < c) (hρ₁ : 0 < ρ₁)
    (hpos : ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ₁ → 0 < Ψ₂ ρ)
    (hle : ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ₁ → c * Ψ₂ ρ ≤ Ψ₁ ρ)
    (hwin : IsStrongPsiRapidWinningOn Ψ₁ α β I₀ S) :
    IsStrongPsiRapidWinningOn Ψ₂ α β I₀ S := by
  obtain ⟨σ, hσ_leg, hσ_win⟩ := isStrongPsiRapidWinningOn_iff.mp hwin
  refine isStrongPsiRapidWinningOn_iff.mpr ⟨σ, hσ_leg, fun B hplay ↦ ?_⟩
  have hw1 := aliceWinsPlay_iff.mp (hσ_win B hplay)
  rw [aliceWinsPlay_iff]
  by_cases hr : Tendsto (fun n ↦ (B n).radius) atTop (𝓝 0)
  · rcases hw1 with hnr | hnotrapid | hmem
    · exact False.elim (hnr hr)
    · right; left
      intro hrapid2
      apply hnotrapid
      have hBpos : ∀ n : ℕ, 0 < (B n).radius ∧ 0 < (B n).alpha := by
        intro n
        rcases isLegalPlay_iff.mp hplay with ⟨h0, _, hB⟩
        rcases n with _ | n
        · have h0' := isLegalBobInit_iff.mp h0
          exact ⟨h0'.2.1, h0'.2.2.1⟩
        · have hB' := isLegalBobNext_iff.mp (hB n)
          exact ⟨hB'.2.2.1, hB'.2.2.2.1⟩
      have hev_le : ∀ᶠ n : ℕ in atTop, (B n).radius ≤ ρ₁ :=
        (hr.eventually (Iio_mem_nhds hρ₁)).mono fun _ hn ↦ hn.le
      have hnn1 : ∀ᶠ n : ℕ in atTop, 0 ≤ (B n).alpha / Ψ₁ (B n).radius := by
        refine hev_le.mono fun n hn ↦ ?_
        have h2 := hpos (B n).radius (hBpos n).1 hn
        have h1 : 0 < Ψ₁ (B n).radius :=
          lt_of_lt_of_le (mul_pos hc h2) (hle (B n).radius (hBpos n).1 hn)
        exact div_nonneg (hBpos n).2.le h1.le
      have hnn2 : ∀ᶠ n : ℕ in atTop, 0 ≤ (B n).alpha / Ψ₂ (B n).radius :=
        hev_le.mono fun n hn ↦
          div_nonneg (hBpos n).2.le (hpos (B n).radius (hBpos n).1 hn).le
      rw [isPsiRapidPlay_iff_of_eventually_nonneg hnn2] at hrapid2
      rw [isPsiRapidPlay_iff_of_eventually_nonneg hnn1]
      intro ε hε
      have hfreq := hrapid2 (c * ε) (mul_pos hc hε)
      refine (hfreq.and_eventually hev_le).mono fun n ⟨hn2, hrad⟩ ↦ ?_
      have h2 := hpos (B n).radius (hBpos n).1 hrad
      have h12 := hle (B n).radius (hBpos n).1 hrad
      calc (B n).alpha / Ψ₁ (B n).radius
          ≤ (B n).alpha / (c * Ψ₂ (B n).radius) :=
            div_le_div_of_nonneg_left (hBpos n).2.le (mul_pos hc h2) h12
        _ = c⁻¹ * ((B n).alpha / Ψ₂ (B n).radius) := by field_simp [hc.ne', h2.ne']
        _ ≤ c⁻¹ * (c * ε) := mul_le_mul_of_nonneg_left hn2 (inv_nonneg.mpr hc.le)
        _ = ε := by field_simp [hc.ne']
    · exact Or.inr (Or.inr hmem)
  · exact Or.inl hr

/-- Any nonzero element $\gamma \in \mathbb{R}/\mathbb{Z}$ lifts to a non-integer real
representative $\gamma_0 \in \mathbb{R} \setminus \mathbb{Z}$. -/
private theorem exists_rep_not_int_of_ne_zero {γ : UnitAddCircle} (hγ : γ ≠ 0) :
    ∃ γ₀ : ℝ, (γ₀ : UnitAddCircle) = γ ∧ ∀ m : ℤ, γ₀ ≠ (m : ℝ) := by
  obtain ⟨γ₀, rfl⟩ := Quotient.exists_rep γ
  refine ⟨γ₀, rfl, fun m hm ↦ hγ ?_⟩
  rw [hm]
  change ((m : ℝ) : UnitAddCircle) = 0
  rw [QuotientAddGroup.eq_zero_iff]
  exact ⟨m, by simp [zsmul_eq_mul]⟩

/-- Two-sided asymptotic bounds for the denominator-window infimum of the power-law function
$q \mapsto q^{-\tau}$ when $\tau \ge 1$. -/
private theorem denomWindowInf_rpow_bounds {τ a b : ℝ} (hτ : 1 ≤ τ) (ha : 0 < a) (hab : a < b) :
    ∃ Q₁ > (0 : ℝ), ∀ Q : ℝ, Q₁ ≤ Q →
      b ^ (1 - τ) * Q ^ (1 - τ) ≤ denomWindowInf (fun q : ℕ ↦ (q : ℝ) ^ (-τ)) a b Q ∧
        denomWindowInf (fun q : ℕ ↦ (q : ℝ) ^ (-τ)) a b Q ≤ a ^ (1 - τ) * Q ^ (1 - τ) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hb : 0 < b := ha.trans hab
  have hexp : 1 - τ ≤ 0 := by linarith
  refine ⟨max (2 / a) (2 / (b - a)), lt_of_lt_of_le (div_pos two_pos ha) (le_max_left _ _),
    fun Q hQ ↦ ?_⟩
  have hQa : 2 / a ≤ Q := (le_max_left _ _).trans hQ
  have hQba : 2 / (b - a) ≤ Q := (le_max_right _ _).trans hQ
  have hQ_pos : 0 < Q := lt_of_lt_of_le (div_pos two_pos ha) hQa
  have haQ_ge : 2 ≤ a * Q := by have := (div_le_iff₀ ha).mp hQa; linarith
  have hbaQ_ge : 2 ≤ (b - a) * Q := by have := (div_le_iff₀ hba).mp hQba; linarith
  let q₀ : ℕ := Nat.ceil (a * Q)
  have hq₀a : a * Q ≤ (q₀ : ℝ) := Nat.le_ceil (a * Q)
  have hq₀b : (q₀ : ℝ) ≤ b * Q := by
    have hlt : (q₀ : ℝ) < a * Q + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have hq₀1 : 1 ≤ q₀ := by
    have : (1 : ℝ) ≤ (q₀ : ℝ) := by linarith
    exact_mod_cast this
  have hmul_eq : ∀ q : ℕ, 1 ≤ q → (q : ℝ) * (q : ℝ) ^ (-τ) = (q : ℝ) ^ (1 - τ) := by
    intro q hq
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
    calc (q : ℝ) * (q : ℝ) ^ (-τ)
        = (q : ℝ) ^ (1 : ℝ) * (q : ℝ) ^ (-τ) := by rw [Real.rpow_one]
      _ = (q : ℝ) ^ ((1 : ℝ) + (-τ)) := (Real.rpow_add hq_pos 1 (-τ)).symm
      _ = (q : ℝ) ^ (1 - τ) := by ring_nf
  constructor
  · refine le_denomWindowInf ⟨q₀, hq₀1, hq₀a, hq₀b⟩ fun q hq1 _ hqb ↦ ?_
    rw [hmul_eq q hq1, ← Real.mul_rpow hb.le hQ_pos.le]
    exact Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr (by omega)) hqb hexp
  · have hψ_nn : ∀ q : ℕ, 1 ≤ q → 0 ≤ (q : ℝ) ^ (-τ) := fun q hq ↦
      (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) (-τ)).le
    calc denomWindowInf (fun q : ℕ ↦ (q : ℝ) ^ (-τ)) a b Q
        ≤ (q₀ : ℝ) * (q₀ : ℝ) ^ (-τ) := denomWindowInf_le_mul_apply hψ_nn hq₀1 hq₀a hq₀b
      _ = (q₀ : ℝ) ^ (1 - τ) := hmul_eq q₀ hq₀1
      _ ≤ (a * Q) ^ (1 - τ) :=
          Real.rpow_le_rpow_of_nonpos (mul_pos ha hQ_pos) hq₀a hexp
      _ = a ^ (1 - τ) * Q ^ (1 - τ) := Real.mul_rpow ha.le hQ_pos.le

end GaugeComparison

/-! ### Main Strong $\Psi$-Rapid Winning Theorems and Hausdorff Dimension -/

section MainTheorems

/-- Fixed-$(\alpha, \beta)$ strong $\Psi$-rapid winning theorem: for any $0 < \alpha < 1/4$ and
$0 < \beta < 1$, there exist window constants $0 < a < b$ and scale factor $c_* > 0$
(independent of $\gamma$, $\psi$, $a_0$, and $b_0$) such that
$\mathcal{W}(\psi) \cap \Bad^\gamma$ is strong $(\Psi_\psi, \alpha, \beta)$-rapid winning on
$[a_0, b_0]$ for every nonzero $\gamma \in \mathbb{R}/\mathbb{Z}$, every positive
$\psi : \mathbb{N} \to (0, \infty)$, and every nondegenerate interval $[a_0, b_0]$. -/
theorem theorem_main_fixed_beta {α β : ℝ} (hα0 : 0 < α) (hα4 : α < 1 / 4)
    (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ a b cStar : ℝ, 0 < a ∧ a < b ∧ 0 < cStar ∧
      ∀ (γ : UnitAddCircle), γ ≠ 0 →
        ∀ (ψ : ℕ → ℝ), (∀ q, 1 ≤ q → 0 < ψ q) →
          ∀ {a₀ b₀ : ℝ}, a₀ < b₀ →
            IsStrongPsiRapidWinningOn (rapidGaugeOfApprox ψ a b cStar) α β (Set.Icc a₀ b₀)
              (wellApproxSet ψ ∩ inhomBadCircleSet γ) := by
  obtain ⟨a, b, cStar, ha, hab, hc, hwin⟩ :=
    isStrongPsiRapidWinningOn_wellApprox_inter_inhomBad hα0 hα4 hβ0 hβ1
  refine ⟨a, b, cStar, ha, hab, hc, fun γ hγ ψ hψ a₀ b₀ _ ↦ ?_⟩
  obtain ⟨γ₀, rfl, hγ₀⟩ := exists_rep_not_int_of_ne_zero hγ
  simpa [inhomBadCircleSet_coe] using hwin γ₀ hγ₀ ψ hψ (Set.Icc a₀ b₀)

/-- Eventual strong $\Psi$-rapid winning for window-comparable approximation functions: if
$\gamma \in (\mathbb{R}/\mathbb{Z}) \setminus \{0\}$, $0 < a < b$, $c_* > 0$, $a_0 < b_0$,
$\psi > 0$ on $\mathbb{N}_{\ge 1}$, and every denominator window $[a' Q, b' Q]$ asymptotically
dominates $c \Phi_\psi(a, b; Q)$, then $\mathcal{W}(\psi) \cap \Bad^\gamma$ is eventually strong
$\Psi_\psi$-rapid winning on $[a_0, b_0]$. -/
theorem theorem_main_window_comparable {γ : UnitAddCircle} (hγ : γ ≠ 0)
    {a b cStar a₀ b₀ : ℝ} (ha : 0 < a) (hab : a < b) (hc : 0 < cStar) (hab₀ : a₀ < b₀)
    {ψ : ℕ → ℝ} (hψ : ∀ q, 1 ≤ q → 0 < ψ q)
    (hcomp : ∀ a' b' : ℝ, 0 < a' → a' < b' →
      ∃ c > (0 : ℝ), ∃ Q₀ > (0 : ℝ),
        ∀ Q : ℝ, Q₀ ≤ Q → c * denomWindowInf ψ a b Q ≤ denomWindowInf ψ a' b' Q) :
    IsEventuallyStrongPsiRapidWinningOn (rapidGaugeOfApprox ψ a b cStar) (Set.Icc a₀ b₀)
      (wellApproxSet ψ ∩ inhomBadCircleSet γ) := by
  rw [isEventuallyStrongPsiRapidWinningOn_iff]
  refine ⟨1 / 8, by norm_num, by norm_num, 1, zero_lt_one, fun β hβ0 hβ1 ↦ ?_⟩
  obtain ⟨a', b', cStar', ha', hab', hc', hwin⟩ :=
    theorem_main_fixed_beta (α := 1 / 8) (β := β) (by norm_num) (by norm_num) hβ0 hβ1
  have hwin' := hwin γ hγ ψ hψ hab₀
  obtain ⟨c, hc_pos, Q₀, hQ₀, hdom⟩ := hcomp a' b' ha' hab'
  obtain ⟨ρ₀, hρ₀, hpos₂⟩ := exists_pos_rapidGaugeOfApprox hψ ha hab hc
  let ρ₁ : ℝ := min ρ₀ (Q₀ ^ (-2 : ℝ))
  have hρ₁ : 0 < ρ₁ := lt_min hρ₀ (Real.rpow_pos_of_pos hQ₀ (-2))
  let c₁ : ℝ := cStar' * c / cStar
  have hc₁ : 0 < c₁ := div_pos (mul_pos hc' hc_pos) hc
  refine isStrongPsiRapidWinningOn_of_le_gauge hc₁ hρ₁
    (fun ρ hρ hρ_le ↦ hpos₂ ρ hρ (hρ_le.trans (min_le_left _ _)))
    (fun ρ hρ hρ_le ↦ ?_) hwin'
  have hQ_ge : Q₀ ≤ ρ ^ (-(1 / 2 : ℝ)) := by
    have hpow : (Q₀ ^ (-2 : ℝ)) ^ (-(1 / 2 : ℝ)) = Q₀ := by
      rw [← Real.rpow_mul hQ₀.le]; norm_num
    calc Q₀ = (Q₀ ^ (-2 : ℝ)) ^ (-(1 / 2 : ℝ)) := hpow.symm
      _ ≤ ρ ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hρ (hρ_le.trans (min_le_right _ _)) (by norm_num)
  rw [rapidGaugeOfApprox_def, rapidGaugeOfApprox_def]
  have hmul : c₁ * (cStar * denomWindowInf ψ a b (ρ ^ (-(1 / 2 : ℝ)))) =
      cStar' * (c * denomWindowInf ψ a b (ρ ^ (-(1 / 2 : ℝ)))) := by
    dsimp only [c₁]
    field_simp [hc.ne']
  rw [hmul]
  exact mul_le_mul_of_nonneg_left (hdom _ hQ_ge) hc'.le

/-- Eventual strong rapid winning of $\mathcal{W}(\tau) \cap \Bad^\gamma$ under the
denominator-window gauge `rapidGaugeOfApprox (fun q ↦ (q : ℝ) ^ (-τ)) a b cStar`. -/
theorem theorem_main_rpow {γ : UnitAddCircle} (hγ : γ ≠ 0) {τ a b cStar a₀ b₀ : ℝ}
    (hτ : 1 ≤ τ) (ha : 0 < a) (hab : a < b) (hc : 0 < cStar) (hab₀ : a₀ < b₀) :
    IsEventuallyStrongPsiRapidWinningOn
      (rapidGaugeOfApprox (fun q : ℕ ↦ (q : ℝ) ^ (-τ)) a b cStar) (Set.Icc a₀ b₀)
      (wellApproxRpow τ ∩ inhomBadCircleSet γ) := by
  rw [wellApproxRpow_def]
  have hψ : ∀ q : ℕ, 1 ≤ q → 0 < (q : ℝ) ^ (-τ) := fun q hq ↦
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) (-τ)
  refine theorem_main_window_comparable hγ ha hab hc hab₀ hψ fun a' b' ha' hab' ↦ ?_
  obtain ⟨Q₁, hQ₁, hbd⟩ := denomWindowInf_rpow_bounds hτ ha hab
  obtain ⟨Q₂, hQ₂, hbd'⟩ := denomWindowInf_rpow_bounds hτ ha' hab'
  have hb' : 0 < b' := ha'.trans hab'
  let c : ℝ := b' ^ (1 - τ) / a ^ (1 - τ)
  have hc_pos : 0 < c := div_pos (Real.rpow_pos_of_pos hb' _) (Real.rpow_pos_of_pos ha _)
  refine ⟨c, hc_pos, max Q₁ Q₂, lt_of_lt_of_le hQ₁ (le_max_left _ _), fun Q hQ ↦ ?_⟩
  have h1 := (hbd Q ((le_max_left _ _).trans hQ)).2
  have h2 := (hbd' Q ((le_max_right _ _).trans hQ)).1
  have ha_pow_pos : 0 < a ^ (1 - τ) := Real.rpow_pos_of_pos ha _
  calc c * denomWindowInf (fun q : ℕ ↦ (q : ℝ) ^ (-τ)) a b Q
      ≤ c * (a ^ (1 - τ) * Q ^ (1 - τ)) := mul_le_mul_of_nonneg_left h1 hc_pos.le
    _ = b' ^ (1 - τ) * Q ^ (1 - τ) := by
        dsimp only [c]; field_simp [ha_pow_pos.ne']
    _ ≤ denomWindowInf (fun q : ℕ ↦ (q : ℝ) ^ (-τ)) a' b' Q := h2

/-- Eventual strong rapid winning of $\mathcal{W}(\tau) \cap \Bad^\gamma$ under the power-law
gauge `rpowGauge ((τ - 1) / 2)`. -/
theorem theorem_main_rpowGauge {γ : UnitAddCircle} (hγ : γ ≠ 0) {τ a₀ b₀ : ℝ}
    (hτ : 1 ≤ τ) (hab₀ : a₀ < b₀) :
    IsEventuallyStrongPsiRapidWinningOn (rpowGauge ((τ - 1) / 2)) (Set.Icc a₀ b₀)
      (wellApproxRpow τ ∩ inhomBadCircleSet γ) := by
  have hwin := theorem_main_rpow hγ hτ (a := 1) (b := 2) (cStar := 1)
    zero_lt_one one_lt_two zero_lt_one hab₀
  obtain ⟨Q₁, hQ₁, hbd⟩ := denomWindowInf_rpow_bounds hτ zero_lt_one one_lt_two
  let ρ₁ : ℝ := Q₁ ^ (-2 : ℝ)
  have hρ₁ : 0 < ρ₁ := Real.rpow_pos_of_pos hQ₁ (-2)
  have hcomp : ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ₁ →
      (2 : ℝ) ^ (1 - τ) * ρ ^ ((τ - 1) / 2) ≤
        rapidGaugeOfApprox (fun q : ℕ ↦ (q : ℝ) ^ (-τ)) 1 2 1 ρ ∧
      rapidGaugeOfApprox (fun q : ℕ ↦ (q : ℝ) ^ (-τ)) 1 2 1 ρ ≤
        (1 : ℝ) * ρ ^ ((τ - 1) / 2) := by
    intro ρ hρ hρ_le
    have hQ_ge : Q₁ ≤ ρ ^ (-(1 / 2 : ℝ)) := by
      have hpow : ρ₁ ^ (-(1 / 2 : ℝ)) = Q₁ := by
        dsimp only [ρ₁]; rw [← Real.rpow_mul hQ₁.le]; norm_num
      calc Q₁ = ρ₁ ^ (-(1 / 2 : ℝ)) := hpow.symm
        _ ≤ ρ ^ (-(1 / 2 : ℝ)) := Real.rpow_le_rpow_of_nonpos hρ hρ_le (by norm_num)
    have hpow_eq : (ρ ^ (-(1 / 2 : ℝ))) ^ (1 - τ) = ρ ^ ((τ - 1) / 2) := by
      rw [← Real.rpow_mul hρ.le]; congr 1; ring
    have h := hbd (ρ ^ (-(1 / 2 : ℝ))) hQ_ge
    rw [rapidGaugeOfApprox_def, one_mul]
    rw [hpow_eq, Real.one_rpow] at h
    exact h
  rw [isEventuallyStrongPsiRapidWinningOn_iff] at hwin ⊢
  obtain ⟨α, hα0, hα1, β₀, hβ₀, hβ⟩ := hwin
  refine ⟨α, hα0, hα1, β₀, hβ₀, fun β hβ0 hβ_lt ↦
    isStrongPsiRapidWinningOn_rpowGauge_of_comp (Real.rpow_pos_of_pos two_pos _) hρ₁ hcomp
      (hβ β hβ0 hβ_lt)⟩

/-- Hausdorff dimension of the intersection of $\tau$-approximable and inhomogeneously badly
approximable numbers: for every nonzero $\gamma \in \mathbb{R}/\mathbb{Z}$ and every $\tau \ge 1$,
$\dim_{\mathrm{H}}(\mathcal{W}(\tau) \cap \Bad^\gamma) = 2 / (\tau + 1)$. -/
theorem theorem_jarnik_besicovitch_inter_inhomBad {γ : UnitAddCircle} (hγ : γ ≠ 0)
    {τ : ℝ} (hτ : 1 ≤ τ) :
    dimH (wellApproxRpow τ ∩ inhomBadCircleSet γ) = ENNReal.ofReal (2 / (τ + 1)) := by
  refine le_antisymm ?_ ?_
  · calc dimH (wellApproxRpow τ ∩ inhomBadCircleSet γ)
        ≤ dimH (wellApproxRpow τ) := dimH_mono Set.inter_subset_left
      _ = ENNReal.ofReal (2 / (τ + 1)) := theorem_jarnik_besicovitch hτ
  · have hwin := theorem_main_rpowGauge hγ hτ (a₀ := 0) (b₀ := 1) zero_lt_one
    have hω : 0 ≤ (τ - 1) / 2 := by linarith
    have hlb := proposition_dimension zero_lt_one hω hwin
    have heq : 1 / (1 + (τ - 1) / 2) = 2 / (τ + 1) := by
      have hτ1 : τ + 1 ≠ 0 := by linarith
      field_simp [hτ1]; ring
    rwa [heq] at hlb

/-- Concrete joint non-vacuity witness at $\gamma = 1/2 \bmod 1$, $\tau = 2$, and
$I_0 = [0, 1]$: verifies $\gamma \ne 0$, the exact Hausdorff dimension $2 / 3$, and eventual
strong rapid winning for the gauge $\rho^{1/2}$. -/
theorem theorem_main_and_jb_nonvacuous :
    let γ : UnitAddCircle := ((1 / 2 : ℝ) : UnitAddCircle)
    γ ≠ 0 ∧
      dimH (wellApproxRpow 2 ∩ inhomBadCircleSet γ) = ENNReal.ofReal (2 / 3) ∧
      IsEventuallyStrongPsiRapidWinningOn (rpowGauge (1 / 2)) (Set.Icc (0 : ℝ) 1)
        (wellApproxRpow 2 ∩ inhomBadCircleSet γ) := by
  intro γ
  have hγ : γ ≠ 0 := by
    intro h0
    change ((1 / 2 : ℝ) : UnitAddCircle) = 0 at h0
    rw [QuotientAddGroup.eq_zero_iff] at h0
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp h0
    have hk' : (k : ℝ) = 1 / 2 := by simpa [zsmul_eq_mul] using hk
    have h2k : (2 * k : ℤ) = 1 := by
      have : ((2 * k : ℤ) : ℝ) = (1 : ℝ) := by push_cast; linarith
      exact_mod_cast this
    omega
  refine ⟨hγ, ?_, ?_⟩
  · have hdim := theorem_jarnik_besicovitch_inter_inhomBad hγ (τ := 2) (by norm_num)
    simpa [show (2 : ℝ) / (2 + 1) = 2 / 3 by norm_num] using hdim
  · have hwin := theorem_main_rpowGauge hγ (τ := 2) (a₀ := 0) (b₀ := 1) (by norm_num) zero_lt_one
    simpa [show ((2 : ℝ) - 1) / 2 = 1 / 2 by norm_num] using hwin

end MainTheorems

end Papers.arxiv_2608_25349
