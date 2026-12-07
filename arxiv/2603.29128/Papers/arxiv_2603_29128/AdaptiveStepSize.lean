module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Wei, Xufeng Cai, Jelena Diakonikolas,
   "Adaptive Delayed-Update Cyclic Algorithm for Variational Inequalities", arXiv:2603.29128
   (v1), https://arxiv.org/abs/2603.29128. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_29128.DelayedCyclicOp

/-!
# Complete, Simplified, and Online Adaptive Step-Size Rules

Formalization of the complete step-size conditions `(3.7)`, the known-`μ` and parameter-free
simplified step-size conditions `(3.8)`–`(3.9)` and Lemma 3.1 (proved in Appendix A), the concrete
numerical rule `(3.10)`, and the fully online adaptive `ADUCA` recurrence `(5.1)`
(`arXiv:2603.29128v1`, Section 3.2, Section 5, and Appendix A).

## Main declarations

- `Papers.arxiv_2603_29128.minDivInf`, `Papers.arxiv_2603_29128.CompleteStepSizeCond`,
  `Papers.arxiv_2603_29128.SimpleKnownMuStepCond`,
  `Papers.arxiv_2603_29128.SimpleUnknownMuStepCond`: guarded inverse cap under $x / 0 = +\infty$
  and complete/simplified adaptive step-size predicates.
- `Papers.arxiv_2603_29128.completeStepSizeCond_of_simpleKnownMu`,
  `Papers.arxiv_2603_29128.simpleKnownMu_of_simpleUnknownMu`,
  `Papers.arxiv_2603_29128.completeStepSizeCond_of_simpleUnknownMu`: Lemma 3.1 (simplified step
  sizes imply complete step-size conditions).
- `Papers.arxiv_2603_29128.aducaFullySpecStepRule`,
  `Papers.arxiv_2603_29128.completeStepSizeCond_of_fullySpecStepRule`: fully specified numerical
  step-size rule `(3.10)` for $(\beta, \gamma, \rho) = (4/5, 1/5, 6/5)$.
- `Papers.arxiv_2603_29128.aducaGlobalStepRule`, `Papers.arxiv_2603_29128.aducaOnlineA`,
  `Papers.arxiv_2603_29128.aducaOnlineU`, `Papers.arxiv_2603_29128.aducaOnlineV`: global
  step-size rule `(5.1)` and fully online `ADUCA` iterate sequences.

## Source correspondence

Read against `main.tex` (`arXiv:2603.29128v1`):

- `Eq. (3.7)` (`main.tex:840-852`): `minDivInf`,
  `CompleteStepSizeCond`, `completeStepSizeCond_iff_minDivInf`.
- Lemma 3.1 and `Eq. (3.8)`–`(3.9)` (`main.tex:858-864, 1455-1480`):
  `SimpleKnownMuStepCond`, `SimpleUnknownMuStepCond`, `completeStepSizeCond_of_simpleKnownMu`,
  `simpleKnownMu_of_simpleUnknownMu`, `completeStepSizeCond_of_simpleUnknownMu`.
- `Eq. (3.10)` (`main.tex:866-869`): `aducaFullySpecStepRule`,
  `aducaFullySpecStepRule_le_globalStepRule`, `completeStepSizeCond_of_fullySpecStepRule`.
- `Eq. (5.1)` (`main.tex:1150-1158`): `aducaGlobalStepRule`, `aducaOnlineA`,
  `aducaOnlineU`, `aducaOnlineV`, `completeStepSizeCond_aducaOnlineA`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_29128

open BigOperators
open scoped Matrix InnerProductSpace RealInnerProductSpace

/-! ### Complete and Simplified Adaptive Step-Size Conditions -/

/-- Guarded minimum $\min\{\mathrm{bound}, \mathrm{num} / \mathrm{denom}\}$ implementing the
convention $x / 0 = +\infty$ (`main.tex:648`). -/
def minDivInf (bound num denom : ℝ) : ℝ :=
  if 0 < denom then min bound (num / denom) else bound

theorem minDivInf_def (bound num denom : ℝ) :
    minDivInf bound num denom = if 0 < denom then min bound (num / denom) else bound := by rfl

/-- Equivalence of `x ≤ minDivInf bound num denom` with `x ≤ bound ∧ x * denom ≤ num` for
`denom ≥ 0` and `num ≥ 0`. -/
theorem le_minDivInf_iff {bound num denom x : ℝ} (hden : 0 ≤ denom) (hnum : 0 ≤ num) :
    x ≤ minDivInf bound num denom ↔ x ≤ bound ∧ x * denom ≤ num := by
  rw [minDivInf_def]; split_ifs with hp
  · rw [le_min_iff, le_div_iff₀ hp]
  · obtain rfl : denom = 0 := le_antisymm (not_lt.mp hp) hden; simp [hnum]

/-- Positivity of `minDivInf bound num denom` whenever `bound > 0` and `num > 0`. -/
theorem minDivInf_pos {bound num : ℝ} (hb : 0 < bound) (hn : 0 < num) (denom : ℝ) :
    0 < minDivInf bound num denom := by
  rw [minDivInf_def]; split_ifs with hp; exacts [lt_min hb (div_pos hn hp), hb]

/-- Monotonicity of `minDivInf` in bounds/numerators and antitonicity in nonnegative
denominators. -/
theorem minDivInf_mono {b₁ b₂ n₁ n₂ d₁ d₂ : ℝ} (hb : b₁ ≤ b₂) (hn0 : 0 ≤ n₁) (hn : n₁ ≤ n₂)
    (hd0 : 0 ≤ d₂) (hd : d₂ ≤ d₁) : minDivInf b₁ n₁ d₁ ≤ minDivInf b₂ n₂ d₂ := by
  have hn2 : 0 ≤ n₂ := le_trans hn0 hn
  rw [le_minDivInf_iff hd0 hn2]
  have hs : minDivInf b₁ n₁ d₁ ≤ b₁ ∧ minDivInf b₁ n₁ d₁ * d₁ ≤ n₁ :=
    (le_minDivInf_iff (le_trans hd0 hd) hn0).mp le_rfl
  refine ⟨le_trans hs.1 hb, ?_⟩
  by_cases hpos : 0 ≤ minDivInf b₁ n₁ d₁
  · exact le_trans (mul_le_mul_of_nonneg_left hd hpos) (le_trans hs.2 hn)
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hpos) hd0) hn2

/-- Complete adaptive step-size conditions (`Eq. (3.7)`, `main.tex:840-852`). -/
structure CompleteStepSizeCond (β γ ρ τ μ aPrev : ℝ) (L hatL a : ℕ → ℝ) : Prop where
  /-- Positivity $\tau > 0$ of the balancing parameter. -/
  tau_pos : 0 < τ
  /-- Upper bound $\tau < 1$ on the balancing parameter. -/
  tau_lt_one : τ < 1
  /-- Positivity $a_{-1} > 0$ of the initial prior step size. -/
  aPrev_pos : 0 < aPrev
  /-- Positivity $a_k > 0$ of all step sizes. -/
  a_pos : ∀ k : ℕ, 0 < a k
  /-- Geometric growth cap $a_k \le \rho a_{k-1}$ for $k \ge 1$. -/
  le_rho : ∀ k : ℕ, 1 ≤ k → a k ≤ ρ * a (k - 1)
  /-- Strong-convexity growth cap for $k \ge 1$. -/
  le_gamma_bound : ∀ k : ℕ, 1 ≤ k →
    a k * max 0 (1 - (1 - γ) * β ^ 2 * μ * a (k - 1)) ≤ β * (1 + β) * (1 - γ) * a (k - 1)
  /-- Full-operator Lipschitz bound for $k \ge 1$. -/
  lip_L : ∀ k : ℕ, 1 ≤ k →
    a k * L k ≤ (aducaEta β γ / 2) *
      (Real.sqrt τ * aducaOmega ρ β μ (a (k - 1)) /
        (Real.sqrt 3 * Real.sqrt (1 + aducaOmega ρ β μ (a (k - 1))))) *
      aducaPhi β μ aPrev a (k - 1)
  /-- Current-cycle delayed Lipschitz bound for $k \ge 1$. -/
  lip_hatL : ∀ k : ℕ, 1 ≤ k →
    a k * hatL k ≤ (aducaEta β γ / 2) *
      (Real.sqrt ((1 - τ) * aducaOmega ρ β μ (a (k - 1))) / Real.sqrt 2) *
      aducaPhi β μ aPrev a (k - 1)
  /-- One-cycle-lagged delayed Lipschitz bound for $k \ge 2$. -/
  lip_hatL_pred : ∀ k : ℕ, 2 ≤ k →
    a k * hatL (k - 1) ≤ (aducaEta β γ * Real.sqrt τ / (2 * Real.sqrt 3)) *
      (aducaOmega ρ β μ (a (k - 1)) * Real.sqrt (aducaOmega ρ β μ (a (k - 2))) /
        Real.sqrt (1 + aducaOmega ρ β μ (a (k - 1)))) *
      aducaPhi β μ aPrev a (k - 2)
  /-- Two-cycle-lagged delayed Lipschitz bound for $k \ge 3$. -/
  lip_hatL_pred2 : ∀ k : ℕ, 3 ≤ k →
    a k * hatL (k - 2) ≤ (aducaEta β γ * Real.sqrt τ / (2 * Real.sqrt 3)) *
      (aducaOmega ρ β μ (a (k - 1)) / Real.sqrt (1 + aducaOmega ρ β μ (a (k - 1)))) *
      Real.sqrt (aducaOmega ρ β μ (a (k - 3)) / aducaOmega ρ β μ (a (k - 2))) *
      (a (k - 1) / a (k - 2)) * aducaPhi β μ aPrev a (k - 3)

/-- Unclamped linear strong-convexity step-size bound implied by `CompleteStepSizeCond`
(`main.tex:966`). -/
theorem CompleteStepSizeCond.le_gamma_linear {β γ ρ τ μ aPrev : ℝ} {L hatL a : ℕ → ℝ}
    (h : CompleteStepSizeCond β γ ρ τ μ aPrev L hatL a) {k : ℕ} (hk : 1 ≤ k) :
    a k * (1 - (1 - γ) * β ^ 2 * μ * a (k - 1)) ≤ β * (1 + β) * (1 - γ) * a (k - 1) :=
  le_trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (h.a_pos k).le) (h.le_gamma_bound k hk)

/-- Equivalence of `CompleteStepSizeCond` with its `minDivInf` formulation under
$x / 0 = +\infty$. -/
theorem completeStepSizeCond_iff_minDivInf {β γ ρ τ μ aPrev : ℝ} {L hatL a : ℕ → ℝ}
    (hp : ValidHyperparams β γ ρ) (hμ : 0 ≤ μ) (hL : ∀ k, 1 ≤ k → 0 ≤ L k)
    (hhatL : ∀ k, 1 ≤ k → 0 ≤ hatL k) :
    CompleteStepSizeCond β γ ρ τ μ aPrev L hatL a ↔
      0 < τ ∧ τ < 1 ∧ 0 < aPrev ∧ (∀ k, 0 < a k) ∧
      (∀ k, 1 ≤ k → a k ≤ minDivInf
        (minDivInf
          (minDivInf (ρ * a (k - 1)) (β * (1 + β) * (1 - γ) * a (k - 1))
            (max 0 (1 - (1 - γ) * β ^ 2 * μ * a (k - 1))))
          ((aducaEta β γ / 2) * (Real.sqrt τ * aducaOmega ρ β μ (a (k - 1)) /
            (Real.sqrt 3 * Real.sqrt (1 + aducaOmega ρ β μ (a (k - 1))))) *
            aducaPhi β μ aPrev a (k - 1)) (L k))
        ((aducaEta β γ / 2) *
          (Real.sqrt ((1 - τ) * aducaOmega ρ β μ (a (k - 1))) / Real.sqrt 2) *
          aducaPhi β μ aPrev a (k - 1)) (hatL k)) ∧
      (∀ k, 2 ≤ k → a k ≤ minDivInf (ρ * a (k - 1))
        ((aducaEta β γ * Real.sqrt τ / (2 * Real.sqrt 3)) *
          (aducaOmega ρ β μ (a (k - 1)) * Real.sqrt (aducaOmega ρ β μ (a (k - 2))) /
            Real.sqrt (1 + aducaOmega ρ β μ (a (k - 1)))) *
          aducaPhi β μ aPrev a (k - 2)) (hatL (k - 1))) ∧
      (∀ k, 3 ≤ k → a k ≤ minDivInf (ρ * a (k - 1))
        ((aducaEta β γ * Real.sqrt τ / (2 * Real.sqrt 3)) *
          (aducaOmega ρ β μ (a (k - 1)) / Real.sqrt (1 + aducaOmega ρ β μ (a (k - 1)))) *
          Real.sqrt (aducaOmega ρ β μ (a (k - 3)) / aducaOmega ρ β μ (a (k - 2))) *
          (a (k - 1) / a (k - 2)) * aducaPhi β μ aPrev a (k - 3)) (hatL (k - 2))) := by
  have hη := (aducaEta_pos hp).le
  have hbf := (lt_trans zero_lt_one hp.one_lt_beta_factor).le
  have hexpand (hτ1 : τ < 1) (haPrev : 0 < aPrev) (ha : ∀ k, 0 < a k) :
      (∀ k, 1 ≤ k → a k ≤ minDivInf
        (minDivInf
          (minDivInf (ρ * a (k - 1)) (β * (1 + β) * (1 - γ) * a (k - 1))
            (max 0 (1 - (1 - γ) * β ^ 2 * μ * a (k - 1))))
          ((aducaEta β γ / 2) * (Real.sqrt τ * aducaOmega ρ β μ (a (k - 1)) /
            (Real.sqrt 3 * Real.sqrt (1 + aducaOmega ρ β μ (a (k - 1))))) *
            aducaPhi β μ aPrev a (k - 1)) (L k))
        ((aducaEta β γ / 2) *
          (Real.sqrt ((1 - τ) * aducaOmega ρ β μ (a (k - 1))) / Real.sqrt 2) *
          aducaPhi β μ aPrev a (k - 1)) (hatL k)) ↔
      (∀ k, 1 ≤ k → a k ≤ ρ * a (k - 1) ∧
        a k * max 0 (1 - (1 - γ) * β ^ 2 * μ * a (k - 1)) ≤ β * (1 + β) * (1 - γ) * a (k - 1) ∧
        a k * L k ≤ (aducaEta β γ / 2) * (Real.sqrt τ * aducaOmega ρ β μ (a (k - 1)) /
          (Real.sqrt 3 * Real.sqrt (1 + aducaOmega ρ β μ (a (k - 1))))) *
          aducaPhi β μ aPrev a (k - 1) ∧
        a k * hatL k ≤ (aducaEta β γ / 2) *
          (Real.sqrt ((1 - τ) * aducaOmega ρ β μ (a (k - 1))) / Real.sqrt 2) *
          aducaPhi β μ aPrev a (k - 1)) := by
    refine forall₂_congr fun k hk ↦ ?_
    have := sub_nonneg.mpr hτ1.le; have := (ha (k - 1)).le
    have := (aducaOmega_pos hp hμ (ha (k - 1))).le
    have := (aducaPhi_pos hp.beta_pos hμ haPrev ha (k - 1)).le
    rw [le_minDivInf_iff (hhatL k hk) (by positivity), le_minDivInf_iff (hL k hk) (by positivity),
      le_minDivInf_iff (le_max_left _ _) (by positivity)]
    tauto
  constructor
  · intro h
    refine ⟨h.tau_pos, h.tau_lt_one, h.aPrev_pos, h.a_pos,
      (hexpand h.tau_lt_one h.aPrev_pos h.a_pos).mpr fun k hk ↦
        ⟨h.le_rho k hk, h.le_gamma_bound k hk, h.lip_L k hk, h.lip_hatL k hk⟩,
      fun k hk ↦ ?_, fun k hk ↦ ?_⟩
    · have := (aducaOmega_pos hp hμ (h.a_pos (k - 1))).le
      have := (aducaPhi_pos hp.beta_pos hμ h.aPrev_pos h.a_pos (k - 2)).le
      rw [le_minDivInf_iff (hhatL (k - 1) (by omega)) (by positivity)]
      exact ⟨h.le_rho k (by omega), h.lip_hatL_pred k hk⟩
    · have := (aducaOmega_pos hp hμ (h.a_pos (k - 1))).le
      have := (aducaPhi_pos hp.beta_pos hμ h.aPrev_pos h.a_pos (k - 3)).le
      have := (h.a_pos (k - 1)).le; have := (h.a_pos (k - 2)).le
      rw [le_minDivInf_iff (hhatL (k - 2) (by omega)) (by positivity)]
      exact ⟨h.le_rho k (by omega), h.lip_hatL_pred2 k hk⟩
  · rintro ⟨hτ0, hτ1, haPrev, ha, hk1, hk2, hk3⟩
    have hk1' := (hexpand hτ1 haPrev ha).mp hk1
    refine ⟨hτ0, hτ1, haPrev, ha, fun k hk ↦ (hk1' k hk).1, fun k hk ↦ (hk1' k hk).2.1,
      fun k hk ↦ (hk1' k hk).2.2.1, fun k hk ↦ (hk1' k hk).2.2.2, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
    · have := (aducaOmega_pos hp hμ (ha (k - 1))).le
      have := (aducaPhi_pos hp.beta_pos hμ haPrev ha (k - 2)).le
      exact ((le_minDivInf_iff (hhatL (k - 1) (by omega)) (by positivity)).mp (hk2 k hk)).2
    · have := (aducaOmega_pos hp hμ (ha (k - 1))).le
      have := (aducaPhi_pos hp.beta_pos hμ haPrev ha (k - 3)).le
      have := (ha (k - 1)).le; have := (ha (k - 2)).le
      exact ((le_minDivInf_iff (hhatL (k - 2) (by omega)) (by positivity)).mp (hk3 k hk)).2

/-- Simplified step-size condition for known $\mu \ge 0$ (`Eq. (3.8)`, `main.tex:861`). -/
structure SimpleKnownMuStepCond (β γ ρ μ aPrev : ℝ) (L hatL a : ℕ → ℝ) : Prop where
  /-- Positivity $a_{-1} > 0$ of the initial prior step size. -/
  aPrev_pos : 0 < aPrev
  /-- Positivity $a_k > 0$ of all step sizes. -/
  a_pos : ∀ k : ℕ, 0 < a k
  /-- Geometric growth cap $a_k \le \rho_0 a_{k-1}$ for $k \ge 1$. -/
  le_rhoZero : ∀ k : ℕ, 1 ≤ k → a k ≤ aducaRhoZero β γ ρ * a (k - 1)
  /-- Full-operator Lipschitz bound for $k \ge 1$. -/
  lip_L : ∀ k : ℕ, 1 ≤ k →
    a k * L k ≤ (aducaEta β γ / 2) *
      (Real.sqrt (aducaTau β γ ρ) * aducaOmega ρ β μ (a (k - 1)) /
        (Real.sqrt 3 * Real.sqrt (1 + aducaOmega ρ β μ (a (k - 1))))) *
      aducaPhi β μ aPrev a (k - 1)
  /-- Delayed-cyclic Lipschitz bound for $k \ge 1$. -/
  lip_hatL : ∀ k : ℕ, 1 ≤ k →
    a k * hatL k ≤ (aducaEta β γ / 2) *
      (Real.sqrt ((1 - aducaTau β γ ρ) * aducaOmega ρ β μ (a (k - 1))) / Real.sqrt 2) *
      aducaPhi β μ aPrev a (k - 1)

/-- Equivalence of `SimpleKnownMuStepCond` with its `minDivInf` formulation. -/
theorem simpleKnownMuStepCond_iff_minDivInf {β γ ρ μ aPrev : ℝ} {L hatL a : ℕ → ℝ}
    (hp : ValidHyperparams β γ ρ) (hμ : 0 ≤ μ) (hL : ∀ k, 1 ≤ k → 0 ≤ L k)
    (hhatL : ∀ k, 1 ≤ k → 0 ≤ hatL k) :
    SimpleKnownMuStepCond β γ ρ μ aPrev L hatL a ↔
      0 < aPrev ∧ (∀ k, 0 < a k) ∧
      ∀ k, 1 ≤ k → a k ≤ minDivInf
        (minDivInf (aducaRhoZero β γ ρ * a (k - 1))
          ((aducaEta β γ / 2) * (Real.sqrt (aducaTau β γ ρ) * aducaOmega ρ β μ (a (k - 1)) /
            (Real.sqrt 3 * Real.sqrt (1 + aducaOmega ρ β μ (a (k - 1))))) *
            aducaPhi β μ aPrev a (k - 1)) (L k))
        ((aducaEta β γ / 2) *
          (Real.sqrt ((1 - aducaTau β γ ρ) * aducaOmega ρ β μ (a (k - 1))) / Real.sqrt 2) *
          aducaPhi β μ aPrev a (k - 1)) (hatL k) := by
  have hη := (aducaEta_pos hp).le
  have hexp (haPrev : 0 < aPrev) (ha : ∀ k, 0 < a k) (k : ℕ) (hk : 1 ≤ k) :
      a k ≤ minDivInf
        (minDivInf (aducaRhoZero β γ ρ * a (k - 1))
          ((aducaEta β γ / 2) * (Real.sqrt (aducaTau β γ ρ) * aducaOmega ρ β μ (a (k - 1)) /
            (Real.sqrt 3 * Real.sqrt (1 + aducaOmega ρ β μ (a (k - 1))))) *
            aducaPhi β μ aPrev a (k - 1)) (L k))
        ((aducaEta β γ / 2) *
          (Real.sqrt ((1 - aducaTau β γ ρ) * aducaOmega ρ β μ (a (k - 1))) / Real.sqrt 2) *
          aducaPhi β μ aPrev a (k - 1)) (hatL k) ↔
      (a k ≤ aducaRhoZero β γ ρ * a (k - 1) ∧
        a k * L k ≤ (aducaEta β γ / 2) *
          (Real.sqrt (aducaTau β γ ρ) * aducaOmega ρ β μ (a (k - 1)) /
            (Real.sqrt 3 * Real.sqrt (1 + aducaOmega ρ β μ (a (k - 1))))) *
          aducaPhi β μ aPrev a (k - 1)) ∧
        a k * hatL k ≤ (aducaEta β γ / 2) *
          (Real.sqrt ((1 - aducaTau β γ ρ) * aducaOmega ρ β μ (a (k - 1))) / Real.sqrt 2) *
          aducaPhi β μ aPrev a (k - 1) := by
    have := (aducaOmega_pos hp hμ (ha (k - 1))).le
    have := (aducaPhi_pos hp.beta_pos hμ haPrev ha (k - 1)).le
    rw [le_minDivInf_iff (hhatL k hk) (by positivity), le_minDivInf_iff (hL k hk) (by positivity)]
  exact ⟨fun h ↦ ⟨h.aPrev_pos, h.a_pos, fun k hk ↦ (hexp h.aPrev_pos h.a_pos k hk).mpr
      ⟨⟨h.le_rhoZero k hk, h.lip_L k hk⟩, h.lip_hatL k hk⟩⟩,
    fun ⟨haPrev, ha, hb⟩ ↦ ⟨haPrev, ha,
      fun k hk ↦ ((hexp haPrev ha k hk).mp (hb k hk)).1.1,
      fun k hk ↦ ((hexp haPrev ha k hk).mp (hb k hk)).1.2,
      fun k hk ↦ ((hexp haPrev ha k hk).mp (hb k hk)).2⟩⟩

/-- Parameter-free simplified step-size condition independent of $\mu$
(`Eq. (3.9)`, `main.tex:862`). -/
structure SimpleUnknownMuStepCond (β γ ρ aPrev : ℝ) (L hatL a : ℕ → ℝ) : Prop where
  /-- Positivity $a_{-1} > 0$ of the initial prior step size. -/
  aPrev_pos : 0 < aPrev
  /-- Positivity $a_k > 0$ of all step sizes. -/
  a_pos : ∀ k : ℕ, 0 < a k
  /-- Geometric growth cap $a_k \le \rho_0 a_{k-1}$ for $k \ge 1$. -/
  le_rhoZero : ∀ k : ℕ, 1 ≤ k → a k ≤ aducaRhoZero β γ ρ * a (k - 1)
  /-- Parameter-free full-operator Lipschitz bound for $k \ge 1$. -/
  lip_L : ∀ k : ℕ, 1 ≤ k →
    a k * L k ≤ (aducaEta β γ / (2 * Real.sqrt β)) *
      (Real.sqrt (aducaTau β γ ρ) * (ρ * β) / (Real.sqrt 3 * Real.sqrt (1 + ρ * β))) *
      Real.sqrt (a (k - 1) / stepAt aPrev a ((k : ℤ) - 2))
  /-- Parameter-free delayed-cyclic Lipschitz bound for $k \ge 1$. -/
  lip_hatL : ∀ k : ℕ, 1 ≤ k →
    a k * hatL k ≤ (aducaEta β γ / (2 * Real.sqrt β)) *
      (Real.sqrt ((1 - aducaTau β γ ρ) * (ρ * β)) / Real.sqrt 2) *
      Real.sqrt (a (k - 1) / stepAt aPrev a ((k : ℤ) - 2))

private lemma div_sqrt_one_add_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    x / Real.sqrt (1 + x) ≤ y / Real.sqrt (1 + y) := by
  have hy : 0 ≤ y := le_trans hx hxy
  rw [show x / Real.sqrt (1 + x) = Real.sqrt (x ^ 2 / (1 + x)) by
        rw [Real.sqrt_div (sq_nonneg x), Real.sqrt_sq hx],
      show y / Real.sqrt (1 + y) = Real.sqrt (y ^ 2 / (1 + y)) by
        rw [Real.sqrt_div (sq_nonneg y), Real.sqrt_sq hy]]
  refine Real.sqrt_le_sqrt ((div_le_div_iff₀ (by linarith) (by linarith)).mpr ?_)
  have hsub : 0 ≤ y - x := sub_nonneg.mpr hxy
  have hprod : 0 ≤ (y - x) * (x + y + x * y) := by positivity
  linarith [show y ^ 2 * (1 + x) - x ^ 2 * (1 + y) = (y - x) * (x + y + x * y) by ring]

private lemma aducaTau_balance_eq {β γ ρ : ℝ} (hp : ValidHyperparams β γ ρ) :
    aducaRhoZero β γ ρ * (Real.sqrt (1 - aducaTau β γ ρ) / Real.sqrt 2) =
      (Real.sqrt (aducaTau β γ ρ) / Real.sqrt 3) * (ρ * β / Real.sqrt (1 + ρ * β)) := by
  have hρ0 := (aducaRhoZero_pos hp).le; have hτ0 := (aducaTau_pos hp).le
  have h1τ : 0 ≤ 1 - aducaTau β γ ρ := sub_nonneg.mpr (aducaTau_lt_one hp).le
  have hρβ := hp.rho_mul_beta_pos
  have hlhs : aducaRhoZero β γ ρ * (Real.sqrt (1 - aducaTau β γ ρ) / Real.sqrt 2) =
      Real.sqrt (aducaRhoZero β γ ρ ^ 2 * (1 - aducaTau β γ ρ) / 2) := by
    rw [Real.sqrt_div (mul_nonneg (sq_nonneg _) h1τ), Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq hρ0, mul_div_assoc]
  have hrhs : (Real.sqrt (aducaTau β γ ρ) / Real.sqrt 3) * (ρ * β / Real.sqrt (1 + ρ * β)) =
      Real.sqrt (aducaTau β γ ρ * (ρ * β) ^ 2 / (3 * (1 + ρ * β))) := by
    rw [Real.sqrt_div (mul_nonneg hτ0 (sq_nonneg _)), Real.sqrt_mul hτ0, Real.sqrt_sq hρβ.le,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3), div_mul_div_comm]
  rw [hlhs, hrhs]; congr 1
  set D := 2 * (ρ * β) ^ 2 + 3 * aducaRhoZero β γ ρ ^ 2 * (1 + ρ * β)
  have hD : D ≠ 0 := by have := aducaRhoZero_pos hp; positivity
  have hsub : 1 - aducaTau β γ ρ = 2 * (ρ * β) ^ 2 / D := by
    rw [eq_div_iff hD, sub_mul, aducaTau_def, div_mul_cancel₀ _ hD]; ring
  rw [hsub, aducaTau_def, div_eq_div_iff (by norm_num) (by positivity)]
  calc aducaRhoZero β γ ρ ^ 2 * (2 * (ρ * β) ^ 2 / D) * (3 * (1 + ρ * β))
      = (2 * aducaRhoZero β γ ρ ^ 2 * (ρ * β) ^ 2 * (3 * (1 + ρ * β))) / D := by ring
    _ = 3 * aducaRhoZero β γ ρ ^ 2 * (1 + ρ * β) / D * (ρ * β) ^ 2 * 2 := by ring

/-- Sufficiency of the known-$\mu$ simplified step-size rule (Lemma 3.1,
`main.tex:858-864, 1455-1480`): `(3.8)` implies `(3.7)` with $\tau = \mathrm{aducaTau}(\beta,
\gamma, \rho)$. -/
theorem completeStepSizeCond_of_simpleKnownMu {β γ ρ μ aPrev : ℝ} {L hatL a : ℕ → ℝ}
    (hp : ValidHyperparams β γ ρ) (hμ : 0 ≤ μ) (hhatL : ∀ k, 1 ≤ k → 0 ≤ hatL k)
    (h : SimpleKnownMuStepCond β γ ρ μ aPrev L hatL a) :
    CompleteStepSizeCond β γ ρ (aducaTau β γ ρ) μ aPrev L hatL a where
  tau_pos := aducaTau_pos hp
  tau_lt_one := aducaTau_lt_one hp
  aPrev_pos := h.aPrev_pos
  a_pos := h.a_pos
  le_rho k hk := le_trans (h.le_rhoZero k hk)
    (mul_le_mul_of_nonneg_right (aducaRhoZero_def β γ ρ ▸ min_le_left _ _) (h.a_pos (k - 1)).le)
  le_gamma_bound k hk := by
    have hmax : max 0 (1 - (1 - γ) * β ^ 2 * μ * a (k - 1)) ≤ 1 := by
      refine max_le zero_le_one ?_
      have := hp.one_sub_gamma_pos.le; have := (h.a_pos (k - 1)).le
      linarith [show 0 ≤ (1 - γ) * β ^ 2 * μ * a (k - 1) by positivity]
    calc a k * max 0 (1 - (1 - γ) * β ^ 2 * μ * a (k - 1))
        ≤ a k * 1 := mul_le_mul_of_nonneg_left hmax (h.a_pos k).le
      _ ≤ aducaRhoZero β γ ρ * a (k - 1) := by simpa only [mul_one] using h.le_rhoZero k hk
      _ ≤ β * (1 + β) * (1 - γ) * a (k - 1) :=
        mul_le_mul_of_nonneg_right (aducaRhoZero_def β γ ρ ▸ min_le_right _ _)
          (h.a_pos (k - 1)).le
  lip_L := h.lip_L
  lip_hatL := h.lip_hatL
  lip_hatL_pred k hk := by
    have hρ0 := (aducaRhoZero_pos hp).le; have hη := (aducaEta_pos hp).le
    have h1τ : 0 ≤ 1 - aducaTau β γ ρ := sub_nonneg.mpr (aducaTau_lt_one hp).le
    have hϕ := (aducaPhi_pos hp.beta_pos hμ h.aPrev_pos h.a_pos (k - 2)).le
    have hcore : aducaRhoZero β γ ρ * (Real.sqrt (1 - aducaTau β γ ρ) / Real.sqrt 2) ≤
        (Real.sqrt (aducaTau β γ ρ) / Real.sqrt 3) *
          (aducaOmega ρ β μ (a (k - 1)) / Real.sqrt (1 + aducaOmega ρ β μ (a (k - 1)))) := by
      rw [aducaTau_balance_eq hp]
      exact mul_le_mul_of_nonneg_left
        (div_sqrt_one_add_mono hp.rho_mul_beta_pos.le
          (rho_mul_beta_le_aducaOmega hp hμ (h.a_pos (k - 1)))) (by positivity)
    calc a k * hatL (k - 1)
        ≤ aducaRhoZero β γ ρ * (a (k - 1) * hatL (k - 1)) := by
          simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
            (h.le_rhoZero k (by omega)) (hhatL (k - 1) (by omega))
      _ ≤ aducaRhoZero β γ ρ * ((aducaEta β γ / 2) *
            (Real.sqrt ((1 - aducaTau β γ ρ) * aducaOmega ρ β μ (a (k - 2))) / Real.sqrt 2) *
            aducaPhi β μ aPrev a (k - 2)) :=
          mul_le_mul_of_nonneg_left (h.lip_hatL (k - 1) (by omega)) hρ0
      _ = ((aducaEta β γ / 2) * Real.sqrt (aducaOmega ρ β μ (a (k - 2))) *
            aducaPhi β μ aPrev a (k - 2)) *
            (aducaRhoZero β γ ρ * (Real.sqrt (1 - aducaTau β γ ρ) / Real.sqrt 2)) := by
          rw [Real.sqrt_mul h1τ]; ring
      _ ≤ ((aducaEta β γ / 2) * Real.sqrt (aducaOmega ρ β μ (a (k - 2))) *
            aducaPhi β μ aPrev a (k - 2)) *
            ((Real.sqrt (aducaTau β γ ρ) / Real.sqrt 3) *
              (aducaOmega ρ β μ (a (k - 1)) / Real.sqrt (1 + aducaOmega ρ β μ (a (k - 1))))) :=
          mul_le_mul_of_nonneg_left hcore (by positivity)
      _ = (aducaEta β γ * Real.sqrt (aducaTau β γ ρ) / (2 * Real.sqrt 3)) *
            (aducaOmega ρ β μ (a (k - 1)) * Real.sqrt (aducaOmega ρ β μ (a (k - 2))) /
              Real.sqrt (1 + aducaOmega ρ β μ (a (k - 1)))) *
            aducaPhi β μ aPrev a (k - 2) := by ring
  lip_hatL_pred2 k hk := by
    have ha1 := h.a_pos (k - 1); have ha2 := h.a_pos (k - 2)
    have hρ0 := (aducaRhoZero_pos hp).le; have hη := (aducaEta_pos hp).le
    have h1τ : 0 ≤ 1 - aducaTau β γ ρ := sub_nonneg.mpr (aducaTau_lt_one hp).le
    have hϕ := (aducaPhi_pos hp.beta_pos hμ h.aPrev_pos h.a_pos (k - 3)).le
    have hω1 := (aducaOmega_pos hp hμ ha1).le
    have hω_ratio : Real.sqrt (aducaOmega ρ β μ (a (k - 3))) ≤
        Real.sqrt (aducaOmega ρ β μ (a (k - 3)) / aducaOmega ρ β μ (a (k - 2))) :=
      Real.sqrt_le_sqrt (le_div_self (aducaOmega_pos hp hμ (h.a_pos (k - 3))).le
        (aducaOmega_pos hp hμ ha2) (aducaOmega_le_one hp hμ ha2))
    have hcore : aducaRhoZero β γ ρ * (Real.sqrt (1 - aducaTau β γ ρ) / Real.sqrt 2) ≤
        (Real.sqrt (aducaTau β γ ρ) / Real.sqrt 3) *
          (aducaOmega ρ β μ (a (k - 1)) / Real.sqrt (1 + aducaOmega ρ β μ (a (k - 1)))) := by
      rw [aducaTau_balance_eq hp]
      exact mul_le_mul_of_nonneg_left
        (div_sqrt_one_add_mono hp.rho_mul_beta_pos.le (rho_mul_beta_le_aducaOmega hp hμ ha1))
        (by positivity)
    have hstep : a k ≤ aducaRhoZero β γ ρ * (a (k - 1) / a (k - 2)) * a (k - 2) := by
      simpa only [mul_assoc, div_mul_cancel₀ _ ha2.ne'] using h.le_rhoZero k (by omega)
    calc a k * hatL (k - 2)
        ≤ aducaRhoZero β γ ρ * (a (k - 1) / a (k - 2)) * (a (k - 2) * hatL (k - 2)) := by
          simpa only [mul_assoc] using
            mul_le_mul_of_nonneg_right hstep (hhatL (k - 2) (by omega))
      _ ≤ aducaRhoZero β γ ρ * (a (k - 1) / a (k - 2)) *
            ((aducaEta β γ / 2) *
              (Real.sqrt ((1 - aducaTau β γ ρ) * aducaOmega ρ β μ (a (k - 3))) / Real.sqrt 2) *
              aducaPhi β μ aPrev a (k - 3)) :=
          mul_le_mul_of_nonneg_left (h.lip_hatL (k - 2) (by omega))
            (mul_nonneg hρ0 (div_nonneg ha1.le ha2.le))
      _ = ((aducaEta β γ / 2) * (a (k - 1) / a (k - 2)) * aducaPhi β μ aPrev a (k - 3)) *
            (Real.sqrt (aducaOmega ρ β μ (a (k - 3))) *
              (aducaRhoZero β γ ρ * (Real.sqrt (1 - aducaTau β γ ρ) / Real.sqrt 2))) := by
          rw [Real.sqrt_mul h1τ]; ring
      _ ≤ ((aducaEta β γ / 2) * (a (k - 1) / a (k - 2)) * aducaPhi β μ aPrev a (k - 3)) *
            (Real.sqrt (aducaOmega ρ β μ (a (k - 3)) / aducaOmega ρ β μ (a (k - 2))) *
              ((Real.sqrt (aducaTau β γ ρ) / Real.sqrt 3) *
                (aducaOmega ρ β μ (a (k - 1)) / Real.sqrt (1 + aducaOmega ρ β μ (a (k - 1)))))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hω_ratio hcore (by positivity) (by positivity))
            (by have := ha1.le; have := ha2.le; positivity)
      _ = (aducaEta β γ * Real.sqrt (aducaTau β γ ρ) / (2 * Real.sqrt 3)) *
            (aducaOmega ρ β μ (a (k - 1)) / Real.sqrt (1 + aducaOmega ρ β μ (a (k - 1)))) *
            Real.sqrt (aducaOmega ρ β μ (a (k - 3)) / aducaOmega ρ β μ (a (k - 2))) *
            (a (k - 1) / a (k - 2)) * aducaPhi β μ aPrev a (k - 3) := by ring

private lemma sqrt_ratio_div_sqrt_beta_le_aducaPhi {β μ aPrev : ℝ} {a : ℕ → ℝ}
    (hβ : 0 < β) (hμ : 0 ≤ μ) (haPrev : 0 < aPrev) (ha : ∀ k, 0 < a k) {k : ℕ} (hk : 1 ≤ k) :
    Real.sqrt (a (k - 1) / stepAt aPrev a ((k : ℤ) - 2)) / Real.sqrt β ≤
      aducaPhi β μ aPrev a (k - 1) := by
  have hk_int : (((k - 1 : ℕ) : ℤ) - 1) = (k : ℤ) - 2 := by omega
  have hs := stepAt_pos haPrev ha ((k : ℤ) - 2); have ha1 := (ha (k - 1)).le
  rw [aducaPhi_def, hk_int, show Real.sqrt (a (k - 1) / stepAt aPrev a ((k : ℤ) - 2)) /
      Real.sqrt β = Real.sqrt (a (k - 1) / (β * stepAt aPrev a ((k : ℤ) - 2))) by
    rw [Real.sqrt_div ha1, Real.sqrt_div ha1, Real.sqrt_mul hβ.le, div_div, mul_comm]]
  refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ?_ (by positivity))
  have := hβ.le; have := hs.le
  linarith [show 0 ≤ a (k - 1) * (β * μ * stepAt aPrev a ((k : ℤ) - 2)) by positivity]

/-- Sufficiency of the $\mu$-free simplified step-size rule (Lemma 3.1,
`main.tex:862, 1479`): `(3.9)` implies `(3.8)` for every $\mu \ge 0$. -/
theorem simpleKnownMu_of_simpleUnknownMu {β γ ρ μ aPrev : ℝ} {L hatL a : ℕ → ℝ}
    (hp : ValidHyperparams β γ ρ) (hμ : 0 ≤ μ)
    (h : SimpleUnknownMuStepCond β γ ρ aPrev L hatL a) :
    SimpleKnownMuStepCond β γ ρ μ aPrev L hatL a where
  aPrev_pos := h.aPrev_pos
  a_pos := h.a_pos
  le_rhoZero := h.le_rhoZero
  lip_L k hk := by
    have hϕ := sqrt_ratio_div_sqrt_beta_le_aducaPhi hp.beta_pos hμ h.aPrev_pos h.a_pos hk
    have hmono := div_sqrt_one_add_mono hp.rho_mul_beta_pos.le
      (rho_mul_beta_le_aducaOmega hp hμ (h.a_pos (k - 1)))
    have hη := (aducaEta_pos hp).le; have hω := (aducaOmega_pos hp hμ (h.a_pos (k - 1))).le
    calc a k * L k
        ≤ (aducaEta β γ / (2 * Real.sqrt β)) *
            (Real.sqrt (aducaTau β γ ρ) * (ρ * β) / (Real.sqrt 3 * Real.sqrt (1 + ρ * β))) *
            Real.sqrt (a (k - 1) / stepAt aPrev a ((k : ℤ) - 2)) := h.lip_L k hk
      _ = ((aducaEta β γ / 2) * (Real.sqrt (aducaTau β γ ρ) / Real.sqrt 3)) *
            ((ρ * β / Real.sqrt (1 + ρ * β)) *
              (Real.sqrt (a (k - 1) / stepAt aPrev a ((k : ℤ) - 2)) / Real.sqrt β)) := by ring
      _ ≤ ((aducaEta β γ / 2) * (Real.sqrt (aducaTau β γ ρ) / Real.sqrt 3)) *
            ((aducaOmega ρ β μ (a (k - 1)) / Real.sqrt (1 + aducaOmega ρ β μ (a (k - 1)))) *
              aducaPhi β μ aPrev a (k - 1)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hmono hϕ (by positivity) (by positivity)) (by positivity)
      _ = (aducaEta β γ / 2) *
            (Real.sqrt (aducaTau β γ ρ) * aducaOmega ρ β μ (a (k - 1)) /
              (Real.sqrt 3 * Real.sqrt (1 + aducaOmega ρ β μ (a (k - 1))))) *
            aducaPhi β μ aPrev a (k - 1) := by ring
  lip_hatL k hk := by
    have hϕ := sqrt_ratio_div_sqrt_beta_le_aducaPhi hp.beta_pos hμ h.aPrev_pos h.a_pos hk
    have h1τ : 0 ≤ 1 - aducaTau β γ ρ := sub_nonneg.mpr (aducaTau_lt_one hp).le
    have hω_le : Real.sqrt ((1 - aducaTau β γ ρ) * (ρ * β)) ≤
        Real.sqrt ((1 - aducaTau β γ ρ) * aducaOmega ρ β μ (a (k - 1))) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
        (rho_mul_beta_le_aducaOmega hp hμ (h.a_pos (k - 1))) h1τ)
    have hη := (aducaEta_pos hp).le
    calc a k * hatL k
        ≤ (aducaEta β γ / (2 * Real.sqrt β)) *
            (Real.sqrt ((1 - aducaTau β γ ρ) * (ρ * β)) / Real.sqrt 2) *
            Real.sqrt (a (k - 1) / stepAt aPrev a ((k : ℤ) - 2)) := h.lip_hatL k hk
      _ = (aducaEta β γ / (2 * Real.sqrt 2)) *
            (Real.sqrt ((1 - aducaTau β γ ρ) * (ρ * β)) *
              (Real.sqrt (a (k - 1) / stepAt aPrev a ((k : ℤ) - 2)) / Real.sqrt β)) := by ring
      _ ≤ (aducaEta β γ / (2 * Real.sqrt 2)) *
            (Real.sqrt ((1 - aducaTau β γ ρ) * aducaOmega ρ β μ (a (k - 1))) *
              aducaPhi β μ aPrev a (k - 1)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hω_le hϕ (by positivity) (Real.sqrt_nonneg _)) (by positivity)
      _ = (aducaEta β γ / 2) *
            (Real.sqrt ((1 - aducaTau β γ ρ) * aducaOmega ρ β μ (a (k - 1))) / Real.sqrt 2) *
            aducaPhi β μ aPrev a (k - 1) := by ring

/-- Combined simplified step-size implication (Lemma 3.1,
`main.tex:858-864`): `(3.9)` implies `(3.7)` for every $\mu \ge 0$. -/
theorem completeStepSizeCond_of_simpleUnknownMu {β γ ρ μ aPrev : ℝ} {L hatL a : ℕ → ℝ}
    (hp : ValidHyperparams β γ ρ) (hμ : 0 ≤ μ) (hhatL : ∀ k, 1 ≤ k → 0 ≤ hatL k)
    (h : SimpleUnknownMuStepCond β γ ρ aPrev L hatL a) :
    CompleteStepSizeCond β γ ρ (aducaTau β γ ρ) μ aPrev L hatL a :=
  completeStepSizeCond_of_simpleKnownMu hp hμ hhatL (simpleKnownMu_of_simpleUnknownMu hp hμ h)

/-! ### Global Step-Size Rule `(5.1)` and Fully Online ADUCA Sequence -/

/-- Parameter-free online adaptive step-size recurrence (`Eq. (5.1)`,
`main.tex:1151`). -/
def aducaGlobalStepRule (β γ ρ aPrev aPrev2 Lk hatLk : ℝ) : ℝ :=
  minDivInf
    (minDivInf (aducaRhoZero β γ ρ * aPrev)
      (aducaConstC β γ ρ * Real.sqrt (aPrev / aPrev2)) Lk)
    (aducaConstChat β γ ρ * Real.sqrt (aPrev / aPrev2)) hatLk

theorem aducaGlobalStepRule_def (β γ ρ aPrev aPrev2 Lk hatLk : ℝ) :
    aducaGlobalStepRule β γ ρ aPrev aPrev2 Lk hatLk =
      minDivInf
        (minDivInf (aducaRhoZero β γ ρ * aPrev)
          (aducaConstC β γ ρ * Real.sqrt (aPrev / aPrev2)) Lk)
        (aducaConstChat β γ ρ * Real.sqrt (aPrev / aPrev2)) hatLk := by rfl

private lemma stepFactorC_eq_aducaConstC {β γ ρ : ℝ} (hp : ValidHyperparams β γ ρ) :
    (aducaEta β γ / (2 * Real.sqrt β)) *
      (Real.sqrt (aducaTau β γ ρ) * (ρ * β) / (Real.sqrt 3 * Real.sqrt (1 + ρ * β))) =
      aducaConstC β γ ρ := by
  have hβ := hp.beta_pos; have hτ := (aducaTau_pos hp).le
  have hsq : Real.sqrt (aducaTau β γ ρ * β / (3 * (1 + ρ * β))) =
      Real.sqrt (aducaTau β γ ρ) * Real.sqrt β / (Real.sqrt 3 * Real.sqrt (1 + ρ * β)) := by
    rw [Real.sqrt_div (mul_nonneg hτ hβ.le), Real.sqrt_mul hτ,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
  have hcancel : (ρ * β) / Real.sqrt β = ρ * Real.sqrt β :=
    (div_eq_iff (Real.sqrt_pos.mpr hβ).ne').mpr (by rw [mul_assoc, Real.mul_self_sqrt hβ.le])
  calc (aducaEta β γ / (2 * Real.sqrt β)) *
        (Real.sqrt (aducaTau β γ ρ) * (ρ * β) / (Real.sqrt 3 * Real.sqrt (1 + ρ * β)))
      = (aducaEta β γ / 2) * ((ρ * β) / Real.sqrt β) *
          (Real.sqrt (aducaTau β γ ρ) / (Real.sqrt 3 * Real.sqrt (1 + ρ * β))) := by ring
    _ = (aducaEta β γ * ρ / 2) *
          (Real.sqrt (aducaTau β γ ρ) * Real.sqrt β /
            (Real.sqrt 3 * Real.sqrt (1 + ρ * β))) := by rw [hcancel]; ring
    _ = aducaConstC β γ ρ := by rw [aducaConstC_def, hsq]

private lemma stepFactorChat_eq_aducaConstChat {β γ ρ : ℝ} (hp : ValidHyperparams β γ ρ) :
    (aducaEta β γ / (2 * Real.sqrt β)) *
      (Real.sqrt ((1 - aducaTau β γ ρ) * (ρ * β)) / Real.sqrt 2) =
      aducaConstChat β γ ρ := by
  have h1τ : 0 ≤ 1 - aducaTau β γ ρ := sub_nonneg.mpr (aducaTau_lt_one hp).le
  have hρ := hp.rho_pos.le; have hβ := hp.beta_pos
  rw [aducaConstChat_def, show (1 - aducaTau β γ ρ) * (ρ * β) =
      ((1 - aducaTau β γ ρ) * ρ) * β by ring, Real.sqrt_mul (mul_nonneg h1τ hρ),
    Real.sqrt_div (mul_nonneg h1τ hρ) 2]
  field_simp [(Real.sqrt_pos.mpr hβ).ne']

/-- Full-operator Lipschitz bound in `SimpleUnknownMuStepCond` expressed via `aducaConstC`. -/
theorem SimpleUnknownMuStepCond.lip_L_const {β γ ρ aPrev : ℝ} {L hatL a : ℕ → ℝ}
    (h : SimpleUnknownMuStepCond β γ ρ aPrev L hatL a) (hp : ValidHyperparams β γ ρ)
    {k : ℕ} (hk : 1 ≤ k) :
    a k * L k ≤ aducaConstC β γ ρ * Real.sqrt (a (k - 1) / stepAt aPrev a ((k : ℤ) - 2)) := by
  simpa only [stepFactorC_eq_aducaConstC hp] using h.lip_L k hk

/-- Delayed-cyclic Lipschitz bound in `SimpleUnknownMuStepCond` expressed via `aducaConstChat`. -/
theorem SimpleUnknownMuStepCond.lip_hatL_const {β γ ρ aPrev : ℝ} {L hatL a : ℕ → ℝ}
    (h : SimpleUnknownMuStepCond β γ ρ aPrev L hatL a) (hp : ValidHyperparams β γ ρ)
    {k : ℕ} (hk : 1 ≤ k) :
    a k * hatL k ≤ aducaConstChat β γ ρ * Real.sqrt (a (k - 1) / stepAt aPrev a ((k : ℤ) - 2)) := by
  simpa only [stepFactorChat_eq_aducaConstChat hp] using h.lip_hatL k hk

/-- Equivalence of `SimpleUnknownMuStepCond` with its `minDivInf` upper bound via
`aducaGlobalStepRule` (`main.tex:862, 1151-1158`). -/
theorem simpleUnknownMuStepCond_iff_minDivInf {β γ ρ aPrev : ℝ} {L hatL a : ℕ → ℝ}
    (hp : ValidHyperparams β γ ρ) (hL : ∀ k, 1 ≤ k → 0 ≤ L k)
    (hhatL : ∀ k, 1 ≤ k → 0 ≤ hatL k) :
    SimpleUnknownMuStepCond β γ ρ aPrev L hatL a ↔
      0 < aPrev ∧ (∀ k, 0 < a k) ∧
      ∀ k, 1 ≤ k →
        a k ≤ aducaGlobalStepRule β γ ρ (a (k - 1)) (stepAt aPrev a ((k : ℤ) - 2))
          (L k) (hatL k) := by
  have hC := (aducaConstC_pos hp).le; have hChat := (aducaConstChat_pos hp).le
  have hexp (k : ℕ) (hk : 1 ≤ k) :
      a k ≤ aducaGlobalStepRule β γ ρ (a (k - 1)) (stepAt aPrev a ((k : ℤ) - 2)) (L k) (hatL k) ↔
      (a k ≤ aducaRhoZero β γ ρ * a (k - 1) ∧
        a k * L k ≤ (aducaEta β γ / (2 * Real.sqrt β)) *
          (Real.sqrt (aducaTau β γ ρ) * (ρ * β) / (Real.sqrt 3 * Real.sqrt (1 + ρ * β))) *
          Real.sqrt (a (k - 1) / stepAt aPrev a ((k : ℤ) - 2))) ∧
        a k * hatL k ≤ (aducaEta β γ / (2 * Real.sqrt β)) *
          (Real.sqrt ((1 - aducaTau β γ ρ) * (ρ * β)) / Real.sqrt 2) *
          Real.sqrt (a (k - 1) / stepAt aPrev a ((k : ℤ) - 2)) := by
    rw [aducaGlobalStepRule_def, le_minDivInf_iff (hhatL k hk) (by positivity),
      le_minDivInf_iff (hL k hk) (by positivity), ← stepFactorC_eq_aducaConstC hp,
      ← stepFactorChat_eq_aducaConstChat hp]
  exact ⟨fun h ↦ ⟨h.aPrev_pos, h.a_pos,
      fun k hk ↦ (hexp k hk).mpr ⟨⟨h.le_rhoZero k hk, h.lip_L k hk⟩, h.lip_hatL k hk⟩⟩,
    fun ⟨haPrev, ha, hb⟩ ↦ ⟨haPrev, ha,
      fun k hk ↦ ((hexp k hk).mp (hb k hk)).1.1,
      fun k hk ↦ ((hexp k hk).mp (hb k hk)).1.2,
      fun k hk ↦ ((hexp k hk).mp (hb k hk)).2⟩⟩

/-- Positivity of `aducaGlobalStepRule` for positive previous step sizes. -/
theorem aducaGlobalStepRule_pos {β γ ρ aPrev aPrev2 : ℝ} (hp : ValidHyperparams β γ ρ)
    (h1 : 0 < aPrev) (h2 : 0 < aPrev2) (Lk hatLk : ℝ) :
    0 < aducaGlobalStepRule β γ ρ aPrev aPrev2 Lk hatLk := by
  have hsq : 0 < Real.sqrt (aPrev / aPrev2) := Real.sqrt_pos.mpr (div_pos h1 h2)
  exact minDivInf_pos
    (minDivInf_pos (mul_pos (aducaRhoZero_pos hp) h1) (mul_pos (aducaConstC_pos hp) hsq) Lk)
    (mul_pos (aducaConstChat_pos hp) hsq) hatLk

/-- Any sequence starting from $a_0 = a_{-1} > 0$ and obeying `(5.1)` is strictly positive. -/
theorem pos_of_aducaGlobalStepRule {β γ ρ aPrev : ℝ} {L hatL a : ℕ → ℝ}
    (hp : ValidHyperparams β γ ρ) (haPrev : 0 < aPrev) (ha0 : a 0 = aPrev)
    (hrec : ∀ k, 1 ≤ k →
      a k = aducaGlobalStepRule β γ ρ (a (k - 1)) (stepAt aPrev a ((k : ℤ) - 2)) (L k) (hatL k)) :
    ∀ k, 0 < a k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · linarith
    · rw [hrec k hk]
      have hprev2 : 0 < stepAt aPrev a ((k : ℤ) - 2) := by
        by_cases hk1 : k = 1
        · subst hk1; simpa using haPrev
        · rw [show ((k : ℤ) - 2) = ((k - 2 : ℕ) : ℤ) by omega, stepAt_natCast]
          exact ih (k - 2) (by omega)
      exact aducaGlobalStepRule_pos hp (ih (k - 1) (by omega)) hprev2 (L k) (hatL k)

/-- Any sequence obeying `a 0 = aPrev > 0` and `(5.1)` satisfies `SimpleUnknownMuStepCond`. -/
theorem simpleUnknownMuStepCond_of_aducaGlobalStepRule {β γ ρ aPrev : ℝ} {L hatL a : ℕ → ℝ}
    (hp : ValidHyperparams β γ ρ) (haPrev : 0 < aPrev) (ha0 : a 0 = aPrev)
    (hL : ∀ k, 1 ≤ k → 0 ≤ L k) (hhatL : ∀ k, 1 ≤ k → 0 ≤ hatL k)
    (hrec : ∀ k, 1 ≤ k →
      a k = aducaGlobalStepRule β γ ρ (a (k - 1)) (stepAt aPrev a ((k : ℤ) - 2)) (L k) (hatL k)) :
    SimpleUnknownMuStepCond β γ ρ aPrev L hatL a :=
  (simpleUnknownMuStepCond_iff_minDivInf hp hL hhatL).mpr
    ⟨haPrev, pos_of_aducaGlobalStepRule hp haPrev ha0 hrec, fun k hk ↦ (hrec k hk).le⟩

/-- Any sequence obeying `a 0 = aPrev > 0` and `(5.1)` satisfies `CompleteStepSizeCond` for every
$\mu \ge 0$. -/
theorem completeStepSizeCond_of_aducaGlobalStepRule {β γ ρ μ aPrev : ℝ} {L hatL a : ℕ → ℝ}
    (hp : ValidHyperparams β γ ρ) (hμ : 0 ≤ μ) (haPrev : 0 < aPrev) (ha0 : a 0 = aPrev)
    (hL : ∀ k, 1 ≤ k → 0 ≤ L k) (hhatL : ∀ k, 1 ≤ k → 0 ≤ hatL k)
    (hrec : ∀ k, 1 ≤ k →
      a k = aducaGlobalStepRule β γ ρ (a (k - 1)) (stepAt aPrev a ((k : ℤ) - 2)) (L k) (hatL k)) :
    CompleteStepSizeCond β γ ρ (aducaTau β γ ρ) μ aPrev L hatL a :=
  completeStepSizeCond_of_simpleUnknownMu hp hμ hhatL
    (simpleUnknownMuStepCond_of_aducaGlobalStepRule hp haPrev ha0 hL hhatL hrec)

section OnlineADUCA

variable {m : ℕ} {d : Fin m → ℕ} (lam : ∀ i : Fin m, Fin (d i) → ℝ)
  (F : TotalVec d → TotalVec d) (gBlock : ∀ i : Fin m, BlockVec d i → EReal)
  (β γ ρ μ : ℝ) (u₀ : TotalVec d) (a₀ : ℝ)

private def aducaOnlineCore :
    ℕ → (TotalVec d × TotalVec d × TotalVec d × TotalVec d × TotalVec d) × ℝ × ℝ
  | 0 => ((u₀, u₀, F u₀, u₀, F u₀), a₀, a₀)
  | 1 =>
      let u₁ := proxLinearStep (concatDiag lam) a₀ (F u₀) (blockSumEReal gBlock) u₀
      let a₁ := aducaGlobalStepRule β γ ρ a₀ a₀ (localLipL lam F u₁ u₀) (localLipHatL lam F u₁ u₀)
      ((u₁, (1 - β) • u₁ + β • u₀, delayedCyclicOp F u₁ u₀, u₀, F u₀), a₁, a₀)
  | n + 2 =>
      let o := aducaOnlineCore (n + 1)
      let s := o.1
      let fbk := s.2.2.1 + ((o.2.2 * aducaOmega ρ β μ o.2.2) / o.2.1) • (F s.2.2.2.1 - s.2.2.2.2)
      let uNext := blockReassemble fun i ↦
        proxLinearStep (blockDiag lam i) o.2.1 (blockExtract fbk i) (gBlock i)
          (blockExtract s.2.1 i)
      let aNext := aducaGlobalStepRule β γ ρ o.2.1 o.2.2
        (localLipL lam F uNext s.1) (localLipHatL lam F uNext s.1)
      ((uNext, (1 - β) • uNext + β • s.2.1, delayedCyclicOp F uNext s.1, s.1, s.2.2.1),
        aNext, o.2.1)

/-- Fully online adaptive step-size sequence $a_k$ generated by `ADUCA` under rule `(5.1)`
(Algorithm 1, `main.tex:772-795, 1151`). -/
def aducaOnlineA (k : ℕ) : ℝ := (aducaOnlineCore lam F gBlock β γ ρ μ u₀ a₀ k).2.1

/-- Primary iterate sequence $\mathbf{u}_k$ of fully online `ADUCA` under rule `(5.1)`. -/
def aducaOnlineU (k : ℕ) : TotalVec d := (aducaOnlineCore lam F gBlock β γ ρ μ u₀ a₀ k).1.1

/-- Extrapolated prox-center sequence $\mathbf{v}_k$ of fully online `ADUCA` under rule `(5.1)`. -/
def aducaOnlineV (k : ℕ) : TotalVec d := (aducaOnlineCore lam F gBlock β γ ρ μ u₀ a₀ k).1.2.1

private lemma aducaOnlineCore_aPrev (n : ℕ) :
    (aducaOnlineCore lam F gBlock β γ ρ μ u₀ a₀ (n + 1)).2.2 =
      aducaOnlineA lam F gBlock β γ ρ μ u₀ a₀ n := by cases n <;> rfl


private lemma aducaOnlineCore_state_eq (k : ℕ) :
    let aSeq := aducaOnlineA lam F gBlock β γ ρ μ u₀ a₀
    (aducaOnlineCore lam F gBlock β γ ρ μ u₀ a₀ k).1 =
      (aducaU lam F gBlock β ρ μ u₀ aSeq k,
        aducaV lam F gBlock β ρ μ u₀ aSeq k,
        aducaFtilde lam F gBlock β ρ μ u₀ aSeq k,
        aducaU lam F gBlock β ρ μ u₀ aSeq (k - 1),
        aducaFtilde lam F gBlock β ρ μ u₀ aSeq (k - 1)) := by
  dsimp only
  induction k with
  | zero => simp [aducaOnlineCore]
  | succ k ih =>
    rcases k with _ | n
    · simp [aducaOnlineCore, aducaOnlineA]
    · dsimp only [aducaOnlineCore]
      have ha1 : (aducaOnlineCore lam F gBlock β γ ρ μ u₀ a₀ (n + 1)).2.1 =
          aducaOnlineA lam F gBlock β γ ρ μ u₀ a₀ (n + 1) := rfl
      rw [aducaOnlineCore_aPrev, ha1, ih]
      simp only [Nat.add_sub_cancel, ← aducaFbar_succ, ← aducaU_add_two, ← aducaV_succ,
        ← aducaFtilde_succ]

@[simp]
theorem aducaOnlineA_zero : aducaOnlineA lam F gBlock β γ ρ μ u₀ a₀ 0 = a₀ := by rfl

/-- Online step-size recurrence `(5.1)` satisfied by `aducaOnlineA` for all $k \ge 1$. -/
theorem aducaOnlineA_of_pos (k : ℕ) (hk : 1 ≤ k) :
    aducaOnlineA lam F gBlock β γ ρ μ u₀ a₀ k =
      aducaGlobalStepRule β γ ρ
        (aducaOnlineA lam F gBlock β γ ρ μ u₀ a₀ (k - 1))
        (stepAt a₀ (aducaOnlineA lam F gBlock β γ ρ μ u₀ a₀) ((k : ℤ) - 2))
        (localLipL lam F (aducaOnlineU lam F gBlock β γ ρ μ u₀ a₀ k)
          (aducaOnlineU lam F gBlock β γ ρ μ u₀ a₀ (k - 1)))
        (localLipHatL lam F (aducaOnlineU lam F gBlock β γ ρ μ u₀ a₀ k)
          (aducaOnlineU lam F gBlock β γ ρ μ u₀ a₀ (k - 1))) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm 1 n]
  rcases n with _ | n
  · simp [aducaOnlineA, aducaOnlineU, aducaOnlineCore]
  · rw [show (((n + 1 + 1 : ℕ) : ℤ) - 2) = (n : ℤ) by omega, stepAt_natCast]
    dsimp only [aducaOnlineA, aducaOnlineU, aducaOnlineCore, Nat.add_sub_cancel]
    rw [aducaOnlineCore_aPrev]; rfl

/-- Agreement `aducaOnlineU = aducaU (aducaOnlineA)` at every iteration $k \ge 0$. -/
theorem aducaOnlineU_eq_aducaU (k : ℕ) :
    aducaOnlineU lam F gBlock β γ ρ μ u₀ a₀ k =
      aducaU lam F gBlock β ρ μ u₀ (aducaOnlineA lam F gBlock β γ ρ μ u₀ a₀) k :=
  congrArg Prod.fst (aducaOnlineCore_state_eq lam F gBlock β γ ρ μ u₀ a₀ k)

/-- Agreement `aducaOnlineV = aducaV (aducaOnlineA)` at every iteration $k \ge 0$. -/
theorem aducaOnlineV_eq_aducaV (k : ℕ) :
    aducaOnlineV lam F gBlock β γ ρ μ u₀ a₀ k =
      aducaV lam F gBlock β ρ μ u₀ (aducaOnlineA lam F gBlock β γ ρ μ u₀ a₀) k :=
  congrArg (fun p ↦ p.2.1) (aducaOnlineCore_state_eq lam F gBlock β γ ρ μ u₀ a₀ k)

end OnlineADUCA

/-- Strict positivity $0 < a_k$ of the online adaptive step sizes for $a_0 > 0$. -/
theorem aducaOnlineA_pos {m : ℕ} {d : Fin m → ℕ} (lam : ∀ i : Fin m, Fin (d i) → ℝ)
    (F : TotalVec d → TotalVec d) (gBlock : ∀ i : Fin m, BlockVec d i → EReal) {β γ ρ : ℝ}
    (hp : ValidHyperparams β γ ρ) (μ : ℝ) (u₀ : TotalVec d) {a₀ : ℝ} (ha₀ : 0 < a₀) (k : ℕ) :
    0 < aducaOnlineA lam F gBlock β γ ρ μ u₀ a₀ k :=
  pos_of_aducaGlobalStepRule hp ha₀ rfl (aducaOnlineA_of_pos lam F gBlock β γ ρ μ u₀ a₀) k

/-- The online adaptive step-size sequence `aducaOnlineA` satisfies `SimpleUnknownMuStepCond`. -/
theorem simpleUnknownMuStepCond_aducaOnlineA {m : ℕ} {d : Fin m → ℕ}
    (lam : ∀ i : Fin m, Fin (d i) → ℝ) (F : TotalVec d → TotalVec d)
    (gBlock : ∀ i : Fin m, BlockVec d i → EReal) {β γ ρ : ℝ} (hp : ValidHyperparams β γ ρ)
    (μ : ℝ) (u₀ : TotalVec d) {a₀ : ℝ} (ha₀ : 0 < a₀) :
    SimpleUnknownMuStepCond β γ ρ a₀
      (fun k ↦ localLipL lam F (aducaOnlineU lam F gBlock β γ ρ μ u₀ a₀ k)
        (aducaOnlineU lam F gBlock β γ ρ μ u₀ a₀ (k - 1)))
      (fun k ↦ localLipHatL lam F (aducaOnlineU lam F gBlock β γ ρ μ u₀ a₀ k)
        (aducaOnlineU lam F gBlock β γ ρ μ u₀ a₀ (k - 1)))
      (aducaOnlineA lam F gBlock β γ ρ μ u₀ a₀) :=
  simpleUnknownMuStepCond_of_aducaGlobalStepRule hp ha₀ rfl
    (fun _ _ ↦ localLipL_nonneg _ _ _ _) (fun _ _ ↦ localLipHatL_nonneg _ _ _ _)
    (aducaOnlineA_of_pos lam F gBlock β γ ρ μ u₀ a₀)

/-- The online adaptive step-size sequence `aducaOnlineA` satisfies `CompleteStepSizeCond` for every
strong-convexity modulus $\mu' \ge 0$. -/
theorem completeStepSizeCond_aducaOnlineA {m : ℕ} {d : Fin m → ℕ}
    (lam : ∀ i : Fin m, Fin (d i) → ℝ) (F : TotalVec d → TotalVec d)
    (gBlock : ∀ i : Fin m, BlockVec d i → EReal) {β γ ρ μ' : ℝ} (hp : ValidHyperparams β γ ρ)
    (hμ' : 0 ≤ μ') (μ : ℝ) (u₀ : TotalVec d) {a₀ : ℝ} (ha₀ : 0 < a₀) :
    CompleteStepSizeCond β γ ρ (aducaTau β γ ρ) μ' a₀
      (fun k ↦ localLipL lam F (aducaOnlineU lam F gBlock β γ ρ μ u₀ a₀ k)
        (aducaOnlineU lam F gBlock β γ ρ μ u₀ a₀ (k - 1)))
      (fun k ↦ localLipHatL lam F (aducaOnlineU lam F gBlock β γ ρ μ u₀ a₀ k)
        (aducaOnlineU lam F gBlock β γ ρ μ u₀ a₀ (k - 1)))
      (aducaOnlineA lam F gBlock β γ ρ μ u₀ a₀) :=
  completeStepSizeCond_of_simpleUnknownMu hp hμ' (fun _ _ ↦ localLipHatL_nonneg _ _ _ _)
    (simpleUnknownMuStepCond_aducaOnlineA lam F gBlock hp μ u₀ ha₀)


/-! ### Fully Specified Numerical Step-Size Rule `(3.10)` -/

/-- Concrete parameter-free numerical step-size rule (`Eq. (3.10)`,
`main.tex:868`): $a_k = \min\{1.15 a_{k-1}, \min\{0.093 / L_k, 0.079 / \widehat{L}_k\}
\sqrt{a_{k-1} / a_{k-2}}\}$ obtained from $(\beta, \gamma, \rho) = (4/5, 1/5, 6/5)$. -/
def aducaFullySpecStepRule (aPrev aPrev2 Lk hatLk : ℝ) : ℝ :=
  minDivInf
    (minDivInf ((23 / 20 : ℝ) * aPrev)
      ((93 / 1000 : ℝ) * Real.sqrt (aPrev / aPrev2)) Lk)
    ((79 / 1000 : ℝ) * Real.sqrt (aPrev / aPrev2)) hatLk

theorem aducaFullySpecStepRule_def (aPrev aPrev2 Lk hatLk : ℝ) :
    aducaFullySpecStepRule aPrev aPrev2 Lk hatLk =
      minDivInf
        (minDivInf ((23 / 20 : ℝ) * aPrev)
          ((93 / 1000 : ℝ) * Real.sqrt (aPrev / aPrev2)) Lk)
        ((79 / 1000 : ℝ) * Real.sqrt (aPrev / aPrev2)) hatLk := by rfl

/-- Pointwise dominance of `(3.10)` by `aducaGlobalStepRule (4/5) (1/5) (6/5)` (`main.tex:866-869`).
-/
theorem aducaFullySpecStepRule_le_globalStepRule {aPrev aPrev2 Lk hatLk : ℝ}
    (haPrev : 0 ≤ aPrev) (hLk : 0 ≤ Lk) (hhatLk : 0 ≤ hatLk) :
    aducaFullySpecStepRule aPrev aPrev2 Lk hatLk ≤
      aducaGlobalStepRule (4 / 5) (1 / 5) (6 / 5) aPrev aPrev2 Lk hatLk := by
  have hρ0 : (23 / 20 : ℝ) ≤ aducaRhoZero (4 / 5) (1 / 5) (6 / 5) := by
    rw [aducaRhoZero_def]; norm_num
  have hη_sq : aducaEta (4 / 5) (1 / 5) ^ 2 = 9 / 41 := by
    rw [aducaEta_sq validHyperparams_default]; norm_num
  have hτ_val : aducaTau (4 / 5) (1 / 5) (6 / 5) = 2646 / 3271 := by
    rw [aducaTau_def, aducaRhoZero_def]; norm_num
  have hC : (93 / 1000 : ℝ) ≤ aducaConstC (4 / 5) (1 / 5) (6 / 5) := by
    have hpos : 0 ≤ aducaConstC (4 / 5) (1 / 5) (6 / 5) :=
      (aducaConstC_pos validHyperparams_default).le
    have hsq : (93 / 1000 : ℝ) ^ 2 ≤ aducaConstC (4 / 5) (1 / 5) (6 / 5) ^ 2 := by
      have hrhs : aducaConstC (4 / 5) (1 / 5) (6 / 5) ^ 2 =
          (9 / 41) * (6 / 5) ^ 2 / 4 * ((2646 / 3271) * (4 / 5) / (3 * (1 + 6 / 5 * (4 / 5)))) := by
        rw [aducaConstC_def, mul_pow, div_pow, mul_pow, hη_sq, hτ_val, Real.sq_sqrt (by norm_num)]
        norm_num
      rw [hrhs]; norm_num
    nlinarith
  have hChat : (79 / 1000 : ℝ) ≤ aducaConstChat (4 / 5) (1 / 5) (6 / 5) := by
    have hpos : 0 ≤ aducaConstChat (4 / 5) (1 / 5) (6 / 5) :=
      (aducaConstChat_pos validHyperparams_default).le
    have hsq : (79 / 1000 : ℝ) ^ 2 ≤ aducaConstChat (4 / 5) (1 / 5) (6 / 5) ^ 2 := by
      have hrhs : aducaConstChat (4 / 5) (1 / 5) (6 / 5) ^ 2 =
          (9 / 41) / 4 * ((1 - 2646 / 3271) * (6 / 5) / 2) := by
        rw [aducaConstChat_def, mul_pow, div_pow, hη_sq, hτ_val, Real.sq_sqrt (by norm_num)]
        norm_num
      rw [hrhs]; norm_num
    nlinarith
  have hr : 0 ≤ Real.sqrt (aPrev / aPrev2) := Real.sqrt_nonneg _
  rw [aducaFullySpecStepRule_def, aducaGlobalStepRule_def]
  exact minDivInf_mono
    (minDivInf_mono (mul_le_mul_of_nonneg_right hρ0 haPrev) (by positivity)
      (mul_le_mul_of_nonneg_right hC hr) hLk le_rfl)
    (by positivity) (mul_le_mul_of_nonneg_right hChat hr) hhatLk le_rfl

/-- Any step-size sequence generated by the numerical rule `(3.10)` (`main.tex:868`) satisfies the
complete step-size conditions `(3.7)` for $(\beta, \gamma, \rho) = (4/5, 1/5, 6/5)$ and every
$\mu \ge 0$. -/
theorem completeStepSizeCond_of_fullySpecStepRule {μ aPrev : ℝ} {L hatL a : ℕ → ℝ}
    (hμ : 0 ≤ μ) (haPrev : 0 < aPrev) (ha0 : a 0 = aPrev)
    (hL : ∀ k, 1 ≤ k → 0 ≤ L k) (hhatL : ∀ k, 1 ≤ k → 0 ≤ hatL k)
    (hrec : ∀ k, 1 ≤ k →
      a k = aducaFullySpecStepRule (a (k - 1)) (stepAt aPrev a ((k : ℤ) - 2)) (L k) (hatL k)) :
    CompleteStepSizeCond (4 / 5) (1 / 5) (6 / 5) (aducaTau (4 / 5) (1 / 5) (6 / 5))
      μ aPrev L hatL a := by
  have ha_pos : ∀ k, 0 < a k := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · linarith
      · rw [hrec k hk, aducaFullySpecStepRule_def]
        have h1 : 0 < a (k - 1) := ih (k - 1) (by omega)
        have h2 : 0 < stepAt aPrev a ((k : ℤ) - 2) := by
          by_cases hk1 : k = 1
          · subst hk1; simpa using haPrev
          · rw [show ((k : ℤ) - 2) = ((k - 2 : ℕ) : ℤ) by omega, stepAt_natCast]
            exact ih (k - 2) (by omega)
        have hsq : 0 < Real.sqrt (a (k - 1) / stepAt aPrev a ((k : ℤ) - 2)) :=
          Real.sqrt_pos.mpr (div_pos h1 h2)
        exact minDivInf_pos
          (minDivInf_pos (by positivity) (by positivity) (L k))
          (by positivity) (hatL k)
  refine completeStepSizeCond_of_simpleUnknownMu validHyperparams_default hμ hhatL ?_
  refine (simpleUnknownMuStepCond_iff_minDivInf validHyperparams_default hL hhatL).mpr
    ⟨haPrev, ha_pos, fun k hk ↦ ?_⟩
  rw [hrec k hk]
  exact aducaFullySpecStepRule_le_globalStepRule (ha_pos (k - 1)).le (hL k hk) (hhatL k hk)

end Papers.arxiv_2603_29128

end
