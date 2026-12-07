module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riccardo Marchesi, "Beyond Murray's Law:
   Non-Universal Branching Exponents from Vessel-Wall Metabolic Costs", arXiv:2603.13687 (v3),
   https://arxiv.org/abs/2603.13687v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_13687.Basic

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Scaling Laws, Single-Term Classification, and Uniqueness of Murray Scaling

This module formalizes the scaling-law results of Section 3 (`sec:results`) of
`arXiv:2603.13687v3`:

1. **Cauchy's functional equation on `(0, ∞)` and Lemma 2 (`lem:cauchy`)**: Equivalence between a
   universal branching exponent `r*(Q₁ + Q₂) ^ α = r*(Q₁) ^ α + r*(Q₂) ^ α` and power-law optimal
   radius scaling `r*(Q) = k * Q ^ (1 / α)`.
2. **Theorem 3 (`thm:single`, `eq:alpha_gamma`) and Table 1 (`tab:classification`)**: Closed-form
   optimal radius, unique global minimality on `(0, ∞)`, and branching exponent `α = (4 + γ) / 2`
   for the two-term homogeneous cost `Φ_γ(r, Q) = (a * Q ^ 2) * r ^ (-4) + B * r ^ γ`.
3. **Corollary 6 (`cor:murray_uniqueness`)**: For `p ∈ (0, 1)`, Murray's cubic law (`α = 3`) is
   the unique member of the three-term cost family admitting a universal branching exponent.
4. **Corollary 7 (`cor:three_term_general`) and counterexample**: Sharp incommensurability theorem
   for `A(Q) = a * Q ^ q` (`m ≠ k`), together with an explicit counterexample showing that strict
   positivity and strict monotonicity of `A(Q)` alone do not preclude a universal exponent.
5. **Proposition 8 (`prop:bennett`)**: Identification `m = 1 + p` matching Bennett's EPIC pricing
   exponent with histological wall-thickness scaling (`m = 1.77` at `p = 0.77`).

## Source correspondence

- `cauchy_functional_eq_Ioi`, `murray_law_iff_power_law`, `optimalRadius_murray_law_iff_power_law`,
  `optimalRadius_exists_murray_law_iff_power_law`:
  Section 3, Lemma `lem:cauchy` of `arXiv:2603.13687v3`.
- `twoTermCost`, `twoTermOptimalRadius`, `twoTermOptimalRadius_isMinOn`,
  `twoTermOptimalRadius_unique`, `twoTerm_murray_exponent`, `classification_table_values`:
  Section 3, Theorem `thm:single`, `eq:alpha_gamma`, and Table `tab:classification`.
- `murray_scaling_uniqueness`: Section 3, Corollary `cor:murray_uniqueness`.
- `generalThreeTermCost`, `general_three_term_incommensurability`,
  `cor_three_term_general_counterexample`: Section 3, Corollary `cor:three_term_general`.
- `bennett_parameter_determination`, `bennett_porcine_coronary_values`:
  Section 3, Proposition `prop:bennett`.

## Formalization Notes

In Corollary `cor:three_term_general`, assuming only `A(Q) > 0` and strict monotonicity of `A` in
`Q` permits inverse-engineered functions such as `A(Q) = (1/2) Q^2 + (1/4) Q^(5/3)` with `m = 2`,
`k = 1`, `n = 4`, `B = C = 1` where `r*(Q) = Q^(1/3)` satisfies Murray's law with `α = 3`
(`cor_three_term_general_counterexample`). Under power-law transport scaling `A(Q) = a * Q ^ q`
(`a > 0, q > 0`), the non-existence conclusion holds unconditionally
(`general_three_term_incommensurability`).
-/

public section

namespace Papers.arxiv_2603_13687

open Filter Set Topology

/-! ### Cauchy's functional equation on `(0, ∞)` and Lemma 2 (`lem:cauchy`) -/

private lemma cauchy_Ioi_nonneg {g : ℝ → ℝ}
    (hmono : MonotoneOn g (Ioi 0))
    (hadd : ∀ Q₁ > 0, ∀ Q₂ > 0, g (Q₁ + Q₂) = g Q₁ + g Q₂)
    {x : ℝ} (hx : 0 < x) :
    0 ≤ g x := by
  have hle : g x ≤ g (x + x) := hmono hx (add_pos hx hx) (by linarith)
  rw [hadd x hx x hx] at hle
  linarith

private lemma cauchy_Ioi_nsmul {g : ℝ → ℝ}
    (hadd : ∀ Q₁ > 0, ∀ Q₂ > 0, g (Q₁ + Q₂) = g Q₁ + g Q₂)
    (n : ℕ) {x : ℝ} (hx : 0 < x) :
    g (((n + 1 : ℕ) : ℝ) * x) = ((n + 1 : ℕ) : ℝ) * g x := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hpos : 0 < ((n + 1 : ℕ) : ℝ) * x := by positivity
    have heq : (((n + 1 + 1 : ℕ) : ℝ) * x) = ((n + 1 : ℕ) : ℝ) * x + x := by push_cast; ring
    rw [heq, hadd _ hpos x hx, ih]
    push_cast; ring

private lemma cauchy_Ioi_rat {g : ℝ → ℝ}
    (hadd : ∀ Q₁ > 0, ∀ Q₂ > 0, g (Q₁ + Q₂) = g Q₁ + g Q₂)
    (p q : ℕ) :
    g (((p + 1 : ℕ) : ℝ) / ((q + 1 : ℕ) : ℝ)) =
      g 1 * (((p + 1 : ℕ) : ℝ) / ((q + 1 : ℕ) : ℝ)) := by
  have hq : (0 : ℝ) < ((q + 1 : ℕ) : ℝ) := by positivity
  have hfrac : 0 < ((p + 1 : ℕ) : ℝ) / ((q + 1 : ℕ) : ℝ) := by positivity
  have h1 := cauchy_Ioi_nsmul hadd p zero_lt_one
  have h2 := cauchy_Ioi_nsmul hadd q hfrac
  have hcancel : ((q + 1 : ℕ) : ℝ) * (((p + 1 : ℕ) : ℝ) / ((q + 1 : ℕ) : ℝ)) =
      ((p + 1 : ℕ) : ℝ) * 1 := by field_simp [hq.ne']
  rw [hcancel] at h2
  have hprod : ((q + 1 : ℕ) : ℝ) * g (((p + 1 : ℕ) : ℝ) / ((q + 1 : ℕ) : ℝ)) =
      ((p + 1 : ℕ) : ℝ) * g 1 := by linarith
  field_simp [hq.ne']
  linarith

/-- **Cauchy's functional equation on `(0, ∞)`**: Any monotone additive function on `(0, ∞)` is
linear (`g Q = g 1 * Q`). -/
theorem cauchy_functional_eq_Ioi {g : ℝ → ℝ}
    (hmono : MonotoneOn g (Ioi 0))
    (hadd : ∀ Q₁ > 0, ∀ Q₂ > 0, g (Q₁ + Q₂) = g Q₁ + g Q₂) :
    ∀ Q > 0, g Q = g 1 * Q := by
  intro Q hQ
  have hg1 : 0 ≤ g 1 := cauchy_Ioi_nonneg hmono hadd zero_lt_one
  have hgQ : 0 ≤ g Q := cauchy_Ioi_nonneg hmono hadd hQ
  have hbound : ∀ n : ℕ, |g Q - g 1 * Q| ≤ g 1 / ((n + 1 : ℕ) : ℝ) := by
    intro n
    have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    set m : ℕ := ⌊((n + 1 : ℕ) : ℝ) * Q⌋₊
    have hm_le : (m : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * Q := Nat.floor_le (by positivity)
    have hm_lt : ((n + 1 : ℕ) : ℝ) * Q < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    have hupper_Q : Q ≤ ((m + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) := by
      rw [le_div_iff₀ hn]
      push_cast at hm_lt ⊢
      nlinarith
    have hupper_pos : 0 < ((m + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) := by positivity
    have hupper : g Q ≤ g 1 * (Q + 1 / ((n + 1 : ℕ) : ℝ)) := by
      calc g Q ≤ g (((m + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) := hmono hQ hupper_pos hupper_Q
        _ = g 1 * (((m + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) := cauchy_Ioi_rat hadd m n
        _ ≤ g 1 * (Q + 1 / ((n + 1 : ℕ) : ℝ)) := by
            apply mul_le_mul_of_nonneg_left _ hg1
            rw [div_le_iff₀ hn, add_mul, one_div_mul_cancel hn.ne']
            push_cast at hm_le ⊢
            rw [mul_comm] at hm_le
            linarith
    have hlower : g 1 * (Q - 1 / ((n + 1 : ℕ) : ℝ)) ≤ g Q := by
      rcases eq_or_ne m 0 with hm0 | hm_ne
      · rw [hm0] at hm_lt
        simp only [Nat.cast_zero, zero_add] at hm_lt
        have hQ_lt : Q < 1 / ((n + 1 : ℕ) : ℝ) := by
          rw [lt_div_iff₀ hn]
          linarith [mul_comm ((n : ℝ) + 1) Q]
        have hnonpos : g 1 * (Q - 1 / ((n + 1 : ℕ) : ℝ)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hg1 (by linarith)
        linarith
      · obtain ⟨k, hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne
        have hlower_pos : 0 < ((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) := by positivity
        have hlower_Q : ((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ Q := by
          rw [div_le_iff₀ hn]
          rw [hk_eq] at hm_le
          push_cast at hm_le ⊢
          linarith [mul_comm ((n : ℝ) + 1) Q]
        calc g 1 * (Q - 1 / ((n + 1 : ℕ) : ℝ))
            ≤ g 1 * (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
              apply mul_le_mul_of_nonneg_left _ hg1
              rw [le_div_iff₀ hn, sub_mul, one_div_mul_cancel hn.ne']
              rw [hk_eq] at hm_lt
              push_cast at hm_lt ⊢
              linarith [mul_comm ((n : ℝ) + 1) Q]
          _ = g (((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) := (cauchy_Ioi_rat hadd k n).symm
          _ ≤ g Q := hmono hlower_pos hQ hlower_Q
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · have : g 1 * (Q - 1 / ((n + 1 : ℕ) : ℝ)) = g 1 * Q - g 1 / ((n + 1 : ℕ) : ℝ) := by ring
      linarith
    · have : g 1 * (Q + 1 / ((n + 1 : ℕ) : ℝ)) = g 1 * Q + g 1 / ((n + 1 : ℕ) : ℝ) := by ring
      linarith
  by_contra hne
  have hdiff_pos : 0 < |g Q - g 1 * Q| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨n, hn⟩ := exists_nat_gt (g 1 / |g Q - g 1 * Q|)
  have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hlt1 : g 1 / |g Q - g 1 * Q| < ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hlt2 : g 1 / ((n + 1 : ℕ) : ℝ) < |g Q - g 1 * Q| := by
    rw [div_lt_iff₀ hn1]
    have hmul := (div_lt_iff₀ hdiff_pos).mp hlt1
    linarith
  linarith [hbound n]

/-- **Lemma 2 (`lem:cauchy`)**: For a positive monotone radius law `r*(Q)` on `(0, ∞)` and `α > 0`,
Murray's branching law `r*(Q₁ + Q₂)^α = r*(Q₁)^α + r*(Q₂)^α` holds for all `Q₁, Q₂ > 0` if and
only if `r*(Q) = k * Q ^ (1 / α)` for some `k > 0`. -/
theorem murray_law_iff_power_law {rStar : ℝ → ℝ}
    (hr_pos : ∀ Q > 0, 0 < rStar Q)
    (hr_mono : MonotoneOn rStar (Ioi 0))
    {α : ℝ} (hα : 0 < α) :
    (∀ Q₁ > 0, ∀ Q₂ > 0, rStar (Q₁ + Q₂) ^ α = rStar Q₁ ^ α + rStar Q₂ ^ α) ↔
      ∃ k > 0, ∀ Q > 0, rStar Q = k * Q ^ (1 / α) := by
  constructor
  · intro hadd
    set g : ℝ → ℝ := fun Q ↦ rStar Q ^ α
    have hg_mono : MonotoneOn g (Ioi 0) := fun Q₁ hQ₁ Q₂ hQ₂ hle ↦
      Real.rpow_le_rpow (hr_pos Q₁ hQ₁).le (hr_mono hQ₁ hQ₂ hle) hα.le
    have hlin := cauchy_functional_eq_Ioi hg_mono hadd
    refine ⟨rStar 1, hr_pos 1 zero_lt_one, fun Q hQ ↦ ?_⟩
    have hr1_nonneg : 0 ≤ rStar 1 := (hr_pos 1 zero_lt_one).le
    have hrQ_nonneg : 0 ≤ rStar Q := (hr_pos Q hQ).le
    have hg1_nonneg : 0 ≤ rStar 1 ^ α := Real.rpow_nonneg hr1_nonneg α
    rw [one_div]
    calc rStar Q = (rStar Q ^ α) ^ α⁻¹ := (Real.rpow_rpow_inv hrQ_nonneg hα.ne').symm
      _ = (g Q) ^ α⁻¹ := rfl
      _ = (g 1 * Q) ^ α⁻¹ := by rw [hlin Q hQ]
      _ = (rStar 1 ^ α) ^ α⁻¹ * Q ^ α⁻¹ := Real.mul_rpow hg1_nonneg hQ.le
      _ = rStar 1 * Q ^ α⁻¹ := by rw [Real.rpow_rpow_inv hr1_nonneg hα.ne']
  · rintro ⟨k, hk, hpow⟩ Q₁ hQ₁ Q₂ hQ₂
    have hterm : ∀ Q > 0, rStar Q ^ α = k ^ α * Q := fun Q hQ ↦ by
      rw [hpow Q hQ, one_div, Real.mul_rpow hk.le (Real.rpow_nonneg hQ.le _),
        Real.rpow_inv_rpow hQ.le hα.ne']
    rw [hterm (Q₁ + Q₂) (add_pos hQ₁ hQ₂), hterm Q₁ hQ₁, hterm Q₂ hQ₂]
    ring

/-- **Lemma 2 (`lem:cauchy`) specialized to `optimalRadius`**: Under the standing assumptions of
Theorem 1, `optimalRadius a B C p` satisfies Murray's law with exponent `α > 0` if and only if
`optimalRadius a B C p Q = k * Q ^ (1 / α)` for some `k > 0`. -/
theorem optimalRadius_murray_law_iff_power_law {a B C p α : ℝ}
    (ha : 0 < a) (hB : 0 ≤ B) (hC : 0 ≤ C) (hBC : 0 < B + C) (hp : 0 < p) (hα : 0 < α) :
    (∀ Q₁ > 0, ∀ Q₂ > 0,
      optimalRadius a B C p (Q₁ + Q₂) ^ α =
        optimalRadius a B C p Q₁ ^ α + optimalRadius a B C p Q₂ ^ α) ↔
      ∃ k > 0, ∀ Q > 0, optimalRadius a B C p Q = k * Q ^ (1 / α) :=
  murray_law_iff_power_law
    (fun _ hQ ↦ optimalRadius_pos ha hB hC hBC hp hQ)
    (strictMonoOn_optimalRadius ha hB hC hBC hp).monotoneOn
    hα

/-- **Lemma 2 (`lem:cauchy`, existential form)**: Under the standing assumptions of Theorem 1,
`optimalRadius a B C p` admits a universal branching exponent `α > 0` if and only if
`optimalRadius a B C p Q = k * Q ^ (1 / α)` for some `k, α > 0`. -/
theorem optimalRadius_exists_murray_law_iff_power_law {a B C p : ℝ}
    (ha : 0 < a) (hB : 0 ≤ B) (hC : 0 ≤ C) (hBC : 0 < B + C) (hp : 0 < p) :
    (∃ α : ℝ, 0 < α ∧ ∀ Q₁ > 0, ∀ Q₂ > 0,
      optimalRadius a B C p (Q₁ + Q₂) ^ α =
        optimalRadius a B C p Q₁ ^ α + optimalRadius a B C p Q₂ ^ α) ↔
      ∃ k > 0, ∃ α > (0 : ℝ), ∀ Q > 0, optimalRadius a B C p Q = k * Q ^ (1 / α) := by
  constructor
  · rintro ⟨α, hα, hadd⟩
    obtain ⟨k, hk, hpow⟩ :=
      (optimalRadius_murray_law_iff_power_law ha hB hC hBC hp hα).mp hadd
    exact ⟨k, hk, α, hα, hpow⟩
  · rintro ⟨k, hk, α, hα, hpow⟩
    exact ⟨α, hα, (optimalRadius_murray_law_iff_power_law ha hB hC hBC hp hα).mpr ⟨k, hk, hpow⟩⟩

/-! ### Theorem 3 (`thm:single`) and Table 1 (`tab:classification`) -/

/-- Two-term homogeneous metabolic cost `Φ_γ(r, Q) = (a * Q ^ 2) * r ^ (-4) + B * r ^ γ`. -/
@[expose] noncomputable def twoTermCost (a B γ Q r : ℝ) : ℝ :=
  (a * Q ^ 2) * r ^ (-4 : ℝ) + B * r ^ γ

/-- Closed-form optimal radius `r*(Q) = ((4 * a) / (B * γ)) ^ (1 / (4 + γ)) * Q ^ (2 / (4 + γ))`
for the two-term cost `twoTermCost a B γ Q`. -/
@[expose] noncomputable def twoTermOptimalRadius (a B γ Q : ℝ) : ℝ :=
  ((4 * a) / (B * γ)) ^ (1 / (4 + γ)) * Q ^ (2 / (4 + γ))

theorem twoTermCost_def (a B γ Q r : ℝ) :
    twoTermCost a B γ Q r = (a * Q ^ 2) * r ^ (-4 : ℝ) + B * r ^ γ := rfl

theorem twoTermOptimalRadius_def (a B γ Q : ℝ) :
    twoTermOptimalRadius a B γ Q =
      ((4 * a) / (B * γ)) ^ (1 / (4 + γ)) * Q ^ (2 / (4 + γ)) := rfl

private noncomputable def twoTermCostDeriv (a B γ Q r : ℝ) : ℝ :=
  -4 * (a * Q ^ 2) * r ^ (-5 : ℝ) + B * γ * r ^ (γ - 1)

private lemma hasDerivAt_twoTermCost {a B γ Q r : ℝ} (hr : 0 < r) :
    HasDerivAt (twoTermCost a B γ Q) (twoTermCostDeriv a B γ Q r) r := by
  have h1 : HasDerivAt (fun x : ℝ ↦ (a * Q ^ 2) * x ^ (-4 : ℝ))
      (-4 * (a * Q ^ 2) * r ^ (-5 : ℝ)) r := by
    have hd := (Real.hasDerivAt_rpow_const (p := (-4 : ℝ)) (Or.inl hr.ne')).const_mul (a * Q ^ 2)
    convert hd using 1; norm_num; ring
  have h2 : HasDerivAt (fun x : ℝ ↦ B * x ^ γ) (B * γ * r ^ (γ - 1)) r := by
    have hd := (Real.hasDerivAt_rpow_const (p := γ) (Or.inl hr.ne')).const_mul B
    convert hd using 1; ring
  convert h1.add h2 using 1
  · ext x; rfl
  · rfl

private lemma twoTermOptimalRadius_pos {a B γ Q : ℝ}
    (ha : 0 < a) (hB : 0 < B) (hγ : 0 < γ) (hQ : 0 < Q) :
    0 < twoTermOptimalRadius a B γ Q := by
  rw [twoTermOptimalRadius_def]
  exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos hQ _)

private lemma twoTermOptimalRadius_rpow_eq {a B γ Q : ℝ}
    (ha : 0 < a) (hB : 0 < B) (hγ : 0 < γ) (hQ : 0 < Q) :
    B * γ * twoTermOptimalRadius a B γ Q ^ (4 + γ) = 4 * a * Q ^ 2 := by
  have h4γ : (0 : ℝ) < 4 + γ := by linarith
  have hbase : 0 ≤ (4 * a) / (B * γ) := by positivity
  rw [twoTermOptimalRadius_def, Real.mul_rpow (Real.rpow_nonneg hbase _) (Real.rpow_nonneg hQ.le _),
    one_div, Real.rpow_inv_rpow hbase h4γ.ne', ← Real.rpow_mul hQ.le,
    div_mul_cancel₀ 2 h4γ.ne', Real.rpow_two]
  field_simp [hB.ne', hγ.ne']

private lemma twoTermCostDeriv_factor {a B γ Q r : ℝ} (hr : 0 < r) :
    twoTermCostDeriv a B γ Q r =
      r ^ (-5 : ℝ) * (B * γ * r ^ (4 + γ) - 4 * a * Q ^ 2) := by
  unfold twoTermCostDeriv
  have hmul : r ^ (-5 : ℝ) * r ^ (4 + γ) = r ^ (γ - 1) := by
    rw [← Real.rpow_add hr]; ring_nf
  calc -4 * (a * Q ^ 2) * r ^ (-5 : ℝ) + B * γ * r ^ (γ - 1)
      = -4 * (a * Q ^ 2) * r ^ (-5 : ℝ) + B * γ * (r ^ (-5 : ℝ) * r ^ (4 + γ)) := by rw [hmul]
    _ = r ^ (-5 : ℝ) * (B * γ * r ^ (4 + γ) - 4 * a * Q ^ 2) := by ring

private lemma twoTermCost_strictMin {a B γ Q r : ℝ}
    (ha : 0 < a) (hB : 0 < B) (hγ : 0 < γ) (hQ : 0 < Q) (hr : 0 < r)
    (hne : r ≠ twoTermOptimalRadius a B γ Q) :
    twoTermCost a B γ Q (twoTermOptimalRadius a B γ Q) < twoTermCost a B γ Q r := by
  set r₀ := twoTermOptimalRadius a B γ Q
  have hr₀ : 0 < r₀ := twoTermOptimalRadius_pos ha hB hγ hQ
  have h4γ : (0 : ℝ) < 4 + γ := by linarith
  have hchar : B * γ * r₀ ^ (4 + γ) = 4 * a * Q ^ 2 :=
    twoTermOptimalRadius_rpow_eq ha hB hγ hQ
  have hanti : StrictAntiOn (twoTermCost a B γ Q) (Ioc 0 r₀) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioc 0 r₀)
      (fun x hx ↦ (hasDerivAt_twoTermCost hx.1).continuousAt.continuousWithinAt) ?_
    intro x hx
    rw [interior_Ioc] at hx
    rw [(hasDerivAt_twoTermCost hx.1).deriv, twoTermCostDeriv_factor hx.1]
    have hx_pow : x ^ (4 + γ) < r₀ ^ (4 + γ) := Real.rpow_lt_rpow hx.1.le hx.2 h4γ
    have hneg : B * γ * x ^ (4 + γ) - 4 * a * Q ^ 2 < 0 := by nlinarith [mul_pos hB hγ]
    exact mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos hx.1 _) hneg
  have hmono : StrictMonoOn (twoTermCost a B γ Q) (Ici r₀) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici r₀)
      (fun x hx ↦ (hasDerivAt_twoTermCost (lt_of_lt_of_le hr₀ hx)).continuousAt.continuousWithinAt)
      ?_
    intro x hx
    rw [interior_Ici] at hx
    have hx_pos : 0 < x := lt_trans hr₀ hx
    rw [(hasDerivAt_twoTermCost hx_pos).deriv, twoTermCostDeriv_factor hx_pos]
    have hx_pow : r₀ ^ (4 + γ) < x ^ (4 + γ) := Real.rpow_lt_rpow hr₀.le hx h4γ
    have hpos : 0 < B * γ * x ^ (4 + γ) - 4 * a * Q ^ 2 := by nlinarith [mul_pos hB hγ]
    exact mul_pos (Real.rpow_pos_of_pos hx_pos _) hpos
  rcases lt_trichotomy r r₀ with hlt | rfl | hgt
  · exact hanti ⟨hr, hlt.le⟩ ⟨hr₀, le_rfl⟩ hlt
  · exact (hne rfl).elim
  · exact hmono le_rfl hgt.le hgt

/-- **Theorem 3 (`thm:single`, minimality)**: For `a, B, γ, Q > 0`, `twoTermOptimalRadius a B γ Q`
is a global minimizer of `twoTermCost a B γ Q` on `(0, ∞)`. -/
theorem twoTermOptimalRadius_isMinOn {a B γ Q : ℝ}
    (ha : 0 < a) (hB : 0 < B) (hγ : 0 < γ) (hQ : 0 < Q) :
    IsMinOn (twoTermCost a B γ Q) (Ioi 0) (twoTermOptimalRadius a B γ Q) := by
  intro r hr
  by_cases hne : r = twoTermOptimalRadius a B γ Q
  · subst hne; exact le_rfl
  · exact (twoTermCost_strictMin ha hB hγ hQ hr hne).le

/-- **Theorem 3 (`thm:single`, uniqueness)**: `twoTermOptimalRadius a B γ Q` is the unique global
minimizer of `twoTermCost a B γ Q` on `(0, ∞)`. -/
theorem twoTermOptimalRadius_unique {a B γ Q r : ℝ}
    (ha : 0 < a) (hB : 0 < B) (hγ : 0 < γ) (hQ : 0 < Q)
    (hr : 0 < r) (hmin : IsMinOn (twoTermCost a B γ Q) (Ioi 0) r) :
    r = twoTermOptimalRadius a B γ Q := by
  by_contra hne
  have h1 := twoTermCost_strictMin ha hB hγ hQ hr hne
  have h2 : twoTermCost a B γ Q r ≤ twoTermCost a B γ Q (twoTermOptimalRadius a B γ Q) :=
    hmin (twoTermOptimalRadius_pos ha hB hγ hQ)
  linarith

/-- **Theorem 3 (`thm:single`, `eq:alpha_gamma`)**: The two-term cost `twoTermCost a B γ` obeys
Murray's branching law with exponent `α = (4 + γ) / 2`. -/
theorem twoTerm_murray_exponent {a B γ : ℝ}
    (ha : 0 < a) (hB : 0 < B) (hγ : 0 < γ) :
    ∀ Q₁ > 0, ∀ Q₂ > 0,
      twoTermOptimalRadius a B γ (Q₁ + Q₂) ^ ((4 + γ) / 2) =
        twoTermOptimalRadius a B γ Q₁ ^ ((4 + γ) / 2) +
          twoTermOptimalRadius a B γ Q₂ ^ ((4 + γ) / 2) := by
  have h4γ : (0 : ℝ) < 4 + γ := by linarith
  have hα : (0 : ℝ) < (4 + γ) / 2 := by linarith
  have hk : 0 < ((4 * a) / (B * γ)) ^ (1 / (4 + γ)) := Real.rpow_pos_of_pos (by positivity) _
  have hmono : MonotoneOn (twoTermOptimalRadius a B γ) (Ioi 0) := fun Q₁ hQ₁ Q₂ _ hle ↦ by
    rw [twoTermOptimalRadius_def, twoTermOptimalRadius_def]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hQ₁.out.le hle (by positivity)) hk.le
  refine (murray_law_iff_power_law
    (fun _ hQ ↦ twoTermOptimalRadius_pos ha hB hγ hQ) hmono hα).mpr ?_
  refine ⟨((4 * a) / (B * γ)) ^ (1 / (4 + γ)), hk, fun _ _ ↦ ?_⟩
  have hexp : 1 / ((4 + γ) / 2) = 2 / (4 + γ) := by field_simp [h4γ.ne']
  rw [twoTermOptimalRadius_def, hexp]

/-- **Table 1 (`tab:classification`)**: Special cases of `α = (4 + γ) / 2` for impedance matching
(`γ = 0`), Da Vinci surface law (`γ = 1`), wall-only limit (`γ = 1 + p`), and Murray's volume
law (`γ = 2`). -/
theorem classification_table_values (p : ℝ) :
    ((4 + 0 : ℝ) / 2 = 2) ∧
    ((4 + 1 : ℝ) / 2 = 5 / 2) ∧
    ((4 + (1 + p)) / 2 = (5 + p) / 2) ∧
    ((4 + 2 : ℝ) / 2 = 3) :=
  ⟨by norm_num, by norm_num, by ring, by norm_num⟩

/-! ### Corollary 6 (`cor:murray_uniqueness`) and Corollary 7 (`cor:three_term_general`) -/

private lemma two_power_sum_ne_single_power
    {c₁ c₂ D e₁ e₂ q : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (he : e₁ ≠ e₂) :
    ¬ ∀ Q > 0, c₁ * Q ^ e₁ + c₂ * Q ^ e₂ = D * Q ^ q := by
  intro hall
  have h1 : c₁ + c₂ = D := by simpa using hall 1 zero_lt_one
  have h2 : c₁ * (2 : ℝ) ^ e₁ + c₂ * (2 : ℝ) ^ e₂ = D * (2 : ℝ) ^ q := hall 2 (by norm_num)
  have h4_raw := hall 4 (by norm_num)
  have h4_eq : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
  have h4_rpow : ∀ x : ℝ, (4 : ℝ) ^ x = ((2 : ℝ) ^ x) ^ 2 := fun x ↦ by
    rw [h4_eq, ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num),
      Real.rpow_two]
  rw [h4_rpow e₁, h4_rpow e₂, h4_rpow q] at h4_raw
  set u : ℝ := (2 : ℝ) ^ e₁
  set v : ℝ := (2 : ℝ) ^ e₂
  set w : ℝ := (2 : ℝ) ^ q
  have huv : u ≠ v := fun h_eq ↦
    he ((Real.rpow_right_inj (by norm_num) (by norm_num)).mp h_eq)
  have hid : (c₁ + c₂) * (c₁ * u ^ 2 + c₂ * v ^ 2) - (c₁ * u + c₂ * v) ^ 2 =
      c₁ * c₂ * (u - v) ^ 2 := by ring
  rw [h1, h4_raw, h2] at hid
  have hzero : D * (D * w ^ 2) - (D * w) ^ 2 = 0 := by ring
  have hpos : 0 < c₁ * c₂ * (u - v) ^ 2 :=
    mul_pos (mul_pos hc₁ hc₂) (sq_pos_of_ne_zero (sub_ne_zero.mpr huv))
  linarith

private lemma optimalRadius_eq_twoTerm_of_C_eq_zero {a B p Q : ℝ}
    (ha : 0 < a) (hB : 0 < B) (hp : 0 < p) (hQ : 0 < Q) :
    optimalRadius a B 0 p Q = twoTermOptimalRadius a B 2 Q := by
  apply optimalRadius_eq_of_isMinOn ha hB.le le_rfl (by linarith) hp hQ
    (twoTermOptimalRadius_pos ha hB zero_lt_two hQ)
  intro r hr
  have hmin := twoTermOptimalRadius_isMinOn (γ := 2) ha hB zero_lt_two hQ hr
  change twoTermCost a B 2 Q (twoTermOptimalRadius a B 2 Q) ≤ twoTermCost a B 2 Q r at hmin
  change compactCostPhi a B 0 p Q (twoTermOptimalRadius a B 2 Q) ≤ compactCostPhi a B 0 p Q r
  simp only [twoTermCost_def, compactCostPhi_apply, costPhi_def, zero_mul, add_zero] at hmin ⊢
  exact hmin

private lemma optimalRadius_eq_twoTerm_of_B_eq_zero {a C p Q : ℝ}
    (ha : 0 < a) (hC : 0 < C) (hp : 0 < p) (hQ : 0 < Q) :
    optimalRadius a 0 C p Q = twoTermOptimalRadius a C (1 + p) Q := by
  apply optimalRadius_eq_of_isMinOn ha le_rfl hC.le (by linarith) hp hQ
    (twoTermOptimalRadius_pos ha hC (by linarith) hQ)
  intro r hr
  have hmin := twoTermOptimalRadius_isMinOn (γ := 1 + p) ha hC (by linarith) hQ hr
  change twoTermCost a C (1 + p) Q (twoTermOptimalRadius a C (1 + p) Q) ≤
    twoTermCost a C (1 + p) Q r at hmin
  change compactCostPhi a 0 C p Q (twoTermOptimalRadius a C (1 + p) Q) ≤
    compactCostPhi a 0 C p Q r
  simp only [twoTermCost_def, compactCostPhi_apply, costPhi_def, zero_mul, add_zero] at hmin ⊢
  exact hmin

/-- **Corollary 6 (`cor:murray_uniqueness`)**: For `a > 0`, `B, C ≥ 0` with `B + C > 0`, and
sublinear wall-thickness scaling `p ∈ (0, 1)`:
1. A universal branching exponent `α > 0` exists if and only if `B = 0` or `C = 0`.
2. Murray's cubic law (`α = 3`) holds universally if and only if `C = 0`. -/
theorem murray_scaling_uniqueness {a B C p : ℝ}
    (ha : 0 < a) (hB : 0 ≤ B) (hC : 0 ≤ C) (hBC : 0 < B + C) (hp : p ∈ Ioo 0 1) :
    ((∃ α : ℝ, 0 < α ∧ ∀ Q₁ > 0, ∀ Q₂ > 0,
      optimalRadius a B C p (Q₁ + Q₂) ^ α =
        optimalRadius a B C p Q₁ ^ α + optimalRadius a B C p Q₂ ^ α) ↔ (B = 0 ∨ C = 0)) ∧
    ((∀ Q₁ > 0, ∀ Q₂ > 0,
      optimalRadius a B C p (Q₁ + Q₂) ^ (3 : ℝ) =
        optimalRadius a B C p Q₁ ^ (3 : ℝ) + optimalRadius a B C p Q₂ ^ (3 : ℝ)) ↔ C = 0) := by
  have hp0 : 0 < p := hp.1
  have hp1 : p < 1 := hp.2
  have hCubic_of_C0 : C = 0 → ∀ Q₁ > 0, ∀ Q₂ > 0,
      optimalRadius a B C p (Q₁ + Q₂) ^ (3 : ℝ) =
        optimalRadius a B C p Q₁ ^ (3 : ℝ) + optimalRadius a B C p Q₂ ^ (3 : ℝ) := by
    rintro rfl Q₁ hQ₁ Q₂ hQ₂
    have hBpos : 0 < B := by linarith
    rw [optimalRadius_eq_twoTerm_of_C_eq_zero ha hBpos hp0 (add_pos hQ₁ hQ₂),
      optimalRadius_eq_twoTerm_of_C_eq_zero ha hBpos hp0 hQ₁,
      optimalRadius_eq_twoTerm_of_C_eq_zero ha hBpos hp0 hQ₂]
    have h3 : ((4 + 2 : ℝ) / 2) = 3 := by norm_num
    rw [← h3]
    exact twoTerm_murray_exponent ha hBpos zero_lt_two Q₁ hQ₁ Q₂ hQ₂
  have hpart1 :
      (∃ α : ℝ, 0 < α ∧ ∀ Q₁ > 0, ∀ Q₂ > 0,
        optimalRadius a B C p (Q₁ + Q₂) ^ α =
          optimalRadius a B C p Q₁ ^ α + optimalRadius a B C p Q₂ ^ α) ↔ (B = 0 ∨ C = 0) := by
    constructor
    · rintro ⟨α, hα, hadd⟩
      obtain ⟨k, hk, hpow⟩ :=
        (optimalRadius_murray_law_iff_power_law ha hB hC hBC hp0 hα).mp hadd
      by_contra hneither
      push Not at hneither
      have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hneither.1)
      have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hneither.2)
      refine two_power_sum_ne_single_power
        (c₁ := 2 * B * k ^ (6 : ℝ)) (c₂ := (1 + p) * C * k ^ (5 + p))
        (D := 4 * a) (e₁ := 6 / α) (e₂ := (5 + p) / α) (q := 2)
        (by positivity) (by positivity)
        (fun h ↦ by have := (div_left_inj₀ hα.ne').mp h; linarith) ?_
      intro Q hQ
      have hchar := optimalRadius_char ha hB hC hBC hp0 hQ
      rw [hpow Q hQ, maintenanceMarginal_def] at hchar
      have hr6 : (k * Q ^ (1 / α)) ^ (6 : ℝ) = k ^ (6 : ℝ) * Q ^ (6 / α) := by
        rw [Real.mul_rpow hk.le (Real.rpow_nonneg hQ.le _), ← Real.rpow_mul hQ.le]; ring_nf
      have hr5p : (k * Q ^ (1 / α)) ^ (5 + p) = k ^ (5 + p) * Q ^ ((5 + p) / α) := by
        rw [Real.mul_rpow hk.le (Real.rpow_nonneg hQ.le _), ← Real.rpow_mul hQ.le]; ring_nf
      rw [hr6, hr5p, ← Real.rpow_two] at hchar
      linarith
    · rintro (rfl | rfl)
      · have hCpos : 0 < C := by linarith
        refine ⟨(5 + p) / 2, by linarith, fun Q₁ hQ₁ Q₂ hQ₂ ↦ ?_⟩
        rw [optimalRadius_eq_twoTerm_of_B_eq_zero ha hCpos hp0 (add_pos hQ₁ hQ₂),
          optimalRadius_eq_twoTerm_of_B_eq_zero ha hCpos hp0 hQ₁,
          optimalRadius_eq_twoTerm_of_B_eq_zero ha hCpos hp0 hQ₂]
        have h5p : (4 + (1 + p)) / 2 = (5 + p) / 2 := by ring
        rw [← h5p]
        exact twoTerm_murray_exponent ha hCpos (by linarith) Q₁ hQ₁ Q₂ hQ₂
      · exact ⟨(3 : ℝ), by norm_num, hCubic_of_C0 rfl⟩
  refine ⟨hpart1, ⟨?_, hCubic_of_C0⟩⟩
  intro hcubic
  have hBC0 : B = 0 ∨ C = 0 := hpart1.mp ⟨(3 : ℝ), by norm_num, hcubic⟩
  rcases hBC0 with rfl | rfl
  · exfalso
    have hCpos : 0 < C := by linarith
    have heval := hcubic 1 zero_lt_one 1 zero_lt_one
    have h11 : (1 : ℝ) + 1 = 2 := by norm_num
    rw [h11, optimalRadius_eq_twoTerm_of_B_eq_zero ha hCpos hp0 (by norm_num : (0 : ℝ) < 2),
      optimalRadius_eq_twoTerm_of_B_eq_zero ha hCpos hp0 zero_lt_one] at heval
    have h4p : 4 + (1 + p) = 5 + p := by ring
    simp only [twoTermOptimalRadius_def, Real.one_rpow, mul_one, h4p] at heval
    set k : ℝ := ((4 * a) / (C * (1 + p))) ^ (1 / (5 + p))
    have hk : 0 < k := Real.rpow_pos_of_pos (by positivity) _
    have hk3 : 0 < k ^ (3 : ℝ) := Real.rpow_pos_of_pos hk 3
    have h2pow3 : ((2 : ℝ) ^ (2 / (5 + p))) ^ (3 : ℝ) = (2 : ℝ) ^ (2 / (5 + p) * 3) := by
      rw [← Real.rpow_mul (by norm_num)]
    have hmul3 : (k * (2 : ℝ) ^ (2 / (5 + p))) ^ (3 : ℝ) =
        k ^ (3 : ℝ) * (2 : ℝ) ^ (2 / (5 + p) * 3) := by
      rw [Real.mul_rpow hk.le (Real.rpow_nonneg (by norm_num) _), h2pow3]
    rw [hmul3] at heval
    have h2eq : k ^ (3 : ℝ) * (2 : ℝ) ^ (2 / (5 + p) * 3) = k ^ (3 : ℝ) * 2 := by linarith
    have h2pow : (2 : ℝ) ^ (2 / (5 + p) * 3) = (2 : ℝ) ^ (1 : ℝ) := by
      rw [Real.rpow_one]
      exact mul_left_cancel₀ hk3.ne' h2eq
    have hexp : 2 / (5 + p) * 3 = 1 :=
      (Real.rpow_right_inj (by norm_num) (by norm_num)).mp h2pow
    have h5p_eq : 5 + p = 6 := by
      have := congrArg (· * (5 + p)) hexp
      field_simp [(by linarith : (5 + p) ≠ 0)] at this
      linarith
    linarith
  · rfl

/-- General three-term metabolic cost `Φ(r, Q) = A(Q) * r ^ (-n) + B * r ^ m + C * r ^ k`. -/
@[expose] noncomputable def generalThreeTermCost (A : ℝ → ℝ) (B C n m k Q r : ℝ) : ℝ :=
  A Q * r ^ (-n) + B * r ^ m + C * r ^ k

theorem generalThreeTermCost_def (A : ℝ → ℝ) (B C n m k Q r : ℝ) :
    generalThreeTermCost A B C n m k Q r = A Q * r ^ (-n) + B * r ^ m + C * r ^ k := rfl

private lemma hasDerivAt_generalThreeTermCost {A : ℝ → ℝ} {B C n m k Q r : ℝ} (hr : 0 < r) :
    HasDerivAt (generalThreeTermCost A B C n m k Q)
      (-n * A Q * r ^ (-n - 1) + m * B * r ^ (m - 1) + k * C * r ^ (k - 1)) r := by
  have h1 : HasDerivAt (fun x : ℝ ↦ A Q * x ^ (-n)) (-n * A Q * r ^ (-n - 1)) r := by
    have hd := (Real.hasDerivAt_rpow_const (p := -n) (Or.inl hr.ne')).const_mul (A Q)
    convert hd using 1; ring
  have h2 : HasDerivAt (fun x : ℝ ↦ B * x ^ m) (m * B * r ^ (m - 1)) r := by
    have hd := (Real.hasDerivAt_rpow_const (p := m) (Or.inl hr.ne')).const_mul B
    convert hd using 1; ring
  have h3 : HasDerivAt (fun x : ℝ ↦ C * x ^ k) (k * C * r ^ (k - 1)) r := by
    have hd := (Real.hasDerivAt_rpow_const (p := k) (Or.inl hr.ne')).const_mul C
    convert hd using 1; ring
  convert (h1.add h2).add h3 using 1
  ext x; rfl

/-- **Corollary 7 (`cor:three_term_general`, sharp repair)**: Under power-law transport scaling
`A(Q) = a * Q ^ q`, `B, C > 0`, `m, k > 0`, and distinct maintenance exponents `m ≠ k`, no
positive optimal radius selector `r*(Q)` can satisfy Murray's branching law for any universal
exponent `α > 0`. -/
theorem general_three_term_incommensurability {a q B C n m k : ℝ}
    (hB : 0 < B) (hC : 0 < C)
    (hm : 0 < m) (hk_exp : 0 < k) (hmk : m ≠ k) :
    ¬ ∃ (α : ℝ) (_ : 0 < α) (rStar : ℝ → ℝ),
      (∀ Q > 0, 0 < rStar Q ∧
        IsMinOn (generalThreeTermCost (fun Q ↦ a * Q ^ q) B C n m k Q) (Ioi 0) (rStar Q)) ∧
      (∀ Q₁ > 0, ∀ Q₂ > 0, rStar (Q₁ + Q₂) ^ α = rStar Q₁ ^ α + rStar Q₂ ^ α) := by
  rintro ⟨α, hα, rStar, hmin, hadd⟩
  have hmono : MonotoneOn rStar (Ioi 0) := by
    intro Q₁ hQ₁ Q₂ hQ₂ hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · have hdiff : 0 < Q₂ - Q₁ := sub_pos.mpr hlt
      have hpow_add := hadd Q₁ hQ₁ (Q₂ - Q₁) hdiff
      rw [add_sub_cancel] at hpow_add
      have hpos_diff : 0 < rStar (Q₂ - Q₁) ^ α :=
        Real.rpow_pos_of_pos (hmin (Q₂ - Q₁) hdiff).1 α
      by_contra hlt_r
      push Not at hlt_r
      have hpow_lt : rStar Q₂ ^ α < rStar Q₁ ^ α :=
        Real.rpow_lt_rpow (hmin Q₂ hQ₂).1.le hlt_r hα
      linarith
  obtain ⟨c, hc, hpow⟩ :=
    (murray_law_iff_power_law (fun Q hQ ↦ (hmin Q hQ).1) hmono hα).mp hadd
  refine two_power_sum_ne_single_power
    (c₁ := m * B * c ^ (n + m)) (c₂ := k * C * c ^ (n + k))
    (D := n * a) (e₁ := (n + m) / α) (e₂ := (n + k) / α) (q := q)
    (by positivity) (by positivity)
    (fun h ↦ hmk (add_left_cancel ((div_left_inj₀ hα.ne').mp h))) ?_
  intro Q hQ
  set r := rStar Q
  have hr : 0 < r := (hmin Q hQ).1
  have hlocal : IsLocalMin (generalThreeTermCost (fun Q ↦ a * Q ^ q) B C n m k Q) r :=
    (hmin Q hQ).2.isLocalMin (Ioi_mem_nhds hr)
  have hd : -n * (a * Q ^ q) * r ^ (-n - 1) + m * B * r ^ (m - 1) + k * C * r ^ (k - 1) = 0 :=
    hlocal.hasDerivAt_eq_zero (hasDerivAt_generalThreeTermCost hr)
  have hmul := congrArg (· * r ^ (n + 1)) hd
  rw [zero_mul, add_mul, add_mul] at hmul
  have ht1 : -n * (a * Q ^ q) * r ^ (-n - 1) * r ^ (n + 1) = -n * a * Q ^ q := by
    rw [mul_assoc, ← Real.rpow_add hr]
    have : -n - 1 + (n + 1) = 0 := by ring
    rw [this, Real.rpow_zero]; ring
  have ht2 : m * B * r ^ (m - 1) * r ^ (n + 1) = m * B * r ^ (n + m) := by
    rw [mul_assoc, ← Real.rpow_add hr]; ring_nf
  have ht3 : k * C * r ^ (k - 1) * r ^ (n + 1) = k * C * r ^ (n + k) := by
    rw [mul_assoc, ← Real.rpow_add hr]; ring_nf
  rw [ht1, ht2, ht3] at hmul
  have hr_eq : r = c * Q ^ (1 / α) := hpow Q hQ
  have hrm : r ^ (n + m) = c ^ (n + m) * Q ^ ((n + m) / α) := by
    rw [hr_eq, Real.mul_rpow hc.le (Real.rpow_nonneg hQ.le _), ← Real.rpow_mul hQ.le]; ring_nf
  have hrk : r ^ (n + k) = c ^ (n + k) * Q ^ ((n + k) / α) := by
    rw [hr_eq, Real.mul_rpow hc.le (Real.rpow_nonneg hQ.le _), ← Real.rpow_mul hQ.le]; ring_nf
  rw [hrm, hrk] at hmul
  linarith

/-- **Counterexample to the unrefined statement of Corollary 7 (`cor:three_term_general`)**:
With `n = 4`, `m = 2`, `k = 1`, `B = 1`, `C = 1` (`m ≠ k`), the strictly positive and strictly
increasing flow coefficient `A(Q) = (1/2) Q^2 + (1/4) Q^(5/3)` admits `r*(Q) = Q^(1/3)` as the
global minimizer on `(0, ∞)` and satisfies Murray's cubic law (`α = 3`). -/
theorem cor_three_term_general_counterexample :
    let A : ℝ → ℝ := fun Q ↦ (1 / 2) * Q ^ (2 : ℝ) + (1 / 4) * Q ^ (5 / 3 : ℝ)
    let rStar : ℝ → ℝ := fun Q ↦ Q ^ (1 / 3 : ℝ)
    (∀ Q > 0, 0 < A Q) ∧
    StrictMonoOn A (Ioi 0) ∧
    (∀ Q > 0, 0 < rStar Q ∧ IsMinOn (generalThreeTermCost A 1 1 4 2 1 Q) (Ioi 0) (rStar Q)) ∧
    (∀ Q₁ > 0, ∀ Q₂ > 0, rStar (Q₁ + Q₂) ^ (3 : ℝ) = rStar Q₁ ^ (3 : ℝ) + rStar Q₂ ^ (3 : ℝ)) := by
  dsimp only
  refine ⟨fun _ _ ↦ by positivity, ?_, ?_, ?_⟩
  · intro Q₁ hQ₁ Q₂ hQ₂ hlt
    have h2 : Q₁ ^ (2 : ℝ) < Q₂ ^ (2 : ℝ) := Real.rpow_lt_rpow hQ₁.le hlt (by norm_num)
    have h53 : Q₁ ^ (5 / 3 : ℝ) < Q₂ ^ (5 / 3 : ℝ) := Real.rpow_lt_rpow hQ₁.le hlt (by norm_num)
    linarith
  · intro Q hQ
    set r₀ : ℝ := Q ^ (1 / 3 : ℝ)
    have hr₀ : 0 < r₀ := Real.rpow_pos_of_pos hQ _
    refine ⟨hr₀, ?_⟩
    set f : ℝ → ℝ := generalThreeTermCost
      (fun Q ↦ (1 / 2) * Q ^ (2 : ℝ) + (1 / 4) * Q ^ (5 / 3 : ℝ)) 1 1 4 2 1 Q
    set df : ℝ → ℝ := fun r ↦
      -4 * ((1 / 2) * Q ^ (2 : ℝ) + (1 / 4) * Q ^ (5 / 3 : ℝ)) * r ^ (-4 - 1 : ℝ) +
        2 * 1 * r ^ ((2 : ℝ) - 1) + 1 * 1 * r ^ ((1 : ℝ) - 1)
    have hderiv : ∀ r > 0, HasDerivAt f (df r) r := fun _ hr ↦ hasDerivAt_generalThreeTermCost hr
    have hfactor : ∀ r > 0, df r =
        r ^ (-5 : ℝ) * (2 * r ^ (6 : ℝ) + r ^ (5 : ℝ) -
          (2 * Q ^ (2 : ℝ) + Q ^ (5 / 3 : ℝ))) := by
      intro r hr
      dsimp only [df]
      have hmul6 : r ^ (-5 : ℝ) * r ^ (6 : ℝ) = r ^ ((2 : ℝ) - 1) := by
        rw [← Real.rpow_add hr]; norm_num
      have hmul5 : r ^ (-5 : ℝ) * r ^ (5 : ℝ) = r ^ ((1 : ℝ) - 1) := by
        rw [← Real.rpow_add hr]; norm_num
      have hexp5 : (-4 - 1 : ℝ) = -5 := by norm_num
      rw [hexp5, ← hmul6, ← hmul5]; ring
    have hr₀6 : r₀ ^ (6 : ℝ) = Q ^ (2 : ℝ) := by
      dsimp only [r₀]; rw [← Real.rpow_mul hQ.le]; norm_num
    have hr₀5 : r₀ ^ (5 : ℝ) = Q ^ (5 / 3 : ℝ) := by
      dsimp only [r₀]; rw [← Real.rpow_mul hQ.le]; norm_num
    have hanti : StrictAntiOn f (Ioc 0 r₀) := by
      refine strictAntiOn_of_deriv_neg (convex_Ioc 0 r₀)
        (fun x hx ↦ (hderiv x hx.1).continuousAt.continuousWithinAt) ?_
      intro x hx
      rw [interior_Ioc] at hx
      rw [(hderiv x hx.1).deriv, hfactor x hx.1]
      have hx6 : x ^ (6 : ℝ) < r₀ ^ (6 : ℝ) := Real.rpow_lt_rpow hx.1.le hx.2 (by norm_num)
      have hx5 : x ^ (5 : ℝ) < r₀ ^ (5 : ℝ) := Real.rpow_lt_rpow hx.1.le hx.2 (by norm_num)
      rw [hr₀6] at hx6
      rw [hr₀5] at hx5
      exact mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos hx.1 _) (by linarith)
    have hmono : StrictMonoOn f (Ici r₀) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici r₀)
        (fun x hx ↦ (hderiv x (lt_of_lt_of_le hr₀ hx)).continuousAt.continuousWithinAt) ?_
      intro x hx
      rw [interior_Ici] at hx
      have hx_pos : 0 < x := lt_trans hr₀ hx
      rw [(hderiv x hx_pos).deriv, hfactor x hx_pos]
      have hx6 : r₀ ^ (6 : ℝ) < x ^ (6 : ℝ) := Real.rpow_lt_rpow hr₀.le hx (by norm_num)
      have hx5 : r₀ ^ (5 : ℝ) < x ^ (5 : ℝ) := Real.rpow_lt_rpow hr₀.le hx (by norm_num)
      rw [hr₀6] at hx6
      rw [hr₀5] at hx5
      exact mul_pos (Real.rpow_pos_of_pos hx_pos _) (by linarith)
    intro x hx
    rcases lt_trichotomy x r₀ with hlt | rfl | hgt
    · exact (hanti ⟨hx, hlt.le⟩ ⟨hr₀, le_rfl⟩ hlt).le
    · exact le_rfl
    · exact (hmono le_rfl hgt.le hgt).le
  · intro Q₁ hQ₁ Q₂ hQ₂
    have hinv : ∀ Q : ℝ, 0 < Q → (Q ^ (1 / 3 : ℝ)) ^ (3 : ℝ) = Q := fun Q hQ ↦ by
      rw [← Real.rpow_mul hQ.le]; norm_num
    rw [hinv (Q₁ + Q₂) (add_pos hQ₁ hQ₂), hinv Q₁ hQ₁, hinv Q₂ hQ₂]

/-! ### Proposition 8 (`prop:bennett`) -/

/-- **Proposition 8 (`prop:bennett`)**: Matching the wall-dominated two-term cost `Φ_{1+p}(r, Q)`
with Bennett's EPIC two-term cost `(a * Q ^ 2) * r ^ (-4) + b_EPIC * r ^ m` uniquely determines
`b_EPIC = C`, `m = 1 + p`, and `(4 + m) / 2 = (5 + p) / 2`. -/
theorem bennett_parameter_determination {a C bEPIC p m : ℝ}
    (hC : 0 < C)
    (heq : ∀ Q > 0, ∀ r > 0, twoTermCost a C (1 + p) Q r = twoTermCost a bEPIC m Q r) :
    C = bEPIC ∧ m = 1 + p ∧ (4 + m) / 2 = (5 + p) / 2 := by
  have hterm : ∀ r > 0, C * r ^ (1 + p) = bEPIC * r ^ m := by
    intro r hr
    have h1 := heq 1 zero_lt_one r hr
    simp only [twoTermCost_def] at h1
    linarith
  have hC_eq : C = bEPIC := by
    have h1 := hterm 1 zero_lt_one
    simpa using h1
  have hm_eq : m = 1 + p := by
    have h2 := hterm 2 (by norm_num)
    rw [← hC_eq] at h2
    have hpow : (2 : ℝ) ^ (1 + p) = (2 : ℝ) ^ m := mul_left_cancel₀ hC.ne' h2
    exact ((Real.rpow_right_inj (by norm_num) (by norm_num)).mp hpow).symm
  refine ⟨hC_eq, hm_eq, ?_⟩
  rw [hm_eq]; ring

/-- Numerical specialization of Proposition 8 (`prop:bennett`) at the porcine coronary histological
exponent `p = 0.77`, giving `m = 1.77` and `(5 + p) / 2 = 2.885`. -/
theorem bennett_porcine_coronary_values :
    (1 + (0.77 : ℝ) = 1.77) ∧ ((5 + (0.77 : ℝ)) / 2 = 2.885) := by
  norm_num

end Papers.arxiv_2603_13687
