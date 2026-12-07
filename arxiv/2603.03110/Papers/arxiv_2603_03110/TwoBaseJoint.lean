module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wayne M Lawton, "Joint distribution of
   leftmost digits in positional notation and Schanuels's conjecture", arXiv:2603.03110 (v2),
   https://arxiv.org/abs/2603.03110v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_03110.PositionalNotation
public import Papers.arxiv_2603_03110.TorusKronecker

import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Topology.Algebra.Group.Quotient

/-!
# Joint Distribution of Leftmost Digits for Two Bases

This module formalizes Section 2 of Wayne M. Lawton, *Joint distribution of
leftmost digits in positional notation and Schanuels's conjecture* (`arXiv:2603.03110v2`).

## Main declarations

- `Papers.arxiv_2603_03110.jointLeftmostDigitHom2`: the two-base joint leftmost-digit map
  $d_B : \mathbb{R}_+ \to \{1, \dots, b_1 - 1\} \times \{1, \dots, b_2 - 1\}$ for $b_1, b_2 \ge 3$.
- `Papers.arxiv_2603_03110.not_linearIndependent_log_pair_iff_exists_base_pow`: characterization
  of $\mathbb{Q}$-linear dependence of $\ln b_1$ and $\ln b_2$ via a common integer root $a \ge 2$
  with $b_1 = a^{e_1}$, $b_2 = a^{e_2}$, and $\gcd(e_1, e_2) = 1$.
- `Papers.arxiv_2603_03110.jointLeftmostDigitHom2_eq_iff_mem_inter`: digit-lift intersection
  criterion
  $d_B(x) = (j_1, j_2) \iff d_{a^{e_1 e_2}}(x) \in S(b_1, e_2, j_1) \cap S(b_2, e_1, j_2)$.
- `Papers.arxiv_2603_03110.example_four_eight_mem_range_iff`: exact image characterization
  $(j_1, j_2) \in \mathrm{range}(d_{(4, 8)}) \iff
  (j_1, j_2) \notin \{(2, 3), (2, 6), (2, 7), (3, 2), (3, 4), (3, 5)\}$.
- `Papers.arxiv_2603_03110.mem_range_jointLeftmostDigitHom2_iff_exists_zpow`: image criterion
  $(j_1, j_2) \in \mathrm{range}(d_B) \iff \exists c \in \mathbb{Z},\ \frac{j_1}{j_2 + 1} < a^c <
  \frac{j_1 + 1}{j_2}$.
- `Papers.arxiv_2603_03110.surjective_jointLeftmostDigitHom2_iff`: surjectivity dichotomy
  $\mathrm{Surjective}(d_B) \iff \mathrm{LinearIndependent}\ \mathbb{Q}\ ![\ln b_1, \ln b_2]$ for
  distinct bases $b_1, b_2 \ge 3$.
- `Papers.arxiv_2603_03110.surjective_jointLeftmostDigitHom2_three_four`: unconditional
  intended-domain witness establishing surjectivity of $d_{(3, 4)}$.

## Source correspondence

- `integers.tex`:
  `jointLeftmostDigitHom2`, `not_linearIndependent_log_pair_iff_exists_base_pow`,
  `jointLeftmostDigitHom2_eq_iff_mem_inter`.
- `integers.tex`:
  `example_four_eight_base_relations`, `example_four_eight_table_cell_one_three`,
  `example_four_eight_mem_range_iff`, `example_four_eight_excluded_pairs`,
  `not_surjective_jointLeftmostDigitHom2_four_eight`, `leftmostDigit_four_thirtyTwo`.
- `integers.tex`:
  `jointLeftmostDigitHom2_eq_iff_exists_zpow_pair`,
  `mem_range_jointLeftmostDigitHom2_iff_exists_zpow`, `not_mem_Icc_three_of_base_three`,
  `not_surjective_jointLeftmostDigitHom2_of_not_linearIndependent_log`,
  `surjective_jointLeftmostDigitHom2_of_linearIndependent_log`,
  `surjective_jointLeftmostDigitHom2_iff`, `surjective_jointLeftmostDigitHom2_three_four`.

## Formalization notes

- In `\label{ex1}` for $B = (4, 8)$, the paper writes $e_2 = 2$ in the opening sentence while
  using $8 = 2^3 \ne 2^2$ and $b = 4^3 = 8^2 = 64$ in the computation; in the table of values of
  $d_{64}(x)$, cell $(j_1 = 1, j_2 = 3)$ lists `24-32`, whereas
  $S(4, 3, 1) \cap S(8, 2, 3) = \{24, \dots, 31\}$ and $d_4(32) = 2$, $d_8(32) = 4$ place $32$ in
  cell $(j_1 = 2, j_2 = 4)$.
- In `\label{thm1}`, the pair $(2, 3)$ lies in $\{1, \dots, b_1 - 1\} \times \{1, \dots, b_2 - 1\}$
  whenever $b_2 \ge 4$; when $b_2 = 3$ (so $b_1 \ge 4$, e.g. $B = (9, 3)$), $(3, 2)$ lies in the
  codomain and is likewise excluded from the range of $d_B$.
-/

@[expose] public section

namespace Papers.arxiv_2603_03110

open AddCircle Filter Function Real Set Topology

/-! ### Two-Base Joint Leftmost-Digit Map $d_B$ -/

/-- The joint leftmost-digit map
$d_B : \mathbb{R}_+ \to \{1, \dots, b_1 - 1\} \times \{1, \dots, b_2 - 1\}$
for integer bases $b_1, b_2 \ge 3$, defined by $d_B(x) = (d_{b_1}(x), d_{b_2}(x))$. -/
noncomputable def jointLeftmostDigitHom2 (b₁ b₂ : ℕ) (hb₁ : 3 ≤ b₁) (hb₂ : 3 ≤ b₂)
    (x : Set.Ioi (0 : ℝ)) : Finset.Icc 1 (b₁ - 1) × Finset.Icc 1 (b₂ - 1) :=
  (leftmostDigitHom b₁ hb₁ x, leftmostDigitHom b₂ hb₂ x)

/-- Definitional unfolding of `jointLeftmostDigitHom2`. -/
lemma jointLeftmostDigitHom2_def (b₁ b₂ : ℕ) (hb₁ : 3 ≤ b₁) (hb₂ : 3 ≤ b₂)
    (x : Set.Ioi (0 : ℝ)) :
    jointLeftmostDigitHom2 b₁ b₂ hb₁ hb₂ x =
      (leftmostDigitHom b₁ hb₁ x, leftmostDigitHom b₂ hb₂ x) :=
  rfl

/-- First coordinate of `jointLeftmostDigitHom2`. -/
@[simp, grind =]
lemma fst_jointLeftmostDigitHom2 (b₁ b₂ : ℕ) (hb₁ : 3 ≤ b₁) (hb₂ : 3 ≤ b₂)
    (x : Set.Ioi (0 : ℝ)) :
    (jointLeftmostDigitHom2 b₁ b₂ hb₁ hb₂ x).1 = leftmostDigitHom b₁ hb₁ x :=
  rfl

/-- Second coordinate of `jointLeftmostDigitHom2`. -/
@[simp, grind =]
lemma snd_jointLeftmostDigitHom2 (b₁ b₂ : ℕ) (hb₁ : 3 ≤ b₁) (hb₂ : 3 ≤ b₂)
    (x : Set.Ioi (0 : ℝ)) :
    (jointLeftmostDigitHom2 b₁ b₂ hb₁ hb₂ x).2 = leftmostDigitHom b₂ hb₂ x :=
  rfl

/-- Componentwise equality criterion for `jointLeftmostDigitHom2`. -/
lemma jointLeftmostDigitHom2_eq_iff {b₁ b₂ : ℕ} (hb₁ : 3 ≤ b₁) (hb₂ : 3 ≤ b₂)
    (x : Set.Ioi (0 : ℝ)) (j₁ : Finset.Icc 1 (b₁ - 1)) (j₂ : Finset.Icc 1 (b₂ - 1)) :
    jointLeftmostDigitHom2 b₁ b₂ hb₁ hb₂ x = (j₁, j₂) ↔
      leftmostDigit b₁ x.1 = j₁.1 ∧ leftmostDigit b₂ x.1 = j₂.1 := by
  rw [jointLeftmostDigitHom2_def, Prod.mk.injEq, Subtype.ext_iff, Subtype.ext_iff]
  rfl

/-! ### Rational Dependence of $\ln b_1$ and $\ln b_2$ -/

private lemma exists_pow_eq_pow_of_not_linearIndependent_log {b₁ b₂ : ℕ}
    (hb₁ : 3 ≤ b₁) (hb₂ : 3 ≤ b₂)
    (hdep : ¬ LinearIndependent ℚ ![Real.log b₁, Real.log b₂]) :
    ∃ m₁ m₂ : ℕ, 1 ≤ m₁ ∧ 1 ≤ m₂ ∧ b₁ ^ m₁ = b₂ ^ m₂ := by
  rw [Fintype.linearIndependent_iff] at hdep
  push Not at hdep
  rcases hdep with ⟨q, hq_sum, i₀, hi₀⟩
  let N : ℕ := (q 0).den * (q 1).den
  have hN_pos : 0 < N := Nat.mul_pos (q 0).den_pos (q 1).den_pos
  let z₀ : ℤ := (q 0).num * ((q 1).den : ℤ)
  let z₁ : ℤ := (q 1).num * ((q 0).den : ℤ)
  have hz₀_eq : (N : ℚ) * q 0 = z₀ := by
    dsimp only [N, z₀]
    have h0 : ((q 0).den : ℚ) * q 0 = ((q 0).num : ℚ) := Rat.den_mul_eq_num (q 0)
    calc (((q 0).den * (q 1).den : ℕ) : ℚ) * q 0
        = ((q 1).den : ℚ) * (((q 0).den : ℚ) * q 0) := by push_cast; ring
      _ = ((q 1).den : ℚ) * ((q 0).num : ℚ) := by rw [h0]
      _ = (((q 0).num * ((q 1).den : ℤ) : ℤ) : ℚ) := by push_cast; ring
  have hz₁_eq : (N : ℚ) * q 1 = z₁ := by
    dsimp only [N, z₁]
    have h1 : ((q 1).den : ℚ) * q 1 = ((q 1).num : ℚ) := Rat.den_mul_eq_num (q 1)
    calc (((q 0).den * (q 1).den : ℕ) : ℚ) * q 1
        = ((q 0).den : ℚ) * (((q 1).den : ℚ) * q 1) := by push_cast; ring
      _ = ((q 0).den : ℚ) * ((q 1).num : ℚ) := by rw [h1]
      _ = (((q 1).num * ((q 0).den : ℤ) : ℤ) : ℚ) := by push_cast; ring
  have hz_nontriv : z₀ ≠ 0 ∨ z₁ ≠ 0 := by
    have hN_ne : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
    fin_cases i₀
    · left
      intro hz0
      have hNq : (N : ℚ) * q 0 = 0 := by rw [hz₀_eq, hz0, Int.cast_zero]
      exact hi₀ ((mul_eq_zero.mp hNq).resolve_left hN_ne)
    · right
      intro hz1
      have hNq : (N : ℚ) * q 1 = 0 := by rw [hz₁_eq, hz1, Int.cast_zero]
      exact hi₀ ((mul_eq_zero.mp hNq).resolve_left hN_ne)
  have hq_real : (q 0 : ℝ) * Real.log b₁ + (q 1 : ℝ) * Real.log b₂ = 0 := by
    simpa [Fin.sum_univ_two, Rat.smul_def] using hq_sum
  have hz_real : (z₀ : ℝ) * Real.log b₁ + (z₁ : ℝ) * Real.log b₂ = 0 := by
    have hz₀_r : (z₀ : ℝ) = (N : ℝ) * (q 0 : ℝ) := by exact_mod_cast hz₀_eq.symm
    have hz₁_r : (z₁ : ℝ) = (N : ℝ) * (q 1 : ℝ) := by exact_mod_cast hz₁_eq.symm
    calc (z₀ : ℝ) * Real.log b₁ + (z₁ : ℝ) * Real.log b₂
        = (N : ℝ) * ((q 0 : ℝ) * Real.log b₁ + (q 1 : ℝ) * Real.log b₂) := by
          rw [hz₀_r, hz₁_r]; ring
      _ = 0 := by rw [hq_real, mul_zero]
  have hb₁_gt1 : (1 : ℝ) < (b₁ : ℝ) := by exact_mod_cast (show 1 < b₁ by omega)
  have hb₂_gt1 : (1 : ℝ) < (b₂ : ℝ) := by exact_mod_cast (show 1 < b₂ by omega)
  have hb₁_pos : (0 : ℝ) < (b₁ : ℝ) := by linarith
  have hb₂_pos : (0 : ℝ) < (b₂ : ℝ) := by linarith
  have hlog_prod : Real.log ((b₁ : ℝ) ^ z₀ * (b₂ : ℝ) ^ z₁) = 0 := by
    rw [Real.log_mul (zpow_ne_zero z₀ hb₁_pos.ne') (zpow_ne_zero z₁ hb₂_pos.ne'),
      Real.log_zpow, Real.log_zpow]
    exact hz_real
  have hprod_eq_one : (b₁ : ℝ) ^ z₀ * (b₂ : ℝ) ^ z₁ = 1 := by
    have hpos : 0 < (b₁ : ℝ) ^ z₀ * (b₂ : ℝ) ^ z₁ :=
      mul_pos (zpow_pos hb₁_pos z₀) (zpow_pos hb₂_pos z₁)
    rcases Real.log_eq_zero.mp hlog_prod with h0 | h1 | hm1
    · linarith
    · exact h1
    · linarith
  have hz₀_ne : z₀ ≠ 0 := by
    intro hz0
    have hz1 : z₁ ≠ 0 := by simpa [hz0] using hz_nontriv
    have h1 : (b₂ : ℝ) ^ z₁ = 1 := by simpa [hz0] using hprod_eq_one
    exact hz1 ((zpow_eq_one_iff_right₀ hb₂_pos.le hb₂_gt1.ne').mp h1)
  have hz₁_ne : z₁ ≠ 0 := by
    intro hz1
    have h1 : (b₁ : ℝ) ^ z₀ = 1 := by simpa [hz1] using hprod_eq_one
    exact hz₀_ne ((zpow_eq_one_iff_right₀ hb₁_pos.le hb₁_gt1.ne').mp h1)
  rcases lt_or_gt_of_ne hz₀_ne with hz₀_neg | hz₀_pos
  · have hz₁_pos : 0 < z₁ := by
      by_contra hle
      push Not at hle
      have h1 : (b₁ : ℝ) ^ z₀ < 1 := (zpow_lt_one_iff_right₀ hb₁_gt1).mpr hz₀_neg
      have h2 : (b₂ : ℝ) ^ z₁ ≤ 1 := zpow_le_one_of_nonpos₀ hb₂_gt1.le hle
      have hp2 : 0 < (b₂ : ℝ) ^ z₁ := zpow_pos hb₂_pos z₁
      nlinarith
    let m₁ : ℕ := (-z₀).toNat
    let m₂ : ℕ := z₁.toNat
    have hm₁_eq : (m₁ : ℤ) = -z₀ := Int.toNat_of_nonneg (by omega)
    have hm₂_eq : (m₂ : ℤ) = z₁ := Int.toNat_of_nonneg (by omega)
    refine ⟨m₁, m₂, by omega, by omega, ?_⟩
    have hreal_eq : ((b₁ ^ m₁ : ℕ) : ℝ) = ((b₂ ^ m₂ : ℕ) : ℝ) := by
      have hz₀' : z₀ = -(m₁ : ℤ) := by omega
      have h1 : (b₁ : ℝ) ^ (-(m₁ : ℤ)) * (b₂ : ℝ) ^ (m₂ : ℤ) = 1 := by
        simpa [hz₀', hm₂_eq] using hprod_eq_one
      rw [zpow_neg, zpow_natCast, zpow_natCast, inv_mul_eq_one₀ (pow_ne_zero m₁ hb₁_pos.ne')] at h1
      exact_mod_cast h1
    exact Nat.cast_injective hreal_eq
  · have hz₁_neg : z₁ < 0 := by
      by_contra hge
      push Not at hge
      have h1 : 1 < (b₁ : ℝ) ^ z₀ := (one_lt_zpow_iff_right₀ hb₁_gt1).mpr hz₀_pos
      have h2 : 1 ≤ (b₂ : ℝ) ^ z₁ := one_le_zpow₀ hb₂_gt1.le hge
      have hmul : 1 * 1 < (b₁ : ℝ) ^ z₀ * (b₂ : ℝ) ^ z₁ := by nlinarith
      linarith
    let m₁ : ℕ := z₀.toNat
    let m₂ : ℕ := (-z₁).toNat
    have hm₁_eq : (m₁ : ℤ) = z₀ := Int.toNat_of_nonneg (by omega)
    have hm₂_eq : (m₂ : ℤ) = -z₁ := Int.toNat_of_nonneg (by omega)
    refine ⟨m₁, m₂, by omega, by omega, ?_⟩
    have hreal_eq : ((b₁ ^ m₁ : ℕ) : ℝ) = ((b₂ ^ m₂ : ℕ) : ℝ) := by
      have hz₁' : z₁ = -(m₂ : ℤ) := by omega
      have h1 : (b₁ : ℝ) ^ (m₁ : ℤ) * (b₂ : ℝ) ^ (-(m₂ : ℤ)) = 1 := by
        simpa [hm₁_eq, hz₁'] using hprod_eq_one
      rw [zpow_neg, zpow_natCast, zpow_natCast, mul_inv_eq_one₀ (pow_ne_zero m₂ hb₂_pos.ne')] at h1
      exact_mod_cast h1
    exact Nat.cast_injective hreal_eq

private lemma exists_base_pow_of_pow_eq_pow {b₁ b₂ m₁ m₂ : ℕ}
    (hb₁ : 3 ≤ b₁) (hb₂ : 3 ≤ b₂) (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) (hpow : b₁ ^ m₁ = b₂ ^ m₂) :
    ∃ a e₁ e₂ : ℕ, 2 ≤ a ∧ 1 ≤ e₁ ∧ 1 ≤ e₂ ∧ Nat.Coprime e₁ e₂ ∧ b₁ = a ^ e₁ ∧ b₂ = a ^ e₂ := by
  let g : ℕ := Nat.gcd m₁ m₂
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left m₂ (by omega)
  let e₂ : ℕ := m₁ / g
  let e₁ : ℕ := m₂ / g
  have hm₁_decomp : g * e₂ = m₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_left m₁ m₂)
  have hm₂_decomp : g * e₁ = m₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_right m₁ m₂)
  have he₁_pos : 1 ≤ e₁ :=
    Nat.pos_of_mul_pos_left (by omega : 0 < g * e₁)
  have he₂_pos : 1 ≤ e₂ :=
    Nat.pos_of_mul_pos_left (by omega : 0 < g * e₂)
  have hcop : Nat.Coprime e₁ e₂ := (Nat.coprime_div_gcd_div_gcd hg_pos).symm
  have hred_pow : b₁ ^ e₂ = b₂ ^ e₁ := by
    apply (Nat.pow_left_inj hg_pos.ne').mp
    calc (b₁ ^ e₂) ^ g = b₁ ^ (e₂ * g) := (pow_mul b₁ e₂ g).symm
      _ = b₁ ^ m₁ := by rw [mul_comm, hm₁_decomp]
      _ = b₂ ^ m₂ := hpow
      _ = b₂ ^ (e₁ * g) := by rw [mul_comm, hm₂_decomp]
      _ = (b₂ ^ e₁) ^ g := pow_mul b₂ e₁ g
  have hfac_eq : ∀ p : ℕ, e₂ * b₁.factorization p = e₁ * b₂.factorization p := by
    intro p
    have h := congrArg (fun n : ℕ ↦ n.factorization p) hred_pow
    simpa [Nat.factorization_pow] using h
  let k : ℕ → ℕ := fun p ↦ b₁.factorization p / e₁
  have hb₁_fac : ∀ p : ℕ, b₁.factorization p = k p * e₁ := by
    intro p
    have hdvd : e₁ ∣ b₁.factorization p :=
      hcop.dvd_of_dvd_mul_left ⟨b₂.factorization p, hfac_eq p⟩
    exact (Nat.div_mul_cancel hdvd).symm
  have hb₂_fac : ∀ p : ℕ, b₂.factorization p = k p * e₂ := by
    intro p
    have h1 : e₁ * b₂.factorization p = e₁ * (k p * e₂) := by
      calc e₁ * b₂.factorization p = e₂ * b₁.factorization p := (hfac_eq p).symm
        _ = e₂ * (k p * e₁) := by rw [hb₁_fac p]
        _ = e₁ * (k p * e₂) := by ring
    exact Nat.eq_of_mul_eq_mul_left he₁_pos h1
  have hpf_eq : b₁.primeFactors = b₂.primeFactors := by
    have h1 : (b₁ ^ e₂).primeFactors = b₁.primeFactors := Nat.primeFactors_pow b₁ (by omega)
    have h2 : (b₂ ^ e₁).primeFactors = b₂.primeFactors := Nat.primeFactors_pow b₂ (by omega)
    rw [← h1, ← h2, hred_pow]
  let a : ℕ := ∏ p ∈ b₁.primeFactors, p ^ k p
  have ha_pow_e₁ : b₁ = a ^ e₁ := by
    calc b₁ = b₁.factorization.prod (· ^ ·) := (Nat.prod_factorization_pow_eq_self (by omega)).symm
      _ = ∏ p ∈ b₁.primeFactors, p ^ b₁.factorization p :=
          Nat.prod_factorization_eq_prod_primeFactors (· ^ ·)
      _ = ∏ p ∈ b₁.primeFactors, (p ^ k p) ^ e₁ := by
          refine Finset.prod_congr rfl fun p _ ↦ ?_
          rw [hb₁_fac p, pow_mul]
      _ = a ^ e₁ := Finset.prod_pow _ _ _
  have ha_pow_e₂ : b₂ = a ^ e₂ := by
    calc b₂ = b₂.factorization.prod (· ^ ·) := (Nat.prod_factorization_pow_eq_self (by omega)).symm
      _ = ∏ p ∈ b₂.primeFactors, p ^ b₂.factorization p :=
          Nat.prod_factorization_eq_prod_primeFactors (· ^ ·)
      _ = ∏ p ∈ b₁.primeFactors, (p ^ k p) ^ e₂ := by
          rw [← hpf_eq]
          refine Finset.prod_congr rfl fun p _ ↦ ?_
          rw [hb₂_fac p, pow_mul]
      _ = a ^ e₂ := Finset.prod_pow _ _ _
  have ha_ge2 : 2 ≤ a := by
    by_contra hlt
    interval_cases a
    · rw [zero_pow (by omega : e₁ ≠ 0)] at ha_pow_e₁
      omega
    · rw [one_pow] at ha_pow_e₁
      omega
  exact ⟨a, e₁, e₂, ha_ge2, he₁_pos, he₂_pos, hcop, ha_pow_e₁, ha_pow_e₂⟩

/-- For distinct integer bases $b_1, b_2 \ge 3$, $\ln b_1$ and $\ln b_2$ are $\mathbb{Q}$-linearly
dependent if and only if there exist integers $a \ge 2$ and $e_1, e_2 \ge 1$ with
$\gcd(e_1, e_2) = 1$ such that $b_1 = a^{e_1}$ and $b_2 = a^{e_2}$. -/
theorem not_linearIndependent_log_pair_iff_exists_base_pow {b₁ b₂ : ℕ}
    (hb₁ : 3 ≤ b₁) (hb₂ : 3 ≤ b₂) :
    ¬ LinearIndependent ℚ ![Real.log b₁, Real.log b₂] ↔
      ∃ a e₁ e₂ : ℕ, 2 ≤ a ∧ 1 ≤ e₁ ∧ 1 ≤ e₂ ∧ Nat.Coprime e₁ e₂ ∧ b₁ = a ^ e₁ ∧ b₂ = a ^ e₂ := by
  constructor
  · intro hdep
    obtain ⟨m₁, m₂, hm₁, hm₂, hpow⟩ :=
      exists_pow_eq_pow_of_not_linearIndependent_log hb₁ hb₂ hdep
    exact exists_base_pow_of_pow_eq_pow hb₁ hb₂ hm₁ hm₂ hpow
  · rintro ⟨a, e₁, e₂, ha, _he₁, he₂, _hcop, hb₁_eq, hb₂_eq⟩ hli
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
    have hlog₁ : Real.log b₁ = (e₁ : ℝ) * Real.log a := by
      have : (b₁ : ℝ) = (a : ℝ) ^ e₁ := by exact_mod_cast hb₁_eq
      rw [this, Real.log_pow]
    have hlog₂ : Real.log b₂ = (e₂ : ℝ) * Real.log a := by
      have : (b₂ : ℝ) = (a : ℝ) ^ e₂ := by exact_mod_cast hb₂_eq
      rw [this, Real.log_pow]
    let q : Fin 2 → ℚ := ![(e₂ : ℚ), -(e₁ : ℚ)]
    have hsum : ∑ i : Fin 2, q i • (![Real.log b₁, Real.log b₂] i) = 0 := by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, q, Rat.smul_def, Rat.cast_natCast, Rat.cast_neg, hlog₁, hlog₂]
      ring
    have hq0 : q 0 = 0 := Fintype.linearIndependent_iff.mp hli q hsum 0
    have he₂_zero : (e₂ : ℚ) = 0 := hq0
    exact (Nat.cast_ne_zero.mpr (by omega : e₂ ≠ 0)) he₂_zero

/-! ### Digit-Lift Intersection Criterion -/

/-- When $b_1 = a^{e_1}$ and $b_2 = a^{e_2}$ with $e_1, e_2 \ge 1$, the joint leftmost-digit map
satisfies $d_B(x) = (j_1, j_2)$ if and only if $d_{a^{e_1 e_2}}(x) \in
S(b_1, e_2, j_1) \cap S(b_2, e_1, j_2)$. -/
theorem jointLeftmostDigitHom2_eq_iff_mem_inter {a e₁ e₂ b₁ b₂ : ℕ}
    (he₁ : 1 ≤ e₁) (he₂ : 1 ≤ e₂) (hb₁_eq : b₁ = a ^ e₁) (hb₂_eq : b₂ = a ^ e₂)
    (hb₁ : 3 ≤ b₁) (hb₂ : 3 ≤ b₂)
    (x : Set.Ioi (0 : ℝ)) (j₁ : Finset.Icc 1 (b₁ - 1)) (j₂ : Finset.Icc 1 (b₂ - 1)) :
    jointLeftmostDigitHom2 b₁ b₂ hb₁ hb₂ x = (j₁, j₂) ↔
      leftmostDigit (a ^ (e₁ * e₂)) x.1 ∈
        digitLiftSet b₁ e₂ j₁.1 ∩ digitLiftSet b₂ e₁ j₂.1 := by
  have hpow₁ : b₁ ^ e₂ = a ^ (e₁ * e₂) := by rw [hb₁_eq, ← pow_mul]
  have hpow₂ : b₂ ^ e₁ = a ^ (e₁ * e₂) := by rw [hb₂_eq, ← pow_mul, mul_comm]
  rw [jointLeftmostDigitHom2_eq_iff, Finset.mem_inter,
    leftmostDigit_eq_iff_mem_digitLiftSet hb₁ he₂ j₁.2 x.2,
    leftmostDigit_eq_iff_mem_digitLiftSet hb₂ he₁ j₂.2 x.2, hpow₁, hpow₂]

/-! ### Base Pair $B = (4, 8)$ -/

/-- Arithmetic identities for $B = (4, 8)$: $4 = 2^2$, $8 = 2^3$, $\gcd(2, 3) = 1$, and
$4^3 = 8^2 = 64$. -/
theorem example_four_eight_base_relations :
    4 = 2 ^ 2 ∧ 8 = 2 ^ 3 ∧ Nat.Coprime 2 3 ∧ 4 ^ 3 = 64 ∧ 8 ^ 2 = 64 := by
  decide

/-- In Example 1 for $B = (4, 8)$, cell $(j_1 = 1, j_2 = 3)$ has
digit-lift intersection $S(4, 3, 1) \cap S(8, 2, 3) = \{24, \dots, 31\}$, so $32$ lies in
cell $(j_1 = 2, j_2 = 4)$ rather than $(1, 3)$. -/
theorem example_four_eight_table_cell_one_three :
    digitLiftSet 4 3 1 ∩ digitLiftSet 8 2 3 = Finset.Icc 24 31 ∧
      32 ∉ digitLiftSet 4 3 1 ∩ digitLiftSet 8 2 3 ∧
      32 ∈ digitLiftSet 4 3 2 ∩ digitLiftSet 8 2 4 := by
  decide

/-- Exact image characterization for $B = (4, 8)$: a pair
$(j_1, j_2) \in \{1, 2, 3\} \times \{1, \dots, 7\}$ belongs to the range of $d_{(4, 8)}$ if
and only if $(j_1, j_2) \notin \{(2, 3), (2, 6), (2, 7), (3, 2), (3, 4), (3, 5)\}$. -/
theorem example_four_eight_mem_range_iff
    (j₁ : Finset.Icc 1 (4 - 1)) (j₂ : Finset.Icc 1 (8 - 1)) :
    (j₁, j₂) ∈ Set.range (jointLeftmostDigitHom2 4 8 (by decide) (by decide)) ↔
      (j₁.1, j₂.1) ∉ ({(2, 3), (2, 6), (2, 7), (3, 2), (3, 4), (3, 5)} : Finset (ℕ × ℕ)) := by
  have hinter :
      (j₁, j₂) ∈ Set.range (jointLeftmostDigitHom2 4 8 (by decide) (by decide)) ↔
        (digitLiftSet 4 3 j₁.1 ∩ digitLiftSet 8 2 j₂.1).Nonempty := by
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨_, (jointLeftmostDigitHom2_eq_iff_mem_inter (a := 2) (e₁ := 2) (e₂ := 3)
        (b₁ := 4) (b₂ := 8) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) x j₁ j₂).mp hx⟩
    · rintro ⟨m, hm⟩
      have hm_sub : m ∈ Finset.Icc 1 (64 - 1) := by
        simpa using digitLiftSet_subset_Icc (b := 4) (e := 3) (j := j₁.1) (by decide) j₁.2
          (Finset.mem_inter.mp hm).1
      have hm_pos : (0 : ℝ) < (m : ℝ) := by
        exact_mod_cast (show 0 < m by have := (Finset.mem_Icc.mp hm_sub).1; omega)
      let x : Set.Ioi (0 : ℝ) := ⟨(m : ℝ), hm_pos⟩
      have hdig : leftmostDigit 64 x.1 = m :=
        leftmostDigit_natCast_of_mem_Icc (b := 64) (j := m) (by decide) hm_sub
      refine ⟨x, (jointLeftmostDigitHom2_eq_iff_mem_inter (a := 2) (e₁ := 2) (e₂ := 3)
        (b₁ := 4) (b₂ := 8) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) x j₁ j₂).mpr ?_⟩
      change leftmostDigit 64 x.1 ∈ digitLiftSet 4 3 j₁.1 ∩ digitLiftSet 8 2 j₂.1
      rw [hdig]
      exact hm
  rw [hinter]
  rcases j₁ with ⟨j₁, hj₁⟩
  rcases j₂ with ⟨j₂, hj₂⟩
  rw [Finset.mem_Icc] at hj₁ hj₂
  have hj₁_le : j₁ ≤ 3 := by omega
  have hj₂_le : j₂ ≤ 7 := by omega
  dsimp only
  interval_cases j₁ <;> interval_cases j₂ <;> decide

/-- For $B = (4, 8)$, the six pairs $(2, 3), (2, 6), (2, 7), (3, 2), (3, 4), (3, 5)$ have empty
digit-lift intersections in $\{1, \dots, 63\}$ and therefore do not belong to the range of
`jointLeftmostDigitHom2 4 8`. -/
theorem example_four_eight_excluded_pairs :
    let dB := jointLeftmostDigitHom2 4 8 (by decide) (by decide)
    (⟨2, by decide⟩, ⟨3, by decide⟩) ∉ Set.range dB ∧
    (⟨2, by decide⟩, ⟨6, by decide⟩) ∉ Set.range dB ∧
    (⟨2, by decide⟩, ⟨7, by decide⟩) ∉ Set.range dB ∧
    (⟨3, by decide⟩, ⟨2, by decide⟩) ∉ Set.range dB ∧
    (⟨3, by decide⟩, ⟨4, by decide⟩) ∉ Set.range dB ∧
    (⟨3, by decide⟩, ⟨5, by decide⟩) ∉ Set.range dB := by
  dsimp only
  have hmem : ∀ (j₁ : Finset.Icc 1 3) (j₂ : Finset.Icc 1 7),
      digitLiftSet 4 3 j₁.1 ∩ digitLiftSet 8 2 j₂.1 = ∅ →
        (j₁, j₂) ∉ Set.range (jointLeftmostDigitHom2 4 8 (by decide) (by decide)) := by
    rintro j₁ j₂ hempty ⟨x, hx⟩
    have h := (jointLeftmostDigitHom2_eq_iff_mem_inter (a := 2) (e₁ := 2) (e₂ := 3)
      (b₁ := 4) (b₂ := 8) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) x j₁ j₂).mp hx
    rw [hempty] at h
    exact Finset.notMem_empty _ h
  exact ⟨hmem ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide),
    hmem ⟨2, by decide⟩ ⟨6, by decide⟩ (by decide),
    hmem ⟨2, by decide⟩ ⟨7, by decide⟩ (by decide),
    hmem ⟨3, by decide⟩ ⟨2, by decide⟩ (by decide),
    hmem ⟨3, by decide⟩ ⟨4, by decide⟩ (by decide),
    hmem ⟨3, by decide⟩ ⟨5, by decide⟩ (by decide)⟩

/-- The joint leftmost-digit map for $B = (4, 8)$ is not surjective. -/
theorem not_surjective_jointLeftmostDigitHom2_four_eight :
    ¬ Function.Surjective (jointLeftmostDigitHom2 4 8 (by decide) (by decide)) := by
  intro hsurj
  exact example_four_eight_excluded_pairs.1 (hsurj (⟨2, by decide⟩, ⟨3, by decide⟩))

/-- The leftmost digit of $32$ in base $4$ is $2$ (while $d_8(32) = 4$), so
$d_{(4, 8)}(32) = (2, 4)$ rather than $(1, 3)$. -/
theorem leftmostDigit_four_thirtyTwo :
    leftmostDigit 4 32 = 2 ∧
      jointLeftmostDigitHom2 4 8 (by decide) (by decide) ⟨32, by norm_num⟩ =
        (⟨2, by decide⟩, ⟨4, by decide⟩) := by
  have hd4 : leftmostDigit 4 32 = 2 := by
    rw [leftmostDigit_eq_iff_zpow (by decide) (by norm_num) (by decide)]
    exact ⟨2, by norm_num, by norm_num⟩
  have hd8 : leftmostDigit 8 32 = 4 := by
    rw [leftmostDigit_eq_iff_zpow (by decide) (by norm_num) (by decide)]
    exact ⟨1, by norm_num, by norm_num⟩
  refine ⟨hd4, ?_⟩
  rw [jointLeftmostDigitHom2_eq_iff]
  exact ⟨hd4, hd8⟩

/-! ### Characterization of the Range and Surjectivity of $d_B$ -/

/-- Simultaneous power-bracket characterization of $d_B(x) = (j_1, j_2)$ when $b_1 = a^{e_1}$
and $b_2 = a^{e_2}$. -/
theorem jointLeftmostDigitHom2_eq_iff_exists_zpow_pair {a e₁ e₂ b₁ b₂ : ℕ}
    (ha : 2 ≤ a) (hb₁_eq : b₁ = a ^ e₁) (hb₂_eq : b₂ = a ^ e₂)
    (hb₁ : 3 ≤ b₁) (hb₂ : 3 ≤ b₂)
    (x : Set.Ioi (0 : ℝ)) (j₁ : Finset.Icc 1 (b₁ - 1)) (j₂ : Finset.Icc 1 (b₂ - 1)) :
    jointLeftmostDigitHom2 b₁ b₂ hb₁ hb₂ x = (j₁, j₂) ↔
      ∃ d₁ d₂ : ℤ,
        (a : ℝ) ^ ((e₁ : ℤ) * d₁) * (j₁.1 : ℝ) ≤ x.1 ∧
        x.1 < (a : ℝ) ^ ((e₁ : ℤ) * d₁) * ((j₁.1 : ℝ) + 1) ∧
        (a : ℝ) ^ ((e₂ : ℤ) * d₂) * (j₂.1 : ℝ) ≤ x.1 ∧
        x.1 < (a : ℝ) ^ ((e₂ : ℤ) * d₂) * ((j₂.1 : ℝ) + 1) := by
  have ha_ne : (a : ℝ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
  have hpow₁ : ∀ d₁ : ℤ, (b₁ : ℝ) ^ d₁ = (a : ℝ) ^ ((e₁ : ℤ) * d₁) := by
    intro d₁
    have hb₁_r : (b₁ : ℝ) = (a : ℝ) ^ e₁ := by exact_mod_cast hb₁_eq
    rw [hb₁_r, ← zpow_natCast, ← zpow_mul]
  have hpow₂ : ∀ d₂ : ℤ, (b₂ : ℝ) ^ d₂ = (a : ℝ) ^ ((e₂ : ℤ) * d₂) := by
    intro d₂
    have hb₂_r : (b₂ : ℝ) = (a : ℝ) ^ e₂ := by exact_mod_cast hb₂_eq
    rw [hb₂_r, ← zpow_natCast, ← zpow_mul]
  rw [jointLeftmostDigitHom2_eq_iff,
    leftmostDigit_eq_iff_zpow (by omega) x.2 j₁.2,
    leftmostDigit_eq_iff_zpow (by omega) x.2 j₂.2]
  simp only [hpow₁, hpow₂]
  exact ⟨fun ⟨⟨d₁, h1, h2⟩, ⟨d₂, h3, h4⟩⟩ ↦ ⟨d₁, d₂, h1, h2, h3, h4⟩,
    fun ⟨d₁, d₂, h1, h2, h3, h4⟩ ↦ ⟨⟨d₁, h1, h2⟩, ⟨d₂, h3, h4⟩⟩⟩

/-- When $b_1 = a^{e_1}$ and $b_2 = a^{e_2}$ with $a \ge 2$, $e_1, e_2 \ge 1$, and
$\gcd(e_1, e_2) = 1$, a digit pair $(j_1, j_2)$ lies in the range of $d_B$ if and only if there
exists an integer $c \in \mathbb{Z}$ with $\frac{j_1}{j_2 + 1} < a^c < \frac{j_1 + 1}{j_2}$. -/
theorem mem_range_jointLeftmostDigitHom2_iff_exists_zpow {a e₁ e₂ b₁ b₂ : ℕ}
    (ha : 2 ≤ a) (hcop : Nat.Coprime e₁ e₂)
    (hb₁_eq : b₁ = a ^ e₁) (hb₂_eq : b₂ = a ^ e₂) (hb₁ : 3 ≤ b₁) (hb₂ : 3 ≤ b₂)
    (j₁ : Finset.Icc 1 (b₁ - 1)) (j₂ : Finset.Icc 1 (b₂ - 1)) :
    (j₁, j₂) ∈ Set.range (jointLeftmostDigitHom2 b₁ b₂ hb₁ hb₂) ↔
      ∃ c : ℤ,
        (j₁.1 : ℝ) / ((j₂.1 : ℝ) + 1) < (a : ℝ) ^ c ∧
          (a : ℝ) ^ c < ((j₁.1 : ℝ) + 1) / (j₂.1 : ℝ) := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
  have hj₁_pos : (0 : ℝ) < (j₁.1 : ℝ) := by
    exact_mod_cast (show 0 < j₁.1 by have := (Finset.mem_Icc.mp j₁.2).1; omega)
  have hj₂_pos : (0 : ℝ) < (j₂.1 : ℝ) := by
    exact_mod_cast (show 0 < j₂.1 by have := (Finset.mem_Icc.mp j₂.2).1; omega)
  have hj₂1_pos : (0 : ℝ) < (j₂.1 : ℝ) + 1 := by linarith
  simp only [Set.mem_range, jointLeftmostDigitHom2_eq_iff_exists_zpow_pair ha hb₁_eq hb₂_eq hb₁ hb₂]
  constructor
  · rintro ⟨x, d₁, d₂, h1, h2, h3, h4⟩
    let c : ℤ := (e₂ : ℤ) * d₂ - (e₁ : ℤ) * d₁
    have hpow_rel : (a : ℝ) ^ ((e₂ : ℤ) * d₂) = (a : ℝ) ^ ((e₁ : ℤ) * d₁) * (a : ℝ) ^ c := by
      rw [← zpow_add₀ ha_pos.ne']
      congr 1
      dsimp only [c]
      ring
    have hp₁_pos : (0 : ℝ) < (a : ℝ) ^ ((e₁ : ℤ) * d₁) := zpow_pos ha_pos _
    refine ⟨c, ?_, ?_⟩
    · rw [div_lt_iff₀ hj₂1_pos]
      have hlt1 : (a : ℝ) ^ ((e₁ : ℤ) * d₁) * (j₁.1 : ℝ) <
          (a : ℝ) ^ ((e₁ : ℤ) * d₁) * ((a : ℝ) ^ c * ((j₂.1 : ℝ) + 1)) := by
        calc (a : ℝ) ^ ((e₁ : ℤ) * d₁) * (j₁.1 : ℝ) ≤ x.1 := h1
          _ < (a : ℝ) ^ ((e₂ : ℤ) * d₂) * ((j₂.1 : ℝ) + 1) := h4
          _ = (a : ℝ) ^ ((e₁ : ℤ) * d₁) * ((a : ℝ) ^ c * ((j₂.1 : ℝ) + 1)) := by
              rw [hpow_rel]; ring
      exact (mul_lt_mul_iff_of_pos_left hp₁_pos).mp hlt1
    · rw [lt_div_iff₀ hj₂_pos]
      have hlt2 : (a : ℝ) ^ ((e₁ : ℤ) * d₁) * ((a : ℝ) ^ c * (j₂.1 : ℝ)) <
          (a : ℝ) ^ ((e₁ : ℤ) * d₁) * ((j₁.1 : ℝ) + 1) := by
        calc (a : ℝ) ^ ((e₁ : ℤ) * d₁) * ((a : ℝ) ^ c * (j₂.1 : ℝ))
            = (a : ℝ) ^ ((e₂ : ℤ) * d₂) * (j₂.1 : ℝ) := by rw [hpow_rel]; ring
          _ ≤ x.1 := h3
          _ < (a : ℝ) ^ ((e₁ : ℤ) * d₁) * ((j₁.1 : ℝ) + 1) := h2
      exact (mul_lt_mul_iff_of_pos_left hp₁_pos).mp hlt2
  · rintro ⟨c, hlo, hhi⟩
    let d₁ : ℤ := -(c * Nat.gcdA e₁ e₂)
    let d₂ : ℤ := c * Nat.gcdB e₁ e₂
    have hc_eq : (e₂ : ℤ) * d₂ - (e₁ : ℤ) * d₁ = c := by
      have hbez : (1 : ℤ) = (e₁ : ℤ) * Nat.gcdA e₁ e₂ + (e₂ : ℤ) * Nat.gcdB e₁ e₂ := by
        simpa [hcop.gcd_eq_one] using Nat.gcd_eq_gcd_ab e₁ e₂
      dsimp only [d₁, d₂]
      calc (e₂ : ℤ) * (c * Nat.gcdB e₁ e₂) - (e₁ : ℤ) * -(c * Nat.gcdA e₁ e₂)
          = c * ((e₁ : ℤ) * Nat.gcdA e₁ e₂ + (e₂ : ℤ) * Nat.gcdB e₁ e₂) := by ring
        _ = c * 1 := by rw [hbez]
        _ = c := mul_one c
    have hpow_rel : (a : ℝ) ^ ((e₂ : ℤ) * d₂) = (a : ℝ) ^ ((e₁ : ℤ) * d₁) * (a : ℝ) ^ c := by
      rw [← zpow_add₀ ha_pos.ne']
      congr 1
      linarith
    have hp₁_pos : (0 : ℝ) < (a : ℝ) ^ ((e₁ : ℤ) * d₁) := zpow_pos ha_pos _
    have hp₂_pos : (0 : ℝ) < (a : ℝ) ^ ((e₂ : ℤ) * d₂) := zpow_pos ha_pos _
    set L₁ : ℝ := (a : ℝ) ^ ((e₁ : ℤ) * d₁) * (j₁.1 : ℝ)
    set U₁ : ℝ := (a : ℝ) ^ ((e₁ : ℤ) * d₁) * ((j₁.1 : ℝ) + 1)
    set L₂ : ℝ := (a : ℝ) ^ ((e₂ : ℤ) * d₂) * (j₂.1 : ℝ)
    set U₂ : ℝ := (a : ℝ) ^ ((e₂ : ℤ) * d₂) * ((j₂.1 : ℝ) + 1)
    have hL₁_lt_U₁ : L₁ < U₁ := mul_lt_mul_of_pos_left (by linarith) hp₁_pos
    have hL₂_lt_U₂ : L₂ < U₂ := mul_lt_mul_of_pos_left (by linarith) hp₂_pos
    have hL₁_lt_U₂ : L₁ < U₂ := by
      dsimp only [L₁, U₂]
      rw [hpow_rel]
      have h' : (j₁.1 : ℝ) < (a : ℝ) ^ c * ((j₂.1 : ℝ) + 1) := (div_lt_iff₀ hj₂1_pos).mp hlo
      calc (a : ℝ) ^ ((e₁ : ℤ) * d₁) * (j₁.1 : ℝ)
          < (a : ℝ) ^ ((e₁ : ℤ) * d₁) * ((a : ℝ) ^ c * ((j₂.1 : ℝ) + 1)) :=
            mul_lt_mul_of_pos_left h' hp₁_pos
        _ = (a : ℝ) ^ ((e₁ : ℤ) * d₁) * (a : ℝ) ^ c * ((j₂.1 : ℝ) + 1) := by ring
    have hL₂_lt_U₁ : L₂ < U₁ := by
      dsimp only [L₂, U₁]
      rw [hpow_rel]
      have h' : (a : ℝ) ^ c * (j₂.1 : ℝ) < (j₁.1 : ℝ) + 1 := (lt_div_iff₀ hj₂_pos).mp hhi
      calc (a : ℝ) ^ ((e₁ : ℤ) * d₁) * (a : ℝ) ^ c * (j₂.1 : ℝ)
          = (a : ℝ) ^ ((e₁ : ℤ) * d₁) * ((a : ℝ) ^ c * (j₂.1 : ℝ)) := by ring
        _ < (a : ℝ) ^ ((e₁ : ℤ) * d₁) * ((j₁.1 : ℝ) + 1) :=
            mul_lt_mul_of_pos_left h' hp₁_pos
    have hmax_lt_min : max L₁ L₂ < min U₁ U₂ :=
      max_lt (lt_min hL₁_lt_U₁ hL₁_lt_U₂) (lt_min hL₂_lt_U₁ hL₂_lt_U₂)
    let x₀ : ℝ := (max L₁ L₂ + min U₁ U₂) / 2
    have hL₁_pos : 0 < L₁ := mul_pos hp₁_pos hj₁_pos
    have hx₀_pos : 0 < x₀ := by
      have : L₁ ≤ max L₁ L₂ := le_max_left L₁ L₂
      dsimp only [x₀]
      linarith
    have hx₀_gt_max : max L₁ L₂ < x₀ := by dsimp only [x₀]; linarith
    have hx₀_lt_min : x₀ < min U₁ U₂ := by dsimp only [x₀]; linarith
    refine ⟨⟨x₀, hx₀_pos⟩, d₁, d₂, ?_, ?_, ?_, ?_⟩
    · exact le_of_lt (lt_of_le_of_lt (le_max_left L₁ L₂) hx₀_gt_max)
    · exact lt_of_lt_of_le hx₀_lt_min (min_le_left U₁ U₂)
    · exact le_of_lt (lt_of_le_of_lt (le_max_right L₁ L₂) hx₀_gt_max)
    · exact lt_of_lt_of_le hx₀_lt_min (min_le_right U₁ U₂)

/-- When $b_2 = 3$ (for example $B = (9, 3)$), the digit $3$ does not belong to
$\{1, \dots, b_2 - 1\} = \{1, 2\}$, so $(2, 3)$ lies outside the codomain of $d_B$ while $(3, 2)$
is omitted from its range. -/
theorem not_mem_Icc_three_of_base_three :
    3 ∉ Finset.Icc 1 (3 - 1) ∧
      (⟨3, by decide⟩, ⟨2, by decide⟩) ∉
        Set.range (jointLeftmostDigitHom2 9 3 (by decide) (by decide)) := by
  refine ⟨by decide, ?_⟩
  rw [mem_range_jointLeftmostDigitHom2_iff_exists_zpow (a := 3) (e₁ := 2) (e₂ := 1)
    (b₁ := 9) (b₂ := 3) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)]
  rintro ⟨c, hlo, hhi⟩
  norm_num at hlo hhi
  rcases le_or_gt c 0 with hle | hgt
  · have : (3 : ℝ) ^ c ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) hle
    linarith
  · have hc_eq : c = (c.toNat : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
    have hpow : (3 : ℝ) ^ (1 : ℕ) ≤ (3 : ℝ) ^ c.toNat :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    rw [hc_eq, zpow_natCast] at hhi
    norm_num at hpow
    linarith

/-- If $b_1, b_2 \ge 3$ are distinct bases with $\ln b_1$ and $\ln b_2$ rationally dependent,
then $d_B$ is not surjective. -/
theorem not_surjective_jointLeftmostDigitHom2_of_not_linearIndependent_log {b₁ b₂ : ℕ}
    (hb₁ : 3 ≤ b₁) (hb₂ : 3 ≤ b₂) (hne : b₁ ≠ b₂)
    (hdep : ¬ LinearIndependent ℚ ![Real.log b₁, Real.log b₂]) :
    ¬ Function.Surjective (jointLeftmostDigitHom2 b₁ b₂ hb₁ hb₂) := by
  obtain ⟨a, e₁, e₂, ha, _he₁, _he₂, hcop, hb₁_eq, hb₂_eq⟩ :=
    (not_linearIndependent_log_pair_iff_exists_base_pow hb₁ hb₂).mp hdep
  have ha_ge2 : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have ha_ge1 : (1 : ℝ) ≤ (a : ℝ) := by linarith
  intro hsurj
  by_cases hb₂_ge4 : 4 ≤ b₂
  · let j₁ : Finset.Icc 1 (b₁ - 1) := ⟨2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    let j₂ : Finset.Icc 1 (b₂ - 1) := ⟨3, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    obtain ⟨c, hlo, hhi⟩ :=
      (mem_range_jointLeftmostDigitHom2_iff_exists_zpow ha hcop hb₁_eq hb₂_eq hb₁ hb₂
        j₁ j₂).mp (hsurj (j₁, j₂))
    dsimp only [j₁, j₂] at hlo hhi
    norm_num at hlo hhi
    rcases le_or_gt 0 c with hge | hlt
    · have : (1 : ℝ) ≤ (a : ℝ) ^ c := one_le_zpow₀ ha_ge1 hge
      linarith
    · let m : ℕ := (-c).toNat
      have hm_pos : 1 ≤ m := by omega
      have hc_eq : c = -(m : ℤ) := by
        have : (m : ℤ) = -c := Int.toNat_of_nonneg (by omega)
        omega
      have hpow : (2 : ℝ) ≤ (a : ℝ) ^ m := by
        calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℕ) := (pow_one _).symm
          _ ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm_pos
          _ ≤ (a : ℝ) ^ m := pow_le_pow_left₀ (by norm_num) ha_ge2 m
      rw [hc_eq, zpow_neg, zpow_natCast] at hlo
      have hinv : ((a : ℝ) ^ m)⁻¹ ≤ (1 / 2 : ℝ) := by
        rw [inv_le_comm₀ (by positivity) (by norm_num)]
        linarith
      linarith
  · have hb₂_eq3 : b₂ = 3 := by omega
    have hb₁_ge4 : 4 ≤ b₁ := by omega
    let j₁ : Finset.Icc 1 (b₁ - 1) := ⟨3, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    let j₂ : Finset.Icc 1 (b₂ - 1) := ⟨2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    obtain ⟨c, hlo, hhi⟩ :=
      (mem_range_jointLeftmostDigitHom2_iff_exists_zpow ha hcop hb₁_eq hb₂_eq hb₁ hb₂
        j₁ j₂).mp (hsurj (j₁, j₂))
    dsimp only [j₁, j₂] at hlo hhi
    norm_num at hlo hhi
    rcases le_or_gt c 0 with hle | hgt
    · have : (a : ℝ) ^ c ≤ 1 := zpow_le_one_of_nonpos₀ ha_ge1 hle
      linarith
    · let m : ℕ := c.toNat
      have hm_pos : 1 ≤ m := by omega
      have hc_eq : c = (m : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
      have hpow : (2 : ℝ) ≤ (a : ℝ) ^ m := by
        calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℕ) := (pow_one _).symm
          _ ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm_pos
          _ ≤ (a : ℝ) ^ m := pow_le_pow_left₀ (by norm_num) ha_ge2 m
      rw [hc_eq, zpow_natCast] at hhi
      linarith

/-- If $b_1, b_2 \ge 3$ satisfy that $\ln b_1$ and $\ln b_2$ are $\mathbb{Q}$-linearly
independent, then $d_B$ is surjective. -/
theorem surjective_jointLeftmostDigitHom2_of_linearIndependent_log {b₁ b₂ : ℕ}
    (hb₁ : 3 ≤ b₁) (hb₂ : 3 ≤ b₂)
    (hli : LinearIndependent ℚ ![Real.log b₁, Real.log b₂]) :
    Function.Surjective (jointLeftmostDigitHom2 b₁ b₂ hb₁ hb₂) := by
  have hb₁_gt1 : (1 : ℝ) < (b₁ : ℝ) := by exact_mod_cast (show 1 < b₁ by omega)
  have hb₂_gt1 : (1 : ℝ) < (b₂ : ℝ) := by exact_mod_cast (show 1 < b₂ by omega)
  have hlog₁_ne : Real.log b₁ ≠ 0 := (Real.log_pos hb₁_gt1).ne'
  have hlog₂_ne : Real.log b₂ ≠ 0 := (Real.log_pos hb₂_gt1).ne'
  let ω : Fin 2 → ℝ := ![(Real.log b₁)⁻¹, (Real.log b₂)⁻¹]
  have hω : LinearIndependent ℚ ω := by
    rw [Fintype.linearIndependent_iff]
    intro q hq
    have hq_real : (q 0 : ℝ) * (Real.log b₁)⁻¹ + (q 1 : ℝ) * (Real.log b₂)⁻¹ = 0 := by
      simpa [Fin.sum_univ_two, ω, Rat.smul_def] using hq
    have hmul : (q 1 : ℝ) * Real.log b₁ + (q 0 : ℝ) * Real.log b₂ = 0 := by
      calc (q 1 : ℝ) * Real.log b₁ + (q 0 : ℝ) * Real.log b₂
          = (Real.log b₁ * Real.log b₂) *
              ((q 0 : ℝ) * (Real.log b₁)⁻¹ + (q 1 : ℝ) * (Real.log b₂)⁻¹) := by
            field_simp
            ring
        _ = 0 := by rw [hq_real, mul_zero]
    let q' : Fin 2 → ℚ := ![q 1, q 0]
    have hq'_sum : ∑ i : Fin 2, q' i • (![Real.log b₁, Real.log b₂] i) = 0 := by
      simpa [Fin.sum_univ_two, q', Rat.smul_def] using hmul
    intro i
    fin_cases i
    · exact Fintype.linearIndependent_iff.mp hli q' hq'_sum 1
    · exact Fintype.linearIndependent_iff.mp hli q' hq'_sum 0
  have hdense := denseRange_torusLineHom_comp_log hω
  rintro ⟨j₁, j₂⟩
  have hj₁_pos : (0 : ℝ) < (j₁.1 : ℝ) := by
    exact_mod_cast (show 0 < j₁.1 by have := (Finset.mem_Icc.mp j₁.2).1; omega)
  have hj₂_pos : (0 : ℝ) < (j₂.1 : ℝ) := by
    exact_mod_cast (show 0 < j₂.1 by have := (Finset.mem_Icc.mp j₂.2).1; omega)
  let I₁ : Set ℝ := Set.Ioo (Real.logb b₁ j₁.1) (Real.logb b₁ (j₁.1 + 1))
  let I₂ : Set ℝ := Set.Ioo (Real.logb b₂ j₂.1) (Real.logb b₂ (j₂.1 + 1))
  have hI₁_ne : I₁.Nonempty :=
    Set.nonempty_Ioo.mpr (Real.logb_lt_logb hb₁_gt1 hj₁_pos (by linarith))
  have hI₂_ne : I₂.Nonempty :=
    Set.nonempty_Ioo.mpr (Real.logb_lt_logb hb₂_gt1 hj₂_pos (by linarith))
  let U₁ : Set UnitAddCircle := ((↑) : ℝ → UnitAddCircle) '' I₁
  let U₂ : Set UnitAddCircle := ((↑) : ℝ → UnitAddCircle) '' I₂
  have hU₁_open : IsOpen U₁ := QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  have hU₂_open : IsOpen U₂ := QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  let W : Set (UnitAddTorus (Fin 2)) :=
    (fun y : UnitAddTorus (Fin 2) ↦ y 0) ⁻¹' U₁ ∩ (fun y : UnitAddTorus (Fin 2) ↦ y 1) ⁻¹' U₂
  have hW_open : IsOpen W :=
    (hU₁_open.preimage (continuous_apply (0 : Fin 2))).inter
      (hU₂_open.preimage (continuous_apply (1 : Fin 2)))
  have hW_ne : W.Nonempty := by
    rcases hI₁_ne.image ((↑) : ℝ → UnitAddCircle) with ⟨u₁, hu₁⟩
    rcases hI₂_ne.image ((↑) : ℝ → UnitAddCircle) with ⟨u₂, hu₂⟩
    exact ⟨![u₁, u₂], hu₁, hu₂⟩
  obtain ⟨x, hxW⟩ := hdense.exists_mem_open hW_open hW_ne
  refine ⟨x, ?_⟩
  rw [jointLeftmostDigitHom2_eq_iff,
    leftmostDigit_eq_iff_unitAddCircle (by omega) x.2 j₁.2,
    leftmostDigit_eq_iff_unitAddCircle (by omega) x.2 j₂.2]
  have h0 : ((Real.logb b₁ x.1 : ℝ) : UnitAddCircle) = torusLineHom ω (Real.log x.1) 0 := by
    rw [torusLineHom_apply]
    dsimp only [ω]
    rw [Matrix.cons_val_zero, Real.logb, div_eq_mul_inv]
  have h1 : ((Real.logb b₂ x.1 : ℝ) : UnitAddCircle) = torusLineHom ω (Real.log x.1) 1 := by
    rw [torusLineHom_apply]
    dsimp only [ω]
    rw [Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.logb, div_eq_mul_inv]
  refine ⟨?_, ?_⟩
  · rw [h0]
    exact Set.image_mono Set.Ioo_subset_Ico_self hxW.1
  · rw [h1]
    exact Set.image_mono Set.Ioo_subset_Ico_self hxW.2

/-- For distinct integer bases $b_1, b_2 \ge 3$, the joint leftmost-digit map $d_B$ is surjective
if and only if $\ln b_1$ and $\ln b_2$ are $\mathbb{Q}$-linearly independent. -/
theorem surjective_jointLeftmostDigitHom2_iff {b₁ b₂ : ℕ}
    (hb₁ : 3 ≤ b₁) (hb₂ : 3 ≤ b₂) (hne : b₁ ≠ b₂) :
    Function.Surjective (jointLeftmostDigitHom2 b₁ b₂ hb₁ hb₂) ↔
      LinearIndependent ℚ ![Real.log b₁, Real.log b₂] :=
  ⟨fun hsurj ↦ by
      by_contra hnot
      exact not_surjective_jointLeftmostDigitHom2_of_not_linearIndependent_log
        hb₁ hb₂ hne hnot hsurj,
    surjective_jointLeftmostDigitHom2_of_linearIndependent_log hb₁ hb₂⟩

/-- Unconditional intended-domain witness for Theorem 1: for $B = (3, 4)$,
$3 \neq 4$, $\ln 3$ and $\ln 4$ are $\mathbb{Q}$-linearly independent, and $d_{(3, 4)}$ is
surjective. -/
theorem surjective_jointLeftmostDigitHom2_three_four :
    (3 : ℕ) ≠ 4 ∧
      LinearIndependent ℚ ![Real.log 3, Real.log 4] ∧
      Function.Surjective (jointLeftmostDigitHom2 3 4 (by decide) (by decide)) := by
  have hli : LinearIndependent ℚ ![Real.log 3, Real.log 4] := by
    by_contra hdep
    obtain ⟨a, e₁, e₂, ha, he₁, _he₂, _, h3, h4⟩ :=
      (not_linearIndependent_log_pair_iff_exists_base_pow (b₁ := 3) (b₂ := 4)
        (by decide) (by decide)).mp hdep
    have ha_le : a ≤ 3 := by
      calc a = a ^ 1 := (pow_one a).symm
        _ ≤ a ^ e₁ := Nat.pow_le_pow_right (by omega) he₁
        _ = 3 := h3.symm
    interval_cases a
    · have heven : Even (2 ^ e₁) := (by decide : Even 2).pow_of_ne_zero (by omega)
      rw [← h3] at heven
      exact (by decide : ¬ Even 3) heven
    · have hodd : Odd (3 ^ e₂) := (by decide : Odd 3).pow
      rw [← h4] at hodd
      exact (by decide : ¬ Odd 4) hodd
  exact ⟨by decide, hli,
    surjective_jointLeftmostDigitHom2_of_linearIndependent_log (by decide) (by decide) hli⟩

end Papers.arxiv_2603_03110
