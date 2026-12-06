module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daeyeoul Kim, Zekiye Pinar Cihan, Zeynep
   Demirkol Ozkaya, Ilker Inam, "On a Diophantine Equation with Jacobsthal and Fibonacci
   Numbers", arXiv:2607.20763, https://arxiv.org/abs/2607.20763, DOI:
   https://doi.org/10.15672/hujms.1823402. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_20763.Reduction
public import Papers.arxiv_2607_20763.FiniteCheck

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.NumberTheory.Height.NumberField
import TauCeti.NumberTheory.Height.Rat

/-!
# Main Theorem, Complete Classification, and Errata Counterexamples

This module combines the Dujella–Pethő index reduction (`reduced_m_le_of_le`) and the bounded
kernel search (`unique_strict_of_le_236`, `isFibProdJacobsthal_iff_of_ordered_le_236`) to prove
Theorem 2.1 of `arXiv:2607.20763` and the complete positive-integer solution classification of
$F_k F_l F_m = J_n$, together with explicit Sections 3–4 errata counterexamples under standard
Lean axioms.

## Main declarations

- `isFibProdJacobsthal_5_7_8_12`: concrete non-vacuity witness $(k, l, m, n) = (5, 7, 8, 12)$.
- `fib_five_mul_fib_seven_mul_fib_eight_eq_jacobsthal_twelve`: numerical verification
  $F_5 F_7 F_8 = 5 \cdot 13 \cdot 21 = 1365 = J_{12}$.
- `main_theorem`, `existsUnique_main_theorem`, `fib_mul_fib_mul_fib_eq_jacobsthal_iff`:
  uniqueness of $(5, 7, 8, 12)$ for $2 < k < l < m$.
- `isFibProdJacobsthal_iff_of_ordered`, `isFibProdJacobsthal_iff_all`: complete ordered and
  unordered classifications of positive-integer solutions to $F_k F_l F_m = J_n$.
- `erratum_height_missing_abs_conjugate`, `erratum_rat_height_missing_abs_denom`,
  `erratum_matveev_missing_sub_one`, `erratum_stepTwo_height_exponent_typo`,
  `erratum_stepOne_gammaOne_main_gt`, `erratum_stepOne_exp_abs_half`,
  `erratum_stepOne_two_mul_abs_lambdaOne_gt`, `erratum_stepOne_guzman_bound_gt`,
  `erratum_stepOne_six_mul_paper_M_gt_q91`, `erratum_stepOne_paper_eps_lt`,
  `erratum_stepTwo_exp_abs_gt`, `erratum_stepTwo_dropped_l_main`,
  `erratum_stepTwo_k9_eps_neg`, `erratum_stepThree_gammaThree_main_neg`,
  `erratum_stepThree_k1_l81_eps_neg`, `erratum_stepThree_paper_M_k1_l42_eps_neg`,
  `erratum_stepThree_matveev_coeff_gt`, `erratum_dujellaPetho_reversed_signs`:
  Sections 3–4 errata counterexamples verified strictly under standard Lean axioms.

## Source correspondence

- `Hjms-arxiv.tex` (`\label{t:main}`, Section 2):
  `main_theorem`, `existsUnique_main_theorem`, `fib_mul_fib_mul_fib_eq_jacobsthal_iff`,
  `isFibProdJacobsthal_5_7_8_12`, `fib_five_mul_fib_seven_mul_fib_eight_eq_jacobsthal_twelve`.
- `Hjms-arxiv.tex` (Section 2 and Section 4):
  `isFibProdJacobsthal_iff_of_ordered`, `isFibProdJacobsthal_iff_all`.
- `Hjms-arxiv.tex` (Sections 3–4): errata counterexamples
  (`README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2607_20763

/-! ### Uniqueness characterization and complete positive-integer solution classification -/

/-- Concrete witness showing $(5, 7, 8, 12)$ is a positive-integer solution of
$F_k F_l F_m = J_n$. -/
theorem isFibProdJacobsthal_5_7_8_12 : IsFibProdJacobsthal 5 7 8 12 := by decide

/-- Explicit numerical verification from Theorem 2.1:
$F_5 F_7 F_8 = 5 \cdot 13 \cdot 21 = 1365 = J_{12}$. -/
theorem fib_five_mul_fib_seven_mul_fib_eight_eq_jacobsthal_twelve :
    Nat.fib 5 * Nat.fib 7 * Nat.fib 8 = 5 * 13 * 21 ∧
      5 * 13 * 21 = 1365 ∧ 1365 = Nat.jacobsthal 12 := by
  decide

/-- Uniqueness of the positive-integer solution $(5, 7, 8, 12)$ to $F_k F_l F_m = J_n$ among
indices $2 < k < l < m$. -/
theorem main_theorem {k l m n : ℕ} (hk : 2 < k) (hkl : k < l) (hlm : l < m) :
    IsFibProdJacobsthal k l m n ↔ k = 5 ∧ l = 7 ∧ m = 8 ∧ n = 12 := by
  constructor
  · intro h
    exact (unique_strict_of_le_236 hk hkl hlm (reduced_m_le_of_le hkl.le hlm.le h)).mp h
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    exact isFibProdJacobsthal_5_7_8_12

/-- Existence and uniqueness (`∃!`) formulation of Theorem 2.1: there is a
unique tuple $(k, l, m, n)$ with $2 < k < l < m$ satisfying $F_k F_l F_m = J_n$, namely
$(5, 7, 8, 12)$. -/
theorem existsUnique_main_theorem :
    ∃! p : ℕ × ℕ × ℕ × ℕ,
      2 < p.1 ∧ p.1 < p.2.1 ∧ p.2.1 < p.2.2.1 ∧
        IsFibProdJacobsthal p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  refine ⟨(5, 7, 8, 12), ⟨by decide, by decide, by decide, isFibProdJacobsthal_5_7_8_12⟩, ?_⟩
  rintro ⟨k, l, m, n⟩ ⟨hk, hkl, hlm, hsol⟩
  obtain ⟨rfl, rfl, rfl, rfl⟩ := (main_theorem hk hkl hlm).mp hsol
  rfl

/-- Equation-only form of the uniqueness characterization for $2 < k < l < m$: the positivity
condition $0 < n$ is automatic from $F_k F_l F_m = J_n$. -/
theorem fib_mul_fib_mul_fib_eq_jacobsthal_iff {k l m n : ℕ}
    (hk : 2 < k) (hkl : k < l) (hlm : l < m) :
    Nat.fib k * Nat.fib l * Nat.fib m = Nat.jacobsthal n ↔
      k = 5 ∧ l = 7 ∧ m = 8 ∧ n = 12 := by
  constructor
  · intro heq
    have hpos : 0 < Nat.jacobsthal n := by
      rw [← heq]
      exact Nat.mul_pos
        (Nat.mul_pos (Nat.fib_pos.mpr (by omega)) (Nat.fib_pos.mpr (by omega)))
        (Nat.fib_pos.mpr (by omega))
    have hn : 0 < n := by
      by_contra hn0
      have h0 : n = 0 := by omega
      subst h0
      simp [Nat.jacobsthal_zero] at hpos
    exact (main_theorem hk hkl hlm).mp ⟨by omega, by omega, by omega, hn, heq⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    decide

/-- Complete classification of ordered positive-integer solutions $(k, l, m, n)$ with
$k \le l \le m$ to $F_k F_l F_m = J_n$. -/
theorem isFibProdJacobsthal_iff_of_ordered {k l m n : ℕ} (hkl : k ≤ l) (hlm : l ≤ m) :
    IsFibProdJacobsthal k l m n ↔
      (1 ≤ k ∧ l ≤ 2 ∧ m ≤ 2 ∧ (n = 1 ∨ n = 2)) ∨
        (1 ≤ k ∧ l ≤ 2 ∧ m = 4 ∧ n = 3) ∨
        (1 ≤ k ∧ l ≤ 2 ∧ m = 5 ∧ n = 4) ∨
        (1 ≤ k ∧ l ≤ 2 ∧ m = 8 ∧ n = 6) ∨
        (k = 5 ∧ l = 7 ∧ m = 8 ∧ n = 12) := by
  constructor
  · intro h
    have hk : 1 ≤ k := h.1
    rcases (isFibProdJacobsthal_iff_of_ordered_le_236 hk hkl hlm
      (reduced_m_le_of_le hkl hlm h)).mp h with
      ⟨_, hl2, hm2, hn⟩ | ⟨_, hl2, rfl, rfl⟩ | ⟨_, hl2, rfl, rfl⟩ |
      ⟨_, hl2, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
      first | exact Or.inl ⟨hk, hl2, hm2, hn⟩ | exact Or.inr (Or.inl ⟨hk, hl2, rfl, rfl⟩) |
        exact Or.inr (Or.inr (Or.inl ⟨hk, hl2, rfl, rfl⟩)) |
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hk, hl2, rfl, rfl⟩))) |
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)))
  · intro h
    have hk : 1 ≤ k := by
      rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨rfl, _⟩ <;> omega
    have hm : m ≤ 236 := by
      rcases h with ⟨_, _, h2, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ |
        ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> omega
    refine (isFibProdJacobsthal_iff_of_ordered_le_236 hk hkl hlm hm).mpr ?_
    rcases h with ⟨_, hl2, hm2, hn⟩ | ⟨_, hl2, rfl, rfl⟩ | ⟨_, hl2, rfl, rfl⟩ |
      ⟨_, hl2, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
      first | exact Or.inl ⟨by omega, hl2, hm2, hn⟩ |
        exact Or.inr (Or.inl ⟨by omega, hl2, rfl, rfl⟩) |
        exact Or.inr (Or.inr (Or.inl ⟨by omega, hl2, rfl, rfl⟩)) |
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, hl2, rfl, rfl⟩))) |
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)))

private def threeEq (d k l m : ℕ) : Prop :=
  ((k = 1 ∨ k = 2) ∧ (l = 1 ∨ l = 2) ∧ m = d) ∨
    ((k = 1 ∨ k = 2) ∧ l = d ∧ (m = 1 ∨ m = 2)) ∨
    (k = d ∧ (l = 1 ∨ l = 2) ∧ (m = 1 ∨ m = 2))

private def allFibProdJacobsthal (k l m n : ℕ) : Prop :=
  ((k = 1 ∨ k = 2) ∧ (l = 1 ∨ l = 2) ∧ (m = 1 ∨ m = 2) ∧ (n = 1 ∨ n = 2)) ∨
    (n = 3 ∧ threeEq 4 k l m) ∨ (n = 4 ∧ threeEq 5 k l m) ∨
    (n = 6 ∧ threeEq 8 k l m) ∨
    (n = 12 ∧ ((k = 5 ∧ l = 7 ∧ m = 8) ∨ (k = 5 ∧ l = 8 ∧ m = 7) ∨
      (k = 7 ∧ l = 5 ∧ m = 8) ∨ (k = 7 ∧ l = 8 ∧ m = 5) ∨
      (k = 8 ∧ l = 5 ∧ m = 7) ∨ (k = 8 ∧ l = 7 ∧ m = 5)))

private lemma isFibProdJacobsthal_swap12 {k l m n : ℕ} :
    IsFibProdJacobsthal k l m n ↔ IsFibProdJacobsthal l k m n := by
  simp only [isFibProdJacobsthal_iff, mul_comm (Nat.fib k) (Nat.fib l)]; tauto

private lemma isFibProdJacobsthal_swap23 {k l m n : ℕ} :
    IsFibProdJacobsthal k l m n ↔ IsFibProdJacobsthal k m l n := by
  simp only [isFibProdJacobsthal_iff, mul_right_comm (Nat.fib k) (Nat.fib l) (Nat.fib m)]; tauto

private lemma threeEq_swap12_iff {d k l m : ℕ} : threeEq d k l m ↔ threeEq d l k m := by
  simp only [threeEq]; tauto

private lemma threeEq_swap23_iff {d k l m : ℕ} : threeEq d k l m ↔ threeEq d k m l := by
  simp only [threeEq]; tauto

private lemma allFibProdJacobsthal_swap12_imp {k l m n : ℕ} :
    allFibProdJacobsthal k l m n → allFibProdJacobsthal l k m n := by
  rintro (⟨hk, hl, hm, hn⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩)
  · exact Or.inl ⟨hl, hk, hm, hn⟩
  · exact Or.inr (Or.inl ⟨rfl, threeEq_swap12_iff.mp h⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, threeEq_swap12_iff.mp h⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, threeEq_swap12_iff.mp h⟩)))
  · rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, by decide⟩)))

private lemma allFibProdJacobsthal_swap12 {k l m n : ℕ} :
    allFibProdJacobsthal k l m n ↔ allFibProdJacobsthal l k m n :=
  ⟨allFibProdJacobsthal_swap12_imp, allFibProdJacobsthal_swap12_imp⟩

private lemma allFibProdJacobsthal_swap23_imp {k l m n : ℕ} :
    allFibProdJacobsthal k l m n → allFibProdJacobsthal k m l n := by
  rintro (⟨hk, hl, hm, hn⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩)
  · exact Or.inl ⟨hk, hm, hl, hn⟩
  · exact Or.inr (Or.inl ⟨rfl, threeEq_swap23_iff.mp h⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, threeEq_swap23_iff.mp h⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, threeEq_swap23_iff.mp h⟩)))
  · rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, by decide⟩)))

private lemma allFibProdJacobsthal_swap23 {k l m n : ℕ} :
    allFibProdJacobsthal k l m n ↔ allFibProdJacobsthal k m l n :=
  ⟨allFibProdJacobsthal_swap23_imp, allFibProdJacobsthal_swap23_imp⟩

private lemma isFibProdJacobsthal_iff_all_of_ordered {k l m n : ℕ}
    (hkl : k ≤ l) (hlm : l ≤ m) :
    IsFibProdJacobsthal k l m n ↔ allFibProdJacobsthal k l m n := by
  rw [isFibProdJacobsthal_iff_of_ordered hkl hlm]
  dsimp [allFibProdJacobsthal]
  have h3e : ∀ {d}, 4 ≤ d → threeEq d k l m → 1 ≤ k ∧ l ≤ 2 ∧ m = d := by
    intro d hd h; dsimp only [threeEq] at h
    rcases h with ⟨hk, hl, rfl⟩ | ⟨hk, rfl, hm⟩ | ⟨rfl, hl, hm⟩ <;>
      first | exact ⟨by omega, by omega, rfl⟩ | omega
  constructor
  · rintro (⟨hk1, hl2, hm2, hn⟩ | ⟨hk1, hl2, rfl, rfl⟩ | ⟨hk1, hl2, rfl, rfl⟩ |
      ⟨hk1, hl2, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩)
    · exact Or.inl ⟨by omega, by omega, by omega, hn⟩
    · exact Or.inr (Or.inl ⟨rfl, Or.inl ⟨by omega, by omega, rfl⟩⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl ⟨by omega, by omega, rfl⟩⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl ⟨by omega, by omega, rfl⟩⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩)))
  · rintro (⟨hk, hl, hm, hn⟩ | ⟨rfl, hc⟩ | ⟨rfl, hc⟩ | ⟨rfl, hc⟩ | ⟨rfl, hc⟩)
    · exact Or.inl ⟨by omega, by omega, by omega, hn⟩
    · exact Or.inr (Or.inl ⟨(h3e (by omega) hc).1, (h3e (by omega) hc).2.1,
        (h3e (by omega) hc).2.2, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨(h3e (by omega) hc).1, (h3e (by omega) hc).2.1,
        (h3e (by omega) hc).2.2, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨(h3e (by omega) hc).1, (h3e (by omega) hc).2.1,
        (h3e (by omega) hc).2.2, rfl⟩)))
    · rcases hc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        first | exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩))) | omega

/-- Complete classification of all positive-integer solutions $(k, l, m, n)$ to
$F_k F_l F_m = J_n$ without any ordering assumption on $k, l, m$. -/
theorem isFibProdJacobsthal_iff_all (k l m n : ℕ) :
    IsFibProdJacobsthal k l m n ↔
      ((k = 1 ∨ k = 2) ∧ (l = 1 ∨ l = 2) ∧ (m = 1 ∨ m = 2) ∧ (n = 1 ∨ n = 2)) ∨
        (n = 3 ∧ (((k = 1 ∨ k = 2) ∧ (l = 1 ∨ l = 2) ∧ m = 4) ∨
          ((k = 1 ∨ k = 2) ∧ l = 4 ∧ (m = 1 ∨ m = 2)) ∨
          (k = 4 ∧ (l = 1 ∨ l = 2) ∧ (m = 1 ∨ m = 2)))) ∨
        (n = 4 ∧ (((k = 1 ∨ k = 2) ∧ (l = 1 ∨ l = 2) ∧ m = 5) ∨
          ((k = 1 ∨ k = 2) ∧ l = 5 ∧ (m = 1 ∨ m = 2)) ∨
          (k = 5 ∧ (l = 1 ∨ l = 2) ∧ (m = 1 ∨ m = 2)))) ∨
        (n = 6 ∧ (((k = 1 ∨ k = 2) ∧ (l = 1 ∨ l = 2) ∧ m = 8) ∨
          ((k = 1 ∨ k = 2) ∧ l = 8 ∧ (m = 1 ∨ m = 2)) ∨
          (k = 8 ∧ (l = 1 ∨ l = 2) ∧ (m = 1 ∨ m = 2)))) ∨
        (n = 12 ∧ ((k = 5 ∧ l = 7 ∧ m = 8) ∨ (k = 5 ∧ l = 8 ∧ m = 7) ∨
          (k = 7 ∧ l = 5 ∧ m = 8) ∨ (k = 7 ∧ l = 8 ∧ m = 5) ∨
          (k = 8 ∧ l = 5 ∧ m = 7) ∨ (k = 8 ∧ l = 7 ∧ m = 5))) := by
  change IsFibProdJacobsthal k l m n ↔ allFibProdJacobsthal k l m n
  rcases le_total k l with hkl | hlk <;> rcases le_total l m with hlm | hml <;>
    rcases le_total k m with hkm | hmk
  · exact isFibProdJacobsthal_iff_all_of_ordered hkl hlm
  · exact isFibProdJacobsthal_iff_all_of_ordered hkl hlm
  · rw [isFibProdJacobsthal_swap23, allFibProdJacobsthal_swap23]
    exact isFibProdJacobsthal_iff_all_of_ordered hkm hml
  · rw [isFibProdJacobsthal_swap23, allFibProdJacobsthal_swap23,
      isFibProdJacobsthal_swap12, allFibProdJacobsthal_swap12]
    exact isFibProdJacobsthal_iff_all_of_ordered hmk hkl
  · rw [isFibProdJacobsthal_swap12, allFibProdJacobsthal_swap12]
    exact isFibProdJacobsthal_iff_all_of_ordered hlk hkm
  · rw [isFibProdJacobsthal_swap12, allFibProdJacobsthal_swap12,
      isFibProdJacobsthal_swap23, allFibProdJacobsthal_swap23]
    exact isFibProdJacobsthal_iff_all_of_ordered hlm hmk
  · rw [isFibProdJacobsthal_swap12, allFibProdJacobsthal_swap12]
    exact isFibProdJacobsthal_iff_all_of_ordered hlk hkm
  · rw [isFibProdJacobsthal_swap12, allFibProdJacobsthal_swap12,
      isFibProdJacobsthal_swap23, allFibProdJacobsthal_swap23,
      isFibProdJacobsthal_swap12, allFibProdJacobsthal_swap12]
    exact isFibProdJacobsthal_iff_all_of_ordered hml hlk

/-! ### Section 4 errata counterexamples (standard Lean axioms) -/

private lemma abs_int_cast (z : ℤ) : |(z : ℝ)| = (z.natAbs : ℝ) := by
  rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]

private lemma abs_int_mul_le {x : ℝ} (z : ℤ) {E : ℝ} (hx : |x| ≤ E) :
    |(z : ℝ) * x| ≤ (z.natAbs : ℝ) * E := by
  rw [abs_mul, abs_int_cast]; exact mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)

private lemma distInt_eq_abs_sub_of_lt_half {x : ℝ} {p : ℤ} (h : |x - p| < 1 / 2) :
    distInt x = |x - p| := by
  have hr : |x - round x| ≤ 1 / 2 := abs_sub_round x
  have hdiff : |((round x - p : ℤ) : ℝ)| < 1 := by
    rw [show ((round x - p : ℤ) : ℝ) = (x - p) - (x - round x) by push_cast; ring]
    exact (abs_sub _ _).trans_lt (by linarith)
  have hround : round x = p :=
    sub_eq_zero.mp (Int.abs_lt_one_iff.mp (by exact_mod_cast hdiff))
  rw [distInt_def, hround]

private lemma distInt_tau_mul_ge_of_int {p : ℤ} {q L : ℕ}
    (hupper : ((q : ℤ) * (log2Hi : ℤ) - p * (logPhiHi : ℤ)).natAbs +
      (q + p.natAbs) * 10 ^ 5 < 24 * 10 ^ 103)
    (hL : L * 10 ^ 57 + (q + p.natAbs) * 10 ^ 5 ≤
      ((q : ℤ) * (log2Hi : ℤ) - p * (logPhiHi : ℤ)).natAbs) :
    (L : ℝ) / (4812119 * (10 : ℝ) ^ 41) ≤ distInt (tau * (q : ℝ)) := by
  set D : ℤ := (q : ℤ) * (log2Hi : ℤ) - p * (logPhiHi : ℤ)
  set err : ℝ := (q : ℝ) * (Real.log 2 - (log2Hi : ℝ) / (10 : ℝ) ^ 105) -
    (p : ℝ) * (Real.log Real.goldenRatio - (logPhiHi : ℝ) / (10 : ℝ) ^ 105)
  have hS : (0 : ℝ) < (10 : ℝ) ^ 105 := by positivity
  have hphi_gt : (0.4812118 : ℝ) < Real.log Real.goldenRatio := log_goldenRatio_gt
  have hphi_pos : 0 < Real.log Real.goldenRatio := by linarith
  have hphi_lt : Real.log Real.goldenRatio < (4812119 : ℝ) / (10 : ℝ) ^ 7 := by
    linarith [log_goldenRatio_lt]
  have herr_le : |err| ≤ (((q + p.natAbs) * 10 ^ 5 : ℕ) : ℝ) / (10 : ℝ) ^ 105 := by
    have hq := abs_int_mul_le (q : ℤ) abs_log_two_sub_hi
    have hp := abs_int_mul_le p abs_log_goldenRatio_sub_hi
    simp only [Int.natAbs_natCast, Int.cast_natCast] at hq
    have hpow : (10 : ℝ) ^ 105 = (10 : ℝ) ^ 5 * (10 : ℝ) ^ 100 := by rw [← pow_add]
    rw [show (((q + p.natAbs) * 10 ^ 5 : ℕ) : ℝ) / (10 : ℝ) ^ 105 =
        ((q : ℝ) + (p.natAbs : ℝ)) * (1 / (10 : ℝ) ^ 100) by
      push_cast; rw [hpow]; field_simp [hS.ne']; ring]
    exact (abs_sub _ _).trans (by linarith)
  have hnum_eq : (q : ℝ) * Real.log 2 - (p : ℝ) * Real.log Real.goldenRatio =
      (D : ℝ) / (10 : ℝ) ^ 105 + err := by
    dsimp [D, err]; push_cast; field_simp [hS.ne']; ring
  have htau_eq : tau * (q : ℝ) - (p : ℝ) =
      ((q : ℝ) * Real.log 2 - (p : ℝ) * Real.log Real.goldenRatio) / Real.log Real.goldenRatio := by
    rw [tau_def]; field_simp [hphi_pos.ne']
  have htau_lt : |tau * (q : ℝ) - (p : ℝ)| < 1 / 2 := by
    have hnum_ub : |(q : ℝ) * Real.log 2 - (p : ℝ) * Real.log Real.goldenRatio| ≤
        ((D.natAbs + (q + p.natAbs) * 10 ^ 5 : ℕ) : ℝ) / (10 : ℝ) ^ 105 := by
      rw [hnum_eq]; refine (abs_add_le _ _).trans ?_
      rw [abs_div, abs_of_pos hS, abs_int_cast, Nat.cast_add, add_div]
      exact add_le_add le_rfl herr_le
    have hupR : ((D.natAbs + (q + p.natAbs) * 10 ^ 5 : ℕ) : ℝ) < 24 * (10 : ℝ) ^ 103 := by
      exact_mod_cast hupper
    have hpow : (10 : ℝ) ^ 105 = (10 : ℝ) ^ 2 * (10 : ℝ) ^ 103 := by rw [← pow_add]
    rw [htau_eq, abs_div, abs_of_pos hphi_pos, div_lt_iff₀ hphi_pos]
    exact (hnum_ub.trans_lt (div_lt_div_of_pos_right hupR hS)).trans
      (by rw [hpow]; norm_num; linarith)
  rw [distInt_eq_abs_sub_of_lt_half htau_lt, htau_eq, abs_div, abs_of_pos hphi_pos]
  have hnum_lb : (L : ℝ) / (10 : ℝ) ^ 48 ≤
      |(q : ℝ) * Real.log 2 - (p : ℝ) * Real.log Real.goldenRatio| := by
    have hD_tri : (D.natAbs : ℝ) / (10 : ℝ) ^ 105 ≤
        |(q : ℝ) * Real.log 2 - (p : ℝ) * Real.log Real.goldenRatio| + |err| := by
      rw [← abs_int_cast D]; nth_rw 1 [← abs_of_pos hS]
      rw [← abs_div, show (D : ℝ) / (10 : ℝ) ^ 105 =
          ((q : ℝ) * Real.log 2 - (p : ℝ) * Real.log Real.goldenRatio) - err by linarith]
      exact abs_sub _ _
    have h1 : ((L * 10 ^ 57 + (q + p.natAbs) * 10 ^ 5 : ℕ) : ℝ) ≤ D.natAbs := by exact_mod_cast hL
    rw [Nat.cast_add] at h1
    have hpow : (10 : ℝ) ^ 105 = (10 : ℝ) ^ 48 * (10 : ℝ) ^ 57 := by rw [← pow_add]
    have hL_eq : ((L * 10 ^ 57 : ℕ) : ℝ) / (10 : ℝ) ^ 105 = (L : ℝ) / (10 : ℝ) ^ 48 := by
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hpow]; field_simp
    have hdiv := div_le_div_of_nonneg_right (by linarith :
      ((L * 10 ^ 57 : ℕ) : ℝ) ≤ D.natAbs - (((q + p.natAbs) * 10 ^ 5 : ℕ) : ℝ)) hS.le
    rw [hL_eq, sub_div] at hdiv
    linarith
  have hpow48 : (10 : ℝ) ^ 48 = (10 : ℝ) ^ 7 * (10 : ℝ) ^ 41 := by rw [← pow_add]
  calc (L : ℝ) / (4812119 * (10 : ℝ) ^ 41)
      = ((L : ℝ) / (10 : ℝ) ^ 48) / ((4812119 : ℝ) / (10 : ℝ) ^ 7) := by rw [hpow48]; field_simp
    _ ≤ |(q : ℝ) * Real.log 2 - (p : ℝ) * Real.log Real.goldenRatio| /
          Real.log Real.goldenRatio := div_le_div₀ (by positivity) hnum_lb hphi_pos hphi_lt.le

private lemma distInt_mu_combo_le {a k l q U : ℕ} {r : ℤ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ 114) (hl1 : 1 ≤ l) (hl2 : l ≤ 114)
    (hU : ((q : ℤ) * ((a : ℤ) * (log5Hi : ℤ) - 2 * (log3Hi : ℤ) -
        2 * (fibLogTable.getD k 0 : ℤ) * 10 ^ 40 -
        2 * (fibLogTable.getD l 0 : ℤ) * 10 ^ 40) - 2 * r * (logPhiHi : ℤ)).natAbs +
      (q * (a + 2) + 2 * r.natAbs) * 10 ^ 5 + 4 * q * 10 ^ 45 ≤ U * 10 ^ 100) :
    distInt ((((a : ℝ) * Real.log 5 - 2 * Real.log 3 - 2 * Real.log (Nat.fib k : ℝ) -
        2 * Real.log (Nat.fib l : ℝ)) / (2 * Real.log Real.goldenRatio)) * (q : ℝ)) ≤
      100 * (U : ℝ) / 9624236 := by
  set D : ℤ := (q : ℤ) * ((a : ℤ) * (log5Hi : ℤ) - 2 * (log3Hi : ℤ) -
    2 * (fibLogTable.getD k 0 : ℤ) * 10 ^ 40 -
    2 * (fibLogTable.getD l 0 : ℤ) * 10 ^ 40) - 2 * r * (logPhiHi : ℤ)
  set num : ℝ := (q : ℝ) * ((a : ℝ) * Real.log 5 - 2 * Real.log 3 -
    2 * Real.log (Nat.fib k : ℝ) - 2 * Real.log (Nat.fib l : ℝ)) -
    2 * (r : ℝ) * Real.log Real.goldenRatio
  have hS : (0 : ℝ) < (10 : ℝ) ^ 105 := by positivity
  have hphi_gt : (0.4812118 : ℝ) < Real.log Real.goldenRatio := log_goldenRatio_gt
  have hphi_pos : 0 < Real.log Real.goldenRatio := by linarith
  have hfk_err : |Real.log (Nat.fib k : ℝ) - (fibLogTable.getD k 0 : ℝ) / (10 : ℝ) ^ 65| ≤
      1 / (10 : ℝ) ^ 60 := by rw [← fibLogApprox_eq_getD hk2]; exact abs_log_fib_sub_le hk1 hk2
  have hfl_err : |Real.log (Nat.fib l : ℝ) - (fibLogTable.getD l 0 : ℝ) / (10 : ℝ) ^ 65| ≤
      1 / (10 : ℝ) ^ 60 := by rw [← fibLogApprox_eq_getD hl2]; exact abs_log_fib_sub_le hl1 hl2
  have hdiff : num - (D : ℝ) / (10 : ℝ) ^ 105 =
      ((q : ℝ) * (a : ℝ) * (Real.log 5 - (log5Hi : ℝ) / (10 : ℝ) ^ 105) -
        2 * (q : ℝ) * (Real.log 3 - (log3Hi : ℝ) / (10 : ℝ) ^ 105)) -
      (2 * (q : ℝ) * (Real.log (Nat.fib k : ℝ) - (fibLogTable.getD k 0 : ℝ) / (10 : ℝ) ^ 65) +
        2 * (q : ℝ) * (Real.log (Nat.fib l : ℝ) - (fibLogTable.getD l 0 : ℝ) / (10 : ℝ) ^ 65) +
        2 * (r : ℝ) * (Real.log Real.goldenRatio - (logPhiHi : ℝ) / (10 : ℝ) ^ 105)) := by
    dsimp [num, D]; push_cast
    have hpow : (10 : ℝ) ^ 105 = (10 : ℝ) ^ 65 * (10 : ℝ) ^ 40 := by rw [← pow_add]
    field_simp [hS.ne', hpow]; ring
  have hnum_err : |num - (D : ℝ) / (10 : ℝ) ^ 105| ≤
      (((q * (a + 2) + 2 * r.natAbs) * 10 ^ 5 + 4 * q * 10 ^ 45 : ℕ) : ℝ) / (10 : ℝ) ^ 105 := by
    have hm {c x E : ℝ} (hc : 0 ≤ c) (hx : |x| ≤ E) : |c * x| ≤ c * E := by
      rw [abs_mul, abs_of_nonneg hc]; exact mul_le_mul_of_nonneg_left hx hc
    have h5 := hm (by positivity : 0 ≤ (q : ℝ) * (a : ℝ)) abs_log_five_sub_hi
    have h3 := hm (by positivity : 0 ≤ 2 * (q : ℝ)) abs_log_three_sub_hi
    have hkt := hm (by positivity : 0 ≤ 2 * (q : ℝ)) hfk_err
    have hlt := hm (by positivity : 0 ≤ 2 * (q : ℝ)) hfl_err
    have hrt : |2 * (r : ℝ) * (Real.log Real.goldenRatio - (logPhiHi : ℝ) / (10 : ℝ) ^ 105)| ≤
        2 * (r.natAbs : ℝ) * (1 / (10 : ℝ) ^ 100) := by
      rw [mul_assoc]
      exact (hm (by norm_num) (abs_int_mul_le r abs_log_goldenRatio_sub_hi)).trans_eq (by ring)
    rw [hdiff]
    have htri := (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add h5 h3))
      ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hkt hlt)) hrt)))
    refine htri.trans_eq ?_
    have hp1 : (10 : ℝ) ^ 105 = (10 : ℝ) ^ 5 * (10 : ℝ) ^ 100 := by rw [← pow_add]
    have hp2 : (10 : ℝ) ^ 105 = (10 : ℝ) ^ 45 * (10 : ℝ) ^ 60 := by rw [← pow_add]
    push_cast; field_simp [hS.ne', hp1, hp2]; ring
  have hnum_ub : |num| ≤ (U : ℝ) / (10 : ℝ) ^ 5 := by
    have hUR : ((D.natAbs + (q * (a + 2) + 2 * r.natAbs) * 10 ^ 5 + 4 * q * 10 ^ 45 : ℕ) : ℝ) ≤
        (U : ℝ) * (10 : ℝ) ^ 100 := by exact_mod_cast hU
    have hp1 : (10 : ℝ) ^ 105 = (10 : ℝ) ^ 5 * (10 : ℝ) ^ 100 := by rw [← pow_add]
    have hdiv := div_le_div_of_nonneg_right hUR hS.le
    rw [Nat.add_assoc, Nat.cast_add, add_div] at hdiv
    have htri : |num| ≤ |(D : ℝ) / (10 : ℝ) ^ 105| + |num - (D : ℝ) / (10 : ℝ) ^ 105| := by
      nth_rw 1 [show num = (D : ℝ) / (10 : ℝ) ^ 105 + (num - (D : ℝ) / (10 : ℝ) ^ 105) by ring]
      exact abs_add_le _ _
    rw [abs_div, abs_of_pos hS, abs_int_cast] at htri
    calc |num| ≤ ((U : ℝ) * (10 : ℝ) ^ 100) / (10 : ℝ) ^ 105 := by linarith
      _ = (U : ℝ) / (10 : ℝ) ^ 5 := by rw [hp1]; field_simp
  refine (distInt_le_abs_sub_int _ r).trans ?_
  rw [show (((a : ℝ) * Real.log 5 - 2 * Real.log 3 - 2 * Real.log (Nat.fib k : ℝ) -
        2 * Real.log (Nat.fib l : ℝ)) / (2 * Real.log Real.goldenRatio)) * (q : ℝ) - (r : ℝ) =
      num / (2 * Real.log Real.goldenRatio) by dsimp [num]; field_simp [hphi_pos.ne'],
    abs_div, abs_of_pos (by linarith : 0 < 2 * Real.log Real.goldenRatio)]
  calc |num| / (2 * Real.log Real.goldenRatio)
      ≤ ((U : ℝ) / (10 : ℝ) ^ 5) / (2 * (0.4812118 : ℝ)) :=
        div_le_div₀ (by positivity) hnum_ub (by norm_num) (by linarith)
    _ = 100 * (U : ℝ) / 9624236 := by norm_num; ring

private lemma distInt_tau_q91_ge :
    (896 : ℝ) / (4812119 * (10 : ℝ) ^ 41) ≤ distInt (tau * (q91 : ℝ)) :=
  distInt_tau_mul_ge_of_int (p := p91) (q := q91) (L := 896) (by decide) (by decide)

private lemma distInt_tau_q92_ge :
    (845 : ℝ) / (4812119 * (10 : ℝ) ^ 41) ≤ distInt (tau * (q92 : ℝ)) :=
  distInt_tau_mul_ge_of_int (p := p92) (q := q92) (L := 845) (by decide) (by decide)

private lemma muOne_eq_combo :
    muOne = ((3 : ℕ) * Real.log 5 - 2 * Real.log 3 - 2 * Real.log (Nat.fib 1 : ℝ) -
      2 * Real.log (Nat.fib 1 : ℝ)) / (2 * Real.log Real.goldenRatio) := by
  rw [muOne_def, Nat.fib_one, Nat.cast_one, Real.log_one,
    Real.log_div (by positivity) (by norm_num), Real.log_mul (by norm_num) (by positivity),
    Real.sqrt_eq_rpow, Real.log_rpow (by norm_num)]
  push_cast; ring

private lemma muTwo_eq_combo (k : ℕ) (hk : 1 ≤ k) :
    muTwo k = ((2 : ℕ) * Real.log 5 - 2 * Real.log 3 - 2 * Real.log (Nat.fib k : ℝ) -
      2 * Real.log (Nat.fib 1 : ℝ)) / (2 * Real.log Real.goldenRatio) := by
  have hfk : (0 : ℝ) < Nat.fib k := Nat.cast_pos.mpr (Nat.fib_pos.mpr hk)
  rw [muTwo_def, Nat.fib_one, Nat.cast_one, Real.log_one,
    Real.log_div (by norm_num) (by positivity), Real.log_mul (by norm_num) hfk.ne']
  push_cast; ring

private lemma muThree_eq_combo (k l : ℕ) (hk : 1 ≤ k) (hl : 1 ≤ l) :
    muThree k l = ((1 : ℕ) * Real.log 5 - 2 * Real.log 3 - 2 * Real.log (Nat.fib k : ℝ) -
      2 * Real.log (Nat.fib l : ℝ)) / (2 * Real.log Real.goldenRatio) := by
  have hfk : (0 : ℝ) < Nat.fib k := Nat.cast_pos.mpr (Nat.fib_pos.mpr hk)
  have hfl : (0 : ℝ) < Nat.fib l := Nat.cast_pos.mpr (Nat.fib_pos.mpr hl)
  rw [muThree_def, Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) hfl.ne', Real.log_mul (by norm_num) hfk.ne',
    Real.sqrt_eq_rpow, Real.log_rpow (by norm_num)]
  push_cast; ring

private lemma erratum_eps_lt {M q L : ℕ} (U : ℕ) {μ rhs : ℝ}
    (hmu : distInt (μ * (q : ℝ)) ≤ 100 * (U : ℝ) / 9624236)
    (htau : (L : ℝ) / (4812119 * (10 : ℝ) ^ 41) ≤ distInt (tau * (q : ℝ)))
    (hnum : 100 * (U : ℝ) / 9624236 - rhs <
      (M : ℝ) * ((L : ℝ) / (4812119 * (10 : ℝ) ^ 41))) :
    dujellaPethoEps M tau μ q < rhs := by
  rw [dujellaPethoEps_def]
  linarith [mul_le_mul_of_nonneg_left htau (Nat.cast_nonneg M)]

/-- Step 1 erratum: the paper's bound $M = 6.13 \times 10^{43}$ fails $q_{91} > 6 M$. -/
theorem erratum_stepOne_six_mul_paper_M_gt_q91 : q91 < 6 * (613 * 10 ^ 41) := by decide

/-- Step 1 erratum: with the paper's bound $M = 6.13 \times 10^{43}$, the Dujella–Pethő
residual at $q_{91}$ is strictly below $0.2$ (not $0.284374$). -/
theorem erratum_stepOne_paper_eps_lt :
    dujellaPethoEps (613 * 10 ^ 41) tau muOne q91 < (0.2 : ℝ) :=
  erratum_eps_lt 27370 (by
    rw [muOne_eq_combo]
    exact distInt_mu_combo_le (r := 209730497129372526319114037654293376903368453)
      (by decide) (by decide) (by decide) (by decide) (by decide))
    distInt_tau_q91_ge (by norm_num)

/-- Step 2 erratum: at $k = 9$, the Dujella–Pethő residual at $q_{91}$ with
$M = 8.24 \times 10^{42}$ is negative (contradicting $\varepsilon = 0.00120395$). -/
theorem erratum_stepTwo_k9_eps_neg :
    dujellaPethoEps (824 * 10 ^ 40) tau (muTwo 9) q91 < 0 :=
  erratum_eps_lt 836 (by
    rw [muTwo_eq_combo 9 (by decide)]
    exact distInt_mu_combo_le (r := -480751198773083398634689222521684446815549912)
      (by decide) (by decide) (by decide) (by decide) (by decide))
    distInt_tau_q91_ge (by norm_num)

/-- Step 3 erratum: at $(k, l) = (1, 81)$, the Dujella–Pethő residual at $q_{92}$ with
$M = 4.12 \times 10^{42}$ is negative. -/
theorem erratum_stepThree_k1_l81_eps_neg :
    dujellaPethoEps (412 * 10 ^ 40) tau (muThree 1 81) q92 < 0 :=
  erratum_eps_lt 80 (by
    rw [muThree_eq_combo 1 81 (by decide) (by decide)]
    exact distInt_mu_combo_le (r := -37143664522505393478200292017739023371911638661)
      (by decide) (by decide) (by decide) (by decide) (by decide))
    distInt_tau_q92_ge (by norm_num)

/-- Step 3 erratum: at $(k, l) = (1, 42)$, the Dujella–Pethő residual at $q_{92}$ with
the paper's $M = 2.04107 \times 10^{43}$ is negative. -/
theorem erratum_stepThree_paper_M_k1_l42_eps_neg :
    dujellaPethoEps (204107 * 10 ^ 38) tau (muThree 1 42) q92 < 0 :=
  erratum_eps_lt 2275 (by
    rw [muThree_eq_combo 1 42 (by decide) (by decide)]
    exact distInt_mu_combo_le (r := -19022188111231628511881714024814429398860322846)
      (by decide) (by decide) (by decide) (by decide) (by decide))
    distInt_tau_q92_ge (by norm_num)

/-- Matveev-prefactor erratum: substituting $A_1'' = 1.39$, $A_2'' = 0.49$, and
$A_3'' = 4.25 \times 10^{24} (1 + \log(3m))^2$ into Matveev's prefactor exceeds
$2.8 \times 10^{36}$ (not $< 2.794 \times 10^{36}$). -/
theorem erratum_stepThree_matveev_coeff_gt :
    2.8 * (10 : ℝ) ^ 36 <
      1.4 * (30 : ℝ) ^ 6 * (3 : ℝ) ^ (4.5 : ℝ) * 4 * (1 + Real.log 2) *
        (1.39 * 0.49 * (4.25 * 10 ^ 24)) := by
  have h3pos : (0 : ℝ) ≤ (3 : ℝ) ^ (4.5 : ℝ) := Real.rpow_nonneg (by norm_num) _
  have h3sq : ((3 : ℝ) ^ (4.5 : ℝ)) ^ 2 = 19683 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have h3gt : (140.296 : ℝ) < (3 : ℝ) ^ (4.5 : ℝ) := by nlinarith
  have hlog2 : (1.6931471803 : ℝ) < 1 + Real.log 2 := by linarith [log_two_gt]
  nlinarith

/-- Eq. `(3.1)` erratum: omitting absolute values around conjugates $\alpha^{(i)}$
yields $0$ instead of $\log 2$ at $\alpha = -2$. -/
theorem erratum_height_missing_abs_conjugate :
    (1 : ℝ)⁻¹ * (Real.log 1 + Real.log (max (-2 : ℝ) 1)) = 0 ∧
      NumberField.absLogHeight₁ (-2 : ℝ) = Real.log 2 ∧
      (1 : ℝ)⁻¹ * (Real.log 1 + Real.log (max (-2 : ℝ) 1)) ≠
        NumberField.absLogHeight₁ (-2 : ℝ) := by
  have h0 : (1 : ℝ)⁻¹ * (Real.log 1 + Real.log (max (-2 : ℝ) 1)) = 0 := by
    norm_num [Real.log_one]
  have hht : NumberField.absLogHeight₁ (-2 : ℝ) = Real.log 2 := by
    have hq : (-2 : ℝ) = ((((-2 : ℤ) : ℚ) / ((1 : ℤ) : ℚ) : ℚ) : ℝ) := by norm_num
    rw [hq, NumberField.absLogHeight₁_ratCast, Height.logHeight₁_eq_log_mulHeight₁,
      Rat.mulHeight₁_intCast_div_of_isCoprime (by decide : IsCoprime (-2 : ℤ) 1)]
    norm_num
  refine ⟨h0, hht, ?_⟩
  rw [h0, hht]
  linarith [log_two_gt]

/-- Rational height erratum: omitting absolute values around the denominator $q$ in
$h(p/q) = \log\max\{|p|, q\}$ yields $0$ instead of $\log 2$ at $1 / (-2)$. -/
theorem erratum_rat_height_missing_abs_denom :
    IsCoprime (1 : ℤ) (-2) ∧ (-2 : ℤ) ≠ 0 ∧
      Real.log (max |(1 : ℝ)| (-2 : ℝ)) = 0 ∧
      NumberField.absLogHeight₁ ((((1 : ℤ) : ℚ) / ((-2 : ℤ) : ℚ) : ℚ) : ℝ) = Real.log 2 ∧
      Real.log (max |(1 : ℝ)| (-2 : ℝ)) ≠
        NumberField.absLogHeight₁ ((((1 : ℤ) : ℚ) / ((-2 : ℤ) : ℚ) : ℚ) : ℝ) := by
  have hlog0 : Real.log (max |(1 : ℝ)| (-2 : ℝ)) = 0 := by norm_num [Real.log_one]
  have hht : NumberField.absLogHeight₁ ((((1 : ℤ) : ℚ) / ((-2 : ℤ) : ℚ) : ℚ) : ℝ) = Real.log 2 := by
    rw [NumberField.absLogHeight₁_ratCast, Height.logHeight₁_eq_log_mulHeight₁,
      Rat.mulHeight₁_intCast_div_of_isCoprime (by decide : IsCoprime (1 : ℤ) (-2))]
    norm_num
  refine ⟨by decide, by decide, hlog0, hht, ?_⟩
  rw [hlog0, hht]
  linarith [log_two_gt]

/-- Theorem 3.1 erratum: omitting `- 1` in
$\Lambda := \alpha_1^{b_1}\cdots\alpha_t^{b_t}$ makes the inequality fail at $t = 1$,
$\mathbb{K} = \mathbb{Q}$, $\alpha_1 = 2$, $b_1 = -10^{10}$, $B = 10^{10}$, $A_1 = 2$. -/
theorem erratum_matveev_missing_sub_one :
    (2 : ℝ) ^ (-(10 ^ 10 : ℤ)) ≠ 0 ∧
      |(-(10 ^ 10 : ℤ) : ℤ)| ≤ 10 ^ 10 ∧
      max (1 * NumberField.absLogHeight₁ (2 : ℝ)) (max |Real.log 2| 0.16) ≤ (2 : ℝ) ∧
      Real.log |(2 : ℝ) ^ (-(10 ^ 10 : ℤ))| <
        -1.4 * (30 : ℝ) ^ (1 + 3) * (1 : ℝ) ^ (4.5 : ℝ) * (1 : ℝ) ^ 2 *
          (1 + Real.log 1) * (1 + Real.log ((10 : ℝ) ^ 10)) * 2 := by
  have hht2 : NumberField.absLogHeight₁ (2 : ℝ) = Real.log 2 := by
    linarith [two_mul_absLogHeight₁_two]
  have hlog2_pos : 0 < Real.log 2 := by linarith [log_two_gt]
  have hmax : max (1 * NumberField.absLogHeight₁ (2 : ℝ)) (max |Real.log 2| 0.16) ≤ (2 : ℝ) := by
    rw [hht2, abs_of_pos hlog2_pos]
    refine max_le (by linarith [log_two_lt]) (max_le (by linarith [log_two_lt]) (by norm_num))
  have hlhs : Real.log |(2 : ℝ) ^ (-(10 ^ 10 : ℤ))| < -(6.93 : ℝ) * 10 ^ 9 := by
    rw [abs_of_pos (by positivity), Real.log_zpow]
    push_cast
    nlinarith [log_two_gt]
  have hlog10 : Real.log 10 < 2.4 := by
    rw [Real.log_ten_eq]
    linarith [log_two_lt, Real.log_five_lt_d9]
  have hrhs : -(5.7 : ℝ) * 10 ^ 7 <
      -1.4 * (30 : ℝ) ^ (1 + 3) * (1 : ℝ) ^ (4.5 : ℝ) * (1 : ℝ) ^ 2 *
        (1 + Real.log 1) * (1 + Real.log ((10 : ℝ) ^ 10)) * 2 := by
    rw [Real.one_rpow, Real.log_one, Real.log_pow]
    push_cast
    nlinarith
  exact ⟨by positivity, by norm_num, hmax, by linarith⟩

/-- Step 2 height-exponent erratum: the printed intermediate bound
$\log 3 + \log 5 + (k - l)\log\varphi$ underestimates $h(3F_k/5)$ at $k = 5, l = 10$. -/
theorem erratum_stepTwo_height_exponent_typo :
    (1 : ℕ) ≤ 5 ∧ (5 : ℕ) < 10 ∧
      Real.log 3 + Real.log 5 + ((5 : ℝ) - 10) * Real.log Real.goldenRatio <
        NumberField.absLogHeight₁ (3 * (Nat.fib 5 : ℝ) / 5) := by
  have hht : NumberField.absLogHeight₁ (3 * (Nat.fib 5 : ℝ) / 5) = Real.log 3 := by
    have hfib5 : Nat.fib 5 = 5 := by decide
    have h3 : (3 * ((5 : ℕ) : ℝ) / 5 : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
    rw [hfib5, h3, NumberField.absLogHeight₁_natCast]
    norm_num
  have h5_lt_phi5 : (5 : ℝ) < Real.goldenRatio ^ 5 := by
    rw [goldenRatio_pow_eq_fib_mul_add 4, show Nat.fib 5 = 5 by decide,
      show Nat.fib 4 = 3 by decide]
    have hsqrt5 : (2.236 : ℝ) < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    have hφ : (1.618 : ℝ) < Real.goldenRatio := by rw [Real.goldenRatio]; linarith
    push_cast
    nlinarith
  have hlog : Real.log 5 < 5 * Real.log Real.goldenRatio := by
    have h := Real.log_lt_log (by norm_num) h5_lt_phi5
    rwa [Real.log_pow, Nat.cast_ofNat] at h
  refine ⟨by decide, by decide, ?_⟩
  rw [hht]
  linarith

/-- Step 1 $\Gamma_1$ erratum: on the main solution $(5, 7, 8, 12)$, $\Gamma_1 > 0$, refuting the
printed display $\Gamma_1 \le 1 - e^{\Gamma_1}$. -/
theorem erratum_stepOne_gammaOne_main_gt :
    IsFibProdJacobsthal 5 7 8 12 ∧ 0 < gammaOne 5 7 8 12 ∧
      1 - Real.exp (gammaOne 5 7 8 12) < gammaOne 5 7 8 12 := by
  have hφ20 : Real.goldenRatio ^ 20 = 6765 * Real.goldenRatio + 4181 := by
    rw [goldenRatio_pow_eq_fib_mul_add 19, show Nat.fib 20 = 6765 by decide,
      show Nat.fib 19 = 4181 by decide]
    push_cast
    rfl
  have hsqrt_gt : (2.236 : ℝ) < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hsqrt_lt : Real.sqrt 5 < 2.237 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hφ_lt : Real.goldenRatio < 1.6185 := by rw [Real.goldenRatio]; linarith
  have hexp : 1 < Real.exp (gammaOne 5 7 8 12) := by
    rw [gammaOne_def, Real.exp_add, Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul,
      Real.exp_log (by norm_num), Real.exp_log Real.goldenRatio_pos, Real.exp_log (by positivity),
      show 5 + 7 + 8 = 20 by decide, hφ20]
    have hden_pos : (0 : ℝ) < 3 * (6765 * Real.goldenRatio + 4181) := by positivity
    have hfrac : (2 : ℝ) ^ 12 / (6765 * Real.goldenRatio + 4181) * (5 * Real.sqrt 5 / 3) =
        (2 ^ 12 * (5 * Real.sqrt 5)) / (3 * (6765 * Real.goldenRatio + 4181)) := by
      rw [div_mul_div_comm, mul_comm (6765 * Real.goldenRatio + 4181) 3]
    rw [hfrac, one_lt_div hden_pos]
    nlinarith
  have hg_pos : 0 < gammaOne 5 7 8 12 := Real.one_lt_exp_iff.mp hexp
  exact ⟨isFibProdJacobsthal_5_7_8_12, hg_pos, by linarith⟩

/-- Step 1 $\Gamma_1 < 0$ erratum: at $g = \log(3/5) < 0$, $|e^g - 1| = 2/5 < 1/2$ holds, while
$e^g - 1 \ne |e^g - 1|$, $1/2 < |g|$, and $1/2 < e^{|g|} - 1$. -/
theorem erratum_stepOne_exp_abs_half :
    Real.log (3 / 5) < 0 ∧
      |Real.exp (Real.log (3 / 5)) - 1| < 1 / 2 ∧
      (1 / 2 : ℝ) < |Real.log (3 / 5)| ∧
      (1 / 2 : ℝ) < Real.exp |Real.log (3 / 5)| - 1 ∧
      Real.exp (Real.log (3 / 5)) - 1 ≠ |Real.exp (Real.log (3 / 5)) - 1| := by
  have hexp : Real.exp (Real.log (3 / 5)) = 3 / 5 := Real.exp_log (by norm_num)
  have hlog_neg : Real.log (3 / 5) < 0 := Real.log_neg (by norm_num) (by norm_num)
  have hexp_half : Real.exp (1 / 2 : ℝ) < 5 / 3 := by
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < (5 / 3 : ℝ) ^ 2 := by
      rw [← Real.exp_nat_mul]
      norm_num
      linarith [Real.exp_one_lt_d9]
    exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq
  have hhalf_lt_abs : (1 / 2 : ℝ) < |Real.log (3 / 5)| := by
    rw [abs_of_neg hlog_neg, ← Real.log_inv, inv_div]
    rw [← Real.exp_lt_exp, Real.exp_log (by norm_num)]
    exact hexp_half
  have hexp_abs : Real.exp |Real.log (3 / 5)| = 5 / 3 := by
    rw [abs_of_neg hlog_neg, ← Real.log_inv, inv_div, Real.exp_log (by norm_num)]
  refine ⟨hlog_neg, ?_, hhalf_lt_abs, ?_, ?_⟩
  · rw [hexp]; norm_num
  · rw [hexp_abs]; norm_num
  · rw [hexp]; norm_num

/-- Step 1 factor-$2$ erratum: $|e^g - 1| < 10.73\,\varphi^{-2k}$ does not imply
$2|e^g - 1| < 1.5 \cdot 10.73\,\varphi^{-2k}$ (witnessed at $k = 5$,
$g = \log(1 + 9\varphi^{-10})$). -/
theorem erratum_stepOne_two_mul_abs_lambdaOne_gt :
    let g : ℝ := Real.log (1 + 9 * Real.goldenRatio ^ (-(10 : ℤ)))
    |Real.exp g - 1| < 10.73 * Real.goldenRatio ^ (-(2 * (5 : ℤ))) ∧
      1.5 * (10.73 * Real.goldenRatio ^ (-(2 * (5 : ℤ)))) < 2 * |Real.exp g - 1| := by
  have hφ_pos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hexp : Real.exp (Real.log (1 + 9 * Real.goldenRatio ^ (-(10 : ℤ)))) =
      1 + 9 * Real.goldenRatio ^ (-(10 : ℤ)) := Real.exp_log (by positivity)
  have hzpow_pos : (0 : ℝ) < Real.goldenRatio ^ (-(10 : ℤ)) := by positivity
  have habs : |1 + 9 * Real.goldenRatio ^ (-(10 : ℤ)) - 1| =
      9 * Real.goldenRatio ^ (-(10 : ℤ)) := by
    rw [add_sub_cancel_left, abs_of_pos (by positivity)]
  dsimp only
  rw [hexp, habs, show (-(2 * (5 : ℤ)) : ℤ) = -10 by norm_num]
  exact ⟨by linarith, by linarith⟩

/-- Step 1 Guzmán Sánchez–Luca erratum: applying Lemma 3.2 with $H = 2^3 \cdot 17.46 \times 10^{36}$
gives $m < \frac{1}{3} 2^3 H (\log H)^3$, which exceeds $2.94 \times 10^{43}$. -/
theorem erratum_stepOne_guzman_bound_gt :
    let H : ℝ := 2 ^ 3 * (17.46 * 10 ^ 36)
    (4 * (3 : ℝ) ^ 2) ^ 3 < H ∧
      2.94 * (10 : ℝ) ^ 43 < 2 ^ 3 * H * Real.log H ^ 3 / 3 := by
  dsimp only
  have hH_gt : (10 : ℝ) ^ 38 < 2 ^ 3 * (17.46 * 10 ^ 36) := by norm_num
  have hlogH : (87 : ℝ) < Real.log (2 ^ 3 * (17.46 * 10 ^ 36)) := by
    have h1 := Real.log_lt_log (by positivity) hH_gt
    rw [Real.log_pow, Real.log_ten_eq] at h1
    linarith [log_two_gt, Real.log_five_gt_d9]
  have hlogH_pow : (87 : ℝ) ^ 3 < Real.log (2 ^ 3 * (17.46 * 10 ^ 36)) ^ 3 :=
    pow_lt_pow_left₀ hlogH (by norm_num) (by decide)
  refine ⟨by norm_num, ?_⟩
  nlinarith

/-- Step 2 $\Gamma_2 < 0$ erratum: $|1 - e^g| < \min(1/2, 3.84\,\varphi^{-2l})$ does not imply
$e^{|g|}|1 - e^g| < 3.84\,\varphi^{-2l}$ (witnessed at $l = 3$,
$g = \log(1 - 3.8\,\varphi^{-6})$). -/
theorem erratum_stepTwo_exp_abs_gt :
    let g : ℝ := Real.log (1 - 3.8 * Real.goldenRatio ^ (-(6 : ℤ)))
    g < 0 ∧ |1 - Real.exp g| < 1 / 2 ∧
      |1 - Real.exp g| < 3.84 * Real.goldenRatio ^ (-(2 * (3 : ℤ))) ∧
      3.84 * Real.goldenRatio ^ (-(2 * (3 : ℤ))) < Real.exp |g| * |1 - Real.exp g| := by
  have hφ6 : Real.goldenRatio ^ 6 = 8 * Real.goldenRatio + 5 := by
    rw [goldenRatio_pow_eq_fib_mul_add 5, show Nat.fib 6 = 8 by decide,
      show Nat.fib 5 = 5 by decide]
    push_cast
    rfl
  have hsqrt_gt : (2.236 : ℝ) < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hsqrt_lt : Real.sqrt 5 < 2.237 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hφ_gt : (1.618 : ℝ) < Real.goldenRatio := by rw [Real.goldenRatio]; linarith
  have hφ_lt : Real.goldenRatio < 1.6185 := by rw [Real.goldenRatio]; linarith
  have hφ6_gt : (17.9 : ℝ) < Real.goldenRatio ^ 6 := by rw [hφ6]; linarith
  have hφ6_lt : Real.goldenRatio ^ 6 < 18 := by rw [hφ6]; linarith
  have hzpow_pos : (0 : ℝ) < Real.goldenRatio ^ (-(6 : ℤ)) := by positivity
  have hzpow_eq : Real.goldenRatio ^ (-(6 : ℤ)) = (Real.goldenRatio ^ 6)⁻¹ := by
    simp [zpow_neg]
  have h1m_pos : 0 < 1 - 3.8 * Real.goldenRatio ^ (-(6 : ℤ)) := by
    rw [hzpow_eq, sub_pos, mul_inv_lt_iff₀ (by positivity)]
    linarith
  have h1m_lt1 : 1 - 3.8 * Real.goldenRatio ^ (-(6 : ℤ)) < 1 := by linarith
  have hg_neg : Real.log (1 - 3.8 * Real.goldenRatio ^ (-(6 : ℤ))) < 0 :=
    Real.log_neg h1m_pos h1m_lt1
  have hexp : Real.exp (Real.log (1 - 3.8 * Real.goldenRatio ^ (-(6 : ℤ)))) =
      1 - 3.8 * Real.goldenRatio ^ (-(6 : ℤ)) := Real.exp_log h1m_pos
  have hexp_abs : Real.exp |Real.log (1 - 3.8 * Real.goldenRatio ^ (-(6 : ℤ)))| =
      (1 - 3.8 * Real.goldenRatio ^ (-(6 : ℤ)))⁻¹ := by
    rw [abs_of_neg hg_neg, Real.exp_neg, hexp]
  have habs : |1 - (1 - 3.8 * Real.goldenRatio ^ (-(6 : ℤ)))| =
      3.8 * Real.goldenRatio ^ (-(6 : ℤ)) := by
    rw [sub_sub_cancel, abs_of_pos (by positivity)]
  have hhalf : 3.8 * Real.goldenRatio ^ (-(6 : ℤ)) < 1 / 2 := by
    rw [hzpow_eq, mul_inv_lt_iff₀ (by positivity)]
    linarith
  have hgt_prod : 3.84 * Real.goldenRatio ^ (-(6 : ℤ)) <
      (1 - 3.8 * Real.goldenRatio ^ (-(6 : ℤ)))⁻¹ * (3.8 * Real.goldenRatio ^ (-(6 : ℤ))) := by
    rw [lt_inv_mul_iff₀ h1m_pos]
    have hinv_gt : (1 / 18 : ℝ) < Real.goldenRatio ^ (-(6 : ℤ)) := by
      rw [hzpow_eq, one_div]; exact inv_strictAnti₀ (by positivity) hφ6_lt
    nlinarith
  dsimp only
  refine ⟨hg_neg, ?_, ?_, ?_⟩
  · rw [hexp, habs]; exact hhalf
  · rw [hexp, habs, show (-(2 * (3 : ℤ)) : ℤ) = -6 by norm_num]; linarith
  · rw [hexp, hexp_abs, habs, show (-(2 * (3 : ℤ)) : ℤ) = -6 by norm_num]; exact hgt_prod

/-- Step 2 dropped-$l$ erratum: on $(5, 7, 8, 12)$, omitting $l$ in $|n\tau - m + \mu_2(k)|$
violates the printed upper bound $11.97\,\varphi^{-2l}$. -/
theorem erratum_stepTwo_dropped_l_main :
    IsFibProdJacobsthal 5 7 8 12 ∧
      11.97 * Real.goldenRatio ^ (-(2 * (7 : ℤ))) < |(12 : ℝ) * tau - 8 + muTwo 5| := by
  have hlogφ_pos : 0 < Real.log Real.goldenRatio := Real.log_pos Real.one_lt_goldenRatio
  have hmu : muTwo 5 = -Real.log 3 / Real.log Real.goldenRatio := by
    rw [muTwo_def, show Nat.fib 5 = 5 by decide]
    push_cast
    rw [show (5 : ℝ) / (3 * 5) = (3 : ℝ)⁻¹ by norm_num, Real.log_inv]
  have hval : (6 : ℝ) < (12 : ℝ) * tau - 8 + muTwo 5 := by
    rw [tau_def, hmu]
    have hrew : (12 : ℝ) * (Real.log 2 / Real.log Real.goldenRatio) - 8 +
        -Real.log 3 / Real.log Real.goldenRatio =
        (12 * Real.log 2 - Real.log 3 - 8 * Real.log Real.goldenRatio) /
          Real.log Real.goldenRatio := by
      field_simp [hlogφ_pos.ne']
      ring
    rw [hrew, lt_div_iff₀ hlogφ_pos]
    have hlog3 : Real.log 3 < 1.1 := by linarith [Real.log_three_lt_d9]
    linarith [log_two_gt, log_goldenRatio_lt]
  have hφ6 : (16 : ℝ) < Real.goldenRatio ^ 14 := by
    have hsqrt5 : (2.236 : ℝ) < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    have h2 : (1.6 : ℝ) < Real.goldenRatio := by rw [Real.goldenRatio]; linarith
    have hpow2 : (1.6 : ℝ) ^ 14 < Real.goldenRatio ^ 14 :=
      pow_lt_pow_left₀ h2 (by norm_num) (by decide)
    norm_num at hpow2
    linarith
  have hrhs : 11.97 * Real.goldenRatio ^ (-(2 * (7 : ℤ))) < 1 := by
    rw [show (-(2 * (7 : ℤ)) : ℤ) = -((14 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast,
      mul_inv_lt_iff₀ (by positivity)]
    linarith
  refine ⟨isFibProdJacobsthal_5_7_8_12, ?_⟩
  exact hrhs.trans (by linarith [le_abs_self ((12 : ℝ) * tau - 8 + muTwo 5)])

/-- Step 3 $\Gamma_3 < 0$ erratum: on both $(5, 7, 8, 12)$ and $(1, 1, 4, 3)$, $\Gamma_3 < 0$,
refuting the paper's blanket assumption $0 < \Gamma_3$. -/
theorem erratum_stepThree_gammaThree_main_neg :
    IsFibProdJacobsthal 5 7 8 12 ∧ IsFibProdJacobsthal 1 1 4 3 ∧
      gammaThree 5 7 8 12 < 0 ∧ gammaThree 1 1 4 3 < 0 := by
  have hsqrt_lt : Real.sqrt 5 < 2.2361 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hsqrt_gt : (2.236 : ℝ) < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hφ_gt : (1.618 : ℝ) < Real.goldenRatio := by rw [Real.goldenRatio]; linarith
  have hφ8 : Real.goldenRatio ^ 8 = 21 * Real.goldenRatio + 13 := by
    rw [goldenRatio_pow_eq_fib_mul_add 7, show Nat.fib 8 = 21 by decide,
      show Nat.fib 7 = 13 by decide]
    push_cast
    rfl
  have hφ4 : Real.goldenRatio ^ 4 = 3 * Real.goldenRatio + 2 := by
    rw [goldenRatio_pow_eq_fib_mul_add 3, show Nat.fib 4 = 3 by decide,
      show Nat.fib 3 = 2 by decide]
    push_cast
    rfl
  have hg1 : Real.exp (gammaThree 5 7 8 12) < 1 := by
    rw [gammaThree_def, show Nat.fib 5 = 5 by decide, show Nat.fib 7 = 13 by decide,
      Real.exp_add, Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (by norm_num),
      Real.exp_log Real.goldenRatio_pos, Real.exp_log (by positivity), hφ8]
    push_cast
    have hfrac : (2 : ℝ) ^ 12 / (21 * Real.goldenRatio + 13) * (Real.sqrt 5 / (3 * 5 * 13)) =
        (2 ^ 12 * Real.sqrt 5) / (195 * (21 * Real.goldenRatio + 13)) := by
      rw [div_mul_div_comm, mul_comm (21 * Real.goldenRatio + 13) (3 * 5 * 13)]
      norm_num
    rw [hfrac, div_lt_one (by positivity)]
    nlinarith
  have hg2 : Real.exp (gammaThree 1 1 4 3) < 1 := by
    rw [gammaThree_def, show Nat.fib 1 = 1 by decide, Real.exp_add, Real.exp_sub,
      Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (by norm_num),
      Real.exp_log Real.goldenRatio_pos, Real.exp_log (by positivity), hφ4]
    push_cast
    have hfrac : (2 : ℝ) ^ 3 / (3 * Real.goldenRatio + 2) * (Real.sqrt 5 / (3 * 1 * 1)) =
        (2 ^ 3 * Real.sqrt 5) / (3 * (3 * Real.goldenRatio + 2)) := by
      rw [div_mul_div_comm, mul_comm (3 * Real.goldenRatio + 2) (3 * 1 * 1)]
      norm_num
    rw [hfrac, div_lt_one (by positivity)]
    nlinarith
  refine ⟨isFibProdJacobsthal_5_7_8_12, by decide, ?_, ?_⟩
  · rwa [← Real.exp_lt_one_iff]
  · rwa [← Real.exp_lt_one_iff]

/-- Section 4 Dujella–Pethő sign-reversal erratum: on the solution $(5, 7, 8, 12)$ with
$2 < 5 < 7 < 8$, all three printed lower-bound directions $2k \ge \dots$, $2l \ge \dots$, and
$m \ge \dots \ge 236.073$ fail. -/
theorem erratum_dujellaPetho_reversed_signs :
    IsFibProdJacobsthal 5 7 8 12 ∧ 2 < (5 : ℕ) ∧ (5 : ℕ) < 7 ∧ (7 : ℕ) < 8 ∧
      (2 * 5 : ℝ) < Real.log (33.45 * (q91 : ℝ) / 0.284374) / Real.log Real.goldenRatio ∧
      (2 * 7 : ℝ) < Real.log (11.97 * (q91 : ℝ) / 0.00120395) / Real.log Real.goldenRatio ∧
      (8 : ℝ) < Real.log (3.51 * (q92 : ℝ) / 0.0000751663) / Real.log Real.goldenRatio ∧
      (8 : ℝ) < 236.073 := by
  have hlogφ_pos : 0 < Real.log Real.goldenRatio := Real.log_pos Real.one_lt_goldenRatio
  have hφ_lt2 : Real.goldenRatio < 2 := by
    have hsqrt5 : Real.sqrt 5 < 3 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    rw [Real.goldenRatio]
    linarith
  have hq91_gt : (10 : ℝ) ^ 43 < (q91 : ℝ) := by
    have h : 10 ^ 43 < q91 := by decide
    exact_mod_cast h
  have hq92_gt : (10 : ℝ) ^ 44 < (q92 : ℝ) := by
    have h : 10 ^ 44 < q92 := by decide
    exact_mod_cast h
  have hq1_lt : (q91 : ℝ) < 33.45 * (q91 : ℝ) / 0.284374 := by
    rw [lt_div_iff₀ (by norm_num)]
    linarith
  have hq2_lt : (q91 : ℝ) < 11.97 * (q91 : ℝ) / 0.00120395 := by
    rw [lt_div_iff₀ (by norm_num)]
    linarith
  have hq3_lt : (q92 : ℝ) < 3.51 * (q92 : ℝ) / 0.0000751663 := by
    rw [lt_div_iff₀ (by norm_num)]
    linarith
  have hφ14_lt : Real.goldenRatio ^ 14 < (q91 : ℝ) := by
    have h : Real.goldenRatio ^ 14 < (2 : ℝ) ^ 14 :=
      pow_lt_pow_left₀ hφ_lt2 Real.goldenRatio_pos.le (by decide)
    linarith [show (2 : ℝ) ^ 14 < (10 : ℝ) ^ 43 by norm_num]
  have hstep1 :
      (2 * 5 : ℝ) < Real.log (33.45 * (q91 : ℝ) / 0.284374) / Real.log Real.goldenRatio := by
    rw [lt_div_iff₀ hlogφ_pos,
      show (2 * 5 : ℝ) * Real.log Real.goldenRatio = Real.log (Real.goldenRatio ^ 10) by
        rw [Real.log_pow]; norm_num]
    have hφ10 : Real.goldenRatio ^ 10 < Real.goldenRatio ^ 14 :=
      pow_lt_pow_right₀ Real.one_lt_goldenRatio (by decide)
    exact Real.log_lt_log (by positivity) (by linarith)
  have hstep2 :
      (2 * 7 : ℝ) < Real.log (11.97 * (q91 : ℝ) / 0.00120395) / Real.log Real.goldenRatio := by
    rw [lt_div_iff₀ hlogφ_pos,
      show (2 * 7 : ℝ) * Real.log Real.goldenRatio = Real.log (Real.goldenRatio ^ 14) by
        rw [Real.log_pow]; norm_num]
    exact Real.log_lt_log (by positivity) (by linarith)
  have hstep3 :
      (8 : ℝ) < Real.log (3.51 * (q92 : ℝ) / 0.0000751663) / Real.log Real.goldenRatio := by
    rw [lt_div_iff₀ hlogφ_pos,
      show (8 : ℝ) * Real.log Real.goldenRatio = Real.log (Real.goldenRatio ^ 8) by
        rw [Real.log_pow]; norm_num]
    have hφ8 : Real.goldenRatio ^ 8 < (2 : ℝ) ^ 8 :=
      pow_lt_pow_left₀ hφ_lt2 Real.goldenRatio_pos.le (by decide)
    have harg : (2 : ℝ) ^ 8 < 3.51 * (q92 : ℝ) / 0.0000751663 := by
      have : (2 : ℝ) ^ 8 < (10 : ℝ) ^ 44 := by norm_num
      linarith
    exact Real.log_lt_log (by positivity) (hφ8.trans harg)
  exact ⟨isFibProdJacobsthal_5_7_8_12, by decide, by decide, by decide,
    hstep1, hstep2, hstep3, by norm_num⟩

end Papers.arxiv_2607_20763
