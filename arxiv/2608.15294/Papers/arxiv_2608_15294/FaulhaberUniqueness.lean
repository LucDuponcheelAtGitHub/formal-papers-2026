module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guglielmo Vesco, "Why Is Nicomachus'
   Identity Special?", arXiv:2608.15294 (v2), https://arxiv.org/abs/2608.15294. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_15294.OddTriangular
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.NumberTheory.Bernoulli

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Faulhaber Polynomials and Global Uniqueness of Nicomachus' Identity

This module formalizes Section 4 of Guglielmo Vesco, *"Why Is Nicomachus' Identity Special?"*
(`arXiv:2608.15294v2`), proving that among positive integers $s, r \ge 1$, the power-sum identity
$S_s(N) = S_1(N)^r$ holds for all $N \ge 1$ if and only if $(s, r) = (1, 1)$ (the trivial
identity) or $(s, r) = (3, 2)$ (Nicomachus' identity).

## Main declarations

- `Papers.«arxiv-2608.15294».powerSum`: the $s$-th power sum $S_s(N) = \sum_{k=1}^N k^s$.
- `Papers.«arxiv-2608.15294».powerSum_one_formula` and
  `Papers.«arxiv-2608.15294».powerSum_two_formula`: closed forms $S_1(N) = N(N+1)/2$ and
  $S_2(N) = N(N+1)(2N+1)/6$.
- `Papers.«arxiv-2608.15294».faulhaberPoly`: the Faulhaber polynomial $F_s \in \mathbb{Q}[X]$
  satisfying $F_s(N) = S_s(N)$ for all $N \in \mathbb{N}$.
- `Papers.«arxiv-2608.15294».faulhaberPoly_eval_nat`,
  `Papers.«arxiv-2608.15294».faulhaberPoly_natDegree`, and
  `Papers.«arxiv-2608.15294».faulhaberPoly_leadingCoeff`: evaluation at natural numbers, degree
  $s + 1$, and leading coefficient $1/(s+1)$ of $F_s$.
- `Papers.«arxiv-2608.15294».triangularPolyPow`: the polynomial
  $(X(X+1)/2)^r \in \mathbb{Q}[X]$ representing $S_1(N)^r$, with degree $2r$ and leading
  coefficient $1/2^r$.
- `Papers.«arxiv-2608.15294».two_mul_eq_two_pow_iff`:
  characterization $2r = 2^r \iff r \in \{1, 2\}$ for $r \ge 1$.
- `Papers.«arxiv-2608.15294».faulhaber_powerSum_uniqueness`: global uniqueness theorem showing
  $(\forall N \ge 1,\, S_s(N) = S_1(N)^r) \iff (s, r) = (1, 1) \lor (s, r) = (3, 2)$.

## Source correspondence

- `final_version_arxiv2.tex`, Section 4 (lines 537–631), Equations (4) and (47)–(59).
-/

namespace Papers.arxiv_2608_15294

open Finset Polynomial

public section

/-- The $s$-th power sum $S_s(N) = \sum_{k=1}^{N} k^s$ (Equation (47)). -/
@[expose] def powerSum (s N : ℕ) : ℕ := ∑ k ∈ Icc 1 N, k ^ s

/-- Unfolding lemma for `powerSum`. -/
theorem powerSum_def (s N : ℕ) : powerSum s N = ∑ k ∈ Icc 1 N, k ^ s := rfl

@[simp]
theorem powerSum_zero_right (s : ℕ) : powerSum s 0 = 0 := by
  rw [powerSum_def]
  simp

/-- The first power sum $S_1(N)$ coincides with the $N$-th triangular number $T_N$. -/
theorem powerSum_one_eq_triangular (N : ℕ) : powerSum 1 N = triangular N := by
  rw [powerSum_def, ← sum_Icc_id_eq_triangular]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [pow_one]

/-- Closed-form formula $S_1(N) = N(N+1)/2$ (Equation (48)). -/
theorem powerSum_one_formula (N : ℕ) : powerSum 1 N = N * (N + 1) / 2 := by
  rw [powerSum_one_eq_triangular, triangular_def]

/-- Rational cast of $S_1(N) = N(N+1)/2$ (Equation (48)). -/
theorem powerSum_one_cast_rat (N : ℕ) :
    (powerSum 1 N : ℚ) = (N : ℚ) * ((N : ℚ) + 1) / 2 := by
  have h : 2 * powerSum 1 N = N * (N + 1) := by
    rw [powerSum_one_eq_triangular]
    exact two_mul_triangular N
  have hQ : (2 : ℚ) * (powerSum 1 N : ℚ) = (N : ℚ) * ((N : ℚ) + 1) := by
    exact_mod_cast h
  linarith

private lemma six_mul_powerSum_two (N : ℕ) :
    6 * powerSum 2 N = N * (N + 1) * (2 * N + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hIcc : Icc 1 (N + 1) = insert (N + 1) (Icc 1 N) := by
      ext x
      simp only [mem_Icc, mem_insert]
      omega
    rw [powerSum_def, hIcc, sum_insert (by simp), ← powerSum_def]
    linarith [show 6 * (N + 1) ^ 2 + N * (N + 1) * (2 * N + 1) =
      (N + 1) * (N + 1 + 1) * (2 * (N + 1) + 1) by ring]

/-- Closed-form formula $S_2(N) = N(N+1)(2N+1)/6$ (Equation (49)). -/
theorem powerSum_two_formula (N : ℕ) :
    powerSum 2 N = N * (N + 1) * (2 * N + 1) / 6 := by
  have h := six_mul_powerSum_two N
  omega

/-- Rational cast of $S_2(N) = N(N+1)(2N+1)/6$ (Equation (49)). -/
theorem powerSum_two_cast_rat (N : ℕ) :
    (powerSum 2 N : ℚ) = (N : ℚ) * ((N : ℚ) + 1) * (2 * (N : ℚ) + 1) / 6 := by
  have hQ : (6 : ℚ) * (powerSum 2 N : ℚ) = (N : ℚ) * ((N : ℚ) + 1) * (2 * (N : ℚ) + 1) := by
    exact_mod_cast six_mul_powerSum_two N
  linarith

/-- The Faulhaber polynomial $F_s \in \mathbb{Q}[X]$ whose value at $N \in \mathbb{N}$ is
$S_s(N) = \sum_{k=1}^N k^s$ (Equation (50)). -/
@[expose] noncomputable def faulhaberPoly (s : ℕ) : ℚ[X] :=
  ∑ i ∈ range (s + 1),
    monomial (s + 1 - i) (bernoulli' i * ((s + 1).choose i : ℚ) / (s + 1 : ℚ))

/-- Unfolding lemma for `faulhaberPoly`. -/
theorem faulhaberPoly_def (s : ℕ) :
    faulhaberPoly s =
      ∑ i ∈ range (s + 1),
        monomial (s + 1 - i) (bernoulli' i * ((s + 1).choose i : ℚ) / (s + 1 : ℚ)) :=
  rfl

/-- Evaluating the Faulhaber polynomial $F_s$ at a natural number $N$ yields $S_s(N)$
(Equation (50)). -/
theorem faulhaberPoly_eval_nat (s N : ℕ) :
    (faulhaberPoly s).eval (N : ℚ) = (powerSum s N : ℚ) := by
  have hsum :
      (faulhaberPoly s).eval (N : ℚ) = ∑ k ∈ Ico 1 (N + 1), (k : ℚ) ^ s := by
    rw [faulhaberPoly_def, sum_Ico_pow N s]
    change evalRingHom (N : ℚ) _ = _
    rw [map_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    change (monomial (s + 1 - i) _).eval (N : ℚ) = _
    rw [eval_monomial]
    ring
  have hIco : Ico 1 (N + 1) = Icc 1 N := by
    ext x
    simp only [mem_Ico, mem_Icc]
    omega
  rw [hsum, hIco, powerSum_def, Nat.cast_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [Nat.cast_pow]

private lemma faulhaberPoly_split (s : ℕ) :
    faulhaberPoly s =
      monomial (s + 1) (1 / ((s + 1 : ℕ) : ℚ)) +
        ∑ i ∈ range s,
          monomial (s - i)
            (bernoulli' (i + 1) * ((s + 1).choose (i + 1) : ℚ) / (s + 1 : ℚ)) := by
  rw [faulhaberPoly_def, Finset.sum_range_succ']
  have h0 :
      monomial (s + 1 - 0) (bernoulli' 0 * ((s + 1).choose 0 : ℚ) / (s + 1 : ℚ)) =
        monomial (s + 1) (1 / ((s + 1 : ℕ) : ℚ)) := by
    simp [bernoulli'_zero]
  rw [add_comm, h0]
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  simp [Nat.succ_sub_succ]

/-- The Faulhaber polynomial $F_s$ has degree $s + 1$ (Equation (50)). -/
theorem faulhaberPoly_natDegree (s : ℕ) : (faulhaberPoly s).natDegree = s + 1 := by
  rw [faulhaberPoly_split]
  have hne : (1 / ((s + 1 : ℕ) : ℚ)) ≠ 0 := by positivity
  have hdeg0 : (monomial (s + 1) (1 / ((s + 1 : ℕ) : ℚ))).natDegree = s + 1 :=
    natDegree_monomial_eq (s + 1) hne
  have hdeg_tail :
      (∑ i ∈ range s,
        monomial (s - i)
          (bernoulli' (i + 1) * ((s + 1).choose (i + 1) : ℚ) / (s + 1 : ℚ))).natDegree <
        (monomial (s + 1) (1 / ((s + 1 : ℕ) : ℚ))).natDegree := by
    rw [hdeg0]
    refine Nat.lt_succ_of_le (natDegree_sum_le_of_forall_le (s := range s) _ fun i _ ↦ ?_)
    exact le_trans (natDegree_monomial_le _) (Nat.sub_le s i)
  rw [natDegree_add_eq_left_of_natDegree_lt hdeg_tail, hdeg0]

/-- The Faulhaber polynomial $F_s$ has leading coefficient $1/(s+1)$ (Equation (50)). -/
theorem faulhaberPoly_leadingCoeff (s : ℕ) :
    (faulhaberPoly s).leadingCoeff = 1 / ((s + 1 : ℕ) : ℚ) := by
  rw [leadingCoeff, faulhaberPoly_natDegree, faulhaberPoly_split, coeff_add, coeff_monomial_same]
  have hzero :
      (∑ i ∈ range s,
        monomial (s - i)
          (bernoulli' (i + 1) * ((s + 1).choose (i + 1) : ℚ) / (s + 1 : ℚ))).coeff (s + 1) =
        0 := by
    refine Finset.sum_induction _ (fun p : ℚ[X] ↦ p.coeff (s + 1) = 0)
      (fun a b ha hb ↦ by rw [coeff_add, ha, hb, add_zero]) (coeff_zero (s + 1)) fun i _ ↦ ?_
    rw [coeff_monomial, Finsupp.single_apply, ite_eq_right (by omega)]
  rw [hzero, add_zero]

/-- The polynomial $(X(X+1)/2)^r \in \mathbb{Q}[X]$ representing $S_1(N)^r$ (Equation (52)). -/
@[expose] noncomputable def triangularPolyPow (r : ℕ) : ℚ[X] :=
  (C (1 / 2 : ℚ) * X * (X + 1)) ^ r

/-- Unfolding lemma for `triangularPolyPow`. -/
theorem triangularPolyPow_def (r : ℕ) :
    triangularPolyPow r = (C (1 / 2 : ℚ) * X * (X + 1)) ^ r :=
  rfl

private lemma triangularPoly_eq_monomials :
    (C (1 / 2 : ℚ) * X * (X + 1) : ℚ[X]) =
      monomial 2 (1 / 2 : ℚ) + monomial 1 (1 / 2 : ℚ) := by
  calc
    (C (1 / 2 : ℚ) * X * (X + 1) : ℚ[X]) =
        C (1 / 2 : ℚ) * X ^ 2 + C (1 / 2 : ℚ) * X := by ring
    _ = monomial 2 (1 / 2 : ℚ) + monomial 1 (1 / 2 : ℚ) := by
        rw [C_mul_X_pow_eq_monomial, C_mul_X_eq_monomial]

private lemma triangularPoly_natDegree :
    (C (1 / 2 : ℚ) * X * (X + 1) : ℚ[X]).natDegree = 2 := by
  rw [triangularPoly_eq_monomials]
  have h1 : (monomial 1 (1 / 2 : ℚ)).natDegree < (monomial 2 (1 / 2 : ℚ)).natDegree := by
    rw [natDegree_monomial_eq 1 (by norm_num), natDegree_monomial_eq 2 (by norm_num)]
    omega
  rw [natDegree_add_eq_left_of_natDegree_lt h1, natDegree_monomial_eq 2 (by norm_num)]

private lemma triangularPoly_leadingCoeff :
    (C (1 / 2 : ℚ) * X * (X + 1) : ℚ[X]).leadingCoeff = 1 / 2 := by
  rw [leadingCoeff, triangularPoly_natDegree, triangularPoly_eq_monomials]
  simp [coeff_monomial]

/-- Evaluating `triangularPolyPow r` at $N \in \mathbb{N}$ yields $S_1(N)^r$ (Equation (52)). -/
theorem triangularPolyPow_eval_nat (r N : ℕ) :
    (triangularPolyPow r).eval (N : ℚ) = (powerSum 1 N : ℚ) ^ r := by
  rw [triangularPolyPow_def, eval_pow, eval_mul, eval_mul, eval_C, eval_X, eval_add, eval_X,
    eval_one, powerSum_one_cast_rat]
  ring

/-- The polynomial $(X(X+1)/2)^r$ has degree $2r$ (Equation (52)). -/
theorem triangularPolyPow_natDegree (r : ℕ) : (triangularPolyPow r).natDegree = 2 * r := by
  rw [triangularPolyPow_def, Polynomial.natDegree_pow, triangularPoly_natDegree, mul_comm]

/-- The polynomial $(X(X+1)/2)^r$ has leading coefficient $1/2^r$ (Equation (52)). -/
theorem triangularPolyPow_leadingCoeff (r : ℕ) :
    (triangularPolyPow r).leadingCoeff = 1 / (2 : ℚ) ^ r := by
  rw [triangularPolyPow_def, Polynomial.leadingCoeff_pow, triangularPoly_leadingCoeff, one_div,
    inv_pow, ← one_div]

/-- Strict inequality $2r < 2^r$ for every integer $r \ge 3$. -/
theorem two_mul_lt_two_pow {r : ℕ} (hr : 3 ≤ r) : 2 * r < 2 ^ r := by
  induction r, hr using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hpow : 2 ≤ 2 ^ k := by
      have h3 : (2 : ℕ) ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
      omega
    calc
      2 * (k + 1) = 2 * k + 2 := by ring
      _ < 2 ^ k + 2 ^ k := by omega
      _ = 2 ^ (k + 1) := by ring

/-- Among positive integers $r \ge 1$, the equation $2r = 2^r$ holds if and only if $r = 1$ or
$r = 2$ (Equation (56)). -/
theorem two_mul_eq_two_pow_iff {r : ℕ} (hr : 1 ≤ r) : 2 * r = 2 ^ r ↔ r = 1 ∨ r = 2 := by
  constructor
  · intro heq
    by_cases h3 : 3 ≤ r
    · exact absurd heq (Nat.ne_of_lt (two_mul_lt_two_pow h3))
    · omega
  · rintro (rfl | rfl) <;> norm_num

/-- **Global uniqueness of Nicomachus' identity** (Equations (4) and (51)–(59)): for positive
integers $s, r \ge 1$, the power-sum identity $S_s(N) = S_1(N)^r$ holds for every $N \ge 1$ if
and only if $(s, r) = (1, 1)$ (the trivial identity $S_1(N) = S_1(N)$) or $(s, r) = (3, 2)$
(Nicomachus' identity $S_3(N) = S_1(N)^2$). -/
theorem faulhaber_powerSum_uniqueness {s r : ℕ} (hs : 1 ≤ s) (hr : 1 ≤ r) :
    (∀ N : ℕ, 1 ≤ N → powerSum s N = (powerSum 1 N) ^ r) ↔
      (s = 1 ∧ r = 1) ∨ (s = 3 ∧ r = 2) := by
  constructor
  · intro h
    have heval :
        ∀ N : ℕ, (faulhaberPoly s).eval ((N + 1 : ℕ) : ℚ) =
          (triangularPolyPow r).eval ((N + 1 : ℕ) : ℚ) := by
      intro N
      rw [faulhaberPoly_eval_nat, triangularPolyPow_eval_nat, h (N + 1) (by omega), Nat.cast_pow]
    have hinf :
        Set.Infinite { x : ℚ | (faulhaberPoly s).eval x = (triangularPolyPow r).eval x } := by
      refine Set.infinite_of_injective_forall_mem
        (f := fun N : ℕ ↦ ((N + 1 : ℕ) : ℚ)) ?_ fun N ↦ heval N
      intro a b hab
      have hNat : a + 1 = b + 1 := Nat.cast_injective hab
      omega
    have hpoly : faulhaberPoly s = triangularPolyPow r :=
      Polynomial.eq_of_infinite_eval_eq (faulhaberPoly s) (triangularPolyPow r) hinf
    have hdeg : s + 1 = 2 * r := by
      have h := congrArg Polynomial.natDegree hpoly
      rwa [faulhaberPoly_natDegree, triangularPolyPow_natDegree] at h
    have hlc : (1 : ℚ) / ((s + 1 : ℕ) : ℚ) = 1 / (2 : ℚ) ^ r := by
      have h := congrArg Polynomial.leadingCoeff hpoly
      rwa [faulhaberPoly_leadingCoeff, triangularPolyPow_leadingCoeff] at h
    have hpow : s + 1 = 2 ^ r := by
      rw [one_div, one_div, inv_inj] at hlc
      exact Nat.cast_injective (by exact_mod_cast hlc)
    have h2r : 2 * r = 2 ^ r := by omega
    rcases (two_mul_eq_two_pow_iff hr).mp h2r with rfl | rfl
    · left
      omega
    · right
      omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) N _
    · rw [pow_one]
    · rw [powerSum_def, powerSum_def]
      simpa only [pow_one] using nicomachus_identity N

end

end Papers.arxiv_2608_15294
