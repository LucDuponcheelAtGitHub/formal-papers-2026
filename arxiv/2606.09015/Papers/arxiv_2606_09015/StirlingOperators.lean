module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae San Kim, "Degenerate
   generalized Stirling operators of the first kind arising from generalized Heisenberg
   algebra", arXiv:2606.09015, https://arxiv.org/abs/2606.09015v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_09015.Defs
public import Papers.arxiv_2606_09015.PolyBasis
public import Papers.arxiv_2606_09015.GenHeisenberg
public import PaperLib.Combinatorics.Enumerative.DegenerateBell

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Degenerate Generalized Stirling Operators of the First and Second Kinds

Non-circular universal polynomial definitions of the degenerate generalized Stirling operators of
the first kind $S_{f,\lambda}(n, k, X)$ and second kind
$\genfrac{\{}{\}}{0pt}{}{n}{k}_{f,\lambda}(X)$ via monic basis decomposition, triangular
recurrences, operational shift and commutation laws, degenerate boson normal-ordering expansions,
bidirectional orthogonality relations, and classical Heisenberg specializations.

## Main declarations

- `degUnivPochhammer`, `quantumUnivPochhammer`, `degGenStirlingFirstPoly`,
  `degGenStirlingSecondPoly`: universal coefficient polynomials over
  $\mathbb{Z}[\lambda, q_0, q_1, \dots]$ via `monicBasisDecomp`.
- `degGenStirlingFirst`, `degGenStirlingSecond`: degenerate generalized Stirling operators of the
  first kind $S_{f,\lambda}(n, k, X)$ and second kind $\genfrac{\{}{\}}{0pt}{}{n}{k}_{f,\lambda}(X)$
  defined via `orderedEval`, together with boundary values, diagonal normalization, and triangular
  recurrences (`theorem_3_2`, `theorem_3_2_zero`).
- `a_pow_mul_degGenStirlingFirst`, `degGenStirlingFirst_mul_aDag_pow`,
  `commute_degGenStirlingFirst_numberOp`, `commute_degGenStirlingSecond_numberOp`,
  `commute_degGenStirlingFirst_quantumOpSecond`, `commute_degGenStirlingSecond_quantumOpSecond`:
  shift and commutation laws.
- `normalOrder_eq_sum_degGenStirlingFirst`, `degFallingFactorial_numberOp_eq_sum`: inverse and
  direct degenerate boson normal-ordering expansions.
- `theorem_3_3_range_left`, `theorem_3_3_range_right`, `theorem_3_3_left`, `theorem_3_3_right`:
  bidirectional orthogonality relations.
- `quantumOpSecond_addRight_one`, `degGenStirlingSecond_addRight_one`,
  `degGenStirlingSecond_addRight_one_zero`, `descPochhammer_eq_sum_degGenStirlingFirst`,
  `eval_descPochhammer_eq_sum_degGenStirlingFirst`, `degGenStirlingFirst_addRight_one_zero`:
  classical Heisenberg specializations at $f(x) = x + 1$.

## Source correspondence

Compiled source `TK_Kim_151.tex` (Section 2, compiled Eq. (16), line 207, and
Section 3, Theorems 3.2--3.3, compiled Eqs. (19)--(27), lines 242--315, plus Eq. (2)
specialization at line 127):

- Normal-ordering expansions compiled Eqs. (16) and (19): `degFallingFactorial_numberOp_eq_sum`,
  `normalOrder_eq_sum_degGenStirlingFirst`.
- Shift and commutation identities compiled Eqs. (20)--(21): `a_pow_mul_degGenStirlingFirst`,
  `degGenStirlingFirst_mul_aDag_pow`, `commute_degGenStirlingFirst_numberOp`.
- Triangular recurrence Theorem 3.2 (lines 292--297): `theorem_3_2`, `theorem_3_2_zero`.
- Orthogonality relations Theorem 3.3 / compiled Eqs. (26)--(27) (lines 299--315):
  `theorem_3_3_left`, `theorem_3_3_right`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for Theorem 3.4.
-/

public section

namespace Papers.arxiv_2606_09015

open Finset

/-! ### Universal coefficient polynomials via monic basis decomposition -/

section UniversalPolynomials

/-- Universal degenerate falling Pochhammer polynomial
$(X)_{n, \lambda} \in \mathbb{Z}[\lambda, q_0, q_1, \dots][X]$ with `none` representing
$\lambda$. -/
noncomputable def degUnivPochhammer (n : ℕ) : Polynomial (MvPolynomial (Option ℕ) ℤ) :=
  degenerateDescPochhammer (MvPolynomial (Option ℕ) ℤ) (MvPolynomial.X none) n

/-- Unfolding identity for `degUnivPochhammer`. -/
theorem degUnivPochhammer_def (n : ℕ) :
    degUnivPochhammer n =
      degenerateDescPochhammer (MvPolynomial (Option ℕ) ℤ) (MvPolynomial.X none) n := by rfl

/-- Base value of `degUnivPochhammer` at index zero. -/
@[simp] theorem degUnivPochhammer_zero : degUnivPochhammer 0 = 1 := by
  simp [degUnivPochhammer_def]

/-- Successor recurrence for `degUnivPochhammer`. -/
theorem degUnivPochhammer_succ (n : ℕ) :
    degUnivPochhammer (n + 1) =
      degUnivPochhammer n *
        (Polynomial.X -
          Polynomial.C ((n : MvPolynomial (Option ℕ) ℤ) * MvPolynomial.X none)) :=
  degenerateDescPochhammer_succ (MvPolynomial.X none) n

/-- Every `degUnivPochhammer k` is monic of degree `k`. -/
theorem degUnivPochhammer_monic_natDegree (k : ℕ) :
    (degUnivPochhammer k).Monic ∧ (degUnivPochhammer k).natDegree = k :=
  ⟨monic_degenerateDescPochhammer (MvPolynomial.X none) k,
    natDegree_degenerateDescPochhammer (MvPolynomial.X none) k⟩

/-- Universal quantum falling Pochhammer polynomial
$\prod_{j=0}^{n-1} (X - q_j) \in \mathbb{Z}[\lambda, q_0, q_1, \dots][X]$ with `some j`
representing $(j)_f[H]$. -/
noncomputable def quantumUnivPochhammer (n : ℕ) :
    Polynomial (MvPolynomial (Option ℕ) ℤ) :=
  ∏ j ∈ Finset.range n, (Polynomial.X - Polynomial.C (MvPolynomial.X (some j)))

/-- Unfolding identity for `quantumUnivPochhammer`. -/
theorem quantumUnivPochhammer_def (n : ℕ) :
    quantumUnivPochhammer n =
      ∏ j ∈ Finset.range n, (Polynomial.X - Polynomial.C (MvPolynomial.X (some j))) := by rfl

/-- Base value of `quantumUnivPochhammer` at index zero. -/
@[simp] theorem quantumUnivPochhammer_zero : quantumUnivPochhammer 0 = 1 := by
  simp [quantumUnivPochhammer_def]

/-- Successor recurrence for `quantumUnivPochhammer`. -/
theorem quantumUnivPochhammer_succ (n : ℕ) :
    quantumUnivPochhammer (n + 1) =
      quantumUnivPochhammer n * (Polynomial.X - Polynomial.C (MvPolynomial.X (some n))) := by
  simp [quantumUnivPochhammer_def, Finset.prod_range_succ]

/-- Every `quantumUnivPochhammer k` is monic of degree `k`. -/
theorem quantumUnivPochhammer_monic_natDegree (k : ℕ) :
    (quantumUnivPochhammer k).Monic ∧ (quantumUnivPochhammer k).natDegree = k := by
  have hm : ∀ m : ℕ, (quantumUnivPochhammer m).Monic := fun m ↦
    Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
  refine ⟨hm k, ?_⟩
  induction k with
  | zero => simp
  | succ k ih =>
    rw [quantumUnivPochhammer_succ, (hm k).natDegree_mul (Polynomial.monic_X_sub_C _), ih,
      Polynomial.natDegree_X_sub_C]

/-- Universal coefficient polynomial for the degenerate generalized Stirling operator of the first
kind, defined as the coordinate of `quantumUnivPochhammer n` in the basis `degUnivPochhammer`. -/
noncomputable def degGenStirlingFirstPoly (n k : ℕ) : MvPolynomial (Option ℕ) ℤ :=
  @monicBasisDecomp (MvPolynomial (Option ℕ) ℤ) _ (Classical.decEq _) degUnivPochhammer
    degUnivPochhammer_monic_natDegree (quantumUnivPochhammer n) k

/-- Unfolding identity for `degGenStirlingFirstPoly`. -/
theorem degGenStirlingFirstPoly_def (n k : ℕ) :
    degGenStirlingFirstPoly n k =
      @monicBasisDecomp (MvPolynomial (Option ℕ) ℤ) _ (Classical.decEq _) degUnivPochhammer
        degUnivPochhammer_monic_natDegree (quantumUnivPochhammer n) k := by rfl

/-- Universal coefficient polynomial for the degenerate generalized Stirling operator of the second
kind, defined as the coordinate of `degUnivPochhammer n` in the basis `quantumUnivPochhammer`. -/
noncomputable def degGenStirlingSecondPoly (n k : ℕ) : MvPolynomial (Option ℕ) ℤ :=
  @monicBasisDecomp (MvPolynomial (Option ℕ) ℤ) _ (Classical.decEq _) quantumUnivPochhammer
    quantumUnivPochhammer_monic_natDegree (degUnivPochhammer n) k

/-- Unfolding identity for `degGenStirlingSecondPoly`. -/
theorem degGenStirlingSecondPoly_def (n k : ℕ) :
    degGenStirlingSecondPoly n k =
      @monicBasisDecomp (MvPolynomial (Option ℕ) ℤ) _ (Classical.decEq _) quantumUnivPochhammer
        quantumUnivPochhammer_monic_natDegree (degUnivPochhammer n) k := by rfl

/-- Universal polynomial expansion of `quantumUnivPochhammer n` in the `degUnivPochhammer`
basis. -/
theorem degGenStirlingFirstPoly_sum (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        Polynomial.C (degGenStirlingFirstPoly n k) * degUnivPochhammer k =
      quantumUnivPochhammer n := by
  have h := @monicBasisDecomp_sum (MvPolynomial (Option ℕ) ℤ) _ (Classical.decEq _)
    degUnivPochhammer degUnivPochhammer_monic_natDegree (quantumUnivPochhammer n)
  rw [(quantumUnivPochhammer_monic_natDegree n).2] at h; exact h

/-- Universal polynomial expansion of `degUnivPochhammer n` in the `quantumUnivPochhammer`
basis. -/
theorem degGenStirlingSecondPoly_sum (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        Polynomial.C (degGenStirlingSecondPoly n k) * quantumUnivPochhammer k =
      degUnivPochhammer n := by
  have h := @monicBasisDecomp_sum (MvPolynomial (Option ℕ) ℤ) _ (Classical.decEq _)
    quantumUnivPochhammer quantumUnivPochhammer_monic_natDegree (degUnivPochhammer n)
  rw [(degUnivPochhammer_monic_natDegree n).2] at h; exact h

private lemma monicBasisDecomp_orthog {B : Type*} [CommRing B] [DecidableEq B]
    (e₁ e₂ : ℕ → Polynomial B)
    (he₁ : ∀ k, (e₁ k).Monic ∧ (e₁ k).natDegree = k)
    (he₂ : ∀ k, (e₂ k).Monic ∧ (e₂ k).natDegree = k) (n j : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        monicBasisDecomp e₁ he₁ (e₂ n) k * monicBasisDecomp e₂ he₂ (e₁ k) j =
      if n = j then 1 else 0 := by
  by_cases hnj : n < j
  · have hzero : ∀ k ∈ Finset.range (n + 1), monicBasisDecomp e₂ he₂ (e₁ k) j = 0 := fun k hk ↦ by
      refine monicBasisDecomp_eq_zero_of_lt e₂ he₂ ?_
      rw [(he₁ k).2]; exact lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hnj
    rw [ite_eq_right_iff.mpr fun h ↦ (hnj.ne h).elim]
    exact Finset.sum_eq_zero fun k hk ↦ by rw [hzero k hk, mul_zero]
  · have hjn : j < n + 1 := by omega
    have hcomp : ∑ m ∈ Finset.range (n + 1),
        Polynomial.C (∑ k ∈ Finset.range (n + 1),
          monicBasisDecomp e₁ he₁ (e₂ n) k * monicBasisDecomp e₂ he₂ (e₁ k) m) * e₂ m = e₂ n := by
      have hexp1 : ∑ k ∈ Finset.range (n + 1),
            Polynomial.C (monicBasisDecomp e₁ he₁ (e₂ n) k) * e₁ k = e₂ n := by
        have h := monicBasisDecomp_sum e₁ he₁ (e₂ n); rw [(he₂ n).2] at h; exact h
      have hexp2 : ∀ k ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (n + 1),
            Polynomial.C (monicBasisDecomp e₂ he₂ (e₁ k) m) * e₂ m = e₁ k := fun k hk ↦ by
        have hsub : Finset.range ((e₁ k).natDegree + 1) ⊆ Finset.range (n + 1) := by
          rw [(he₁ k).2]; exact Finset.range_mono (Nat.succ_le_of_lt (Finset.mem_range.mp hk))
        refine (Finset.sum_subset hsub fun m _ hm ↦ ?_).symm.trans (monicBasisDecomp_sum e₂ he₂ _)
        have hlt : (e₁ k).natDegree < m := by simp only [Finset.mem_range, not_lt] at hm; omega
        rw [monicBasisDecomp_eq_zero_of_lt e₂ he₂ hlt, map_zero, zero_mul]
      calc ∑ m ∈ Finset.range (n + 1),
            Polynomial.C (∑ k ∈ Finset.range (n + 1),
              monicBasisDecomp e₁ he₁ (e₂ n) k * monicBasisDecomp e₂ he₂ (e₁ k) m) * e₂ m
          = ∑ m ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
              Polynomial.C (monicBasisDecomp e₁ he₁ (e₂ n) k) *
                (Polynomial.C (monicBasisDecomp e₂ he₂ (e₁ k) m) * e₂ m) :=
            Finset.sum_congr rfl fun m _ ↦ by
              rw [map_sum, Finset.sum_mul]
              exact Finset.sum_congr rfl fun k _ ↦ by rw [map_mul, mul_assoc]
        _ = ∑ k ∈ Finset.range (n + 1), Polynomial.C (monicBasisDecomp e₁ he₁ (e₂ n) k) *
              ∑ m ∈ Finset.range (n + 1),
                Polynomial.C (monicBasisDecomp e₂ he₂ (e₁ k) m) * e₂ m := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
        _ = ∑ k ∈ Finset.range (n + 1), Polynomial.C (monicBasisDecomp e₁ he₁ (e₂ n) k) * e₁ k :=
            Finset.sum_congr rfl fun k hk ↦ congrArg _ (hexp2 k hk)
        _ = e₂ n := hexp1
    have htriv : ∑ m ∈ Finset.range (n + 1),
        Polynomial.C (if n = m then (1 : B) else 0) * e₂ m = e₂ n := by
      rw [Finset.sum_eq_single n]
      · simp
      · intro m _ hmn; simp [hmn.symm]
      · intro hnot; exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_self n))).elim
    exact ((monicBasisDecomp_eq_of_sum e₂ he₂ hcomp).1 j hjn).symm.trans
      ((monicBasisDecomp_eq_of_sum e₂ he₂ htriv).1 j hjn)

private def HasVarBound (P : ℕ → Prop) (p : MvPolynomial (Option ℕ) ℤ) : Prop :=
  ∀ m ∈ p.support, ∀ l : ℕ, m (some l) ≠ 0 → P l

private lemma hasVarBound_zero (P : ℕ → Prop) : HasVarBound P 0 := fun _ hm ↦ by simp at hm

private lemma hasVarBound_C (P : ℕ → Prop) (z : ℤ) : HasVarBound P (MvPolynomial.C z) := by
  intro m hm l hl; rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at hm
  split_ifs at hm with hm0
  · subst hm0; simp at hl
  · exact (hm rfl).elim

private lemma hasVarBound_one (P : ℕ → Prop) : HasVarBound P 1 := by
  simpa only [map_one] using hasVarBound_C P 1

private lemma hasVarBound_X_none (P : ℕ → Prop) : HasVarBound P (MvPolynomial.X none) := by
  intro m hm l hl; rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X] at hm
  split_ifs at hm with hm0
  · subst hm0; simp at hl
  · exact (hm rfl).elim

private lemma hasVarBound_X_some {P : ℕ → Prop} {k : ℕ} (hk : P k) :
    HasVarBound P (MvPolynomial.X (some k)) := by
  intro m hm l hl; rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X] at hm
  split_ifs at hm with hm0
  · subst hm0
    simp only [Finsupp.single_apply, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
      not_not] at hl
    exact (Option.some.inj hl) ▸ hk
  · exact (hm rfl).elim

private lemma hasVarBound_add {P : ℕ → Prop} {p q : MvPolynomial (Option ℕ) ℤ}
    (hp : HasVarBound P p) (hq : HasVarBound P q) : HasVarBound P (p + q) := fun m hm l hl ↦
  (Finset.mem_union.mp (MvPolynomial.support_add hm)).elim (fun h ↦ hp m h l hl)
    (fun h ↦ hq m h l hl)

private lemma hasVarBound_neg {P : ℕ → Prop} {p : MvPolynomial (Option ℕ) ℤ}
    (hp : HasVarBound P p) : HasVarBound P (-p) := fun m hm l hl ↦ by
  refine hp m (MvPolynomial.mem_support_iff.mpr fun hc0 ↦ MvPolynomial.mem_support_iff.mp hm ?_) l
    hl
  have hsum : (p + -p).coeff m = 0 := by simp
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hc0, zero_add] at hsum; exact hsum

private lemma hasVarBound_sub {P : ℕ → Prop} {p q : MvPolynomial (Option ℕ) ℤ}
    (hp : HasVarBound P p) (hq : HasVarBound P q) : HasVarBound P (p - q) :=
  sub_eq_add_neg p q ▸ hasVarBound_add hp (hasVarBound_neg hq)

private lemma hasVarBound_mul {P : ℕ → Prop} {p q : MvPolynomial (Option ℕ) ℤ}
    (hp : HasVarBound P p) (hq : HasVarBound P q) : HasVarBound P (p * q) := by
  intro m hm l hl; rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at hm
  obtain ⟨x, hx, hxne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  rw [← (Finset.mem_antidiagonal.mp hx), Finsupp.add_apply] at hl
  by_cases h1 : x.1 (some l) = 0
  · rw [h1, zero_add] at hl
    exact hq x.2 (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hxne)) l hl
  · exact hp x.1 (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hxne)) l h1

private lemma hasVarBound_mono {P Q : ℕ → Prop} (hPQ : ∀ l, P l → Q l)
    {p : MvPolynomial (Option ℕ) ℤ} (hp : HasVarBound P p) : HasVarBound Q p :=
  fun m hm l hl ↦ hPQ l (hp m hm l hl)

private noncomputable def polyRecAux (α β : ℕ → MvPolynomial (Option ℕ) ℤ) :
    ℕ → ℕ → MvPolynomial (Option ℕ) ℤ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, 0 => (β 0 - α n) * polyRecAux α β n 0
  | n + 1, k + 1 => polyRecAux α β n k + (β (k + 1) - α n) * polyRecAux α β n (k + 1)

private lemma polyRecAux_eq_zero_of_lt (α β : ℕ → MvPolynomial (Option ℕ) ℤ) :
    ∀ {n k : ℕ}, n < k → polyRecAux α β n k = 0
  | 0, 0, h => (Nat.lt_irrefl 0 h).elim
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => (Nat.not_lt_zero _ h).elim
  | n + 1, k + 1, h => by
    simp [polyRecAux, polyRecAux_eq_zero_of_lt α β (Nat.lt_of_succ_lt_succ h),
      polyRecAux_eq_zero_of_lt α β (Nat.lt_of_succ_lt h)]

private lemma poly_sum_polyRecAux {e : ℕ → Polynomial (MvPolynomial (Option ℕ) ℤ)}
    {α β : ℕ → MvPolynomial (Option ℕ) ℤ} {q : ℕ → Polynomial (MvPolynomial (Option ℕ) ℤ)}
    (he0 : e 0 = 1) (hq0 : q 0 = 1)
    (he_succ : ∀ k, e (k + 1) = e k * (Polynomial.X - Polynomial.C (β k)))
    (hq_succ : ∀ n, q (n + 1) = q n * (Polynomial.X - Polynomial.C (α n))) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), Polynomial.C (polyRecAux α β n k) * e k = q n := by
  induction n with
  | zero => simp [polyRecAux, he0, hq0]
  | succ n ih =>
    let c := polyRecAux α β n
    have hstep : ∀ k : ℕ, Polynomial.C (c k) * e k * (Polynomial.X - Polynomial.C (α n)) =
        Polynomial.C (c k) * e (k + 1) + Polynomial.C ((β k - α n) * c k) * e k := fun k ↦ by
      have hX : Polynomial.X - Polynomial.C (α n) =
          (Polynomial.X - Polynomial.C (β k)) + Polynomial.C (β k - α n) := by rw [map_sub]; ring
      calc Polynomial.C (c k) * e k * (Polynomial.X - Polynomial.C (α n))
          = Polynomial.C (c k) * (e k * (Polynomial.X - Polynomial.C (β k))) +
              (Polynomial.C (c k) * Polynomial.C (β k - α n)) * e k := by rw [hX]; ring
        _ = Polynomial.C (c k) * e (k + 1) + Polynomial.C ((β k - α n) * c k) * e k := by
              rw [← he_succ k, ← map_mul, mul_comm (c k)]
    have hshift : ∑ k ∈ Finset.range (n + 1), Polynomial.C ((β k - α n) * c k) * e k =
        (∑ k ∈ Finset.range (n + 1), Polynomial.C ((β (k + 1) - α n) * c (k + 1)) * e (k + 1)) +
          Polynomial.C ((β 0 - α n) * c 0) * e 0 := by
      have htop : Polynomial.C ((β (n + 1) - α n) * c (n + 1)) * e (n + 1) = 0 := by
        simp [c, polyRecAux_eq_zero_of_lt α β (Nat.lt_succ_self n)]
      rw [← add_zero (∑ k ∈ Finset.range (n + 1), _), ← htop,
        ← Finset.sum_range_succ (fun k ↦ Polynomial.C ((β k - α n) * c k) * e k) (n + 1),
        Finset.sum_range_succ']
    rw [hq_succ, ← ih, Finset.sum_mul, Finset.sum_congr rfl fun k _ ↦ hstep k,
      Finset.sum_add_distrib, hshift,
      Finset.sum_range_succ' (fun k ↦ Polynomial.C (polyRecAux α β (n + 1) k) * e k) (n + 1),
      ← add_assoc, ← Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ ↦ ?_) rfl
    simp only [polyRecAux, map_add, add_mul, c]

private noncomputable def firstAlpha (n : ℕ) : MvPolynomial (Option ℕ) ℤ :=
  MvPolynomial.X (some n)

private noncomputable def degBeta (k : ℕ) : MvPolynomial (Option ℕ) ℤ :=
  (k : MvPolynomial (Option ℕ) ℤ) * MvPolynomial.X none

private lemma degGenStirlingFirstPoly_eq_polyRecAux (n k : ℕ) :
    degGenStirlingFirstPoly n k = polyRecAux firstAlpha degBeta n k := by
  have hsum := poly_sum_polyRecAux degUnivPochhammer_zero quantumUnivPochhammer_zero
    degUnivPochhammer_succ quantumUnivPochhammer_succ n
  have h := @monicBasisDecomp_eq_of_sum (MvPolynomial (Option ℕ) ℤ) _ (Classical.decEq _)
    degUnivPochhammer degUnivPochhammer_monic_natDegree (n + 1) (polyRecAux firstAlpha degBeta n)
    (quantumUnivPochhammer n) hsum
  by_cases hkn : k < n + 1
  · exact h.1 k hkn
  · rw [degGenStirlingFirstPoly_def, h.2 k (by omega),
      polyRecAux_eq_zero_of_lt _ _ (by omega)]

private lemma degGenStirlingSecondPoly_eq_polyRecAux (n k : ℕ) :
    degGenStirlingSecondPoly n k = polyRecAux degBeta firstAlpha n k := by
  have hsum := poly_sum_polyRecAux quantumUnivPochhammer_zero degUnivPochhammer_zero
    quantumUnivPochhammer_succ degUnivPochhammer_succ n
  have h := @monicBasisDecomp_eq_of_sum (MvPolynomial (Option ℕ) ℤ) _ (Classical.decEq _)
    quantumUnivPochhammer quantumUnivPochhammer_monic_natDegree (n + 1)
    (polyRecAux degBeta firstAlpha n) (degUnivPochhammer n) hsum
  by_cases hkn : k < n + 1
  · exact h.1 k hkn
  · rw [degGenStirlingSecondPoly_def, h.2 k (by omega),
      polyRecAux_eq_zero_of_lt _ _ (by omega)]

private lemma hasVarBound_degBeta (P : ℕ → Prop) (k : ℕ) : HasVarBound P (degBeta k) := by
  have h : degBeta k = MvPolynomial.C (k : ℤ) * MvPolynomial.X none := by simp [degBeta]
  rw [h]; exact hasVarBound_mul (hasVarBound_C P (k : ℤ)) (hasVarBound_X_none P)

private lemma polyRecAux_first_varBound :
    ∀ n k : ℕ, HasVarBound (· < n) (polyRecAux firstAlpha degBeta n k)
  | 0, 0 => hasVarBound_one _
  | 0, _ + 1 => hasVarBound_zero _
  | n + 1, 0 =>
    hasVarBound_mul
      (hasVarBound_sub (hasVarBound_degBeta _ 0) (hasVarBound_X_some (Nat.lt_succ_self n)))
      (hasVarBound_mono (fun _ hl ↦ Nat.lt_succ_of_lt hl) (polyRecAux_first_varBound n 0))
  | n + 1, k + 1 =>
    hasVarBound_add
      (hasVarBound_mono (fun _ hl ↦ Nat.lt_succ_of_lt hl) (polyRecAux_first_varBound n k))
      (hasVarBound_mul
        (hasVarBound_sub (hasVarBound_degBeta _ (k + 1)) (hasVarBound_X_some (Nat.lt_succ_self n)))
        (hasVarBound_mono (fun _ hl ↦ Nat.lt_succ_of_lt hl)
          (polyRecAux_first_varBound n (k + 1))))

private lemma polyRecAux_second_varBound :
    ∀ n k : ℕ, HasVarBound (· ≤ k) (polyRecAux degBeta firstAlpha n k)
  | 0, 0 => hasVarBound_one _
  | 0, _ + 1 => hasVarBound_zero _
  | n + 1, 0 =>
    hasVarBound_mul
      (hasVarBound_sub (hasVarBound_X_some (le_refl 0)) (hasVarBound_degBeta _ n))
      (polyRecAux_second_varBound n 0)
  | n + 1, k + 1 =>
    hasVarBound_add
      (hasVarBound_mono (fun _ hl ↦ Nat.le_succ_of_le hl) (polyRecAux_second_varBound n k))
      (hasVarBound_mul
        (hasVarBound_sub (hasVarBound_X_some (le_refl (k + 1))) (hasVarBound_degBeta _ n))
        (polyRecAux_second_varBound n (k + 1)))

private lemma degGenStirlingFirstPoly_varBound (n k : ℕ) :
    ∀ m ∈ (degGenStirlingFirstPoly n k).support, ∀ l : ℕ, m (some l) ≠ 0 → l < n := by
  rw [degGenStirlingFirstPoly_eq_polyRecAux]; exact polyRecAux_first_varBound n k

private lemma degGenStirlingSecondPoly_varBound (n k : ℕ) :
    ∀ m ∈ (degGenStirlingSecondPoly n k).support, ∀ l : ℕ, m (some l) ≠ 0 → l ≤ k := by
  rw [degGenStirlingSecondPoly_eq_polyRecAux]; exact polyRecAux_second_varBound n k

/-- Base value `degGenStirlingFirstPoly 0 0 = 1`. -/
theorem degGenStirlingFirstPoly_zero_zero : degGenStirlingFirstPoly 0 0 = 1 := by
  rw [degGenStirlingFirstPoly_eq_polyRecAux]; rfl

/-- Upper-row vanishing `degGenStirlingFirstPoly 0 (k + 1) = 0`. -/
@[simp] theorem degGenStirlingFirstPoly_zero_succ (k : ℕ) :
    degGenStirlingFirstPoly 0 (k + 1) = 0 := by
  rw [degGenStirlingFirstPoly_eq_polyRecAux]; rfl

/-- Vanishing above the diagonal for `degGenStirlingFirstPoly`. -/
theorem degGenStirlingFirstPoly_eq_zero_of_lt {n k : ℕ} (h : n < k) :
    degGenStirlingFirstPoly n k = 0 := by
  rw [degGenStirlingFirstPoly_eq_polyRecAux]; exact polyRecAux_eq_zero_of_lt _ _ h

/-- Column-zero recurrence for `degGenStirlingFirstPoly`. -/
theorem degGenStirlingFirstPoly_succ_zero (n : ℕ) :
    degGenStirlingFirstPoly (n + 1) 0 =
      -MvPolynomial.X (some n) * degGenStirlingFirstPoly n 0 := by
  simp [degGenStirlingFirstPoly_eq_polyRecAux, polyRecAux, firstAlpha, degBeta]

/-- Triangular recurrence for `degGenStirlingFirstPoly`. -/
theorem degGenStirlingFirstPoly_succ_succ (n k : ℕ) :
    degGenStirlingFirstPoly (n + 1) (k + 1) =
      degGenStirlingFirstPoly n k +
        (MvPolynomial.C ((k + 1 : ℕ) : ℤ) * MvPolynomial.X none - MvPolynomial.X (some n)) *
          degGenStirlingFirstPoly n (k + 1) := by
  simp [degGenStirlingFirstPoly_eq_polyRecAux, polyRecAux, firstAlpha, degBeta]

/-- Diagonal normalization `degGenStirlingFirstPoly n n = 1`. -/
@[simp] theorem degGenStirlingFirstPoly_self (n : ℕ) : degGenStirlingFirstPoly n n = 1 := by
  induction n with
  | zero => exact degGenStirlingFirstPoly_zero_zero
  | succ n ih =>
    rw [degGenStirlingFirstPoly_succ_succ, ih,
      degGenStirlingFirstPoly_eq_zero_of_lt (Nat.lt_succ_self n), mul_zero, add_zero]

/-- Base value `degGenStirlingSecondPoly 0 0 = 1`. -/
theorem degGenStirlingSecondPoly_zero_zero : degGenStirlingSecondPoly 0 0 = 1 := by
  rw [degGenStirlingSecondPoly_eq_polyRecAux]; rfl

/-- Upper-row vanishing `degGenStirlingSecondPoly 0 (k + 1) = 0`. -/
@[simp] theorem degGenStirlingSecondPoly_zero_succ (k : ℕ) :
    degGenStirlingSecondPoly 0 (k + 1) = 0 := by
  rw [degGenStirlingSecondPoly_eq_polyRecAux]; rfl

/-- Vanishing above the diagonal for `degGenStirlingSecondPoly`. -/
theorem degGenStirlingSecondPoly_eq_zero_of_lt {n k : ℕ} (h : n < k) :
    degGenStirlingSecondPoly n k = 0 := by
  rw [degGenStirlingSecondPoly_eq_polyRecAux]; exact polyRecAux_eq_zero_of_lt _ _ h

/-- Column-zero recurrence for `degGenStirlingSecondPoly`. -/
theorem degGenStirlingSecondPoly_succ_zero (n : ℕ) :
    degGenStirlingSecondPoly (n + 1) 0 =
      (MvPolynomial.X (some 0) - MvPolynomial.C (n : ℤ) * MvPolynomial.X none) *
        degGenStirlingSecondPoly n 0 := by
  simp [degGenStirlingSecondPoly_eq_polyRecAux, polyRecAux, firstAlpha, degBeta]

/-- Triangular recurrence for `degGenStirlingSecondPoly`. -/
theorem degGenStirlingSecondPoly_succ_succ (n k : ℕ) :
    degGenStirlingSecondPoly (n + 1) (k + 1) =
      degGenStirlingSecondPoly n k +
        (MvPolynomial.X (some (k + 1)) - MvPolynomial.C (n : ℤ) * MvPolynomial.X none) *
          degGenStirlingSecondPoly n (k + 1) := by
  simp [degGenStirlingSecondPoly_eq_polyRecAux, polyRecAux, firstAlpha, degBeta]

/-- Diagonal normalization `degGenStirlingSecondPoly n n = 1`. -/
@[simp] theorem degGenStirlingSecondPoly_self (n : ℕ) : degGenStirlingSecondPoly n n = 1 := by
  induction n with
  | zero => exact degGenStirlingSecondPoly_zero_zero
  | succ n ih =>
    rw [degGenStirlingSecondPoly_succ_succ, ih,
      degGenStirlingSecondPoly_eq_zero_of_lt (Nat.lt_succ_self n), mul_zero, add_zero]

/-- First universal polynomial orthogonality relation. -/
theorem degGenStirlingFirstPoly_mul_secondPoly_sum (n j : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        degGenStirlingFirstPoly n k * degGenStirlingSecondPoly k j =
      if n = j then 1 else 0 :=
  @monicBasisDecomp_orthog (MvPolynomial (Option ℕ) ℤ) _ (Classical.decEq _)
    degUnivPochhammer quantumUnivPochhammer degUnivPochhammer_monic_natDegree
    quantumUnivPochhammer_monic_natDegree n j

/-- Second universal polynomial orthogonality relation. -/
theorem degGenStirlingSecondPoly_mul_firstPoly_sum (n j : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        degGenStirlingSecondPoly n k * degGenStirlingFirstPoly k j =
      if n = j then 1 else 0 :=
  @monicBasisDecomp_orthog (MvPolynomial (Option ℕ) ℤ) _ (Classical.decEq _)
    quantumUnivPochhammer degUnivPochhammer quantumUnivPochhammer_monic_natDegree
    degUnivPochhammer_monic_natDegree n j

end UniversalPolynomials

/-! ### Degenerate generalized Stirling operators and recurrences -/

section StirlingDefinitions

universe u v

variable {R : Type u} [CommRing R] {𝒜 : Type v} [Ring 𝒜] [Algebra R 𝒜]

/-- Degenerate generalized Stirling operators of the first kind $S_{f,\lambda}(n, k, X)$, defined
non-circularly via ordered evaluation of the universal coefficient polynomial
`degGenStirlingFirstPoly n k` at $\lambda$ and $l \mapsto (l)_f[X]$. -/
noncomputable def degGenStirlingFirst (f : Equiv.Perm 𝒜) (lam : R) (n k : ℕ) (x : 𝒜) : 𝒜 :=
  orderedEval lam (fun l ↦ quantumOpSecond f (l : ℤ) x) (degGenStirlingFirstPoly n k)

/-- Unfolding identity for `degGenStirlingFirst`. -/
theorem degGenStirlingFirst_def (f : Equiv.Perm 𝒜) (lam : R) (n k : ℕ) (x : 𝒜) :
    degGenStirlingFirst f lam n k x =
      orderedEval lam (fun l ↦ quantumOpSecond f (l : ℤ) x) (degGenStirlingFirstPoly n k) := by
  rfl

/-- Degenerate generalized Stirling operators of the second kind
$\genfrac{\{}{\}}{0pt}{}{n}{k}_{f,\lambda}(X)$, defined non-circularly via ordered evaluation of
the universal coefficient polynomial `degGenStirlingSecondPoly n k` at $\lambda$ and
$l \mapsto (l)_f[X]$. -/
noncomputable def degGenStirlingSecond (f : Equiv.Perm 𝒜) (lam : R) (n k : ℕ) (x : 𝒜) : 𝒜 :=
  orderedEval lam (fun l ↦ quantumOpSecond f (l : ℤ) x) (degGenStirlingSecondPoly n k)

/-- Unfolding identity for `degGenStirlingSecond`. -/
theorem degGenStirlingSecond_def (f : Equiv.Perm 𝒜) (lam : R) (n k : ℕ) (x : 𝒜) :
    degGenStirlingSecond f lam n k x =
      orderedEval lam (fun l ↦ quantumOpSecond f (l : ℤ) x) (degGenStirlingSecondPoly n k) := by
  rfl

/-- Base value $S_{f,\lambda}(0, 0, X) = 1$ (specializing `degGenStirlingFirst_self`). -/
@[grind =] theorem degGenStirlingFirst_zero_zero (f : Equiv.Perm 𝒜) (lam : R) (x : 𝒜) :
    degGenStirlingFirst f lam 0 0 x = 1 := by
  rw [degGenStirlingFirst_def, degGenStirlingFirstPoly_zero_zero, orderedEval_one]

/-- Boundary vanishing $S_{f,\lambda}(0, k+1, X) = 0$. -/
@[simp, grind =] theorem degGenStirlingFirst_zero_succ (f : Equiv.Perm 𝒜) (lam : R)
    (k : ℕ) (x : 𝒜) :
    degGenStirlingFirst f lam 0 (k + 1) x = 0 := by
  rw [degGenStirlingFirst_def, degGenStirlingFirstPoly_zero_succ, orderedEval_zero]

/-- Boundary vanishing $S_{f,\lambda}(n+1, 0, X) = 0$. -/
@[simp, grind =] theorem degGenStirlingFirst_succ_zero (f : Equiv.Perm 𝒜) (lam : R)
    (n : ℕ) (x : 𝒜) :
    degGenStirlingFirst f lam (n + 1) 0 x = 0 := by
  induction n with
  | zero =>
    rw [degGenStirlingFirst_def, degGenStirlingFirstPoly_succ_zero,
      degGenStirlingFirstPoly_zero_zero, mul_one, orderedEval_neg, orderedEval_X_some,
      Nat.cast_zero, quantumOpSecond_zero, neg_zero]
  | succ n ih =>
    rw [degGenStirlingFirst_def, degGenStirlingFirstPoly_succ_zero, neg_mul, orderedEval_neg,
      orderedEval_X_some_mul_of_le lam _ fun m hm l hl ↦
        (degGenStirlingFirstPoly_varBound (n + 1) 0 m hm l hl).le,
      ← degGenStirlingFirst_def, ih, mul_zero, neg_zero]

/-- Vanishing above the diagonal: $S_{f,\lambda}(n, k, X) = 0$ whenever $n < k$. -/
theorem degGenStirlingFirst_eq_zero_of_lt (f : Equiv.Perm 𝒜) (lam : R) {n k : ℕ} (x : 𝒜)
    (h : n < k) : degGenStirlingFirst f lam n k x = 0 := by
  rw [degGenStirlingFirst_def, degGenStirlingFirstPoly_eq_zero_of_lt h, orderedEval_zero]

/-- Diagonal normalization $S_{f,\lambda}(n, n, X) = 1$. -/
@[simp, grind =] theorem degGenStirlingFirst_self (f : Equiv.Perm 𝒜) (lam : R)
    (n : ℕ) (x : 𝒜) :
    degGenStirlingFirst f lam n n x = 1 := by
  rw [degGenStirlingFirst_def, degGenStirlingFirstPoly_self, orderedEval_one]

/-- Triangular step recurrence for `degGenStirlingFirst`. -/
theorem degGenStirlingFirst_succ_succ (f : Equiv.Perm 𝒜) (lam : R) (n k : ℕ) (x : 𝒜) :
    degGenStirlingFirst f lam (n + 1) (k + 1) x =
      degGenStirlingFirst f lam n k x +
        (algebraMap R 𝒜 (((k + 1 : ℕ) : R) * lam) - quantumOpSecond f (n : ℤ) x) *
          degGenStirlingFirst f lam n (k + 1) x := by
  rw [degGenStirlingFirst_def, degGenStirlingFirstPoly_succ_succ, orderedEval_add, sub_mul,
    orderedEval_sub, mul_assoc, orderedEval_C_mul, orderedEval_X_none_mul,
    orderedEval_X_some_mul_of_le lam _ fun m hm l hl ↦
      (degGenStirlingFirstPoly_varBound n (k + 1) m hm l hl).le,
    ← degGenStirlingFirst_def, ← degGenStirlingFirst_def, Int.cast_natCast, ← mul_assoc,
    ← map_natCast (algebraMap R 𝒜), ← map_mul, ← sub_mul]

/-- Base value $\genfrac{\{}{\}}{0pt}{}{0}{0}_{f,\lambda}(X) = 1$ (specializing
`degGenStirlingSecond_self`). -/
@[grind =] theorem degGenStirlingSecond_zero_zero (f : Equiv.Perm 𝒜) (lam : R) (x : 𝒜) :
    degGenStirlingSecond f lam 0 0 x = 1 := by
  rw [degGenStirlingSecond_def, degGenStirlingSecondPoly_zero_zero, orderedEval_one]

/-- Boundary vanishing $\genfrac{\{}{\}}{0pt}{}{0}{k+1}_{f,\lambda}(X) = 0$. -/
@[simp, grind =] theorem degGenStirlingSecond_zero_succ (f : Equiv.Perm 𝒜) (lam : R)
    (k : ℕ) (x : 𝒜) :
    degGenStirlingSecond f lam 0 (k + 1) x = 0 := by
  rw [degGenStirlingSecond_def, degGenStirlingSecondPoly_zero_succ, orderedEval_zero]

/-- Boundary vanishing $\genfrac{\{}{\}}{0pt}{}{n+1}{0}_{f,\lambda}(X) = 0$. -/
@[simp, grind =] theorem degGenStirlingSecond_succ_zero (f : Equiv.Perm 𝒜) (lam : R)
    (n : ℕ) (x : 𝒜) :
    degGenStirlingSecond f lam (n + 1) 0 x = 0 := by
  induction n with
  | zero =>
    rw [degGenStirlingSecond_def, degGenStirlingSecondPoly_succ_zero,
      degGenStirlingSecondPoly_zero_zero, mul_one, Nat.cast_zero, map_zero, zero_mul, sub_zero,
      orderedEval_X_some, Nat.cast_zero, quantumOpSecond_zero]
  | succ n ih =>
    rw [degGenStirlingSecond_def, degGenStirlingSecondPoly_succ_zero, sub_mul, orderedEval_sub,
      orderedEval_X_some_mul_of_le lam _ fun m hm l hl ↦
        degGenStirlingSecondPoly_varBound (n + 1) 0 m hm l hl,
      mul_assoc, orderedEval_C_mul, orderedEval_X_none_mul, ← degGenStirlingSecond_def, ih,
      mul_zero, mul_zero, mul_zero, sub_zero]

/-- Vanishing above the diagonal: $\genfrac{\{}{\}}{0pt}{}{n}{k}_{f,\lambda}(X) = 0$ for
$n < k$. -/
theorem degGenStirlingSecond_eq_zero_of_lt (f : Equiv.Perm 𝒜) (lam : R) {n k : ℕ} (x : 𝒜)
    (h : n < k) : degGenStirlingSecond f lam n k x = 0 := by
  rw [degGenStirlingSecond_def, degGenStirlingSecondPoly_eq_zero_of_lt h, orderedEval_zero]

/-- Diagonal normalization $\genfrac{\{}{\}}{0pt}{}{n}{n}_{f,\lambda}(X) = 1$. -/
@[simp, grind =] theorem degGenStirlingSecond_self (f : Equiv.Perm 𝒜) (lam : R)
    (n : ℕ) (x : 𝒜) :
    degGenStirlingSecond f lam n n x = 1 := by
  rw [degGenStirlingSecond_def, degGenStirlingSecondPoly_self, orderedEval_one]

/-- Triangular step recurrence for `degGenStirlingSecond`. -/
theorem degGenStirlingSecond_succ_succ (f : Equiv.Perm 𝒜) (lam : R) (n k : ℕ) (x : 𝒜) :
    degGenStirlingSecond f lam (n + 1) (k + 1) x =
      degGenStirlingSecond f lam n k x +
        (quantumOpSecond f ((k + 1 : ℕ) : ℤ) x - algebraMap R 𝒜 ((n : R) * lam)) *
          degGenStirlingSecond f lam n (k + 1) x := by
  rw [degGenStirlingSecond_def, degGenStirlingSecondPoly_succ_succ, orderedEval_add, sub_mul,
    orderedEval_sub,
    orderedEval_X_some_mul_of_le lam _ fun m hm l hl ↦
      degGenStirlingSecondPoly_varBound n (k + 1) m hm l hl,
    mul_assoc, orderedEval_C_mul, orderedEval_X_none_mul, ← degGenStirlingSecond_def,
    ← degGenStirlingSecond_def, Int.cast_natCast, ← mul_assoc, ← map_natCast (algebraMap R 𝒜),
    ← map_mul, ← sub_mul]

/-- Fundamental triangular recurrence relation for the degenerate generalized Stirling operators of
the first kind:
$S_{f,\lambda}(n+1, k+1, H) =
S_{f,\lambda}(n, k, H) + ((k+1)\lambda - (n)_f[H]) S_{f,\lambda}(n, k+1, H)$
for all $n, k \in \mathbb{N}$. -/
theorem theorem_3_2 {f : Equiv.Perm 𝒜} (lam : R) (n k : ℕ) (H : 𝒜) :
    degGenStirlingFirst f lam (n + 1) (k + 1) H =
      degGenStirlingFirst f lam n k H +
        (algebraMap R 𝒜 (((k + 1 : ℕ) : R) * lam) - quantumOpSecond f (n : ℤ) H) *
          degGenStirlingFirst f lam n (k + 1) H :=
  degGenStirlingFirst_succ_succ f lam n k H

/-- Boundary case $k = 0$ of the triangular recurrence:
$S_{f,\lambda}(n+1, 0, H) = (0 \cdot \lambda - (n)_f[H]) S_{f,\lambda}(n, 0, H) = 0$. -/
theorem theorem_3_2_zero {f : Equiv.Perm 𝒜} (lam : R) (n : ℕ) (H : 𝒜) :
    degGenStirlingFirst f lam (n + 1) 0 H =
      (algebraMap R 𝒜 ((0 : ℕ) * lam) - quantumOpSecond f (n : ℤ) H) *
        degGenStirlingFirst f lam n 0 H := by
  cases n <;> simp

end StirlingDefinitions

/-! ### Commutation properties, normal-ordering expansions, and orthogonality -/

section MainTheorems

universe u v

variable {R : Type u} [CommRing R] {𝒜 : Type v} [Ring 𝒜] [Algebra R 𝒜]
variable {a aDag H : 𝒜} {f : Equiv.Perm 𝒜}

/-- Shift of $S_{f,\lambda}(n, k, f^j(H))$ past $a^m$. -/
theorem a_pow_mul_degGenStirlingFirst (hG : IsGenHeisenbergTriple a aDag H f)
    (lam : R) (m n k : ℕ) (j : ℤ) :
    a ^ m * degGenStirlingFirst f lam n k ((f ^ j) H) =
      degGenStirlingFirst f lam n k ((f ^ ((m : ℤ) + j)) H) * a ^ m := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [degGenStirlingFirst_succ_succ, degGenStirlingFirst_succ_succ, mul_add, add_mul, ih k]
      congr 1
      rw [← mul_assoc, mul_sub, (Algebra.commutes _ (a ^ m)).symm,
        a_pow_mul_quantumOpSecond hG m (n : ℤ) j, ← sub_mul, mul_assoc, ih (k + 1), ← mul_assoc]

/-- Shift of $S_{f,\lambda}(n, k, f^j(H))$ past $(a^\dagger)^m$. -/
theorem degGenStirlingFirst_mul_aDag_pow (hG : IsGenHeisenbergTriple a aDag H f)
    (lam : R) (m n k : ℕ) (j : ℤ) :
    degGenStirlingFirst f lam n k ((f ^ j) H) * aDag ^ m =
      aDag ^ m * degGenStirlingFirst f lam n k ((f ^ (j + (m : ℤ))) H) := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [degGenStirlingFirst_succ_succ, degGenStirlingFirst_succ_succ, add_mul, mul_add, ih k]
      congr 1
      rw [mul_assoc, ih (k + 1), ← mul_assoc, sub_mul, Algebra.commutes _ (aDag ^ m),
        quantumOpSecond_mul_aDag_pow hG m (n : ℤ) j, ← mul_sub, mul_assoc]

private lemma commute_of_triangular_rec (T w : ℕ → ℕ → 𝒜) {y : 𝒜}
    (h00 : T 0 0 = 1) (h0s : ∀ k, T 0 (k + 1) = 0) (hs0 : ∀ n, T (n + 1) 0 = 0)
    (hss : ∀ n k, T (n + 1) (k + 1) = T n k + w n k * T n (k + 1))
    (hw : ∀ n k, Commute (w n k) y) (n k : ℕ) :
    Commute (T n k) y := by
  induction n generalizing k with
  | zero => cases k <;> simp [h00, h0s]
  | succ n ih =>
    cases k with
    | zero => simp [hs0]
    | succ k => rw [hss]; exact (ih k).add_left ((hw n k).mul_left (ih (k + 1)))

private lemma commute_degGenStirlingFirst_of (lam : R) {y : 𝒜}
    (hy : ∀ m : ℕ, Commute (quantumOpSecond f (m : ℤ) H) y) (n k : ℕ) :
    Commute (degGenStirlingFirst f lam n k H) y :=
  commute_of_triangular_rec (fun m k ↦ degGenStirlingFirst f lam m k H)
    (fun m k ↦ algebraMap R 𝒜 (((k + 1 : ℕ) : R) * lam) - quantumOpSecond f (m : ℤ) H)
    (degGenStirlingFirst_zero_zero f lam H) (fun k ↦ degGenStirlingFirst_zero_succ f lam k H)
    (fun m ↦ degGenStirlingFirst_succ_zero f lam m H)
    (fun m k ↦ degGenStirlingFirst_succ_succ f lam m k H)
    (fun m _ ↦ Commute.sub_left (Algebra.commutes _ _) (hy m)) n k

private lemma commute_degGenStirlingSecond_of (lam : R) {y : 𝒜}
    (hy : ∀ k : ℕ, Commute (quantumOpSecond f ((k + 1 : ℕ) : ℤ) H) y) (n k : ℕ) :
    Commute (degGenStirlingSecond f lam n k H) y :=
  commute_of_triangular_rec (fun m k ↦ degGenStirlingSecond f lam m k H)
    (fun m k ↦ quantumOpSecond f ((k + 1 : ℕ) : ℤ) H - algebraMap R 𝒜 ((m : R) * lam))
    (degGenStirlingSecond_zero_zero f lam H) (fun k ↦ degGenStirlingSecond_zero_succ f lam k H)
    (fun m ↦ degGenStirlingSecond_succ_zero f lam m H)
    (fun m k ↦ degGenStirlingSecond_succ_succ f lam m k H)
    (fun _ k ↦ (hy k).sub_left (Algebra.commutes _ _)) n k

/-- $S_{f,\lambda}(n, k, H)$ commutes with $N_f = a^\dagger a$. -/
theorem commute_degGenStirlingFirst_numberOp (hG : IsGenHeisenbergTriple a aDag H f)
    (lam : R) (n k : ℕ) :
    Commute (degGenStirlingFirst f lam n k H) (aDag * a) :=
  commute_degGenStirlingFirst_of lam (fun m ↦ commute_quantumOpSecond_numberOp hG (m : ℤ)) n k

/-- $\genfrac{\{}{\}}{0pt}{}{n}{k}_{f,\lambda}(H)$ commutes with $N_f = a^\dagger a$. -/
theorem commute_degGenStirlingSecond_numberOp (hG : IsGenHeisenbergTriple a aDag H f)
    (lam : R) (n k : ℕ) :
    Commute (degGenStirlingSecond f lam n k H) (aDag * a) :=
  commute_degGenStirlingSecond_of lam
    (fun k ↦ commute_quantumOpSecond_numberOp hG ((k + 1 : ℕ) : ℤ)) n k

/-- $S_{f,\lambda}(n, k, H)$ commutes with $(l)_f[H]$. -/
theorem commute_degGenStirlingFirst_quantumOpSecond (hG : IsGenHeisenbergTriple a aDag H f)
    (lam : R) (n k : ℕ) (l : ℤ) :
    Commute (degGenStirlingFirst f lam n k H) (quantumOpSecond f l H) :=
  commute_degGenStirlingFirst_of lam (fun m ↦ hG.commute_quantumOpSecond (m : ℤ) l) n k

/-- $\genfrac{\{}{\}}{0pt}{}{n}{k}_{f,\lambda}(H)$ commutes with $(l)_f[H]$. -/
theorem commute_degGenStirlingSecond_quantumOpSecond (hG : IsGenHeisenbergTriple a aDag H f)
    (lam : R) (n k : ℕ) (l : ℤ) :
    Commute (degGenStirlingSecond f lam n k H) (quantumOpSecond f l H) :=
  commute_degGenStirlingSecond_of lam (fun k ↦ hG.commute_quantumOpSecond ((k + 1 : ℕ) : ℤ) l) n k

private noncomputable def orderedEvalRingHom (lam : R) {c : ℕ → 𝒜}
    (hcomm : ∀ i j : ℕ, Commute (c i) (c j)) : MvPolynomial (Option ℕ) ℤ →+* 𝒜 where
  toFun := orderedEval lam c
  map_one' := orderedEval_one lam c
  map_mul' := orderedEval_mul_of_comm lam hcomm
  map_zero' := orderedEval_zero lam c
  map_add' := orderedEval_add lam c

private lemma orderedEval_commute_of_comm (lam : R) {c : ℕ → 𝒜}
    (hcomm : ∀ i j : ℕ, Commute (c i) (c j)) {y : 𝒜}
    (hy : ∀ l : ℕ, Commute (c l) y) (p : MvPolynomial (Option ℕ) ℤ) :
    Commute (orderedEval lam c p) y := by
  induction p using MvPolynomial.induction_on with
  | C z => rw [orderedEval_C]; exact (Int.commute_cast y z).symm
  | add p q hp hq => rw [orderedEval_add]; exact hp.add_left hq
  | mul_X p o ih =>
    rw [orderedEval_mul_of_comm lam hcomm]
    refine ih.mul_left ?_
    cases o with
    | none => rw [orderedEval_X_none]; exact Algebra.commutes lam y
    | some l => rw [orderedEval_X_some]; exact hy l

private lemma exists_gha_polyRingHom (hG : IsGenHeisenbergTriple a aDag H f) (lam : R) :
    ∃ F : Polynomial (MvPolynomial (Option ℕ) ℤ) →+* 𝒜,
      (∀ p : MvPolynomial (Option ℕ) ℤ,
        F (Polynomial.C p) = orderedEval lam (fun l ↦ quantumOpSecond f (l : ℤ) H) p) ∧
      (∀ k : ℕ, F (degUnivPochhammer k) =
        degFallingFactorial (aDag * a) k (algebraMap R 𝒜 lam)) ∧
      (∀ k : ℕ, F (quantumUnivPochhammer k) = aDag ^ k * a ^ k) := by
  let N : 𝒜 := aDag * a
  let c : ℕ → 𝒜 := fun l ↦ quantumOpSecond f (l : ℤ) H
  have hcomm : ∀ i j : ℕ, Commute (c i) (c j) := fun i j ↦ hG.commute_quantumOpSecond _ _
  let φ := orderedEvalRingHom lam hcomm
  have hcommN : ∀ r : MvPolynomial (Option ℕ) ℤ, Commute N (φ r) := fun r ↦
    (orderedEval_commute_of_comm lam hcomm
      (fun l ↦ commute_quantumOpSecond_numberOp hG (l : ℤ)) r).symm
  let F : Polynomial (MvPolynomial (Option ℕ) ℤ) →+* 𝒜 :=
    { toFun := Polynomial.eval₂ φ N
      map_one' := Polynomial.eval₂_one φ N
      map_mul' := fun P Q ↦ Polynomial.eval₂_mul_noncomm φ N fun k ↦ (hcommN (Q.coeff k)).symm
      map_zero' := Polynomial.eval₂_zero φ N
      map_add' := fun P Q ↦ Polynomial.eval₂_add φ N }
  have hFC : ∀ p, F (Polynomial.C p) = orderedEval lam c p := fun p ↦ Polynomial.eval₂_C φ N
  have hFX : F Polynomial.X = N := Polynomial.eval₂_X φ N
  have hdeg : ∀ k, F (degUnivPochhammer k) = degFallingFactorial N k (algebraMap R 𝒜 lam) := by
    intro k; induction k with
    | zero => simp [F]
    | succ k ih =>
      rw [degUnivPochhammer_succ, map_mul, ih, degFallingFactorial_succ_right, map_sub, hFX, hFC]
      congr 2
      have hcast : ((k : MvPolynomial (Option ℕ) ℤ) * MvPolynomial.X none) =
          MvPolynomial.C (k : ℤ) * MvPolynomial.X none := by simp
      rw [hcast, orderedEval_C_mul, orderedEval_X_none, Int.cast_natCast]
  have hq : ∀ k, F (quantumUnivPochhammer k) = aDag ^ k * a ^ k := by
    intro k; induction k with
    | zero => simp [F]
    | succ k ih =>
      have hcommFactor : Commute (aDag ^ k * a ^ k) (N - c k) := by
        rw [theorem_3_1 hG k]; refine Commute.list_prod_left _ _ fun x hx ↦ ?_
        rcases List.mem_map.mp hx with ⟨l, _, rfl⟩
        exact commute_numberOp_sub_quantumOpSecond hG l k
      rw [quantumUnivPochhammer_succ, map_mul, ih, map_sub, hFX, hFC, orderedEval_X_some,
        aDag_pow_succ_mul_a_pow_succ hG k]
      exact hcommFactor.eq
  exact ⟨F, hFC, hdeg, hq⟩

/-- Inverse degenerate boson normal-ordering expansion:
$(a^\dagger)^n a^n = \sum_{k=0}^n S_{f,\lambda}(n, k, H) (a^\dagger a)_{k,\lambda}$
for all $n \in \mathbb{N}$. -/
theorem normalOrder_eq_sum_degGenStirlingFirst (hG : IsGenHeisenbergTriple a aDag H f)
    (lam : R) (n : ℕ) :
    aDag ^ n * a ^ n =
      ∑ k ∈ Finset.range (n + 1),
        degGenStirlingFirst f lam n k H *
          degFallingFactorial (aDag * a) k (algebraMap R 𝒜 lam) := by
  obtain ⟨F, hC, hdeg, hq⟩ := exists_gha_polyRingHom hG lam
  have h := congrArg F (degGenStirlingFirstPoly_sum n)
  simpa only [map_sum, map_mul, hC, hdeg, hq, ← degGenStirlingFirst_def] using h.symm

/-- Direct degenerate boson normal-ordering expansion:
$(a^\dagger a)_{n,\lambda} = \sum_{k=0}^n \genfrac{\{}{\}}{0pt}{}{n}{k}_{f,\lambda}(H)
(a^\dagger)^k a^k$ for all $n \in \mathbb{N}$. -/
theorem degFallingFactorial_numberOp_eq_sum (hG : IsGenHeisenbergTriple a aDag H f)
    (lam : R) (n : ℕ) :
    degFallingFactorial (aDag * a) n (algebraMap R 𝒜 lam) =
      ∑ k ∈ Finset.range (n + 1),
        degGenStirlingSecond f lam n k H * (aDag ^ k * a ^ k) := by
  obtain ⟨F, hC, hdeg, hq⟩ := exists_gha_polyRingHom hG lam
  have h := congrArg F (degGenStirlingSecondPoly_sum n)
  simpa only [map_sum, map_mul, hC, hdeg, hq, ← degGenStirlingSecond_def] using h.symm

private lemma orderedEval_orthog (hG : IsGenHeisenbergTriple a aDag H f) (lam : R) (n j : ℕ)
    {P Q : ℕ → MvPolynomial (Option ℕ) ℤ}
    (h : ∑ k ∈ Finset.range (n + 1), P k * Q k = if n = j then 1 else 0) :
    ∑ k ∈ Finset.range (n + 1),
        orderedEval lam (fun l ↦ quantumOpSecond f (l : ℤ) H) (P k) *
          orderedEval lam (fun l ↦ quantumOpSecond f (l : ℤ) H) (Q k) =
      if n = j then 1 else 0 := by
  let c : ℕ → 𝒜 := fun l ↦ quantumOpSecond f (l : ℤ) H
  have hcomm : ∀ s t : ℕ, Commute (c s) (c t) := fun s t ↦ hG.commute_quantumOpSecond _ _
  have heval := congrArg (orderedEval lam c) h
  rw [orderedEval_sum] at heval; simp_rw [orderedEval_mul_of_comm lam hcomm] at heval
  rw [heval]; split_ifs <;> simp

private lemma sum_Icc_eq_sum_range (n j : ℕ) (g : ℕ → 𝒜) (hg : ∀ k, k < j → g k = 0) :
    ∑ k ∈ Finset.Icc j n, g k = ∑ k ∈ Finset.range (n + 1), g k := by
  refine Finset.sum_subset (fun k hk ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le
    (Finset.mem_Icc.mp hk).2)) fun k hk hnot ↦ ?_
  simp only [Finset.mem_range, Finset.mem_Icc, not_and_or, not_le] at hk hnot
  exact hnot.elim (hg k) fun hgt ↦ (Nat.not_lt_of_ge (Nat.le_of_lt_succ hk) hgt).elim

/-- First orthogonality relation over `Finset.range (n + 1)`:
$\sum_{k=0}^n S_{f,\lambda}(n, k, H) \genfrac{\{}{\}}{0pt}{}{k}{j}_{f,\lambda}(H) =
\delta_{n, j}$. -/
theorem theorem_3_3_range_left (hG : IsGenHeisenbergTriple a aDag H f)
    (lam : R) (n j : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        degGenStirlingFirst f lam n k H * degGenStirlingSecond f lam k j H =
      if n = j then 1 else 0 :=
  orderedEval_orthog hG lam n j (degGenStirlingFirstPoly_mul_secondPoly_sum n j)

/-- Second orthogonality relation over `Finset.range (n + 1)`:
$\sum_{k=0}^n \genfrac{\{}{\}}{0pt}{}{n}{k}_{f,\lambda}(H) S_{f,\lambda}(k, j, H) =
\delta_{n, j}$. -/
theorem theorem_3_3_range_right (hG : IsGenHeisenbergTriple a aDag H f)
    (lam : R) (n j : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        degGenStirlingSecond f lam n k H * degGenStirlingFirst f lam k j H =
      if n = j then 1 else 0 :=
  orderedEval_orthog hG lam n j (degGenStirlingSecondPoly_mul_firstPoly_sum n j)

/-- First orthogonality relation over `Finset.Icc j n`:
$\sum_{k=j}^n S_{f,\lambda}(n, k, H) \genfrac{\{}{\}}{0pt}{}{k}{j}_{f,\lambda}(H) =
\delta_{n, j}$. -/
theorem theorem_3_3_left (hG : IsGenHeisenbergTriple a aDag H f)
    (lam : R) (n j : ℕ) :
    ∑ k ∈ Finset.Icc j n,
        degGenStirlingFirst f lam n k H * degGenStirlingSecond f lam k j H =
      if n = j then 1 else 0 := by
  rw [sum_Icc_eq_sum_range n j _ (fun k hk ↦ by
      rw [degGenStirlingSecond_eq_zero_of_lt f lam H hk, mul_zero]),
    theorem_3_3_range_left hG lam n j]

/-- Second orthogonality relation over `Finset.Icc j n`:
$\sum_{k=j}^n \genfrac{\{}{\}}{0pt}{}{n}{k}_{f,\lambda}(H) S_{f,\lambda}(k, j, H) =
\delta_{n, j}$. -/
theorem theorem_3_3_right (hG : IsGenHeisenbergTriple a aDag H f)
    (lam : R) (n j : ℕ) :
    ∑ k ∈ Finset.Icc j n,
        degGenStirlingSecond f lam n k H * degGenStirlingFirst f lam k j H =
      if n = j then 1 else 0 := by
  rw [sum_Icc_eq_sum_range n j _ (fun k hk ↦ by
      rw [degGenStirlingFirst_eq_zero_of_lt f lam H hk, mul_zero]),
    theorem_3_3_range_right hG lam n j]

end MainTheorems

/-! ### Classical Heisenberg specialization $f(x) = x + 1$ -/

section ClassicalSpecialization

universe u

variable {R : Type u} [CommRing R]

/-- For the classical Heisenberg shift $f(x) = x + 1$, $(k)_f[x] = k$. -/
@[simp, grind =] theorem quantumOpSecond_addRight_one (k : ℕ) (x : R) :
    quantumOpSecond (Equiv.addRight (1 : R)) (k : ℤ) x = (k : R) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hf : ∀ y : R, (Equiv.addRight (1 : R)) y = y + 1 := fun _ ↦ rfl
    have hidx : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by omega
    rw [hidx, quantumOpSecond_add_one, ih, quantumOpFirst_one, hf, Nat.cast_add, Nat.cast_one]
    ring

/-- For $f(x) = x + 1$, `degGenStirlingSecond` specializes to `degenerateStirlingSecond`. -/
theorem degGenStirlingSecond_addRight_one (lam : R) (n k : ℕ) (x : R) :
    degGenStirlingSecond (Equiv.addRight (1 : R)) lam n k x =
      degenerateStirlingSecond lam n k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [degGenStirlingSecond_succ_succ, ih k, ih (k + 1), quantumOpSecond_addRight_one,
        degenerateStirlingSecond_succ_succ]
      simp only [Algebra.algebraMap_self, RingHom.id_apply, Nat.cast_add, Nat.cast_one]

/-- At $f(x) = x + 1$ and $\lambda = 0$, `degGenStirlingSecond` recovers Stirling numbers of the
second kind `Nat.stirlingSecond`. -/
theorem degGenStirlingSecond_addRight_one_zero (n k : ℕ) (x : R) :
    degGenStirlingSecond (Equiv.addRight (1 : R)) (0 : R) n k x =
      (Nat.stirlingSecond n k : R) := by
  rw [degGenStirlingSecond_addRight_one, degenerateStirlingSecond_zero_left]

/-- Classical Heisenberg specialization of the first-kind expansion:
$(X)_n = \sum_{k=0}^n S_{f,\lambda}(n, k, x) (X)_{k,\lambda}$ at $f(y) = y + 1$. -/
theorem descPochhammer_eq_sum_degGenStirlingFirst (lam : R) (n : ℕ) (x : R) :
    descPochhammer R n =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C (degGenStirlingFirst (Equiv.addRight (1 : R)) lam n k x) *
          degenerateDescPochhammer R lam k := by
  let c : ℕ → R := fun l ↦ quantumOpSecond (Equiv.addRight (1 : R)) (l : ℤ) x
  let ψ : MvPolynomial (Option ℕ) ℤ →+* R :=
    orderedEvalRingHom lam (fun i j ↦ mul_comm (c i) (c j))
  have hq : (quantumUnivPochhammer n).map ψ = descPochhammer R n := by
    rw [← degenerateDescPochhammer_one_left R n, degenerateDescPochhammer_def,
      quantumUnivPochhammer_def, Polynomial.map_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, mul_one]
    have hj : ψ (MvPolynomial.X (some j)) = (j : R) := by
      change orderedEval lam c (MvPolynomial.X (some j)) = (j : R)
      rw [orderedEval_X_some]; exact quantumOpSecond_addRight_one j x
    rw [hj]
  have hd : ∀ k : ℕ, (degUnivPochhammer k).map ψ = degenerateDescPochhammer R lam k := fun k ↦ by
    rw [degUnivPochhammer_def, map_degenerateDescPochhammer]
    have hlam : ψ (MvPolynomial.X none) = lam := by
      change orderedEval lam c (MvPolynomial.X none) = lam
      rw [orderedEval_X_none, Algebra.algebraMap_self, RingHom.id_apply]
    rw [hlam]
  have h := congrArg (Polynomial.map ψ) (degGenStirlingFirstPoly_sum n)
  rw [Polynomial.map_sum, hq] at h; rw [← h]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.map_mul, Polynomial.map_C, hd k]; rfl

/-- Evaluation of the classical Heisenberg first-kind expansion:
$(y)_n = \sum_{k=0}^n S_{f,\lambda}(n, k, x) (y)_{k,\lambda}$ at $f(z) = z + 1$. -/
theorem eval_descPochhammer_eq_sum_degGenStirlingFirst (lam y : R) (n : ℕ) (x : R) :
    (descPochhammer R n).eval y =
      ∑ k ∈ Finset.range (n + 1),
        degGenStirlingFirst (Equiv.addRight (1 : R)) lam n k x *
          degenerateDescFactorial lam y k := by
  have h := congrArg (Polynomial.eval y) (descPochhammer_eq_sum_degGenStirlingFirst lam n x)
  simpa [Polynomial.eval_finsetSum] using h

/-- At $f(x) = x + 1$ and $\lambda = 0$, `degGenStirlingFirst` recovers signed Stirling numbers
of the first kind `Nat.signedStirlingFirst`. -/
theorem degGenStirlingFirst_addRight_one_zero (n k : ℕ) (x : R) :
    degGenStirlingFirst (Equiv.addRight (1 : R)) (0 : R) n k x =
      (Nat.signedStirlingFirst n k : R) := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [degGenStirlingFirst_succ_succ, ih k, ih (k + 1), quantumOpSecond_addRight_one,
        Nat.signedStirlingFirst_succ_succ]
      simp only [Nat.cast_add, Nat.cast_one, mul_zero, map_zero, zero_sub, Int.cast_sub,
        Int.cast_mul, Int.cast_natCast]
      ring

end ClassicalSpecialization

end Papers.arxiv_2606_09015
