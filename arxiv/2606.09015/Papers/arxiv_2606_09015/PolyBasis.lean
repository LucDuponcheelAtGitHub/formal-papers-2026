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

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs

import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Data.Finset.Sort

/-!
# Monic Polynomial Basis Decomposition and Ordered Multivariate Evaluation

Universal non-circular machinery for expanding polynomials in arbitrary monic degree-indexed bases
over a commutative ring and evaluating multivariate integer coefficient polynomials into associative
algebras in decreasing variable order.

## Main declarations

- `monicBasisDecomp`, `monicBasisDecomp_sum`, `monicBasisDecomp_eq_of_sum`: unique basis
  expansion of polynomials in any monic degree-indexed basis over a commutative ring.
- `orderedMonomialProd`, `orderedEval`: ordered evaluation of `MvPolynomial (Option ℕ) ℤ` into an
  associative $R$-algebra with `Option.none` mapped to `lam : R` and `Option.some l` mapped to
  `c l : 𝒜`.
- `orderedEval_C_mul`, `orderedEval_X_none_mul`, `orderedEval_X_some_mul_of_le`,
  `orderedEval_algHom`, `orderedEval_mul_of_comm`: algebra and commutativity evaluation laws.

## Source correspondence

Compiled source `TK_Kim_151.tex` (supporting non-circular basis definitions for compiled
Eqs. (16), (19), and (30), lines 207, 243, 357).

## Formalization Notes

None in this module; see `README.md#formalization-notes` for Theorem 3.4.
-/

public section

namespace Papers.arxiv_2606_09015

open Finset

/-! ### Monic polynomial basis decomposition -/

section MonicBasis

open Polynomial

universe u

private lemma monic_natDegree_pos_of_rest_ne {B : Type u} [CommRing B] {e : ℕ → B[X]}
    (he : ∀ k, (e k).Monic ∧ (e k).natDegree = k) {p : B[X]}
    (hne : p - C p.leadingCoeff * e p.natDegree ≠ 0) :
    0 < p.natDegree := by
  by_contra h0
  have h0' : p.natDegree = 0 := by omega
  have hpC : p = C (p.coeff 0) := eq_C_of_natDegree_eq_zero h0'
  have he0 : e 0 = 1 := eq_one_of_monic_natDegree_zero (he 0).1 (he 0).2
  have hlead : p.leadingCoeff = p.coeff 0 := by
    rw [leadingCoeff, h0']
  apply hne
  rw [h0', he0, hlead, mul_one]
  nth_rw 1 [hpC]
  exact sub_self _

private lemma monic_basis_step_lt {B : Type u} [CommRing B] (e : ℕ → B[X])
    (he : ∀ k, (e k).Monic ∧ (e k).natDegree = k) (p : B[X]) :
    (p - C p.leadingCoeff * e p.natDegree).natDegree < p.natDegree ∨
      p - C p.leadingCoeff * e p.natDegree = 0 := by
  by_cases hzero : p - C p.leadingCoeff * e p.natDegree = 0
  · exact Or.inr hzero
  · refine Or.inl ?_
    have hpos : 0 < p.natDegree := monic_natDegree_pos_of_rest_ne he hzero
    have hm : (e p.natDegree).Monic := (he p.natDegree).1
    have hdeg : (e p.natDegree).natDegree = p.natDegree := (he p.natDegree).2
    have hcoeff : (e p.natDegree).coeff p.natDegree = 1 := calc
      (e p.natDegree).coeff p.natDegree = (e p.natDegree).coeff (e p.natDegree).natDegree :=
        congrArg _ hdeg.symm
      _ = 1 := hm.coeff_natDegree
    have hle : (p - C p.leadingCoeff * e p.natDegree).natDegree ≤ p.natDegree - 1 := by
      refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
      have hk' : p.natDegree ≤ k := by omega
      rw [coeff_sub, coeff_C_mul]
      rcases eq_or_lt_of_le hk' with rfl | hgt
      · rw [hcoeff, mul_one, coeff_natDegree, sub_self]
      · have hp0 : p.coeff k = 0 := coeff_eq_zero_of_natDegree_lt hgt
        have he0 : (e p.natDegree).coeff k = 0 :=
          coeff_eq_zero_of_natDegree_lt (lt_of_eq_of_lt hdeg hgt)
        rw [hp0, he0, mul_zero, sub_zero]
    omega

/-- Unique coordinate representation of a polynomial `p : B[X]` in a sequence of monic polynomials
`e : ℕ → B[X]` with `(e k).natDegree = k`. -/
noncomputable def monicBasisDecomp {B : Type u} [CommRing B] [DecidableEq B] (e : ℕ → B[X])
    (he : ∀ k, (e k).Monic ∧ (e k).natDegree = k) (p : B[X]) : ℕ →₀ B :=
  if hp : p = 0 then 0
  else
    let rest := p - C p.leadingCoeff * e p.natDegree
    have hwf : (if rest = 0 then 0 else rest.natDegree + 1) <
        (if p = 0 then 0 else p.natDegree + 1) := by
      rw [ite_eq_right hp]
      rcases monic_basis_step_lt e he p with hlt | hzero
      · split_ifs
        · exact Nat.succ_pos _
        · exact Nat.succ_lt_succ hlt
      · dsimp [rest]; simp [hzero]
    Finsupp.single p.natDegree p.leadingCoeff + monicBasisDecomp e he rest
termination_by if p = 0 then 0 else p.natDegree + 1

private lemma monicBasisDecomp_ne_zero {B : Type u} [CommRing B] [DecidableEq B] (e : ℕ → B[X])
    (he : ∀ k, (e k).Monic ∧ (e k).natDegree = k) {p : B[X]} (hp : p ≠ 0) :
    monicBasisDecomp e he p =
      Finsupp.single p.natDegree p.leadingCoeff +
        monicBasisDecomp e he (p - C p.leadingCoeff * e p.natDegree) := by
  conv_lhs => rw [monicBasisDecomp, dite_eq_right hp]

@[simp] theorem monicBasisDecomp_zero {B : Type u} [CommRing B] [DecidableEq B] (e : ℕ → B[X])
    (he : ∀ k, (e k).Monic ∧ (e k).natDegree = k) :
    monicBasisDecomp e he 0 = 0 := by
  rw [monicBasisDecomp, dite_eq_left rfl]

private lemma monicBasisDecomp_eq_zero_of_lt_aux {B : Type u} [CommRing B] [DecidableEq B]
    (e : ℕ → B[X]) (he : ∀ k, (e k).Monic ∧ (e k).natDegree = k) :
    ∀ (d : ℕ) (p : B[X]), p.natDegree ≤ d → ∀ k, d < k → monicBasisDecomp e he p k = 0 := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro p hpd k hdk
    by_cases hp : p = 0
    · subst hp; simp
    · rw [monicBasisDecomp_ne_zero e he hp, Finsupp.add_apply, Finsupp.single_apply]
      have hne : p.natDegree ≠ k := by omega
      rw [ite_eq_right hne, zero_add]
      by_cases hzero : p - C p.leadingCoeff * e p.natDegree = 0
      · rw [hzero, monicBasisDecomp_zero]; rfl
      · have hlt : (p - C p.leadingCoeff * e p.natDegree).natDegree < p.natDegree :=
          (monic_basis_step_lt e he p).resolve_right hzero
        have hp_pos : 0 < p.natDegree := monic_natDegree_pos_of_rest_ne he hzero
        have hpd1 : p.natDegree - 1 < d := by omega
        exact ih (p.natDegree - 1) hpd1 (p - C p.leadingCoeff * e p.natDegree)
          (Nat.le_pred_of_lt hlt) k (lt_trans hpd1 hdk)

/-- Coefficients of `p` in `monicBasisDecomp` vanish strictly above `p.natDegree`. -/
theorem monicBasisDecomp_eq_zero_of_lt {B : Type u} [CommRing B] [DecidableEq B] (e : ℕ → B[X])
    (he : ∀ k, (e k).Monic ∧ (e k).natDegree = k) {p : B[X]} {k : ℕ}
    (hk : p.natDegree < k) :
    monicBasisDecomp e he p k = 0 :=
  monicBasisDecomp_eq_zero_of_lt_aux e he p.natDegree p le_rfl k hk

/-- Reconstruction identity: a polynomial equals the linear combination of its `monicBasisDecomp`
coordinates against the monic basis `e`. -/
theorem monicBasisDecomp_sum {B : Type u} [CommRing B] [DecidableEq B] (e : ℕ → B[X])
    (he : ∀ k, (e k).Monic ∧ (e k).natDegree = k) (p : B[X]) :
    ∑ k ∈ Finset.range (p.natDegree + 1), C (monicBasisDecomp e he p k) * e k = p := by
  suffices h : ∀ (d : ℕ) (p : B[X]), p.natDegree ≤ d →
      ∑ k ∈ Finset.range (d + 1), C (monicBasisDecomp e he p k) * e k = p by
    exact h p.natDegree p le_rfl
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro p hpd
    by_cases hp : p = 0
    · subst hp; simp
    · set rest := p - C p.leadingCoeff * e p.natDegree
      have hdecomp : ∀ k, monicBasisDecomp e he p k =
          (if p.natDegree = k then p.leadingCoeff else 0) + monicBasisDecomp e he rest k := by
        intro k
        rw [monicBasisDecomp_ne_zero e he hp, Finsupp.add_apply, Finsupp.single_apply]
      have hsplit : ∑ k ∈ Finset.range (d + 1), C (monicBasisDecomp e he p k) * e k =
          (∑ k ∈ Finset.range (d + 1),
            C (if p.natDegree = k then p.leadingCoeff else 0) * e k) +
            ∑ k ∈ Finset.range (d + 1), C (monicBasisDecomp e he rest k) * e k := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hdecomp k, map_add, add_mul]
      have hlead : ∑ k ∈ Finset.range (d + 1),
            C (if p.natDegree = k then p.leadingCoeff else 0) * e k =
          C p.leadingCoeff * e p.natDegree := by
        have hmem : p.natDegree ∈ Finset.range (d + 1) :=
          Finset.mem_range.mpr (Nat.lt_succ_of_le hpd)
        rw [Finset.sum_eq_single p.natDegree]
        · simp
        · intro k _ hkne
          simp [hkne.symm]
        · intro hnot; exact (hnot hmem).elim
      by_cases hzero : p - C p.leadingCoeff * e p.natDegree = 0
      · have hrest0 : ∑ k ∈ Finset.range (d + 1), C (monicBasisDecomp e he rest k) * e k = 0 := by
          change ∑ k ∈ Finset.range (d + 1),
              C (monicBasisDecomp e he (p - C p.leadingCoeff * e p.natDegree) k) * e k = 0
          rw [hzero]
          simp
        rw [hsplit, hlead, hrest0, add_zero]
        exact eq_of_sub_eq_zero hzero |>.symm
      · have hlt : (p - C p.leadingCoeff * e p.natDegree).natDegree < p.natDegree :=
          (monic_basis_step_lt e he p).resolve_right hzero
        have hp_pos : 0 < p.natDegree := monic_natDegree_pos_of_rest_ne he hzero
        have hd_pos : 0 < d := lt_of_lt_of_le hp_pos hpd
        have hrest_le : rest.natDegree ≤ d - 1 := by
          change (p - C p.leadingCoeff * e p.natDegree).natDegree ≤ d - 1
          omega
        have ih_rest : ∑ k ∈ Finset.range ((d - 1) + 1),
            C (monicBasisDecomp e he rest k) * e k = rest :=
          ih (d - 1) (Nat.sub_lt hd_pos one_pos) rest hrest_le
        have htop : C (monicBasisDecomp e he rest d) * e d = 0 := by
          have hlt' : rest.natDegree < d := lt_of_le_of_lt hrest_le (Nat.sub_lt hd_pos one_pos)
          rw [monicBasisDecomp_eq_zero_of_lt e he hlt', map_zero, zero_mul]
        have hrange : d + 1 = (d - 1 + 1) + 1 := by omega
        rw [hsplit, hlead, hrange, Finset.sum_range_succ, ih_rest, show d - 1 + 1 = d by omega,
          htop, add_zero]
        dsimp [rest]
        abel

private lemma monic_basis_linear_independent {B : Type u} [CommRing B] (e : ℕ → B[X])
    (he : ∀ k, (e k).Monic ∧ (e k).natDegree = k) :
    ∀ (N : ℕ) (a : ℕ → B),
      ∑ k ∈ Finset.range N, C (a k) * e k = 0 → ∀ k < N, a k = 0 := by
  intro N
  induction N with
  | zero => intro _ _ k hk; exact (Nat.not_lt_zero k hk).elim
  | succ N ih =>
    intro a hsum k hk
    have hlow_deg : (∑ j ∈ Finset.range N, C (a j) * e j).natDegree < N ∨ N = 0 := by
      cases N with
      | zero => exact Or.inr rfl
      | succ M =>
        refine Or.inl ?_
        refine (natDegree_sum_le_of_forall_le (Finset.range (M + 1)) (fun j ↦ C (a j) * e j)
          fun j hj ↦ ?_).trans_lt (Nat.lt_succ_self M)
        have hjm : j ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        exact (natDegree_C_mul_le _ _).trans ((he j).2.le.trans hjm)
    have haN : a N = 0 := by
      have htop : C (a N) * e N = -(∑ j ∈ Finset.range N, C (a j) * e j) := by
        rw [Finset.sum_range_succ] at hsum
        exact eq_neg_of_add_eq_zero_right hsum
      have hcN : (e N).coeff N = 1 := calc
        (e N).coeff N = (e N).coeff (e N).natDegree := congrArg _ (he N).2.symm
        _ = 1 := (he N).1.coeff_natDegree
      have hcoeff : (C (a N) * e N).coeff N = a N := by
        rw [coeff_C_mul, hcN, mul_one]
      have hneg_coeff : (-(∑ j ∈ Finset.range N, C (a j) * e j)).coeff N = 0 := by
        rcases hlow_deg with hlt | rfl
        · rw [coeff_neg, coeff_eq_zero_of_natDegree_lt hlt, neg_zero]
        · simp
      rw [← hcoeff, htop, hneg_coeff]
    rw [Finset.sum_range_succ, haN, map_zero, zero_mul, add_zero] at hsum
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · exact ih a hsum k hlt
    · exact haN

/-- Uniqueness of coordinates in `monicBasisDecomp`: any expansion of `p` as
`∑ k ∈ range N, C (a k) * e k` recovers `a k = monicBasisDecomp e he p k` for `k < N` and forces
`monicBasisDecomp e he p k = 0` for `N ≤ k`. -/
theorem monicBasisDecomp_eq_of_sum {B : Type u} [CommRing B] [DecidableEq B] (e : ℕ → B[X])
    (he : ∀ k, (e k).Monic ∧ (e k).natDegree = k) {N : ℕ} {a : ℕ → B} {p : B[X]}
    (h : ∑ k ∈ Finset.range N, C (a k) * e k = p) :
    (∀ k < N, monicBasisDecomp e he p k = a k) ∧
      (∀ k, N ≤ k → monicBasisDecomp e he p k = 0) := by
  let M := max N (p.natDegree + 1)
  let a' : ℕ → B := fun k ↦ if k < N then a k else 0
  have ha' : ∑ k ∈ Finset.range M, C (a' k) * e k = p := by
    have hsub : Finset.range N ⊆ Finset.range M := Finset.range_mono (le_max_left _ _)
    rw [← h, ← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp [a', Finset.mem_range.mp hk]
    · intro k _ hnot
      simp [a', Finset.mem_range.not.mp hnot]
  have hp_sum : ∑ k ∈ Finset.range M, C (monicBasisDecomp e he p k) * e k = p := by
    have hsub : Finset.range (p.natDegree + 1) ⊆ Finset.range M :=
      Finset.range_mono (le_max_right _ _)
    calc
      ∑ k ∈ Finset.range M, C (monicBasisDecomp e he p k) * e k
          = ∑ k ∈ Finset.range (p.natDegree + 1), C (monicBasisDecomp e he p k) * e k := by
              symm
              refine Finset.sum_subset hsub fun k _ hnot ↦ ?_
              have hk : p.natDegree < k := by
                simp only [Finset.mem_range, not_lt] at hnot
                omega
              rw [monicBasisDecomp_eq_zero_of_lt e he hk, map_zero, zero_mul]
      _ = p := monicBasisDecomp_sum e he p
  have hdiff : ∑ k ∈ Finset.range M, C (monicBasisDecomp e he p k - a' k) * e k = 0 := by
    simp_rw [map_sub, sub_mul, Finset.sum_sub_distrib, hp_sum, ha', sub_self]
  have hzero := monic_basis_linear_independent e he M _ hdiff
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · have hkm : k < M := lt_of_lt_of_le hk (le_max_left _ _)
    have hd := sub_eq_zero.mp (hzero k hkm)
    simpa [a', hk] using hd
  · by_cases hkm : k < M
    · have hd := sub_eq_zero.mp (hzero k hkm)
      simpa [a', not_lt.mpr hk] using hd
    · exact monicBasisDecomp_eq_zero_of_lt e he (by omega)

end MonicBasis

/-! ### Ordered evaluation of universal coefficient polynomials -/

section OrderedEval

universe u v

/-- Ordered evaluation of a `ℕ`-indexed monomial in a possibly noncommutative ring, multiplying
variables in strictly decreasing index order. -/
noncomputable def orderedMonomialProd {𝒜 : Type v} [Ring 𝒜] (c : ℕ → 𝒜)
    (m : ℕ →₀ ℕ) : 𝒜 :=
  ((m.support.sort (· ≥ ·)).map fun l ↦ c l ^ m l).prod

/-- Definitional unfolding of `orderedMonomialProd`. -/
theorem orderedMonomialProd_def {𝒜 : Type v} [Ring 𝒜] (c : ℕ → 𝒜) (m : ℕ →₀ ℕ) :
    orderedMonomialProd c m = ((m.support.sort (· ≥ ·)).map fun l ↦ c l ^ m l).prod := by
  rw [orderedMonomialProd]

/-- Ordered evaluation of a universal coefficient polynomial `p : MvPolynomial (Option ℕ) ℤ` at
scalar `lam : R` (`Option.none`) and operator sequence `c : ℕ → 𝒜` (`Option.some l`). -/
noncomputable def orderedEval {R : Type u} [CommRing R] {𝒜 : Type v} [Ring 𝒜] [Algebra R 𝒜]
    (lam : R) (c : ℕ → 𝒜) (p : MvPolynomial (Option ℕ) ℤ) : 𝒜 :=
  ∑ m ∈ p.support,
    algebraMap R 𝒜 (((p.coeff m : ℤ) : R) * lam ^ m none) *
      orderedMonomialProd c
        (m.comapDomain some (Function.Injective.injOn fun _ _ ↦ Option.some.inj))

private lemma comapDomain_some_zero :
    (0 : Option ℕ →₀ ℕ).comapDomain some
      (Function.Injective.injOn fun _ _ ↦ Option.some.inj) = 0 := by
  ext l; simp

private lemma comapDomain_some_single_none (n : ℕ) :
    (Finsupp.single (none : Option ℕ) n).comapDomain some
      (Function.Injective.injOn fun _ _ ↦ Option.some.inj) = 0 := by
  ext l; simp

private lemma comapDomain_some_single_some (k n : ℕ) :
    (Finsupp.single (some k : Option ℕ) n).comapDomain some
      (Function.Injective.injOn fun _ _ ↦ Option.some.inj) =
      Finsupp.single k n := by
  ext l; simp [Finsupp.single_apply]

private lemma comapDomain_some_add (m₁ m₂ : Option ℕ →₀ ℕ) :
    (m₁ + m₂).comapDomain some (Function.Injective.injOn fun _ _ ↦ Option.some.inj) =
      m₁.comapDomain some (Function.Injective.injOn fun _ _ ↦ Option.some.inj) +
        m₂.comapDomain some (Function.Injective.injOn fun _ _ ↦ Option.some.inj) := by
  ext l; simp

private lemma orderedEval_eq_sum_subset {R : Type u} [CommRing R] {𝒜 : Type v} [Ring 𝒜]
    [Algebra R 𝒜] (lam : R) (c : ℕ → 𝒜) (p : MvPolynomial (Option ℕ) ℤ)
    {s : Finset (Option ℕ →₀ ℕ)} (hs : p.support ⊆ s) :
    orderedEval lam c p =
      ∑ m ∈ s, algebraMap R 𝒜 (((p.coeff m : ℤ) : R) * lam ^ m none) *
        orderedMonomialProd c
          (m.comapDomain some (Function.Injective.injOn fun _ _ ↦ Option.some.inj)) := by
  rw [orderedEval]
  refine Finset.sum_subset hs fun m _ hm ↦ ?_
  have hc0 : p.coeff m = 0 := MvPolynomial.notMem_support_iff.mp hm
  simp [hc0]

@[simp] theorem orderedEval_zero {R : Type u} [CommRing R] {𝒜 : Type v} [Ring 𝒜] [Algebra R 𝒜]
    (lam : R) (c : ℕ → 𝒜) :
    orderedEval lam c (0 : MvPolynomial (Option ℕ) ℤ) = 0 := by
  simp [orderedEval]

@[simp] theorem orderedEval_add {R : Type u} [CommRing R] {𝒜 : Type v} [Ring 𝒜] [Algebra R 𝒜]
    (lam : R) (c : ℕ → 𝒜) (p q : MvPolynomial (Option ℕ) ℤ) :
    orderedEval lam c (p + q) = orderedEval lam c p + orderedEval lam c q := by
  classical
  let s := p.support ∪ q.support
  have hpq : (p + q).support ⊆ s := MvPolynomial.support_add
  rw [orderedEval_eq_sum_subset lam c (p + q) hpq,
    orderedEval_eq_sum_subset lam c p Finset.subset_union_left,
    orderedEval_eq_sum_subset lam c q Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [show (p + q).coeff m = p.coeff m + q.coeff m from by
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply],
    Int.cast_add, add_mul, map_add, add_mul]

@[simp] theorem orderedEval_neg {R : Type u} [CommRing R] {𝒜 : Type v} [Ring 𝒜] [Algebra R 𝒜]
    (lam : R) (c : ℕ → 𝒜) (p : MvPolynomial (Option ℕ) ℤ) :
    orderedEval lam c (-p) = -orderedEval lam c p := by
  apply eq_neg_of_add_eq_zero_left
  rw [← orderedEval_add, neg_add_cancel, orderedEval_zero]

@[simp] theorem orderedEval_sub {R : Type u} [CommRing R] {𝒜 : Type v} [Ring 𝒜] [Algebra R 𝒜]
    (lam : R) (c : ℕ → 𝒜) (p q : MvPolynomial (Option ℕ) ℤ) :
    orderedEval lam c (p - q) = orderedEval lam c p - orderedEval lam c q := by
  rw [sub_eq_add_neg, orderedEval_add, orderedEval_neg, sub_eq_add_neg]

theorem orderedEval_sum {ι : Type*} (s : Finset ι) {R : Type u} [CommRing R]
    {𝒜 : Type v} [Ring 𝒜] [Algebra R 𝒜] (lam : R) (c : ℕ → 𝒜)
    (f : ι → MvPolynomial (Option ℕ) ℤ) :
    orderedEval lam c (∑ i ∈ s, f i) = ∑ i ∈ s, orderedEval lam c (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, orderedEval_add, ih]

theorem orderedEval_monomial {R : Type u} [CommRing R] {𝒜 : Type v} [Ring 𝒜] [Algebra R 𝒜]
    (lam : R) (c : ℕ → 𝒜) (m : Option ℕ →₀ ℕ) (z : ℤ) :
    orderedEval lam c (MvPolynomial.monomial m z) =
      algebraMap R 𝒜 ((z : R) * lam ^ m none) *
        orderedMonomialProd c
          (m.comapDomain some (Function.Injective.injOn fun _ _ ↦ Option.some.inj)) := by
  rw [orderedEval]
  by_cases hz : z = 0
  · subst hz; simp
  · have hsupp : (MvPolynomial.monomial m z).support = {m} := by
      simp [MvPolynomial.support_monomial, hz]
    rw [hsupp, Finset.sum_singleton, MvPolynomial.coeff_monomial, ite_eq_left rfl]

theorem orderedEval_C {R : Type u} [CommRing R] {𝒜 : Type v} [Ring 𝒜] [Algebra R 𝒜]
    (lam : R) (c : ℕ → 𝒜) (z : ℤ) :
    orderedEval lam c (MvPolynomial.C z) = (z : 𝒜) := by
  rw [MvPolynomial.C_apply, orderedEval_monomial, Finsupp.coe_zero, Pi.zero_apply, pow_zero,
    mul_one, comapDomain_some_zero, orderedMonomialProd, Finsupp.support_zero, Finset.sort_empty,
    List.map_nil, List.prod_nil, mul_one, map_intCast]

@[simp] theorem orderedEval_intCast {R : Type u} [CommRing R] {𝒜 : Type v} [Ring 𝒜] [Algebra R 𝒜]
    (lam : R) (c : ℕ → 𝒜) (z : ℤ) :
    orderedEval lam c (z : MvPolynomial (Option ℕ) ℤ) = (z : 𝒜) := by
  simpa using orderedEval_C lam c z

@[simp] theorem orderedEval_one {R : Type u} [CommRing R] {𝒜 : Type v} [Ring 𝒜] [Algebra R 𝒜]
    (lam : R) (c : ℕ → 𝒜) :
    orderedEval lam c (1 : MvPolynomial (Option ℕ) ℤ) = 1 := by
  rw [← MvPolynomial.C_1, orderedEval_C, Int.cast_one]

@[simp] theorem orderedEval_X_none {R : Type u} [CommRing R] {𝒜 : Type v} [Ring 𝒜] [Algebra R 𝒜]
    (lam : R) (c : ℕ → 𝒜) :
    orderedEval lam c (MvPolynomial.X none) = algebraMap R 𝒜 lam := by
  rw [MvPolynomial.X, orderedEval_monomial, Finsupp.single_eq_same, pow_one,
    Int.cast_one, one_mul, comapDomain_some_single_none, orderedMonomialProd,
    Finsupp.support_zero, Finset.sort_empty, List.map_nil, List.prod_nil, mul_one]

@[simp] theorem orderedEval_X_some {R : Type u} [CommRing R] {𝒜 : Type v} [Ring 𝒜] [Algebra R 𝒜]
    (lam : R) (c : ℕ → 𝒜) (k : ℕ) :
    orderedEval lam c (MvPolynomial.X (some k)) = c k := by
  rw [MvPolynomial.X, orderedEval_monomial, Finsupp.single_eq_of_ne (by simp), pow_zero,
    Int.cast_one, mul_one, map_one, one_mul, comapDomain_some_single_some,
    orderedMonomialProd, Finsupp.support_single,
    Finset.sort_singleton, List.map_singleton, List.prod_singleton, Finsupp.single_eq_same,
    pow_one]
  exact one_ne_zero

/-- Left multiplication by `MvPolynomial.C z` commutes with `orderedEval`. -/
theorem orderedEval_C_mul {R : Type u} [CommRing R] {𝒜 : Type v} [Ring 𝒜] [Algebra R 𝒜]
    (lam : R) (c : ℕ → 𝒜) (z : ℤ) (p : MvPolynomial (Option ℕ) ℤ) :
    orderedEval lam c (MvPolynomial.C z * p) = (z : 𝒜) * orderedEval lam c p := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => rw [mul_add, orderedEval_add, orderedEval_add, hp, hq, mul_add]
  | monomial m r =>
    rw [MvPolynomial.C_mul_monomial, orderedEval_monomial, orderedEval_monomial,
      Int.cast_mul, mul_assoc (z : R), map_mul, map_intCast, mul_assoc]

/-- Left multiplication by `MvPolynomial.X none` multiplies `orderedEval` on the left by
`algebraMap R 𝒜 lam`. -/
theorem orderedEval_X_none_mul {R : Type u} [CommRing R] {𝒜 : Type v} [Ring 𝒜] [Algebra R 𝒜]
    (lam : R) (c : ℕ → 𝒜) (p : MvPolynomial (Option ℕ) ℤ) :
    orderedEval lam c (MvPolynomial.X none * p) = algebraMap R 𝒜 lam * orderedEval lam c p := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => rw [mul_add, orderedEval_add, orderedEval_add, hp, hq, mul_add]
  | monomial m r =>
    rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, orderedEval_monomial,
      orderedEval_monomial, Finsupp.add_apply, Finsupp.single_eq_same, pow_add, pow_one,
      comapDomain_some_add, comapDomain_some_single_none, zero_add]
    have hmul : (r : R) * (lam * lam ^ m none) = lam * ((r : R) * lam ^ m none) := by ring
    rw [hmul, map_mul, mul_assoc]

private lemma sort_ge_cons_of_lt {s : Finset ℕ} {k : ℕ} (hk : ∀ l ∈ s, l < k) :
    (insert k s).sort (· ≥ ·) = k :: s.sort (· ≥ ·) := by
  have hk_not : k ∉ s := fun hmem ↦ lt_irrefl k (hk k hmem)
  rw [← Finset.cons_eq_insert k s hk_not]
  exact Finset.sort_cons (· ≥ ·) (fun l hl ↦ le_of_lt (hk l hl)) hk_not

private lemma sort_ge_head_of_max {s : Finset ℕ} {k : ℕ} (hkmem : k ∈ s)
    (hk : ∀ l ∈ s, l ≤ k) :
    ∃ tail, s.sort (· ≥ ·) = k :: tail ∧ k ∉ tail := by
  have hperm := sort_ge_cons_of_lt (s := s.erase k) (k := k) fun l hl ↦ by
    rcases Finset.mem_erase.mp hl with ⟨hne, hmem⟩
    exact lt_of_le_of_ne (hk l hmem) hne
  rw [Finset.insert_erase hkmem] at hperm
  refine ⟨(s.erase k).sort (· ≥ ·), hperm, ?_⟩
  simp [Finset.mem_sort]

private lemma orderedMonomialProd_add_single_of_le {𝒜 : Type v} [Ring 𝒜] (c : ℕ → 𝒜)
    {m : ℕ →₀ ℕ} {k : ℕ} (hle : ∀ l ∈ m.support, l ≤ k) :
    orderedMonomialProd c (Finsupp.single k 1 + m) = c k * orderedMonomialProd c m := by
  classical
  by_cases hmem : k ∈ m.support
  · have hm0 : m k ≠ 0 := Finsupp.mem_support_iff.mp hmem
    have hsupp : (Finsupp.single k 1 + m : ℕ →₀ ℕ).support = m.support := by
      ext l
      simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply]
      by_cases hlk : k = l
      · subst hlk
        simp [hm0]
      · simp [hlk]
    obtain ⟨tail, hsort, hnot⟩ := sort_ge_head_of_max hmem hle
    have htail : ∀ l ∈ tail, (Finsupp.single k 1 + m : ℕ →₀ ℕ) l = m l := fun l hl ↦ by
      have hne : l ≠ k := fun heq ↦ hnot (heq ▸ hl)
      simp [hne.symm]
    simp only [orderedMonomialProd, hsupp, hsort, List.map_cons, List.prod_cons,
      Finsupp.add_apply, Finsupp.single_eq_same, add_comm 1 (m k), pow_succ']
    have hmap : List.map (fun l ↦ c l ^ (Finsupp.single k 1 + m : ℕ →₀ ℕ) l) tail =
        List.map (fun l ↦ c l ^ m l) tail :=
      List.map_congr_left fun l hl ↦ congrArg (c l ^ ·) (htail l hl)
    change c k * c k ^ m k *
        (List.map (fun l ↦ c l ^ (Finsupp.single k 1 + m : ℕ →₀ ℕ) l) tail).prod =
      c k * (c k ^ m k * (List.map (fun l ↦ c l ^ m l) tail).prod)
    rw [hmap, mul_assoc]
  · have hm0 : m k = 0 := Finsupp.notMem_support_iff.mp hmem
    have hlt : ∀ l ∈ m.support, l < k := fun l hl ↦
      lt_of_le_of_ne (hle l hl) fun heq ↦ hmem (heq ▸ hl)
    have hsupp : (Finsupp.single k 1 + m : ℕ →₀ ℕ).support = insert k m.support := by
      ext l
      simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply,
        Finset.mem_insert]
      by_cases hlk : k = l
      · subst hlk
        simp [hm0]
      · simp [hlk, Ne.symm hlk]
    have htail : ∀ l ∈ m.support.sort (· ≥ ·),
        (Finsupp.single k 1 + m : ℕ →₀ ℕ) l = m l := fun l hl ↦ by
      have hne : l ≠ k := ne_of_lt (hlt l ((Finset.mem_sort _).mp hl))
      simp [hne.symm]
    simp only [orderedMonomialProd, hsupp, sort_ge_cons_of_lt hlt, List.map_cons, List.prod_cons,
      Finsupp.add_apply, Finsupp.single_eq_same, hm0, add_zero, pow_one]
    have hmap : List.map (fun l ↦ c l ^ (Finsupp.single k 1 + m : ℕ →₀ ℕ) l)
          (m.support.sort (· ≥ ·)) =
        List.map (fun l ↦ c l ^ m l) (m.support.sort (· ≥ ·)) :=
      List.map_congr_left fun l hl ↦ congrArg (c l ^ ·) (htail l hl)
    change c k * (List.map (fun l ↦ c l ^ (Finsupp.single k 1 + m : ℕ →₀ ℕ) l)
        (m.support.sort (· ≥ ·))).prod =
      c k * (List.map (fun l ↦ c l ^ m l) (m.support.sort (· ≥ ·))).prod
    rw [hmap]

/-- Left multiplication by `MvPolynomial.X (some k)` multiplies `orderedEval` on the left by
`c k` whenever every variable `some l` appearing in `p` satisfies `l ≤ k`. -/
theorem orderedEval_X_some_mul_of_le {R : Type u} [CommRing R] {𝒜 : Type v} [Ring 𝒜] [Algebra R 𝒜]
    (lam : R) (c : ℕ → 𝒜) {k : ℕ} {p : MvPolynomial (Option ℕ) ℤ}
    (hle : ∀ m ∈ p.support, ∀ l : ℕ, m (some l) ≠ 0 → l ≤ k) :
    orderedEval lam c (MvPolynomial.X (some k) * p) = c k * orderedEval lam c p := by
  conv_lhs => rw [MvPolynomial.as_sum p, Finset.mul_sum]
  conv_rhs => rw [MvPolynomial.as_sum p]
  rw [orderedEval_sum, orderedEval_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, orderedEval_monomial,
    orderedEval_monomial, Finsupp.add_apply, Finsupp.single_eq_of_ne (by simp), zero_add,
    comapDomain_some_add, comapDomain_some_single_some]
  have hle_m : ∀ l ∈ (m.comapDomain some
      (Function.Injective.injOn fun _ _ ↦ Option.some.inj)).support, l ≤ k := by
    intro l hl
    rw [Finsupp.mem_support_iff, Finsupp.comapDomain_apply] at hl
    exact hle m hm l hl
  rw [orderedMonomialProd_add_single_of_le c hle_m, ← mul_assoc, ← mul_assoc,
    Algebra.commutes _ (c k), mul_assoc]

/-- Any `R`-algebra homomorphism `φ : 𝒜 →ₐ[R] ℬ` commutes with `orderedEval`. -/
theorem orderedEval_algHom {R : Type u} [CommRing R] {𝒜 : Type v} {ℬ : Type*}
    [Ring 𝒜] [Algebra R 𝒜] [Ring ℬ] [Algebra R ℬ] (φ : 𝒜 →ₐ[R] ℬ)
    (lam : R) (c : ℕ → 𝒜) (p : MvPolynomial (Option ℕ) ℤ) :
    φ (orderedEval lam c p) = orderedEval lam (φ ∘ c) p := by
  conv_lhs => rw [MvPolynomial.as_sum p]
  conv_rhs => rw [MvPolynomial.as_sum p]
  rw [orderedEval_sum, orderedEval_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [orderedEval_monomial, orderedEval_monomial, map_mul, AlgHom.commutes]
  congr 1
  simp only [orderedMonomialProd, map_list_prod, List.map_map, Function.comp_def, map_pow]

private lemma list_prod_eq_noncommProd {𝒜 : Type v} [Ring 𝒜] (g : ℕ → 𝒜)
    (hg : ∀ i j : ℕ, Commute (g i) (g j)) (s : List ℕ) (hs : s.Nodup) :
    (s.map g).prod = s.toFinset.noncommProd g fun i _ j _ _ ↦ hg i j := by
  classical
  induction s with
  | nil => simp
  | cons a t ih =>
    rcases List.nodup_cons.mp hs with ⟨ha, ht⟩
    have hta : a ∉ t.toFinset := by simpa using ha
    rw [List.map_cons, List.prod_cons, ih ht, List.toFinset_cons]
    symm
    exact Finset.noncommProd_insert_of_notMem t.toFinset a g _ hta

/-- When all operators `c i` commute pairwise, `orderedEval lam c` preserves products. -/
theorem orderedEval_mul_of_comm {R : Type u} [CommRing R] {𝒜 : Type v} [Ring 𝒜] [Algebra R 𝒜]
    (lam : R) {c : ℕ → 𝒜} (hcomm : ∀ i j : ℕ, Commute (c i) (c j))
    (p q : MvPolynomial (Option ℕ) ℤ) :
    orderedEval lam c (p * q) = orderedEval lam c p * orderedEval lam c q := by
  let S : Set 𝒜 := Set.range c
  let B := Algebra.adjoin R S
  have hScomm : ∀ x ∈ S, ∀ y ∈ S, Commute x y := by
    rintro x ⟨i, rfl⟩ y ⟨j, rfl⟩
    exact hcomm i j
  have hBcomm : ∀ x y : B, x * y = y * x := by
    intro x y
    apply Subtype.ext
    change (x : 𝒜) * (y : 𝒜) = (y : 𝒜) * (x : 𝒜)
    refine Algebra.adjoin_induction (p := fun a _ ↦ a * (y : 𝒜) = (y : 𝒜) * a) ?_ ?_ ?_ ?_ x.2
    · intro a ha
      refine Algebra.adjoin_induction (p := fun b _ ↦ a * b = b * a) ?_ ?_ ?_ ?_ y.2
      · intro b hb; exact (hScomm a ha b hb).eq
      · intro r; exact (Algebra.commutes r a).symm
      · intro b₁ b₂ _ _ hb₁ hb₂; rw [mul_add, add_mul, hb₁, hb₂]
      · intro b₁ b₂ _ _ hb₁ hb₂; rw [← mul_assoc, hb₁, mul_assoc, hb₂, ← mul_assoc]
    · intro r; exact Algebra.commutes r (y : 𝒜)
    · intro a₁ a₂ _ _ ha₁ ha₂; rw [add_mul, mul_add, ha₁, ha₂]
    · intro a₁ a₂ _ _ ha₁ ha₂; rw [mul_assoc, ha₂, ← mul_assoc, ha₁, mul_assoc]
  let instCommB : CommRing B :=
    { (inferInstance : Ring B) with
      mul_comm := hBcomm }
  let v : Option ℕ → B := fun o ↦ match o with
    | none => algebraMap R B lam
    | some l => ⟨c l, Algebra.subset_adjoin ⟨l, rfl⟩⟩
  let φ : MvPolynomial (Option ℕ) ℤ →+* B := MvPolynomial.eval₂Hom (Int.castRingHom B) v
  have hprod_eq_sort : ∀ m : ℕ →₀ ℕ,
      ((∏ l ∈ m.support, (⟨c l, Algebra.subset_adjoin ⟨l, rfl⟩⟩ : B) ^ m l : B) : 𝒜) =
        orderedMonomialProd c m := by
    intro m
    have hsort_eq : (m.support.sort (· ≥ ·)).toFinset = m.support := by
      ext l; simp
    have hl := list_prod_eq_noncommProd (fun l ↦ c l ^ m l)
      (fun i j ↦ (hcomm i j).pow_left _ |>.pow_right _) (m.support.sort (· ≥ ·))
      (Finset.sort_nodup _ _)
    rw [orderedMonomialProd, hl, hsort_eq]
    have hfin : ∀ s : Finset ℕ,
        ((∏ l ∈ s, (⟨c l, Algebra.subset_adjoin ⟨l, rfl⟩⟩ : B) ^ m l : B) : 𝒜) =
          s.noncommProd (fun l ↦ c l ^ m l)
            fun i _ j _ _ ↦ (hcomm i j).pow_left _ |>.pow_right _ := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        rw [Finset.prod_empty, Subalgebra.coe_one]
        exact (Finset.noncommProd_empty _ _).symm
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Subalgebra.coe_mul, Subalgebra.coe_pow, ih]
        exact (Finset.noncommProd_insert_of_notMem s a (fun l ↦ c l ^ m l) _ ha).symm
    exact hfin m.support
  have hval : ∀ f : MvPolynomial (Option ℕ) ℤ, orderedEval lam c f = (φ f : 𝒜) := by
    intro f
    conv_lhs => rw [MvPolynomial.as_sum f]
    rw [orderedEval_sum]
    conv_rhs => rw [MvPolynomial.as_sum f, map_sum]
    push_cast
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [orderedEval_monomial]
    simp only [φ, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial]
    let m' : ℕ →₀ ℕ :=
      m.comapDomain some (Function.Injective.injOn fun _ _ ↦ Option.some.inj)
    have hprod_fin :
        (Finsupp.prod m fun x k ↦ v x ^ k) =
          algebraMap R B (lam ^ m none) *
            ∏ l ∈ m'.support, (⟨c l, Algebra.subset_adjoin ⟨l, rfl⟩⟩ : B) ^ m' l := by
      rw [Finsupp.prod]
      by_cases hnone : none ∈ m.support
      · have hsplit := (Finset.mul_prod_erase m.support (fun x ↦ v x ^ m x) hnone).symm
        rw [hsplit]
        congr 1
        · simp [v, map_pow]
        · refine Finset.prod_bij (fun o _ ↦ o.getD 0) ?_ ?_ ?_ ?_
          · intro o ho
            rcases Finset.mem_erase.mp ho with ⟨hne, hm⟩
            cases o with
            | none => contradiction
            | some l =>
              simp only [Option.getD_some, m', Finsupp.mem_support_iff,
                Finsupp.comapDomain_apply]
              exact Finsupp.mem_support_iff.mp hm
          · intro o₁ ho₁ o₂ ho₂ heq
            rcases Finset.mem_erase.mp ho₁ with ⟨h1, _⟩
            rcases Finset.mem_erase.mp ho₂ with ⟨h2, _⟩
            cases o₁ <;> cases o₂ <;> simp_all
          · intro l hl
            refine ⟨some l, Finset.mem_erase.mpr ⟨by simp, ?_⟩, rfl⟩
            simp only [m', Finsupp.mem_support_iff, Finsupp.comapDomain_apply] at hl
            exact Finsupp.mem_support_iff.mpr hl
          · intro o ho
            rcases Finset.mem_erase.mp ho with ⟨hne, _⟩
            cases o with
            | none => contradiction
            | some l => rfl
      · have hm0 : m none = 0 := Finsupp.notMem_support_iff.mp hnone
        simp only [hm0, pow_zero, map_one, one_mul]
        refine Finset.prod_bij (fun o _ ↦ o.getD 0) ?_ ?_ ?_ ?_
        · intro o ho
          cases o with
          | none => exact (hnone ho).elim
          | some l =>
            simp only [Option.getD_some, m', Finsupp.mem_support_iff,
              Finsupp.comapDomain_apply]
            exact Finsupp.mem_support_iff.mp ho
        · intro o₁ ho₁ o₂ ho₂ heq
          cases o₁ with
          | none => exact (hnone ho₁).elim
          | some l₁ =>
            cases o₂ with
            | none => exact (hnone ho₂).elim
            | some l₂ => simp_all
        · intro l hl
          refine ⟨some l, ?_, rfl⟩
          simp only [m', Finsupp.mem_support_iff, Finsupp.comapDomain_apply] at hl
          exact Finsupp.mem_support_iff.mpr hl
        · intro o ho
          cases o with
          | none => exact (hnone ho).elim
          | some l => rfl
    rw [hprod_fin, Subalgebra.coe_mul, Subalgebra.coe_mul, Subalgebra.coe_algebraMap,
      hprod_eq_sort m']
    simp only [m', map_mul, map_pow, ← mul_assoc]
    congr 1
    simp [eq_intCast]
  rw [hval (p * q), hval p, hval q, map_mul, Subalgebra.coe_mul]

end OrderedEval

end Papers.arxiv_2606_09015
