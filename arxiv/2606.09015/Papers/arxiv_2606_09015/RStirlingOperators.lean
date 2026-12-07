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
public import PaperLib.Combinatorics.Enumerative.RStirlingFirst

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Degenerate Generalized $r$-Stirling Operators of the First Kind

Non-circular universal polynomial construction and operator theory for the degenerate generalized
$r$-Stirling operators of the first kind $S_{f,\lambda}^{(r)}(n, k, H)$ over associative algebras
and generalized Heisenberg algebras $\mathrm{GHA}_f$.

## Main declarations

- `degRUnivPochhammer`, `rShiftDescUnivPochhammer`, `degGenRStirlingFirstShiftPoly`:
  universal basis polynomials over $\mathbb{Z}[\lambda, c_0, c_1, \dots]$ and non-circular
  coordinates via `monicBasisDecomp`.
- `degGenRStirlingFirstShift`, `degGenRStirlingFirst`: shifted and full degenerate generalized
  $r$-Stirling operators of the first kind, with boundary, diagonal, vanishing, and triangular
  recurrence properties.
- `degGenRStirlingFirst_mul_aDag_pow`, `commute_degGenRStirlingFirst_numberOp`,
  `commute_degGenRStirlingFirst_quantumOpFirst`: shift and commutation identities in
  $\mathrm{GHA}_f$.
- `degFallingFactorial_numberOp_one_eq_sum_degGenRStirlingFirst`, `numberOp_mul_aDag_pow`,
  `degFallingFactorial_numberOp_mul_aDag_pow`, `theorem_3_5`: defining expansion, commutation
  shift, and operational shifting identity.
- `quantumOpFirst_addRight_one`, `degGenRStirlingFirst_addRight_one_zero`: classical Heisenberg
  specialization recovering `Nat.signedRStirlingFirst`.

## Source correspondence

Compiled source `TK_Kim_151.tex` (Section 3, compiled Eqs. (30)--(32), lines 356--376, and
Theorem 3.5, lines 378--383):

- Universal basis construction and defining expansion compiled Eq. (30) (lines 356--359):
  `degGenRStirlingFirstShift`, `degGenRStirlingFirst`,
  `degFallingFactorial_numberOp_one_eq_sum_degGenRStirlingFirst`.
- Commutation shift compiled Eq. (31) (lines 366--369): `numberOp_mul_aDag_pow`,
  `degFallingFactorial_numberOp_mul_aDag_pow`.
- Operational shifting identity Theorem 3.5 / compiled Eq. (32) (lines 371--383): `theorem_3_5`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for Theorem 3.4.
-/

public section

namespace Papers.arxiv_2606_09015

open Finset
open scoped Polynomial

/-! ### Universal polynomial construction for $r$-Stirling operators -/

section UniversalRStirlingPoly

/-- Universal degenerate falling Pochhammer polynomial $(X)_{n, \lambda}$ over
$\mathbb{Z}[\lambda, c_0, c_1, \dots]$ with `Option.none` representing $\lambda$. -/
noncomputable def degRUnivPochhammer (n : ℕ) : (MvPolynomial (Option ℕ) ℤ)[X] :=
  degenerateDescPochhammer (MvPolynomial (Option ℕ) ℤ) (MvPolynomial.X none) n

/-- Definitional unfolding of `degRUnivPochhammer`. -/
theorem degRUnivPochhammer_def (n : ℕ) :
    degRUnivPochhammer n =
      degenerateDescPochhammer (MvPolynomial (Option ℕ) ℤ) (MvPolynomial.X none) n := by
  rw [degRUnivPochhammer]

/-- Monicity and exact degree of `degRUnivPochhammer k`. -/
theorem degRUnivPochhammer_monic_natDegree (k : ℕ) :
    (degRUnivPochhammer k).Monic ∧ (degRUnivPochhammer k).natDegree = k := by
  rw [degRUnivPochhammer_def]
  exact ⟨monic_degenerateDescPochhammer _ k, natDegree_degenerateDescPochhammer _ k⟩

/-- Universal shifted falling Pochhammer polynomial $\prod_{j=0}^{n-1} (X - (c_0 + j))$ over
$\mathbb{Z}[\lambda, c_0, c_1, \dots]$ with `Option.some 0` representing the quantum shift. -/
noncomputable def rShiftDescUnivPochhammer (n : ℕ) : (MvPolynomial (Option ℕ) ℤ)[X] :=
  ∏ j ∈ Finset.range n,
    (Polynomial.X - Polynomial.C (MvPolynomial.X (some 0) + (j : MvPolynomial (Option ℕ) ℤ)))

/-- Definitional unfolding of `rShiftDescUnivPochhammer`. -/
theorem rShiftDescUnivPochhammer_def (n : ℕ) :
    rShiftDescUnivPochhammer n =
      ∏ j ∈ Finset.range n,
        (Polynomial.X -
          Polynomial.C (MvPolynomial.X (some 0) + (j : MvPolynomial (Option ℕ) ℤ))) := by
  rw [rShiftDescUnivPochhammer]

/-- Universal coefficient polynomial for the shifted degenerate generalized $r$-Stirling
operators of the first kind, extracted from the expansion of `rShiftDescUnivPochhammer n` in
the monic basis `degRUnivPochhammer`. -/
noncomputable def degGenRStirlingFirstShiftPoly (n k : ℕ) : MvPolynomial (Option ℕ) ℤ :=
  monicBasisDecomp degRUnivPochhammer degRUnivPochhammer_monic_natDegree
    (rShiftDescUnivPochhammer n) k

/-- Definitional unfolding of `degGenRStirlingFirstShiftPoly`. -/
theorem degGenRStirlingFirstShiftPoly_def (n k : ℕ) :
    degGenRStirlingFirstShiftPoly n k =
      monicBasisDecomp degRUnivPochhammer degRUnivPochhammer_monic_natDegree
        (rShiftDescUnivPochhammer n) k := by
  rw [degGenRStirlingFirstShiftPoly]

private noncomputable def rStirlingPolyAux : ℕ → ℕ → MvPolynomial (Option ℕ) ℤ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, 0 =>
      -(MvPolynomial.X (some 0) + (n : MvPolynomial (Option ℕ) ℤ)) * rStirlingPolyAux n 0
  | n + 1, k + 1 =>
      rStirlingPolyAux n k +
        (((k + 1 : ℕ) : MvPolynomial (Option ℕ) ℤ) * MvPolynomial.X none -
          MvPolynomial.X (some 0) - (n : MvPolynomial (Option ℕ) ℤ)) *
          rStirlingPolyAux n (k + 1)

private lemma rStirlingPolyAux_eq_zero_of_lt :
    ∀ {n k : ℕ}, n < k → rStirlingPolyAux n k = 0
  | 0, 0, h => (Nat.lt_irrefl 0 h).elim
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => (Nat.not_lt_zero _ h).elim
  | n + 1, k + 1, h => by
      have h1 : n < k := Nat.lt_of_succ_lt_succ h
      have h2 : n < k + 1 := Nat.lt_succ_of_lt h1
      simp [rStirlingPolyAux, rStirlingPolyAux_eq_zero_of_lt h1,
        rStirlingPolyAux_eq_zero_of_lt h2]

private lemma rStirlingPolyAux_self : ∀ n : ℕ, rStirlingPolyAux n n = 1
  | 0 => rfl
  | n + 1 => by
      simp [rStirlingPolyAux, rStirlingPolyAux_self n,
        rStirlingPolyAux_eq_zero_of_lt (Nat.lt_succ_self n)]

private def OnlySomeZero (p : MvPolynomial (Option ℕ) ℤ) : Prop :=
  ∀ m ∈ p.support, ∀ l : ℕ, m (some l) ≠ 0 → l ≤ 0

private lemma onlySomeZero_zero : OnlySomeZero 0 := by
  intro m hm
  simp at hm

private lemma onlySomeZero_C (z : ℤ) : OnlySomeZero (MvPolynomial.C z) := by
  classical
  intro m hm l hl
  rw [MvPolynomial.support_C] at hm
  split_ifs at hm
  · simp at hm
  · rw [Finset.mem_singleton] at hm
    subst hm
    simp at hl

private lemma onlySomeZero_natCast (n : ℕ) :
    OnlySomeZero (n : MvPolynomial (Option ℕ) ℤ) := by
  have hc : (n : MvPolynomial (Option ℕ) ℤ) =
      MvPolynomial.C (σ := Option ℕ) (n : ℤ) :=
    (map_natCast (MvPolynomial.C (σ := Option ℕ) (R := ℤ)) n).symm
  rw [hc]
  exact onlySomeZero_C (n : ℤ)

private lemma onlySomeZero_one : OnlySomeZero 1 := by
  simpa using onlySomeZero_C 1

private lemma onlySomeZero_X_none : OnlySomeZero (MvPolynomial.X none) := by
  intro m hm l hl
  rw [MvPolynomial.support_X, Finset.mem_singleton] at hm
  subst hm
  simp at hl

private lemma onlySomeZero_X_some_zero : OnlySomeZero (MvPolynomial.X (some 0)) := by
  intro m hm l hl
  rw [MvPolynomial.support_X, Finset.mem_singleton] at hm
  subst hm
  rw [Finsupp.single_apply] at hl
  have heq : (some 0 : Option ℕ) = some l := by
    by_contra hne
    exact hl (ite_eq_right hne)
  exact le_of_eq (Option.some.inj heq).symm

private lemma onlySomeZero_add {p q : MvPolynomial (Option ℕ) ℤ}
    (hp : OnlySomeZero p) (hq : OnlySomeZero q) : OnlySomeZero (p + q) := by
  classical
  intro m hm l hl
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with hmp | hmq
  · exact hp m hmp l hl
  · exact hq m hmq l hl

private lemma onlySomeZero_neg {p : MvPolynomial (Option ℕ) ℤ}
    (hp : OnlySomeZero p) : OnlySomeZero (-p) := by
  intro m hm l hl
  exact hp m (by simpa using hm) l hl

private lemma onlySomeZero_sub {p q : MvPolynomial (Option ℕ) ℤ}
    (hp : OnlySomeZero p) (hq : OnlySomeZero q) : OnlySomeZero (p - q) := by
  rw [sub_eq_add_neg]
  exact onlySomeZero_add hp (onlySomeZero_neg hq)

private lemma onlySomeZero_mul {p q : MvPolynomial (Option ℕ) ℤ}
    (hp : OnlySomeZero p) (hq : OnlySomeZero q) : OnlySomeZero (p * q) := by
  classical
  intro m hm l hl
  rcases Finset.mem_add.mp (MvPolynomial.support_mul p q hm) with ⟨a, ha, b, hb, rfl⟩
  rw [Finsupp.add_apply] at hl
  by_cases ha0 : a (some l) = 0
  · rw [ha0, zero_add] at hl
    exact hq b hb l hl
  · exact hp a ha l ha0

private lemma rStirlingPolyAux_onlySomeZero : ∀ n k : ℕ, OnlySomeZero (rStirlingPolyAux n k)
  | 0, 0 => onlySomeZero_one
  | 0, _ + 1 => onlySomeZero_zero
  | n + 1, 0 =>
      onlySomeZero_mul
        (onlySomeZero_neg (onlySomeZero_add onlySomeZero_X_some_zero (onlySomeZero_natCast n)))
        (rStirlingPolyAux_onlySomeZero n 0)
  | n + 1, k + 1 =>
      onlySomeZero_add (rStirlingPolyAux_onlySomeZero n k)
        (onlySomeZero_mul
          (onlySomeZero_sub
            (onlySomeZero_sub
              (onlySomeZero_mul (onlySomeZero_natCast (k + 1)) onlySomeZero_X_none)
              onlySomeZero_X_some_zero)
            (onlySomeZero_natCast n))
          (rStirlingPolyAux_onlySomeZero n (k + 1)))

private lemma sum_rStirlingPolyAux_eq (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        Polynomial.C (rStirlingPolyAux n k) * degRUnivPochhammer k =
      rShiftDescUnivPochhammer n := by
  induction n with
  | zero =>
    simp [rStirlingPolyAux, degRUnivPochhammer_def, rShiftDescUnivPochhammer_def]
  | succ n ih =>
    let B := MvPolynomial (Option ℕ) ℤ
    let lam : B := MvPolynomial.X none
    let x₀ : B := MvPolynomial.X (some 0)
    have hsplit_term : ∀ k : ℕ,
        Polynomial.C (rStirlingPolyAux n k) * degRUnivPochhammer k *
          (Polynomial.X - Polynomial.C (x₀ + (n : B))) =
          Polynomial.C (rStirlingPolyAux n k) * degRUnivPochhammer (k + 1) +
            Polynomial.C (((k : B) * lam - x₀ - (n : B)) * rStirlingPolyAux n k) *
              degRUnivPochhammer k := by
      intro k
      have hlin : Polynomial.X - Polynomial.C (x₀ + (n : B)) =
          (Polynomial.X - Polynomial.C ((k : B) * lam)) +
            Polynomial.C ((k : B) * lam - x₀ - (n : B)) := by
        rw [map_sub, map_sub, map_add]
        ring
      have hsucc : degRUnivPochhammer k * (Polynomial.X - Polynomial.C ((k : B) * lam)) =
          degRUnivPochhammer (k + 1) := by
        rw [degRUnivPochhammer_def, degRUnivPochhammer_def,
          ← degenerateDescPochhammer_succ (A := B) lam k]
      calc
        Polynomial.C (rStirlingPolyAux n k) * degRUnivPochhammer k *
            (Polynomial.X - Polynomial.C (x₀ + (n : B)))
            = Polynomial.C (rStirlingPolyAux n k) *
                (degRUnivPochhammer k * (Polynomial.X - Polynomial.C ((k : B) * lam))) +
                (Polynomial.C (rStirlingPolyAux n k) *
                  Polynomial.C ((k : B) * lam - x₀ - (n : B))) *
                  degRUnivPochhammer k := by
              rw [hlin, mul_add]; ring
        _ = Polynomial.C (rStirlingPolyAux n k) * degRUnivPochhammer (k + 1) +
              Polynomial.C (((k : B) * lam - x₀ - (n : B)) * rStirlingPolyAux n k) *
                degRUnivPochhammer k := by
            rw [hsucc, ← map_mul, mul_comm (rStirlingPolyAux n k)]
    have htop :
        Polynomial.C ((((n + 1 : ℕ) : B) * lam - x₀ - (n : B)) * rStirlingPolyAux n (n + 1)) *
            degRUnivPochhammer (n + 1) = 0 := by
      rw [rStirlingPolyAux_eq_zero_of_lt (Nat.lt_succ_self n), mul_zero, map_zero, zero_mul]
    symm
    rw [rShiftDescUnivPochhammer_def, Finset.prod_range_succ, ← rShiftDescUnivPochhammer_def,
      ← ih, Finset.sum_mul]
    change ∑ k ∈ Finset.range (n + 1),
        Polynomial.C (rStirlingPolyAux n k) * degRUnivPochhammer k *
          (Polynomial.X - Polynomial.C (x₀ + (n : B))) = _
    simp_rw [hsplit_term, Finset.sum_add_distrib]
    rw [← add_zero (∑ k ∈ Finset.range (n + 1),
        Polynomial.C (((k : B) * lam - x₀ - (n : B)) * rStirlingPolyAux n k) *
          degRUnivPochhammer k),
      ← htop, ← Finset.sum_range_succ _ (n + 1), Finset.sum_range_succ' _ (n + 1),
      Finset.sum_range_succ' _ (n + 1)]
    have h0 : (((0 : ℕ) : B) * lam - x₀ - (n : B)) * rStirlingPolyAux n 0 =
        rStirlingPolyAux (n + 1) 0 := by
      change (((0 : ℕ) : B) * lam - x₀ - (n : B)) * rStirlingPolyAux n 0 =
        -(x₀ + (n : B)) * rStirlingPolyAux n 0
      rw [Nat.cast_zero]
      ring
    rw [h0, ← add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← add_mul, ← map_add]
    rfl

private lemma degGenRStirlingFirstShiftPoly_eq_aux (n k : ℕ) :
    degGenRStirlingFirstShiftPoly n k = rStirlingPolyAux n k := by
  have huniq := monicBasisDecomp_eq_of_sum degRUnivPochhammer
    degRUnivPochhammer_monic_natDegree (sum_rStirlingPolyAux_eq n)
  by_cases hk : k < n + 1
  · exact huniq.1 k hk
  · have hle : n + 1 ≤ k := Nat.le_of_not_lt hk
    rw [degGenRStirlingFirstShiftPoly, huniq.2 k hle,
      rStirlingPolyAux_eq_zero_of_lt (Nat.lt_of_succ_le hle)]

/-- Base value $1$ for `degGenRStirlingFirstShiftPoly 0 0`. -/
theorem degGenRStirlingFirstShiftPoly_zero_zero :
    degGenRStirlingFirstShiftPoly 0 0 = 1 := by
  rw [degGenRStirlingFirstShiftPoly_eq_aux]; rfl

/-- Boundary vanishing of `degGenRStirlingFirstShiftPoly 0 (k + 1)`. -/
@[simp, grind =] theorem degGenRStirlingFirstShiftPoly_zero_succ (k : ℕ) :
    degGenRStirlingFirstShiftPoly 0 (k + 1) = 0 := by
  rw [degGenRStirlingFirstShiftPoly_eq_aux]; rfl

/-- Column-$0$ recurrence for `degGenRStirlingFirstShiftPoly`. -/
theorem degGenRStirlingFirstShiftPoly_succ_zero (n : ℕ) :
    degGenRStirlingFirstShiftPoly (n + 1) 0 =
      -(MvPolynomial.X (some 0) + (n : MvPolynomial (Option ℕ) ℤ)) *
        degGenRStirlingFirstShiftPoly n 0 := by
  simp only [degGenRStirlingFirstShiftPoly_eq_aux, rStirlingPolyAux]

/-- Triangular recurrence for `degGenRStirlingFirstShiftPoly`. -/
theorem degGenRStirlingFirstShiftPoly_succ_succ (n k : ℕ) :
    degGenRStirlingFirstShiftPoly (n + 1) (k + 1) =
      degGenRStirlingFirstShiftPoly n k +
        (((k + 1 : ℕ) : MvPolynomial (Option ℕ) ℤ) * MvPolynomial.X none -
          MvPolynomial.X (some 0) - (n : MvPolynomial (Option ℕ) ℤ)) *
          degGenRStirlingFirstShiftPoly n (k + 1) := by
  simp only [degGenRStirlingFirstShiftPoly_eq_aux, rStirlingPolyAux]

/-- Vanishing above the diagonal for `degGenRStirlingFirstShiftPoly`. -/
theorem degGenRStirlingFirstShiftPoly_eq_zero_of_lt {n k : ℕ} (h : n < k) :
    degGenRStirlingFirstShiftPoly n k = 0 := by
  rw [degGenRStirlingFirstShiftPoly_eq_aux]
  exact rStirlingPolyAux_eq_zero_of_lt h

/-- Diagonal normalization `degGenRStirlingFirstShiftPoly n n = 1`. -/
@[simp, grind =] theorem degGenRStirlingFirstShiftPoly_self (n : ℕ) :
    degGenRStirlingFirstShiftPoly n n = 1 := by
  rw [degGenRStirlingFirstShiftPoly_eq_aux]
  exact rStirlingPolyAux_self n

/-- Universal polynomial expansion of `rShiftDescUnivPochhammer n` in the monic basis
`degRUnivPochhammer`. -/
theorem sum_degGenRStirlingFirstShiftPoly_eq (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        Polynomial.C (degGenRStirlingFirstShiftPoly n k) * degRUnivPochhammer k =
      rShiftDescUnivPochhammer n := by
  simp_rw [degGenRStirlingFirstShiftPoly_eq_aux]
  exact sum_rStirlingPolyAux_eq n

private lemma degGenRStirlingFirstShiftPoly_onlySomeZero (n k : ℕ) :
    OnlySomeZero (degGenRStirlingFirstShiftPoly n k) := by
  rw [degGenRStirlingFirstShiftPoly_eq_aux]
  exact rStirlingPolyAux_onlySomeZero n k

end UniversalRStirlingPoly

/-! ### Degenerate generalized $r$-Stirling operators of the first kind -/

section RStirlingDefinitions

universe u v

variable {R : Type u} [CommRing R] {𝒜 : Type v} [Ring 𝒜] [Algebra R 𝒜]

private lemma orderedEval_natCast (lam : R) (c : ℕ → 𝒜) (n : ℕ) :
    orderedEval lam c (n : MvPolynomial (Option ℕ) ℤ) = (n : 𝒜) := by
  rw [← Int.cast_natCast n, orderedEval_intCast, Int.cast_natCast]

private lemma orderedEval_natCast_mul (lam : R) (c : ℕ → 𝒜) (m : ℕ)
    (p : MvPolynomial (Option ℕ) ℤ) :
    orderedEval lam c ((m : MvPolynomial (Option ℕ) ℤ) * p) =
      algebraMap R 𝒜 (m : R) * orderedEval lam c p := by
  have hc : (m : MvPolynomial (Option ℕ) ℤ) =
      MvPolynomial.C (σ := Option ℕ) (m : ℤ) :=
    (map_natCast (MvPolynomial.C (σ := Option ℕ) (R := ℤ)) m).symm
  rw [hc, orderedEval_C_mul, Int.cast_natCast, map_natCast]

/-- Shifted degenerate generalized $r$-Stirling operators of the first kind
$S_{f,\lambda}^{(r)}(n + r, k + r, X)$, defined non-circularly by ordered evaluation of
`degGenRStirlingFirstShiftPoly n k` at scalar $\lambda$ and shifted operator $[r]_f(X)$. -/
noncomputable def degGenRStirlingFirstShift (f : Equiv.Perm 𝒜) (lam : R) (r n k : ℕ)
    (x : 𝒜) : 𝒜 :=
  orderedEval lam (fun _ ↦ quantumOpFirst f (r : ℤ) x) (degGenRStirlingFirstShiftPoly n k)

/-- Definitional unfolding of `degGenRStirlingFirstShift`. -/
theorem degGenRStirlingFirstShift_def (f : Equiv.Perm 𝒜) (lam : R) (r n k : ℕ) (x : 𝒜) :
    degGenRStirlingFirstShift f lam r n k x =
      orderedEval lam (fun _ ↦ quantumOpFirst f (r : ℤ) x)
        (degGenRStirlingFirstShiftPoly n k) := by
  rw [degGenRStirlingFirstShift]

/-- Base value $S_{f,\lambda}^{(r)}(r, r, X) = 1$. -/
theorem degGenRStirlingFirstShift_zero_zero (f : Equiv.Perm 𝒜) (lam : R)
    (r : ℕ) (x : 𝒜) :
    degGenRStirlingFirstShift f lam r 0 0 x = 1 := by
  simp [degGenRStirlingFirstShift_def]

/-- Boundary vanishing $S_{f,\lambda}^{(r)}(r, k + 1 + r, X) = 0$. -/
@[simp, grind =] theorem degGenRStirlingFirstShift_zero_succ (f : Equiv.Perm 𝒜) (lam : R)
    (r k : ℕ) (x : 𝒜) :
    degGenRStirlingFirstShift f lam r 0 (k + 1) x = 0 := by
  simp [degGenRStirlingFirstShift_def]

/-- Vanishing above the diagonal $S_{f,\lambda}^{(r)}(n + r, k + r, X) = 0$ for $n < k$. -/
theorem degGenRStirlingFirstShift_eq_zero_of_lt (f : Equiv.Perm 𝒜) (lam : R) (r : ℕ)
    {n k : ℕ} (x : 𝒜) (h : n < k) :
    degGenRStirlingFirstShift f lam r n k x = 0 := by
  rw [degGenRStirlingFirstShift_def, degGenRStirlingFirstShiftPoly_eq_zero_of_lt h,
    orderedEval_zero]

/-- Diagonal normalization $S_{f,\lambda}^{(r)}(n + r, n + r, X) = 1$. -/
@[simp, grind =] theorem degGenRStirlingFirstShift_self (f : Equiv.Perm 𝒜) (lam : R)
    (r n : ℕ) (x : 𝒜) :
    degGenRStirlingFirstShift f lam r n n x = 1 := by
  simp [degGenRStirlingFirstShift_def]

private lemma orderedEval_X_some_zero_mul_shiftPoly (f : Equiv.Perm 𝒜) (lam : R)
    (r n k : ℕ) (x : 𝒜) :
    orderedEval lam (fun _ ↦ quantumOpFirst f (r : ℤ) x)
        (MvPolynomial.X (some 0) * degGenRStirlingFirstShiftPoly n k) =
      quantumOpFirst f (r : ℤ) x * degGenRStirlingFirstShift f lam r n k x := by
  rw [orderedEval_X_some_mul_of_le lam _ (degGenRStirlingFirstShiftPoly_onlySomeZero n k),
    degGenRStirlingFirstShift_def]

/-- Column-$0$ recurrence for `degGenRStirlingFirstShift`, derived via ordered evaluation. -/
theorem degGenRStirlingFirstShift_succ_zero (f : Equiv.Perm 𝒜) (lam : R)
    (r n : ℕ) (x : 𝒜) :
    degGenRStirlingFirstShift f lam r (n + 1) 0 x =
      -(quantumOpFirst f (r : ℤ) x + algebraMap R 𝒜 (n : R)) *
        degGenRStirlingFirstShift f lam r n 0 x := by
  rw [degGenRStirlingFirstShift_def, degGenRStirlingFirstShiftPoly_succ_zero, neg_mul, add_mul,
    orderedEval_neg, orderedEval_add, orderedEval_X_some_zero_mul_shiftPoly,
    orderedEval_natCast_mul, ← degGenRStirlingFirstShift_def, ← add_mul, ← neg_mul]

/-- Triangular recurrence for `degGenRStirlingFirstShift`, derived via ordered evaluation. -/
theorem degGenRStirlingFirstShift_succ_succ (f : Equiv.Perm 𝒜) (lam : R)
    (r n k : ℕ) (x : 𝒜) :
    degGenRStirlingFirstShift f lam r (n + 1) (k + 1) x =
      degGenRStirlingFirstShift f lam r n k x +
        (algebraMap R 𝒜 (((k + 1 : ℕ) : R) * lam) -
          quantumOpFirst f (r : ℤ) x - algebraMap R 𝒜 (n : R)) *
          degGenRStirlingFirstShift f lam r n (k + 1) x := by
  rw [degGenRStirlingFirstShift_def, degGenRStirlingFirstShiftPoly_succ_succ, orderedEval_add,
    ← degGenRStirlingFirstShift_def, sub_mul, sub_mul,
    mul_assoc ((k + 1 : ℕ) : MvPolynomial (Option ℕ) ℤ), orderedEval_sub, orderedEval_sub,
    orderedEval_natCast_mul, orderedEval_X_none_mul, orderedEval_X_some_zero_mul_shiftPoly,
    orderedEval_natCast_mul, ← degGenRStirlingFirstShift_def, ← mul_assoc, ← map_mul,
    ← sub_mul, ← sub_mul]

/-- Degenerate generalized $r$-Stirling operators of the first kind $S_{f,\lambda}^{(r)}(n, k, X)$,
vanishing whenever $n < r$ or $k < r$ and agreeing with `degGenRStirlingFirstShift` via
$S_{f,\lambda}^{(r)}(n + r, k + r, X)$ for $r \le n$ and $r \le k$. -/
noncomputable def degGenRStirlingFirst (f : Equiv.Perm 𝒜) (lam : R) (r n k : ℕ)
    (x : 𝒜) : 𝒜 :=
  if r ≤ n ∧ r ≤ k then degGenRStirlingFirstShift f lam r (n - r) (k - r) x else 0

/-- Definitional unfolding of `degGenRStirlingFirst`. -/
theorem degGenRStirlingFirst_def (f : Equiv.Perm 𝒜) (lam : R) (r n k : ℕ) (x : 𝒜) :
    degGenRStirlingFirst f lam r n k x =
      if r ≤ n ∧ r ≤ k then degGenRStirlingFirstShift f lam r (n - r) (k - r) x else 0 := by
  rw [degGenRStirlingFirst]

/-- Index-shifted equivalence
$S_{f,\lambda}^{(r)}(n + r, k + r, X) = \mathrm{degGenRStirlingFirstShift}\;f\;\lambda\;r\;n\;k\;X$.
-/
theorem degGenRStirlingFirst_add_r (f : Equiv.Perm 𝒜) (lam : R) (r n k : ℕ) (x : 𝒜) :
    degGenRStirlingFirst f lam r (n + r) (k + r) x =
      degGenRStirlingFirstShift f lam r n k x := by
  rw [degGenRStirlingFirst_def, ite_eq_left ⟨Nat.le_add_left r n, Nat.le_add_left r k⟩,
    Nat.add_sub_cancel, Nat.add_sub_cancel]

/-- Diagonal normalization $S_{f,\lambda}^{(r)}(n, n, X) = 1$ for $r \le n$. -/
theorem degGenRStirlingFirst_self (f : Equiv.Perm 𝒜) (lam : R) {r n : ℕ} (hrn : r ≤ n)
    (x : 𝒜) :
    degGenRStirlingFirst f lam r n n x = 1 := by
  rw [degGenRStirlingFirst_def, ite_eq_left ⟨hrn, hrn⟩, degGenRStirlingFirstShift_self]

/-- Base diagonal evaluation $S_{f,\lambda}^{(r)}(r, r, X) = 1$. -/
@[simp, grind =] theorem degGenRStirlingFirst_self_self (f : Equiv.Perm 𝒜) (lam : R)
    (r : ℕ) (x : 𝒜) :
    degGenRStirlingFirst f lam r r r x = 1 :=
  degGenRStirlingFirst_self f lam le_rfl x

/-- Vanishing above the main diagonal $S_{f,\lambda}^{(r)}(n, k, X) = 0$ for $n < k$. -/
theorem degGenRStirlingFirst_eq_zero_of_lt (f : Equiv.Perm 𝒜) (lam : R) (r : ℕ)
    {n k : ℕ} (x : 𝒜) (h : n < k) :
    degGenRStirlingFirst f lam r n k x = 0 := by
  rw [degGenRStirlingFirst_def]
  split_ifs with hle
  · exact degGenRStirlingFirstShift_eq_zero_of_lt f lam r x (by omega)
  · rfl

/-- Vanishing for $n < r$: $S_{f,\lambda}^{(r)}(n, k, X) = 0$. -/
theorem degGenRStirlingFirst_eq_zero_of_lt_left (f : Equiv.Perm 𝒜) (lam : R) {r n k : ℕ}
    (x : 𝒜) (h : n < r) :
    degGenRStirlingFirst f lam r n k x = 0 := by
  rw [degGenRStirlingFirst_def, ite_eq_right (by omega)]

/-- Vanishing for $k < r$: $S_{f,\lambda}^{(r)}(n, k, X) = 0$. -/
theorem degGenRStirlingFirst_eq_zero_of_lt_right (f : Equiv.Perm 𝒜) (lam : R) {r n k : ℕ}
    (x : 𝒜) (h : k < r) :
    degGenRStirlingFirst f lam r n k x = 0 := by
  rw [degGenRStirlingFirst_def, ite_eq_right (by omega)]

/-- Shifted column-$r$ recurrence
$S_{f,\lambda}^{(r)}(n + 1 + r, r, X) = -([r]_f(X) + n) S_{f,\lambda}^{(r)}(n + r, r, X)$. -/
theorem degGenRStirlingFirst_succ_zero_add_r (f : Equiv.Perm 𝒜) (lam : R) (r n : ℕ)
    (x : 𝒜) :
    degGenRStirlingFirst f lam r (n + 1 + r) r x =
      -(quantumOpFirst f (r : ℤ) x + algebraMap R 𝒜 (n : R)) *
        degGenRStirlingFirst f lam r (n + r) r x := by
  have hlhs := degGenRStirlingFirst_add_r f lam r (n + 1) 0 x
  have hrhs := degGenRStirlingFirst_add_r f lam r n 0 x
  rw [zero_add] at hlhs hrhs
  rw [hlhs, hrhs, degGenRStirlingFirstShift_succ_zero]

/-- Triangular recurrence for `degGenRStirlingFirst` when $r \le n$. -/
theorem degGenRStirlingFirst_succ_succ_of_le (f : Equiv.Perm 𝒜) (lam : R) {r n : ℕ}
    (hrn : r ≤ n) (k : ℕ) (x : 𝒜) :
    degGenRStirlingFirst f lam r (n + 1) (k + 1) x =
      degGenRStirlingFirst f lam r n k x +
        (algebraMap R 𝒜 (((k + 1 - r : ℕ) : R) * lam) -
          quantumOpFirst f (r : ℤ) x - algebraMap R 𝒜 ((n - r : ℕ) : R)) *
          degGenRStirlingFirst f lam r n (k + 1) x := by
  rcases lt_trichotomy (k + 1) r with hlt | heq | hgt
  · rw [degGenRStirlingFirst_eq_zero_of_lt_right f lam x hlt,
      degGenRStirlingFirst_eq_zero_of_lt_right f lam x (by omega),
      degGenRStirlingFirst_eq_zero_of_lt_right f lam x hlt]
    simp
  · have hkr : k < r := by omega
    rw [degGenRStirlingFirst_eq_zero_of_lt_right f lam x hkr, zero_add]
    have hdiff0 : k + 1 - r = 0 := by omega
    rw [hdiff0, Nat.cast_zero, zero_mul, map_zero, zero_sub]
    rw [degGenRStirlingFirst_def, ite_eq_left ⟨by omega, by omega⟩,
      degGenRStirlingFirst_def, ite_eq_left ⟨hrn, by omega⟩]
    rw [show n + 1 - r = (n - r) + 1 by omega, show k + 1 - r = 0 by omega,
      degGenRStirlingFirstShift_succ_zero]
    congr 1
    abel
  · have hrk : r ≤ k := by omega
    rw [degGenRStirlingFirst_def, ite_eq_left ⟨by omega, by omega⟩,
      degGenRStirlingFirst_def, ite_eq_left ⟨hrn, hrk⟩,
      degGenRStirlingFirst_def, ite_eq_left ⟨hrn, by omega⟩]
    rw [show n + 1 - r = (n - r) + 1 by omega, show k + 1 - r = (k - r) + 1 by omega,
      degGenRStirlingFirstShift_succ_succ]

end RStirlingDefinitions

/-! ### Commutation, defining expansion, and operational shifting identity -/

section RStirlingAndTheorem35

universe u v

variable {R : Type u} [CommRing R] {𝒜 : Type v} [Ring 𝒜] [Algebra R 𝒜]
variable {a aDag H : 𝒜} {f : Equiv.Perm 𝒜}

private lemma degGenRStirlingFirstShift_mul_eq_mul_of (lam : R) {r : ℕ} {x₁ x₂ y : 𝒜}
    (hxy : quantumOpFirst f (r : ℤ) x₁ * y = y * quantumOpFirst f (r : ℤ) x₂) :
    ∀ n k : ℕ,
      degGenRStirlingFirstShift f lam r n k x₁ * y =
        y * degGenRStirlingFirstShift f lam r n k x₂
  | 0, 0 => by simp
  | 0, _ + 1 => by simp
  | n + 1, 0 => by
      have ih := degGenRStirlingFirstShift_mul_eq_mul_of lam hxy n 0
      rw [degGenRStirlingFirstShift_succ_zero, degGenRStirlingFirstShift_succ_zero, mul_assoc, ih,
        ← mul_assoc, ← mul_assoc]
      congr 1
      rw [neg_mul, mul_neg, add_mul, mul_add, hxy, Algebra.commutes _ y]
  | n + 1, k + 1 => by
      have ih1 := degGenRStirlingFirstShift_mul_eq_mul_of lam hxy n k
      have ih2 := degGenRStirlingFirstShift_mul_eq_mul_of lam hxy n (k + 1)
      rw [degGenRStirlingFirstShift_succ_succ, degGenRStirlingFirstShift_succ_succ, add_mul,
        mul_add, ih1, mul_assoc, ih2, ← mul_assoc, ← mul_assoc]
      congr 2
      rw [sub_mul, sub_mul, mul_sub, mul_sub, Algebra.commutes _ y, hxy, Algebra.commutes _ y]

private lemma degGenRStirlingFirst_mul_eq_mul_of (lam : R) {r : ℕ} {x₁ x₂ y : 𝒜}
    (hxy : quantumOpFirst f (r : ℤ) x₁ * y = y * quantumOpFirst f (r : ℤ) x₂) (n k : ℕ) :
    degGenRStirlingFirst f lam r n k x₁ * y = y * degGenRStirlingFirst f lam r n k x₂ := by
  rw [degGenRStirlingFirst_def, degGenRStirlingFirst_def]
  split_ifs
  · exact degGenRStirlingFirstShift_mul_eq_mul_of lam hxy (n - r) (k - r)
  · simp

/-- Shift of $S_{f,\lambda}^{(r)}(n, k, f^j(H))$ past $(a^\dagger)^m$. -/
theorem degGenRStirlingFirst_mul_aDag_pow (hG : IsGenHeisenbergTriple a aDag H f)
    (lam : R) (r m n k : ℕ) (j : ℤ) :
    degGenRStirlingFirst f lam r n k ((f ^ j) H) * aDag ^ m =
      aDag ^ m * degGenRStirlingFirst f lam r n k ((f ^ (j + (m : ℤ))) H) :=
  degGenRStirlingFirst_mul_eq_mul_of lam (quantumOpFirst_mul_aDag_pow hG m (r : ℤ) j) n k

/-- $S_{f,\lambda}^{(r)}(n, k, H)$ commutes with $N_f = a^\dagger a$. -/
theorem commute_degGenRStirlingFirst_numberOp (hG : IsGenHeisenbergTriple a aDag H f)
    (lam : R) (r n k : ℕ) :
    Commute (degGenRStirlingFirst f lam r n k H) (aDag * a) :=
  degGenRStirlingFirst_mul_eq_mul_of lam (commute_quantumOpFirst_numberOp hG (r : ℤ)).eq n k

/-- $S_{f,\lambda}^{(r)}(n, k, H)$ commutes with $[r]_f(H)$. -/
theorem commute_degGenRStirlingFirst_quantumOpFirst
    (lam : R) (r n k : ℕ) (H : 𝒜) :
    Commute (degGenRStirlingFirst f lam r n k H) (quantumOpFirst f (r : ℤ) H) :=
  degGenRStirlingFirst_mul_eq_mul_of lam rfl n k

/-- Defining expansion of the degenerate generalized $r$-Stirling operators of the first kind:
$(a^\dagger a)_n = \sum_{k=0}^n S_{f,\lambda}^{(r)}(n + r, k + r, H)
(a^\dagger a + [r]_f(H))_{k, \lambda}$. -/
theorem degFallingFactorial_numberOp_one_eq_sum_degGenRStirlingFirst
    (hG : IsGenHeisenbergTriple a aDag H f) (lam : R) (r n : ℕ) :
    degFallingFactorial (aDag * a) n 1 =
      ∑ k ∈ Finset.range (n + 1),
        degGenRStirlingFirst f lam r (n + r) (k + r) H *
          degFallingFactorial (aDag * a + quantumOpFirst f (r : ℤ) H) k (algebraMap R 𝒜 lam) := by
  let q := quantumOpFirst f (r : ℤ) H
  let Z := aDag * a + q
  let c : ℕ → 𝒜 := fun l ↦ if l = 0 then q else Z
  have hc0 : c 0 = q := rfl
  have hc1 : c 1 = Z := rfl
  have hcomm_qN : Commute q (aDag * a) := commute_quantumOpFirst_numberOp hG (r : ℤ)
  have hcomm_qZ : Commute q Z := hcomm_qN.add_right (Commute.refl q)
  have hc_comm : ∀ i j : ℕ, Commute (c i) (c j) := by
    intro i j
    dsimp [c]
    split_ifs
    · exact Commute.refl q
    · exact hcomm_qZ
    · exact hcomm_qZ.symm
    · exact Commute.refl Z
  have heval_S : ∀ m k : ℕ,
      orderedEval lam c (degGenRStirlingFirstShiftPoly m k) =
        degGenRStirlingFirstShift f lam r m k H := by
    intro m
    induction m with
    | zero =>
      intro k
      cases k with
      | zero => simp
      | succ k => simp
    | succ m ih =>
      intro k
      cases k with
      | zero =>
        rw [degGenRStirlingFirstShiftPoly_succ_zero, degGenRStirlingFirstShift_succ_zero,
          orderedEval_mul_of_comm lam hc_comm, ih 0]
        congr 1
        simp only [orderedEval_neg, orderedEval_add, orderedEval_X_some, orderedEval_natCast, hc0,
          map_natCast]
        rfl
      | succ k =>
        rw [degGenRStirlingFirstShiftPoly_succ_succ, degGenRStirlingFirstShift_succ_succ,
          orderedEval_add, orderedEval_mul_of_comm lam hc_comm, ih k, ih (k + 1)]
        congr 2
        simp only [orderedEval_sub, orderedEval_mul_of_comm lam hc_comm, orderedEval_natCast,
          orderedEval_X_none, orderedEval_X_some, hc0, map_mul, map_natCast]
        rfl
  let X₁ : MvPolynomial (Option ℕ) ℤ := MvPolynomial.X (some 1)
  have heval_LHS :
      orderedEval lam c ((rShiftDescUnivPochhammer n).eval X₁) =
        degFallingFactorial (aDag * a) n 1 := by
    induction n with
    | zero =>
      simp [rShiftDescUnivPochhammer_def]
    | succ n ih =>
      rw [rShiftDescUnivPochhammer_def, Finset.prod_range_succ, ← rShiftDescUnivPochhammer_def,
        Polynomial.eval_mul, orderedEval_mul_of_comm lam hc_comm, ih,
        degFallingFactorial_succ_right]
      congr 1
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, orderedEval_sub,
        orderedEval_add, orderedEval_X_some, orderedEval_natCast, hc0, hc1, X₁, mul_one]
      dsimp [Z]
      abel
  have heval_basis : ∀ k : ℕ,
      orderedEval lam c ((degRUnivPochhammer k).eval X₁) =
        degFallingFactorial Z k (algebraMap R 𝒜 lam) := by
    intro k
    induction k with
    | zero =>
      simp [degRUnivPochhammer_def]
    | succ k ih =>
      rw [degRUnivPochhammer_def, degenerateDescPochhammer_succ, ← degRUnivPochhammer_def,
        Polynomial.eval_mul, orderedEval_mul_of_comm lam hc_comm, ih,
        degFallingFactorial_succ_right]
      congr 1
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, orderedEval_sub,
        orderedEval_mul_of_comm lam hc_comm, orderedEval_natCast, orderedEval_X_none,
        orderedEval_X_some, hc1, X₁]
  have hpoly := congrArg (fun p ↦ orderedEval lam c (p.eval X₁))
    (sum_degGenRStirlingFirstShiftPoly_eq n)
  rw [heval_LHS, Polynomial.eval_finsetSum, orderedEval_sum] at hpoly
  rw [← hpoly]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, orderedEval_mul_of_comm lam hc_comm, heval_S n k,
    heval_basis k, degGenRStirlingFirst_add_r]

/-- Commutation shift $a^\dagger a (a^\dagger)^r = (a^\dagger)^r (a^\dagger a + [r]_f(H))$. -/
theorem numberOp_mul_aDag_pow (hG : IsGenHeisenbergTriple a aDag H f) (r : ℕ) :
    (aDag * a) * aDag ^ r = aDag ^ r * (aDag * a + quantumOpFirst f (r : ℤ) H) := by
  cases r with
  | zero => simp
  | succ r =>
    have hcomm : a * aDag ^ (r + 1) =
        aDag ^ r * quantumOpFirst f ((r + 1 : ℕ) : ℤ) H + aDag ^ (r + 1) * a :=
      sub_eq_iff_eq_add.mp (a_mul_aDag_pow_sub hG r)
    calc
      (aDag * a) * aDag ^ (r + 1)
          = aDag * (a * aDag ^ (r + 1)) := by rw [mul_assoc]
      _ = aDag * (aDag ^ r * quantumOpFirst f ((r + 1 : ℕ) : ℤ) H + aDag ^ (r + 1) * a) := by
          rw [hcomm]
      _ = aDag ^ (r + 1) * quantumOpFirst f ((r + 1 : ℕ) : ℤ) H +
            aDag ^ (r + 1) * (aDag * a) := by
          rw [mul_add, ← mul_assoc aDag (aDag ^ r), ← pow_succ' aDag r,
            ← mul_assoc aDag (aDag ^ (r + 1)), ← pow_succ' aDag (r + 1), pow_succ aDag (r + 1),
            mul_assoc (aDag ^ (r + 1))]
      _ = aDag ^ (r + 1) * (aDag * a + quantumOpFirst f ((r + 1 : ℕ) : ℤ) H) := by
          rw [add_comm, ← mul_add]

/-- Shifting $(a^\dagger a)_{n,\lambda}$ past $(a^\dagger)^r$:
$(a^\dagger a)_{n,\lambda} (a^\dagger)^r = (a^\dagger)^r (a^\dagger a + [r]_f(H))_{n,\lambda}$. -/
theorem degFallingFactorial_numberOp_mul_aDag_pow (hG : IsGenHeisenbergTriple a aDag H f)
    (lam : R) (r n : ℕ) :
    degFallingFactorial (aDag * a) n (algebraMap R 𝒜 lam) * aDag ^ r =
      aDag ^ r *
        degFallingFactorial (aDag * a + quantumOpFirst f (r : ℤ) H) n (algebraMap R 𝒜 lam) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hcomm_c : (n : 𝒜) * algebraMap R 𝒜 lam * aDag ^ r =
        aDag ^ r * ((n : 𝒜) * algebraMap R 𝒜 lam) :=
      ((Nat.commute_cast (aDag ^ r) n).mul_right
        (Algebra.commutes lam (aDag ^ r)).symm).symm.eq
    rw [degFallingFactorial_succ_right, degFallingFactorial_succ_right, mul_assoc, sub_mul,
      numberOp_mul_aDag_pow hG r, hcomm_c, ← mul_sub, ← mul_assoc, ih, mul_assoc]

/-- Operational shifting identity in $\mathrm{GHA}_f$:
$(a^\dagger)^r (a^\dagger a)_n =
\sum_{k=0}^n S_{f,\lambda}^{(r)}(n + r, k + r, f^{-r}(H)) (a^\dagger a)_{k,\lambda}
(a^\dagger)^r$. -/
theorem theorem_3_5 (hG : IsGenHeisenbergTriple a aDag H f) (lam : R) (r n : ℕ) :
    aDag ^ r * degFallingFactorial (aDag * a) n 1 =
      ∑ k ∈ Finset.range (n + 1),
        degGenRStirlingFirst f lam r (n + r) (k + r) ((f ^ (-(r : ℤ))) H) *
          degFallingFactorial (aDag * a) k (algebraMap R 𝒜 lam) * aDag ^ r := by
  rw [degFallingFactorial_numberOp_one_eq_sum_degGenRStirlingFirst hG lam r n, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hshift := degGenRStirlingFirst_mul_aDag_pow hG lam r r (n + r) (k + r) (-(r : ℤ))
  have hzero : -(r : ℤ) + (r : ℤ) = 0 := neg_add_cancel _
  simp only [hzero, zpow_zero, Equiv.Perm.coe_one, id_eq] at hshift
  rw [← mul_assoc, ← hshift, mul_assoc,
    ← degFallingFactorial_numberOp_mul_aDag_pow hG lam r k, ← mul_assoc]

end RStirlingAndTheorem35

/-! ### Classical Heisenberg specialization $f(x) = x + 1$ -/

section ClassicalRStirlingSpecialization

universe u

variable {R : Type u} [CommRing R]

/-- For the classical Heisenberg shift $f(x) = x + 1$, $[r]_f(x) = r$. -/
@[simp, grind =] theorem quantumOpFirst_addRight_one (r : ℕ) (x : R) :
    quantumOpFirst (Equiv.addRight (1 : R)) (r : ℤ) x = (r : R) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.cast_succ, quantumOpFirst_def, add_comm (r : ℤ) 1, zpow_add, zpow_one,
      Equiv.Perm.mul_apply]
    rw [quantumOpFirst_def] at ih
    have hf : Equiv.addRight (1 : R) ((Equiv.addRight (1 : R) ^ (r : ℤ)) x) =
        (Equiv.addRight (1 : R) ^ (r : ℤ)) x + 1 := rfl
    rw [hf, Nat.cast_succ]
    linear_combination ih

open PaperLib

private lemma degGenRStirlingFirstShift_addRight_one_zero (r n k : ℕ) (x : R) :
    degGenRStirlingFirstShift (Equiv.addRight (1 : R)) (0 : R) r n k x =
      (Nat.signedRStirlingFirst r (n + r) (k + r) : R) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero =>
      rw [degGenRStirlingFirstShift_zero_zero, zero_add, Nat.signedRStirlingFirst_self le_rfl,
        Int.cast_one]
    | succ k =>
      simp [Nat.signedRStirlingFirst_eq_zero_of_lt (by omega : r < k + 1 + r)]
  | succ n ih =>
    cases k with
    | zero =>
      rw [degGenRStirlingFirstShift_succ_zero, quantumOpFirst_addRight_one,
        Algebra.algebraMap_self, RingHom.id_apply, ih 0, zero_add]
      cases r with
      | zero =>
        rw [add_zero, add_zero, Nat.signedRStirlingFirst_zero_right (_root_.Nat.succ_pos n),
          Int.cast_zero]
        cases n with
        | zero => simp
        | succ m =>
          rw [Nat.signedRStirlingFirst_zero_right (_root_.Nat.succ_pos m), Int.cast_zero, mul_zero]
      | succ r' =>
        have hr1 : 1 ≤ r' + 1 := _root_.Nat.succ_pos r'
        rw [Nat.signedRStirlingFirst_self_right hr1 (_root_.Nat.le_add_left _ _),
          Nat.signedRStirlingFirst_self_right hr1 (_root_.Nat.le_add_left _ _),
          _root_.Nat.add_sub_cancel, _root_.Nat.add_sub_cancel, _root_.Nat.ascFactorial_succ,
          pow_succ]
        push_cast
        ring
    | succ k =>
      rw [degGenRStirlingFirstShift_succ_succ, ih k, ih (k + 1), quantumOpFirst_addRight_one,
        Algebra.algebraMap_self, RingHom.id_apply, RingHom.id_apply, mul_zero, zero_sub]
      have hrec := Nat.signedRStirlingFirst_succ_succ_of_le (r := r) (m := k + r)
        (_root_.Nat.le_add_left r n)
      rw [show n + r + 1 = n + 1 + r by omega, show k + r + 1 = k + 1 + r by omega] at hrec
      rw [hrec]
      push_cast
      ring

/-- At $f(x) = x + 1$ and $\lambda = 0$, `degGenRStirlingFirst` recovers Broder's signed
$r$-Stirling numbers of the first kind `Nat.signedRStirlingFirst` for all $r, n, k \in \mathbb{N}$.
-/
theorem degGenRStirlingFirst_addRight_one_zero (r n k : ℕ) (x : R) :
    degGenRStirlingFirst (Equiv.addRight (1 : R)) (0 : R) r n k x =
      (Nat.signedRStirlingFirst r n k : R) := by
  rw [degGenRStirlingFirst_def]
  split_ifs with h
  · obtain ⟨hrn, hrk⟩ := h
    rw [degGenRStirlingFirstShift_addRight_one_zero, _root_.Nat.sub_add_cancel hrn,
      _root_.Nat.sub_add_cancel hrk]
  · rw [not_and_or, not_le, not_le] at h
    rcases h with hlt | hlt
    · rw [Nat.signedRStirlingFirst_eq_zero_of_lt_left hlt, Int.cast_zero]
    · rw [Nat.signedRStirlingFirst_eq_zero_of_lt_right hlt, Int.cast_zero]

end ClassicalRStirlingSpecialization

end Papers.arxiv_2606_09015
