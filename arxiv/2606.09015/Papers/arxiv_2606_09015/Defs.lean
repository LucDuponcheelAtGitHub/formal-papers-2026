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

public import PaperLib.Analysis.DegenerateExponential
public import PaperLib.Combinatorics.Enumerative.DegenerateStirling
public import Mathlib.GroupTheory.Perm.Basic

/-!
# Algebraic Foundations for Generalized Heisenberg Algebras

Bridges between associative-algebra degenerate falling factorials `degFallingFactorial` and
`degenerateDescFactorial`, quantum operator functions `[k]_f(H)` and `(k)_f[H]`, and the defining
commutation predicate `IsGenHeisenbergTriple` for the generalized Heisenberg algebra
$\mathrm{GHA}_f$.

## Main declarations

- `degFallingFactorial_algebraMap_scalar`, `degFallingFactorial_eq_degenerateDescFactorial`,
  `degFallingFactorial_comm`, `degFallingFactorial_succ_left_algebraMap`: bridges between
  `degFallingFactorial` (over associative algebras) and `degenerateDescFactorial`.
- `quantumOpFirst`, `quantumOpSecond`, `quantumOpSecond_eq_sub`, `sum_quantumOpFirst_one_zpow`:
  quantum operator functions $[k]_f(H) = f^k(H) - H$ and $(k)_f[H] = H - f^{-k}(H)$.
- `IsGenHeisenbergTriple`, `IsGenHeisenbergTriple.ofAddOne`: defining commutation relations of
  $\mathrm{GHA}_f$ and specialization to the classical Heisenberg algebra $f(H) = H + 1$.

## Source correspondence

Compiled source `TK_Kim_151.tex` (Section 2, compiled Eqs. (5)--(8), lines 144--162):

- Degenerate falling factorial $(x)_{n,\lambda}$ (Section 2, line 115): `degFallingFactorial`
  bridges.
- Defining commutation relations compiled Eqs. (5)--(6) (lines 144--149): `IsGenHeisenbergTriple`.
- Quantum operator functions compiled Eqs. (7)--(8) (lines 157--162): `quantumOpFirst`,
  `quantumOpSecond`, `quantumOpSecond_eq_sub`.

## Formalization Notes

See `README.md#formalization-notes` for Theorem 3.4 and the algebraic modeling of
`IsGenHeisenbergTriple`.
-/

public section

namespace Papers.arxiv_2606_09015

open Finset

/-! ### Degenerate falling factorials in associative algebras -/

section AlgDegenerateFactorial

universe u v

variable {R : Type u} [CommRing R] {𝒜 : Type v} [Ring 𝒜] [Algebra R 𝒜]

/-- Successor recurrence $(X)_{n+1,\lambda} = (X)_{n,\lambda}(X - n\lambda \cdot 1)$ for
`degFallingFactorial` with scalar parameter `algebraMap R 𝒜 lam`. -/
theorem degFallingFactorial_algebraMap_succ (lam : R) (x : 𝒜) (n : ℕ) :
    degFallingFactorial x (n + 1) (algebraMap R 𝒜 lam) =
      degFallingFactorial x n (algebraMap R 𝒜 lam) *
        (x - algebraMap R 𝒜 ((n : R) * lam)) := by
  rw [degFallingFactorial_succ_right]
  congr 2
  rw [map_mul, map_natCast]

/-- Bridge between `degFallingFactorial` on `algebraMap R 𝒜 x` and `degenerateDescFactorial`. -/
theorem degFallingFactorial_algebraMap_scalar (lam x : R) (n : ℕ) :
    degFallingFactorial (algebraMap R 𝒜 x) n (algebraMap R 𝒜 lam) =
      algebraMap R 𝒜 (degenerateDescFactorial lam x n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [degFallingFactorial_algebraMap_succ, ih, degenerateDescFactorial_succ]
    simp only [map_mul, map_sub, map_natCast]

/-- Over a commutative ring $R$, `degFallingFactorial x n lam` equals
`degenerateDescFactorial lam x n`. -/
theorem degFallingFactorial_eq_degenerateDescFactorial (lam x : R) (n : ℕ) :
    degFallingFactorial x n lam = degenerateDescFactorial lam x n := by
  simpa using degFallingFactorial_algebraMap_scalar (R := R) (𝒜 := R) lam x n

/-- Any element commuting with both `x` and `lam` commutes with `degFallingFactorial x n lam`. -/
theorem degFallingFactorial_comm {y x lam : 𝒜} (hx : Commute y x) (hl : Commute y lam) (n : ℕ) :
    Commute y (degFallingFactorial x n lam) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [degFallingFactorial_succ_right]
    exact ih.mul_right (hx.sub_right ((Nat.commute_cast y n).mul_right hl))

/-- Any element commuting with `x` commutes with
`degFallingFactorial x n (algebraMap R 𝒜 lam)`. -/
theorem degFallingFactorial_comm_algebraMap {y x : 𝒜} (hx : Commute y x) (lam : R) (n : ℕ) :
    Commute y (degFallingFactorial x n (algebraMap R 𝒜 lam)) :=
  degFallingFactorial_comm hx (Algebra.commutes lam y).symm n

/-- Left-multiplication recurrence $(X)_{n+1,\lambda} = (X - n\lambda \cdot 1)(X)_{n,\lambda}$
in an associative algebra $\mathcal{A}$. -/
theorem degFallingFactorial_succ_left_algebraMap (lam : R) (x : 𝒜) (n : ℕ) :
    degFallingFactorial x (n + 1) (algebraMap R 𝒜 lam) =
      (x - algebraMap R 𝒜 ((n : R) * lam)) *
        degFallingFactorial x n (algebraMap R 𝒜 lam) := by
  rw [degFallingFactorial_algebraMap_succ]
  have hcomm : Commute (degFallingFactorial x n (algebraMap R 𝒜 lam))
      (x - algebraMap R 𝒜 ((n : R) * lam)) :=
    (degFallingFactorial_comm_algebraMap (Commute.refl x) lam n).symm.sub_right
      (Algebra.commutes _ _).symm
  exact hcomm.eq

end AlgDegenerateFactorial

/-! ### Quantum operator functions of the first and second kinds -/

section QuantumOperators

universe v

variable {𝒜 : Type v} [Ring 𝒜]

/-- Quantum operator function of the first kind $[k]_f(X) = f^k(X) - X$ for $k \in \mathbb{Z}$. -/
@[expose] def quantumOpFirst (f : Equiv.Perm 𝒜) (k : ℤ) (x : 𝒜) : 𝒜 :=
  (f ^ k) x - x

/-- Unfolding identity for `quantumOpFirst`. -/
theorem quantumOpFirst_def (f : Equiv.Perm 𝒜) (k : ℤ) (x : 𝒜) :
    quantumOpFirst f k x = (f ^ k) x - x := rfl

@[simp, grind =] theorem quantumOpFirst_zero (f : Equiv.Perm 𝒜) (x : 𝒜) :
    quantumOpFirst f 0 x = 0 := by
  simp [quantumOpFirst_def]

@[simp, grind =] theorem quantumOpFirst_one (f : Equiv.Perm 𝒜) (x : 𝒜) :
    quantumOpFirst f 1 x = f x - x := by
  simp [quantumOpFirst_def]

/-- Quantum operator function of the second kind
$(k)_f[X] = [k]_f(f^{-k}(X))$ for $k \in \mathbb{Z}$. -/
@[expose] def quantumOpSecond (f : Equiv.Perm 𝒜) (k : ℤ) (x : 𝒜) : 𝒜 :=
  quantumOpFirst f k ((f ^ (-k)) x)

/-- Unfolding identity for `quantumOpSecond`. -/
theorem quantumOpSecond_def (f : Equiv.Perm 𝒜) (k : ℤ) (x : 𝒜) :
    quantumOpSecond f k x = quantumOpFirst f k ((f ^ (-k)) x) := rfl

/-- Explicit difference form $(k)_f[X] = X - f^{-k}(X)$. -/
theorem quantumOpSecond_eq_sub (f : Equiv.Perm 𝒜) (k : ℤ) (x : 𝒜) :
    quantumOpSecond f k x = x - (f ^ (-k)) x := by
  rw [quantumOpSecond_def, quantumOpFirst_def, ← Equiv.Perm.mul_apply, ← zpow_add,
    add_neg_cancel, zpow_zero, Equiv.Perm.coe_one, id_eq]

@[simp, grind =] theorem quantumOpSecond_zero (f : Equiv.Perm 𝒜) (x : 𝒜) :
    quantumOpSecond f 0 x = 0 := by
  simp [quantumOpSecond_eq_sub]

@[simp, grind =] theorem quantumOpSecond_one (f : Equiv.Perm 𝒜) (x : 𝒜) :
    quantumOpSecond f 1 x = x - f.symm x := by
  simp [quantumOpSecond_eq_sub]

/-- Step relation $(k + 1)_f[X] = (k)_f[X] + [1]_f(f^{-(k+1)}(X))$. -/
theorem quantumOpSecond_add_one (f : Equiv.Perm 𝒜) (k : ℤ) (x : 𝒜) :
    quantumOpSecond f (k + 1) x =
      quantumOpSecond f k x + quantumOpFirst f 1 ((f ^ (-(k + 1))) x) := by
  rw [quantumOpSecond_eq_sub, quantumOpSecond_eq_sub, quantumOpFirst_one]
  have hstep : f ((f ^ (-(k + 1))) x) = (f ^ (-k)) x := by
    have hidx : (1 : ℤ) + -(k + 1) = -k := by omega
    calc
      f ((f ^ (-(k + 1))) x) = (f ^ (1 : ℤ)) ((f ^ (-(k + 1))) x) := by rw [zpow_one]
      _ = (f ^ ((1 : ℤ) + -(k + 1))) x := by rw [← Equiv.Perm.mul_apply, ← zpow_add]
      _ = (f ^ (-k)) x := by rw [hidx]
  rw [hstep]
  abel

/-- Telescoping sum $\sum_{l=0}^{n-1} [1]_f(f^{-(l+1)}(X)) = (n)_f[X]$. -/
theorem sum_quantumOpFirst_one_zpow (f : Equiv.Perm 𝒜) (x : 𝒜) (n : ℕ) :
    ∑ l ∈ Finset.range n, quantumOpFirst f 1 ((f ^ (-((l : ℤ) + 1))) x) =
      quantumOpSecond f (n : ℤ) x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ, quantumOpSecond_add_one]

/-- Mutual commutativity of `(s)_f[x]` and `(t)_f[x]` when all shifts `(f ^ j) x` commute. -/
theorem commute_quantumOpSecond_of_comm_zpow {f : Equiv.Perm 𝒜} {x : 𝒜}
    (hcomm : ∀ j k : ℤ, Commute ((f ^ j) x) ((f ^ k) x)) (s t : ℤ) :
    Commute (quantumOpSecond f s x) (quantumOpSecond f t x) := by
  simp only [quantumOpSecond_eq_sub]
  have h0 : (f ^ (0 : ℤ)) x = x := by simp
  have hc0 : ∀ k : ℤ, Commute x ((f ^ k) x) := fun k ↦ h0 ▸ hcomm 0 k
  have h0c : ∀ k : ℤ, Commute ((f ^ k) x) x := fun k ↦ h0 ▸ hcomm k 0
  exact ((hc0 0).sub_right (hc0 (-t))).sub_left ((h0c (-s)).sub_right (hcomm (-s) (-t)))

/-- Mutual commutativity of `[s]_f(x)` and `[t]_f(x)` when all shifts `(f ^ j) x` commute. -/
theorem commute_quantumOpFirst_of_comm_zpow {f : Equiv.Perm 𝒜} {x : 𝒜}
    (hcomm : ∀ j k : ℤ, Commute ((f ^ j) x) ((f ^ k) x)) (s t : ℤ) :
    Commute (quantumOpFirst f s x) (quantumOpFirst f t x) := by
  simp only [quantumOpFirst_def]
  have h0 : (f ^ (0 : ℤ)) x = x := by simp
  have hc0 : ∀ k : ℤ, Commute x ((f ^ k) x) := fun k ↦ h0 ▸ hcomm 0 k
  have h0c : ∀ k : ℤ, Commute ((f ^ k) x) x := fun k ↦ h0 ▸ hcomm k 0
  exact ((hcomm s t).sub_right (h0c s)).sub_left ((hc0 t).sub_right (Commute.refl x))

end QuantumOperators

/-! ### Generalized Heisenberg algebra $\mathrm{GHA}_f$ -/

section GenHeisenbergDef

universe v

/-- Defining commutation relations of the generalized Heisenberg algebra $\mathrm{GHA}_f$:
$a f^j(H) = f^{j+1}(H) a$, $f^j(H) a^\dagger = a^\dagger f^{j+1}(H)$,
$[a, a^\dagger] = f(H) - H$, and mutual commutativity of the shifted Hamiltonians $f^j(H)$. -/
structure IsGenHeisenbergTriple {𝒜 : Type v} [Ring 𝒜]
    (a aDag H : 𝒜) (f : Equiv.Perm 𝒜) : Prop where
  /-- Annihilation shift relation $a f^j(H) = f^{j+1}(H) a$ for all $j \in \mathbb{Z}$. -/
  a_mul_zpow_H : ∀ j : ℤ, a * (f ^ j) H = (f ^ (j + 1)) H * a
  /-- Creation shift relation
  $f^j(H) a^\dagger = a^\dagger f^{j+1}(H)$ for all $j \in \mathbb{Z}$. -/
  zpow_H_mul_aDag : ∀ j : ℤ, (f ^ j) H * aDag = aDag * (f ^ (j + 1)) H
  /-- Fundamental commutator $[a, a^\dagger] = a a^\dagger - a^\dagger a = f(H) - H$. -/
  comm_a_aDag : a * aDag - aDag * a = f H - H
  /-- Mutual commutativity of shifted Hamiltonians $f^j(H)$ and $f^k(H)$. -/
  comm_zpow_H : ∀ j k : ℤ, Commute ((f ^ j) H) ((f ^ k) H)

/-- Standard Heisenberg algebra specialization $f(X) = X + 1$ satisfies
`IsGenHeisenbergTriple` whenever $[a, a^\dagger] = 1$. -/
theorem IsGenHeisenbergTriple.ofAddOne {𝒜 : Type v} [Ring 𝒜] (a aDag H : 𝒜)
    (haH : a * H = (H + 1) * a) (hHaDag : H * aDag = aDag * (H + 1))
    (hcomm : a * aDag - aDag * a = 1) :
    IsGenHeisenbergTriple a aDag H (Equiv.addRight (1 : 𝒜)) := by
  let f : Equiv.Perm 𝒜 := Equiv.addRight (1 : 𝒜)
  have hf_apply : ∀ X : 𝒜, f X = X + 1 := fun _ ↦ rfl
  have hfsymm_apply : ∀ X : 𝒜, f.symm X = X - 1 := fun X ↦ by
    simp [f, sub_eq_add_neg]
  have hpos : ∀ (n : ℕ) (X : 𝒜), (f ^ (n : ℤ)) X = X + (n : 𝒜) := by
    intro n
    induction n with
    | zero => intro X; simp
    | succ n ih =>
      intro X
      have hidx : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by omega
      rw [hidx, zpow_add, zpow_one, Equiv.Perm.mul_apply, ih (f X), hf_apply, Nat.cast_succ,
        add_assoc, add_comm (1 : 𝒜)]
  have hneg : ∀ (n : ℕ) (X : 𝒜), (f ^ (-(n : ℤ))) X = X - (n : 𝒜) := by
    intro n
    induction n with
    | zero => intro X; simp
    | succ n ih =>
      intro X
      have hidx : -((n + 1 : ℕ) : ℤ) = -(n : ℤ) + -1 := by omega
      have hsymm : (f ^ (-1 : ℤ)) X = f.symm X := by simp
      rw [hidx, zpow_add, Equiv.Perm.mul_apply, hsymm, ih (f.symm X), hfsymm_apply,
        Nat.cast_succ]
      abel
  have hzpow : ∀ j : ℤ, (f ^ j) H = H + (j : 𝒜) := by
    intro j
    cases j with
    | ofNat n =>
      simpa using hpos n H
    | negSucc n =>
      have hidx : Int.negSucc n = -((n + 1 : ℕ) : ℤ) := rfl
      rw [hidx, hneg (n + 1) H, Int.cast_neg, Int.cast_natCast, sub_eq_add_neg]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j
    rw [hzpow j, hzpow (j + 1)]
    calc
      a * (H + (j : 𝒜)) = a * H + a * (j : 𝒜) := mul_add _ _ _
      _ = (H + 1) * a + (j : 𝒜) * a := by rw [haH, (Int.commute_cast a j).eq]
      _ = (H + ((j + 1 : ℤ) : 𝒜)) * a := by
          rw [Int.cast_add, Int.cast_one]
          simp only [add_mul, one_mul]
          abel
  · intro j
    rw [hzpow j, hzpow (j + 1)]
    calc
      (H + (j : 𝒜)) * aDag = H * aDag + (j : 𝒜) * aDag := add_mul _ _ _
      _ = aDag * (H + 1) + aDag * (j : 𝒜) := by rw [hHaDag, (Int.commute_cast aDag j).eq]
      _ = aDag * (H + ((j + 1 : ℤ) : 𝒜)) := by
          rw [Int.cast_add, Int.cast_one]
          simp only [mul_add, mul_one]
          abel
  · rw [hf_apply]
    simp [hcomm]
  · intro j k
    rw [hzpow j, hzpow k]
    exact ((Commute.refl H).add_right (Int.commute_cast H k)).add_left
      ((Int.commute_cast H j).symm.add_right (Int.commute_cast (j : 𝒜) k))

/-- Shifted quantum operator functions `(s)_f[H]` and `(t)_f[H]` commute in $\mathrm{GHA}_f$. -/
theorem IsGenHeisenbergTriple.commute_quantumOpSecond {𝒜 : Type v} [Ring 𝒜] {a aDag H : 𝒜}
    {f : Equiv.Perm 𝒜} (hG : IsGenHeisenbergTriple a aDag H f) (s t : ℤ) :
    Commute (quantumOpSecond f s H) (quantumOpSecond f t H) :=
  commute_quantumOpSecond_of_comm_zpow hG.comm_zpow_H s t

/-- Shifted quantum operator functions `[s]_f(H)` and `[t]_f(H)` commute in $\mathrm{GHA}_f$. -/
theorem IsGenHeisenbergTriple.commute_quantumOpFirst {𝒜 : Type v} [Ring 𝒜] {a aDag H : 𝒜}
    {f : Equiv.Perm 𝒜} (hG : IsGenHeisenbergTriple a aDag H f) (s t : ℤ) :
    Commute (quantumOpFirst f s H) (quantumOpFirst f t H) :=
  commute_quantumOpFirst_of_comm_zpow hG.comm_zpow_H s t

end GenHeisenbergDef

end Papers.arxiv_2606_09015
