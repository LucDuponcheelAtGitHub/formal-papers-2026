module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahid Nourozi, Roxana Smarandache, David G.
   M. Mitchell, "Quantum LDPC Codes from Polynomial Minors", arXiv:2610.19459 (v1),
   https://arxiv.org/abs/2610.19459. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.CyclicCode
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Ideal.Quotient.Defs

import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Quotient Polynomial Ring `𝔽₂[x]/(x^N + 1)`, Polynomial Transposition, and Circulant Expansion

This module formalizes the polynomial-to-circulant correspondence and polynomial transposition
involution of Section II of Nourozi, Smarandache, and Mitchell, *Quantum LDPC Codes from
Polynomial Minors* (`arXiv:2610.19459v1`).

## Main declarations

* `Papers.arxiv_2610_19459.polyModulus`: the modulus polynomial `X ^ N + 1` over `ZMod 2`.
* `Papers.arxiv_2610_19459.PolyQuotRing`: the quotient ring `R_N = (ZMod 2)[X] ⧸ ⟨X ^ N + 1⟩`.
* `Papers.arxiv_2610_19459.polyRep`: canonical remainder representative in `(ZMod 2)[X]` of
  degree strictly less than `N`.
* `Papers.arxiv_2610_19459.polyCirculantHom`: the ring homomorphism sending `a ∈ R_N` to its
  `N × N` binary circulant matrix whose first row is `(a₀, …, a_{N-1})` with right cyclic shifts.
* `Papers.arxiv_2610_19459.polyTranspose`: the polynomial transpose involution
  `aᵀ(x) = a(x⁻¹) mod (x^N + 1)`, satisfying `polyCirculant (aᵀ) = (polyCirculant a)ᵀ` and
  `(x^t a)ᵀ = x^{N - t} aᵀ`.
* `Papers.arxiv_2610_19459.blockCirculant`: the `JN × LN` binary circulant expansion of a
  `J × L` matrix over `R_N`, compatible with addition, multiplication, and transposition.

## Source correspondence

* `Minors-Code-latest.tex` (`arXiv:2610.19459v1`), Section II:
  Eqs. (3) and (4).

## Formalization Notes

None.
-/

public section

open Polynomial Matrix Finset
open scoped BigOperators

namespace Papers.arxiv_2610_19459

/-! ### 1. The quotient ring `R_N = 𝔽₂[X] / ⟨X^N + 1⟩` and canonical representatives -/

/-- The polynomial modulus `X ^ N + 1` over `ZMod 2`. -/
@[expose] noncomputable def polyModulus (N : ℕ) : (ZMod 2)[X] :=
  X ^ N + 1

/-- Defining equation for `polyModulus`. -/
theorem polyModulus_def (N : ℕ) : polyModulus N = X ^ N + 1 := rfl

/-- Over `ZMod 2`, `X ^ N + 1` equals `X ^ N - 1`. -/
theorem polyModulus_eq_X_pow_sub_one (N : ℕ) : polyModulus N = X ^ N - 1 := by
  rw [polyModulus_def, sub_eq_add_neg]
  congr 1
  exact (CharTwo.neg_eq (1 : (ZMod 2)[X])).symm

/-- For `N ≠ 0`, `polyModulus N` is monic. -/
theorem polyModulus_monic (N : ℕ) [NeZero N] : (polyModulus N).Monic := by
  rw [polyModulus_eq_X_pow_sub_one, ← C_1 (R := ZMod 2)]
  exact monic_X_pow_sub_C (1 : ZMod 2) (NeZero.ne N)

/-- For `N ≠ 0`, `polyModulus N` is nonzero. -/
theorem polyModulus_ne_zero (N : ℕ) [NeZero N] : polyModulus N ≠ 0 :=
  (polyModulus_monic N).ne_zero

/-- `polyModulus N` has `natDegree` equal to `N`. -/
@[simp]
theorem natDegree_polyModulus (N : ℕ) : (polyModulus N).natDegree = N := by
  rw [polyModulus_eq_X_pow_sub_one, ← C_1 (R := ZMod 2)]
  exact natDegree_X_pow_sub_C (n := N) (1 : ZMod 2)

/-- The quotient ring `R_N = 𝔽₂[X] / ⟨X^N + 1⟩`. -/
abbrev PolyQuotRing (N : ℕ) : Type :=
  (ZMod 2)[X] ⧸ Ideal.span ({polyModulus N} : Set (ZMod 2)[X])

/-- Canonical quotient homomorphism `(ZMod 2)[X] →+* PolyQuotRing N`. -/
@[expose] noncomputable def polyQuotMk (N : ℕ) : (ZMod 2)[X] →+* PolyQuotRing N :=
  Ideal.Quotient.mk (Ideal.span ({polyModulus N} : Set (ZMod 2)[X]))

/-- Defining equation for `polyQuotMk`. -/
theorem polyQuotMk_def (N : ℕ) :
    polyQuotMk N = Ideal.Quotient.mk (Ideal.span ({polyModulus N} : Set (ZMod 2)[X])) := rfl

/-- Two polynomials have the same image in `PolyQuotRing N` iff `polyModulus N` divides their
difference. -/
theorem polyQuotMk_eq_iff {N : ℕ} {p q : (ZMod 2)[X]} :
    polyQuotMk N p = polyQuotMk N q ↔ polyModulus N ∣ p - q := by
  rw [polyQuotMk_def, Ideal.Quotient.eq, Ideal.mem_span_singleton]

/-- In `PolyQuotRing N`, `polyQuotMk N (X ^ N) = 1`. -/
@[simp]
theorem polyQuotMk_X_pow (N : ℕ) : polyQuotMk N (X ^ N) = 1 := by
  rw [← map_one (polyQuotMk N), polyQuotMk_eq_iff, polyModulus_eq_X_pow_sub_one]

/-- In `PolyQuotRing N`, `polyQuotMk N (X ^ k)` depends only on `k % N`. -/
theorem polyQuotMk_X_pow_mod (N : ℕ) (k : ℕ) :
    polyQuotMk N (X ^ k) = polyQuotMk N (X ^ (k % N)) := by
  conv_lhs => rw [← Nat.div_add_mod k N]
  rw [pow_add, pow_mul, map_mul, map_pow, polyQuotMk_X_pow, one_pow, one_mul]

/-- The canonical polynomial representative in `(ZMod 2)[X]` of degree `< N` for
`a : PolyQuotRing N`, defined as the remainder modulo `X ^ N + 1`. -/
@[expose] noncomputable def polyRep (N : ℕ) [NeZero N] : PolyQuotRing N → (ZMod 2)[X] :=
  Quotient.lift (fun p : (ZMod 2)[X] ↦ p %ₘ polyModulus N) fun p q hpq ↦ by
    have hdvd : polyModulus N ∣ p - q :=
      Ideal.mem_span_singleton.mp ((Submodule.quotientRel_def _).mp hpq)
    rw [← sub_eq_zero, ← Polynomial.sub_modByMonic,
      (Polynomial.modByMonic_eq_zero_iff_dvd (polyModulus_monic N)).mpr hdvd]

/-- `polyRep N (polyQuotMk N p)` is `p %ₘ polyModulus N`. -/
@[simp]
theorem polyRep_mk (N : ℕ) [NeZero N] (p : (ZMod 2)[X]) :
    polyRep N (polyQuotMk N p) = p %ₘ polyModulus N := rfl

/-- Projecting `polyRep N a` back to `PolyQuotRing N` recovers `a`. -/
@[simp]
theorem polyQuotMk_polyRep (N : ℕ) [NeZero N] (a : PolyQuotRing N) :
    polyQuotMk N (polyRep N a) = a := by
  induction a using Quotient.inductionOn' with
  | h p =>
    change polyQuotMk N (polyRep N (polyQuotMk N p)) = polyQuotMk N p
    rw [polyRep_mk, polyQuotMk_eq_iff]
    refine ⟨-(p /ₘ polyModulus N), ?_⟩
    have hdiv := Polynomial.modByMonic_add_div p (polyModulus N)
    calc
      p %ₘ polyModulus N - p =
          (p %ₘ polyModulus N + polyModulus N * (p /ₘ polyModulus N)) - p +
            polyModulus N * -(p /ₘ polyModulus N) := by ring
      _ = polyModulus N * -(p /ₘ polyModulus N) := by rw [hdiv, sub_self, zero_add]

/-- `polyRep N` is injective. -/
theorem polyRep_injective (N : ℕ) [NeZero N] : Function.Injective (polyRep N) := by
  intro a b h
  rw [← polyQuotMk_polyRep N a, ← polyQuotMk_polyRep N b, h]

/-- `polyRep N a` has `degree` strictly less than `N`. -/
theorem degree_polyRep_lt (N : ℕ) [NeZero N] (a : PolyQuotRing N) :
    (polyRep N a).degree < (N : WithBot ℕ) := by
  induction a using Quotient.inductionOn' with
  | h p =>
    change (polyRep N (polyQuotMk N p)).degree < (N : WithBot ℕ)
    have hdeg : (polyModulus N).degree = (N : WithBot ℕ) := by
      rw [Polynomial.degree_eq_natDegree (polyModulus_ne_zero N), natDegree_polyModulus]
    rw [polyRep_mk, ← hdeg]
    exact Polynomial.degree_modByMonic_lt p (polyModulus_monic N)

/-- `polyRep N a` has `natDegree` strictly less than `N`. -/
theorem natDegree_polyRep_lt (N : ℕ) [NeZero N] (a : PolyQuotRing N) :
    (polyRep N a).natDegree < N := by
  by_cases ha : polyRep N a = 0
  · rw [ha, Polynomial.natDegree_zero]; exact NeZero.pos N
  · exact (Polynomial.natDegree_lt_iff_degree_lt ha).mpr (degree_polyRep_lt N a)

/-- If `p.natDegree < N`, then `polyRep N (polyQuotMk N p) = p`. -/
theorem polyRep_mk_of_natDegree_lt {N : ℕ} [NeZero N] {p : (ZMod 2)[X]} (hp : p.natDegree < N) :
    polyRep N (polyQuotMk N p) = p := by
  rw [polyRep_mk]
  refine (Polynomial.modByMonic_eq_self_iff (polyModulus_monic N)).mpr ?_
  rw [Polynomial.degree_eq_natDegree (polyModulus_ne_zero N), natDegree_polyModulus]
  by_cases hp0 : p = 0
  · rw [hp0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe N
  · rw [Polynomial.degree_eq_natDegree hp0]; exact Nat.cast_lt.mpr hp

/-- `polyRep N 0 = 0`. -/
@[simp]
theorem polyRep_zero (N : ℕ) [NeZero N] : polyRep N 0 = 0 := by
  have h0 : (0 : PolyQuotRing N) = polyQuotMk N 0 := rfl
  rw [h0, polyRep_mk, Polynomial.zero_modByMonic]

/-- `polyRep N` commutes with addition. -/
@[simp]
theorem polyRep_add (N : ℕ) [NeZero N] (a b : PolyQuotRing N) :
    polyRep N (a + b) = polyRep N a + polyRep N b := by
  induction a using Quotient.inductionOn' with
  | h p =>
    induction b using Quotient.inductionOn' with
    | h q =>
      have hpq : polyQuotMk N p + polyQuotMk N q = polyQuotMk N (p + q) :=
        (map_add (polyQuotMk N) p q).symm
      change polyRep N (polyQuotMk N p + polyQuotMk N q) =
        polyRep N (polyQuotMk N p) + polyRep N (polyQuotMk N q)
      rw [hpq, polyRep_mk, polyRep_mk, polyRep_mk, Polynomial.add_modByMonic]

/-- `polyRep N` commutes with `(ZMod 2)`-scalar multiplication. -/
@[simp]
theorem polyRep_smul (N : ℕ) [NeZero N] (c : ZMod 2) (a : PolyQuotRing N) :
    polyRep N (c • a) = c • polyRep N a := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp only [zero_smul, polyRep_zero]
  · have hc1 : c = 1 := by revert c; decide
    subst hc1
    simp only [one_smul]

/-- `polyRep N a = 0` iff `a = 0`. -/
@[simp]
theorem polyRep_eq_zero_iff (N : ℕ) [NeZero N] {a : PolyQuotRing N} :
    polyRep N a = 0 ↔ a = 0 :=
  ⟨fun h ↦ polyRep_injective N (h.trans (polyRep_zero N).symm), fun h ↦ h ▸ polyRep_zero N⟩

/-- `(ZMod 2)`-linear isomorphism between `PolyQuotRing N` and length-`N` binary words
`Fin N → ZMod 2`. -/
@[expose] noncomputable def polyQuotEquivCodeword (N : ℕ) [NeZero N] :
    PolyQuotRing N ≃ₗ[ZMod 2] (Fin N → ZMod 2) where
  toFun a := TauCeti.polyToCodeword N (polyRep N a)
  invFun v := polyQuotMk N (TauCeti.codewordToPoly v)
  left_inv a := by
    dsimp only
    rw [TauCeti.codewordToPoly_polyToCodeword_of_natDegree_lt (natDegree_polyRep_lt N a),
      polyQuotMk_polyRep]
  right_inv v := by
    dsimp only
    rw [polyRep_mk_of_natDegree_lt (TauCeti.natDegree_codewordToPoly_lt v),
      TauCeti.polyToCodeword_codewordToPoly]
  map_add' a b := by simp
  map_smul' c a := by simp

/-- The `ZMod 2`-dimension of `PolyQuotRing N` is `N`. -/
theorem finrank_polyQuotRing (N : ℕ) [NeZero N] :
    Module.finrank (ZMod 2) (PolyQuotRing N) = N := by
  rw [(polyQuotEquivCodeword N).finrank_eq, Module.finrank_fin_fun]

/-! ### 2. Binary circulant matrix representation `polyCirculant` -/

/-- The `N × N` binary circulant matrix associated to `a ∈ R_N`, whose first row is
`(a₀, a₁, …, a_{N-1})` and whose subsequent rows are right cyclic shifts:
entry `(i, j)` is `a_{(j - i) mod N}`. -/
@[expose] noncomputable def polyCirculant (N : ℕ) [NeZero N] (a : PolyQuotRing N) :
    Matrix (Fin N) (Fin N) (ZMod 2) :=
  Matrix.of fun i j : Fin N ↦ (polyRep N a).coeff ((j - i : Fin N) : ℕ)

/-- Entry evaluation of `polyCirculant N a`. -/
@[simp, grind =]
theorem polyCirculant_apply (N : ℕ) [NeZero N] (a : PolyQuotRing N) (i j : Fin N) :
    polyCirculant N a i j = (polyRep N a).coeff ((j - i : Fin N) : ℕ) := rfl

/-- Bridge to Mathlib's `Matrix.circulant`: `polyCirculant N a` equals
`Matrix.circulant (fun k ↦ (polyRep N a).coeff ((-k : Fin N) : ℕ))`. -/
theorem polyCirculant_eq_circulant (N : ℕ) [NeZero N] (a : PolyQuotRing N) :
    polyCirculant N a =
      Matrix.circulant fun k : Fin N ↦ (polyRep N a).coeff ((-k : Fin N) : ℕ) := by
  ext i j
  simp only [polyCirculant_apply, Matrix.circulant_apply, neg_sub]

/-- Row `0` of `polyCirculant N a` is the coefficient vector `(a₀, …, a_{N-1})`. -/
theorem polyCirculant_row_zero (N : ℕ) [NeZero N] (a : PolyQuotRing N) :
    (polyCirculant N a).row 0 = TauCeti.polyToCodeword N (polyRep N a) := by
  ext j
  simp [Matrix.row_apply]

/-- Each subsequent row of `polyCirculant (m + 1) a` is the right cyclic shift of the
preceding row. -/
theorem polyCirculant_row_succ (m : ℕ) (a : PolyQuotRing (m + 1)) (i : Fin m) :
    (polyCirculant (m + 1) a).row i.succ =
      TauCeti.cyclicShift (ZMod 2) (m + 1) ((polyCirculant (m + 1) a).row i.castSucc) := by
  by_cases hm0 : m = 0
  · subst hm0; exact Fin.elim0 i
  · ext j
    simp only [Matrix.row_apply, polyCirculant_apply, TauCeti.cyclicShift_apply]
    congr 2
    have h1 : 1 % (m + 1) = 1 := Nat.mod_eq_of_lt (by omega)
    have hsymm : (TauCeti.cyclicShiftPerm (m + 1)).symm j = j - 1 := by
      apply Fin.ext
      rw [TauCeti.cyclicShiftPerm_symm_apply_val, Fin.val_sub, Fin.val_one', h1]
      congr 1
      omega
    have hsucc : i.succ = i.castSucc + 1 := by
      apply Fin.ext
      rw [Fin.val_add, Fin.val_one', h1, Fin.val_succ, Fin.val_castSucc,
        Nat.mod_eq_of_lt (by omega)]
    rw [hsymm, hsucc]
    abel

/-- `polyCirculant` is injective. -/
theorem polyCirculant_injective (N : ℕ) [NeZero N] :
    Function.Injective (polyCirculant N) := by
  intro a b h
  have ha := TauCeti.codewordToPoly_polyToCodeword_of_natDegree_lt (natDegree_polyRep_lt N a)
  have hb := TauCeti.codewordToPoly_polyToCodeword_of_natDegree_lt (natDegree_polyRep_lt N b)
  have hrow : (polyCirculant N a).row 0 = (polyCirculant N b).row 0 := by rw [h]
  rw [polyCirculant_row_zero, polyCirculant_row_zero] at hrow
  exact polyRep_injective N (ha.symm.trans ((congrArg TauCeti.codewordToPoly hrow).trans hb))

/-- `polyCirculant N 0 = 0`. -/
@[simp]
theorem polyCirculant_zero (N : ℕ) [NeZero N] : polyCirculant N 0 = 0 := by
  ext i j; simp

/-- `polyCirculant N 1 = 1`. -/
@[simp]
theorem polyCirculant_one (N : ℕ) [NeZero N] : polyCirculant N 1 = 1 := by
  have h1 : (1 : PolyQuotRing N) = polyQuotMk N 1 := rfl
  have hdeg : (1 : (ZMod 2)[X]).natDegree < N := by
    rw [Polynomial.natDegree_one]; exact NeZero.pos N
  ext i j
  rw [polyCirculant_apply, h1, polyRep_mk_of_natDegree_lt hdeg, Polynomial.coeff_one,
    Matrix.one_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : ((j - i : Fin N) : ℕ) ≠ 0 := fun h0 ↦ hij (sub_eq_zero.mp (Fin.ext h0)).symm
    simp [hij, hne]

/-- `polyCirculant N` preserves addition. -/
@[simp]
theorem polyCirculant_add (N : ℕ) [NeZero N] (a b : PolyQuotRing N) :
    polyCirculant N (a + b) = polyCirculant N a + polyCirculant N b := by
  ext i j; simp

/-- `polyCirculant N` preserves `(ZMod 2)`-scalar multiplication. -/
@[simp]
theorem polyCirculant_smul (N : ℕ) [NeZero N] (c : ZMod 2) (a : PolyQuotRing N) :
    polyCirculant N (c • a) = c • polyCirculant N a := by
  ext i j; simp

private lemma coeff_polyRep_X_mul (m : ℕ) (hm0 : m ≠ 0) (p : (ZMod 2)[X])
    (hp : p.natDegree < m + 1) (d : Fin (m + 1)) :
    (polyRep (m + 1) (polyQuotMk (m + 1) (X * p))).coeff (d : ℕ) =
      p.coeff ((d - 1 : Fin (m + 1)) : ℕ) := by
  set r : (ZMod 2)[X] := X * p - Polynomial.C (p.coeff m) * polyModulus (m + 1)
  have hdeg_rem : r.natDegree < m + 1 := by
    by_cases hzero : r = 0
    · rw [hzero, Polynomial.natDegree_zero]; omega
    · rw [Polynomial.natDegree_lt_iff_degree_lt hzero, Polynomial.degree_lt_iff_coeff_zero]
      intro k hk
      dsimp only [r]
      cases k with
      | zero => omega
      | succ k' =>
        rw [Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul,
          polyModulus_def, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_one]
        by_cases hkm : k' = m
        · subst hkm; simp
        · have hne1 : k' + 1 ≠ m + 1 := by omega
          have hne2 : k' + 1 ≠ 0 := by omega
          have hp0 : p.coeff k' = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          simp only [hne1, hne2, ↓reduceIte, add_zero, mul_zero, sub_zero, hp0]
  have hmod_eq : polyQuotMk (m + 1) (X * p) = polyQuotMk (m + 1) r := by
    rw [polyQuotMk_eq_iff]
    exact ⟨Polynomial.C (p.coeff m), by dsimp only [r]; ring⟩
  rw [hmod_eq, polyRep_mk_of_natDegree_lt hdeg_rem]
  dsimp only [r]
  rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, polyModulus_def, Polynomial.coeff_add,
    Polynomial.coeff_X_pow, Polynomial.coeff_one]
  have hne_top : (d : ℕ) ≠ m + 1 := by omega
  have h1mod : 1 % (m + 1) = 1 := Nat.mod_eq_of_lt (by omega)
  simp only [hne_top, ↓reduceIte, zero_add]
  by_cases hd0 : d = 0
  · have hdv : (d : ℕ) = 0 := congrArg Fin.val hd0
    have hm1 : ((d - 1 : Fin (m + 1)) : ℕ) = m := by
      rw [hd0, Fin.val_sub, Fin.val_zero, Fin.val_one', h1mod]
      simp only [Nat.add_sub_cancel, add_zero, Nat.mod_eq_of_lt (by omega : m < m + 1)]
    rw [hdv, hm1, Polynomial.coeff_X_mul_zero]
    simp [CharTwo.sub_eq_add]
  · have hdm1 : ((d - 1 : Fin (m + 1)) : ℕ) = (d : ℕ) - 1 :=
      Fin.val_sub_one_of_ne_zero hd0
    obtain ⟨k', hk'⟩ : ∃ k', (d : ℕ) = k' + 1 := ⟨(d : ℕ) - 1, by
      have : 0 < (d : ℕ) := Nat.pos_of_ne_zero fun h ↦ hd0 (Fin.ext h)
      omega⟩
    rw [hdm1, hk', Nat.add_sub_cancel, Polynomial.coeff_X_mul]
    simp

private lemma polyCirculant_X_mul (N : ℕ) [NeZero N] (b : PolyQuotRing N) :
    polyCirculant N (polyQuotMk N X * b) =
      polyCirculant N (polyQuotMk N X) * polyCirculant N b := by
  cases N with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ m =>
    by_cases hm0 : m = 0
    · subst hm0
      have hX1 : polyQuotMk 1 X = 1 := by
        rw [← map_one (polyQuotMk 1), polyQuotMk_eq_iff, polyModulus_eq_X_pow_sub_one, pow_one]
      rw [hX1, one_mul, polyCirculant_one, Matrix.one_mul]
    · ext i j
      rw [Matrix.mul_apply, polyCirculant_apply]
      have hlt : (X : (ZMod 2)[X]).natDegree < m + 1 := by
        rw [Polynomial.natDegree_X]; omega
      have h1mod : 1 % (m + 1) = 1 := Nat.mod_eq_of_lt (by omega)
      have hX_coeff : ∀ s : Fin (m + 1),
          polyCirculant (m + 1) (polyQuotMk (m + 1) X) i s = if s - i = 1 then 1 else 0 := by
        intro s
        rw [polyCirculant_apply, polyRep_mk_of_natDegree_lt hlt, Polynomial.coeff_X]
        by_cases hs : s - i = 1
        · simp only [hs, Fin.val_one', h1mod, ↓reduceIte]
        · have hne : ((s - i : Fin (m + 1)) : ℕ) ≠ 1 := by
            intro h1
            apply hs
            apply Fin.ext
            rw [h1, Fin.val_one', h1mod]
          simp [hs, Ne.symm hne]
      simp_rw [hX_coeff]
      rw [Finset.sum_eq_single (i + 1)]
      · simp only [add_sub_cancel_left, ↓reduceIte, one_mul, polyCirculant_apply]
        have hxb : polyQuotMk (m + 1) X * b =
            polyQuotMk (m + 1) (X * polyRep (m + 1) b) := by
          rw [map_mul, polyQuotMk_polyRep]
        rw [hxb, coeff_polyRep_X_mul m hm0 _ (natDegree_polyRep_lt (m + 1) b)]
        congr 2
        abel
      · intro s _ hs
        have hne : s - i ≠ 1 := fun h1 ↦ hs ((sub_eq_iff_eq_add.mp h1).trans (add_comm 1 i))
        simp [hne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma polyCirculant_X_pow_mul (N : ℕ) [NeZero N] (k : ℕ) (a : PolyQuotRing N) :
    polyCirculant N (polyQuotMk N (X ^ k) * a) =
      polyCirculant N (polyQuotMk N (X ^ k)) * polyCirculant N a := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    have hsplit : polyQuotMk N (X ^ (k + 1)) = polyQuotMk N (X ^ k) * polyQuotMk N X := by
      rw [pow_succ, map_mul]
    rw [hsplit, mul_assoc, ih, polyCirculant_X_mul, ← Matrix.mul_assoc]
    congr 1
    exact (ih (polyQuotMk N X)).symm

private lemma polyCirculant_C_mul (N : ℕ) [NeZero N] (c : ZMod 2) (a : PolyQuotRing N) :
    polyCirculant N (polyQuotMk N (Polynomial.C c) * a) = c • polyCirculant N a := by
  have hC : polyQuotMk N (Polynomial.C c) * a = c • a := by
    rw [Algebra.smul_def]; rfl
  rw [hC, polyCirculant_smul]

/-- Ring homomorphism sending `a ∈ R_N` to its `N × N` binary circulant matrix. -/
@[expose] noncomputable def polyCirculantHom (N : ℕ) [NeZero N] :
    PolyQuotRing N →+* Matrix (Fin N) (Fin N) (ZMod 2) where
  toFun := polyCirculant N
  map_one' := polyCirculant_one N
  map_mul' a b := by
    have ha : a = polyQuotMk N (polyRep N a) := (polyQuotMk_polyRep N a).symm
    rw [ha, (polyRep N a).as_sum_range, map_sum, Finset.sum_mul]
    have hlin : ∀ (s : Finset ℕ) (f : ℕ → PolyQuotRing N),
        polyCirculant N (∑ k ∈ s, f k) = ∑ k ∈ s, polyCirculant N (f k) := by
      intro s f
      induction s using Finset.induction_on with
      | empty => simp
      | insert x s hx ih => simp [Finset.sum_insert hx, ih]
    rw [hlin, hlin, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, mul_assoc, polyCirculant_C_mul,
      polyCirculant_X_pow_mul, polyCirculant_C_mul, smul_mul_assoc]
  map_zero' := polyCirculant_zero N
  map_add' := polyCirculant_add N

/-- `polyCirculantHom N a` agrees definitionally with `polyCirculant N a`. -/
@[simp]
theorem polyCirculantHom_apply (N : ℕ) [NeZero N] (a : PolyQuotRing N) :
    polyCirculantHom N a = polyCirculant N a := rfl

/-! ### 3. Polynomial transposition `aᵀ(x) = a(x⁻¹) mod (x^N + 1)` -/

/-- The polynomial transpose endomorphism `aᵀ(x) = a(x⁻¹) mod (x^N + 1)` on `R_N`, defined by
evaluating polynomials at `x^{N - 1}`. -/
noncomputable def polyTranspose (N : ℕ) : PolyQuotRing N →+* PolyQuotRing N :=
  Ideal.Quotient.lift _
    (Polynomial.eval₂RingHom ((polyQuotMk N).comp Polynomial.C) (polyQuotMk N (X ^ (N - 1))))
    fun p hp ↦ by
      rw [Ideal.mem_span_singleton] at hp
      obtain ⟨q, rfl⟩ := hp
      have hm : (Polynomial.eval₂RingHom ((polyQuotMk N).comp Polynomial.C)
          (polyQuotMk N (X ^ (N - 1)))) (polyModulus N) = 0 := by
        change Polynomial.eval₂ ((polyQuotMk N).comp Polynomial.C)
          (polyQuotMk N (X ^ (N - 1))) (X ^ N + 1) = 0
        rw [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_one]
        have hxpow : (polyQuotMk N (X ^ (N - 1))) ^ N = 1 := by
          rw [← map_pow, ← pow_mul, mul_comm, pow_mul, map_pow, polyQuotMk_X_pow, one_pow]
        rw [hxpow, ← map_one (polyQuotMk N), ← map_add, ← map_one (Polynomial.C (R := ZMod 2)),
          ← map_add, CharTwo.add_self_eq_zero, map_zero, map_zero]
      rw [map_mul, hm, zero_mul]

/-- Action of `polyTranspose N` on `polyQuotMk N X`. -/
@[simp]
theorem polyTranspose_X (N : ℕ) :
    polyTranspose N (polyQuotMk N X) = polyQuotMk N (X ^ (N - 1)) := by
  change Polynomial.eval₂ ((polyQuotMk N).comp Polynomial.C) (polyQuotMk N (X ^ (N - 1))) X = _
  simp

/-- Action of `polyTranspose N` on `polyQuotMk N (X ^ k)`. -/
theorem polyTranspose_X_pow (N : ℕ) (k : ℕ) :
    polyTranspose N (polyQuotMk N (X ^ k)) = polyQuotMk N (X ^ ((N - 1) * k)) := by
  rw [map_pow, map_pow, polyTranspose_X, ← map_pow, ← pow_mul]

/-- `polyQuotMk N X` is a unit in `PolyQuotRing N` with inverse `polyQuotMk N (X ^ (N - 1))`. -/
theorem isUnit_polyQuotMk_X (N : ℕ) [NeZero N] : IsUnit (polyQuotMk N X) := by
  refine ⟨⟨polyQuotMk N X, polyQuotMk N (X ^ (N - 1)), ?_, ?_⟩, rfl⟩
  · rw [← map_mul, ← pow_succ', Nat.sub_add_cancel (Nat.succ_le_of_lt (NeZero.pos N)),
      polyQuotMk_X_pow]
  · rw [← map_mul, ← pow_succ, Nat.sub_add_cancel (Nat.succ_le_of_lt (NeZero.pos N)),
      polyQuotMk_X_pow]

/-- Integer-exponent shift-transpose identity: for any `t : ℤ`,
`(x^t a)ᵀ = x^{-t} aᵀ` in `R_N`. -/
theorem polyTranspose_zpow_mul (N : ℕ) [NeZero N] (t : ℤ) (a : PolyQuotRing N) :
    polyTranspose N (((isUnit_polyQuotMk_X N).unit ^ t : (PolyQuotRing N)ˣ) * a) =
      ((isUnit_polyQuotMk_X N).unit ^ (-t) : (PolyQuotRing N)ˣ) * polyTranspose N a := by
  let u : (PolyQuotRing N)ˣ := (isUnit_polyQuotMk_X N).unit
  have hunit : polyTranspose N (u : PolyQuotRing N) = (u⁻¹ : (PolyQuotRing N)ˣ) := by
    apply Units.eq_inv_of_mul_eq_one_left
    change polyQuotMk N X * polyTranspose N (polyQuotMk N X) = 1
    rw [polyTranspose_X, ← map_mul, ← pow_succ',
      Nat.sub_add_cancel (Nat.succ_le_of_lt (NeZero.pos N)), polyQuotMk_X_pow]
  have hmap_u : Units.map (polyTranspose N).toMonoidHom u = u⁻¹ := Units.ext hunit
  change polyTranspose N ((u ^ t : (PolyQuotRing N)ˣ) * a) =
    (u ^ (-t) : (PolyQuotRing N)ˣ) * polyTranspose N a
  rw [map_mul]
  congr 1
  calc
    polyTranspose N ((u ^ t : (PolyQuotRing N)ˣ) : PolyQuotRing N)
        = (Units.map (polyTranspose N).toMonoidHom (u ^ t) : (PolyQuotRing N)ˣ) := rfl
    _ = ((Units.map (polyTranspose N).toMonoidHom u) ^ t : (PolyQuotRing N)ˣ) := by
        rw [map_zpow]
    _ = ((u⁻¹) ^ t : (PolyQuotRing N)ˣ) := by rw [hmap_u]
    _ = (u ^ (-t) : (PolyQuotRing N)ˣ) := by rw [inv_zpow, zpow_neg]

/-- Natural-exponent shift-transpose identity: for `t ≤ N`,
`(x^t a)ᵀ = x^{N - t} aᵀ` in `R_N`. -/
theorem polyTranspose_X_pow_mul (N : ℕ) [NeZero N] {t : ℕ} (ht : t ≤ N) (a : PolyQuotRing N) :
    polyTranspose N (polyQuotMk N (X ^ t) * a) =
      polyQuotMk N (X ^ (N - t)) * polyTranspose N a := by
  rw [map_mul, polyTranspose_X_pow]
  congr 1
  have hmod : ((N - 1) * t) % N = (N - t) % N := by
    by_cases ht0 : t = 0
    · subst ht0; simp
    · cases N with
      | zero => exact absurd rfl (NeZero.ne 0)
      | succ m =>
        cases t with
        | zero => contradiction
        | succ s =>
          have hlt : m + 1 - (s + 1) < m + 1 := by omega
          rw [Nat.mod_eq_of_lt hlt]
          have hle : s ≤ m := by omega
          have heq : (m + 1 - 1) * (s + 1) = (m + 1) * s + (m + 1 - (s + 1)) := by
            zify [hle]
            have hsub1 : ((m + 1 - (s + 1) : ℕ) : ℤ) = (m : ℤ) - (s : ℤ) := by omega
            have hsub2 : ((m + 1 - 1 : ℕ) : ℤ) = (m : ℤ) := by omega
            rw [hsub1, hsub2]
            ring
          rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  rw [polyQuotMk_X_pow_mod N ((N - 1) * t), hmod, ← polyQuotMk_X_pow_mod N (N - t)]

/-- `polyTranspose N` fixes scalar constants `polyQuotMk N (Polynomial.C c)`. -/
@[simp]
theorem polyTranspose_C (N : ℕ) (c : ZMod 2) :
    polyTranspose N (polyQuotMk N (Polynomial.C c)) = polyQuotMk N (Polynomial.C c) := by
  change Polynomial.eval₂ ((polyQuotMk N).comp Polynomial.C)
    (polyQuotMk N (X ^ (N - 1))) (Polynomial.C c) = _
  simp

/-- `polyTranspose N` is an involution: `(aᵀ)ᵀ = a`. -/
@[simp]
theorem polyTranspose_involutive (N : ℕ) [NeZero N] (a : PolyQuotRing N) :
    polyTranspose N (polyTranspose N a) = a := by
  have hX : polyTranspose N (polyTranspose N (polyQuotMk N X)) = polyQuotMk N X := by
    rw [polyTranspose_X, polyTranspose_X_pow]
    have h1 : (N - 1) * (N - 1) % N = 1 % N := by
      cases N with
      | zero => exact absurd rfl (NeZero.ne 0)
      | succ m =>
        cases m with
        | zero => simp
        | succ k =>
          have heq : (k + 1 + 1 - 1) * (k + 1 + 1 - 1) = (k + 2) * k + 1 := by
            simp only [Nat.add_sub_cancel]; ring
          rw [heq, Nat.mul_add_mod]
    rw [polyQuotMk_X_pow_mod, h1, ← polyQuotMk_X_pow_mod, pow_one]
  induction a using Quotient.inductionOn' with
  | h p =>
    change polyTranspose N (polyTranspose N (polyQuotMk N p)) = polyQuotMk N p
    rw [p.as_sum_range]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow,
      map_mul, map_pow, polyTranspose_C, polyTranspose_C, hX]

/-- The binary circulant matrix of `aᵀ` is the transpose of the binary circulant matrix of `a`. -/
theorem polyCirculant_polyTranspose (N : ℕ) [NeZero N] (a : PolyQuotRing N) :
    polyCirculant N (polyTranspose N a) = (polyCirculant N a)ᵀ := by
  have hX : polyCirculant N (polyTranspose N (polyQuotMk N X)) =
      (polyCirculant N (polyQuotMk N X))ᵀ := by
    cases N with
    | zero => exact absurd rfl (NeZero.ne 0)
    | succ m =>
      by_cases hm0 : m = 0
      · subst hm0
        have hX1 : polyQuotMk 1 X = 1 := by
          rw [← map_one (polyQuotMk 1), polyQuotMk_eq_iff, polyModulus_eq_X_pow_sub_one, pow_one]
        rw [hX1, map_one, polyCirculant_one, Matrix.transpose_one]
      · rw [polyTranspose_X]
        ext i j
        rw [Matrix.transpose_apply, polyCirculant_apply, polyCirculant_apply]
        have h1 : (X : (ZMod 2)[X]).natDegree < m + 1 := by
          rw [Polynomial.natDegree_X]; omega
        have hm : (X ^ m : (ZMod 2)[X]).natDegree < m + 1 := by
          rw [Polynomial.natDegree_X_pow]; omega
        simp only [Nat.add_sub_cancel]
        rw [polyRep_mk_of_natDegree_lt hm, polyRep_mk_of_natDegree_lt h1,
          Polynomial.coeff_X_pow, Polynomial.coeff_X]
        have h1_val : ((1 : Fin (m + 1)) : ℕ) = 1 := by
          rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
        have hm_val : ((-1 : Fin (m + 1)) : ℕ) = m := by
          rw [Fin.val_neg, h1_val]
          simp [hm0]
        have hiff : ((j - i : Fin (m + 1)) : ℕ) = m ↔ ((i - j : Fin (m + 1)) : ℕ) = 1 := by
          constructor
          · intro hji
            have hfin : j - i = -1 := Fin.ext (hji.trans hm_val.symm)
            have hfin' : i - j = 1 := by
              calc
                i - j = -(j - i) := (neg_sub j i).symm
                _ = -(-1 : Fin (m + 1)) := by rw [hfin]
                _ = 1 := neg_neg 1
            rw [hfin', h1_val]
          · intro hij
            have hfin : i - j = 1 := Fin.ext (hij.trans h1_val.symm)
            have hfin' : j - i = -1 := by
              calc
                j - i = -(i - j) := (neg_sub i j).symm
                _ = -1 := by rw [hfin]
            rw [hfin', hm_val]
        by_cases hcond : ((j - i : Fin (m + 1)) : ℕ) = m
        · have hcond' := hiff.mp hcond
          simp [hcond, hcond']
        · have hcond' : ((i - j : Fin (m + 1)) : ℕ) ≠ 1 := fun h1' ↦ hcond (hiff.mpr h1')
          simp [hcond, Ne.symm hcond']
  induction a using Quotient.inductionOn' with
  | h p =>
    change polyCirculant N (polyTranspose N (polyQuotMk N p)) =
      (polyCirculant N (polyQuotMk N p))ᵀ
    rw [p.as_sum_range]
    simp only [map_sum, ← polyCirculantHom_apply, Matrix.transpose_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow,
      polyTranspose_C, polyCirculantHom_apply, polyCirculantHom_apply,
      polyCirculant_C_mul, polyCirculant_C_mul, Matrix.transpose_smul]
    congr 1
    rw [← polyCirculantHom_apply, map_pow, polyCirculantHom_apply, hX, ← Matrix.transpose_pow]
    congr 1
    rw [← polyCirculantHom_apply, ← polyCirculantHom_apply, ← map_pow, map_pow]

/-- Negating `Fin N` indices conjugates `polyCirculant N a` into `(polyCirculant N a)ᵀ`. -/
theorem polyCirculant_submatrix_neg (N : ℕ) [NeZero N] (a : PolyQuotRing N) :
    (polyCirculant N a).submatrix (fun r : Fin N ↦ -r) (fun c : Fin N ↦ -c) =
      (polyCirculant N a)ᵀ := by
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.transpose_apply, polyCirculant_apply]
  congr 2
  calc
    -j - -i = i - j := by abel

/-! ### 4. Block circulant expansion of polynomial matrices -/

/-- The `JN × LN` binary circulant expansion of a `J × L` matrix `H` over `R_N`. -/
@[expose] noncomputable def blockCirculant (N : ℕ) [NeZero N] {J L : Type*}
    (H : Matrix J L (PolyQuotRing N)) :
    Matrix (J × Fin N) (L × Fin N) (ZMod 2) :=
  Matrix.of fun r c ↦ polyCirculant N (H r.1 c.1) r.2 c.2

/-- Entry evaluation of `blockCirculant`. -/
@[simp, grind =]
theorem blockCirculant_apply (N : ℕ) [NeZero N] {J L : Type*}
    (H : Matrix J L (PolyQuotRing N)) (r : J × Fin N) (c : L × Fin N) :
    blockCirculant N H r c = polyCirculant N (H r.1 c.1) r.2 c.2 := rfl

/-- Polynomial matrix conjugate-transpose `(Hᵀ)_{l, j} = (H_{j, l})ᵀ` over `R_N`. -/
@[expose] noncomputable def polyMatrixTranspose (N : ℕ) {J L : Type*}
    (H : Matrix J L (PolyQuotRing N)) :
    Matrix L J (PolyQuotRing N) :=
  Matrix.of fun l j ↦ polyTranspose N (H j l)

/-- Entry evaluation of `polyMatrixTranspose`. -/
@[simp, grind =]
theorem polyMatrixTranspose_apply (N : ℕ) {J L : Type*}
    (H : Matrix J L (PolyQuotRing N)) (l : L) (j : J) :
    polyMatrixTranspose N H l j = polyTranspose N (H j l) := rfl

/-- `blockCirculant` sends `0` to `0`. -/
@[simp]
theorem blockCirculant_zero (N : ℕ) [NeZero N] {J L : Type*} :
    blockCirculant N (0 : Matrix J L (PolyQuotRing N)) = 0 := by
  ext r c; simp

/-- `blockCirculant` preserves addition. -/
theorem blockCirculant_add (N : ℕ) [NeZero N] {J L : Type*}
    (A B : Matrix J L (PolyQuotRing N)) :
    blockCirculant N (A + B) = blockCirculant N A + blockCirculant N B := by
  ext r c; simp

/-- `blockCirculant` preserves matrix multiplication. -/
theorem blockCirculant_mul (N : ℕ) [NeZero N] {J K L : Type*} [Fintype K]
    (A : Matrix J K (PolyQuotRing N)) (B : Matrix K L (PolyQuotRing N)) :
    blockCirculant N (A * B) = blockCirculant N A * blockCirculant N B := by
  ext ⟨j, r⟩ ⟨l, c⟩
  simp only [blockCirculant_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [← polyCirculantHom_apply, map_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, polyCirculantHom_apply, polyCirculantHom_apply, Matrix.mul_apply]

/-- `blockCirculant` sends `1` to `1`. -/
@[simp]
theorem blockCirculant_one (N : ℕ) [NeZero N] {J : Type*} [DecidableEq J] :
    blockCirculant N (1 : Matrix J J (PolyQuotRing N)) = 1 := by
  ext ⟨j₁, r₁⟩ ⟨j₂, r₂⟩
  simp only [blockCirculant_apply, Matrix.one_apply]
  by_cases hj : j₁ = j₂
  · subst hj
    simp only [↓reduceIte, polyCirculant_one, Matrix.one_apply, Prod.mk.injEq, true_and]
  · simp [hj]

/-- `blockCirculant` intertwines `polyMatrixTranspose` with matrix transpose. -/
theorem blockCirculant_polyMatrixTranspose (N : ℕ) [NeZero N] {J L : Type*}
    (H : Matrix J L (PolyQuotRing N)) :
    blockCirculant N (polyMatrixTranspose N H) = (blockCirculant N H)ᵀ := by
  ext ⟨l, r⟩ ⟨j, c⟩
  simp only [blockCirculant_apply, polyMatrixTranspose_apply, Matrix.transpose_apply,
    polyCirculant_polyTranspose]

/-- Applying `polyTranspose N` entrywise to a polynomial matrix preserves the `(ZMod 2)`-rank of
its binary circulant expansion. -/
theorem rank_blockCirculant_map_polyTranspose (N : ℕ) [NeZero N] {J L : Type*}
    [Fintype L] (H : Matrix J L (PolyQuotRing N)) :
    (blockCirculant N (H.map (polyTranspose N))).rank = (blockCirculant N H).rank := by
  let eJ : J × Fin N ≃ J × Fin N := Equiv.prodCongr (Equiv.refl J) (Equiv.neg (Fin N))
  let eL : L × Fin N ≃ L × Fin N := Equiv.prodCongr (Equiv.refl L) (Equiv.neg (Fin N))
  have hsub : blockCirculant N (H.map (polyTranspose N)) =
      (blockCirculant N H).submatrix eJ eL := by
    ext ⟨j, r⟩ ⟨l, c⟩
    simp only [blockCirculant_apply, Matrix.map_apply, polyCirculant_polyTranspose,
      Matrix.submatrix_apply, eJ, eL, Equiv.prodCongr_apply, Equiv.neg_apply,
      Matrix.transpose_apply]
    exact (congrFun (congrFun (polyCirculant_submatrix_neg N (H j l)) r) c).symm
  rw [hsub, Matrix.rank_submatrix]

end Papers.arxiv_2610_19459
