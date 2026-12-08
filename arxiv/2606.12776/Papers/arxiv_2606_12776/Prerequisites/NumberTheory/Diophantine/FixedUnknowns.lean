module

/- Source paper attribution (adapted work):
   Adapted from: Yuchen Ding and Junfeng Li, "An AI Proof of 18-Variable Undecidability for
   Diophantine Equations over Z[i]", arXiv:2606.12776v1 (2026-06-11),
   https://arxiv.org/abs/2606.12776v1. Copyright (c) 2026 Yuchen Ding and Junfeng Li, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legalcode at
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (CC BY 4.0 Sec. 5). Modifications: AI-generated Lean 4 formalization adapted from the
   source preprint; no endorsement by the original authors or licensors is implied.
-/

public import PaperLib.Computability.EffectiveAlgebra.Polynomial.Multivariate
public import PaperLib.NumberTheory.Diophantine.GaussianInt
public import Mathlib.Algebra.MvPolynomial.Equiv

import PaperLib.NumberTheory.Diophantine.DPRM
import PaperLib.NumberTheory.Diophantine.SunTenUnknowns

/-!
# Fixed-Variable Diophantine Undecidability and Sun's Ten-Unknown Theorem

This module develops fixed-variable Diophantine infrastructure over `ℤ` and `GaussianInt` (`ℤ[i]`):

1. **Univariate and parameter-substitution bridges** (under standard Lean axioms): computable ring
   isomorphism `PaperLib.MvPolynomial.finOneEquivPoly : MvPolynomial (Fin 1) R ≃+* Polynomial R`,
   and computable parameter specialization `PaperLib.MvPolynomial.substParam` substituting `a : ℤ`
   into the parameter coordinate of `MvPolynomial (Fin 1 ⊕ Fin m) ℤ`.
2. **One-variable root decidability and sharpness obstructions** (under standard Lean axioms):
   decidability of `∃ x : Fin 1 → R, P(x) = 0` over `ℤ` and `GaussianInt`
   (`PaperLib.MvPolynomial.computablePred_exists_eval_int_one`,
   `PaperLib.MvPolynomial.computablePred_exists_eval_gaussianInt_one`,
   `PaperLib.MvPolynomial.computablePred_exists_aeval_gaussianInt_one`), proving that `1`
   existential unknown cannot represent `Nat.Partrec.diagonalHaltingSet` over either `ℤ` or
   `GaussianInt` (`PaperLib.MvPolynomial.not_exists_fixedVar_one_int_diagonalHalting`,
   `PaperLib.MvPolynomial.not_exists_fixedVar_one_gaussianInt_diagonalHalting`).
3. **Unbounded-arity Hilbert's Tenth Problem over `ℤ[i]`** (under standard Lean axioms): combining
   `DPRM.lean` with the integer test (`GaussianInt.isInt_iff_exists_intTest`), relation-combining
   polynomial (`GaussianInt.exists_combineSquaresDvdPoly_eq_zero_iff`), and nonzero-divisibility
   gadget (`Int.exists_dvd_nonzeroDivGadget`) yields undecidability of Diophantine solvability over
   `GaussianInt` (`PaperLib.MvPolynomial.not_computablePred_exists_aeval_gaussianInt_eq_zero`,
   `PaperLib.MvPolynomial.exists_not_computablePred_aeval_fin_gaussianInt`,
   `PaperLib.MvPolynomial.exists_not_computablePred_eval_fin_gaussianInt`).
4. **Sun's fixed-variable theorem and corollaries** (under standard Lean axioms): unconditional
   base-case witnesses on `∅`, `Set.univ`, finite sets, and even natural numbers, a direct proof of
   `PaperLib.REPred.sun_fixedVar_ten_int_nonzero` (Sun 2021, Theorem 1.1(ii)) via
   `PaperLib.NumberTheory.Diophantine.SunTenUnknowns`, and consequences including undecidability for
   `10`-variable integer equations with one nonzero variable and `12`-variable unrestricted
   integer equations.

## Main definitions

- `PaperLib.MvPolynomial.finOneEquivPoly`: computable ring isomorphism
  `MvPolynomial (Fin 1) R ≃+* Polynomial R`.
- `PaperLib.MvPolynomial.substParam`: computable parameter specialization for
  `MvPolynomial (Fin 1 ⊕ Fin m) ℤ`.

## Main results

- `PaperLib.MvPolynomial.finOneEquivPoly_def`, `PaperLib.MvPolynomial.finOneEquivPoly_C`,
  `PaperLib.MvPolynomial.finOneEquivPoly_X`, `PaperLib.MvPolynomial.eval_eq_eval_finOneEquivPoly`,
  `PaperLib.MvPolynomial.computable_finOneEquivPoly`, `PaperLib.MvPolynomial.substParam_def`,
  `PaperLib.MvPolynomial.aeval_substParam`, `PaperLib.MvPolynomial.eval_substParam`,
  `PaperLib.MvPolynomial.computable_substParam`.
- `PaperLib.MvPolynomial.computablePred_exists_eval_int_one`,
  `PaperLib.MvPolynomial.computablePred_exists_eval_gaussianInt_one`,
  `PaperLib.MvPolynomial.computablePred_exists_aeval_gaussianInt_one`,
  `PaperLib.MvPolynomial.not_exists_fixedVar_one_int_diagonalHalting`,
  `PaperLib.MvPolynomial.not_exists_fixedVar_one_gaussianInt_diagonalHalting`.
- `PaperLib.MvPolynomial.not_computablePred_exists_aeval_gaussianInt_eq_zero`,
  `PaperLib.MvPolynomial.exists_not_computablePred_aeval_fin_gaussianInt`,
  `PaperLib.MvPolynomial.exists_not_computablePred_eval_fin_gaussianInt`.
- `PaperLib.REPred.exists_fixedVar_ten_int_nonzero_empty`,
  `PaperLib.REPred.exists_fixedVar_ten_int_nonzero_univ`,
  `PaperLib.REPred.exists_fixedVar_ten_int_nonzero_of_finite`,
  `PaperLib.REPred.exists_fixedVar_ten_int_nonzero_even`,
  `PaperLib.REPred.not_exists_fixedVar_ten_int_nonzero_diagonalHaltingCompl`.
- `PaperLib.REPred.sun_fixedVar_ten_int_nonzero`.
- `PaperLib.REPred.exists_fixedVar_ten_int_nonzero_diagonalHalting`,
  `PaperLib.MvPolynomial.exists_noncomputable_rePred_fixedVar_ten_int_nonzero`,
  `PaperLib.MvPolynomial.not_computablePred_exists_eval_int_ten_nonzero`,
  `PaperLib.MvPolynomial.not_computablePred_exists_eval_fin_int_ten_nonzero`,
  `PaperLib.MvPolynomial.not_computablePred_exists_eval_fin_int_twelve`.

## Implementation notes

Corresponds 1-to-1.

## References

- Z.-W. Sun, *Further results on Hilbert's Tenth Problem*, *Sci. China Math.* **64** (2021),
  no. 2, 281–306, DOI: `10.1007/s11425-020-1813-5`.
- J. P. Jones, *Universal Diophantine equation*, *J. Symbolic Logic* **47** (1982), no. 3,
  549–571, DOI: `10.2307/2273588`.
- M. Davis, Yu. Matiyasevich, and J. Robinson, *Hilbert's tenth problem. Diophantine equations:
  positive aspects of a negative solution*, in *Mathematical Developments Arising from Hilbert
  Problems*, Proc. Sympos. Pure Math. **28**, AMS, 1976, pp. 323–378,
  DOI: `10.1090/pspum/028.2/0432534`.
- A. Shlapentokh, *Hilbert's Tenth Problem: Diophantine Classes and Extensions to Global Fields*,
  New Math. Monogr. **7**, Cambridge University Press, 2006,
  DOI: `10.1017/cbo9780511542954`.
- G. S. Boolos, J. P. Burgess, and R. C. Jeffrey, *Computability and Logic*, 4th ed.,
  Cambridge University Press, 2002, DOI: `10.1017/cbo9781139164931`.

## Tags

Hilbert's tenth problem, Diophantine equations, fixed unknowns, Gaussian integers, undecidability
-/

public section

open Encodable

namespace PaperLib.MvPolynomial

open _root_.MvPolynomial

/-! ### 1. Univariate equivalence and parameter specialization -/

section UnivariateAndParam

/-- Canonical ring isomorphism `MvPolynomial (Fin 1) R ≃+* Polynomial R`. -/
@[expose] noncomputable def finOneEquivPoly (R : Type*) [CommSemiring R] :
    MvPolynomial (Fin 1) R ≃+* Polynomial R :=
  (finSuccEquiv R 0).toRingEquiv.trans (Polynomial.mapEquiv (isEmptyRingEquiv R (Fin 0)))

/-- Definitional unfolding of `PaperLib.MvPolynomial.finOneEquivPoly`. -/
theorem finOneEquivPoly_def (R : Type*) [CommSemiring R] :
    finOneEquivPoly R =
      (finSuccEquiv R 0).toRingEquiv.trans (Polynomial.mapEquiv (isEmptyRingEquiv R (Fin 0))) :=
  rfl

/-- Applying `PaperLib.MvPolynomial.finOneEquivPoly R` to a constant polynomial yields
`Polynomial.C r`. -/
@[simp, grind =]
theorem finOneEquivPoly_C {R : Type*} [CommSemiring R] (r : R) :
    finOneEquivPoly R (C r) = Polynomial.C r := by
  simp [finOneEquivPoly, finSuccEquiv_apply]

/-- Applying `PaperLib.MvPolynomial.finOneEquivPoly R` to `X 0` yields `Polynomial.X`. -/
@[simp, grind =]
theorem finOneEquivPoly_X {R : Type*} [CommSemiring R] :
    finOneEquivPoly R (X 0) = Polynomial.X := by
  change Polynomial.mapEquiv (isEmptyRingEquiv R (Fin 0)) (finSuccEquiv R 0 (X 0)) = Polynomial.X
  rw [finSuccEquiv_X_zero, Polynomial.mapEquiv_apply, Polynomial.map_X]

/-- Evaluating a univariate `MvPolynomial (Fin 1) R` agrees with `Polynomial.eval` across
`PaperLib.MvPolynomial.finOneEquivPoly R`. -/
@[simp, grind =]
theorem eval_eq_eval_finOneEquivPoly {R : Type*} [CommSemiring R]
    (x : Fin 1 → R) (P : MvPolynomial (Fin 1) R) :
    eval x P = Polynomial.eval (x 0) (finOneEquivPoly R P) := by
  have h : (eval x : MvPolynomial (Fin 1) R →+* R) =
      (Polynomial.evalRingHom (x 0)).comp (finOneEquivPoly R).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp
    · intro i; fin_cases i
      change eval x (X 0) = Polynomial.eval (x 0) (finOneEquivPoly R (X 0))
      simp
  exact DFunLike.congr_fun h P

/-- `PaperLib.MvPolynomial.finOneEquivPoly R` is computable over any
`[CommSemiring R] [Primcodable R]`. -/
theorem computable_finOneEquivPoly {R : Type*} [CommSemiring R] [Primcodable R] :
    Computable (finOneEquivPoly R) :=
  (Polynomial.computable_map computable_isEmptyRingEquiv).comp (computable_finSuccEquiv 0)

/-- Specialize the left parameter variable `Sum.inl 0` of `P : MvPolynomial (Fin 1 ⊕ Fin m) ℤ`
to `a : ℤ`, producing an `m`-variable polynomial in `MvPolynomial (Fin m) ℤ`. -/
@[expose] noncomputable def substParam {m : ℕ} (P : MvPolynomial (Fin 1 ⊕ Fin m) ℤ) (a : ℤ) :
    MvPolynomial (Fin m) ℤ :=
  eval₂ (C : ℤ →+* MvPolynomial (Fin m) ℤ) (Sum.elim (fun _ ↦ C a) X) P

/-- Definitional unfolding of `PaperLib.MvPolynomial.substParam`. -/
theorem substParam_def {m : ℕ} (P : MvPolynomial (Fin 1 ⊕ Fin m) ℤ) (a : ℤ) :
    substParam P a = eval₂ (C : ℤ →+* MvPolynomial (Fin m) ℤ) (Sum.elim (fun _ ↦ C a) X) P :=
  rfl

/-- Evaluating `MvPolynomial.substParam P a` along `aeval x` equals evaluating `P` at
`Sum.elim ![(a : R)] x`. -/
@[simp, grind =]
theorem aeval_substParam {R : Type*} [CommRing R] {m : ℕ}
    (P : MvPolynomial (Fin 1 ⊕ Fin m) ℤ) (a : ℤ) (x : Fin m → R) :
    aeval x (substParam P a) = aeval (Sum.elim ![(a : R)] x) P := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [substParam, eval₂_C, aeval_C, aeval_C]
  | add p q hp hq =>
    simp only [substParam] at hp hq ⊢
    rw [eval₂_add, map_add, map_add, hp, hq]
  | mul_X p s ih =>
    simp only [substParam] at ih ⊢
    rw [eval₂_mul, map_mul, map_mul, ih, eval₂_X]
    rcases s with i | j
    · fin_cases i; simp
    · simp

/-- Integer `eval` specialization of `MvPolynomial.aeval_substParam`. -/
theorem eval_substParam {m : ℕ} (P : MvPolynomial (Fin 1 ⊕ Fin m) ℤ) (a : ℤ) (x : Fin m → ℤ) :
    eval x (substParam P a) = eval (Sum.elim ![a] x) P := by
  have h := aeval_substParam (R := ℤ) P a x
  simp only [aeval_def, Algebra.algebraMap_self, Int.cast_id] at h
  exact h

/-- For fixed `P : MvPolynomial (Fin 1 ⊕ Fin m) ℤ`, `MvPolynomial.substParam P` is computable. -/
theorem computable_substParam {m : ℕ} (P : MvPolynomial (Fin 1 ⊕ Fin m) ℤ) :
    Computable (substParam P) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    exact (Computable.const (C c : MvPolynomial (Fin m) ℤ)).of_eq fun _ ↦
      (eval₂_C _ _ c).symm
  | add p q hp hq =>
    exact (hp.add hq).of_eq fun _ ↦ (eval₂_add (C : ℤ →+* MvPolynomial (Fin m) ℤ) _).symm
  | mul_X p s ih =>
    rcases s with i | j
    · exact (ih.mul (computable_C_fin m)).of_eq fun a ↦ by
        simp [substParam, eval₂_mul, eval₂_X]
    · exact (ih.mul (Computable.const (X j))).of_eq fun a ↦ by
        simp [substParam, eval₂_mul, eval₂_X]

end UnivariateAndParam

/-! ### 2. One-variable root decidability and sharpness counterexamples -/

section OneVariableDecidability

/-- One-variable Diophantine solvability over `ℤ` is a computable predicate on
`MvPolynomial (Fin 1) ℤ`. -/
theorem computablePred_exists_eval_int_one :
    ComputablePred fun P : MvPolynomial (Fin 1) ℤ ↦ ∃ x : Fin 1 → ℤ, eval x P = 0 := by
  refine ComputablePred.computable_of_manyOneReducible
    ⟨finOneEquivPoly ℤ, computable_finOneEquivPoly, fun P ↦ ?_⟩
    Polynomial.computablePred_hasRoot_int
  simp only [Polynomial.hasRoot_iff]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨x 0, by rwa [← eval_eq_eval_finOneEquivPoly]⟩,
    fun ⟨a, ha⟩ ↦ ⟨fun _ ↦ a, by rw [eval_eq_eval_finOneEquivPoly]; exact ha⟩⟩

/-- One-variable Diophantine solvability over `GaussianInt` is a computable predicate on
`MvPolynomial (Fin 1) GaussianInt`. -/
theorem computablePred_exists_eval_gaussianInt_one :
    ComputablePred fun P : MvPolynomial (Fin 1) GaussianInt ↦
      ∃ x : Fin 1 → GaussianInt, eval x P = 0 := by
  refine ComputablePred.computable_of_manyOneReducible
    ⟨finOneEquivPoly GaussianInt, computable_finOneEquivPoly, fun P ↦ ?_⟩
    Polynomial.computablePred_hasRoot_gaussianInt
  simp only [Polynomial.hasRoot_iff]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨x 0, by rwa [← eval_eq_eval_finOneEquivPoly]⟩,
    fun ⟨a, ha⟩ ↦ ⟨fun _ ↦ a, by rw [eval_eq_eval_finOneEquivPoly]; exact ha⟩⟩

/-- One-variable Diophantine solvability over `GaussianInt` is a computable predicate on
`MvPolynomial (Fin 1) ℤ`. -/
theorem computablePred_exists_aeval_gaussianInt_one :
    ComputablePred fun P : MvPolynomial (Fin 1) ℤ ↦ ∃ x : Fin 1 → GaussianInt, aeval x P = 0 := by
  have hmap : Computable (map (Int.castRingHom GaussianInt) :
      MvPolynomial (Fin 1) ℤ → MvPolynomial (Fin 1) GaussianInt) :=
    computable_map_fin 1 (computable_intCast.of_eq fun _ ↦ rfl)
  refine ComputablePred.computable_of_manyOneReducible ⟨_, hmap, fun P ↦ ?_⟩
    computablePred_exists_eval_gaussianInt_one
  refine exists_congr fun x ↦ ?_
  rw [eval_map]
  rfl

/-- **Sharpness of unknown count over `ℤ`**: no polynomial in `MvPolynomial (Fin 1 ⊕ Fin 1) ℤ`
(with `1` existential integer unknown) can represent `Nat.Partrec.diagonalHaltingSet`. -/
theorem not_exists_fixedVar_one_int_diagonalHalting :
    ¬ ∃ P : MvPolynomial (Fin 1 ⊕ Fin 1) ℤ, ∀ a : ℕ,
      a ∈ Nat.Partrec.diagonalHaltingSet ↔
        ∃ z : Fin 1 → ℤ, eval (Sum.elim ![(a : ℤ)] z) P = 0 := by
  rintro ⟨P, hP⟩
  have hcomp : ComputablePred (· ∈ Nat.Partrec.diagonalHaltingSet) := by
    refine ComputablePred.computable_of_manyOneReducible
      ⟨fun a : ℕ ↦ substParam P (a : ℤ),
        (computable_substParam P).comp Computability.primrec_int_ofNat.to_comp, fun a ↦ ?_⟩
      computablePred_exists_eval_int_one
    dsimp only
    rw [hP a]
    exact exists_congr fun z ↦ by rw [eval_substParam]
  exact Nat.Partrec.isOneOneComplete_diagonalHaltingSet.isManyOneComplete.not_computablePred hcomp

/-- **Sharpness of unknown count over `ℤ[i]`**: no polynomial in `MvPolynomial (Fin 1 ⊕ Fin 1) ℤ`
(with `1` existential Gaussian-integer unknown) can represent `Nat.Partrec.diagonalHaltingSet`. -/
theorem not_exists_fixedVar_one_gaussianInt_diagonalHalting :
    ¬ ∃ P : MvPolynomial (Fin 1 ⊕ Fin 1) ℤ, ∀ a : ℕ,
      a ∈ Nat.Partrec.diagonalHaltingSet ↔
        ∃ z : Fin 1 → GaussianInt, aeval (Sum.elim ![(a : GaussianInt)] z) P = 0 := by
  rintro ⟨P, hP⟩
  have hcomp : ComputablePred (· ∈ Nat.Partrec.diagonalHaltingSet) := by
    refine ComputablePred.computable_of_manyOneReducible
      ⟨fun a : ℕ ↦ substParam P (a : ℤ),
        (computable_substParam P).comp Computability.primrec_int_ofNat.to_comp, fun a ↦ ?_⟩
      computablePred_exists_aeval_gaussianInt_one
    dsimp only
    rw [hP a]
    exact exists_congr fun z ↦ by simp [aeval_substParam]
  exact Nat.Partrec.isOneOneComplete_diagonalHaltingSet.isManyOneComplete.not_computablePred hcomp

end OneVariableDecidability

/-! ### 3. Unbounded-arity Hilbert's Tenth Problem over `ℤ[i]` (under standard Lean axioms) -/

section UnboundedGaussianIntHTP

private noncomputable def gaussWitnessEquiv (m : ℕ) :
    Fin m ⊕ (Fin m ⊕ (Fin m ⊕ (Fin m ⊕ (Fin m ⊕ Fin 2)))) ≃ Fin (5 * m + 2) :=
  ((Equiv.sumCongr (Equiv.refl (Fin m))
    (Equiv.sumCongr (Equiv.refl (Fin m))
      (Equiv.sumCongr (Equiv.refl (Fin m))
        (Equiv.sumCongr (Equiv.refl (Fin m)) finSumFinEquiv)))).trans
    (Equiv.sumCongr (Equiv.refl (Fin m))
      (Equiv.sumCongr (Equiv.refl (Fin m))
        (Equiv.sumCongr (Equiv.refl (Fin m)) finSumFinEquiv)))).trans
    ((Equiv.sumCongr (Equiv.refl (Fin m))
      (Equiv.sumCongr (Equiv.refl (Fin m)) finSumFinEquiv)).trans
      ((Equiv.sumCongr (Equiv.refl (Fin m)) finSumFinEquiv).trans
        (finSumFinEquiv.trans (finCongr (by omega)))))

private noncomputable def intTestEqPoly {σ : Type*} (U V Y : MvPolynomial σ ℤ) :
    MvPolynomial σ ℤ :=
  4 * (2 * V * (2 * (2 * U + 1) ^ 2 + 1) - Y) ^ 2 - 3 * Y ^ 2 - 1

private lemma aeval_intTestEqPoly {σ : Type*} (x : σ → GaussianInt)
    (U V Y : MvPolynomial σ ℤ) :
    aeval x (intTestEqPoly U V Y) = GaussianInt.intTestEq (aeval x U) (aeval x V) (aeval x Y) := by
  rw [GaussianInt.intTestEq_def]
  simp [intTestEqPoly]

private noncomputable def intTestSqPoly {σ : Type*} (U X Y : MvPolynomial σ ℤ) :
    MvPolynomial σ ℤ :=
  3 * Y ^ 2 * (2 * U + 1 - X * Y) ^ 2 + 1

private lemma aeval_intTestSqPoly {σ : Type*} (x : σ → GaussianInt)
    (U X Y : MvPolynomial σ ℤ) :
    aeval x (intTestSqPoly U X Y) = GaussianInt.intTestSq (aeval x U) (aeval x X) (aeval x Y) := by
  rw [GaussianInt.intTestSq_def]
  simp [intTestSqPoly]

private noncomputable def combinePoly {σ : Type*} (A₁ A₂ S T M : MvPolynomial σ ℤ) :
    MvPolynomial σ ℤ :=
  (T - M * S) ^ 4 - 2 * (A₁ + A₂) * S ^ 2 * (T - M * S) ^ 2 + (A₁ - A₂) ^ 2 * S ^ 4

private lemma aeval_combinePoly {σ : Type*} (x : σ → GaussianInt)
    (A₁ A₂ S T M : MvPolynomial σ ℤ) :
    aeval x (combinePoly A₁ A₂ S T M) =
      GaussianInt.combineSquaresDvdPoly (aeval x A₁) (aeval x A₂)
        (aeval x S) (aeval x T) (aeval x M) := by
  rw [GaussianInt.combineSquaresDvdPoly_def]
  simp [combinePoly]

private lemma intCast_eval_eq_aeval {σ : Type*} (v : σ → ℤ) (P : MvPolynomial σ ℤ) :
    ((eval v P : ℤ) : GaussianInt) = aeval (fun s ↦ (v s : GaussianInt)) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p s ih => simp [ih]

private noncomputable def idxY {m : ℕ} (j : Fin m) : Fin (5 * m + 2) :=
  gaussWitnessEquiv m (.inl j)

private noncomputable def idxV {m : ℕ} (j : Fin m) : Fin (5 * m + 2) :=
  gaussWitnessEquiv m (.inr (.inl j))

private noncomputable def idxX {m : ℕ} (j : Fin m) : Fin (5 * m + 2) :=
  gaussWitnessEquiv m (.inr (.inr (.inl j)))

private noncomputable def idxYY {m : ℕ} (j : Fin m) : Fin (5 * m + 2) :=
  gaussWitnessEquiv m (.inr (.inr (.inr (.inl j))))

private noncomputable def idxW {m : ℕ} (j : Fin m) : Fin (5 * m + 2) :=
  gaussWitnessEquiv m (.inr (.inr (.inr (.inr (.inl j)))))

private noncomputable def idxR (m : ℕ) : Fin (5 * m + 2) :=
  gaussWitnessEquiv m (.inr (.inr (.inr (.inr (.inr 0)))))

private noncomputable def idxM (m : ℕ) : Fin (5 * m + 2) :=
  gaussWitnessEquiv m (.inr (.inr (.inr (.inr (.inr 1)))))

private noncomputable def liftCombPoly (m : ℕ) : MvPolynomial (Fin 1 ⊕ Fin (5 * m + 2)) ℤ :=
  combinePoly 0 1 (∏ j : Fin m, X (Sum.inr (idxV j)))
    ((2 * X (Sum.inr (idxR m)) + 1) * (3 * X (Sum.inr (idxR m)) + 1))
    (X (Sum.inr (idxM m)))

private noncomputable def liftEqE {m : ℕ} (j : Fin m) :
    MvPolynomial (Fin 1 ⊕ Fin (5 * m + 2)) ℤ :=
  intTestEqPoly (X (Sum.inr (idxY j))) (X (Sum.inr (idxV j))) (X (Sum.inr (idxYY j)))

private noncomputable def liftEqB {m : ℕ} (j : Fin m) :
    MvPolynomial (Fin 1 ⊕ Fin (5 * m + 2)) ℤ :=
  intTestSqPoly (X (Sum.inr (idxY j))) (X (Sum.inr (idxX j))) (X (Sum.inr (idxYY j))) -
    X (Sum.inr (idxW j)) ^ 2

private noncomputable def liftIntPolyToGaussianInt {m : ℕ}
    (P : MvPolynomial (Fin 1 ⊕ Fin m) ℤ) : MvPolynomial (Fin 1 ⊕ Fin (5 * m + 2)) ℤ :=
  combineEqList
    (rename (Sum.map id idxY) P :: liftCombPoly m ::
      (List.ofFn (liftEqE (m := m)) ++ List.ofFn (liftEqB (m := m))))

private lemma exists_eval_int_iff_exists_aeval_lift {m : ℕ}
    (P : MvPolynomial (Fin 1 ⊕ Fin m) ℤ) (a : ℕ) :
    (∃ y : Fin m → ℤ, eval (Sum.elim ![(a : ℤ)] y) P = 0) ↔
      ∃ x : Fin (5 * m + 2) → GaussianInt,
        aeval (Sum.elim ![(a : GaussianInt)] x) (liftIntPolyToGaussianInt P) = 0 := by
  constructor
  · rintro ⟨y, hy⟩
    choose V₀ X₀ Y₀ W₀ hV hE hW using fun j : Fin m ↦
      GaussianInt.exists_int_intTest_of_isInt (GaussianInt.isInt_intCast (y j))
    let prodV : ℤ := ∏ j : Fin m, V₀ j
    have hprodV : prodV ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ hV j
    obtain ⟨R, hR⟩ := Int.exists_dvd_nonzeroDivGadget hprodV
    have hdvd : (prodV : GaussianInt) ∣ GaussianInt.nonzeroDivGadget (R : GaussianInt) := by
      rcases hR with ⟨k, hk⟩
      refine ⟨(k : GaussianInt), ?_⟩
      have hcast :
          ((2 * R + 1) * (3 * R + 1) : GaussianInt) = ((prodV * k : ℤ) : GaussianInt) := by
        exact_mod_cast hk
      rw [GaussianInt.nonzeroDivGadget_def]
      simpa using hcast
    obtain ⟨M, hM⟩ := (GaussianInt.exists_combineSquaresDvdPoly_eq_zero_iff
      (A₁ := (0 : GaussianInt)) (A₂ := 1) (S := (prodV : GaussianInt))
      (T := GaussianInt.nonzeroDivGadget (R : GaussianInt)) (by decide)
      (Int.cast_ne_zero.mpr hprodV)).mp ⟨IsSquare.zero, IsSquare.one, hdvd⟩
    let u : Fin (5 * m + 2) → GaussianInt :=
      (Sum.elim (fun j ↦ (y j : GaussianInt))
        (Sum.elim (fun j ↦ (V₀ j : GaussianInt))
          (Sum.elim (fun j ↦ (X₀ j : GaussianInt))
            (Sum.elim (fun j ↦ (Y₀ j : GaussianInt))
              (Sum.elim (fun j ↦ (W₀ j : GaussianInt)) ![(R : GaussianInt), M]))))) ∘
        (gaussWitnessEquiv m).symm
    refine ⟨u, ?_⟩
    rw [liftIntPolyToGaussianInt, aeval_combineEqList_eq_zero_iff_gaussianInt]
    intro q hq
    simp only [List.mem_cons, List.mem_append, List.mem_ofFn] at hq
    rcases hq with rfl | rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [aeval_rename]
      have hsub : Sum.elim ![(a : GaussianInt)] u ∘ Sum.map id idxY =
          fun s ↦ ((Sum.elim ![(a : ℤ)] y s : ℤ) : GaussianInt) := by
        funext s; rcases s with i | j
        · fin_cases i; simp
        · simp [u, idxY]
      rw [hsub, ← intCast_eval_eq_aeval, hy, Int.cast_zero]
    · rw [liftCombPoly, aeval_combinePoly]
      have huV : aeval (Sum.elim ![(a : GaussianInt)] u)
          (∏ j : Fin m, (X (Sum.inr (idxV j)) : MvPolynomial (Fin 1 ⊕ Fin (5 * m + 2)) ℤ)) =
          (prodV : GaussianInt) := by
        simp [u, idxV, prodV]
      have huR : aeval (Sum.elim ![(a : GaussianInt)] u)
          (((2 * X (Sum.inr (idxR m)) + 1) * (3 * X (Sum.inr (idxR m)) + 1) :
            MvPolynomial (Fin 1 ⊕ Fin (5 * m + 2)) ℤ)) =
          GaussianInt.nonzeroDivGadget (R : GaussianInt) := by
        rw [GaussianInt.nonzeroDivGadget_def]
        simp [u, idxR]
      have huM : aeval (Sum.elim ![(a : GaussianInt)] u)
          (X (Sum.inr (idxM m)) : MvPolynomial (Fin 1 ⊕ Fin (5 * m + 2)) ℤ) = M := by
        simp [u, idxM]
      rw [map_zero, map_one, huV, huR, huM]
      exact hM
    · rw [liftEqE, aeval_intTestEqPoly]
      have h1 : aeval (Sum.elim ![(a : GaussianInt)] u) (X (R := ℤ) (Sum.inr (idxY j))) =
          ((y j : ℤ) : GaussianInt) := by simp [u, idxY]
      have h2 : aeval (Sum.elim ![(a : GaussianInt)] u) (X (R := ℤ) (Sum.inr (idxV j))) =
          ((V₀ j : ℤ) : GaussianInt) := by simp [u, idxV]
      have h3 : aeval (Sum.elim ![(a : GaussianInt)] u) (X (R := ℤ) (Sum.inr (idxYY j))) =
          ((Y₀ j : ℤ) : GaussianInt) := by simp [u, idxYY]
      rw [h1, h2, h3]
      exact hE j
    · rw [liftEqB, map_sub, map_pow, aeval_intTestSqPoly]
      have h1 : aeval (Sum.elim ![(a : GaussianInt)] u) (X (R := ℤ) (Sum.inr (idxY j))) =
          ((y j : ℤ) : GaussianInt) := by simp [u, idxY]
      have h2 : aeval (Sum.elim ![(a : GaussianInt)] u) (X (R := ℤ) (Sum.inr (idxX j))) =
          ((X₀ j : ℤ) : GaussianInt) := by simp [u, idxX]
      have h3 : aeval (Sum.elim ![(a : GaussianInt)] u) (X (R := ℤ) (Sum.inr (idxYY j))) =
          ((Y₀ j : ℤ) : GaussianInt) := by simp [u, idxYY]
      have h4 : aeval (Sum.elim ![(a : GaussianInt)] u) (X (R := ℤ) (Sum.inr (idxW j))) =
          ((W₀ j : ℤ) : GaussianInt) := by simp [u, idxW]
      rw [h1, h2, h3, h4, hW j, sub_self]
  · rintro ⟨x, hx⟩
    rw [liftIntPolyToGaussianInt, aeval_combineEqList_eq_zero_iff_gaussianInt] at hx
    have hP0 : aeval (Sum.elim ![(a : GaussianInt)] x) (rename (Sum.map id idxY) P) = 0 :=
      hx _ (by simp)
    have hComb0 : GaussianInt.combineSquaresDvdPoly 0 1 (∏ j : Fin m, x (idxV j))
        (GaussianInt.nonzeroDivGadget (x (idxR m))) (x (idxM m)) = 0 := by
      have hc := hx (liftCombPoly m) (by simp)
      rw [liftCombPoly, aeval_combinePoly] at hc
      rw [GaussianInt.nonzeroDivGadget_def]
      simpa using hc
    have hprodV_ne : (∏ j : Fin m, x (idxV j)) ≠ 0 := by
      intro h0
      rw [h0, GaussianInt.combineSquaresDvdPoly_zero_third] at hComb0
      exact GaussianInt.nonzeroDivGadget_ne_zero (x (idxR m)) (eq_zero_of_pow_eq_zero hComb0)
    have hV_ne : ∀ j : Fin m, x (idxV j) ≠ 0 := fun j hj ↦
      hprodV_ne (Finset.prod_eq_zero (Finset.mem_univ j) hj)
    have hxY_int : ∀ j : Fin m, (x (idxY j)).IsInt := fun j ↦ by
      have hEj : GaussianInt.intTestEq (x (idxY j)) (x (idxV j)) (x (idxYY j)) = 0 := by
        have hc := hx (liftEqE j) (by simp)
        rw [liftEqE, aeval_intTestEqPoly] at hc
        simpa using hc
      have hBj : GaussianInt.intTestSq (x (idxY j)) (x (idxX j)) (x (idxYY j)) =
          (x (idxW j)) ^ 2 := by
        have hc := hx (liftEqB j) (by simp)
        rw [liftEqB, map_sub, map_pow, aeval_intTestSqPoly] at hc
        simp only [aeval_X, Sum.elim_inr] at hc
        exact sub_eq_zero.mp hc
      exact (GaussianInt.isInt_iff_exists_intTest (x (idxY j))).mpr
        ⟨x (idxV j), x (idxX j), x (idxYY j), hV_ne j, hEj, x (idxW j), by simpa [sq] using hBj⟩
    let y : Fin m → ℤ := fun j ↦ (x (idxY j)).re
    refine ⟨y, ?_⟩
    rw [aeval_rename] at hP0
    have hsub : Sum.elim ![(a : GaussianInt)] x ∘ Sum.map id idxY =
        fun s ↦ ((Sum.elim ![(a : ℤ)] y s : ℤ) : GaussianInt) := by
      funext s; rcases s with i | j
      · fin_cases i; simp
      · exact (hxY_int j).intCast_re_eq.symm
    rw [hsub, ← intCast_eval_eq_aeval] at hP0
    exact Int.cast_injective hP0

/-- **Unbounded-arity Hilbert's Tenth Problem over `ℤ[i]`** (parameterized form, proved in standard
Lean axioms from `DPRM.lean`): there exist an unknown count `m` and a polynomial
`P ∈ MvPolynomial (Fin 1 ⊕ Fin m) ℤ` such that solvability of `P(a, x₀, …, x_{m-1}) = 0` in
`GaussianInt` is undecidable as a predicate of `a : ℕ`. -/
theorem not_computablePred_exists_aeval_gaussianInt_eq_zero :
    ∃ (m : ℕ) (P : MvPolynomial (Fin 1 ⊕ Fin m) ℤ),
      ¬ ComputablePred fun a : ℕ ↦
        ∃ x : Fin m → GaussianInt, aeval (Sum.elim ![(a : GaussianInt)] x) P = 0 := by
  obtain ⟨m, P, hP⟩ := not_computablePred_exists_eval_int_eq_zero
  refine ⟨5 * m + 2, liftIntPolyToGaussianInt P, fun hcomp ↦ hP ?_⟩
  refine hcomp.of_eq fun a ↦ (exists_eval_int_iff_exists_aeval_lift P a).symm

/-- **Unbounded-arity Hilbert's Tenth Problem over `ℤ[i]` for `ℤ`-coefficient polynomials** (proved
under standard Lean axioms): there exists `m : ℕ` such that solvability in `GaussianInt` of
`F ∈ MvPolynomial (Fin m) ℤ` is not computable. -/
theorem exists_not_computablePred_aeval_fin_gaussianInt :
    ∃ m : ℕ, ¬ ComputablePred fun F : MvPolynomial (Fin m) ℤ ↦
      ∃ x : Fin m → GaussianInt, aeval x F = 0 := by
  obtain ⟨m, P, hP⟩ := not_computablePred_exists_aeval_gaussianInt_eq_zero
  refine ⟨m, fun hcomp ↦ hP ?_⟩
  refine (ComputablePred.computable_of_manyOneReducible
    ⟨fun a : ℕ ↦ substParam P (a : ℤ),
      (computable_substParam P).comp Computability.primrec_int_ofNat.to_comp, fun a ↦ ?_⟩ hcomp)
  exact exists_congr fun x ↦ by simp [aeval_substParam]

/-- **Unbounded-arity Hilbert's Tenth Problem over `ℤ[i]` for `ℤ[i]`-coefficient polynomials**
(proved under standard Lean axioms): there exists `m : ℕ` such that solvability in `GaussianInt`
of `F ∈ MvPolynomial (Fin m) GaussianInt` is not computable. -/
theorem exists_not_computablePred_eval_fin_gaussianInt :
    ∃ m : ℕ, ¬ ComputablePred fun F : MvPolynomial (Fin m) GaussianInt ↦
      ∃ x : Fin m → GaussianInt, eval x F = 0 := by
  obtain ⟨m, hm⟩ := exists_not_computablePred_aeval_fin_gaussianInt
  refine ⟨m, fun hcomp ↦ hm ?_⟩
  have hmap : Computable (map (Int.castRingHom GaussianInt) :
      MvPolynomial (Fin m) ℤ → MvPolynomial (Fin m) GaussianInt) :=
    computable_map_fin m (computable_intCast.of_eq fun _ ↦ rfl)
  refine ComputablePred.computable_of_manyOneReducible ⟨_, hmap, fun F ↦ ?_⟩ hcomp
  exact exists_congr fun x ↦ by rw [eval_map]; rfl

end UnboundedGaussianIntHTP

end MvPolynomial

/-! ### 4. Sun's Fixed-Variable Theorem: base cases, megatheorem pillar, and corollaries -/

namespace REPred

open _root_.MvPolynomial PaperLib.MvPolynomial

/-- Unconditional base case under standard Lean axioms: the empty set `∅ ⊆ ℕ` admits a
`10`-variable Diophantine representation over `ℤ` with `z 9 ≠ 0`. -/
theorem exists_fixedVar_ten_int_nonzero_empty :
    ∃ P : MvPolynomial (Fin 1 ⊕ Fin 10) ℤ, ∀ a : ℕ,
      a ∈ (∅ : Set ℕ) ↔ ∃ z : Fin 10 → ℤ,
        eval (Sum.elim ![(a : ℤ)] z) P = 0 ∧ z 9 ≠ 0 := by
  refine ⟨1, fun a ↦ ?_⟩
  simp

/-- Unconditional base case under standard Lean axioms: the full set `Set.univ ⊆ ℕ` admits a
`10`-variable Diophantine representation over `ℤ` with `z 9 ≠ 0`. -/
theorem exists_fixedVar_ten_int_nonzero_univ :
    ∃ P : MvPolynomial (Fin 1 ⊕ Fin 10) ℤ, ∀ a : ℕ,
      a ∈ (Set.univ : Set ℕ) ↔ ∃ z : Fin 10 → ℤ,
        eval (Sum.elim ![(a : ℤ)] z) P = 0 ∧ z 9 ≠ 0 := by
  refine ⟨0, fun a ↦ ?_⟩
  simp only [Set.mem_univ, map_zero, true_and, true_iff]
  exact ⟨fun _ ↦ 1, one_ne_zero⟩

/-- Unconditional base case under standard Lean axioms: every finite subset `S ⊆ ℕ` admits a
`10`-variable Diophantine representation over `ℤ` with `z 9 ≠ 0`. -/
theorem exists_fixedVar_ten_int_nonzero_of_finite {S : Set ℕ} (hS : S.Finite) :
    ∃ P : MvPolynomial (Fin 1 ⊕ Fin 10) ℤ, ∀ a : ℕ,
      a ∈ S ↔ ∃ z : Fin 10 → ℤ, eval (Sum.elim ![(a : ℤ)] z) P = 0 ∧ z 9 ≠ 0 := by
  classical
  let s : Finset ℕ := hS.toFinset
  let P : MvPolynomial (Fin 1 ⊕ Fin 10) ℤ :=
    ∏ k ∈ s, (X (Sum.inl 0) - C (k : ℤ))
  refine ⟨P, fun a ↦ ?_⟩
  have heval (z : Fin 10 → ℤ) :
      eval (Sum.elim ![(a : ℤ)] z) P = 0 ↔ a ∈ s := by
    simp [P, map_prod, Finset.prod_eq_zero_iff, sub_eq_zero]
  refine ⟨fun ha ↦ ⟨fun _ ↦ 1, (heval _).mpr (hS.mem_toFinset.mpr ha), one_ne_zero⟩, ?_⟩
  rintro ⟨z, hz, -⟩
  exact hS.mem_toFinset.mp ((heval z).mp hz)

/-- Unconditional infinite co-infinite base case under standard Lean axioms: the set
`{a : ℕ | Even a}` admits a `10`-variable Diophantine representation over `ℤ` with `z 9 ≠ 0`. -/
theorem exists_fixedVar_ten_int_nonzero_even :
    ∃ P : MvPolynomial (Fin 1 ⊕ Fin 10) ℤ, ∀ a : ℕ,
      a ∈ {n : ℕ | Even n} ↔ ∃ z : Fin 10 → ℤ,
        eval (Sum.elim ![(a : ℤ)] z) P = 0 ∧ z 9 ≠ 0 := by
  refine ⟨X (Sum.inl 0) - 2 * X (Sum.inr 0), fun a ↦ ?_⟩
  constructor
  · rintro ⟨k, rfl⟩
    refine ⟨fun j ↦ if j = 0 then (k : ℤ) else 1, ?_, by simp⟩
    simp only [map_sub, map_mul, map_ofNat, eval_X, Sum.elim_inl,
      Matrix.cons_val_zero, Sum.elim_inr, ↓reduceIte]
    omega
  · rintro ⟨z, hz, -⟩
    simp only [map_sub, map_mul, map_ofNat, eval_X, Sum.elim_inl, Matrix.cons_val_zero,
      Sum.elim_inr, sub_eq_zero] at hz
    refine ⟨(z 0).toNat, ?_⟩
    have : 0 ≤ z 0 := by omega
    omega

/-- **Sun's Fixed-Variable Diophantine Representation Theorem** (Z.-W. Sun, *Further results on
Hilbert's tenth problem*, *Sci. China Math.* **64** (2021), no. 2, 281–306, Theorem 1.1(ii),
DOI: `10.1007/s11425-020-1813-5`): every computably enumerable subset `S ⊆ ℕ` admits a polynomial
`P ∈ MvPolynomial (Fin 1 ⊕ Fin 10) ℤ` such that `a ∈ S` holds if and only if
`P(a, z₀, …, z₉) = 0` has an integer solution `z : Fin 10 → ℤ` with `z 9 ≠ 0`. -/
theorem sun_fixedVar_ten_int_nonzero {S : Set ℕ} (hS : _root_.REPred fun a : ℕ ↦ a ∈ S) :
    ∃ P : MvPolynomial (Fin 1 ⊕ Fin 10) ℤ, ∀ a : ℕ,
      a ∈ S ↔ ∃ z : Fin 10 → ℤ, eval (Sum.elim ![(a : ℤ)] z) P = 0 ∧ z 9 ≠ 0 :=
  PaperLib.SunTenUnknowns.sun_fixedVar_ten_int_nonzero_proof hS

/-- Specialization of Sun's fixed-variable theorem to `Nat.Partrec.diagonalHaltingSet`. -/
theorem exists_fixedVar_ten_int_nonzero_diagonalHalting :
    ∃ P : MvPolynomial (Fin 1 ⊕ Fin 10) ℤ, ∀ a : ℕ,
      a ∈ Nat.Partrec.diagonalHaltingSet ↔
        ∃ z : Fin 10 → ℤ, eval (Sum.elim ![(a : ℤ)] z) P = 0 ∧ z 9 ≠ 0 :=
  sun_fixedVar_ten_int_nonzero Nat.Partrec.isOneOneComplete_diagonalHaltingSet.rePred

end REPred

namespace MvPolynomial

open _root_.MvPolynomial

/-- Existence of a computably enumerable yet noncomputable subset `A ⊆ ℕ` represented over `ℤ` in
`10` unknowns with `z 9 ≠ 0`. -/
theorem exists_noncomputable_rePred_fixedVar_ten_int_nonzero :
    ∃ (A : Set ℕ) (P : MvPolynomial (Fin 1 ⊕ Fin 10) ℤ),
      _root_.REPred (· ∈ A) ∧ ¬ ComputablePred (· ∈ A) ∧ ∀ a : ℕ,
        a ∈ A ↔ ∃ z : Fin 10 → ℤ, eval (Sum.elim ![(a : ℤ)] z) P = 0 ∧ z 9 ≠ 0 := by
  obtain ⟨P, hP⟩ := PaperLib.REPred.exists_fixedVar_ten_int_nonzero_diagonalHalting
  exact ⟨Nat.Partrec.diagonalHaltingSet, P,
    Nat.Partrec.isOneOneComplete_diagonalHaltingSet.rePred,
    PaperLib.Nat.Partrec.not_computablePred_mem_diagonalHaltingSet, hP⟩

/-- Undecidability of `10`-unknown parameterized Diophantine equations over `ℤ` with `z 9 ≠ 0`. -/
theorem not_computablePred_exists_eval_int_ten_nonzero :
    ∃ P : MvPolynomial (Fin 1 ⊕ Fin 10) ℤ, ¬ ComputablePred fun a : ℕ ↦
      ∃ z : Fin 10 → ℤ, eval (Sum.elim ![(a : ℤ)] z) P = 0 ∧ z 9 ≠ 0 := by
  obtain ⟨A, P, -, hnot, hP⟩ := exists_noncomputable_rePred_fixedVar_ten_int_nonzero
  exact ⟨P, fun hcomp ↦ hnot (hcomp.of_eq fun a ↦ (hP a).symm)⟩

/-- Undecidability of `10`-variable Diophantine equations over `ℤ` with `z 9 ≠ 0` across all
`F ∈ MvPolynomial (Fin 10) ℤ`. -/
theorem not_computablePred_exists_eval_fin_int_ten_nonzero :
    ¬ ComputablePred fun F : MvPolynomial (Fin 10) ℤ ↦
      ∃ z : Fin 10 → ℤ, eval z F = 0 ∧ z 9 ≠ 0 := by
  intro hcomp
  obtain ⟨P, hP⟩ := not_computablePred_exists_eval_int_ten_nonzero
  refine hP (ComputablePred.computable_of_manyOneReducible
    ⟨fun a : ℕ ↦ substParam P (a : ℤ),
      (computable_substParam P).comp Computability.primrec_int_ofNat.to_comp, fun a ↦ ?_⟩ hcomp)
  exact exists_congr fun z ↦ by rw [eval_substParam]

private noncomputable def nzLiftEquiv : Fin 10 ⊕ Fin 2 ≃ Fin 12 :=
  finSumFinEquiv.trans (finCongr (by decide))

private noncomputable def encodeTenNonzeroToTwelve (F : MvPolynomial (Fin 10) ℤ) :
    MvPolynomial (Fin 12) ℤ :=
  let e := nzLiftEquiv
  let qR : MvPolynomial (Fin 12) ℤ :=
    (2 * X (e (.inr 0)) + 1) * (3 * X (e (.inr 0)) + 1)
  let nzPoly : MvPolynomial (Fin 12) ℤ :=
    (qR - X (e (.inr 1)) * X (e (.inl 9))) ^ 2 - X (e (.inl 9)) ^ 2
  rename (fun j : Fin 10 ↦ e (.inl j)) F ^ 2 + nzPoly ^ 2

private lemma computable_encodeTenNonzeroToTwelve :
    Computable encodeTenNonzeroToTwelve := by
  let e := nzLiftEquiv
  let qR : MvPolynomial (Fin 12) ℤ :=
    (2 * X (e (.inr 0)) + 1) * (3 * X (e (.inr 0)) + 1)
  let nzPoly : MvPolynomial (Fin 12) ℤ :=
    (qR - X (e (.inr 1)) * X (e (.inl 9))) ^ 2 - X (e (.inl 9)) ^ 2
  have hren : Computable (rename (fun j : Fin 10 ↦ e (.inl j)) :
      MvPolynomial (Fin 10) ℤ → MvPolynomial (Fin 12) ℤ) :=
    computable_rename_fin (fun j : Fin 10 ↦ e (.inl j))
  exact ((hren.pow (Computable.const 2)).add
    (Computable.const (nzPoly ^ 2))).of_eq fun F ↦ rfl

/-- Undecidability of `12`-variable unrestricted Diophantine equations over `ℤ`: obtained from the
`10`-variable nonzero theorem via
`z 9 ≠ 0 ↔ ∃ R M : ℤ, ((2 * R + 1) * (3 * R + 1) - M * z 9) ^ 2 - z 9 ^ 2 = 0`. -/
theorem not_computablePred_exists_eval_fin_int_twelve :
    ¬ ComputablePred fun F : MvPolynomial (Fin 12) ℤ ↦
      ∃ w : Fin 12 → ℤ, eval w F = 0 := by
  intro hcomp
  refine not_computablePred_exists_eval_fin_int_ten_nonzero ?_
  refine ComputablePred.computable_of_manyOneReducible
    ⟨encodeTenNonzeroToTwelve, computable_encodeTenNonzeroToTwelve, fun F ↦ ?_⟩ hcomp
  let e := nzLiftEquiv
  constructor
  · rintro ⟨z, hz, hz9⟩
    obtain ⟨R, k, hk⟩ := Int.exists_dvd_nonzeroDivGadget hz9
    let w : Fin 12 → ℤ := (Sum.elim z ![R, k - 1]) ∘ e.symm
    refine ⟨w, ?_⟩
    have hw_z : ∀ j : Fin 10, w (e (.inl j)) = z j := fun j ↦ by simp [w, e]
    have hw_R : w (e (.inr 0)) = R := by simp [w, e]
    have hw_M : w (e (.inr 1)) = k - 1 := by simp [w, e]
    have hw_z9 : w (e (.inl 9)) = z 9 := hw_z 9
    have hren : eval w (rename (fun j : Fin 10 ↦ e (.inl j)) F) = eval z F := by
      rw [eval_rename]
      exact congrArg (fun g ↦ eval g F) (funext hw_z)
    have hnz : ((2 * R + 1) * (3 * R + 1) - (k - 1) * z 9) ^ 2 - z 9 ^ 2 = 0 := by
      rw [hk]; ring
    dsimp only [encodeTenNonzeroToTwelve]
    simp only [map_add, map_sub, map_pow, map_mul, map_ofNat, map_one, eval_X]
    change eval w (rename (fun j : Fin 10 ↦ e (.inl j)) F) ^ 2 +
        (((2 * w (e (.inr 0)) + 1) * (3 * w (e (.inr 0)) + 1) -
          w (e (.inr 1)) * w (e (.inl 9))) ^ 2 - w (e (.inl 9)) ^ 2) ^ 2 = 0
    rw [hren, hz, hw_R, hw_M, hw_z9, hnz]; ring
  · rintro ⟨w, hw⟩
    simp only [encodeTenNonzeroToTwelve, map_add, map_sub, map_pow, map_mul, map_ofNat,
      map_one, eval_X, sq_add_sq_eq_zero] at hw
    obtain ⟨hF, hnz⟩ := hw
    have hren : eval (fun j : Fin 10 ↦ w (e (.inl j))) F = 0 := by
      rwa [eval_rename] at hF
    refine ⟨fun j ↦ w (e (.inl j)), hren, ?_⟩
    intro hz9
    have hz9' : w (e (.inl 9)) = 0 := hz9
    rw [hz9'] at hnz
    have hq0 : ((2 * w (e (.inr 0)) + 1) * (3 * w (e (.inr 0)) + 1)) ^ 2 = 0 := by
      simpa using hnz
    have hq0' : (2 * w (e (.inr 0)) + 1) * (3 * w (e (.inr 0)) + 1) = 0 := sq_eq_zero_iff.mp hq0
    rcases mul_eq_zero.mp hq0' with h2 | h3 <;> omega

end MvPolynomial

namespace REPred

open _root_.MvPolynomial PaperLib.MvPolynomial

/-- **Hypothesis sharpness for Sun's theorem** (under standard Lean axioms): dropping the computable
enumerability assumption `hS : REPred (· ∈ S)` fails on `Nat.Partrec.diagonalHaltingSetᶜ`, which
admits no `10`-unknown Diophantine representation over `ℤ` with `z 9 ≠ 0`. -/
theorem not_exists_fixedVar_ten_int_nonzero_diagonalHaltingCompl :
    ¬ ∃ P : MvPolynomial (Fin 1 ⊕ Fin 10) ℤ, ∀ a : ℕ,
      a ∈ Nat.Partrec.diagonalHaltingSetᶜ ↔
        ∃ z : Fin 10 → ℤ, eval (Sum.elim ![(a : ℤ)] z) P = 0 ∧ z 9 ≠ 0 := by
  rintro ⟨P, hP⟩
  have h1 : ComputablePred fun p : ℕ × (Fin 10 → ℤ) ↦
      eval (Sum.elim ![(p.1 : ℤ)] p.2) P = 0 := by
    have hmap : Computable fun p : ℕ × (Fin 10 → ℤ) ↦ (p.2, substParam P (p.1 : ℤ)) :=
      Computable.pair Computable.snd
        ((computable_substParam P).comp
          (Computability.primrec_int_ofNat.to_comp.comp Computable.fst))
    exact ComputablePred.computable_of_manyOneReducible
      ⟨_, hmap, fun p ↦ by simp [eval_substParam]⟩ (computablePred_eval_fin_eq_zero 10)
  have h2 : ComputablePred fun p : ℕ × (Fin 10 → ℤ) ↦ p.2 9 ≠ 0 := by
    have hproj : Computable fun p : ℕ × (Fin 10 → ℤ) ↦ p.2 9 :=
      Primrec.fin_app.to_comp.comp Computable.snd (Computable.const (9 : Fin 10))
    exact (hproj.computablePred_eq (Computable.const (0 : ℤ))).not
  have hre : _root_.REPred fun a : ℕ ↦ a ∉ Nat.Partrec.diagonalHaltingSet :=
    (PaperLib.REPred.exists_primcodable (h1.and h2).to_re).of_eq fun a ↦ (hP a).symm
  exact Nat.Partrec.isOneOneComplete_diagonalHaltingSet.isManyOneComplete.not_rePred_not hre

end REPred

end PaperLib

end
