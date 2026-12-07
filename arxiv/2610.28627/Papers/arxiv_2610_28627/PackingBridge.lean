module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Pass, "Matrix Multiplication from
   Polynomial Packings: A Constructive and Elementary Proof of $ω\le9/4$", arXiv:2610.28627 (v2),
   https://arxiv.org/abs/2610.28627. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_28627.Defs
import Batteries.Tactic.Lint

/-!
# Tensor-Degeneration Bridges and Input Linearity for Polynomial Packings

Establishes exact equivalences between Definition 2.2 polynomial packings (`ExactPolyPacking`,
`PolyPackingModEps`, `ExactSameLeftPolyPacking`, `SameLeftPolyPackingModEps`,
`HasRationalBilinearAlgo`, `HasMatMulBilinearAlgo`, `HasMatMulBilinearAlgoModEps`) over `K` and
`K[ε, ε⁻¹]` (`LaurentPolynomial K`) and the canonical tensor restriction, rank, and degeneration
predicates `Cslib.Tensor.IsRestriction`, `Cslib.Tensor.Rank`, `Cslib.Tensor.IsDegen`, and
`Cslib.Tensor.IsSLDegen` from `CslibFrontier`, together with Lemma A.1 (`lem:input-linearity`,
`MM-rewritten-updated.tex:1733`) of Rafael Pass (`arXiv:2610.28627v2`). All results are proved
under standard Lean axioms.

## Main results

* `Papers.arxiv_2610_28627.hasExactPP_iff_isRestriction`: Exact PP ↔ `Cslib.Tensor.IsRestriction`.
* `Papers.arxiv_2610_28627.hasModEpsPP_iff_exists_isDegen`: PP modulo `ε` ↔ `∃ h, IsDegen h`.
* `Papers.arxiv_2610_28627.hasExactSLPP_iff_isSLDegen_zero`: Exact SL-PP ↔ `IsSLDegen id 0`.
* `Papers.arxiv_2610_28627.hasModEpsSLPP_iff_exists_isSLDegen`: SL-PP mod `ε` ↔ `∃ h, IsSLDegen`.
* `Papers.arxiv_2610_28627.hasRationalBilinearAlgo_iff_rank`,
  `hasMatMulBilinearAlgo_iff_rank`, `hasMatMulBilinearAlgoModEps_iff_isDegen`: Equivalence of
  exact and modulo-`ε` rational bilinear algorithms with `Cslib.Tensor.Rank` and `IsDegen` (plus
  equivalence with PP using `r` scalar multiplication sources, `MM-rewritten-updated.tex:810`).
* `Papers.arxiv_2610_28627.ExactPolyPacking.output_linear`,
  `ExactSameLeftPolyPacking.output_linear`, `PolyPackingModEps.output_and_err_linear`,
  `SameLeftPolyPackingModEps.output_and_err_linear`: Linearity in the inputs
  (`MM-rewritten-updated.tex:1733`, Lemma A.1, `lem:input-linearity`).
-/

public section

namespace Papers.arxiv_2610_28627

open Finset Matrix Polynomial

/-! ### Clearing `ε⁻¹` Poles from `LaurentPolynomial K` Matrices -/

private theorem exists_pow_T_mul_eq_toLaurent {K : Type*} [CommSemiring K]
    (f : LaurentPolynomial K) :
    ∃ k : ℕ, ∃ P : K[X], f * LaurentPolynomial.T k = Polynomial.toLaurent P := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨k₁, P₁, h₁⟩ := hp
    obtain ⟨k₂, P₂, h₂⟩ := hq
    refine ⟨max k₁ k₂, P₁ * X ^ (max k₁ k₂ - k₁) + P₂ * X ^ (max k₁ k₂ - k₂), ?_⟩
    have e₁ : ((max k₁ k₂ : ℕ) : ℤ) = k₁ + ((max k₁ k₂ - k₁ : ℕ) : ℤ) := by omega
    have e₂ : ((max k₁ k₂ : ℕ) : ℤ) = k₂ + ((max k₁ k₂ - k₂ : ℕ) : ℤ) := by omega
    rw [add_mul, map_add, map_mul, map_mul, Polynomial.toLaurent_X_pow,
      Polynomial.toLaurent_X_pow]
    congr 1
    · rw [e₁, LaurentPolynomial.T_add, ← mul_assoc, h₁]
    · rw [e₂, LaurentPolynomial.T_add, ← mul_assoc, h₂]
  | C_mul_T n a =>
    refine ⟨(-n).toNat, Polynomial.C a * X ^ (n + (-n).toNat).toNat, ?_⟩
    rw [Polynomial.toLaurent_C_mul_X_pow, mul_assoc, ← LaurentPolynomial.T_add]
    congr 2
    omega

private theorem exists_matrix_pow_T_mul_eq_toLaurent {K : Type*} [CommSemiring K]
    {α β : Type*} [Finite α] [Finite β] (M : Matrix α β (LaurentPolynomial K)) :
    ∃ k : ℕ, ∃ P : Matrix α β K[X],
      ((LaurentPolynomial.T (k : ℤ) : LaurentPolynomial K) • M) = P.map Polynomial.toLaurent := by
  classical
  cases nonempty_fintype α
  cases nonempty_fintype β
  have hentry : ∀ p : α × β, ∃ k : ℕ, ∃ P : K[X],
      M p.1 p.2 * LaurentPolynomial.T k = Polynomial.toLaurent P :=
    fun p ↦ exists_pow_T_mul_eq_toLaurent (M p.1 p.2)
  choose kfn Pfn hkP using hentry
  let Kmax : ℕ := Finset.univ.sup kfn
  refine ⟨Kmax, Matrix.of fun a b ↦ Pfn (a, b) * X ^ (Kmax - kfn (a, b)), ?_⟩
  ext a b
  have hle : kfn (a, b) ≤ Kmax := Finset.le_sup (f := kfn) (Finset.mem_univ (a, b))
  have heq : (Kmax : ℤ) = (kfn (a, b) : ℤ) + ((Kmax - kfn (a, b) : ℕ) : ℤ) := by omega
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, Matrix.of_apply, map_mul,
    Polynomial.toLaurent_X_pow]
  rw [LaurentPolynomial.T_mul, heq, LaurentPolynomial.T_add, ← mul_assoc, hkP (a, b)]

/-- Mapping the entries of `familyTensor` by any ring homomorphism yields `familyTensor` over the
codomain semiring, since all entries are `0` or `1`. -/
theorem map_familyTensor {R R' : Type*} [CommSemiring R] [CommSemiring R'] (f : R →+* R')
    {m : ℕ} (T : Fin m → SelectedProd) :
    (familyTensor R T).map f = familyTensor R' T := by
  funext ⟨i₁, x⟩ ⟨i₂, y⟩ ⟨i₃, z⟩
  by_cases h : i₁ = i₂ ∧ i₂ = i₃
  · rcases h with ⟨rfl, rfl⟩
    simp only [Cslib.Tensor.map_apply, familyTensor_apply_same, SelectedProd.toTensor_eq,
      Cslib.Tensor.tprod_apply, Shape.toTensor_apply, Cslib.Tensor.mm_apply, map_mul]
    congr 1 <;> split_ifs <;> simp
  · simp [familyTensor_apply_of_ne _ T h]

/-- Mapping the entries of `slTensor` by any ring homomorphism yields `slTensor` over the codomain
semiring. -/
theorem map_slTensor {R R' : Type*} [CommSemiring R] [CommSemiring R'] (f : R →+* R')
    {v p q m : ℕ} {I : Finset (Fin v → ℤ)} {T : Fin m → SelectedProd}
    (hT : SameLeftWitness v I p q T) :
    (hT.slTensor R).map f = hT.slTensor R' := by
  funext x ⟨i₂, y⟩ ⟨i₃, z⟩
  by_cases h : i₂ = i₃
  · subst h
    simp only [Cslib.Tensor.map_apply, SameLeftWitness.slTensor_apply_same,
      SelectedProd.toTensor_eq, Cslib.Tensor.tprod_apply, Shape.toTensor_apply,
      Cslib.Tensor.mm_apply, map_mul]
    congr 1 <;> split_ifs <;> simp
  · simp [hT.slTensor_apply_of_ne _ x h]

private theorem bil_unit_apply {R : Type*} [CommSemiring R] {r : ℕ} (u w : Fin r → R)
    (ν : Fin r) :
    (Cslib.Tensor.unit r : Cslib.Tensor R _ _ _).bil u w ν = u ν * w ν := by
  simp only [Cslib.Tensor.bil, Cslib.Tensor.unit_apply]
  rw [Finset.sum_eq_single ν]
  · rw [Finset.sum_eq_single ν]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  · intro i _ hi
    exact Finset.sum_eq_zero fun j _ ↦ by
      have : ¬(i = j ∧ j = ν) := fun ⟨h1, h2⟩ ↦ hi (h1.trans h2)
      simp [this]
  · simp

private theorem bil_single {R X Y Z : Type*} [CommSemiring R] [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (M : Cslib.Tensor R X Y Z) (x : X) (y : Y) (z : Z) :
    M.bil (Pi.single x 1) (Pi.single y 1) z = M x y z := by
  simp only [Cslib.Tensor.bil]
  rw [Finset.sum_eq_single x]
  · rw [Finset.sum_eq_single y]
    · simp
    · intro y' _ hy'
      simp [Pi.single_eq_of_ne hy']
    · simp
  · intro x' _ hx'
    exact Finset.sum_eq_zero fun y' _ ↦ by simp [Pi.single_eq_of_ne hx']
  · simp

private theorem flatFamilyLeft_mapLeftInputC {K : Type*} [CommSemiring K] {m : ℕ}
    (T : Fin m → SelectedProd) (A : ∀ i, (T i).LeftInput K) :
    flatFamilyLeft T (fun i ↦ mapLeftInputC (T i) (A i)) =
      LaurentPolynomial.C ∘ flatFamilyLeft T A := by
  funext ⟨i, u, a, b⟩
  simp

private theorem flatFamilyRight_mapRightInputC {K : Type*} [CommSemiring K] {m : ℕ}
    (T : Fin m → SelectedProd) (B : ∀ i, (T i).RightInput K) :
    flatFamilyRight T (fun i ↦ mapRightInputC (T i) (B i)) =
      LaurentPolynomial.C ∘ flatFamilyRight T B := by
  funext ⟨i, v, b, c⟩
  simp

/-! ### Exact and Modulo-`ε` Packing Equivalence Theorems -/

/-- A degeneration of order `0` is an exact restriction (`IsDegen 0 T S ↔ IsRestriction T S`). -/
theorem isDegen_zero_iff_isRestriction {K X Y Z X' Y' Z' : Type*} [CommRing K]
    [Fintype X'] [Fintype Y'] [Fintype Z']
    (T : Cslib.Tensor K X Y Z) (S : Cslib.Tensor K X' Y' Z') :
    Cslib.Tensor.IsDegen 0 T S ↔ Cslib.Tensor.IsRestriction T S := by
  constructor
  · rintro ⟨α, β, γ, E, hdeg⟩
    let ev0 : K[X] →+* K := Polynomial.evalRingHom 0
    refine ⟨α.map ev0, β.map ev0, γ.map ev0, ?_⟩
    have hm := congrArg (Cslib.Tensor.map ev0) hdeg
    rw [Cslib.Tensor.map_restrict] at hm
    have hS : (S.map Polynomial.C).map ev0 = S := by
      funext a b c
      simp [ev0]
    rw [hS] at hm
    rw [hm]
    funext a b c
    simp [ev0]
  · exact Cslib.Tensor.IsDegen.of_isRestriction

/-- A shared-left degeneration of order `0` along `id` is an exact shared-left restriction. -/
theorem isSLDegen_zero_iff_exists_restrict {K X Y Z Y' Z' : Type*} [CommRing K]
    [Fintype X] [DecidableEq X] [Fintype Y'] [Fintype Z']
    (T : Cslib.Tensor K X Y Z) (S : Cslib.Tensor K X Y' Z') :
    Cslib.Tensor.IsSLDegen id 0 T S ↔
      ∃ (β : Matrix Y' Y K) (γ : Matrix Z Z' K),
        Cslib.Tensor.restrict (Cslib.Tensor.incl id) β γ S = T := by
  constructor
  · rintro ⟨β, γ, E, hdeg⟩
    let ev0 : K[X] →+* K := Polynomial.evalRingHom 0
    refine ⟨β.map ev0, γ.map ev0, ?_⟩
    have hm := congrArg (Cslib.Tensor.map ev0) hdeg
    rw [Cslib.Tensor.map_restrict, Cslib.Tensor.map_incl] at hm
    have hS : (S.map Polynomial.C).map ev0 = S := by
      funext a b c
      simp [ev0]
    rw [hS] at hm
    rw [hm]
    funext a b c
    simp [ev0]
  · rintro ⟨β, γ, hres⟩
    exact Cslib.Tensor.IsSLDegen.of_restrict_incl β γ hres

/-- Exact polynomial packings of `T` using `S` correspond 1-to-1 to `Cslib.Tensor.IsRestriction`
between `familyTensor K T` and `familyTensor K S`. -/
theorem hasExactPP_iff_isRestriction {K : Type*} [CommRing K] {m n : ℕ}
    (T : Fin m → SelectedProd) (S : Fin n → SelectedProd) :
    HasExactPP K T S ↔ Cslib.Tensor.IsRestriction (familyTensor K T) (familyTensor K S) := by
  rw [hasExactPP_iff]
  constructor
  · rintro ⟨⟨encL, encR, dec, heval⟩⟩
    refine ⟨encL, encR, dec, Cslib.Tensor.ext_of_bil fun vA vB ↦ ?_⟩
    rw [Cslib.Tensor.bil_restrict]
    have hA : vA = flatFamilyLeft T (unflatFamilyLeft T vA) :=
      (flatFamilyLeft_unflatFamilyLeft T vA).symm
    have hB : vB = flatFamilyRight T (unflatFamilyRight T vB) :=
      (flatFamilyRight_unflatFamilyRight T vB).symm
    rw [hA, hB, bil_familyTensor]
    have hS : (familyTensor K S).bil (encL *ᵥ flatFamilyLeft T (unflatFamilyLeft T vA))
        (encR *ᵥ flatFamilyRight T (unflatFamilyRight T vB)) =
        flatFamilyOut S (fun j ↦ (S j).eval
          (unflatFamilyLeft S (encL *ᵥ flatFamilyLeft T (unflatFamilyLeft T vA)) j)
          (unflatFamilyRight S (encR *ᵥ flatFamilyRight T (unflatFamilyRight T vB)) j)) := by
      conv_lhs =>
        rw [← flatFamilyLeft_unflatFamilyLeft S (encL *ᵥ _),
          ← flatFamilyRight_unflatFamilyRight S (encR *ᵥ _), bil_familyTensor]
    rw [hS]
    have key := congrArg (flatFamilyOut T) (heval (unflatFamilyLeft T vA) (unflatFamilyRight T vB))
    simpa only [flatFamilyOut_unflatFamilyOut] using key
  · rintro ⟨encL, encR, dec, hres⟩
    refine ⟨⟨encL, encR, dec, fun A B ↦ ?_⟩⟩
    rw [← unflatFamilyOut_flatFamilyOut T (fun i ↦ (T i).eval (A i) (B i))]
    congr 1
    have hS : flatFamilyOut S (fun j ↦ (S j).eval
        (unflatFamilyLeft S (encL *ᵥ flatFamilyLeft T A) j)
        (unflatFamilyRight S (encR *ᵥ flatFamilyRight T B) j)) =
        (familyTensor K S).bil (encL *ᵥ flatFamilyLeft T A) (encR *ᵥ flatFamilyRight T B) := by
      rw [← bil_familyTensor, flatFamilyLeft_unflatFamilyLeft, flatFamilyRight_unflatFamilyRight]
    rw [hS, ← Cslib.Tensor.bil_restrict, hres, bil_familyTensor]

/-- Construct a concrete `PolyPackingModEps K T S` (with `err = E`) from an explicit
degeneration witness `restrict α β γ (S.map C) = X^h • T.map C + X^(h+1) • E`. -/
noncomputable def PolyPackingModEps.ofRestrictEq {K : Type*} [CommRing K] {m n h : ℕ}
    {T : Fin m → SelectedProd} {S : Fin n → SelectedProd}
    (α : Matrix (FamilyLeftIdx S) (FamilyLeftIdx T) K[X])
    (β : Matrix (FamilyRightIdx S) (FamilyRightIdx T) K[X])
    (γ : Matrix (FamilyOutIdx T) (FamilyOutIdx S) K[X])
    (E : Cslib.Tensor K[X] (FamilyLeftIdx T) (FamilyRightIdx T) (FamilyOutIdx T))
    (hdeg : Cslib.Tensor.restrict α β γ ((familyTensor K S).map Polynomial.C) =
      (Polynomial.X ^ h : K[X]) • (familyTensor K T).map Polynomial.C +
        (Polynomial.X ^ (h + 1) : K[X]) • E) :
    PolyPackingModEps K T S := by
  let encL := α.map Polynomial.toLaurent
  let encR := β.map Polynomial.toLaurent
  let dec := (LaurentPolynomial.T (-(h : ℤ)) : LaurentPolynomial K) • γ.map Polynomial.toLaurent
  refine ⟨encL, encR, dec, E, fun A B ↦ ?_⟩
  let rhs := fun i ↦ mapOutCoeffC (T i) ((T i).eval (A i) (B i)) +
    (LaurentPolynomial.T 1 : LaurentPolynomial K) • mapOutCoeffToLaurent (T i)
      (unflatFamilyOut T (E.bil
        (flatFamilyLeft T (fun i' u ↦ (A i' u).map Polynomial.C))
        (flatFamilyRight T (fun i' v ↦ (B i' v).map Polynomial.C))) i)
  change _ = rhs
  rw [← unflatFamilyOut_flatFamilyOut T rhs]
  congr 1
  have hS : flatFamilyOut S (fun j ↦ (S j).eval
      (unflatFamilyLeft S (encL *ᵥ flatFamilyLeft T (fun i ↦ mapLeftInputC (T i) (A i))) j)
      (unflatFamilyRight S (encR *ᵥ flatFamilyRight T (fun i ↦ mapRightInputC (T i) (B i))) j)) =
      (familyTensor (LaurentPolynomial K) S).bil
        (encL *ᵥ flatFamilyLeft T (fun i ↦ mapLeftInputC (T i) (A i)))
        (encR *ᵥ flatFamilyRight T (fun i ↦ mapRightInputC (T i) (B i))) := by
    rw [← bil_familyTensor, flatFamilyLeft_unflatFamilyLeft, flatFamilyRight_unflatFamilyRight]
  rw [hS, ← Cslib.Tensor.bil_restrict]
  have hres : Cslib.Tensor.restrict encL encR dec (familyTensor (LaurentPolynomial K) S) =
      (familyTensor K T).map LaurentPolynomial.C +
        (LaurentPolynomial.T 1 : LaurentPolynomial K) • E.map Polynomial.toLaurent := by
    have hm := congrArg (Cslib.Tensor.map Polynomial.toLaurent) hdeg
    rw [Cslib.Tensor.map_restrict] at hm
    have hCS : ((familyTensor K S).map Polynomial.C).map Polynomial.toLaurent =
        familyTensor (LaurentPolynomial K) S := by
      rw [← map_familyTensor LaurentPolynomial.C S]
      funext a b c
      simp [Polynomial.toLaurent_C]
    rw [hCS] at hm
    funext x y z
    have hxyz := congrFun (congrFun (congrFun hm x) y) z
    simp only [Cslib.Tensor.map_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add,
      map_mul, Polynomial.toLaurent_X_pow, Polynomial.toLaurent_C] at hxyz
    have hdec : Cslib.Tensor.restrict encL encR dec (familyTensor (LaurentPolynomial K) S) x y z =
        LaurentPolynomial.T (-(h : ℤ)) *
          Cslib.Tensor.restrict encL encR (γ.map Polynomial.toLaurent)
            (familyTensor (LaurentPolynomial K) S) x y z := by
      simp only [dec, Cslib.Tensor.restrict, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring
    have he1 : (-(h : ℤ)) + (((h + 1 : ℕ) : ℤ)) = 1 := by omega
    rw [hdec, hxyz, mul_add, ← mul_assoc, ← LaurentPolynomial.T_add, neg_add_cancel,
      LaurentPolynomial.T_zero, one_mul, ← mul_assoc, ← LaurentPolynomial.T_add, he1]
    simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [hres]
  funext ⟨i, w, r₀, c₀⟩
  simp only [Cslib.Tensor.bil, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Cslib.Tensor.map_apply,
    add_mul, Finset.sum_add_distrib, flatFamilyLeft_mapLeftInputC, flatFamilyRight_mapRightInputC,
    Function.comp_apply, ← map_mul, ← map_sum]
  have hTbil := congrFun (bil_familyTensor T A B) ⟨i, w, r₀, c₀⟩
  simp only [Cslib.Tensor.bil] at hTbil
  rw [hTbil]
  simp only [rhs, flatFamilyOut_apply, SelectedProd.flatOut_apply, Pi.add_apply, Matrix.add_apply,
    Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, mapOutCoeffC_apply, mapOutCoeffToLaurent_apply,
    unflatFamilyOut_apply, SelectedProd.unflatOut_apply]
  congr 1
  simp only [Cslib.Tensor.bil, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun ⟨i₁, u₁, a₁, b₁⟩ _ ↦
    Finset.sum_congr rfl fun ⟨i₂, v₂, b₂, c₂⟩ _ ↦ ?_
  simp only [map_mul, flatFamilyLeft_apply, flatFamilyRight_apply, SelectedProd.flatLeft_apply,
    SelectedProd.flatRight_apply, Matrix.map_apply, Polynomial.toLaurent_C]
  ring

@[simp]
theorem PolyPackingModEps.ofRestrictEq_err {K : Type*} [CommRing K] {m n h : ℕ}
    {T : Fin m → SelectedProd} {S : Fin n → SelectedProd}
    (α : Matrix (FamilyLeftIdx S) (FamilyLeftIdx T) K[X])
    (β : Matrix (FamilyRightIdx S) (FamilyRightIdx T) K[X])
    (γ : Matrix (FamilyOutIdx T) (FamilyOutIdx S) K[X])
    (E : Cslib.Tensor K[X] (FamilyLeftIdx T) (FamilyRightIdx T) (FamilyOutIdx T))
    (hdeg : Cslib.Tensor.restrict α β γ ((familyTensor K S).map Polynomial.C) =
      (Polynomial.X ^ h : K[X]) • (familyTensor K T).map Polynomial.C +
        (Polynomial.X ^ (h + 1) : K[X]) • E) :
    (PolyPackingModEps.ofRestrictEq α β γ E hdeg).err = E := by rfl

/-- Extract the exact Laurent-polynomial tensor identity from any `PolyPackingModEps`. -/
theorem PolyPackingModEps.restrict_eq {K : Type*} [CommRing K] {m n : ℕ}
    {T : Fin m → SelectedProd} {S : Fin n → SelectedProd} (P : PolyPackingModEps K T S) :
    Cslib.Tensor.restrict P.encL P.encR P.dec (familyTensor (LaurentPolynomial K) S) =
      (familyTensor K T).map LaurentPolynomial.C +
        (LaurentPolynomial.T 1 : LaurentPolynomial K) • P.err.map Polynomial.toLaurent := by
  classical
  funext x y ⟨i₀, w₀, r₀, c₀⟩
  let A : ∀ i, (T i).LeftInput K := unflatFamilyLeft T (Pi.single x 1)
  let B : ∀ i, (T i).RightInput K := unflatFamilyRight T (Pi.single y 1)
  have hA : flatFamilyLeft T A = Pi.single x 1 := flatFamilyLeft_unflatFamilyLeft T _
  have hB : flatFamilyRight T B = Pi.single y 1 := flatFamilyRight_unflatFamilyRight T _
  have hAC : flatFamilyLeft T (fun i ↦ mapLeftInputC (T i) (A i)) = Pi.single x 1 := by
    funext x'
    rw [flatFamilyLeft_mapLeftInputC, Function.comp_apply, hA]
    by_cases hx : x' = x <;> simp [hx]
  have hBC : flatFamilyRight T (fun i ↦ mapRightInputC (T i) (B i)) = Pi.single y 1 := by
    funext y'
    rw [flatFamilyRight_mapRightInputC, Function.comp_apply, hB]
    by_cases hy : y' = y <;> simp [hy]
  have hAP : flatFamilyLeft T (fun i' u ↦ (A i' u).map Polynomial.C) = Pi.single x 1 := by
    funext ⟨i', u, a, b⟩
    have heq : flatFamilyLeft T (fun i' u ↦ (A i' u).map Polynomial.C) ⟨i', u, a, b⟩ =
        Polynomial.C (flatFamilyLeft T A ⟨i', u, a, b⟩) := by simp
    rw [heq, hA]
    by_cases hx : (⟨i', u, a, b⟩ : FamilyLeftIdx T) = x <;> simp [hx]
  have hBP : flatFamilyRight T (fun i' v ↦ (B i' v).map Polynomial.C) = Pi.single y 1 := by
    funext ⟨i', v, b, c⟩
    have heq : flatFamilyRight T (fun i' v ↦ (B i' v).map Polynomial.C) ⟨i', v, b, c⟩ =
        Polynomial.C (flatFamilyRight T B ⟨i', v, b, c⟩) := by simp
    rw [heq, hB]
    by_cases hy : (⟨i', v, b, c⟩ : FamilyRightIdx T) = y <;> simp [hy]
  have key := congrArg (fun f ↦ flatFamilyOut T f ⟨i₀, w₀, r₀, c₀⟩) (P.eval_eq A B)
  rw [flatFamilyOut_unflatFamilyOut] at key
  have hLHS : (P.dec *ᵥ flatFamilyOut S (fun j ↦ (S j).eval
      (unflatFamilyLeft S (P.encL *ᵥ flatFamilyLeft T (fun i ↦ mapLeftInputC (T i) (A i))) j)
      (unflatFamilyRight S
        (P.encR *ᵥ flatFamilyRight T (fun i ↦ mapRightInputC (T i) (B i))) j))) ⟨i₀, w₀, r₀, c₀⟩ =
      Cslib.Tensor.restrict P.encL P.encR P.dec (familyTensor (LaurentPolynomial K) S)
        x y ⟨i₀, w₀, r₀, c₀⟩ := by
    rw [hAC, hBC]
    have hS : flatFamilyOut S (fun j ↦ (S j).eval
        (unflatFamilyLeft S (P.encL *ᵥ Pi.single x 1) j)
        (unflatFamilyRight S (P.encR *ᵥ Pi.single y 1) j)) =
        (familyTensor (LaurentPolynomial K) S).bil
          (P.encL *ᵥ Pi.single x 1) (P.encR *ᵥ Pi.single y 1) := by
      rw [← bil_familyTensor, flatFamilyLeft_unflatFamilyLeft, flatFamilyRight_unflatFamilyRight]
    rw [hS, ← Cslib.Tensor.bil_restrict, bil_single]
  rw [hLHS] at key
  refine key.trans ?_
  have hTval : flatFamilyOut T (fun i ↦ (T i).eval (A i) (B i)) ⟨i₀, w₀, r₀, c₀⟩ =
      familyTensor K T x y ⟨i₀, w₀, r₀, c₀⟩ := by
    rw [← bil_familyTensor, hA, hB, bil_single]
  have hEval : P.err.bil (flatFamilyLeft T (fun i' u ↦ (A i' u).map Polynomial.C))
      (flatFamilyRight T (fun i' v ↦ (B i' v).map Polynomial.C)) ⟨i₀, w₀, r₀, c₀⟩ =
      P.err x y ⟨i₀, w₀, r₀, c₀⟩ := by
    rw [hAP, hBP, bil_single]
  simp only [flatFamilyOut_apply, SelectedProd.flatOut_apply, Pi.add_apply, Matrix.add_apply,
    Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, mapOutCoeffC_apply, mapOutCoeffToLaurent_apply,
    unflatFamilyOut_apply, SelectedProd.unflatOut_apply, Cslib.Tensor.map_apply]
  rw [hEval, ← hTval]
  simp

/-- Extract an explicit polynomial degeneration preserving the exact error tensor `P.err`. -/
theorem PolyPackingModEps.exists_restrict_eq {K : Type*} [CommRing K] {m n : ℕ}
    {T : Fin m → SelectedProd} {S : Fin n → SelectedProd} (P : PolyPackingModEps K T S) :
    ∃ (h : ℕ) (α : Matrix (FamilyLeftIdx S) (FamilyLeftIdx T) K[X])
      (β : Matrix (FamilyRightIdx S) (FamilyRightIdx T) K[X])
      (γ : Matrix (FamilyOutIdx T) (FamilyOutIdx S) K[X]),
      Cslib.Tensor.restrict α β γ ((familyTensor K S).map Polynomial.C) =
        (Polynomial.X ^ h : K[X]) • (familyTensor K T).map Polynomial.C +
          (Polynomial.X ^ (h + 1) : K[X]) • P.err := by
  have hten := P.restrict_eq
  obtain ⟨kL, α, hα⟩ := exists_matrix_pow_T_mul_eq_toLaurent P.encL
  obtain ⟨kR, β, hβ⟩ := exists_matrix_pow_T_mul_eq_toLaurent P.encR
  obtain ⟨kD, γ, hγ⟩ := exists_matrix_pow_T_mul_eq_toLaurent P.dec
  refine ⟨kL + kR + kD, α, β, γ, ?_⟩
  funext x y z
  apply Polynomial.toLaurent_injective (R := K)
  have hmap := congrFun (congrFun (congrFun
    (Cslib.Tensor.map_restrict Polynomial.toLaurent α β γ ((familyTensor K S).map Polynomial.C))
    x) y) z
  simp only [Cslib.Tensor.map_apply] at hmap
  rw [hmap, ← hα, ← hβ, ← hγ]
  have hC : ((familyTensor K S).map Polynomial.C).map Polynomial.toLaurent =
      familyTensor (LaurentPolynomial K) S := by
    rw [← map_familyTensor LaurentPolynomial.C S]
    funext a b c
    simp [Polynomial.toLaurent_C]
  rw [hC]
  have hscale : Cslib.Tensor.restrict
      ((LaurentPolynomial.T (kL : ℤ) : LaurentPolynomial K) • P.encL)
      ((LaurentPolynomial.T (kR : ℤ) : LaurentPolynomial K) • P.encR)
      ((LaurentPolynomial.T (kD : ℤ) : LaurentPolynomial K) • P.dec)
      (familyTensor (LaurentPolynomial K) S) x y z =
      LaurentPolynomial.T ((kL : ℤ) + kR + kD) *
        Cslib.Tensor.restrict P.encL P.encR P.dec (familyTensor (LaurentPolynomial K) S) x y z := by
    simp only [Cslib.Tensor.restrict, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
      LaurentPolynomial.T_add]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hscale, hten]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Cslib.Tensor.map_apply, map_add, map_mul,
    Polynomial.toLaurent_X_pow, Polynomial.toLaurent_C]
  push_cast
  rw [mul_add, ← mul_assoc, ← LaurentPolynomial.T_add]

/-- Polynomial packings modulo `ε` of `T` using `S` over `K` are equivalent to `Cslib.Tensor`
degenerations `IsDegen h (familyTensor K T) (familyTensor K S)` of some nonnegative order `h`. -/
theorem hasModEpsPP_iff_exists_isDegen {K : Type*} [CommRing K] {m n : ℕ}
    (T : Fin m → SelectedProd) (S : Fin n → SelectedProd) :
    HasModEpsPP K T S ↔
      ∃ h : ℕ, Cslib.Tensor.IsDegen h (familyTensor K T) (familyTensor K S) := by
  rw [hasModEpsPP_iff]
  constructor
  · rintro ⟨P⟩
    obtain ⟨h, α, β, γ, hdeg⟩ := P.exists_restrict_eq
    exact ⟨h, α, β, γ, P.err, hdeg⟩
  · rintro ⟨h, α, β, γ, E, hdeg⟩
    exact ⟨PolyPackingModEps.ofRestrictEq α β γ E hdeg⟩

/-- Helper constructing the copying left encoder matrix for a nonempty target list (`1 ≤ m`). -/
private def copyLeftEncMatrix (R : Type*) [Zero R] [One R] {v p q m n : ℕ} (hm : 1 ≤ m)
    {I : Finset (Fin v → ℤ)} {T : Fin m → SelectedProd} {S : Fin n → SelectedProd}
    (hT : SameLeftWitness v I p q T) (hS : SameLeftWitness v I p q S) :
    Matrix (FamilyLeftIdx S) (FamilyLeftIdx T) R := by
  classical
  exact Matrix.of fun ⟨j, xs⟩ ⟨i, xt⟩ ↦
    if i = ⟨0, hm⟩ ∧ hT.leftIdxEquiv i xt = hS.leftIdxEquiv j xs then 1 else 0

private theorem copyLeftEncMatrix_spec {R : Type*} [CommSemiring R] {v p q m n : ℕ} (hm : 1 ≤ m)
    {I : Finset (Fin v → ℤ)} {T : Fin m → SelectedProd} {S : Fin n → SelectedProd}
    (hT : SameLeftWitness v I p q T) (hS : SameLeftWitness v I p q S)
    (A : I → Matrix (Fin p) (Fin q) R) :
    unflatFamilyLeft S (copyLeftEncMatrix R hm hT hS *ᵥ flatFamilyLeft T (hT.copyLeft A)) =
      hS.copyLeft A := by
  classical
  let i₀ : Fin m := ⟨0, hm⟩
  funext j u
  ext a b
  simp only [unflatFamilyLeft_apply, SelectedProd.unflatLeft_apply, Matrix.mulVec, dotProduct,
    copyLeftEncMatrix, Matrix.of_apply, flatFamilyLeft_apply, Fintype.sum_sigma]
  rw [Finset.sum_eq_single i₀]
  · let xt₀ : (T i₀).LeftIdx := (hT.leftIdxEquiv i₀).symm (hS.leftIdxEquiv j (u, (a, b)))
    rw [Finset.sum_eq_single xt₀]
    · simp [i₀, xt₀]
    · intro xt _ hne
      have hneq : hT.leftIdxEquiv i₀ xt ≠ hS.leftIdxEquiv j (u, (a, b)) :=
        fun h ↦ hne ((hT.leftIdxEquiv i₀).eq_symm_apply.mpr h)
      simp [hneq]
    · simp
  · intro i _ hi
    exact Finset.sum_eq_zero fun xt _ ↦ by simp [i₀, hi]
  · simp

/-- Construct a concrete `SameLeftPolyPackingModEps` (with `err = E`) from an explicit
`IsSLDegen id h` witness when `1 ≤ m`. -/
noncomputable def SameLeftPolyPackingModEps.ofRestrictEq {K : Type*} [CommRing K]
    {v p q m n h : ℕ} (hm : 1 ≤ m) {I : Finset (Fin v → ℤ)}
    {T : Fin m → SelectedProd} {S : Fin n → SelectedProd}
    (hT : SameLeftWitness v I p q T) (hS : SameLeftWitness v I p q S)
    (β : Matrix (FamilyRightIdx S) (FamilyRightIdx T) K[X])
    (γ : Matrix (FamilyOutIdx T) (FamilyOutIdx S) K[X])
    (E : Cslib.Tensor K[X] (I × (Fin p × Fin q)) (FamilyRightIdx T) (FamilyOutIdx T))
    (hdeg : Cslib.Tensor.restrict (Cslib.Tensor.incl id) β γ ((hS.slTensor K).map Polynomial.C) =
      (Polynomial.X ^ h : K[X]) • (hT.slTensor K).map Polynomial.C +
        (Polynomial.X ^ (h + 1) : K[X]) • E) :
    SameLeftPolyPackingModEps K hT hS := by
  classical
  let encL := copyLeftEncMatrix (LaurentPolynomial K) hm hT hS
  let encR := β.map Polynomial.toLaurent
  let dec := (LaurentPolynomial.T (-(h : ℤ)) : LaurentPolynomial K) • γ.map Polynomial.toLaurent
  have hcopy := copyLeftEncMatrix_spec (R := LaurentPolynomial K) hm hT hS
  refine ⟨encL, encR, dec, E, hcopy, fun A B ↦ ?_⟩
  rw [hcopy]
  let rhs := fun i ↦ mapOutCoeffC (T i) ((T i).eval (hT.copyLeft A i) (B i)) +
    (LaurentPolynomial.T 1 : LaurentPolynomial K) • mapOutCoeffToLaurent (T i)
      (unflatFamilyOut T (E.bil
        (fun x ↦ Polynomial.C (A x.1 x.2.1 x.2.2))
        (flatFamilyRight T (fun i' u ↦ (B i' u).map Polynomial.C))) i)
  change _ = rhs
  rw [← unflatFamilyOut_flatFamilyOut T rhs]
  congr 1
  let AL : I → Matrix (Fin p) (Fin q) (LaurentPolynomial K) :=
    fun u ↦ (A u).map LaurentPolynomial.C
  have hSbil : flatFamilyOut S (fun j ↦ (S j).eval (hS.copyLeft AL j)
      (unflatFamilyRight S (encR *ᵥ flatFamilyRight T (fun i ↦ mapRightInputC (T i) (B i))) j)) =
      (hS.slTensor (LaurentPolynomial K)).bil (fun x ↦ AL x.1 x.2.1 x.2.2)
        (encR *ᵥ flatFamilyRight T (fun i ↦ mapRightInputC (T i) (B i))) := by
    rw [← hS.bil_slTensor, flatFamilyRight_unflatFamilyRight]
  rw [hSbil]
  have hid : (Cslib.Tensor.incl id : Matrix _ _ (LaurentPolynomial K)) *ᵥ
      (fun x : I × (Fin p × Fin q) ↦ AL x.1 x.2.1 x.2.2) =
      (fun x : I × (Fin p × Fin q) ↦ AL x.1 x.2.1 x.2.2) := by
    rw [Cslib.Tensor.incl_id, Matrix.one_mulVec]
  conv_lhs => rw [← hid, ← Cslib.Tensor.bil_restrict]
  have hres : Cslib.Tensor.restrict (Cslib.Tensor.incl id) encR dec
      (hS.slTensor (LaurentPolynomial K)) =
      (hT.slTensor K).map LaurentPolynomial.C +
        (LaurentPolynomial.T 1 : LaurentPolynomial K) • E.map Polynomial.toLaurent := by
    have hm' := congrArg (Cslib.Tensor.map Polynomial.toLaurent) hdeg
    rw [Cslib.Tensor.map_restrict, Cslib.Tensor.map_incl] at hm'
    have hCS : ((hS.slTensor K).map Polynomial.C).map Polynomial.toLaurent =
        hS.slTensor (LaurentPolynomial K) := by
      rw [← map_slTensor LaurentPolynomial.C hS]
      funext a b c
      simp [Polynomial.toLaurent_C]
    rw [hCS] at hm'
    funext x y z
    have hxyz := congrFun (congrFun (congrFun hm' x) y) z
    simp only [Cslib.Tensor.map_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add,
      map_mul, Polynomial.toLaurent_X_pow, Polynomial.toLaurent_C] at hxyz
    have hdec : Cslib.Tensor.restrict (Cslib.Tensor.incl id) encR dec
        (hS.slTensor (LaurentPolynomial K)) x y z =
        LaurentPolynomial.T (-(h : ℤ)) *
          Cslib.Tensor.restrict (Cslib.Tensor.incl id) encR (γ.map Polynomial.toLaurent)
            (hS.slTensor (LaurentPolynomial K)) x y z := by
      simp only [dec, Cslib.Tensor.restrict, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring
    have he1 : (-(h : ℤ)) + (((h + 1 : ℕ) : ℤ)) = 1 := by omega
    rw [hdec, hxyz, mul_add, ← mul_assoc, ← LaurentPolynomial.T_add, neg_add_cancel,
      LaurentPolynomial.T_zero, one_mul, ← mul_assoc, ← LaurentPolynomial.T_add, he1]
    simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [hres]
  funext ⟨i, w, r₀, c₀⟩
  have hAL_apply : ∀ x : I × (Fin p × Fin q), AL x.1 x.2.1 x.2.2 =
      LaurentPolynomial.C (A x.1 x.2.1 x.2.2) := fun _ ↦ rfl
  simp only [Cslib.Tensor.bil, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Cslib.Tensor.map_apply,
    add_mul, Finset.sum_add_distrib, flatFamilyRight_mapRightInputC, Function.comp_apply,
    hAL_apply, ← map_mul, ← map_sum]
  have hTbil := congrFun (hT.bil_slTensor A B) ⟨i, w, r₀, c₀⟩
  simp only [Cslib.Tensor.bil] at hTbil
  rw [hTbil]
  simp only [rhs, flatFamilyOut_apply, SelectedProd.flatOut_apply, Pi.add_apply, Matrix.add_apply,
    Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, mapOutCoeffC_apply, mapOutCoeffToLaurent_apply,
    unflatFamilyOut_apply, SelectedProd.unflatOut_apply]
  congr 1
  simp only [Cslib.Tensor.bil, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun ⟨i₂, v₂, b₂, c₂⟩ _ ↦ ?_
  simp only [map_mul, flatFamilyRight_apply, SelectedProd.flatRight_apply, Matrix.map_apply,
    Polynomial.toLaurent_C]
  ring

@[simp]
theorem SameLeftPolyPackingModEps.ofRestrictEq_err {K : Type*} [CommRing K]
    {v p q m n h : ℕ} (hm : 1 ≤ m) {I : Finset (Fin v → ℤ)}
    {T : Fin m → SelectedProd} {S : Fin n → SelectedProd}
    (hT : SameLeftWitness v I p q T) (hS : SameLeftWitness v I p q S)
    (β : Matrix (FamilyRightIdx S) (FamilyRightIdx T) K[X])
    (γ : Matrix (FamilyOutIdx T) (FamilyOutIdx S) K[X])
    (E : Cslib.Tensor K[X] (I × (Fin p × Fin q)) (FamilyRightIdx T) (FamilyOutIdx T))
    (hdeg : Cslib.Tensor.restrict (Cslib.Tensor.incl id) β γ ((hS.slTensor K).map Polynomial.C) =
      (Polynomial.X ^ h : K[X]) • (hT.slTensor K).map Polynomial.C +
        (Polynomial.X ^ (h + 1) : K[X]) • E) :
    (SameLeftPolyPackingModEps.ofRestrictEq hm hT hS β γ E hdeg).err = E := by rfl

/-- Extract an explicit shared-left polynomial degeneration preserving `P.err`. -/
theorem SameLeftPolyPackingModEps.exists_restrict_eq {K : Type*} [CommRing K]
    {v p q m n : ℕ} {I : Finset (Fin v → ℤ)} {T : Fin m → SelectedProd} {S : Fin n → SelectedProd}
    {hT : SameLeftWitness v I p q T} {hS : SameLeftWitness v I p q S}
    (P : SameLeftPolyPackingModEps K hT hS) :
    ∃ (h : ℕ) (β : Matrix (FamilyRightIdx S) (FamilyRightIdx T) K[X])
      (γ : Matrix (FamilyOutIdx T) (FamilyOutIdx S) K[X]),
      Cslib.Tensor.restrict (Cslib.Tensor.incl id) β γ ((hS.slTensor K).map Polynomial.C) =
        (Polynomial.X ^ h : K[X]) • (hT.slTensor K).map Polynomial.C +
          (Polynomial.X ^ (h + 1) : K[X]) • P.err := by
  classical
  have hten : Cslib.Tensor.restrict (Cslib.Tensor.incl id) P.encR P.dec
      (hS.slTensor (LaurentPolynomial K)) =
      (hT.slTensor K).map LaurentPolynomial.C +
        (LaurentPolynomial.T 1 : LaurentPolynomial K) • P.err.map Polynomial.toLaurent := by
    funext x y ⟨i₀, w₀, r₀, c₀⟩
    let A : I → Matrix (Fin p) (Fin q) K := fun u ↦
      Matrix.of fun a b ↦ if (u, (a, b)) = x then 1 else 0
    let B : ∀ i, (T i).RightInput K := unflatFamilyRight T (Pi.single y 1)
    have hA : (fun x' : I × (Fin p × Fin q) ↦ A x'.1 x'.2.1 x'.2.2) = Pi.single x 1 := by
      funext ⟨u, a, b⟩
      by_cases hx : (u, (a, b)) = x <;> simp [A, hx]
    have hB : flatFamilyRight T B = Pi.single y 1 := flatFamilyRight_unflatFamilyRight T _
    have key := congrArg (fun f ↦ flatFamilyOut T f ⟨i₀, w₀, r₀, c₀⟩) (P.eval_eq A B)
    rw [P.copy_left, flatFamilyOut_unflatFamilyOut] at key
    let AL : I → Matrix (Fin p) (Fin q) (LaurentPolynomial K) :=
      fun u ↦ (A u).map LaurentPolynomial.C
    have hAL : (fun x' : I × (Fin p × Fin q) ↦ AL x'.1 x'.2.1 x'.2.2) = Pi.single x 1 := by
      funext x'
      change LaurentPolynomial.C
        ((fun x'' : I × (Fin p × Fin q) ↦ A x''.1 x''.2.1 x''.2.2) x') = _
      rw [hA]
      by_cases hx : x' = x <;> simp [hx]
    have hBC : flatFamilyRight T (fun i ↦ mapRightInputC (T i) (B i)) = Pi.single y 1 := by
      funext y'
      rw [flatFamilyRight_mapRightInputC, Function.comp_apply, hB]
      by_cases hy : y' = y <;> simp [hy]
    have hLHS : (P.dec *ᵥ flatFamilyOut S (fun j ↦ (S j).eval (hS.copyLeft AL j)
        (unflatFamilyRight S (P.encR *ᵥ Pi.single y 1) j))) ⟨i₀, w₀, r₀, c₀⟩ =
        Cslib.Tensor.restrict (Cslib.Tensor.incl id) P.encR P.dec
          (hS.slTensor (LaurentPolynomial K)) x y ⟨i₀, w₀, r₀, c₀⟩ := by
      have hSbil : flatFamilyOut S (fun j ↦ (S j).eval (hS.copyLeft AL j)
          (unflatFamilyRight S (P.encR *ᵥ Pi.single y 1) j)) =
          (hS.slTensor (LaurentPolynomial K)).bil (Pi.single x 1) (P.encR *ᵥ Pi.single y 1) := by
        rw [← hAL, ← hS.bil_slTensor, flatFamilyRight_unflatFamilyRight]
      rw [hSbil, Cslib.Tensor.incl_id]
      have hid : (1 : Matrix _ _ (LaurentPolynomial K)) *ᵥ Pi.single x 1 = Pi.single x 1 :=
        Matrix.one_mulVec _
      conv_lhs => rw [← hid, ← Cslib.Tensor.bil_restrict]
      rw [bil_single]
    rw [hBC, hLHS] at key
    refine key.trans ?_
    have hTval : flatFamilyOut T (fun i ↦ (T i).eval (hT.copyLeft A i) (B i)) ⟨i₀, w₀, r₀, c₀⟩ =
        hT.slTensor K x y ⟨i₀, w₀, r₀, c₀⟩ := by
      rw [← hT.bil_slTensor, hA, hB, bil_single]
    have hAP : (fun x' : I × (Fin p × Fin q) ↦ Polynomial.C (A x'.1 x'.2.1 x'.2.2)) =
        Pi.single x 1 := by
      funext x'
      change Polynomial.C ((fun x'' : I × (Fin p × Fin q) ↦ A x''.1 x''.2.1 x''.2.2) x') = _
      rw [hA]
      by_cases hx : x' = x <;> simp [hx]
    have hBP : flatFamilyRight T (fun i' u ↦ (B i' u).map Polynomial.C) = Pi.single y 1 := by
      funext ⟨i', v', b, c⟩
      have heq : flatFamilyRight T (fun i' u ↦ (B i' u).map Polynomial.C) ⟨i', v', b, c⟩ =
          Polynomial.C (flatFamilyRight T B ⟨i', v', b, c⟩) := by simp
      rw [heq, hB]
      by_cases hy : (⟨i', v', b, c⟩ : FamilyRightIdx T) = y <;> simp [hy]
    have hEval : P.err.bil (fun x' ↦ Polynomial.C (A x'.1 x'.2.1 x'.2.2))
        (flatFamilyRight T (fun i' u ↦ (B i' u).map Polynomial.C)) ⟨i₀, w₀, r₀, c₀⟩ =
        P.err x y ⟨i₀, w₀, r₀, c₀⟩ := by
      rw [hAP, hBP, bil_single]
    simp only [flatFamilyOut_apply, SelectedProd.flatOut_apply, Pi.add_apply, Matrix.add_apply,
      Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, mapOutCoeffC_apply, mapOutCoeffToLaurent_apply,
      unflatFamilyOut_apply, SelectedProd.unflatOut_apply, Cslib.Tensor.map_apply]
    rw [hEval, ← hTval]
    simp
  obtain ⟨kR, β, hβ⟩ := exists_matrix_pow_T_mul_eq_toLaurent P.encR
  obtain ⟨kD, γ, hγ⟩ := exists_matrix_pow_T_mul_eq_toLaurent P.dec
  refine ⟨kR + kD, β, γ, ?_⟩
  funext x y z
  apply Polynomial.toLaurent_injective (R := K)
  have hmap := congrFun (congrFun (congrFun
    (Cslib.Tensor.map_restrict Polynomial.toLaurent (Cslib.Tensor.incl id) β γ
      ((hS.slTensor K).map Polynomial.C)) x) y) z
  simp only [Cslib.Tensor.map_apply, Cslib.Tensor.map_incl] at hmap
  rw [hmap, ← hβ, ← hγ]
  have hCS : ((hS.slTensor K).map Polynomial.C).map Polynomial.toLaurent =
      hS.slTensor (LaurentPolynomial K) := by
    rw [← map_slTensor LaurentPolynomial.C hS]
    funext a b c
    simp [Polynomial.toLaurent_C]
  rw [hCS]
  have hscale : Cslib.Tensor.restrict (Cslib.Tensor.incl id)
      ((LaurentPolynomial.T (kR : ℤ) : LaurentPolynomial K) • P.encR)
      ((LaurentPolynomial.T (kD : ℤ) : LaurentPolynomial K) • P.dec)
      (hS.slTensor (LaurentPolynomial K)) x y z =
      LaurentPolynomial.T ((kR : ℤ) + kD) *
        Cslib.Tensor.restrict (Cslib.Tensor.incl id) P.encR P.dec
          (hS.slTensor (LaurentPolynomial K)) x y z := by
    simp only [Cslib.Tensor.restrict, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
      LaurentPolynomial.T_add]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hscale, hten]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Cslib.Tensor.map_apply, map_add, map_mul,
    Polynomial.toLaurent_X_pow, Polynomial.toLaurent_C]
  push_cast
  rw [mul_add, ← mul_assoc, ← LaurentPolynomial.T_add]

/-- Same-left polynomial packings modulo `ε` (when `1 ≤ m`) are equivalent to shared-left
`Cslib.Tensor` degenerations `IsSLDegen id h (hT.slTensor K) (hS.slTensor K)`. -/
theorem hasModEpsSLPP_iff_exists_isSLDegen {K : Type*} [CommRing K] {v p q m n : ℕ}
    (hm : 1 ≤ m) {I : Finset (Fin v → ℤ)} {T : Fin m → SelectedProd} {S : Fin n → SelectedProd}
    (hT : SameLeftWitness v I p q T) (hS : SameLeftWitness v I p q S) :
    HasModEpsSLPP K hT hS ↔
      ∃ h : ℕ, Cslib.Tensor.IsSLDegen id h (hT.slTensor K) (hS.slTensor K) := by
  rw [hasModEpsSLPP_iff]
  constructor
  · rintro ⟨P⟩
    obtain ⟨h, β, γ, hdeg⟩ := P.exists_restrict_eq
    refine ⟨h, β, γ, P.err, ?_⟩
    convert hdeg
  · rintro ⟨h, β, γ, E, hdeg⟩
    exact ⟨SameLeftPolyPackingModEps.ofRestrictEq hm hT hS β γ E hdeg⟩

/-- Exact same-left polynomial packings (when `1 ≤ m`) are equivalent to order-`0` shared-left
degenerations `IsSLDegen id 0 (hT.slTensor K) (hS.slTensor K)`. -/
theorem hasExactSLPP_iff_isSLDegen_zero {K : Type*} [CommRing K] {v p q m n : ℕ}
    (hm : 1 ≤ m) {I : Finset (Fin v → ℤ)} {T : Fin m → SelectedProd} {S : Fin n → SelectedProd}
    (hT : SameLeftWitness v I p q T) (hS : SameLeftWitness v I p q S) :
    HasExactSLPP K hT hS ↔ Cslib.Tensor.IsSLDegen id 0 (hT.slTensor K) (hS.slTensor K) := by
  rw [hasExactSLPP_iff, isSLDegen_zero_iff_exists_restrict]
  classical
  constructor
  · rintro ⟨⟨encL, encR, dec, hcopy, heval⟩⟩
    refine ⟨encR, dec, ?_⟩
    funext x y ⟨i₀, z₀⟩
    let A : I → Matrix (Fin p) (Fin q) K := fun u ↦
      Matrix.of fun a b ↦ if (u, (a, b)) = x then 1 else 0
    let B : ∀ i, (T i).RightInput K := unflatFamilyRight T (Pi.single y 1)
    have hA : (fun x' : I × (Fin p × Fin q) ↦ A x'.1 x'.2.1 x'.2.2) = Pi.single x 1 := by
      funext ⟨u, a, b⟩
      by_cases hx : (u, (a, b)) = x <;> simp [A, hx]
    have hB : flatFamilyRight T B = Pi.single y 1 := flatFamilyRight_unflatFamilyRight T _
    have key := congrArg (fun f ↦ flatFamilyOut T f ⟨i₀, z₀⟩) (heval A B)
    rw [hcopy, flatFamilyOut_unflatFamilyOut] at key
    have hSbil : flatFamilyOut S (fun j ↦ (S j).eval (hS.copyLeft A j)
        (unflatFamilyRight S (encR *ᵥ Pi.single y 1) j)) =
        (hS.slTensor K).bil (Pi.single x 1) (encR *ᵥ Pi.single y 1) := by
      rw [← hA, ← hS.bil_slTensor, flatFamilyRight_unflatFamilyRight]
    rw [hB, hSbil] at key
    have hid : (Cslib.Tensor.incl id : Matrix _ _ K) *ᵥ Pi.single x 1 = Pi.single x 1 := by
      rw [Cslib.Tensor.incl_id, Matrix.one_mulVec]
    have hLHS : (dec *ᵥ (hS.slTensor K).bil (Pi.single x 1) (encR *ᵥ Pi.single y 1)) ⟨i₀, z₀⟩ =
        Cslib.Tensor.restrict (Cslib.Tensor.incl id) encR dec (hS.slTensor K) x y ⟨i₀, z₀⟩ := by
      conv_lhs => rw [← hid, ← Cslib.Tensor.bil_restrict]
      rw [bil_single]
    rw [hLHS] at key
    refine key.trans ?_
    rw [← hT.bil_slTensor, hA, hB, bil_single]
  · rintro ⟨β, γ, hres⟩
    have hcopy := copyLeftEncMatrix_spec (R := K) hm hT hS
    refine ⟨⟨copyLeftEncMatrix K hm hT hS, β, γ, hcopy, fun A B ↦ ?_⟩⟩
    rw [hcopy, ← unflatFamilyOut_flatFamilyOut T (fun i ↦ (T i).eval (hT.copyLeft A i) (B i))]
    congr 1
    have hSbil : flatFamilyOut S (fun j ↦ (S j).eval (hS.copyLeft A j)
        (unflatFamilyRight S (β *ᵥ flatFamilyRight T B) j)) =
        (hS.slTensor K).bil (fun x ↦ A x.1 x.2.1 x.2.2) (β *ᵥ flatFamilyRight T B) := by
      rw [← hS.bil_slTensor, flatFamilyRight_unflatFamilyRight]
    rw [hSbil]
    have hid : (Cslib.Tensor.incl id : Matrix _ _ K) *ᵥ
        (fun x : I × (Fin p × Fin q) ↦ A x.1 x.2.1 x.2.2) =
        (fun x : I × (Fin p × Fin q) ↦ A x.1 x.2.1 x.2.2) := by
      rw [Cslib.Tensor.incl_id, Matrix.one_mulVec]
    conv_lhs => rw [← hid, ← Cslib.Tensor.bil_restrict]
    rw [hres, hT.bil_slTensor]

/-! ### Bilinear Algorithm Bridges (`MM-rewritten-updated.tex:800–812`) -/

/-- Canonical equivalence from `FamilyLeftIdx (fun _ : Fin 1 ↦ P)` to `P.LeftIdx`. -/
def singletonLeftEquiv (P : SelectedProd) :
    FamilyLeftIdx (fun _ : Fin 1 ↦ P) ≃ P.LeftIdx where
  toFun s := s.2
  invFun x := ⟨0, x⟩
  left_inv s := by
    rcases s with ⟨i, x⟩
    rw [Fin.fin_one_eq_zero i]
  right_inv _ := rfl

/-- Canonical equivalence from `FamilyRightIdx (fun _ : Fin 1 ↦ P)` to `P.RightIdx`. -/
def singletonRightEquiv (P : SelectedProd) :
    FamilyRightIdx (fun _ : Fin 1 ↦ P) ≃ P.RightIdx where
  toFun s := s.2
  invFun y := ⟨0, y⟩
  left_inv s := by
    rcases s with ⟨i, y⟩
    rw [Fin.fin_one_eq_zero i]
  right_inv _ := rfl

/-- Canonical equivalence from `FamilyOutIdx (fun _ : Fin 1 ↦ P)` to `P.OutIdx`. -/
def singletonOutEquiv (P : SelectedProd) :
    FamilyOutIdx (fun _ : Fin 1 ↦ P) ≃ P.OutIdx where
  toFun s := s.2
  invFun z := ⟨0, z⟩
  left_inv s := by
    rcases s with ⟨i, z⟩
    rw [Fin.fin_one_eq_zero i]
  right_inv _ := rfl

/-- Reindexing `familyTensor` of a 1-element family gives `P.toTensor`. -/
theorem reindex_familyTensor_singleton (R : Type*) [MulZeroOneClass R] (P : SelectedProd) :
    Cslib.Tensor.reindex (singletonLeftEquiv P) (singletonRightEquiv P) (singletonOutEquiv P)
      (familyTensor R (fun _ : Fin 1 ↦ P)) = P.toTensor R := by
  funext x y z
  simp [Cslib.Tensor.reindex_apply, singletonLeftEquiv, singletonRightEquiv, singletonOutEquiv]

/-- Canonical equivalence from `(Σ _ : Fin r, S × (Fin 1 × Fin 1))` to `Fin r` when `S = {0}`. -/
def scalarFamilySuppEquiv {S : Finset (Fin 1 → ℤ)} (hS : S = {0}) (r : ℕ) :
    (Σ _ : Fin r, S × (Fin 1 × Fin 1)) ≃ Fin r where
  toFun s := s.1
  invFun ν := ⟨ν, ⟨0, hS ▸ Finset.mem_singleton_self 0⟩, (0, 0)⟩
  left_inv s := by
    rcases s with ⟨ν, ⟨u, hu⟩, i, j⟩
    have hu0 : u = 0 := Finset.mem_singleton.mp (hS ▸ hu)
    subst hu0
    rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j]
  right_inv _ := rfl

/-- Canonical equivalence from `FamilyLeftIdx (fun _ : Fin r ↦ scalarMulProd)` to `Fin r`. -/
def scalarFamilyIdxEquiv (r : ℕ) :
    FamilyLeftIdx (fun _ : Fin r ↦ scalarMulProd) ≃ Fin r :=
  scalarFamilySuppEquiv (unitShape_leftSupp 1) r

/-- Reindexing `familyTensor` of `r` copies of `scalarMulProd` gives `Cslib.Tensor.unit r`. -/
theorem reindex_familyTensor_scalarMulProd (R : Type*) [MulZeroOneClass R] (r : ℕ) :
    Cslib.Tensor.reindex
      (scalarFamilySuppEquiv (unitShape_leftSupp 1) r)
      (scalarFamilySuppEquiv (unitShape_rightSupp 1) r)
      (scalarFamilySuppEquiv (unitShape_outSupp 1) r)
      (familyTensor R (fun _ : Fin r ↦ scalarMulProd)) = Cslib.Tensor.unit r := by
  funext i j k
  change familyTensor R (fun _ : Fin r ↦ scalarMulProd)
      ⟨i, ⟨0, _⟩, ((0 : Fin 1), (0 : Fin 1))⟩
      ⟨j, ⟨0, _⟩, ((0 : Fin 1), (0 : Fin 1))⟩
      ⟨k, ⟨0, _⟩, ((0 : Fin 1), (0 : Fin 1))⟩ =
    if i = j ∧ j = k then 1 else 0
  by_cases h : i = j ∧ j = k
  · rcases h with ⟨rfl, rfl⟩
    simp only [familyTensor_apply_same, SelectedProd.toTensor_eq, Cslib.Tensor.tprod_apply,
      Shape.toTensor_apply, add_zero, ↓reduceIte, one_mul, and_self]
    change Cslib.Tensor.mm 1 1 1 (0, 0) (0, 0) (0, 0) = 1
    simp
  · simp [familyTensor_apply_of_ne R (fun _ : Fin r ↦ scalarMulProd) h, h]

/-- Canonical index equivalence `(S × (Fin a × Fin b)) ≃ (Fin a × Fin b)` when `S = {0}`. -/
def matMulSuppIdxEquiv {S : Finset (Fin 1 → ℤ)} (hS : S = {0}) (a b : ℕ) :
    (S × (Fin a × Fin b)) ≃ (Fin a × Fin b) where
  toFun x := x.2
  invFun p := ⟨⟨0, hS ▸ Finset.mem_singleton_self 0⟩, p⟩
  left_inv x := by
    rcases x with ⟨⟨u, hu⟩, p⟩
    have hu0 : u = 0 := Finset.mem_singleton.mp (hS ▸ hu)
    subst hu0
    rfl
  right_inv _ := rfl

/-- Reindexing `(matMulProd p q r).toTensor R` gives `Cslib.Tensor.mm p q r`. -/
theorem reindex_matMulProd_toTensor (R : Type*) [MulZeroOneClass R] (p q r : ℕ) :
    Cslib.Tensor.reindex
      (matMulSuppIdxEquiv (unitShape_leftSupp 1) p q)
      (matMulSuppIdxEquiv (unitShape_rightSupp 1) q r)
      (matMulSuppIdxEquiv (unitShape_outSupp 1) p r)
      ((matMulProd p q r).toTensor R) = Cslib.Tensor.mm p q r := by
  funext a b c
  change (matMulProd p q r).toTensor R (⟨0, _⟩, a) (⟨0, _⟩, b) (⟨0, _⟩, c) =
    Cslib.Tensor.mm p q r a b c
  simp only [SelectedProd.toTensor_eq, Cslib.Tensor.tprod_apply, Shape.toTensor_apply, add_zero,
    ↓reduceIte, one_mul]
  rfl

/-- Equivalence between `HasRationalBilinearAlgo P r` and `Cslib.Tensor.Rank r (P.toTensor ℚ)`
(`MM-rewritten-updated.tex:800`). -/
theorem hasRationalBilinearAlgo_iff_rank (P : SelectedProd) (r : ℕ) :
    HasRationalBilinearAlgo P r ↔ Cslib.Tensor.Rank r (P.toTensor ℚ) := by
  rw [hasRationalBilinearAlgo_iff]
  classical
  constructor
  · rintro ⟨ℓ, m, W, heval⟩
    refine ⟨Matrix.of fun ν x ↦ ℓ ν (P.unflatLeft (Pi.single x 1)),
      Matrix.of fun ν y ↦ m ν (P.unflatRight (Pi.single y 1)),
      Matrix.of fun z ν ↦ P.flatOut (W ν) z, ?_⟩
    apply Cslib.Tensor.ext_of_bil
    intro vA vB
    rw [Cslib.Tensor.bil_restrict]
    have hA : P.unflatLeft vA = ∑ x : P.LeftIdx, vA x • P.unflatLeft (Pi.single x 1) := by
      funext u
      ext i j
      simp [Finset.sum_apply, Matrix.sum_apply, Pi.single_apply, smul_eq_mul]
    have hB : P.unflatRight vB = ∑ y : P.RightIdx, vB y • P.unflatRight (Pi.single y 1) := by
      funext v
      ext j k
      simp [Finset.sum_apply, Matrix.sum_apply, Pi.single_apply, smul_eq_mul]
    have hbil := P.bil_toTensor (P.unflatLeft vA) (P.unflatRight vB)
    rw [P.flatLeft_unflatLeft, P.flatRight_unflatRight] at hbil
    rw [hbil, heval]
    funext ⟨w, i, k⟩
    have hℓ : ∀ ν, ℓ ν (P.unflatLeft vA) =
        ∑ x : P.LeftIdx, ℓ ν (P.unflatLeft (Pi.single x 1)) * vA x := fun ν ↦ by
      conv_lhs => rw [hA]
      rw [map_sum]
      exact Finset.sum_congr rfl fun x _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
    have hm' : ∀ ν, m ν (P.unflatRight vB) =
        ∑ y : P.RightIdx, m ν (P.unflatRight (Pi.single y 1)) * vB y := fun ν ↦ by
      conv_lhs => rw [hB]
      rw [map_sum]
      exact Finset.sum_congr rfl fun y _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
    simp only [Matrix.mulVec, dotProduct, bil_unit_apply, Matrix.of_apply,
      SelectedProd.flatOut_apply, Finset.sum_apply, Pi.smul_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, hℓ, hm']
    exact Finset.sum_congr rfl fun ν _ ↦ by ring
  · rintro ⟨α, β, γ, hres⟩
    let ℓ : Fin r → P.LeftInput ℚ →ₗ[ℚ] ℚ := fun ν ↦
      { toFun := fun A ↦ ∑ x : P.LeftIdx, α ν x * P.flatLeft A x
        map_add' := fun A₁ A₂ ↦ by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun ⟨u, a, b⟩ _ ↦ by simp [mul_add]
        map_smul' := fun c A ↦ by
          simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun ⟨u, a, b⟩ _ ↦ by simp [mul_left_comm] }
    let m : Fin r → P.RightInput ℚ →ₗ[ℚ] ℚ := fun ν ↦
      { toFun := fun B ↦ ∑ y : P.RightIdx, β ν y * P.flatRight B y
        map_add' := fun B₁ B₂ ↦ by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun ⟨v, b, c⟩ _ ↦ by simp [mul_add]
        map_smul' := fun c B ↦ by
          simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun ⟨v, b, c⟩ _ ↦ by simp [mul_left_comm] }
    let W : Fin r → P.OutCoeff ℚ := fun ν ↦ P.unflatOut (fun z ↦ γ z ν)
    refine ⟨ℓ, m, W, fun A B ↦ ?_⟩
    rw [← P.unflatOut_flatOut (P.eval A B),
      ← P.unflatOut_flatOut (∑ ν : Fin r, (ℓ ν A * m ν B) • W ν)]
    congr 1
    rw [← P.bil_toTensor, ← hres, Cslib.Tensor.bil_restrict]
    funext ⟨w, i, k⟩
    simp only [Matrix.mulVec, dotProduct, bil_unit_apply, SelectedProd.flatOut_apply,
      Finset.sum_apply, Pi.smul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, W,
      SelectedProd.unflatOut_apply, ℓ, m, LinearMap.coe_mk, AddHom.coe_mk]
    exact Finset.sum_congr rfl fun ν _ ↦ by ring

/-- A rational bilinear algorithm for `P` using `r` scalar multiplications is equivalent to an
exact polynomial packing of `P` using `r` copies of `scalarMulProd`
(`MM-rewritten-updated.tex:810`). -/
theorem hasRationalBilinearAlgo_iff_hasExactPP (P : SelectedProd) (r : ℕ) :
    HasRationalBilinearAlgo P r ↔
      HasExactPP ℚ (fun _ : Fin 1 ↦ P) (fun _ : Fin r ↦ scalarMulProd) := by
  rw [hasRationalBilinearAlgo_iff_rank, hasExactPP_iff_isRestriction]
  constructor
  · intro hr
    have h1 : Cslib.Tensor.IsRestriction (familyTensor ℚ (fun _ : Fin 1 ↦ P)) (P.toTensor ℚ) := by
      rw [← reindex_familyTensor_singleton ℚ P]
      exact Cslib.Tensor.isRestriction_of_reindex _ _ _ _
    have h2 : Cslib.Tensor.IsRestriction (Cslib.Tensor.unit r : Cslib.Tensor ℚ _ _ _)
        (familyTensor ℚ (fun _ : Fin r ↦ scalarMulProd)) := by
      rw [← reindex_familyTensor_scalarMulProd ℚ r]
      exact Cslib.Tensor.isRestriction_reindex _ _ _ _
    exact h1.trans (hr.trans h2)
  · intro hpp
    have h1 : Cslib.Tensor.IsRestriction (P.toTensor ℚ) (familyTensor ℚ (fun _ : Fin 1 ↦ P)) := by
      rw [← reindex_familyTensor_singleton ℚ P]
      exact Cslib.Tensor.isRestriction_reindex _ _ _ _
    have h2 : Cslib.Tensor.IsRestriction (familyTensor ℚ (fun _ : Fin r ↦ scalarMulProd))
        (Cslib.Tensor.unit r : Cslib.Tensor ℚ _ _ _) := by
      rw [← reindex_familyTensor_scalarMulProd ℚ r]
      exact Cslib.Tensor.isRestriction_of_reindex _ _ _ _
    exact h1.trans (hpp.trans h2)

/-- Equivalence between `HasMatMulBilinearAlgo s r` and `Cslib.Tensor.Rank r (mm s s s)`. -/
theorem hasMatMulBilinearAlgo_iff_rank (s r : ℕ) :
    HasMatMulBilinearAlgo s r ↔
      Cslib.Tensor.Rank r (Cslib.Tensor.mm s s s : Cslib.Tensor ℚ _ _ _) := by
  rw [hasMatMulBilinearAlgo_iff]
  classical
  constructor
  · rintro ⟨ℓ, m, W, heval⟩
    refine ⟨Matrix.of fun ν x ↦ ℓ ν (Matrix.of fun i j ↦ if (i, j) = x then 1 else 0),
      Matrix.of fun ν y ↦ m ν (Matrix.of fun j k ↦ if (j, k) = y then 1 else 0),
      Matrix.of fun z ν ↦ W ν z.1 z.2, ?_⟩
    apply Cslib.Tensor.ext_of_bil
    intro vA vB
    rw [Cslib.Tensor.bil_restrict]
    let A : Matrix (Fin s) (Fin s) ℚ := Matrix.of fun i j ↦ vA (i, j)
    let B : Matrix (Fin s) (Fin s) ℚ := Matrix.of fun j k ↦ vB (j, k)
    have hA : A = ∑ x : Fin s × Fin s, vA x • Matrix.of fun i j ↦ if (i, j) = x then 1 else 0 := by
      ext i j
      simp [A, Matrix.sum_apply, Matrix.of_apply, smul_eq_mul]
    have hB : B = ∑ y : Fin s × Fin s, vB y • Matrix.of fun j k ↦ if (j, k) = y then 1 else 0 := by
      ext j k
      simp [B, Matrix.sum_apply, Matrix.of_apply, smul_eq_mul]
    funext ⟨i, k⟩
    have hm_bil : (Cslib.Tensor.mm s s s : Cslib.Tensor ℚ _ _ _).bil vA vB (i, k) =
        (A * B) i k := by
      rw [bil_mm_apply]
      simp [A, B, Matrix.mul_apply]
    rw [hm_bil, heval]
    have hℓ : ∀ ν, ℓ ν A =
        ∑ x : Fin s × Fin s, ℓ ν (Matrix.of fun i' j' ↦ if (i', j') = x then 1 else 0) * vA x :=
      fun ν ↦ by
        conv_lhs => rw [hA]
        rw [map_sum]
        exact Finset.sum_congr rfl fun x _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
    have hm' : ∀ ν, m ν B =
        ∑ y : Fin s × Fin s, m ν (Matrix.of fun j' k' ↦ if (j', k') = y then 1 else 0) * vB y :=
      fun ν ↦ by
        conv_lhs => rw [hB]
        rw [map_sum]
        exact Finset.sum_congr rfl fun y _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
    simp only [Matrix.mulVec, dotProduct, bil_unit_apply, Matrix.of_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, hℓ, hm']
    exact Finset.sum_congr rfl fun ν _ ↦ by ring
  · rintro ⟨α, β, γ, hres⟩
    let ℓ : Fin r → Matrix (Fin s) (Fin s) ℚ →ₗ[ℚ] ℚ := fun ν ↦
      { toFun := fun A ↦ ∑ x : Fin s × Fin s, α ν x * A x.1 x.2
        map_add' := fun A₁ A₂ ↦ by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun c A ↦ by
          simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring }
    let m : Fin r → Matrix (Fin s) (Fin s) ℚ →ₗ[ℚ] ℚ := fun ν ↦
      { toFun := fun B ↦ ∑ y : Fin s × Fin s, β ν y * B y.1 y.2
        map_add' := fun B₁ B₂ ↦ by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun c B ↦ by
          simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring }
    let W : Fin r → Matrix (Fin s) (Fin s) ℚ := fun ν ↦ Matrix.of fun i k ↦ γ (i, k) ν
    refine ⟨ℓ, m, W, fun A B ↦ ?_⟩
    ext i k
    have hbil := congrFun (congrArg (fun M : Cslib.Tensor ℚ _ _ _ ↦
      M.bil (fun x ↦ A x.1 x.2) (fun y ↦ B y.1 y.2)) hres) (i, k)
    have hm_bil : (Cslib.Tensor.mm s s s : Cslib.Tensor ℚ _ _ _).bil
        (fun x ↦ A x.1 x.2) (fun y ↦ B y.1 y.2) (i, k) = (A * B) i k := by
      rw [bil_mm_apply, Matrix.mul_apply]
    rw [← hm_bil, ← hbil, Cslib.Tensor.bil_restrict]
    simp only [Matrix.mulVec, dotProduct, bil_unit_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, W, Matrix.of_apply, ℓ, m, LinearMap.coe_mk, AddHom.coe_mk]
    exact Finset.sum_congr rfl fun ν _ ↦ by ring

/-- Equivalence between `HasMatMulBilinearAlgoModEps s r` and
`∃ h, Cslib.Tensor.IsDegen h (mm s s s) (unit r)` (`MM-rewritten-updated.tex:810,823`). -/
theorem hasMatMulBilinearAlgoModEps_iff_isDegen (s r : ℕ) :
    HasMatMulBilinearAlgoModEps s r ↔
      ∃ h : ℕ, Cslib.Tensor.IsDegen h (Cslib.Tensor.mm s s s : Cslib.Tensor ℚ _ _ _)
        (Cslib.Tensor.unit r) := by
  rw [hasMatMulBilinearAlgoModEps_iff, hasModEpsPP_iff_exists_isDegen]
  constructor
  · rintro ⟨h, hdeg⟩
    have h1 := hdeg.reindex_target (singletonLeftEquiv _) (singletonRightEquiv _)
      (singletonOutEquiv _)
    rw [reindex_familyTensor_singleton] at h1
    have h2 := h1.reindex_target
      (matMulSuppIdxEquiv (unitShape_leftSupp 1) s s)
      (matMulSuppIdxEquiv (unitShape_rightSupp 1) s s)
      (matMulSuppIdxEquiv (unitShape_outSupp 1) s s)
    rw [reindex_matMulProd_toTensor] at h2
    have h3 := h2.reindex_source
      (scalarFamilySuppEquiv (unitShape_leftSupp 1) r)
      (scalarFamilySuppEquiv (unitShape_rightSupp 1) r)
      (scalarFamilySuppEquiv (unitShape_outSupp 1) r)
    rw [reindex_familyTensor_scalarMulProd] at h3
    exact ⟨h, h3⟩
  · rintro ⟨h, hdeg⟩
    rw [← reindex_matMulProd_toTensor ℚ s s s, ← reindex_familyTensor_scalarMulProd ℚ r] at hdeg
    have h1 := hdeg.of_reindex_target.of_reindex_source
    rw [← reindex_familyTensor_singleton ℚ (matMulProd s s s)] at h1
    exact ⟨h, h1.of_reindex_target⟩

/-! ### Lemma A.1: Linearity in the Inputs (`lem:input-linearity`) -/

private theorem tensor_bil_add_left {R X Y Z : Type*} [CommSemiring R] [Fintype X] [Fintype Y]
    (M : Cslib.Tensor R X Y Z) (u₁ u₂ : X → R) (v : Y → R) :
    M.bil (u₁ + u₂) v = M.bil u₁ v + M.bil u₂ v := by
  funext z
  simp only [Cslib.Tensor.bil, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring

private theorem tensor_bil_smul_left {R X Y Z : Type*} [CommSemiring R] [Fintype X] [Fintype Y]
    (M : Cslib.Tensor R X Y Z) (c : R) (u : X → R) (v : Y → R) :
    M.bil (c • u) v = c • M.bil u v := by
  funext z
  simp only [Cslib.Tensor.bil, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring

private theorem tensor_bil_add_right {R X Y Z : Type*} [CommSemiring R] [Fintype X] [Fintype Y]
    (M : Cslib.Tensor R X Y Z) (u : X → R) (v₁ v₂ : Y → R) :
    M.bil u (v₁ + v₂) = M.bil u v₁ + M.bil u v₂ := by
  funext z
  simp only [Cslib.Tensor.bil, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring

private theorem tensor_bil_smul_right {R X Y Z : Type*} [CommSemiring R] [Fintype X] [Fintype Y]
    (M : Cslib.Tensor R X Y Z) (c : R) (u : X → R) (v : Y → R) :
    M.bil u (c • v) = c • M.bil u v := by
  funext z
  simp only [Cslib.Tensor.bil, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring

private theorem unflatFamilyOut_add {R : Type*} [Add R] {m : ℕ} (T : Fin m → SelectedProd)
    (u v : FamilyOutIdx T → R) :
    unflatFamilyOut T (u + v) = unflatFamilyOut T u + unflatFamilyOut T v := by
  funext i w
  refine Matrix.ext fun _ _ ↦ ?_
  simp

private theorem unflatFamilyOut_smul {R : Type*} [SMul R R] {m : ℕ} (T : Fin m → SelectedProd)
    (c : R) (u : FamilyOutIdx T → R) (i : Fin m) :
    unflatFamilyOut T (c • u) i = c • unflatFamilyOut T u i := by
  funext w
  refine Matrix.ext fun _ _ ↦ ?_
  simp

/-- **Linearity in the inputs for exact PPs** (`MM-rewritten-updated.tex:1733`, Lemma A.1,
`lem:input-linearity`): the output of an exact PP is linear in either input list when the other is
fixed (and its error is identically zero, hence linear). -/
theorem ExactPolyPacking.output_linear {K : Type*} [CommRing K] {m n : ℕ}
    {T : Fin m → SelectedProd} {S : Fin n → SelectedProd} (P : ExactPolyPacking K T S) :
    (∀ A₁ A₂ B, P.output (A₁ + A₂) B = P.output A₁ B + P.output A₂ B) ∧
      (∀ (c : K) A B, P.output (c • A) B = c • P.output A B) ∧
      (∀ A B₁ B₂, P.output A (B₁ + B₂) = P.output A B₁ + P.output A B₂) ∧
      (∀ (c : K) A B, P.output A (c • B) = c • P.output A B) := by
  have heq : ∀ A B, P.output A B = fun i ↦ (T i).eval (A i) (B i) := P.output_eq_eval
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A₁ A₂ B; simp only [heq]; funext i; exact (T i).eval_add_left (A₁ i) (A₂ i) (B i)
  · intro c A B; simp only [heq]; funext i; exact (T i).eval_smul_left c (A i) (B i)
  · intro A B₁ B₂; simp only [heq]; funext i; exact (T i).eval_add_right (A i) (B₁ i) (B₂ i)
  · intro c A B; simp only [heq]; funext i; exact (T i).eval_smul_right c (A i) (B i)

/-- **Linearity in the inputs for exact SL-PPs** (`MM-rewritten-updated.tex:1735`, Lemma A.1,
`lem:input-linearity`): the output of an exact SL-PP is linear in the common left input and in the
right-input list. -/
theorem ExactSameLeftPolyPacking.output_linear {K : Type*} [CommRing K] {v p q m n : ℕ}
    {I : Finset (Fin v → ℤ)} {T : Fin m → SelectedProd} {S : Fin n → SelectedProd}
    {hT : SameLeftWitness v I p q T} {hS : SameLeftWitness v I p q S}
    (P : ExactSameLeftPolyPacking K hT hS) :
    (∀ A₁ A₂ B, P.output (A₁ + A₂) B = P.output A₁ B + P.output A₂ B) ∧
      (∀ (c : K) A B, P.output (c • A) B = c • P.output A B) ∧
      (∀ A B₁ B₂, P.output A (B₁ + B₂) = P.output A B₁ + P.output A B₂) ∧
      (∀ (c : K) A B, P.output A (c • B) = c • P.output A B) := by
  have heq : ∀ A B, P.output A B = fun i ↦ (T i).eval (hT.copyLeft A i) (B i) := P.output_eq_eval
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A₁ A₂ B
    simp only [heq]
    funext i
    have hc : hT.copyLeft (A₁ + A₂) i = hT.copyLeft A₁ i + hT.copyLeft A₂ i := by
      funext u; refine Matrix.ext fun a b ↦ ?_; simp
    rw [hc, (T i).eval_add_left]
    rfl
  · intro c A B
    simp only [heq]
    funext i
    have hc : hT.copyLeft (c • A) i = c • hT.copyLeft A i := by
      funext u; refine Matrix.ext fun a b ↦ ?_; simp
    rw [hc, (T i).eval_smul_left]
    rfl
  · intro A B₁ B₂; simp only [heq]; funext i; exact (T i).eval_add_right _ (B₁ i) (B₂ i)
  · intro c A B; simp only [heq]; funext i; exact (T i).eval_smul_right c _ (B i)

/-- **Linearity in the inputs for modulo-`ε` PPs** (`MM-rewritten-updated.tex:1733`, Lemma A.1,
`lem:input-linearity`): both the decoded output and the error `R_ε` are `K`-linear in either input
list when the other is fixed. -/
theorem PolyPackingModEps.output_and_err_linear {K : Type*} [CommRing K] {m n : ℕ}
    {T : Fin m → SelectedProd} {S : Fin n → SelectedProd} (P : PolyPackingModEps K T S) :
    (∀ A₁ A₂ B, P.output (A₁ + A₂) B = P.output A₁ B + P.output A₂ B) ∧
      (∀ (c : K) A B i, P.output (c • A) B i = LaurentPolynomial.C c • P.output A B i) ∧
      (∀ A B₁ B₂, P.output A (B₁ + B₂) = P.output A B₁ + P.output A B₂) ∧
      (∀ (c : K) A B i, P.output A (c • B) i = LaurentPolynomial.C c • P.output A B i) ∧
      (∀ A₁ A₂ B, P.errEval (A₁ + A₂) B = P.errEval A₁ B + P.errEval A₂ B) ∧
      (∀ (c : K) A B i, P.errEval (c • A) B i = Polynomial.C c • P.errEval A B i) ∧
      (∀ A B₁ B₂, P.errEval A (B₁ + B₂) = P.errEval A B₁ + P.errEval A B₂) ∧
      (∀ (c : K) A B i, P.errEval A (c • B) i = Polynomial.C c • P.errEval A B i) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A₁ A₂ B
    have hL : flatFamilyLeft T (fun i ↦ mapLeftInputC (T i) ((A₁ + A₂) i)) =
        flatFamilyLeft T (fun i ↦ mapLeftInputC (T i) (A₁ i)) +
          flatFamilyLeft T (fun i ↦ mapLeftInputC (T i) (A₂ i)) := by
      funext ⟨i, u, a, b⟩; simp
    simp only [P.output_eq_bil, hL, Matrix.mulVec_add, tensor_bil_add_left, unflatFamilyOut_add]
  · intro c A B i
    have hL : flatFamilyLeft T (fun i' ↦ mapLeftInputC (T i') ((c • A) i')) =
        LaurentPolynomial.C c • flatFamilyLeft T (fun i' ↦ mapLeftInputC (T i') (A i')) := by
      funext ⟨i', u, a, b⟩; simp [smul_eq_mul]
    simp only [P.output_eq_bil, hL, Matrix.mulVec_smul, tensor_bil_smul_left, unflatFamilyOut_smul]
  · intro A B₁ B₂
    have hR : flatFamilyRight T (fun i ↦ mapRightInputC (T i) ((B₁ + B₂) i)) =
        flatFamilyRight T (fun i ↦ mapRightInputC (T i) (B₁ i)) +
          flatFamilyRight T (fun i ↦ mapRightInputC (T i) (B₂ i)) := by
      funext ⟨i, v, a, b⟩; simp
    simp only [P.output_eq_bil, hR, Matrix.mulVec_add, tensor_bil_add_right, unflatFamilyOut_add]
  · intro c A B i
    have hR : flatFamilyRight T (fun i' ↦ mapRightInputC (T i') ((c • B) i')) =
        LaurentPolynomial.C c • flatFamilyRight T (fun i' ↦ mapRightInputC (T i') (B i')) := by
      funext ⟨i', v, a, b⟩; simp [smul_eq_mul]
    simp only [P.output_eq_bil, hR, Matrix.mulVec_smul, tensor_bil_smul_right, unflatFamilyOut_smul]
  · intro A₁ A₂ B
    have hL : flatFamilyLeft T (fun i u ↦ ((A₁ + A₂) i u).map Polynomial.C) =
        flatFamilyLeft T (fun i u ↦ (A₁ i u).map Polynomial.C) +
          flatFamilyLeft T (fun i u ↦ (A₂ i u).map Polynomial.C) := by
      funext ⟨i, u, a, b⟩; simp
    rw [P.errEval_eq_bil, P.errEval_eq_bil, P.errEval_eq_bil, hL, tensor_bil_add_left,
      unflatFamilyOut_add]
  · intro c A B i
    have hL : flatFamilyLeft T (fun i' u ↦ ((c • A) i' u).map Polynomial.C) =
        Polynomial.C c • flatFamilyLeft T (fun i' u ↦ (A i' u).map Polynomial.C) := by
      funext ⟨i', u, a, b⟩; simp [smul_eq_mul]
    rw [P.errEval_eq_bil, P.errEval_eq_bil, hL, tensor_bil_smul_left, unflatFamilyOut_smul]
  · intro A B₁ B₂
    have hR : flatFamilyRight T (fun i v ↦ ((B₁ + B₂) i v).map Polynomial.C) =
        flatFamilyRight T (fun i v ↦ (B₁ i v).map Polynomial.C) +
          flatFamilyRight T (fun i v ↦ (B₂ i v).map Polynomial.C) := by
      funext ⟨i, v, a, b⟩; simp
    rw [P.errEval_eq_bil, P.errEval_eq_bil, P.errEval_eq_bil, hR, tensor_bil_add_right,
      unflatFamilyOut_add]
  · intro c A B i
    have hR : flatFamilyRight T (fun i' v ↦ ((c • B) i' v).map Polynomial.C) =
        Polynomial.C c • flatFamilyRight T (fun i' v ↦ (B i' v).map Polynomial.C) := by
      funext ⟨i', v, a, b⟩; simp [smul_eq_mul]
    rw [P.errEval_eq_bil, P.errEval_eq_bil, hR, tensor_bil_smul_right, unflatFamilyOut_smul]

/-- **Linearity in the inputs for modulo-`ε` SL-PPs** (`MM-rewritten-updated.tex:1735`, Lemma A.1,
`lem:input-linearity`): both the output and the error of an SL-PP modulo `ε` are `K`-linear in the
common left input and in the right-input list. -/
theorem SameLeftPolyPackingModEps.output_and_err_linear {K : Type*} [CommRing K]
    {v p q m n : ℕ} {I : Finset (Fin v → ℤ)} {T : Fin m → SelectedProd} {S : Fin n → SelectedProd}
    {hT : SameLeftWitness v I p q T} {hS : SameLeftWitness v I p q S}
    (P : SameLeftPolyPackingModEps K hT hS) :
    (∀ A₁ A₂ B, P.output (A₁ + A₂) B = P.output A₁ B + P.output A₂ B) ∧
      (∀ (c : K) A B i, P.output (c • A) B i = LaurentPolynomial.C c • P.output A B i) ∧
      (∀ A B₁ B₂, P.output A (B₁ + B₂) = P.output A B₁ + P.output A B₂) ∧
      (∀ (c : K) A B i, P.output A (c • B) i = LaurentPolynomial.C c • P.output A B i) ∧
      (∀ A₁ A₂ B, P.errEval (A₁ + A₂) B = P.errEval A₁ B + P.errEval A₂ B) ∧
      (∀ (c : K) A B i, P.errEval (c • A) B i = Polynomial.C c • P.errEval A B i) ∧
      (∀ A B₁ B₂, P.errEval A (B₁ + B₂) = P.errEval A B₁ + P.errEval A B₂) ∧
      (∀ (c : K) A B i, P.errEval A (c • B) i = Polynomial.C c • P.errEval A B i) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A₁ A₂ B
    have hL : (fun x : I × (Fin p × Fin q) ↦
        LaurentPolynomial.C ((A₁ + A₂) x.1 x.2.1 x.2.2)) =
        (fun x ↦ LaurentPolynomial.C (A₁ x.1 x.2.1 x.2.2)) +
          (fun x ↦ LaurentPolynomial.C (A₂ x.1 x.2.1 x.2.2)) := by
      funext x; simp
    rw [P.output_eq_bil, P.output_eq_bil, P.output_eq_bil, hL, tensor_bil_add_left,
      Matrix.mulVec_add, unflatFamilyOut_add]
  · intro c A B i
    have hL : (fun x : I × (Fin p × Fin q) ↦
        LaurentPolynomial.C ((c • A) x.1 x.2.1 x.2.2)) =
        LaurentPolynomial.C c • (fun x ↦ LaurentPolynomial.C (A x.1 x.2.1 x.2.2)) := by
      funext x; simp [smul_eq_mul]
    rw [P.output_eq_bil, P.output_eq_bil, hL, tensor_bil_smul_left, Matrix.mulVec_smul,
      unflatFamilyOut_smul]
  · intro A B₁ B₂
    have hR : flatFamilyRight T (fun i ↦ mapRightInputC (T i) ((B₁ + B₂) i)) =
        flatFamilyRight T (fun i ↦ mapRightInputC (T i) (B₁ i)) +
          flatFamilyRight T (fun i ↦ mapRightInputC (T i) (B₂ i)) := by
      funext ⟨i, v', a, b⟩; simp
    rw [P.output_eq_bil, P.output_eq_bil, P.output_eq_bil, hR, Matrix.mulVec_add,
      tensor_bil_add_right, Matrix.mulVec_add, unflatFamilyOut_add]
  · intro c A B i
    have hR : flatFamilyRight T (fun i' ↦ mapRightInputC (T i') ((c • B) i')) =
        LaurentPolynomial.C c • flatFamilyRight T (fun i' ↦ mapRightInputC (T i') (B i')) := by
      funext ⟨i', v', a, b⟩; simp [smul_eq_mul]
    rw [P.output_eq_bil, P.output_eq_bil, hR, Matrix.mulVec_smul, tensor_bil_smul_right,
      Matrix.mulVec_smul, unflatFamilyOut_smul]
  · intro A₁ A₂ B
    have hL : (fun x : I × (Fin p × Fin q) ↦ Polynomial.C ((A₁ + A₂) x.1 x.2.1 x.2.2)) =
        (fun x ↦ Polynomial.C (A₁ x.1 x.2.1 x.2.2)) +
          (fun x ↦ Polynomial.C (A₂ x.1 x.2.1 x.2.2)) := by
      funext x; simp
    rw [P.errEval_eq_bil, P.errEval_eq_bil, P.errEval_eq_bil, hL, tensor_bil_add_left,
      unflatFamilyOut_add]
  · intro c A B i
    have hL : (fun x : I × (Fin p × Fin q) ↦ Polynomial.C ((c • A) x.1 x.2.1 x.2.2)) =
        Polynomial.C c • (fun x ↦ Polynomial.C (A x.1 x.2.1 x.2.2)) := by
      funext x; simp [smul_eq_mul]
    rw [P.errEval_eq_bil, P.errEval_eq_bil, hL, tensor_bil_smul_left, unflatFamilyOut_smul]
  · intro A B₁ B₂
    have hR : flatFamilyRight T (fun i' u ↦ ((B₁ + B₂) i' u).map Polynomial.C) =
        flatFamilyRight T (fun i' u ↦ (B₁ i' u).map Polynomial.C) +
          flatFamilyRight T (fun i' u ↦ (B₂ i' u).map Polynomial.C) := by
      funext ⟨i', v', a, b⟩; simp
    rw [P.errEval_eq_bil, P.errEval_eq_bil, P.errEval_eq_bil, hR, tensor_bil_add_right,
      unflatFamilyOut_add]
  · intro c A B i
    have hR : flatFamilyRight T (fun i' u ↦ ((c • B) i' u).map Polynomial.C) =
        Polynomial.C c • flatFamilyRight T (fun i' u ↦ (B i' u).map Polynomial.C) := by
      funext ⟨i', v', a, b⟩; simp [smul_eq_mul]
    rw [P.errEval_eq_bil, P.errEval_eq_bil, hR, tensor_bil_smul_right, unflatFamilyOut_smul]

attribute [nolint defsWithUnderscore]
  PolyPackingModEps.ofRestrictEq SameLeftPolyPackingModEps.ofRestrictEq matMulSuppIdxEquiv
  scalarFamilyIdxEquiv scalarFamilySuppEquiv singletonLeftEquiv singletonOutEquiv
  singletonRightEquiv

end Papers.arxiv_2610_28627
