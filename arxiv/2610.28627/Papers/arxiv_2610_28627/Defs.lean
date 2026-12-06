module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Pass, "Matrix Multiplication from
   Polynomial Packings: A Constructive and Elementary Proof of $ω\le9/4$", arXiv:2610.28627 (v1),
   https://arxiv.org/abs/2610.28627. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Degeneration
public import Mathlib.Algebra.Polynomial.Laurent
public import Papers.arxiv_2610_28627.Shapes
import Batteries.Tactic.Lint

/-!
# Polynomial Packings, Same-Left Packings, and Rational Bilinear Algorithms

Exact and modulo-`ε` (over `K[ε, ε⁻¹]`, `LaurentPolynomial K`) polynomial packings (PP),
same-left polynomial packings (SL-PP), rational bilinear algorithms, and the canonical scalar
coordinate bridge to `Cslib.Tensor` for Rafael Pass (`arXiv:2610.28627v1`), Section 2.2
(`MM-rewritten-updated.tex:741–813`, Definition 2.2, eq. (3)), under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2610_28627.Shape.toTensor`, `SelectedProd.toTensor`, `familyTensor`,
  `SameLeftWitness.slTensor`: Canonical `Cslib.Tensor` representations of selected products.
* `Papers.arxiv_2610_28627.ExactPolyPacking`, `PolyPackingModEps`,
  `ExactSameLeftPolyPacking`, `SameLeftPolyPackingModEps`: Exact and modulo-`ε` packings and
  same-left packings (`MM-rewritten-updated.tex:745`, Definition 2.2, eq. (3)).
* `Papers.arxiv_2610_28627.HasRationalBilinearAlgo`, `HasMatMulBilinearAlgo`,
  `HasMatMulBilinearAlgoModEps`: Exact and modulo-`ε` rational bilinear algorithms
  (`MM-rewritten-updated.tex:800,823`).

## Main results

* `Papers.arxiv_2610_28627.SelectedProd.bil_toTensor`, `bil_familyTensor`,
  `SameLeftWitness.bil_slTensor`: Exact agreement between `Cslib.Tensor.bil` and matrix-polynomial
  evaluation `SelectedProd.eval`.
-/

public section

namespace Papers.arxiv_2610_28627

open Finset Matrix Polynomial

/-! ### Scalar Coordinate Indices and `Cslib.Tensor` Representation -/

/-- Underlying scalar tensor of a shape `P = (I, J, K)` over `R`: entry `(u, v, w)` is `1` when
`u + v = w` (`u v = w` multiplicatively) and `0` otherwise. -/
def Shape.toTensor (R : Type*) [Zero R] [One R] {m : ℕ} (P : Shape m) :
    Cslib.Tensor R P.leftSupp P.rightSupp P.outSupp :=
  fun u v w ↦ if u.1 + v.1 = w.1 then 1 else 0

@[simp]
theorem Shape.toTensor_apply (R : Type*) [Zero R] [One R] {m : ℕ} (P : Shape m)
    (u : P.leftSupp) (v : P.rightSupp) (w : P.outSupp) :
    P.toTensor R u v w = (if u.1 + v.1 = w.1 then 1 else 0 : R) := by rfl

/-- Scalar coordinate index type for the left input of `P` (`MM-rewritten-updated.tex:638`). -/
abbrev SelectedProd.LeftIdx (P : SelectedProd) : Type :=
  P.shape.leftSupp × (Fin P.p × Fin P.q)

/-- Scalar coordinate index type for the right input of `P` (`MM-rewritten-updated.tex:638`). -/
abbrev SelectedProd.RightIdx (P : SelectedProd) : Type :=
  P.shape.rightSupp × (Fin P.q × Fin P.r)

/-- Scalar coordinate index type for the output of `P` (`MM-rewritten-updated.tex:638`). -/
abbrev SelectedProd.OutIdx (P : SelectedProd) : Type :=
  P.shape.outSupp × (Fin P.p × Fin P.r)

/-- Flatten a left matrix-polynomial input `A` to its scalar entry vector. -/
def SelectedProd.flatLeft {R : Type*} (P : SelectedProd) (A : P.LeftInput R) : P.LeftIdx → R :=
  fun ⟨u, i, j⟩ ↦ A u i j

/-- Reassemble a left matrix-polynomial input from its scalar entry vector. -/
def SelectedProd.unflatLeft {R : Type*} (P : SelectedProd) (v : P.LeftIdx → R) : P.LeftInput R :=
  fun u ↦ Matrix.of fun i j ↦ v ⟨u, i, j⟩

/-- Flatten a right matrix-polynomial input `B` to its scalar entry vector. -/
def SelectedProd.flatRight {R : Type*} (P : SelectedProd) (B : P.RightInput R) : P.RightIdx → R :=
  fun ⟨v, j, k⟩ ↦ B v j k

/-- Reassemble a right matrix-polynomial input from its scalar entry vector. -/
def SelectedProd.unflatRight {R : Type*} (P : SelectedProd) (v : P.RightIdx → R) : P.RightInput R :=
  fun w ↦ Matrix.of fun j k ↦ v ⟨w, j, k⟩

/-- Flatten an output matrix-polynomial coefficient list to its scalar entry vector. -/
def SelectedProd.flatOut {R : Type*} (P : SelectedProd) (C : P.OutCoeff R) : P.OutIdx → R :=
  fun ⟨w, i, k⟩ ↦ C w i k

/-- Reassemble an output matrix-polynomial coefficient list from its scalar entry vector. -/
def SelectedProd.unflatOut {R : Type*} (P : SelectedProd) (v : P.OutIdx → R) : P.OutCoeff R :=
  fun w ↦ Matrix.of fun i k ↦ v ⟨w, i, k⟩

@[simp]
theorem SelectedProd.unflatLeft_flatLeft {R : Type*} (P : SelectedProd) (A : P.LeftInput R) :
    P.unflatLeft (P.flatLeft A) = A := by rfl

@[simp]
theorem SelectedProd.flatLeft_unflatLeft {R : Type*} (P : SelectedProd) (v : P.LeftIdx → R) :
    P.flatLeft (P.unflatLeft v) = v := by rfl

@[simp]
theorem SelectedProd.unflatRight_flatRight {R : Type*} (P : SelectedProd) (B : P.RightInput R) :
    P.unflatRight (P.flatRight B) = B := by rfl

@[simp]
theorem SelectedProd.flatRight_unflatRight {R : Type*} (P : SelectedProd) (v : P.RightIdx → R) :
    P.flatRight (P.unflatRight v) = v := by rfl

@[simp]
theorem SelectedProd.unflatOut_flatOut {R : Type*} (P : SelectedProd) (C : P.OutCoeff R) :
    P.unflatOut (P.flatOut C) = C := by rfl

@[simp]
theorem SelectedProd.flatOut_unflatOut {R : Type*} (P : SelectedProd) (v : P.OutIdx → R) :
    P.flatOut (P.unflatOut v) = v := by rfl

@[simp]
theorem SelectedProd.flatLeft_apply {R : Type*} (P : SelectedProd) (A : P.LeftInput R)
    (u : P.shape.leftSupp) (i : Fin P.p) (j : Fin P.q) :
    P.flatLeft A (u, (i, j)) = A u i j := by rfl

@[simp]
theorem SelectedProd.unflatLeft_apply {R : Type*} (P : SelectedProd) (v : P.LeftIdx → R)
    (u : P.shape.leftSupp) (i : Fin P.p) (j : Fin P.q) :
    P.unflatLeft v u i j = v (u, (i, j)) := by rfl

@[simp]
theorem SelectedProd.flatRight_apply {R : Type*} (P : SelectedProd) (B : P.RightInput R)
    (v : P.shape.rightSupp) (j : Fin P.q) (k : Fin P.r) :
    P.flatRight B (v, (j, k)) = B v j k := by rfl

@[simp]
theorem SelectedProd.unflatRight_apply {R : Type*} (P : SelectedProd) (f : P.RightIdx → R)
    (v : P.shape.rightSupp) (j : Fin P.q) (k : Fin P.r) :
    P.unflatRight f v j k = f (v, (j, k)) := by rfl

@[simp]
theorem SelectedProd.flatOut_apply {R : Type*} (P : SelectedProd) (C : P.OutCoeff R)
    (w : P.shape.outSupp) (i : Fin P.p) (k : Fin P.r) :
    P.flatOut C (w, (i, k)) = C w i k := by rfl

@[simp]
theorem SelectedProd.unflatOut_apply {R : Type*} (P : SelectedProd) (f : P.OutIdx → R)
    (w : P.shape.outSupp) (i : Fin P.p) (k : Fin P.r) :
    P.unflatOut f w i k = f (w, (i, k)) := by rfl

/-- Underlying `Cslib.Tensor` of a selected product `P = P.shape[p, q, r]`: the tensor product
`P.shape.toTensor R ⊗ Cslib.Tensor.mm p q r`. -/
def SelectedProd.toTensor (R : Type*) [MulZeroOneClass R] (P : SelectedProd) :
    Cslib.Tensor R P.LeftIdx P.RightIdx P.OutIdx :=
  Cslib.Tensor.tprod (P.shape.toTensor R) (Cslib.Tensor.mm P.p P.q P.r)

@[simp]
theorem SelectedProd.toTensor_eq (R : Type*) [MulZeroOneClass R] (P : SelectedProd) :
    P.toTensor R = Cslib.Tensor.tprod (P.shape.toTensor R) (Cslib.Tensor.mm P.p P.q P.r) := by rfl

/-- Helper: bilinear map of `Cslib.Tensor.mm p q r` is matrix multiplication. -/
theorem bil_mm_apply {R : Type*} [CommSemiring R] {p q r : ℕ}
    (vA : Fin p × Fin q → R) (vB : Fin q × Fin r → R) (i : Fin p) (k : Fin r) :
    (Cslib.Tensor.mm p q r : Cslib.Tensor R _ _ _).bil vA vB (i, k) =
      ∑ j : Fin q, vA (i, j) * vB (j, k) := by
  simp only [Cslib.Tensor.bil, Cslib.Tensor.mm_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single k]
      · simp
      · intro k' _ hk'
        simp [hk']
      · simp
    · intro j' _ hj'
      exact Finset.sum_eq_zero fun k' _ ↦ by simp [Ne.symm hj']
    · simp
  · intro i' _ hi'
    exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
      Finset.sum_eq_zero fun _ _ ↦ by simp [hi']
  · simp

/-- The bilinear map of `P.toTensor R` computes the scalar entries of `P.eval A B`. -/
theorem SelectedProd.bil_toTensor {R : Type*} [CommSemiring R] (P : SelectedProd)
    (A : P.LeftInput R) (B : P.RightInput R) :
    (P.toTensor R).bil (P.flatLeft A) (P.flatRight B) = P.flatOut (P.eval A B) := by
  funext ⟨w, i, k⟩
  have hprod : (P.toTensor R).bil (P.flatLeft A) (P.flatRight B) (w, (i, k)) =
      ∑ u : P.shape.leftSupp, ∑ v : P.shape.rightSupp,
        P.shape.toTensor R u v w *
          (Cslib.Tensor.mm P.p P.q P.r : Cslib.Tensor R _ _ _).bil
            (fun a ↦ A u a.1 a.2) (fun b ↦ B v b.1 b.2) (i, k) := by
    simp only [SelectedProd.toTensor, Cslib.Tensor.bil, Cslib.Tensor.tprod_apply,
      SelectedProd.flatLeft, SelectedProd.flatRight, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    trans ∑ a : Fin P.p, ∑ v : P.shape.rightSupp, ∑ b : Fin P.q, ∑ c : Fin P.q, ∑ d : Fin P.r,
      P.shape.toTensor R u v w * Cslib.Tensor.mm P.p P.q P.r (a, b) (c, d) (i, k) *
        A u a b * B v c d
    · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hprod]
  simp only [bil_mm_apply, Shape.toTensor_apply, SelectedProd.flatOut, SelectedProd.eval_apply,
    Matrix.sum_apply, Matrix.mul_apply, ite_mul, one_mul, zero_mul,
    apply_ite (fun M : Matrix (Fin P.p) (Fin P.r) R ↦ M i k), Matrix.zero_apply]

/-- Combined scalar left-input coordinate type for a finite list `T` of selected products. -/
abbrev FamilyLeftIdx {m : ℕ} (T : Fin m → SelectedProd) : Type :=
  Σ i : Fin m, (T i).LeftIdx

/-- Combined scalar right-input coordinate type for a finite list `T` of selected products. -/
abbrev FamilyRightIdx {m : ℕ} (T : Fin m → SelectedProd) : Type :=
  Σ i : Fin m, (T i).RightIdx

/-- Combined scalar output coordinate type for a finite list `T` of selected products. -/
abbrev FamilyOutIdx {m : ℕ} (T : Fin m → SelectedProd) : Type :=
  Σ i : Fin m, (T i).OutIdx

/-- Flatten a family of left inputs `(A_i)_i` to a single scalar coordinate vector. -/
def flatFamilyLeft {R : Type*} {m : ℕ} (T : Fin m → SelectedProd)
    (A : ∀ i : Fin m, (T i).LeftInput R) : FamilyLeftIdx T → R :=
  fun ⟨i, x⟩ ↦ (T i).flatLeft (A i) x

/-- Reassemble a family of left inputs from a scalar coordinate vector. -/
def unflatFamilyLeft {R : Type*} {m : ℕ} (T : Fin m → SelectedProd)
    (v : FamilyLeftIdx T → R) : ∀ i : Fin m, (T i).LeftInput R :=
  fun i ↦ (T i).unflatLeft (fun x ↦ v ⟨i, x⟩)

/-- Flatten a family of right inputs `(B_i)_i` to a single scalar coordinate vector. -/
def flatFamilyRight {R : Type*} {m : ℕ} (T : Fin m → SelectedProd)
    (B : ∀ i : Fin m, (T i).RightInput R) : FamilyRightIdx T → R :=
  fun ⟨i, y⟩ ↦ (T i).flatRight (B i) y

/-- Reassemble a family of right inputs from a scalar coordinate vector. -/
def unflatFamilyRight {R : Type*} {m : ℕ} (T : Fin m → SelectedProd)
    (v : FamilyRightIdx T → R) : ∀ i : Fin m, (T i).RightInput R :=
  fun i ↦ (T i).unflatRight (fun y ↦ v ⟨i, y⟩)

/-- Flatten a family of outputs `(C_i)_i` to a single scalar coordinate vector. -/
def flatFamilyOut {R : Type*} {m : ℕ} (T : Fin m → SelectedProd)
    (C : ∀ i : Fin m, (T i).OutCoeff R) : FamilyOutIdx T → R :=
  fun ⟨i, z⟩ ↦ (T i).flatOut (C i) z

/-- Reassemble a family of outputs from a scalar coordinate vector. -/
def unflatFamilyOut {R : Type*} {m : ℕ} (T : Fin m → SelectedProd)
    (v : FamilyOutIdx T → R) : ∀ i : Fin m, (T i).OutCoeff R :=
  fun i ↦ (T i).unflatOut (fun z ↦ v ⟨i, z⟩)

@[simp]
theorem flatFamilyLeft_apply {R : Type*} {m : ℕ} (T : Fin m → SelectedProd)
    (A : ∀ i, (T i).LeftInput R) (i : Fin m) (x : (T i).LeftIdx) :
    flatFamilyLeft T A ⟨i, x⟩ = (T i).flatLeft (A i) x := by rfl

@[simp]
theorem unflatFamilyLeft_apply {R : Type*} {m : ℕ} (T : Fin m → SelectedProd)
    (v : FamilyLeftIdx T → R) (i : Fin m) :
    unflatFamilyLeft T v i = (T i).unflatLeft (fun x ↦ v ⟨i, x⟩) := by rfl

@[simp]
theorem flatFamilyRight_apply {R : Type*} {m : ℕ} (T : Fin m → SelectedProd)
    (B : ∀ i, (T i).RightInput R) (i : Fin m) (y : (T i).RightIdx) :
    flatFamilyRight T B ⟨i, y⟩ = (T i).flatRight (B i) y := by rfl

@[simp]
theorem unflatFamilyRight_apply {R : Type*} {m : ℕ} (T : Fin m → SelectedProd)
    (v : FamilyRightIdx T → R) (i : Fin m) :
    unflatFamilyRight T v i = (T i).unflatRight (fun y ↦ v ⟨i, y⟩) := by rfl

@[simp]
theorem flatFamilyOut_apply {R : Type*} {m : ℕ} (T : Fin m → SelectedProd)
    (C : ∀ i, (T i).OutCoeff R) (i : Fin m) (z : (T i).OutIdx) :
    flatFamilyOut T C ⟨i, z⟩ = (T i).flatOut (C i) z := by rfl

@[simp]
theorem unflatFamilyOut_apply {R : Type*} {m : ℕ} (T : Fin m → SelectedProd)
    (v : FamilyOutIdx T → R) (i : Fin m) :
    unflatFamilyOut T v i = (T i).unflatOut (fun z ↦ v ⟨i, z⟩) := by rfl

@[simp]
theorem unflatFamilyLeft_flatFamilyLeft {R : Type*} {m : ℕ} (T : Fin m → SelectedProd)
    (A : ∀ i, (T i).LeftInput R) : unflatFamilyLeft T (flatFamilyLeft T A) = A := by rfl

@[simp]
theorem flatFamilyLeft_unflatFamilyLeft {R : Type*} {m : ℕ} (T : Fin m → SelectedProd)
    (v : FamilyLeftIdx T → R) : flatFamilyLeft T (unflatFamilyLeft T v) = v := by
  funext ⟨i, x⟩
  rfl

@[simp]
theorem unflatFamilyRight_flatFamilyRight {R : Type*} {m : ℕ} (T : Fin m → SelectedProd)
    (B : ∀ i, (T i).RightInput R) : unflatFamilyRight T (flatFamilyRight T B) = B := by rfl

@[simp]
theorem flatFamilyRight_unflatFamilyRight {R : Type*} {m : ℕ} (T : Fin m → SelectedProd)
    (v : FamilyRightIdx T → R) : flatFamilyRight T (unflatFamilyRight T v) = v := by
  funext ⟨i, y⟩
  rfl

@[simp]
theorem unflatFamilyOut_flatFamilyOut {R : Type*} {m : ℕ} (T : Fin m → SelectedProd)
    (C : ∀ i, (T i).OutCoeff R) : unflatFamilyOut T (flatFamilyOut T C) = C := by rfl

@[simp]
theorem flatFamilyOut_unflatFamilyOut {R : Type*} {m : ℕ} (T : Fin m → SelectedProd)
    (v : FamilyOutIdx T → R) : flatFamilyOut T (unflatFamilyOut T v) = v := by
  funext ⟨i, z⟩
  rfl

/-- Direct-sum `Cslib.Tensor` of a list `T : Fin m → SelectedProd` of selected products. -/
def familyTensor (R : Type*) [MulZeroOneClass R] {m : ℕ} (T : Fin m → SelectedProd) :
    Cslib.Tensor R (FamilyLeftIdx T) (FamilyRightIdx T) (FamilyOutIdx T) :=
  fun ⟨i₁, x⟩ ⟨i₂, y⟩ ⟨i₃, z⟩ ↦
    if h : i₁ = i₂ ∧ i₂ = i₃ then
      (T i₁).toTensor R x (h.1.symm ▸ y) ((h.1.trans h.2).symm ▸ z)
    else 0

@[simp]
theorem familyTensor_apply_same (R : Type*) [MulZeroOneClass R] {m : ℕ}
    (T : Fin m → SelectedProd) (i : Fin m) (x : (T i).LeftIdx) (y : (T i).RightIdx)
    (z : (T i).OutIdx) :
    familyTensor R T ⟨i, x⟩ ⟨i, y⟩ ⟨i, z⟩ = (T i).toTensor R x y z := by
  simp [familyTensor]

/-- Off-diagonal blocks of `familyTensor` vanish. -/
theorem familyTensor_apply_of_ne (R : Type*) [MulZeroOneClass R] {m : ℕ}
    (T : Fin m → SelectedProd) {i₁ i₂ i₃ : Fin m} (h : ¬(i₁ = i₂ ∧ i₂ = i₃))
    (x : (T i₁).LeftIdx) (y : (T i₂).RightIdx) (z : (T i₃).OutIdx) :
    familyTensor R T ⟨i₁, x⟩ ⟨i₂, y⟩ ⟨i₃, z⟩ = 0 := by
  simp [familyTensor, h]

/-- The bilinear map of `familyTensor R T` evaluates each target `T_i(A_i, B_i)` independently. -/
theorem bil_familyTensor {R : Type*} [CommSemiring R] {m : ℕ} (T : Fin m → SelectedProd)
    (A : ∀ i, (T i).LeftInput R) (B : ∀ i, (T i).RightInput R) :
    (familyTensor R T).bil (flatFamilyLeft T A) (flatFamilyRight T B) =
      flatFamilyOut T (fun i ↦ (T i).eval (A i) (B i)) := by
  funext ⟨i, z⟩
  simp only [Cslib.Tensor.bil, flatFamilyLeft_apply, flatFamilyRight_apply, flatFamilyOut_apply,
    ← (T i).bil_toTensor (A i) (B i), Fintype.sum_sigma]
  rw [Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro i₂ _ hi₂
      exact Finset.sum_eq_zero fun y _ ↦ by
        rw [familyTensor_apply_of_ne R T (fun h ↦ hi₂ h.1.symm)]
        simp
    · simp
  · intro i₁ _ hi₁
    refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun i₂ _ ↦
      Finset.sum_eq_zero fun y _ ↦ ?_
    rw [familyTensor_apply_of_ne R T (fun ⟨h1, h2⟩ ↦ hi₁ (h1.trans h2))]
    simp
  · simp

/-! ### Polynomial Packings and Same-Left Packings (Section 2.2, Definition 2.2) -/

/-- An **exact polynomial packing** (PP) of `T` using `S` over `K`
(`MM-rewritten-updated.tex:745`, Definition 2.2, eq. (3)): linear encoders `encL, encR` and a
linear decoder `dec` recovering `(T_i(A_i, B_i))_i` from `(S_j((E^L A)_j, (E^R B)_j))_j` for all
allowed target inputs `A, B`. -/
structure ExactPolyPacking (K : Type*) [CommRing K] {m n : ℕ}
    (T : Fin m → SelectedProd) (S : Fin n → SelectedProd) where
  /-- Left linear encoder `E^L`. -/
  encL : Matrix (FamilyLeftIdx S) (FamilyLeftIdx T) K
  /-- Right linear encoder `E^R`. -/
  encR : Matrix (FamilyRightIdx S) (FamilyRightIdx T) K
  /-- Linear decoder `D`. -/
  dec : Matrix (FamilyOutIdx T) (FamilyOutIdx S) K
  /-- Exact packing identity (eq. (3)): `D((S_j((E^L A)_j, (E^R B)_j))_j) = (T_i(A_i, B_i))_i`. -/
  eval_eq : ∀ (A : ∀ i, (T i).LeftInput K) (B : ∀ i, (T i).RightInput K),
    unflatFamilyOut T (dec *ᵥ flatFamilyOut S (fun j ↦
      (S j).eval (unflatFamilyLeft S (encL *ᵥ flatFamilyLeft T A) j)
        (unflatFamilyRight S (encR *ᵥ flatFamilyRight T B) j))) =
      fun i ↦ (T i).eval (A i) (B i)

/-- Output of an exact polynomial packing on inputs `A, B` (`MM-rewritten-updated.tex:756`). -/
def ExactPolyPacking.output {K : Type*} [CommRing K] {m n : ℕ}
    {T : Fin m → SelectedProd} {S : Fin n → SelectedProd}
    (P : ExactPolyPacking K T S) (A : ∀ i, (T i).LeftInput K) (B : ∀ i, (T i).RightInput K) :
    ∀ i, (T i).OutCoeff K :=
  unflatFamilyOut T (P.dec *ᵥ flatFamilyOut S (fun j ↦
    (S j).eval (unflatFamilyLeft S (P.encL *ᵥ flatFamilyLeft T A) j)
      (unflatFamilyRight S (P.encR *ᵥ flatFamilyRight T B) j)))

/-- Existence of an exact polynomial packing of `T` using `S` over `K`. -/
def HasExactPP (K : Type*) [CommRing K] {m n : ℕ}
    (T : Fin m → SelectedProd) (S : Fin n → SelectedProd) : Prop :=
  Nonempty (ExactPolyPacking K T S)

/-- Embed scalar target left inputs over `K` into Laurent-polynomial inputs over `K[ε, ε⁻¹]`. -/
noncomputable def mapLeftInputC {K : Type*} [CommSemiring K] (P : SelectedProd)
    (A : P.LeftInput K) : P.LeftInput (LaurentPolynomial K) :=
  fun u ↦ (A u).map LaurentPolynomial.C

/-- Embed scalar target right inputs over `K` into Laurent-polynomial inputs over `K[ε, ε⁻¹]`. -/
noncomputable def mapRightInputC {K : Type*} [CommSemiring K] (P : SelectedProd)
    (B : P.RightInput K) : P.RightInput (LaurentPolynomial K) :=
  fun v ↦ (B v).map LaurentPolynomial.C

/-- Embed scalar target outputs over `K` into Laurent-polynomial outputs over `K[ε, ε⁻¹]`. -/
noncomputable def mapOutCoeffC {K : Type*} [CommSemiring K] (P : SelectedProd)
    (W : P.OutCoeff K) : P.OutCoeff (LaurentPolynomial K) :=
  fun w ↦ (W w).map LaurentPolynomial.C

/-- Map polynomial-in-`ε` output matrices over `K[X]` into `K[ε, ε⁻¹]`. -/
noncomputable def mapOutCoeffToLaurent {K : Type*} [CommSemiring K] (P : SelectedProd)
    (W : P.OutCoeff K[X]) : P.OutCoeff (LaurentPolynomial K) :=
  fun w ↦ (W w).map Polynomial.toLaurent

@[simp]
theorem mapLeftInputC_apply {K : Type*} [CommSemiring K] (P : SelectedProd) (A : P.LeftInput K)
    (u : P.shape.leftSupp) (i : Fin P.p) (j : Fin P.q) :
    mapLeftInputC P A u i j = LaurentPolynomial.C (A u i j) := by rfl

@[simp]
theorem mapRightInputC_apply {K : Type*} [CommSemiring K] (P : SelectedProd) (B : P.RightInput K)
    (v : P.shape.rightSupp) (j : Fin P.q) (k : Fin P.r) :
    mapRightInputC P B v j k = LaurentPolynomial.C (B v j k) := by rfl

@[simp]
theorem mapOutCoeffC_apply {K : Type*} [CommSemiring K] (P : SelectedProd) (W : P.OutCoeff K)
    (w : P.shape.outSupp) (i : Fin P.p) (k : Fin P.r) :
    mapOutCoeffC P W w i k = LaurentPolynomial.C (W w i k) := by rfl

@[simp]
theorem mapOutCoeffToLaurent_apply {K : Type*} [CommSemiring K] (P : SelectedProd)
    (W : P.OutCoeff K[X]) (w : P.shape.outSupp) (i : Fin P.p) (k : Fin P.r) :
    mapOutCoeffToLaurent P W w i k = Polynomial.toLaurent (W w i k) := by rfl

/-- A **polynomial packing modulo `ε`** of `T` using `S` over `K`
(`MM-rewritten-updated.tex:765`, Definition 2.2): linear maps `E^L, E^R, D` over `K[ε, ε⁻¹]`
(`LaurentPolynomial K`) and a bilinear error tensor `err` over `K[ε]` (`K[X]`, hence polynomial
in `ε` and the scalar input entries) such that
`D((S_j((E^L A)_j, (E^R B)_j))_j) = (T_i(A_i, B_i))_i + ε R_ε(A, B)`. -/
structure PolyPackingModEps (K : Type*) [CommRing K] {m n : ℕ}
    (T : Fin m → SelectedProd) (S : Fin n → SelectedProd) where
  /-- Left linear encoder `E^L` with coefficients in `K[ε, ε⁻¹]`. -/
  encL : Matrix (FamilyLeftIdx S) (FamilyLeftIdx T) (LaurentPolynomial K)
  /-- Right linear encoder `E^R` with coefficients in `K[ε, ε⁻¹]`. -/
  encR : Matrix (FamilyRightIdx S) (FamilyRightIdx T) (LaurentPolynomial K)
  /-- Linear decoder `D` with coefficients in `K[ε, ε⁻¹]`. -/
  dec : Matrix (FamilyOutIdx T) (FamilyOutIdx S) (LaurentPolynomial K)
  /-- Bilinear error coefficients `R_ε` with entries in `K[ε]`. -/
  err : Cslib.Tensor K[X] (FamilyLeftIdx T) (FamilyRightIdx T) (FamilyOutIdx T)
  /-- Packing identity modulo `ε` (`MM-rewritten-updated.tex:765`). -/
  eval_eq : ∀ (A : ∀ i, (T i).LeftInput K) (B : ∀ i, (T i).RightInput K),
    unflatFamilyOut T (dec *ᵥ flatFamilyOut S (fun j ↦
      (S j).eval
        (unflatFamilyLeft S (encL *ᵥ flatFamilyLeft T (fun i ↦ mapLeftInputC (T i) (A i))) j)
        (unflatFamilyRight S
          (encR *ᵥ flatFamilyRight T (fun i ↦ mapRightInputC (T i) (B i))) j))) =
      fun i ↦ mapOutCoeffC (T i) ((T i).eval (A i) (B i)) +
        (LaurentPolynomial.T 1 : LaurentPolynomial K) • mapOutCoeffToLaurent (T i)
          (unflatFamilyOut T (err.bil
            (flatFamilyLeft T (fun i' u ↦ (A i' u).map Polynomial.C))
            (flatFamilyRight T (fun i' v ↦ (B i' v).map Polynomial.C))) i)

/-- Output of a modulo-`ε` polynomial packing on inputs `A, B` (`MM-rewritten-updated.tex:756`). -/
noncomputable def PolyPackingModEps.output {K : Type*} [CommRing K] {m n : ℕ}
    {T : Fin m → SelectedProd} {S : Fin n → SelectedProd}
    (P : PolyPackingModEps K T S) (A : ∀ i, (T i).LeftInput K) (B : ∀ i, (T i).RightInput K) :
    ∀ i, (T i).OutCoeff (LaurentPolynomial K) :=
  unflatFamilyOut T (P.dec *ᵥ flatFamilyOut S (fun j ↦
    (S j).eval
      (unflatFamilyLeft S (P.encL *ᵥ flatFamilyLeft T (fun i ↦ mapLeftInputC (T i) (A i))) j)
      (unflatFamilyRight S (P.encR *ᵥ flatFamilyRight T (fun i ↦ mapRightInputC (T i) (B i))) j)))

/-- Error `R_ε(A, B)` (over `K[ε]`) of a modulo-`ε` polynomial packing on inputs `A, B`
(`MM-rewritten-updated.tex:767`). -/
noncomputable def PolyPackingModEps.errEval {K : Type*} [CommRing K] {m n : ℕ}
    {T : Fin m → SelectedProd} {S : Fin n → SelectedProd}
    (P : PolyPackingModEps K T S) (A : ∀ i, (T i).LeftInput K) (B : ∀ i, (T i).RightInput K) :
    ∀ i, (T i).OutCoeff K[X] :=
  unflatFamilyOut T (P.err.bil
    (flatFamilyLeft T (fun i u ↦ (A i u).map Polynomial.C))
    (flatFamilyRight T (fun i v ↦ (B i v).map Polynomial.C)))

/-- Bound `d_ε` on the `ε`-degree of the decoded output `T(A,B) + ε R_ε(A,B)` of a modulo-`ε`
polynomial packing (`MM-rewritten-updated.tex:886`). -/
def PolyPackingModEps.HasOutputDegLe {K : Type*} [CommRing K] {m n : ℕ}
    {T : Fin m → SelectedProd} {S : Fin n → SelectedProd}
    (P : PolyPackingModEps K T S) (dEps : ℕ) : Prop :=
  ∀ x y z, (Polynomial.C (familyTensor K T x y z) + Polynomial.X * P.err x y z).natDegree ≤ dEps

/-- Existence of a polynomial packing modulo `ε` of `T` using `S` over `K`. -/
def HasModEpsPP (K : Type*) [CommRing K] {m n : ℕ}
    (T : Fin m → SelectedProd) (S : Fin n → SelectedProd) : Prop :=
  Nonempty (PolyPackingModEps K T S)

/-! ### Same-Left Families and Same-Left Packings (`MM-rewritten-updated.tex:758`) -/

/-- Witness that every selected product in `T` has the common left polynomial space `(v, I, p, q)`:
`numVars = v`, `shape.leftSupp = I`, and left matrix dimensions `p × q`
(`MM-rewritten-updated.tex:758`). -/
structure SameLeftWitness (v : ℕ) (I : Finset (Fin v → ℤ)) (p q : ℕ) {m : ℕ}
    (T : Fin m → SelectedProd) : Prop where
  /-- Common variable count `v`. -/
  numVars_eq : ∀ i, (T i).numVars = v
  /-- Common left monomial support `I`. -/
  leftSupp_eq : ∀ i, (T i).shape.leftSupp = (numVars_eq i).symm ▸ I
  /-- Common left row dimension `p`. -/
  p_eq : ∀ i, (T i).p = p
  /-- Common left column dimension `q`. -/
  q_eq : ∀ i, (T i).q = q

private def prodLeftIdxEquiv {v p q : ℕ} {I : Finset (Fin v → ℤ)} (P : SelectedProd)
    (hv : P.numVars = v) (hI : P.shape.leftSupp = hv.symm ▸ I) (hp : P.p = p) (hq : P.q = q) :
    P.LeftIdx ≃ (I × (Fin p × Fin q)) := by
  rcases P with ⟨v', ⟨I', J', K'⟩, p', q', r'⟩
  dsimp only at hv hI hp hq
  subst hv hI hp hq
  exact Equiv.refl _

/-- Equivalence `(T i).LeftIdx ≃ I × (Fin p × Fin q)` induced by a `SameLeftWitness`. -/
def SameLeftWitness.leftIdxEquiv {v p q m : ℕ} {I : Finset (Fin v → ℤ)}
    {T : Fin m → SelectedProd} (hT : SameLeftWitness v I p q T) (i : Fin m) :
    (T i).LeftIdx ≃ (I × (Fin p × Fin q)) :=
  prodLeftIdxEquiv (T i) (hT.numVars_eq i) (hT.leftSupp_eq i) (hT.p_eq i) (hT.q_eq i)

/-- Copy a common left input `A : I → Matrix (Fin p) (Fin q) R` into every slot of `T`. -/
def SameLeftWitness.copyLeft {R : Type*} {v p q m : ℕ} {I : Finset (Fin v → ℤ)}
    {T : Fin m → SelectedProd} (hT : SameLeftWitness v I p q T)
    (A : I → Matrix (Fin p) (Fin q) R) : ∀ i : Fin m, (T i).LeftInput R :=
  fun i ↦ (T i).unflatLeft (fun x ↦
    let y := hT.leftIdxEquiv i x
    A y.1 y.2.1 y.2.2)

@[simp]
theorem SameLeftWitness.flatLeft_copyLeft {R : Type*} {v p q m : ℕ} {I : Finset (Fin v → ℤ)}
    {T : Fin m → SelectedProd} (hT : SameLeftWitness v I p q T)
    (A : I → Matrix (Fin p) (Fin q) R) (i : Fin m) (x : (T i).LeftIdx) :
    (T i).flatLeft (hT.copyLeft A i) x =
      A (hT.leftIdxEquiv i x).1 (hT.leftIdxEquiv i x).2.1 (hT.leftIdxEquiv i x).2.2 := by rfl

/-- Shared-left `Cslib.Tensor` of a same-left family `T` on common left coordinate space
`I × (Fin p × Fin q)`. -/
def SameLeftWitness.slTensor (R : Type*) [MulZeroOneClass R] {v p q m : ℕ}
    {I : Finset (Fin v → ℤ)} {T : Fin m → SelectedProd} (hT : SameLeftWitness v I p q T) :
    Cslib.Tensor R (I × (Fin p × Fin q)) (FamilyRightIdx T) (FamilyOutIdx T) :=
  fun x ⟨i₂, y⟩ ⟨i₃, z⟩ ↦
    if h : i₂ = i₃ then
      (T i₂).toTensor R ((hT.leftIdxEquiv i₂).symm x) y (h ▸ z)
    else 0

@[simp]
theorem SameLeftWitness.slTensor_apply_same (R : Type*) [MulZeroOneClass R] {v p q m : ℕ}
    {I : Finset (Fin v → ℤ)} {T : Fin m → SelectedProd} (hT : SameLeftWitness v I p q T)
    (x : I × (Fin p × Fin q)) (i : Fin m) (y : (T i).RightIdx) (z : (T i).OutIdx) :
    hT.slTensor R x ⟨i, y⟩ ⟨i, z⟩ = (T i).toTensor R ((hT.leftIdxEquiv i).symm x) y z := by
  change (if h : i = i then (T i).toTensor R ((hT.leftIdxEquiv i).symm x) y (h ▸ z) else 0) = _
  simp

/-- Off-diagonal blocks of `slTensor` vanish. -/
theorem SameLeftWitness.slTensor_apply_of_ne (R : Type*) [MulZeroOneClass R] {v p q m : ℕ}
    {I : Finset (Fin v → ℤ)} {T : Fin m → SelectedProd} (hT : SameLeftWitness v I p q T)
    (x : I × (Fin p × Fin q)) {i₂ i₃ : Fin m} (h : i₂ ≠ i₃)
    (y : (T i₂).RightIdx) (z : (T i₃).OutIdx) :
    hT.slTensor R x ⟨i₂, y⟩ ⟨i₃, z⟩ = 0 := by
  change (if h' : i₂ = i₃ then
    (T i₂).toTensor R ((hT.leftIdxEquiv i₂).symm x) y (h' ▸ z) else 0) = 0
  simp [h]

/-- The bilinear map of `hT.slTensor R` computes `(T_i(A, B_i))_i`. -/
theorem SameLeftWitness.bil_slTensor {R : Type*} [CommSemiring R] {v p q m : ℕ}
    {I : Finset (Fin v → ℤ)} {T : Fin m → SelectedProd} (hT : SameLeftWitness v I p q T)
    (A : I → Matrix (Fin p) (Fin q) R) (B : ∀ i, (T i).RightInput R) :
    (hT.slTensor R).bil (fun x ↦ A x.1 x.2.1 x.2.2) (flatFamilyRight T B) =
      flatFamilyOut T (fun i ↦ (T i).eval (hT.copyLeft A i) (B i)) := by
  funext ⟨i, z⟩
  simp only [Cslib.Tensor.bil, flatFamilyRight_apply, flatFamilyOut_apply,
    ← (T i).bil_toTensor (hT.copyLeft A i) (B i), Fintype.sum_sigma]
  rw [Finset.sum_comm, Finset.sum_eq_single i]
  · simp only [SameLeftWitness.slTensor_apply_same, SameLeftWitness.flatLeft_copyLeft]
    simpa only [Equiv.apply_symm_apply] using
      Equiv.sum_comp (hT.leftIdxEquiv i).symm fun xt ↦ ∑ y : (T i).RightIdx,
        (T i).toTensor R xt y z *
          A (hT.leftIdxEquiv i xt).1 (hT.leftIdxEquiv i xt).2.1 (hT.leftIdxEquiv i xt).2.2 *
          (T i).flatRight (B i) y
  · intro i₂ _ hi₂
    exact Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ by
      rw [hT.slTensor_apply_of_ne R x hi₂]
      simp
  · simp

/-- An **exact same-left polynomial packing** (SL-PP) of `T` using `S` over `K`
(`MM-rewritten-updated.tex:758`, Definition 2.2): `E^L` copies a common left input `A` to every
source (`(E^L(A, …, A))_j = A`) and `D((S_j((E^L(A,…,A))_j, (E^R B)_j))_j) = (T_i(A, B_i))_i`. -/
structure ExactSameLeftPolyPacking (K : Type*) [CommRing K] {v p q m n : ℕ}
    {I : Finset (Fin v → ℤ)} {T : Fin m → SelectedProd} {S : Fin n → SelectedProd}
    (hT : SameLeftWitness v I p q T) (hS : SameLeftWitness v I p q S) where
  /-- Left linear encoder `E^L`. -/
  encL : Matrix (FamilyLeftIdx S) (FamilyLeftIdx T) K
  /-- Right linear encoder `E^R`. -/
  encR : Matrix (FamilyRightIdx S) (FamilyRightIdx T) K
  /-- Linear decoder `D`. -/
  dec : Matrix (FamilyOutIdx T) (FamilyOutIdx S) K
  /-- Copying property: `(E^L(A, …, A))_j = A` for every source `j`. -/
  copy_left : ∀ (A : I → Matrix (Fin p) (Fin q) K),
    unflatFamilyLeft S (encL *ᵥ flatFamilyLeft T (hT.copyLeft A)) = hS.copyLeft A
  /-- Same-left exact packing identity (`MM-rewritten-updated.tex:753,759`). -/
  eval_eq : ∀ (A : I → Matrix (Fin p) (Fin q) K) (B : ∀ i, (T i).RightInput K),
    unflatFamilyOut T (dec *ᵥ flatFamilyOut S (fun j ↦
      (S j).eval (unflatFamilyLeft S (encL *ᵥ flatFamilyLeft T (hT.copyLeft A)) j)
        (unflatFamilyRight S (encR *ᵥ flatFamilyRight T B) j))) =
      fun i ↦ (T i).eval (hT.copyLeft A i) (B i)

/-- Output of an exact same-left polynomial packing on common left input `A` and right list `B`. -/
def ExactSameLeftPolyPacking.output {K : Type*} [CommRing K] {v p q m n : ℕ}
    {I : Finset (Fin v → ℤ)} {T : Fin m → SelectedProd} {S : Fin n → SelectedProd}
    {hT : SameLeftWitness v I p q T} {hS : SameLeftWitness v I p q S}
    (P : ExactSameLeftPolyPacking K hT hS)
    (A : I → Matrix (Fin p) (Fin q) K) (B : ∀ i, (T i).RightInput K) :
    ∀ i, (T i).OutCoeff K :=
  unflatFamilyOut T (P.dec *ᵥ flatFamilyOut S (fun j ↦
    (S j).eval (unflatFamilyLeft S (P.encL *ᵥ flatFamilyLeft T (hT.copyLeft A)) j)
      (unflatFamilyRight S (P.encR *ᵥ flatFamilyRight T B) j)))

/-- Existence of an exact same-left polynomial packing of `T` using `S` over `K`. -/
def HasExactSLPP (K : Type*) [CommRing K] {v p q m n : ℕ} {I : Finset (Fin v → ℤ)}
    {T : Fin m → SelectedProd} {S : Fin n → SelectedProd}
    (hT : SameLeftWitness v I p q T) (hS : SameLeftWitness v I p q S) : Prop :=
  Nonempty (ExactSameLeftPolyPacking K hT hS)

/-- A **same-left polynomial packing modulo `ε`** (SL-PP mod `ε`) of `T` using `S` over `K`
(`MM-rewritten-updated.tex:758,765`, Definition 2.2): linear maps `E^L, E^R, D` over `K[ε, ε⁻¹]`
with `(E^L(A, …, A))_j = A` for every source `j` and bilinear polynomial error `R_ε` over `K[ε]`. -/
structure SameLeftPolyPackingModEps (K : Type*) [CommRing K] {v p q m n : ℕ}
    {I : Finset (Fin v → ℤ)} {T : Fin m → SelectedProd} {S : Fin n → SelectedProd}
    (hT : SameLeftWitness v I p q T) (hS : SameLeftWitness v I p q S) where
  /-- Left linear encoder `E^L` over `K[ε, ε⁻¹]`. -/
  encL : Matrix (FamilyLeftIdx S) (FamilyLeftIdx T) (LaurentPolynomial K)
  /-- Right linear encoder `E^R` over `K[ε, ε⁻¹]`. -/
  encR : Matrix (FamilyRightIdx S) (FamilyRightIdx T) (LaurentPolynomial K)
  /-- Linear decoder `D` over `K[ε, ε⁻¹]`. -/
  dec : Matrix (FamilyOutIdx T) (FamilyOutIdx S) (LaurentPolynomial K)
  /-- Shared-left bilinear error coefficients `R_ε` over `K[ε]`. -/
  err : Cslib.Tensor K[X] (I × (Fin p × Fin q)) (FamilyRightIdx T) (FamilyOutIdx T)
  /-- Copying property: `(E^L(A, …, A))_j = A` for every source `j`. -/
  copy_left : ∀ (A : I → Matrix (Fin p) (Fin q) (LaurentPolynomial K)),
    unflatFamilyLeft S (encL *ᵥ flatFamilyLeft T (hT.copyLeft A)) = hS.copyLeft A
  /-- Same-left packing identity modulo `ε` (`MM-rewritten-updated.tex:759,765`). -/
  eval_eq : ∀ (A : I → Matrix (Fin p) (Fin q) K) (B : ∀ i, (T i).RightInput K),
    unflatFamilyOut T (dec *ᵥ flatFamilyOut S (fun j ↦
      (S j).eval
        (unflatFamilyLeft S (encL *ᵥ flatFamilyLeft T
          (hT.copyLeft (fun u ↦ (A u).map LaurentPolynomial.C))) j)
        (unflatFamilyRight S
          (encR *ᵥ flatFamilyRight T (fun i ↦ mapRightInputC (T i) (B i))) j))) =
      fun i ↦ mapOutCoeffC (T i) ((T i).eval (hT.copyLeft A i) (B i)) +
        (LaurentPolynomial.T 1 : LaurentPolynomial K) • mapOutCoeffToLaurent (T i)
          (unflatFamilyOut T (err.bil
            (fun x ↦ Polynomial.C (A x.1 x.2.1 x.2.2))
            (flatFamilyRight T (fun i' u ↦ (B i' u).map Polynomial.C))) i)

/-- Output of a modulo-`ε` same-left polynomial packing on common left input `A` and right list
`B`. -/
noncomputable def SameLeftPolyPackingModEps.output {K : Type*} [CommRing K] {v p q m n : ℕ}
    {I : Finset (Fin v → ℤ)} {T : Fin m → SelectedProd} {S : Fin n → SelectedProd}
    {hT : SameLeftWitness v I p q T} {hS : SameLeftWitness v I p q S}
    (P : SameLeftPolyPackingModEps K hT hS)
    (A : I → Matrix (Fin p) (Fin q) K) (B : ∀ i, (T i).RightInput K) :
    ∀ i, (T i).OutCoeff (LaurentPolynomial K) :=
  unflatFamilyOut T (P.dec *ᵥ flatFamilyOut S (fun j ↦
    (S j).eval
      (unflatFamilyLeft S (P.encL *ᵥ flatFamilyLeft T
        (hT.copyLeft (fun u ↦ (A u).map LaurentPolynomial.C))) j)
      (unflatFamilyRight S (P.encR *ᵥ flatFamilyRight T (fun i ↦ mapRightInputC (T i) (B i))) j)))

/-- Error `R_ε(A, B)` of a modulo-`ε` same-left polynomial packing on common left input `A` and
right list `B`. -/
noncomputable def SameLeftPolyPackingModEps.errEval {K : Type*} [CommRing K] {v p q m n : ℕ}
    {I : Finset (Fin v → ℤ)} {T : Fin m → SelectedProd} {S : Fin n → SelectedProd}
    {hT : SameLeftWitness v I p q T} {hS : SameLeftWitness v I p q S}
    (P : SameLeftPolyPackingModEps K hT hS)
    (A : I → Matrix (Fin p) (Fin q) K) (B : ∀ i, (T i).RightInput K) :
    ∀ i, (T i).OutCoeff K[X] :=
  unflatFamilyOut T (P.err.bil
    (fun x ↦ Polynomial.C (A x.1 x.2.1 x.2.2))
    (flatFamilyRight T (fun i' u ↦ (B i' u).map Polynomial.C)))

/-- Bound `d_ε` on the `ε`-degree of the decoded output of a modulo-`ε` SL-PP. -/
def SameLeftPolyPackingModEps.HasOutputDegLe {K : Type*} [CommRing K] {v p q m n : ℕ}
    {I : Finset (Fin v → ℤ)} {T : Fin m → SelectedProd} {S : Fin n → SelectedProd}
    {hT : SameLeftWitness v I p q T} {hS : SameLeftWitness v I p q S}
    (P : SameLeftPolyPackingModEps K hT hS) (dEps : ℕ) : Prop :=
  ∀ x y z, (Polynomial.C (hT.slTensor K x y z) + Polynomial.X * P.err x y z).natDegree ≤ dEps

/-- Existence of a same-left polynomial packing modulo `ε` of `T` using `S` over `K`. -/
def HasModEpsSLPP (K : Type*) [CommRing K] {v p q m n : ℕ} {I : Finset (Fin v → ℤ)}
    {T : Fin m → SelectedProd} {S : Fin n → SelectedProd}
    (hT : SameLeftWitness v I p q T) (hS : SameLeftWitness v I p q S) : Prop :=
  Nonempty (SameLeftPolyPackingModEps K hT hS)

/-! ### Rational Bilinear Algorithms (`MM-rewritten-updated.tex:800,823`) -/

/-- Exact rational bilinear algorithm for a selected product `P` using `r` scalar multiplications
(`MM-rewritten-updated.tex:800`): linear forms `ℓ_ν, m_ν` and fixed outputs `W_ν` such that
`P(A, B) = ∑_{ν=1}^r ℓ_ν(A) m_ν(B) W_ν`. -/
def HasRationalBilinearAlgo (P : SelectedProd) (r : ℕ) : Prop :=
  ∃ (ℓ : Fin r → P.LeftInput ℚ →ₗ[ℚ] ℚ) (m : Fin r → P.RightInput ℚ →ₗ[ℚ] ℚ)
    (W : Fin r → P.OutCoeff ℚ),
    ∀ (A : P.LeftInput ℚ) (B : P.RightInput ℚ),
      P.eval A B = ∑ ν : Fin r, (ℓ ν A * m ν B) • W ν

/-- Exact rational bilinear algorithm for `s × s` matrix multiplication `F_s(A, B) = A B` using `r`
scalar multiplications (`MM-rewritten-updated.tex:823`). -/
def HasMatMulBilinearAlgo (s r : ℕ) : Prop :=
  ∃ (ℓ m : Fin r → Matrix (Fin s) (Fin s) ℚ →ₗ[ℚ] ℚ)
    (W : Fin r → Matrix (Fin s) (Fin s) ℚ),
    ∀ (A B : Matrix (Fin s) (Fin s) ℚ),
      A * B = ∑ ν : Fin r, (ℓ ν A * m ν B) • W ν

/-- Rational bilinear algorithm modulo `ε` for `s × s` matrix multiplication `F_s(A, B) = A B`
using `r` scalar multiplications (`MM-rewritten-updated.tex:806,823`). -/
def HasMatMulBilinearAlgoModEps (s r : ℕ) : Prop :=
  HasModEpsPP ℚ (fun _ : Fin 1 ↦ matMulProd s s s) (fun _ : Fin r ↦ scalarMulProd)

/-! ### Semantic Characterization API for Cross-Module Encapsulation -/

@[simp]
theorem SameLeftWitness.copyLeft_apply {R : Type*} {v p q m : ℕ} {I : Finset (Fin v → ℤ)}
    {T : Fin m → SelectedProd} (hT : SameLeftWitness v I p q T)
    (A : I → Matrix (Fin p) (Fin q) R) (i : Fin m) (u : (T i).shape.leftSupp)
    (a : Fin (T i).p) (b : Fin (T i).q) :
    hT.copyLeft A i u a b =
      A (hT.leftIdxEquiv i (u, (a, b))).1 (hT.leftIdxEquiv i (u, (a, b))).2.1
        (hT.leftIdxEquiv i (u, (a, b))).2.2 := by rfl

/-- Exact PP output agrees with target evaluation. -/
theorem ExactPolyPacking.output_eq_eval {K : Type*} [CommRing K] {m n : ℕ}
    {T : Fin m → SelectedProd} {S : Fin n → SelectedProd} (P : ExactPolyPacking K T S)
    (A : ∀ i, (T i).LeftInput K) (B : ∀ i, (T i).RightInput K) :
    P.output A B = fun i ↦ (T i).eval (A i) (B i) :=
  P.eval_eq A B

/-- Exact SL-PP output agrees with shared-left target evaluation. -/
theorem ExactSameLeftPolyPacking.output_eq_eval {K : Type*} [CommRing K] {v p q m n : ℕ}
    {I : Finset (Fin v → ℤ)} {T : Fin m → SelectedProd} {S : Fin n → SelectedProd}
    {hT : SameLeftWitness v I p q T} {hS : SameLeftWitness v I p q S}
    (P : ExactSameLeftPolyPacking K hT hS)
    (A : I → Matrix (Fin p) (Fin q) K) (B : ∀ i, (T i).RightInput K) :
    P.output A B = fun i ↦ (T i).eval (hT.copyLeft A i) (B i) :=
  P.eval_eq A B

/-- Bilinear-tensor expression for `PolyPackingModEps.output`. -/
theorem PolyPackingModEps.output_eq_bil {K : Type*} [CommRing K] {m n : ℕ}
    {T : Fin m → SelectedProd} {S : Fin n → SelectedProd} (P : PolyPackingModEps K T S)
    (A : ∀ i, (T i).LeftInput K) (B : ∀ i, (T i).RightInput K) :
    P.output A B = unflatFamilyOut T (P.dec *ᵥ
      (familyTensor (LaurentPolynomial K) S).bil
        (P.encL *ᵥ flatFamilyLeft T (fun i ↦ mapLeftInputC (T i) (A i)))
        (P.encR *ᵥ flatFamilyRight T (fun i ↦ mapRightInputC (T i) (B i)))) := by
  calc P.output A B
      = unflatFamilyOut T (P.dec *ᵥ
          (familyTensor (LaurentPolynomial K) S).bil
            (P.encL *ᵥ flatFamilyLeft T (fun i ↦ mapLeftInputC (T i) (A i)))
            (P.encR *ᵥ flatFamilyRight T (fun i ↦ mapRightInputC (T i) (B i)))) := by
        simp only [PolyPackingModEps.output, ← bil_familyTensor, flatFamilyLeft_unflatFamilyLeft,
          flatFamilyRight_unflatFamilyRight]

/-- Bilinear-tensor expression for `PolyPackingModEps.errEval`. -/
theorem PolyPackingModEps.errEval_eq_bil {K : Type*} [CommRing K] {m n : ℕ}
    {T : Fin m → SelectedProd} {S : Fin n → SelectedProd} (P : PolyPackingModEps K T S)
    (A : ∀ i, (T i).LeftInput K) (B : ∀ i, (T i).RightInput K) :
    P.errEval A B = unflatFamilyOut T (P.err.bil
      (flatFamilyLeft T (fun i u ↦ (A i u).map Polynomial.C))
      (flatFamilyRight T (fun i v ↦ (B i v).map Polynomial.C))) := by rfl

/-- Bilinear-tensor expression for `SameLeftPolyPackingModEps.output`. -/
theorem SameLeftPolyPackingModEps.output_eq_bil {K : Type*} [CommRing K] {v p q m n : ℕ}
    {I : Finset (Fin v → ℤ)} {T : Fin m → SelectedProd} {S : Fin n → SelectedProd}
    {hT : SameLeftWitness v I p q T} {hS : SameLeftWitness v I p q S}
    (P : SameLeftPolyPackingModEps K hT hS)
    (A : I → Matrix (Fin p) (Fin q) K) (B : ∀ i, (T i).RightInput K) :
    P.output A B = unflatFamilyOut T (P.dec *ᵥ
      (hS.slTensor (LaurentPolynomial K)).bil
        (fun x ↦ LaurentPolynomial.C (A x.1 x.2.1 x.2.2))
        (P.encR *ᵥ flatFamilyRight T (fun i ↦ mapRightInputC (T i) (B i)))) := by
  dsimp only [SameLeftPolyPackingModEps.output]
  rw [P.copy_left, ← hS.bil_slTensor, flatFamilyRight_unflatFamilyRight]
  rfl

/-- Bilinear-tensor expression for `SameLeftPolyPackingModEps.errEval`. -/
theorem SameLeftPolyPackingModEps.errEval_eq_bil {K : Type*} [CommRing K] {v p q m n : ℕ}
    {I : Finset (Fin v → ℤ)} {T : Fin m → SelectedProd} {S : Fin n → SelectedProd}
    {hT : SameLeftWitness v I p q T} {hS : SameLeftWitness v I p q S}
    (P : SameLeftPolyPackingModEps K hT hS)
    (A : I → Matrix (Fin p) (Fin q) K) (B : ∀ i, (T i).RightInput K) :
    P.errEval A B = unflatFamilyOut T (P.err.bil
      (fun x ↦ Polynomial.C (A x.1 x.2.1 x.2.2))
      (flatFamilyRight T (fun i' u ↦ (B i' u).map Polynomial.C))) := by rfl

/-- Characterization of `PolyPackingModEps.HasOutputDegLe`. -/
theorem PolyPackingModEps.hasOutputDegLe_iff {K : Type*} [CommRing K] {m n : ℕ}
    {T : Fin m → SelectedProd} {S : Fin n → SelectedProd}
    {P : PolyPackingModEps K T S} {dEps : ℕ} :
    P.HasOutputDegLe dEps ↔
      ∀ x y z, (Polynomial.C (familyTensor K T x y z) + Polynomial.X * P.err x y z).natDegree ≤
        dEps := by rfl

/-- Characterization of `SameLeftPolyPackingModEps.HasOutputDegLe`. -/
theorem SameLeftPolyPackingModEps.hasOutputDegLe_iff {K : Type*} [CommRing K] {v p q m n : ℕ}
    {I : Finset (Fin v → ℤ)} {T : Fin m → SelectedProd} {S : Fin n → SelectedProd}
    {hT : SameLeftWitness v I p q T} {hS : SameLeftWitness v I p q S}
    {P : SameLeftPolyPackingModEps K hT hS} {dEps : ℕ} :
    P.HasOutputDegLe dEps ↔
      ∀ x y z, (Polynomial.C (hT.slTensor K x y z) + Polynomial.X * P.err x y z).natDegree ≤
        dEps := by rfl

/-- Characterization of `HasExactPP`. -/
theorem hasExactPP_iff {K : Type*} [CommRing K] {m n : ℕ}
    {T : Fin m → SelectedProd} {S : Fin n → SelectedProd} :
    HasExactPP K T S ↔ Nonempty (ExactPolyPacking K T S) := by rfl

/-- Characterization of `HasModEpsPP`. -/
theorem hasModEpsPP_iff {K : Type*} [CommRing K] {m n : ℕ}
    {T : Fin m → SelectedProd} {S : Fin n → SelectedProd} :
    HasModEpsPP K T S ↔ Nonempty (PolyPackingModEps K T S) := by rfl

/-- Characterization of `HasExactSLPP`. -/
theorem hasExactSLPP_iff {K : Type*} [CommRing K] {v p q m n : ℕ} {I : Finset (Fin v → ℤ)}
    {T : Fin m → SelectedProd} {S : Fin n → SelectedProd}
    {hT : SameLeftWitness v I p q T} {hS : SameLeftWitness v I p q S} :
    HasExactSLPP K hT hS ↔ Nonempty (ExactSameLeftPolyPacking K hT hS) := by rfl

/-- Characterization of `HasModEpsSLPP`. -/
theorem hasModEpsSLPP_iff {K : Type*} [CommRing K] {v p q m n : ℕ} {I : Finset (Fin v → ℤ)}
    {T : Fin m → SelectedProd} {S : Fin n → SelectedProd}
    {hT : SameLeftWitness v I p q T} {hS : SameLeftWitness v I p q S} :
    HasModEpsSLPP K hT hS ↔ Nonempty (SameLeftPolyPackingModEps K hT hS) := by rfl

/-- Characterization of `HasRationalBilinearAlgo`. -/
theorem hasRationalBilinearAlgo_iff {P : SelectedProd} {r : ℕ} :
    HasRationalBilinearAlgo P r ↔
      ∃ (ℓ : Fin r → P.LeftInput ℚ →ₗ[ℚ] ℚ) (m : Fin r → P.RightInput ℚ →ₗ[ℚ] ℚ)
        (W : Fin r → P.OutCoeff ℚ),
        ∀ (A : P.LeftInput ℚ) (B : P.RightInput ℚ),
          P.eval A B = ∑ ν : Fin r, (ℓ ν A * m ν B) • W ν := by rfl

/-- Characterization of `HasMatMulBilinearAlgo`. -/
theorem hasMatMulBilinearAlgo_iff {s r : ℕ} :
    HasMatMulBilinearAlgo s r ↔
      ∃ (ℓ m : Fin r → Matrix (Fin s) (Fin s) ℚ →ₗ[ℚ] ℚ)
        (W : Fin r → Matrix (Fin s) (Fin s) ℚ),
        ∀ (A B : Matrix (Fin s) (Fin s) ℚ),
          A * B = ∑ ν : Fin r, (ℓ ν A * m ν B) • W ν := by rfl

/-- Characterization of `HasMatMulBilinearAlgoModEps`. -/
theorem hasMatMulBilinearAlgoModEps_iff {s r : ℕ} :
    HasMatMulBilinearAlgoModEps s r ↔
      HasModEpsPP ℚ (fun _ : Fin 1 ↦ matMulProd s s s) (fun _ : Fin r ↦ scalarMulProd) := by rfl

/-- Explicit entry formula for `(T i).toTensor R ((hT.leftIdxEquiv i).symm x) y z`. -/
theorem SameLeftWitness.toTensor_leftIdxEquiv_symm (R : Type*) [MulZeroOneClass R] {v p q m : ℕ}
    {I : Finset (Fin v → ℤ)} {T : Fin m → SelectedProd} (hT : SameLeftWitness v I p q T)
    (i : Fin m) (x : I × (Fin p × Fin q)) (y : (T i).RightIdx) (z : (T i).OutIdx) :
    (T i).toTensor R ((hT.leftIdxEquiv i).symm x) y z =
      (if (fun k ↦ x.1.1 (Fin.cast (hT.numVars_eq i) k)) + y.1.1 = z.1.1 then 1 else 0) *
        (if x.2.1.val = z.2.1.val ∧ x.2.2.val = y.2.1.val ∧ y.2.2.val = z.2.2.val
          then 1 else 0) := by
  suffices ∀ (P : SelectedProd) (hv : P.numVars = v) (hI : P.shape.leftSupp = hv.symm ▸ I)
      (hp : P.p = p) (hq : P.q = q) (y : P.RightIdx) (z : P.OutIdx),
      P.toTensor R ((prodLeftIdxEquiv P hv hI hp hq).symm x) y z =
        (if (fun k ↦ x.1.1 (Fin.cast hv k)) + y.1.1 = z.1.1 then 1 else 0) *
          (if x.2.1.val = z.2.1.val ∧ x.2.2.val = y.2.1.val ∧ y.2.2.val = z.2.2.val
            then 1 else 0) from
    this (T i) (hT.numVars_eq i) (hT.leftSupp_eq i) (hT.p_eq i) (hT.q_eq i) y z
  rintro ⟨v', ⟨I', J', K'⟩, p', q', r'⟩ hv hI hp hq y z
  dsimp only at hv hp hq
  subst hv hp hq
  dsimp only at hI
  subst hI
  simp [prodLeftIdxEquiv, SelectedProd.toTensor_eq, Cslib.Tensor.tprod_apply,
    Cslib.Tensor.mm_apply, Fin.ext_iff]

attribute [nolint defsWithUnderscore]
  ExactPolyPacking.dec ExactPolyPacking.encL ExactPolyPacking.encR ExactPolyPacking.output
  ExactSameLeftPolyPacking.dec ExactSameLeftPolyPacking.encL ExactSameLeftPolyPacking.encR
  ExactSameLeftPolyPacking.output FamilyLeftIdx FamilyOutIdx FamilyRightIdx HasExactPP HasExactSLPP
  HasMatMulBilinearAlgo HasMatMulBilinearAlgoModEps HasModEpsPP HasModEpsSLPP
  HasRationalBilinearAlgo PolyPackingModEps.HasOutputDegLe PolyPackingModEps.dec
  PolyPackingModEps.encL PolyPackingModEps.encR PolyPackingModEps.err PolyPackingModEps.errEval
  PolyPackingModEps.output SameLeftPolyPackingModEps.HasOutputDegLe SameLeftPolyPackingModEps.dec
  SameLeftPolyPackingModEps.encL SameLeftPolyPackingModEps.encR SameLeftPolyPackingModEps.err
  SameLeftPolyPackingModEps.errEval SameLeftPolyPackingModEps.output SameLeftWitness.copyLeft
  SameLeftWitness.leftIdxEquiv SameLeftWitness.slTensor SelectedProd.LeftIdx SelectedProd.OutIdx
  SelectedProd.RightIdx SelectedProd.flatLeft SelectedProd.flatOut SelectedProd.flatRight
  SelectedProd.toTensor SelectedProd.unflatLeft SelectedProd.unflatOut SelectedProd.unflatRight
  Shape.toTensor familyTensor flatFamilyLeft flatFamilyOut flatFamilyRight mapLeftInputC
  mapOutCoeffC mapOutCoeffToLaurent mapRightInputC unflatFamilyLeft unflatFamilyOut
  unflatFamilyRight

end Papers.arxiv_2610_28627
