module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennady Khalimov, Yevgen Kotukh, "LINEture:
   novel signature cryptosystem", arXiv:2601.07071, https://arxiv.org/abs/2601.07071. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Core Definitions for the LINEture Signature Cryptosystem

Formalizes the algebraic carriers, spinor evaluation, block-matrix operations, Transformations 1–4,
and verification predicates from Gennady Khalimov and Yevgen Kotukh,
*"LINEture: novel signature cryptosystem"* (`arXiv:2601.07071`, Sections 3 and 4).

## Main definitions

* `Papers.arxiv_2601_07071.Word`, `SubMatrix`, `ShareMatrix`, `SessionMatrix`,
  `HorizSessionMatrix`, `LongTermMatrix`: binary vector and matrix spaces over `ZMod 2`.
* `Papers.arxiv_2601_07071.bitSpinor`, `wordSpinor`, `evalSubMatrix`, `subConst`, `subDiffMat`,
  `invEvalSubMatrix`: spinor tensor-product evaluation (Eqs. (10)–(11)) and its exact affine
  decomposition over `ZMod 2`.
* `Papers.arxiv_2601_07071.rho1`–`rho6`, `transform1`, `transform1Step1to5`: Transformation 1
  parameterization of type-2 group factorizations over `(ZMod 2)^m` (Section 3.3).
* `Papers.arxiv_2601_07071.blockDiagOmega`, `blockDiagOmegaGL`: Transformation 2 block-diagonal
  long-term key matrix `ω` (Section 4).
* `Papers.arxiv_2601_07071.SecretParams`: Transformation 3 secret parameterization of private
  shares `β` and public shares `B = β ω` (Section 4).
* `Papers.arxiv_2601_07071.SecretParams.buildSession`, `buildSessionLiteral`, `sessionKey`:
  repaired and literal Transformation 4 session-key constructions (Section 4, Eqs. (20)–(22)).
* `Papers.arxiv_2601_07071.Signature`, `verifySignature`, `verifySignatureStrong`: Table 1
  signature verification and Section 5 shared-secret equality verification.

## Main results

* `Papers.arxiv_2601_07071.evalSubMatrix_eq_affine`: every type-2 substitution matrix evaluates
  as an affine map `x ↦ subConst G + x ᵥ* subDiffMat G`.
* `Papers.arxiv_2601_07071.evalSubMatrix_mul`: right-matrix homomorphic evaluation identity
  `evalSubMatrix (G * M) x = evalSubMatrix G x ᵥ* M`.
* `Papers.arxiv_2601_07071.bijective_evalSubMatrix_iff`: `evalSubMatrix G` is bijective iff
  `subDiffMat G` is invertible.
-/

public section

namespace Papers.arxiv_2601_07071

open scoped BigOperators Matrix Polynomial

/-! ### Binary Word and Matrix Carriers -/

/-- An `m`-bit binary word over `𝔽₂`, representing an element of the elementary abelian
`2`-group `(ZMod 2)^m` (Section 3.1). -/
public abbrev Word (m : ℕ) : Type := Fin m → ZMod 2

/-- A `[2m × m]` binary substitution matrix organized as `m` blocks of `2` rows (Eq. (10)). -/
public abbrev SubMatrix (m : ℕ) : Type := Matrix (Fin m × Fin 2) (Fin m) (ZMod 2)

/-- An `[m × m]` square binary matrix over `𝔽₂`. -/
public abbrev SquareMatrix (m : ℕ) : Type := Matrix (Fin m) (Fin m) (ZMod 2)

/-- A `[2m × mq]` binary matrix concatenating `q` blocks of size `[2m × m]` (Eq. (3)). -/
public abbrev ShareMatrix (m q : ℕ) : Type := Matrix (Fin m × Fin 2) (Fin q × Fin m) (ZMod 2)

/-- An `[mq × m]` binary matrix stacking `q` blocks of size `[m × m]` vertically (Eqs. (5), (9)). -/
public abbrev SessionMatrix (m q : ℕ) : Type := Matrix (Fin q × Fin m) (Fin m) (ZMod 2)

/-- An `[m × mq]` horizontal concatenation of `q` binary matrices of size `[m × m]` (Eq. (4)). -/
public abbrev HorizSessionMatrix (m q : ℕ) : Type := Matrix (Fin m) (Fin q × Fin m) (ZMod 2)

/-- An `[mq × mq]` binary matrix used as the long-term secret transformation `ω` (Eq. (7)). -/
public abbrev LongTermMatrix (m q : ℕ) : Type := Matrix (Fin q × Fin m) (Fin q × Fin m) (ZMod 2)

/-- An `[m(q - 1) × m(q - 1)]` binary matrix for the top-left block `ω₁` in Transformation 2. -/
public abbrev TopMatrix (m q : ℕ) : Type :=
  Matrix (Fin (q - 1) × Fin m) (Fin (q - 1) × Fin m) (ZMod 2)

/-- An `[m(q - 1) × m]` binary matrix for the upper `q - 1` blocks of a session matrix. -/
public abbrev TopSessionMatrix (m q : ℕ) : Type :=
  Matrix (Fin (q - 1) × Fin m) (Fin m) (ZMod 2)

/-! ### Characteristic-Two Utilities -/

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 :=
  CharTwo.add_self_eq_zero a

private lemma zmod2_sub_eq_add (a b : ZMod 2) : a - b = a + b :=
  CharTwo.sub_eq_add a b

/-- Every vector over `ZMod 2` is self-inverse under addition. -/
theorem word_add_self {α : Type*} (v : α → ZMod 2) : v + v = 0 := by
  funext i
  exact zmod2_add_self (v i)

/-- Every matrix over `ZMod 2` is self-inverse under addition. -/
theorem matrix_add_self {α β : Type*} (M : Matrix α β (ZMod 2)) : M + M = 0 := by
  ext i j
  exact zmod2_add_self (M i j)

/-- Subtraction coincides with addition for matrices over `ZMod 2`. -/
theorem matrix_sub_eq_add {α β : Type*} (A B : Matrix α β (ZMod 2)) : A - B = A + B := by
  ext i j
  exact zmod2_sub_eq_add (A i j) (B i j)

/-! ### Spinor Evaluation and Affine Characterization (Section 3.3, Eqs. (10)–(11)) -/

/-- Spinor encoding of a bit `b ∈ 𝔽₂` as `(1 - b, b)` (Section 3.3). -/
def bitSpinor (b : ZMod 2) : Fin 2 → ZMod 2 := ![1 - b, b]

/-- Zero entry of `bitSpinor`. -/
@[simp]
theorem bitSpinor_zero (b : ZMod 2) : bitSpinor b 0 = 1 - b := by rfl

/-- One entry of `bitSpinor`. -/
@[simp]
theorem bitSpinor_one (b : ZMod 2) : bitSpinor b 1 = b := by rfl

/-- Spinor encoding of an `m`-bit word `x` as a length-`2m` row vector (Eq. (11)). -/
def wordSpinor {m : ℕ} (x : Word m) : Fin m × Fin 2 → ZMod 2 :=
  fun p ↦ bitSpinor (x p.1) p.2

/-- Entry formula for `wordSpinor`. -/
@[simp]
theorem wordSpinor_apply {m : ℕ} (x : Word m) (j : Fin m) (b : Fin 2) :
    wordSpinor x (j, b) = bitSpinor (x j) b := by rfl

/-- Forward evaluation of a `[2m × |α|]` block matrix on an `m`-bit word `x` by spinor-matrix
product `wordSpinor x ᵥ* G` (Eq. (11) and Table 1 verification `u = B(x)`). -/
def evalSubMatrix {m : ℕ} {α : Type*} (G : Matrix (Fin m × Fin 2) α (ZMod 2)) (x : Word m) :
    α → ZMod 2 :=
  wordSpinor x ᵥ* G

/-- Constant term `∑ j, G (j, 0)` of the affine map induced by a `[2m × |α|]` block matrix `G`. -/
def subConst {m : ℕ} {α : Type*} (G : Matrix (Fin m × Fin 2) α (ZMod 2)) : α → ZMod 2 :=
  fun c ↦ ∑ j : Fin m, G (j, 0) c

/-- Linear difference matrix `(j, c) ↦ G (j, 0) c + G (j, 1) c` of a `[2m × |α|]` block matrix. -/
def subDiffMat {m : ℕ} {α : Type*} (G : Matrix (Fin m × Fin 2) α (ZMod 2)) :
    Matrix (Fin m) α (ZMod 2) :=
  Matrix.of fun j c ↦ G (j, 0) c + G (j, 1) c

/-- Entry formula for `subConst`. -/
@[simp]
theorem subConst_apply {m : ℕ} {α : Type*} (G : Matrix (Fin m × Fin 2) α (ZMod 2)) (c : α) :
    subConst G c = ∑ j : Fin m, G (j, 0) c := by rfl

/-- Entry formula for `subDiffMat`. -/
@[simp]
theorem subDiffMat_apply {m : ℕ} {α : Type*} (G : Matrix (Fin m × Fin 2) α (ZMod 2))
    (j : Fin m) (c : α) :
    subDiffMat G j c = G (j, 0) c + G (j, 1) c := by rfl

/-- Explicit Eq. (11) tensor-product sum expansion of `evalSubMatrix`. -/
theorem evalSubMatrix_apply {m : ℕ} {α : Type*} (G : Matrix (Fin m × Fin 2) α (ZMod 2))
    (x : Word m) (c : α) :
    evalSubMatrix G x c =
      ∑ j : Fin m, ((1 - x j) * G (j, 0) c + x j * G (j, 1) c) := by
  simp only [evalSubMatrix, Matrix.vecMul, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
    wordSpinor_apply, bitSpinor_zero, bitSpinor_one]

/-- Every type-2 block matrix over `𝔽₂` evaluates as an affine transformation
`x ↦ subConst G + x ᵥ* subDiffMat G`. -/
theorem evalSubMatrix_eq_affine {m : ℕ} {α : Type*} (G : Matrix (Fin m × Fin 2) α (ZMod 2))
    (x : Word m) :
    evalSubMatrix G x = subConst G + x ᵥ* subDiffMat G := by
  funext c
  rw [evalSubMatrix_apply]
  simp only [Pi.add_apply, subConst_apply, Matrix.vecMul, dotProduct, subDiffMat_apply,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [zmod2_sub_eq_add]
  ring

/-- Right-matrix homomorphic evaluation identity: `(G * M)(x) = G(x) * M`. -/
theorem evalSubMatrix_mul {m : ℕ} {α β : Type*} [Fintype α]
    (G : Matrix (Fin m × Fin 2) α (ZMod 2)) (M : Matrix α β (ZMod 2)) (x : Word m) :
    evalSubMatrix (G * M) x = evalSubMatrix G x ᵥ* M := by
  simp only [evalSubMatrix, Matrix.vecMul_vecMul]

/-- Evaluation is additive in the block matrix. -/
theorem evalSubMatrix_add {m : ℕ} {α : Type*} (G₁ G₂ : Matrix (Fin m × Fin 2) α (ZMod 2))
    (x : Word m) :
    evalSubMatrix (G₁ + G₂) x = evalSubMatrix G₁ x + evalSubMatrix G₂ x := by
  simp only [evalSubMatrix, Matrix.vecMul_add]

/-- Constant term commutes with right matrix multiplication. -/
theorem subConst_mul {m : ℕ} {α β : Type*} [Fintype α]
    (G : Matrix (Fin m × Fin 2) α (ZMod 2)) (M : Matrix α β (ZMod 2)) :
    subConst (G * M) = subConst G ᵥ* M := by
  funext c
  simp only [subConst_apply, Matrix.mul_apply, Matrix.vecMul, dotProduct, Finset.sum_mul]
  exact Finset.sum_comm

/-- Difference matrix commutes with right matrix multiplication. -/
theorem subDiffMat_mul {m : ℕ} {α β : Type*} [Fintype α]
    (G : Matrix (Fin m × Fin 2) α (ZMod 2)) (M : Matrix α β (ZMod 2)) :
    subDiffMat (G * M) = subDiffMat G * M := by
  ext j c
  simp only [subDiffMat_apply, Matrix.mul_apply, add_mul, Finset.sum_add_distrib]

/-- Difference matrix is additive in the block matrix. -/
theorem subDiffMat_add {m : ℕ} {α : Type*} (G₁ G₂ : Matrix (Fin m × Fin 2) α (ZMod 2)) :
    subDiffMat (G₁ + G₂) = subDiffMat G₁ + subDiffMat G₂ := by
  ext j c
  simp only [subDiffMat_apply, Matrix.add_apply]
  ring

/-- Constant term is additive in the block matrix. -/
theorem subConst_add {m : ℕ} {α : Type*} (G₁ G₂ : Matrix (Fin m × Fin 2) α (ZMod 2)) :
    subConst (G₁ + G₂) = subConst G₁ + subConst G₂ := by
  funext c
  simp only [subConst_apply, Matrix.add_apply, Pi.add_apply, Finset.sum_add_distrib]

/-- Direct public affine inverse `(y + subConst G) ᵥ* (subDiffMat G)⁻¹` of a substitution
matrix `G`. -/
noncomputable def invEvalSubMatrix {m : ℕ} (G : SubMatrix m) (y : Word m) : Word m :=
  (y + subConst G) ᵥ* (subDiffMat G)⁻¹

/-- `invEvalSubMatrix G` is a right inverse of `evalSubMatrix G` whenever `subDiffMat G` is
invertible. -/
theorem evalSubMatrix_invEvalSubMatrix {m : ℕ} {G : SubMatrix m}
    (hG : IsUnit (subDiffMat G)) (y : Word m) :
    evalSubMatrix G (invEvalSubMatrix G y) = y := by
  rw [evalSubMatrix_eq_affine, invEvalSubMatrix, Matrix.vecMul_vecMul,
    Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hG), Matrix.vecMul_one]
  funext i
  simp only [Pi.add_apply]
  calc
    subConst G i + (y i + subConst G i) = y i + (subConst G i + subConst G i) := by ring
    _ = y i + 0 := by rw [zmod2_add_self]
    _ = y i := add_zero _

/-- `invEvalSubMatrix G` is a left inverse of `evalSubMatrix G` whenever `subDiffMat G` is
invertible. -/
theorem invEvalSubMatrix_evalSubMatrix {m : ℕ} {G : SubMatrix m}
    (hG : IsUnit (subDiffMat G)) (x : Word m) :
    invEvalSubMatrix G (evalSubMatrix G x) = x := by
  rw [invEvalSubMatrix, evalSubMatrix_eq_affine]
  have hcancel : subConst G + x ᵥ* subDiffMat G + subConst G = x ᵥ* subDiffMat G := by
    funext i
    simp only [Pi.add_apply]
    calc
      subConst G i + (x ᵥ* subDiffMat G) i + subConst G i
        = (x ᵥ* subDiffMat G) i + (subConst G i + subConst G i) := by ring
      _ = (x ᵥ* subDiffMat G) i + 0 := by rw [zmod2_add_self]
      _ = (x ᵥ* subDiffMat G) i := add_zero _
  rw [hcancel, Matrix.vecMul_vecMul,
    Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hG), Matrix.vecMul_one]

/-- A `[2m × m]` substitution matrix `G` defines a bijection on `Word m` if and only if its
difference matrix `subDiffMat G` is invertible. -/
theorem bijective_evalSubMatrix_iff {m : ℕ} (G : SubMatrix m) :
    Function.Bijective (evalSubMatrix G) ↔ IsUnit (subDiffMat G) := by
  constructor
  · intro hbij
    have hlin : Function.Bijective (fun x : Word m ↦ x ᵥ* subDiffMat G) := by
      have hshift : Function.Bijective (fun y : Word m ↦ subConst G + y) :=
        ⟨fun a b h ↦ by
          funext i
          have hi := congr_fun h i
          simp only [Pi.add_apply] at hi
          exact add_left_cancel hi,
         fun y ↦ ⟨subConst G + y, by
          funext i
          simp only [Pi.add_apply]
          rw [← add_assoc, zmod2_add_self, zero_add]⟩⟩
      have hcomp : (fun x : Word m ↦ subConst G + x ᵥ* subDiffMat G) =
          (fun y ↦ subConst G + y) ∘ (fun x ↦ x ᵥ* subDiffMat G) := rfl
      have heq : evalSubMatrix G = fun x ↦ subConst G + x ᵥ* subDiffMat G := by
        funext x
        exact evalSubMatrix_eq_affine G x
      rw [heq, hcomp] at hbij
      exact (Function.Bijective.of_comp_iff' hshift _).mp hbij
    have hmul : Function.Bijective (Matrix.toLin' (subDiffMat G)ᵀ) := by
      convert hlin using 1
      funext x
      exact Matrix.mulVec_transpose (subDiffMat G) x
    let e := LinearEquiv.ofBijective (Matrix.toLin' (subDiffMat G)ᵀ) hmul
    let B : SquareMatrix m := LinearMap.toMatrix' e.symm.toLinearMap
    have hAB : (subDiffMat G)ᵀ * B = 1 := by
      apply Matrix.toLin'.injective
      apply LinearMap.ext
      intro x
      rw [Matrix.toLin'_mul, LinearMap.comp_apply, Matrix.toLin'_toMatrix', Matrix.toLin'_one,
        LinearMap.id_apply]
      exact e.apply_symm_apply x
    have hBA : B * (subDiffMat G)ᵀ = 1 := by
      apply Matrix.toLin'.injective
      apply LinearMap.ext
      intro x
      rw [Matrix.toLin'_mul, LinearMap.comp_apply, Matrix.toLin'_toMatrix', Matrix.toLin'_one,
        LinearMap.id_apply]
      exact e.symm_apply_apply x
    have hunitT : IsUnit (subDiffMat G)ᵀ := ⟨⟨(subDiffMat G)ᵀ, B, hAB, hBA⟩, rfl⟩
    rw [Matrix.isUnit_iff_isUnit_det] at hunitT ⊢
    rwa [Matrix.det_transpose] at hunitT
  · intro hG
    exact Function.bijective_iff_has_inverse.mpr
      ⟨invEvalSubMatrix G, invEvalSubMatrix_evalSubMatrix hG, evalSubMatrix_invEvalSubMatrix hG⟩

/-! ### Block Indexing and Block-Matrix Operations (Sections 3.1 and 4) -/

/-- Index `0` (block `1` in 1-based paper notation) in `Fin q` for `q ≥ 2`. -/
def firstIdx {q : ℕ} (hq : 2 ≤ q) : Fin q := ⟨0, by omega⟩

/-- Index `q - 1` (block `q` in 1-based paper notation) in `Fin q` for `q ≥ 1`. -/
def lastIdx {q : ℕ} (hq : 1 ≤ q) : Fin q := ⟨q - 1, by omega⟩

/-- Embedding of middle block indices `Fin (q - 2)` (`j = 2, ..., q - 1`) into `Fin q`. -/
def midToFull {q : ℕ} (hq : 2 ≤ q) (k : Fin (q - 2)) : Fin q := ⟨k.val + 1, by omega⟩

/-- Embedding of upper block indices `Fin (q - 1)` (`j = 1, ..., q - 1`) into `Fin q`. -/
def topToFull {q : ℕ} (hq : 1 ≤ q) (j : Fin (q - 1)) : Fin q := ⟨j.val, by omega⟩

/-- Value of `firstIdx`. -/
@[simp]
theorem firstIdx_val {q : ℕ} (hq : 2 ≤ q) : (firstIdx hq).val = 0 := by rfl

/-- Value of `lastIdx`. -/
@[simp]
theorem lastIdx_val {q : ℕ} (hq : 1 ≤ q) : (lastIdx hq).val = q - 1 := by rfl

/-- Value of `midToFull`. -/
@[simp]
theorem midToFull_val {q : ℕ} (hq : 2 ≤ q) (k : Fin (q - 2)) :
    (midToFull hq k).val = k.val + 1 := by rfl

/-- Value of `topToFull`. -/
@[simp]
theorem topToFull_val {q : ℕ} (hq : 1 ≤ q) (j : Fin (q - 1)) :
    (topToFull hq j).val = j.val := by rfl

/-- Decomposition of a sum over `Fin q` into first (`0`), middle (`1, ..., q - 2`), and
last (`q - 1`) blocks for `q ≥ 2`. -/
theorem sum_fin_eq_first_add_mid_add_last {α : Type*} [AddCommMonoid α] {q : ℕ} (hq : 2 ≤ q)
    (f : Fin q → α) :
    ∑ j : Fin q, f j =
      f (firstIdx hq) + (∑ k : Fin (q - 2), f (midToFull hq k)) + f (lastIdx (by omega)) := by
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 2 := ⟨q - 2, by omega⟩
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  rfl

/-- Decomposition of a sum over `Fin q` into upper `q - 1` blocks and last block for `q ≥ 1`. -/
theorem sum_fin_eq_top_add_last {α : Type*} [AddCommMonoid α] {q : ℕ} (hq : 1 ≤ q)
    (f : Fin q → α) :
    ∑ j : Fin q, f j = (∑ j : Fin (q - 1), f (topToFull hq j)) + f (lastIdx hq) := by
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  rw [Fin.sum_univ_castSucc]
  rfl

/-- Horizontal concatenation `βᵢ = βᵢ₁ ‖ ⋯ ‖ βᵢq` of `q` matrices of size `[2m × m]` (Eq. (3)). -/
def concatShares {m q : ℕ} (blocks : Fin q → SubMatrix m) : ShareMatrix m q :=
  Matrix.of fun r (j, c) ↦ blocks j r c

/-- Extraction of the `j`-th `[2m × m]` block from a `[2m × mq]` share matrix. -/
def extractShare {m q : ℕ} (B : ShareMatrix m q) (j : Fin q) : SubMatrix m :=
  Matrix.of fun r c ↦ B r (j, c)

/-- Entry formula for `concatShares`. -/
theorem concatShares_apply {m q : ℕ} (blocks : Fin q → SubMatrix m)
    (r : Fin m × Fin 2) (j : Fin q) (c : Fin m) :
    concatShares blocks r (j, c) = blocks j r c := by rfl

/-- Entry formula for `extractShare`. -/
theorem extractShare_apply {m q : ℕ} (B : ShareMatrix m q) (j : Fin q)
    (r : Fin m × Fin 2) (c : Fin m) :
    extractShare B j r c = B r (j, c) := by rfl

/-- Extracting block `j` from `concatShares blocks` recovers `blocks j`. -/
@[simp]
theorem extractShare_concatShares {m q : ℕ} (blocks : Fin q → SubMatrix m) (j : Fin q) :
    extractShare (concatShares blocks) j = blocks j := by rfl

/-- Vertical block stacking `E^{blkT} = [ϖ₁; ⋯; ϖq]` of `q` square `[m × m]` matrices
(Eqs. (5), (6), (486)). -/
def stackBlocks {m q : ℕ} (blocks : Fin q → SquareMatrix m) : SessionMatrix m q :=
  Matrix.of fun (j, r) c ↦ blocks j r c

/-- Extraction of the `j`-th `[m × m]` block from an `[mq × m]` session matrix. -/
def extractBlock {m q : ℕ} (E : SessionMatrix m q) (j : Fin q) : SquareMatrix m :=
  Matrix.of fun r c ↦ E (j, r) c

/-- Entry formula for `stackBlocks`. -/
theorem stackBlocks_apply {m q : ℕ} (blocks : Fin q → SquareMatrix m)
    (j : Fin q) (r c : Fin m) :
    stackBlocks blocks (j, r) c = blocks j r c := by rfl

/-- Entry formula for `extractBlock`. -/
theorem extractBlock_apply {m q : ℕ} (E : SessionMatrix m q) (j : Fin q) (r c : Fin m) :
    extractBlock E j r c = E (j, r) c := by rfl

/-- Extracting block `j` from `stackBlocks blocks` recovers `blocks j`. -/
@[simp]
theorem extractBlock_stackBlocks {m q : ℕ} (blocks : Fin q → SquareMatrix m) (j : Fin q) :
    extractBlock (stackBlocks blocks) j = blocks j := by rfl

/-- Horizontal concatenation `E = ϖ₁ ‖ ⋯ ‖ ϖq` of `q` square `[m × m]` matrices (Eq. (4)). -/
def horizBlocks {m q : ℕ} (blocks : Fin q → SquareMatrix m) : HorizSessionMatrix m q :=
  Matrix.of fun r (j, c) ↦ blocks j r c

/-- Entry formula for `horizBlocks`. -/
theorem horizBlocks_apply {m q : ℕ} (blocks : Fin q → SquareMatrix m)
    (r : Fin m) (j : Fin q) (c : Fin m) :
    horizBlocks blocks r (j, c) = blocks j r c := by rfl

/-- Block-matrix product `concatShares β * stackBlocks ϖ` equals the block sum `∑ j, β j * ϖ j`
(Eqs. (5)–(6)). -/
theorem concatShares_mul_stackBlocks {m q : ℕ} (β : Fin q → SubMatrix m)
    (ϖ : Fin q → SquareMatrix m) :
    concatShares β * stackBlocks ϖ = ∑ j : Fin q, β j * ϖ j := by
  ext r c
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply, concatShares_apply,
    stackBlocks_apply]

/-- Product of `concatShares β` with the literal entrywise transpose `(horizBlocks ϖ)ᵀ` equals
`∑ j, β j * (ϖ j)ᵀ`. -/
theorem concatShares_mul_horizBlocks_transpose {m q : ℕ} (β : Fin q → SubMatrix m)
    (ϖ : Fin q → SquareMatrix m) :
    concatShares β * (horizBlocks ϖ)ᵀ = ∑ j : Fin q, β j * (ϖ j)ᵀ := by
  ext r c
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply, Matrix.transpose_apply,
    concatShares_apply, horizBlocks_apply]

/-- Upper `q - 1` blocks of a share matrix `B`. -/
def topShareBlocks {m q : ℕ} (hq : 1 ≤ q) (B : ShareMatrix m q) :
    Matrix (Fin m × Fin 2) (Fin (q - 1) × Fin m) (ZMod 2) :=
  Matrix.of fun r (j, c) ↦ B r (topToFull hq j, c)

/-- Entry formula for `topShareBlocks`. -/
theorem topShareBlocks_apply {m q : ℕ} (hq : 1 ≤ q) (B : ShareMatrix m q)
    (r : Fin m × Fin 2) (j : Fin (q - 1)) (c : Fin m) :
    topShareBlocks hq B r (j, c) = B r (topToFull hq j, c) := by rfl

/-- Last `[2m × m]` block of a share matrix `B`. -/
def lastShareBlock {m q : ℕ} (hq : 1 ≤ q) (B : ShareMatrix m q) : SubMatrix m :=
  extractShare B (lastIdx hq)

/-- Upper `q - 1` blocks of a session matrix `ψ`. -/
def topSessionBlocks {m q : ℕ} (hq : 1 ≤ q) (ψ : SessionMatrix m q) : TopSessionMatrix m q :=
  Matrix.of fun (j, r) c ↦ ψ (topToFull hq j, r) c

/-- Last `[m × m]` block `ψ_q` of a session matrix `ψ` (Section 3.2, Table 1). -/
def lastSessionBlock {m q : ℕ} (hq : 1 ≤ q) (ψ : SessionMatrix m q) : SquareMatrix m :=
  extractBlock ψ (lastIdx hq)

/-- Stack an upper `[m(q - 1) × m]` matrix and a bottom `[m × m]` matrix into a session matrix. -/
def stackTopBot {m q : ℕ} (top : TopSessionMatrix m q) (bot : SquareMatrix m) :
    SessionMatrix m q :=
  Matrix.of fun (j, r) c ↦
    if h : j.val < q - 1 then top (⟨j.val, h⟩, r) c else bot r c

/-- Upper blocks of `stackTopBot top bot` equal `top`. -/
@[simp]
theorem topSessionBlocks_stackTopBot {m q : ℕ} (hq : 1 ≤ q)
    (top : TopSessionMatrix m q) (bot : SquareMatrix m) :
    topSessionBlocks hq (stackTopBot top bot) = top := by
  ext ⟨j, r⟩ c
  simp only [topSessionBlocks, stackTopBot, topToFull, Matrix.of_apply, j.isLt, ↓reduceDIte]

/-- Last block of `stackTopBot top bot` equals `bot`. -/
@[simp]
theorem lastSessionBlock_stackTopBot {m q : ℕ} (hq : 1 ≤ q)
    (top : TopSessionMatrix m q) (bot : SquareMatrix m) :
    lastSessionBlock hq (stackTopBot top bot) = bot := by
  ext r c
  have hlt : ¬ (q - 1 < q - 1) := Nat.lt_irrefl _
  simp only [lastSessionBlock, extractBlock, lastIdx, stackTopBot, Matrix.of_apply, hlt,
    ↓reduceDIte]

/-- Every session matrix reconstructs from its upper and last blocks. -/
theorem stackTopBot_top_last {m q : ℕ} (hq : 1 ≤ q) (ψ : SessionMatrix m q) :
    stackTopBot (topSessionBlocks hq ψ) (lastSessionBlock hq ψ) = ψ := by
  ext ⟨j, r⟩ c
  simp only [stackTopBot, topSessionBlocks, lastSessionBlock, extractBlock, Matrix.of_apply]
  split_ifs with h
  · rfl
  · have hj : j = lastIdx hq := Fin.ext (by simp only [lastIdx]; omega)
    rw [hj]

/-- Block-matrix product `B * stackTopBot top bot` splits as upper plus last block products. -/
theorem mul_stackTopBot {m q : ℕ} (hq : 1 ≤ q) (B : ShareMatrix m q)
    (top : TopSessionMatrix m q) (bot : SquareMatrix m) :
    B * stackTopBot top bot = topShareBlocks hq B * top + lastShareBlock hq B * bot := by
  ext r c
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.add_apply]
  rw [sum_fin_eq_top_add_last hq]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [topShareBlocks, stackTopBot, topToFull, Matrix.of_apply, j.isLt, ↓reduceDIte]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hlt : ¬ (q - 1 < q - 1) := Nat.lt_irrefl _
    simp only [lastShareBlock, extractShare, lastIdx, stackTopBot, Matrix.of_apply, hlt,
      ↓reduceDIte]

/-- Transformation 2 (Section 4): block-diagonal matrix `ω = diag(ω₁, Iₘ)` of size `[mq × mq]`. -/
def blockDiagOmega {m q : ℕ} (ω₁ : TopMatrix m q) : LongTermMatrix m q :=
  Matrix.of fun (j₁, r₁) (j₂, r₂) ↦
    if h₁ : j₁.val < q - 1 then
      if h₂ : j₂.val < q - 1 then ω₁ (⟨j₁.val, h₁⟩, r₁) (⟨j₂.val, h₂⟩, r₂)
      else 0
    else
      if j₂.val < q - 1 then 0
      else if r₁ = r₂ then 1 else 0

/-- Entry formula for `blockDiagOmega`. -/
theorem blockDiagOmega_apply {m q : ℕ} (ω₁ : TopMatrix m q)
    (j₁ j₂ : Fin q) (r₁ r₂ : Fin m) :
    blockDiagOmega ω₁ (j₁, r₁) (j₂, r₂) =
      if h₁ : j₁.val < q - 1 then
        if h₂ : j₂.val < q - 1 then ω₁ (⟨j₁.val, h₁⟩, r₁) (⟨j₂.val, h₂⟩, r₂)
        else 0
      else
        if j₂.val < q - 1 then 0
        else if r₁ = r₂ then 1 else 0 := by rfl

/-- `blockDiagOmega` preserves matrix multiplication. -/
theorem blockDiagOmega_mul {m q : ℕ} (hq : 1 ≤ q) (A B : TopMatrix m q) :
    blockDiagOmega A * blockDiagOmega B = blockDiagOmega (A * B) := by
  ext ⟨j₁, r₁⟩ ⟨j₂, r₂⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type]
  rw [sum_fin_eq_top_add_last hq]
  have hltLast : ¬ (q - 1 < q - 1) := Nat.lt_irrefl _
  by_cases h₁ : j₁.val < q - 1 <;> by_cases h₂ : j₂.val < q - 1
  · have htail : ∑ k : Fin m,
        blockDiagOmega A (j₁, r₁) (lastIdx hq, k) *
          blockDiagOmega B (lastIdx hq, k) (j₂, r₂) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      simp only [blockDiagOmega, lastIdx, Matrix.of_apply, h₁, hltLast, ↓reduceDIte, zero_mul]
    rw [htail, add_zero]
    simp only [blockDiagOmega, Matrix.of_apply, h₁, h₂, ↓reduceDIte, Matrix.mul_apply,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [topToFull, j.isLt, ↓reduceDIte]
  · have hhead : ∑ j : Fin (q - 1), ∑ k : Fin m,
        blockDiagOmega A (j₁, r₁) (topToFull hq j, k) *
          blockDiagOmega B (topToFull hq j, k) (j₂, r₂) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
      simp only [blockDiagOmega, topToFull, Matrix.of_apply, h₁, h₂, j.isLt, ↓reduceDIte,
        mul_zero]
    have htail : ∑ k : Fin m,
        blockDiagOmega A (j₁, r₁) (lastIdx hq, k) *
          blockDiagOmega B (lastIdx hq, k) (j₂, r₂) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      simp only [blockDiagOmega, lastIdx, Matrix.of_apply, h₁, hltLast, ↓reduceDIte, zero_mul]
    rw [hhead, htail, add_zero]
    simp only [blockDiagOmega, Matrix.of_apply, h₁, h₂, ↓reduceDIte]
  · have hhead : ∑ j : Fin (q - 1), ∑ k : Fin m,
        blockDiagOmega A (j₁, r₁) (topToFull hq j, k) *
          blockDiagOmega B (topToFull hq j, k) (j₂, r₂) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
      simp only [blockDiagOmega, topToFull, Matrix.of_apply, h₁, j.isLt, ↓reduceDIte, ↓reduceIte,
        zero_mul]
    have htail : ∑ k : Fin m,
        blockDiagOmega A (j₁, r₁) (lastIdx hq, k) *
          blockDiagOmega B (lastIdx hq, k) (j₂, r₂) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      simp only [blockDiagOmega, lastIdx, Matrix.of_apply, h₂, hltLast, ↓reduceDIte, ↓reduceIte,
        mul_zero]
    rw [hhead, htail, add_zero]
    simp only [blockDiagOmega, Matrix.of_apply, h₁, h₂, ↓reduceDIte, ↓reduceIte]
  · have hhead : ∑ j : Fin (q - 1), ∑ k : Fin m,
        blockDiagOmega A (j₁, r₁) (topToFull hq j, k) *
          blockDiagOmega B (topToFull hq j, k) (j₂, r₂) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
      simp only [blockDiagOmega, topToFull, Matrix.of_apply, h₁, j.isLt, ↓reduceDIte, ↓reduceIte,
        zero_mul]
    rw [hhead, zero_add]
    simp only [blockDiagOmega, lastIdx, Matrix.of_apply, h₁, h₂, hltLast, ↓reduceDIte, ↓reduceIte]
    by_cases hr : r₁ = r₂
    · subst hr
      simp only [↓reduceIte, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single r₁]
      · simp only [↓reduceIte]
      · intro k _ hk
        simp only [hk, ↓reduceIte]
      · intro hmem
        exact absurd (Finset.mem_univ r₁) hmem
    · simp only [hr, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      split_ifs with h1 h2
      · exact absurd (h1.trans h2) hr
      · exact mul_zero _
      · exact zero_mul _
      · exact zero_mul _

/-- `blockDiagOmega` maps the identity to the identity. -/
theorem blockDiagOmega_one {m q : ℕ} (hq : 1 ≤ q) :
    blockDiagOmega (1 : TopMatrix m q) = 1 := by
  ext ⟨j₁, r₁⟩ ⟨j₂, r₂⟩
  simp only [blockDiagOmega, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases h₁ : j₁.val < q - 1 <;> by_cases h₂ : j₂.val < q - 1
  · simp only [h₁, h₂, ↓reduceDIte, Fin.ext_iff]
  · have hne : j₁ ≠ j₂ := fun h ↦ h₂ (h ▸ h₁)
    simp only [h₁, h₂, hne, ↓reduceDIte, false_and, ↓reduceIte]
  · have hne : j₁ ≠ j₂ := fun h ↦ h₁ (h ▸ h₂)
    simp only [h₁, h₂, hne, ↓reduceDIte, ↓reduceIte, false_and]
  · have heq : j₁ = j₂ := Fin.ext (by omega)
    simp only [h₂, heq, ↓reduceDIte, ↓reduceIte, true_and]

/-- Invertible Transformation 2 long-term matrix `ω ∈ GL(Fin q × Fin m, ZMod 2)` built from
`ω₁ ∈ GL(Fin (q - 1) × Fin m, ZMod 2)`. -/
def blockDiagOmegaGL {m q : ℕ} (hq : 1 ≤ q)
    (ω₁ : GL (Fin (q - 1) × Fin m) (ZMod 2)) : GL (Fin q × Fin m) (ZMod 2) where
  val := blockDiagOmega ω₁.val
  inv := blockDiagOmega ω₁.inv
  val_inv := by rw [blockDiagOmega_mul hq, ω₁.val_inv, blockDiagOmega_one hq]
  inv_val := by rw [blockDiagOmega_mul hq, ω₁.inv_val, blockDiagOmega_one hq]

/-- Underlying matrix of `blockDiagOmegaGL`. -/
theorem blockDiagOmegaGL_val {m q : ℕ} (hq : 1 ≤ q)
    (ω₁ : GL (Fin (q - 1) × Fin m) (ZMod 2)) :
    (blockDiagOmegaGL hq ω₁).val = blockDiagOmega ω₁.val := by rfl

/-- Inverse matrix of `blockDiagOmegaGL`. -/
theorem blockDiagOmegaGL_inv {m q : ℕ} (hq : 1 ≤ q)
    (ω₁ : GL (Fin (q - 1) × Fin m) (ZMod 2)) :
    (blockDiagOmegaGL hq ω₁).inv = blockDiagOmega ω₁.inv := by rfl

/-- Linearity of `lastSessionBlock` under addition. -/
theorem lastSessionBlock_add {m q : ℕ} (hq : 1 ≤ q) (A B : SessionMatrix m q) :
    lastSessionBlock hq (A + B) = lastSessionBlock hq A + lastSessionBlock hq B := by
  ext r c
  rfl

/-- Right-multiplicativity of `lastSessionBlock` by an `[m × m]` matrix. -/
theorem lastSessionBlock_mul_right {m q : ℕ} (hq : 1 ≤ q) (A : SessionMatrix m q)
    (M : SquareMatrix m) :
    lastSessionBlock hq (A * M) = lastSessionBlock hq A * M := by
  ext r c
  simp only [lastSessionBlock, extractBlock, Matrix.of_apply, Matrix.mul_apply]

/-- `lastSessionBlock` of a stacked block matrix equals its last block. -/
theorem lastSessionBlock_stackBlocks {m q : ℕ} (hq : 1 ≤ q) (blocks : Fin q → SquareMatrix m) :
    lastSessionBlock hq (stackBlocks blocks) = blocks (lastIdx hq) := by rfl

/-- Left multiplication of `stackTopBot` by `blockDiagOmega` transforms only the upper blocks. -/
theorem blockDiagOmega_mul_stackTopBot {m q : ℕ} (hq : 1 ≤ q) (A : TopMatrix m q)
    (top : TopSessionMatrix m q) (bot : SquareMatrix m) :
    blockDiagOmega A * stackTopBot top bot = stackTopBot (A * top) bot := by
  ext ⟨j, r⟩ c
  simp only [Matrix.mul_apply, Fintype.sum_prod_type]
  rw [sum_fin_eq_top_add_last hq]
  have hltLast : ¬ (q - 1 < q - 1) := Nat.lt_irrefl _
  by_cases hj : j.val < q - 1
  · have htail : ∑ k : Fin m,
        blockDiagOmega A (j, r) (lastIdx hq, k) *
          stackTopBot top bot (lastIdx hq, k) c = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      simp only [blockDiagOmega, lastIdx, Matrix.of_apply, hj, hltLast, ↓reduceDIte, zero_mul]
    rw [htail, add_zero]
    simp only [stackTopBot, Matrix.of_apply, hj, ↓reduceDIte, Matrix.mul_apply,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j' _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [blockDiagOmega, topToFull, Matrix.of_apply, hj, j'.isLt, ↓reduceDIte]
  · have hhead : ∑ j' : Fin (q - 1), ∑ k : Fin m,
        blockDiagOmega A (j, r) (topToFull hq j', k) *
          stackTopBot top bot (topToFull hq j', k) c = 0 := by
      refine Finset.sum_eq_zero fun j' _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
      simp only [blockDiagOmega, topToFull, Matrix.of_apply, hj, j'.isLt, ↓reduceDIte, ↓reduceIte,
        zero_mul]
    rw [hhead, zero_add]
    simp only [blockDiagOmega, stackTopBot, lastIdx, Matrix.of_apply, hj, hltLast, ↓reduceDIte,
      ↓reduceIte, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ]

/-- Left multiplication by `blockDiagOmega` preserves the last `[m × m]` block. -/
theorem lastSessionBlock_blockDiagOmega_mul {m q : ℕ} (hq : 1 ≤ q) (A : TopMatrix m q)
    (E : SessionMatrix m q) :
    lastSessionBlock hq (blockDiagOmega A * E) = lastSessionBlock hq E := by
  conv_lhs => rw [← stackTopBot_top_last hq E]
  rw [blockDiagOmega_mul_stackTopBot hq, lastSessionBlock_stackTopBot]

/-- Row-duplication operator mapping an `[m × m]` matrix `τ` to the `[2m × m]` block matrix
whose `j`-th block has both rows equal to row `j` of `τ` (used in `ρ₃`, `ρ₆`, and
Transformation 3). -/
def dupRows {m : ℕ} (τ : SquareMatrix m) : SubMatrix m :=
  Matrix.of fun (j, _) c ↦ τ j c

/-- Entry formula for `dupRows`. -/
@[simp]
theorem dupRows_apply {m : ℕ} (τ : SquareMatrix m) (j : Fin m) (b : Fin 2) (c : Fin m) :
    dupRows τ (j, b) c = τ j c := by rfl

/-- The difference matrix of `dupRows τ` is identically zero. -/
theorem subDiffMat_dupRows {m : ℕ} (τ : SquareMatrix m) : subDiffMat (dupRows τ) = 0 := by
  ext j c
  simp only [subDiffMat_apply, dupRows_apply, Matrix.zero_apply]
  exact zmod2_add_self (τ j c)

/-- The constant vector of `dupRows τ` is the row sum `∑ j, τ j`. -/
theorem subConst_dupRows {m : ℕ} (τ : SquareMatrix m) :
    subConst (dupRows τ) = fun c ↦ ∑ j : Fin m, τ j c := by rfl

/-- Evaluating `dupRows τ` yields the constant row sum independent of `x`. -/
theorem evalSubMatrix_dupRows {m : ℕ} (τ : SquareMatrix m) (x : Word m) :
    evalSubMatrix (dupRows τ) x = fun c ↦ ∑ j : Fin m, τ j c := by
  rw [evalSubMatrix_eq_affine, subDiffMat_dupRows, Matrix.vecMul_zero, add_zero]
  rfl

/-! ### Transformation 1 Operations (`ρ₁`–`ρ₆`, Section 3.3) -/

/-- Encode an `m`-bit word `v` as a polynomial `∑ i, v i * X ^ i` over `ZMod 2`. -/
noncomputable def vecToPoly {m : ℕ} (v : Word m) : (ZMod 2)[X] :=
  ∑ i : Fin m, Polynomial.C (v i) * Polynomial.X ^ i.val

/-- Extract the first `m` coefficients of a polynomial over `ZMod 2` as an `m`-bit word. -/
noncomputable def polyToVec (m : ℕ) (f : (ZMod 2)[X]) : Word m :=
  fun i ↦ f.coeff i.val

/-- Polynomial multiplication modulo a monic polynomial `p` on `m`-bit words (`ρ₄`). -/
noncomputable def polyMulMod {m : ℕ} (p γ : (ZMod 2)[X]) (v : Word m) : Word m :=
  polyToVec m ((vecToPoly v * γ) %ₘ p)

/-- Matrix representation of polynomial multiplication by `γ` modulo `p` on `Word m`. -/
noncomputable def polyMulMatrix (m : ℕ) (p γ : (ZMod 2)[X]) : SquareMatrix m :=
  Matrix.of fun i c ↦ ((Polynomial.X ^ i.val * γ) %ₘ p).coeff c.val

/-- Transformation `ρ₁`: swap the two rows of block `j` when mask bit `p j = 1` (Section 3.3). -/
def rho1 {m : ℕ} (p : Word m) (G : SubMatrix m) : SubMatrix m :=
  Matrix.of fun (j, b) c ↦ if p j = 0 then G (j, b) c else G (j, 1 - b) c

/-- Transformation `ρ₂`: relocate block `k` of `G` to position `π k` (matching Example 1,
Table 2). -/
def rho2 {m : ℕ} (π : Equiv.Perm (Fin m)) (G : SubMatrix m) : SubMatrix m :=
  Matrix.of fun (j, b) c ↦ G (π.symm j, b) c

/-- Transformation `ρ₃`: add row `j` of `v` to both rows of block `j` (Section 3.3). -/
def rho3 {m : ℕ} (v : SquareMatrix m) (G : SubMatrix m) : SubMatrix m :=
  G + dupRows v

/-- Transformation `ρ₄`: multiply each row of `G` by polynomial `γ` modulo `p` in `𝔽₂[X]/(p)`
(Section 3.3). -/
noncomputable def rho4 {m : ℕ} (p γ : (ZMod 2)[X]) (G : SubMatrix m) : SubMatrix m :=
  Matrix.of fun r c ↦ polyMulMod p γ (G r) c

/-- Transformation `ρ₅`: right-multiply every row of `G` by an `[m × m]` matrix `φ`
(Section 3.3). -/
def rho5 {m : ℕ} (φ : SquareMatrix m) (G : SubMatrix m) : SubMatrix m :=
  G * φ

/-- Transformation `ρ₆`: add row `j` of `τ` to both rows of block `j` (Section 3.3). -/
def rho6 {m : ℕ} (τ : SquareMatrix m) (G : SubMatrix m) : SubMatrix m :=
  G + dupRows τ

/-- Steps `ρ₁` through `ρ₅` of Transformation 1 (used to construct `R_{i1}` in
Transformation 3, line 351). -/
noncomputable def transform1Step1to5 {m : ℕ} (p : Word m) (π : Equiv.Perm (Fin m))
    (v : SquareMatrix m) (modPoly γ : (ZMod 2)[X]) (φ : SquareMatrix m)
    (G : SubMatrix m) : SubMatrix m :=
  rho5 φ (rho4 modPoly γ (rho3 v (rho2 π (rho1 p G))))

/-- Full Transformation 1 (`ρ₁`–`ρ₆`, Section 3.3): transforms a simple group factorization `g₁`
into a masked factorization `g₇`. -/
noncomputable def transform1 {m : ℕ} (p : Word m) (π : Equiv.Perm (Fin m))
    (v : SquareMatrix m) (modPoly γ : (ZMod 2)[X]) (φ τ : SquareMatrix m)
    (G : SubMatrix m) : SubMatrix m :=
  rho6 τ (transform1Step1to5 p π v modPoly γ φ G)

private lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → (ZMod 2)[X]) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, Polynomial.coeff_zero]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha, Polynomial.coeff_add, ih]

private lemma sum_modByMonic_aux {ι : Type*} (s : Finset ι) (f : ι → (ZMod 2)[X])
    (p : (ZMod 2)[X]) :
    (∑ i ∈ s, f i) %ₘ p = ∑ i ∈ s, (f i %ₘ p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, Polynomial.zero_modByMonic]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha, Polynomial.add_modByMonic, ih]

/-- Coefficient extraction of `vecToPoly`. -/
theorem vecToPoly_coeff {m : ℕ} (v : Word m) (k : ℕ) :
    (vecToPoly v).coeff k = if h : k < m then v ⟨k, h⟩ else 0 := by
  rw [vecToPoly, coeff_finset_sum]
  by_cases h : k < m
  · simp only [h, ↓reduceDIte]
    rw [Finset.sum_eq_single ⟨k, h⟩]
    · simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one]
    · intro i _ hi
      have hne : k ≠ i.val := fun heq ↦ hi (Fin.ext heq.symm)
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne, ↓reduceIte, mul_zero]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · simp only [h, ↓reduceDIte]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hne : k ≠ i.val := by omega
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne, ↓reduceIte, mul_zero]

/-- `polyToVec` extracts coefficients of a polynomial. -/
theorem polyToVec_apply (m : ℕ) (f : (ZMod 2)[X]) (i : Fin m) :
    polyToVec m f i = f.coeff i.val := by rfl

/-- `polyToVec` is a left inverse to `vecToPoly`. -/
theorem polyToVec_vecToPoly {m : ℕ} (v : Word m) :
    polyToVec m (vecToPoly v) = v := by
  funext i
  rw [polyToVec_apply, vecToPoly_coeff]
  simp only [i.isLt, ↓reduceDIte]

/-- `vecToPoly` is a left inverse to `polyToVec` for polynomials of `natDegree < m`
(or `f = 0`). -/
theorem vecToPoly_polyToVec {m : ℕ} {f : (ZMod 2)[X]} (hf : ∀ k, m ≤ k → f.coeff k = 0) :
    vecToPoly (polyToVec m f) = f := by
  ext k
  rw [vecToPoly_coeff]
  split_ifs with h
  · rfl
  · exact (hf k (by omega)).symm

/-- Equation characterization of `polyMulMod`. -/
theorem polyMulMod_eq {m : ℕ} (p γ : (ZMod 2)[X]) (v : Word m) :
    polyMulMod p γ v = polyToVec m ((vecToPoly v * γ) %ₘ p) := by rfl

/-- Entry formula for `polyMulMatrix`. -/
theorem polyMulMatrix_apply (m : ℕ) (p γ : (ZMod 2)[X]) (i c : Fin m) :
    polyMulMatrix m p γ i c = ((Polynomial.X ^ i.val * γ) %ₘ p).coeff c.val := by rfl

/-- `polyMulMod p γ` acts as right vector-matrix multiplication by `polyMulMatrix m p γ`. -/
theorem polyMulMod_eq_vecMul {m : ℕ} (p γ : (ZMod 2)[X]) (v : Word m) :
    polyMulMod p γ v = v ᵥ* polyMulMatrix m p γ := by
  funext c
  simp only [polyMulMod, polyToVec, Matrix.vecMul, dotProduct, polyMulMatrix, Matrix.of_apply]
  have hsum : vecToPoly v * γ = ∑ i : Fin m, Polynomial.C (v i) * (Polynomial.X ^ i.val * γ) := by
    rw [vecToPoly, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hsum]
  have hmod : (∑ i : Fin m, Polynomial.C (v i) * (Polynomial.X ^ i.val * γ)) %ₘ p =
      ∑ i : Fin m, Polynomial.C (v i) * ((Polynomial.X ^ i.val * γ) %ₘ p) := by
    rw [sum_modByMonic_aux]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hv : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    rcases hv (v i) with h0 | h1
    · simp only [h0, map_zero, zero_mul, Polynomial.zero_modByMonic]
    · simp only [h1, map_one, one_mul]
  rw [hmod, coeff_finset_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.coeff_C_mul]

/-- Entry formula for `rho1`. -/
theorem rho1_apply {m : ℕ} (p : Word m) (G : SubMatrix m) (j : Fin m) (b : Fin 2) (c : Fin m) :
    rho1 p G (j, b) c = if p j = 0 then G (j, b) c else G (j, 1 - b) c := by rfl

/-- Entry formula for `rho2`. -/
theorem rho2_apply {m : ℕ} (π : Equiv.Perm (Fin m)) (G : SubMatrix m)
    (j : Fin m) (b : Fin 2) (c : Fin m) :
    rho2 π G (j, b) c = G (π.symm j, b) c := by rfl

/-- `rho3 v G` adds `dupRows v` to `G`. -/
theorem rho3_eq_add {m : ℕ} (v : SquareMatrix m) (G : SubMatrix m) :
    rho3 v G = G + dupRows v := by rfl

/-- `rho4 p γ G` equals right matrix multiplication `G * polyMulMatrix m p γ`. -/
theorem rho4_eq_mul {m : ℕ} (p γ : (ZMod 2)[X]) (G : SubMatrix m) :
    rho4 p γ G = G * polyMulMatrix m p γ := by
  ext r c
  simp only [rho4, Matrix.of_apply, polyMulMod_eq_vecMul, Matrix.vecMul, dotProduct,
    Matrix.mul_apply]

/-- `rho5 φ G` equals right matrix multiplication `G * φ`. -/
theorem rho5_eq_mul {m : ℕ} (φ : SquareMatrix m) (G : SubMatrix m) :
    rho5 φ G = G * φ := by rfl

/-- `rho6 τ G` adds `dupRows τ` to `G`. -/
theorem rho6_eq_add {m : ℕ} (τ : SquareMatrix m) (G : SubMatrix m) :
    rho6 τ G = G + dupRows τ := by rfl

/-- Composition formula for `transform1Step1to5`. -/
theorem transform1Step1to5_eq {m : ℕ} (p : Word m) (π : Equiv.Perm (Fin m))
    (v : SquareMatrix m) (modPoly γ : (ZMod 2)[X]) (φ : SquareMatrix m) (G : SubMatrix m) :
    transform1Step1to5 p π v modPoly γ φ G =
      rho5 φ (rho4 modPoly γ (rho3 v (rho2 π (rho1 p G)))) := by rfl

/-- Composition formula for `transform1`. -/
theorem transform1_eq {m : ℕ} (p : Word m) (π : Equiv.Perm (Fin m))
    (v : SquareMatrix m) (modPoly γ : (ZMod 2)[X]) (φ τ : SquareMatrix m) (G : SubMatrix m) :
    transform1 p π v modPoly γ φ τ G =
      rho6 τ (transform1Step1to5 p π v modPoly γ φ G) := by rfl

/-! ### Transformations 3 and 4: Private Shares, Public Key, and Session Keys (Section 4) -/

/-- Private key parameters of LINEture produced by Transformations 2 and 3 (Section 4). -/
@[ext]
structure SecretParams (m l q : ℕ) (hq : 2 ≤ q) where
  /-- Invertible upper block `ω₁ ∈ GL_{m(q-1)}(𝔽₂)` in Transformation 2. -/
  omega1 : GL (Fin (q - 1) × Fin m) (ZMod 2)
  /-- Base substitutions `R_{i1}` (`i ∈ Fin l`) constructed via `ρ₁`–`ρ₅`. -/
  baseSub : Fin l → SubMatrix m
  /-- Bijectivity certificate for each base substitution `R_{i1}`. -/
  baseSub_bijective : ∀ i : Fin l, IsUnit (subDiffMat (baseSub i))
  /-- Additive masking matrices `τᵢ` (`i ∈ Fin l`). -/
  tau : Fin l → SquareMatrix m
  /-- Random secret `[2m × m]` matrices `R_{ij}` (`j = 2, ..., q - 1`). -/
  randShare : Fin l → Fin (q - 2) → SubMatrix m
  /-- Random `[m × m]` parameterization matrices `δ_j` (`j = 2, ..., q - 1`). -/
  delta : Fin (q - 2) → SquareMatrix m
  /-- Random `[m × m]` parameterization matrices `λ_j` (`j = 2, ..., q - 1`). -/
  lam : Fin (q - 2) → SquareMatrix m
  /-- Non-singular `[m × m]` parameterization matrices `γ_j` (`j = 2, ..., q - 1`). -/
  gamma : Fin (q - 2) → GL (Fin m) (ZMod 2)

namespace SecretParams

/-- Long-term invertible block-diagonal matrix `ω = diag(ω₁, Iₘ)` (Transformation 2). -/
def omega {m l q : ℕ} {hq : 2 ≤ q} (sk : SecretParams m l q hq) :
    GL (Fin q × Fin m) (ZMod 2) :=
  blockDiagOmegaGL (by omega) sk.omega1

/-- The `j`-th `[2m × m]` block `β_{ij}` in Transformation 3 (Section 4). -/
def betaBlock {m l q : ℕ} {hq : 2 ≤ q} (sk : SecretParams m l q hq)
    (i : Fin l) (j : Fin q) : SubMatrix m :=
  if h0 : j.val = 0 then
    sk.baseSub i + dupRows (sk.tau i) + ∑ k : Fin (q - 2), sk.randShare i k * sk.delta k
  else if h : j.val < q - 1 then
    sk.randShare i ⟨j.val - 1, by omega⟩ * (sk.gamma ⟨j.val - 1, by omega⟩).val
  else
    ∑ k : Fin (q - 2), sk.randShare i k * sk.lam k

/-- Private share matrix `βᵢ = β_{i1} ‖ ⋯ ‖ β_{iq}` (Eq. (3) and Transformation 3). -/
def beta {m l q : ℕ} {hq : 2 ≤ q} (sk : SecretParams m l q hq) (i : Fin l) : ShareMatrix m q :=
  concatShares (sk.betaBlock i)

/-- Public key share `Bᵢ = βᵢ ω` (Eq. (7) and Table 1). -/
def publicKey {m l q : ℕ} {hq : 2 ≤ q} (sk : SecretParams m l q hq) :
    Fin l → ShareMatrix m q :=
  fun i ↦ sk.beta i * sk.omega.val

/-- Block `0` (`β_{i1}`) formula of `betaBlock`. -/
theorem betaBlock_first {m l q : ℕ} {hq : 2 ≤ q} (sk : SecretParams m l q hq) (i : Fin l) :
    sk.betaBlock i (firstIdx hq) =
      sk.baseSub i + dupRows (sk.tau i) + ∑ k : Fin (q - 2), sk.randShare i k * sk.delta k :=
  (by simp only [betaBlock, firstIdx, ↓reduceDIte] : sk.betaBlock i (firstIdx hq) = _)

/-- Middle block (`β_{ij}`, `j = 2, ..., q - 1`) formula of `betaBlock`. -/
theorem betaBlock_mid {m l q : ℕ} {hq : 2 ≤ q} (sk : SecretParams m l q hq)
    (i : Fin l) (k : Fin (q - 2)) :
    sk.betaBlock i (midToFull hq k) = sk.randShare i k * (sk.gamma k).val := by
  have hne : k.val + 1 ≠ 0 := Nat.succ_ne_zero _
  have hlt : k.val + 1 < q - 1 := by omega
  change SecretParams.betaBlock sk i (midToFull hq k) = _
  simp only [betaBlock, midToFull, hne, hlt, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta]

/-- Last block (`β_{iq}`) formula of `betaBlock`. -/
theorem betaBlock_last {m l q : ℕ} {hq : 2 ≤ q} (sk : SecretParams m l q hq) (i : Fin l) :
    sk.betaBlock i (lastIdx (by omega)) =
      ∑ k : Fin (q - 2), sk.randShare i k * sk.lam k := by
  have hne : q - 1 ≠ 0 := by omega
  have hlt : ¬ (q - 1 < q - 1) := Nat.lt_irrefl _
  change SecretParams.betaBlock sk i (lastIdx (by omega)) = _
  simp only [betaBlock, lastIdx, hne, hlt, ↓reduceDIte]

/-- Repaired Transformation 4 session-key blocks `ϖ_j`:
`ϖ₁` at block `0`, `γ_j⁻¹ (λ_j ϖ_q + δ_j ϖ₁)` at middle blocks, and `ϖ_q` at block `q - 1`. -/
def buildSessionBlocks {m l q : ℕ} {hq : 2 ≤ q} (sk : SecretParams m l q hq)
    (ϖ₁ ϖ_q : SquareMatrix m) (j : Fin q) : SquareMatrix m :=
  if h0 : j.val = 0 then
    ϖ₁
  else if h : j.val < q - 1 then
    (sk.gamma ⟨j.val - 1, by omega⟩).inv *
      (sk.lam ⟨j.val - 1, by omega⟩ * ϖ_q + sk.delta ⟨j.val - 1, by omega⟩ * ϖ₁)
  else
    ϖ_q

/-- Repaired Transformation 4 stacked session matrix `E^{blkT}(h, h_id)`. -/
def buildSession {m l q : ℕ} {hq : 2 ≤ q} (sk : SecretParams m l q hq)
    (ϖ₁ ϖ_q : SquareMatrix m) : SessionMatrix m q :=
  stackBlocks (sk.buildSessionBlocks ϖ₁ ϖ_q)

/-- Block `0` (`ϖ₁`) of `buildSessionBlocks`. -/
theorem buildSessionBlocks_first {m l q : ℕ} {hq : 2 ≤ q} (sk : SecretParams m l q hq)
    (ϖ₁ ϖ_q : SquareMatrix m) :
    sk.buildSessionBlocks ϖ₁ ϖ_q (firstIdx hq) = ϖ₁ :=
  (by simp only [buildSessionBlocks, firstIdx, ↓reduceDIte] :
    sk.buildSessionBlocks ϖ₁ ϖ_q (firstIdx hq) = _)

/-- Middle block (`ϖ_j`) of `buildSessionBlocks`. -/
theorem buildSessionBlocks_mid {m l q : ℕ} {hq : 2 ≤ q} (sk : SecretParams m l q hq)
    (ϖ₁ ϖ_q : SquareMatrix m) (k : Fin (q - 2)) :
    sk.buildSessionBlocks ϖ₁ ϖ_q (midToFull hq k) =
      (sk.gamma k).inv * (sk.lam k * ϖ_q + sk.delta k * ϖ₁) := by
  have hne : k.val + 1 ≠ 0 := Nat.succ_ne_zero _
  have hlt : k.val + 1 < q - 1 := by omega
  change SecretParams.buildSessionBlocks sk ϖ₁ ϖ_q (midToFull hq k) = _
  simp only [buildSessionBlocks, midToFull, hne, hlt, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta]

/-- Last block (`ϖ_q`) of `buildSessionBlocks`. -/
theorem buildSessionBlocks_last {m l q : ℕ} {hq : 2 ≤ q} (sk : SecretParams m l q hq)
    (ϖ₁ ϖ_q : SquareMatrix m) :
    sk.buildSessionBlocks ϖ₁ ϖ_q (lastIdx (by omega)) = ϖ_q := by
  have hne : q - 1 ≠ 0 := by omega
  have hlt : ¬ (q - 1 < q - 1) := Nat.lt_irrefl _
  change SecretParams.buildSessionBlocks sk ϖ₁ ϖ_q (lastIdx (by omega)) = _
  simp only [buildSessionBlocks, lastIdx, hne, hlt, ↓reduceDIte]

/-- Literal Transformation 4 / Eq. (22) session-key blocks as printed in the source paper:
`ϖ_j = (γ_j ϖ_q + δ_j ϖ₁) λ_j⁻¹`. -/
noncomputable def buildSessionBlocksLiteral {m l q : ℕ} {hq : 2 ≤ q}
    (sk : SecretParams m l q hq) (ϖ₁ ϖ_q : SquareMatrix m) (j : Fin q) : SquareMatrix m :=
  if h0 : j.val = 0 then
    ϖ₁
  else if h : j.val < q - 1 then
    ((sk.gamma ⟨j.val - 1, by omega⟩).val * ϖ_q + sk.delta ⟨j.val - 1, by omega⟩ * ϖ₁) *
      (sk.lam ⟨j.val - 1, by omega⟩)⁻¹
  else
    ϖ_q

/-- Literal Transformation 4 stacked session matrix as printed in the source paper. -/
noncomputable def buildSessionLiteral {m l q : ℕ} {hq : 2 ≤ q} (sk : SecretParams m l q hq)
    (ϖ₁ ϖ_q : SquareMatrix m) : SessionMatrix m q :=
  stackBlocks (sk.buildSessionBlocksLiteral ϖ₁ ϖ_q)

/-- Public session key `ψ = ω⁻¹ E^{blkT}` (Eq. (9) and Table 1). -/
def sessionKey {m l q : ℕ} {hq : 2 ≤ q} (sk : SecretParams m l q hq)
    (ϖ₁ ϖ_q : SquareMatrix m) : SessionMatrix m q :=
  sk.omega.inv * sk.buildSession ϖ₁ ϖ_q

/-- Shared secret substitution `Sᵢ = (R_{i1} + dupRows τᵢ) ϖ₁` (Eq. (21)). -/
def sharedSecret {m l q : ℕ} {hq : 2 ≤ q} (sk : SecretParams m l q hq)
    (ϖ₁ : SquareMatrix m) (i : Fin l) : SubMatrix m :=
  (sk.baseSub i + dupRows (sk.tau i)) * ϖ₁

/-- Underlying matrix of `sk.omega`. -/
theorem omega_val {m l q : ℕ} {hq : 2 ≤ q} (sk : SecretParams m l q hq) :
    sk.omega.val = blockDiagOmega sk.omega1.val := by rfl

/-- Inverse matrix of `sk.omega`. -/
theorem omega_inv {m l q : ℕ} {hq : 2 ≤ q} (sk : SecretParams m l q hq) :
    sk.omega.inv = blockDiagOmega sk.omega1.inv := by rfl

/-- `sk.beta i` equals `concatShares (sk.betaBlock i)`. -/
theorem beta_eq_concatShares {m l q : ℕ} {hq : 2 ≤ q} (sk : SecretParams m l q hq) (i : Fin l) :
    sk.beta i = concatShares (sk.betaBlock i) := by rfl

/-- `sk.publicKey i` equals `sk.beta i * sk.omega.val`. -/
theorem publicKey_apply {m l q : ℕ} {hq : 2 ≤ q} (sk : SecretParams m l q hq) (i : Fin l) :
    sk.publicKey i = sk.beta i * sk.omega.val := by rfl

/-- `sk.buildSession ϖ₁ ϖ_q` equals `stackBlocks (sk.buildSessionBlocks ϖ₁ ϖ_q)`. -/
theorem buildSession_eq_stackBlocks {m l q : ℕ} {hq : 2 ≤ q} (sk : SecretParams m l q hq)
    (ϖ₁ ϖ_q : SquareMatrix m) :
    sk.buildSession ϖ₁ ϖ_q = stackBlocks (sk.buildSessionBlocks ϖ₁ ϖ_q) := by rfl

/-- `sk.buildSessionLiteral ϖ₁ ϖ_q` equals `stackBlocks (sk.buildSessionBlocksLiteral ϖ₁ ϖ_q)`. -/
theorem buildSessionLiteral_eq_stackBlocks {m l q : ℕ} {hq : 2 ≤ q} (sk : SecretParams m l q hq)
    (ϖ₁ ϖ_q : SquareMatrix m) :
    sk.buildSessionLiteral ϖ₁ ϖ_q = stackBlocks (sk.buildSessionBlocksLiteral ϖ₁ ϖ_q) := by rfl

/-- Block `0` (`ϖ₁`) of `buildSessionBlocksLiteral`. -/
theorem buildSessionBlocksLiteral_first {m l q : ℕ} {hq : 2 ≤ q} (sk : SecretParams m l q hq)
    (ϖ₁ ϖ_q : SquareMatrix m) :
    sk.buildSessionBlocksLiteral ϖ₁ ϖ_q (firstIdx hq) = ϖ₁ :=
  (by simp only [buildSessionBlocksLiteral, firstIdx, ↓reduceDIte] :
    sk.buildSessionBlocksLiteral ϖ₁ ϖ_q (firstIdx hq) = _)

/-- Middle block (`ϖ_j`) of `buildSessionBlocksLiteral`. -/
theorem buildSessionBlocksLiteral_mid {m l q : ℕ} {hq : 2 ≤ q} (sk : SecretParams m l q hq)
    (ϖ₁ ϖ_q : SquareMatrix m) (k : Fin (q - 2)) :
    sk.buildSessionBlocksLiteral ϖ₁ ϖ_q (midToFull hq k) =
      ((sk.gamma k).val * ϖ_q + sk.delta k * ϖ₁) * (sk.lam k)⁻¹ := by
  have hne : k.val + 1 ≠ 0 := Nat.succ_ne_zero _
  have hlt : k.val + 1 < q - 1 := by omega
  change SecretParams.buildSessionBlocksLiteral sk ϖ₁ ϖ_q (midToFull hq k) = _
  simp only [buildSessionBlocksLiteral, midToFull, hne, hlt, ↓reduceDIte,
    Nat.add_sub_cancel, Fin.eta]

/-- Last block (`ϖ_q`) of `buildSessionBlocksLiteral`. -/
theorem buildSessionBlocksLiteral_last {m l q : ℕ} {hq : 2 ≤ q} (sk : SecretParams m l q hq)
    (ϖ₁ ϖ_q : SquareMatrix m) :
    sk.buildSessionBlocksLiteral ϖ₁ ϖ_q (lastIdx (by omega)) = ϖ_q := by
  have hne : q - 1 ≠ 0 := by omega
  have hlt : ¬ (q - 1 < q - 1) := Nat.lt_irrefl _
  change SecretParams.buildSessionBlocksLiteral sk ϖ₁ ϖ_q (lastIdx (by omega)) = _
  simp only [buildSessionBlocksLiteral, lastIdx, hne, hlt, ↓reduceDIte]

/-- Expansion of `sk.sessionKey`. -/
theorem sessionKey_eq {m l q : ℕ} {hq : 2 ≤ q} (sk : SecretParams m l q hq)
    (ϖ₁ ϖ_q : SquareMatrix m) :
    sk.sessionKey ϖ₁ ϖ_q = sk.omega.inv * sk.buildSession ϖ₁ ϖ_q := by rfl

/-- Expansion of `sk.sharedSecret`. -/
theorem sharedSecret_eq {m l q : ℕ} {hq : 2 ≤ q} (sk : SecretParams m l q hq)
    (ϖ₁ : SquareMatrix m) (i : Fin l) :
    sk.sharedSecret ϖ₁ i = (sk.baseSub i + dupRows (sk.tau i)) * ϖ₁ := by rfl

end SecretParams

/-! ### Signature Carrier and Verification Predicates (Table 1 and Section 5) -/

/-- A LINEture signature `sig = (x, ψ₁, ..., ψ_t, r₁, ..., r_t)` with `t` session keys
(Table 1 and Section 5). -/
@[ext]
structure Signature (m l q t : ℕ) (Nonce : Type*) where
  /-- Vector `x = (x₁, ..., x_l)` of `l` inverse-substitution words. -/
  x : Fin l → Word m
  /-- Session key matrices `ψ₁, ..., ψ_t` of dimension `[mq × m]`. -/
  psi : Fin t → SessionMatrix m q
  /-- Random nonces `r₁, ..., r_t` bound to the message via the hash function. -/
  nonce : Fin t → Nonce

/-- Standard Table 1 verification predicate: each session key's last block matches its
message-hash block `ϖ_q(h_v)`, and `Bᵢ(xᵢ) ψ_v = yᵢ` for all `v ∈ Fin t`, `i ∈ Fin l`. -/
def verifySignature {m l q t : ℕ} {Nonce : Type*} (hq : 1 ≤ q)
    (B : Fin l → ShareMatrix m q) (msgHash : Fin l → Word m)
    (sessionHash : Fin t → SquareMatrix m) (sig : Signature m l q t Nonce) : Prop :=
  (∀ v : Fin t, lastSessionBlock hq (sig.psi v) = sessionHash v) ∧
  (∀ v : Fin t, ∀ i : Fin l, evalSubMatrix (B i) (sig.x i) ᵥ* sig.psi v = msgHash i)

/-- Strengthened Section 5 verification predicate (line 426): in addition to Table 1 checks,
all session keys yield the identical shared-secret matrix `Bᵢ ψ_{v₁} = Bᵢ ψ_{v₂}`. -/
def verifySignatureStrong {m l q t : ℕ} {Nonce : Type*} (hq : 1 ≤ q)
    (B : Fin l → ShareMatrix m q) (msgHash : Fin l → Word m)
    (sessionHash : Fin t → SquareMatrix m) (sig : Signature m l q t Nonce) : Prop :=
  verifySignature hq B msgHash sessionHash sig ∧
  (∀ v₁ v₂ : Fin t, ∀ i : Fin l, B i * sig.psi v₁ = B i * sig.psi v₂)

/-- Boolean decision procedure for `verifySignature`. -/
def verifySignatureBool {m l q t : ℕ} {Nonce : Type*} (hq : 1 ≤ q)
    (B : Fin l → ShareMatrix m q) (msgHash : Fin l → Word m)
    (sessionHash : Fin t → SquareMatrix m) (sig : Signature m l q t Nonce) : Bool :=
  decide (∀ v : Fin t, lastSessionBlock hq (sig.psi v) = sessionHash v) &&
  decide (∀ v : Fin t, ∀ i : Fin l, evalSubMatrix (B i) (sig.x i) ᵥ* sig.psi v = msgHash i)

/-- Boolean decision procedure for `verifySignatureStrong`. -/
def verifySignatureStrongBool {m l q t : ℕ} {Nonce : Type*} (hq : 1 ≤ q)
    (B : Fin l → ShareMatrix m q) (msgHash : Fin l → Word m)
    (sessionHash : Fin t → SquareMatrix m) (sig : Signature m l q t Nonce) : Bool :=
  verifySignatureBool hq B msgHash sessionHash sig &&
  decide (∀ v₁ v₂ : Fin t, ∀ i : Fin l, B i * sig.psi v₁ = B i * sig.psi v₂)

/-- `verifySignatureBool` reflects `verifySignature`. -/
theorem verifySignatureBool_eq_true_iff {m l q t : ℕ} {Nonce : Type*} (hq : 1 ≤ q)
    (B : Fin l → ShareMatrix m q) (msgHash : Fin l → Word m)
    (sessionHash : Fin t → SquareMatrix m) (sig : Signature m l q t Nonce) :
    verifySignatureBool hq B msgHash sessionHash sig = true ↔
      verifySignature hq B msgHash sessionHash sig :=
  (by
    simp only [verifySignatureBool, verifySignature, Bool.and_eq_true, decide_eq_true_eq] :
    verifySignatureBool hq B msgHash sessionHash sig = true ↔
      verifySignature hq B msgHash sessionHash sig)

/-- `verifySignatureStrongBool` reflects `verifySignatureStrong`. -/
theorem verifySignatureStrongBool_eq_true_iff {m l q t : ℕ} {Nonce : Type*} (hq : 1 ≤ q)
    (B : Fin l → ShareMatrix m q) (msgHash : Fin l → Word m)
    (sessionHash : Fin t → SquareMatrix m) (sig : Signature m l q t Nonce) :
    verifySignatureStrongBool hq B msgHash sessionHash sig = true ↔
      verifySignatureStrong hq B msgHash sessionHash sig := by
  simp only [verifySignatureStrongBool, verifySignatureStrong, Bool.and_eq_true,
    verifySignatureBool_eq_true_iff hq B msgHash sessionHash sig, decide_eq_true_eq]

/-- Unfolding characterization of `verifySignature`. -/
theorem verifySignature_iff {m l q t : ℕ} {Nonce : Type*} (hq : 1 ≤ q)
    (B : Fin l → ShareMatrix m q) (msgHash : Fin l → Word m)
    (sessionHash : Fin t → SquareMatrix m) (sig : Signature m l q t Nonce) :
    verifySignature hq B msgHash sessionHash sig ↔
      (∀ v : Fin t, lastSessionBlock hq (sig.psi v) = sessionHash v) ∧
      (∀ v : Fin t, ∀ i : Fin l, evalSubMatrix (B i) (sig.x i) ᵥ* sig.psi v = msgHash i)
    := by rfl

/-- Unfolding characterization of `verifySignatureStrong`. -/
theorem verifySignatureStrong_iff {m l q t : ℕ} {Nonce : Type*} (hq : 1 ≤ q)
    (B : Fin l → ShareMatrix m q) (msgHash : Fin l → Word m)
    (sessionHash : Fin t → SquareMatrix m) (sig : Signature m l q t Nonce) :
    verifySignatureStrong hq B msgHash sessionHash sig ↔
      verifySignature hq B msgHash sessionHash sig ∧
      (∀ v₁ v₂ : Fin t, ∀ i : Fin l, B i * sig.psi v₁ = B i * sig.psi v₂)
    := by rfl

end Papers.arxiv_2601_07071
