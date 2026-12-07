module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avijit Mandal, Noah Shutty, Henry D.
   Pfister, Stephen P. Jordan, "Affine Filtering Measurements and Their Applications to Quantum
   Decoding", arXiv:2606.07852 (v1), https://arxiv.org/abs/2606.07852. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.InformationTheory.QuantumEntropy.Multipartite
public import PaperLib.InformationTheory.UnitaryDesign.WeylHeisenberg
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import TauCeti.InformationTheory.Coding.Basic

/-!
# Weyl–Heisenberg Qudit Operators, Quantum Fourier Transform, and Codeword States

This module formalizes Section 2.1 and the canonical codeword state family from Section 3 of
arXiv:2606.07852v2 over `ZMod q` and `I → ZMod q`:

1. Bridge between `WeylHeisenberg.rootOfUnity` and `ZMod.stdAddChar`, plus single-qudit operators
   `quditX a = Matrix.weylHeisenberg a 0`, `quditZ a = Matrix.weylHeisenberg 0 a`, and `quditQFT`.
2. Multi-qudit tensor-product operators `multiQuditX`, `multiQuditZ`, and `multiQuditQFT` defined
   via `Matrix.piKronecker`, with group laws, unitarity, QFT conjugation, and product-state action.
3. Rank-one projectors `pureStateProjector`, canonical codeword states `codewordState ψ c`, and the
   translation-invariant Gram matrix `codewordGram C ψ := Matrix.gram ℂ ...` with its Fourier
   expansion.

## Main declarations

- `Papers.arxiv_2606_07852.quditBasisVec`, `quditX`, `quditZ`, `quditQFT`
- `Papers.arxiv_2606_07852.multiQuditBasisVec`, `multiQuditX`, `multiQuditZ`, `multiQuditQFT`
- `Papers.arxiv_2606_07852.pureStateProjector`, `codewordState`, `codewordGram`
- `Papers.arxiv_2606_07852.inner_codewordState_eq_sum`
- `Papers.arxiv_2606_07852.posDef_codewordGram_iff_linearIndependent`

## Source correspondence

`main.tex`:
- Section 2.1 (lines 539–556): `quditX`, `quditZ`, `quditQFT`, `multiQuditX`, `multiQuditZ`,
  `multiQuditQFT`, `multiQuditQFT_mul_multiQuditX_mul_conjTranspose`,
  `multiQuditQFT_conjTranspose_mul_multiQuditX_mul`.
- Section 3 preamble (`\label{def: quantum state}`, lines 635–648): `codewordState`,
  `inner_codewordState_eq_sum`, `codewordGram`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_07852

noncomputable section

open Matrix
open scoped ComplexOrder Matrix

/-! ### Roots of unity and single-qudit Weyl–Heisenberg operators -/

section SingleQudit

variable {q : ℕ}

/-- The `j`-th computational basis state `|j⟩` of a single `q`-dimensional qudit. -/
def quditBasisVec (j : ZMod q) : ZMod q → ℂ := Pi.single j 1

theorem quditBasisVec_def (j : ZMod q) : quditBasisVec j = Pi.single j (1 : ℂ) := by rfl

@[simp, grind =]
theorem quditBasisVec_apply (j k : ZMod q) :
    quditBasisVec j k = if k = j then 1 else 0 :=
  Pi.single_apply j (1 : ℂ) k

/-- The single-qudit quantum Fourier transform `QFT` sending `|j⟩` to `q^{-1/2} ∑_k ω^{jk} |k⟩`. -/
def quditQFT : Matrix (ZMod q) (ZMod q) ℂ :=
  Matrix.of fun k j ↦ ((Real.sqrt q : ℂ))⁻¹ * WeylHeisenberg.rootOfUnity (j * k)

theorem quditQFT_def :
    (quditQFT : Matrix (ZMod q) (ZMod q) ℂ) =
      Matrix.of fun k j ↦ ((Real.sqrt q : ℂ))⁻¹ * WeylHeisenberg.rootOfUnity (j * k) := by rfl

@[simp, grind =]
theorem quditQFT_apply (k j : ZMod q) :
    quditQFT k j = ((Real.sqrt q : ℂ))⁻¹ * WeylHeisenberg.rootOfUnity (j * k) := by rfl

variable [NeZero q]

@[simp, grind =]
theorem quditQFT_mulVec_quditBasisVec (j : ZMod q) :
    quditQFT *ᵥ quditBasisVec j =
      fun k ↦ ((Real.sqrt q : ℂ))⁻¹ * WeylHeisenberg.rootOfUnity (j * k) := by
  ext k; simp [mulVec, dotProduct, quditBasisVec_apply]

/-- `WeylHeisenberg.rootOfUnity` agrees with Mathlib's canonical `ZMod.stdAddChar`. -/
theorem rootOfUnity_eq_stdAddChar (a : ZMod q) :
    WeylHeisenberg.rootOfUnity a = ZMod.stdAddChar a := by
  rw [WeylHeisenberg.rootOfUnity_def, ZMod.stdAddChar_apply, ZMod.toCircle_apply]

/-- Orthogonality sum of `WeylHeisenberg.rootOfUnity (x * b)` over `x : ZMod q`. -/
theorem sum_rootOfUnity_mul (b : ZMod q) :
    ∑ x : ZMod q, WeylHeisenberg.rootOfUnity (x * b) = if b = 0 then (q : ℂ) else 0 := by
  simp_rw [rootOfUnity_eq_stdAddChar]
  rw [AddChar.sum_mulShift (R' := ℂ) b (ZMod.isPrimitive_stdAddChar q), ZMod.card q]
  split_ifs <;> simp

private lemma inv_sqrt_mul_inv_sqrt_mul_cast :
    ((Real.sqrt q : ℂ))⁻¹ * ((Real.sqrt q : ℂ))⁻¹ * (q : ℂ) = 1 := by
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hsq : (Real.sqrt q : ℂ) * (Real.sqrt q : ℂ) = (q : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg q)
  rw [← mul_inv, hsq, inv_mul_cancel₀ hq]

/-- The single-qudit generalized Pauli shift operator `X^a = weylHeisenberg a 0`. -/
def quditX (a : ZMod q) : Matrix (ZMod q) (ZMod q) ℂ :=
  Matrix.weylHeisenberg a 0

theorem quditX_def (a : ZMod q) :
    quditX a = Matrix.weylHeisenberg a 0 := by rfl

@[simp, grind =]
theorem quditX_apply (a k j : ZMod q) :
    quditX a k j = if k = j + a then 1 else 0 := by
  rw [quditX_def, Matrix.weylHeisenberg_apply, zero_mul, WeylHeisenberg.rootOfUnity_zero]

@[simp, grind =]
theorem quditX_zero : quditX (0 : ZMod q) = 1 := by
  rw [quditX_def, Matrix.weylHeisenberg_zero_zero]

@[simp, grind =]
theorem quditX_conjTranspose (a : ZMod q) : (quditX a)ᴴ = quditX (-a) := by
  rw [quditX_def, Matrix.weylHeisenberg_conjTranspose, mul_zero,
    WeylHeisenberg.rootOfUnity_zero, one_smul, neg_zero, quditX_def]

@[simp, grind =]
theorem quditX_mulVec (a : ZMod q) (ψ : ZMod q → ℂ) (k : ZMod q) :
    (quditX a *ᵥ ψ) k = ψ (k - a) := by
  simp only [mulVec, dotProduct, quditX_apply, ite_mul, one_mul, zero_mul]
  have hiff : ∀ j : ZMod q, (k = j + a) ↔ (j = k - a) := fun j ↦
    ⟨fun h ↦ by rw [h, add_sub_cancel_right], fun h ↦ by rw [h, sub_add_cancel]⟩
  simp_rw [hiff]; simp

@[simp, grind =]
theorem quditX_mulVec_quditBasisVec (a j : ZMod q) :
    quditX a *ᵥ quditBasisVec j = quditBasisVec (j + a) := by
  ext k; rw [quditX_mulVec, quditBasisVec_apply, quditBasisVec_apply]; simp [sub_eq_iff_eq_add]

theorem quditX_mul (a b : ZMod q) : quditX a * quditX b = quditX (a + b) := by
  rw [quditX_def, quditX_def, Matrix.weylHeisenberg_mul, mul_zero,
    WeylHeisenberg.rootOfUnity_zero, one_smul, add_zero, quditX_def]

@[grind =]
theorem quditX_mul_conjTranspose (a : ZMod q) : quditX a * (quditX a)ᴴ = 1 := by
  rw [quditX_conjTranspose, quditX_mul, add_neg_cancel, quditX_zero]

@[grind =]
theorem quditX_conjTranspose_mul (a : ZMod q) : (quditX a)ᴴ * quditX a = 1 := by
  rw [quditX_conjTranspose, quditX_mul, neg_add_cancel, quditX_zero]

/-- The single-qudit generalized Pauli phase operator `Z^a = weylHeisenberg 0 a`. -/
def quditZ (a : ZMod q) : Matrix (ZMod q) (ZMod q) ℂ :=
  Matrix.weylHeisenberg 0 a

theorem quditZ_def (a : ZMod q) :
    quditZ a = Matrix.weylHeisenberg 0 a := by rfl

@[simp, grind =]
theorem quditZ_apply (a k j : ZMod q) :
    quditZ a k j = if k = j then WeylHeisenberg.rootOfUnity (a * k) else 0 := by
  rw [quditZ_def, Matrix.weylHeisenberg_apply, add_zero]
  split_ifs with h
  · rw [h]
  · rfl

theorem quditZ_eq_diagonal (a : ZMod q) :
    quditZ a = Matrix.diagonal fun j ↦ WeylHeisenberg.rootOfUnity (a * j) := by
  ext k j; simp [Matrix.diagonal_apply]

@[simp, grind =]
theorem quditZ_mulVec_quditBasisVec (a j : ZMod q) :
    quditZ a *ᵥ quditBasisVec j = WeylHeisenberg.rootOfUnity (a * j) • quditBasisVec j := by
  ext k
  rw [quditZ_eq_diagonal, mulVec_diagonal, quditBasisVec_apply, Pi.smul_apply,
    quditBasisVec_apply, smul_eq_mul]
  split_ifs with h <;> simp [h]

@[simp, grind =]
theorem quditZ_zero : quditZ (0 : ZMod q) = 1 := by
  rw [quditZ_def, Matrix.weylHeisenberg_zero_zero]

theorem quditZ_mul (a b : ZMod q) : quditZ a * quditZ b = quditZ (a + b) := by
  rw [quditZ_def, quditZ_def, Matrix.weylHeisenberg_mul, zero_mul,
    WeylHeisenberg.rootOfUnity_zero, one_smul, zero_add, quditZ_def]

@[simp, grind =]
theorem quditZ_conjTranspose (a : ZMod q) : (quditZ a)ᴴ = quditZ (-a) := by
  rw [quditZ_def, Matrix.weylHeisenberg_conjTranspose, zero_mul,
    WeylHeisenberg.rootOfUnity_zero, one_smul, neg_zero, quditZ_def]

@[grind =]
theorem quditZ_mul_conjTranspose (a : ZMod q) : quditZ a * (quditZ a)ᴴ = 1 := by
  rw [quditZ_conjTranspose, quditZ_mul, add_neg_cancel, quditZ_zero]

@[grind =]
theorem quditZ_conjTranspose_mul (a : ZMod q) : (quditZ a)ᴴ * quditZ a = 1 := by
  rw [quditZ_conjTranspose, quditZ_mul, neg_add_cancel, quditZ_zero]

@[grind =]
theorem quditQFT_conjTranspose_apply (k j : ZMod q) :
    (quditQFT : Matrix (ZMod q) (ZMod q) ℂ)ᴴ k j =
      ((Real.sqrt q : ℂ))⁻¹ * WeylHeisenberg.rootOfUnity (-(k * j)) := by
  simp [conjTranspose_apply, quditQFT_apply, WeylHeisenberg.rootOfUnity_star]

/-- Conjugating `X^a` by `QFT` yields `Z^a`: `QFT * X^a * QFTᴴ = Z^a`. -/
theorem quditQFT_mul_quditX_mul_conjTranspose (a : ZMod q) :
    quditQFT * quditX a * quditQFTᴴ = quditZ a := by
  ext k m
  have hleft : ∀ j : ZMod q,
      ((quditQFT : Matrix (ZMod q) (ZMod q) ℂ) * quditX a) k j = quditQFT k (j + a) := fun j ↦ by
    simp only [Matrix.mul_apply, quditX_apply, mul_ite, mul_one, mul_zero]
    simp_rw [eq_comm (b := j + a)]; simp
  rw [Matrix.mul_apply, quditZ_apply]; simp_rw [hleft]
  have hterm : ∀ j : ZMod q,
      quditQFT k (j + a) * (quditQFT : Matrix (ZMod q) (ZMod q) ℂ)ᴴ j m =
        ((Real.sqrt q : ℂ))⁻¹ * ((Real.sqrt q : ℂ))⁻¹ *
          WeylHeisenberg.rootOfUnity (a * k) * WeylHeisenberg.rootOfUnity (j * (k - m)) :=
    fun j ↦ by
      rw [quditQFT_apply, quditQFT_conjTranspose_apply]
      have hexp : WeylHeisenberg.rootOfUnity ((j + a) * k) *
            WeylHeisenberg.rootOfUnity (-(j * m)) =
          WeylHeisenberg.rootOfUnity (a * k) * WeylHeisenberg.rootOfUnity (j * (k - m)) := by
        rw [← WeylHeisenberg.rootOfUnity_add, ← WeylHeisenberg.rootOfUnity_add]
        congr 1; ring
      linear_combination ((Real.sqrt q : ℂ))⁻¹ * ((Real.sqrt q : ℂ))⁻¹ * hexp
  simp_rw [hterm, ← Finset.mul_sum, sum_rootOfUnity_mul, sub_eq_zero]
  split_ifs with h
  · linear_combination
      WeylHeisenberg.rootOfUnity (a * k) * inv_sqrt_mul_inv_sqrt_mul_cast (q := q)
  · rw [mul_zero]

/-- Conjugating `X^a` by `QFTᴴ` yields `Z^{-a}`: `QFTᴴ * X^a * QFT = Z^{-a}`. -/
theorem quditQFT_conjTranspose_mul_quditX_mul (a : ZMod q) :
    quditQFTᴴ * quditX a * quditQFT = quditZ (-a) := by
  ext k m
  have hleft : ∀ j : ZMod q,
      ((quditQFT : Matrix (ZMod q) (ZMod q) ℂ)ᴴ * quditX a) k j =
        (quditQFT : Matrix (ZMod q) (ZMod q) ℂ)ᴴ k (j + a) := fun j ↦ by
    simp only [Matrix.mul_apply, quditX_apply, mul_ite, mul_one, mul_zero]
    simp_rw [eq_comm (b := j + a)]; simp
  rw [Matrix.mul_apply, quditZ_apply]; simp_rw [hleft]
  have hterm : ∀ j : ZMod q,
      (quditQFT : Matrix (ZMod q) (ZMod q) ℂ)ᴴ k (j + a) * quditQFT j m =
        ((Real.sqrt q : ℂ))⁻¹ * ((Real.sqrt q : ℂ))⁻¹ *
          WeylHeisenberg.rootOfUnity (-a * k) * WeylHeisenberg.rootOfUnity (j * (m - k)) :=
    fun j ↦ by
      rw [quditQFT_conjTranspose_apply, quditQFT_apply]
      have hexp : WeylHeisenberg.rootOfUnity (-(k * (j + a))) *
            WeylHeisenberg.rootOfUnity (m * j) =
          WeylHeisenberg.rootOfUnity (-a * k) * WeylHeisenberg.rootOfUnity (j * (m - k)) := by
        rw [← WeylHeisenberg.rootOfUnity_add, ← WeylHeisenberg.rootOfUnity_add]
        congr 1; ring
      linear_combination ((Real.sqrt q : ℂ))⁻¹ * ((Real.sqrt q : ℂ))⁻¹ * hexp
  simp_rw [hterm, ← Finset.mul_sum, sum_rootOfUnity_mul, sub_eq_zero, eq_comm (a := m)]
  split_ifs with h
  · linear_combination
      WeylHeisenberg.rootOfUnity (-a * k) * inv_sqrt_mul_inv_sqrt_mul_cast (q := q)
  · rw [mul_zero]

@[simp, grind =]
theorem quditQFT_mul_conjTranspose :
    (quditQFT : Matrix (ZMod q) (ZMod q) ℂ) * quditQFTᴴ = 1 := by
  simpa using quditQFT_mul_quditX_mul_conjTranspose (0 : ZMod q)

@[simp, grind =]
theorem quditQFT_conjTranspose_mul :
    (quditQFT : Matrix (ZMod q) (ZMod q) ℂ)ᴴ * quditQFT = 1 := by
  simpa using quditQFT_conjTranspose_mul_quditX_mul (0 : ZMod q)

end SingleQudit

/-! ### Multi-qudit tensor-product operators via `Matrix.piKronecker` -/

section MultiQudit

variable {q : ℕ} {I : Type*} [Fintype I]

/-- Action of a `Matrix.piKronecker` product on a tensor-product vector `fun x ↦ ∏ i, f i (x i)`. -/
theorem piKronecker_mulVec_prod [DecidableEq I] {α : I → Type*}
    [∀ i, Fintype (α i)] (M : ∀ i, Matrix (α i) (α i) ℂ) (f : ∀ i, α i → ℂ)
    (x : ∀ i, α i) :
    (Matrix.piKronecker M *ᵥ (fun y ↦ ∏ i, f i (y i))) x = ∏ i, (M i *ᵥ f i) (x i) := by
  simp only [mulVec, dotProduct, Matrix.piKronecker_apply]
  simp_rw [← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun i k ↦ M i (x i) k * f i k).symm

/-- The multi-qudit computational basis vector `|x⟩` for `x : I → ZMod q`. -/
def multiQuditBasisVec (x : I → ZMod q) : (I → ZMod q) → ℂ := by
  classical
  exact Pi.single x 1

theorem multiQuditBasisVec_def (x : I → ZMod q) :
    multiQuditBasisVec x = by
      classical
      exact Pi.single x (1 : ℂ) := by rfl

@[simp, grind =]
theorem multiQuditBasisVec_apply (x y : I → ZMod q) :
    multiQuditBasisVec x y = if y = x then 1 else 0 := by
  classical
  exact Pi.single_apply x (1 : ℂ) y

/-- The multi-qudit quantum Fourier transform `QFT^{⊗ |I|}` via `Matrix.piKronecker`. -/
def multiQuditQFT : Matrix (I → ZMod q) (I → ZMod q) ℂ :=
  Matrix.piKronecker fun _ : I ↦ quditQFT

theorem multiQuditQFT_def :
    (multiQuditQFT : Matrix (I → ZMod q) (I → ZMod q) ℂ) =
      Matrix.piKronecker fun _ : I ↦ quditQFT := by rfl

theorem multiQuditQFT_apply_eq_prod (x y : I → ZMod q) :
    (multiQuditQFT : Matrix (I → ZMod q) (I → ZMod q) ℂ) x y =
      ∏ i : I, quditQFT (x i) (y i) := by
  rw [multiQuditQFT_def, Matrix.piKronecker_apply]

variable [NeZero q]

@[simp, grind =]
theorem multiQuditQFT_apply (x y : I → ZMod q) :
    (multiQuditQFT : Matrix (I → ZMod q) (I → ZMod q) ℂ) x y =
      (((Real.sqrt q : ℂ) ^ Fintype.card I)⁻¹) * WeylHeisenberg.rootOfUnity (y ⬝ᵥ x) := by
  rw [multiQuditQFT_apply_eq_prod]
  simp only [quditQFT_apply, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    ← inv_pow]
  congr 1
  simpa [dotProduct] using WeylHeisenberg.rootOfUnity_prod Finset.univ (fun i ↦ y i * x i)

/-- The multi-qudit shift operator `X^a = ⨂_{i ∈ I} X^{a_i}` via `Matrix.piKronecker`. -/
def multiQuditX (a : I → ZMod q) : Matrix (I → ZMod q) (I → ZMod q) ℂ :=
  Matrix.piKronecker fun i ↦ quditX (a i)

theorem multiQuditX_def (a : I → ZMod q) :
    multiQuditX a = Matrix.piKronecker fun i ↦ quditX (a i) := by rfl

theorem multiQuditX_apply_eq_prod (a x y : I → ZMod q) :
    multiQuditX a x y = ∏ i : I, quditX (a i) (x i) (y i) := by
  rw [multiQuditX_def, Matrix.piKronecker_apply]

@[simp, grind =]
theorem multiQuditX_apply (a x y : I → ZMod q) :
    multiQuditX a x y = if x = y + a then 1 else 0 := by
  classical
  rw [multiQuditX_apply_eq_prod]
  simp only [quditX_apply]
  split_ifs with h
  · subst h; simp
  · obtain ⟨i, hi⟩ : ∃ i : I, x i ≠ y i + a i := by by_contra! h'; exact h (funext h')
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

@[simp, grind =]
theorem multiQuditX_zero : multiQuditX (0 : I → ZMod q) = 1 := by
  classical
  simp [multiQuditX_def]

@[simp, grind =]
theorem multiQuditX_conjTranspose (a : I → ZMod q) :
    (multiQuditX a)ᴴ = multiQuditX (-a) := by
  rw [multiQuditX_def, Matrix.piKronecker_conjTranspose]
  simp [quditX_conjTranspose, multiQuditX_def]

/-- The multi-qudit phase operator `Z^a = ⨂_{i ∈ I} Z^{a_i}` via `Matrix.piKronecker`. -/
def multiQuditZ (a : I → ZMod q) : Matrix (I → ZMod q) (I → ZMod q) ℂ :=
  Matrix.piKronecker fun i ↦ quditZ (a i)

theorem multiQuditZ_def (a : I → ZMod q) :
    multiQuditZ a = Matrix.piKronecker fun i ↦ quditZ (a i) := by rfl

theorem multiQuditZ_apply_eq_prod (a x y : I → ZMod q) :
    multiQuditZ a x y = ∏ i : I, quditZ (a i) (x i) (y i) := by
  rw [multiQuditZ_def, Matrix.piKronecker_apply]

@[simp, grind =]
theorem multiQuditZ_apply (a x y : I → ZMod q) :
    multiQuditZ a x y = if x = y then WeylHeisenberg.rootOfUnity (a ⬝ᵥ x) else 0 := by
  classical
  rw [multiQuditZ_apply_eq_prod]
  simp only [quditZ_apply]
  by_cases h : x = y
  · subst h
    simp only [↓reduceIte]
    simpa [dotProduct] using WeylHeisenberg.rootOfUnity_prod Finset.univ (fun i ↦ a i * x i)
  · simp only [h, ↓reduceIte]
    obtain ⟨i, hi⟩ : ∃ i : I, x i ≠ y i := by by_contra! h'; exact h (funext h')
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

theorem multiQuditZ_eq_diagonal (a : I → ZMod q) :
    multiQuditZ a = Matrix.diagonal fun x ↦ WeylHeisenberg.rootOfUnity (a ⬝ᵥ x) := by
  ext x y; simp [Matrix.diagonal_apply]

@[simp, grind =]
theorem multiQuditZ_zero : multiQuditZ (0 : I → ZMod q) = 1 := by
  classical
  simp [multiQuditZ_def]

@[simp, grind =]
theorem multiQuditZ_conjTranspose (a : I → ZMod q) :
    (multiQuditZ a)ᴴ = multiQuditZ (-a) := by
  rw [multiQuditZ_def, Matrix.piKronecker_conjTranspose]
  simp [quditZ_conjTranspose, multiQuditZ_def]

variable [DecidableEq I]

@[simp, grind =]
theorem multiQuditX_mulVec (a : I → ZMod q) (ψ : (I → ZMod q) → ℂ) (x : I → ZMod q) :
    (multiQuditX a *ᵥ ψ) x = ψ (x - a) := by
  simp only [mulVec, dotProduct, multiQuditX_apply, ite_mul, one_mul, zero_mul]
  have hiff : ∀ y : I → ZMod q, (x = y + a) ↔ (y = x - a) := fun y ↦
    ⟨fun h ↦ by rw [h, add_sub_cancel_right], fun h ↦ by rw [h, sub_add_cancel]⟩
  simp_rw [hiff]; simp

@[simp, grind =]
theorem multiQuditX_mulVec_multiQuditBasisVec (a y : I → ZMod q) :
    multiQuditX a *ᵥ multiQuditBasisVec y = multiQuditBasisVec (y + a) := by
  ext x; rw [multiQuditX_mulVec, multiQuditBasisVec_apply, multiQuditBasisVec_apply]
  simp [sub_eq_iff_eq_add]

theorem multiQuditX_mul (a b : I → ZMod q) :
    multiQuditX a * multiQuditX b = multiQuditX (a + b) := by
  rw [multiQuditX_def, multiQuditX_def, Matrix.piKronecker_mul]
  simp [quditX_mul, multiQuditX_def]

@[grind =]
theorem multiQuditX_mul_conjTranspose (a : I → ZMod q) :
    multiQuditX a * (multiQuditX a)ᴴ = 1 := by
  rw [multiQuditX_conjTranspose, multiQuditX_mul, add_neg_cancel, multiQuditX_zero]

@[grind =]
theorem multiQuditX_conjTranspose_mul (a : I → ZMod q) :
    (multiQuditX a)ᴴ * multiQuditX a = 1 := by
  rw [multiQuditX_conjTranspose, multiQuditX_mul, neg_add_cancel, multiQuditX_zero]

@[simp, grind =]
theorem multiQuditZ_mulVec_multiQuditBasisVec (a y : I → ZMod q) :
    multiQuditZ a *ᵥ multiQuditBasisVec y =
      WeylHeisenberg.rootOfUnity (a ⬝ᵥ y) • multiQuditBasisVec y := by
  ext x
  rw [multiQuditZ_eq_diagonal, mulVec_diagonal, multiQuditBasisVec_apply, Pi.smul_apply,
    multiQuditBasisVec_apply, smul_eq_mul]
  by_cases h : x = y <;> simp [h]

theorem multiQuditZ_mul (a b : I → ZMod q) :
    multiQuditZ a * multiQuditZ b = multiQuditZ (a + b) := by
  rw [multiQuditZ_def, multiQuditZ_def, Matrix.piKronecker_mul]
  simp [quditZ_mul, multiQuditZ_def]

@[grind =]
theorem multiQuditZ_mul_conjTranspose (a : I → ZMod q) :
    multiQuditZ a * (multiQuditZ a)ᴴ = 1 := by
  rw [multiQuditZ_conjTranspose, multiQuditZ_mul, add_neg_cancel, multiQuditZ_zero]

@[grind =]
theorem multiQuditZ_conjTranspose_mul (a : I → ZMod q) :
    (multiQuditZ a)ᴴ * multiQuditZ a = 1 := by
  rw [multiQuditZ_conjTranspose, multiQuditZ_mul, neg_add_cancel, multiQuditZ_zero]

/-- Conjugating `X^a` by `QFT^{⊗ |I|}` yields `Z^a`. -/
theorem multiQuditQFT_mul_multiQuditX_mul_conjTranspose (a : I → ZMod q) :
    multiQuditQFT * multiQuditX a * multiQuditQFTᴴ = multiQuditZ a := by
  rw [multiQuditQFT_def, multiQuditX_def, Matrix.piKronecker_conjTranspose,
    Matrix.piKronecker_mul, Matrix.piKronecker_mul]
  simp_rw [quditQFT_mul_quditX_mul_conjTranspose, multiQuditZ_def]

/-- Conjugating `X^a` by `(QFT^{⊗ |I|})ᴴ` yields `Z^{-a}`. -/
theorem multiQuditQFT_conjTranspose_mul_multiQuditX_mul (a : I → ZMod q) :
    multiQuditQFTᴴ * multiQuditX a * multiQuditQFT = multiQuditZ (-a) := by
  rw [multiQuditQFT_def, multiQuditX_def, Matrix.piKronecker_conjTranspose,
    Matrix.piKronecker_mul, Matrix.piKronecker_mul]
  simp_rw [quditQFT_conjTranspose_mul_quditX_mul]
  rfl

@[simp, grind =]
theorem multiQuditQFT_mul_conjTranspose :
    (multiQuditQFT : Matrix (I → ZMod q) (I → ZMod q) ℂ) * multiQuditQFTᴴ = 1 := by
  simpa using multiQuditQFT_mul_multiQuditX_mul_conjTranspose (0 : I → ZMod q)

@[simp, grind =]
theorem multiQuditQFT_conjTranspose_mul :
    (multiQuditQFT : Matrix (I → ZMod q) (I → ZMod q) ℂ)ᴴ * multiQuditQFT = 1 := by
  simpa using multiQuditQFT_conjTranspose_mul_multiQuditX_mul (0 : I → ZMod q)

end MultiQudit

/-! ### Pure-state projectors, codeword states, and Gram matrices -/

section PureStateProjector

/-- Rank-one pure-state outer product `|ψ⟩⟨ψ|` of `ψ : n → ℂ`. -/
def pureStateProjector {n : Type*} (ψ : n → ℂ) : Matrix n n ℂ :=
  Matrix.vecMulVec ψ (star ψ)

theorem pureStateProjector_def {n : Type*} (ψ : n → ℂ) :
    pureStateProjector ψ = Matrix.vecMulVec ψ (star ψ) := by rfl

@[simp, grind =]
theorem pureStateProjector_apply {n : Type*} (ψ : n → ℂ) (i j : n) :
    pureStateProjector ψ i j = ψ i * star (ψ j) :=
  Matrix.vecMulVec_apply ψ (star ψ) i j

/-- Bridge between `pureStateProjector` and `InnerProductSpace.rankOne` on `EuclideanSpace`. -/
theorem pureStateProjector_eq_symm_toEuclideanLin_rankOne {n : Type*} [Fintype n] [DecidableEq n]
    (ψ : n → ℂ) :
    pureStateProjector ψ =
      Matrix.toEuclideanLin.symm
        (InnerProductSpace.rankOne ℂ (WithLp.toLp 2 ψ) (WithLp.toLp 2 ψ)) := by
  simpa [pureStateProjector_def] using
    (InnerProductSpace.symm_toEuclideanLin_rankOne (𝕜 := ℂ)
      (WithLp.toLp 2 ψ) (WithLp.toLp 2 ψ)).symm

theorem isHermitian_pureStateProjector {n : Type*} (ψ : n → ℂ) :
    (pureStateProjector ψ).IsHermitian := by
  ext i j; simp [pureStateProjector_apply, mul_comm]

@[simp, grind =]
theorem pureStateProjector_conjTranspose {n : Type*} (ψ : n → ℂ) :
    (pureStateProjector ψ)ᴴ = pureStateProjector ψ :=
  isHermitian_pureStateProjector ψ

theorem posSemidef_pureStateProjector {n : Type*} [Finite n] (ψ : n → ℂ) :
    (pureStateProjector ψ).PosSemidef :=
  posSemidef_vecMulVec_self_star ψ

@[simp, grind =]
theorem trace_pureStateProjector {n : Type*} [Fintype n] (ψ : n → ℂ) :
    (pureStateProjector ψ).trace = star ψ ⬝ᵥ ψ := by
  simp only [Matrix.trace, Matrix.diag_apply, pureStateProjector_apply, dotProduct, Pi.star_apply,
    mul_comm]

theorem trace_mul_pureStateProjector {n : Type*} [Fintype n] (A : Matrix n n ℂ) (ψ : n → ℂ) :
    (A * pureStateProjector ψ).trace = star ψ ⬝ᵥ (A *ᵥ ψ) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pureStateProjector_apply,
    dotProduct, mulVec, Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

theorem isDensityMatrix_pureStateProjector {n : Type*} [Fintype n] {ψ : n → ℂ}
    (hψ : star ψ ⬝ᵥ ψ = 1) : (pureStateProjector ψ).IsDensityMatrix := by
  rw [Matrix.isDensityMatrix_iff]
  exact ⟨posSemidef_pureStateProjector ψ, (trace_pureStateProjector ψ).trans hψ⟩

theorem mul_pureStateProjector_mul_conjTranspose {m n : Type*} [Fintype n]
    (A : Matrix m n ℂ) (ψ : n → ℂ) :
    A * pureStateProjector ψ * Aᴴ = pureStateProjector (A *ᵥ ψ) := by
  ext i j
  simp only [Matrix.mul_apply, pureStateProjector_apply, conjTranspose_apply, mulVec, dotProduct,
    star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

end PureStateProjector

section CodewordStateAndGram

variable {q : ℕ} [NeZero q] {I : Type*} [Fintype I] [DecidableEq I]

theorem conj_multiQuditX_pureStateProjector (w : I → ZMod q) (ψ : (I → ZMod q) → ℂ) :
    multiQuditX w * pureStateProjector ψ * multiQuditX (-w) =
      pureStateProjector (multiQuditX w *ᵥ ψ) := by
  rw [← multiQuditX_conjTranspose, mul_pureStateProjector_mul_conjTranspose]

/-- The canonical codeword quantum state `|ψ_c⟩ = X^c QFT^{⊗ |I|} |ψ⟩` for seed `ψ`. -/
def codewordState (ψ : (I → ZMod q) → ℂ) (c : I → ZMod q) : (I → ZMod q) → ℂ :=
  (multiQuditX c * multiQuditQFT) *ᵥ ψ

theorem codewordState_def (ψ : (I → ZMod q) → ℂ) (c : I → ZMod q) :
    codewordState ψ c = (multiQuditX c * multiQuditQFT) *ᵥ ψ := by rfl

@[simp, grind =]
theorem codewordState_zero (ψ : (I → ZMod q) → ℂ) :
    codewordState ψ 0 = multiQuditQFT *ᵥ ψ := by
  rw [codewordState_def, multiQuditX_zero, Matrix.one_mul]

@[simp, grind =]
theorem multiQuditX_mulVec_codewordState (ψ : (I → ZMod q) → ℂ) (w c : I → ZMod q) :
    multiQuditX w *ᵥ codewordState ψ c = codewordState ψ (w + c) := by
  rw [codewordState_def, codewordState_def, mulVec_mulVec, ← Matrix.mul_assoc, multiQuditX_mul]

theorem conj_multiQuditX_pureStateProjector_codewordState
    (ψ : (I → ZMod q) → ℂ) (w c : I → ZMod q) :
    multiQuditX w * pureStateProjector (codewordState ψ c) * multiQuditX (-w) =
      pureStateProjector (codewordState ψ (c + w)) := by
  rw [conj_multiQuditX_pureStateProjector, multiQuditX_mulVec_codewordState, add_comm]

theorem inner_codewordState_translate (ψ : (I → ZMod q) → ℂ) (c c' : I → ZMod q) :
    star (codewordState ψ c) ⬝ᵥ codewordState ψ c' =
      star (codewordState ψ 0) ⬝ᵥ codewordState ψ (c' - c) := by
  have hc : codewordState ψ c = multiQuditX c *ᵥ codewordState ψ 0 := by
    rw [multiQuditX_mulVec_codewordState, add_zero]
  rw [hc, star_mulVec, ← dotProduct_mulVec, multiQuditX_conjTranspose,
    multiQuditX_mulVec_codewordState, sub_eq_neg_add]

/-- Explicit Fourier expansion `⟨ψ_c | ψ_{c'}⟩ = ∑_x ‖ψ_x‖^2 ω^{x ⬝ᵥ (c - c')}`. -/
theorem inner_codewordState_eq_sum (ψ : (I → ZMod q) → ℂ) (c c' : I → ZMod q) :
    star (codewordState ψ c) ⬝ᵥ codewordState ψ c' =
      ∑ x : I → ZMod q, (‖ψ x‖ ^ 2 : ℂ) * WeylHeisenberg.rootOfUnity (x ⬝ᵥ (c - c')) := by
  rw [codewordState_def, codewordState_def, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]
  have hmat : (multiQuditX c * multiQuditQFT)ᴴ * (multiQuditX c' * multiQuditQFT) =
      multiQuditZ (c - c') := by
    calc
      (multiQuditX c * multiQuditQFT)ᴴ * (multiQuditX c' * multiQuditQFT)
        = multiQuditQFTᴴ * ((multiQuditX c)ᴴ * multiQuditX c') * multiQuditQFT := by
            simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = multiQuditQFTᴴ * multiQuditX (c' - c) * multiQuditQFT := by
            rw [multiQuditX_conjTranspose, multiQuditX_mul, ← sub_eq_neg_add]
      _ = multiQuditZ (-(c' - c)) := multiQuditQFT_conjTranspose_mul_multiQuditX_mul (c' - c)
      _ = multiQuditZ (c - c') := by rw [neg_sub]
  rw [hmat, multiQuditZ_eq_diagonal, dotProduct]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [mulVec_diagonal, Pi.star_apply, mul_left_comm (star (ψ x)), RCLike.star_def,
    RCLike.conj_mul, dotProduct_comm, mul_comm]; rfl

@[simp, grind =]
theorem inner_codewordState_self (ψ : (I → ZMod q) → ℂ) (c : I → ZMod q) :
    star (codewordState ψ c) ⬝ᵥ codewordState ψ c = ∑ x : I → ZMod q, (‖ψ x‖ ^ 2 : ℂ) := by
  rw [inner_codewordState_eq_sum, sub_self]; simp

theorem inner_codewordState_self_eq_one {ψ : (I → ZMod q) → ℂ}
    (hψ : ∑ x : I → ZMod q, ‖ψ x‖ ^ 2 = 1) (c : I → ZMod q) :
    star (codewordState ψ c) ⬝ᵥ codewordState ψ c = 1 := by
  rw [inner_codewordState_self]; exact_mod_cast hψ

/-- The Gram matrix `G(c, c') = ⟨ψ_c | ψ_{c'}⟩` of codeword states for `C`, built via `Matrix.gram`.
-/
def codewordGram (C : TauCeti.LinearCode (ZMod q) I) (ψ : (I → ZMod q) → ℂ) : Matrix C C ℂ :=
  Matrix.gram ℂ (fun c : C ↦ WithLp.toLp 2 (codewordState ψ c.1))

theorem codewordGram_def (C : TauCeti.LinearCode (ZMod q) I) (ψ : (I → ZMod q) → ℂ) :
    codewordGram C ψ = Matrix.gram ℂ (fun c : C ↦ WithLp.toLp 2 (codewordState ψ c.1)) := by rfl

@[simp, grind =]
theorem codewordGram_apply (C : TauCeti.LinearCode (ZMod q) I) (ψ : (I → ZMod q) → ℂ)
    (c c' : C) :
    codewordGram C ψ c c' = star (codewordState ψ c.1) ⬝ᵥ codewordState ψ c'.1 := by
  rw [codewordGram_def, Matrix.gram_apply, EuclideanSpace.inner_eq_star_dotProduct]
  exact dotProduct_comm _ _

theorem codewordGram_eq_translate (C : TauCeti.LinearCode (ZMod q) I) (ψ : (I → ZMod q) → ℂ)
    (c c' : C) :
    codewordGram C ψ c c' = codewordGram C ψ 0 (c' - c) := by
  simp only [codewordGram_apply, Submodule.coe_zero, Submodule.coe_sub]
  exact inner_codewordState_translate ψ c.1 c'.1

theorem isHermitian_codewordGram (C : TauCeti.LinearCode (ZMod q) I) (ψ : (I → ZMod q) → ℂ) :
    (codewordGram C ψ).IsHermitian :=
  Matrix.isHermitian_gram ℂ _

theorem posSemidef_codewordGram (C : TauCeti.LinearCode (ZMod q) I) (ψ : (I → ZMod q) → ℂ) :
    (codewordGram C ψ).PosSemidef :=
  Matrix.posSemidef_gram ℂ _

theorem posDef_codewordGram_iff_linearIndependent (C : TauCeti.LinearCode (ZMod q) I)
    (ψ : (I → ZMod q) → ℂ) :
    (codewordGram C ψ).PosDef ↔
      LinearIndependent ℂ (fun c : C ↦ WithLp.toLp 2 (codewordState ψ c.1)) :=
  Matrix.posDef_gram_iff_linearIndependent

end CodewordStateAndGram

end

end Papers.arxiv_2606_07852
