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

public import Papers.arxiv_2606_07852.Characters
public import Papers.arxiv_2606_07852.Defs
public import Papers.arxiv_2606_07852.QuditOperators
public import Papers.arxiv_2606_07852.Subspaces
public import TauCeti.InformationTheory.Coding.Basic

/-!
# Character Basis, Gram Spectrum, and Subspace Diagonalization

Formalization of Section 3.3 of arXiv:2606.07852v2 under standard Lean axioms:

- Unnormalized character vectors `unnormCharVec`, `inner_unnormCharVec`,
  `sum_gramCorr_mul_eq_coe_gramEigenvalue`, and `gramEigenvalue_nonneg`.
- Gram eigenvectors `gramEigenvector`, `codewordGram_mulVec_gramEigenvector`, and
  `posDef_codewordGram_iff_forall_gramEigenvalue_pos`.
- Trace identity `sum_gramEigenvalue_eq_card`, normalized character basis `charVec`,
  `orthonormal_charVec`, `codewordState_eq_sum_charVec`, and
  `sum_proj_charVec_eq_projMatrix_codewordSpan`.
- Character-basis diagonalization `charDiagCoeff`, `inner_charVec_subspaceOp_charVec`,
  `projMatrix_mul_subspaceOp_mul_projMatrix_eq_sum_charVec`,
  `subspaceOp_eq_sum_charVec_of_actsOnSubspace`,
  `projMatrix_mul_erasure_mul_projMatrix_eq_sum_charVec`, and
  `sum_charDiagCoeff_le_one` (`\eqref{SDP chracter}`).

Source: `affine_povm_lp.tex`, lines 700–921. Errata: None.
-/

public section

namespace Papers.arxiv_2606_07852

noncomputable section

open Matrix
open scoped ComplexOrder Matrix InnerProductSpace

section Helpers

private lemma card_codewords_ne_zero {q : ℕ} [Fact q.Prime] {I : Type*} [Finite I]
    (C : TauCeti.LinearCode (ZMod q) I) : ((codewords C).card : ℂ) ≠ 0 := by
  have hpos : 0 < (codewords C).card := by
    rw [card_codewords]; exact Nat.pow_pos (Fact.out : q.Prime).pos
  exact Nat.cast_ne_zero.mpr hpos.ne'

private lemma inv_sqrt_sq_eq_inv {r : ℝ} (hr : 0 ≤ r) :
    ((Real.sqrt r : ℂ))⁻¹ * ((Real.sqrt r : ℂ))⁻¹ = (r : ℂ)⁻¹ := by
  have hsq : (Real.sqrt r : ℂ) * (Real.sqrt r : ℂ) = (r : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hr
  rw [← mul_inv, hsq]

private lemma inv_sqrt_nat_sq_eq_inv (n : ℕ) :
    ((Real.sqrt n : ℂ))⁻¹ * ((Real.sqrt n : ℂ))⁻¹ = (n : ℂ)⁻¹ := by
  simpa using inv_sqrt_sq_eq_inv (Nat.cast_nonneg n)

private lemma inv_sqrt_mul_inv_sqrt_mul_eq_sqrt_div {κ : ℝ} (hκ : 0 < κ) (n : ℕ) :
    ((Real.sqrt κ : ℂ))⁻¹ * ((Real.sqrt n : ℂ))⁻¹ * (κ : ℂ) = (Real.sqrt (κ / n) : ℂ) := by
  have hreal : (Real.sqrt κ)⁻¹ * (Real.sqrt n)⁻¹ * κ = Real.sqrt (κ / n) := by
    rw [Real.sqrt_div hκ.le, div_eq_mul_inv, mul_right_comm]
    nth_rw 2 [← Real.mul_self_sqrt hκ.le]
    rw [← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr hκ).ne', one_mul]
  exact_mod_cast hreal

private lemma sqrt_div_mul_inv_sqrt_sq {κ : ℝ} (hκ : 0 < κ) (n : ℕ) :
    (Real.sqrt (κ / n) : ℂ) * (((Real.sqrt κ : ℂ))⁻¹ * ((Real.sqrt n : ℂ))⁻¹) = (n : ℂ)⁻¹ := by
  have hreal : Real.sqrt (κ / n) * ((Real.sqrt κ)⁻¹ * (Real.sqrt n)⁻¹) = (n : ℝ)⁻¹ := by
    rw [Real.sqrt_div hκ.le, div_eq_mul_inv]
    calc Real.sqrt κ * (Real.sqrt n)⁻¹ * ((Real.sqrt κ)⁻¹ * (Real.sqrt n)⁻¹)
        = (Real.sqrt κ * (Real.sqrt κ)⁻¹) * (Real.sqrt n * Real.sqrt n)⁻¹ := by
            rw [← mul_inv]; ring
      _ = (n : ℝ)⁻¹ := by
            rw [mul_inv_cancel₀ (Real.sqrt_pos.mpr hκ).ne', one_mul,
              Real.mul_self_sqrt (Nat.cast_nonneg n)]
  simpa using congrArg Complex.ofReal hreal

private lemma conj_inv_sqrt (r : ℝ) :
    starRingEnd ℂ (((Real.sqrt r : ℂ))⁻¹) = ((Real.sqrt r : ℂ))⁻¹ := by simp

private lemma sum_codewords_add_left {q : ℕ} [Fact q.Prime] {I : Type*} [Finite I]
    {β : Type*} [AddCommMonoid β] {C : TauCeti.LinearCode (ZMod q) I} (c : C) (f : C → β) :
    ∑ c' ∈ codewords C, f c' = ∑ a ∈ codewords C, f (c + a) := by
  classical
  let _ : Fintype C := Fintype.ofFinite C
  rw [sum_codewords_eq_univ, sum_codewords_eq_univ]
  exact (Fintype.sum_equiv (Equiv.addLeft c) _ _ fun _ ↦ rfl).symm

private lemma sum_codewords_sub_left {q : ℕ} [Fact q.Prime] {I : Type*} [Finite I]
    {β : Type*} [AddCommMonoid β] {C : TauCeti.LinearCode (ZMod q) I} (c : C) (f : C → β) :
    ∑ b ∈ codewords C, f b = ∑ a ∈ codewords C, f (c - a) := by
  classical
  let _ : Fintype C := Fintype.ofFinite C
  rw [sum_codewords_eq_univ, sum_codewords_eq_univ]
  exact (Fintype.sum_equiv (Equiv.subLeft c) _ _ fun _ ↦ rfl).symm

private lemma inner_toEuclideanLin_eq_dotProduct {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (u v : EuclideanSpace ℂ n) :
    ⟪u, Matrix.toEuclideanLin A v⟫_ℂ = star u.ofLp ⬝ᵥ (A *ᵥ v.ofLp) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; rfl

private lemma dotProduct_mulVec_codewordState_translate {q : ℕ} [Fact q.Prime] {I : Type*}
    [Fintype I] [DecidableEq I] {C : TauCeti.LinearCode (ZMod q) I}
    {A : Matrix (I → ZMod q) (I → ZMod q) ℂ}
    (hX : ∀ c : C, multiQuditX c.1 * A * multiQuditX (-c.1) = A)
    (ψ : (I → ZMod q) → ℂ) (c c' : C) :
    star (codewordState ψ c.1) ⬝ᵥ (A *ᵥ codewordState ψ c'.1) =
      star (codewordState ψ 0) ⬝ᵥ (A *ᵥ codewordState ψ (c' - c).1) := by
  have hc : codewordState ψ c.1 = multiQuditX c.1 *ᵥ codewordState ψ 0 := by
    rw [multiQuditX_mulVec_codewordState, add_zero]
  have hcomm : multiQuditX (-c.1) * A = A * multiQuditX (-c.1) := by
    simpa only [← Matrix.mul_assoc, multiQuditX_mul, neg_add_cancel, multiQuditX_zero,
      Matrix.one_mul] using (congrArg (multiQuditX (-c.1) * ·) (hX c)).symm
  rw [hc, star_mulVec, ← dotProduct_mulVec, multiQuditX_conjTranspose, mulVec_mulVec, hcomm,
    ← mulVec_mulVec, multiQuditX_mulVec_codewordState, neg_add_eq_sub, Submodule.coe_sub]

private lemma toEuclideanLin_pureStateProjector_apply {n : Type*} [Fintype n] [DecidableEq n]
    (v w : EuclideanSpace ℂ n) :
    Matrix.toEuclideanLin (pureStateProjector v.ofLp) w = ⟪v, w⟫_ℂ • v := by
  ext i
  change (pureStateProjector v.ofLp *ᵥ w.ofLp) i = ⟪v, w⟫_ℂ * v.ofLp i
  simp only [mulVec, dotProduct, pureStateProjector_apply, mul_assoc]
  rw [← Finset.mul_sum, mul_comm (v.ofLp i), EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct_comm]
  rfl

end Helpers

/-! ### Unnormalized character vectors and Gram eigenvalues -/

section UnnormalizedCharacters

variable {q : ℕ} [Fact q.Prime] {I : Type*} [Fintype I] [DecidableEq I]

/-- Unnormalized character vector `|χ̃⟩ = |C|^{-1/2} ∑_{c ∈ C} χ(c) |ψ_c⟩`. -/
def unnormCharVec (C : TauCeti.LinearCode (ZMod q) I) (ψ : (I → ZMod q) → ℂ)
    (χ : AddChar C ℂ) : EuclideanSpace ℂ (I → ZMod q) :=
  (((Real.sqrt (codewords C).card : ℂ))⁻¹) •
    ∑ c ∈ codewords C, (χ c) • WithLp.toLp 2 (codewordState ψ c.1)

theorem unnormCharVec_def (C : TauCeti.LinearCode (ZMod q) I) (ψ : (I → ZMod q) → ℂ)
    (χ : AddChar C ℂ) :
    unnormCharVec C ψ χ =
      (((Real.sqrt (codewords C).card : ℂ))⁻¹) •
        ∑ c ∈ codewords C, (χ c) • WithLp.toLp 2 (codewordState ψ c.1) := by rfl

/-- Every unnormalized character vector lies in `codewordSpan C ψ`. -/
theorem unnormCharVec_mem_codewordSpan (C : TauCeti.LinearCode (ZMod q) I)
    (ψ : (I → ZMod q) → ℂ) (χ : AddChar C ℂ) :
    unnormCharVec C ψ χ ∈ codewordSpan C ψ := by
  rw [unnormCharVec_def]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun c _ ↦
    Submodule.smul_mem _ _ (mem_codewordSpan_of_codeword C ψ c))

private lemma inner_unnormCharVec_toEuclideanLin {C : TauCeti.LinearCode (ZMod q) I}
    {A : Matrix (I → ZMod q) (I → ZMod q) ℂ}
    (hX : ∀ c : C, multiQuditX c.1 * A * multiQuditX (-c.1) = A)
    (ψ : (I → ZMod q) → ℂ) (χ₁ χ₂ : AddChar C ℂ) [Decidable (χ₁ = χ₂)] :
    ⟪unnormCharVec C ψ χ₁, Matrix.toEuclideanLin A (unnormCharVec C ψ χ₂)⟫_ℂ =
      if χ₁ = χ₂ then
        ∑ c ∈ codewords C, (star (codewordState ψ 0) ⬝ᵥ (A *ᵥ codewordState ψ c.1)) * χ₁ c
      else 0 := by
  rw [unnormCharVec_def, unnormCharVec_def, map_smul, inner_smul_left, inner_smul_right,
    ← mul_assoc, conj_inv_sqrt, inv_sqrt_nat_sq_eq_inv, sum_inner]
  have hterm : ∀ c ∈ codewords C,
      ⟪(χ₁ c) • WithLp.toLp 2 (codewordState ψ c.1),
        Matrix.toEuclideanLin A
          (∑ c' ∈ codewords C, (χ₂ c') • WithLp.toLp 2 (codewordState ψ c'.1))⟫_ℂ =
        ∑ a ∈ codewords C,
          (star (codewordState ψ 0) ⬝ᵥ (A *ᵥ codewordState ψ a.1)) * χ₂ a * (χ₁⁻¹ c * χ₂ c) := by
    intro c _
    rw [map_sum, inner_sum, sum_codewords_add_left c]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_smul, inner_smul_left, inner_smul_right, ← addChar_inv_apply_eq_conj,
      AddChar.map_add_eq_mul, inner_toEuclideanLin_eq_dotProduct,
      dotProduct_mulVec_codewordState_translate hX ψ c (c + a), add_sub_cancel_left]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  have hsum :
      (∑ a ∈ codewords C, ∑ c ∈ codewords C,
        (star (codewordState ψ 0) ⬝ᵥ (A *ᵥ codewordState ψ a.1)) * χ₂ a * (χ₁⁻¹ c * χ₂ c)) =
      ∑ a ∈ codewords C,
        (star (codewordState ψ 0) ⬝ᵥ (A *ᵥ codewordState ψ a.1)) * χ₂ a *
          (if χ₁ = χ₂ then ((codewords C).card : ℂ) else 0) :=
    Finset.sum_congr rfl fun a _ ↦ by rw [← Finset.mul_sum, sum_addChar_inv_mul χ₁ χ₂]
  rw [hsum]
  split_ifs with h
  · subst h
    rw [← Finset.sum_mul, mul_comm (((codewords C).card : ℂ))⁻¹, mul_assoc,
      mul_inv_cancel₀ (card_codewords_ne_zero C), mul_one]
  · simp

/-- Orthogonality of unnormalized character vectors:
`⟪unnormCharVec C ψ χ₁, unnormCharVec C ψ χ₂⟫_ℂ = δ_{χ₁, χ₂} ∑_c g(c) χ₁(c)`. -/
theorem inner_unnormCharVec (C : TauCeti.LinearCode (ZMod q) I) (ψ : (I → ZMod q) → ℂ)
    (χ₁ χ₂ : AddChar C ℂ) [Decidable (χ₁ = χ₂)] :
    ⟪unnormCharVec C ψ χ₁, unnormCharVec C ψ χ₂⟫_ℂ =
      if χ₁ = χ₂ then ∑ c ∈ codewords C, gramCorr ψ c.1 * χ₁ c else 0 := by
  have hX : ∀ c : C,
      multiQuditX c.1 * (1 : Matrix (I → ZMod q) (I → ZMod q) ℂ) * multiQuditX (-c.1) = 1 :=
    fun c ↦ by rw [Matrix.mul_one, multiQuditX_mul, add_neg_cancel, multiQuditX_zero]
  simpa only [Matrix.toLpLin_one, LinearMap.id_apply, Matrix.one_mulVec, gramCorr_def] using
    inner_unnormCharVec_toEuclideanLin hX ψ χ₁ χ₂

/-- The character Fourier sum `∑_{c ∈ C} g(c) χ(c)` equals the real `gramEigenvalue C ψ χ`. -/
theorem sum_gramCorr_mul_eq_coe_gramEigenvalue (C : TauCeti.LinearCode (ZMod q) I)
    (ψ : (I → ZMod q) → ℂ) (χ : AddChar C ℂ) :
    ∑ c ∈ codewords C, gramCorr ψ c.1 * χ c = (gramEigenvalue C ψ χ : ℂ) := by
  classical
  have hself : ⟪unnormCharVec C ψ χ, unnormCharVec C ψ χ⟫_ℂ =
      ∑ c ∈ codewords C, gramCorr ψ c.1 * χ c := by simpa using inner_unnormCharVec C ψ χ χ
  rw [← hself, inner_self_eq_norm_sq_to_K, gramEigenvalue_def, ← hself,
    ← norm_sq_eq_re_inner (𝕜 := ℂ)]
  push_cast; rfl

/-- The squared norm of `unnormCharVec C ψ χ` equals `gramEigenvalue C ψ χ`. -/
theorem norm_sq_unnormCharVec_eq_gramEigenvalue (C : TauCeti.LinearCode (ZMod q) I)
    (ψ : (I → ZMod q) → ℂ) (χ : AddChar C ℂ) :
    ‖unnormCharVec C ψ χ‖ ^ 2 = gramEigenvalue C ψ χ := by
  classical
  have hself : ((‖unnormCharVec C ψ χ‖ ^ 2 : ℝ) : ℂ) = (gramEigenvalue C ψ χ : ℂ) := by
    simpa [inner_self_eq_norm_sq_to_K, sum_gramCorr_mul_eq_coe_gramEigenvalue] using
      inner_unnormCharVec C ψ χ χ
  exact_mod_cast hself

/-- Every Gram eigenvalue `gramEigenvalue C ψ χ` is nonnegative. -/
theorem gramEigenvalue_nonneg (C : TauCeti.LinearCode (ZMod q) I) (ψ : (I → ZMod q) → ℂ)
    (χ : AddChar C ℂ) : 0 ≤ gramEigenvalue C ψ χ := by
  rw [← norm_sq_unnormCharVec_eq_gramEigenvalue]; exact sq_nonneg _

end UnnormalizedCharacters

/-! ### Gram eigenvectors, spectrum, and trace identity -/

section GramEigenvectors

variable {q : ℕ} [Fact q.Prime] {I : Type*} [Finite I]

/-- Canonical character eigenvector `|v_χ⟩ = |C|^{-1/2} ∑_{c ∈ C} χ(c) |c⟩`. -/
def gramEigenvector (C : TauCeti.LinearCode (ZMod q) I) (χ : AddChar C ℂ) :
    EuclideanSpace ℂ C :=
  (((Real.sqrt (codewords C).card : ℂ))⁻¹) • WithLp.toLp 2 (fun c : C ↦ χ c)

theorem gramEigenvector_def (C : TauCeti.LinearCode (ZMod q) I) (χ : AddChar C ℂ) :
    gramEigenvector C χ =
      (((Real.sqrt (codewords C).card : ℂ))⁻¹) • WithLp.toLp 2 (fun c : C ↦ χ c) := by rfl

/-- Inner product of two Gram eigenvectors `gramEigenvector C χ₁` and `gramEigenvector C χ₂`. -/
theorem inner_gramEigenvector (C : TauCeti.LinearCode (ZMod q) I) [Fintype C]
    (χ₁ χ₂ : AddChar C ℂ) [Decidable (χ₁ = χ₂)] :
    ⟪gramEigenvector C χ₁, gramEigenvector C χ₂⟫_ℂ = if χ₁ = χ₂ then 1 else 0 := by
  rw [gramEigenvector_def, gramEigenvector_def, inner_smul_left, inner_smul_right,
    ← mul_assoc, conj_inv_sqrt, inv_sqrt_nat_sq_eq_inv]
  have hdot : ⟪WithLp.toLp 2 (fun c : C ↦ χ₁ c), WithLp.toLp 2 (fun c : C ↦ χ₂ c)⟫_ℂ =
      ∑ c ∈ codewords C, starRingEnd ℂ (χ₁ c) * χ₂ c := by
    rw [EuclideanSpace.inner_toLp_toLp, dotProduct, ← sum_codewords_eq_univ C]
    exact Finset.sum_congr rfl fun c _ ↦ by simp [mul_comm]
  rw [hdot, sum_addChar_conj_mul χ₁ χ₂]
  split_ifs with h
  · exact inv_mul_cancel₀ (card_codewords_ne_zero C)
  · rw [mul_zero]

/-- The family `{gramEigenvector C χ}` is orthonormal in `EuclideanSpace ℂ C`. -/
theorem orthonormal_gramEigenvector (C : TauCeti.LinearCode (ZMod q) I) [Fintype C] :
    Orthonormal ℂ (gramEigenvector C) := by
  classical
  rw [orthonormal_iff_ite]
  exact fun χ₁ χ₂ ↦ inner_gramEigenvector C χ₁ χ₂

private lemma fourier_expand_code_vec {C : TauCeti.LinearCode (ZMod q) I} [Fintype C]
    (x : C → ℂ) :
    x = ∑ χ ∈ dualChars C, ⟪gramEigenvector C χ, WithLp.toLp 2 x⟫_ℂ •
      (gramEigenvector C χ).ofLp := by
  classical
  ext c
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hcoeff : ∀ χ ∈ dualChars C,
      ⟪gramEigenvector C χ, WithLp.toLp 2 x⟫_ℂ * (gramEigenvector C χ).ofLp c =
        (((codewords C).card : ℂ))⁻¹ * ∑ c' ∈ codewords C, x c' * (χ⁻¹ c' * χ c) := by
    intro χ _
    have hα : ⟪gramEigenvector C χ, WithLp.toLp 2 x⟫_ℂ =
        ((Real.sqrt (codewords C).card : ℂ))⁻¹ * ∑ c' ∈ codewords C, χ⁻¹ c' * x c' := by
      rw [gramEigenvector_def, inner_smul_left, conj_inv_sqrt, EuclideanSpace.inner_toLp_toLp,
        dotProduct, ← sum_codewords_eq_univ C]
      simp only [Pi.star_apply, RCLike.star_def, ← addChar_inv_apply_eq_conj, mul_comm (x _)]
    have hvc : (gramEigenvector C χ).ofLp c = ((Real.sqrt (codewords C).card : ℂ))⁻¹ * χ c := rfl
    rw [hα, hvc, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c' _ ↦ ?_
    linear_combination (x c' * (χ⁻¹ c' * χ c)) * inv_sqrt_nat_sq_eq_inv (codewords C).card
  rw [Finset.sum_congr rfl hcoeff, ← Finset.mul_sum, Finset.sum_comm]
  have h1 : ∀ c' ∈ codewords C, (∑ χ ∈ dualChars C, x c' * (χ⁻¹ c' * χ c)) =
      if c' = c then x c' * ((codewords C).card : ℂ) else 0 := fun c' _ ↦ by
    rw [← Finset.mul_sum, sum_addChar_inv_mul_apply, mul_ite, mul_zero]
  rw [Finset.sum_congr rfl h1]
  simp only [Finset.sum_ite_eq', mem_codewords, ↓reduceIte]
  rw [mul_comm (x c), inv_mul_cancel_left₀ (card_codewords_ne_zero C)]

end GramEigenvectors

section GramSpectrum

variable {q : ℕ} [Fact q.Prime] {I : Type*} [Fintype I] [DecidableEq I]

/-- Eigenvalue equation `codewordGram C ψ *ᵥ v_χ = κ_χ • v_χ` (Lemma `lem:Gram eigenvalues`). -/
theorem codewordGram_mulVec_gramEigenvector (C : TauCeti.LinearCode (ZMod q) I) [Fintype C]
    (ψ : (I → ZMod q) → ℂ) (χ : AddChar C ℂ) :
    codewordGram C ψ *ᵥ (gramEigenvector C χ).ofLp =
      (gramEigenvalue C ψ χ : ℂ) • (gramEigenvector C χ).ofLp := by
  ext c
  simp only [gramEigenvector_def, PiLp.smul_apply, Pi.smul_apply, smul_eq_mul,
    mulVec, dotProduct, ← sum_codewords_eq_univ C]
  rw [sum_codewords_add_left c]
  have hterm : ∀ a ∈ codewords C,
      codewordGram C ψ c (c + a) * (((Real.sqrt (codewords C).card : ℂ))⁻¹ * χ (c + a)) =
        (((Real.sqrt (codewords C).card : ℂ))⁻¹ * χ c) * (gramCorr ψ a.1 * χ a) := fun a _ ↦ by
    rw [codewordGram_eq_translate, add_sub_cancel_left, codewordGram_apply, Submodule.coe_zero,
      ← gramCorr_def, AddChar.map_add_eq_mul]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_gramCorr_mul_eq_coe_gramEigenvalue]
  ring

/-- The Gram matrix `codewordGram C ψ` is positive definite iff every `gramEigenvalue C ψ χ` is
strictly positive. -/
theorem posDef_codewordGram_iff_forall_gramEigenvalue_pos
    (C : TauCeti.LinearCode (ZMod q) I) (ψ : (I → ZMod q) → ℂ) :
    (codewordGram C ψ).PosDef ↔ ∀ χ : AddChar C ℂ, 0 < gramEigenvalue C ψ χ := by
  classical
  let _ : Fintype C := Fintype.ofFinite C
  constructor
  · intro hG χ
    have hnorm : ‖gramEigenvector C χ‖ = 1 := (orthonormal_gramEigenvector C).norm_eq_one χ
    have hne : (gramEigenvector C χ).ofLp ≠ 0 := fun h0 ↦ by
      have hv0 : gramEigenvector C χ = 0 := WithLp.ofLp_injective _ (by simpa using h0)
      rw [hv0, norm_zero] at hnorm; exact zero_ne_one hnorm
    have hself : star (gramEigenvector C χ).ofLp ⬝ᵥ (gramEigenvector C χ).ofLp = 1 := by
      simpa [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct] using
        inner_gramEigenvector C χ χ
    have hpos := hG.re_dotProduct_pos hne
    rw [codewordGram_mulVec_gramEigenvector, dotProduct_smul, smul_eq_mul, hself, mul_one] at hpos
    simpa using hpos
  · intro hκ
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_codewordGram C ψ) fun x hx ↦ ?_
    let α : AddChar C ℂ → ℂ := fun χ ↦ ⟪gramEigenvector C χ, WithLp.toLp 2 x⟫_ℂ
    have hexpand := fourier_expand_code_vec (C := C) x
    have hmul : codewordGram C ψ *ᵥ x =
        ∑ χ ∈ dualChars C, (α χ * (gramEigenvalue C ψ χ : ℂ)) • (gramEigenvector C χ).ofLp := by
      conv_lhs => rw [hexpand]
      rw [mulVec_sum]
      exact Finset.sum_congr rfl fun χ _ ↦ by
        rw [mulVec_smul, codewordGram_mulVec_gramEigenvector, smul_smul]
    have hquad : star x ⬝ᵥ (codewordGram C ψ *ᵥ x) =
        ((∑ χ ∈ dualChars C, ‖α χ‖ ^ 2 * gramEigenvalue C ψ χ : ℝ) : ℂ) := by
      have hvx : WithLp.toLp 2 x = ∑ χ ∈ dualChars C, α χ • gramEigenvector C χ :=
        WithLp.ofLp_injective _ (by simpa [α] using hexpand)
      have hAvx : WithLp.toLp 2 (codewordGram C ψ *ᵥ x) =
          ∑ χ ∈ dualChars C, (α χ * (gramEigenvalue C ψ χ : ℂ)) • gramEigenvector C χ :=
        WithLp.ofLp_injective _ (by simpa using hmul)
      rw [dotProduct_comm, ← EuclideanSpace.inner_toLp_toLp, hvx, hAvx,
        (orthonormal_gramEigenvector C).inner_sum α _ (dualChars C)]
      push_cast
      refine Finset.sum_congr rfl fun χ _ ↦ ?_
      have hconj : starRingEnd ℂ (α χ) * α χ = (‖α χ‖ : ℂ) ^ 2 := by rw [RCLike.conj_mul]; rfl
      rw [← mul_assoc, hconj]
    obtain ⟨χ₀, hχ₀, hα₀⟩ : ∃ χ ∈ dualChars C, α χ ≠ 0 := by
      by_contra! hall
      dsimp only [α] at hall
      exact hx (by rw [hexpand]; exact Finset.sum_eq_zero fun χ hχ ↦ by simp [hall χ hχ])
    have hrealPos : 0 < ∑ χ ∈ dualChars C, ‖α χ‖ ^ 2 * gramEigenvalue C ψ χ :=
      Finset.sum_pos' (fun χ _ ↦ mul_nonneg (sq_nonneg _) (hκ χ).le)
        ⟨χ₀, hχ₀, mul_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hα₀)) (hκ χ₀)⟩
    rw [hquad]
    exact RCLike.pos_iff.mpr
      ⟨by rw [RCLike.re_eq_complex_re, Complex.ofReal_re]; exact hrealPos, rfl⟩

/-- Normalization of the correlation function at `0`: `gramCorr ψ 0 = 1`. -/
theorem gramCorr_zero {ψ : (I → ZMod q) → ℂ} (hψ : ∑ x : I → ZMod q, ‖ψ x‖ ^ 2 = 1) :
    gramCorr ψ 0 = 1 := by
  rw [gramCorr_def, inner_codewordState_self_eq_one hψ 0]

/-- Trace identity for the Gram spectrum: `∑_{χ ∈ \hat C} κ_χ = |C|`. -/
theorem sum_gramEigenvalue_eq_card (C : TauCeti.LinearCode (ZMod q) I)
    {ψ : (I → ZMod q) → ℂ} (hψ : ∑ x : I → ZMod q, ‖ψ x‖ ^ 2 = 1) :
    ∑ χ ∈ dualChars C, gramEigenvalue C ψ χ = ((codewords C).card : ℝ) := by
  have hsum :
      (∑ χ ∈ dualChars C, (gramEigenvalue C ψ χ : ℂ)) = ((codewords C).card : ℂ) := by
    simp_rw [← sum_gramCorr_mul_eq_coe_gramEigenvalue]
    rw [Finset.sum_comm]
    have hterm : ∀ c ∈ codewords C, (∑ χ ∈ dualChars C, gramCorr ψ c.1 * χ c) =
        if (0 : C) = c then gramCorr ψ 0 * ((codewords C).card : ℂ) else 0 := fun c _ ↦ by
      have h1 : (∑ χ ∈ dualChars C, gramCorr ψ c.1 * χ c) =
          gramCorr ψ c.1 * ∑ χ ∈ dualChars C, χ⁻¹ (0 : C) * χ c := by
        simp [Finset.mul_sum]
      rw [h1, sum_addChar_inv_mul_apply 0 c]
      split_ifs with h
      · rw [← h, Submodule.coe_zero]
      · rw [mul_zero]
    rw [Finset.sum_congr rfl hterm]; simp [gramCorr_zero hψ]
  exact_mod_cast hsum

end GramSpectrum

/-! ### Normalized character basis and projector resolution -/

section NormalizedCharacterBasis

variable {q : ℕ} [Fact q.Prime] {I : Type*} [Fintype I] [DecidableEq I]

/-- Normalized character basis vector `|χ⟩ = κ_χ^{-1/2} |χ̃⟩`. -/
def charVec (C : TauCeti.LinearCode (ZMod q) I) (ψ : (I → ZMod q) → ℂ) (χ : AddChar C ℂ) :
    EuclideanSpace ℂ (I → ZMod q) :=
  (((Real.sqrt (gramEigenvalue C ψ χ) : ℂ))⁻¹) • unnormCharVec C ψ χ

theorem charVec_def (C : TauCeti.LinearCode (ZMod q) I) (ψ : (I → ZMod q) → ℂ)
    (χ : AddChar C ℂ) :
    charVec C ψ χ = (((Real.sqrt (gramEigenvalue C ψ χ) : ℂ))⁻¹) • unnormCharVec C ψ χ := by
  rfl

/-- Every normalized character vector `charVec C ψ χ` lies in `codewordSpan C ψ`. -/
theorem charVec_mem_codewordSpan (C : TauCeti.LinearCode (ZMod q) I) (ψ : (I → ZMod q) → ℂ)
    (χ : AddChar C ℂ) :
    charVec C ψ χ ∈ codewordSpan C ψ := by
  rw [charVec_def]
  exact Submodule.smul_mem _ _ (unnormCharVec_mem_codewordSpan C ψ χ)

/-- Orthonormality of normalized character vectors when all Gram eigenvalues are positive. -/
theorem inner_charVec {C : TauCeti.LinearCode (ZMod q) I} {ψ : (I → ZMod q) → ℂ}
    (hκ : ∀ χ : AddChar C ℂ, 0 < gramEigenvalue C ψ χ)
    (χ₁ χ₂ : AddChar C ℂ) [Decidable (χ₁ = χ₂)] :
    ⟪charVec C ψ χ₁, charVec C ψ χ₂⟫_ℂ = if χ₁ = χ₂ then 1 else 0 := by
  rw [charVec_def, charVec_def, inner_smul_left, inner_smul_right,
    inner_unnormCharVec, sum_gramCorr_mul_eq_coe_gramEigenvalue, conj_inv_sqrt]
  split_ifs with h
  · subst h
    have hne : (gramEigenvalue C ψ χ₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hκ χ₁).ne'
    rw [← mul_assoc, inv_sqrt_sq_eq_inv (hκ χ₁).le, inv_mul_cancel₀ hne]
  · simp

/-- The family `{charVec C ψ χ}` is orthonormal when all Gram eigenvalues are positive. -/
theorem orthonormal_charVec {C : TauCeti.LinearCode (ZMod q) I} {ψ : (I → ZMod q) → ℂ}
    (hκ : ∀ χ : AddChar C ℂ, 0 < gramEigenvalue C ψ χ) :
    Orthonormal ℂ (charVec C ψ) := by
  classical
  rw [orthonormal_iff_ite]
  exact fun χ₁ χ₂ ↦ inner_charVec hκ χ₁ χ₂

/-- Overlap `⟨χ | ψ_c⟩ = √(κ_χ / |C|) χ⁻¹(c)`. -/
theorem inner_charVec_codewordState {C : TauCeti.LinearCode (ZMod q) I}
    {ψ : (I → ZMod q) → ℂ} {χ : AddChar C ℂ} (hχ : 0 < gramEigenvalue C ψ χ) (c : C) :
    ⟪charVec C ψ χ, WithLp.toLp 2 (codewordState ψ c.1)⟫_ℂ =
      (Real.sqrt (gramEigenvalue C ψ χ / (codewords C).card) : ℂ) * χ⁻¹ c := by
  rw [charVec_def, unnormCharVec_def, smul_smul, inner_smul_left, sum_inner]
  have hsum : (∑ b ∈ codewords C, ⟪(χ b) • WithLp.toLp 2 (codewordState ψ b.1),
      WithLp.toLp 2 (codewordState ψ c.1)⟫_ℂ) = (gramEigenvalue C ψ χ : ℂ) * χ⁻¹ c := by
    rw [sum_codewords_sub_left c]
    have hterm : ∀ a ∈ codewords C, ⟪(χ (c - a)) • WithLp.toLp 2 (codewordState ψ (c - a).1),
        WithLp.toLp 2 (codewordState ψ c.1)⟫_ℂ = χ⁻¹ c * (gramCorr ψ a.1 * χ a) := fun a _ ↦ by
      rw [inner_smul_left, ← addChar_inv_apply_eq_conj]
      have hinv : χ⁻¹ (c - a) = χ⁻¹ c * χ a := by
        rw [addChar_inv_apply_eq_neg, neg_sub, sub_eq_add_neg, AddChar.map_add_eq_mul,
          ← addChar_inv_apply_eq_neg, mul_comm]
      have hdot : ⟪WithLp.toLp 2 (codewordState ψ (c - a).1),
          WithLp.toLp 2 (codewordState ψ c.1)⟫_ℂ = gramCorr ψ a.1 := by
        rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm, inner_codewordState_translate,
          Submodule.coe_sub, sub_sub_cancel, gramCorr_def]
      rw [hinv, hdot]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_gramCorr_mul_eq_coe_gramEigenvalue,
      mul_comm]
  rw [hsum, starRingEnd_apply, star_mul', ← starRingEnd_apply, ← starRingEnd_apply,
    conj_inv_sqrt, conj_inv_sqrt, ← mul_assoc, inv_sqrt_mul_inv_sqrt_mul_eq_sqrt_div hχ]

/-- Fourier expansion of each codeword state in the normalized character basis. -/
theorem codewordState_eq_sum_charVec {C : TauCeti.LinearCode (ZMod q) I}
    {ψ : (I → ZMod q) → ℂ} (hκ : ∀ χ : AddChar C ℂ, 0 < gramEigenvalue C ψ χ) (c : C) :
    WithLp.toLp 2 (codewordState ψ c.1) = ∑ χ ∈ dualChars C,
      ((Real.sqrt (gramEigenvalue C ψ χ / (codewords C).card) : ℂ) * χ⁻¹ c) • charVec C ψ χ := by
  have hterm : ∀ χ ∈ dualChars C,
      ((Real.sqrt (gramEigenvalue C ψ χ / (codewords C).card) : ℂ) * χ⁻¹ c) • charVec C ψ χ =
        (((codewords C).card : ℂ))⁻¹ •
          ∑ b ∈ codewords C, (χ⁻¹ c * χ b) • WithLp.toLp 2 (codewordState ψ b.1) := fun χ _ ↦ by
    rw [charVec_def, unnormCharVec_def, smul_smul, smul_smul, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [smul_smul, smul_smul]; congr 1
    linear_combination (χ⁻¹ c * χ b) * sqrt_div_mul_inv_sqrt_sq (hκ χ) (codewords C).card
  rw [Finset.sum_congr rfl hterm, ← Finset.smul_sum, Finset.sum_comm]
  have h1 : ∀ b ∈ codewords C,
      (∑ χ ∈ dualChars C, (χ⁻¹ c * χ b) • WithLp.toLp 2 (codewordState ψ b.1)) =
        if c = b then ((codewords C).card : ℂ) • WithLp.toLp 2 (codewordState ψ b.1)
        else 0 := fun b _ ↦ by
    rw [← Finset.sum_smul, sum_addChar_inv_mul_apply]; split_ifs <;> simp
  rw [Finset.sum_congr rfl h1]; simp [smul_smul, inv_mul_cancel₀ (card_codewords_ne_zero C)]

/-- Projector resolution on `codewordSpan C ψ`: `∑_{χ ∈ \hat C} |χ⟩⟨χ| = P_W`. -/
theorem sum_proj_charVec_eq_projMatrix_codewordSpan {C : TauCeti.LinearCode (ZMod q) I}
    {ψ : (I → ZMod q) → ℂ} (hκ : ∀ χ : AddChar C ℂ, 0 < gramEigenvalue C ψ χ) :
    ∑ χ ∈ dualChars C, pureStateProjector (charVec C ψ χ).ofLp =
      projMatrix (codewordSpan C ψ) := by
  apply Matrix.toEuclideanLin.injective
  refine LinearMap.ext fun w ↦ ?_
  rw [map_sum, LinearMap.sum_apply, toEuclideanLin_projMatrix_apply, Finset.sum_congr rfl
    fun χ _ ↦ toEuclideanLin_pureStateProjector_apply _ w]
  symm
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (Submodule.sum_mem _ fun χ _ ↦ Submodule.smul_mem _ _ (charVec_mem_codewordSpan C ψ χ))
    fun z hz ↦ ?_
  have horth : ∀ χ : AddChar C ℂ,
      ⟪w - ∑ χ' ∈ dualChars C, ⟪charVec C ψ χ', w⟫_ℂ • charVec C ψ χ', charVec C ψ χ⟫_ℂ = 0 :=
    fun χ ↦ by
      rw [← inner_eq_zero_symm, inner_sub_right,
        (orthonormal_charVec hκ).inner_right_sum _ (mem_dualChars χ), sub_self]
  rw [codewordSpan_def] at hz
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ ha hb ↦ by rw [inner_add_right, ha, hb, add_zero])
    (fun a _ _ ha ↦ by rw [inner_smul_right, ha, mul_zero]) hz
  rintro _ ⟨c, rfl⟩
  dsimp only
  rw [codewordState_eq_sum_charVec hκ c, inner_sum]
  exact Finset.sum_eq_zero fun χ _ ↦ by rw [inner_smul_right, horth χ, mul_zero]

end NormalizedCharacterBasis

/-! ### Character-basis diagonalization of POVM operators -/

section CharacterDiagonalization

variable {q : ℕ} [Fact q.Prime] {I : Type*} [Fintype I] [DecidableEq I]

/-- Diagonal character coefficient `γ_V(χ) = Re ⟨χ | Π_V | χ⟩`. -/
def charDiagCoeff (C : TauCeti.LinearCode (ZMod q) I) (M : AffineFilteringPOVM I C)
    (ψ : (I → ZMod q) → ℂ) (V : Submodule (ZMod q) C) (χ : AddChar C ℂ) : ℝ :=
  RCLike.re ⟪charVec C ψ χ, Matrix.toEuclideanLin (M.subspaceOp V) (charVec C ψ χ)⟫_ℂ

theorem charDiagCoeff_def (C : TauCeti.LinearCode (ZMod q) I) (M : AffineFilteringPOVM I C)
    (ψ : (I → ZMod q) → ℂ) (V : Submodule (ZMod q) C) (χ : AddChar C ℂ) :
    charDiagCoeff C M ψ V χ =
      RCLike.re ⟪charVec C ψ χ, Matrix.toEuclideanLin (M.subspaceOp V) (charVec C ψ χ)⟫_ℂ := by
  rfl

/-- Nonnegativity of `charDiagCoeff` when `M.subspaceOp V` is positive semidefinite. -/
theorem charDiagCoeff_nonneg_of_posSemidef (C : TauCeti.LinearCode (ZMod q) I)
    (M : AffineFilteringPOVM I C) (ψ : (I → ZMod q) → ℂ) (V : Submodule (ZMod q) C)
    (χ : AddChar C ℂ) (hV : (M.subspaceOp V).PosSemidef) :
    0 ≤ charDiagCoeff C M ψ V χ := by
  rw [charDiagCoeff_def, inner_toEuclideanLin_eq_dotProduct]
  exact hV.re_dotProduct_nonneg _

/-- Nonnegativity of `charDiagCoeff` for feasible affine filtering POVMs. -/
theorem charDiagCoeff_nonneg_of_isFeasible {C : TauCeti.LinearCode (ZMod q) I}
    {M : AffineFilteringPOVM I C} {ψ : (I → ZMod q) → ℂ} (hM : M.IsFeasible ψ)
    {V : Submodule (ZMod q) C} (hV : V ∈ properCodeSubspaces C) (χ : AddChar C ℂ) :
    0 ≤ charDiagCoeff C M ψ V χ :=
  charDiagCoeff_nonneg_of_posSemidef C M ψ V χ (hM.posSemidef_subspaceOp hV)

private lemma inner_charVec_subspaceOp_charVec_raw {C : TauCeti.LinearCode (ZMod q) I}
    {M : AffineFilteringPOVM I C} {ψ : (I → ZMod q) → ℂ} {V : Submodule (ZMod q) C}
    (hκ : ∀ χ : AddChar C ℂ, 0 < gramEigenvalue C ψ χ)
    (hX : ∀ c : C, multiQuditX c.1 * M.subspaceOp V * multiQuditX (-c.1) = M.subspaceOp V)
    (χ₁ χ₂ : AddChar C ℂ) [Decidable (χ₁ = χ₂)] :
    ⟪charVec C ψ χ₁, Matrix.toEuclideanLin (M.subspaceOp V) (charVec C ψ χ₂)⟫_ℂ =
      if χ₁ = χ₂ then ((gramEigenvalue C ψ χ₁ : ℂ)⁻¹) * ∑ c ∈ codewords C,
        (star (codewordState ψ 0) ⬝ᵥ (M.subspaceOp V *ᵥ codewordState ψ c.1)) * χ₁ c
      else 0 := by
  rw [charVec_def, charVec_def, map_smul, inner_smul_left, inner_smul_right,
    inner_unnormCharVec_toEuclideanLin hX ψ χ₁ χ₂, conj_inv_sqrt]
  split_ifs with h
  · subst h; rw [← mul_assoc, inv_sqrt_sq_eq_inv (hκ χ₁).le]
  · simp

/-- Explicit Fourier formula for `charDiagCoeff C M ψ V χ`. -/
theorem charDiagCoeff_eq_inv_gramEigenvalue_mul_sum {C : TauCeti.LinearCode (ZMod q) I}
    {M : AffineFilteringPOVM I C} {ψ : (I → ZMod q) → ℂ} {V : Submodule (ZMod q) C}
    {χ : AddChar C ℂ} (hχ : 0 < gramEigenvalue C ψ χ)
    (hX : ∀ c : C, multiQuditX c.1 * M.subspaceOp V * multiQuditX (-c.1) = M.subspaceOp V) :
    charDiagCoeff C M ψ V χ = (gramEigenvalue C ψ χ)⁻¹ * RCLike.re (∑ c ∈ codewords C,
      (star (codewordState ψ 0) ⬝ᵥ (M.subspaceOp V *ᵥ codewordState ψ c.1)) * χ c) := by
  classical
  rw [charDiagCoeff_def, charVec_def, map_smul, inner_smul_left, inner_smul_right,
    inner_unnormCharVec_toEuclideanLin hX ψ χ χ, conj_inv_sqrt, ← mul_assoc,
    inv_sqrt_sq_eq_inv hχ.le]
  simp

/-- Matrix elements of an `X`-invariant Hermitian operator `M.subspaceOp V` are diagonal in the
normalized character basis. -/
theorem inner_charVec_subspaceOp_charVec {C : TauCeti.LinearCode (ZMod q) I}
    {M : AffineFilteringPOVM I C} {ψ : (I → ZMod q) → ℂ} {V : Submodule (ZMod q) C}
    (hκ : ∀ χ : AddChar C ℂ, 0 < gramEigenvalue C ψ χ)
    (hX : ∀ c : C, multiQuditX c.1 * M.subspaceOp V * multiQuditX (-c.1) = M.subspaceOp V)
    (hHerm : (M.subspaceOp V).IsHermitian)
    (χ₁ χ₂ : AddChar C ℂ) [Decidable (χ₁ = χ₂)] :
    ⟪charVec C ψ χ₁, Matrix.toEuclideanLin (M.subspaceOp V) (charVec C ψ χ₂)⟫_ℂ =
      if χ₁ = χ₂ then (charDiagCoeff C M ψ V χ₁ : ℂ) else 0 := by
  by_cases h : χ₁ = χ₂
  · subst h
    have hconj : starRingEnd ℂ
          ⟪charVec C ψ χ₁, Matrix.toEuclideanLin (M.subspaceOp V) (charVec C ψ χ₁)⟫_ℂ =
        ⟪charVec C ψ χ₁, Matrix.toEuclideanLin (M.subspaceOp V) (charVec C ψ χ₁)⟫_ℂ := by
      rw [inner_conj_symm]
      exact (Matrix.isSymmetric_toEuclideanLin_iff.mpr hHerm) (charVec C ψ χ₁) (charVec C ψ χ₁)
    have him :
        (⟪charVec C ψ χ₁, Matrix.toEuclideanLin (M.subspaceOp V) (charVec C ψ χ₁)⟫_ℂ).im = 0 := by
      have him2 := congrArg Complex.im hconj; simp only [Complex.conj_im] at him2; linarith
    simp only [↓reduceIte, charDiagCoeff_def]; exact Complex.ext rfl (by simp [him])
  · rw [inner_charVec_subspaceOp_charVec_raw hκ hX χ₁ χ₂]; simp [h]

/-- Compressed diagonalization `P_W Π_V P_W = ∑_{χ ∈ \hat C} γ_V(χ) |χ⟩⟨χ|`. -/
theorem projMatrix_mul_subspaceOp_mul_projMatrix_eq_sum_charVec
    {C : TauCeti.LinearCode (ZMod q) I} {M : AffineFilteringPOVM I C}
    {ψ : (I → ZMod q) → ℂ} {V : Submodule (ZMod q) C}
    (hκ : ∀ χ : AddChar C ℂ, 0 < gramEigenvalue C ψ χ)
    (hX : ∀ c : C, multiQuditX c.1 * M.subspaceOp V * multiQuditX (-c.1) = M.subspaceOp V)
    (hHerm : (M.subspaceOp V).IsHermitian) :
    projMatrix (codewordSpan C ψ) * M.subspaceOp V * projMatrix (codewordSpan C ψ) =
      ∑ χ ∈ dualChars C,
        (charDiagCoeff C M ψ V χ : ℂ) • pureStateProjector (charVec C ψ χ).ofLp := by
  classical
  apply Matrix.toEuclideanLin.injective
  refine LinearMap.ext fun w ↦ ?_
  change Matrix.toLpLin 2 2
      (projMatrix (codewordSpan C ψ) * M.subspaceOp V * projMatrix (codewordSpan C ψ)) w = _
  rw [Matrix.toLpLin_mul_same, Matrix.toLpLin_mul_same]
  change Matrix.toEuclideanLin (projMatrix (codewordSpan C ψ))
      (Matrix.toEuclideanLin (M.subspaceOp V)
        (Matrix.toEuclideanLin (projMatrix (codewordSpan C ψ)) w)) = _
  rw [← sum_proj_charVec_eq_projMatrix_codewordSpan hκ, map_sum, map_sum]
  simp only [LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    toEuclideanLin_pureStateProjector_apply]
  refine Finset.sum_congr rfl fun χ₁ _ ↦ ?_
  rw [map_sum, inner_sum]
  have hterm : ∀ χ₂ ∈ dualChars C, ⟪charVec C ψ χ₁,
        Matrix.toEuclideanLin (M.subspaceOp V) (⟪charVec C ψ χ₂, w⟫_ℂ • charVec C ψ χ₂)⟫_ℂ =
      if χ₁ = χ₂ then (charDiagCoeff C M ψ V χ₁ : ℂ) * ⟪charVec C ψ χ₁, w⟫_ℂ else 0 := by
    intro χ₂ _
    rw [map_smul, inner_smul_right, inner_charVec_subspaceOp_charVec hκ hX hHerm χ₁ χ₂]
    split_ifs with h <;> simp [h, mul_comm]
  rw [Finset.sum_congr rfl hterm]; simp [smul_smul]

/-- Lemma `lem: povm subspace diagonal character basis`: an `X`-invariant Hermitian operator
`M.subspaceOp V` acting on `codewordSpan C ψ` equals `∑_{χ ∈ \hat C} γ_V(χ) |χ⟩⟨χ|`. -/
theorem subspaceOp_eq_sum_charVec_of_actsOnSubspace {C : TauCeti.LinearCode (ZMod q) I}
    {M : AffineFilteringPOVM I C} {ψ : (I → ZMod q) → ℂ} {V : Submodule (ZMod q) C}
    (hκ : ∀ χ : AddChar C ℂ, 0 < gramEigenvalue C ψ χ)
    (hX : ∀ c : C, multiQuditX c.1 * M.subspaceOp V * multiQuditX (-c.1) = M.subspaceOp V)
    (hHerm : (M.subspaceOp V).IsHermitian)
    (hact : ActsOnSubspace (codewordSpan C ψ) (M.subspaceOp V)) :
    M.subspaceOp V =
      ∑ χ ∈ dualChars C,
        (charDiagCoeff C M ψ V χ : ℂ) • pureStateProjector (charVec C ψ χ).ofLp := by
  rw [← (actsOnSubspace_iff_projMatrix_mul_eq _ _).mp hact]
  exact projMatrix_mul_subspaceOp_mul_projMatrix_eq_sum_charVec hκ hX hHerm

/-- Lemma `lem: povm subspace diagonal character basis` for a feasible POVM `M`: every
`M.subspaceOp V` (`V ∈ properCodeSubspaces C`) acting on `codewordSpan C ψ` is diagonal in the
character basis. -/
theorem subspaceOp_eq_sum_charVec_of_isFeasible {C : TauCeti.LinearCode (ZMod q) I}
    {M : AffineFilteringPOVM I C} {ψ : (I → ZMod q) → ℂ}
    (hκ : ∀ χ : AddChar C ℂ, 0 < gramEigenvalue C ψ χ) (hM : M.IsFeasible ψ)
    (hX : ∀ V ∈ properCodeSubspaces C, ∀ c : C,
      multiQuditX c.1 * M.subspaceOp V * multiQuditX (-c.1) = M.subspaceOp V)
    (hact : ∀ V ∈ properCodeSubspaces C, ActsOnSubspace (codewordSpan C ψ) (M.subspaceOp V))
    {V : Submodule (ZMod q) C} (hV : V ∈ properCodeSubspaces C) :
    M.subspaceOp V =
      ∑ χ ∈ dualChars C,
        (charDiagCoeff C M ψ V χ : ℂ) • pureStateProjector (charVec C ψ χ).ofLp :=
  subspaceOp_eq_sum_charVec_of_actsOnSubspace hκ (hX V hV)
    (hM.posSemidef_subspaceOp hV).isHermitian (hact V hV)

/-- Lemma `lem: pi_e diagonal form`: under `M.IsFeasible ψ`, `X`-invariance, and positive Gram
eigenvalues, `P_W Π_e P_W = ∑_{χ ∈ \hat C} (1 - ∑_V γ_V(χ)) |χ⟩⟨χ|`. -/
theorem projMatrix_mul_erasure_mul_projMatrix_eq_sum_charVec
    {C : TauCeti.LinearCode (ZMod q) I} {M : AffineFilteringPOVM I C} {ψ : (I → ZMod q) → ℂ}
    (hκ : ∀ χ : AddChar C ℂ, 0 < gramEigenvalue C ψ χ) (hM : M.IsFeasible ψ)
    (hX : ∀ V ∈ properCodeSubspaces C, ∀ c : C,
      multiQuditX c.1 * M.subspaceOp V * multiQuditX (-c.1) = M.subspaceOp V) :
    projMatrix (codewordSpan C ψ) * M.«Π_e» * projMatrix (codewordSpan C ψ) =
      ∑ χ ∈ dualChars C,
        ((1 - ∑ V ∈ properCodeSubspaces C, charDiagCoeff C M ψ V χ : ℝ) : ℂ) •
          pureStateProjector (charVec C ψ χ).ofLp := by
  have heras : M.«Π_e» = 1 - ∑ V ∈ properCodeSubspaces C, M.subspaceOp V :=
    eq_sub_of_add_eq' hM.sum_subspaceOp_add_erasure
  have hsub : ∀ V ∈ properCodeSubspaces C,
      projMatrix (codewordSpan C ψ) * M.subspaceOp V * projMatrix (codewordSpan C ψ) =
        ∑ χ ∈ dualChars C,
          (charDiagCoeff C M ψ V χ : ℂ) • pureStateProjector (charVec C ψ χ).ofLp :=
    fun V hV ↦ projMatrix_mul_subspaceOp_mul_projMatrix_eq_sum_charVec hκ (hX V hV)
      (hM.posSemidef_subspaceOp hV).isHermitian
  rw [heras, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, projMatrix_mul_projMatrix,
    Finset.mul_sum, Finset.sum_mul, Finset.sum_congr rfl hsub, Finset.sum_comm,
    ← sum_proj_charVec_eq_projMatrix_codewordSpan hκ, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun χ _ ↦ ?_
  nth_rw 1 [← one_smul ℂ (pureStateProjector (charVec C ψ χ).ofLp)]
  rw [← Finset.sum_smul, ← sub_smul]; push_cast; rfl

/-- Diagonal character-constraint bound `∑_{V < ⊤} γ_V(χ) ≤ 1` from `(SDP chracter)`. -/
theorem sum_charDiagCoeff_le_one {C : TauCeti.LinearCode (ZMod q) I}
    {M : AffineFilteringPOVM I C} {ψ : (I → ZMod q) → ℂ} (hM : M.IsFeasible ψ) :
    ∀ χ : AddChar C ℂ, ∑ V ∈ properCodeSubspaces C, charDiagCoeff C M ψ V χ ≤ 1 := by
  intro χ
  have hcomp : (∑ V ∈ properCodeSubspaces C, charDiagCoeff C M ψ V χ) +
      RCLike.re ⟪charVec C ψ χ, Matrix.toEuclideanLin M.«Π_e» (charVec C ψ χ)⟫_ℂ =
      ‖charVec C ψ χ‖ ^ 2 := by
    have h1 := congrArg (fun A : Matrix (I → ZMod q) (I → ZMod q) ℂ ↦
        RCLike.re ⟪charVec C ψ χ, Matrix.toEuclideanLin A (charVec C ψ χ)⟫_ℂ)
      hM.sum_subspaceOp_add_erasure
    simp only [map_add, map_sum, LinearMap.add_apply, LinearMap.sum_apply,
      inner_add_right, inner_sum, Matrix.toLpLin_one, LinearMap.id_apply] at h1
    rwa [← norm_sq_eq_re_inner (𝕜 := ℂ)] at h1
  have he : 0 ≤ RCLike.re ⟪charVec C ψ χ, Matrix.toEuclideanLin M.«Π_e» (charVec C ψ χ)⟫_ℂ := by
    rw [inner_toEuclideanLin_eq_dotProduct]; exact hM.posSemidef_erasure.re_dotProduct_nonneg _
  have hnorm : ‖charVec C ψ χ‖ ^ 2 ≤ 1 := by
    rw [charVec_def, norm_smul, mul_pow]
    have hinv : ‖((Real.sqrt (gramEigenvalue C ψ χ) : ℂ))⁻¹‖ ^ 2 =
        (Real.sqrt (gramEigenvalue C ψ χ))⁻¹ ^ 2 := by simp
    rw [hinv, norm_sq_unnormCharVec_eq_gramEigenvalue, inv_pow,
      Real.sq_sqrt (gramEigenvalue_nonneg C ψ χ)]
    by_cases hpos : 0 < gramEigenvalue C ψ χ
    · rw [inv_mul_cancel₀ hpos.ne']
    · simp [le_antisymm (not_lt.mp hpos) (gramEigenvalue_nonneg C ψ χ)]
  linarith

end CharacterDiagonalization

end

end Papers.arxiv_2606_07852
