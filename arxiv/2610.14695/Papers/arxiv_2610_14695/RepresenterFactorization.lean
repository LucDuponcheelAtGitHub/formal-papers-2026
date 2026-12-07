module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Bücker, "The price of a weak shadow
   variable: inference under nonignorable missingness as relevance vanishes", arXiv:2610.14695
   (v3), https://arxiv.org/abs/2610.14695. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.Analysis.Matrix.Perturbation
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import Mathlib.Data.Matrix.Block
public import Papers.arxiv_2610_14695.RepresenterSetup

import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Design Matrix Factorization, Cancellation, and Relevance Orders

This module formalizes Sections 5.2–5.3 and Appendix C.3 of Michael
Bücker's "The price of a weak shadow variable: inference under nonignorable missingness as relevance
vanishes" (`arXiv:2610.14695v3`):

- **Design matrix factorization & exact cancellation** (Lemma 5.1,
  Appendix Lemma C.2, eq. (16)): block factorization `M = M_tilde * D(ρ)`,
  `v = D(ρ) *ᵥ v_tilde`, `Θ = D(ρ)⁻¹ * M_tilde⁻¹ * r`, and exact cancellation of `ρ` in
  `q = M⁻¹ᵀ *ᵥ v = M_tilde⁻¹ᵀ *ᵥ v_tilde`.
- **Relevance orders** (Theorem 5.1, eq. (17)): singular value identity
  `σ_min(A) = ‖A⁻¹‖⁻¹`, two-sided bounds `σ_min(M) ≍ ρ`, `σ_max(M) ≍ 1`, `cond(M) ≍ ρ⁻¹`,
  `‖Θ‖ ≍ ρ⁻¹`, `‖q_λ - q‖ ≤ C λ / ρ`, and two-sided `‖G_λ(β₀)‖ ≍ λ / ρ`.

All theorems are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2610_14695

open Filter MeasureTheory ProbabilityTheory Real Set Matrix
open scoped Topology ProbabilityTheory

/-! ### 1. Design Matrix Factorization and Exact Cancellation -/

section DesignFactorization

/-- Partitioned sieve `b = (b₀, Z · k)` on `Fin d₁ ⊕ Fin d₂` with `Z = relevanceParam ρ S ν`. -/
@[expose] noncomputable def relevanceSieve {Ω : Type*} {d₁ d₂ : ℕ} (ρ : ℝ) (S ν : Ω → ℝ)
    (b₀ : Ω → Fin d₁ → ℝ) (k : Ω → Fin d₂ → ℝ) (ω : Ω) : Fin d₁ ⊕ Fin d₂ → ℝ :=
  Sum.elim (b₀ ω) (fun j ↦ relevanceParam ρ S ν ω * k ω j)

theorem relevanceSieve_def {Ω : Type*} {d₁ d₂ : ℕ} (ρ : ℝ) (S ν : Ω → ℝ)
    (b₀ : Ω → Fin d₁ → ℝ) (k : Ω → Fin d₂ → ℝ) :
    relevanceSieve ρ S ν b₀ k =
      fun ω ↦ Sum.elim (b₀ ω) (fun j ↦ relevanceParam ρ S ν ω * k ω j) := rfl

@[simp, grind =]
theorem relevanceSieve_inl {Ω : Type*} {d₁ d₂ : ℕ} (ρ : ℝ) (S ν : Ω → ℝ)
    (b₀ : Ω → Fin d₁ → ℝ) (k : Ω → Fin d₂ → ℝ) (ω : Ω) (i : Fin d₁) :
    relevanceSieve ρ S ν b₀ k ω (Sum.inl i) = b₀ ω i := rfl

@[simp, grind =]
theorem relevanceSieve_inr {Ω : Type*} {d₁ d₂ : ℕ} (ρ : ℝ) (S ν : Ω → ℝ)
    (b₀ : Ω → Fin d₁ → ℝ) (k : Ω → Fin d₂ → ℝ) (ω : Ω) (j : Fin d₂) :
    relevanceSieve ρ S ν b₀ k ω (Sum.inr j) = relevanceParam ρ S ν ω * k ω j := rfl

/-- The `ρ`-free factored design matrix $\tilde{M}$ (Lemma 5.1), replacing `Z`
with `S` in the second block of columns. -/
@[expose] noncomputable def tildeDesignMatrix {Ω : Type*} {d₁ d₂ : ℕ} [MeasurableSpace Ω]
    (P : Measure Ω) (R : Ω → ℝ) (a : Ω → Fin d₁ ⊕ Fin d₂ → ℝ) (b₀ : Ω → Fin d₁ → ℝ)
    (k : Ω → Fin d₂ → ℝ) (S : Ω → ℝ) : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ :=
  Matrix.fromBlocks
    (Matrix.of fun i j ↦ ∫ ω, R ω * a ω (Sum.inl i) * b₀ ω j ∂P)
    (Matrix.of fun i j ↦ ∫ ω, R ω * a ω (Sum.inl i) * (S ω * k ω j) ∂P)
    (Matrix.of fun i j ↦ ∫ ω, R ω * a ω (Sum.inr i) * b₀ ω j ∂P)
    (Matrix.of fun i j ↦ ∫ ω, R ω * a ω (Sum.inr i) * (S ω * k ω j) ∂P)

theorem tildeDesignMatrix_def {Ω : Type*} {d₁ d₂ : ℕ} [MeasurableSpace Ω] (P : Measure Ω)
    (R : Ω → ℝ) (a : Ω → Fin d₁ ⊕ Fin d₂ → ℝ) (b₀ : Ω → Fin d₁ → ℝ) (k : Ω → Fin d₂ → ℝ)
    (S : Ω → ℝ) :
    tildeDesignMatrix P R a b₀ k S =
      Matrix.fromBlocks
        (Matrix.of fun i j ↦ ∫ ω, R ω * a ω (Sum.inl i) * b₀ ω j ∂P)
        (Matrix.of fun i j ↦ ∫ ω, R ω * a ω (Sum.inl i) * (S ω * k ω j) ∂P)
        (Matrix.of fun i j ↦ ∫ ω, R ω * a ω (Sum.inr i) * b₀ ω j ∂P)
        (Matrix.of fun i j ↦ ∫ ω, R ω * a ω (Sum.inr i) * (S ω * k ω j) ∂P) := rfl

/-- The `ρ`-free factored missing-sieve mean $\tilde{v}$ (eq. (16)). -/
@[expose] noncomputable def tildeMissingSieveMean {Ω : Type*} {d₁ d₂ : ℕ} [MeasurableSpace Ω]
    (P : Measure Ω) (R : Ω → ℝ) (b₀ : Ω → Fin d₁ → ℝ) (k : Ω → Fin d₂ → ℝ) (S : Ω → ℝ) :
    Fin d₁ ⊕ Fin d₂ → ℝ :=
  Sum.elim (fun j ↦ ∫ ω, (1 - R ω) * b₀ ω j ∂P)
    (fun j ↦ ∫ ω, (1 - R ω) * (S ω * k ω j) ∂P)

theorem tildeMissingSieveMean_def {Ω : Type*} {d₁ d₂ : ℕ} [MeasurableSpace Ω] (P : Measure Ω)
    (R : Ω → ℝ) (b₀ : Ω → Fin d₁ → ℝ) (k : Ω → Fin d₂ → ℝ) (S : Ω → ℝ) :
    tildeMissingSieveMean P R b₀ k S =
      Sum.elim (fun j ↦ ∫ ω, (1 - R ω) * b₀ ω j ∂P)
        (fun j ↦ ∫ ω, (1 - R ω) * (S ω * k ω j) ∂P) := rfl

/-- Block scaling matrix $D(\rho) = \mathrm{diag}(I_{d_1}, \rho I_{d_2})$. -/
@[expose] noncomputable def relevanceScaleMatrix (d₁ d₂ : ℕ) (ρ : ℝ) :
    Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ :=
  Matrix.fromBlocks (1 : Matrix (Fin d₁) (Fin d₁) ℝ) 0 0
    (ρ • (1 : Matrix (Fin d₂) (Fin d₂) ℝ))

theorem relevanceScaleMatrix_def (d₁ d₂ : ℕ) (ρ : ℝ) :
    relevanceScaleMatrix d₁ d₂ ρ =
      Matrix.fromBlocks (1 : Matrix (Fin d₁) (Fin d₁) ℝ) 0 0
        (ρ • (1 : Matrix (Fin d₂) (Fin d₂) ℝ)) := rfl

@[simp]
theorem transpose_relevanceScaleMatrix (d₁ d₂ : ℕ) (ρ : ℝ) :
    (relevanceScaleMatrix d₁ d₂ ρ)ᵀ = relevanceScaleMatrix d₁ d₂ ρ := by
  simp [relevanceScaleMatrix_def, Matrix.fromBlocks_transpose]

@[simp]
theorem relevanceScaleMatrix_mul (d₁ d₂ : ℕ) (ρ₁ ρ₂ : ℝ) :
    relevanceScaleMatrix d₁ d₂ ρ₁ * relevanceScaleMatrix d₁ d₂ ρ₂ =
      relevanceScaleMatrix d₁ d₂ (ρ₁ * ρ₂) := by
  simp [relevanceScaleMatrix_def, Matrix.fromBlocks_multiply, smul_smul, mul_comm]

@[simp]
theorem relevanceScaleMatrix_one (d₁ d₂ : ℕ) :
    relevanceScaleMatrix d₁ d₂ 1 = (1 : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ) := by
  simp [relevanceScaleMatrix_def, Matrix.fromBlocks_one]

@[simp]
theorem relevanceScaleMatrix_mulVec_inl (d₁ d₂ : ℕ) (ρ : ℝ) (v : Fin d₁ ⊕ Fin d₂ → ℝ)
    (i : Fin d₁) :
    (relevanceScaleMatrix d₁ d₂ ρ *ᵥ v) (Sum.inl i) = v (Sum.inl i) := by
  rw [relevanceScaleMatrix_def, Matrix.fromBlocks_mulVec]; simp

@[simp]
theorem relevanceScaleMatrix_mulVec_inr (d₁ d₂ : ℕ) (ρ : ℝ) (v : Fin d₁ ⊕ Fin d₂ → ℝ)
    (j : Fin d₂) :
    (relevanceScaleMatrix d₁ d₂ ρ *ᵥ v) (Sum.inr j) = ρ * v (Sum.inr j) := by
  rw [relevanceScaleMatrix_def, Matrix.fromBlocks_mulVec]; simp [Matrix.smul_mulVec]

@[simp]
theorem relevanceScaleMatrix_mul_inl {κ : Type*} (d₁ d₂ : ℕ) (ρ : ℝ)
    (A : Matrix (Fin d₁ ⊕ Fin d₂) κ ℝ) (i : Fin d₁) (j : κ) :
    (relevanceScaleMatrix d₁ d₂ ρ * A) (Sum.inl i) j = A (Sum.inl i) j := by
  rw [relevanceScaleMatrix_def, Matrix.mul_apply, Fintype.sum_sum_type]; simp [Matrix.one_apply]

@[simp]
theorem relevanceScaleMatrix_mul_inr {κ : Type*} (d₁ d₂ : ℕ) (ρ : ℝ)
    (A : Matrix (Fin d₁ ⊕ Fin d₂) κ ℝ) (i : Fin d₂) (j : κ) :
    (relevanceScaleMatrix d₁ d₂ ρ * A) (Sum.inr i) j = ρ * A (Sum.inr i) j := by
  rw [relevanceScaleMatrix_def, Matrix.mul_apply, Fintype.sum_sum_type]; simp [Matrix.one_apply]

theorem isUnit_relevanceScaleMatrix (d₁ d₂ : ℕ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    IsUnit (relevanceScaleMatrix d₁ d₂ ρ) := by
  rw [relevanceScaleMatrix_def, Matrix.isUnit_fromBlocks_zero₂₁]
  refine ⟨isUnit_one, isUnit_iff_exists_inv.mpr ⟨ρ⁻¹ • 1, ?_⟩⟩
  simp [smul_smul, hρ]

theorem inv_relevanceScaleMatrix (d₁ d₂ : ℕ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    (relevanceScaleMatrix d₁ d₂ ρ)⁻¹ = relevanceScaleMatrix d₁ d₂ ρ⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [relevanceScaleMatrix_mul, mul_inv_cancel₀ hρ, relevanceScaleMatrix_one]

/-- **Factorization of the design matrix** (Lemma 5.1, Appendix Lemma C.2):
`designMatrix P R a (relevanceSieve ρ S ν b₀ k) = tildeDesignMatrix P R a b₀ k S *
relevanceScaleMatrix d₁ d₂ ρ`. -/
theorem designMatrix_eq_tildeDesignMatrix_mul {Ω : Type*} {d₁ d₂ : ℕ} [MeasurableSpace Ω]
    {P : Measure Ω} (ρ : ℝ) {R S ν : Ω → ℝ} {a : Ω → Fin d₁ ⊕ Fin d₂ → ℝ}
    {b₀ : Ω → Fin d₁ → ℝ} {k : Ω → Fin d₂ → ℝ}
    (hν_indep : ν ⟂ᵢ[P] (fun ω ↦ (R ω, a ω, k ω)))
    (hν_int : Integrable ν P) (hν_mean : ∫ ω, ν ω ∂P = 0)
    (hRak_int : ∀ i j, Integrable (fun ω ↦ R ω * a ω i * k ω j) P)
    (hRaSk_int : ∀ i j, Integrable (fun ω ↦ R ω * a ω i * (S ω * k ω j)) P) :
    designMatrix P R a (relevanceSieve ρ S ν b₀ k) =
      tildeDesignMatrix P R a b₀ k S * relevanceScaleMatrix d₁ d₂ ρ := by
  have h_inr (i : Fin d₁ ⊕ Fin d₂) (j : Fin d₂) :
      ∫ ω, R ω * a ω i * (relevanceParam ρ S ν ω * k ω j) ∂P =
        ρ * ∫ ω, R ω * a ω i * (S ω * k ω j) ∂P := by
    let g : ℝ × (Fin d₁ ⊕ Fin d₂ → ℝ) × (Fin d₂ → ℝ) → ℝ := fun p ↦ p.1 * p.2.1 i * p.2.2 j
    have hg : Measurable g := by dsimp only [g]; fun_prop
    obtain ⟨hνg_int, hνg_zero⟩ :=
      integral_relevanceNoise_mul_eq_zero hν_indep hν_int hν_mean hg (hRak_int i j)
    have hsplit : (fun ω ↦ R ω * a ω i * (relevanceParam ρ S ν ω * k ω j)) =
        fun ω ↦ ρ * (R ω * a ω i * (S ω * k ω j)) +
          Real.sqrt (1 - ρ ^ 2) * (ν ω * (R ω * a ω i * k ω j)) := by
      ext ω; simp only [relevanceParam_apply]; ring
    rw [hsplit, integral_add ((hRaSk_int i j).const_mul ρ) (hνg_int.const_mul _),
      integral_const_mul, integral_const_mul, hνg_zero, mul_zero, add_zero]
  rw [tildeDesignMatrix_def, relevanceScaleMatrix_def, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_one, Matrix.mul_zero, add_zero, zero_add, Matrix.mul_smul]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp only [designMatrix_apply, relevanceSieve_inl, relevanceSieve_inr,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  · exact h_inr _ _
  · exact h_inr _ _

/-- Factorization of the missingness-weighted sieve mean `v = D(ρ) *ᵥ v_tilde`. -/
theorem missingSieveMean_eq_relevanceScaleMatrix_mulVec {Ω : Type*} {d₁ d₂ : ℕ}
    [MeasurableSpace Ω] {P : Measure Ω} (ρ : ℝ) {R S ν : Ω → ℝ}
    {b₀ : Ω → Fin d₁ → ℝ} {k : Ω → Fin d₂ → ℝ}
    (hν_indep : ν ⟂ᵢ[P] (fun ω ↦ (R ω, k ω)))
    (hν_int : Integrable ν P) (hν_mean : ∫ ω, ν ω ∂P = 0)
    (hRk_int : ∀ j, Integrable (fun ω ↦ (1 - R ω) * k ω j) P)
    (hRSk_int : ∀ j, Integrable (fun ω ↦ (1 - R ω) * (S ω * k ω j)) P) :
    missingSieveMean P R (relevanceSieve ρ S ν b₀ k) =
      relevanceScaleMatrix d₁ d₂ ρ *ᵥ tildeMissingSieveMean P R b₀ k S := by
  ext j
  rcases j with j | j
  · simp [tildeMissingSieveMean_def]
  · simp only [relevanceScaleMatrix_mulVec_inr, missingSieveMean_apply, relevanceSieve_inr,
      tildeMissingSieveMean_def, Sum.elim_inr]
    let g : ℝ × (Fin d₂ → ℝ) → ℝ := fun p ↦ (1 - p.1) * p.2 j
    have hg : Measurable g :=
      (measurable_const.sub measurable_fst).mul ((measurable_pi_apply _).comp measurable_snd)
    obtain ⟨hνg_int, hνg_zero⟩ :=
      integral_relevanceNoise_mul_eq_zero hν_indep hν_int hν_mean hg (hRk_int j)
    have hsplit : (fun ω ↦ (1 - R ω) * (relevanceParam ρ S ν ω * k ω j)) =
        fun ω ↦ ρ * ((1 - R ω) * (S ω * k ω j)) +
          Real.sqrt (1 - ρ ^ 2) * (ν ω * ((1 - R ω) * k ω j)) := by
      ext ω; simp only [relevanceParam_apply]; ring
    rw [hsplit, integral_add ((hRSk_int j).const_mul ρ) (hνg_int.const_mul _),
      integral_const_mul, integral_const_mul, hνg_zero, mul_zero, add_zero]

/-- Factorization of `Θ(β) = D(ρ)⁻¹ * M_tilde⁻¹ * r(β)` for `ρ ≠ 0` and nonsingular `M_tilde`. -/
theorem representerCoeff_eq_inv_relevanceScaleMatrix_mul {Ω κ B : Type*} {d₁ d₂ : ℕ}
    [MeasurableSpace Ω] {P : Measure Ω} {ρ : ℝ} (hρ : ρ ≠ 0) {R S ν : Ω → ℝ}
    {a : Ω → Fin d₁ ⊕ Fin d₂ → ℝ} {b₀ : Ω → Fin d₁ → ℝ} {k : Ω → Fin d₂ → ℝ}
    {ψ : Ω → B → κ → ℝ} (β : B)
    (hM_eq : designMatrix P R a (relevanceSieve ρ S ν b₀ k) =
      tildeDesignMatrix P R a b₀ k S * relevanceScaleMatrix d₁ d₂ ρ)
    (hM_tilde : IsUnit (tildeDesignMatrix P R a b₀ k S)) :
    IsUnit (designMatrix P R a (relevanceSieve ρ S ν b₀ k)) ∧
      representerCoeff P R a (relevanceSieve ρ S ν b₀ k) ψ β =
        (relevanceScaleMatrix d₁ d₂ ρ)⁻¹ * (tildeDesignMatrix P R a b₀ k S)⁻¹ *
          rhsMatrix P R a ψ β := by
  refine ⟨hM_eq ▸ hM_tilde.mul (isUnit_relevanceScaleMatrix d₁ d₂ hρ), ?_⟩
  rw [representerCoeff_def, hM_eq, Matrix.mul_inv_rev, Matrix.mul_assoc]

/-- **Exact cancellation** (eq. (16)): `q = M⁻¹ᵀ *ᵥ v = M_tilde⁻¹ᵀ *ᵥ v_tilde`
is completely independent of the relevance parameter `ρ`. -/
theorem representerWeight_eq_free_of_rho {Ω : Type*} {d₁ d₂ : ℕ} [MeasurableSpace Ω]
    {P : Measure Ω} {ρ : ℝ} (hρ : ρ ≠ 0) {R S ν : Ω → ℝ}
    {a : Ω → Fin d₁ ⊕ Fin d₂ → ℝ} {b₀ : Ω → Fin d₁ → ℝ} {k : Ω → Fin d₂ → ℝ}
    (hM_eq : designMatrix P R a (relevanceSieve ρ S ν b₀ k) =
      tildeDesignMatrix P R a b₀ k S * relevanceScaleMatrix d₁ d₂ ρ)
    (hv_eq : missingSieveMean P R (relevanceSieve ρ S ν b₀ k) =
      relevanceScaleMatrix d₁ d₂ ρ *ᵥ tildeMissingSieveMean P R b₀ k S) :
    representerWeight P R a (relevanceSieve ρ S ν b₀ k) =
      (tildeDesignMatrix P R a b₀ k S)⁻¹ᵀ *ᵥ tildeMissingSieveMean P R b₀ k S := by
  rw [representerWeight_def, hM_eq, hv_eq, Matrix.mul_inv_rev, inv_relevanceScaleMatrix d₁ d₂ hρ,
    Matrix.transpose_mul, transpose_relevanceScaleMatrix, Matrix.mulVec_mulVec, Matrix.mul_assoc,
    relevanceScaleMatrix_mul, inv_mul_cancel₀ hρ, relevanceScaleMatrix_one, Matrix.mul_one]

end DesignFactorization

/-! ### 2. Orders in the Relevance -/

section RelevanceOrders

private lemma singularValue_min_mul_norm_le_norm_apply_fintype {ι : Type*} [Fintype ι]
    [DecidableEq ι] (A : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    A.singularValue (Fintype.card ι - 1) * ‖x‖ ≤ ‖A.toEuclideanLin x‖ := by
  refine A.toEuclideanLin.singularValues_mul_norm_le_norm_apply
    (A.toEuclideanLin.rightSingularBasis.mem_spanIndices_iff.mpr fun i hi ↦ False.elim ?_)
  have hi' : (i : ℕ) < Fintype.card ι := by simpa [finrank_euclideanSpace] using i.2
  exact hi (by simp only [Set.mem_ofPred_eq]; omega)

private lemma mul_toEuclideanLin_apply {ι₁ ι₂ ι₃ : Type*} [Fintype ι₂] [DecidableEq ι₂]
    [Fintype ι₃] [DecidableEq ι₃] (A : Matrix ι₁ ι₂ ℝ) (B : Matrix ι₂ ι₃ ℝ)
    (x : EuclideanSpace ℝ ι₃) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i; exact (congrFun (Matrix.mulVec_mulVec x.ofLp A B) i).symm

private lemma norm_toLp_mulVec_le {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (A : Matrix ι₁ ι₂ ℝ) (x : ι₂ → ℝ) :
    ‖WithLp.toLp 2 (A *ᵥ x)‖ ≤ Matrix.spectralNorm A * ‖WithLp.toLp 2 x‖ :=
  Matrix.norm_toEuclideanLin_le_spectralNorm A (WithLp.toLp 2 x)

private lemma spectralNorm_pos_of_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : IsUnit A) :
    0 < Matrix.spectralNorm A ∧ 0 < Matrix.spectralNorm A⁻¹ := by
  have h1 : (1 : ℝ) ≤ Matrix.spectralNorm A * Matrix.spectralNorm A⁻¹ := by
    open scoped Matrix.Norms.L2Operator in
    simpa [Matrix.l2CondNumber_def, Matrix.spectralNorm_eq_l2OpNorm] using
      Matrix.one_le_l2CondNumber hA
  refine ⟨?_, ?_⟩ <;> by_contra hle
  · rw [le_antisymm (not_lt.mp hle) (Matrix.spectralNorm_nonneg _), zero_mul] at h1; linarith
  · rw [le_antisymm (not_lt.mp hle) (Matrix.spectralNorm_nonneg _), mul_zero] at h1; linarith

private lemma relevanceScaleMatrix_single_inl {d₁ d₂ : ℕ} (ρ : ℝ) (i₀ : Fin d₁) :
    (relevanceScaleMatrix d₁ d₂ ρ).toEuclideanLin (EuclideanSpace.single (Sum.inl i₀) 1) =
      EuclideanSpace.single (Sum.inl i₀) 1 := by
  ext p
  change (relevanceScaleMatrix d₁ d₂ ρ *ᵥ
    (EuclideanSpace.single (Sum.inl i₀) (1 : ℝ)).ofLp) p = _
  rcases p with i | j
  · by_cases hi : i = i₀ <;> simp [hi]
  · simp

private lemma relevanceScaleMatrix_single_inr {d₁ d₂ : ℕ} (ρ : ℝ) (j₀ : Fin d₂) :
    (relevanceScaleMatrix d₁ d₂ ρ).toEuclideanLin (EuclideanSpace.single (Sum.inr j₀) 1) =
      ρ • EuclideanSpace.single (Sum.inr j₀) 1 := by
  ext p
  change (relevanceScaleMatrix d₁ d₂ ρ *ᵥ
    (EuclideanSpace.single (Sum.inr j₀) (1 : ℝ)).ofLp) p = _
  rcases p with i | j
  · simp
  · by_cases hj : j = j₀ <;> simp [hj]

/-- For any invertible square real matrix `A` on a nonempty finite index type,
`A.singularValue (Fintype.card ι - 1) = (Matrix.spectralNorm A⁻¹)⁻¹`. -/
theorem singularValue_min_eq_inv_spectralNorm_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {A : Matrix ι ι ℝ} (hA : IsUnit A) :
    A.singularValue (Fintype.card ι - 1) = (Matrix.spectralNorm A⁻¹)⁻¹ := by
  have hAAinv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hA)
  have hAinvA : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A (A.isUnit_iff_isUnit_det.mp hA)
  let n : ℕ := Fintype.card ι
  have hn : 0 < n := Fintype.card_pos
  have hdim : n - 1 < Module.finrank ℝ (EuclideanSpace ℝ ι) := by rw [finrank_euclideanSpace]; omega
  let v : EuclideanSpace ℝ ι := A.toEuclideanLin.rightSingularBasis ⟨n - 1, hdim⟩
  have hv_norm : ‖v‖ = 1 := A.toEuclideanLin.rightSingularBasis.norm_eq_one ⟨n - 1, hdim⟩
  have hAv_norm : ‖A.toEuclideanLin v‖ = A.singularValue (n - 1) := by
    simp [v, Matrix.singularValue_def]
  have hAinv_Av : A⁻¹.toEuclideanLin (A.toEuclideanLin v) = v := by
    rw [← mul_toEuclideanLin_apply, hAinvA]; ext i; exact congrFun (Matrix.one_mulVec v.ofLp) i
  have h1 : 1 ≤ Matrix.spectralNorm A⁻¹ * A.singularValue (n - 1) := by
    calc (1 : ℝ) = ‖v‖ := hv_norm.symm
      _ = ‖A⁻¹.toEuclideanLin (A.toEuclideanLin v)‖ := by rw [hAinv_Av]
      _ ≤ Matrix.spectralNorm A⁻¹ * ‖A.toEuclideanLin v‖ :=
        Matrix.norm_toEuclideanLin_le_spectralNorm A⁻¹ _
      _ = Matrix.spectralNorm A⁻¹ * A.singularValue (n - 1) := by rw [hAv_norm]
  have hσ_pos : 0 < A.singularValue (n - 1) := by
    by_contra hle
    rw [le_antisymm (not_lt.mp hle) (Matrix.singularValue_nonneg A _), mul_zero] at h1; linarith
  have hspec_pos : 0 < Matrix.spectralNorm A⁻¹ := by
    by_contra hle
    rw [le_antisymm (not_lt.mp hle) (Matrix.spectralNorm_nonneg A⁻¹), zero_mul] at h1; linarith
  have hle_spec : Matrix.spectralNorm A⁻¹ ≤ (A.singularValue (n - 1))⁻¹ := by
    refine (Matrix.spectralNorm_le_iff (inv_nonneg.mpr hσ_pos.le)).mpr fun y ↦ ?_
    have hy : A.toEuclideanLin (A⁻¹.toEuclideanLin y) = y := by
      rw [← mul_toEuclideanLin_apply, hAAinv]; ext i; exact congrFun (Matrix.one_mulVec y.ofLp) i
    have hlow := singularValue_min_mul_norm_le_norm_apply_fintype A (A⁻¹.toEuclideanLin y)
    rw [hy] at hlow
    calc ‖A⁻¹.toEuclideanLin y‖ = (A.singularValue (n - 1))⁻¹ *
        (A.singularValue (n - 1) * ‖A⁻¹.toEuclideanLin y‖) := by field_simp [hσ_pos.ne']
      _ ≤ (A.singularValue (n - 1))⁻¹ * ‖y‖ :=
        mul_le_mul_of_nonneg_left hlow (inv_nonneg.mpr hσ_pos.le)
  have hle_inv : (Matrix.spectralNorm A⁻¹)⁻¹ ≤ A.singularValue (n - 1) :=
    (by calc (Matrix.spectralNorm A⁻¹)⁻¹ = (Matrix.spectralNorm A⁻¹)⁻¹ * 1 := (mul_one _).symm
      _ ≤ (Matrix.spectralNorm A⁻¹)⁻¹ * (Matrix.spectralNorm A⁻¹ * A.singularValue (n - 1)) :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hspec_pos.le)
      _ = A.singularValue (n - 1) := by field_simp [hspec_pos.ne'])
  exact le_antisymm (le_inv_of_le_inv₀ hspec_pos hle_spec) hle_inv

/-- Condition number expressed as the singular value ratio `σ_0(A) / σ_{min}(A)` and via
`Matrix.CompactSVD`. -/
theorem l2CondNumber_eq_compactSVD_ratio {d : ℕ} (hd : 0 < d) {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : IsUnit A) {D : Matrix.CompactSVD d d (min d d)} (hD : D.IsOrderedThinSVD A) :
    D.s ⟨0, by omega⟩ = Matrix.spectralNorm A ∧
      D.s ⟨d - 1, by omega⟩ = (Matrix.spectralNorm A⁻¹)⁻¹ ∧
      A.l2CondNumber = D.s ⟨0, by omega⟩ / D.s ⟨d - 1, by omega⟩ := by
  have h0 : D.s ⟨0, by omega⟩ = Matrix.spectralNorm A := by
    rw [hD.singularValues_zero_eq_l2_opNorm (by omega), Matrix.spectralNorm_def]
  have hd1 : D.s ⟨d - 1, by omega⟩ = (Matrix.spectralNorm A⁻¹)⁻¹ := by
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    rw [hD.singularValues_eq ⟨d - 1, by omega⟩, Fin.val_mk, ← Matrix.singularValue_def]
    simpa [Fintype.card_fin] using singularValue_min_eq_inv_spectralNorm_inv hA
  have hcond : A.l2CondNumber = D.s ⟨0, by omega⟩ / D.s ⟨d - 1, by omega⟩ := by
    open scoped Matrix.Norms.L2Operator in
    rw [Matrix.l2CondNumber_def, ← Matrix.spectralNorm_eq_l2OpNorm A,
      ← Matrix.spectralNorm_eq_l2OpNorm A⁻¹, h0, hd1, div_inv_eq_mul]
  exact ⟨h0, hd1, hcond⟩

/-- Exact spectral norm `Matrix.spectralNorm (relevanceScaleMatrix d₁ d₂ ρ) = 1` for `0 < d₁` and
`0 < ρ ≤ 1`. -/
theorem spectralNorm_relevanceScaleMatrix {d₁ d₂ : ℕ} (hd₁ : 0 < d₁)
    {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1) :
    Matrix.spectralNorm (relevanceScaleMatrix d₁ d₂ ρ) = 1 := by
  refine le_antisymm ?_ ?_
  · refine (Matrix.spectralNorm_le_iff zero_le_one).mpr fun x ↦ ?_
    rw [one_mul]; refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, Real.norm_eq_abs, sq_abs]
    have hact : ∀ p : Fin d₁ ⊕ Fin d₂, ((relevanceScaleMatrix d₁ d₂ ρ).toEuclideanLin x).ofLp p =
        match p with | Sum.inl i => x.ofLp (Sum.inl i) | Sum.inr j => ρ * x.ofLp (Sum.inr j) :=
      fun p ↦ by
        change ((relevanceScaleMatrix d₁ d₂ ρ) *ᵥ x.ofLp) p = _
        rcases p with i | j <;> simp
    simp_rw [hact]
    refine add_le_add le_rfl (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
  · let x : EuclideanSpace ℝ (Fin d₁ ⊕ Fin d₂) := EuclideanSpace.single (Sum.inl ⟨0, hd₁⟩) 1
    have hle := Matrix.norm_toEuclideanLin_le_spectralNorm (relevanceScaleMatrix d₁ d₂ ρ) x
    rwa [relevanceScaleMatrix_single_inl, show ‖x‖ = 1 by simp [x], mul_one] at hle

/-- Exact spectral norm `Matrix.spectralNorm (relevanceScaleMatrix d₁ d₂ ρ)⁻¹ = ρ⁻¹` for
`0 < d₂` and `0 < ρ ≤ 1`. -/
theorem spectralNorm_inv_relevanceScaleMatrix {d₁ d₂ : ℕ} (hd₂ : 0 < d₂)
    {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1) :
    Matrix.spectralNorm (relevanceScaleMatrix d₁ d₂ ρ)⁻¹ = ρ⁻¹ := by
  rw [inv_relevanceScaleMatrix d₁ d₂ hρ_pos.ne']
  refine le_antisymm ?_ ?_
  · refine (Matrix.spectralNorm_le_iff (inv_nonneg.mpr hρ_pos.le)).mpr fun x ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (inv_nonneg.mpr hρ_pos.le) (norm_nonneg _))).mp ?_
    rw [mul_pow]
    simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, Real.norm_eq_abs, sq_abs,
      mul_add, Finset.mul_sum]
    have hact : ∀ p : Fin d₁ ⊕ Fin d₂, ((relevanceScaleMatrix d₁ d₂ ρ⁻¹).toEuclideanLin x).ofLp p =
        match p with | Sum.inl i => x.ofLp (Sum.inl i) | Sum.inr j => ρ⁻¹ * x.ofLp (Sum.inr j) :=
      fun p ↦ by
        change ((relevanceScaleMatrix d₁ d₂ ρ⁻¹) *ᵥ x.ofLp) p = _
        rcases p with i | j <;> simp
    simp_rw [hact]
    have h1le : 1 ≤ ρ⁻¹ ^ 2 := by have h1 : 1 ≤ ρ⁻¹ := (one_le_inv₀ hρ_pos).mpr hρ_le; nlinarith
    exact add_le_add (Finset.sum_le_sum fun i _ ↦ le_mul_of_one_le_left (sq_nonneg _) h1le)
      (Finset.sum_le_sum fun j _ ↦ by rw [mul_pow])
  · let x : EuclideanSpace ℝ (Fin d₁ ⊕ Fin d₂) := EuclideanSpace.single (Sum.inr ⟨0, hd₂⟩) 1
    have hle := Matrix.norm_toEuclideanLin_le_spectralNorm (relevanceScaleMatrix d₁ d₂ ρ⁻¹) x
    rwa [relevanceScaleMatrix_single_inr, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hρ_pos), show ‖x‖ = 1 by simp [x], mul_one, mul_one] at hle

/-- **Orders for the design matrix and its condition number** (Theorem 5.1,
eq. (17)): for `M = M_tilde * D(ρ)` with `0 < d₁`, `0 < d₂`, `IsUnit M_tilde`, and
`0 < ρ ≤ 1`, `σ_min(M) ≍ ρ`, `σ_max(M) ≍ 1`, and `l2CondNumber M ≍ ρ⁻¹`. -/
theorem orders_designMatrix_condNumber {d₁ d₂ : ℕ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    {M_tilde : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ} (hMt : IsUnit M_tilde)
    {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1) :
    let M := M_tilde * relevanceScaleMatrix d₁ d₂ ρ
    IsUnit M ∧
      ((Matrix.spectralNorm M_tilde⁻¹)⁻¹ * ρ ≤ M.singularValue (d₁ + d₂ - 1) ∧
        M.singularValue (d₁ + d₂ - 1) ≤ Matrix.spectralNorm M_tilde * ρ) ∧
      ((Matrix.spectralNorm M_tilde⁻¹)⁻¹ ≤ M.singularValue 0 ∧
        M.singularValue 0 ≤ Matrix.spectralNorm M_tilde) ∧
      (M_tilde.l2CondNumber⁻¹ / ρ ≤ M.l2CondNumber ∧
        M.l2CondNumber ≤ M_tilde.l2CondNumber / ρ) := by
  dsimp only
  have : Nonempty (Fin d₁ ⊕ Fin d₂) := ⟨Sum.inl ⟨0, hd₁⟩⟩
  let D := relevanceScaleMatrix d₁ d₂ ρ
  let M := M_tilde * D
  have hM_unit : IsUnit M := hMt.mul (isUnit_relevanceScaleMatrix d₁ d₂ hρ_pos.ne')
  obtain ⟨hMt_pos, hMtinv_pos⟩ := spectralNorm_pos_of_isUnit hMt
  have hM_ub : Matrix.spectralNorm M ≤ Matrix.spectralNorm M_tilde :=
    (Matrix.spectralNorm_mul_le M_tilde D).trans_eq
      (by rw [spectralNorm_relevanceScaleMatrix hd₁ hρ_pos hρ_le, mul_one])
  have hM_lb : (Matrix.spectralNorm M_tilde⁻¹)⁻¹ ≤ Matrix.spectralNorm M := by
    let e₁ : EuclideanSpace ℝ (Fin d₁ ⊕ Fin d₂) := EuclideanSpace.single (Sum.inl ⟨0, hd₁⟩) 1
    have he₁_norm : ‖e₁‖ = 1 := by simp [e₁]
    have hMe₁ : M.toEuclideanLin e₁ = M_tilde.toEuclideanLin e₁ := by
      rw [mul_toEuclideanLin_apply]; exact congrArg M_tilde.toEuclideanLin
        (relevanceScaleMatrix_single_inl ρ ⟨0, hd₁⟩)
    have hmin := singularValue_min_mul_norm_le_norm_apply_fintype M_tilde e₁
    rw [singularValue_min_eq_inv_spectralNorm_inv hMt, he₁_norm, mul_one] at hmin
    exact hmin.trans ((by rw [← hMe₁] : ‖M_tilde.toEuclideanLin e₁‖ = ‖M.toEuclideanLin e₁‖) ▸
      (Matrix.norm_toEuclideanLin_le_spectralNorm M e₁).trans_eq (by rw [he₁_norm, mul_one]))
  have hMinv_ub : Matrix.spectralNorm M⁻¹ ≤ Matrix.spectralNorm M_tilde⁻¹ / ρ := by
    rw [show M = M_tilde * D from rfl, Matrix.mul_inv_rev]
    exact (Matrix.spectralNorm_mul_le _ _).trans_eq
      (by rw [spectralNorm_inv_relevanceScaleMatrix hd₂ hρ_pos hρ_le]; ring)
  have hMinv_lb : (Matrix.spectralNorm M_tilde)⁻¹ / ρ ≤ Matrix.spectralNorm M⁻¹ := by
    let e₂ : EuclideanSpace ℝ (Fin d₁ ⊕ Fin d₂) := EuclideanSpace.single (Sum.inr ⟨0, hd₂⟩) 1
    have he₂_norm : ‖e₂‖ = 1 := by simp [e₂]
    let y : EuclideanSpace ℝ (Fin d₁ ⊕ Fin d₂) := M_tilde.toEuclideanLin e₂
    have hy_norm : ‖y‖ ≤ Matrix.spectralNorm M_tilde := by
      simpa [he₂_norm] using Matrix.norm_toEuclideanLin_le_spectralNorm M_tilde e₂
    have hMtinv_y : M_tilde⁻¹.toEuclideanLin y = e₂ := by
      rw [← mul_toEuclideanLin_apply,
        Matrix.nonsing_inv_mul M_tilde (M_tilde.isUnit_iff_isUnit_det.mp hMt)]
      ext p; exact congrFun (Matrix.one_mulVec e₂.ofLp) p
    have hMinv_y : M⁻¹.toEuclideanLin y = ρ⁻¹ • e₂ := by
      rw [Matrix.mul_inv_rev, mul_toEuclideanLin_apply, hMtinv_y,
        inv_relevanceScaleMatrix d₁ d₂ hρ_pos.ne']
      exact relevanceScaleMatrix_single_inr ρ⁻¹ ⟨0, hd₂⟩
    have hstep := Matrix.norm_toEuclideanLin_le_spectralNorm M⁻¹ y
    rw [hMinv_y, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hρ_pos), he₂_norm,
      mul_one] at hstep
    have hdiv : (Matrix.spectralNorm M_tilde)⁻¹ / ρ = ρ⁻¹ / Matrix.spectralNorm M_tilde := by ring
    exact hdiv.trans_le ((div_le_iff₀ hMt_pos).mpr (hstep.trans (mul_le_mul_of_nonneg_left
      hy_norm (Matrix.spectralNorm_nonneg _))))
  have hMinv_pos : 0 < Matrix.spectralNorm M⁻¹ :=
    lt_of_lt_of_le (div_pos (inv_pos.mpr hMt_pos) hρ_pos) hMinv_lb
  have hσmin_eq : M.singularValue (d₁ + d₂ - 1) = (Matrix.spectralNorm M⁻¹)⁻¹ := by
    rw [show d₁ + d₂ - 1 = Fintype.card (Fin d₁ ⊕ Fin d₂) - 1 by simp]
    exact singularValue_min_eq_inv_spectralNorm_inv hM_unit
  have hcond_eq : ∀ A : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ,
      A.l2CondNumber = Matrix.spectralNorm A * Matrix.spectralNorm A⁻¹ := fun A ↦ by
    open scoped Matrix.Norms.L2Operator in
    rw [Matrix.l2CondNumber_def, Matrix.spectralNorm_eq_l2OpNorm, Matrix.spectralNorm_eq_l2OpNorm]
  refine ⟨hM_unit, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [hσmin_eq]
    have h := (inv_le_inv₀ (div_pos hMtinv_pos hρ_pos) hMinv_pos).mpr hMinv_ub
    rwa [inv_div, div_eq_mul_inv, mul_comm] at h
  · rw [hσmin_eq]
    have h := (inv_le_inv₀ hMinv_pos (div_pos (inv_pos.mpr hMt_pos) hρ_pos)).mpr hMinv_lb
    rwa [inv_div, div_inv_eq_mul, mul_comm] at h
  · rw [Matrix.singularValue_zero_eq_spectralNorm]; exact ⟨hM_lb, hM_ub⟩
  · rw [hcond_eq M, hcond_eq M_tilde]
    refine ⟨?_, (mul_le_mul hM_ub hMinv_ub (Matrix.spectralNorm_nonneg _)
      (Matrix.spectralNorm_nonneg _)).trans_eq (by ring)⟩
    have hmul := mul_le_mul hM_lb hMinv_lb
      (div_nonneg (inv_nonneg.mpr hMt_pos.le) hρ_pos.le) (Matrix.spectralNorm_nonneg _)
    refine le_trans ?_ hmul
    rw [mul_inv, div_eq_mul_inv, mul_div_assoc', mul_comm (Matrix.spectralNorm M_tilde⁻¹)⁻¹]
    ring_nf; rfl

/-- **Orders of `Θ(β)`** (Theorem 5.1): `‖Θ‖ ≤ ‖M_tilde⁻¹ r‖ / ρ`, and when the
`Z`-block `(M_tilde⁻¹ r)₂` is nonzero, `‖(M_tilde⁻¹ r)₂‖ / ρ ≤ ‖Θ‖`. -/
theorem orders_representerCoeff {d₁ d₂ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (hd₂ : 0 < d₂) {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1)
    {M_tilde : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ} {r : Matrix (Fin d₁ ⊕ Fin d₂) κ ℝ}
    {Θ : Matrix (Fin d₁ ⊕ Fin d₂) κ ℝ}
    (hΘ : Θ = (relevanceScaleMatrix d₁ d₂ ρ)⁻¹ * (M_tilde⁻¹ * r)) :
    let C_tilde := M_tilde⁻¹ * r
    let C₂ : Matrix (Fin d₂) κ ℝ := Matrix.of fun i j ↦ C_tilde (Sum.inr i) j
    Matrix.spectralNorm Θ ≤ Matrix.spectralNorm C_tilde / ρ ∧
      (C₂ ≠ 0 → 0 < Matrix.spectralNorm C₂ ∧
        Matrix.spectralNorm C₂ / ρ ≤ Matrix.spectralNorm Θ) := by
  dsimp only
  let C_tilde := M_tilde⁻¹ * r
  let C₂ : Matrix (Fin d₂) κ ℝ := Matrix.of fun i j ↦ C_tilde (Sum.inr i) j
  have hub : Matrix.spectralNorm Θ ≤ Matrix.spectralNorm C_tilde / ρ := by
    rw [hΘ]
    exact (Matrix.spectralNorm_mul_le _ _).trans_eq
      (by rw [spectralNorm_inv_relevanceScaleMatrix hd₂ hρ_pos hρ_le]; ring)
  refine ⟨hub, fun hC₂ ↦ ?_⟩
  have hpos : 0 < Matrix.spectralNorm C₂ := lt_of_le_of_ne (Matrix.spectralNorm_nonneg C₂)
    (fun h ↦ hC₂ ((Matrix.spectralNorm_eq_zero_iff C₂).mp h.symm))
  have hC₂_le : Matrix.spectralNorm C₂ ≤ ρ * Matrix.spectralNorm Θ := by
    refine (Matrix.spectralNorm_le_iff (mul_nonneg hρ_pos.le (Matrix.spectralNorm_nonneg Θ))).mpr
      fun x ↦ ?_
    have hnorm_le : ‖C₂.toEuclideanLin x‖ ≤ ρ * ‖Θ.toEuclideanLin x‖ := by
      refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hρ_pos.le (norm_nonneg _))).mp ?_
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type,
        mul_add]
      simp_rw [Finset.mul_sum]
      refine le_trans ?_ (le_add_of_nonneg_left
        (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)))
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hcoord : (Θ.toEuclideanLin x).ofLp (Sum.inr i) = ρ⁻¹ * (C₂.toEuclideanLin x).ofLp i := by
        change (Θ *ᵥ x.ofLp) (Sum.inr i) = ρ⁻¹ * (C₂ *ᵥ x.ofLp) i
        rw [hΘ, inv_relevanceScaleMatrix d₁ d₂ hρ_pos.ne', ← Matrix.mulVec_mulVec,
          relevanceScaleMatrix_mulVec_inr]
        rfl
      rw [hcoord, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, mul_pow,
        inv_pow, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hρ_pos.ne'), one_mul]
    exact hnorm_le.trans (by
      simpa [mul_assoc] using
        (mul_le_mul_of_nonneg_left (Matrix.norm_toEuclideanLin_le_spectralNorm Θ x) hρ_pos.le))
  exact ⟨hpos, (div_le_iff₀' hρ_pos).mpr hC₂_le⟩

/-- **Orders of `q_λ` and `G_λ(β₀)`** (Theorem 5.1, eq. (17)):
for `0 < ρ ≤ 1` and `0 ≤ λ ≤ c * ρ`, `‖G_λ(β₀)‖ ≤ C * λ / ρ` always, and when
`(M_tilde⁻¹ r)₂ᵀ q₂ ≠ 0` there exist `ρ₀ ∈ (0, 1]`, `c₀ > 0`, `c_lo > 0` free of `(ρ, λ)` such
that `c_lo * (λ / ρ) ≤ ‖G_λ(β₀)‖` for all `0 < ρ ≤ ρ₀` and `0 ≤ λ ≤ c₀ * ρ`. -/
theorem orders_popEstimatingFn {Ω κ B : Type*} {d₁ d₂ : ℕ} [MeasurableSpace Ω] [Fintype κ]
    [DecidableEq κ] {P : Measure Ω} {R S ν : Ω → ℝ} {a : Ω → Fin d₁ ⊕ Fin d₂ → ℝ}
    {b₀ : Ω → Fin d₁ → ℝ} {k : Ω → Fin d₂ → ℝ} {ψ : Ω → B → κ → ℝ} {β₀ : B}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hMt : IsUnit (tildeDesignMatrix P R a b₀ k S)) :
    let M_tilde := tildeDesignMatrix P R a b₀ k S
    let v_tilde := tildeMissingSieveMean P R b₀ k S
    let q_tilde := M_tilde⁻¹ᵀ *ᵥ v_tilde
    let C_tilde := M_tilde⁻¹ * rhsMatrix P R a ψ β₀
    let C₂ : Matrix (Fin d₂) κ ℝ := Matrix.of fun i j ↦ C_tilde (Sum.inr i) j
    let q₂ : Fin d₂ → ℝ := q_tilde ∘ Sum.inr
    let c_lam := (1 / 2 : ℝ) * (Matrix.spectralNorm M_tilde⁻¹)⁻¹
    let C_hi := 2 * Matrix.spectralNorm C_tilde * ‖WithLp.toLp 2 q_tilde‖
    0 < c_lam ∧
    (∀ {ρ lam : ℝ}, 0 < ρ → ρ ≤ 1 → 0 ≤ lam → lam ≤ c_lam * ρ →
      designMatrix P R a (relevanceSieve ρ S ν b₀ k) = M_tilde * relevanceScaleMatrix d₁ d₂ ρ →
      missingSieveMean P R (relevanceSieve ρ S ν b₀ k) =
        relevanceScaleMatrix d₁ d₂ ρ *ᵥ v_tilde →
      popEstimatingFn P R a (relevanceSieve ρ S ν b₀ k) ψ 0 β₀ = 0 →
      IsUnit (designMatrix P R a (relevanceSieve ρ S ν b₀ k) + lam • 1) ∧
      ‖WithLp.toLp 2 (ridgeRepresenterWeight P R a (relevanceSieve ρ S ν b₀ k) lam - q_tilde)‖ ≤
        2 * Matrix.spectralNorm M_tilde⁻¹ * ‖WithLp.toLp 2 q_tilde‖ * (lam / ρ) ∧
      ‖WithLp.toLp 2 (popEstimatingFn P R a (relevanceSieve ρ S ν b₀ k) ψ lam β₀)‖ ≤
        C_hi * (lam / ρ)) ∧
    (C₂ᵀ *ᵥ q₂ ≠ 0 →
      ∃ ρ₀ c₀ c_lo : ℝ, 0 < ρ₀ ∧ ρ₀ ≤ 1 ∧ 0 < c₀ ∧ 0 < c_lo ∧
        ∀ {ρ lam : ℝ}, 0 < ρ → ρ ≤ ρ₀ → 0 ≤ lam → lam ≤ c₀ * ρ →
          designMatrix P R a (relevanceSieve ρ S ν b₀ k) = M_tilde * relevanceScaleMatrix d₁ d₂ ρ →
          missingSieveMean P R (relevanceSieve ρ S ν b₀ k) =
            relevanceScaleMatrix d₁ d₂ ρ *ᵥ v_tilde →
          popEstimatingFn P R a (relevanceSieve ρ S ν b₀ k) ψ 0 β₀ = 0 →
          c_lo * (lam / ρ) ≤
            ‖WithLp.toLp 2 (popEstimatingFn P R a (relevanceSieve ρ S ν b₀ k) ψ lam β₀)‖) := by
  dsimp only
  have : Nonempty (Fin d₁ ⊕ Fin d₂) := ⟨Sum.inl ⟨0, hd₁⟩⟩
  let M_tilde := tildeDesignMatrix P R a b₀ k S
  let v_tilde := tildeMissingSieveMean P R b₀ k S
  let q_tilde := M_tilde⁻¹ᵀ *ᵥ v_tilde
  let C_tilde := M_tilde⁻¹ * rhsMatrix P R a ψ β₀
  let C₁ : Matrix (Fin d₁) κ ℝ := Matrix.of fun i j ↦ C_tilde (Sum.inl i) j
  let C₂ : Matrix (Fin d₂) κ ℝ := Matrix.of fun i j ↦ C_tilde (Sum.inr i) j
  let q₁ : Fin d₁ → ℝ := q_tilde ∘ Sum.inl
  let q₂ : Fin d₂ → ℝ := q_tilde ∘ Sum.inr
  obtain ⟨_, hMtinv_pos⟩ := spectralNorm_pos_of_isUnit (A := M_tilde) hMt
  let c_lam := (1 / 2 : ℝ) * (Matrix.spectralNorm M_tilde⁻¹)⁻¹
  have hc_lam : 0 < c_lam := by positivity
  have h_core : ∀ {ρ lam : ℝ}, 0 < ρ → ρ ≤ 1 → 0 ≤ lam → lam ≤ c_lam * ρ →
      designMatrix P R a (relevanceSieve ρ S ν b₀ k) = M_tilde * relevanceScaleMatrix d₁ d₂ ρ →
      missingSieveMean P R (relevanceSieve ρ S ν b₀ k) =
        relevanceScaleMatrix d₁ d₂ ρ *ᵥ v_tilde →
      popEstimatingFn P R a (relevanceSieve ρ S ν b₀ k) ψ 0 β₀ = 0 →
      IsUnit (designMatrix P R a (relevanceSieve ρ S ν b₀ k) + lam • 1) ∧
      ‖WithLp.toLp 2 (ridgeRepresenterWeight P R a (relevanceSieve ρ S ν b₀ k) lam - q_tilde)‖ ≤
        2 * Matrix.spectralNorm M_tilde⁻¹ * ‖WithLp.toLp 2 q_tilde‖ * (lam / ρ) ∧
      ‖WithLp.toLp 2 (ridgeRepresenterWeight P R a (relevanceSieve ρ S ν b₀ k) lam)‖ ≤
        2 * ‖WithLp.toLp 2 q_tilde‖ ∧
      ‖WithLp.toLp 2 (popEstimatingFn P R a (relevanceSieve ρ S ν b₀ k) ψ lam β₀)‖ ≤
        2 * Matrix.spectralNorm C_tilde * ‖WithLp.toLp 2 q_tilde‖ * (lam / ρ) := by
    intro ρ lam hρ_pos hρ_le hlam_nn hlam_le hM_eq hv_eq hG0
    let b := relevanceSieve ρ S ν b₀ k
    let M := designMatrix P R a b
    have hM_unit : IsUnit M := by
      dsimp only [M]; rw [hM_eq]; exact hMt.mul (isUnit_relevanceScaleMatrix d₁ d₂ hρ_pos.ne')
    have hMinv_ub : Matrix.spectralNorm M⁻¹ ≤ Matrix.spectralNorm M_tilde⁻¹ / ρ := by
      rw [show M = M_tilde * relevanceScaleMatrix d₁ d₂ ρ from hM_eq, Matrix.mul_inv_rev]
      exact (Matrix.spectralNorm_mul_le _ _).trans_eq
        (by rw [spectralNorm_inv_relevanceScaleMatrix hd₂ hρ_pos hρ_le]; ring)
    have hE_norm : Matrix.spectralNorm (lam • (1 : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ)) =
        lam := by
      rw [Matrix.spectralNorm_smul, abs_of_nonneg hlam_nn,
        show Matrix.spectralNorm (1 : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ) = 1 by
          simpa [relevanceScaleMatrix_one] using
            spectralNorm_relevanceScaleMatrix hd₁ one_pos le_rfl,
        mul_one]
    have hprod_le : Matrix.spectralNorm M⁻¹ *
        Matrix.spectralNorm (lam • (1 : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ)) ≤ 1 / 2 := by
      rw [hE_norm]
      exact (mul_le_mul hMinv_ub hlam_le hlam_nn
        (div_nonneg (Matrix.spectralNorm_nonneg _) hρ_pos.le)).trans_eq
        (by dsimp only [c_lam]; field_simp [hρ_pos.ne', hMtinv_pos.ne'])
    have hbanach : IsUnit (M + lam • 1) ∧ Matrix.spectralNorm (M + lam • 1)⁻¹ ≤
        Matrix.spectralNorm M⁻¹ / (1 - Matrix.spectralNorm M⁻¹ * lam) := by
      open scoped Matrix.Norms.L2Operator in
      simpa [← Matrix.spectralNorm_eq_l2OpNorm, hE_norm, abs_of_nonneg hlam_nn] using
        Matrix.isUnit_add_and_l2_opNorm_inv_le hM_unit (hprod_le.trans_lt (by norm_num))
    have hMlam_unit : IsUnit (M + lam • 1) := hbanach.1
    have hMlam_inv_ub : Matrix.spectralNorm (M + lam • 1)⁻¹ ≤ 2 * Matrix.spectralNorm M⁻¹ :=
      hbanach.2.trans ((div_le_div_of_nonneg_left (Matrix.spectralNorm_nonneg _)
        (by norm_num : (0 : ℝ) < 1 / 2)
        (by rw [hE_norm] at hprod_le; linarith)).trans_eq (by ring))
    have hq_id : ridgeRepresenterWeight P R a b lam - q_tilde =
        (-lam) • ((M + lam • 1)⁻¹ᵀ *ᵥ q_tilde) := by
      have hq_eq : q_tilde = representerWeight P R a b :=
        (representerWeight_eq_free_of_rho hρ_pos.ne' hM_eq hv_eq).symm
      rw [hq_eq, ridgeRepresenterWeight_def, representerWeight_def, ← Matrix.sub_mulVec]
      have hinv_diff : (M + lam • 1)⁻¹ - M⁻¹ = -lam • (M⁻¹ * (M + lam • 1)⁻¹) := by
        rw [Matrix.inv_sub_inv (by exact ⟨fun _ ↦ hM_unit, fun _ ↦ hMlam_unit⟩)]
        have hcomm : M⁻¹ * (M + lam • 1)⁻¹ = (M + lam • 1)⁻¹ * M⁻¹ := by
          rw [← Matrix.mul_inv_rev, ← Matrix.mul_inv_rev]; congr 1
          simp [Matrix.mul_add, Matrix.add_mul]
        rw [show M - (M + lam • 1) =
            -lam • (1 : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ) by
            simp [sub_eq_add_neg, neg_smul],
          Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hcomm]
      rw [← Matrix.transpose_sub, hinv_diff, Matrix.transpose_smul, Matrix.transpose_mul,
        Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
    have hq_diff_bound : ‖WithLp.toLp 2 (ridgeRepresenterWeight P R a b lam - q_tilde)‖ ≤
        2 * Matrix.spectralNorm M_tilde⁻¹ * ‖WithLp.toLp 2 q_tilde‖ * (lam / ρ) := by
      rw [hq_id, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hlam_nn]
      have h1 := norm_toLp_mulVec_le (M + lam • 1)⁻¹ᵀ q_tilde
      rw [Matrix.spectralNorm_transpose] at h1
      exact (mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right
        (hMlam_inv_ub.trans (mul_le_mul_of_nonneg_left hMinv_ub (by norm_num)))
        (norm_nonneg _))) hlam_nn).trans_eq (by ring)
    have hq_bound : ‖WithLp.toLp 2 (ridgeRepresenterWeight P R a b lam)‖ ≤
        2 * ‖WithLp.toLp 2 q_tilde‖ := by
      have hlam_rho : 2 * Matrix.spectralNorm M_tilde⁻¹ * (lam / ρ) ≤ 1 :=
        (mul_le_mul_of_nonneg_left ((div_le_iff₀ hρ_pos).mpr hlam_le)
          (mul_nonneg (by norm_num) (Matrix.spectralNorm_nonneg _))).trans_eq
          (by dsimp only [c_lam]; field_simp [hMtinv_pos.ne'])
      have hadd := norm_add_le (WithLp.toLp 2 q_tilde)
        (WithLp.toLp 2 (ridgeRepresenterWeight P R a b lam - q_tilde))
      simp only [← WithLp.toLp_add, add_sub_cancel] at hadd
      have hsub : ‖WithLp.toLp 2 (ridgeRepresenterWeight P R a b lam - q_tilde)‖ ≤
          ‖WithLp.toLp 2 q_tilde‖ := hq_diff_bound.trans ((by
        calc 2 * Matrix.spectralNorm M_tilde⁻¹ * ‖WithLp.toLp 2 q_tilde‖ * (lam / ρ)
            = (2 * Matrix.spectralNorm M_tilde⁻¹ * (lam / ρ)) * ‖WithLp.toLp 2 q_tilde‖ := by ring
          _ ≤ 1 * ‖WithLp.toLp 2 q_tilde‖ := mul_le_mul_of_nonneg_right hlam_rho (norm_nonneg _)
          _ = ‖WithLp.toLp 2 q_tilde‖ := one_mul _))
      linarith
    have hG_bound : ‖WithLp.toLp 2 (popEstimatingFn P R a b ψ lam β₀)‖ ≤
        2 * Matrix.spectralNorm C_tilde * ‖WithLp.toLp 2 q_tilde‖ * (lam / ρ) := by
      have hG := (popEstimatingFn_eq_neg_smul_representerCoeff_mulVec_ridgeWeight
        P R a b ψ hG0 hM_unit hMlam_unit).1
      have hΘ := (representerCoeff_eq_inv_relevanceScaleMatrix_mul
        (ψ := ψ) hρ_pos.ne' β₀ hM_eq hMt).2
      have hΘ_norm : Matrix.spectralNorm (representerCoeff P R a b ψ β₀) ≤
          Matrix.spectralNorm C_tilde / ρ :=
        (orders_representerCoeff hd₂ hρ_pos hρ_le (hΘ.trans (Matrix.mul_assoc _ _ _))).1
      rw [hG, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hlam_nn]
      have h1 := norm_toLp_mulVec_le (representerCoeff P R a b ψ β₀)ᵀ
        (ridgeRepresenterWeight P R a b lam)
      rw [Matrix.spectralNorm_transpose] at h1
      exact (mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul hΘ_norm hq_bound (norm_nonneg _)
        (div_nonneg (Matrix.spectralNorm_nonneg _) hρ_pos.le))) hlam_nn).trans_eq (by ring)
    exact ⟨hMlam_unit, hq_diff_bound, hq_bound, hG_bound⟩
  refine ⟨hc_lam, fun hρ_pos hρ_le hlam_nn hlam_le hM_eq hv_eq hG0 ↦
    let ⟨h1, h2, _, h4⟩ := h_core hρ_pos hρ_le hlam_nn hlam_le hM_eq hv_eq hG0
    ⟨h1, h2, h4⟩, fun hne ↦ ?_⟩
  let u₁ : EuclideanSpace ℝ κ := WithLp.toLp 2 (C₁ᵀ *ᵥ q₁)
  let u₂ : EuclideanSpace ℝ κ := WithLp.toLp 2 (C₂ᵀ *ᵥ q₂)
  have hu₂_pos : 0 < ‖u₂‖ := norm_pos_iff.mpr fun h0 ↦ hne (congrArg WithLp.ofLp h0)
  have hC_nn : 0 ≤ Matrix.spectralNorm C_tilde := Matrix.spectralNorm_nonneg _
  have hM_nn : 0 ≤ Matrix.spectralNorm M_tilde⁻¹ := Matrix.spectralNorm_nonneg _
  let ρ₀ := min 1 (‖u₂‖ / (4 * (‖u₁‖ + 1)))
  let K := 2 * Matrix.spectralNorm C_tilde * Matrix.spectralNorm M_tilde⁻¹ *
    ‖WithLp.toLp 2 q_tilde‖ + 1
  have hK : 0 < K := by positivity
  let c₀ := min c_lam (‖u₂‖ / (4 * K))
  refine ⟨ρ₀, c₀, (1 / 2) * ‖u₂‖, lt_min one_pos (by positivity), min_le_left _ _,
    lt_min hc_lam (by positivity), by positivity, ?_⟩
  intro ρ lam hρ_pos hρ_le0 hlam_nn hlam_le0 hM_eq hv_eq hG0
  have hρ_le1 : ρ ≤ 1 := hρ_le0.trans (min_le_left _ _)
  have hlam_lec : lam ≤ c_lam * ρ :=
    hlam_le0.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hρ_pos.le)
  obtain ⟨hMlam_unit, hq_diff, _, _⟩ := h_core hρ_pos hρ_le1 hlam_nn hlam_lec hM_eq hv_eq hG0
  let b := relevanceSieve ρ S ν b₀ k
  obtain ⟨hM_unit, hΘ⟩ := representerCoeff_eq_inv_relevanceScaleMatrix_mul
    (ψ := ψ) hρ_pos.ne' β₀ hM_eq hMt
  have hG := (popEstimatingFn_eq_neg_smul_representerCoeff_mulVec_ridgeWeight
    P R a b ψ hG0 hM_unit hMlam_unit).1
  have hΘ_norm : Matrix.spectralNorm (representerCoeff P R a b ψ β₀) ≤
      Matrix.spectralNorm C_tilde / ρ :=
    (orders_representerCoeff hd₂ hρ_pos hρ_le1 (hΘ.trans (Matrix.mul_assoc _ _ _))).1
  have hsplit_Θq : WithLp.toLp 2 ((representerCoeff P R a b ψ β₀)ᵀ *ᵥ q_tilde) = u₁ + ρ⁻¹ • u₂ := by
    apply WithLp.ofLp_injective 2; ext j
    have hΘ' : representerCoeff P R a b ψ β₀ = relevanceScaleMatrix d₁ d₂ ρ⁻¹ * C_tilde := by
      rw [hΘ, inv_relevanceScaleMatrix d₁ d₂ hρ_pos.ne', Matrix.mul_assoc]
    have hrow : ((representerCoeff P R a b ψ β₀)ᵀ *ᵥ q_tilde) j =
        (C₁ᵀ *ᵥ q₁) j + ρ⁻¹ * (C₂ᵀ *ᵥ q₂) j := by
      simp only [mulVec, dotProduct, transpose_apply, Fintype.sum_sum_type, hΘ',
        relevanceScaleMatrix_mul_inl, relevanceScaleMatrix_mul_inr, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ by simp [C₂, q₂]; ring
    simpa [u₁, u₂] using hrow
  have hu₁_le : ‖u₁‖ ≤ (1 / 4) * (‖u₂‖ / ρ) := by
    have h1 : ρ * (4 * (‖u₁‖ + 1)) ≤ ‖u₂‖ :=
      (le_div_iff₀ (by positivity)).mp (hρ_le0.trans (min_le_right _ _))
    rw [mul_div_assoc', le_div_iff₀ hρ_pos]; nlinarith [norm_nonneg u₁]
  let rem := WithLp.toLp 2 ((representerCoeff P R a b ψ β₀)ᵀ *ᵥ
    (ridgeRepresenterWeight P R a b lam - q_tilde))
  have hrem_le : ‖rem‖ ≤ (1 / 4) * (‖u₂‖ / ρ) := by
    have h1 := norm_toLp_mulVec_le (representerCoeff P R a b ψ β₀)ᵀ
      (ridgeRepresenterWeight P R a b lam - q_tilde)
    rw [Matrix.spectralNorm_transpose] at h1
    have hlam_K : lam / ρ ≤ ‖u₂‖ / (4 * K) := (div_le_iff₀ hρ_pos).mpr
      (hlam_le0.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hρ_pos.le))
    calc ‖rem‖ ≤ ((2 * Matrix.spectralNorm C_tilde * Matrix.spectralNorm M_tilde⁻¹ *
            ‖WithLp.toLp 2 q_tilde‖) * (lam / ρ)) / ρ :=
          (h1.trans (mul_le_mul hΘ_norm hq_diff (norm_nonneg _)
            (div_nonneg hC_nn hρ_pos.le))).trans_eq (by ring)
      _ ≤ (K * (‖u₂‖ / (4 * K))) / ρ := div_le_div_of_nonneg_right
          (mul_le_mul (by linarith) hlam_K (div_nonneg hlam_nn hρ_pos.le) (by positivity))
          hρ_pos.le
      _ = (1 / 4) * (‖u₂‖ / ρ) := by field_simp [hK.ne', hρ_pos.ne']
  have hmain : (1 / 2) * (‖u₂‖ / ρ) ≤ ‖WithLp.toLp 2 ((representerCoeff P R a b ψ β₀)ᵀ *ᵥ
      ridgeRepresenterWeight P R a b lam)‖ := by
    have hdecomp : WithLp.toLp 2 ((representerCoeff P R a b ψ β₀)ᵀ *ᵥ
        ridgeRepresenterWeight P R a b lam) = (ρ⁻¹ • u₂) + u₁ + rem := by
      conv_lhs => rw [show ridgeRepresenterWeight P R a b lam =
        q_tilde + (ridgeRepresenterWeight P R a b lam - q_tilde) by ring,
        Matrix.mulVec_add, WithLp.toLp_add, hsplit_Θq]
      abel
    have h1 := norm_add_le ((ρ⁻¹ • u₂) + u₁) (-u₁)
    simp only [add_neg_cancel_right, norm_neg] at h1
    have h2 := norm_add_le ((ρ⁻¹ • u₂) + u₁ + rem) (-rem)
    simp only [add_neg_cancel_right, norm_neg] at h2
    have hnorm_su₂ : ‖ρ⁻¹ • u₂‖ = ‖u₂‖ / ρ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hρ_pos), div_eq_inv_mul]
    rw [hdecomp]; linarith
  rw [hG, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hlam_nn]
  exact (show (1 / 2) * ‖u₂‖ * (lam / ρ) = lam * ((1 / 2) * (‖u₂‖ / ρ)) by ring).trans_le
    (mul_le_mul_of_nonneg_left hmain hlam_nn)

end RelevanceOrders

end Papers.arxiv_2610_14695
