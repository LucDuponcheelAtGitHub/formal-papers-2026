module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Hazelden, Laura Driscoll, Eli
   Shlizerman, Eric Shea-Brown, "The Global Empirical NTK: Self-Referential Bias and
   Dimensionality of Gradient Descent Learning", arXiv:2605.08746 (v2),
   https://arxiv.org/abs/2605.08746. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2605_08746.SelfAttentionCore
public import Papers.arxiv_2605_08746.SpaceTime

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Single-Block Transformer Global Empirical NTK Bounds and Fourier-Feature Embeddings

This module formalizes the exact multi-block Global Empirical NTK decomposition of a single-block
Transformer (`Self-Attention + L-Layer MLP`), both with fixed readout weights and with jointly
trained readout weights $W_L$, Loewner domination by the concatenated weight-site Kronecker core,
reduced temporal-view and space-time rank bottlenecks, and deterministic Fourier-feature rank-relief
witnesses of `arXiv:2605.08746v2` under standard Lean axioms:

1. **Exact multi-block Global Empirical NTK & concatenated Kronecker-core Loewner bounds**:
   `TransformerParams`, `transformerForward`, `transformerConstraint`, per-site propagators
   `transformerPropQ`, `transformerPropK`, `transformerPropV`, `transformerPropO`, and
   `transformerPropMLP`, exact decomposition `globalNTK_transformerConstraint_eq_sum`, and Loewner
   domination `globalNTK_transformerConstraint_le_concatenatedCore`.
2. **Trainable-readout extension (`W_L` included)**: `TransformerFullParams`,
   `transformerFullForward`, `transformerFullConstraint`, exact decomposition
   `globalNTK_transformerFullConstraint_eq_sum` adding `kroneckerCoreCLM (H (Fin.last m_layers))`,
   and Loewner domination `globalNTK_transformerFullConstraint_le_concatenatedCore` by the
   `(m_layers + 1)`-MLP-block `transformerWeightSite X W_Q W_K W_V H`.
3. **Temporal partial-trace Loewner monotonicity & space-time rank bottlenecks**:
   `rank_ntkTemp_mono_of_le`, `posSemidef_and_rank_ntkTemp_transformerConstraint_le`, and
   `rank_globalNTK_transformerConstraint_apply_le_min`.
4. **Deterministic Fourier-feature embedding relieving the 1D rank bottleneck**: `rawScalarInput`
   with universal rank $\le 1$ across arbitrary $n_{\mathrm{attn}}$, `fourierFeatureEmbed`, and a
   `Fin 2` witness lifting raw rank $1$ to full embedded attention-context and `ntkTemp` rank $2$.

## Main declarations

- `Papers.arxiv_2605_08746.TransformerParams`,
  `Papers.arxiv_2605_08746.transformerForward`,
  `Papers.arxiv_2605_08746.transformerConstraint`,
  `Papers.arxiv_2605_08746.globalNTK_transformerConstraint_eq_sum`,
  `Papers.arxiv_2605_08746.globalNTK_transformerConstraint_le_concatenatedCore`.
- `Papers.arxiv_2605_08746.TransformerFullParams`,
  `Papers.arxiv_2605_08746.transformerFullForward`,
  `Papers.arxiv_2605_08746.transformerFullConstraint`,
  `Papers.arxiv_2605_08746.globalNTK_transformerFullConstraint_eq_sum`,
  `Papers.arxiv_2605_08746.globalNTK_transformerFullConstraint_le_concatenatedCore`.
- `Papers.arxiv_2605_08746.rank_ntkTemp_mono_of_le`,
  `Papers.arxiv_2605_08746.posSemidef_and_rank_ntkTemp_transformerConstraint_le`,
  `Papers.arxiv_2605_08746.rank_globalNTK_transformerConstraint_apply_le_min`.
- `Papers.arxiv_2605_08746.rawScalarInput`, `Papers.arxiv_2605_08746.fourierFeatureEmbed`,
  `Papers.arxiv_2605_08746.rank_flattenBatchTime_attnContext_rawScalarInput_le_one`,
  `Papers.arxiv_2605_08746.fourierFeature_relieves_rank_bottleneck_witness`.

## Source correspondence

Corresponds to `main_arxiv.tex` (`arXiv:2605.08746v2`),
Section 5.4 (`\label{subsec:transformer}`, `main_arxiv.tex:698-749`), Appendix A.2.3
(`\label{subsec:transexap}`, `main_arxiv.tex:910-933`), and Appendix A.5.3
(`\label{subsec:aptrans}`, `main_arxiv.tex:1325-1394`).

## Formalization Notes

In Appendix A.5.3 (`main_arxiv.tex:1367-1388`), stacking separate trainable weight matrices into
`W = blockdiag(W_Q, W_K, W_V, W_O, W_1, ...)` leaves the off-diagonal blocks fixed at zero rather
than trained, so the exact Global Empirical NTK is the multi-block sum
(`globalNTK_transformerConstraint_eq_sum` / `globalNTK_transformerFullConstraint_eq_sum`), which is
Loewner-dominated by the concatenated Kronecker core
(`globalNTK_transformerConstraint_le_concatenatedCore` /
`globalNTK_transformerFullConstraint_le_concatenatedCore`) and preserves all temporal and
space-time rank-bottleneck bounds.
-/

public section

namespace Papers.arxiv_2605_08746

open InnerProductSpace
open scoped Matrix Kronecker RealInnerProductSpace

/-! ### 1. Single-Block Transformer Global Empirical NTK and Multi-Block Loewner Bounds -/

section TransformerGlobalNTK

section MatrixDiffHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma differentiable_matrix_iff {κ ν : Type*} [Fintype κ] [Fintype ν]
    {f : E → Matrix κ ν ℝ} : Differentiable ℝ f ↔ ∀ i j, Differentiable ℝ (fun x ↦ f x i j) := by
  classical
  refine ⟨fun hf i j ↦ ?_, fun h ↦ ?_⟩
  · have heq : (fun x ↦ f x i j) = fun x ↦ ⟪Matrix.single i j (1 : ℝ), f x⟫ := by
      ext x; rw [frobenius_inner_apply, Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp
        · intro b _ hb; simp [Matrix.single_apply_of_col_ne i i hb.symm]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      · intro a _ ha
        exact Finset.sum_eq_zero fun b _ ↦ by simp [Matrix.single_apply_of_row_ne ha.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [heq]; exact (innerSL ℝ (Matrix.single i j (1 : ℝ))).differentiable.comp hf
  · have hsum : f = fun x ↦ ∑ i : κ, ∑ j : ν, (f x i j) • Matrix.single i j (1 : ℝ) := by
      ext x i₀ j₀; simpa only [Matrix.smul_single, smul_eq_mul, mul_one] using
        congr_fun₂ (Matrix.matrix_eq_sum_single (f x)) i₀ j₀
    rw [hsum]
    exact Differentiable.fun_sum fun i _ ↦ Differentiable.fun_sum fun j _ ↦ (h i j).smul_const _

private lemma differentiable_matrix_mul {κ μ ν : Type*} [Fintype κ] [Fintype μ] [Fintype ν]
    {f : E → Matrix κ μ ℝ} {g : E → Matrix μ ν ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) : Differentiable ℝ (fun x ↦ f x * g x) :=
  differentiable_matrix_iff.mpr fun i j ↦ Differentiable.fun_sum fun k _ ↦
    (differentiable_matrix_iff.mp hf i k).mul (differentiable_matrix_iff.mp hg k j)

private lemma differentiable_matrix_transpose {κ ν : Type*} [Fintype κ] [Fintype ν]
    {f : E → Matrix κ ν ℝ} (hf : Differentiable ℝ f) : Differentiable ℝ (fun x ↦ (f x)ᵀ) :=
  differentiable_matrix_iff.mpr fun j i ↦ differentiable_matrix_iff.mp hf i j

private lemma differentiable_matrix_map {κ ν : Type*} [Fintype κ] [Fintype ν]
    {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) {f : E → Matrix κ ν ℝ} (hf : Differentiable ℝ f) :
    Differentiable ℝ (fun x ↦ (f x).map σ) :=
  differentiable_matrix_iff.mpr fun i j ↦ hσ.comp (differentiable_matrix_iff.mp hf i j)

end MatrixDiffHelpers

private lemma differentiable_rowSoftmaxMatrix {τ : Type*} [Fintype τ] :
    Differentiable ℝ (rowSoftmaxMatrix : Matrix τ τ ℝ → Matrix τ τ ℝ) := by
  rw [differentiable_matrix_iff]; intro t s
  have hentry (a b : τ) : Differentiable ℝ (fun M : Matrix τ τ ℝ ↦ M a b) :=
    differentiable_matrix_iff.mp differentiable_id a b
  simp only [rowSoftmaxMatrix_apply, Finset.softmax_apply, div_eq_mul_inv]
  exact (Real.differentiable_exp.comp (hentry t s)).mul
    ((Differentiable.fun_sum fun u _ ↦ Real.differentiable_exp.comp (hentry t u)).inv
      fun S ↦ (Finset.sum_exp_pos ⟨t, Finset.mem_univ t⟩ (S t)).ne')

private lemma clm_le_trans {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [CompleteSpace S] {A B C : S →L[ℝ] S} (hAB : A ≤ B) (hBC : B ≤ C) : A ≤ C := by
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_iff'] at hAB hBC ⊢
  refine ⟨by simpa only [sub_add_sub_cancel] using hBC.1.add hAB.1, fun u ↦ ?_⟩
  have h := add_nonneg (hBC.2 u) (hAB.2 u)
  rwa [← inner_add_left, ← add_apply, sub_add_sub_cancel] at h

private lemma clm_add_le_add_right {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    {A B : S →L[ℝ] S} (hAB : A ≤ B) (C : S →L[ℝ] S) : A + C ≤ B + C := by
  rw [ContinuousLinearMap.le_def] at hAB ⊢; rwa [add_sub_add_right_eq_sub]

private lemma clm_add_le_add {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [CompleteSpace S] {A B C D : S →L[ℝ] S} (hAB : A ≤ B) (hCD : C ≤ D) : A + C ≤ B + D := by
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_iff'] at hAB hCD ⊢
  refine ⟨by simpa only [← add_sub_add_comm] using hAB.1.add hCD.1, fun u ↦ ?_⟩
  have h := add_nonneg (hAB.2 u) (hCD.2 u)
  rwa [← inner_add_left, ← add_apply, ← add_sub_add_comm] at h

/-- $\ell^2$ Hilbert parameter space of $(W_Q, W_K)$. -/
abbrev AttnQKParams (n_in n_attn : ℕ) : Type :=
  WithLp 2 (Matrix (Fin n_attn) (Fin n_in) ℝ × Matrix (Fin n_attn) (Fin n_in) ℝ)

/-- $\ell^2$ Hilbert parameter space of $(W_Q, W_K, W_V)$. -/
abbrev AttnQKVParams (n_in n_attn : ℕ) : Type :=
  WithLp 2 (AttnQKParams n_in n_attn × Matrix (Fin n_attn) (Fin n_in) ℝ)

/-- $\ell^2$ Hilbert parameter space of the self-attention weights $(W_Q, W_K, W_V, W_O)$. -/
abbrev AttnWeightParams (n_in n_attn n_mlp : ℕ) : Type :=
  WithLp 2 (AttnQKVParams n_in n_attn × Matrix (Fin n_mlp) (Fin n_attn) ℝ)

/-- $\ell^2$ Hilbert parameter space of the `m_layers` hidden MLP weight matrices. -/
abbrev MLPWeightParams (n_mlp m_layers : ℕ) : Type :=
  PiLp 2 (fun _ : Fin m_layers ↦ Matrix (Fin n_mlp) (Fin n_mlp) ℝ)

/-- Combined $\ell^2$ Hilbert parameter space of `(W_Q, W_K, W_V, W_O, W_mlp)`. -/
abbrev TransformerParams (n_in n_attn n_mlp m_layers : ℕ) : Type :=
  WithLp 2 (AttnWeightParams n_in n_attn n_mlp × MLPWeightParams n_mlp m_layers)

/-- Packs `(W_Q, W_K, W_V, W_O, W_mlp)` into `TransformerParams`. -/
def mkTransformerParams {n_in n_attn n_mlp m_layers : ℕ}
    (W_Q W_K W_V : Matrix (Fin n_attn) (Fin n_in) ℝ) (W_O : Matrix (Fin n_mlp) (Fin n_attn) ℝ)
    (W_mlp : Fin m_layers → Matrix (Fin n_mlp) (Fin n_mlp) ℝ) :
    TransformerParams n_in n_attn n_mlp m_layers :=
  WithLp.toLp 2
    (WithLp.toLp 2 (WithLp.toLp 2 (WithLp.toLp 2 (W_Q, W_K), W_V), W_O), WithLp.toLp 2 W_mlp)

@[simp]
theorem mkTransformerParams_W_Q {n_in n_attn n_mlp m_layers : ℕ}
    (W_Q W_K W_V : Matrix (Fin n_attn) (Fin n_in) ℝ) (W_O : Matrix (Fin n_mlp) (Fin n_attn) ℝ)
    (W_mlp : Fin m_layers → Matrix (Fin n_mlp) (Fin n_mlp) ℝ) :
    (mkTransformerParams W_Q W_K W_V W_O W_mlp).fst.fst.fst.fst = W_Q := by rfl

@[simp]
theorem mkTransformerParams_W_K {n_in n_attn n_mlp m_layers : ℕ}
    (W_Q W_K W_V : Matrix (Fin n_attn) (Fin n_in) ℝ) (W_O : Matrix (Fin n_mlp) (Fin n_attn) ℝ)
    (W_mlp : Fin m_layers → Matrix (Fin n_mlp) (Fin n_mlp) ℝ) :
    (mkTransformerParams W_Q W_K W_V W_O W_mlp).fst.fst.fst.snd = W_K := by rfl

@[simp]
theorem mkTransformerParams_W_V {n_in n_attn n_mlp m_layers : ℕ}
    (W_Q W_K W_V : Matrix (Fin n_attn) (Fin n_in) ℝ) (W_O : Matrix (Fin n_mlp) (Fin n_attn) ℝ)
    (W_mlp : Fin m_layers → Matrix (Fin n_mlp) (Fin n_mlp) ℝ) :
    (mkTransformerParams W_Q W_K W_V W_O W_mlp).fst.fst.snd = W_V := by rfl

@[simp]
theorem mkTransformerParams_W_O {n_in n_attn n_mlp m_layers : ℕ}
    (W_Q W_K W_V : Matrix (Fin n_attn) (Fin n_in) ℝ) (W_O : Matrix (Fin n_mlp) (Fin n_attn) ℝ)
    (W_mlp : Fin m_layers → Matrix (Fin n_mlp) (Fin n_mlp) ℝ) :
    (mkTransformerParams W_Q W_K W_V W_O W_mlp).fst.snd = W_O := by rfl

@[simp]
theorem mkTransformerParams_W_mlp {n_in n_attn n_mlp m_layers : ℕ}
    (W_Q W_K W_V : Matrix (Fin n_attn) (Fin n_in) ℝ) (W_O : Matrix (Fin n_mlp) (Fin n_attn) ℝ)
    (W_mlp : Fin m_layers → Matrix (Fin n_mlp) (Fin n_mlp) ℝ) (ℓ : Fin m_layers) :
    (mkTransformerParams W_Q W_K W_V W_O W_mlp).snd ℓ = W_mlp ℓ := by rfl

/-- Forward map `(X, θ) ↦ transformerOutput` on `TransformerParams`. -/
noncomputable def transformerForward {β τ : Type*} [Fintype τ]
    {n_in n_attn n_mlp m_layers n_out : ℕ} (σ : ℝ → ℝ) (b_mlp : Fin m_layers → Fin n_mlp → ℝ)
    (W_L : Matrix (Fin n_out) (Fin n_mlp) ℝ) (b_L : Fin n_out → ℝ)
    (X : β → Matrix τ (Fin n_in) ℝ) (θ : TransformerParams n_in n_attn n_mlp m_layers) :
    Matrix (β × τ) (Fin n_out) ℝ :=
  transformerOutput σ X θ.fst.fst.fst.fst θ.fst.fst.fst.snd θ.fst.fst.snd θ.fst.snd
    (fun ℓ ↦ θ.snd ℓ) b_mlp W_L b_L

theorem transformerForward_def {β τ : Type*} [Fintype τ]
    {n_in n_attn n_mlp m_layers n_out : ℕ} (σ : ℝ → ℝ) (b_mlp : Fin m_layers → Fin n_mlp → ℝ)
    (W_L : Matrix (Fin n_out) (Fin n_mlp) ℝ) (b_L : Fin n_out → ℝ)
    (X : β → Matrix τ (Fin n_in) ℝ) (θ : TransformerParams n_in n_attn n_mlp m_layers) :
    transformerForward σ b_mlp W_L b_L X θ =
      transformerOutput σ X θ.fst.fst.fst.fst θ.fst.fst.fst.snd θ.fst.fst.snd θ.fst.snd
        (fun ℓ ↦ θ.snd ℓ) b_mlp W_L b_L := by rfl

@[simp]
theorem transformerForward_mkTransformerParams {β τ : Type*} [Fintype τ]
    {n_in n_attn n_mlp m_layers n_out : ℕ} (σ : ℝ → ℝ) (b_mlp : Fin m_layers → Fin n_mlp → ℝ)
    (W_L : Matrix (Fin n_out) (Fin n_mlp) ℝ) (b_L : Fin n_out → ℝ)
    (X : β → Matrix τ (Fin n_in) ℝ)
    (W_Q W_K W_V : Matrix (Fin n_attn) (Fin n_in) ℝ) (W_O : Matrix (Fin n_mlp) (Fin n_attn) ℝ)
    (W_mlp : Fin m_layers → Matrix (Fin n_mlp) (Fin n_mlp) ℝ) :
    transformerForward σ b_mlp W_L b_L X (mkTransformerParams W_Q W_K W_V W_O W_mlp) =
      transformerOutput σ X W_Q W_K W_V W_O W_mlp b_mlp W_L b_L := by rfl

/-- Explicit global implicit constraint `Y - transformerForward X θ` of the Transformer block. -/
noncomputable def transformerConstraint {β τ : Type*} [Fintype τ]
    {n_in n_attn n_mlp m_layers n_out : ℕ} (σ : ℝ → ℝ) (b_mlp : Fin m_layers → Fin n_mlp → ℝ)
    (W_L : Matrix (Fin n_out) (Fin n_mlp) ℝ) (b_L : Fin n_out → ℝ) :
    Matrix (β × τ) (Fin n_out) ℝ → (β → Matrix τ (Fin n_in) ℝ) →
      TransformerParams n_in n_attn n_mlp m_layers → Matrix (β × τ) (Fin n_out) ℝ :=
  explicitConstraint (transformerForward (n_attn := n_attn) σ b_mlp W_L b_L)

theorem transformerConstraint_def {β τ : Type*} [Fintype τ]
    {n_in n_attn n_mlp m_layers n_out : ℕ} (σ : ℝ → ℝ) (b_mlp : Fin m_layers → Fin n_mlp → ℝ)
    (W_L : Matrix (Fin n_out) (Fin n_mlp) ℝ) (b_L : Fin n_out → ℝ) :
    transformerConstraint (β := β) (τ := τ) (n_in := n_in) (n_attn := n_attn) σ b_mlp W_L b_L =
      explicitConstraint (transformerForward (n_attn := n_attn) σ b_mlp W_L b_L) := by rfl

/-- Combined $\ell^2$ Hilbert parameter space including the trainable readout matrix `W_L`. -/
abbrev TransformerFullParams (n_in n_attn n_mlp m_layers n_out : ℕ) : Type :=
  WithLp 2 (TransformerParams n_in n_attn n_mlp m_layers × Matrix (Fin n_out) (Fin n_mlp) ℝ)

/-- Packs `(θ, W_L)` into `TransformerFullParams`. -/
def mkTransformerFullParams {n_in n_attn n_mlp m_layers n_out : ℕ}
    (θ : TransformerParams n_in n_attn n_mlp m_layers) (W_L : Matrix (Fin n_out) (Fin n_mlp) ℝ) :
    TransformerFullParams n_in n_attn n_mlp m_layers n_out :=
  WithLp.toLp 2 (θ, W_L)

@[simp]
theorem mkTransformerFullParams_fst {n_in n_attn n_mlp m_layers n_out : ℕ}
    (θ : TransformerParams n_in n_attn n_mlp m_layers) (W_L : Matrix (Fin n_out) (Fin n_mlp) ℝ) :
    (mkTransformerFullParams θ W_L).fst = θ := by rfl

@[simp]
theorem mkTransformerFullParams_snd {n_in n_attn n_mlp m_layers n_out : ℕ}
    (θ : TransformerParams n_in n_attn n_mlp m_layers) (W_L : Matrix (Fin n_out) (Fin n_mlp) ℝ) :
    (mkTransformerFullParams θ W_L).snd = W_L := by rfl

/-- Forward map `(X, θ_full) ↦ transformerForward σ b_mlp θ_full.snd b_L X θ_full.fst` when the
readout matrix `W_L = θ_full.snd` is trained jointly with `(W_Q, W_K, W_V, W_O, W_mlp)`. -/
noncomputable def transformerFullForward {β τ : Type*} [Fintype τ]
    {n_in n_attn n_mlp m_layers n_out : ℕ} (σ : ℝ → ℝ) (b_mlp : Fin m_layers → Fin n_mlp → ℝ)
    (b_L : Fin n_out → ℝ) (X : β → Matrix τ (Fin n_in) ℝ)
    (θ_full : TransformerFullParams n_in n_attn n_mlp m_layers n_out) :
    Matrix (β × τ) (Fin n_out) ℝ :=
  transformerForward σ b_mlp θ_full.snd b_L X θ_full.fst

theorem transformerFullForward_def {β τ : Type*} [Fintype τ]
    {n_in n_attn n_mlp m_layers n_out : ℕ} (σ : ℝ → ℝ) (b_mlp : Fin m_layers → Fin n_mlp → ℝ)
    (b_L : Fin n_out → ℝ) (X : β → Matrix τ (Fin n_in) ℝ)
    (θ_full : TransformerFullParams n_in n_attn n_mlp m_layers n_out) :
    transformerFullForward σ b_mlp b_L X θ_full =
      transformerForward σ b_mlp θ_full.snd b_L X θ_full.fst := by rfl

@[simp]
theorem transformerFullForward_mkTransformerFullParams {β τ : Type*} [Fintype τ]
    {n_in n_attn n_mlp m_layers n_out : ℕ} (σ : ℝ → ℝ) (b_mlp : Fin m_layers → Fin n_mlp → ℝ)
    (b_L : Fin n_out → ℝ) (X : β → Matrix τ (Fin n_in) ℝ)
    (θ : TransformerParams n_in n_attn n_mlp m_layers) (W_L : Matrix (Fin n_out) (Fin n_mlp) ℝ) :
    transformerFullForward σ b_mlp b_L X (mkTransformerFullParams θ W_L) =
      transformerForward σ b_mlp W_L b_L X θ := by rfl

/-- Explicit global implicit constraint `Y - transformerFullForward σ b_mlp b_L X θ_full` with
trainable readout weight matrix `W_L = θ_full.snd`. -/
noncomputable def transformerFullConstraint {β τ : Type*} [Fintype τ]
    {n_in n_attn n_mlp m_layers n_out : ℕ} (σ : ℝ → ℝ) (b_mlp : Fin m_layers → Fin n_mlp → ℝ)
    (b_L : Fin n_out → ℝ) :
    Matrix (β × τ) (Fin n_out) ℝ → (β → Matrix τ (Fin n_in) ℝ) →
      TransformerFullParams n_in n_attn n_mlp m_layers n_out → Matrix (β × τ) (Fin n_out) ℝ :=
  explicitConstraint (transformerFullForward (n_attn := n_attn) (n_out := n_out) σ b_mlp b_L)

theorem transformerFullConstraint_def {β τ : Type*} [Fintype τ]
    {n_in n_attn n_mlp m_layers n_out : ℕ} (σ : ℝ → ℝ) (b_mlp : Fin m_layers → Fin n_mlp → ℝ)
    (b_L : Fin n_out → ℝ) :
    transformerFullConstraint (β := β) (τ := τ) (n_in := n_in) (n_attn := n_attn) σ b_mlp b_L =
      explicitConstraint
        (transformerFullForward (n_attn := n_attn) (n_out := n_out) σ b_mlp b_L) := by rfl

/-- Suffix evaluation of the post-attention MLP replacing hidden state `t` with `Z`. -/
def mlpSuffix {β τ : Type*} {n_mlp m_layers : ℕ} (σ : ℝ → ℝ)
    (W_mlp : Fin m_layers → Matrix (Fin n_mlp) (Fin n_mlp) ℝ)
    (b_mlp : Fin m_layers → Fin n_mlp → ℝ) (t : ℕ) (Z : Matrix (β × τ) (Fin n_mlp) ℝ) :
    Fin (m_layers + 1) → Matrix (β × τ) (Fin n_mlp) ℝ :=
  Fin.induction Z fun j prev ↦
    if j.1 + 1 ≤ t then Z else (prev * (W_mlp j)ᵀ + Matrix.replicateRow (β × τ) (b_mlp j)).map σ

@[simp, grind =]
theorem mlpSuffix_zero {β τ : Type*} {n_mlp m_layers : ℕ} (σ : ℝ → ℝ)
    (W_mlp : Fin m_layers → Matrix (Fin n_mlp) (Fin n_mlp) ℝ)
    (b_mlp : Fin m_layers → Fin n_mlp → ℝ) (t : ℕ) (Z : Matrix (β × τ) (Fin n_mlp) ℝ) :
    mlpSuffix σ W_mlp b_mlp t Z 0 = Z := Fin.induction_zero _ _

@[simp, grind =]
theorem mlpSuffix_succ {β τ : Type*} {n_mlp m_layers : ℕ} (σ : ℝ → ℝ)
    (W_mlp : Fin m_layers → Matrix (Fin n_mlp) (Fin n_mlp) ℝ)
    (b_mlp : Fin m_layers → Fin n_mlp → ℝ) (t : ℕ) (Z : Matrix (β × τ) (Fin n_mlp) ℝ)
    (j : Fin m_layers) :
    mlpSuffix σ W_mlp b_mlp t Z j.succ =
      if j.1 + 1 ≤ t then Z
      else (mlpSuffix σ W_mlp b_mlp t Z j.castSucc * (W_mlp j)ᵀ +
        Matrix.replicateRow (β × τ) (b_mlp j)).map σ := Fin.induction_succ _ _ j

private lemma mlpHidden_congr_lt {β τ : Type*} {n_mlp m_layers : ℕ} (σ : ℝ → ℝ)
    (Y_attn : Matrix (β × τ) (Fin n_mlp) ℝ)
    (W₁ W₂ : Fin m_layers → Matrix (Fin n_mlp) (Fin n_mlp) ℝ)
    (b_mlp : Fin m_layers → Fin n_mlp → ℝ) (k : Fin (m_layers + 1)) :
    (∀ j : Fin m_layers, j.1 < k.1 → W₁ j = W₂ j) →
      mlpHidden σ Y_attn W₁ b_mlp k = mlpHidden σ Y_attn W₂ b_mlp k := by
  induction k using Fin.induction with
  | zero => intro _; rw [mlpHidden_zero, mlpHidden_zero]
  | succ j ih =>
    intro hW; rw [mlpHidden_succ, mlpHidden_succ,
      ih fun i hi ↦ hW i (by rw [Fin.val_castSucc] at hi; rw [Fin.val_succ]; omega),
      hW j (by rw [Fin.val_succ]; omega)]

private lemma mlpHidden_update_ge {β τ : Type*} {n_mlp m_layers : ℕ} (σ : ℝ → ℝ)
    (Y_attn : Matrix (β × τ) (Fin n_mlp) ℝ)
    (W_mlp : Fin m_layers → Matrix (Fin n_mlp) (Fin n_mlp) ℝ)
    (b_mlp : Fin m_layers → Fin n_mlp → ℝ) (ℓ : Fin m_layers)
    (W' : Matrix (Fin n_mlp) (Fin n_mlp) ℝ) (k : Fin (m_layers + 1)) :
    ℓ.1 + 1 ≤ k.1 →
      mlpHidden σ Y_attn (Function.update W_mlp ℓ W') b_mlp k =
        mlpSuffix σ W_mlp b_mlp (ℓ.1 + 1)
          ((mlpHidden σ Y_attn W_mlp b_mlp ℓ.castSucc * W'ᵀ +
            Matrix.replicateRow (β × τ) (b_mlp ℓ)).map σ) k := by
  induction k using Fin.induction with
  | zero => intro hle; exact absurd hle (Nat.not_succ_le_zero _)
  | succ j ih =>
    intro hle; rw [Fin.val_succ] at hle; rw [mlpHidden_succ, mlpSuffix_succ]
    split_ifs with hle'
    · have hjℓ : j = ℓ := Fin.ext (by omega)
      subst hjℓ
      rw [Function.update_self,
        mlpHidden_congr_lt σ Y_attn _ W_mlp b_mlp j.castSucc fun i hi ↦
          Function.update_of_ne (Fin.ne_of_lt (by rwa [Fin.val_castSucc] at hi)) W' W_mlp]
    · rw [ih (by rw [Fin.val_castSucc]; omega), Function.update_of_ne (Fin.ne_of_gt (by omega))]

/-- Channel-wise evaluation map from `(Q_flat, K_flat, Z_flat)` to flattened `attnContext`. -/
noncomputable def attnContextFromQKV {β τ : Type*} [Fintype τ] {n_attn : ℕ}
    (Q_flat K_flat Z_flat : Matrix (β × τ) (Fin n_attn) ℝ) : Matrix (β × τ) (Fin n_attn) ℝ :=
  flattenBatchTime fun b ↦
    rowSoftmaxMatrix ((Real.sqrt (n_attn : ℝ))⁻¹ •
      ((Matrix.of fun t a ↦ Q_flat (b, t) a) * (Matrix.of fun t a ↦ K_flat (b, t) a)ᵀ)) *
      Matrix.of fun t a ↦ Z_flat (b, t) a

/-- Stacked output-channel index type of `(W_Q, W_K, W_V, W_O, W_mlp)`. -/
abbrev TransformerOutIdx (n_attn n_mlp m_layers : ℕ) : Type :=
  (((Fin n_attn ⊕ Fin n_attn) ⊕ Fin n_attn) ⊕ Fin n_mlp) ⊕ (Fin m_layers × Fin n_mlp)

/-- Stacked output-channel index type of `(W_Q, W_K, W_V, W_O, W_mlp, W_L)`. -/
abbrev TransformerFullOutIdx (n_attn n_mlp m_layers n_out : ℕ) : Type :=
  (((Fin n_attn ⊕ Fin n_attn) ⊕ Fin n_attn) ⊕ Fin n_mlp) ⊕
    (Fin (m_layers + 1) × (Fin n_mlp ⊕ Fin n_out))

section PerBlockPropagators

variable {β τ : Type*} [Fintype β] [Fintype τ] {n_in n_attn n_mlp m_layers n_out : ℕ}
  (σ : ℝ → ℝ) (b_mlp : Fin m_layers → Fin n_mlp → ℝ)
  (W_L : Matrix (Fin n_out) (Fin n_mlp) ℝ) (b_L : Fin n_out → ℝ)
  (X : β → Matrix τ (Fin n_in) ℝ) (θ : TransformerParams n_in n_attn n_mlp m_layers)

/-- Propagator $P_Q$ mapping query-site perturbations to Transformer output perturbations. -/
noncomputable def transformerPropQ :
    Matrix (β × τ) (Fin n_attn) ℝ →L[ℝ] Matrix (β × τ) (Fin n_out) ℝ :=
  fderiv ℝ (fun Q' ↦ mlpHidden σ
    (attnContextFromQKV Q' (flattenBatchTime X * θ.fst.fst.fst.sndᵀ)
      (flattenBatchTime X * θ.fst.fst.sndᵀ) * θ.fst.sndᵀ)
    (fun ℓ ↦ θ.snd ℓ) b_mlp (Fin.last m_layers) * W_Lᵀ + Matrix.replicateRow (β × τ) b_L)
    (flattenBatchTime X * θ.fst.fst.fst.fstᵀ)

/-- Propagator $P_K$ mapping key-site perturbations to Transformer output perturbations. -/
noncomputable def transformerPropK :
    Matrix (β × τ) (Fin n_attn) ℝ →L[ℝ] Matrix (β × τ) (Fin n_out) ℝ :=
  fderiv ℝ (fun K' ↦ mlpHidden σ
    (attnContextFromQKV (flattenBatchTime X * θ.fst.fst.fst.fstᵀ) K'
      (flattenBatchTime X * θ.fst.fst.sndᵀ) * θ.fst.sndᵀ)
    (fun ℓ ↦ θ.snd ℓ) b_mlp (Fin.last m_layers) * W_Lᵀ + Matrix.replicateRow (β × τ) b_L)
    (flattenBatchTime X * θ.fst.fst.fst.sndᵀ)

/-- Propagator $P_V$ mapping value-site perturbations to Transformer output perturbations. -/
noncomputable def transformerPropV :
    Matrix (β × τ) (Fin n_attn) ℝ →L[ℝ] Matrix (β × τ) (Fin n_out) ℝ :=
  fderiv ℝ (fun Z' ↦ mlpHidden σ
    (attnContextFromQKV (flattenBatchTime X * θ.fst.fst.fst.fstᵀ)
      (flattenBatchTime X * θ.fst.fst.fst.sndᵀ) Z' * θ.fst.sndᵀ)
    (fun ℓ ↦ θ.snd ℓ) b_mlp (Fin.last m_layers) * W_Lᵀ + Matrix.replicateRow (β × τ) b_L)
    (flattenBatchTime X * θ.fst.fst.sndᵀ)

/-- Propagator $P_O$ mapping attention-output perturbations to Transformer output perturbations. -/
noncomputable def transformerPropO :
    Matrix (β × τ) (Fin n_mlp) ℝ →L[ℝ] Matrix (β × τ) (Fin n_out) ℝ :=
  fderiv ℝ (fun Y' ↦ mlpHidden σ Y' (fun ℓ ↦ θ.snd ℓ) b_mlp (Fin.last m_layers) * W_Lᵀ +
    Matrix.replicateRow (β × τ) b_L)
    (flattenBatchTime (attnContext X θ.fst.fst.fst.fst θ.fst.fst.fst.snd θ.fst.fst.snd) *
      θ.fst.sndᵀ)

omit X in
/-- Post-activation suffix evaluation map from the `ℓ`-th MLP pre-activation site to output. -/
noncomputable def mlpLayerPostMap (ℓ : Fin m_layers)
    (U : Matrix (β × τ) (Fin n_mlp) ℝ) : Matrix (β × τ) (Fin n_out) ℝ :=
  mlpSuffix σ (fun j ↦ θ.snd j) b_mlp (ℓ.1 + 1)
    ((U + Matrix.replicateRow (β × τ) (b_mlp ℓ)).map σ) (Fin.last m_layers) * W_Lᵀ +
      Matrix.replicateRow (β × τ) b_L

/-- Propagator $P_{\mathrm{mlp}, \ell}$ mapping the $\ell$-th MLP pre-activation site to output. -/
noncomputable def transformerPropMLP (ℓ : Fin m_layers) :
    Matrix (β × τ) (Fin n_mlp) ℝ →L[ℝ] Matrix (β × τ) (Fin n_out) ℝ :=
  let Y_attn := flattenBatchTime
    (attnOutput X θ.fst.fst.fst.fst θ.fst.fst.fst.snd θ.fst.fst.snd θ.fst.snd)
  let H_ℓ := mlpHidden σ Y_attn (fun j ↦ θ.snd j) b_mlp ℓ.castSucc
  fderiv ℝ (mlpLayerPostMap σ b_mlp W_L b_L θ ℓ) (H_ℓ * (θ.snd ℓ)ᵀ)

/-- Concatenated multi-block propagator $\mathcal{P}_{\mathrm{cat}}$ across `TransformerOutIdx`. -/
noncomputable def transformerCatPropagator :
    Matrix (β × τ) (TransformerOutIdx n_attn n_mlp m_layers) ℝ →L[ℝ] Matrix (β × τ) (Fin n_out) ℝ :=
  coprodColsCLM (coprodColsCLM (coprodColsCLM
    (coprodColsCLM (transformerPropQ σ b_mlp W_L b_L X θ) (transformerPropK σ b_mlp W_L b_L X θ))
    (transformerPropV σ b_mlp W_L b_L X θ)) (transformerPropO σ b_mlp W_L b_L X θ))
    (coprodFamilyCLM (transformerPropMLP σ b_mlp W_L b_L X θ))

/-- Combined MLP-and-readout block propagator family over `Fin (m_layers + 1)` when `W_L` is
trained jointly with `(W_Q, W_K, W_V, W_O, W_mlp)`. -/
noncomputable def transformerFullPropMLP
    (θ_full : TransformerFullParams n_in n_attn n_mlp m_layers n_out) :
    Fin (m_layers + 1) →
      (Matrix (β × τ) (Fin n_mlp ⊕ Fin n_out) ℝ →L[ℝ] Matrix (β × τ) (Fin n_out) ℝ) :=
  Fin.lastCases
    (coprodColsCLM (0 : Matrix (β × τ) (Fin n_mlp) ℝ →L[ℝ] Matrix (β × τ) (Fin n_out) ℝ)
      (ContinuousLinearMap.id ℝ (Matrix (β × τ) (Fin n_out) ℝ)))
    fun ℓ ↦ coprodColsCLM (transformerPropMLP σ b_mlp θ_full.snd b_L X θ_full.fst ℓ)
      (0 : Matrix (β × τ) (Fin n_out) ℝ →L[ℝ] Matrix (β × τ) (Fin n_out) ℝ)

/-- Concatenated multi-block propagator $\mathcal{P}_{\mathrm{full}}$ across
`TransformerFullOutIdx` when the readout matrix `W_L = θ_full.snd` is also trained. -/
noncomputable def transformerFullCatPropagator
    (θ_full : TransformerFullParams n_in n_attn n_mlp m_layers n_out) :
    Matrix (β × τ) (TransformerFullOutIdx n_attn n_mlp m_layers n_out) ℝ →L[ℝ]
      Matrix (β × τ) (Fin n_out) ℝ :=
  coprodColsCLM (coprodColsCLM (coprodColsCLM
    (coprodColsCLM (transformerPropQ σ b_mlp θ_full.snd b_L X θ_full.fst)
      (transformerPropK σ b_mlp θ_full.snd b_L X θ_full.fst))
    (transformerPropV σ b_mlp θ_full.snd b_L X θ_full.fst))
    (transformerPropO σ b_mlp θ_full.snd b_L X θ_full.fst))
    (coprodFamilyCLM (transformerFullPropMLP σ b_mlp b_L X θ_full))

end PerBlockPropagators

private lemma differentiable_attnContextFromQKV {E β τ : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype β] [Fintype τ] {n_attn : ℕ}
    {fQ fK fZ : E → Matrix (β × τ) (Fin n_attn) ℝ}
    (hQ : Differentiable ℝ fQ) (hK : Differentiable ℝ fK) (hZ : Differentiable ℝ fZ) :
    Differentiable ℝ (fun x ↦ attnContextFromQKV (fQ x) (fK x) (fZ x)) := by
  rw [differentiable_matrix_iff]; rintro ⟨b, t⟩ a
  simp only [attnContextFromQKV, flattenBatchTime_apply]
  have hsl (f : E → Matrix (β × τ) (Fin n_attn) ℝ) (hf : Differentiable ℝ f) :
      Differentiable ℝ (fun x ↦ Matrix.of fun t' a' ↦ f x (b, t') a') :=
    differentiable_matrix_iff.mpr fun t' a' ↦ differentiable_matrix_iff.mp hf (b, t') a'
  have hSb := (differentiable_matrix_mul (hsl fQ hQ)
    (differentiable_matrix_transpose (hsl fK hK))).const_smul (Real.sqrt (n_attn : ℝ))⁻¹
  exact differentiable_matrix_iff.mp
    (differentiable_matrix_mul (differentiable_rowSoftmaxMatrix.comp hSb) (hsl fZ hZ)) t a

private lemma differentiable_mlpHidden {E β τ : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype β] [Fintype τ] {n_mlp m_layers : ℕ}
    {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) {fY : E → Matrix (β × τ) (Fin n_mlp) ℝ}
    {fW : Fin m_layers → E → Matrix (Fin n_mlp) (Fin n_mlp) ℝ}
    (b_mlp : Fin m_layers → Fin n_mlp → ℝ)
    (hfY : Differentiable ℝ fY) (hfW : ∀ ℓ, Differentiable ℝ (fW ℓ)) (k : Fin (m_layers + 1)) :
    Differentiable ℝ (fun x ↦ mlpHidden σ (fY x) (fun ℓ ↦ fW ℓ x) b_mlp k) := by
  induction k using Fin.induction with
  | zero => simpa only [mlpHidden_zero] using hfY
  | succ j ih =>
    simp only [mlpHidden_succ]
    exact differentiable_matrix_map hσ <|
      (differentiable_matrix_mul ih (differentiable_matrix_transpose (hfW j))).add_const _

private lemma differentiable_mlpSuffix {E β τ : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype β] [Fintype τ] {n_mlp m_layers : ℕ}
    {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) (W_mlp : Fin m_layers → Matrix (Fin n_mlp) (Fin n_mlp) ℝ)
    (b_mlp : Fin m_layers → Fin n_mlp → ℝ) (t : ℕ)
    {fZ : E → Matrix (β × τ) (Fin n_mlp) ℝ} (hfZ : Differentiable ℝ fZ) (k : Fin (m_layers + 1)) :
    Differentiable ℝ (fun x ↦ mlpSuffix σ W_mlp b_mlp t (fZ x) k) := by
  induction k using Fin.induction with
  | zero => simpa only [mlpSuffix_zero] using hfZ
  | succ j ih =>
    simp only [mlpSuffix_succ]; split_ifs
    · exact hfZ
    · exact differentiable_matrix_map hσ <|
        (differentiable_matrix_mul ih (differentiable_const (𝕜 := ℝ) (W_mlp j)ᵀ)).add_const _

private lemma attnContextFromQKV_eq {β τ : Type*} [Fintype τ] {n_in n_attn : ℕ}
    (X : β → Matrix τ (Fin n_in) ℝ) (W_Q W_K W_V : Matrix (Fin n_attn) (Fin n_in) ℝ) :
    attnContextFromQKV (flattenBatchTime X * W_Qᵀ) (flattenBatchTime X * W_Kᵀ)
        (flattenBatchTime X * W_Vᵀ) =
      flattenBatchTime (attnContext X W_Q W_K W_V) := by
  rw [← flattenBatchTime_attnQuery, ← flattenBatchTime_attnKey, ← flattenBatchTime_attnValue]
  ext ⟨b, t⟩ a
  simp only [attnContextFromQKV, flattenBatchTime_apply, attnContext_def, attnScores_def]
  rfl

/-- Differentiability of `transformerForward` with respect to `θ` when `σ` is differentiable. -/
theorem differentiable_transformerForward {β τ : Type*} [Fintype β] [Fintype τ]
    {n_in n_attn n_mlp m_layers n_out : ℕ} {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ)
    (b_mlp : Fin m_layers → Fin n_mlp → ℝ) (W_L : Matrix (Fin n_out) (Fin n_mlp) ℝ)
    (b_L : Fin n_out → ℝ) (X : β → Matrix τ (Fin n_in) ℝ) :
    Differentiable ℝ (transformerForward (n_attn := n_attn) σ b_mlp W_L b_L X) := by
  let p₁ := WithLp.fstL 2 ℝ (AttnWeightParams n_in n_attn n_mlp) (MLPWeightParams n_mlp m_layers)
  let p₂ := WithLp.sndL 2 ℝ (AttnWeightParams n_in n_attn n_mlp) (MLPWeightParams n_mlp m_layers)
  let pQKV :=
    (WithLp.fstL 2 ℝ (AttnQKVParams n_in n_attn) (Matrix (Fin n_mlp) (Fin n_attn) ℝ)).comp p₁
  let pQK :=
    (WithLp.fstL 2 ℝ (AttnQKParams n_in n_attn) (Matrix (Fin n_attn) (Fin n_in) ℝ)).comp pQKV
  have hWQ := ((WithLp.fstL 2 ℝ _ _).comp pQK).differentiable
  have hWK := ((WithLp.sndL 2 ℝ _ _).comp pQK).differentiable
  have hWV := ((WithLp.sndL 2 ℝ _ _).comp pQKV).differentiable
  have hWO := ((WithLp.sndL 2 ℝ _ _).comp p₁).differentiable
  have hWmlp (ℓ : Fin m_layers) := ((PiLp.proj (𝕜 := ℝ) 2 _ ℓ).comp p₂).differentiable
  have hfun : transformerForward (n_attn := n_attn) σ b_mlp W_L b_L X = fun θ ↦
      mlpHidden σ (attnContextFromQKV
        (flattenBatchTime X * θ.fst.fst.fst.fstᵀ) (flattenBatchTime X * θ.fst.fst.fst.sndᵀ)
        (flattenBatchTime X * θ.fst.fst.sndᵀ) * θ.fst.sndᵀ)
        (fun ℓ ↦ θ.snd ℓ) b_mlp (Fin.last m_layers) * W_Lᵀ + Matrix.replicateRow (β × τ) b_L := by
    ext θ bt c
    rw [transformerForward_def, transformerOutput_def, flattenBatchTime_attnOutput_eq_mul,
      ← attnContextFromQKV_eq]
  rw [hfun]
  have hX : Differentiable ℝ
      (fun _ : TransformerParams n_in n_attn n_mlp m_layers ↦ flattenBatchTime X) :=
    differentiable_const (flattenBatchTime X)
  have hA := differentiable_attnContextFromQKV
    (differentiable_matrix_mul hX (differentiable_matrix_transpose hWQ))
    (differentiable_matrix_mul hX (differentiable_matrix_transpose hWK))
    (differentiable_matrix_mul hX (differentiable_matrix_transpose hWV))
  have hY := differentiable_matrix_mul hA (differentiable_matrix_transpose hWO)
  exact (differentiable_matrix_mul (differentiable_mlpHidden hσ b_mlp hY hWmlp (Fin.last m_layers))
    (differentiable_const (𝕜 := ℝ) W_Lᵀ)).add_const _

/-- Differentiability of `transformerFullForward` in `θ_full` when `σ` is differentiable. -/
theorem differentiable_transformerFullForward {β τ : Type*} [Fintype β] [Fintype τ]
    {n_in n_attn n_mlp m_layers n_out : ℕ} {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ)
    (b_mlp : Fin m_layers → Fin n_mlp → ℝ) (b_L : Fin n_out → ℝ)
    (X : β → Matrix τ (Fin n_in) ℝ) :
    Differentiable ℝ
      (transformerFullForward (n_attn := n_attn) (n_out := n_out) σ b_mlp b_L X) := by
  let pθ := WithLp.fstL 2 ℝ (TransformerParams n_in n_attn n_mlp m_layers)
    (Matrix (Fin n_out) (Fin n_mlp) ℝ)
  let pWL := WithLp.sndL 2 ℝ (TransformerParams n_in n_attn n_mlp m_layers)
    (Matrix (Fin n_out) (Fin n_mlp) ℝ)
  let p₁ := (WithLp.fstL 2 ℝ (AttnWeightParams n_in n_attn n_mlp)
    (MLPWeightParams n_mlp m_layers)).comp pθ
  let p₂ := (WithLp.sndL 2 ℝ (AttnWeightParams n_in n_attn n_mlp)
    (MLPWeightParams n_mlp m_layers)).comp pθ
  let pQKV := (WithLp.fstL 2 ℝ (AttnQKVParams n_in n_attn)
    (Matrix (Fin n_mlp) (Fin n_attn) ℝ)).comp p₁
  let pQK := (WithLp.fstL 2 ℝ (AttnQKParams n_in n_attn)
    (Matrix (Fin n_attn) (Fin n_in) ℝ)).comp pQKV
  have hWQ := ((WithLp.fstL 2 ℝ _ _).comp pQK).differentiable
  have hWK := ((WithLp.sndL 2 ℝ _ _).comp pQK).differentiable
  have hWV := ((WithLp.sndL 2 ℝ _ _).comp pQKV).differentiable
  have hWO := ((WithLp.sndL 2 ℝ _ _).comp p₁).differentiable
  have hWmlp (ℓ : Fin m_layers) := ((PiLp.proj (𝕜 := ℝ) 2 _ ℓ).comp p₂).differentiable
  have hfun : transformerFullForward (n_attn := n_attn) (n_out := n_out) σ b_mlp b_L X =
      fun θ_full ↦ mlpHidden σ (attnContextFromQKV
        (flattenBatchTime X * θ_full.fst.fst.fst.fst.fstᵀ)
        (flattenBatchTime X * θ_full.fst.fst.fst.fst.sndᵀ)
        (flattenBatchTime X * θ_full.fst.fst.fst.sndᵀ) * θ_full.fst.fst.sndᵀ)
        (fun ℓ ↦ θ_full.fst.snd ℓ) b_mlp (Fin.last m_layers) * θ_full.sndᵀ +
        Matrix.replicateRow (β × τ) b_L := by
    ext θ_full bt c
    rw [transformerFullForward_def, transformerForward_def, transformerOutput_def,
      flattenBatchTime_attnOutput_eq_mul, ← attnContextFromQKV_eq]
  rw [hfun]
  have hX : Differentiable ℝ
      (fun _ : TransformerFullParams n_in n_attn n_mlp m_layers n_out ↦ flattenBatchTime X) :=
    differentiable_const (flattenBatchTime X)
  have hA := differentiable_attnContextFromQKV
    (differentiable_matrix_mul hX (differentiable_matrix_transpose hWQ))
    (differentiable_matrix_mul hX (differentiable_matrix_transpose hWK))
    (differentiable_matrix_mul hX (differentiable_matrix_transpose hWV))
  have hY := differentiable_matrix_mul hA (differentiable_matrix_transpose hWO)
  exact (differentiable_matrix_mul
    (differentiable_mlpHidden hσ b_mlp hY hWmlp (Fin.last m_layers))
    (differentiable_matrix_transpose pWL.differentiable)).add_const _

private lemma fderiv_comp_weightSiteSlice {P κ μ ν S : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [Fintype κ] [Fintype μ] [Fintype ν]
    [NormedAddCommGroup S] [NormedSpace ℝ S]
    {f : P → S} {θ : P} (hf : DifferentiableAt ℝ f θ) (ι : Matrix ν μ ℝ →L[ℝ] P)
    (W₀ : Matrix ν μ ℝ) (g : Matrix κ ν ℝ → S) (V : Matrix κ μ ℝ)
    (hg : DifferentiableAt ℝ g (V * W₀ᵀ))
    (hslice : ∀ W' : Matrix ν μ ℝ, f (θ + ι (W' - W₀)) = g (V * W'ᵀ)) :
    (fderiv ℝ f θ).comp ι = -(fderiv ℝ g (V * W₀ᵀ)).comp (weightActionCLM V) := by
  have hAff : HasFDerivAt (fun W' : Matrix ν μ ℝ ↦ θ + ι (W' - W₀)) ι W₀ := by
    simpa using (ι.hasFDerivAt.comp W₀ ((hasFDerivAt_id W₀).sub_const W₀)).const_add θ
  have hf' : HasFDerivAt f (fderiv ℝ f θ) (θ + ι (W₀ - W₀)) := by
    rw [sub_self, map_zero, add_zero]; exact hf.hasFDerivAt
  have hd₁ : HasFDerivAt (fun W' ↦ f (θ + ι (W' - W₀))) ((fderiv ℝ f θ).comp ι) W₀ :=
    hf'.comp W₀ hAff
  have hmul : HasFDerivAt (fun W' : Matrix ν μ ℝ ↦ V * W'ᵀ) (-weightActionCLM V) W₀ := by
    convert (hasFDerivAt_sub_mul_transpose_right (0 : Matrix κ ν ℝ) V W₀).neg using 1; ext; simp
  have hd₂ := hg.hasFDerivAt.comp W₀ hmul
  rw [funext hslice] at hd₁; rw [hd₁.unique hd₂, ContinuousLinearMap.comp_neg]

private lemma ext_transformerParams {n_in n_attn n_mlp m_layers : ℕ}
    {θ₁ θ₂ : TransformerParams n_in n_attn n_mlp m_layers}
    (hQ : θ₁.fst.fst.fst.fst = θ₂.fst.fst.fst.fst) (hK : θ₁.fst.fst.fst.snd = θ₂.fst.fst.fst.snd)
    (hV : θ₁.fst.fst.snd = θ₂.fst.fst.snd) (hO : θ₁.fst.snd = θ₂.fst.snd)
    (hM : ∀ ℓ, θ₁.snd ℓ = θ₂.snd ℓ) : θ₁ = θ₂ :=
  WithLp.ofLp_injective 2 <| Prod.ext
    (WithLp.ofLp_injective 2 <| Prod.ext
      (WithLp.ofLp_injective 2 <| Prod.ext (WithLp.ofLp_injective 2 <| Prod.ext hQ hK) hV) hO)
    (WithLp.ofLp_injective 2 <| funext hM)

private noncomputable def attnInlQ (n_in n_attn n_mlp m_layers : ℕ) :
    Matrix (Fin n_attn) (Fin n_in) ℝ →L[ℝ] TransformerParams n_in n_attn n_mlp m_layers :=
  (WithLp.inlL 2 ℝ (AttnWeightParams n_in n_attn n_mlp) (MLPWeightParams n_mlp m_layers)).comp
    ((WithLp.inlL 2 ℝ (AttnQKVParams n_in n_attn) (Matrix (Fin n_mlp) (Fin n_attn) ℝ)).comp
      ((WithLp.inlL 2 ℝ (AttnQKParams n_in n_attn) (Matrix (Fin n_attn) (Fin n_in) ℝ)).comp
        (WithLp.inlL 2 ℝ (Matrix (Fin n_attn) (Fin n_in) ℝ) (Matrix (Fin n_attn) (Fin n_in) ℝ))))

private noncomputable def attnInlK (n_in n_attn n_mlp m_layers : ℕ) :
    Matrix (Fin n_attn) (Fin n_in) ℝ →L[ℝ] TransformerParams n_in n_attn n_mlp m_layers :=
  (WithLp.inlL 2 ℝ (AttnWeightParams n_in n_attn n_mlp) (MLPWeightParams n_mlp m_layers)).comp
    ((WithLp.inlL 2 ℝ (AttnQKVParams n_in n_attn) (Matrix (Fin n_mlp) (Fin n_attn) ℝ)).comp
      ((WithLp.inlL 2 ℝ (AttnQKParams n_in n_attn) (Matrix (Fin n_attn) (Fin n_in) ℝ)).comp
        (WithLp.inrL 2 ℝ (Matrix (Fin n_attn) (Fin n_in) ℝ) (Matrix (Fin n_attn) (Fin n_in) ℝ))))

private noncomputable def attnInlV (n_in n_attn n_mlp m_layers : ℕ) :
    Matrix (Fin n_attn) (Fin n_in) ℝ →L[ℝ] TransformerParams n_in n_attn n_mlp m_layers :=
  (WithLp.inlL 2 ℝ (AttnWeightParams n_in n_attn n_mlp) (MLPWeightParams n_mlp m_layers)).comp
    ((WithLp.inlL 2 ℝ (AttnQKVParams n_in n_attn) (Matrix (Fin n_mlp) (Fin n_attn) ℝ)).comp
      (WithLp.inrL 2 ℝ (AttnQKParams n_in n_attn) (Matrix (Fin n_attn) (Fin n_in) ℝ)))

private noncomputable def attnInlO (n_in n_attn n_mlp m_layers : ℕ) :
    Matrix (Fin n_mlp) (Fin n_attn) ℝ →L[ℝ] TransformerParams n_in n_attn n_mlp m_layers :=
  (WithLp.inlL 2 ℝ (AttnWeightParams n_in n_attn n_mlp) (MLPWeightParams n_mlp m_layers)).comp
    (WithLp.inrL 2 ℝ (AttnQKVParams n_in n_attn) (Matrix (Fin n_mlp) (Fin n_attn) ℝ))

private noncomputable def mlpInl (n_in n_attn n_mlp m_layers : ℕ) (ℓ : Fin m_layers) :
    Matrix (Fin n_mlp) (Fin n_mlp) ℝ →L[ℝ] TransformerParams n_in n_attn n_mlp m_layers :=
  (WithLp.inrL 2 ℝ (AttnWeightParams n_in n_attn n_mlp) (MLPWeightParams n_mlp m_layers)).comp
    (piSingleCLM (E := Matrix (Fin n_mlp) (Fin n_mlp) ℝ) ℓ)

private lemma differentiable_postAttnMLP {β τ : Type*} [Fintype β] [Fintype τ]
    {α : Type} [Fintype α] {n_in n_attn n_mlp m_layers n_out : ℕ}
    {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) (b_mlp : Fin m_layers → Fin n_mlp → ℝ)
    (W_L : Matrix (Fin n_out) (Fin n_mlp) ℝ) (b_L : Fin n_out → ℝ)
    (θ : TransformerParams n_in n_attn n_mlp m_layers)
    {gY : Matrix (β × τ) α ℝ → Matrix (β × τ) (Fin n_mlp) ℝ} (hgY : Differentiable ℝ gY) :
    Differentiable ℝ (fun U ↦ mlpHidden σ (gY U) (fun ℓ ↦ θ.snd ℓ) b_mlp (Fin.last m_layers) *
      W_Lᵀ + Matrix.replicateRow (β × τ) b_L) :=
  (differentiable_matrix_mul (differentiable_mlpHidden hσ b_mlp hgY
    (fun ℓ ↦ differentiable_const (𝕜 := ℝ) (θ.snd ℓ)) (Fin.last m_layers))
    (differentiable_const (𝕜 := ℝ) W_Lᵀ)).add_const _

private lemma fderiv_transformerForward_comp_attnInlQ {β τ : Type*} [Fintype β] [Fintype τ]
    {n_in n_attn n_mlp m_layers n_out : ℕ} {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ)
    (b_mlp : Fin m_layers → Fin n_mlp → ℝ) (W_L : Matrix (Fin n_out) (Fin n_mlp) ℝ)
    (b_L : Fin n_out → ℝ) (X : β → Matrix τ (Fin n_in) ℝ)
    (θ : TransformerParams n_in n_attn n_mlp m_layers) :
    (fderiv ℝ (transformerForward (n_attn := n_attn) σ b_mlp W_L b_L X) θ).comp
        (attnInlQ n_in n_attn n_mlp m_layers) =
      -((transformerPropQ σ b_mlp W_L b_L X θ).comp (weightActionCLM (flattenBatchTime X))) := by
  have hf := (differentiable_transformerForward hσ b_mlp W_L b_L X) θ
  have hId : Differentiable ℝ (fun U : Matrix (β × τ) (Fin n_attn) ℝ ↦ U) := differentiable_id
  refine fderiv_comp_weightSiteSlice hf (attnInlQ n_in n_attn n_mlp m_layers) θ.fst.fst.fst.fst
    (fun Q' ↦ mlpHidden σ (attnContextFromQKV Q' (flattenBatchTime X * θ.fst.fst.fst.sndᵀ)
      (flattenBatchTime X * θ.fst.fst.sndᵀ) * θ.fst.sndᵀ)
      (fun ℓ ↦ θ.snd ℓ) b_mlp (Fin.last m_layers) * W_Lᵀ + Matrix.replicateRow (β × τ) b_L)
    (flattenBatchTime X) ?_ fun W' ↦ ?_
  · exact (differentiable_postAttnMLP hσ b_mlp W_L b_L θ (differentiable_matrix_mul
      (differentiable_attnContextFromQKV hId (differentiable_const (𝕜 := ℝ) _)
        (differentiable_const (𝕜 := ℝ) _))
      (differentiable_const (𝕜 := ℝ) _))).differentiableAt
  · have hθ' : θ + attnInlQ n_in n_attn n_mlp m_layers (W' - θ.fst.fst.fst.fst) =
        mkTransformerParams W' θ.fst.fst.fst.snd θ.fst.fst.snd θ.fst.snd (fun ℓ ↦ θ.snd ℓ) := by
      refine ext_transformerParams ?_ ?_ ?_ ?_ fun _ ↦ ?_ <;> simp [attnInlQ]
    rw [hθ', transformerForward_mkTransformerParams, transformerOutput_def,
      flattenBatchTime_attnOutput_eq_mul, ← attnContextFromQKV_eq]

private lemma fderiv_transformerForward_comp_attnInlK {β τ : Type*} [Fintype β] [Fintype τ]
    {n_in n_attn n_mlp m_layers n_out : ℕ} {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ)
    (b_mlp : Fin m_layers → Fin n_mlp → ℝ) (W_L : Matrix (Fin n_out) (Fin n_mlp) ℝ)
    (b_L : Fin n_out → ℝ) (X : β → Matrix τ (Fin n_in) ℝ)
    (θ : TransformerParams n_in n_attn n_mlp m_layers) :
    (fderiv ℝ (transformerForward (n_attn := n_attn) σ b_mlp W_L b_L X) θ).comp
        (attnInlK n_in n_attn n_mlp m_layers) =
      -((transformerPropK σ b_mlp W_L b_L X θ).comp (weightActionCLM (flattenBatchTime X))) := by
  have hf := (differentiable_transformerForward hσ b_mlp W_L b_L X) θ
  have hId : Differentiable ℝ (fun U : Matrix (β × τ) (Fin n_attn) ℝ ↦ U) := differentiable_id
  refine fderiv_comp_weightSiteSlice hf (attnInlK n_in n_attn n_mlp m_layers) θ.fst.fst.fst.snd
    (fun K' ↦ mlpHidden σ (attnContextFromQKV (flattenBatchTime X * θ.fst.fst.fst.fstᵀ) K'
      (flattenBatchTime X * θ.fst.fst.sndᵀ) * θ.fst.sndᵀ)
      (fun ℓ ↦ θ.snd ℓ) b_mlp (Fin.last m_layers) * W_Lᵀ + Matrix.replicateRow (β × τ) b_L)
    (flattenBatchTime X) ?_ fun W' ↦ ?_
  · exact (differentiable_postAttnMLP hσ b_mlp W_L b_L θ (differentiable_matrix_mul
      (differentiable_attnContextFromQKV (differentiable_const (𝕜 := ℝ) _) hId
        (differentiable_const (𝕜 := ℝ) _))
      (differentiable_const (𝕜 := ℝ) _))).differentiableAt
  · have hθ' : θ + attnInlK n_in n_attn n_mlp m_layers (W' - θ.fst.fst.fst.snd) =
        mkTransformerParams θ.fst.fst.fst.fst W' θ.fst.fst.snd θ.fst.snd (fun ℓ ↦ θ.snd ℓ) := by
      refine ext_transformerParams ?_ ?_ ?_ ?_ fun _ ↦ ?_ <;> simp [attnInlK]
    rw [hθ', transformerForward_mkTransformerParams, transformerOutput_def,
      flattenBatchTime_attnOutput_eq_mul, ← attnContextFromQKV_eq]

private lemma fderiv_transformerForward_comp_attnInlV {β τ : Type*} [Fintype β] [Fintype τ]
    {n_in n_attn n_mlp m_layers n_out : ℕ} {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ)
    (b_mlp : Fin m_layers → Fin n_mlp → ℝ) (W_L : Matrix (Fin n_out) (Fin n_mlp) ℝ)
    (b_L : Fin n_out → ℝ) (X : β → Matrix τ (Fin n_in) ℝ)
    (θ : TransformerParams n_in n_attn n_mlp m_layers) :
    (fderiv ℝ (transformerForward (n_attn := n_attn) σ b_mlp W_L b_L X) θ).comp
        (attnInlV n_in n_attn n_mlp m_layers) =
      -((transformerPropV σ b_mlp W_L b_L X θ).comp (weightActionCLM (flattenBatchTime X))) := by
  have hf := (differentiable_transformerForward hσ b_mlp W_L b_L X) θ
  have hId : Differentiable ℝ (fun U : Matrix (β × τ) (Fin n_attn) ℝ ↦ U) := differentiable_id
  refine fderiv_comp_weightSiteSlice hf (attnInlV n_in n_attn n_mlp m_layers) θ.fst.fst.snd
    (fun Z' ↦ mlpHidden σ (attnContextFromQKV (flattenBatchTime X * θ.fst.fst.fst.fstᵀ)
      (flattenBatchTime X * θ.fst.fst.fst.sndᵀ) Z' * θ.fst.sndᵀ)
      (fun ℓ ↦ θ.snd ℓ) b_mlp (Fin.last m_layers) * W_Lᵀ + Matrix.replicateRow (β × τ) b_L)
    (flattenBatchTime X) ?_ fun W' ↦ ?_
  · exact (differentiable_postAttnMLP hσ b_mlp W_L b_L θ (differentiable_matrix_mul
      (differentiable_attnContextFromQKV (differentiable_const (𝕜 := ℝ) _)
        (differentiable_const (𝕜 := ℝ) _) hId)
      (differentiable_const (𝕜 := ℝ) _))).differentiableAt
  · have hθ' : θ + attnInlV n_in n_attn n_mlp m_layers (W' - θ.fst.fst.snd) =
        mkTransformerParams θ.fst.fst.fst.fst θ.fst.fst.fst.snd W' θ.fst.snd
          (fun ℓ ↦ θ.snd ℓ) := by
      refine ext_transformerParams ?_ ?_ ?_ ?_ fun _ ↦ ?_ <;> simp [attnInlV]
    rw [hθ', transformerForward_mkTransformerParams, transformerOutput_def,
      flattenBatchTime_attnOutput_eq_mul, ← attnContextFromQKV_eq]

private lemma fderiv_transformerForward_comp_attnInlO {β τ : Type*} [Fintype β] [Fintype τ]
    {n_in n_attn n_mlp m_layers n_out : ℕ} {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ)
    (b_mlp : Fin m_layers → Fin n_mlp → ℝ) (W_L : Matrix (Fin n_out) (Fin n_mlp) ℝ)
    (b_L : Fin n_out → ℝ) (X : β → Matrix τ (Fin n_in) ℝ)
    (θ : TransformerParams n_in n_attn n_mlp m_layers) :
    (fderiv ℝ (transformerForward (n_attn := n_attn) σ b_mlp W_L b_L X) θ).comp
        (attnInlO n_in n_attn n_mlp m_layers) =
      -((transformerPropO σ b_mlp W_L b_L X θ).comp (weightActionCLM
        (flattenBatchTime (attnContext X θ.fst.fst.fst.fst θ.fst.fst.fst.snd θ.fst.fst.snd)))) := by
  have hf := (differentiable_transformerForward hσ b_mlp W_L b_L X) θ
  have hId : Differentiable ℝ (fun U : Matrix (β × τ) (Fin n_mlp) ℝ ↦ U) := differentiable_id
  refine fderiv_comp_weightSiteSlice hf (attnInlO n_in n_attn n_mlp m_layers) θ.fst.snd
    (fun Y' ↦ mlpHidden σ Y' (fun ℓ ↦ θ.snd ℓ) b_mlp (Fin.last m_layers) * W_Lᵀ +
      Matrix.replicateRow (β × τ) b_L)
    (flattenBatchTime (attnContext X θ.fst.fst.fst.fst θ.fst.fst.fst.snd θ.fst.fst.snd)) ?_
    fun W' ↦ ?_
  · exact (differentiable_postAttnMLP hσ b_mlp W_L b_L θ hId).differentiableAt
  · have hθ' : θ + attnInlO n_in n_attn n_mlp m_layers (W' - θ.fst.snd) =
        mkTransformerParams θ.fst.fst.fst.fst θ.fst.fst.fst.snd θ.fst.fst.snd W'
          (fun ℓ ↦ θ.snd ℓ) := by
      refine ext_transformerParams ?_ ?_ ?_ ?_ fun _ ↦ ?_ <;> simp [attnInlO]
    rw [hθ', transformerForward_mkTransformerParams, transformerOutput_def,
      flattenBatchTime_attnOutput_eq_mul]

private lemma fderiv_transformerForward_comp_mlpInl {β τ : Type*} [Fintype β] [Fintype τ]
    {n_in n_attn n_mlp m_layers n_out : ℕ} {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ)
    (b_mlp : Fin m_layers → Fin n_mlp → ℝ) (W_L : Matrix (Fin n_out) (Fin n_mlp) ℝ)
    (b_L : Fin n_out → ℝ) (X : β → Matrix τ (Fin n_in) ℝ)
    (θ : TransformerParams n_in n_attn n_mlp m_layers) (ℓ : Fin m_layers) :
    let Y_attn := flattenBatchTime
      (attnOutput X θ.fst.fst.fst.fst θ.fst.fst.fst.snd θ.fst.fst.snd θ.fst.snd)
    let H := mlpHidden σ Y_attn (fun j ↦ θ.snd j) b_mlp
    (fderiv ℝ (transformerForward (n_attn := n_attn) σ b_mlp W_L b_L X) θ).comp
        (mlpInl n_in n_attn n_mlp m_layers ℓ) =
      -((transformerPropMLP σ b_mlp W_L b_L X θ ℓ).comp (weightActionCLM (H ℓ.castSucc))) := by
  intro Y_attn H
  have hf := (differentiable_transformerForward hσ b_mlp W_L b_L X) θ
  have hId : Differentiable ℝ (fun U : Matrix (β × τ) (Fin n_mlp) ℝ ↦ U) := differentiable_id
  refine fderiv_comp_weightSiteSlice hf (mlpInl n_in n_attn n_mlp m_layers ℓ) (θ.snd ℓ)
    (mlpLayerPostMap σ b_mlp W_L b_L θ ℓ) (H ℓ.castSucc) ?_ fun W' ↦ ?_
  · exact ((differentiable_matrix_mul (differentiable_mlpSuffix hσ (fun j ↦ θ.snd j) b_mlp
      (ℓ.1 + 1) (differentiable_matrix_map hσ (hId.add_const _))
      (Fin.last m_layers)) (differentiable_const (𝕜 := ℝ) W_Lᵀ)).add_const _).differentiableAt
  · have hθ' : θ + mlpInl n_in n_attn n_mlp m_layers ℓ (W' - θ.snd ℓ) =
        mkTransformerParams θ.fst.fst.fst.fst θ.fst.fst.fst.snd θ.fst.fst.snd θ.fst.snd
          (Function.update (fun j ↦ θ.snd j) ℓ W') := by
      refine ext_transformerParams (by simp [mlpInl]) (by simp [mlpInl]) (by simp [mlpInl])
        (by simp [mlpInl]) fun j ↦ ?_
      obtain rfl | hne := eq_or_ne j ℓ <;> simp [mlpInl, piSingleCLM_apply, *]
    rw [hθ', transformerForward_mkTransformerParams, transformerOutput_def,
      mlpHidden_update_ge σ Y_attn (fun j ↦ θ.snd j) b_mlp ℓ W' (Fin.last m_layers)
        (by rw [Fin.val_last]; exact Nat.succ_le_of_lt ℓ.2)]
    exact congr_arg (fun Z ↦ mlpSuffix σ (fun j ↦ θ.snd j) b_mlp (ℓ.1 + 1) Z (Fin.last m_layers) *
      W_Lᵀ + Matrix.replicateRow (β × τ) b_L) (by ext; rfl)

private lemma neg_sandwich_kroneckerCore {κ μ ν S : Type*} [Fintype κ] [Fintype μ] [Fintype ν]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [CompleteSpace S]
    (P_op : Matrix κ ν ℝ →L[ℝ] S) (V_op : Matrix κ μ ℝ) :
    (-(P_op.comp (weightActionCLM V_op))).comp
        (ContinuousLinearMap.adjoint (-(P_op.comp (weightActionCLM V_op)))) =
      P_op.comp ((kroneckerCoreCLM V_op).comp (ContinuousLinearMap.adjoint P_op)) := by
  rw [map_neg, ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_neg, neg_neg,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_assoc,
    ← ContinuousLinearMap.comp_assoc (weightActionCLM V_op), weightActionCLM_comp_adjoint]

private lemma comp_adjoint_transformerParams {n_in n_attn n_mlp m_layers : ℕ} {S : Type*}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [CompleteSpace S]
    (J : TransformerParams n_in n_attn n_mlp m_layers →L[ℝ] S) :
    J.comp (ContinuousLinearMap.adjoint J) =
      (J.comp (attnInlQ n_in n_attn n_mlp m_layers)).comp
          (ContinuousLinearMap.adjoint (J.comp (attnInlQ n_in n_attn n_mlp m_layers))) +
      (J.comp (attnInlK n_in n_attn n_mlp m_layers)).comp
          (ContinuousLinearMap.adjoint (J.comp (attnInlK n_in n_attn n_mlp m_layers))) +
      (J.comp (attnInlV n_in n_attn n_mlp m_layers)).comp
          (ContinuousLinearMap.adjoint (J.comp (attnInlV n_in n_attn n_mlp m_layers))) +
      (J.comp (attnInlO n_in n_attn n_mlp m_layers)).comp
          (ContinuousLinearMap.adjoint (J.comp (attnInlO n_in n_attn n_mlp m_layers))) +
      ∑ ℓ : Fin m_layers,
        (J.comp (mlpInl n_in n_attn n_mlp m_layers ℓ)).comp
          (ContinuousLinearMap.adjoint (J.comp (mlpInl n_in n_attn n_mlp m_layers ℓ))) := by
  let ιA := WithLp.inlL 2 ℝ (AttnWeightParams n_in n_attn n_mlp) (MLPWeightParams n_mlp m_layers)
  let ιM := WithLp.inrL 2 ℝ (AttnWeightParams n_in n_attn n_mlp) (MLPWeightParams n_mlp m_layers)
  let ιQKV := WithLp.inlL 2 ℝ (AttnQKVParams n_in n_attn) (Matrix (Fin n_mlp) (Fin n_attn) ℝ)
  let ιQK := WithLp.inlL 2 ℝ (AttnQKParams n_in n_attn) (Matrix (Fin n_attn) (Fin n_in) ℝ)
  rw [comp_adjoint_prodL2 J, comp_adjoint_prodL2 (J.comp ιA),
    comp_adjoint_prodL2 ((J.comp ιA).comp ιQKV),
    comp_adjoint_prodL2 (((J.comp ιA).comp ιQKV).comp ιQK), comp_adjoint_piLp (J.comp ιM)]
  simp only [ContinuousLinearMap.comp_assoc, attnInlQ, attnInlK, attnInlV, attnInlO, mlpInl,
    ιA, ιM, ιQKV, ιQK]

section TransformerNTKTheorems

variable {β τ : Type*} [Fintype β] [Fintype τ] {n_in n_attn n_mlp m_layers n_out : ℕ}

/-- **Exact Multi-Block Empirical NTK Decomposition for the Single-Block Transformer**: for any
differentiable `σ`, the Global Empirical NTK of `transformerConstraint` equals
$P_Q \mathcal{K}_X P_Q^* + P_K \mathcal{K}_X P_K^* + P_V \mathcal{K}_X P_V^* +
P_O \mathcal{K}_A P_O^* + \sum_\ell P_{\mathrm{mlp}, \ell} \mathcal{K}_{H_\ell}
P_{\mathrm{mlp}, \ell}^*$. -/
theorem globalNTK_transformerConstraint_eq_sum {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ)
    (b_mlp : Fin m_layers → Fin n_mlp → ℝ) (W_L : Matrix (Fin n_out) (Fin n_mlp) ℝ)
    (b_L : Fin n_out → ℝ) (Y : Matrix (β × τ) (Fin n_out) ℝ) (X : β → Matrix τ (Fin n_in) ℝ)
    (θ : TransformerParams n_in n_attn n_mlp m_layers) :
    let X_flat := flattenBatchTime X
    let A_flat := flattenBatchTime (attnContext X θ.fst.fst.fst.fst θ.fst.fst.fst.snd θ.fst.fst.snd)
    let Y_attn := flattenBatchTime
      (attnOutput X θ.fst.fst.fst.fst θ.fst.fst.fst.snd θ.fst.fst.snd θ.fst.snd)
    let H := mlpHidden σ Y_attn (fun ℓ ↦ θ.snd ℓ) b_mlp
    let P_Q := transformerPropQ σ b_mlp W_L b_L X θ
    let P_K := transformerPropK σ b_mlp W_L b_L X θ
    let P_V := transformerPropV σ b_mlp W_L b_L X θ
    let P_O := transformerPropO σ b_mlp W_L b_L X θ
    let P_mlp := transformerPropMLP σ b_mlp W_L b_L X θ
    globalNTK (transformerConstraint σ b_mlp W_L b_L) Y X θ =
      P_Q.comp ((kroneckerCoreCLM X_flat).comp (ContinuousLinearMap.adjoint P_Q)) +
      P_K.comp ((kroneckerCoreCLM X_flat).comp (ContinuousLinearMap.adjoint P_K)) +
      P_V.comp ((kroneckerCoreCLM X_flat).comp (ContinuousLinearMap.adjoint P_V)) +
      P_O.comp ((kroneckerCoreCLM A_flat).comp (ContinuousLinearMap.adjoint P_O)) +
      ∑ ℓ : Fin m_layers,
        (P_mlp ℓ).comp ((kroneckerCoreCLM (H ℓ.castSucc)).comp
          (ContinuousLinearMap.adjoint (P_mlp ℓ))) := by
  intro X_flat A_flat Y_attn H P_Q P_K P_V P_O P_mlp
  have hf := (differentiable_transformerForward hσ b_mlp W_L b_L X) θ
  rw [transformerConstraint_def, globalNTK_explicitConstraint Y hf,
    comp_adjoint_transformerParams,
    fderiv_transformerForward_comp_attnInlQ hσ b_mlp W_L b_L X θ,
    fderiv_transformerForward_comp_attnInlK hσ b_mlp W_L b_L X θ,
    fderiv_transformerForward_comp_attnInlV hσ b_mlp W_L b_L X θ,
    fderiv_transformerForward_comp_attnInlO hσ b_mlp W_L b_L X θ,
    neg_sandwich_kroneckerCore, neg_sandwich_kroneckerCore,
    neg_sandwich_kroneckerCore, neg_sandwich_kroneckerCore]
  congr 1
  exact Finset.sum_congr rfl fun ℓ _ ↦ by
    rw [fderiv_transformerForward_comp_mlpInl hσ b_mlp W_L b_L X θ ℓ, neg_sandwich_kroneckerCore]

/-- Self-adjointness and positive-semidefiniteness (`0 ≤ NTK_trans`) of the Transformer NTK. -/
theorem nonneg_globalNTK_transformerConstraint (σ : ℝ → ℝ)
    (b_mlp : Fin m_layers → Fin n_mlp → ℝ) (W_L : Matrix (Fin n_out) (Fin n_mlp) ℝ)
    (b_L : Fin n_out → ℝ) (Y : Matrix (β × τ) (Fin n_out) ℝ) (X : β → Matrix τ (Fin n_in) ℝ)
    (θ : TransformerParams n_in n_attn n_mlp m_layers) :
    0 ≤ globalNTK (transformerConstraint σ b_mlp W_L b_L) Y X θ := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff']
  refine ⟨?_, fun u ↦ inner_globalNTK_self_nonneg _ Y X θ u⟩
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]; exact adjoint_globalNTK _ Y X θ

/-- **Multi-Block Transformer NTK Loewner Bound by Concatenated Kronecker Core**: for any
differentiable `σ`, `globalNTK (transformerConstraint ...)` is Loewner-dominated by
$\mathcal{P}_{\mathrm{cat}} \circ \mathrm{kroneckerCoreCLM}(V) \circ
\mathcal{P}_{\mathrm{cat}}^*$. -/
theorem globalNTK_transformerConstraint_le_concatenatedCore {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ)
    (b_mlp : Fin m_layers → Fin n_mlp → ℝ) (W_L : Matrix (Fin n_out) (Fin n_mlp) ℝ)
    (b_L : Fin n_out → ℝ) (Y : Matrix (β × τ) (Fin n_out) ℝ) (X : β → Matrix τ (Fin n_in) ℝ)
    (θ : TransformerParams n_in n_attn n_mlp m_layers) :
    let Y_attn := flattenBatchTime
      (attnOutput X θ.fst.fst.fst.fst θ.fst.fst.fst.snd θ.fst.fst.snd θ.fst.snd)
    let H := mlpHidden σ Y_attn (fun ℓ ↦ θ.snd ℓ) b_mlp
    let V := transformerWeightSite X θ.fst.fst.fst.fst θ.fst.fst.fst.snd θ.fst.fst.snd
      (fun ℓ : Fin m_layers ↦ H ℓ.castSucc)
    let P_cat := transformerCatPropagator σ b_mlp W_L b_L X θ
    globalNTK (transformerConstraint σ b_mlp W_L b_L) Y X θ ≤
      P_cat.comp ((kroneckerCoreCLM V).comp (ContinuousLinearMap.adjoint P_cat)) := by
  intro Y_attn H V P_cat
  let X_flat := flattenBatchTime X
  let A_flat := flattenBatchTime (attnContext X θ.fst.fst.fst.fst θ.fst.fst.fst.snd θ.fst.fst.snd)
  rw [globalNTK_transformerConstraint_eq_sum hσ b_mlp W_L b_L Y X θ]
  have hQK := add_sandwich_kroneckerCore_le_coprodCols
    (transformerPropQ σ b_mlp W_L b_L X θ) (transformerPropK σ b_mlp W_L b_L X θ) X_flat X_flat
  have hQKV := clm_le_trans (clm_add_le_add_right hQK _)
    (add_sandwich_kroneckerCore_le_coprodCols _ (transformerPropV σ b_mlp W_L b_L X θ)
      (Matrix.fromCols X_flat X_flat) X_flat)
  have hAttn := clm_le_trans (clm_add_le_add_right hQKV _)
    (add_sandwich_kroneckerCore_le_coprodCols _ (transformerPropO σ b_mlp W_L b_L X θ)
      (Matrix.fromCols (Matrix.fromCols X_flat X_flat) X_flat) A_flat)
  rw [← attnOnlyWeightSite_def] at hAttn
  have hMLP := sum_sandwich_kroneckerCore_le_coprodFamily
    (transformerPropMLP σ b_mlp W_L b_L X θ) (fun ℓ : Fin m_layers ↦ H ℓ.castSucc)
  have hTot := clm_le_trans (clm_add_le_add hAttn hMLP)
    (add_sandwich_kroneckerCore_le_coprodCols _ _
      (attnOnlyWeightSite X θ.fst.fst.fst.fst θ.fst.fst.fst.snd θ.fst.fst.snd)
      (concatColsFamily (fun ℓ : Fin m_layers ↦ H ℓ.castSucc)))
  rwa [← transformerWeightSite_def] at hTot

/-- **Exact Multi-Block Empirical NTK Decomposition Including Trainable Readout `W_L`**: for any
differentiable `σ`, training `W_L = θ_full.snd` alongside `(W_Q, W_K, W_V, W_O, W_mlp)` adds
`kroneckerCoreCLM (H (Fin.last m_layers))` (with identity readout propagator) to
`globalNTK (transformerConstraint σ b_mlp θ_full.snd b_L) Y X θ_full.fst`. -/
theorem globalNTK_transformerFullConstraint_eq_sum {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ)
    (b_mlp : Fin m_layers → Fin n_mlp → ℝ) (b_L : Fin n_out → ℝ)
    (Y : Matrix (β × τ) (Fin n_out) ℝ) (X : β → Matrix τ (Fin n_in) ℝ)
    (θ_full : TransformerFullParams n_in n_attn n_mlp m_layers n_out) :
    let θ := θ_full.fst
    let Y_attn := flattenBatchTime
      (attnOutput X θ.fst.fst.fst.fst θ.fst.fst.fst.snd θ.fst.fst.snd θ.fst.snd)
    let H := mlpHidden σ Y_attn (fun ℓ ↦ θ.snd ℓ) b_mlp
    globalNTK (transformerFullConstraint σ b_mlp b_L) Y X θ_full =
      globalNTK (transformerConstraint σ b_mlp θ_full.snd b_L) Y X θ +
        kroneckerCoreCLM (H (Fin.last m_layers)) := by
  intro θ Y_attn H
  let W_L := θ_full.snd
  let f_full := transformerFullForward (n_attn := n_attn) (n_out := n_out) σ b_mlp b_L X
  let f_base := transformerForward (n_attn := n_attn) σ b_mlp W_L b_L X
  have hf_full : DifferentiableAt ℝ f_full θ_full :=
    (differentiable_transformerFullForward hσ b_mlp b_L X) θ_full
  have hf_base : DifferentiableAt ℝ f_base θ :=
    (differentiable_transformerForward hσ b_mlp W_L b_L X) θ
  rw [transformerFullConstraint_def, globalNTK_explicitConstraint Y hf_full,
    transformerConstraint_def, globalNTK_explicitConstraint Y hf_base]
  let J_full := fderiv ℝ f_full θ_full
  let ιθ := WithLp.inlL 2 ℝ (TransformerParams n_in n_attn n_mlp m_layers)
    (Matrix (Fin n_out) (Fin n_mlp) ℝ)
  let ιL := WithLp.inrL 2 ℝ (TransformerParams n_in n_attn n_mlp m_layers)
    (Matrix (Fin n_out) (Fin n_mlp) ℝ)
  rw [comp_adjoint_prodL2 J_full]
  have hLeft : J_full.comp ιθ = fderiv ℝ f_base θ := by
    have hinl : HasFDerivAt (fun θ' ↦ mkTransformerFullParams θ' W_L) ιθ θ := by
      have hfun : (fun θ' ↦ mkTransformerFullParams θ' W_L) = fun θ' ↦ ιθ θ' + ιL W_L := by
        ext θ'; exact WithLp.ofLp_injective 2 (Prod.ext (by simp [ιθ, ιL]) (by simp [ιθ, ιL]))
      rw [hfun]; exact ιθ.hasFDerivAt.add_const (ιL W_L)
    have hpt : mkTransformerFullParams θ W_L = θ_full :=
      WithLp.ofLp_injective 2 (Prod.ext rfl rfl)
    have hff : HasFDerivAt f_full J_full (mkTransformerFullParams θ W_L) := by
      rw [hpt]; exact hf_full.hasFDerivAt
    have hcomp := hff.comp θ hinl
    have heq : f_full ∘ (fun θ' ↦ mkTransformerFullParams θ' W_L) = f_base :=
      funext fun θ' ↦ transformerFullForward_mkTransformerFullParams σ b_mlp b_L X θ' W_L
    rw [heq] at hcomp; exact hcomp.fderiv.symm
  have hRight : J_full.comp ιL = -weightActionCLM (H (Fin.last m_layers)) := by
    let gL : Matrix (β × τ) (Fin n_out) ℝ → Matrix (β × τ) (Fin n_out) ℝ :=
      fun U ↦ U + Matrix.replicateRow (β × τ) b_L
    have hgL : HasFDerivAt gL (ContinuousLinearMap.id ℝ (Matrix (β × τ) (Fin n_out) ℝ))
        (H (Fin.last m_layers) * W_Lᵀ) :=
      (hasFDerivAt_id _).add_const (Matrix.replicateRow (β × τ) b_L)
    have hslice := fderiv_comp_weightSiteSlice hf_full ιL W_L gL (H (Fin.last m_layers))
      hgL.differentiableAt fun W_L' ↦ by
        have hθ' : θ_full + ιL (W_L' - W_L) = mkTransformerFullParams θ W_L' :=
          WithLp.ofLp_injective 2 (Prod.ext (by simp [ιL, θ]) (by simp [ιL, W_L]))
        rw [hθ']; dsimp only [f_full, gL, Y_attn, H]
        rw [transformerFullForward_mkTransformerFullParams, transformerForward_def,
          transformerOutput_def]
    rwa [hgL.fderiv, ContinuousLinearMap.id_comp] at hslice
  rw [hLeft, hRight, map_neg, ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_neg, neg_neg,
    weightActionCLM_comp_adjoint]

/-- **Multi-Block Full Transformer NTK Loewner Bound (Including Trainable Readout `W_L`)**:
for any differentiable `σ`, training `W_L = θ_full.snd` alongside `(W_Q, W_K, W_V, W_O, W_mlp)`
yields a Global Empirical NTK Loewner-dominated by the `(m_layers + 1)`-MLP-block
`transformerWeightSite X W_Q W_K W_V H`. -/
theorem globalNTK_transformerFullConstraint_le_concatenatedCore
    {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ)
    (b_mlp : Fin m_layers → Fin n_mlp → ℝ) (b_L : Fin n_out → ℝ)
    (Y : Matrix (β × τ) (Fin n_out) ℝ) (X : β → Matrix τ (Fin n_in) ℝ)
    (θ_full : TransformerFullParams n_in n_attn n_mlp m_layers n_out) :
    let θ := θ_full.fst
    let Y_attn := flattenBatchTime
      (attnOutput X θ.fst.fst.fst.fst θ.fst.fst.fst.snd θ.fst.fst.snd θ.fst.snd)
    let H := mlpHidden σ Y_attn (fun ℓ ↦ θ.snd ℓ) b_mlp
    let V := transformerWeightSite X θ.fst.fst.fst.fst θ.fst.fst.fst.snd θ.fst.fst.snd H
    let P_full := transformerFullCatPropagator σ b_mlp b_L X θ_full
    globalNTK (transformerFullConstraint σ b_mlp b_L) Y X θ_full ≤
      P_full.comp ((kroneckerCoreCLM V).comp (ContinuousLinearMap.adjoint P_full)) := by
  intro θ Y_attn H V P_full
  let W_L := θ_full.snd
  let X_flat := flattenBatchTime X
  let A_flat := flattenBatchTime (attnContext X θ.fst.fst.fst.fst θ.fst.fst.fst.snd θ.fst.fst.snd)
  rw [globalNTK_transformerFullConstraint_eq_sum hσ b_mlp b_L Y X θ_full,
    globalNTK_transformerConstraint_eq_sum hσ b_mlp W_L b_L Y X θ, add_assoc]
  have hQK := add_sandwich_kroneckerCore_le_coprodCols
    (transformerPropQ σ b_mlp W_L b_L X θ) (transformerPropK σ b_mlp W_L b_L X θ) X_flat X_flat
  have hQKV := clm_le_trans (clm_add_le_add_right hQK _)
    (add_sandwich_kroneckerCore_le_coprodCols _ (transformerPropV σ b_mlp W_L b_L X θ)
      (Matrix.fromCols X_flat X_flat) X_flat)
  have hAttn := clm_le_trans (clm_add_le_add_right hQKV _)
    (add_sandwich_kroneckerCore_le_coprodCols _ (transformerPropO σ b_mlp W_L b_L X θ)
      (Matrix.fromCols (Matrix.fromCols X_flat X_flat) X_flat) A_flat)
  rw [← attnOnlyWeightSite_def] at hAttn
  have hFamEq :
      (∑ ℓ : Fin m_layers,
          (transformerPropMLP σ b_mlp W_L b_L X θ ℓ).comp
            ((kroneckerCoreCLM (H ℓ.castSucc)).comp
              (ContinuousLinearMap.adjoint (transformerPropMLP σ b_mlp W_L b_L X θ ℓ)))) +
        kroneckerCoreCLM (H (Fin.last m_layers)) =
      ∑ k : Fin (m_layers + 1),
        (transformerFullPropMLP σ b_mlp b_L X θ_full k).comp
          ((kroneckerCoreCLM (H k)).comp
            (ContinuousLinearMap.adjoint (transformerFullPropMLP σ b_mlp b_L X θ_full k))) := by
    rw [Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      dsimp only [transformerFullPropMLP]
      rw [Fin.lastCases_castSucc, coprodColsCLM_zero_right_sandwich]
    · dsimp only [transformerFullPropMLP]
      rw [Fin.lastCases_last, coprodColsCLM_zero_left_sandwich, ContinuousLinearMap.adjoint_id,
        ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id]
  rw [hFamEq]
  have hMLP := sum_sandwich_kroneckerCore_le_coprodFamily
    (transformerFullPropMLP σ b_mlp b_L X θ_full) H
  have hTot := clm_le_trans (clm_add_le_add hAttn hMLP)
    (add_sandwich_kroneckerCore_le_coprodCols _ _
      (attnOnlyWeightSite X θ.fst.fst.fst.fst θ.fst.fst.fst.snd θ.fst.fst.snd)
      (concatColsFamily H))
  rwa [← transformerWeightSite_def] at hTot

private lemma ntkTemp_sub {κ ν : Type*} [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]
    (Φ Ψ : Matrix κ ν ℝ →L[ℝ] Matrix κ ν ℝ) : ntkTemp (Φ - Ψ) = ntkTemp Φ - ntkTemp Ψ := by
  ext i i'; simp only [ntkTemp_apply, Matrix.sub_apply, sub_apply, Finset.sum_sub_distrib, mul_sub]

/-- Temporal partial-trace rank monotonicity under the Loewner partial order:
`0 ≤ Φ → Φ ≤ Ψ → (ntkTemp Φ).rank ≤ (ntkTemp Ψ).rank`. -/
theorem rank_ntkTemp_mono_of_le {κ ν : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype ν] [DecidableEq ν] {Φ Ψ : Matrix κ ν ℝ →L[ℝ] Matrix κ ν ℝ}
    (hΦ : 0 ≤ Φ) (hΦΨ : Φ ≤ Ψ) : (ntkTemp Φ).rank ≤ (ntkTemp Ψ).rank := by
  have hPosΦ : Φ.IsPositive := ContinuousLinearMap.nonneg_iff_isPositive.mp hΦ
  have hAdjΦ : ContinuousLinearMap.adjoint Φ = Φ := by
    simpa only [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint] using hPosΦ.isSelfAdjoint
  have hPSD_tempΦ : (ntkTemp Φ).PosSemidef :=
    posSemidef_ntkTemp hAdjΦ fun Z ↦ hPosΦ.inner_nonneg_right Z
  have hDiff : (Ψ - Φ).IsPositive := hΦΨ
  have hker : LinearMap.ker (ntkTemp Ψ).mulVecLin ≤ LinearMap.ker (ntkTemp Φ).mulVecLin := by
    intro u hu
    have hle : u ⬝ᵥ (ntkTemp Φ *ᵥ u) ≤ u ⬝ᵥ (ntkTemp Ψ *ᵥ u) := by
      rw [dotProduct_ntkTemp_mulVec, dotProduct_ntkTemp_mulVec]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_)
        (inv_nonneg.mpr (Nat.cast_nonneg _))
      have hZ := hDiff.inner_nonneg_right (Matrix.vecMulVec u (Pi.single j 1))
      rw [sub_apply, inner_sub_right] at hZ; linarith
    have huΨ : ntkTemp Ψ *ᵥ u = 0 := hu
    rw [huΨ, dotProduct_zero] at hle
    have hge : 0 ≤ u ⬝ᵥ (ntkTemp Φ *ᵥ u) := by
      rw [dotProduct_ntkTemp_mulVec]
      exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun j _ ↦ hPosΦ.inner_nonneg_right _)
    have hzero : star u ⬝ᵥ (ntkTemp Φ *ᵥ u) = 0 := by rw [star_trivial]; exact le_antisymm hle hge
    exact hPSD_tempΦ.dotProduct_mulVec_zero_iff.mp hzero
  have hnull₁ := LinearMap.finrank_range_add_finrank_ker (ntkTemp Φ).mulVecLin
  have hnull₂ := LinearMap.finrank_range_add_finrank_ker (ntkTemp Ψ).mulVecLin
  have hmono := Submodule.finrank_mono hker
  change (ntkTemp Φ).rank + _ = _ at hnull₁; change (ntkTemp Ψ).rank + _ = _ at hnull₂; omega

/-- Reduced temporal-view Loewner positivity and rank bound for the Transformer Global NTK. -/
theorem posSemidef_and_rank_ntkTemp_transformerConstraint_le [DecidableEq β] [DecidableEq τ]
    {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) (b_mlp : Fin m_layers → Fin n_mlp → ℝ)
    (W_L : Matrix (Fin n_out) (Fin n_mlp) ℝ) (b_L : Fin n_out → ℝ)
    (Y : Matrix (β × τ) (Fin n_out) ℝ) (X : β → Matrix τ (Fin n_in) ℝ)
    (θ : TransformerParams n_in n_attn n_mlp m_layers) :
    let Y_attn := flattenBatchTime
      (attnOutput X θ.fst.fst.fst.fst θ.fst.fst.fst.snd θ.fst.fst.snd θ.fst.snd)
    let H := mlpHidden σ Y_attn (fun ℓ ↦ θ.snd ℓ) b_mlp
    let V := transformerWeightSite X θ.fst.fst.fst.fst θ.fst.fst.fst.snd θ.fst.fst.snd
      (fun ℓ : Fin m_layers ↦ H ℓ.castSucc)
    let P_cat := transformerCatPropagator σ b_mlp W_L b_L X θ
    let Φ_cat := P_cat.comp ((kroneckerCoreCLM V).comp (ContinuousLinearMap.adjoint P_cat))
    let NTK_trans := globalNTK (transformerConstraint σ b_mlp W_L b_L) Y X θ
    (ntkTemp Φ_cat - ntkTemp NTK_trans).PosSemidef ∧
      (ntkTemp NTK_trans).rank ≤ (ntkTemp Φ_cat).rank := by
  intro Y_attn H V P_cat Φ_cat NTK_trans
  have h0 := nonneg_globalNTK_transformerConstraint σ b_mlp W_L b_L Y X θ
  have hle := globalNTK_transformerConstraint_le_concatenatedCore hσ b_mlp W_L b_L Y X θ
  have hDiff : (Φ_cat - NTK_trans).IsPositive := hle
  have hAdj : ContinuousLinearMap.adjoint (Φ_cat - NTK_trans) = Φ_cat - NTK_trans := by
    simpa only [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint] using hDiff.isSelfAdjoint
  refine ⟨?_, rank_ntkTemp_mono_of_le h0 hle⟩
  rw [← ntkTemp_sub]; exact posSemidef_ntkTemp hAdj fun Z ↦ hDiff.inner_nonneg_right Z

/-- **Space-Time Rank Bottleneck for the Single-Block Transformer Global Empirical NTK**:
`(NTK_trans E).rank ≤ min (ntkSpace NTK_trans).rank (ntkTemp NTK_trans).rank`. -/
theorem rank_globalNTK_transformerConstraint_apply_le_min [DecidableEq β] [DecidableEq τ]
    (σ : ℝ → ℝ) (b_mlp : Fin m_layers → Fin n_mlp → ℝ)
    (W_L : Matrix (Fin n_out) (Fin n_mlp) ℝ) (b_L : Fin n_out → ℝ)
    (Y : Matrix (β × τ) (Fin n_out) ℝ) (X : β → Matrix τ (Fin n_in) ℝ)
    (θ : TransformerParams n_in n_attn n_mlp m_layers) (E : Matrix (β × τ) (Fin n_out) ℝ) :
    let NTK_trans := globalNTK (transformerConstraint σ b_mlp W_L b_L) Y X θ
    (NTK_trans E).rank ≤ min (ntkSpace NTK_trans).rank (ntkTemp NTK_trans).rank :=
  rank_globalNTK_apply_le_min (transformerConstraint σ b_mlp W_L b_L) Y X θ E

end TransformerNTKTheorems

end TransformerGlobalNTK

/-! ### 2. Deterministic Fourier-Feature Input Embedding Relieving the Rank Bottleneck -/

section FourierFeatureEmbedding

/-- Views a 1D scalar signal `s : β → τ → ℝ` as `β → Matrix τ (Fin 1) ℝ`. -/
def rawScalarInput {β τ : Type*} (s : β → τ → ℝ) (b : β) : Matrix τ (Fin 1) ℝ :=
  Matrix.of fun t _ ↦ s b t

@[simp, grind =]
theorem rawScalarInput_apply {β τ : Type*} (s : β → τ → ℝ) (b : β) (t : τ) (i : Fin 1) :
    rawScalarInput s b t i = s b t := by rfl

/-- Raw 1D input bottleneck `(flattenBatchTime (rawScalarInput s)).rank ≤ 1`. -/
theorem rank_flattenBatchTime_rawScalarInput_le_one {β τ : Type*} (s : β → τ → ℝ) :
    (flattenBatchTime (rawScalarInput s)).rank ≤ 1 := rank_flattenBatchTime_le (rawScalarInput s)

/-- **Universal 1D Scalar Attention-Context Bottleneck**: for any `s : β → τ → ℝ` and any `n_attn`,
`(flattenBatchTime (attnContext (rawScalarInput s) W_Q W_K W_V)).rank ≤ 1`. -/
theorem rank_flattenBatchTime_attnContext_rawScalarInput_le_one
    {β τ : Type*} [Finite β] [Fintype τ] {n_attn : ℕ}
    (s : β → τ → ℝ) (W_Q W_K W_V : Matrix (Fin n_attn) (Fin 1) ℝ) :
    (flattenBatchTime (attnContext (rawScalarInput s) W_Q W_K W_V)).rank ≤ 1 :=
  rank_flattenBatchTime_attnContext_le (rawScalarInput s) W_Q W_K W_V

/-- Deterministic 1D Fourier-feature input embedding mapping `s_b(t)` and frequencies `ω : Fin F →
ℝ` to the `2F`-channel sequence `(cos(ω_f s_b(t)), sin(ω_f s_b(t)))_{f=0}^{F-1}`. -/
noncomputable def fourierFeatureEmbed {β τ : Type*} {F : ℕ}
    (ω : Fin F → ℝ) (s : β → τ → ℝ) (b : β) : Matrix τ (Fin (2 * F)) ℝ :=
  Matrix.of fun t j ↦
    let f : Fin F := ⟨j.1 / 2, Nat.div_lt_of_lt_mul (by omega)⟩
    if j.1 % 2 = 0 then Real.cos (ω f * s b t) else Real.sin (ω f * s b t)

theorem fourierFeatureEmbed_apply {β τ : Type*} {F : ℕ}
    (ω : Fin F → ℝ) (s : β → τ → ℝ) (b : β) (t : τ) (j : Fin (2 * F)) :
    fourierFeatureEmbed ω s b t j =
      if j.1 % 2 = 0
      then Real.cos (ω ⟨j.1 / 2, Nat.div_lt_of_lt_mul (by omega)⟩ * s b t)
      else Real.sin (ω ⟨j.1 / 2, Nat.div_lt_of_lt_mul (by omega)⟩ * s b t) := by rfl

@[simp]
theorem fourierFeatureEmbed_even {β τ : Type*} {F : ℕ}
    (ω : Fin F → ℝ) (s : β → τ → ℝ) (b : β) (t : τ) (f : Fin F) :
    fourierFeatureEmbed ω s b t ⟨2 * f.1, by omega⟩ = Real.cos (ω f * s b t) := by
  have hdiv : (2 * f.1) / 2 = f.1 := Nat.mul_div_right f.1 (by omega)
  have hmod : (2 * f.1) % 2 = 0 := Nat.mul_mod_right 2 f.1
  have hfin : (⟨(2 * f.1) / 2, Nat.div_lt_of_lt_mul (by omega)⟩ : Fin F) = f := Fin.ext hdiv
  rw [fourierFeatureEmbed_apply]; simp only [hmod, ↓reduceIte, hfin]

@[simp]
theorem fourierFeatureEmbed_odd {β τ : Type*} {F : ℕ}
    (ω : Fin F → ℝ) (s : β → τ → ℝ) (b : β) (t : τ) (f : Fin F) :
    fourierFeatureEmbed ω s b t ⟨2 * f.1 + 1, by omega⟩ = Real.sin (ω f * s b t) := by
  have hdiv : (2 * f.1 + 1) / 2 = f.1 := by omega
  have hmod : (2 * f.1 + 1) % 2 = 1 := by omega
  have hfin : (⟨(2 * f.1 + 1) / 2, Nat.div_lt_of_lt_mul (by omega)⟩ : Fin F) = f := Fin.ext hdiv
  rw [fourierFeatureEmbed_apply]; simp only [hmod, one_ne_zero, ↓reduceIte, hfin]

/-- **Concrete `Fin 2` Witness: Deterministic Fourier Features Relieve the 1D Rank Bottleneck**:
for $s_0(0) = 0$, $s_0(1) = \pi / 2$ and $\omega_0 = 1$, raw 1D input and raw `attnContext` have
rank $\le 1$ for every $n_{\mathrm{attn}}$, whereas `fourierFeatureEmbed ω s` lifts input,
attention-context, Kronecker-core temporal, and full self-attention `ntkTemp` rank to $2$. -/
theorem fourierFeature_relieves_rank_bottleneck_witness :
    let s : Fin 1 → Fin 2 → ℝ := fun _ t ↦ if t = 0 then 0 else Real.pi / 2
    let ω : Fin 1 → ℝ := fun _ ↦ 1
    let X_emb : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fourierFeatureEmbed ω s
    let W_id : Matrix (Fin 2) (Fin 2) ℝ := 1
    let θ_id : TransformerParams 2 2 2 0 := mkTransformerParams W_id W_id W_id W_id Fin.elim0
    let NTK_attn := globalNTK (transformerConstraint (m_layers := 0) id Fin.elim0 W_id 0) 0 X_emb
      θ_id
    (flattenBatchTime (rawScalarInput s)).rank = 1 ∧
    (∀ (n_attn : ℕ) (W_Q W_K W_V : Matrix (Fin n_attn) (Fin 1) ℝ),
      (flattenBatchTime (attnContext (rawScalarInput s) W_Q W_K W_V)).rank ≤ 1) ∧
    X_emb 0 = W_id ∧ (flattenBatchTime X_emb).rank = 2 ∧
    (flattenBatchTime (attnContext X_emb W_id W_id W_id)).rank = 2 ∧
    (ntkTemp (kroneckerCoreCLM (ν := Fin 2) (attnOnlyWeightSite X_emb W_id W_id W_id))).rank = 2 ∧
    (ntkTemp NTK_attn).rank = 2 := by
  intro s ω X_emb W_id θ_id NTK_attn
  let e : Fin 1 × Fin 2 ≃ Fin 2 :=
    ⟨Prod.snd, fun t ↦ (0, t), fun ⟨b, _⟩ ↦ Prod.ext (Subsingleton.elim 0 b) rfl, fun _ ↦ rfl⟩
  have hraw_ge : 1 ≤ (flattenBatchTime (rawScalarInput s)).rank := by
    rw [Nat.one_le_iff_ne_zero]; intro hr0
    have hmem : (flattenBatchTime (rawScalarInput s)).mulVecLin (fun _ ↦ 1) ∈
        (⊥ : Submodule ℝ (Fin 1 × Fin 2 → ℝ)) :=
      (Submodule.finrank_eq_zero.mp hr0) ▸ LinearMap.mem_range_self _ _
    have h0 := congr_fun ((Submodule.mem_bot ℝ).mp hmem) (0, 1)
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, flattenBatchTime_apply, rawScalarInput_apply,
      mul_one, Pi.zero_apply, s, Fin.one_eq_zero_iff] at h0
    exact (div_ne_zero Real.pi_ne_zero two_ne_zero) h0
  have hX0 : X_emb 0 = W_id := by
    ext t j; fin_cases t <;> fin_cases j
    · simpa [X_emb, W_id, ω, s] using fourierFeatureEmbed_even ω s 0 0 0
    · simpa [X_emb, W_id, ω, s] using fourierFeatureEmbed_odd ω s 0 0 0
    · simpa [X_emb, W_id, ω, s] using fourierFeatureEmbed_even ω s 0 1 0
    · simpa [X_emb, W_id, ω, s] using fourierFeatureEmbed_odd ω s 0 1 0
  have hsub_rank {α : Type} [Fintype α] (M : Fin 1 → Matrix (Fin 2) α ℝ) :
      (flattenBatchTime M).rank = (M 0).rank := by
    have hsub : flattenBatchTime M = (M 0).submatrix e (Equiv.refl α) := by
      ext ⟨b, t⟩ a; simp [e, Subsingleton.elim b 0]
    rw [hsub, Matrix.rank_submatrix]
  have hXflat_rank : (flattenBatchTime X_emb).rank = 2 := by
    rw [hsub_rank X_emb, hX0, Matrix.rank_one, Fintype.card_fin]
  have hA0_rank : (attnContext X_emb W_id W_id W_id 0).rank = 2 := by
    let S := attnScores X_emb W_id W_id 0
    have hA0_eq : attnContext X_emb W_id W_id W_id 0 = rowSoftmaxMatrix S := by
      rw [attnContext_def, attnValue_def, hX0]; dsimp only [W_id]
      rw [Matrix.transpose_one, Matrix.mul_one, Matrix.mul_one]
    rw [hA0_eq]; let c : ℝ := (Real.sqrt (2 : ℝ))⁻¹
    have hc_pos : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr two_pos)
    have hS : S = c • W_id := by
      rw [show S = attnScores X_emb W_id W_id 0 from rfl, attnScores_def, attnQuery_def,
        attnKey_def, hX0]
      simp [c, W_id]
    have hdet_pos : 0 < (rowSoftmaxMatrix S).det := by
      rw [Matrix.det_fin_two]
      simp only [rowSoftmaxMatrix_apply, Finset.softmax_apply, Fin.sum_univ_two, hS, W_id,
        Matrix.smul_apply, Matrix.one_apply_eq, Matrix.one_apply_ne Fin.zero_ne_one,
        Matrix.one_apply_ne Fin.zero_ne_one.symm, smul_eq_mul, mul_one, mul_zero, Real.exp_zero]
      have hgt : 1 < Real.exp c := Real.one_lt_exp_iff.mpr hc_pos
      have hden : (Real.exp c + 1) ≠ 0 := by positivity
      have hrew : Real.exp c / (Real.exp c + 1) * (Real.exp c / (1 + Real.exp c)) -
          1 / (Real.exp c + 1) * (1 / (1 + Real.exp c)) =
          (Real.exp c * Real.exp c - 1) / ((Real.exp c + 1) * (Real.exp c + 1)) := by
        rw [add_comm (1 : ℝ) (Real.exp c)]; field_simp
      rw [hrew]; exact div_pos (by nlinarith) (by positivity)
    exact (Matrix.rank_of_isUnit (rowSoftmaxMatrix S)
      ((Matrix.isUnit_iff_isUnit_det _).mpr (IsUnit.mk0 _ hdet_pos.ne'))).trans (Fintype.card_fin 2)
  have hAflat_rank : (flattenBatchTime (attnContext X_emb W_id W_id W_id)).rank = 2 := by
    rw [hsub_rank, hA0_rank]
  have hcard12 : Fintype.card (Fin 1 × Fin 2) = 2 := by decide
  have hV_rank : (attnOnlyWeightSite X_emb W_id W_id W_id).rank = 2 := by
    refine le_antisymm ((Matrix.rank_le_card_height _).trans_eq hcard12) ?_
    have hle : (flattenBatchTime X_emb).rank ≤ (attnOnlyWeightSite X_emb W_id W_id W_id).rank := by
      rw [Matrix.rank, Matrix.rank, range_mulVecLin_attnOnlyWeightSite]
      exact Submodule.finrank_mono le_sup_left
    rwa [hXflat_rank] at hle
  have hTemp_core :
      (ntkTemp (kroneckerCoreCLM (ν := Fin 2) (attnOnlyWeightSite X_emb W_id W_id W_id))).rank =
        2 := by
    rw [ntkTemp_of_apply_eq_gram_mul _ (fun Z ↦ kroneckerCoreCLM_apply _ Z),
      rank_attnOnlyWeightSite_gram_eq, hV_rank]
  have hTemp_ntk : (ntkTemp NTK_attn).rank = 2 := by
    refine le_antisymm ((Matrix.rank_le_card_height _).trans_eq hcard12) ?_
    let A_flat := flattenBatchTime (attnContext X_emb W_id W_id W_id)
    have hPO : transformerPropO (m_layers := 0) id Fin.elim0 W_id 0 X_emb θ_id =
        ContinuousLinearMap.id ℝ _ := by
      have hfun : (fun Y' : Matrix (Fin 1 × Fin 2) (Fin 2) ℝ ↦
          mlpHidden (m_layers := 0) id Y' (fun ℓ ↦ θ_id.snd ℓ) Fin.elim0 (Fin.last 0) * W_idᵀ +
            Matrix.replicateRow (Fin 1 × Fin 2) (0 : Fin 2 → ℝ)) = id := by
        ext Y' bt a; simp [mlpHidden_zero, W_id]
      rw [transformerPropO, hfun]; exact (hasFDerivAt_id _).fderiv
    have hsum := globalNTK_transformerConstraint_eq_sum (m_layers := 0) differentiable_id
      Fin.elim0 W_id 0 0 X_emb θ_id
    have hθ : θ_id.fst.fst.fst.fst = W_id ∧ θ_id.fst.fst.fst.snd = W_id ∧
        θ_id.fst.fst.snd = W_id := ⟨by simp [θ_id], by simp [θ_id], by simp [θ_id]⟩
    have hK_le : kroneckerCoreCLM (ν := Fin 2) A_flat ≤ NTK_attn := by
      dsimp only [NTK_attn]
      rw [hsum, Finset.univ_eq_empty, Finset.sum_empty, add_zero, hPO,
        ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id,
        hθ.1, hθ.2.1, hθ.2.2, ContinuousLinearMap.le_def, add_sub_cancel_right,
        ContinuousLinearMap.isPositive_iff']
      refine ⟨((isSelfAdjoint_sandwich_kroneckerCore _ _).add
          (isSelfAdjoint_sandwich_kroneckerCore _ _)).add
          (isSelfAdjoint_sandwich_kroneckerCore _ _), fun u ↦ ?_⟩
      simp only [add_apply, inner_add_left,
        inner_ntk_eq_frobenius_norm_sq_weightSite_adjoint]; positivity
    have hK_nonneg : (0 : Matrix (Fin 1 × Fin 2) (Fin 2) ℝ →L[ℝ] _) ≤
        kroneckerCoreCLM (ν := Fin 2) A_flat := by
      have hid := isPositive_sandwich_kroneckerCore
        (ContinuousLinearMap.id ℝ (Matrix (Fin 1 × Fin 2) (Fin 2) ℝ)) A_flat
      rwa [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_comp,
        ContinuousLinearMap.comp_id, ← ContinuousLinearMap.nonneg_iff_isPositive] at hid
    have hmono := rank_ntkTemp_mono_of_le hK_nonneg hK_le
    rwa [ntkTemp_of_apply_eq_gram_mul A_flat (fun Z ↦ kroneckerCoreCLM_apply _ Z),
      Matrix.rank_self_mul_transpose, hAflat_rank] at hmono
  exact ⟨le_antisymm (rank_flattenBatchTime_rawScalarInput_le_one s) hraw_ge,
    fun n_attn W_Q W_K W_V ↦ rank_flattenBatchTime_attnContext_rawScalarInput_le_one s W_Q W_K W_V,
    hX0, hXflat_rank, hAflat_rank, hTemp_core, hTemp_ntk⟩

end FourierFeatureEmbedding

end Papers.arxiv_2605_08746
