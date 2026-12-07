module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Hengrui Zhang, Boao Kong, Engao Zhang, and Kun Yuan, "BROS: Bias-Corrected Randomized
   Subspaces for Memory-Efficient Single-Loop Bilevel Optimization", arXiv:2605.10288 (v2),
   https://arxiv.org/abs/2605.10288. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.MeasureTheory.Geometric.GrassmannianMeasure
public import PaperLib.Optimization.MatrixCompletion.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Geometry.Euclidean.Volume.OrthogonalGroup
public import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic

/-!
# Multilayer Matrix-Block Subspace Operators and Haar Projection Moments

Formalizes multilayer matrix-block parameter spaces, blockwise projection/lifting/insertion/
extraction operators, multilayer Haar probability measures on product orthogonal groups (built on
`Matrix.orthogonalHaarProb` and `Matrix.stiefelProj`), scaled Haar projectors, first-order and
cross-layer moment identities, second-moment norm identities, and projected derivative pullback
formulas from *BROS: Bias-Corrected Randomized Subspaces for Memory-Efficient Single-Loop Bilevel
Optimization* (`arXiv:2605.10288v2`).

## Main declarations

* `UpperSpace`, `MatrixBlockSpace`, `projRatio`, `LayerProjector`, `projLift`, `projCompress`,
  `projLiftedOp`, `blockInsert`, `blockExtract`: matrix-block spaces and projector operators.
* `haarLayerMeasure`, `scaledHaarProj`, `liftedHaarProj`, `scaledHaarLayerProj`,
  `integrable_of_continuous_on_compact`, `conj_permMatrix_apply`: single-layer and multilayer Haar
  measures and projectors built on `Matrix.orthogonalHaarProb` and `Matrix.stiefelProj`.
* `integral_liftedHaarProj`, `integral_haarLayerMeasure_projLiftedOp`,
  `integral_prod_liftedHaarProj_mul_liftedHaarProj`, `integral_haarLayerMeasure_offDiag_mul`,
  `integral_haarLayerMeasure_norm_projCompress_sq`,
  `integral_haarLayerMeasure_norm_projLiftedOp_sub_sq_le`: first/second/cross-layer Haar moments.
* `gradX`, `gradY`, `hessYY`, `jacXY`, `projectedObj`, `gradY_projectedObj_zero`,
  `hessYY_projectedObj_zero_apply`, `jacXY_projectedObj_zero_apply`: projected derivative pullbacks.

## Source correspondence

* Domain and operators `\label{eq:intro-problem}`, Appendix B.1 (lines
  160–166, 335–338, 730–750) ↔ `UpperSpace`, `MatrixBlockSpace`, `projRatio`, `projLift`,
  `projCompress`, `projLiftedOp`, `blockInsert`, `blockExtract`.
* Assumptions `\label{as:A3}`, `\label{as:A3-1}` ↔ `haarLayerMeasure`, `scaledHaarProj`,
  `liftedHaarProj`, `scaledHaarLayerProj` (reusing `Matrix.orthogonalHaarProb` and
  `Matrix.stiefelProj`).
* Lemma 2(i), (iii), (iv) `\label{lem:projection_moments_matrix}` and Lemma 4
  `\label{lem:unbiased_lifted_oracles}` ↔ `transpose_scaledHaarProj_mul_self`,
  `integral_liftedHaarProj`, `integral_prod_liftedHaarProj_mul_liftedHaarProj`,
  `integral_haarLayerMeasure_offDiag_mul`, `norm_sq_projLift_scaledHaarProj_le`,
  `integral_haarLayerMeasure_norm_projCompress_sq`,
  `integral_haarLayerMeasure_norm_projLiftedOp_sub_sq_le`, `gradY_projectedObj_zero`,
  `hessYY_projectedObj_zero_apply`, `jacXY_projectedObj_zero_apply`.

## Formalization Notes

* None in this module. Positivity $0 < r_\ell \le m_\ell$ (matching `\label{as:A3}`) is stated
  explicitly in `\label{lem:projection_moments_matrix}`(i), (iii) to guard $\sqrt{m_\ell / r_\ell}$.
-/

public section
noncomputable section

namespace Papers.arxiv_2605_10288

open MeasureTheory Metric Module Set InnerProductSpace
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius Gradient

/-! ### Part 1: Multilayer Matrix-Block Carriers and Blockwise Projector Operators -/

/-- Minimal `@[expose]` module-system bridge over `TauCeti`'s non-`@[expose]`
`Matrix.frobeniusInnerProductSpace`: delegates `inner` and all inner-product axioms directly to
`Matrix.frobeniusInnerProductSpace` while exposing `toNormedSpace := Matrix.frobeniusNormedSpace`
so `(PiLp.innerProductSpace _).toModule` reduces definitionally to `WithLp.instModule` across
module boundaries (required for `HasGradientAt` / `fderiv` on `MatrixBlockSpace`). -/
@[expose, instance_reducible] def realMatrixFrobeniusInnerProductSpace
    (m n : Type*) [Fintype m] [Fintype n] : InnerProductSpace ℝ (Matrix m n ℝ) where
  __ := (Matrix.frobeniusNormedSpace : NormedSpace ℝ (Matrix m n ℝ))
  inner A B := @inner ℝ _ Matrix.frobeniusInnerProductSpace.toInner A B
  norm_sq_eq_re_inner A := Matrix.frobeniusInnerProductSpace.norm_sq_eq_re_inner A
  conj_inner_symm A B := Matrix.frobeniusInnerProductSpace.conj_inner_symm A B
  add_left A B C := Matrix.frobeniusInnerProductSpace.add_left A B C
  smul_left A B r := Matrix.frobenius_inner_smul_left r A B

attribute [scoped instance] realMatrixFrobeniusInnerProductSpace

/-- Continuity of the extended Frobenius norm on real matrices in the product topology. -/
scoped instance instContinuousENormRealMatrix (m n : Type*) [Fintype m] [Fintype n] :
    ContinuousENorm (Matrix m n ℝ) :=
  ⟨@continuous_eNorm (Matrix m n ℝ)
    Matrix.frobeniusSeminormedAddCommGroup.toUniformSpace.toTopologicalSpace _⟩
/-- Second-countable topology on finite-dimensional real matrices. -/
scoped instance instSecondCountableTopologyRealMatrix (m n : Type*) [Finite m] [Finite n] :
    SecondCountableTopology (Matrix m n ℝ) :=
  ⟨@SecondCountableTopology.is_open_generated_countable (m → n → ℝ) _ _⟩

/-- The upper-level Euclidean parameter space $\mathbb{R}^{d_x}$. -/
abbrev UpperSpace (d_x : ℕ) : Type := EuclideanSpace ℝ (Fin d_x)
/-- The $L$-layer matrix-block space $\prod_{\ell=1}^L \mathbb{R}^{m_\ell \times n_\ell}$. -/
abbrev MatrixBlockSpace {L : ℕ} (m n : Fin L → ℕ) : Type :=
  PiLp 2 (fun ℓ : Fin L ↦ Matrix (Fin (m ℓ)) (Fin (n ℓ)) ℝ)
/-- Topological additive group structure on `MatrixBlockSpace m n`. -/
scoped instance instIsTopologicalAddGroupMatrixBlockSpace {L : ℕ} (m n : Fin L → ℕ) :
    IsTopologicalAddGroup (MatrixBlockSpace m n) :=
  @IsUniformAddGroup.isTopologicalAddGroup (MatrixBlockSpace m n)
    (PiLp.seminormedAddCommGroup 2 _).toUniformSpace _ _
/-- Continuity of real scalar multiplication on `MatrixBlockSpace m n`. -/
scoped instance instContinuousSMulMatrixBlockSpace {L : ℕ} (m n : Fin L → ℕ) :
    ContinuousSMul ℝ (MatrixBlockSpace m n) :=
  ⟨@continuous_smul ℝ (MatrixBlockSpace m n) _ _
    (PiLp.seminormedAddCommGroup 2 _).toUniformSpace.toTopologicalSpace _⟩

private theorem matrix_frobenius_norm_sq_eq_trace_transpose_mul {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) : ‖A‖ ^ 2 = (Aᵀ * A).trace := by
  rw [← real_inner_self_eq_norm_sq]
  simpa using Matrix.frobenius_inner_eq_trace_conjTranspose_mul A A

section BlockOperators
variable {L : ℕ} {m r n : Fin L → ℕ}

/-- Product Frobenius inner product on `MatrixBlockSpace m n` as a sum of block inner products. -/
theorem matrixBlockSpace_inner_def (U V : MatrixBlockSpace m n) :
    ⟪U, V⟫_ℝ = ∑ ℓ : Fin L, ⟪U ℓ, V ℓ⟫_ℝ := PiLp.inner_apply U V
/-- Product Frobenius inner product on `MatrixBlockSpace m n` as a sum of matrix traces. -/
theorem matrixBlockSpace_inner_eq_sum_trace (U V : MatrixBlockSpace m n) :
    ⟪U, V⟫_ℝ = ∑ ℓ : Fin L, ((U ℓ)ᵀ * V ℓ).trace := by
  rw [matrixBlockSpace_inner_def]
  exact Finset.sum_congr rfl fun ℓ _ ↦ by
    simpa using Matrix.frobenius_inner_eq_trace_conjTranspose_mul (U ℓ) (V ℓ)
/-- Squared product Frobenius norm on `MatrixBlockSpace m n` as $\sum_{\ell=1}^L \|U_\ell\|_F^2$. -/
theorem matrixBlockSpace_norm_sq (U : MatrixBlockSpace m n) : ‖U‖ ^ 2 = ∑ ℓ : Fin L, ‖U ℓ‖ ^ 2 :=
  PiLp.norm_sq_eq_of_L2 (fun ℓ ↦ Matrix (Fin (m ℓ)) (Fin (n ℓ)) ℝ) U

/-- Worst layerwise full-rank to subspace-rank projection ratio $\omega_P$ (with floor `1`). -/
@[expose] def projRatio (m r : Fin L → ℕ) : ℝ :=
  Finset.fold max 1 (fun ℓ : Fin L ↦ (m ℓ : ℝ) / (r ℓ : ℝ)) Finset.univ
theorem projRatio_def (m r : Fin L → ℕ) :
    projRatio m r = Finset.fold max 1 (fun ℓ : Fin L ↦ (m ℓ : ℝ) / (r ℓ : ℝ)) Finset.univ := (rfl)
/-- The worst layerwise projection ratio $\omega_P$ is always at least $1$. -/
theorem one_le_projRatio (m r : Fin L → ℕ) : 1 ≤ projRatio m r :=
  ((Finset.fold_max_le (projRatio m r)).mp le_rfl).1
/-- The worst layerwise projection ratio $\omega_P$ is strictly positive. -/
theorem projRatio_pos (m r : Fin L → ℕ) : 0 < projRatio m r :=
  lt_of_lt_of_le zero_lt_one (one_le_projRatio m r)
/-- Every layerwise projection ratio $m_\ell / r_\ell$ is bounded above by `projRatio m r`. -/
theorem div_le_projRatio (m r : Fin L → ℕ) (ℓ : Fin L) :
    (m ℓ : ℝ) / (r ℓ : ℝ) ≤ projRatio m r :=
  ((Finset.fold_max_le (projRatio m r)).mp le_rfl).2 ℓ (Finset.mem_univ ℓ)
/-- For $L \ge 1$ and $0 < r_\ell \le m_\ell$, `projRatio m r` equals `Finset.univ.sup'`. -/
theorem projRatio_eq_sup' (m r : Fin L → ℕ)
    (hL : (Finset.univ : Finset (Fin L)).Nonempty) (hr : ∀ ℓ : Fin L, 0 < r ℓ ∧ r ℓ ≤ m ℓ) :
    projRatio m r = Finset.univ.sup' hL (fun ℓ : Fin L ↦ (m ℓ : ℝ) / (r ℓ : ℝ)) := by
  apply le_antisymm
  · rw [projRatio_def, Finset.fold_max_le]
    refine ⟨?_, fun ℓ hℓ ↦ Finset.le_sup' (fun i : Fin L ↦ (m i : ℝ) / (r i : ℝ)) hℓ⟩
    obtain ⟨ℓ₀, hℓ₀⟩ := hL
    exact le_trans ((one_le_div (Nat.cast_pos.mpr (hr ℓ₀).1)).mpr (Nat.cast_le.mpr (hr ℓ₀).2))
      (Finset.le_sup' (fun i : Fin L ↦ (m i : ℝ) / (r i : ℝ)) hℓ₀)
  · exact Finset.sup'_le hL _ fun ℓ _ ↦ div_le_projRatio m r ℓ

/-- Layerwise subspace projection matrix family $P_\ell \in \mathbb{R}^{m_\ell \times r_\ell}$. -/
abbrev LayerProjector (m r : Fin L → ℕ) : Type := ∀ ℓ : Fin L, Matrix (Fin (m ℓ)) (Fin (r ℓ)) ℝ
/-- Left multiplication by $P \in \mathbb{R}^{m \times r}$ as a continuous linear map. -/
@[expose] def matrixMulLeftCLM {m₀ r₀ n₀ : ℕ} (P : Matrix (Fin m₀) (Fin r₀) ℝ) :
    Matrix (Fin r₀) (Fin n₀) ℝ →L[ℝ] Matrix (Fin m₀) (Fin n₀) ℝ :=
  { toFun := fun B ↦ P * B, map_add' := Matrix.mul_add P
    map_smul' := fun _ _ ↦ by simp [Matrix.mul_smul]
    cont := continuous_const.matrix_mul continuous_id }
@[simp, grind =] theorem matrixMulLeftCLM_apply {m₀ r₀ n₀ : ℕ} (P : Matrix (Fin m₀) (Fin r₀) ℝ)
    (B : Matrix (Fin r₀) (Fin n₀) ℝ) : matrixMulLeftCLM P B = P * B := (rfl)
/-- Blockwise subspace lifting operator $\boldsymbol{B} \mapsto \boldsymbol{P}\boldsymbol{B}$. -/
@[expose] def projLift (P : LayerProjector m r) : MatrixBlockSpace r n →L[ℝ] MatrixBlockSpace m n :=
  { toFun := fun B ↦ WithLp.toLp 2 (fun ℓ ↦ P ℓ * B ℓ)
    map_add' := fun _ _ ↦ by ext ℓ i j; simp [Matrix.mul_add]
    map_smul' := fun _ _ ↦ by ext ℓ i j; simp [Matrix.mul_smul]
    cont := (PiLp.continuous_toLp 2 _).comp <|
      continuous_pi fun ℓ ↦ continuous_const.matrix_mul (PiLp.continuous_apply 2 _ ℓ) }
theorem projLift_def (P : LayerProjector m r) (B : MatrixBlockSpace r n) :
    projLift P B = WithLp.toLp 2 (fun ℓ ↦ P ℓ * B ℓ) := (rfl)
@[simp, grind =] theorem projLift_apply (P : LayerProjector m r) (B : MatrixBlockSpace r n)
    (ℓ : Fin L) : projLift P B ℓ = P ℓ * B ℓ := (rfl)
/-- Blockwise compression operator $\boldsymbol{U} \mapsto \boldsymbol{P}^\top \boldsymbol{U}$. -/
@[expose] def projCompress (P : LayerProjector m r) :
    MatrixBlockSpace m n →L[ℝ] MatrixBlockSpace r n :=
  { toFun := fun U ↦ WithLp.toLp 2 (fun ℓ ↦ (P ℓ)ᵀ * U ℓ)
    map_add' := fun _ _ ↦ by ext ℓ i j; simp [Matrix.mul_add]
    map_smul' := fun _ _ ↦ by ext ℓ i j; simp [Matrix.mul_smul]
    cont := (PiLp.continuous_toLp 2 _).comp <|
      continuous_pi fun ℓ ↦ continuous_const.matrix_mul (PiLp.continuous_apply 2 _ ℓ) }
theorem projCompress_def (P : LayerProjector m r) (U : MatrixBlockSpace m n) :
    projCompress P U = WithLp.toLp 2 (fun ℓ ↦ (P ℓ)ᵀ * U ℓ) := (rfl)
@[simp, grind =] theorem projCompress_apply (P : LayerProjector m r) (U : MatrixBlockSpace m n)
    (ℓ : Fin L) : projCompress P U ℓ = (P ℓ)ᵀ * U ℓ := (rfl)
/-- Blockwise lifted projector $\boldsymbol{U} \mapsto \boldsymbol{P}\boldsymbol{P}^\top
\boldsymbol{U}$. -/
@[expose] def projLiftedOp (P : LayerProjector m r) :
    MatrixBlockSpace m n →L[ℝ] MatrixBlockSpace m n :=
  { toFun := fun U ↦ WithLp.toLp 2 (fun ℓ ↦ (P ℓ * (P ℓ)ᵀ) * U ℓ)
    map_add' := fun _ _ ↦ by ext ℓ i j; simp [Matrix.mul_add]
    map_smul' := fun _ _ ↦ by ext ℓ i j; simp [Matrix.mul_smul]
    cont := (PiLp.continuous_toLp 2 _).comp <|
      continuous_pi fun ℓ ↦ continuous_const.matrix_mul (PiLp.continuous_apply 2 _ ℓ) }
theorem projLiftedOp_def (P : LayerProjector m r) (U : MatrixBlockSpace m n) :
    projLiftedOp P U = WithLp.toLp 2 (fun ℓ ↦ (P ℓ * (P ℓ)ᵀ) * U ℓ) := (rfl)
@[simp, grind =] theorem projLiftedOp_apply (P : LayerProjector m r) (U : MatrixBlockSpace m n)
    (ℓ : Fin L) : projLiftedOp P U ℓ = (P ℓ * (P ℓ)ᵀ) * U ℓ := (rfl)
@[simp] theorem projLift_projCompress (P : LayerProjector m r) (U : MatrixBlockSpace m n) :
    projLift P (projCompress P U) = projLiftedOp P U := by ext ℓ i j; simp [Matrix.mul_assoc]
/-- `projLiftedOp P` equals the composition `(projLift P).comp (projCompress P)`. -/
theorem projLiftedOp_eq_comp (P : LayerProjector m r) :
    (projLiftedOp P : MatrixBlockSpace m n →L[ℝ] MatrixBlockSpace m n) =
      (projLift P).comp (projCompress P) := by ext U ℓ i j; simp [Matrix.mul_assoc]
/-- Adjointness of `projLift` and `projCompress` in the left argument. -/
theorem inner_projLift_left (P : LayerProjector m r) (B : MatrixBlockSpace r n)
    (U : MatrixBlockSpace m n) : ⟪projLift P B, U⟫_ℝ = ⟪B, projCompress P U⟫_ℝ := by
  rw [matrixBlockSpace_inner_eq_sum_trace, matrixBlockSpace_inner_eq_sum_trace]
  exact Finset.sum_congr rfl fun ℓ _ ↦ by simp [Matrix.transpose_mul, Matrix.mul_assoc]
/-- Adjointness of `projLift` and `projCompress` in the right argument. -/
theorem inner_projLift_right (P : LayerProjector m r) (U : MatrixBlockSpace m n)
    (B : MatrixBlockSpace r n) : ⟪U, projLift P B⟫_ℝ = ⟪projCompress P U, B⟫_ℝ := by
  rw [real_inner_comm, inner_projLift_left, real_inner_comm]
/-- Block insertion operator $E_t$ placing $W$ into block $t$ and $0$ into all other blocks. -/
@[expose] def blockInsert (t : Fin L) :
    Matrix (Fin (r t)) (Fin (n t)) ℝ →L[ℝ] MatrixBlockSpace r n where
  toFun W := WithLp.toLp 2 (Pi.single t W)
  map_add' _ _ := by
    ext ℓ i j; by_cases h : ℓ = t <;> [subst h; skip] <;> simp [Pi.single_eq_of_ne, *]
  map_smul' _ _ := by
    ext ℓ i j; by_cases h : ℓ = t <;> [subst h; skip] <;> simp [Pi.single_eq_of_ne, *]
  cont := (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun ℓ ↦ by
    by_cases h : ℓ = t
    · subst h; simpa using continuous_id'
    · simpa [Pi.single_eq_of_ne h] using continuous_const
theorem blockInsert_def (t : Fin L) (W : Matrix (Fin (r t)) (Fin (n t)) ℝ) :
    blockInsert t W = WithLp.toLp 2 (Pi.single t W) := (rfl)
@[grind =] theorem blockInsert_apply (t : Fin L) (W : Matrix (Fin (r t)) (Fin (n t)) ℝ)
    (ℓ : Fin L) : blockInsert t W ℓ =
      (Pi.single (M := fun ℓ ↦ Matrix (Fin (r ℓ)) (Fin (n ℓ)) ℝ) t W) ℓ := (rfl)
@[simp, grind =] theorem blockInsert_apply_self (t : Fin L) (W : Matrix (Fin (r t)) (Fin (n t)) ℝ) :
    blockInsert t W t = W := Pi.single_eq_same (M := fun ℓ ↦ Matrix (Fin (r ℓ)) (Fin (n ℓ)) ℝ) t W
@[simp, grind =] theorem blockInsert_apply_of_ne {t ℓ : Fin L} (h : ℓ ≠ t)
    (W : Matrix (Fin (r t)) (Fin (n t)) ℝ) : blockInsert t W ℓ = 0 :=
  Pi.single_eq_of_ne (M := fun ℓ ↦ Matrix (Fin (r ℓ)) (Fin (n ℓ)) ℝ) h W
/-- Block extraction operator $\boldsymbol{B} \mapsto B_t$ onto the $t$-th matrix block. -/
@[expose] def blockExtract (t : Fin L) :
    MatrixBlockSpace r n →L[ℝ] Matrix (Fin (r t)) (Fin (n t)) ℝ :=
  { toFun := fun B ↦ B t, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
    cont := PiLp.continuous_apply 2 _ t }
theorem blockExtract_def (t : Fin L) (B : MatrixBlockSpace r n) : blockExtract t B = B t := (rfl)
@[simp, grind =] theorem blockExtract_apply (t : Fin L) (B : MatrixBlockSpace r n) :
    blockExtract t B = B t := (rfl)
@[simp] theorem inner_blockInsert_left (t : Fin L) (W : Matrix (Fin (r t)) (Fin (n t)) ℝ)
    (B : MatrixBlockSpace r n) : ⟪blockInsert t W, B⟫_ℝ = ⟪W, B t⟫_ℝ := by
  rw [matrixBlockSpace_inner_def, Finset.sum_eq_single t]
  · simp
  · intro ℓ _ hℓ; simp [hℓ]
  · intro ht; exact False.elim (ht (Finset.mem_univ t))
@[simp] theorem inner_blockInsert_right (t : Fin L) (B : MatrixBlockSpace r n)
    (W : Matrix (Fin (r t)) (Fin (n t)) ℝ) : ⟪B, blockInsert t W⟫_ℝ = ⟪B t, W⟫_ℝ := by
  rw [real_inner_comm, inner_blockInsert_left, real_inner_comm]
@[simp] theorem norm_blockInsert (t : Fin L) (W : Matrix (Fin (r t)) (Fin (n t)) ℝ) :
    ‖blockInsert t W‖ = ‖W‖ := by
  have hsq : ‖blockInsert t W‖ ^ 2 = ‖W‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_blockInsert_left, blockInsert_apply_self,
      real_inner_self_eq_norm_sq]
  nlinarith [norm_nonneg (blockInsert t W), norm_nonneg W]
@[simp] theorem sum_blockInsert_apply (B : MatrixBlockSpace r n) :
    ∑ t : Fin L, blockInsert t (B t) = B := by
  ext ℓ i j
  have h := map_sum (blockExtract ℓ) (fun t : Fin L ↦ blockInsert t (B t)) Finset.univ
  rw [blockExtract_apply] at h; rw [h, Finset.sum_eq_single ℓ]
  · simp
  · intro t _ ht; simp [Ne.symm ht]
  · intro hℓ; exact False.elim (hℓ (Finset.mem_univ ℓ))
end BlockOperators

/-! ### Part 2: Normalized Haar Orthogonal Probability Measure and Scaled Haar Projectors -/

/-- Matrix entry evaluation $(i, j)$ as a continuous linear functional. -/
@[expose] def matrixEvalCLM (m n : ℕ) (i : Fin m) (j : Fin n) : Matrix (Fin m) (Fin n) ℝ →L[ℝ] ℝ :=
  { toFun := fun A ↦ A i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
    cont := (continuous_apply j).comp (continuous_apply i) }
@[simp, grind =] theorem matrixEvalCLM_apply (m n : ℕ) (i : Fin m) (j : Fin n)
    (A : Matrix (Fin m) (Fin n) ℝ) : matrixEvalCLM m n i j A = A i j := (rfl)
/-- Matrix Bochner integration commutes with entry evaluation. -/
theorem eval_integral_matrix {α : Type*} [MeasurableSpace α] {μ : Measure α} {m n : ℕ}
    {f : α → Matrix (Fin m) (Fin n) ℝ} (hf : Integrable f μ) (i : Fin m) (j : Fin n) :
    (∫ x, f x ∂μ) i j = ∫ x, f x i j ∂μ := ((matrixEvalCLM m n i j).integral_comp_comm hf).symm
/-- Any continuous function on a compact space is Bochner integrable under a finite measure. -/
theorem integrable_of_continuous_on_compact {α E : Type*} [TopologicalSpace α]
    [CompactSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → E} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

section SingleLayerProjector
variable {m r : ℕ}

/-- Scaled Haar subspace projector $P = \sqrt{m / r} \, O_r \in \mathbb{R}^{m \times r}$, built on
`Matrix.stiefelProj`. -/
def scaledHaarProj (hr : r ≤ m) (O : Matrix.orthogonalGroup (Fin m) ℝ) :
    Matrix (Fin m) (Fin r) ℝ := √((m : ℝ) / (r : ℝ)) • Matrix.stiefelProj hr O
theorem scaledHaarProj_def (hr : r ≤ m) (O : Matrix.orthogonalGroup (Fin m) ℝ) :
    scaledHaarProj hr O = √((m : ℝ) / (r : ℝ)) • Matrix.stiefelProj hr O := (rfl)
@[simp] theorem scaledHaarProj_apply (hr : r ≤ m) (O : Matrix.orthogonalGroup (Fin m) ℝ)
    (i : Fin m) (j : Fin r) : scaledHaarProj hr O i j =
      √((m : ℝ) / (r : ℝ)) * (O : Matrix (Fin m) (Fin m) ℝ) i (Fin.castLE hr j) := (rfl)
@[fun_prop] theorem continuous_scaledHaarProj (hr : r ≤ m) : Continuous (scaledHaarProj hr) :=
  continuous_matrix fun i j ↦
    continuous_const.mul ((Matrix.continuous_stiefelProj hr).matrix_elem i j)

/-- Unscaled lifted rank-$r$ orthogonal projector $Q_0 = O_r O_r^\top$. -/
def unscaledLiftedHaarProj (hr : r ≤ m) (O : Matrix.orthogonalGroup (Fin m) ℝ) :
    Matrix (Fin m) (Fin m) ℝ := Matrix.stiefelProj hr O * (Matrix.stiefelProj hr O)ᵀ
theorem unscaledLiftedHaarProj_def (hr : r ≤ m) (O : Matrix.orthogonalGroup (Fin m) ℝ) :
    unscaledLiftedHaarProj hr O = Matrix.stiefelProj hr O * (Matrix.stiefelProj hr O)ᵀ := (rfl)
@[fun_prop] theorem continuous_unscaledLiftedHaarProj (hr : r ≤ m) :
    Continuous (unscaledLiftedHaarProj hr) :=
  (Matrix.continuous_stiefelProj hr).matrix_mul (Matrix.continuous_stiefelProj hr).matrix_transpose

/-- Lifted rank-$r$ scaled Haar projector $Q = P P^\top \in \mathbb{R}^{m \times m}$. -/
def liftedHaarProj (hr : r ≤ m) (O : Matrix.orthogonalGroup (Fin m) ℝ) :
    Matrix (Fin m) (Fin m) ℝ := scaledHaarProj hr O * (scaledHaarProj hr O)ᵀ
theorem liftedHaarProj_def (hr : r ≤ m) (O : Matrix.orthogonalGroup (Fin m) ℝ) :
    liftedHaarProj hr O = scaledHaarProj hr O * (scaledHaarProj hr O)ᵀ := (rfl)
@[fun_prop] theorem continuous_liftedHaarProj (hr : r ≤ m) : Continuous (liftedHaarProj hr) :=
  (continuous_scaledHaarProj hr).matrix_mul (continuous_scaledHaarProj hr).matrix_transpose
/-- `liftedHaarProj` equals $(m / r)$ times `unscaledLiftedHaarProj`. -/
theorem liftedHaarProj_eq_smul_unscaledLiftedHaarProj (hr : r ≤ m)
    (O : Matrix.orthogonalGroup (Fin m) ℝ) :
    liftedHaarProj hr O = ((m : ℝ) / (r : ℝ)) • unscaledLiftedHaarProj hr O := by
  have hsqrt : √((m : ℝ) / (r : ℝ)) * √((m : ℝ) / (r : ℝ)) = (m : ℝ) / (r : ℝ) :=
    Real.mul_self_sqrt (by positivity)
  simp only [liftedHaarProj, scaledHaarProj, unscaledLiftedHaarProj, Matrix.transpose_smul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsqrt]

/-! ### Lemma 2(i) (`\label{lem:projection_moments_matrix}(i)`): First-Order Projection Moments -/

/-- Gram identity for the scaled Haar projector: $P^\top P = (m / r) I_r$. -/
@[simp] theorem transpose_scaledHaarProj_mul_self (hr : r ≤ m)
    (O : Matrix.orthogonalGroup (Fin m) ℝ) :
    (scaledHaarProj hr O)ᵀ * scaledHaarProj hr O =
      ((m : ℝ) / (r : ℝ)) • (1 : Matrix (Fin r) (Fin r) ℝ) := by
  have hsqrt : √((m : ℝ) / (r : ℝ)) * √((m : ℝ) / (r : ℝ)) = (m : ℝ) / (r : ℝ) :=
    Real.mul_self_sqrt (by positivity)
  simp only [scaledHaarProj, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.transpose_stiefelProj_mul_self, hsqrt]
/-- Left multiplication of `O` by `V ∈ O(m)` multiplies `scaledHaarProj hr O` on the left by `V`. -/
theorem scaledHaarProj_mul_left (hr : r ≤ m) (V O : Matrix.orthogonalGroup (Fin m) ℝ) :
    scaledHaarProj hr (V * O) = (V : Matrix (Fin m) (Fin m) ℝ) * scaledHaarProj hr O := by
  rw [scaledHaarProj, Matrix.stiefelProj_mul, ← Matrix.mul_smul, ← scaledHaarProj]
/-- Left multiplication of `O` by `V ∈ O(m)` conjugates `unscaledLiftedHaarProj hr O` by `V`. -/
theorem unscaledLiftedHaarProj_mul_left (hr : r ≤ m) (V O : Matrix.orthogonalGroup (Fin m) ℝ) :
    unscaledLiftedHaarProj hr (V * O) =
      (V : Matrix (Fin m) (Fin m) ℝ) * unscaledLiftedHaarProj hr O *
        (V : Matrix (Fin m) (Fin m) ℝ)ᵀ := by
  simp [unscaledLiftedHaarProj, Matrix.stiefelProj_mul, Matrix.transpose_mul, Matrix.mul_assoc]
/-- Left multiplication of `O` by `V ∈ O(m)` conjugates `liftedHaarProj hr O` by `V`. -/
theorem liftedHaarProj_mul_left (hr : r ≤ m) (V O : Matrix.orthogonalGroup (Fin m) ℝ) :
    liftedHaarProj hr (V * O) =
      (V : Matrix (Fin m) (Fin m) ℝ) * liftedHaarProj hr O *
        (V : Matrix (Fin m) (Fin m) ℝ)ᵀ := by
  simp [liftedHaarProj, scaledHaarProj_mul_left, Matrix.transpose_mul, Matrix.mul_assoc]
@[simp] theorem transpose_unscaledLiftedHaarProj (hr : r ≤ m)
    (O : Matrix.orthogonalGroup (Fin m) ℝ) :
    (unscaledLiftedHaarProj hr O)ᵀ = unscaledLiftedHaarProj hr O := by
  simp [unscaledLiftedHaarProj, Matrix.transpose_mul]
/-- Entrywise symmetry of `unscaledLiftedHaarProj hr O`. -/
theorem unscaledLiftedHaarProj_symm (hr : r ≤ m) (O : Matrix.orthogonalGroup (Fin m) ℝ)
    (i j : Fin m) : unscaledLiftedHaarProj hr O i j = unscaledLiftedHaarProj hr O j i := by
  simpa using congrFun (congrFun (transpose_unscaledLiftedHaarProj hr O) j) i
@[simp] theorem transpose_liftedHaarProj (hr : r ≤ m) (O : Matrix.orthogonalGroup (Fin m) ℝ) :
    (liftedHaarProj hr O)ᵀ = liftedHaarProj hr O := by simp [liftedHaarProj, Matrix.transpose_mul]
@[simp] theorem unscaledLiftedHaarProj_mul_self (hr : r ≤ m)
    (O : Matrix.orthogonalGroup (Fin m) ℝ) :
    unscaledLiftedHaarProj hr O * unscaledLiftedHaarProj hr O = unscaledLiftedHaarProj hr O := by
  have h : unscaledLiftedHaarProj hr O * unscaledLiftedHaarProj hr O =
      Matrix.stiefelProj hr O * ((Matrix.stiefelProj hr O)ᵀ * Matrix.stiefelProj hr O) *
        (Matrix.stiefelProj hr O)ᵀ := by simp only [unscaledLiftedHaarProj, Matrix.mul_assoc]
  rw [h, Matrix.transpose_stiefelProj_mul_self, Matrix.mul_one, unscaledLiftedHaarProj]
/-- `liftedHaarProj hr O` satisfies $Q^2 = (m / r) Q$. -/
theorem liftedHaarProj_mul_self (hr : r ≤ m) (O : Matrix.orthogonalGroup (Fin m) ℝ) :
    liftedHaarProj hr O * liftedHaarProj hr O = ((m : ℝ) / (r : ℝ)) • liftedHaarProj hr O := by
  rw [liftedHaarProj_eq_smul_unscaledLiftedHaarProj, Matrix.smul_mul, Matrix.mul_smul,
    unscaledLiftedHaarProj_mul_self]
/-- Because $Q_0$ is symmetric and idempotent, $\sum_a (Q_0)_{i a}^2 = (Q_0)_{i i}$. -/
theorem sum_sq_unscaledLiftedHaarProj (hr : r ≤ m) (O : Matrix.orthogonalGroup (Fin m) ℝ)
    (i : Fin m) : ∑ a : Fin m, unscaledLiftedHaarProj hr O i a ^ 2 =
      unscaledLiftedHaarProj hr O i i := by
  have h := congrFun (congrFun (unscaledLiftedHaarProj_mul_self hr O) i) i
  rw [Matrix.mul_apply] at h; rw [← h]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [unscaledLiftedHaarProj_symm hr O a i, sq]
/-- The trace of `unscaledLiftedHaarProj hr O` equals $r$. -/
theorem trace_unscaledLiftedHaarProj (hr : r ≤ m) (O : Matrix.orthogonalGroup (Fin m) ℝ) :
    (unscaledLiftedHaarProj hr O).trace = (r : ℝ) := by
  rw [unscaledLiftedHaarProj, Matrix.trace_mul_comm, Matrix.transpose_stiefelProj_mul_self,
    Matrix.trace_one, Fintype.card_fin]
/-- The sum of diagonal entries of `unscaledLiftedHaarProj hr O` equals $r$. -/
theorem sum_diag_unscaledLiftedHaarProj (hr : r ≤ m) (O : Matrix.orthogonalGroup (Fin m) ℝ) :
    ∑ i : Fin m, unscaledLiftedHaarProj hr O i i = (r : ℝ) := trace_unscaledLiftedHaarProj hr O
/-- Conjugation invariance of expectations of functions of `unscaledLiftedHaarProj hr O`. -/
theorem integral_conj_unscaledLiftedHaarProj (hr : r ≤ m) (V : Matrix.orthogonalGroup (Fin m) ℝ)
    (F : Matrix (Fin m) (Fin m) ℝ → ℝ) :
    ∫ O, F ((V : Matrix (Fin m) (Fin m) ℝ) * unscaledLiftedHaarProj hr O *
        (V : Matrix (Fin m) (Fin m) ℝ)ᵀ) ∂Matrix.orthogonalHaarProb m =
      ∫ O, F (unscaledLiftedHaarProj hr O) ∂Matrix.orthogonalHaarProb m := by
  simp_rw [← unscaledLiftedHaarProj_mul_left hr V]
  exact (MeasureTheory.measurePreserving_mul_left (Matrix.orthogonalHaarProb m) V).integral_comp
    (Homeomorph.mulLeft V).measurableEmbedding (fun O ↦ F (unscaledLiftedHaarProj hr O))

/-- Sign function `diagSign k i` equal to `-1` at `i = k` and `1` elsewhere. -/
def diagSign (k i : Fin m) : ℝ := if i = k then -1 else 1
theorem diagSign_def (k i : Fin m) : diagSign k i = if i = k then -1 else 1 := (rfl)
private theorem update_one_eq_diagSign (k i : Fin m) :
    Function.update (1 : Fin m → ℝ) k (-1) i = diagSign k i := by
  by_cases h : i = k <;> simp [diagSign, h]
@[simp] theorem diagSign_self (k : Fin m) : diagSign k k = -1 := by simp [diagSign]
/-- For $i \ne k$, `diagSign k i` equals `1`. -/
theorem diagSign_of_ne {k i : Fin m} (h : i ≠ k) : diagSign k i = 1 := by simp [diagSign, h]
@[simp] theorem diagSign_mul_self (k i : Fin m) : diagSign k i * diagSign k i = 1 := by
  by_cases h : i = k <;> simp [diagSign, h]
/-- Conjugation by `orthogonalDiagonalReflection ℝ k` multiplies entry $(i, a)$ by `diagSign`. -/
theorem conj_orthogonalDiagonalReflection_apply (k : Fin m) (M : Matrix (Fin m) (Fin m) ℝ)
    (i a : Fin m) :
    ((TauCeti.orthogonalDiagonalReflection ℝ k : Matrix (Fin m) (Fin m) ℝ) * M *
        (TauCeti.orthogonalDiagonalReflection ℝ k : Matrix (Fin m) (Fin m) ℝ)ᵀ) i a =
      (diagSign k i * diagSign k a) * M i a := by
  simp [TauCeti.coe_orthogonalDiagonalReflection, Matrix.mul_apply, Matrix.diagonal_apply,
    update_one_eq_diagSign]; ring
/-- Conjugation by the permutation matrix of $\sigma \in S_m$ shifts entries by $\sigma$. -/
theorem conj_permMatrix_apply (σ : Equiv.Perm (Fin m)) (M : Matrix (Fin m) (Fin m) ℝ)
    (i a : Fin m) :
    (Equiv.Perm.permMatrix ℝ σ * M * (Equiv.Perm.permMatrix ℝ σ)ᵀ) i a = M (σ i) (σ a) := by
  simp [Matrix.mul_apply, PEquiv.toMatrix_apply, Equiv.symm_apply_eq]

/-- Off-diagonal entries of `unscaledLiftedHaarProj hr O` have expectation zero. -/
theorem integral_unscaledLiftedHaarProj_of_ne (hr : r ≤ m) {i a : Fin m} (hia : i ≠ a) :
    ∫ O, unscaledLiftedHaarProj hr O i a ∂Matrix.orthogonalHaarProb m = 0 := by
  have hinv := integral_conj_unscaledLiftedHaarProj hr
    (TauCeti.orthogonalDiagonalReflection ℝ i) (fun M ↦ M i a)
  have hpoint : ∀ O,
      ((TauCeti.orthogonalDiagonalReflection ℝ i : Matrix (Fin m) (Fin m) ℝ) *
          unscaledLiftedHaarProj hr O *
          (TauCeti.orthogonalDiagonalReflection ℝ i : Matrix (Fin m) (Fin m) ℝ)ᵀ) i a =
        -unscaledLiftedHaarProj hr O i a := fun O ↦ by
    rw [conj_orthogonalDiagonalReflection_apply, diagSign_self, diagSign_of_ne (Ne.symm hia)]; ring
  simp_rw [hpoint] at hinv; rw [integral_neg] at hinv; linarith
/-- Any two diagonal entries of `unscaledLiftedHaarProj hr O` have the same expectation. -/
theorem integral_unscaledLiftedHaarProj_diag_eq (hr : r ≤ m) (i j : Fin m) :
    ∫ O, unscaledLiftedHaarProj hr O i i ∂Matrix.orthogonalHaarProb m =
      ∫ O, unscaledLiftedHaarProj hr O j j ∂Matrix.orthogonalHaarProb m := by
  let V : Matrix.orthogonalGroup (Fin m) ℝ :=
    ⟨Equiv.Perm.permMatrix ℝ (Equiv.swap i j), Matrix.permMatrix_mem_orthogonalGroup ℝ _⟩
  have hinv := integral_conj_unscaledLiftedHaarProj hr V (fun M ↦ M i i)
  have hpoint : ∀ O,
      ((V : Matrix (Fin m) (Fin m) ℝ) * unscaledLiftedHaarProj hr O *
          (V : Matrix (Fin m) (Fin m) ℝ)ᵀ) i i = unscaledLiftedHaarProj hr O j j := fun O ↦ by
    change (Equiv.Perm.permMatrix ℝ (Equiv.swap i j) * unscaledLiftedHaarProj hr O *
      (Equiv.Perm.permMatrix ℝ (Equiv.swap i j))ᵀ) i i = _
    rw [conj_permMatrix_apply]; simp
  simp_rw [hpoint] at hinv; exact hinv.symm
/-- Every diagonal entry of `unscaledLiftedHaarProj hr O` has expectation $r / m$. -/
theorem integral_unscaledLiftedHaarProj_diag (hr : r ≤ m) (i : Fin m) :
    ∫ O, unscaledLiftedHaarProj hr O i i ∂Matrix.orthogonalHaarProb m = (r : ℝ) / (m : ℝ) := by
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (Fin.pos i))
  have hsum : ∑ j : Fin m,
      (∫ O, unscaledLiftedHaarProj hr O j j ∂Matrix.orthogonalHaarProb m) = (r : ℝ) := by
    rw [← integral_finsetSum Finset.univ (fun j _ ↦
      integrable_of_continuous_on_compact (by fun_prop))]
    simp_rw [sum_diag_unscaledLiftedHaarProj hr]; simp [Measure.real]
  have hconst : ∑ j : Fin m,
      (∫ O, unscaledLiftedHaarProj hr O j j ∂Matrix.orthogonalHaarProb m) =
      (m : ℝ) * ∫ O, unscaledLiftedHaarProj hr O i i ∂Matrix.orthogonalHaarProb m := by
    rw [Finset.sum_congr rfl fun j _ ↦ integral_unscaledLiftedHaarProj_diag_eq hr j i]; simp
  rw [hconst] at hsum; exact eq_div_of_mul_eq hm (by linarith)
/-- Entrywise expectation $\mathbb{E}[(Q_0)_{i a}] = (r / m) \delta_{i a}$. -/
theorem integral_unscaledLiftedHaarProj_apply (hr : r ≤ m) (i a : Fin m) :
    ∫ O, unscaledLiftedHaarProj hr O i a ∂Matrix.orthogonalHaarProb m =
      if i = a then (r : ℝ) / (m : ℝ) else 0 := by
  by_cases h : i = a
  · subst h; simp [integral_unscaledLiftedHaarProj_diag hr i]
  · simp [h, integral_unscaledLiftedHaarProj_of_ne hr h]
/-- For $0 < r \le m$, entry $(i, a)$ of `liftedHaarProj hr O` has expectation $\delta_{i a}$. -/
theorem integral_liftedHaarProj_apply (hr0 : 0 < r) (hr : r ≤ m) (i a : Fin m) :
    ∫ O, liftedHaarProj hr O i a ∂Matrix.orthogonalHaarProb m =
      (1 : Matrix (Fin m) (Fin m) ℝ) i a := by
  have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr0.ne'
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (lt_of_lt_of_le hr0 hr).ne'
  simp_rw [liftedHaarProj_eq_smul_unscaledLiftedHaarProj, Matrix.smul_apply, smul_eq_mul]
  rw [integral_const_mul, integral_unscaledLiftedHaarProj_apply hr i a]
  by_cases h : i = a
  · subst h; simp only [↓reduceIte, Matrix.one_apply_eq]; field_simp
  · simp [h, Matrix.one_apply_ne]
/-- For $0 < r \le m$, the lifted scaled Haar projector satisfies $\mathbb{E}[Q] = I_m$. -/
@[simp] theorem integral_liftedHaarProj (hr0 : 0 < r) (hr : r ≤ m) :
    ∫ O, liftedHaarProj hr O ∂Matrix.orthogonalHaarProb m = (1 : Matrix (Fin m) (Fin m) ℝ) := by
  ext i a
  rw [eval_integral_matrix (integrable_of_continuous_on_compact (by fun_prop)),
    integral_liftedHaarProj_apply hr0 hr i a]
/-- For $0 < r \le m$ and deterministic $A \in \mathbb{R}^{m \times n}$, $\mathbb{E}[Q A] = A$. -/
theorem integral_liftedHaarProj_mul {n : ℕ} (hr0 : 0 < r) (hr : r ≤ m)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    ∫ O, liftedHaarProj hr O * A ∂Matrix.orthogonalHaarProb m = A := by
  let L : Matrix (Fin m) (Fin m) ℝ →L[ℝ] Matrix (Fin m) (Fin n) ℝ :=
    { toFun := fun Q ↦ Q * A, map_add' := fun Q₁ Q₂ ↦ Matrix.add_mul Q₁ Q₂ A
      map_smul' := fun _ _ ↦ by simp [Matrix.smul_mul]
      cont := continuous_id.matrix_mul continuous_const }
  have hcomm : ∫ O, L (liftedHaarProj hr O) ∂Matrix.orthogonalHaarProb m =
      L (∫ O, liftedHaarProj hr O ∂Matrix.orthogonalHaarProb m) :=
    L.integral_comp_comm (integrable_of_continuous_on_compact (by fun_prop))
  simpa [L, integral_liftedHaarProj hr0 hr] using hcomm

/-! ### Projection Norm and Second-Moment Identities -/

/-- Left multiplication by `scaledHaarProj hr O` scales squared Frobenius norm by $m / r$. -/
theorem norm_sq_scaledHaarProj_mul {n : ℕ} (hr : r ≤ m) (O : Matrix.orthogonalGroup (Fin m) ℝ)
    (U : Matrix (Fin r) (Fin n) ℝ) :
    ‖scaledHaarProj hr O * U‖ ^ 2 = ((m : ℝ) / (r : ℝ)) * ‖U‖ ^ 2 := by
  rw [matrix_frobenius_norm_sq_eq_trace_transpose_mul,
    matrix_frobenius_norm_sq_eq_trace_transpose_mul]
  have hmul : (scaledHaarProj hr O * U)ᵀ * (scaledHaarProj hr O * U) =
      Uᵀ * ((scaledHaarProj hr O)ᵀ * scaledHaarProj hr O) * U := by
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [hmul, transpose_scaledHaarProj_mul_self]; simp
/-- Pointwise trace identity $\|P^\top Z\|_F^2 = \mathrm{tr}(Z^\top Q Z)$. -/
theorem norm_sq_transpose_scaledHaarProj_mul {n : ℕ} (hr : r ≤ m)
    (O : Matrix.orthogonalGroup (Fin m) ℝ) (Z : Matrix (Fin m) (Fin n) ℝ) :
    ‖(scaledHaarProj hr O)ᵀ * Z‖ ^ 2 = (Zᵀ * liftedHaarProj hr O * Z).trace := by
  rw [matrix_frobenius_norm_sq_eq_trace_transpose_mul]
  simp [liftedHaarProj, Matrix.transpose_mul, Matrix.mul_assoc]
/-- For $0 < r \le m$ and $Z \in \mathbb{R}^{m \times n}$, $\mathbb{E}[\|P^\top Z\|_F^2] =
\|Z\|_F^2$. -/
theorem integral_norm_sq_transpose_scaledHaarProj_mul {n : ℕ}
    (hr0 : 0 < r) (hr : r ≤ m) (Z : Matrix (Fin m) (Fin n) ℝ) :
    ∫ O, ‖(scaledHaarProj hr O)ᵀ * Z‖ ^ 2 ∂Matrix.orthogonalHaarProb m = ‖Z‖ ^ 2 := by
  let L : Matrix (Fin m) (Fin m) ℝ →L[ℝ] ℝ :=
    { toFun := fun Q ↦ (Zᵀ * Q * Z).trace
      map_add' := fun _ _ ↦ by simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun _ _ ↦ by simp [Matrix.mul_smul, Matrix.smul_mul]
      cont := by simp only [Matrix.trace, Matrix.diag_apply]; fun_prop }
  have hL : ∀ O, ‖(scaledHaarProj hr O)ᵀ * Z‖ ^ 2 = L (liftedHaarProj hr O) :=
    fun O ↦ norm_sq_transpose_scaledHaarProj_mul hr O Z
  simp_rw [hL]
  have hcomm : ∫ O, L (liftedHaarProj hr O) ∂Matrix.orthogonalHaarProb m =
      L (∫ O, liftedHaarProj hr O ∂Matrix.orthogonalHaarProb m) :=
    L.integral_comp_comm (integrable_of_continuous_on_compact (by fun_prop))
  rw [hcomm, integral_liftedHaarProj hr0 hr]
  simp [L, matrix_frobenius_norm_sq_eq_trace_transpose_mul]
/-- Pointwise expansion of $\|(Q - I) G\|_F^2$ in terms of $\|P^\top G\|_F^2$ and $\|G\|_F^2$. -/
theorem norm_sq_liftedHaarProj_sub_one_mul {n : ℕ} (hr : r ≤ m)
    (O : Matrix.orthogonalGroup (Fin m) ℝ) (G : Matrix (Fin m) (Fin n) ℝ) :
    ‖(liftedHaarProj hr O - 1) * G‖ ^ 2 =
      ((m : ℝ) / (r : ℝ) - 2) * ‖(scaledHaarProj hr O)ᵀ * G‖ ^ 2 + ‖G‖ ^ 2 := by
  rw [matrix_frobenius_norm_sq_eq_trace_transpose_mul, norm_sq_transpose_scaledHaarProj_mul hr O G,
    matrix_frobenius_norm_sq_eq_trace_transpose_mul]
  have hQ : (liftedHaarProj hr O - 1)ᵀ * (liftedHaarProj hr O - 1) =
      ((m : ℝ) / (r : ℝ) - 2) • liftedHaarProj hr O + 1 := by
    rw [Matrix.transpose_sub, transpose_liftedHaarProj, Matrix.transpose_one, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, liftedHaarProj_mul_self,
      sub_smul]
    ext i j; simp; ring
  have hmul : ((liftedHaarProj hr O - 1) * G)ᵀ * ((liftedHaarProj hr O - 1) * G) =
      Gᵀ * ((liftedHaarProj hr O - 1)ᵀ * (liftedHaarProj hr O - 1)) * G := by
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [hmul, hQ, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
/-- For $0 < r \le m$ and $G \in \mathbb{R}^{m \times n}$, $\mathbb{E}[\|(Q - I_m) G\|_F^2] =
(m / r - 1) \|G\|_F^2$. -/
theorem integral_norm_sq_liftedHaarProj_sub_one_mul {n : ℕ}
    (hr0 : 0 < r) (hr : r ≤ m) (G : Matrix (Fin m) (Fin n) ℝ) :
    ∫ O, ‖(liftedHaarProj hr O - 1) * G‖ ^ 2 ∂Matrix.orthogonalHaarProb m =
      ((m : ℝ) / (r : ℝ) - 1) * ‖G‖ ^ 2 := by
  simp_rw [norm_sq_liftedHaarProj_sub_one_mul hr _ G]
  rw [integral_add ((integrable_of_continuous_on_compact (by fun_prop)).const_mul _)
      (integrable_const _), integral_const_mul,
    integral_norm_sq_transpose_scaledHaarProj_mul hr0 hr G, integral_const]
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]; ring
end SingleLayerProjector

/-- Multilayer lifting bound $\|\boldsymbol{P}\boldsymbol{U}\|^2 \le \omega_P
\|\boldsymbol{U}\|^2$. -/
theorem norm_sq_projLift_scaledHaarProj_le {L : ℕ} {m r n : Fin L → ℕ} (hr : ∀ ℓ, r ℓ ≤ m ℓ)
    (O : ∀ ℓ : Fin L, Matrix.orthogonalGroup (Fin (m ℓ)) ℝ) (U : MatrixBlockSpace r n) :
    ‖projLift (fun ℓ ↦ scaledHaarProj (hr ℓ) (O ℓ)) U‖ ^ 2 ≤ projRatio m r * ‖U‖ ^ 2 := by
  rw [matrixBlockSpace_norm_sq, matrixBlockSpace_norm_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun ℓ _ ↦ ?_
  rw [projLift_apply, norm_sq_scaledHaarProj_mul]
  exact mul_le_mul_of_nonneg_right (div_le_projRatio m r ℓ) (sq_nonneg _)

/-! ### Lemma 2(iii) (`\label{lem:projection_moments_matrix}(iii)`): Cross-Layer Independence -/

/-- Entrywise cross-layer expectation $\mathbb{E}[(Q_1 A Q_2)_{i j}] = A_{i j}$ for independent
scaled Haar projectors with $0 < r_1 \le m_1$ and $0 < r_2 \le m_2$. -/
theorem integral_prod_liftedHaarProj_mul_liftedHaarProj_apply
    {m₁ r₁ m₂ r₂ : ℕ} (hr₁0 : 0 < r₁) (hr₁ : r₁ ≤ m₁) (hr₂0 : 0 < r₂) (hr₂ : r₂ ≤ m₂)
    (A : Matrix (Fin m₁) (Fin m₂) ℝ) (i : Fin m₁) (j : Fin m₂) :
    ∫ p : Matrix.orthogonalGroup (Fin m₁) ℝ × Matrix.orthogonalGroup (Fin m₂) ℝ,
      (liftedHaarProj hr₁ p.1 * A * liftedHaarProj hr₂ p.2) i j
      ∂((Matrix.orthogonalHaarProb m₁).prod (Matrix.orthogonalHaarProb m₂)) = A i j := by
  have hexpand : ∀ p : Matrix.orthogonalGroup (Fin m₁) ℝ × Matrix.orthogonalGroup (Fin m₂) ℝ,
      (liftedHaarProj hr₁ p.1 * A * liftedHaarProj hr₂ p.2) i j =
        ∑ a : Fin m₁, ∑ b : Fin m₂,
          liftedHaarProj hr₁ p.1 i a * (A a b * liftedHaarProj hr₂ p.2 b j) := fun p ↦ by
    rw [Matrix.mul_apply]; simp_rw [Matrix.mul_apply, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  simp_rw [hexpand]
  rw [integral_finsetSum Finset.univ (fun a _ ↦ integrable_of_continuous_on_compact (by fun_prop))]
  have hterm : ∀ a : Fin m₁,
      ∫ p : Matrix.orthogonalGroup (Fin m₁) ℝ × Matrix.orthogonalGroup (Fin m₂) ℝ,
        (∑ b : Fin m₂, liftedHaarProj hr₁ p.1 i a * (A a b * liftedHaarProj hr₂ p.2 b j))
        ∂((Matrix.orthogonalHaarProb m₁).prod (Matrix.orthogonalHaarProb m₂)) =
      (1 : Matrix (Fin m₁) (Fin m₁) ℝ) i a * A a j := fun a ↦ by
    rw [integral_finsetSum Finset.univ (fun b _ ↦
      integrable_of_continuous_on_compact (by fun_prop))]
    have hterm₂ : ∀ b : Fin m₂,
        ∫ p : Matrix.orthogonalGroup (Fin m₁) ℝ × Matrix.orthogonalGroup (Fin m₂) ℝ,
          liftedHaarProj hr₁ p.1 i a * (A a b * liftedHaarProj hr₂ p.2 b j)
          ∂((Matrix.orthogonalHaarProb m₁).prod (Matrix.orthogonalHaarProb m₂)) =
        (1 : Matrix (Fin m₁) (Fin m₁) ℝ) i a *
          (A a b * (1 : Matrix (Fin m₂) (Fin m₂) ℝ) b j) := fun b ↦ by
      rw [integral_prod_mul (f := fun O₁ ↦ liftedHaarProj hr₁ O₁ i a)
          (g := fun O₂ ↦ A a b * liftedHaarProj hr₂ O₂ b j),
        integral_liftedHaarProj_apply hr₁0 hr₁ i a, integral_const_mul,
        integral_liftedHaarProj_apply hr₂0 hr₂ b j]
    simp_rw [hterm₂, Matrix.one_apply]; simp
  simp_rw [hterm, Matrix.one_apply]; simp
/-- Matrix cross-layer expectation $\mathbb{E}[Q_1 A Q_2] = A$ for independent scaled Haar
projectors with $0 < r_1 \le m_1$ and $0 < r_2 \le m_2$. -/
theorem integral_prod_liftedHaarProj_mul_liftedHaarProj
    {m₁ r₁ m₂ r₂ : ℕ} (hr₁0 : 0 < r₁) (hr₁ : r₁ ≤ m₁) (hr₂0 : 0 < r₂) (hr₂ : r₂ ≤ m₂)
    (A : Matrix (Fin m₁) (Fin m₂) ℝ) :
    ∫ p : Matrix.orthogonalGroup (Fin m₁) ℝ × Matrix.orthogonalGroup (Fin m₂) ℝ,
      liftedHaarProj hr₁ p.1 * A * liftedHaarProj hr₂ p.2
      ∂((Matrix.orthogonalHaarProb m₁).prod (Matrix.orthogonalHaarProb m₂)) = A := by
  ext i j
  rw [eval_integral_matrix (integrable_of_continuous_on_compact (by fun_prop)),
    integral_prod_liftedHaarProj_mul_liftedHaarProj_apply hr₁0 hr₁ hr₂0 hr₂ A i j]

/-! ### Multilayer Independent Haar Measure -/

section MultilayerHaar
variable {L : ℕ} {m r n : Fin L → ℕ}

/-- The independent product Haar probability measure on $\prod_{\ell=1}^L O(m_\ell)$. -/
@[expose] def haarLayerMeasure (m : Fin L → ℕ) :
    Measure (∀ ℓ : Fin L, Matrix.orthogonalGroup (Fin (m ℓ)) ℝ) :=
  Measure.pi (fun ℓ ↦ Matrix.orthogonalHaarProb (m ℓ))
theorem haarLayerMeasure_def (m : Fin L → ℕ) :
    haarLayerMeasure m = Measure.pi (fun ℓ ↦ Matrix.orthogonalHaarProb (m ℓ)) := (rfl)
/-- `haarLayerMeasure m` is a probability measure on $\prod_{\ell=1}^L O(m_\ell)$. -/
instance instIsProbabilityMeasureHaarLayerMeasure (m : Fin L → ℕ) :
    IsProbabilityMeasure (haarLayerMeasure m) := Measure.pi.instIsProbabilityMeasure _

/-- Multilayer family of scaled Haar subspace projectors induced by $O \in \prod_\ell O(m_\ell)$. -/
@[expose] def scaledHaarLayerProj (hr : ∀ ℓ, r ℓ ≤ m ℓ)
    (O : ∀ ℓ, Matrix.orthogonalGroup (Fin (m ℓ)) ℝ) : LayerProjector m r :=
  fun ℓ ↦ scaledHaarProj (hr ℓ) (O ℓ)
theorem scaledHaarLayerProj_def (hr : ∀ ℓ, r ℓ ≤ m ℓ)
    (O : ∀ ℓ, Matrix.orthogonalGroup (Fin (m ℓ)) ℝ) :
    scaledHaarLayerProj hr O = fun ℓ ↦ scaledHaarProj (hr ℓ) (O ℓ) := (rfl)
@[simp, grind =] theorem scaledHaarLayerProj_apply (hr : ∀ ℓ, r ℓ ≤ m ℓ)
    (O : ∀ ℓ, Matrix.orthogonalGroup (Fin (m ℓ)) ℝ) (ℓ : Fin L) :
    scaledHaarLayerProj hr O ℓ = scaledHaarProj (hr ℓ) (O ℓ) := (rfl)
@[fun_prop] theorem continuous_scaledHaarLayerProj (hr : ∀ ℓ, r ℓ ≤ m ℓ) :
    Continuous (scaledHaarLayerProj hr) :=
  continuous_pi fun ℓ ↦ (continuous_scaledHaarProj (hr ℓ)).comp (continuous_apply ℓ)

/-- Coordinate evaluation at layer $\ell$ preserves the Haar probability measure. -/
theorem measurePreserving_eval_haarLayerMeasure (m : Fin L → ℕ) (ℓ : Fin L) :
    MeasurePreserving (Function.eval ℓ) (haarLayerMeasure m) (Matrix.orthogonalHaarProb (m ℓ)) :=
  MeasureTheory.measurePreserving_eval _ ℓ
/-- Pair coordinate evaluation at distinct layers $\ell \ne t$ pushes `haarLayerMeasure m` forward
to the product Haar measure on $O(m_\ell) \times O(m_t)$. -/
theorem measurePreserving_pair_haarLayerMeasure (m : Fin L → ℕ) {ℓ t : Fin L} (hne : ℓ ≠ t) :
    MeasurePreserving (fun O : ∀ i : Fin L, Matrix.orthogonalGroup (Fin (m i)) ℝ ↦ (O ℓ, O t))
      (haarLayerMeasure m)
      ((Matrix.orthogonalHaarProb (m ℓ)).prod (Matrix.orthogonalHaarProb (m t))) := by
  have h1 := MeasureTheory.measurePreserving_piEquivPiSubtypeProd
    (fun i : Fin L ↦ Matrix.orthogonalHaarProb (m i)) (fun i ↦ i = ℓ)
  have h2a := @MeasureTheory.measurePreserving_eval {i : Fin L // i = ℓ}
    (fun i ↦ Matrix.orthogonalGroup (Fin (m i)) ℝ) (Subtype.fintype (fun i : Fin L ↦ i = ℓ)) _
    (fun i ↦ Matrix.orthogonalHaarProb (m i)) _ ⟨ℓ, rfl⟩
  have h2b := MeasureTheory.measurePreserving_eval
    (μ := fun i : {i : Fin L // i ≠ ℓ} ↦ Matrix.orthogonalHaarProb (m i)) ⟨t, hne.symm⟩
  exact (h2a.prod h2b).comp h1
/-- Integrating a continuous function of $O_\ell$ reduces to the marginal Haar measure. -/
theorem integral_haarLayerMeasure_eval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ℓ : Fin L) {F : Matrix.orthogonalGroup (Fin (m ℓ)) ℝ → E} (hF : Continuous F) :
    ∫ O, F (O ℓ) ∂haarLayerMeasure m = ∫ O_ℓ, F O_ℓ ∂Matrix.orthogonalHaarProb (m ℓ) := by
  have hmp := measurePreserving_eval_haarLayerMeasure m ℓ
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable]
  rw [hmp.map_eq]; exact hF.aestronglyMeasurable
/-- Integrating a continuous function of $(O_\ell, O_t)$ ($\ell \ne t$) reduces to the product Haar
measure on $O(m_\ell) \times O(m_t)$. -/
theorem integral_haarLayerMeasure_pair {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ℓ t : Fin L} (hne : ℓ ≠ t)
    {F : Matrix.orthogonalGroup (Fin (m ℓ)) ℝ × Matrix.orthogonalGroup (Fin (m t)) ℝ → E}
    (hF : Continuous F) :
    ∫ O, F (O ℓ, O t) ∂haarLayerMeasure m =
      ∫ p, F p ∂((Matrix.orthogonalHaarProb (m ℓ)).prod (Matrix.orthogonalHaarProb (m t))) := by
  have hmp := measurePreserving_pair_haarLayerMeasure m hne
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable]
  rw [hmp.map_eq]; exact hF.aestronglyMeasurable
/-- Multilayer first-order unbiasedness: $\mathbb{E}[\boldsymbol{Q}\boldsymbol{U}] =
\boldsymbol{U}$ when $0 < r_\ell \le m_\ell$ across all layers. -/
theorem integral_haarLayerMeasure_projLiftedOp (hr0 : ∀ ℓ, 0 < r ℓ) (hr : ∀ ℓ, r ℓ ≤ m ℓ)
    (U : MatrixBlockSpace m n) :
    ∫ O, projLiftedOp (scaledHaarLayerProj hr O) U ∂haarLayerMeasure m = U := by
  have hcont : Continuous (fun O ↦ projLiftedOp (scaledHaarLayerProj hr O) U) :=
    (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun ℓ ↦
      (((continuous_scaledHaarProj (hr ℓ)).comp (continuous_apply ℓ)).matrix_mul
        ((continuous_scaledHaarProj (hr ℓ)).comp (continuous_apply ℓ)).matrix_transpose).matrix_mul
        continuous_const
  have hint := integrable_of_continuous_on_compact (μ := haarLayerMeasure m) hcont
  apply PiLp.ext; intro ℓ
  calc
    (∫ O, projLiftedOp (scaledHaarLayerProj hr O) U ∂haarLayerMeasure m) ℓ =
        blockExtract ℓ (∫ O, projLiftedOp (scaledHaarLayerProj hr O) U ∂haarLayerMeasure m) := rfl
    _ = ∫ O, blockExtract ℓ (projLiftedOp (scaledHaarLayerProj hr O) U) ∂haarLayerMeasure m :=
        ((blockExtract ℓ).integral_comp_comm hint).symm
    _ = ∫ O, liftedHaarProj (hr ℓ) (O ℓ) * U ℓ ∂haarLayerMeasure m := by
        simp only [blockExtract_apply, projLiftedOp_apply, scaledHaarLayerProj_apply,
          ← liftedHaarProj_def]
    _ = U ℓ := by
        rw [integral_haarLayerMeasure_eval ℓ (F := fun O_ℓ ↦ liftedHaarProj (hr ℓ) O_ℓ * U ℓ)
          (by fun_prop), integral_liftedHaarProj_mul (hr0 ℓ) (hr ℓ)]
/-- Multilayer compression norm expectation $\mathbb{E}[\|\boldsymbol{P}^\top \boldsymbol{Z}\|^2] =
\|\boldsymbol{Z}\|^2$ for $0 < r_\ell \le m_\ell$. -/
theorem integral_haarLayerMeasure_norm_projCompress_sq (hr0 : ∀ ℓ, 0 < r ℓ) (hr : ∀ ℓ, r ℓ ≤ m ℓ)
    (Z : MatrixBlockSpace m n) :
    ∫ O, ‖projCompress (scaledHaarLayerProj hr O) Z‖ ^ 2 ∂haarLayerMeasure m = ‖Z‖ ^ 2 := by
  simp_rw [matrixBlockSpace_norm_sq, projCompress_apply, scaledHaarLayerProj_apply]
  rw [integral_finsetSum Finset.univ (fun ℓ _ ↦ integrable_of_continuous_on_compact (by fun_prop))]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [integral_haarLayerMeasure_eval ℓ (F := fun O_ℓ ↦ ‖(scaledHaarProj (hr ℓ) O_ℓ)ᵀ * Z ℓ‖ ^ 2)
    (by fun_prop), integral_norm_sq_transpose_scaledHaarProj_mul (hr0 ℓ) (hr ℓ) (Z ℓ)]
/-- Multilayer lifted-projection residual bound $\mathbb{E}[\|(\boldsymbol{Q} -
I)\boldsymbol{G}\|^2] \le (\omega_P - 1) \|\boldsymbol{G}\|^2$ for $0 < r_\ell \le m_\ell$. -/
theorem integral_haarLayerMeasure_norm_projLiftedOp_sub_sq_le (hr0 : ∀ ℓ, 0 < r ℓ)
    (hr : ∀ ℓ, r ℓ ≤ m ℓ) (G : MatrixBlockSpace m n) :
    ∫ O, ‖projLiftedOp (scaledHaarLayerProj hr O) G - G‖ ^ 2 ∂haarLayerMeasure m ≤
      (projRatio m r - 1) * ‖G‖ ^ 2 := by
  have hpt : ∀ O, ‖projLiftedOp (scaledHaarLayerProj hr O) G - G‖ ^ 2 =
      ∑ ℓ : Fin L, ‖(liftedHaarProj (hr ℓ) (O ℓ) - 1) * G ℓ‖ ^ 2 := fun O ↦ by
    rw [matrixBlockSpace_norm_sq]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    congr 2
    simp [projLiftedOp_apply, scaledHaarLayerProj_apply, ← liftedHaarProj_def, Matrix.sub_mul]
  simp_rw [hpt]
  rw [integral_finsetSum Finset.univ (fun ℓ _ ↦ integrable_of_continuous_on_compact (by fun_prop)),
    matrixBlockSpace_norm_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun ℓ _ ↦ ?_
  rw [integral_haarLayerMeasure_eval ℓ
    (F := fun O_ℓ ↦ ‖(liftedHaarProj (hr ℓ) O_ℓ - 1) * G ℓ‖ ^ 2) (by fun_prop),
    integral_norm_sq_liftedHaarProj_sub_one_mul (hr0 ℓ) (hr ℓ) (G ℓ)]
  exact mul_le_mul_of_nonneg_right (sub_le_sub_right (div_le_projRatio m r ℓ) 1) (sq_nonneg _)
/-- Multilayer off-diagonal cross-layer expectation $\mathbb{E}[Q_\ell A Q_t] = A$ for $\ell \ne t$
and $0 < r_i \le m_i$. -/
theorem integral_haarLayerMeasure_offDiag_mul (hr0 : ∀ i, 0 < r i) (hr : ∀ i, r i ≤ m i)
    {ℓ t : Fin L} (hne : ℓ ≠ t) (A : Matrix (Fin (m ℓ)) (Fin (m t)) ℝ) :
    ∫ O, liftedHaarProj (hr ℓ) (O ℓ) * A * liftedHaarProj (hr t) (O t) ∂haarLayerMeasure m = A := by
  rw [integral_haarLayerMeasure_pair (E := Matrix (Fin (m ℓ)) (Fin (m t)) ℝ) hne
    (F := fun p ↦ liftedHaarProj (hr ℓ) p.1 * A * liftedHaarProj (hr t) p.2) (by fun_prop)]
  exact integral_prod_liftedHaarProj_mul_liftedHaarProj (hr0 ℓ) (hr ℓ) (hr0 t) (hr t) A
end MultilayerHaar

/-! ### Lemma 2(iv) (`\label{lem:projection_moments_matrix}(iv)`): Projected Derivative Pullbacks -/

/-- Partial gradient $\nabla_x \varphi(x, y)$ with respect to the first variable $x$. -/
@[expose] def gradX {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    (φ : X → Y → ℝ) (x : X) (y : Y) : X := gradient (fun x' ↦ φ x' y) x
theorem gradX_def {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    (φ : X → Y → ℝ) (x : X) (y : Y) : gradX φ x y = gradient (fun x' ↦ φ x' y) x := (rfl)
/-- Partial gradient $\nabla_y \varphi(x, y)$ with respect to the second variable $y$. -/
@[expose] def gradY {X Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (φ : X → Y → ℝ) (x : X) (y : Y) : Y := gradient (fun y' ↦ φ x y') y
theorem gradY_def {X Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (φ : X → Y → ℝ) (x : X) (y : Y) : gradY φ x y = gradient (fun y' ↦ φ x y') y := (rfl)
/-- Partial second-order Hessian operator $\mathcal{H}(x, y) := \nabla^2_{y y} \varphi(x, y)$. -/
@[expose] def hessYY {X Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (φ : X → Y → ℝ) (x : X) (y : Y) : Y →L[ℝ] Y := fderiv ℝ (fun y' ↦ gradY φ x y') y
theorem hessYY_def {X Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (φ : X → Y → ℝ) (x : X) (y : Y) : hessYY φ x y = fderiv ℝ (fun y' ↦ gradY φ x y') y := (rfl)
/-- Mixed second-order Jacobian operator $\mathcal{J}(x, y) := \nabla^2_{x y} \varphi(x, y)$. -/
@[expose] def jacXY {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (φ : X → Y → ℝ) (x : X) (y : Y) : Y →L[ℝ] X :=
  fderiv ℝ (fun y' ↦ gradX φ x y') y
theorem jacXY_def {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (φ : X → Y → ℝ) (x : X) (y : Y) :
    jacXY φ x y = fderiv ℝ (fun y' ↦ gradX φ x y') y := (rfl)

section ProjectedDerivatives
variable {L : ℕ} {m r n : Fin L → ℕ}

/-- Local subspace-projected objective $\varphi(x, \boldsymbol{Y}^k + \boldsymbol{P}^k
\boldsymbol{B})$. -/
@[expose] def projectedObj {X : Type*} (φ : X → MatrixBlockSpace m n → ℝ)
    (Y_k : MatrixBlockSpace m n) (P_k : LayerProjector m r) (x : X) (B : MatrixBlockSpace r n) :
    ℝ := φ x (Y_k + projLift P_k B)
@[simp, grind =] theorem projectedObj_apply {X : Type*} (φ : X → MatrixBlockSpace m n → ℝ)
    (Y_k : MatrixBlockSpace m n) (P_k : LayerProjector m r) (x : X) (B : MatrixBlockSpace r n) :
    projectedObj φ Y_k P_k x B = φ x (Y_k + projLift P_k B) := (rfl)
@[simp] theorem gradX_projectedObj {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    (φ : X → MatrixBlockSpace m n → ℝ) (Y_k : MatrixBlockSpace m n) (P_k : LayerProjector m r)
    (x : X) (B : MatrixBlockSpace r n) :
    gradX (projectedObj φ Y_k P_k) x B = gradX φ x (Y_k + projLift P_k B) := (rfl)
/-- At $\boldsymbol{B} = 0$, $\nabla_x \tilde{\varphi}_k(x, 0) = \nabla_x \varphi(x,
\boldsymbol{Y}^k)$. -/
theorem gradX_projectedObj_zero {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    (φ : X → MatrixBlockSpace m n → ℝ) (Y_k : MatrixBlockSpace m n) (P_k : LayerProjector m r)
    (x : X) : gradX (projectedObj φ Y_k P_k) x 0 = gradX φ x Y_k := by simp [gradX_projectedObj]
/-- Pullback of the lower-variable gradient of `projectedObj` at arbitrary $\boldsymbol{B}$. -/
theorem gradY_projectedObj {X : Type*} (φ : X → MatrixBlockSpace m n → ℝ)
    (Y_k : MatrixBlockSpace m n) (P_k : LayerProjector m r) (x : X) (B : MatrixBlockSpace r n)
    (hφ : DifferentiableAt ℝ (fun Y' ↦ φ x Y') (Y_k + projLift P_k B)) :
    gradY (projectedObj φ Y_k P_k) x B = projCompress P_k (gradY φ x (Y_k + projLift P_k B)) := by
  have hΨ : HasFDerivAt (fun y' : MatrixBlockSpace r n ↦ Y_k + projLift P_k y')
      (projLift P_k) B := ((projLift P_k).hasFDerivAt (x := B)).const_add Y_k
  have hcomp := hφ.hasGradientAt.hasFDerivAt.comp B hΨ
  have hdual : (toDual ℝ (MatrixBlockSpace m n)
        (gradY φ x (Y_k + projLift P_k B))).comp (projLift P_k) =
      toDual ℝ (MatrixBlockSpace r n) (projCompress P_k (gradY φ x (Y_k + projLift P_k B))) := by
    ext W; exact inner_projLift_right P_k (gradY φ x (Y_k + projLift P_k B)) W
  exact (hasGradientAt_iff_hasFDerivAt.mpr (hdual ▸ hcomp)).gradient
/-- Pullback of the lower-variable gradient of `projectedObj` at $\boldsymbol{B} = 0$. -/
theorem gradY_projectedObj_zero {X : Type*} (φ : X → MatrixBlockSpace m n → ℝ)
    (Y_k : MatrixBlockSpace m n) (P_k : LayerProjector m r) (x : X)
    (hφ : DifferentiableAt ℝ (fun Y' ↦ φ x Y') Y_k) :
    gradY (projectedObj φ Y_k P_k) x 0 = projCompress P_k (gradY φ x Y_k) := by
  have h0 : Y_k + projLift P_k 0 = Y_k := by simp
  simpa [h0] using gradY_projectedObj φ Y_k P_k x 0 (by simpa [h0] using hφ)
/-- Pullback of the projected lower-level Hessian operator at $\boldsymbol{B} = 0$. -/
theorem hessYY_projectedObj_zero {X : Type*} (g : X → MatrixBlockSpace m n → ℝ)
    (Y_k : MatrixBlockSpace m n) (P_k : LayerProjector m r) (x : X)
    (hg₁ : ∀ Y', DifferentiableAt ℝ (fun Y'' ↦ g x Y'') Y')
    (hg₂ : DifferentiableAt ℝ (fun Y' ↦ gradY g x Y') Y_k) :
    hessYY (projectedObj g Y_k P_k) x 0 =
      (projCompress P_k).comp ((hessYY g x Y_k).comp (projLift P_k)) := by
  have hfun : (fun B' : MatrixBlockSpace r n ↦ gradY (projectedObj g Y_k P_k) x B') =
      fun B' ↦ projCompress P_k (gradY g x (Y_k + projLift P_k B')) :=
    funext fun B' ↦ gradY_projectedObj g Y_k P_k x B' (hg₁ _)
  rw [hessYY_def, hfun]
  have hΨ : HasFDerivAt (fun B' : MatrixBlockSpace r n ↦ Y_k + projLift P_k B')
      (projLift P_k) 0 := ((projLift P_k).hasFDerivAt (x := (0 : MatrixBlockSpace r n))).const_add _
  have hY0 : Y_k + projLift P_k 0 = Y_k := by simp
  have hg₂' : HasFDerivAt (fun Y' ↦ gradY g x Y') (hessYY g x Y_k) (Y_k + projLift P_k 0) := by
    rw [hY0]; exact hg₂.hasFDerivAt
  exact ((projCompress P_k).hasFDerivAt.comp 0 (hg₂'.comp 0 hΨ)).fderiv
/-- Action of the projected lower-level Hessian operator at $\boldsymbol{B} = 0$. -/
theorem hessYY_projectedObj_zero_apply {X : Type*} (g : X → MatrixBlockSpace m n → ℝ)
    (Y_k : MatrixBlockSpace m n) (P_k : LayerProjector m r) (x : X)
    (hg₁ : ∀ Y', DifferentiableAt ℝ (fun Y'' ↦ g x Y'') Y')
    (hg₂ : DifferentiableAt ℝ (fun Y' ↦ gradY g x Y') Y_k) (W : MatrixBlockSpace r n) :
    hessYY (projectedObj g Y_k P_k) x 0 W =
      projCompress P_k (hessYY g x Y_k (projLift P_k W)) := by
  rw [hessYY_projectedObj_zero g Y_k P_k x hg₁ hg₂]; rfl
/-- Pullback of the projected mixed-Jacobian operator at $\boldsymbol{B} = 0$. -/
theorem jacXY_projectedObj_zero {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    (g : X → MatrixBlockSpace m n → ℝ) (Y_k : MatrixBlockSpace m n) (P_k : LayerProjector m r)
    (x : X) (hg : DifferentiableAt ℝ (fun Y' ↦ gradX g x Y') Y_k) :
    jacXY (projectedObj g Y_k P_k) x 0 = (jacXY g x Y_k).comp (projLift P_k) := by
  rw [jacXY_def]
  have hΨ : HasFDerivAt (fun B' : MatrixBlockSpace r n ↦ Y_k + projLift P_k B')
      (projLift P_k) 0 := ((projLift P_k).hasFDerivAt (x := (0 : MatrixBlockSpace r n))).const_add _
  have hY0 : Y_k + projLift P_k 0 = Y_k := by simp
  have hg' : HasFDerivAt (fun Y' ↦ gradX g x Y') (jacXY g x Y_k) (Y_k + projLift P_k 0) := by
    rw [hY0]; exact hg.hasFDerivAt
  exact (hg'.comp 0 hΨ).fderiv
/-- Action of the projected mixed-Jacobian operator at $\boldsymbol{B} = 0$. -/
theorem jacXY_projectedObj_zero_apply {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    (g : X → MatrixBlockSpace m n → ℝ) (Y_k : MatrixBlockSpace m n) (P_k : LayerProjector m r)
    (x : X) (hg : DifferentiableAt ℝ (fun Y' ↦ gradX g x Y') Y_k) (W : MatrixBlockSpace r n) :
    jacXY (projectedObj g Y_k P_k) x 0 W = jacXY g x Y_k (projLift P_k W) := by
  rw [jacXY_projectedObj_zero g Y_k P_k x hg]; rfl
end ProjectedDerivatives

end Papers.arxiv_2605_10288
