module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noel Thomas, "No Subspace to Track:
   Non-Identifiability and Optimizer State in Low-Rank Training", arXiv:2607.05872 (v2),
   https://arxiv.org/abs/2607.05872. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.GrassmannMultiplier
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Subspace Rotation Geometry, Timescales, and Energy Capture

Low-rank subspace geometry, EMA relaxation timescales, sign-corrected chordal distance, Procrustes
and sign-alignment identities, gapless singular-subspace non-identifiability, subspace overlap,
reproducible rank, and gradient energy capture from Noel Thomas, *No Subspace to Track:
Non-Identifiability and Optimizer State in Low-Rank Training* (`arXiv:2607.05872v2`).

## Main declarations
- `Papers.«arxiv-2607.05872».gaLoreProjectedGrad`, `Papers.«arxiv-2607.05872».adamClock`
- `Papers.«arxiv-2607.05872».crossGram`, `Papers.«arxiv-2607.05872».chordalDistance`,
  `Papers.«arxiv-2607.05872».signDiag`, `Papers.«arxiv-2607.05872».impliedMeanAngle`
- `Papers.«arxiv-2607.05872».subspaceOverlap`, `Papers.«arxiv-2607.05872».reproducibleRank`,
  `Papers.«arxiv-2607.05872».energyCapture`

## Source correspondence
- `sections/setup.tex`: `\label{sec:setup}`, `\label{eq:clocks}`, `\label{eq:deltaU}`,
  `\label{eq:gamma}`.
- `sections/noident.tex`: `\label{sec:noident:gap}`.
- `sections/appendix.tex`: `\label{app:deltau}`, `\label{app:deltau_scaling}`, `\label{app:probes}`.
-/

public section

open Matrix InnerProductSpace Module
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

namespace Papers.arxiv_2607_05872

section SubspaceGeometry
variable {m n r : ℕ}

/-! ### GaLore gradient projection and Adam relaxation clocks -/

/-- Projected gradient `Uᵀ * G` inside a low-rank basis `U : Matrix (Fin m) (Fin r) ℝ`. -/
def gaLoreProjectedGrad (U : Matrix (Fin m) (Fin r) ℝ) (G : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin r) (Fin n) ℝ := Uᵀ * G
lemma gaLoreProjectedGrad_def (U : Matrix (Fin m) (Fin r) ℝ) (G : Matrix (Fin m) (Fin n) ℝ) :
    gaLoreProjectedGrad U G = Uᵀ * G := by unfold gaLoreProjectedGrad; rfl
@[simp] lemma gaLoreProjectedGrad_apply (U : Matrix (Fin m) (Fin r) ℝ)
    (G : Matrix (Fin m) (Fin n) ℝ) (i : Fin r) (j : Fin n) :
    gaLoreProjectedGrad U G i j = ∑ k : Fin m, U k i * G k j := by
  simp [gaLoreProjectedGrad_def, Matrix.mul_apply]

/-- Relaxation timescale `τ = 1 / (1 - β)` of an exponential moving average with decay `β`. -/
noncomputable def adamClock (β : ℝ) : ℝ := 1 / (1 - β)
lemma adamClock_def (β : ℝ) : adamClock β = 1 / (1 - β) := by unfold adamClock; rfl
@[simp] lemma adamClock_zero : adamClock 0 = 1 := by simp [adamClock_def]
/-- For every decay factor `β < 1`, the relaxation timescale `adamClock β` is strictly positive. -/
lemma adamClock_pos {β : ℝ} (hβ : β < 1) : 0 < adamClock β := by
  rw [adamClock_def]; exact one_div_pos.mpr (sub_pos.mpr hβ)
/-- The relaxation timescale `adamClock` is strictly increasing on `(-∞, 1)`. -/
lemma adamClock_strictMono : StrictMonoOn adamClock (Set.Iio 1) := fun _ _ _ h₂ hlt ↦ by
  rw [adamClock_def, adamClock_def]
  exact one_div_lt_one_div_of_lt (sub_pos.mpr h₂) (sub_lt_sub_left hlt 1)
/-- Standard Adam relaxation timescales at `β = 0.9`, `0.99`, and `0.999` (`100×` separation). -/
theorem adamClock_default_values :
    adamClock (9 / 10 : ℝ) = 10 ∧ adamClock (999 / 1000 : ℝ) = 1000 ∧
      adamClock (99 / 100 : ℝ) = 100 ∧
      adamClock (999 / 1000 : ℝ) = 100 * adamClock (9 / 10 : ℝ) := by
  simp only [adamClock_def]; norm_num

/-! ### Private matrix, orthogonal-group, and singular-value helpers -/

private lemma mem_orthogonalGroup_iff_isOrthonormalCols {R : Matrix (Fin r) (Fin r) ℝ} :
    R ∈ Matrix.orthogonalGroup (Fin r) ℝ ↔ R.IsOrthonormalCols := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.isOrthonormalCols_iff]
private lemma orthogonalGroup_isOrthonormalCols (Q : Matrix.orthogonalGroup (Fin r) ℝ) :
    Q.1.IsOrthonormalCols := mem_orthogonalGroup_iff_isOrthonormalCols.mp Q.2
private lemma orthogonalGroup_transpose_isOrthonormalCols (Q : Matrix.orthogonalGroup (Fin r) ℝ) :
    Q.1ᵀ.IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff, Matrix.transpose_transpose]
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.mem_unitaryGroup_iff.mp Q.2
private lemma isOrthonormalCols_mul_orthogonal {U : Matrix (Fin m) (Fin r) ℝ}
    (hU : U.IsOrthonormalCols) (Q : Matrix.orthogonalGroup (Fin r) ℝ) :
    (U * Q.1).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ,
    Matrix.isOrthonormalCols_iff.mp hU, Matrix.one_mul]
  exact Matrix.isOrthonormalCols_iff.mp (orthogonalGroup_isOrthonormalCols Q)
private lemma diagonal_mem_orthogonalGroup {s : Fin r → ℝ} (hs : ∀ i : Fin r, s i ^ 2 = 1) :
    Matrix.diagonal s ∈ Matrix.orthogonalGroup (Fin r) ℝ := by
  rw [mem_orthogonalGroup_iff_isOrthonormalCols, Matrix.isOrthonormalCols_iff,
    Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
    show (fun i ↦ s i * s i) = fun _ ↦ (1 : ℝ) by ext i; linear_combination hs i,
    Matrix.diagonal_one]
private lemma frobenius_norm_sq_eq_trace {α β : Type*} [Fintype α] [Fintype β] (A : Matrix α β ℝ) :
    ‖A‖ ^ 2 = (Aᵀ * A).trace := by
  rw [← real_inner_self_eq_norm_sq]
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul A A
private lemma frobenius_norm_transpose {α β : Type*} [Fintype α] [Fintype β] (A : Matrix α β ℝ) :
    ‖Aᵀ‖ = ‖A‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [frobenius_norm_sq_eq_trace, frobenius_norm_sq_eq_trace, Matrix.transpose_transpose,
      Matrix.trace_mul_comm]
private lemma mul_toEuclideanLin_apply {α β γ : Type*} [Fintype β] [DecidableEq β] [Fintype γ]
    [DecidableEq γ] (A : Matrix α β ℝ) (B : Matrix β γ ℝ) (x : EuclideanSpace ℝ γ) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i; exact (congrFun (Matrix.mulVec_mulVec x.ofLp A B) i).symm
private lemma norm_sq_eq_sum_singularValue_sq (B : Matrix (Fin n) (Fin r) ℝ) :
    ‖B‖ ^ 2 = ∑ i : Fin r, B.singularValue i ^ 2 := by
  let b := EuclideanSpace.basisFun (Fin r) ℝ; let c := EuclideanSpace.basisFun (Fin n) ℝ
  have hmat : B.toEuclideanLin.toMatrix b.toBasis c.toBasis = B := by
    ext i j; simp [b, c, LinearMap.toMatrix_apply, Matrix.toEuclideanLin, Matrix.mulVec,
      dotProduct, Pi.single_apply]
  conv_lhs => rw [← hmat]
  rw [LinearMap.frobenius_norm_toMatrix,
    B.toEuclideanLin.sq_frobenius_apply_eq_sum_sq_singularValues]
  exact Fintype.sum_equiv (finCongr finrank_euclideanSpace_fin) _ _ fun _ ↦ by
    simp [Matrix.singularValue_def]
private lemma sum_fin_card_singularValues (R : Matrix (Fin r) (Fin r) ℝ) :
    (∑ k : Fin (Fintype.card (Fin r)), R.toEuclideanLin.singularValues k) =
      ∑ i : Fin r, R.singularValue i :=
  Fintype.sum_equiv (finCongr (Fintype.card_fin r)) _ _ fun _ ↦ by simp [Matrix.singularValue_def]

/-! ### Cross-Gram matrix and sign-corrected chordal distance -/

/-- Cross-Gram overlap matrix `R = U_newᵀ * U_old` between two `m × r` basis matrices. -/
def crossGram (U_new U_old : Matrix (Fin m) (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ := U_newᵀ * U_old
lemma crossGram_def (U_new U_old : Matrix (Fin m) (Fin r) ℝ) :
    crossGram U_new U_old = U_newᵀ * U_old := by unfold crossGram; rfl
@[simp] lemma crossGram_apply (U_new U_old : Matrix (Fin m) (Fin r) ℝ) (i j : Fin r) :
    crossGram U_new U_old i j = ∑ k : Fin m, U_new k i * U_old k j := by
  simp [crossGram_def, Matrix.mul_apply]
@[simp] lemma crossGram_transpose (U_new U_old : Matrix (Fin m) (Fin r) ℝ) :
    (crossGram U_new U_old)ᵀ = crossGram U_old U_new := by
  simp [crossGram_def, Matrix.transpose_mul]
private lemma singularValue_crossGram_le_one {U_new U_old : Matrix (Fin m) (Fin r) ℝ}
    (hnew : U_new.IsOrthonormalCols) (hold : U_old.IsOrthonormalCols) (i : ℕ) :
    (crossGram U_new U_old).singularValue i ≤ 1 := by
  rw [crossGram_def]; exact Matrix.singularValue_transpose_mul_le_one hnew hold i
private lemma sum_singularValue_crossGram_le_rank {U_new U_old : Matrix (Fin m) (Fin r) ℝ}
    (hnew : U_new.IsOrthonormalCols) (hold : U_old.IsOrthonormalCols) :
    ∑ i : Fin r, (crossGram U_new U_old).singularValue i ≤ (r : ℝ) :=
  (Finset.sum_le_sum fun (i : Fin r) _ ↦ singularValue_crossGram_le_one hnew hold i).trans_eq
    (by simp)

/-- Sign-corrected principal-angle chordal distance `√(2r - 2 ∑_i σ_i(U_newᵀ * U_old))`. -/
noncomputable def chordalDistance (U_new U_old : Matrix (Fin m) (Fin r) ℝ) : ℝ :=
  √(2 * (r : ℝ) - 2 * ∑ i : Fin r, (crossGram U_new U_old).singularValue i)
lemma chordalDistance_def (U_new U_old : Matrix (Fin m) (Fin r) ℝ) :
    chordalDistance U_new U_old =
      √(2 * (r : ℝ) - 2 * ∑ i : Fin r, (crossGram U_new U_old).singularValue i) := by
  unfold chordalDistance; rfl
@[simp] lemma chordalDistance_zero_left (U_old : Matrix (Fin m) (Fin r) ℝ) :
    chordalDistance (0 : Matrix (Fin m) (Fin r) ℝ) U_old = √(2 * (r : ℝ)) := by
  simp [chordalDistance_def, crossGram_def, Matrix.singularValue_zero]
/-- Nonnegativity of `chordalDistance`. -/
lemma chordalDistance_nonneg (U_new U_old : Matrix (Fin m) (Fin r) ℝ) :
    0 ≤ chordalDistance U_new U_old := Real.sqrt_nonneg _
/-- Symmetry of `chordalDistance` in its two frame arguments. -/
theorem chordalDistance_comm (U_new U_old : Matrix (Fin m) (Fin r) ℝ) :
    chordalDistance U_new U_old = chordalDistance U_old U_new := by
  simp only [chordalDistance_def, ← crossGram_transpose U_new U_old, Matrix.singularValue_transpose]
/-- Right-`O(r)` invariance of `chordalDistance` under independent orthogonal basis changes. -/
theorem chordalDistance_mul_orthogonal (U_new U_old : Matrix (Fin m) (Fin r) ℝ)
    (Q₁ Q₂ : Matrix.orthogonalGroup (Fin r) ℝ) :
    chordalDistance (U_new * Q₁.1) (U_old * Q₂.1) = chordalDistance U_new U_old := by
  have hgram : crossGram (U_new * Q₁.1) (U_old * Q₂.1) =
      Q₁.1ᵀ * crossGram U_new U_old * (Q₂.1ᵀ)ᵀ := by
    simp [crossGram_def, Matrix.transpose_mul, Matrix.mul_assoc]
  simp only [chordalDistance_def, hgram,
    (orthogonalGroup_transpose_isOrthonormalCols Q₂).singularValue_mul_transpose_right,
    (orthogonalGroup_transpose_isOrthonormalCols Q₁).singularValue_mul_left]
/-- Invariance of `chordalDistance` under arbitrary column sign flips `s_i ∈ {-1, +1}`. -/
theorem chordalDistance_mul_diagonal_sign (U_new U_old : Matrix (Fin m) (Fin r) ℝ)
    {s : Fin r → ℝ} (hs : ∀ i : Fin r, s i ^ 2 = 1) :
    chordalDistance (U_new * Matrix.diagonal s) U_old = chordalDistance U_new U_old := by
  simpa using chordalDistance_mul_orthogonal U_new U_old
    ⟨Matrix.diagonal s, diagonal_mem_orthogonalGroup hs⟩ 1
/-- Universal upper bound `chordalDistance U_new U_old ≤ √(2r)`. -/
theorem chordalDistance_le_sqrt_two_mul_rank (U_new U_old : Matrix (Fin m) (Fin r) ℝ) :
    chordalDistance U_new U_old ≤ √(2 * (r : ℝ)) := by
  rw [chordalDistance_def]
  exact Real.sqrt_le_sqrt (by linarith [Finset.sum_nonneg (s := Finset.univ) fun (i : Fin r) _ ↦
    Matrix.singularValue_nonneg (crossGram U_new U_old) i])
/-- Squared chordal distance `ΔU^2 = 2r - 2 ∑_i σ_i(U_newᵀ * U_old)` for orthonormal frames. -/
theorem sq_chordalDistance {U_new U_old : Matrix (Fin m) (Fin r) ℝ}
    (hnew : U_new.IsOrthonormalCols) (hold : U_old.IsOrthonormalCols) :
    chordalDistance U_new U_old ^ 2 =
      2 * (r : ℝ) - 2 * ∑ i : Fin r, (crossGram U_new U_old).singularValue i := by
  rw [chordalDistance_def]
  exact Real.sq_sqrt (by linarith [sum_singularValue_crossGram_le_rank hnew hold])
/-- The chordal distance attains its ceiling `√(2r)` if and only if `U_newᵀ * U_old = 0`. -/
theorem chordalDistance_eq_max_iff (U_new U_old : Matrix (Fin m) (Fin r) ℝ) :
    chordalDistance U_new U_old = √(2 * (r : ℝ)) ↔ crossGram U_new U_old = 0 := by
  refine ⟨fun heq ↦ ?_, fun hzero ↦ by simp [chordalDistance_def, hzero, Matrix.singularValue_zero]⟩
  have hsq := congrArg (· ^ 2) heq; rw [Real.sq_sqrt (by positivity)] at hsq
  have hrad : 0 ≤ 2 * (r : ℝ) - 2 * ∑ i : Fin r, (crossGram U_new U_old).singularValue i := by
    by_contra! hlt; rw [chordalDistance_def, Real.sqrt_eq_zero_of_nonpos hlt.le] at hsq
    norm_num at hsq; subst hsq; simp at hlt
  rw [chordalDistance_def, Real.sq_sqrt hrad] at hsq
  have hall0 := (Finset.sum_eq_zero_iff_of_nonneg fun (i : Fin r) _ ↦
    Matrix.singularValue_nonneg (crossGram U_new U_old) i).mp (by linarith)
  refine norm_eq_zero.mp (sq_eq_zero_iff.mp ?_); rw [norm_sq_eq_sum_singularValue_sq]
  exact Finset.sum_eq_zero fun i _ ↦ by simp [hall0 i (Finset.mem_univ i)]

private lemma norm_crossGram_sq_eq_rank_iff {U_new U_old : Matrix (Fin m) (Fin r) ℝ}
    (hnew : U_new.IsOrthonormalCols) (hold : U_old.IsOrthonormalCols) :
    ‖crossGram U_new U_old‖ ^ 2 = (r : ℝ) ↔
      U_new.orthonormalProjMat = U_old.orthonormalProjMat := by
  rw [← Matrix.grassmannChordalDistSq_eq_zero_iff,
    Matrix.grassmannChordalDistSq_eq_two_mul_card_sub hnew hold, Fintype.card_fin, crossGram_def]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
private lemma crossGram_mem_orthogonalGroup_iff_orthonormalProjMat_eq
    {U_new U_old : Matrix (Fin m) (Fin r) ℝ}
    (hnew : U_new.IsOrthonormalCols) (hold : U_old.IsOrthonormalCols) :
    crossGram U_new U_old ∈ Matrix.orthogonalGroup (Fin r) ℝ ↔
      U_new.orthonormalProjMat = U_old.orthonormalProjMat := by
  rw [mem_orthogonalGroup_iff_isOrthonormalCols, ← norm_crossGram_sq_eq_rank_iff hnew hold]
  refine ⟨fun hR ↦ by
    simpa using (Matrix.frobenius_norm_sq_of_mem_unitColNormSet
      (Matrix.stiefelMatrixSet_subset_unitColNormSet (Fin r) (Fin r) hR)), fun hnorm ↦ ?_⟩
  rw [Matrix.isOrthonormalCols_iff, crossGram_def, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.mul_assoc, ← Matrix.mul_assoc U_new U_newᵀ U_old, ← Matrix.orthonormalProjMat_def U_new,
    (norm_crossGram_sq_eq_rank_iff hnew hold).mp hnorm, Matrix.orthonormalProjMat_mul_stiefel hold,
    Matrix.isOrthonormalCols_iff.mp hold]
/-- For orthonormal frames, `ΔU = 0` iff `U_newᵀ * U_old ∈ Matrix.orthogonalGroup (Fin r) ℝ`. -/
theorem chordalDistance_eq_zero_iff {U_new U_old : Matrix (Fin m) (Fin r) ℝ}
    (hnew : U_new.IsOrthonormalCols) (hold : U_old.IsOrthonormalCols) :
    chordalDistance U_new U_old = 0 ↔
      crossGram U_new U_old ∈ Matrix.orthogonalGroup (Fin r) ℝ := by
  rw [chordalDistance_def,
    Real.sqrt_eq_zero (by linarith [sum_singularValue_crossGram_le_rank hnew hold]),
    crossGram_mem_orthogonalGroup_iff_orthonormalProjMat_eq hnew hold,
    ← norm_crossGram_sq_eq_rank_iff hnew hold, norm_sq_eq_sum_singularValue_sq]
  set R := crossGram U_new U_old
  refine ⟨fun heq ↦ ?_, fun hsum_sq ↦ ?_⟩
  · have hdiff : ∑ i : Fin r, (1 - R.singularValue i) = 0 := by
      simp [Finset.sum_sub_distrib, show ∑ i : Fin r, R.singularValue i = r by linarith]
    have hall1 (i : Fin r) : R.singularValue i = 1 := by
      have hle := (Finset.sum_eq_zero_iff_of_nonneg fun (j : Fin r) _ ↦
        sub_nonneg.mpr (singularValue_crossGram_le_one hnew hold j)).mp hdiff
      linarith [hle i (Finset.mem_univ i)]
    simp [hall1]
  · have hle_sum : ∑ i : Fin r, R.singularValue i ^ 2 ≤ ∑ i : Fin r, R.singularValue i :=
      Finset.sum_le_sum fun i _ ↦ by
        nlinarith [Matrix.singularValue_nonneg R i, singularValue_crossGram_le_one hnew hold i]
    linarith [sum_singularValue_crossGram_le_rank hnew hold]
/-- For orthonormal frames, `ΔU = 0` iff `U_new.orthonormalProjMat = U_old.orthonormalProjMat`. -/
theorem chordalDistance_eq_zero_iff_orthonormalProjMat_eq {U_new U_old : Matrix (Fin m) (Fin r) ℝ}
    (hnew : U_new.IsOrthonormalCols) (hold : U_old.IsOrthonormalCols) :
    chordalDistance U_new U_old = 0 ↔ U_new.orthonormalProjMat = U_old.orthonormalProjMat :=
  (chordalDistance_eq_zero_iff hnew hold).trans
    (crossGram_mem_orthogonalGroup_iff_orthonormalProjMat_eq hnew hold)
/-- An orthonormal frame has zero chordal distance to itself. -/
theorem chordalDistance_self {U : Matrix (Fin m) (Fin r) ℝ} (hU : U.IsOrthonormalCols) :
    chordalDistance U U = 0 := (chordalDistance_eq_zero_iff_orthonormalProjMat_eq hU hU).mpr rfl

/-! ### Raw Frobenius distance, random sign artifact, Procrustes, and sign alignment -/

/-- Exact raw squared Frobenius distance `‖U_new - U_old‖^2 = 2r - 2 tr(U_newᵀ * U_old)`. -/
theorem norm_sub_sq_of_isOrthonormalCols {U_new U_old : Matrix (Fin m) (Fin r) ℝ}
    (hnew : U_new.IsOrthonormalCols) (hold : U_old.IsOrthonormalCols) :
    ‖U_new - U_old‖ ^ 2 = 2 * (r : ℝ) - 2 * (crossGram U_new U_old).trace := by
  rw [Matrix.frobenius_dist_sq_eq_of_stiefelMatrixSet U_new hold,
    Matrix.frobenius_norm_sq_of_mem_unitColNormSet
      (Matrix.stiefelMatrixSet_subset_unitColNormSet (Fin m) (Fin r) hnew), Fintype.card_fin,
    ← Matrix.trace_transpose (U_oldᵀ * U_new), Matrix.transpose_mul, Matrix.transpose_transpose,
    ← crossGram_def U_new U_old]; ring

/-- Diagonal sign-flip matrix `diag(±1)` indexed by boolean column sign choices. -/
def signDiag (s : Fin r → Bool) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.diagonal (fun i ↦ if s i then (1 : ℝ) else -1)
lemma signDiag_def (s : Fin r → Bool) :
    signDiag s = Matrix.diagonal (fun i ↦ if s i then (1 : ℝ) else -1) := by unfold signDiag; rfl
@[simp] lemma signDiag_transpose (s : Fin r → Bool) : (signDiag s)ᵀ = signDiag s := by
  simp [signDiag_def]
@[simp] lemma signDiag_mul_self (s : Fin r → Bool) : signDiag s * signDiag s = 1 := by
  have hmem : signDiag s ∈ Matrix.orthogonalGroup (Fin r) ℝ := by
    rw [signDiag_def]; exact diagonal_mem_orthogonalGroup fun i ↦ by cases s i <;> norm_num
  simpa [signDiag_transpose] using
    Matrix.isOrthonormalCols_iff.mp (mem_orthogonalGroup_iff_isOrthonormalCols.mp hmem)
/-- Uniformly averaging `‖U_new * signDiag s - U_old‖^2` over `s : Fin r → Bool` yields `2r`. -/
theorem mean_norm_mul_signDiag_sub_sq {U_new U_old : Matrix (Fin m) (Fin r) ℝ}
    (hnew : U_new.IsOrthonormalCols) (hold : U_old.IsOrthonormalCols) :
    ((2 : ℝ) ^ r)⁻¹ * ∑ s : Fin r → Bool, ‖U_new * signDiag s - U_old‖ ^ 2 = 2 * (r : ℝ) := by
  have hterm (s : Fin r → Bool) : ‖U_new * signDiag s - U_old‖ ^ 2 =
      2 * (r : ℝ) - 2 * ∑ i : Fin r, (if s i then (1 : ℝ) else -1) * crossGram U_new U_old i i := by
    have hs : signDiag s ∈ Matrix.orthogonalGroup (Fin r) ℝ := by
      rw [signDiag_def]; exact diagonal_mem_orthogonalGroup fun i ↦ by cases s i <;> norm_num
    rw [norm_sub_sq_of_isOrthonormalCols (isOrthonormalCols_mul_orthogonal hnew ⟨_, hs⟩) hold,
      crossGram_def, Matrix.transpose_mul, signDiag_transpose, Matrix.mul_assoc,
      ← crossGram_def U_new U_old, signDiag_def, Matrix.trace]
    congr 2; exact Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.diag, Matrix.diagonal_mul]
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hzero : ∑ s : Fin r → Bool,
      ∑ i : Fin r, (if s i then (1 : ℝ) else -1) * crossGram U_new U_old i i = 0 := by
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun i _ ↦ ?_; rw [← Finset.sum_mul]
    have hbij : Function.Bijective (fun s : Fin r → Bool ↦ Function.update s i (!s i)) :=
      Function.Involutive.bijective fun s ↦ by ext j; by_cases h : j = i <;> simp [h]
    have hneg := Fintype.sum_bijective _ hbij (fun s : Fin r → Bool ↦ if s i then (1 : ℝ) else -1)
      (fun s : Fin r → Bool ↦ -(if s i then (1 : ℝ) else -1))
      fun s ↦ by simp only [Function.update_self]; cases s i <;> norm_num
    rw [Finset.sum_neg_distrib] at hneg
    rw [show ∑ s : Fin r → Bool, (if s i then (1 : ℝ) else -1) = 0 by linarith, zero_mul]
  rw [hzero, mul_zero, sub_zero, Finset.sum_const, Finset.card_univ, Fintype.card_pi,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
  push_cast; field_simp [show (2 : ℝ) ^ r ≠ 0 by positivity]
/-- For `U_new = U_old = U` (`ΔU = 0`), random column signs give mean squared distance `2r`. -/
theorem mean_norm_mul_signDiag_sub_self_sq {U : Matrix (Fin m) (Fin r) ℝ}
    (hU : U.IsOrthonormalCols) :
    ((2 : ℝ) ^ r)⁻¹ * ∑ s : Fin r → Bool, ‖U * signDiag s - U‖ ^ 2 = 2 * (r : ℝ) ∧
      chordalDistance U U = 0 :=
  ⟨mean_norm_mul_signDiag_sub_sq hU hU, chordalDistance_self hU⟩

/-- Orthogonal Procrustes lower bound `chordalDistance U_new U_old ≤ ‖U_new * Q - U_old‖`. -/
theorem chordalDistance_le_norm_mul_orthogonal_sub {U_new U_old : Matrix (Fin m) (Fin r) ℝ}
    (hnew : U_new.IsOrthonormalCols) (hold : U_old.IsOrthonormalCols)
    (Q : Matrix.orthogonalGroup (Fin r) ℝ) :
    chordalDistance U_new U_old ≤ ‖U_new * Q.1 - U_old‖ := by
  refine (sq_le_sq₀ (chordalDistance_nonneg U_new U_old) (norm_nonneg _)).mp ?_
  rw [sq_chordalDistance hnew hold,
    norm_sub_sq_of_isOrthonormalCols (isOrthonormalCols_mul_orthogonal hnew Q) hold]
  obtain ⟨U, V, hU, hV, _, hR, _⟩ :=
    Matrix.exists_thinSVD_of_card_le (le_refl (Fintype.card (Fin r))) (crossGram U_new U_old)
  have htr := Matrix.trace_transpose_mul_le_sum_of_thinSVD hU hV
    (fun k ↦ (crossGram U_new U_old).toEuclideanLin.singularValues_nonneg k) hR
    (orthogonalGroup_isOrthonormalCols Q)
  rw [sum_fin_card_singularValues] at htr
  rw [show crossGram (U_new * Q.1) U_old = Q.1ᵀ * crossGram U_new U_old by
    simp [crossGram_def, Matrix.transpose_mul, Matrix.mul_assoc]]; linarith
/-- Orthogonal Procrustes attainment: some `Q ∈ O(r)` achieves `‖U_new * Q - U_old‖ = ΔU`. -/
theorem exists_orthogonal_norm_sub_eq_chordalDistance {U_new U_old : Matrix (Fin m) (Fin r) ℝ}
    (hnew : U_new.IsOrthonormalCols) (hold : U_old.IsOrthonormalCols) :
    ∃ Q : Matrix.orthogonalGroup (Fin r) ℝ,
      ‖U_new * Q.1 - U_old‖ = chordalDistance U_new U_old := by
  set R := crossGram U_new U_old
  obtain ⟨U, V, hU, hV, hVVt, hR, _⟩ :=
    Matrix.exists_thinSVD_of_card_le (le_refl (Fintype.card (Fin r))) R
  let Qmat : Matrix (Fin r) (Fin r) ℝ := U * Vᵀ
  have hQmem : Qmat ∈ Matrix.orthogonalGroup (Fin r) ℝ := by
    rw [mem_orthogonalGroup_iff_isOrthonormalCols, Matrix.isOrthonormalCols_iff]; dsimp only [Qmat]
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ,
      Matrix.isOrthonormalCols_iff.mp hU, Matrix.one_mul, hVVt]
  refine ⟨⟨Qmat, hQmem⟩, (sq_eq_sq₀ (norm_nonneg _) (chordalDistance_nonneg U_new U_old)).mp ?_⟩
  rw [norm_sub_sq_of_isOrthonormalCols (isOrthonormalCols_mul_orthogonal hnew ⟨Qmat, hQmem⟩) hold,
    sq_chordalDistance hnew hold, show crossGram (U_new * Qmat) U_old = Qmatᵀ * R by
      simp [R, crossGram_def, Matrix.transpose_mul, Matrix.mul_assoc]]
  let σ : Fin (Fintype.card (Fin r)) → ℝ := fun k ↦ R.toEuclideanLin.singularValues k
  change R = U * Matrix.diagonal σ * Vᵀ at hR
  have hprod : Qmatᵀ * R = V * Matrix.diagonal σ * Vᵀ := by
    dsimp only [Qmat]; rw [hR, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc Uᵀ, ← Matrix.mul_assoc Uᵀ, Matrix.isOrthonormalCols_iff.mp hU,
      Matrix.one_mul, Matrix.mul_assoc]
  rw [hprod, Matrix.trace_mul_comm (V * Matrix.diagonal σ) Vᵀ, ← Matrix.mul_assoc Vᵀ,
    Matrix.isOrthonormalCols_iff.mp hV, Matrix.one_mul, Matrix.trace_diagonal,
    sum_fin_card_singularValues]
/-- Per-column sign alignment upper-bounds `chordalDistance` whenever `∀ i, s i ^ 2 = 1`. -/
theorem chordalDistance_le_sign_aligned_frobenius {U_new U_old : Matrix (Fin m) (Fin r) ℝ}
    (hnew : U_new.IsOrthonormalCols) (hold : U_old.IsOrthonormalCols)
    {s : Fin r → ℝ} (hs : ∀ i : Fin r, s i ^ 2 = 1) :
    chordalDistance U_new U_old ≤ ‖U_new * Matrix.diagonal s - U_old‖ :=
  chordalDistance_le_norm_mul_orthogonal_sub hnew hold
    ⟨Matrix.diagonal s, diagonal_mem_orthogonalGroup hs⟩
/-- Diagonal cross-Gram sign-alignment equality `ΔU = ‖U_new * diagonal s - U_old‖`. -/
theorem chordalDistance_eq_sign_aligned_frobenius_of_isDiag
    {U_new U_old : Matrix (Fin m) (Fin r) ℝ}
    (hnew : U_new.IsOrthonormalCols) (hold : U_old.IsOrthonormalCols)
    {s d : Fin r → ℝ} (hs : ∀ i : Fin r, s i ^ 2 = 1)
    (hdiag : crossGram U_new U_old = Matrix.diagonal d)
    (halign : ∀ i : Fin r, s i * d i = |d i|) :
    chordalDistance U_new U_old = ‖U_new * Matrix.diagonal s - U_old‖ := by
  refine le_antisymm (chordalDistance_le_sign_aligned_frobenius hnew hold hs) ?_
  obtain ⟨Q, hQ⟩ := exists_orthogonal_norm_sub_eq_chordalDistance hnew hold; rw [← hQ]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sub_sq_of_isOrthonormalCols
      (isOrthonormalCols_mul_orthogonal hnew ⟨Matrix.diagonal s, diagonal_mem_orthogonalGroup hs⟩)
      hold, norm_sub_sq_of_isOrthonormalCols (isOrthonormalCols_mul_orthogonal hnew Q) hold]
  have htr_s : (crossGram (U_new * Matrix.diagonal s) U_old).trace = ∑ i : Fin r, |d i| := by
    rw [crossGram_def, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc,
      ← crossGram_def U_new U_old, hdiag, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
    exact Finset.sum_congr rfl fun i _ ↦ halign i
  have htr_Q : (crossGram (U_new * Q.1) U_old).trace ≤ ∑ i : Fin r, |d i| := by
    rw [crossGram_def, Matrix.transpose_mul, Matrix.mul_assoc, ← crossGram_def U_new U_old, hdiag,
      Matrix.trace]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [Matrix.diag, Matrix.mul_diagonal, Matrix.transpose_apply]
    have hQi_sq : Q.1 i i ^ 2 ≤ 1 :=
      (Matrix.stiefelMatrixSet_subset_unitColNormSet (Fin r) (Fin r)
        (orthogonalGroup_isOrthonormalCols Q) i) ▸
        Finset.single_le_sum (fun k _ ↦ sq_nonneg (Q.1 k i)) (Finset.mem_univ i)
    have hQi_abs : |Q.1 i i| ≤ 1 := by rw [← sq_abs] at hQi_sq; nlinarith [abs_nonneg (Q.1 i i)]
    exact (le_abs_self _).trans ((abs_mul _ _).trans_le
      ((mul_le_mul_of_nonneg_right hQi_abs (abs_nonneg _)).trans_eq (one_mul _)))
  linarith

/-! ### Gapless singular-subspace non-identifiability -/

private lemma singularValue_one_of_lt {k : ℕ} (hk : k < n) :
    (1 : Matrix (Fin n) (Fin n) ℝ).singularValue k = 1 := by
  let T := (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin
  have hid : T = LinearMap.id := by ext x i; simp [T]
  have hsq := T.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis
    (EuclideanSpace.basisFun (Fin n) ℝ) (μ := fun _ ↦ (1 : ℝ))
    antitone_const (fun i ↦ by simp [hid]) ⟨k, hk⟩
  have hnn : 0 ≤ (1 : Matrix (Fin n) (Fin n) ℝ).singularValue k := Matrix.singularValue_nonneg _ k
  change T.singularValues k ^ 2 = 1 at hsq; rw [Matrix.singularValue_def] at hnn ⊢; nlinarith
/-- Gapless singular-subspace non-identifiability: `1 : Matrix (Fin (r + r)) (Fin (r + r)) ℝ`
admits two valid top-`r` left singular bases `U₁, U₂` at maximal chordal distance `√(2r)`. -/
theorem exists_orthogonal_isTopLeftSingularBasis_of_no_gap (r : ℕ) :
    ∃ U₁ U₂ : Matrix (Fin (r + r)) (Fin r) ℝ,
      Matrix.IsTopLeftSingularBasis (1 : Matrix (Fin (r + r)) (Fin (r + r)) ℝ) r U₁ ∧
      Matrix.IsTopLeftSingularBasis (1 : Matrix (Fin (r + r)) (Fin (r + r)) ℝ) r U₂ ∧
      chordalDistance U₁ U₂ = √(2 * (r : ℝ)) := by
  let embBase (f : Fin r ↪ Fin (r + r)) : Matrix (Fin (r + r)) (Fin r) ℝ :=
    Matrix.of fun i j ↦ if i = f j then 1 else 0
  have horth (f : Fin r ↪ Fin (r + r)) : (embBase f).IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]; ext j₁ j₂
    simp [embBase, Matrix.mul_apply, Matrix.one_apply, Function.swap, f.injective.eq_iff, eq_comm]
  have htop {U : Matrix (Fin (r + r)) (Fin r) ℝ} (hU : U.IsOrthonormalCols) :
      Matrix.IsTopLeftSingularBasis (1 : Matrix (Fin (r + r)) (Fin (r + r)) ℝ) r U := by
    have hone (x : EuclideanSpace ℝ (Fin (r + r))) :
        (1 : Matrix (Fin (r + r)) (Fin (r + r)) ℝ).toEuclideanLin x = x := by ext i; simp
    refine ⟨hU, fun x hx ↦ by simpa [Matrix.transpose_one, Matrix.mul_one, hone] using hx,
      fun x _ ↦ ?_, fun y _ ↦ ?_⟩
    · rw [Matrix.transpose_one, hone]; split_ifs with hr0
      · simp
      · rw [singularValue_one_of_lt (by omega : r - 1 < r + r), one_mul]
    · rw [Matrix.transpose_one, hone]; by_cases hr0 : r = 0
      · subst hr0; simp [show y = 0 by ext i; exact Fin.elim0 i]
      · rw [singularValue_one_of_lt (by omega : r < r + r), one_mul]
  let f₁ : Fin r ↪ Fin (r + r) := ⟨Fin.castAdd r, Fin.castAdd_injective r r⟩
  let f₂ : Fin r ↪ Fin (r + r) := ⟨Fin.natAdd r, Fin.natAdd_injective r r⟩
  refine ⟨embBase f₁, embBase f₂, htop (horth f₁), htop (horth f₂), ?_⟩
  rw [chordalDistance_eq_max_iff]; ext j₁ j₂
  have hne : f₂ j₂ ≠ f₁ j₁ := fun heq ↦ by
    have hv := congrArg Fin.val heq; change r + j₂.1 = j₁.1 at hv; omega
  simp [crossGram_apply, embBase, hne]

/-! ### Implied mean angle, subspace overlap, reproducible rank, and energy capture -/

/-- Implied mean principal angle `arccos(1 - ΔU^2 / (2r))` between two `m × r` frames. -/
noncomputable def impliedMeanAngle (U_new U_old : Matrix (Fin m) (Fin r) ℝ) : ℝ :=
  Real.arccos (1 - chordalDistance U_new U_old ^ 2 / (2 * (r : ℝ)))
lemma impliedMeanAngle_def (U_new U_old : Matrix (Fin m) (Fin r) ℝ) :
    impliedMeanAngle U_new U_old =
      Real.arccos (1 - chordalDistance U_new U_old ^ 2 / (2 * (r : ℝ))) := by
  unfold impliedMeanAngle; rfl
@[simp] lemma impliedMeanAngle_fin_zero (U_new U_old : Matrix (Fin m) (Fin 0) ℝ) :
    impliedMeanAngle U_new U_old = 0 := by simp [impliedMeanAngle_def]
/-- An orthonormal frame has zero implied mean principal angle to itself. -/
theorem impliedMeanAngle_self {U : Matrix (Fin m) (Fin r) ℝ} (hU : U.IsOrthonormalCols) :
    impliedMeanAngle U U = 0 := by rw [impliedMeanAngle_def, chordalDistance_self hU]; simp
/-- For `r ≥ 1` and orthonormal frames, `impliedMeanAngle` equals `arccos` of the mean singular
value of `U_newᵀ * U_old`. -/
theorem impliedMeanAngle_eq_arccos_mean_cos (hr : 1 ≤ r) {U_new U_old : Matrix (Fin m) (Fin r) ℝ}
    (hnew : U_new.IsOrthonormalCols) (hold : U_old.IsOrthonormalCols) :
    impliedMeanAngle U_new U_old =
      Real.arccos ((∑ i : Fin r, (crossGram U_new U_old).singularValue i) / (r : ℝ)) := by
  have hr_ne : (r : ℝ) ≠ 0 := (Nat.cast_pos.mpr hr).ne'
  rw [impliedMeanAngle_def, sq_chordalDistance hnew hold]; congr 1; field_simp [hr_ne]; ring
/-- For `r ≥ 1` and orthonormal frames, `impliedMeanAngle U_new U_old` lies in `[0, π / 2]`. -/
theorem impliedMeanAngle_bounds (hr : 1 ≤ r) {U_new U_old : Matrix (Fin m) (Fin r) ℝ}
    (hnew : U_new.IsOrthonormalCols) (hold : U_old.IsOrthonormalCols) :
    0 ≤ impliedMeanAngle U_new U_old ∧ impliedMeanAngle U_new U_old ≤ Real.pi / 2 := by
  rw [impliedMeanAngle_eq_arccos_mean_cos hr hnew hold]
  exact ⟨Real.arccos_nonneg _, Real.arccos_le_pi_div_two.mpr (div_nonneg
    (Finset.sum_nonneg fun (i : Fin r) _ ↦
      Matrix.singularValue_nonneg (crossGram U_new U_old) i) (Nat.cast_nonneg r))⟩

/-- Normalized subspace overlap `‖U₁ᵀ * U₂‖_F^2 / r` between two `m × r` frames. -/
noncomputable def subspaceOverlap (U₁ U₂ : Matrix (Fin m) (Fin r) ℝ) : ℝ :=
  ‖crossGram U₁ U₂‖ ^ 2 / (r : ℝ)
lemma subspaceOverlap_def (U₁ U₂ : Matrix (Fin m) (Fin r) ℝ) :
    subspaceOverlap U₁ U₂ = ‖crossGram U₁ U₂‖ ^ 2 / (r : ℝ) := by unfold subspaceOverlap; rfl
@[simp] lemma subspaceOverlap_zero_left (U₂ : Matrix (Fin m) (Fin r) ℝ) :
    subspaceOverlap (0 : Matrix (Fin m) (Fin r) ℝ) U₂ = 0 := by
  simp [subspaceOverlap_def, crossGram_def]
/-- Effective reproducible rank `k⋆(U₁, U₂) = ‖U₁ᵀ * U₂‖_F^2` between two `m × r` frames. -/
noncomputable def reproducibleRank (U₁ U₂ : Matrix (Fin m) (Fin r) ℝ) : ℝ := ‖crossGram U₁ U₂‖ ^ 2
lemma reproducibleRank_def (U₁ U₂ : Matrix (Fin m) (Fin r) ℝ) :
    reproducibleRank U₁ U₂ = ‖crossGram U₁ U₂‖ ^ 2 := by unfold reproducibleRank; rfl
@[simp] lemma reproducibleRank_zero_left (U₂ : Matrix (Fin m) (Fin r) ℝ) :
    reproducibleRank (0 : Matrix (Fin m) (Fin r) ℝ) U₂ = 0 := by
  simp [reproducibleRank_def, crossGram_def]
/-- Singular-value expansion `k⋆(U₁, U₂) = ∑_{i=1}^r σ_i(U₁ᵀ * U₂)^2`. -/
theorem reproducibleRank_eq_sum_sq_singularValue (U₁ U₂ : Matrix (Fin m) (Fin r) ℝ) :
    reproducibleRank U₁ U₂ = ∑ i : Fin r, (crossGram U₁ U₂).singularValue i ^ 2 := by
  rw [reproducibleRank_def]; exact norm_sq_eq_sum_singularValue_sq (crossGram U₁ U₂)
/-- For `r ≥ 1`, `reproducibleRank U₁ U₂ = r * subspaceOverlap U₁ U₂`. -/
theorem reproducibleRank_eq_mul_subspaceOverlap (hr : 1 ≤ r) (U₁ U₂ : Matrix (Fin m) (Fin r) ℝ) :
    reproducibleRank U₁ U₂ = (r : ℝ) * subspaceOverlap U₁ U₂ := by
  rw [reproducibleRank_def, subspaceOverlap_def, mul_div_cancel₀ _ (Nat.cast_pos.mpr hr).ne']
/-- For orthonormal frames, `reproducibleRank U₁ U₂` lies in `[0, r]`. -/
theorem reproducibleRank_bounds {U₁ U₂ : Matrix (Fin m) (Fin r) ℝ}
    (h₁ : U₁.IsOrthonormalCols) (h₂ : U₂.IsOrthonormalCols) :
    0 ≤ reproducibleRank U₁ U₂ ∧ reproducibleRank U₁ U₂ ≤ (r : ℝ) := by
  refine ⟨by rw [reproducibleRank_def]; exact sq_nonneg _, ?_⟩
  rw [reproducibleRank_eq_sum_sq_singularValue]
  exact (Finset.sum_le_sum fun (i : Fin r) _ ↦
    (by nlinarith [Matrix.singularValue_nonneg (crossGram U₁ U₂) i,
      singularValue_crossGram_le_one h₁ h₂ i] :
      (crossGram U₁ U₂).singularValue i ^ 2 ≤ (1 : ℝ))).trans_eq (by simp)
/-- For `r ≥ 1` and orthonormal frames, `subspaceOverlap U₁ U₂` lies in `[0, 1]`. -/
theorem subspaceOverlap_bounds (hr : 1 ≤ r) {U₁ U₂ : Matrix (Fin m) (Fin r) ℝ}
    (h₁ : U₁.IsOrthonormalCols) (h₂ : U₂.IsOrthonormalCols) :
    0 ≤ subspaceOverlap U₁ U₂ ∧ subspaceOverlap U₁ U₂ ≤ 1 := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have ⟨h0, hle⟩ := reproducibleRank_bounds h₁ h₂
  rw [subspaceOverlap_def, ← reproducibleRank_def]
  exact ⟨div_nonneg h0 hr_pos.le, (div_le_one hr_pos).mpr hle⟩
/-- Identity relating `Matrix.grassmannChordalDistSq` to `reproducibleRank`. -/
theorem grassmannChordalDistSq_eq_sub_reproducibleRank {U₁ U₂ : Matrix (Fin m) (Fin r) ℝ}
    (h₁ : U₁.IsOrthonormalCols) (h₂ : U₂.IsOrthonormalCols) :
    Matrix.grassmannChordalDistSq U₁ U₂ = 2 * (r : ℝ) - 2 * reproducibleRank U₁ U₂ := by
  rw [Matrix.grassmannChordalDistSq_eq_two_mul_card_sub h₁ h₂, Fintype.card_fin,
    reproducibleRank_def, crossGram_def]

/-- Fraction of squared Frobenius gradient norm `‖U * Uᵀ * G‖_F^2 / ‖G‖_F^2` captured by `U`. -/
noncomputable def energyCapture (U : Matrix (Fin m) (Fin r) ℝ) (G : Matrix (Fin m) (Fin n) ℝ) :
    ℝ := ‖U * Uᵀ * G‖ ^ 2 / ‖G‖ ^ 2
lemma energyCapture_def (U : Matrix (Fin m) (Fin r) ℝ) (G : Matrix (Fin m) (Fin n) ℝ) :
    energyCapture U G = ‖U * Uᵀ * G‖ ^ 2 / ‖G‖ ^ 2 := by unfold energyCapture; rfl
@[simp] lemma energyCapture_zero_right (U : Matrix (Fin m) (Fin r) ℝ) :
    energyCapture U (0 : Matrix (Fin m) (Fin n) ℝ) = 0 := by simp [energyCapture_def]
/-- Nonnegativity of `energyCapture`. -/
theorem energyCapture_nonneg (U : Matrix (Fin m) (Fin r) ℝ) (G : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ energyCapture U G := by rw [energyCapture_def]; exact div_nonneg (sq_nonneg _) (sq_nonneg _)
/-- For any orthonormal frame `U`, `energyCapture U G ≤ 1`. -/
theorem energyCapture_le_one {U : Matrix (Fin m) (Fin r) ℝ} (hU : U.IsOrthonormalCols)
    (G : Matrix (Fin m) (Fin n) ℝ) : energyCapture U G ≤ 1 := by
  rw [energyCapture_def]
  have hnorm : ‖U * Uᵀ * G‖ ≤ ‖G‖ :=
    (Matrix.frobenius_norm_mul_le_spectralNorm_mul (U * Uᵀ) G).trans <|
      (mul_le_mul_of_nonneg_right hU.spectralNorm_mul_transpose_self_le_one
        (norm_nonneg G)).trans_eq (one_mul _)
  exact div_le_one_of_le₀ (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) (sq_nonneg _)
/-- For an orthonormal frame `U`, `energyCapture U G` equals `‖Uᵀ * G‖_F^2 / ‖G‖_F^2`. -/
theorem energyCapture_eq_proj_div {U : Matrix (Fin m) (Fin r) ℝ} (hU : U.IsOrthonormalCols)
    (G : Matrix (Fin m) (Fin n) ℝ) : energyCapture U G = ‖Uᵀ * G‖ ^ 2 / ‖G‖ ^ 2 := by
  rw [energyCapture_def, Matrix.mul_assoc, hU.frobenius_norm_mul_left_eq]
/-- Right-`O(r)` invariance of `energyCapture` under orthogonal rotations of the basis `U`. -/
theorem energyCapture_mul_orthogonal (U : Matrix (Fin m) (Fin r) ℝ)
    (Q : Matrix.orthogonalGroup (Fin r) ℝ) (G : Matrix (Fin m) (Fin n) ℝ) :
    energyCapture (U * Q.1) G = energyCapture U G := by
  have hQQt : Q.1 * Q.1ᵀ = 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff.mp Q.2
  rw [energyCapture_def, energyCapture_def, show (U * Q.1) * (U * Q.1)ᵀ = U * Uᵀ by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Q.1 Q.1ᵀ Uᵀ, hQQt,
      Matrix.one_mul]]

private lemma norm_sq_eq_sum_norm_single_sq {k : ℕ} (M : Matrix (Fin n) (Fin k) ℝ) :
    ‖M‖ ^ 2 = ∑ j : Fin k, ‖M.toEuclideanLin (EuclideanSpace.single j 1)‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Pi.single_apply, sq]
private lemma proj_gram_comm_of_isTopLeftSingularBasis {G : Matrix (Fin m) (Fin n) ℝ}
    {U : Matrix (Fin m) (Fin r) ℝ} (hU : Matrix.IsTopLeftSingularBasis G r U) :
    U.orthonormalProjMat * (G * Gᵀ) = (G * Gᵀ) * U.orthonormalProjMat := by
  rw [Matrix.orthonormalProjMat_def]
  have hU_inv : U * Uᵀ * (G * Gᵀ * U) = G * Gᵀ * U := by
    refine Matrix.toEuclideanLin.injective (LinearMap.ext fun x ↦ ?_)
    have hmem : (G * Gᵀ * U).toEuclideanLin x ∈ LinearMap.range U.toEuclideanLin := by
      simpa only [mul_toEuclideanLin_apply] using hU.2.1 (U.toEuclideanLin x) ⟨x, rfl⟩
    rw [mul_toEuclideanLin_apply]
    change (LinearMap.toContinuousLinearMap (U * Uᵀ).toEuclideanLin) _ = _
    rw [hU.1.toEuclideanLin_mul_transpose_eq_starProjection]
    exact Submodule.starProjection_eq_self_iff.mpr hmem
  have hrhs : (U * Uᵀ) * (G * Gᵀ) * (U * Uᵀ) = (G * Gᵀ) * (U * Uᵀ) := by
    simpa only [Matrix.mul_assoc] using congrArg (· * Uᵀ) hU_inv
  have hlhs : (U * Uᵀ) * (G * Gᵀ) * (U * Uᵀ) = (U * Uᵀ) * (G * Gᵀ) := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc] using
      congrArg Matrix.transpose hrhs
  exact hlhs.symm.trans hrhs
private lemma rayleigh_le_of_isTopLeftSingularBasis (hr0 : r ≠ 0) {G : Matrix (Fin m) (Fin n) ℝ}
    {U U₀ : Matrix (Fin m) (Fin r) ℝ} (hU : Matrix.IsTopLeftSingularBasis G r U)
    (hU₀ : U₀.IsOrthonormalCols) : ‖Gᵀ * U₀‖ ^ 2 ≤ ‖Gᵀ * U‖ ^ 2 := by
  set P := U.orthonormalProjMat with hP_def; set Q := U.orthonormalComplProjMat
  set Q₀ := U₀.orthonormalComplProjMat; set H : Matrix (Fin m) (Fin m) ℝ := G * Gᵀ
  have htr {k : ℕ} (X : Matrix (Fin m) (Fin k) ℝ) : ‖Gᵀ * X‖ ^ 2 = (Xᵀ * H * X).trace := by
    rw [frobenius_norm_sq_eq_trace]; simp [H, Matrix.transpose_mul, Matrix.mul_assoc]
  have hPH : P * H = H * P := proj_gram_comm_of_isTopLeftSingularBasis hU
  have hPP : P * P = P := Matrix.orthonormalProjMat_mul_self hU.1
  have hPt : Pᵀ = P := Matrix.orthonormalProjMat_transpose U
  have hQt : Qᵀ = Q := Matrix.orthonormalComplProjMat_transpose U
  have hPHQ : P * H * Q = 0 := by
    rw [hPH, Matrix.mul_assoc H P Q, Matrix.orthonormalProjMat_mul_compl hU.1, Matrix.mul_zero]
  have hQHP : Q * H * P = 0 := by
    simpa only [H, Matrix.transpose_mul, Matrix.transpose_transpose, hPt, hQt, Matrix.mul_assoc,
      Matrix.transpose_zero] using congrArg Matrix.transpose hPHQ
  have hPHP_QHQ : P * H * P + Q * H * Q = H :=
    calc P * H * P + Q * H * Q
        = P * H * P + Q * H * P + (P * H * Q + Q * H * Q) := by rw [hQHP, hPHQ, add_zero, zero_add]
      _ = (P + Q) * H * (P + Q) := by simp only [Matrix.add_mul, Matrix.mul_add]
      _ = H := by rw [Matrix.orthonormalProjMat_add_compl, Matrix.one_mul, Matrix.mul_one]
  have hsplit₀ : ‖Gᵀ * U₀‖ ^ 2 = ‖Gᵀ * (P * U₀)‖ ^ 2 + ‖Gᵀ * (Q * U₀)‖ ^ 2 := by
    rw [htr U₀, htr (P * U₀), htr (Q * U₀), ← Matrix.trace_add]; congr 1
    conv_lhs => rw [← hPHP_QHQ]
    simp [Matrix.transpose_mul, hPt, hQt, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
  have hsplitU : ‖Gᵀ * U‖ ^ 2 = ‖Gᵀ * (P * U₀)‖ ^ 2 + ‖Gᵀ * (P * Q₀)‖ ^ 2 := by
    rw [htr U, htr (P * U₀), htr (P * Q₀)]
    have hU_tr : (Uᵀ * H * U).trace = (P * H * P).trace := by
      rw [Matrix.trace_mul_comm (Uᵀ * H) U, ← Matrix.mul_assoc U Uᵀ,
        ← Matrix.orthonormalProjMat_def U, ← hP_def]
      conv_lhs => rw [← hPP]
      rw [Matrix.mul_assoc P P H, Matrix.trace_mul_comm P (P * H)]
    have hterm {k : ℕ} (W : Matrix (Fin m) (Fin k) ℝ) :
        ((P * W)ᵀ * H * (P * W)).trace = ((P * H * P) * (W * Wᵀ)).trace := by
      rw [Matrix.transpose_mul, hPt, show Wᵀ * P * H * (P * W) = Wᵀ * (P * H * P * W) by
        simp only [Matrix.mul_assoc], Matrix.trace_mul_comm Wᵀ, Matrix.mul_assoc]
    have hpart₀ : U₀ * U₀ᵀ + Q₀ * Q₀ᵀ = 1 := by
      rw [Matrix.orthonormalComplProjMat_transpose U₀, Matrix.orthonormalComplProjMat_mul_self hU₀,
        ← Matrix.orthonormalProjMat_def U₀, Matrix.orthonormalProjMat_add_compl]
    rw [hU_tr, hterm U₀, hterm Q₀, ← Matrix.trace_add, ← Matrix.mul_add, hpart₀, Matrix.mul_one]
  have hup : ‖Gᵀ * (Q * U₀)‖ ^ 2 ≤ G.singularValue r ^ 2 * ‖Q * U₀‖ ^ 2 := by
    rw [norm_sq_eq_sum_norm_single_sq (Gᵀ * (Q * U₀)), norm_sq_eq_sum_norm_single_sq (Q * U₀),
      Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_; rw [mul_toEuclideanLin_apply]
    set y := (Q * U₀).toEuclideanLin (EuclideanSpace.single j 1)
    have hy : y ∈ (LinearMap.range U.toEuclideanLin)ᗮ := by
      rw [Submodule.mem_orthogonal]; rintro _ ⟨x, rfl⟩
      have hadj : U.toEuclideanLin.adjoint = Uᵀ.toEuclideanLin := by
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
          (Matrix.toEuclideanLin_conjTranspose_eq_adjoint U).symm
      rw [← LinearMap.adjoint_inner_right, hadj, ← mul_toEuclideanLin_apply, ← Matrix.mul_assoc,
        Matrix.transpose_stiefel_mul_orthonormalComplProjMat hU.1]; simp
    exact (pow_le_pow_left₀ (norm_nonneg _) (hU.2.2.2 y hy) 2).trans_eq (mul_pow _ _ _)
  have hlow : G.singularValue (r - 1) ^ 2 * ‖P * Q₀‖ ^ 2 ≤ ‖Gᵀ * (P * Q₀)‖ ^ 2 := by
    rw [norm_sq_eq_sum_norm_single_sq (Gᵀ * (P * Q₀)), norm_sq_eq_sum_norm_single_sq (P * Q₀),
      Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_; rw [mul_toEuclideanLin_apply Gᵀ (P * Q₀)]
    set x := (P * Q₀).toEuclideanLin (EuclideanSpace.single j 1)
    have h1 := hU.2.2.1 x ⟨(Uᵀ * Q₀).toEuclideanLin (EuclideanSpace.single j 1), by
      dsimp only [x, P]; rw [← mul_toEuclideanLin_apply, ← Matrix.mul_assoc,
        ← Matrix.orthonormalProjMat_def]⟩
    simp only [hr0, ↓reduceIte] at h1
    exact (mul_pow _ _ _).symm.trans_le
      (pow_le_pow_left₀ (mul_nonneg (Matrix.singularValue_nonneg _ _) (norm_nonneg _)) h1 2)
  have hnorm_eq : ‖Q * U₀‖ ^ 2 = ‖P * Q₀‖ ^ 2 := by
    have hPQ₀ : ‖P * Q₀‖ = ‖Q₀ * U‖ := by
      dsimp only [P, Q₀]
      rw [← frobenius_norm_transpose (U.orthonormalProjMat * U₀.orthonormalComplProjMat),
        Matrix.transpose_mul, Matrix.orthonormalComplProjMat_transpose,
        Matrix.orthonormalProjMat_transpose, Matrix.orthonormalProjMat_def, ← Matrix.mul_assoc,
        hU.1.frobenius_norm_mul_transpose_right]
    rw [hPQ₀, Matrix.norm_orthonormalComplProjMat_mul_stiefel_sq hU.1 hU₀,
      Matrix.norm_orthonormalComplProjMat_mul_stiefel_sq hU₀ hU.1,
      Matrix.grassmannChordalDistSq_comm]
  have hgap : G.singularValue r ^ 2 ≤ G.singularValue (r - 1) ^ 2 :=
    pow_le_pow_left₀ (Matrix.singularValue_nonneg _ _)
      (G.singularValue_antitone (Nat.sub_le r 1)) 2
  nlinarith [sq_nonneg ‖P * Q₀‖]
/-- When `U` is a top-`r` left singular basis of `G`, `energyCapture U G` equals the cumulative
squared singular-value energy fraction `(∑_{i=0}^{r-1} σ_i(G)^2) / ‖G‖_F^2`. -/
theorem energyCapture_of_isTopLeftSingularBasis {G : Matrix (Fin m) (Fin n) ℝ}
    {U : Matrix (Fin m) (Fin r) ℝ} (hU : Matrix.IsTopLeftSingularBasis G r U) :
    energyCapture U G = (∑ i : Fin r, G.singularValue i ^ 2) / ‖G‖ ^ 2 := by
  rw [energyCapture_eq_proj_div hU.1]; congr 1
  rw [← frobenius_norm_transpose (Uᵀ * G), Matrix.transpose_mul, Matrix.transpose_transpose]
  by_cases hr0 : r = 0
  · subst hr0; simp [norm_sq_eq_sum_singularValue_sq]
  refine le_antisymm ?_ ?_
  · rw [norm_sq_eq_sum_singularValue_sq (Gᵀ * U)]
    refine Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (Matrix.singularValue_nonneg _ i) ?_ 2
    have hsv : (Gᵀ * U).singularValue i = (Uᵀ * G).singularValue i := by
      rw [← (Uᵀ * G).singularValue_transpose i, Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [hsv, Matrix.singularValue_def, Matrix.singularValue_def,
      show (Uᵀ * G).toEuclideanLin = Uᵀ.toEuclideanLin ∘ₗ G.toEuclideanLin from
        LinearMap.ext (mul_toEuclideanLin_apply Uᵀ G)]
    refine (LinearMap.singularValues_comp_le Uᵀ.toEuclideanLin G.toEuclideanLin
      (c := 1) (fun y ↦ ?_) i).trans_eq (one_mul _)
    exact (Matrix.norm_toEuclideanLin_le_spectralNorm Uᵀ y).trans
      (mul_le_mul_of_nonneg_right (U.spectralNorm_transpose.trans_le hU.1.spectralNorm_le_one)
        (norm_nonneg y))
  · have hr_le : r ≤ m := by simpa using hU.1.card_le
    let b := Gᵀ.toEuclideanLin.rightSingularBasis
    let idx (j : Fin r) : Fin (finrank ℝ (EuclideanSpace ℝ (Fin m))) :=
      ⟨j.1, lt_of_lt_of_le j.2 (by rw [finrank_euclideanSpace_fin]; exact hr_le)⟩
    let U₀ : Matrix (Fin m) (Fin r) ℝ := Matrix.of fun i j ↦ (b (idx j)).ofLp i
    have hU₀ : U₀.IsOrthonormalCols := by
      rw [Matrix.isOrthonormalCols_iff]; ext j₁ j₂; rw [Matrix.one_apply]
      have hinner : (U₀ᵀ * U₀) j₁ j₂ = ⟪b (idx j₁), b (idx j₂)⟫_ℝ := by
        simp only [U₀, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
          PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      rw [hinner, orthonormal_iff_ite.mp b.orthonormal]; simp [idx, Fin.ext_iff]
    have hU₀_val : ‖Gᵀ * U₀‖ ^ 2 = ∑ j : Fin r, G.singularValue j ^ 2 := by
      rw [norm_sq_eq_sum_norm_single_sq (Gᵀ * U₀)]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hcol : U₀.toEuclideanLin (EuclideanSpace.single j 1) = b (idx j) := by
        ext i; simp [U₀, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [mul_toEuclideanLin_apply, hcol]; dsimp only [b]
      rw [Gᵀ.toEuclideanLin.norm_apply_rightSingularBasis (idx j),
        ← G.singularValue_transpose j, Matrix.singularValue_def]
    exact hU₀_val ▸ rayleigh_le_of_isTopLeftSingularBasis hr0 hU hU₀

end SubspaceGeometry

end Papers.arxiv_2607_05872
