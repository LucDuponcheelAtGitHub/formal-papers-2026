module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Danil Akhtiamov, Reza Ghane, Omead
   Pooladzandi, Babak Hassibi, "Implicit Bias and Convergence of Matrix Stochastic Mirror
   Descent", arXiv:2602.18997 (v2), https://arxiv.org/abs/2602.18997. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticApproximation.RobbinsSiegmund
public import Papers.arxiv_2602_18997.Identities

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# KKT Characterization and Asymptotic Implicit Bias of Matrix Stochastic Mirror Descent

KKT characterization, dual-span invariance, and asymptotic convergence
`W_t → W_*` (Theorem 1 Part 1) for
*Implicit Bias and Convergence of Matrix Stochastic Mirror Descent* (`arXiv:2602.18997v2`).

## Main declarations

- **Bregman projection & KKT optimality**: `isKKTPoint_iff_isMinOn_bregmanDivergence`,
  `existsUnique_bregmanProjection`.
- **Dual-space span invariant**: `gradient_batchLoss_mem_span_row`,
  `smd_gradient_sub_mem_span_row`.
- **Asymptotic convergence**: `tendsto_smd_of_tendsto_trainingObjective`,
  `tendsto_smd_of_periodic_batch_coverage`, `ae_tendsto_smd_of_condExp_unbiased`.

## Source correspondence

- `matrix_mirror_descent.tex`:
  - Section III (`L207–213`) and Section IV-A (`L313–317`):
    `tendsto_smd_of_tendsto_trainingObjective`, `tendsto_smd_of_periodic_batch_coverage`,
    `ae_tendsto_smd_of_condExp_unbiased`.
  - Section IV-B (`L320–353`): `isKKTPoint_iff_isMinOn_bregmanDivergence`,
    `existsUnique_bregmanProjection`, `gradient_batchLoss_mem_span_row`,
    `smd_gradient_sub_mem_span_row`.

## Formalization Notes

None for the statements and proofs in this file; see `README.md#formalization-notes`.
-/

public section

noncomputable section

open Filter Finset Set Topology MeasureTheory
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2602_18997

private abbrev FroMat (d k : ℕ) := Matrix (Fin d) (Fin k) ℝ

/-! ### Existence, Uniqueness, and KKT Characterization of the Bregman Projection -/

private lemma inner_gradient_eq_fderiv {d k : ℕ} (f : FroMat d k → ℝ) (V H : FroMat d k) :
    ⟪gradient f V, H⟫_ℝ = fderiv ℝ f V H := by
  rw [gradient, InnerProductSpace.toDual_symm_apply]
  have hmod : (@NormedSpace.toModule ℝ (FroMat d k) _ Matrix.frobeniusSeminormedAddCommGroup
      Matrix.frobeniusInnerProductSpace.toNormedSpace) = Matrix.module :=
    Module.ext (funext fun r ↦ funext fun A ↦ by
      apply ext_inner_left ℝ; intro B; rw [real_inner_comm]
      exact (Matrix.frobeniusInnerProductSpace.smul_left A B r).trans
        ((Matrix.frobenius_inner_smul_left r A B).symm.trans (real_inner_comm (r • A) B).symm))
  congr 2

private lemma bregmanDivergence_eq_inner {d k : ℕ}
    {f : FroMat d k → ℝ} {V : FroMat d k} (hf : DifferentiableAt ℝ f V) (U : FroMat d k) :
    bregmanDivergence f U V = f U - f V - ⟪gradient f V, U - V⟫_ℝ := by
  rw [bregmanDivergence_matrix_eq_trace hf U, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial]

private lemma continuous_bregmanDivergence_right {d k : ℕ} {ψ : FroMat d k → ℝ}
    (hψ_conv : ConvexOn ℝ Set.univ ψ) (hψ_diff : Differentiable ℝ ψ) (W_star : FroMat d k) :
    Continuous (fun W : FroMat d k ↦ bregmanDivergence ψ W_star W) := by
  simp_rw [fun W ↦ bregmanDivergence_eq_inner (hψ_diff W) W_star]
  exact (continuous_const.sub hψ_diff.continuous).sub
    ((continuous_gradient_of_convexOn hψ_conv hψ_diff).inner (continuous_const.sub continuous_id))

private lemma bregmanDivergence_psi_nonneg {d k : ℕ} {ψ : FroMat d k → ℝ} {ν : ℝ}
    (hν : 0 < ν) (hψ_diff : Differentiable ℝ ψ) (hψ_sc : StrongConvexOn Set.univ ν ψ)
    (U V : FroMat d k) : 0 ≤ bregmanDivergence ψ U V := by
  linarith [bregmanDivergence_ge_half_nu_norm_sq hψ_sc (hψ_diff V) U,
    show 0 ≤ (ν / 2) * ‖U - V‖ ^ 2 by positivity]

private lemma batchLoss_bregmanDivergence_nonneg {d k p B : ℕ}
    {S : LinearConstraintSystem d k p} {ℓ : Fin p → ℝ → ℝ} {μ : ℝ} (hℓ : LossAssumptions ℓ μ)
    (b : Fin B → Fin p) (U V : FroMat d k) : 0 ≤ bregmanDivergence (batchLoss S ℓ b) U V :=
  (convexOn_univ_iff_bregmanDivergence_nonneg (batchLoss_differentiable S hℓ.differentiable b)).1
    (batchLoss_convexOn S (fun i ↦ (hℓ.strongConvex i).convexOn fun _ ↦
      by have := hℓ.mu_pos; positivity) b) U V

private lemma hasDerivAt_bregmanDivergence_line {d k : ℕ}
    {ψ : FroMat d k → ℝ} (hψ_diff : Differentiable ℝ ψ) (W₀ W_star H : FroMat d k) :
    HasDerivAt (fun t : ℝ ↦ bregmanDivergence ψ (W_star + t • H) W₀)
      ⟪gradient ψ W_star - gradient ψ W₀, H⟫_ℝ 0 := by
  simp_rw [fun t : ℝ ↦ bregmanDivergence_eq_inner (hψ_diff W₀) (W_star + t • H)]
  have hγ : HasDerivAt (fun t : ℝ ↦ W_star + t • H) H 0 := by
    have h1 := (hasDerivAt_id (0 : ℝ)).smul_const H; rw [one_smul] at h1; exact h1.const_add W_star
  have hψ_line : HasDerivAt (fun t : ℝ ↦ ψ (W_star + t • H)) ⟪gradient ψ W_star, H⟫_ℝ 0 := by
    have hcomp : HasDerivAt (fun t : ℝ ↦ ψ (W_star + t • H)) (fderiv ℝ ψ W_star H) 0 :=
      (by simpa using (hψ_diff W_star).hasFDerivAt :
        HasFDerivAt ψ (fderiv ℝ ψ W_star) (W_star + (0 : ℝ) • H)).comp_hasDerivAt 0 hγ
    rwa [← inner_gradient_eq_fderiv ψ W_star H] at hcomp
  have hlin_eq : (fun t : ℝ ↦ ⟪gradient ψ W₀, W_star + t • H - W₀⟫_ℝ) =
      fun t ↦ ⟪gradient ψ W₀, W_star - W₀⟫_ℝ + t * ⟪gradient ψ W₀, H⟫_ℝ := funext fun t ↦ by
    rw [show W_star + t • H - W₀ = (W_star - W₀) + t • H by abel, inner_add_right]
    congr 1; rw [real_inner_comm, Matrix.frobenius_inner_smul_left, conj_trivial, real_inner_comm]
  have hlin : HasDerivAt (fun t : ℝ ↦ ⟪gradient ψ W₀, W_star + t • H - W₀⟫_ℝ)
      ⟪gradient ψ W₀, H⟫_ℝ 0 := by
    rw [hlin_eq]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const ⟪gradient ψ W₀, H⟫_ℝ).const_add
      ⟪gradient ψ W₀, W_star - W₀⟫_ℝ
  have htot := (hψ_line.sub_const (ψ W₀)).sub hlin; rwa [← inner_sub_left] at htot

private def toEucVec {d k : ℕ} : FroMat d k ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d × Fin k) where
  toFun W := WithLp.toLp 2 (fun ij : Fin d × Fin k ↦ W ij.1 ij.2)
  invFun x := Matrix.of fun i j ↦ x.ofLp (i, j)
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

private lemma mem_span_row_of_orthogonal_inner_zero {d k p : ℕ}
    (S : LinearConstraintSystem d k p) (G : FroMat d k)
    (hG : ∀ H : FroMat d k, (∀ i : Fin p, ⟪S.row i, H⟫_ℝ = 0) → ⟪G, H⟫_ℝ = 0) :
    G ∈ Submodule.span ℝ (Set.range S.row) := by
  have h_in : ∀ U V : FroMat d k, ⟪toEucVec U, toEucVec V⟫_ℝ = ⟪U, V⟫_ℝ := fun U V ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.frobenius_real_inner_eq_sum_mul,
      dotProduct, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by simp [toEucVec, mul_comm]
  have hG_orth : toEucVec G ∈ (Submodule.span ℝ (Set.range (fun i ↦ toEucVec (S.row i))))ᗮᗮ := by
    rw [Submodule.mem_orthogonal]; intro h hh
    rw [real_inner_comm, ← toEucVec.apply_symm_apply h, h_in]
    exact hG (toEucVec.symm h) fun i ↦ by
      rw [← h_in, toEucVec.apply_symm_apply]
      exact hh (toEucVec (S.row i)) (Submodule.subset_span ⟨i, rfl⟩)
  rw [Submodule.orthogonal_orthogonal] at hG_orth
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hG_orth
  exact (Submodule.mem_span_range_iff_exists_fun ℝ).mpr ⟨c, by
    simpa only [map_sum, map_smul, LinearEquiv.symm_apply_apply] using congrArg toEucVec.symm hc⟩

private lemma trace_grad_sub_eq_zero {d k p : ℕ} (S : LinearConstraintSystem d k p)
    {W_star W : FroMat d k} (hW_star : S.IsFeasible W_star) (hW : S.IsFeasible W)
    {G₀ G₁ : FroMat d k} (lam : Fin p → ℝ) (hlam : G₁ - G₀ = ∑ i : Fin p, lam i • S.row i) :
    ((G₀ - G₁)ᵀ * (W - W_star)).trace = 0 := by
  rw [show G₀ - G₁ = -(G₁ - G₀) by abel, Matrix.transpose_neg, Matrix.neg_mul, Matrix.trace_neg,
    ← Matrix.conjTranspose_eq_transpose_of_trivial,
    ← Matrix.frobenius_inner_eq_trace_conjTranspose_mul, hlam, S.inner_sum_smul_row, neg_eq_zero]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [show S.op (W - W_star) i = 0 by
    rw [← S.linearMap_apply, map_sub, S.linearMap_apply, S.linearMap_apply,
      (S.isFeasible_iff).mp hW, (S.isFeasible_iff).mp hW_star, Pi.sub_apply, sub_self], mul_zero]

/-- **First-order KKT characterization of the Bregman projection**:
`W_*` is a KKT point iff `W_*` minimizes `W ↦ D_ψ(W, W₀)` over `{W : 𝒜(W) = b}`. -/
theorem isKKTPoint_iff_isMinOn_bregmanDivergence {d k p : ℕ}
    {S : LinearConstraintSystem d k p}
    {ψ : Matrix (Fin d) (Fin k) ℝ → ℝ} {ℓ : Fin p → ℝ → ℝ} {ν μ η : ℝ}
    (hAssm : Assumptions1To4 S ψ ℓ ν μ η) (W₀ W_star : Matrix (Fin d) (Fin k) ℝ) :
    IsKKTPoint S ψ W₀ W_star ↔
      S.IsFeasible W_star ∧
        ∀ W : Matrix (Fin d) (Fin k) ℝ, S.IsFeasible W →
          bregmanDivergence ψ W_star W₀ ≤ bregmanDivergence ψ W W₀ := by
  rw [isKKTPoint_iff]; constructor
  · rintro ⟨hW_star, lam, hlam⟩; refine ⟨hW_star, fun W hW ↦ ?_⟩
    linarith [bregmanDivergence_three_point_trace (hAssm.psi_differentiable W_star)
      (hAssm.psi_differentiable W₀) W, trace_grad_sub_eq_zero S hW_star hW lam hlam,
      bregmanDivergence_psi_nonneg hAssm.nu_pos hAssm.psi_differentiable hAssm.psi_strongConvex
        W W_star]
  · rintro ⟨hW_star, hmin⟩
    obtain ⟨lam, hlam⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp
      (mem_span_row_of_orthogonal_inner_zero S (gradient ψ W_star - gradient ψ W₀) fun H hH ↦ by
        have hH_feas : ∀ t : ℝ, S.IsFeasible (W_star + t • H) := fun t ↦ by
          rw [S.isFeasible_iff, ← S.linearMap_apply, map_add, map_smul, S.linearMap_apply,
            S.linearMap_apply, (S.isFeasible_iff).mp hW_star]; ext i; simp [hH i]
        have hloc : IsLocalMin (fun t : ℝ ↦ bregmanDivergence ψ (W_star + t • H) W₀) 0 :=
          Filter.Eventually.of_forall fun t ↦ by simpa using hmin (W_star + t • H) (hH_feas t)
        exact hloc.hasDerivAt_eq_zero
          (hasDerivAt_bregmanDivergence_line hAssm.psi_differentiable W₀ W_star H))
    exact ⟨hW_star, lam, hlam.symm⟩

/-- **Existence and uniqueness of the Bregman projection** onto `{W : 𝒜(W) = b}`. -/
theorem existsUnique_bregmanProjection {d k p : ℕ}
    {S : LinearConstraintSystem d k p}
    {ψ : Matrix (Fin d) (Fin k) ℝ → ℝ} {ℓ : Fin p → ℝ → ℝ} {ν μ η : ℝ}
    (hAssm : Assumptions1To4 S ψ ℓ ν μ η) (W₀ : Matrix (Fin d) (Fin k) ℝ) :
    ∃! W_star : Matrix (Fin d) (Fin k) ℝ,
      S.IsFeasible W_star ∧
        ∀ W : Matrix (Fin d) (Fin k) ℝ, S.IsFeasible W →
          bregmanDivergence ψ W_star W₀ ≤ bregmanDivergence ψ W W₀ := by
  obtain ⟨W_feas, hW_feas⟩ := hAssm.feasible
  let f : FroMat d k → ℝ := fun W ↦ bregmanDivergence ψ W W₀
  have hf_cont : Continuous f := by
    simp_rw [f, bregmanDivergence_eq_inner (hAssm.psi_differentiable W₀)]
    exact (hAssm.psi_differentiable.continuous.sub continuous_const).sub
      (continuous_const.inner (continuous_id.sub continuous_const))
  have hfeas_closed : IsClosed {W : FroMat d k | S.IsFeasible W} :=
    (show {W : FroMat d k | S.IsFeasible W} = S.linearMap ⁻¹' {S.rhs} by ext W; simp) ▸
      isClosed_singleton.preimage S.linearMap.continuous_of_finiteDimensional
  have hK_sub : {W | S.IsFeasible W ∧ f W ≤ f W_feas} ⊆
      Metric.closedBall W₀ (Real.sqrt (2 * f W_feas / ν)) := fun W hW ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hlb := bregmanDivergence_ge_half_nu_norm_sq hAssm.psi_strongConvex
      (hAssm.psi_differentiable W₀) W
    exact (Real.sqrt_sq (norm_nonneg _)).symm.le.trans (Real.sqrt_le_sqrt
      (by rw [le_div_iff₀ hAssm.nu_pos]; linarith [hW.2]))
  obtain ⟨W_star, hW_star_mem, hW_star_min⟩ := ((isCompact_closedBall W₀ _).of_isClosed_subset
    (hfeas_closed.inter (isClosed_le hf_cont continuous_const)) hK_sub).exists_isMinOn
    ⟨W_feas, hW_feas, le_rfl⟩ hf_cont.continuousOn
  have hmin_star : ∀ W : FroMat d k, S.IsFeasible W → f W_star ≤ f W := fun W hW ↦
    if hle : f W ≤ f W_feas then hW_star_min ⟨hW, hle⟩
    else (hW_star_min ⟨hW_feas, le_rfl⟩).trans (le_of_not_ge hle)
  refine ⟨W_star, ⟨hW_star_mem.1, hmin_star⟩, fun W₁ hW₁ ↦ ?_⟩
  obtain ⟨_, lam, hlam⟩ := isKKTPoint_iff.mp
    ((isKKTPoint_iff_isMinOn_bregmanDivergence hAssm W₀ W_star).mpr ⟨hW_star_mem.1, hmin_star⟩)
  have hsq_le : (ν / 2) * ‖W₁ - W_star‖ ^ 2 ≤ 0 := by
    linarith [hW₁.2 _ hW_star_mem.1, bregmanDivergence_three_point_trace
      (hAssm.psi_differentiable W_star) (hAssm.psi_differentiable W₀) W₁,
      trace_grad_sub_eq_zero S hW_star_mem.1 hW₁.1 lam hlam,
      bregmanDivergence_ge_half_nu_norm_sq hAssm.psi_strongConvex (hAssm.psi_differentiable W_star)
        W₁]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
    (nonpos_of_mul_nonpos_right hsq_le (half_pos hAssm.nu_pos)) (sq_nonneg _))))

/-! ### Dual-Space Span Invariant of Matrix SMD -/

private lemma gradient_batchLoss_eq {d k p B : ℕ}
    (S : LinearConstraintSystem d k p) {ℓ : Fin p → ℝ → ℝ}
    (hℓ : ∀ i, Differentiable ℝ (ℓ i)) (batch : Fin B → Fin p) (W : FroMat d k) :
    gradient (batchLoss S ℓ batch) W =
      (1 / (B : ℝ)) • ∑ j : Fin B,
        (deriv (ℓ (batch j)) (S.op W (batch j) - S.rhs (batch j))) • S.row (batch j) := by
  let L_op : Fin B → (FroMat d k →L[ℝ] ℝ) := fun j ↦ LinearMap.mkContinuous
    { toFun := fun X ↦ S.op X (batch j)
      map_add' := fun U V ↦ by simp [inner_add_right]
      map_smul' := fun c U ↦ by simp [mul_assoc, Finset.mul_sum] }
    ‖S.row (batch j)‖ fun X ↦ by dsimp; rw [S.op_apply]; exact abs_real_inner_le_norm _ X
  have htot : HasFDerivAt (batchLoss S ℓ batch) ((1 / (B : ℝ)) • ∑ j : Fin B,
      (deriv (ℓ (batch j)) (S.op W (batch j) - S.rhs (batch j))) • L_op j) W := by
    rw [show batchLoss S ℓ batch = fun X ↦ (1 / (B : ℝ)) * ∑ j : Fin B,
      ℓ (batch j) (S.op X (batch j) - S.rhs (batch j)) from funext (batchLoss_def S ℓ batch)]
    exact (HasFDerivAt.fun_sum fun j _ ↦ (hℓ (batch j) _).hasDerivAt.comp_hasFDerivAt W
      ((L_op j).hasFDerivAt.sub_const _)).const_mul (1 / (B : ℝ))
  apply ext_inner_right ℝ; intro H; rw [inner_gradient_eq_fderiv, htot.fderiv]
  simp only [smul_apply, sum_apply, smul_eq_mul, Matrix.frobenius_inner_smul_left, conj_trivial,
    sum_inner]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show L_op j H = S.op H (batch j) from rfl, S.op_apply H _]

/-- Every mini-batch gradient `∇ℒ_t(W)` lies in `span {a_1, ..., a_p}`. -/
theorem gradient_batchLoss_mem_span_row {d k p B : ℕ}
    (S : LinearConstraintSystem d k p) {ℓ : Fin p → ℝ → ℝ}
    (hℓ : ∀ i, Differentiable ℝ (ℓ i)) (batch : Fin B → Fin p) (W : Matrix (Fin d) (Fin k) ℝ) :
    gradient (batchLoss S ℓ batch) W ∈ Submodule.span ℝ (Set.range S.row) := by
  rw [gradient_batchLoss_eq S hℓ batch W]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨batch j, rfl⟩))

/-- Along Matrix SMD from `W₀`, `∇ψ(W_t) - ∇ψ(W₀) ∈ span {a_1, ..., a_p}` for all `t`. -/
theorem smd_gradient_sub_mem_span_row {d k p B : ℕ}
    {S : LinearConstraintSystem d k p}
    {ψ : Matrix (Fin d) (Fin k) ℝ → ℝ} {ℓ : Fin p → ℝ → ℝ} {η : ℝ}
    (hℓ : ∀ i, Differentiable ℝ (ℓ i))
    {batch : ℕ → Fin B → Fin p} {W₀ : Matrix (Fin d) (Fin k) ℝ}
    {W_seq : ℕ → Matrix (Fin d) (Fin k) ℝ}
    (htraj : IsMatrixSMDTrajectory ψ η (fun t ↦ batchLoss S ℓ (batch t)) W₀ W_seq) (t : ℕ) :
    gradient ψ (W_seq t) - gradient ψ W₀ ∈ Submodule.span ℝ (Set.range S.row) := by
  rw [isMatrixSMDTrajectory_iff] at htraj
  induction t with
  | zero => rw [htraj.1, sub_self]; exact Submodule.zero_mem _
  | succ t ih =>
    rw [show gradient ψ (W_seq (t + 1)) - gradient ψ W₀ =
      (gradient ψ (W_seq t) - gradient ψ W₀) -
        η • gradient (batchLoss S ℓ (batch t)) (W_seq t) by
      rw [isMatrixSMDStep_iff.mp (htraj.2 t)]; abel]
    exact Submodule.sub_mem _ ih
      (Submodule.smul_mem _ _ (gradient_batchLoss_mem_span_row S hℓ (batch t) (W_seq t)))

/-! ### Asymptotic Convergence to the Bregman Projection (Theorem 1, Part 1) -/

private lemma tendsto_finset_sum_zero {ι α : Type*} (s : Finset ι) {f : ι → α → ℝ}
    {l : Filter α} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 0)) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i s hi ih =>
    simpa [Finset.sum_insert hi] using (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- If `ℒ(W_t) → 0` along a Matrix SMD trajectory, then `W_t → W_*`. -/
theorem tendsto_smd_of_tendsto_trainingObjective {d k p B : ℕ}
    {S : LinearConstraintSystem d k p}
    {ψ : Matrix (Fin d) (Fin k) ℝ → ℝ} {ℓ : Fin p → ℝ → ℝ} {ν μ η : ℝ}
    (hAssm : Assumptions1To4 S ψ ℓ ν μ η) (hp : 0 < p) (hB : 0 < B)
    {batch : ℕ → Fin B → Fin p} {W₀ W_star : Matrix (Fin d) (Fin k) ℝ}
    {W_seq : ℕ → Matrix (Fin d) (Fin k) ℝ}
    (hW_star : S.IsFeasible W_star ∧
      ∀ W : Matrix (Fin d) (Fin k) ℝ, S.IsFeasible W →
        bregmanDivergence ψ W_star W₀ ≤ bregmanDivergence ψ W W₀)
    (htraj : IsMatrixSMDTrajectory ψ η (fun t ↦ batchLoss S ℓ (batch t)) W₀ W_seq)
    (hobj : Tendsto (fun t ↦ trainingObjective S ℓ (W_seq t)) atTop (𝓝 0)) :
    Tendsto W_seq atTop (𝓝 W_star) := by
  have _ : TopologicalSpace.PseudoMetrizableSpace (FroMat d k) :=
    @UniformSpace.pseudoMetrizableSpace _ Matrix.frobeniusNormedAddCommGroup.toUniformSpace
      inferInstance
  refine (isCompact_bregmanSublevel hAssm.nu_pos hAssm.psi_differentiable hAssm.psi_strongConvex
    W_star W₀).tendsto_nhds_of_unique_mapClusterPt
    (Filter.Eventually.of_forall (smd_iterate_mem_bregmanSublevel hAssm hB htraj hW_star.1)) ?_
  intro W_inf _ hcl; obtain ⟨φ, hφ_mono, hφ_lim⟩ := hcl.tendsto_subseq
  have hobj_inf : trainingObjective S ℓ W_inf = 0 := tendsto_nhds_unique
    (((trainingObjective_differentiable S hAssm.loss.differentiable).continuous.tendsto W_inf).comp
      hφ_lim) (hobj.comp hφ_mono.tendsto_atTop)
  have hW_inf_feas : S.IsFeasible W_inf := by
    rw [S.isFeasible_iff]; ext i
    have hlb := trainingObjective_ge_norm_sq S hAssm.loss hp W_inf; rw [hobj_inf] at hlb
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm ((Finset.single_le_sum
      (f := fun j : Fin p ↦ (S.op W_inf j - S.rhs j) ^ 2) (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ i)).trans (nonpos_of_mul_nonpos_right hlb
      (by have := hAssm.loss.mu_pos; positivity))) (sq_nonneg _)))
  have hgrad_cont : Continuous (fun W : FroMat d k ↦ gradient ψ W - gradient ψ W₀) :=
    (continuous_gradient_of_convexOn (hAssm.psi_strongConvex.convexOn fun _ ↦ by
      have := hAssm.nu_pos; positivity) hAssm.psi_differentiable).sub continuous_const
  obtain ⟨lam, hlam⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp
    ((Submodule.isClosed_of_finiteDimensional _).mem_of_tendsto ((hgrad_cont.tendsto W_inf).comp
      hφ_lim) (Filter.Eventually.of_forall fun m ↦
        smd_gradient_sub_mem_span_row hAssm.loss.differentiable htraj (φ m)))
  obtain ⟨_, _, huniq⟩ := existsUnique_bregmanProjection hAssm W₀
  exact (huniq W_inf ((isKKTPoint_iff_isMinOn_bregmanDivergence hAssm W₀ W_inf).1
    (by rw [isKKTPoint_iff]; exact ⟨hW_inf_feas, lam, hlam.symm⟩))).trans
    (huniq W_star hW_star).symm

private lemma smd_one_step_batch_bregman {d k p B : ℕ}
    {S : LinearConstraintSystem d k p} {ψ : FroMat d k → ℝ} {ℓ : Fin p → ℝ → ℝ} {ν μ η : ℝ}
    (hAssm : Assumptions1To4 S ψ ℓ ν μ η) (hB : 0 < B)
    {batch : Fin B → Fin p} {W_prev W_next W_star : FroMat d k}
    (hstep : IsMatrixSMDStep ψ η (batchLoss S ℓ batch) W_prev W_next)
    (hW_star : S.IsFeasible W_star) :
    bregmanDivergence ψ W_star W_next + η * bregmanDivergence (batchLoss S ℓ batch) W_star W_prev ≤
      bregmanDivergence ψ W_star W_prev := by
  have hDstep : 0 ≤ bregmanDivergence (fun X ↦ ψ X - η * batchLoss S ℓ batch X) W_next W_prev :=
    (convexOn_univ_iff_bregmanDivergence_nonneg (hAssm.psi_differentiable.sub
      ((batchLoss_differentiable S hAssm.loss.differentiable batch).const_mul η))).1
      (hAssm.step_convex hB batch) W_next W_prev
  linarith [smd_bregman_identity (hAssm.psi_differentiable W_prev)
    (hAssm.psi_differentiable W_next) hAssm.loss hstep hW_star,
    mul_nonneg hAssm.eta_pos.le (batchLoss_nonneg S hAssm.loss.nonneg batch W_next)]

private lemma bregmanDivergence_batchLoss_ge_sq_sum {d k p B : ℕ}
    {S : LinearConstraintSystem d k p} {ℓ : Fin p → ℝ → ℝ} {μ : ℝ}
    (hℓ : LossAssumptions ℓ μ) (batch : Fin B → Fin p)
    {W_star : FroMat d k} (W : FroMat d k) (hW_star : S.IsFeasible W_star) :
    (μ / (2 * (B : ℝ))) * ∑ j : Fin B, (S.op W (batch j) - S.rhs (batch j)) ^ 2 ≤
      bregmanDivergence (batchLoss S ℓ batch) W_star W := by
  rw [bregmanDivergence_matrix_eq_trace (batchLoss_differentiable S hℓ.differentiable batch W)
      W_star, batchLoss_eq_zero_of_isFeasible hℓ.zero_at_zero batch hW_star, zero_sub,
    batchLoss_apply, gradient_batchLoss_eq S hℓ.differentiable batch W, Matrix.transpose_smul,
    Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Matrix.transpose_sum, Matrix.sum_mul,
    Matrix.trace_sum]
  have hsum_le : ∑ j : Fin B, (μ / 2) * (S.op W (batch j) - S.rhs (batch j)) ^ 2 ≤
      - ∑ j : Fin B, ℓ (batch j) (S.op W (batch j) - S.rhs (batch j)) -
        ∑ j : Fin B, (((deriv (ℓ (batch j)) (S.op W (batch j) - S.rhs (batch j))) •
          S.row (batch j))ᵀ * (W_star - W)).trace := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]; refine Finset.sum_le_sum fun j _ ↦ ?_
    have htan := (strongConvexOn_iff_tangent_le_of_hasFDerivWithinAt convex_univ
      (fun z _ ↦ ((hℓ.differentiable (batch j) z).hasFDerivAt).hasFDerivWithinAt)).1
      (hℓ.strongConvex (batch j)) 0 (mem_univ 0) (S.op W (batch j) - S.rhs (batch j)) (mem_univ _)
    rw [hℓ.zero_at_zero (batch j), fderiv_eq_smul_deriv, smul_eq_mul, Real.norm_eq_abs,
      sq_abs, zero_sub, neg_sq] at htan
    have hop_sub : S.op (W_star - W) (batch j) = -(S.op W (batch j) - S.rhs (batch j)) := by
      rw [← S.linearMap_apply, map_sub, S.linearMap_apply, S.linearMap_apply,
        (S.isFeasible_iff).mp hW_star, Pi.sub_apply]; ring
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      ← Matrix.conjTranspose_eq_transpose_of_trivial,
      ← Matrix.frobenius_inner_eq_trace_conjTranspose_mul, ← S.op_apply, hop_sub]
    linarith
  rw [← Finset.mul_sum] at hsum_le
  linarith [mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ 1 / (B : ℝ)),
    show (1 / (B : ℝ)) * ((μ / 2) * ∑ j : Fin B, (S.op W (batch j) - S.rhs (batch j)) ^ 2) =
      (μ / (2 * (B : ℝ))) * ∑ j : Fin B, (S.op W (batch j) - S.rhs (batch j)) ^ 2 by ring]

private lemma norm_step_sub_le_grad_norm {d k : ℕ}
    {ψ L : FroMat d k → ℝ} {ν η : ℝ} (hν : 0 < ν) (hη : 0 < η) (hψ_diff : Differentiable ℝ ψ)
    (hψ_sc : StrongConvexOn Set.univ ν ψ) {W_prev W_next : FroMat d k}
    (hstep : IsMatrixSMDStep ψ η L W_prev W_next) :
    ‖W_next - W_prev‖ ≤ (η / ν) * ‖gradient L W_prev‖ := by
  have h1 := bregmanDivergence_ge_half_nu_norm_sq hψ_sc (hψ_diff W_prev) W_next
  have h2 := bregmanDivergence_ge_half_nu_norm_sq hψ_sc (hψ_diff W_next) W_prev
  rw [norm_sub_rev] at h2; rw [isMatrixSMDStep_iff] at hstep
  have hsum : bregmanDivergence ψ W_next W_prev + bregmanDivergence ψ W_prev W_next =
      -η * ⟪gradient L W_prev, W_next - W_prev⟫_ℝ := by
    rw [bregmanDivergence_eq_inner (hψ_diff W_prev), bregmanDivergence_eq_inner (hψ_diff W_next),
      show W_prev - W_next = -(W_next - W_prev) by abel, inner_neg_right]
    have hsi : ⟪gradient ψ W_next - gradient ψ W_prev, W_next - W_prev⟫_ℝ =
        -η * ⟪gradient L W_prev, W_next - W_prev⟫_ℝ := by
      rw [hstep, sub_sub_cancel_left, inner_neg_left, Matrix.frobenius_inner_smul_left,
        conj_trivial]; ring
    rw [inner_sub_left] at hsi; linarith
  have hle_inner := (neg_le_abs _).trans (abs_real_inner_le_norm (gradient L W_prev)
    (W_next - W_prev))
  have hquad : ν * ‖W_next - W_prev‖ ^ 2 ≤ η * ‖gradient L W_prev‖ * ‖W_next - W_prev‖ := by
    nlinarith [hη.le]
  by_cases hzero : ‖W_next - W_prev‖ = 0
  · rw [hzero]; positivity
  · rw [div_mul_eq_mul_div, le_div_iff₀' hν]
    exact le_of_mul_le_mul_left (by linarith [sq ‖W_next - W_prev‖])
      (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero))

private lemma tendsto_batch_residual_of_bregman_tendsto {d k p B : ℕ}
    {S : LinearConstraintSystem d k p} {ψ : FroMat d k → ℝ} {ℓ : Fin p → ℝ → ℝ} {ν μ η : ℝ}
    (hAssm : Assumptions1To4 S ψ ℓ ν μ η) (hB : 0 < B)
    {batch : ℕ → Fin B → Fin p} {W₀ W_star : FroMat d k} {W_seq : ℕ → FroMat d k}
    (hW_star : S.IsFeasible W_star)
    (htraj : IsMatrixSMDTrajectory ψ η (fun t ↦ batchLoss S ℓ (batch t)) W₀ W_seq) :
    ∀ j : Fin B, Tendsto (fun t : ℕ ↦ S.op (W_seq t) (batch t j) - S.rhs (batch t j)) atTop (𝓝 0) :=
  fun j ↦ by
  have hsum_D : Summable (fun t : ℕ ↦
      bregmanDivergence (batchLoss S ℓ (batch t)) W_star (W_seq t)) := by
    refine summable_of_sum_range_le (fun t ↦ batchLoss_bregmanDivergence_nonneg hAssm.loss _ _ _)
      (c := bregmanDivergence ψ W_star W₀ / η) fun T ↦ ?_
    rw [le_div_iff₀' hAssm.eta_pos]
    have htel : bregmanDivergence ψ W_star (W_seq T) +
        η * ∑ t ∈ Finset.range T, bregmanDivergence (batchLoss S ℓ (batch t)) W_star (W_seq t) ≤
        bregmanDivergence ψ W_star W₀ := by
      induction T with
      | zero => simp [(isMatrixSMDTrajectory_iff.mp htraj).1]
      | succ T ih =>
        rw [Finset.sum_range_succ, mul_add]
        linarith [smd_one_step_batch_bregman hAssm hB ((isMatrixSMDTrajectory_iff.mp htraj).2 T)
          hW_star]
    linarith [bregmanDivergence_psi_nonneg hAssm.nu_pos hAssm.psi_differentiable
      hAssm.psi_strongConvex W_star (W_seq T)]
  have hc : 0 < μ / (2 * (B : ℝ)) := by have := hAssm.loss.mu_pos; positivity
  have hsq_lim : Tendsto (fun t : ℕ ↦
      (S.op (W_seq t) (batch t j) - S.rhs (batch t j)) ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ sq_nonneg _) (fun t ↦ (Finset.single_le_sum
      (f := fun j' : Fin B ↦ (S.op (W_seq t) (batch t j') - S.rhs (batch t j')) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans ((le_div_iff₀' hc).mpr
        (bregmanDivergence_batchLoss_ge_sq_sum hAssm.loss (batch t) (W_seq t) hW_star)))
      (by simpa using hsum_D.tendsto_atTop_zero.div_const (μ / (2 * (B : ℝ))))
  rw [tendsto_zero_iff_norm_tendsto_zero] at hsq_lim ⊢
  simpa [Real.norm_eq_abs, Real.sqrt_sq_eq_abs] using hsq_lim.sqrt

private lemma tendsto_block_step_norm_zero {d k : ℕ}
    (W_seq : ℕ → FroMat d k) (T₀ : ℕ) (hT₀ : 0 < T₀)
    (hstep_lim : Tendsto (fun t : ℕ ↦ ‖W_seq (t + 1) - W_seq t‖) atTop (𝓝 0)) (s : ℕ) :
    Tendsto (fun m : ℕ ↦ ‖W_seq (m * T₀ + s) - W_seq (m * T₀)‖) atTop (𝓝 0) := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hcomp : Tendsto (fun m ↦ ‖W_seq (m * T₀ + s + 1) - W_seq (m * T₀ + s)‖) atTop (𝓝 0) :=
      hstep_lim.comp (tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun m hm ↦
        hm.trans ((Nat.le_mul_of_pos_right m hT₀).trans (Nat.le_add_right _ _))⟩)
    have htri : ∀ m : ℕ, ‖W_seq (m * T₀ + (s + 1)) - W_seq (m * T₀)‖ ≤
        ‖W_seq (m * T₀ + s) - W_seq (m * T₀)‖ + ‖W_seq (m * T₀ + s + 1) - W_seq (m * T₀ + s)‖ :=
      fun m ↦ by
        rw [show W_seq (m * T₀ + (s + 1)) - W_seq (m * T₀) = (W_seq (m * T₀ + s) - W_seq (m * T₀)) +
          (W_seq (m * T₀ + s + 1) - W_seq (m * T₀ + s)) by rw [Nat.add_assoc]; abel]
        exact norm_add_le _ _
    exact squeeze_zero (fun _ ↦ norm_nonneg _) htri (by simpa only [add_zero] using ih.add hcomp)

private lemma abs_op_sub_rhs_block_le {d k p B T₀ : ℕ}
    (S : LinearConstraintSystem d k p) (batch : ℕ → Fin B → Fin p)
    (W_seq : ℕ → FroMat d k) (i : Fin p) (t m s₀ : ℕ) (j₀ : Fin B) (hs₀ : s₀ < T₀)
    (hbatch_eq : batch (m * T₀ + s₀) j₀ = i) :
    |S.op (W_seq t) i - S.rhs i| ≤
      ‖S.row i‖ * (∑ s ∈ Finset.range T₀, ‖W_seq (m * T₀ + s) - W_seq (m * T₀)‖) +
      ‖S.row i‖ * ‖W_seq t - W_seq (m * T₀)‖ +
      ∑ j : Fin B, |S.op (W_seq (m * T₀ + s₀)) (batch (m * T₀ + s₀) j) -
        S.rhs (batch (m * T₀ + s₀) j)| := by
  have hop : ∀ U V : FroMat d k, |S.op U i - S.op V i| ≤ ‖S.row i‖ * ‖U - V‖ := fun U V ↦ by
    rw [S.op_apply, S.op_apply, ← inner_sub_right]; exact abs_real_inner_le_norm _ _
  have h2 : |S.op (W_seq (m * T₀)) i - S.op (W_seq (m * T₀ + s₀)) i| ≤
      ‖S.row i‖ * ∑ s ∈ Finset.range T₀, ‖W_seq (m * T₀ + s) - W_seq (m * T₀)‖ :=
    (hop _ _).trans <| by
      rw [norm_sub_rev]; exact mul_le_mul_of_nonneg_left (Finset.single_le_sum
        (f := fun s ↦ ‖W_seq (m * T₀ + s) - W_seq (m * T₀)‖) (fun _ _ ↦ norm_nonneg _)
        (Finset.mem_range.mpr hs₀)) (norm_nonneg _)
  have ha1 := abs_add_le (S.op (W_seq t) i - S.op (W_seq (m * T₀)) i)
    ((S.op (W_seq (m * T₀)) i - S.op (W_seq (m * T₀ + s₀)) i) +
      (S.op (W_seq (m * T₀ + s₀)) (batch (m * T₀ + s₀) j₀) - S.rhs (batch (m * T₀ + s₀) j₀)))
  have ha2 := abs_add_le (S.op (W_seq (m * T₀)) i - S.op (W_seq (m * T₀ + s₀)) i)
    (S.op (W_seq (m * T₀ + s₀)) (batch (m * T₀ + s₀) j₀) - S.rhs (batch (m * T₀ + s₀) j₀))
  rw [show S.op (W_seq t) i - S.rhs i = (S.op (W_seq t) i - S.op (W_seq (m * T₀)) i) +
    ((S.op (W_seq (m * T₀)) i - S.op (W_seq (m * T₀ + s₀)) i) +
    (S.op (W_seq (m * T₀ + s₀)) (batch (m * T₀ + s₀) j₀) - S.rhs (batch (m * T₀ + s₀) j₀))) by
    rw [hbatch_eq]; ring]
  linarith [hop (W_seq t) (W_seq (m * T₀)), Finset.single_le_sum (f := fun j : Fin B ↦
    |S.op (W_seq (m * T₀ + s₀)) (batch (m * T₀ + s₀) j) - S.rhs (batch (m * T₀ + s₀) j)|)
    (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j₀)]

/-- **Deterministic periodic-coverage convergence and implicit bias**: if every `i : Fin p`
appears in a batch within each block `[m * T₀, (m + 1) * T₀)` (`T₀ > 0`), then `W_t → W_*`. -/
theorem tendsto_smd_of_periodic_batch_coverage {d k p B T₀ : ℕ}
    {S : LinearConstraintSystem d k p}
    {ψ : Matrix (Fin d) (Fin k) ℝ → ℝ} {ℓ : Fin p → ℝ → ℝ} {ν μ η : ℝ}
    (hAssm : Assumptions1To4 S ψ ℓ ν μ η) (hp : 0 < p) (hB : 0 < B) (hT₀ : 0 < T₀)
    {batch : ℕ → Fin B → Fin p}
    (hcov : ∀ (m : ℕ) (i : Fin p), ∃ (s : ℕ) (j : Fin B), s < T₀ ∧ batch (m * T₀ + s) j = i)
    {W₀ W_star : Matrix (Fin d) (Fin k) ℝ} {W_seq : ℕ → Matrix (Fin d) (Fin k) ℝ}
    (hW_star : S.IsFeasible W_star ∧
      ∀ W : Matrix (Fin d) (Fin k) ℝ, S.IsFeasible W →
        bregmanDivergence ψ W_star W₀ ≤ bregmanDivergence ψ W W₀)
    (htraj : IsMatrixSMDTrajectory ψ η (fun t ↦ batchLoss S ℓ (batch t)) W₀ W_seq) :
    Tendsto W_seq atTop (𝓝 W_star) := by
  have hres_lim := tendsto_batch_residual_of_bregman_tendsto hAssm hB hW_star.1 htraj
  let r : ℕ → Fin B → ℝ := fun t j ↦ S.op (W_seq t) (batch t j) - S.rhs (batch t j)
  have hgrad_lim : Tendsto (fun t : ℕ ↦ ‖gradient (batchLoss S ℓ (batch t)) (W_seq t)‖)
      atTop (𝓝 0) := by
    have hbound : ∀ t : ℕ, ‖gradient (batchLoss S ℓ (batch t)) (W_seq t)‖ ≤ (1 / (B : ℝ)) *
        ∑ j : Fin B, (∑ i : Fin p, |deriv (ℓ i) (r t j)|) * (∑ i : Fin p, ‖S.row i‖) := fun t ↦ by
      rw [gradient_batchLoss_eq S hAssm.loss.differentiable (batch t) (W_seq t), norm_smul,
        Real.norm_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_))
        (by positivity)
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (Finset.single_le_sum (f := fun i : Fin p ↦ |deriv (ℓ i) (r t j)|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ _)) (Finset.single_le_sum
        (f := fun i : Fin p ↦ ‖S.row i‖) (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ _))
        (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    have hsum_all : Tendsto (fun t : ℕ ↦
        ∑ j : Fin B, (∑ i : Fin p, |deriv (ℓ i) (r t j)|) * (∑ i : Fin p, ‖S.row i‖))
        atTop (𝓝 0) := tendsto_finset_sum_zero Finset.univ fun j _ ↦ by
      have hj : Tendsto (fun t : ℕ ↦ ∑ i : Fin p, |deriv (ℓ i) (r t j)|) atTop (𝓝 0) :=
        tendsto_finset_sum_zero Finset.univ fun i _ ↦ by
          have hv : |deriv (ℓ i) 0| = 0 := by rw [loss_deriv_zero_eq_zero hAssm.loss i, abs_zero]
          exact hv ▸ ((hAssm.loss.continuousAt_deriv_zero i).abs.tendsto.comp (hres_lim j))
      simpa only [zero_mul] using hj.mul_const (∑ i : Fin p, ‖S.row i‖)
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound
      (by simpa only [mul_zero] using hsum_all.const_mul (1 / (B : ℝ)))
  have hstep_norm_lim : Tendsto (fun t : ℕ ↦ ‖W_seq (t + 1) - W_seq t‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ norm_step_sub_le_grad_norm hAssm.nu_pos
      hAssm.eta_pos hAssm.psi_differentiable hAssm.psi_strongConvex
      ((isMatrixSMDTrajectory_iff.mp htraj).2 t))
      (by simpa only [mul_zero] using hgrad_lim.const_mul (η / ν))
  have hblock_step_lim := tendsto_block_step_norm_zero W_seq T₀ hT₀ hstep_norm_lim
  have hcomp_lim : ∀ i : Fin p, Tendsto (fun t : ℕ ↦ S.op (W_seq t) i - S.rhs i) atTop (𝓝 0) := by
    intro i; let s₀ := fun t ↦ (hcov (t / T₀) i).choose
    let j₀ := fun t ↦ (hcov (t / T₀) i).choose_spec.choose; let b₀ : ℕ → ℕ := fun t ↦ (t / T₀) * T₀
    have hdiv_top := Nat.tendsto_div_const_atTop hT₀.ne'
    have hsum_block_lim : Tendsto (fun t : ℕ ↦
        ∑ s ∈ Finset.range T₀, ‖W_seq (b₀ t + s) - W_seq (b₀ t)‖) atTop (𝓝 0) :=
      (tendsto_finset_sum_zero (Finset.range T₀) fun s _ ↦ hblock_step_lim s).comp hdiv_top
    have hmod_lim : Tendsto (fun t : ℕ ↦ ‖W_seq t - W_seq (b₀ t)‖) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ by
        calc ‖W_seq t - W_seq (b₀ t)‖ = ‖W_seq (b₀ t + t % T₀) - W_seq (b₀ t)‖ := by
              dsimp [b₀]; rw [Nat.mul_comm, Nat.div_add_mod]
          _ ≤ ∑ s ∈ Finset.range T₀, ‖W_seq (b₀ t + s) - W_seq (b₀ t)‖ := Finset.single_le_sum
            (f := fun s ↦ ‖W_seq (b₀ t + s) - W_seq (b₀ t)‖) (fun _ _ ↦ norm_nonneg _)
            (Finset.mem_range.mpr (Nat.mod_lt t hT₀))) hsum_block_lim
    have hres_sum : Tendsto (fun t : ℕ ↦ ∑ j : Fin B, |r t j|) atTop (𝓝 0) :=
      tendsto_finset_sum_zero Finset.univ fun j _ ↦ by
        have ha := (hres_lim j).abs; rwa [abs_zero] at ha
    have hbatch_lim : Tendsto (fun t : ℕ ↦ ∑ j : Fin B, |r (b₀ t + s₀ t) j|) atTop (𝓝 0) :=
      hres_sum.comp (tendsto_atTop_mono (fun t ↦ Nat.le_add_right _ _)
        ((tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun m hm ↦ hm.trans
          (Nat.le_mul_of_pos_right m hT₀)⟩).comp hdiv_top))
    rw [tendsto_zero_iff_norm_tendsto_zero]; simp only [Real.norm_eq_abs]
    refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun t ↦ abs_op_sub_rhs_block_le S batch W_seq i t
      (t / T₀) (s₀ t) (j₀ t) (hcov (t / T₀) i).choose_spec.choose_spec.1
      (hcov (t / T₀) i).choose_spec.choose_spec.2) ?_
    simpa only [mul_zero, add_zero] using
      ((hsum_block_lim.const_mul ‖S.row i‖).add (hmod_lim.const_mul ‖S.row i‖)).add hbatch_lim
  have hobj_lim : Tendsto (fun t : ℕ ↦ trainingObjective S ℓ (W_seq t)) atTop (𝓝 0) := by
    simp_rw [trainingObjective_apply]
    have h1 := tendsto_finset_sum_zero (Finset.univ : Finset (Fin p)) fun i _ ↦ by
      have hc := ((hAssm.loss.differentiable i).continuous.tendsto 0).comp (hcomp_lim i)
      rwa [hAssm.loss.zero_at_zero i] at hc
    simpa [Function.comp_def] using h1.const_mul (1 / (p : ℝ))
  exact tendsto_smd_of_tendsto_trainingObjective hAssm hp hB hW_star htraj hobj_lim

private lemma exists_upper_bound_batchLoss_bregmanSublevel {d k p B : ℕ}
    {S : LinearConstraintSystem d k p} {ψ : FroMat d k → ℝ} {ℓ : Fin p → ℝ → ℝ}
    {ν μ_loss η : ℝ} (hAssm : Assumptions1To4 S ψ ℓ ν μ_loss η) (hp : 0 < p) (hB : 0 < B)
    (W₀ W_star : FroMat d k) : ∃ M > 0, ∀ (b : Fin B → Fin p) (W : FroMat d k),
      W ∈ bregmanSublevel ψ W_star W₀ → batchLoss S ℓ b W ≤ M := by
  obtain ⟨C, hC⟩ := (isCompact_bregmanSublevel hAssm.nu_pos hAssm.psi_differentiable
    hAssm.psi_strongConvex W_star W₀).bddAbove_image
    (trainingObjective_differentiable S hAssm.loss.differentiable).continuous.continuousOn
  refine ⟨1 + (p : ℝ) * max C 0, by positivity, fun b W hW ↦ ?_⟩
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hCW := (hC (Set.mem_image_of_mem _ hW)).trans (le_max_left C 0)
  rw [trainingObjective_apply] at hCW
  have hsum_all : ∑ i : Fin p, ℓ i (S.op W i - S.rhs i) ≤ (p : ℝ) * max C 0 := by
    have := mul_le_mul_of_nonneg_left hCW hp_pos.le
    rwa [← mul_assoc, mul_one_div_cancel hp_pos.ne', one_mul] at this
  rw [batchLoss_apply]
  have hsum_b : ∑ j : Fin B, ℓ (b j) (S.op W (b j) - S.rhs (b j)) ≤
      (B : ℝ) * ((p : ℝ) * max C 0) :=
    (Finset.sum_le_sum fun j _ ↦ (Finset.single_le_sum (fun i _ ↦ hAssm.loss.nonneg i _)
      (Finset.mem_univ (b j))).trans hsum_all).trans (by simp)
  linarith [(mul_le_mul_of_nonneg_left hsum_b (by positivity : (0 : ℝ) ≤ 1 / (B : ℝ))).trans_eq
    (by rw [← mul_assoc, one_div_mul_cancel (Nat.cast_pos.mpr hB).ne', one_mul])]

private lemma exists_batchLoss_bregman_lower_bound {d k p B : ℕ}
    {S : LinearConstraintSystem d k p} {ℓ : Fin p → ℝ → ℝ} {μ_loss M : ℝ}
    (hℓ : LossAssumptions ℓ μ_loss) (hp : 0 < p) (hB : 0 < B) (hM : 0 < M)
    {W_star : FroMat d k} (hW_star : S.IsFeasible W_star) {ε : ℝ} (hε : 0 < ε) :
    ∃ c₀ > 0, ∀ (b : Fin B → Fin p) (W : FroMat d k), batchLoss S ℓ b W ≤ M →
      c₀ * (batchLoss S ℓ b W - ε / 2) ≤ bregmanDivergence (batchLoss S ℓ b) W_star W := by
  have hδ_ex : ∀ i : Fin p, ∃ δ_i > 0, ∀ x : ℝ, ε / 2 ≤ ℓ i x → δ_i ≤ |x| := fun i ↦ by
    obtain ⟨δ_i, hδ_i, hball⟩ := Metric.continuousAt_iff.mp ((hℓ.differentiable i 0).continuousAt)
      (ε / 2) (half_pos hε)
    rw [hℓ.zero_at_zero i] at hball; refine ⟨δ_i, hδ_i, fun x hx ↦ ?_⟩; by_contra! hlt
    have hlt' := hball (by simpa [Real.dist_eq] using hlt)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hℓ.nonneg i x)] at hlt'; linarith
  choose δ_i hδ_i_pos hδ_i_imp using hδ_ex
  have hp_ne : (Finset.univ : Finset (Fin p)).Nonempty := ⟨⟨0, hp⟩, Finset.mem_univ _⟩
  let δ : ℝ := Finset.univ.inf' hp_ne δ_i; let c₀ : ℝ := ((μ_loss / (2 * (B : ℝ))) * δ ^ 2) / M
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hp_ne).2 fun i _ ↦ hδ_i_pos i
  have hc₀_pos : 0 < c₀ := by have := hℓ.mu_pos; positivity
  refine ⟨c₀, hc₀_pos, fun b W hW ↦ ?_⟩
  by_cases hge : ε / 2 ≤ batchLoss S ℓ b W
  · have hnot_all : ¬ ∀ j : Fin B, ℓ (b j) (S.op W (b j) - S.rhs (b j)) < ε / 2 := fun hall ↦ by
      rw [batchLoss_apply] at hge
      have hsum_lt := (Finset.sum_lt_sum_of_nonempty ⟨⟨0, hB⟩, Finset.mem_univ _⟩
        fun j _ ↦ hall j).trans_eq (by simp : (∑ _ : Fin B, ε / 2) = (B : ℝ) * (ε / 2))
      linarith [(mul_lt_mul_of_pos_left hsum_lt (by positivity : (0 : ℝ) < 1 / (B : ℝ))).trans_eq
        (by rw [← mul_assoc, one_div_mul_cancel (Nat.cast_pos.mpr hB).ne', one_mul])]
    push Not at hnot_all; obtain ⟨j₀, hj₀⟩ := hnot_all
    have hδ_le := (Finset.inf'_le δ_i (Finset.mem_univ (b j₀))).trans (hδ_i_imp (b j₀) _ hj₀)
    have hsq_le : δ ^ 2 ≤ ∑ j : Fin B, (S.op W (b j) - S.rhs (b j)) ^ 2 :=
      (by nlinarith : δ ^ 2 ≤ |S.op W (b j₀) - S.rhs (b j₀)| ^ 2).trans ((sq_abs _).le.trans
        (Finset.single_le_sum (f := fun j : Fin B ↦ (S.op W (b j) - S.rhs (b j)) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j₀)))
    calc c₀ * (batchLoss S ℓ b W - ε / 2) ≤ c₀ * M :=
          mul_le_mul_of_nonneg_left (by linarith) hc₀_pos.le
      _ = (μ_loss / (2 * (B : ℝ))) * δ ^ 2 := by dsimp [c₀]; field_simp [hM.ne']
      _ ≤ (μ_loss / (2 * (B : ℝ))) * ∑ j : Fin B, (S.op W (b j) - S.rhs (b j)) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq_le (by have := hℓ.mu_pos; positivity)
      _ ≤ bregmanDivergence (batchLoss S ℓ b) W_star W :=
          bregmanDivergence_batchLoss_ge_sq_sum hℓ b W hW_star
  · push Not at hge
    exact (mul_nonpos_of_nonneg_of_nonpos hc₀_pos.le (by linarith)).trans
      (batchLoss_bregmanDivergence_nonneg hℓ b W_star W)

/-- **Stochastic convergence and implicit bias of Matrix SMD**: on `(Ω, mΩ, μ)` with filtration
`ℱ`, if `𝔼[ℒ_t(W_t) | ℱ_t] = ℒ(W_t)` for all `t`, then `W_t(ω) → W_*` for
`μ`-almost every `ω`. -/
theorem ae_tendsto_smd_of_condExp_unbiased {d k p B : ℕ}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {S : LinearConstraintSystem d k p}
    {ψ : Matrix (Fin d) (Fin k) ℝ → ℝ} {ℓ : Fin p → ℝ → ℝ} {ν μ_loss η : ℝ}
    (hAssm : Assumptions1To4 S ψ ℓ ν μ_loss η) (hp : 0 < p) (hB : 0 < B)
    {batch : ℕ → Ω → Fin B → Fin p} (hbatch_meas : ∀ t, Measurable (batch t))
    {W₀ W_star : Matrix (Fin d) (Fin k) ℝ} {W_seq : ℕ → Ω → Matrix (Fin d) (Fin k) ℝ}
    (hW_star : S.IsFeasible W_star ∧
      ∀ W : Matrix (Fin d) (Fin k) ℝ, S.IsFeasible W →
        bregmanDivergence ψ W_star W₀ ≤ bregmanDivergence ψ W W₀)
    (hW_adp : StronglyAdapted ℱ W_seq)
    (htraj : ∀ᵐ ω ∂μ,
      IsMatrixSMDTrajectory ψ η (fun t ↦ batchLoss S ℓ (batch t ω)) W₀ (fun t ↦ W_seq t ω))
    (hunbiased : ∀ t,
      μ[fun ω ↦ batchLoss S ℓ (batch t ω) (W_seq t ω) | ℱ t] =ᵐ[μ]
        fun ω ↦ trainingObjective S ℓ (W_seq t ω)) :
    ∀ᵐ ω ∂μ, Tendsto (fun t ↦ W_seq t ω) atTop (𝓝 W_star) := by
  have _ : TopologicalSpace.PseudoMetrizableSpace (FroMat d k) :=
    @UniformSpace.pseudoMetrizableSpace _ Matrix.frobeniusNormedAddCommGroup.toUniformSpace
      inferInstance
  let V : ℕ → Ω → ℝ := fun t ω ↦ bregmanDivergence ψ W_star (W_seq t ω)
  let L_t : ℕ → Ω → ℝ := fun t ω ↦ batchLoss S ℓ (batch t ω) (W_seq t ω)
  let D_t : ℕ → Ω → ℝ := fun t ω ↦ bregmanDivergence (batchLoss S ℓ (batch t ω)) W_star (W_seq t ω)
  have hV_adp : StronglyAdapted ℱ V := fun t ↦ (continuous_bregmanDivergence_right
    (hAssm.psi_strongConvex.convexOn fun _ ↦ by have := hAssm.nu_pos; positivity)
    hAssm.psi_differentiable W_star).comp_stronglyMeasurable (hW_adp t)
  have hW_mem_ae : ∀ t : ℕ, ∀ᵐ ω ∂μ, W_seq t ω ∈ bregmanSublevel ψ W_star W₀ :=
    fun t ↦ htraj.mono fun ω hω ↦ smd_iterate_mem_bregmanSublevel hAssm hB hω hW_star.1 t
  have hV_nonneg : ∀ t ω, 0 ≤ V t ω := fun t ω ↦
    bregmanDivergence_psi_nonneg hAssm.nu_pos hAssm.psi_differentiable hAssm.psi_strongConvex _ _
  have hV_int : ∀ t : ℕ, Integrable (V t) μ := fun t ↦ (integrable_const _).mono'
    ((hV_adp t).mono (ℱ.le t)).aestronglyMeasurable (hW_mem_ae t |>.mono fun ω hω ↦ by
      rw [Real.norm_of_nonneg (hV_nonneg t ω)]; exact mem_bregmanSublevel_iff.mp hω)
  obtain ⟨M, hM_pos, hM_bound⟩ := exists_upper_bound_batchLoss_bregmanSublevel hAssm hp hB W₀ W_star
  have hpair_meas : ∀ t : ℕ, Measurable (fun ω ↦ (batch t ω, W_seq t ω)) := fun t ↦
    (hbatch_meas t).prodMk ((hW_adp t).measurable.mono (ℱ.le t) le_rfl)
  have hL_meas : Measurable (fun q : (Fin B → Fin p) × FroMat d k ↦ batchLoss S ℓ q.1 q.2) :=
    measurable_from_prod_countable_right fun b ↦
      (batchLoss_differentiable S hAssm.loss.differentiable b).continuous.measurable
  have hD_meas : Measurable (fun q : (Fin B → Fin p) × FroMat d k ↦
      bregmanDivergence (batchLoss S ℓ q.1) W_star q.2) := measurable_from_prod_countable_right
    fun b ↦ (continuous_bregmanDivergence_right (batchLoss_convexOn S (fun i ↦
      (hAssm.loss.strongConvex i).convexOn fun _ ↦ by have := hAssm.loss.mu_pos; positivity) b)
      (batchLoss_differentiable S hAssm.loss.differentiable b) W_star).measurable
  have hL_int : ∀ t : ℕ, Integrable (L_t t) μ := fun t ↦ (integrable_const M).mono'
    (hL_meas.comp (hpair_meas t)).aestronglyMeasurable (hW_mem_ae t |>.mono fun ω hω ↦ by
      rw [Real.norm_of_nonneg (batchLoss_nonneg S hAssm.loss.nonneg _ _)]; exact hM_bound _ _ hω)
  have hD_int : ∀ t : ℕ, Integrable (D_t t) μ := fun t ↦ ((hV_int t).div_const η).mono'
    (hD_meas.comp (hpair_meas t)).aestronglyMeasurable (htraj.mono fun ω hω ↦ by
      have hV_nn := hV_nonneg (t + 1) ω
      rw [Real.norm_of_nonneg (batchLoss_bregmanDivergence_nonneg hAssm.loss _ _ _),
        le_div_iff₀' hAssm.eta_pos]; dsimp [V, D_t] at hV_nn ⊢
      linarith [smd_one_step_batch_bregman hAssm hB ((isMatrixSMDTrajectory_iff.mp hω).2 t)
        hW_star.1])
  have hobj_ae : ∀ᵐ ω ∂μ, Tendsto (fun t ↦ trainingObjective S ℓ (W_seq t ω)) atTop (𝓝 0) := by
    have h_rat : ∀ m : ℕ, ∀ᵐ ω ∂μ, ∃ N : ℕ, ∀ t ≥ N,
        dist (trainingObjective S ℓ (W_seq t ω)) 0 < 1 / ((m : ℝ) + 1) := fun m ↦ by
      let ε : ℝ := 1 / ((m : ℝ) + 1); have hε : 0 < ε := by positivity
      obtain ⟨c₀, hc₀_pos, hD_lb⟩ :=
        exists_batchLoss_bregman_lower_bound hAssm.loss hp hB hM_pos hW_star.1 hε
      let E_ε : ℕ → Set Ω := fun t ↦ {ω | ε ≤ trainingObjective S ℓ (W_seq t ω)}
      have hE_meas : ∀ t : ℕ, MeasurableSet[ℱ t] (E_ε t) := fun t ↦ measurableSet_le
        measurable_const ((trainingObjective_differentiable S
          hAssm.loss.differentiable).continuous.comp_stronglyMeasurable (hW_adp t)).measurable
      let D_ε : ℕ → Ω → ℝ := fun t ↦ (E_ε t).indicator (fun _ ↦ η * c₀ * (ε / 2))
      have hASM : MeasureTheory.IsAlmostSupermartingale V 0 D_ε 0 ℱ μ := by
        rw [MeasureTheory.isAlmostSupermartingale_iff]
        refine ⟨hV_adp, stronglyAdapted_zero ℝ ℱ, fun t ↦ stronglyMeasurable_const.indicator
          (hE_meas t), stronglyAdapted_zero ℝ ℱ, hV_int, fun t ↦ ae_of_all _ (hV_nonneg t),
          fun _ ↦ EventuallyLE.rfl, fun t ↦ ae_of_all _ fun ω ↦ Set.indicator_nonneg
            (fun _ _ ↦ by have := hAssm.eta_pos; positivity) ω, fun _ ↦ EventuallyLE.rfl,
          fun t ↦ ?_⟩
        have hcond_V := condExp_mono (m := ℱ t) (hV_int (t + 1))
          ((hV_int t).sub ((hD_int t).smul η)) (htraj.mono fun ω hω ↦ by
            dsimp [V, D_t]; linarith [smd_one_step_batch_bregman hAssm hB
              ((isMatrixSMDTrajectory_iff.mp hω).2 t) hW_star.1])
        have hcond_rhs : μ[V t - η • D_t t | ℱ t] =ᵐ[μ] fun ω ↦ V t ω - η * μ[D_t t | ℱ t] ω := by
          filter_upwards [condExp_sub (hV_int t) ((hD_int t).smul η) (ℱ t),
            condExp_smul η (D_t t) (ℱ t)] with ω hsub hsmul
          have hVt := condExp_of_stronglyMeasurable (ℱ.le t) (hV_adp t) (hV_int t)
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hVt] at hsub hsmul; rw [hsub, hsmul]
        have hcond_lb := condExp_mono (m := ℱ t) (((hL_int t).sub (integrable_const (ε / 2))).smul
          c₀) (hD_int t) (hW_mem_ae t |>.mono fun ω hω ↦ hD_lb _ _ (hM_bound _ _ hω))
        have hcond_lhs : μ[c₀ • (L_t t - fun _ ↦ ε / 2) | ℱ t] =ᵐ[μ]
            fun ω ↦ c₀ * (trainingObjective S ℓ (W_seq t ω) - ε / 2) := by
          filter_upwards [condExp_smul c₀ (L_t t - fun _ ↦ ε / 2) (ℱ t), condExp_sub (hL_int t)
            (integrable_const (ε / 2)) (ℱ t), hunbiased t] with ω hsmul hsub hunb
          have hconst : μ[fun _ : Ω ↦ ε / 2 | ℱ t] = fun _ ↦ ε / 2 := condExp_const (ℱ.le t) _
          simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hconst] at hsmul hsub
          rw [hsmul, hsub]; dsimp [L_t] at hunb ⊢; rw [hunb]
        have hcond_nn : (0 : Ω → ℝ) ≤ᵐ[μ] μ[D_t t | ℱ t] := condExp_nonneg
          (ae_of_all _ fun ω ↦ batchLoss_bregmanDivergence_nonneg hAssm.loss _ _ _)
        filter_upwards [hcond_V, hcond_rhs, hcond_lb, hcond_lhs, hcond_nn] with ω h1 h2 h3 h4 hnnD
        simp only [Pi.zero_apply, add_zero, one_mul]; have h1' := h1.trans_eq h2
        have hD_le : D_ε t ω ≤ η * μ[D_t t | ℱ t] ω := by
          by_cases hωE : ω ∈ E_ε t
          · simp only [D_ε, Set.indicator_of_mem hωE]
            linarith [mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
              (show ε / 2 ≤ trainingObjective S ℓ (W_seq t ω) - ε / 2 by
                linarith [show ε ≤ _ from hωE]) hc₀_pos.le).trans (h4.symm.trans_le h3))
              hAssm.eta_pos.le]
          · simp only [D_ε, Set.indicator_of_notMem hωE]; exact mul_nonneg hAssm.eta_pos.le hnnD
        linarith
      filter_upwards [(hASM.ae_summable_and_exists_tendsto (ae_of_all _ fun _ ↦ summable_zero)
        (ae_of_all _ fun _ ↦ summable_zero)).1] with ω hsumω
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hsumω.tendsto_atTop_zero)
        (η * c₀ * (ε / 2)) (by have := hAssm.eta_pos; positivity)
      refine ⟨N, fun t ht ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (trainingObjective_nonneg S hAssm.loss.nonneg _)]
      refine not_le.mp fun (hmemE : ω ∈ E_ε t) ↦ absurd (hN t ht) ?_
      simp [D_ε, Set.indicator_of_mem hmemE, abs_of_nonneg hAssm.eta_pos.le,
        abs_of_nonneg hc₀_pos.le, abs_of_nonneg hε.le]
    filter_upwards [ae_all_iff.mpr h_rat] with ω hω
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε); obtain ⟨N, hN⟩ := hω m
    exact ⟨N, fun t ht ↦ (hN t ht).trans ((one_div_lt (by positivity) hε).mpr (by linarith))⟩
  filter_upwards [htraj, hobj_ae] with ω htrajω hobjω
  exact tendsto_smd_of_tendsto_trainingObjective hAssm hp hB hW_star htrajω hobjω

end Papers.arxiv_2602_18997
