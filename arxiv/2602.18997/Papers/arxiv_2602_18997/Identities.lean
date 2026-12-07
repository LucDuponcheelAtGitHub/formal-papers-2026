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

public import Papers.arxiv_2602_18997.Defs
public import PaperLib.Optimization.FirstOrder.BregmanProximal

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.MetricSpace.ProperSpace
import TauCeti.Analysis.Convex.Differentiability

/-!
# Bregman Identities, Descent Inequalities, and Sublevel Compactness for Matrix SMD

Bregman three-point trace identity, general and interpolating one-step Matrix Stochastic Mirror
Descent (SMD) Bregman identities, component-loss quadratic lower bounds, telescoping descent
bounds, continuity of the convex mirror gradient, and compactness of Bregman sublevel sets for
*Implicit Bias and Convergence of Matrix Stochastic Mirror Descent* (`arXiv:2602.18997v2`).

## Main declarations

- **Bregman three-point & SMD identities**: `bregmanDivergence_three_point_trace`,
  `smd_bregman_identity_general`, `smd_bregman_identity`.
- **Loss & objective properties**: `batchLoss_differentiable`, `batchLoss_convexOn`,
  `batchLoss_nonneg`, `batchLoss_eq_zero_of_isFeasible`, `trainingObjective_differentiable`,
  `trainingObjective_convexOn`, `trainingObjective_nonneg`,
  `trainingObjective_eq_zero_of_isFeasible`, `loss_deriv_zero_eq_zero`, `loss_sq_lower_bound`,
  `trainingObjective_ge_norm_sq`, `bregmanDivergence_ge_half_nu_norm_sq`.
- **One-step descent & telescoping bounds**: `smd_one_step_bregman_descent`,
  `smd_telescoping_bregman_sum`, `smd_iterate_mem_bregmanSublevel`.
- **Gradient continuity & sublevel compactness**: `continuous_gradient_of_convexOn`,
  `bregmanSublevel_radius_bound`, `isCompact_bregmanSublevel`.

## Source correspondence

- `matrix_mirror_descent.tex`:
  - Section III (`L183–190`, `L222`, Remark 1): `loss_deriv_zero_eq_zero`,
    `loss_sq_lower_bound`, `continuous_gradient_of_convexOn`, `bregmanSublevel_radius_bound`,
    `isCompact_bregmanSublevel`.
  - Section IV-A (`L247–317`):
    `bregmanDivergence_three_point_trace`, `smd_bregman_identity_general`,
    `smd_bregman_identity`, `smd_one_step_bregman_descent`, `smd_telescoping_bregman_sum`,
    `smd_iterate_mem_bregmanSublevel`.
  - Section IV-C (`L399–405`): `trainingObjective_ge_norm_sq`,
    `bregmanDivergence_ge_half_nu_norm_sq`.

## Formalization Notes

None in the identities and descent bounds formalized here; see `README.md#formalization-notes`
for paper-level statement notes.
-/

public section

noncomputable section

open Filter Set Topology
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

namespace Papers.arxiv_2602_18997

/-! ### Bregman Three-Point and Matrix SMD Identities -/

/-- **Three-point Bregman identity** (matrix analog of Beck & Teboulle 2003, Lemma 4.1):
for any `S U V : Matrix (Fin d) (Fin k) ℝ` and any `f : Matrix (Fin d) (Fin k) ℝ → ℝ`
differentiable at `S` and `U`,
`D_f(V, S) + D_f(S, U) - D_f(V, U) = Tr((∇f(U) - ∇f(S))ᵀ (V - S))`. -/
theorem bregmanDivergence_three_point_trace {d k : ℕ}
    {f : Matrix (Fin d) (Fin k) ℝ → ℝ} {S U : Matrix (Fin d) (Fin k) ℝ}
    (hfS : DifferentiableAt ℝ f S) (hfU : DifferentiableAt ℝ f U)
    (V : Matrix (Fin d) (Fin k) ℝ) :
    bregmanDivergence f V S + bregmanDivergence f S U - bregmanDivergence f V U =
      ((gradient f U - gradient f S)ᵀ * (V - S)).trace := by
  rw [bregmanDivergence_matrix_eq_trace hfS V, bregmanDivergence_matrix_eq_trace hfU S,
    bregmanDivergence_matrix_eq_trace hfU V, Matrix.transpose_sub, Matrix.sub_mul,
    Matrix.trace_sub]
  have hsub : V - U - (S - U) = V - S := by abel
  have htr : ((gradient f U)ᵀ * (V - U)).trace - ((gradient f U)ᵀ * (S - U)).trace =
      ((gradient f U)ᵀ * (V - S)).trace := by
    rw [← Matrix.trace_sub, ← Matrix.mul_sub, hsub]
  linarith

/-- **General one-step SMD Bregman identity** (uninterpolated form of the key SMD identity):
for any reference matrix `W` and any SMD update `W_prev ↦ W_next` satisfying
`IsMatrixSMDStep ψ η ℒ_i W_prev W_next`,
`D_ψ(W, W_prev) = η D_{ℒ_i}(W, W_prev) + D_ψ(W, W_next) + D_{ψ - η ℒ_i}(W_next, W_prev) -`
`η (ℒ_i(W) - ℒ_i(W_next))`. -/
theorem smd_bregman_identity_general {d k : ℕ}
    {ψ ℒ_i : Matrix (Fin d) (Fin k) ℝ → ℝ} {η : ℝ}
    {W_prev W_next : Matrix (Fin d) (Fin k) ℝ}
    (hψ_prev : DifferentiableAt ℝ ψ W_prev) (hψ_next : DifferentiableAt ℝ ψ W_next)
    (hL_prev : DifferentiableAt ℝ ℒ_i W_prev) (hL_next : DifferentiableAt ℝ ℒ_i W_next)
    (hstep : IsMatrixSMDStep ψ η ℒ_i W_prev W_next)
    (W : Matrix (Fin d) (Fin k) ℝ) :
    bregmanDivergence ψ W W_prev =
      η * bregmanDivergence ℒ_i W W_prev + bregmanDivergence ψ W W_next +
        bregmanDivergence (fun X ↦ ψ X - η * ℒ_i X) W_next W_prev -
        η * (ℒ_i W - ℒ_i W_next) := by
  have hlin : bregmanDivergence (fun X ↦ ψ X - η * ℒ_i X) W_next W_prev =
      bregmanDivergence ψ W_next W_prev - η * bregmanDivergence ℒ_i W_next W_prev := by
    have hfun : (fun X ↦ ψ X - η * ℒ_i X) = fun X ↦ 1 * ψ X + (-η) * ℒ_i X := by
      ext X; ring
    rw [hfun, bregmanDivergence_linear_comb hψ_prev hL_prev 1 (-η) W_next]
    ring
  have h3ψ := bregmanDivergence_three_point_trace hψ_next hψ_prev W
  rw [isMatrixSMDStep_iff] at hstep
  have hgrad : gradient ψ W_prev - gradient ψ W_next = η • gradient ℒ_i W_prev := by
    rw [hstep]; abel
  rw [hgrad, Matrix.transpose_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul] at h3ψ
  have h3L := bregmanDivergence_three_point_trace hL_next hL_prev W
  rw [Matrix.transpose_sub, Matrix.sub_mul, Matrix.trace_sub] at h3L
  have h3L_eta :
      η * (bregmanDivergence ℒ_i W W_next + bregmanDivergence ℒ_i W_next W_prev -
        bregmanDivergence ℒ_i W W_prev) =
      η * ((gradient ℒ_i W_prev)ᵀ * (W - W_next)).trace -
        η * ((gradient ℒ_i W_next)ᵀ * (W - W_next)).trace := by
    rw [h3L]; ring
  have hDL_next :
      η * bregmanDivergence ℒ_i W W_next =
      η * (ℒ_i W - ℒ_i W_next) -
        η * ((gradient ℒ_i W_next)ᵀ * (W - W_next)).trace := by
    rw [bregmanDivergence_matrix_eq_trace hL_next W]; ring
  rw [hlin]
  linarith

/-! ### Loss and Training Objective Regularity, Convexity, and Bounds -/

private lemma differentiable_linearConstraintSystem_op {d k p : ℕ}
    (S : LinearConstraintSystem d k p) (i : Fin p) :
    Differentiable ℝ (fun W : Matrix (Fin d) (Fin k) ℝ ↦ S.op W i) := by
  let L : Matrix (Fin d) (Fin k) ℝ →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun W ↦ S.op W i
        map_add' := fun U V ↦ by simp [LinearConstraintSystem.op_apply, inner_add_right]
        map_smul' := fun c U ↦ by
          simp [LinearConstraintSystem.op_apply, mul_assoc, Finset.mul_sum] }
      ‖S.row i‖
      fun W ↦ by
        dsimp
        rw [LinearConstraintSystem.op_apply]
        exact abs_real_inner_le_norm (S.row i) W
  exact L.differentiable

/-- The mini-batch loss `batchLoss S ℓ batch` is differentiable everywhere whenever each component
loss `ℓ i` is differentiable everywhere. -/
theorem batchLoss_differentiable {d k p B : ℕ} (S : LinearConstraintSystem d k p)
    {ℓ : Fin p → ℝ → ℝ} (hℓ : ∀ i, Differentiable ℝ (ℓ i))
    (batch : Fin B → Fin p) :
    Differentiable ℝ (batchLoss S ℓ batch) := by
  have hsum : Differentiable ℝ (fun W : Matrix (Fin d) (Fin k) ℝ ↦
      ∑ j : Fin B, ℓ (batch j) (S.op W (batch j) - S.rhs (batch j))) :=
    Differentiable.fun_sum fun j _ ↦
      (hℓ (batch j)).comp
        ((differentiable_linearConstraintSystem_op S (batch j)).sub_const (S.rhs (batch j)))
  have hfun : batchLoss S ℓ batch = fun W ↦
      (1 / (B : ℝ)) * ∑ j : Fin B, ℓ (batch j) (S.op W (batch j) - S.rhs (batch j)) := by
    ext W; rw [batchLoss_def]
  rw [hfun]
  exact Differentiable.const_mul hsum (1 / (B : ℝ))

/-- The mini-batch loss `batchLoss S ℓ batch` is convex on `Set.univ` whenever each component
loss `ℓ i` is convex on `Set.univ`. -/
theorem batchLoss_convexOn {d k p B : ℕ} (S : LinearConstraintSystem d k p)
    {ℓ : Fin p → ℝ → ℝ} (hℓ : ∀ i, ConvexOn ℝ Set.univ (ℓ i))
    (batch : Fin B → Fin p) :
    ConvexOn ℝ Set.univ (batchLoss S ℓ batch) := by
  refine ⟨convex_univ, fun W₁ _ W₂ _ a b ha hb hab ↦ ?_⟩
  simp only [batchLoss_apply, smul_eq_mul]
  rw [mul_left_comm a (1 / (B : ℝ)), mul_left_comm b (1 / (B : ℝ)), ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have haff : S.op (a • W₁ + b • W₂) (batch j) - S.rhs (batch j) =
      a * (S.op W₁ (batch j) - S.rhs (batch j)) +
        b * (S.op W₂ (batch j) - S.rhs (batch j)) := by
    have hlin : S.op (a • W₁ + b • W₂) = a • S.op W₁ + b • S.op W₂ := by
      rw [← LinearConstraintSystem.linearMap_apply, map_add, map_smul, map_smul,
        LinearConstraintSystem.linearMap_apply, LinearConstraintSystem.linearMap_apply]
    rw [hlin, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    calc a * S.op W₁ (batch j) + b * S.op W₂ (batch j) - S.rhs (batch j)
        = a * S.op W₁ (batch j) + b * S.op W₂ (batch j) - (a + b) * S.rhs (batch j) := by
            rw [hab, one_mul]
      _ = a * (S.op W₁ (batch j) - S.rhs (batch j)) +
            b * (S.op W₂ (batch j) - S.rhs (batch j)) := by ring
  rw [haff]
  exact (hℓ (batch j)).2 (mem_univ _) (mem_univ _) ha hb hab

/-- The mini-batch loss `batchLoss S ℓ batch` is everywhere nonnegative when each `ℓ i ≥ 0`. -/
theorem batchLoss_nonneg {d k p B : ℕ} (S : LinearConstraintSystem d k p)
    {ℓ : Fin p → ℝ → ℝ} (hℓ : ∀ i x, 0 ≤ ℓ i x)
    (batch : Fin B → Fin p) (W : Matrix (Fin d) (Fin k) ℝ) :
    0 ≤ batchLoss S ℓ batch W := by
  rw [batchLoss_apply]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ hℓ (batch j) _)

/-- The mini-batch loss `batchLoss S ℓ batch` vanishes at any feasible matrix `W` (`𝒜(W) = b`)
when each `ℓ i 0 = 0`. -/
theorem batchLoss_eq_zero_of_isFeasible {d k p B : ℕ} {S : LinearConstraintSystem d k p}
    {ℓ : Fin p → ℝ → ℝ} (hℓ : ∀ i, ℓ i 0 = 0)
    (batch : Fin B → Fin p) {W : Matrix (Fin d) (Fin k) ℝ} (hW : S.IsFeasible W) :
    batchLoss S ℓ batch W = 0 := by
  rw [LinearConstraintSystem.isFeasible_iff] at hW
  rw [batchLoss_apply]
  have hsum : ∑ j : Fin B, ℓ (batch j) (S.op W (batch j) - S.rhs (batch j)) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [hW, sub_self, hℓ]
  rw [hsum, mul_zero]

private lemma trainingObjective_eq_batchLoss_id {d k p : ℕ}
    (S : LinearConstraintSystem d k p) (ℓ : Fin p → ℝ → ℝ) :
    trainingObjective S ℓ = batchLoss S ℓ id := by
  ext W
  rw [trainingObjective_def, batchLoss_def]
  rfl

/-- The full training objective `trainingObjective S ℓ` is differentiable everywhere whenever each
component loss `ℓ i` is differentiable everywhere. -/
theorem trainingObjective_differentiable {d k p : ℕ} (S : LinearConstraintSystem d k p)
    {ℓ : Fin p → ℝ → ℝ} (hℓ : ∀ i, Differentiable ℝ (ℓ i)) :
    Differentiable ℝ (trainingObjective S ℓ) := by
  rw [trainingObjective_eq_batchLoss_id]
  exact batchLoss_differentiable S hℓ id

/-- The full training objective `trainingObjective S ℓ` is convex on `Set.univ` whenever each
component loss `ℓ i` is convex on `Set.univ`. -/
theorem trainingObjective_convexOn {d k p : ℕ} (S : LinearConstraintSystem d k p)
    {ℓ : Fin p → ℝ → ℝ} (hℓ : ∀ i, ConvexOn ℝ Set.univ (ℓ i)) :
    ConvexOn ℝ Set.univ (trainingObjective S ℓ) := by
  rw [trainingObjective_eq_batchLoss_id]
  exact batchLoss_convexOn S hℓ id

/-- The full training objective `trainingObjective S ℓ` is everywhere nonnegative when each
`ℓ i ≥ 0`. -/
theorem trainingObjective_nonneg {d k p : ℕ} (S : LinearConstraintSystem d k p)
    {ℓ : Fin p → ℝ → ℝ} (hℓ : ∀ i x, 0 ≤ ℓ i x)
    (W : Matrix (Fin d) (Fin k) ℝ) :
    0 ≤ trainingObjective S ℓ W := by
  rw [trainingObjective_eq_batchLoss_id]
  exact batchLoss_nonneg S hℓ id W

/-- The full training objective `trainingObjective S ℓ` vanishes at any feasible matrix `W`
(`𝒜(W) = b`) when each `ℓ i 0 = 0`. -/
theorem trainingObjective_eq_zero_of_isFeasible {d k p : ℕ} {S : LinearConstraintSystem d k p}
    {ℓ : Fin p → ℝ → ℝ} (hℓ : ∀ i, ℓ i 0 = 0)
    {W : Matrix (Fin d) (Fin k) ℝ} (hW : S.IsFeasible W) :
    trainingObjective S ℓ W = 0 := by
  rw [trainingObjective_eq_batchLoss_id]
  exact batchLoss_eq_zero_of_isFeasible hℓ id hW

/-- **Key one-step SMD Bregman identity on the interpolating manifold** (matrix analog of
Azizan et al. 2021, Lemma 6): for any feasible `W` (`𝒜(W) = b`),
`D_ψ(W, W_prev) = η D_{ℒ_t}(W, W_prev) + D_ψ(W, W_next) + D_{ψ - η ℒ_t}(W_next, W_prev) +`
`η ℒ_t(W_next)`. -/
theorem smd_bregman_identity {d k p B : ℕ} {S : LinearConstraintSystem d k p}
    {ψ : Matrix (Fin d) (Fin k) ℝ → ℝ} {ℓ : Fin p → ℝ → ℝ} {μ η : ℝ}
    {batch : Fin B → Fin p} {W_prev W_next W : Matrix (Fin d) (Fin k) ℝ}
    (hψ_prev : DifferentiableAt ℝ ψ W_prev) (hψ_next : DifferentiableAt ℝ ψ W_next)
    (hℓ : LossAssumptions ℓ μ)
    (hstep : IsMatrixSMDStep ψ η (batchLoss S ℓ batch) W_prev W_next)
    (hW : S.IsFeasible W) :
    bregmanDivergence ψ W W_prev =
      η * bregmanDivergence (batchLoss S ℓ batch) W W_prev + bregmanDivergence ψ W W_next +
        bregmanDivergence (fun X ↦ ψ X - η * batchLoss S ℓ batch X) W_next W_prev +
        η * batchLoss S ℓ batch W_next := by
  have hLdiff := batchLoss_differentiable S hℓ.differentiable batch
  have hgen := smd_bregman_identity_general hψ_prev hψ_next (hLdiff W_prev) (hLdiff W_next) hstep W
  rw [batchLoss_eq_zero_of_isFeasible hℓ.zero_at_zero batch hW] at hgen
  linarith

/-- Under `LossAssumptions ℓ μ`, `0` is a global minimizer of each differentiable component loss
`ℓ i`, so `deriv (ℓ i) 0 = 0`. -/
theorem loss_deriv_zero_eq_zero {p : ℕ} {ℓ : Fin p → ℝ → ℝ} {μ : ℝ}
    (hℓ : LossAssumptions ℓ μ) (i : Fin p) :
    deriv (ℓ i) 0 = 0 := by
  have hmin : IsLocalMin (ℓ i) 0 :=
    Filter.Eventually.of_forall fun x ↦ by
      rw [hℓ.zero_at_zero i]
      exact hℓ.nonneg i x
  exact hmin.deriv_eq_zero

/-- Under `LossAssumptions ℓ μ`, each component loss satisfies the quadratic lower bound
`(μ / 2) * x ^ 2 ≤ ℓ i x` for all `x : ℝ`. -/
theorem loss_sq_lower_bound {p : ℕ} {ℓ : Fin p → ℝ → ℝ} {μ : ℝ}
    (hℓ : LossAssumptions ℓ μ) (i : Fin p) (x : ℝ) :
    (μ / 2) * x ^ 2 ≤ ℓ i x := by
  have htan := (strongConvexOn_iff_tangent_le_of_hasFDerivWithinAt convex_univ
    (fun z _ ↦ ((hℓ.differentiable i z).hasFDerivAt).hasFDerivWithinAt)).1
    (hℓ.strongConvex i) x (mem_univ x) 0 (mem_univ 0)
  rw [hℓ.zero_at_zero i, sub_zero, zero_add, Real.norm_eq_abs, sq_abs] at htan
  have hfderiv : fderiv ℝ (ℓ i) 0 x = 0 := by
    rw [fderiv_eq_smul_deriv, loss_deriv_zero_eq_zero hℓ i, smul_zero]
  rw [hfderiv, zero_add] at htan
  exact htan

/-- Under `LossAssumptions ℓ μ` and `0 < p`, the full training objective satisfies
`(μ / (2 * p)) * ∑ i : Fin p, (𝒜(W)_i - b_i)^2 ≤ ℒ(W)`. -/
theorem trainingObjective_ge_norm_sq {d k p : ℕ} (S : LinearConstraintSystem d k p)
    {ℓ : Fin p → ℝ → ℝ} {μ : ℝ} (hℓ : LossAssumptions ℓ μ) (_hp : 0 < p)
    (W : Matrix (Fin d) (Fin k) ℝ) :
    (μ / (2 * (p : ℝ))) * ∑ i : Fin p, (S.op W i - S.rhs i) ^ 2 ≤
      trainingObjective S ℓ W := by
  rw [trainingObjective_apply]
  have hsum : ∑ i : Fin p, (μ / 2) * (S.op W i - S.rhs i) ^ 2 ≤
      ∑ i : Fin p, ℓ i (S.op W i - S.rhs i) :=
    Finset.sum_le_sum fun i _ ↦ loss_sq_lower_bound hℓ i _
  rw [← Finset.mul_sum] at hsum
  calc (μ / (2 * (p : ℝ))) * ∑ i : Fin p, (S.op W i - S.rhs i) ^ 2
      = (1 / (p : ℝ)) * ((μ / 2) * ∑ i : Fin p, (S.op W i - S.rhs i) ^ 2) := by ring
    _ ≤ (1 / (p : ℝ)) * ∑ i : Fin p, ℓ i (S.op W i - S.rhs i) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)

/-- If `ψ` is `ν`-strongly convex on `Set.univ` and differentiable at `V`, then
`(ν / 2) * ‖U - V‖_F^2 ≤ D_ψ(U, V)`. -/
theorem bregmanDivergence_ge_half_nu_norm_sq {d k : ℕ}
    {ψ : Matrix (Fin d) (Fin k) ℝ → ℝ} {ν : ℝ}
    (hψ : StrongConvexOn Set.univ ν ψ) {V : Matrix (Fin d) (Fin k) ℝ}
    (hψV : DifferentiableAt ℝ ψ V) (U : Matrix (Fin d) (Fin k) ℝ) :
    (ν / 2) * ‖U - V‖ ^ 2 ≤ bregmanDivergence ψ U V :=
  Optimization.bregmanDivergence_ge_half_mul_norm_sq hψ (mem_univ U) (mem_univ V) hψV

/-! ### One-Step Descent, Telescoping Sum, and Sublevel Invariance -/

/-- **One-step Bregman descent** under Assumptions 1–4: for any feasible `W` and any SMD step
`W_prev ↦ W_next` on a batch `batch : Fin B → Fin p` (`0 < B`),
`D_ψ(W, W_next) + η ℒ_t(W_next) ≤ D_ψ(W, W_prev)`. -/
theorem smd_one_step_bregman_descent {d k p B : ℕ} {S : LinearConstraintSystem d k p}
    {ψ : Matrix (Fin d) (Fin k) ℝ → ℝ} {ℓ : Fin p → ℝ → ℝ} {ν μ η : ℝ}
    (hAssm : Assumptions1To4 S ψ ℓ ν μ η) (hB : 0 < B)
    {batch : Fin B → Fin p} {W_prev W_next W : Matrix (Fin d) (Fin k) ℝ}
    (hstep : IsMatrixSMDStep ψ η (batchLoss S ℓ batch) W_prev W_next)
    (hW : S.IsFeasible W) :
    bregmanDivergence ψ W W_next + η * batchLoss S ℓ batch W_next ≤
      bregmanDivergence ψ W W_prev := by
  have hid := smd_bregman_identity (hAssm.psi_differentiable W_prev)
    (hAssm.psi_differentiable W_next) hAssm.loss hstep hW
  have hLdiff := batchLoss_differentiable S hAssm.loss.differentiable batch
  have hLconv := batchLoss_convexOn S
    (fun i ↦ (hAssm.loss.strongConvex i).convexOn fun _ ↦ by
      have := hAssm.loss.mu_pos; positivity) batch
  have hDL_nonneg : 0 ≤ bregmanDivergence (batchLoss S ℓ batch) W W_prev :=
    (convexOn_univ_iff_bregmanDivergence_nonneg hLdiff).1 hLconv W W_prev
  have hstep_diff : Differentiable ℝ (fun X ↦ ψ X - η * batchLoss S ℓ batch X) :=
    hAssm.psi_differentiable.sub (Differentiable.const_mul hLdiff η)
  have hDstep_nonneg :
      0 ≤ bregmanDivergence (fun X ↦ ψ X - η * batchLoss S ℓ batch X) W_next W_prev :=
    (convexOn_univ_iff_bregmanDivergence_nonneg hstep_diff).1
      (hAssm.step_convex hB batch) W_next W_prev
  have hetaDL : 0 ≤ η * bregmanDivergence (batchLoss S ℓ batch) W W_prev :=
    mul_nonneg hAssm.eta_pos.le hDL_nonneg
  linarith

/-- **Telescoping Bregman sum** over `T` steps of Matrix SMD: for any feasible `W` and any
trajectory `W_seq` initialized at `W₀` with batch sequence `batch : ℕ → Fin B → Fin p` (`0 < B`),
`D_ψ(W, W_T) + η ∑_{t=0}^{T-1} ℒ_t(W_{t+1}) ≤ D_ψ(W, W₀)`. -/
theorem smd_telescoping_bregman_sum {d k p B : ℕ} {S : LinearConstraintSystem d k p}
    {ψ : Matrix (Fin d) (Fin k) ℝ → ℝ} {ℓ : Fin p → ℝ → ℝ} {ν μ η : ℝ}
    (hAssm : Assumptions1To4 S ψ ℓ ν μ η) (hB : 0 < B)
    {batch : ℕ → Fin B → Fin p} {W₀ W : Matrix (Fin d) (Fin k) ℝ}
    {W_seq : ℕ → Matrix (Fin d) (Fin k) ℝ}
    (htraj : IsMatrixSMDTrajectory ψ η (fun t ↦ batchLoss S ℓ (batch t)) W₀ W_seq)
    (hW : S.IsFeasible W) (T : ℕ) :
    bregmanDivergence ψ W (W_seq T) +
      η * ∑ t ∈ Finset.range T, batchLoss S ℓ (batch t) (W_seq (t + 1)) ≤
      bregmanDivergence ψ W W₀ := by
  rw [isMatrixSMDTrajectory_iff] at htraj
  induction T with
  | zero =>
    simp [htraj.1]
  | succ T ih =>
    rw [Finset.sum_range_succ, mul_add]
    have hstep := smd_one_step_bregman_descent hAssm hB (htraj.2 T) hW
    linarith

/-- Every iterate `W_seq t` of Matrix SMD remains in the Bregman sublevel set
`ℬ = {W : D_ψ(W_*, W) ≤ D_ψ(W_*, W₀)}` whenever `W_*` is feasible. -/
theorem smd_iterate_mem_bregmanSublevel {d k p B : ℕ} {S : LinearConstraintSystem d k p}
    {ψ : Matrix (Fin d) (Fin k) ℝ → ℝ} {ℓ : Fin p → ℝ → ℝ} {ν μ η : ℝ}
    (hAssm : Assumptions1To4 S ψ ℓ ν μ η) (hB : 0 < B)
    {batch : ℕ → Fin B → Fin p} {W₀ W_star : Matrix (Fin d) (Fin k) ℝ}
    {W_seq : ℕ → Matrix (Fin d) (Fin k) ℝ}
    (htraj : IsMatrixSMDTrajectory ψ η (fun t ↦ batchLoss S ℓ (batch t)) W₀ W_seq)
    (hW_star : S.IsFeasible W_star) (t : ℕ) :
    W_seq t ∈ bregmanSublevel ψ W_star W₀ := by
  rw [mem_bregmanSublevel_iff]
  have htel := smd_telescoping_bregman_sum hAssm hB htraj hW_star t
  have hsum_nonneg :
      0 ≤ η * ∑ s ∈ Finset.range t, batchLoss S ℓ (batch s) (W_seq (s + 1)) :=
    mul_nonneg hAssm.eta_pos.le
      (Finset.sum_nonneg fun s _ ↦ batchLoss_nonneg S hAssm.loss.nonneg (batch s) _)
  linarith

/-! ### Gradient Continuity and Compactness of Bregman Sublevel Sets -/

private lemma continuous_gradient_of_convexOn_general {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {ψ : E → ℝ} (hψ_conv : ConvexOn ℝ Set.univ ψ) (hψ_diff : Differentiable ℝ ψ) :
    Continuous (gradient ψ) := by
  let f : E → EReal := fun X ↦ (ψ X : EReal)
  have hf_toReal : (fun X ↦ (f X).toReal) = ψ := funext fun X ↦ EReal.toReal_coe (ψ X)
  have hf_epi : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2} := by
    intro p hp q hq a b ha hb hab
    change (ψ p.1 : EReal) ≤ (p.2 : EReal) at hp
    change (ψ q.1 : EReal) ≤ (q.2 : EReal) at hq
    change (ψ (a • p.1 + b • q.1) : EReal) ≤ ((a * p.2 + b * q.2 : ℝ) : EReal)
    rw [EReal.coe_le_coe_iff] at hp hq ⊢
    exact (hψ_conv.2 (mem_univ p.1) (mem_univ q.1) ha hb hab).trans
      (add_le_add (mul_le_mul_of_nonneg_left hp ha) (mul_le_mul_of_nonneg_left hq hb))
  have hf_bot : ∀ X, f X ≠ ⊥ := fun X ↦ EReal.coe_ne_bot (ψ X)
  have hf_top : ∀ X, f X ≠ ⊤ := fun X ↦ EReal.coe_ne_top (ψ X)
  rw [continuous_iff_continuousAt]
  intro X
  rw [ContinuousAt, Metric.nhds_basis_closedBall.tendsto_right_iff]
  intro ε hε
  have hd : HasGradientAt (fun X' ↦ (f X').toReal) (gradient ψ X) X := by
    rw [hf_toReal]
    exact (hψ_diff X).hasGradientAt
  have hev := TauCeti.eventually_forall_mem_subdifferential_norm_sub_le
    (Filter.Eventually.of_forall hf_top) hd hε
  filter_upwards [hev] with X' hX'
  have hmem : gradient ψ X' ∈ TauCeti.subdifferential (innerₗ E) f X' := by
    have hmem' := TauCeti.gradient_toReal_mem_subdifferential hf_epi hf_bot (hf_top X')
      (by rw [hf_toReal]; exact hψ_diff X')
    rwa [hf_toReal] at hmem'
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact hX' (gradient ψ X') hmem

/-- Any everywhere-differentiable convex function `ψ : Matrix (Fin d) (Fin k) ℝ → ℝ` has
continuous gradient. -/
theorem continuous_gradient_of_convexOn {d k : ℕ}
    {ψ : Matrix (Fin d) (Fin k) ℝ → ℝ}
    (hψ_conv : ConvexOn ℝ Set.univ ψ) (hψ_diff : Differentiable ℝ ψ) :
    Continuous (gradient ψ) := by
  have hsmul : ∀ (r : ℝ) (A : Matrix (Fin d) (Fin k) ℝ),
      @SMul.smul ℝ (Matrix (Fin d) (Fin k) ℝ)
        (Matrix.frobeniusInnerProductSpace (𝕜 := ℝ) (m := Fin d) (n := Fin k)).toModule.toSMul
        r A = r • A := by
    intro r A
    apply ext_inner_left ℝ
    intro B
    rw [real_inner_comm]
    exact (Matrix.frobeniusInnerProductSpace.smul_left A B r).trans
      ((Matrix.frobenius_inner_smul_left r A B).symm.trans (real_inner_comm (r • A) B).symm)
  have hconv_fro : @ConvexOn ℝ (Matrix (Fin d) (Fin k) ℝ) ℝ Real.semiring Real.partialOrder
      Matrix.frobeniusNormedAddCommGroup.toAddCommMonoid _ _
      (Matrix.frobeniusInnerProductSpace (𝕜 := ℝ) (m := Fin d) (n := Fin k)).toModule.toSMul
      _ Set.univ ψ := by
    convert hψ_conv
    ext r A i j
    exact congr_fun (congr_fun (hsmul r A) i) j
  have hdiff_fro : @Differentiable ℝ _ (Matrix (Fin d) (Fin k) ℝ)
      Matrix.frobeniusNormedAddCommGroup.toAddCommGroup
      Matrix.frobeniusInnerProductSpace.toModule
      PseudoMetricSpace.toUniformSpace.toTopologicalSpace ℝ _ _ _ ψ := by
    intro X
    have hX := hψ_diff X
    convert hX using 2
    · exact Module.ext (funext fun r ↦ funext fun A ↦ hsmul r A)
    · ext; rfl
  have hcont_fro := @continuous_gradient_of_convexOn_general (Matrix (Fin d) (Fin k) ℝ)
    Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusInnerProductSpace _ ψ hconv_fro hdiff_fro
  convert hcont_fro <;> ext <;> rfl

/-- For `ν > 0` and `ψ` `ν`-strongly convex and differentiable everywhere, every matrix `W` in
the Bregman sublevel set `bregmanSublevel ψ W_star W₀` satisfies
`‖W - W_star‖_F ≤ √(2 D_ψ(W_star, W₀) / ν)`. -/
theorem bregmanSublevel_radius_bound {d k : ℕ}
    {ψ : Matrix (Fin d) (Fin k) ℝ → ℝ} {ν : ℝ}
    (hν : 0 < ν) (hψ_diff : Differentiable ℝ ψ) (hψ_sc : StrongConvexOn Set.univ ν ψ)
    (W_star W₀ W : Matrix (Fin d) (Fin k) ℝ)
    (hW : W ∈ bregmanSublevel ψ W_star W₀) :
    ‖W - W_star‖ ≤ Real.sqrt (2 * bregmanDivergence ψ W_star W₀ / ν) := by
  rw [mem_bregmanSublevel_iff] at hW
  have hlb := bregmanDivergence_ge_half_nu_norm_sq hψ_sc (hψ_diff W) W_star
  rw [norm_sub_rev] at hlb
  have hsq : ‖W - W_star‖ ^ 2 ≤ 2 * bregmanDivergence ψ W_star W₀ / ν := by
    rw [le_div_iff₀ hν]
    linarith
  calc ‖W - W_star‖ = Real.sqrt (‖W - W_star‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (2 * bregmanDivergence ψ W_star W₀ / ν) := Real.sqrt_le_sqrt hsq

/-- **Compactness of the Bregman sublevel set** (Remark 1): for `ν > 0` and `ψ` `ν`-strongly
convex and differentiable everywhere, `bregmanSublevel ψ W_star W₀` is compact. -/
theorem isCompact_bregmanSublevel {d k : ℕ}
    {ψ : Matrix (Fin d) (Fin k) ℝ → ℝ} {ν : ℝ}
    (hν : 0 < ν) (hψ_diff : Differentiable ℝ ψ) (hψ_sc : StrongConvexOn Set.univ ν ψ)
    (W_star W₀ : Matrix (Fin d) (Fin k) ℝ) :
    IsCompact (bregmanSublevel ψ W_star W₀) := by
  have hψ_conv : ConvexOn ℝ Set.univ ψ :=
    hψ_sc.convexOn fun _ ↦ by positivity
  have hgrad_cont : Continuous (gradient ψ) :=
    continuous_gradient_of_convexOn hψ_conv hψ_diff
  have hdiv_eq : (fun W ↦ bregmanDivergence ψ W_star W) =
      fun W ↦ ψ W_star - ψ W - ⟪gradient ψ W, W_star - W⟫_ℝ := by
    ext W
    rw [bregmanDivergence_matrix_eq_trace (hψ_diff W) W_star,
      Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial]
  have hdiv_cont : Continuous (fun W ↦ bregmanDivergence ψ W_star W) := by
    rw [hdiv_eq]
    exact (continuous_const.sub hψ_diff.continuous).sub
      (hgrad_cont.inner (continuous_const.sub continuous_id))
  have hclosed : IsClosed (bregmanSublevel ψ W_star W₀) := by
    rw [bregmanSublevel_def]
    exact isClosed_le hdiv_cont continuous_const
  have hsub : bregmanSublevel ψ W_star W₀ ⊆
      Metric.closedBall W_star (Real.sqrt (2 * bregmanDivergence ψ W_star W₀ / ν)) := by
    intro W hW
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact bregmanSublevel_radius_bound hν hψ_diff hψ_sc W_star W₀ W hW
  exact (isCompact_closedBall W_star _).of_isClosed_subset hclosed hsub

end Papers.arxiv_2602_18997
