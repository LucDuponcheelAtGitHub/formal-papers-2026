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

public import PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import Mathlib.Probability.Process.Adapted
public import Papers.arxiv_2602_18997.Identities

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Convergence Rate of Matrix Stochastic Mirror Descent

Remark 1 (`L < ∞` and `L ≤ C / 2` on convex sublevel sets), Lemma 3,
Lemma 4 (constraint-span decomposition), Lemma 5 (one-step contraction), and Theorem 1 Part 2
(`\label{opt:impl}`, eq. `\label{eq: exp_conv}`) for
*Implicit Bias and Convergence of Matrix Stochastic Mirror Descent* (`arXiv:2602.18997v2`).

## Main declarations

- **Remark 1 (Bregman ratio finiteness & bounds)**: `bregmanDivergence_le_of_segment_hessian_bound`,
  `bregmanRatioConstant_bddAbove`, `bregmanRatioConstant_nonneg`,
  `bregmanRatioConstant_pos_of_ne`, `bregmanDivergence_le_bregmanRatioConstant_mul_norm_sq`,
  `bregmanRatioConstant_le_half_C`.
- **Lemma 3 & Lemma 4**: `smd_bregman_descent_bregman_loss`, `projRowSpan`, `projRowSpan_def`,
  `projRowSpan_mem_span`, `projRowSpan_orthogonal_span`, `orthogonal_decomp_feasible`.
- **Dual-span invariant & Lemma 5**: `smd_iterate_gradient_sub_mem_span`,
  `deterministic_bregman_contraction_bound`, `expected_bregman_contraction_step_pmf`,
  `expected_bregman_contraction_step`.
- **Theorem 1 Part 2**: `smdFinTrajectory`, `smdFinTrajectory_zero`,
  `smdFinTrajectory_succ`, `matrix_smd_exponential_convergence_pmf`,
  `matrix_smd_exponential_convergence`.

## Source correspondence

- `matrix_mirror_descent.tex`:
  - Section III (`L214–223`, Remark 1): `bregmanDivergence_le_of_segment_hessian_bound`,
    `bregmanRatioConstant_bddAbove`, `bregmanRatioConstant_nonneg`,
    `bregmanRatioConstant_pos_of_ne`, `bregmanDivergence_le_bregmanRatioConstant_mul_norm_sq`,
    `bregmanRatioConstant_le_half_C`.
  - Section IV-C (`L360–372`): `smd_bregman_descent_bregman_loss`.
  - Section IV-C (`L375–380`, Lemma 4): `projRowSpan`, `orthogonal_decomp_feasible`.
  - Section IV-C (`L382–412`, Lemma 5) & Section III (`L214–219`):
    `deterministic_bregman_contraction_bound`, `expected_bregman_contraction_step_pmf`,
    `expected_bregman_contraction_step`, `matrix_smd_exponential_convergence_pmf`,
    `matrix_smd_exponential_convergence`.

## Formalization Notes

The paper's proof of Lemma 5 (`matrix_mirror_descent.tex:408`) bounds `‖P‖_F^2` below via
`D_ψ(P + W_{t-1}, W_{t-1}) / L` as though `P + W_{t-1} ∈ ℬ`; `Errata.lean` constructs a
counterexample to that intermediate step, while `breg_ratio_proj` below proves the needed bound
`D_ψ(W_*, W_{t-1}) ≤ L ‖P‖_F^2` directly along the dual segment (see
`README.md#formalization-notes`).
-/

public section
noncomputable section
open Filter MeasureTheory Set Topology
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius ProbabilityTheory
namespace Papers.arxiv_2602_18997

private abbrev FM (d k : ℕ) := Matrix (Fin d) (Fin k) ℝ
private abbrev EM (d k : ℕ) := EuclideanSpace ℝ (Fin d × Fin k)
private abbrev CV (d k : ℕ) := EuclideanSpace ℝ (Fin k × Fin d)
private abbrev LCS := LinearConstraintSystem
private abbrev rowSpan {d k p : ℕ} (S : LCS d k p) := Submodule.span ℝ (Set.range S.row)
private abbrev sLin {d k p : ℕ} (S : LCS d k p) := S.matrixRep.toEuclideanLin
local notation "A16" => Assumptions1To6
local notation "bD" => bregmanDivergence
local notation "bSub" => bregmanSublevel
local notation "bRC" => bregmanRatioConstant
local notation "bLB" => Optimization.bregmanDivergence_ge_half_mul_norm_sq
local notation "bGN" => bregmanDivergence_ge_half_nu_norm_sq
local notation "itSub" => smd_iterate_mem_bregmanSublevel
local notation "dualE" => InnerProductSpace.toDual ℝ
local notation "adj" => LinearMap.adjoint
local notation "memSpan" => Submodule.mem_span_range_iff_exists_fun
local notation "mOrth" => Submodule.mem_orthogonal
local notation "irn" => real_inner_le_norm
local notation "mln" => mul_le_mul_of_nonneg_left
local notation "rIC" => real_inner_comm
local notation "rIS" => real_inner_self_eq_norm_sq
local notation "rIL" => real_inner_smul_left
local notation "gr" => gradient
local notation "DF" => Differentiable ℝ
local notation "sCV" => StrongConvexOn univ
local notation "trObj" => trainingObjective
local notation "fsc" => Finset.sum_congr rfl
local notation "to2" => WithLp.toLp 2
local notation "of2" => WithLp.ofLp_injective 2
private lemma mSub {d k : ℕ} {ψ : FM d k → ℝ} {Ws W₀ W : FM d k} :
    W ∈ bSub ψ Ws W₀ ↔ bD ψ Ws W ≤ bD ψ Ws W₀ := mem_bregmanSublevel_iff
private lemma sqSubPos {E : Type*} [NormedAddCommGroup E] {u v : E} (h : u ≠ v) : 0 < ‖u - v‖ ^ 2 :=
  sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h))

/-! ### Frobenius Inner-Product & Euclidean Bridge Helpers -/
private lemma igf {d k : ℕ} (f : FM d k → ℝ) (V H : FM d k) : ⟪gr f V, H⟫_ℝ = fderiv ℝ f V H := by
  have hm : (@NormedSpace.toModule ℝ (FM d k) _ Matrix.frobeniusSeminormedAddCommGroup
      Matrix.frobeniusInnerProductSpace.toNormedSpace) = Matrix.module := Module.ext <| funext
    fun r ↦ funext fun A ↦ ext_inner_left ℝ fun B ↦ (rIC _ _).trans <|
      (Matrix.frobeniusInnerProductSpace.smul_left A B r).trans
        ((Matrix.frobenius_inner_smul_left r A B).symm.trans (rIC _ B).symm)
  rw [gradient, InnerProductSpace.toDual_symm_apply]; congr 2
private lemma breg_inner {d k : ℕ} {f : FM d k → ℝ} {V : FM d k} (hf : DifferentiableAt ℝ f V)
    (U : FM d k) : bD f U V = f U - f V - ⟪gr f V, U - V⟫_ℝ := by
  rw [bregmanDivergence_matrix_eq_trace hf U, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial]
private lemma breg_nn {d k : ℕ} {ψ : FM d k → ℝ} {ν : ℝ} (hν : 0 < ν) (hd : DF ψ) (hsc : sCV ν ψ)
    (U V : FM d k) : 0 ≤ bD ψ U V :=
  (mul_nonneg (half_pos hν).le (sq_nonneg _)).trans (bGN hsc (hd V) U)
private lemma breg_pos {d k : ℕ} {ψ : FM d k → ℝ} {ν : ℝ} (hν : 0 < ν) (hd : DF ψ) (hsc : sCV ν ψ)
    {U V : FM d k} (hne : U ≠ V) : 0 < bD ψ U V :=
  (mul_pos (half_pos hν) (sqSubPos hne)).trans_le (bGN hsc (hd V) U)
private def eucLIE (d k : ℕ) : FM d k ≃ₗᵢ[ℝ] EM d k where
  toFun W := to2 fun ij : Fin d × Fin k ↦ W ij.1 ij.2
  invFun x := Matrix.of fun i j ↦ x.ofLp (i, j)
  left_inv _ := (by ext _ _; rfl); right_inv _ := (by ext ⟨_, _⟩; rfl)
  map_add' _ _ := (by ext ⟨_, _⟩; rfl); map_smul' _ _ := (by ext ⟨_, _⟩; rfl)
  norm_map' W := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [EuclideanSpace.norm_sq_eq, ← rIS, Matrix.frobenius_real_inner_eq_sum_mul,
      Fintype.sum_prod_type]; exact fsc fun _ _ ↦ fsc fun _ _ ↦ by simp [sq]
private def euc (d k : ℕ) := (eucLIE d k).toContinuousLinearEquiv
private abbrev push {d k : ℕ} (f : FM d k → ℝ) : EM d k → ℝ := fun x ↦ f ((euc d k).symm x)
private lemma push_comp {d k : ℕ} (f : FM d k → ℝ) : f = push f ∘ euc d k :=
  funext fun _ ↦ congrArg f ((euc d k).symm_apply_apply _).symm
private lemma norm_euc {d k : ℕ} (W : FM d k) : ‖euc d k W‖ = ‖W‖ := (eucLIE d k).norm_map W
private lemma inner_euc {d k : ℕ} (U V : FM d k) : ⟪euc d k U, euc d k V⟫_ℝ = ⟪U, V⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.frobenius_real_inner_eq_sum_mul, dotProduct,
    Fintype.sum_prod_type]; exact fsc fun _ _ ↦ fsc fun _ _ ↦ by simp [euc, eucLIE, mul_comm]
private lemma fderiv_euc {d k : ℕ} {f : FM d k → ℝ} {f' : EM d k → ℝ} (hf' : DF f')
    (hfeq : f = f' ∘ euc d k) (W H : FM d k) :
    fderiv ℝ f W H = fderiv ℝ f' (euc d k W) (euc d k H) :=
  hfeq ▸ DFunLike.congr_fun ((hf' _).hasFDerivAt.comp W (euc d k).hasFDerivAt).fderiv H
private lemma bregman_euc {d k : ℕ} {ψ : FM d k → ℝ} {ψ' : EM d k → ℝ} (hψd : DF ψ) (hψ'd : DF ψ')
    (hψeq : ψ = ψ' ∘ euc d k) (U V : FM d k) : bD ψ' (euc d k U) (euc d k V) = bD ψ U V := by
  rw [bregmanDivergence_def, breg_inner (hψd V) U, igf, fderiv_euc hψ'd hψeq V (U - V), map_sub]
  simp [hψeq]
private lemma euc_grad {d k : ℕ} {ψ : FM d k → ℝ} (hψ : DF ψ) (Z : FM d k) :
    euc d k (gr ψ Z) = gr (push ψ) (euc d k Z) := ext_inner_right ℝ fun h ↦ by
  rw [← (euc d k).apply_symm_apply h, inner_euc, igf, fderiv_euc (hψ.comp
    (euc d k).symm.differentiable) (push_comp ψ) Z ((euc d k).symm h), (euc d k).apply_symm_apply,
    ← InnerProductSpace.toDual_symm_apply]; rfl
section EucHelpers
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
private lemma grad_c1 {ψ : E → ℝ} (hψ : ContDiff ℝ (2 : ℕ∞) ψ) : ContDiff ℝ (1 : ℕ∞) (gr ψ) :=
  (dualE E).symm.contDiff.comp (hψ.fderiv_right (by decide))
private lemma breg_euc (ψ : E → ℝ) (a b : E) : bD ψ a b = ψ a - ψ b - ⟪gr ψ b, a - b⟫_ℝ := by
  rw [bregmanDivergence_def, ← InnerProductSpace.toDual_symm_apply]; rfl
private lemma breg_symm (ψ : E → ℝ) (x y : E) : bD ψ x y + bD ψ y x = ⟪gr ψ x - gr ψ y, x - y⟫_ℝ :=
  by rw [breg_euc, breg_euc, ← neg_sub x y, inner_neg_right, inner_sub_left]; ring
private lemma breg_three (ψ : E → ℝ) (x y z : E) :
    bD ψ x z - bD ψ x y - bD ψ y z = ⟪gr ψ z - gr ψ y, y - x⟫_ℝ := by
  simp only [breg_euc, inner_sub_left, inner_sub_right]; ring
private lemma grad_sm {ψ : E → ℝ} (hd : DF ψ) {ν : ℝ} (hsc : sCV ν ψ) (x y : E) :
    ν * ‖x - y‖ ^ 2 ≤ ⟪gr ψ x - gr ψ y, x - y⟫_ℝ := by
  have := bLB hsc (mem_univ y) (mem_univ x) (hd x); rw [norm_sub_rev y x] at this
  linarith [bLB hsc (mem_univ x) (mem_univ y) (hd y), breg_symm ψ x y]

end EucHelpers

/-! ### Remark 1: Finiteness and Bounds for `bregmanRatioConstant` -/
private lemma euc_lineMap_mem_seg {d k : ℕ} (U V : FM d k) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (euc d k).symm (AffineMap.lineMap (euc d k V) (euc d k U) s) ∈ segment ℝ V U :=
  ⟨1 - s, s, sub_nonneg.mpr hs.2, hs.1, sub_add_cancel 1 s, by
    rw [AffineMap.lineMap_apply_module, map_add, map_smul, map_smul,
      (euc d k).symm_apply_apply, (euc d k).symm_apply_apply]⟩

private lemma breg_le_hess {d k : ℕ} {ψ : FM d k → ℝ} (hdψ : DF ψ) (U V : FM d k)
    (hc2 : ∀ W ∈ segment ℝ V U, ContDiffAt ℝ (2 : ℕ∞) ψ W)
    {M : ℝ} (hb : ∀ w ∈ segment ℝ (euc d k V) (euc d k U), ∀ h : EM d k,
      ⟪h, fderiv ℝ (gr (push ψ)) w h⟫_ℝ ≤ M * ‖h‖ ^ 2) : bD ψ U V ≤ (M / 2) * ‖U - V‖ ^ 2 := by
  let Φ := euc d k
  have hd : DF (push ψ) := hdψ.comp Φ.symm.differentiable
  let γ : ℝ → EM d k := AffineMap.lineMap (Φ V) (Φ U)
  let g' (s : ℝ) := ⟪gr (push ψ) (γ s), Φ U - Φ V⟫_ℝ
  have hg (s) : HasDerivAt (fun s ↦ push ψ (γ s)) (g' s) s := by
    simpa [Function.comp_def, g', gradient] using
      (hd (γ s)).hasFDerivAt.comp_hasDerivAt s AffineMap.hasDerivAt_lineMap
  have hgd (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : DifferentiableAt ℝ (gr (push ψ)) (γ s) := by
    have h1 := (hc2 _ (euc_lineMap_mem_seg U V hs)).comp (γ s) Φ.symm.contDiff.contDiffAt
    have h2 : ContDiffAt ℝ (1 : ℕ∞) (gr (push ψ)) (γ s) :=
      ((dualE (EM d k)).symm.contDiff.contDiffAt).comp (γ s)
        (h1.fderiv_right (by decide : (1 : WithTop ℕ∞) + 1 ≤ (2 : ℕ∞)))
    exact h2.differentiableAt one_ne_zero
  have hg' (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      HasDerivAt g' ⟪Φ U - Φ V, fderiv ℝ (gr (push ψ)) (γ s) (Φ U - Φ V)⟫_ℝ s := by
    rw [show g' = fun t ↦ ⟪Φ U - Φ V, gr (push ψ) (γ t)⟫_ℝ from funext fun _ ↦ rIC _ _]
    simpa using (hasDerivAt_const s (Φ U - Φ V)).inner ℝ
      ((hgd s hs).hasFDerivAt.comp_hasDerivAt s AffineMap.hasDerivAt_lineMap)
  have hdg (s) (hs : s ∈ Icc (0 : ℝ) 1) : g' s - g' 0 ≤ s * (M * ‖U - V‖ ^ 2) := by
    simpa only [sub_zero, mul_comm s] using (convex_Icc (0 : ℝ) 1).image_sub_le_mul_sub_of_deriv_le
      (fun s hs' ↦ (hg' s hs').continuousAt.continuousWithinAt)
      (fun s hs' ↦ (hg' s (interior_subset hs')).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [(hg' t (interior_subset ht)).deriv]
        have hseg : γ t ∈ segment ℝ (Φ V) (Φ U) :=
          (segment_eq_image_lineMap ℝ (Φ V) (Φ U)).symm ▸ ⟨t, interior_subset ht, rfl⟩
        have hbv := hb (γ t) hseg (Φ (U - V))
        rwa [norm_euc, map_sub] at hbv)
      0 (left_mem_Icc.mpr zero_le_one) s hs hs.1
  let F (s : ℝ) := push ψ (γ s) - push ψ (Φ V) - s * g' 0 - s ^ 2 / 2 * (M * ‖U - V‖ ^ 2)
  have hF (s) : HasDerivAt F (g' s - g' 0 - s * (M * ‖U - V‖ ^ 2)) s := ((((hg s).sub_const _).sub
    (((hasDerivAt_id s).mul_const _).congr_deriv (one_mul _))).sub (((hasDerivAt_pow 2 s).div_const
      2).mul_const _)).congr_deriv (by ring)
  have h1 := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
    (fun s _ ↦ (hF s).continuousAt.continuousWithinAt) (fun s _ ↦ (hF s).hasDerivWithinAt)
    (fun s hs ↦ sub_nonpos.mpr (hdg s (interior_subset hs)))
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  rw [← bregman_euc hdψ hd (push_comp ψ) U V, breg_euc]
  simp only [F, γ, g', AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one,
    zero_pow two_ne_zero, zero_div, zero_mul, sub_zero, one_mul, one_pow, one_div] at h1; linarith

/-- **Second-order segment Taylor upper bound** for potentials `C²` on a segment. -/
theorem bregmanDivergence_le_of_segment_hessian_bound {d k : ℕ} {ψ : Matrix (Fin d) (Fin k) ℝ → ℝ}
    (hdψ : Differentiable ℝ ψ) {U V : Matrix (Fin d) (Fin k) ℝ}
    (hc2 : ∀ W ∈ segment ℝ V U, ContDiffAt ℝ 2 ψ W)
    {M : ℝ} (hbound : ∀ W ∈ segment ℝ V U,
      ∀ H : Matrix (Fin d) (Fin k) ℝ, ⟪H, fderiv ℝ (gradient ψ) W H⟫_ℝ ≤ M * ‖H‖ ^ 2) :
    bregmanDivergence ψ U V ≤ (M / 2) * ‖U - V‖ ^ 2 := by
  let Φ := euc d k
  have hgd' (W : FM d k) (hW : W ∈ segment ℝ V U) : DifferentiableAt ℝ (gr (push ψ)) (Φ W) := by
    have h1 := (hc2 W hW).comp (Φ W) Φ.symm.contDiff.contDiffAt
    have h2 : ContDiffAt ℝ (1 : ℕ∞) (gr (push ψ)) (Φ W) :=
      ((dualE (EM d k)).symm.contDiff.contDiffAt).comp (Φ W)
        (h1.fderiv_right (by decide : (1 : WithTop ℕ∞) + 1 ≤ (2 : ℕ∞)))
    exact h2.differentiableAt one_ne_zero
  have hfg (W : FM d k) (hW : W ∈ segment ℝ V U) (H : FM d k) :
      fderiv ℝ (gr ψ) W H = Φ.symm (fderiv ℝ (gr (push ψ)) (Φ W) (Φ H)) := by
    rw [show gr ψ = fun Z ↦ Φ.symm (gr (push ψ) (Φ Z)) from funext fun Z ↦ by
      rw [← euc_grad hdψ, Φ.symm_apply_apply]]
    exact DFunLike.congr_fun ((Φ.symm.hasFDerivAt.comp (Φ W) (hgd' W hW).hasFDerivAt).comp W
      Φ.hasFDerivAt).fderiv H
  refine breg_le_hess hdψ U V hc2 fun w ⟨a, b, ha, hb, hab, hwe⟩ h ↦ ?_
  have hW : Φ.symm w ∈ segment ℝ V U := ⟨a, b, ha, hb, hab, by simp [← hwe, Φ]⟩
  have hlin := hbound (Φ.symm w) hW (Φ.symm h)
  rwa [hfg (Φ.symm w) hW, ← inner_euc, Φ.apply_symm_apply, Φ.apply_symm_apply,
    ← norm_euc (Φ.symm h), Φ.apply_symm_apply] at hlin

/-- **Remark 1 (finiteness of `L`)**: the Bregman ratio set on `ℬ` is `BddAbove`. -/
theorem bregmanRatioConstant_bddAbove {d k p : ℕ} {S : LinearConstraintSystem d k p}
    {ψ : Matrix (Fin d) (Fin k) ℝ → ℝ} {ℓ : Fin p → ℝ → ℝ} {W₀ W_star : Matrix (Fin d) (Fin k) ℝ}
    {ν μ η C : ℝ} (hAssm : Assumptions1To6 S ψ ℓ W₀ W_star ν μ η C) : BddAbove {r : ℝ | ∃ U ∈
      bregmanSublevel ψ W_star W₀, ∃ V ∈ bregmanSublevel ψ W_star W₀, U ≠ V ∧ r =
      bregmanDivergence ψ U V / ‖U - V‖ ^ 2} := by
  let Φ := euc d k; let ψ' := push ψ; let K := Φ '' bSub ψ W_star W₀
  have hℬ_comp := isCompact_bregmanSublevel hAssm.nu_pos hAssm.psi_differentiable
    hAssm.psi_strongConvex W_star W₀
  have hK_comp : IsCompact K := hℬ_comp.image Φ.continuous
  have hK_ne : K.Nonempty := ⟨Φ W₀, W₀, mSub.mpr le_rfl, rfl⟩
  have hψ'_loc : ∀ x ∈ K, ContDiffAt ℝ (2 : ℕ∞) ψ' x := fun x ⟨W, hW, hx⟩ ↦
    hx ▸ (hAssm.psi_contDiffAt W hW).comp (Φ W) Φ.symm.contDiff.contDiffAt
  have hU_ex : ∀ x ∈ K, ∃ U : Set (EM d k), IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ (2 : ℕ∞) ψ' U :=
    fun x hx ↦
      let ⟨U₀, hU₀_nhds, hU₀_diff⟩ := (hψ'_loc x hx).contDiffOn le_rfl (by simp)
      let ⟨U, hU_sub, hU_open, hxU⟩ := mem_nhds_iff.mp hU₀_nhds
      ⟨U, hU_open, hxU, hU₀_diff.mono hU_sub⟩
  choose U_op hU_open hxU hU_diff using hU_ex
  let V_op : Set (EM d k) := ⋃ x, ⋃ hx : x ∈ K, U_op x hx
  have hV_open : IsOpen V_op := isOpen_iUnion fun x ↦ isOpen_iUnion fun hx ↦ hU_open x hx
  have hK_sub : K ⊆ V_op := fun x hx ↦ mem_iUnion.mpr ⟨x, mem_iUnion.mpr ⟨hx, hxU x hx⟩⟩
  have hV_diff : ContDiffOn ℝ (2 : ℕ∞) ψ' V_op := fun y hy ↦ by
    obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.mp hy
    exact ((hU_diff x hx y hyx).contDiffAt ((hU_open x hx).mem_nhds hyx)).contDiffWithinAt
  have hgrad_c1 : ContDiffOn ℝ (1 : ℕ∞) (gr ψ') V_op := fun y hy ↦
    ((dualE (EM d k)).symm.contDiff.contDiffAt.comp y (((hV_diff y hy).contDiffAt
      (hV_open.mem_nhds hy)).fderiv_right
      (by decide : (1 : WithTop ℕ∞) + 1 ≤ (2 : ℕ∞)))).contDiffWithinAt
  have hrad_ex : ∀ x : EM d k, ∃ rx > 0, (x ∈ K → Metric.closedBall x (2 * rx) ⊆ V_op) :=
    fun x ↦ by
      by_cases hx : x ∈ K
      · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV_open x (hK_sub hx)
        exact ⟨ε / 3, by positivity, fun _ ↦
          (Metric.closedBall_subset_ball (by linarith)).trans hball⟩
      · exact ⟨1, one_pos, fun hx' ↦ (hx hx').elim⟩
  choose rx hrx_pos hrx_sub using hrad_ex
  obtain ⟨s, hs_sub, hs_fin, hs_cov⟩ := hK_comp.elim_finite_subcover_image
    (fun x _ ↦ Metric.isOpen_ball) fun x hx ↦ mem_biUnion hx (Metric.mem_ball_self (hrx_pos x))
  let sf : Finset (EM d k) := hs_fin.toFinset
  have hsf_ne : sf.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hK_ne
    obtain ⟨x, hx_s, _⟩ := mem_iUnion₂.mp (hs_cov hx₀)
    exact ⟨x, hs_fin.mem_toFinset.mpr hx_s⟩
  let r := sf.inf' hsf_ne rx
  have hr_pos : 0 < r := (Finset.lt_inf'_iff hsf_ne).mpr fun x _ ↦ hrx_pos x
  let K_th : Set (EM d k) := ⋃ x ∈ sf, Metric.closedBall x (2 * rx x)
  have hK_th_sub : K_th ⊆ V_op :=
    iUnion₂_subset fun x hx ↦ hrx_sub x (hs_sub (hs_fin.mem_toFinset.mp hx))
  have hK_th_comp : IsCompact K_th :=
    sf.isCompact_biUnion fun x _ ↦ isCompact_closedBall x (2 * rx x)
  obtain ⟨M₀, hM₀⟩ := hK_th_comp.exists_bound_of_continuousOn
    ((hgrad_c1.continuousOn_fderiv_of_isOpen hV_open le_rfl).norm.mono hK_th_sub)
  have hgr_cont : Continuous (gr ψ') := by
    have h1 := continuous_gradient_of_convexOn (hAssm.psi_strongConvex.convexOn fun _ ↦ by
      have := hAssm.nu_pos; positivity) hAssm.psi_differentiable
    rw [show gr ψ' = fun x ↦ Φ (gr ψ (Φ.symm x)) from funext fun x ↦ by
      rw [euc_grad hAssm.psi_differentiable, Φ.apply_symm_apply]]
    exact Φ.continuous.comp (h1.comp Φ.symm.continuous)
  have hbreg_cont : Continuous (fun q : EM d k × EM d k ↦ bD ψ' q.1 q.2) := by
    have hd' := hAssm.psi_differentiable.comp Φ.symm.differentiable
    simp_rw [breg_euc ψ']
    exact ((hd'.continuous.comp continuous_fst).sub (hd'.continuous.comp continuous_snd)).sub
      ((hgr_cont.comp continuous_snd).inner (continuous_fst.sub continuous_snd))
  obtain ⟨M₁, hM₁⟩ := (hK_comp.prod hK_comp).exists_bound_of_continuousOn hbreg_cont.continuousOn
  refine ⟨max (max M₀ 0 / 2) (max M₁ 0 / r ^ 2), fun t ⟨U, hU, V, hV, hUV, ht⟩ ↦ ?_⟩
  rw [ht, div_le_iff₀ (sqSubPos hUV)]
  by_cases hle : ‖Φ U - Φ V‖ ≤ r
  · have hseg_th : ∀ w ∈ segment ℝ (Φ V) (Φ U), w ∈ K_th := by
      obtain ⟨x, hx_s, hx_ball⟩ := mem_iUnion₂.mp (hs_cov ⟨V, hV, rfl⟩)
      have hx_sf : x ∈ sf := hs_fin.mem_toFinset.mpr hx_s
      have hrx_ge : r ≤ rx x := Finset.inf'_le rx hx_sf
      intro w ⟨a, b, ha, hb, hab, hw⟩
      have hdw : dist w (Φ V) ≤ rx x := by
        have hsub : w - Φ V = b • (Φ U - Φ V) := by
          calc w - Φ V = (a • Φ V + b • Φ U) - (a + b) • Φ V := by rw [hw, hab, one_smul]
            _ = b • (Φ U - Φ V) := by module
        rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg hb]
        exact ((mul_le_of_le_one_left (norm_nonneg _) (by linarith)).trans hle).trans hrx_ge
      refine mem_biUnion hx_sf ?_
      rw [Metric.mem_closedBall]
      linarith [dist_triangle w (Φ V) x, Metric.mem_ball.mp hx_ball]
    have hc2_seg : ∀ W ∈ segment ℝ V U, ContDiffAt ℝ (2 : ℕ∞) ψ W :=
      fun W ⟨a, b, ha, hb, hab, hW⟩ ↦ by
        have hw : Φ W ∈ segment ℝ (Φ V) (Φ U) := ⟨a, b, ha, hb, hab, by
          rw [← hW, map_add, map_smul, map_smul]⟩
        exact (((hV_diff _ (hK_th_sub (hseg_th _ hw))).contDiffAt
          (hV_open.mem_nhds (hK_th_sub (hseg_th _ hw)))).comp W
          Φ.contDiff.contDiffAt).congr_of_eventuallyEq (Eventually.of_forall fun Z ↦
            (congrFun (push_comp ψ) Z).symm)
    have hb_seg : bD ψ U V ≤ (max M₀ 0 / 2) * ‖U - V‖ ^ 2 :=
      breg_le_hess hAssm.psi_differentiable U V hc2_seg (M := max M₀ 0) fun w hw h ↦
        (irn _ _).trans ((mln ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right ((le_abs_self _).trans ((hM₀ w (hseg_th w hw)).trans
            (le_max_left M₀ 0))) (norm_nonneg _))) (norm_nonneg _)).trans_eq (by ring))
    exact hb_seg.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  · push Not at hle
    have hd'_eq : bD ψ U V = bD ψ' (Φ U) (Φ V) :=
      (bregman_euc hAssm.psi_differentiable (hAssm.psi_differentiable.comp Φ.symm.differentiable)
        (push_comp ψ) U V).symm
    have hU_M₁ : bD ψ U V ≤ max M₁ 0 := hd'_eq ▸ (le_abs_self _).trans
      ((hM₁ (Φ U, Φ V) ⟨⟨U, hU, rfl⟩, ⟨V, hV, rfl⟩⟩).trans (le_max_left M₁ 0))
    have hnorm_sq : r ^ 2 ≤ ‖U - V‖ ^ 2 := by
      rw [← norm_euc (U - V), map_sub]
      exact pow_le_pow_left₀ hr_pos.le hle.le 2
    have hdiv_le : bD ψ U V ≤ (max M₁ 0 / r ^ 2) * ‖U - V‖ ^ 2 :=
      hU_M₁.trans <| by
        calc max M₁ 0 = (max M₁ 0 / r ^ 2) * r ^ 2 := by field_simp [hr_pos.ne']
          _ ≤ (max M₁ 0 / r ^ 2) * ‖U - V‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hnorm_sq (by positivity)
    exact hdiv_le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))

/-- `bregmanRatioConstant ψ W_star W₀` is nonnegative under Assumptions 1–6. -/
theorem bregmanRatioConstant_nonneg {d k p : ℕ} {S : LinearConstraintSystem d k p}
    {ψ : Matrix (Fin d) (Fin k) ℝ → ℝ} {ℓ : Fin p → ℝ → ℝ} {W₀ W_star : Matrix (Fin d) (Fin k) ℝ}
    {ν μ η C : ℝ} (hAssm : Assumptions1To6 S ψ ℓ W₀ W_star ν μ η C) :
    0 ≤ bregmanRatioConstant ψ W_star W₀ := bregmanRatioConstant_def ψ W_star W₀ ▸
  Real.sSup_nonneg fun _ ⟨U, _, V, _, _, hr⟩ ↦ hr ▸ div_nonneg (breg_nn hAssm.nu_pos
    hAssm.psi_differentiable hAssm.psi_strongConvex U V) (sq_nonneg _)

/-- Whenever `W₀ ≠ W_star`, `0 < bregmanRatioConstant ψ W_star W₀`. -/
theorem bregmanRatioConstant_pos_of_ne {d k p : ℕ} {S : LinearConstraintSystem d k p}
    {ψ : Matrix (Fin d) (Fin k) ℝ → ℝ} {ℓ : Fin p → ℝ → ℝ} {W₀ W_star : Matrix (Fin d) (Fin k) ℝ}
    {ν μ η C : ℝ} (hAssm : Assumptions1To6 S ψ ℓ W₀ W_star ν μ η C) (hne : W₀ ≠ W_star) :
    0 < bregmanRatioConstant ψ W_star W₀ :=
  bregmanRatioConstant_def ψ W_star W₀ ▸ (div_pos (breg_pos hAssm.nu_pos hAssm.psi_differentiable
    hAssm.psi_strongConvex hne.symm) (sqSubPos hne.symm)).trans_le (le_csSup
    (bregmanRatioConstant_bddAbove hAssm) ⟨W_star, mSub.mpr (bregmanDivergence_self ψ W_star ▸
      breg_nn hAssm.nu_pos hAssm.psi_differentiable hAssm.psi_strongConvex W_star W₀),
      W₀, mSub.mpr le_rfl, hne.symm, rfl⟩)

/-- **Upper Bregman quadratic bound on `ℬ`**: for `U, V ∈ ℬ`, `D_ψ(U, V) ≤ L ‖U - V‖_F^2`. -/
theorem bregmanDivergence_le_bregmanRatioConstant_mul_norm_sq {d k p : ℕ}
    {S : LinearConstraintSystem d k p} {ψ : Matrix (Fin d) (Fin k) ℝ → ℝ} {ℓ : Fin p → ℝ → ℝ}
    {W₀ W_star : Matrix (Fin d) (Fin k) ℝ} {ν μ η C : ℝ}
    (hAssm : Assumptions1To6 S ψ ℓ W₀ W_star ν μ η C) {U V : Matrix (Fin d) (Fin k) ℝ}
    (hU : U ∈ bregmanSublevel ψ W_star W₀) (hV : V ∈ bregmanSublevel ψ W_star W₀) :
    bregmanDivergence ψ U V ≤ bregmanRatioConstant ψ W_star W₀ * ‖U - V‖ ^ 2 := by
  rcases eq_or_ne U V with rfl | hUV; · simp
  exact (div_le_iff₀ (sqSubPos hUV)).mp <| (bregmanRatioConstant_def ψ W_star W₀).symm ▸
    le_csSup (bregmanRatioConstant_bddAbove hAssm) ⟨U, hU, V, hV, hUV, rfl⟩

/-- **Sharp upper bound `L ≤ C / 2` on convex sublevel sets** (Remark 1). -/
theorem bregmanRatioConstant_le_half_C {d k p : ℕ} {S : LinearConstraintSystem d k p}
    {ψ : Matrix (Fin d) (Fin k) ℝ → ℝ} {ℓ : Fin p → ℝ → ℝ} {W₀ W_star : Matrix (Fin d) (Fin k) ℝ}
    {ν μ η C : ℝ} (hAssm : Assumptions1To6 S ψ ℓ W₀ W_star ν μ η C)
    (hconv : Convex ℝ (bregmanSublevel ψ W_star W₀)) :
    bregmanRatioConstant ψ W_star W₀ ≤ C / 2 := by
  rw [bregmanRatioConstant_def]; refine Real.sSup_le (fun r ⟨U, hU, V, hV, hUV, hr⟩ ↦ ?_)
    (by linarith [hAssm.hessian_bound_pos])
  rw [hr, div_le_iff₀ (sqSubPos hUV)]; exact bregmanDivergence_le_of_segment_hessian_bound
    hAssm.psi_differentiable (fun W hW ↦ hAssm.psi_contDiffAt W (hconv.segment_subset hV hU hW))
    fun W hW H ↦ hAssm.hessian_bound W (hconv.segment_subset hV hU hW) H

/-! ### Lemma 3: One-Step Bregman Descent with Batch-Loss Divergence -/
/-- **Lemma 3**:
`D_ψ(W_*, W_next) + η D_{ℒ_t}(W_*, W_prev) ≤ D_ψ(W_*, W_prev)`. -/
theorem smd_bregman_descent_bregman_loss {d k p B : ℕ} {S : LinearConstraintSystem d k p}
    {ψ : Matrix (Fin d) (Fin k) ℝ → ℝ} {ℓ : Fin p → ℝ → ℝ} {ν μ η : ℝ}
    (hAssm : Assumptions1To4 S ψ ℓ ν μ η) (hB : 0 < B) {batch : Fin B → Fin p}
    {W_prev W_next W_star : Matrix (Fin d) (Fin k) ℝ}
    (hstep : IsMatrixSMDStep ψ η (batchLoss S ℓ batch) W_prev W_next)
    (hW_star : S.IsFeasible W_star) : bregmanDivergence ψ W_star W_next + η * bregmanDivergence
      (batchLoss S ℓ batch) W_star W_prev ≤ bregmanDivergence ψ W_star W_prev := by
  have hid := smd_bregman_identity (hAssm.psi_differentiable W_prev)
    (hAssm.psi_differentiable W_next) hAssm.loss hstep hW_star
  have hsnn := (convexOn_univ_iff_bregmanDivergence_nonneg (Differentiable.fun_sub
    hAssm.psi_differentiable ((batchLoss_differentiable S hAssm.loss.differentiable
      batch).const_mul η))).1 (hAssm.step_convex hB batch) W_next W_prev
  linarith [mul_nonneg hAssm.eta_pos.le (batchLoss_nonneg S hAssm.loss.nonneg batch W_next)]

/-! ### Lemma 4: Orthogonal Constraint-Span Decomposition -/
private abbrev adjK {d k p : ℕ} (S : LCS d k p) := LinearMap.range (adj (sLin S))
private lemma adj_ofLp {d k p : ℕ} (S : LCS d k p) (c : EuclideanSpace ℝ (Fin p))
    (jk : Fin k × Fin d) : (adj (sLin S) c).ofLp jk = ∑ r, c.ofLp r * S.row r jk.2 jk.1 := by
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, S.matrixRep_apply]; exact fsc fun _ _ ↦ mul_comm _ _

/-- Orthogonal projection of `V` onto `Submodule.span ℝ (Set.range S.row)`. -/
def projRowSpan {d k p : ℕ} (S : LinearConstraintSystem d k p) (V : Matrix (Fin d) (Fin k) ℝ) :
    Matrix (Fin d) (Fin k) ℝ := Matrix.of fun i j ↦ ((LinearMap.range
  (LinearMap.adjoint S.matrixRep.toEuclideanLin)).starProjection (WithLp.toLp 2 V.vec)).ofLp (j, i)

/-- Unapplied definitional equation for `projRowSpan`. -/
theorem projRowSpan_def {d k p : ℕ} (S : LinearConstraintSystem d k p)
    (V : Matrix (Fin d) (Fin k) ℝ) : projRowSpan S V = Matrix.of fun i j ↦ ((LinearMap.range
  (LinearMap.adjoint S.matrixRep.toEuclideanLin)).starProjection
    (WithLp.toLp 2 V.vec)).ofLp (j, i) := by rfl

private lemma mem_span_adj {d k p : ℕ} (S : LCS d k p) {M : FM d k} (hM : to2 M.vec ∈ adjK S) :
    M ∈ rowSpan S := by
  obtain ⟨cl, hc⟩ := hM; refine (memSpan ℝ).mpr ⟨fun i ↦ cl.ofLp i, ?_⟩; ext i j
  have hc' := congr_arg (fun z : CV d k ↦ z.ofLp (j, i)) hc; rw [adj_ofLp] at hc'
  simpa [Matrix.vec, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using hc'

/-- `projRowSpan S V` lies in `Submodule.span ℝ (Set.range S.row)`. -/
theorem projRowSpan_mem_span {d k p : ℕ} (S : LinearConstraintSystem d k p)
    (V : Matrix (Fin d) (Fin k) ℝ) : projRowSpan S V ∈ Submodule.span ℝ (Set.range S.row) :=
  mem_span_adj S <| (of2 (by ext; simp [projRowSpan, Matrix.vec]) : to2 (projRowSpan S V).vec =
    (adjK S).starProjection (to2 V.vec)) ▸ (adjK S).starProjection_apply_mem _

private lemma col_inner {d k : ℕ} (A B : FM d k) (u : CV d k) (hu : ∀ i j, u.ofLp (j, i) = B i j) :
    ⟪to2 A.vec, u⟫_ℝ = ⟪A, B⟫_ℝ := by
  rw [PiLp.inner_apply, Matrix.frobenius_real_inner_eq_sum_mul, Fintype.sum_prod_type_right]
  exact fsc fun _ _ ↦ fsc fun _ _ ↦ by simp [Matrix.vec, hu, mul_comm]
private lemma row_inner {d k p : ℕ} (S : LCS d k p) (u : CV d k) (M : FM d k)
    (hu : to2 M.vec = u) (i : Fin p) :
    ⟪S.row i, M⟫_ℝ = ⟪adj (sLin S) (EuclideanSpace.single i 1), u⟫_ℝ := (rIC _ _).trans <|
  (col_inner M (S.row i) (adj (sLin S) (EuclideanSpace.single i 1)) fun _ _ ↦ by
    rw [adj_ofLp]; simp).symm.trans <| by rw [hu, rIC]

/-- The residual `V - projRowSpan S V` is Frobenius-orthogonal to `span (Set.range S.row)`. -/
theorem projRowSpan_orthogonal_span {d k p : ℕ} (S : LinearConstraintSystem d k p)
    (V : Matrix (Fin d) (Fin k) ℝ) :
    ∀ R ∈ Submodule.span ℝ (Set.range S.row), ⟪R, V - projRowSpan S V⟫_ℝ = 0 := by
  intro R hR; obtain ⟨c, hc⟩ := (memSpan ℝ).mp hR; rw [← hc, S.inner_sum_smul_row]
  refine Finset.sum_eq_zero fun i _ ↦ ?_; rw [S.op_apply, row_inner S (to2 V.vec - (adjK S
    ).starProjection (to2 V.vec)) _ (of2 (by ext; simp [projRowSpan, Matrix.vec])) i, (mOrth
    (adjK S) _).mp ((adjK S).sub_starProjection_mem_orthogonal _) _ (LinearMap.mem_range_self _ _),
    mul_zero]

/-- **Lemma 4 (Section IV-C)**: orthogonal decomposition `W_star - W_prev = P + P_perp`. -/
theorem orthogonal_decomp_feasible {d k p : ℕ} (S : LinearConstraintSystem d k p)
    (W_prev W_star : Matrix (Fin d) (Fin k) ℝ) :
    let K : Submodule ℝ (Matrix (Fin d) (Fin k) ℝ) := Submodule.span ℝ (Set.range S.row)
    let P : Matrix (Fin d) (Fin k) ℝ := projRowSpan S (W_star - W_prev)
    let P_perp : Matrix (Fin d) (Fin k) ℝ := (W_star - W_prev) - P
    (P ∈ K ∧ ∀ R ∈ K, ⟪R, P_perp⟫_ℝ = 0) ∧ (W_star - W_prev = P + P_perp) ∧ (S.op P_perp = 0) ∧
      (S.IsFeasible W_star → S.IsFeasible (W_prev + P)) ∧
      (∀ {ψ : Matrix (Fin d) (Fin k) ℝ → ℝ} {ℓ : Fin p → ℝ → ℝ} {ν μ η : ℝ},
        Assumptions1To5 S ψ ℓ ν μ η → (S.matrixRep.toEuclideanLin.singularValues (p - 1)) ^ 2 *
          ‖P‖ ^ 2 ≤ ∑ i : Fin p, (S.op P i) ^ 2) := by
  dsimp only; set P := projRowSpan S (W_star - W_prev); set P_perp := (W_star - W_prev) - P
  have hPm := projRowSpan_mem_span S (W_star - W_prev)
  have hPo := projRowSpan_orthogonal_span S (W_star - W_prev)
  have hop : S.op P_perp = 0 := funext fun i ↦ (S.op_apply P_perp i).trans (hPo _
    (Submodule.subset_span ⟨i, rfl⟩))
  refine ⟨⟨hPm, hPo⟩, (add_sub_cancel P _).symm, hop, fun hW ↦ ?_, fun hA ↦ ?_⟩
  · rw [S.isFeasible_iff] at hW ⊢
    rw [show W_prev + P = W_star - P_perp by simp only [P_perp]; abel, ← S.linearMap_apply,
      map_sub, S.linearMap_apply, S.linearMap_apply, hW, hop, sub_zero]
  · obtain ⟨c, hc⟩ := (memSpan ℝ).mp hPm; let x : CV d k := to2 P.vec
    have hx : x ∈ (LinearMap.ker (sLin S))ᗮ := (mOrth _ x).mpr fun u hu ↦ by
      have ha : x = adj (sLin S) (to2 c) := of2 <| by
        ext jk; rw [adj_ofLp]; dsimp [x, P]; simp [← hc, Matrix.sum_apply]
      rw [ha, LinearMap.adjoint_inner_right, LinearMap.mem_ker.mp hu, inner_zero_left]
    have hco := S.matrixRep.sq_minPosSingularValue_mul_norm_sq_le_of_mem_orthogonal_ker hx
    have hrk := S.matrixRep.rank_eq_finrank_range_toEuclideanLin
    have hrp : S.matrixRep.rank = p := by
      have := hA.p_pos; have h1 := hrk ▸ (LinearMap.singularValues_pos_iff_lt_finrank_range _).mp
        hA.sigma_p_pos; have h2 : S.matrixRep.rank ≤ p := hrk ▸ (Submodule.finrank_le
          (LinearMap.range (sLin S))).trans_eq (by simp); omega
    rwa [Matrix.minPosSingularValue_def, hrp, (rIS x).symm.trans <| (col_inner P P x fun _ _ ↦
      rfl).trans (rIS P), show ‖sLin S x‖ ^ 2 = ∑ i : Fin p, (S.op P i) ^ 2 by
        rw [show sLin S x = to2 (S.op P) from of2 (by simp [x, S.matrixRep_mulVec_vec]), ← rIS,
          PiLp.inner_apply]; exact fsc fun _ _ ↦ by simp [sq]] at hco

/-! ### Lemma 5 and Theorem 1 Part 2: Exponential Convergence Rate -/
private abbrev compE {d k p : ℕ} (S : LCS d k p) (ℓ : Fin p → ℝ → ℝ) (i : Fin p) (x : EM d k) :=
  ℓ i (⟪euc d k (S.row i), x⟫_ℝ - S.rhs i)
private lemma compE_eq {d k p : ℕ} (S : LCS d k p) (ℓ : Fin p → ℝ → ℝ) (i : Fin p) :
    (fun X : FM d k ↦ ℓ i (S.op X i - S.rhs i)) = compE S ℓ i ∘ euc d k :=
  funext fun X ↦ by dsimp [compE]; rw [inner_euc, S.op_apply]
private lemma hasFD_euc {d k p : ℕ} (S : LCS d k p) {ℓ : Fin p → ℝ → ℝ} (hℓ : ∀ i, DF (ℓ i))
    (i : Fin p) (x : EM d k) : HasFDerivAt (compE S ℓ i) (deriv (ℓ i)
      (⟪euc d k (S.row i), x⟫_ℝ - S.rhs i) • dualE _ (euc d k (S.row i))) x :=
  ((hℓ i _).hasDerivAt.comp_hasFDerivAt x ((dualE _ (euc d k (S.row i))).hasFDerivAt.sub_const
    (S.rhs i))).congr_fderiv (by ext v; simp)
private lemma diff_loss {d k p : ℕ} (S : LCS d k p) {ℓ : Fin p → ℝ → ℝ} (hℓ : ∀ i, DF (ℓ i))
    (i : Fin p) : DF (fun X : FM d k ↦ ℓ i (S.op X i - S.rhs i)) := compE_eq S ℓ i ▸
  Differentiable.comp (fun x ↦ (hasFD_euc S hℓ i x).differentiableAt) (euc d k).differentiable
private lemma breg_sum {d k : ℕ} {ι : Type*} (s : Finset ι) (f : ι → FM d k → ℝ) (U V : FM d k)
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) V) :
    bD (fun X ↦ ∑ i ∈ s, f i X) U V = ∑ i ∈ s, bD (f i) U V := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bregmanDivergence_def]
  | insert a s ha ih =>
    have hm := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi); simp only [Finset.sum_insert ha]
    rw [bregmanDivergence_add (hf a (Finset.mem_insert_self a s)) (.fun_sum hm), ih hm]
private lemma step_span {d k p B : ℕ} {S : LCS d k p} {ψ : FM d k → ℝ} {ℓ : Fin p → ℝ → ℝ}
    (hℓ : ∀ i, DF (ℓ i)) {η : ℝ} {batch : Fin B → Fin p} {W₀ W_prev W_next : FM d k}
    (hst : IsMatrixSMDStep ψ η (batchLoss S ℓ batch) W_prev W_next)
    (hsp : gr ψ W_prev - gr ψ W₀ ∈ rowSpan S) : gr ψ W_next - gr ψ W₀ ∈ rowSpan S := by
  let ge (x : EM d k) := (1 / (B : ℝ)) * ∑ j : Fin B, compE S ℓ (batch j) x
  have hs (x) : HasFDerivAt ge ((1 / (B : ℝ)) • ∑ j : Fin B, deriv (ℓ (batch j))
      (⟪euc d k (S.row (batch j)), x⟫_ℝ - S.rhs (batch j)) • dualE _ (euc d k (S.row (batch j))))
      x := (HasFDerivAt.fun_sum fun j _ ↦ hasFD_euc S hℓ (batch j) x).const_mul _
  have hg : gr (batchLoss S ℓ batch) W_prev ∈ rowSpan S := by
    rw [show gr (batchLoss S ℓ batch) W_prev = ∑ j : Fin B, ((1 / (B : ℝ)) * deriv (ℓ (batch j))
        (S.op W_prev (batch j) - S.rhs (batch j))) • S.row (batch j) from ext_inner_right ℝ
      fun H ↦ by
        rw [igf, fderiv_euc (fun x ↦ (hs x).differentiableAt) (funext fun X ↦ by
            rw [batchLoss_def]; exact congrArg _ (fsc fun j _ ↦ by
              dsimp [compE]; rw [inner_euc, S.op_apply])) W_prev H, (hs (euc d k W_prev)).fderiv]
        simp only [smul_apply, sum_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply,
          inner_euc, S.op_apply, sum_inner, Matrix.frobenius_inner_smul_left, conj_trivial,
          Finset.mul_sum]; exact fsc fun j _ ↦ by ring]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  rw [show gr ψ W_next - gr ψ W₀ = (gr ψ W_prev - gr ψ W₀) - η • gr (batchLoss S ℓ batch) W_prev
    by rw [isMatrixSMDStep_iff.mp hst]; abel]
  exact Submodule.sub_mem _ hsp (Submodule.smul_mem _ η hg)

/-- **Dual-span invariant along Matrix SMD trajectories** (Section IV-B). -/
theorem smd_iterate_gradient_sub_mem_span {d k p B : ℕ} {S : LinearConstraintSystem d k p}
    {ψ : Matrix (Fin d) (Fin k) ℝ → ℝ} {ℓ : Fin p → ℝ → ℝ} {ν μ η : ℝ}
    (hAssm : Assumptions1To4 S ψ ℓ ν μ η) {batch : ℕ → Fin B → Fin p}
    {W₀ : Matrix (Fin d) (Fin k) ℝ} {W_seq : ℕ → Matrix (Fin d) (Fin k) ℝ}
    (htraj : IsMatrixSMDTrajectory ψ η (fun t ↦ batchLoss S ℓ (batch t)) W₀ W_seq) (t : ℕ) :
    gradient ψ (W_seq t) - gradient ψ W₀ ∈ Submodule.span ℝ (Set.range S.row) := by
  rw [isMatrixSMDTrajectory_iff] at htraj; induction t with
  | zero => simp [htraj.1]
  | succ t ih => exact step_span hAssm.loss.differentiable (htraj.2 t) ih

private lemma wstar_grad_span {d k p : ℕ} {S : LCS d k p} {ψ : FM d k → ℝ} {ℓ : Fin p → ℝ → ℝ}
    {W₀ Ws : FM d k} {ν μ η C : ℝ} (hA : A16 S ψ ℓ W₀ Ws ν μ η C) :
    gr ψ Ws - gr ψ W₀ ∈ rowSpan S := by
  let g : CV d k := to2 (gr ψ Ws - gr ψ W₀).vec; have hWf := S.isFeasible_iff.mp hA.w_star_min.1
  refine mem_span_adj S <| Submodule.orthogonal_orthogonal (adjK S) ▸ (mOrth (adjK S)ᗮ g).mpr
    fun u hu ↦ ?_
  let H : FM d k := Matrix.of fun i j ↦ u.ofLp (j, i); let Φ := euc d k
  have hopH : S.op H = 0 := funext fun i ↦ (S.op_apply H i).trans <| (row_inner S u H (of2
    (by ext; simp [H, Matrix.vec])) i).trans <| (mOrth (adjK S) u).mp hu _
    (LinearMap.mem_range_self _ _)
  have hmin : IsLocalMin (fun t : ℝ ↦ bD ψ (Ws + t • H) W₀) 0 := .of_forall fun t ↦ by
    simpa using hA.w_star_min.2 (Ws + t • H) <| S.isFeasible_iff.mpr <| by rw [← S.linearMap_apply,
      map_add, map_smul, S.linearMap_apply, S.linearMap_apply, hWf, hopH, smul_zero, add_zero]
  have hdψ := hA.psi_differentiable; have hψ' := hdψ.comp Φ.symm.differentiable
  have hf' : HasFDerivAt (fun x : EM d k ↦ bD (push ψ) x (Φ W₀)) (fderiv ℝ (push ψ) (Φ Ws) -
      dualE _ (gr (push ψ) (Φ W₀))) (Φ Ws + id (0 : ℝ) • Φ H) := by
    rw [id_eq, zero_smul, add_zero]; simp_rw [breg_euc]
    exact ((hψ' (Φ Ws)).hasFDerivAt.sub_const _).sub ((dualE _ (gr (push ψ)
      (Φ W₀))).hasFDerivAt.comp (Φ Ws) ((hasFDerivAt_id _).sub_const _))
  have hc := hf'.comp_hasDerivAt (0 : ℝ) ((((hasDerivAt_id (0 : ℝ)).smul_const (Φ H)).const_add
    (Φ Ws)).congr_deriv (one_smul ℝ (Φ H)))
  simp only [id_eq, Function.comp_def, sub_apply, InnerProductSpace.toDual_apply_apply] at hc
  rw [show (fun t : ℝ ↦ bD (push ψ) (Φ Ws + t • Φ H) (Φ W₀)) = fun t ↦ bD ψ (Ws + t • H) W₀ from
    funext fun t ↦ (congrArg (fun z ↦ bD (push ψ) z (Φ W₀)) (by simp [Φ])).trans
      (bregman_euc hdψ hψ' (push_comp ψ) (Ws + t • H) W₀), ← InnerProductSpace.toDual_symm_apply,
    ← gradient, ← inner_sub_left, ← euc_grad hdψ, ← euc_grad hdψ, ← map_sub, inner_euc] at hc
  rw [show ⟪u, g⟫_ℝ = ⟪gr ψ Ws - gr ψ W₀, H⟫_ℝ from (rIC _ _).trans
    (col_inner _ H u fun _ _ ↦ rfl), ← hc.deriv]; exact hmin.deriv_eq_zero
private lemma obj_breg_ge {d k p : ℕ} (S : LCS d k p) {ℓ : Fin p → ℝ → ℝ} {μ : ℝ}
    (hℓ : LossAssumptions ℓ μ) (Ws Wp : FM d k) :
    (μ / (2 * (p : ℝ))) * ∑ i : Fin p, (S.op Ws i - S.op Wp i) ^ 2 ≤ bD (trObj S ℓ) Ws Wp := by
  have hb (i : Fin p) : bD (fun X ↦ ℓ i (S.op X i - S.rhs i)) Ws Wp =
      bD (ℓ i) (S.op Ws i - S.rhs i) (S.op Wp i - S.rhs i) := by
    rw [← bregman_euc (diff_loss S hℓ.differentiable i) (fun x ↦ (hasFD_euc S hℓ.differentiable i
      x).differentiableAt) (compE_eq S ℓ i) Ws Wp, bregmanDivergence_def, bregmanDivergence_def,
      fderiv_eq_smul_deriv, smul_eq_mul, (hasFD_euc S hℓ.differentiable i (euc d k Wp)).fderiv]
    simp only [compE, smul_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul, ← map_sub,
      inner_euc, S.op_apply, inner_sub_right]; ring
  have hobj : bD (trObj S ℓ) Ws Wp = (1 / (p : ℝ)) * ∑ i : Fin p,
      bD (ℓ i) (S.op Ws i - S.rhs i) (S.op Wp i - S.rhs i) := by
    rw [show trObj S ℓ = fun X ↦ (1 / (p : ℝ)) * ∑ i, ℓ i (S.op X i - S.rhs i) from
      funext (trainingObjective_def S ℓ), bregmanDivergence_const_mul, breg_sum Finset.univ _ Ws Wp
      fun i _ ↦ diff_loss S hℓ.differentiable i Wp]; exact congrArg _ (fsc fun i _ ↦ hb i)
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ by
    simpa only [Real.norm_eq_abs, sq_abs, sub_sub_sub_cancel_right] using bLB (hℓ.strongConvex i)
      (mem_univ (S.op Ws i - S.rhs i)) (mem_univ (S.op Wp i - S.rhs i))
      (hℓ.differentiable i (S.op Wp i - S.rhs i))
  rw [← Finset.mul_sum] at hsum; rw [hobj]; exact (mln hsum (by positivity)).trans_eq' (by ring)
section FiniteEuc
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E]
private lemma grad_surj {ψ : E → ℝ} (hd : DF ψ) {ν : ℝ} (hν : 0 < ν) (hsc : sCV ν ψ) (y : E) :
    ∃ x : E, gr ψ x = y := by
  let φ (x : E) := ψ x - ⟪y, x⟫_ℝ; let g0 := gr ψ 0 - y; let R := 2 * ‖g0‖ / ν + 1
  obtain ⟨x₀, _, hm⟩ := (isCompact_closedBall (0 : E) R).exists_isMinOn
    ⟨0, Metric.mem_closedBall_self (by positivity)⟩
    (hd.continuous.sub (continuous_const.inner continuous_id)).continuousOn
  have hloc : IsLocalMin φ x₀ := .of_forall fun x ↦ by
    by_cases hx : x ∈ Metric.closedBall (0 : E) R; · exact hm hx
    have hRx : R < ‖x‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    have hbg : (ν / 2) * ‖x‖ ^ 2 ≤ bD ψ x 0 := by
      simpa only [sub_zero] using bLB hsc (mem_univ x) (mem_univ 0) (hd 0)
    have hR : (ν / 2) * R = ‖g0‖ + ν / 2 := by dsimp [R]; field_simp [hν.ne']
    have : 0 < ‖x‖ * ((ν / 2) * ‖x‖ - ‖g0‖) :=
      mul_pos (by linarith [show 0 < R by positivity]) (by nlinarith)
    have h0x : φ 0 ≤ φ x := by
      have : φ x - φ 0 = bD ψ x 0 + ⟪g0, x⟫_ℝ := by
        simp only [φ, g0, breg_euc, sub_zero, inner_zero_right, inner_sub_left]; ring
      nlinarith [neg_abs_le ⟪g0, x⟫_ℝ, abs_real_inner_le_norm g0 x]
    exact (hm (Metric.mem_closedBall_self (by positivity))).trans h0x
  exact ⟨x₀, by rw [gradient, sub_eq_zero.mp (((hd x₀).hasFDerivAt.sub
    (dualE E y).hasFDerivAt).fderiv.symm.trans hloc.fderiv_eq_zero),
    LinearIsometryEquiv.symm_apply_apply]⟩
private lemma dual_sq_le {ψ : E → ℝ} (hd : DF ψ) {ν L M : ℝ} (hν : 0 < ν) (hL : 0 < L)
    (hsc : sCV ν ψ) {x₀ x₁ : E} (hne : x₀ ≠ x₁) (hx0 : bD ψ x₁ x₀ ≤ M)
    (hc : Continuous fun y ↦ bD ψ x₁ y)
    (hsub : ∀ u v, bD ψ x₁ u < M → bD ψ x₁ v < M → bD ψ u v ≤ L * ‖u - v‖ ^ 2) :
    ‖gr ψ x₁ - gr ψ x₀‖ ^ 2 / (4 * L) ≤ bD ψ x₀ x₁ := by
  have bnn (x y) : 0 ≤ bD ψ x y :=
    (mul_nonneg (half_pos hν).le (sq_nonneg _)).trans (bLB hsc (mem_univ x) (mem_univ y) (hd y))
  let dz := gr ψ x₁ - gr ψ x₀; let z (s : ℝ) := gr ψ x₀ + s • dz
  let W (s : ℝ) := Classical.choose (grad_surj hd hν hsc (z s))
  have hWg (s) : gr ψ (W s) = z s := Classical.choose_spec (grad_surj hd hν hsc _)
  have hinj : Function.Injective (gr ψ) := fun a b h ↦ by
    have hm := grad_sm hd hsc a b; rw [h, sub_self, inner_zero_left] at hm
    exact sub_eq_zero.mp <| norm_eq_zero.mp <| sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖a - b‖])
  have hW0 : W 0 = x₀ := hinj (by simp [hWg, z]); have hW1 : W 1 = x₁ := hinj (by simp [hWg, z, dz])
  have hzs (a b : ℝ) : z a - z b = (a - b) • dz := by dsimp [z]; rw [sub_smul]; abel
  have hW_lip (s t : ℝ) : ν * ‖W s - W t‖ ≤ |s - t| * ‖dz‖ := by
    by_cases hst : W s = W t; · rw [hst, sub_self, norm_zero, mul_zero]; positivity
    have hm := grad_sm hd hsc (W s) (W t); rw [hWg, hWg, hzs] at hm
    have hcs := (irn ((s - t) • dz) (W s - W t)).trans_eq (by
      rw [norm_smul, Real.norm_eq_abs, mul_assoc])
    exact le_of_mul_le_mul_right (by linarith) (norm_pos_iff.mpr (sub_ne_zero.mpr hst))
  have hdn : 0 < ‖dz‖ := norm_pos_iff.mpr fun h0 ↦ hne (hinj (sub_eq_zero.mp h0)).symm
  have hW_cont : Continuous W := Metric.continuous_iff.mpr fun s ε hε ↦ ⟨ν * ε / ‖dz‖, by
    positivity, fun t ht ↦ by rw [dist_eq_norm]; exact (mul_lt_mul_iff_right₀ hν).mp (by
      linarith [hW_lip t s, (lt_div_iff₀ hdn).mp (Real.dist_eq t s ▸ ht)])⟩
  have hM_pos : 0 < M := lt_of_lt_of_le ((mul_pos (half_pos hν) (sqSubPos hne.symm)).trans_le
    (bLB hsc (mem_univ x₁) (mem_univ x₀) (hd x₀))) hx0
  have hW_mem (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) 1) : bD ψ x₁ (W s) < M := by
    rcases hs.2.lt_or_eq with hs1 | rfl; swap; · simpa [hW1] using hM_pos
    have h1s : 0 < 1 - s := by linarith
    have hz1 : gr ψ x₁ - z s = (1 - s) • dz := by dsimp [z, dz]; rw [sub_smul, one_smul]; abel
    have hWne : x₁ ≠ W s := fun he ↦ hdn.ne' (norm_eq_zero.mpr <|
      (smul_eq_zero.mp (by rw [← hz1, he, hWg, sub_self])).resolve_left h1s.ne')
    have hdzp : 0 < ⟪dz, x₁ - W s⟫_ℝ := pos_of_mul_pos_right ((mul_pos hν (sqSubPos hWne)).trans_le
      (by have hm := grad_sm hd hsc x₁ (W s); rwa [hWg, hz1, rIL] at hm)) h1s.le
    have hid := breg_three ψ x₁ (W s) x₀; rw [← hW0, hWg, hWg, hzs, ← neg_sub x₁ (W s),
      inner_neg_right, rIL, zero_sub, neg_mul, neg_neg, hW0] at hid; nlinarith [hs.1, bnn (W s) x₀]
  have ha_bd (a : ℝ) (ha : a ∈ Ioo (0 : ℝ) 1) : ((1 - a) ^ 2 / (4 * L)) * ‖dz‖ ^ 2 ≤
      bD ψ (W a) x₁ := by
    obtain ⟨δ, hδ, hth⟩ := (isCompact_Icc.image hW_cont).exists_thickening_subset_open
      (isOpen_lt hc continuous_const) fun _ ⟨s, hs, hy⟩ ↦ hy ▸ hW_mem s ⟨ha.1.trans_le hs.1, hs.2⟩
    let N := ⌊(1 - a) * ‖dz‖ / (2 * L * δ)⌋₊ + 1; have hNp : (0 : ℝ) < N := by positivity
    let h := (1 - a) / N; let c4 := (h ^ 2 / (4 * L)) * ‖dz‖ ^ 2; let s (j : ℕ) := a + j * h
    have h_pos : 0 < h := div_pos (sub_pos.mpr ha.2) hNp
    have hh_lt : h / (2 * L) * ‖dz‖ < δ := by
      have hlt := (div_lt_iff₀ (by positivity : 0 < 2 * L * δ)).mp ((Nat.cast_add_one (R := ℝ)
        ⌊(1 - a) * ‖dz‖ / (2 * L * δ)⌋₊).symm ▸ Nat.lt_floor_add_one _)
      dsimp [h]; rw [div_div, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
    have hs_mem (j : ℕ) (hj : j ≤ N) : s j ∈ Icc a 1 := ⟨le_add_of_nonneg_right (by positivity), by
      have := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).mpr hj) h_pos.le
      dsimp [s, h] at *; linarith [mul_div_cancel₀ (1 - a) hNp.ne']⟩
    have hsd (j : ℕ) : s (j + 1) - s j = h := by dsimp [s]; push_cast; ring
    have hp (a' b' : ℝ) (ha' : a' ∈ Icc a 1) (hab : |b' - a'| = h) : c4 ≤ bD ψ (W a') (W b') := by
      let u := W a' + ((b' - a') / (2 * L)) • dz
      have hun : ‖u - W a'‖ = (h / (2 * L)) * ‖dz‖ := by rw [add_sub_cancel_left, norm_smul,
        Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < 2 * L), hab]
      have hu := hth (Metric.mem_thickening_iff.mpr ⟨W a', ⟨a', ha', rfl⟩,
        by rw [dist_eq_norm, hun]; exact hh_lt⟩)
      have hb : bD ψ u (W a') ≤ c4 := (hsub u (W a') hu (hW_mem a' ⟨ha.1.trans_le ha'.1,
        ha'.2⟩)).trans_eq <| by rw [hun, mul_pow]; dsimp [c4]; field_simp [hL.ne']; ring
      have hid := breg_three ψ u (W a') (W b'); rw [hWg, hWg, hzs, ← neg_sub u (W a'),
        inner_neg_right, add_sub_cancel_left, rIL, real_inner_smul_right, rIS,
        show (b' - a') * ((b' - a') / (2 * L) * ‖dz‖ ^ 2) = 2 * (((b' - a') ^ 2 / (4 * L)) *
          ‖dz‖ ^ 2) by ring, ← sq_abs, hab] at hid; linarith [bnn u (W b')]
    have hst (j : ℕ) (hj : j < N) : c4 ≤ bD ψ (W (s j)) (W (s (j + 1))) ∧
        (h / (2 * L)) * ‖dz‖ ^ 2 ≤ ⟪dz, W (s (j + 1)) - W (s j)⟫_ℝ := by
      have h1 := hp (s j) (s (j + 1)) (hs_mem j hj.le) (by rw [hsd, abs_of_pos h_pos])
      have h2 := hp (s (j + 1)) (s j) (hs_mem (j + 1) hj)
        (by rw [abs_sub_comm, hsd, abs_of_pos h_pos])
      have hsum : h * ⟪dz, W (s (j + 1)) - W (s j)⟫_ℝ = bD ψ (W (s j)) (W (s (j + 1))) +
          bD ψ (W (s (j + 1))) (W (s j)) := by rw [breg_symm, hWg, hWg, ← neg_sub (z (s (j + 1)))
        (z (s j)), ← neg_sub (W (s (j + 1))) (W (s j)), inner_neg_neg, hzs, hsd, rIL]
      exact ⟨h1, (mul_le_mul_iff_right₀ h_pos).mp (by
        nlinarith [show h * ((h / (2 * L)) * ‖dz‖ ^ 2) = c4 + c4 by dsimp [c4]; ring])⟩
    have hind : ∀ j ≤ N, (j : ℝ) * ((h / (2 * L)) * ‖dz‖ ^ 2) ≤ ⟪dz, W (s j) - W a⟫_ℝ ∧
        ((j : ℝ) ^ 2) * c4 ≤ bD ψ (W a) (W (s j)) := Nat.rec (by simp [s]) fun j ih hj ↦ by
      obtain ⟨hd, hb⟩ := ih (Nat.le_of_succ_le hj); obtain ⟨h1, h2⟩ := hst j hj
      have hid := breg_three ψ (W a) (W (s j)) (W (s (j + 1)))
      rw [hWg, hWg, hzs, hsd, rIL] at hid; refine ⟨?_, ?_⟩
      · rw [show W (s (j + 1)) - W a = (W (s (j + 1)) - W (s j)) + (W (s j) - W a) by abel,
          inner_add_right]; push_cast; linarith
      · have := mln hd h_pos.le; have hsq : ((j + 1 : ℕ) : ℝ) ^ 2 * c4 = (j : ℝ) ^ 2 * c4 + c4 +
          h * ((j : ℝ) * ((h / (2 * L)) * ‖dz‖ ^ 2)) := by push_cast; dsimp [c4]; ring
        linarith
    have hN := (hind N le_rfl).2
    rw [show s N = 1 by dsimp [s, h]; field_simp [hNp.ne']; ring, hW1] at hN
    refine le_trans (le_of_eq ?_) hN; dsimp [c4, h]; field_simp [hNp.ne']
  have hcb : Continuous fun a : ℝ ↦ bD ψ (W a) x₁ := by
    simp only [breg_euc]; exact ((hd.continuous.comp hW_cont).sub continuous_const).sub
      (continuous_const.inner (hW_cont.sub continuous_const))
  have hlim := le_of_tendsto_of_tendsto ((((continuous_const.sub continuous_id).pow 2).div_const _
    |>.mul continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (hcb.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (Filter.mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) ha_bd)
  simp only [Pi.mul_apply, Pi.pow_apply, Pi.sub_apply, id_eq, hW0, sub_zero, one_pow,
    one_div] at hlim; simpa [dz, mul_comm, div_eq_mul_inv] using hlim
end FiniteEuc
private lemma breg_ratio_proj {d k p : ℕ} {S : LCS d k p} {ψ : FM d k → ℝ} {ℓ : Fin p → ℝ → ℝ}
    {W₀ Ws Wp : FM d k} {ν μ η C : ℝ} (hAssm : A16 S ψ ℓ W₀ Ws ν μ η C)
    (hWp : Wp ∈ bSub ψ Ws W₀) (hspan : gr ψ Wp - gr ψ W₀ ∈ rowSpan S) :
    bD ψ Ws Wp ≤ bRC ψ Ws W₀ * ‖projRowSpan S (Ws - Wp)‖ ^ 2 := by
  rcases eq_or_ne Wp Ws with rfl | hne
  · simp [mul_nonneg (bregmanRatioConstant_nonneg hAssm) (sq_nonneg _)]
  let hψd := hAssm.psi_differentiable; let hψsc := hAssm.psi_strongConvex; let L := bRC ψ Ws W₀
  let Φ := euc d k; let ψ' := push ψ; have hψ_eq := push_comp ψ
  have hL_pos : 0 < L := bregmanRatioConstant_pos_of_ne hAssm fun h0 ↦ not_lt.mpr
    (by simpa [h0] using mSub.mp hWp) (breg_pos hAssm.nu_pos hψd hψsc hne.symm)
  have hψ'_d : DF ψ' := hψd.comp Φ.symm.differentiable
  have hψ'_sc : sCV ν ψ' := ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
    simpa [ψ', push, map_add, map_smul, show ‖Φ.symm x - Φ.symm y‖ = ‖x - y‖ by
      rw [← norm_euc, map_sub]; simp [Φ]] using
      hψsc.2 (mem_univ (Φ.symm x)) (mem_univ (Φ.symm y)) ha hb hab⟩
  have hgr_cont : Continuous (gr ψ') := by
    have h1 := continuous_gradient_of_convexOn (hψsc.convexOn fun _ ↦ by
      have := hAssm.nu_pos; positivity) hψd
    rw [show gr ψ' = fun x ↦ Φ (gr ψ (Φ.symm x)) from funext fun x ↦ by
      rw [euc_grad hψd, Φ.apply_symm_apply]]
    exact Φ.continuous.comp (h1.comp Φ.symm.continuous)
  let x₀ := Φ Wp; let x₁ := Φ Ws; let P := projRowSpan S (Ws - Wp); let Δg := gr ψ' x₁ - gr ψ' x₀
  have hsub (w) (hw : bD ψ' x₁ w < bD ψ Ws W₀) : Φ.symm w ∈ bSub ψ Ws W₀ := by
    rw [mSub, ← bregman_euc hψd hψ'_d hψ_eq, Φ.apply_symm_apply]; exact hw.le
  have hdual := dual_sq_le hψ'_d hAssm.nu_pos hL_pos hψ'_sc (fun he ↦ hne (Φ.injective he))
    ((bregman_euc hψd hψ'_d hψ_eq Ws Wp).symm ▸ mSub.mp hWp) (by
      simp only [breg_euc]; exact (continuous_const.sub hψ'_d.continuous).sub
        (hgr_cont.inner (continuous_const.sub continuous_id)))
    fun u v hu hv ↦ by
      simpa [← bregman_euc hψd hψ'_d hψ_eq, ← norm_euc, map_sub, Φ, L] using
        bregmanDivergence_le_bregmanRatioConstant_mul_norm_sq hAssm (hsub u hu) (hsub v hv)
  have hsym : bD ψ Ws Wp + bD ψ' x₀ x₁ ≤ ‖Δg‖ * ‖P‖ := by
    have hge : Δg = Φ (gr ψ Ws - gr ψ Wp) := by rw [map_sub, euc_grad hψd, euc_grad hψd]
    have hgs : gr ψ Ws - gr ψ Wp ∈ rowSpan S := by
      simpa only [sub_sub_sub_cancel_right] using Submodule.sub_mem _ (wstar_grad_span hAssm) hspan
    obtain ⟨⟨_, hPo⟩, hdec, _⟩ := orthogonal_decomp_feasible S Wp Ws
    rw [← bregman_euc hψd hψ'_d hψ_eq Ws Wp, breg_symm, show x₁ - x₀ = Φ (Ws - Wp) from
      (map_sub _ _ _).symm, show gr ψ' x₁ - gr ψ' x₀ = Φ (gr ψ Ws - gr ψ Wp) from hge, inner_euc,
      hdec, inner_add_right, hPo _ hgs, add_zero]; exact (irn _ _).trans_eq (by rw [hge, norm_euc])
  have hm := mln (show bD ψ Ws Wp + ‖Δg‖ ^ 2 / (4 * L) ≤ ‖Δg‖ * ‖P‖ by linarith)
    (by positivity : 0 ≤ 4 * L)
  rw [mul_add, show 4 * L * (‖Δg‖ ^ 2 / (4 * L)) = ‖Δg‖ ^ 2 by field_simp [hL_pos.ne']] at hm
  exact le_of_mul_le_mul_left (by nlinarith [sq_nonneg (‖Δg‖ - 2 * L * ‖P‖)]) (by positivity)

/-- **Lemma 5 (deterministic one-step contraction, §IV-C)**. -/
theorem deterministic_bregman_contraction_bound {d k p : ℕ} {S : LinearConstraintSystem d k p}
    {ψ : Matrix (Fin d) (Fin k) ℝ → ℝ} {ℓ : Fin p → ℝ → ℝ}
    {W₀ W_star W_prev : Matrix (Fin d) (Fin k) ℝ} {ν μ η C : ℝ}
    (hAssm : Assumptions1To6 S ψ ℓ W₀ W_star ν μ η C)
    (hW_prev : W_prev ∈ bregmanSublevel ψ W_star W₀)
    (hspan : gradient ψ W_prev - gradient ψ W₀ ∈ Submodule.span ℝ (Set.range S.row)) :
    bregmanDivergence ψ W_star W_prev - η * bregmanDivergence (trainingObjective S ℓ) W_star
      W_prev ≤ (1 - (η * μ * (S.matrixRep.toEuclideanLin.singularValues (p - 1)) ^ 2) /
        (2 * (p : ℝ) * bregmanRatioConstant ψ W_star W₀)) * bregmanDivergence ψ W_star W_prev := by
  let P := projRowSpan S (W_star - W_prev); let L := bRC ψ W_star W₀
  let σ := (sLin S).singularValues (p - 1); have := hAssm.p_pos; have := hAssm.loss.mu_pos.le
  obtain ⟨_, _, _, hfp, hsing⟩ := orthogonal_decomp_feasible S W_prev W_star
  have hop (i : Fin p) : S.op W_star i - S.op W_prev i = S.op P i := by
    rw [congr_fun (S.isFeasible_iff.mp hAssm.w_star_min.1) i, ← congr_fun (S.isFeasible_iff.mp
      (hfp hAssm.w_star_min.1)) i, ← S.linearMap_apply, map_add, S.linearMap_apply,
      Pi.add_apply, S.linearMap_apply]; ring
  have hDL := obj_breg_ge S hAssm.loss W_star W_prev; simp_rw [hop] at hDL
  have hLσ : ((μ * σ ^ 2) / (2 * (p : ℝ) * L)) * bD ψ W_star W_prev ≤
      (μ / (2 * (p : ℝ))) * (σ ^ 2 * ‖P‖ ^ 2) := by
    rcases eq_or_ne L 0 with hL0 | hL0
    · simp only [hL0, mul_zero, div_zero, zero_mul]; positivity
    have := bregmanRatioConstant_nonneg hAssm; have : (2 * (p : ℝ)) ≠ 0 := by positivity
    exact (mln (breg_ratio_proj hAssm hW_prev hspan) (by positivity)).trans_eq
      (by dsimp [L, P] at *; field_simp)
  linarith [mln (hLσ.trans ((mln (hsing hAssm.toAssumptions1To5) (by positivity)).trans hDL))
    hAssm.eta_pos.le, show (1 - (η * μ * σ ^ 2) / (2 * (p : ℝ) * L)) * bD ψ W_star W_prev =
      bD ψ W_star W_prev - η * (((μ * σ ^ 2) / (2 * (p : ℝ) * L)) * bD ψ W_star W_prev) by ring]

/-- **Lemma 5 (i.i.d. PMF batch expectation version, §IV-C)**. -/
theorem expected_bregman_contraction_step_pmf {d k p B : ℕ} {S : LinearConstraintSystem d k p}
    {ψ : Matrix (Fin d) (Fin k) ℝ → ℝ} {ℓ : Fin p → ℝ → ℝ}
    {W₀ W_star W_prev : Matrix (Fin d) (Fin k) ℝ} {ν μ η C : ℝ}
    (hAssm : Assumptions1To6 S ψ ℓ W₀ W_star ν μ η C) (hB : 0 < B) (D : PMF (Fin B → Fin p))
    (hunbiased : ∀ W : Matrix (Fin d) (Fin k) ℝ, ∑ b : Fin B → Fin p,
      (D b).toReal * batchLoss S ℓ b W = trainingObjective S ℓ W)
    (stepMap : (Fin B → Fin p) → Matrix (Fin d) (Fin k) ℝ → Matrix (Fin d) (Fin k) ℝ)
    (hstep : ∀ b, IsMatrixSMDStep ψ η (batchLoss S ℓ b) W_prev (stepMap b W_prev))
    (hW_prev : W_prev ∈ bregmanSublevel ψ W_star W₀)
    (hspan : gradient ψ W_prev - gradient ψ W₀ ∈ Submodule.span ℝ (Set.range S.row)) :
    ∑ b : Fin B → Fin p, (D b).toReal * bregmanDivergence ψ W_star (stepMap b W_prev) ≤
      (1 - (η * μ * (S.matrixRep.toEuclideanLin.singularValues (p - 1)) ^ 2) / (2 * (p : ℝ) *
        bregmanRatioConstant ψ W_star W₀)) * bregmanDivergence ψ W_star W_prev := by
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun b _ ↦ mln (smd_bregman_descent_bregman_loss
    hAssm.toAssumptions1To4 hB (hstep b) hAssm.w_star_min.1) (ENNReal.toReal_nonneg (a := D b))
  have hD1 : ∑ b : Fin B → Fin p, (D b).toReal = 1 := by rw [← ENNReal.toReal_sum fun b _ ↦
    D.apply_ne_top b, show (∑ b, D b) = 1 by simpa using D.tsum_coe, ENNReal.toReal_one]
  simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hD1, one_mul] at hsum
  rw [show (∑ b, (D b).toReal * (η * bD (batchLoss S ℓ b) W_star W_prev)) =
      η * bD (trObj S ℓ) W_star W_prev by
    rw [show trObj S ℓ = fun X ↦ ∑ b, (D b).toReal * batchLoss S ℓ b X from funext fun X ↦
      (hunbiased X).symm, breg_sum Finset.univ _ W_star W_prev fun b _ ↦
      ((batchLoss_differentiable S hAssm.loss.differentiable b) W_prev).const_mul _, Finset.mul_sum]
    exact fsc fun b _ ↦ by rw [bregmanDivergence_const_mul]; ring] at hsum
  linarith [deterministic_bregman_contraction_bound hAssm hW_prev hspan]

/-- Finite-horizon recursive Matrix SMD trajectory generated by `stepMap` from `W₀`. -/
def smdFinTrajectory {d k p B : ℕ} (stepMap : (Fin B → Fin p) → Matrix (Fin d) (Fin k) ℝ →
      Matrix (Fin d) (Fin k) ℝ) (W₀ : Matrix (Fin d) (Fin k) ℝ) :
    ∀ t : ℕ, (Fin t → Fin B → Fin p) → Matrix (Fin d) (Fin k) ℝ
  | 0, _ => W₀
  | t + 1, b_vec => stepMap (b_vec (Fin.last t)) (smdFinTrajectory stepMap W₀ t (Fin.init b_vec))
/-- Base case `t = 0` of `smdFinTrajectory`. -/
@[simp] theorem smdFinTrajectory_zero {d k p B : ℕ} (stepMap : (Fin B → Fin p) →
      Matrix (Fin d) (Fin k) ℝ → Matrix (Fin d) (Fin k) ℝ) (W₀ : Matrix (Fin d) (Fin k) ℝ)
    (b_vec : Fin 0 → Fin B → Fin p) : smdFinTrajectory stepMap W₀ 0 b_vec = W₀ := by rfl
/-- Recursive step `t + 1` of `smdFinTrajectory`. -/
@[simp] theorem smdFinTrajectory_succ {d k p B : ℕ} (stepMap : (Fin B → Fin p) →
      Matrix (Fin d) (Fin k) ℝ → Matrix (Fin d) (Fin k) ℝ) (W₀ : Matrix (Fin d) (Fin k) ℝ)
    (t : ℕ) (b_vec : Fin (t + 1) → Fin B → Fin p) : smdFinTrajectory stepMap W₀ (t + 1) b_vec =
      stepMap (b_vec (Fin.last t)) (smdFinTrajectory stepMap W₀ t (Fin.init b_vec)) := by rfl
local notation "traj" => smdFinTrajectory
private lemma smdFin_mem_span {d k p B : ℕ} {S : LCS d k p} {ψ : FM d k → ℝ} {ℓ : Fin p → ℝ → ℝ}
    {ν μ η : ℝ} (hA : Assumptions1To4 S ψ ℓ ν μ η) (hB : 0 < B) (sm : (Fin B → Fin p) → FM d k →
      FM d k) (hs : ∀ b W, IsMatrixSMDStep ψ η (batchLoss S ℓ b) W (sm b W)) {W₀ Ws : FM d k}
    (hW : S.IsFeasible Ws) : ∀ t (bv : Fin t → Fin B → Fin p),
    traj sm W₀ t bv ∈ bSub ψ Ws W₀ ∧ gr ψ (traj sm W₀ t bv) - gr ψ W₀ ∈ rowSpan S
  | 0, _ => ⟨mSub.mpr le_rfl, by simp⟩
  | t + 1, bv => by
    let bp := bv (Fin.last t); let Wp := traj sm W₀ t (Fin.init bv)
    obtain ⟨hm, hsp⟩ := smdFin_mem_span hA hB sm hs hW t (Fin.init bv)
    exact ⟨mSub.mpr (by
      rw [smdFinTrajectory_succ]; linarith [mSub.mp hm, smd_one_step_bregman_descent hA hB
        (hs bp Wp) hW, mul_nonneg hA.eta_pos.le (batchLoss_nonneg S hA.loss.nonneg bp (sm bp Wp))]),
      step_span hA.loss.differentiable (hs bp Wp) hsp⟩
private lemma exp_norm_of_decay {d k p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μp : Measure Ω}
    {S : LCS d k p} {ψ : FM d k → ℝ} {ℓ : Fin p → ℝ → ℝ} {W₀ Ws : FM d k} {ν μ η C ρ : ℝ}
    (hA : A16 S ψ ℓ W₀ Ws ν μ η C) {E : ℕ → ℝ} (hEnn : ∀ s, 0 ≤ E s) (hE0 : E 0 = bD ψ Ws W₀)
    (hEst : ∀ s, E (s + 1) ≤ ρ * E s) (t : ℕ) (Wt : Ω → FM d k) (hEt : E t = ∫ ω, bD ψ Ws
      (Wt ω) ∂μp) (hiD : Integrable (fun ω ↦ bD ψ Ws (Wt ω)) μp) (hin : Integrable (fun ω ↦
      ‖Ws - Wt ω‖ ^ 2) μp) : ∫ ω, ‖Ws - Wt ω‖ ^ 2 ∂μp ≤ (2 / ν) * ρ ^ t * bD ψ Ws W₀ := by
  have hdiv : ∀ s, E s ≤ ρ ^ s * bD ψ Ws W₀ := Nat.rec (by simp [hE0]) fun s ih ↦ by
    rcases (breg_nn hA.nu_pos hA.psi_differentiable hA.psi_strongConvex Ws W₀).eq_or_lt' with
      h0 | h0
    · have hs0 : E s = 0 := le_antisymm (by simpa [h0] using ih) (hEnn s)
      simp [h0, le_antisymm (by simpa [hs0] using hEst s) (hEnn (s + 1))]
    · rw [pow_succ']; exact (hEst s).trans ((mln ih (nonneg_of_mul_nonneg_left
        ((hEnn 1).trans (hE0 ▸ hEst 0)) h0)).trans_eq (by ring))
  have hnl := (integral_const_mul (ν / 2) (fun ω ↦ ‖Ws - Wt ω‖ ^ 2)).symm ▸ integral_mono
    (hin.const_mul _) hiD fun ω ↦ bGN hA.psi_strongConvex (hA.psi_differentiable _) _
  have := mln (hnl.trans (hEt ▸ hdiv t)) (div_pos two_pos hA.nu_pos).le
  rwa [← mul_assoc, show (2 / ν) * (ν / 2) = 1 by field_simp [hA.nu_pos.ne'], one_mul, ← mul_assoc]
    at this

/-- **Theorem 1 Part 2 (`\label{eq: exp_conv}`, i.i.d. `PMF` product-measure version)**. -/
theorem matrix_smd_exponential_convergence_pmf {d k p B : ℕ} {S : LinearConstraintSystem d k p}
    {ψ : Matrix (Fin d) (Fin k) ℝ → ℝ} {ℓ : Fin p → ℝ → ℝ} {W₀ W_star : Matrix (Fin d) (Fin k) ℝ}
    {ν μ η C : ℝ} (hAssm : Assumptions1To6 S ψ ℓ W₀ W_star ν μ η C) (hB : 0 < B)
    (D : PMF (Fin B → Fin p)) (hunbiased : ∀ W : Matrix (Fin d) (Fin k) ℝ, ∑ b : Fin B → Fin p,
      (D b).toReal * batchLoss S ℓ b W = trainingObjective S ℓ W) (stepMap : (Fin B → Fin p) →
      Matrix (Fin d) (Fin k) ℝ → Matrix (Fin d) (Fin k) ℝ)
    (hstep : ∀ b W, IsMatrixSMDStep ψ η (batchLoss S ℓ b) W (stepMap b W)) (t : ℕ) :
    let W_t : (Fin t → Fin B → Fin p) → Matrix (Fin d) (Fin k) ℝ := smdFinTrajectory stepMap W₀ t
    let μ_pi : Measure (Fin t → Fin B → Fin p) := Measure.pi fun _ : Fin t ↦ D.toMeasure
    ∫ b_vec, ‖W_star - W_t b_vec‖ ^ 2 ∂μ_pi ≤ (2 / ν) * (1 - (η * μ *
      (S.matrixRep.toEuclideanLin.singularValues (p - 1)) ^ 2) / (2 * (p : ℝ) *
      bregmanRatioConstant ψ W_star W₀)) ^ t * bregmanDivergence ψ W_star W₀ := by
  dsimp only
  have hpi (s : ℕ) (g : (Fin s → Fin B → Fin p) → ℝ) : ∫ bv, g bv ∂(Measure.pi fun _ : Fin s ↦
      D.toMeasure) = ∑ bv, (∏ i, (D (bv i)).toReal) * g bv := (integral_fintype .of_finite).trans
    <| fsc fun _ _ ↦ by simp [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
  let E_D (s) := ∫ bv, bD ψ W_star (traj stepMap W₀ s bv) ∂(Measure.pi fun _ : Fin s ↦
    D.toMeasure)
  refine exp_norm_of_decay (E := E_D) hAssm (fun _ ↦ integral_nonneg fun _ ↦ breg_nn hAssm.nu_pos
    hAssm.psi_differentiable hAssm.psi_strongConvex W_star _) (by simp [E_D]) (fun s ↦ ?_) t _ rfl
    .of_finite .of_finite
  dsimp only [E_D]; rw [hpi (s + 1), hpi s, ← Equiv.sum_comp (Fin.snocEquiv _),
    Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_le_sum fun bp _ ↦ ?_
  obtain ⟨hm, hsp⟩ := smdFin_mem_span hAssm.toAssumptions1To4 hB stepMap hstep hAssm.w_star_min.1 s
    bp
  simpa [Fin.prod_univ_castSucc, Fin.snocEquiv, Finset.mul_sum, mul_assoc] using (mln
    (expected_bregman_contraction_step_pmf hAssm hB D hunbiased stepMap (fun b ↦ hstep b _) hm hsp)
    (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)).trans_eq (by ring)
private lemma integrable_breg_smd {d k p B : ℕ} {Ω : Type*} {ℱ₀ : MeasurableSpace Ω}
    (μp : Measure Ω) [IsProbabilityMeasure μp] {ℱ : Filtration ℕ ℱ₀} {S : LCS d k p}
    {ψ : FM d k → ℝ} {ℓ : Fin p → ℝ → ℝ} {W₀ Ws : FM d k} {ν μ η C : ℝ} (hA : A16 S ψ ℓ W₀ Ws ν
      μ η C) (hB : 0 < B) {batch : ℕ → Ω → Fin B → Fin p} {W_seq : ℕ → Ω → FM d k}
    (had : StronglyAdapted ℱ W_seq) (htr : ∀ ω, IsMatrixSMDTrajectory ψ η (fun t ↦ batchLoss S ℓ
      (batch t ω)) W₀ (fun t ↦ W_seq t ω)) (s : ℕ) : Integrable (fun ω ↦ bD ψ Ws (W_seq s ω))
    μp := by
  let hψd := hA.psi_differentiable; let hψsc := hA.psi_strongConvex
  have hdc : Continuous (fun W : FM d k ↦ bD ψ Ws W) := by
    rw [show (fun W ↦ bD ψ Ws W) = fun W ↦ ψ Ws - ψ W - ⟪gr ψ W, Ws - W⟫_ℝ from
      funext fun W ↦ breg_inner (hψd W) Ws]
    exact (continuous_const.sub hψd.continuous).sub ((continuous_gradient_of_convexOn
      (hψsc.convexOn fun _ ↦ by have := hA.nu_pos; positivity) hψd).inner
      (continuous_const.sub continuous_id))
  exact Integrable.of_bound (hdc.comp_aestronglyMeasurable
    ((had s).mono (ℱ.le s)).aestronglyMeasurable) (bD ψ Ws W₀) (.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (breg_nn hA.nu_pos hψd hψsc Ws (W_seq s ω))]
      exact mSub.mp (itSub hA.toAssumptions1To4 hB (htr ω) hA.w_star_min.1 s))

/-- **Lemma 5 (general filtered probability space version, §IV-C)**. -/
theorem expected_bregman_contraction_step {d k p B : ℕ} {Ω : Type*} {ℱ₀ : MeasurableSpace Ω}
    {μ_prob : Measure Ω} [IsProbabilityMeasure μ_prob] {ℱ : Filtration ℕ ℱ₀}
    {S : LinearConstraintSystem d k p} {ψ : Matrix (Fin d) (Fin k) ℝ → ℝ} {ℓ : Fin p → ℝ → ℝ}
    {W₀ W_star : Matrix (Fin d) (Fin k) ℝ} {ν μ η C : ℝ}
    (hAssm : Assumptions1To6 S ψ ℓ W₀ W_star ν μ η C) (hB : 0 < B) {batch : ℕ → Ω → Fin B → Fin p}
    {W_seq : ℕ → Ω → Matrix (Fin d) (Fin k) ℝ} (hadapt : StronglyAdapted ℱ W_seq)
    (htraj : ∀ ω : Ω, IsMatrixSMDTrajectory ψ η (fun t ↦ batchLoss S ℓ (batch t ω)) W₀
      (fun t ↦ W_seq t ω)) (t : ℕ) (hint_step : Integrable (fun ω ↦ bregmanDivergence
      (batchLoss S ℓ (batch t ω)) W_star (W_seq t ω)) μ_prob) (hcond : μ_prob[fun ω ↦
      bregmanDivergence (batchLoss S ℓ (batch t ω)) W_star (W_seq t ω) | ℱ t] =ᵐ[μ_prob]
      fun ω ↦ bregmanDivergence (trainingObjective S ℓ) W_star (W_seq t ω)) :
    ∫ ω, bregmanDivergence ψ W_star (W_seq (t + 1) ω) ∂μ_prob ≤ (1 - (η * μ *
      (S.matrixRep.toEuclideanLin.singularValues (p - 1)) ^ 2) / (2 * (p : ℝ) *
      bregmanRatioConstant ψ W_star W₀)) * ∫ ω, bregmanDivergence ψ W_star (W_seq t ω) ∂μ_prob := by
  have hiD := integrable_breg_smd μ_prob hAssm hB hadapt htraj; let hA4 := hAssm.toAssumptions1To4
  have h1 := integral_mono ((hiD (t + 1)).add (hint_step.const_mul η)) (hiD t) fun ω ↦
    smd_bregman_descent_bregman_loss hA4 hB ((isMatrixSMDTrajectory_iff.mp (htraj ω)).2 t)
      hAssm.w_star_min.1
  have h2 := integral_mono ((hiD t).sub ((integrable_condExp.congr hcond).const_mul η))
    ((hiD t).const_mul _) fun ω ↦ deterministic_bregman_contraction_bound hAssm
      (itSub hA4 hB (htraj ω) hAssm.w_star_min.1 t)
      (smd_iterate_gradient_sub_mem_span hA4 (htraj ω) t)
  simp only [Pi.add_apply, Pi.sub_apply] at h1 h2
  rw [integral_add (hiD (t + 1)) (hint_step.const_mul η), integral_const_mul, (integral_condExp
    (m₀ := ℱ₀) (ℱ.le t)).symm.trans (integral_congr_ae hcond)] at h1
  rw [integral_sub (hiD t) ((integrable_condExp.congr hcond).const_mul η), integral_const_mul,
    integral_const_mul] at h2; linarith

/-- **Theorem 1 Part 2 (`\label{opt:impl}`, eq. `\label{eq: exp_conv}`, filtered space)**. -/
theorem matrix_smd_exponential_convergence {d k p B : ℕ} {Ω : Type*} {ℱ₀ : MeasurableSpace Ω}
    {μ_prob : Measure Ω} [IsProbabilityMeasure μ_prob] {ℱ : Filtration ℕ ℱ₀}
    {S : LinearConstraintSystem d k p} {ψ : Matrix (Fin d) (Fin k) ℝ → ℝ} {ℓ : Fin p → ℝ → ℝ}
    {W₀ W_star : Matrix (Fin d) (Fin k) ℝ} {ν μ η C : ℝ}
    (hAssm : Assumptions1To6 S ψ ℓ W₀ W_star ν μ η C) (hB : 0 < B) {batch : ℕ → Ω → Fin B → Fin p}
    {W_seq : ℕ → Ω → Matrix (Fin d) (Fin k) ℝ} (hadapt : StronglyAdapted ℱ W_seq)
    (htraj : ∀ ω : Ω, IsMatrixSMDTrajectory ψ η (fun t ↦ batchLoss S ℓ (batch t ω)) W₀
      (fun t ↦ W_seq t ω)) (hint_step : ∀ t : ℕ, Integrable (fun ω ↦ bregmanDivergence
      (batchLoss S ℓ (batch t ω)) W_star (W_seq t ω)) μ_prob) (hcond : ∀ t : ℕ, μ_prob[fun ω ↦
      bregmanDivergence (batchLoss S ℓ (batch t ω)) W_star (W_seq t ω) | ℱ t] =ᵐ[μ_prob]
      fun ω ↦ bregmanDivergence (trainingObjective S ℓ) W_star (W_seq t ω)) (t : ℕ) :
    ∫ ω, ‖W_star - W_seq t ω‖ ^ 2 ∂μ_prob ≤ (2 / ν) * (1 - (η * μ *
      (S.matrixRep.toEuclideanLin.singularValues (p - 1)) ^ 2) / (2 * (p : ℝ) *
      bregmanRatioConstant ψ W_star W₀)) ^ t * bregmanDivergence ψ W_star W₀ := by
  refine exp_norm_of_decay hAssm (fun s ↦ integral_nonneg fun ω ↦ breg_nn hAssm.nu_pos
    hAssm.psi_differentiable hAssm.psi_strongConvex W_star _) (by simp [fun ω ↦
    (isMatrixSMDTrajectory_iff.mp (htraj ω)).1]) (fun s ↦ expected_bregman_contraction_step hAssm
    hB hadapt htraj s (hint_step s) (hcond s)) t (W_seq t) rfl (integrable_breg_smd μ_prob hAssm hB
    hadapt htraj t) (Integrable.of_bound ((continuous_const.sub continuous_id).norm.pow 2
      |>.comp_aestronglyMeasurable ((hadapt t).mono (ℱ.le t)).aestronglyMeasurable)
      ((Real.sqrt (2 * bD ψ W_star W₀ / ν)) ^ 2) (.of_forall fun ω ↦ by
        rw [norm_sub_rev, Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (bregmanSublevel_radius_bound hAssm.nu_pos
          hAssm.psi_differentiable hAssm.psi_strongConvex W_star W₀ (W_seq t ω)
          (itSub hAssm.toAssumptions1To4 hB (htraj ω) hAssm.w_star_min.1 t)) 2))

end Papers.arxiv_2602_18997
