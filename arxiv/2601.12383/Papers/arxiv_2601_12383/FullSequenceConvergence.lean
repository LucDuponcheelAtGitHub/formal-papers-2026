module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Mousavi, Morteza Kimiaei, Saman
   Babaie-Kafaki, Vyacheslav Kungurtsev, "An efficient penalty decomposition algorithm for
   minimization over sparse symmetric sets", arXiv:2601.12383v1, https://arxiv.org/abs/2601.12383v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_12383.Defs
public import Papers.arxiv_2601_12383.PrelimsTheory

import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Full-Sequence Convergence under Uniform Strong Convexity (arXiv:2601.12383v1)

Formalizes Section 4.5 (`subsec:KL-bounded`, `PDQN.tex` lines 2069-2207) of `arXiv:2601.12383v1`
using standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Under bounded penalties and uniform strong convexity of the quadratic penalty subproblem, together
with the explicit boundedness hypothesis `(i)`, sufficient decrease `(e.sdc)` and relative error
`(e.rrb)` with summable inner tolerance `ε` `(ii)`, and primal-dual agreement `(iii)`, we prove
the finite-length property `∑_{j=0}^∞ ‖x^{(j+1)} - x^{(j)}‖ < ∞`, full-sequence convergence to a
single limit `x^* = y^* ∈ C ∩ C_s`, collapse of the gradient `g(x^*) = 0`, and consequently all
stationarity conditions (`BF`, `CC-AM`, `CC-M`, and `CC-S`). We also construct an explicit
non-degenerate `IsPDQNExecution` witnessing that all hypotheses of `thm_global_KL_bdd` are jointly
satisfiable with a nontrivial limit `x^* ≠ 0`.

## Main declarations

- **Structural helpers**: `norm_gradYpdqnModel_le_gradNormpdqnModel`,
  `mul_norm_sub_le_gradNormpdqnModel`, `hessian_norm_apply_le_of_assumptionHessian`,
  `pdqnModel_eq_inner_gradX_sub_half`, `grad_eq_zero_of_pdqn_opBound`,
  `grad_eq_zero_of_pdqn_agreement_and_step_zero`,
  `stationarity_of_mem_inter_cardinalitySet_of_grad_eq_zero`.
- **Finite-length & global convergence (`thm:global-KL-bdd`)**:
  `pdqnModel_le_sq_of_rrb`, `step_norm_le_half_add_sqrt_sub`, `summable_step_norm_of_telescoping`,
  `thm_global_KL_bdd`.
- **Non-degenerate witness**: `thm_global_KL_bdd_nonvacuity`.

## Source correspondence

Formalizes `thm:global-KL-bdd` (`PDQN.tex` lines 2088-2207) directly from its explicit hypotheses
without invoking the refuted `thm:outer-original-CCM`.
-/

public section

open Filter Set
open scoped Topology InnerProductSpace

namespace Papers.arxiv_2601_12383

/-! ### 1. Algebraic Identities, Operator Bounds, and Structural Collapse -/

section StructuralHelpers

variable {n : ℕ}

/-- The `y`-partial gradient norm is bounded above by the full `(x, y)`-gradient norm. -/
theorem norm_gradYpdqnModel_le_gradNormpdqnModel
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (ρ : ℝ) (z x y : EuclideanSpace ℝ (Fin n)) :
    ‖gradYpdqnModel ρ x y‖ ≤ gradNormpdqnModel g H ρ z x y := by
  rw [gradNormpdqnModel_def]
  have hsq :
      ‖gradYpdqnModel ρ x y‖ ^ 2 ≤
        ‖WithLp.toLp 2 (gradXpdqnModel g H ρ z x y, gradYpdqnModel ρ x y)‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd]
    linarith [sq_nonneg ‖gradXpdqnModel g H ρ z x y‖]
  exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq

/-- For `ρ ≥ 0`, `ρ * ‖x - y‖ ≤ gradNormpdqnModel g H ρ z x y`. -/
theorem mul_norm_sub_le_gradNormpdqnModel
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    {ρ : ℝ} (hρ : 0 ≤ ρ) (z x y : EuclideanSpace ℝ (Fin n)) :
    ρ * ‖x - y‖ ≤ gradNormpdqnModel g H ρ z x y := by
  have h := norm_gradYpdqnModel_le_gradNormpdqnModel g H ρ z x y
  rw [gradYpdqnModel_def, norm_smul, Real.norm_of_nonneg hρ, norm_sub_rev] at h
  exact h

/-- Under `AssumptionHessian H lamMin lamMax`, every `H j` satisfies `‖H j v‖ ≤ lamMax * ‖v‖`. -/
theorem hessian_norm_apply_le_of_assumptionHessian
    {H : ℕ → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    {lamMin lamMax : ℝ} (hH : AssumptionHessian H lamMin lamMax)
    (j : ℕ) (v : EuclideanSpace ℝ (Fin n)) :
    ‖H j v‖ ≤ lamMax * ‖v‖ := by
  rw [assumptionHessian_def] at hH
  rcases hH with ⟨hlam, _, hHj⟩
  exact norm_apply_le_of_isSelfAdjoint (hHj j).1
    (fun w ↦ (mul_nonneg hlam.le (sq_nonneg _)).trans ((hHj j).2 w).1)
    (fun w ↦ ((hHj j).2 w).2) v

/-- Exact quadratic-model identity expressing `pdqnModel` in terms of `gradXpdqnModel`. -/
theorem pdqnModel_eq_inner_gradX_sub_half
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (ρ : ℝ) (z x y : EuclideanSpace ℝ (Fin n)) :
    pdqnModel g H ρ z x y =
      ⟪x - z, gradXpdqnModel g H ρ z x y⟫_ℝ - (1 / 2 : ℝ) * ⟪x - z, H (x - z)⟫_ℝ -
        ρ * ⟪x - z, x - y⟫_ℝ + (1 / 2 : ℝ) * ρ * ‖x - y‖ ^ 2 := by
  rw [pdqnModel_def, gradXpdqnModel_def]
  simp only [inner_add_right, real_inner_smul_right]
  ring

private lemma inner_add_half_quad_ge_neg_sq {lamMin : ℝ} (hlam : 0 < lamMin)
    {H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hbound : ∀ v : EuclideanSpace ℝ (Fin n), lamMin * ‖v‖ ^ 2 ≤ ⟪v, H v⟫_ℝ)
    (d gz : EuclideanSpace ℝ (Fin n)) :
    -(‖gz‖ ^ 2) / (2 * lamMin) ≤ ⟪d, gz⟫_ℝ + (1 / 2 : ℝ) * ⟪d, H d⟫_ℝ := by
  have h1 : -⟪d, gz⟫_ℝ ≤ ‖d‖ * ‖gz‖ := by
    rw [← inner_neg_right]; exact real_inner_le_norm d (-gz) |>.trans_eq (by rw [norm_neg])
  have h2 : 0 ≤ (lamMin * ‖d‖ - ‖gz‖) ^ 2 := sq_nonneg _
  have h3 : 2 * lamMin * (⟪d, gz⟫_ℝ + (1 / 2 : ℝ) * ⟪d, H d⟫_ℝ) ≥ -(‖gz‖ ^ 2) := by
    nlinarith [hbound d]
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- Structural gradient collapse under uniform operator bounds on `H j` and `|ρ j|`. -/
theorem grad_eq_zero_of_pdqn_opBound
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {H : ℕ → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    {ρ : ℕ → ℝ} {M ρmax : ℝ}
    {xSeq ySeq : ℕ → EuclideanSpace ℝ (Fin n)} {φ : ℕ → ℕ}
    {xStar : EuclideanSpace ℝ (Fin n)}
    (hcont : Continuous g)
    (hH : ∀ j : ℕ, ∀ v : EuclideanSpace ℝ (Fin n), ‖H j v‖ ≤ M * ‖v‖)
    (hρ : ∀ j : ℕ, |ρ j| ≤ ρmax)
    (hgrad_lim : Tendsto
      (fun j ↦ ‖gradXpdqnModel g (H (j - 1)) (ρ (j - 1)) (xSeq (j - 1)) (xSeq j) (ySeq j)‖)
      atTop (𝓝 0))
    (hagree_lim : Tendsto (fun j ↦ ‖xSeq j - ySeq j‖) atTop (𝓝 0))
    (hstep_lim : Tendsto (fun j ↦ ‖xSeq j - xSeq (j - 1)‖) atTop (𝓝 0))
    (hφ : Tendsto φ atTop atTop)
    (hx_lim : Tendsto (fun k ↦ xSeq (φ k)) atTop (𝓝 xStar)) :
    g xStar = 0 := by
  have hstep_sub : Tendsto (fun k ↦ xSeq (φ k) - xSeq (φ k - 1)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.2 (hstep_lim.comp hφ)
  have hx_prev_lim : Tendsto (fun k ↦ xSeq (φ k - 1)) atTop (𝓝 xStar) := by
    have heq : (fun k ↦ xSeq (φ k - 1)) = fun k ↦ xSeq (φ k) - (xSeq (φ k) - xSeq (φ k - 1)) :=
      funext fun k ↦ by abel
    rw [heq]
    simpa only [sub_zero] using hx_lim.sub hstep_sub
  have hg_norm_lim : Tendsto (fun k ↦ ‖g (xSeq (φ k - 1))‖) atTop (𝓝 ‖g xStar‖) :=
    ((hcont.tendsto xStar).comp hx_prev_lim).norm
  have hbound : ∀ k : ℕ,
      ‖g (xSeq (φ k - 1))‖ ≤
        ‖gradXpdqnModel g (H (φ k - 1)) (ρ (φ k - 1)) (xSeq (φ k - 1))
          (xSeq (φ k)) (ySeq (φ k))‖ +
          M * ‖xSeq (φ k) - xSeq (φ k - 1)‖ + ρmax * ‖xSeq (φ k) - ySeq (φ k)‖ := by
    intro k
    have heq :
        g (xSeq (φ k - 1)) =
          gradXpdqnModel g (H (φ k - 1)) (ρ (φ k - 1)) (xSeq (φ k - 1))
            (xSeq (φ k)) (ySeq (φ k)) -
            H (φ k - 1) (xSeq (φ k) - xSeq (φ k - 1)) -
            ρ (φ k - 1) • (xSeq (φ k) - ySeq (φ k)) := by
      rw [gradXpdqnModel_def]
      abel
    rw [heq]
    have h1 := norm_sub_le
      (gradXpdqnModel g (H (φ k - 1)) (ρ (φ k - 1)) (xSeq (φ k - 1)) (xSeq (φ k)) (ySeq (φ k)) -
        H (φ k - 1) (xSeq (φ k) - xSeq (φ k - 1)))
      (ρ (φ k - 1) • (xSeq (φ k) - ySeq (φ k)))
    have h2 := norm_sub_le
      (gradXpdqnModel g (H (φ k - 1)) (ρ (φ k - 1)) (xSeq (φ k - 1)) (xSeq (φ k)) (ySeq (φ k)))
      (H (φ k - 1) (xSeq (φ k) - xSeq (φ k - 1)))
    have h3 : ‖H (φ k - 1) (xSeq (φ k) - xSeq (φ k - 1))‖ ≤ M * ‖xSeq (φ k) - xSeq (φ k - 1)‖ :=
      hH (φ k - 1) _
    have h4 : ‖ρ (φ k - 1) • (xSeq (φ k) - ySeq (φ k))‖ ≤ ρmax * ‖xSeq (φ k) - ySeq (φ k)‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hρ (φ k - 1)) (norm_nonneg _)
    linarith
  have hrhs_lim : Tendsto (fun k ↦
      ‖gradXpdqnModel g (H (φ k - 1)) (ρ (φ k - 1)) (xSeq (φ k - 1)) (xSeq (φ k)) (ySeq (φ k))‖ +
        M * ‖xSeq (φ k) - xSeq (φ k - 1)‖ + ρmax * ‖xSeq (φ k) - ySeq (φ k)‖)
      atTop (𝓝 0) := by
    have h0 : (0 : ℝ) + M * 0 + ρmax * 0 = 0 := by ring
    rw [← h0]
    exact ((hgrad_lim.comp hφ).add ((hstep_lim.comp hφ).const_mul M)).add
      ((hagree_lim.comp hφ).const_mul ρmax)
  have hnorm_le : ‖g xStar‖ ≤ 0 :=
    le_of_tendsto_of_tendsto hg_norm_lim hrhs_lim (Eventually.of_forall hbound)
  exact norm_eq_zero.1 (le_antisymm hnorm_le (norm_nonneg _))

/-- Structural gradient collapse lemma (`grad_eq_zero_of_pdqn_agreement_and_step_zero`): under
`AssumptionHessian`, bounded penalties `0 < ρmin ≤ ρ j ≤ ρmax`, and `Continuous g`, if the
`x`-gradient residual, primal-dual discrepancy, and outer step norm all tend to `0`, then
`g(x^*) = 0` at every subsequential limit `x^*` of `{x_j}`. -/
theorem grad_eq_zero_of_pdqn_agreement_and_step_zero
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {H : ℕ → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    {ρ : ℕ → ℝ} {ρmin ρmax lamMin lamMax : ℝ}
    {xSeq ySeq : ℕ → EuclideanSpace ℝ (Fin n)} {φ : ℕ → ℕ}
    {xStar : EuclideanSpace ℝ (Fin n)}
    (hcont : Continuous g)
    (hH : AssumptionHessian H lamMin lamMax)
    (hρ_pos : 0 < ρmin)
    (hρ_bd : ∀ j : ℕ, ρmin ≤ ρ j ∧ ρ j ≤ ρmax)
    (hgrad_lim : Tendsto
      (fun j ↦ ‖gradXpdqnModel g (H (j - 1)) (ρ (j - 1)) (xSeq (j - 1)) (xSeq j) (ySeq j)‖)
      atTop (𝓝 0))
    (hagree_lim : Tendsto (fun j ↦ ‖xSeq j - ySeq j‖) atTop (𝓝 0))
    (hstep_lim : Tendsto (fun j ↦ ‖xSeq j - xSeq (j - 1)‖) atTop (𝓝 0))
    (hφ : StrictMono φ)
    (hx_lim : Tendsto (fun k ↦ xSeq (φ k)) atTop (𝓝 xStar)) :
    g xStar = 0 := by
  refine grad_eq_zero_of_pdqn_opBound hcont
    (hessian_norm_apply_le_of_assumptionHessian hH)
    (fun j ↦ abs_le.2 ⟨by linarith [hρ_pos, (hρ_bd j).1, (hρ_bd j).2], (hρ_bd j).2⟩)
    hgrad_lim hagree_lim hstep_lim hφ.tendsto_atTop hx_lim

/-- Any feasible point `x^* ∈ C ∩ C_s` with `g(x^*) = 0` satisfies all four stationarity notions:
`IsBasicFeasible`, `IsCCAMStationary`, `IsCCMStationary`, and `IsCCSStationary`. -/
theorem stationarity_of_mem_inter_cardinalitySet_of_grad_eq_zero
    {C : Set (EuclideanSpace ℝ (Fin n))} {s : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {xStar : EuclideanSpace ℝ (Fin n)}
    (hx : xStar ∈ C ∩ cardinalitySet n s) (hg : g xStar = 0) :
    IsBasicFeasible C s g xStar ∧
      IsCCAMStationary C s g xStar ∧
      IsCCMStationary C s g xStar ∧
      IsCCSStationary C s g xStar := by
  have h0C :
      (0 : EuclideanSpace ℝ (Fin n)) ∈ VariationalAnalysis.innerFrechetNormalCone C xStar :=
    VariationalAnalysis.zero_mem_innerFrechetNormalCone_iff.2 hx.1
  have h0Cs :
      (0 : EuclideanSpace ℝ (Fin n)) ∈
        VariationalAnalysis.innerFrechetNormalCone (cardinalitySet n s) xStar :=
    (mem_innerFrechetNormalCone_cardinalitySet_iff.2 ⟨hx.2, fun _ ↦ rfl, fun _ _ ↦ rfl⟩)
  have h0C_lim :
      (0 : EuclideanSpace ℝ (Fin n)) ∈ VariationalAnalysis.innerLimitingNormalCone C xStar :=
    VariationalAnalysis.innerFrechetNormalCone_subset_innerLimitingNormalCone C xStar h0C
  have h0Cs_lim :
      (0 : EuclideanSpace ℝ (Fin n)) ∈
        VariationalAnalysis.innerLimitingNormalCone (cardinalitySet n s) xStar :=
    VariationalAnalysis.innerFrechetNormalCone_subset_innerLimitingNormalCone
      (cardinalitySet n s) xStar h0Cs
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [isBasicFeasible_def]
    refine ⟨hx, fun L _ y _ _ ↦ ?_⟩
    have hrg : restrictGrad g L xStar = 0 := by ext j; simp [restrictGrad_apply, hg]
    rw [hrg, inner_zero_left]
  · rw [isCCAMStationary_def]
    refine ⟨hx, (fun _ ↦ xStar), (fun _ ↦ 0), (fun _ ↦ 0),
      fun _ ↦ hx.1, tendsto_const_nhds, fun _ ↦ h0C, fun _ ↦ h0Cs, ?_⟩
    simp [hg]
  · rw [isCCMStationary_def]
    exact ⟨hx, 0, h0C_lim, 0, h0Cs_lim, by simp [hg]⟩
  · rw [isCCSStationary_def]
    exact ⟨hx, 0, h0C_lim, 0, h0Cs_lim, by simp [hg], fun _ ↦ rfl, fun _ _ ↦ rfl⟩

end StructuralHelpers

/-! ### 2. Finite-Length Telescoping and `thm:global-KL-bdd` -/

section GlobalKLBounded

variable {n : ℕ}

/-- Under `(e.rrb)` and `‖gradX‖ ≤ ε`, the model value `Φ_{(ρ, z)}(x, y)` is bounded by
`C^2 (‖x - z‖ + ε)^2` for `C = κ + 2 + (κ + 1) / √ρmin`. -/
theorem pdqnModel_le_sq_of_rrb
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {ρ ρmin lamMin κ eps : ℝ}
    (hlam : 0 < lamMin) (hρmin : 0 < ρmin) (hρ : ρmin ≤ ρ)
    (hH_lb : ∀ v : EuclideanSpace ℝ (Fin n), lamMin * ‖v‖ ^ 2 ≤ ⟪v, H v⟫_ℝ)
    (hκ : 0 ≤ κ) (heps : 0 ≤ eps)
    {z x y : EuclideanSpace ℝ (Fin n)}
    (hgradX : ‖gradXpdqnModel g H ρ z x y‖ ≤ eps)
    (hrrb : gradNormpdqnModel g H ρ z x y ≤ κ * ‖x - z‖ + eps) :
    pdqnModel g H ρ z x y ≤
      (κ + 2 + (κ + 1) / Real.sqrt ρmin) ^ 2 * (‖x - z‖ + eps) ^ 2 := by
  set b : ℝ := ‖x - z‖ + eps
  have hb_nn : 0 ≤ b := add_nonneg (norm_nonneg _) heps
  have hρ_pos : 0 < ρ := hρmin.trans_le hρ
  have hd_bd : ρ * ‖x - y‖ ≤ κ * ‖x - z‖ + eps :=
    (mul_norm_sub_le_gradNormpdqnModel g H hρ_pos.le z x y).trans hrrb
  have hd_le_b : ρ * ‖x - y‖ ≤ (κ + 1) * b := by
    have h1 : κ * ‖x - z‖ + eps ≤ (κ + 1) * (‖x - z‖ + eps) := by
      nlinarith [norm_nonneg (x - z)]
    exact hd_bd.trans h1
  have hd_nn : 0 ≤ ρ * ‖x - y‖ := mul_nonneg hρ_pos.le (norm_nonneg _)
  have h1 : ⟪x - z, gradXpdqnModel g H ρ z x y⟫_ℝ ≤ b ^ 2 := by
    have hgx_le_b : ‖gradXpdqnModel g H ρ z x y‖ ≤ b :=
      hgradX.trans (by linarith [norm_nonneg (x - z)])
    calc ⟪x - z, gradXpdqnModel g H ρ z x y⟫_ℝ
        ≤ ‖x - z‖ * ‖gradXpdqnModel g H ρ z x y‖ := real_inner_le_norm _ _
      _ ≤ b * b := mul_le_mul (by linarith) hgx_le_b (norm_nonneg _) hb_nn
      _ = b ^ 2 := (sq b).symm
  have h2 : -(1 / 2 : ℝ) * ⟪x - z, H (x - z)⟫_ℝ ≤ 0 := by
    have : 0 ≤ ⟪x - z, H (x - z)⟫_ℝ := (mul_nonneg hlam.le (sq_nonneg _)).trans (hH_lb (x - z))
    linarith
  have h3 : -ρ * ⟪x - z, x - y⟫_ℝ ≤ (κ + 1) * b ^ 2 := by
    have hneg : -⟪x - z, x - y⟫_ℝ ≤ ‖x - z‖ * ‖x - y‖ := by
      rw [← inner_neg_right]
      exact (real_inner_le_norm _ _).trans_eq (by rw [norm_neg])
    calc -ρ * ⟪x - z, x - y⟫_ℝ
        = ρ * (-⟪x - z, x - y⟫_ℝ) := by ring
      _ ≤ ρ * (‖x - z‖ * ‖x - y‖) := mul_le_mul_of_nonneg_left hneg hρ_pos.le
      _ = ‖x - z‖ * (ρ * ‖x - y‖) := by ring
      _ ≤ b * ((κ + 1) * b) := mul_le_mul (by linarith) hd_le_b hd_nn hb_nn
      _ = (κ + 1) * b ^ 2 := by ring
  have h4 : (1 / 2 : ℝ) * ρ * ‖x - y‖ ^ 2 ≤ ((κ + 1) ^ 2 / (2 * ρmin)) * b ^ 2 := by
    have hsq : (ρ * ‖x - y‖) ^ 2 ≤ ((κ + 1) * b) ^ 2 :=
      pow_le_pow_left₀ hd_nn hd_le_b 2
    have hinv : 1 / (2 * ρ) ≤ 1 / (2 * ρmin) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    calc (1 / 2 : ℝ) * ρ * ‖x - y‖ ^ 2
        = (1 / (2 * ρ)) * (ρ * ‖x - y‖) ^ 2 := by field_simp [hρ_pos.ne']
      _ ≤ (1 / (2 * ρmin)) * (ρ * ‖x - y‖) ^ 2 :=
          mul_le_mul_of_nonneg_right hinv (sq_nonneg _)
      _ ≤ (1 / (2 * ρmin)) * ((κ + 1) * b) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = ((κ + 1) ^ 2 / (2 * ρmin)) * b ^ 2 := by ring
  have hcoeff :
      1 + (κ + 1) + (κ + 1) ^ 2 / (2 * ρmin) ≤ (κ + 2 + (κ + 1) / Real.sqrt ρmin) ^ 2 := by
    have hsqrt_pos : 0 < Real.sqrt ρmin := Real.sqrt_pos.2 hρmin
    have hsq_rho : Real.sqrt ρmin ^ 2 = ρmin := Real.sq_sqrt hρmin.le
    have hdiv_sq : ((κ + 1) / Real.sqrt ρmin) ^ 2 = (κ + 1) ^ 2 / ρmin := by
      rw [div_pow, hsq_rho]
    have hcross : 0 ≤ 2 * (κ + 2) * ((κ + 1) / Real.sqrt ρmin) := by positivity
    have hhalf : (κ + 1) ^ 2 / (2 * ρmin) ≤ (κ + 1) ^ 2 / ρmin :=
      div_le_div_of_nonneg_left (sq_nonneg _) hρmin (by linarith)
    nlinarith [sq_nonneg κ]
  rw [pdqnModel_eq_inner_gradX_sub_half]
  calc ⟪x - z, gradXpdqnModel g H ρ z x y⟫_ℝ - (1 / 2 : ℝ) * ⟪x - z, H (x - z)⟫_ℝ -
        ρ * ⟪x - z, x - y⟫_ℝ + (1 / 2 : ℝ) * ρ * ‖x - y‖ ^ 2
      ≤ b ^ 2 + 0 + (κ + 1) * b ^ 2 + ((κ + 1) ^ 2 / (2 * ρmin)) * b ^ 2 := by
          linarith
    _ = (1 + (κ + 1) + (κ + 1) ^ 2 / (2 * ρmin)) * b ^ 2 := by ring
    _ ≤ (κ + 2 + (κ + 1) / Real.sqrt ρmin) ^ 2 * b ^ 2 :=
          mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)

/-- AM-GM descent step on square roots of a nonincreasing nonnegative sequence `ψ`. -/
theorem step_norm_le_half_add_sqrt_sub
    {a b ψ0 ψ1 δ C : ℝ} (hb : 0 ≤ b)
    (hψ0 : 0 ≤ ψ0) (hψ1 : 0 ≤ ψ1) (hψ_dec : ψ1 ≤ ψ0)
    (hδ : 0 < δ) (hC : 0 ≤ C)
    (hsdc : δ * a ^ 2 ≤ ψ0 - ψ1) (hroot : Real.sqrt ψ0 ≤ C * b) :
    a ≤ (1 / 2 : ℝ) * b + (C / δ) * (Real.sqrt ψ0 - Real.sqrt ψ1) := by
  have hroot_le : Real.sqrt ψ1 ≤ Real.sqrt ψ0 := Real.sqrt_le_sqrt hψ_dec
  have hD_nn : 0 ≤ Real.sqrt ψ0 - Real.sqrt ψ1 := sub_nonneg.2 hroot_le
  have hsum_le : Real.sqrt ψ0 + Real.sqrt ψ1 ≤ 2 * (C * b) := by linarith
  have hdiff_sq : ψ0 - ψ1 = (Real.sqrt ψ0 - Real.sqrt ψ1) * (Real.sqrt ψ0 + Real.sqrt ψ1) := by
    have h0 := Real.sq_sqrt hψ0
    have h1 := Real.sq_sqrt hψ1
    nlinarith
  have hmul : δ * a ^ 2 ≤ (Real.sqrt ψ0 - Real.sqrt ψ1) * (2 * (C * b)) :=
    hsdc.trans (hdiff_sq ▸ mul_le_mul_of_nonneg_left hsum_le hD_nn)
  have hasq : a ^ 2 ≤ 2 * ((C / δ) * (Real.sqrt ψ0 - Real.sqrt ψ1)) * b := by
    have h1 : a ^ 2 * δ ≤ (Real.sqrt ψ0 - Real.sqrt ψ1) * (2 * (C * b)) := by linarith
    have ha_sq_le : a ^ 2 ≤ ((Real.sqrt ψ0 - Real.sqrt ψ1) * (2 * (C * b))) / δ :=
      (le_div_iff₀ hδ).2 h1
    calc a ^ 2 ≤ ((Real.sqrt ψ0 - Real.sqrt ψ1) * (2 * (C * b))) / δ := ha_sq_le
      _ = 2 * ((C / δ) * (Real.sqrt ψ0 - Real.sqrt ψ1)) * b := by ring
  have hsq_amgm : a ^ 2 ≤ ((1 / 2 : ℝ) * b + (C / δ) * (Real.sqrt ψ0 - Real.sqrt ψ1)) ^ 2 := by
    nlinarith [sq_nonneg ((1 / 2 : ℝ) * b - (C / δ) * (Real.sqrt ψ0 - Real.sqrt ψ1))]
  exact le_of_sq_le_sq hsq_amgm (add_nonneg (by positivity) (by positivity))

/-- Telescoping partial-sum bound proving summability from the `1/2`-contractive recursion with
nonnegative telescoping remainder. -/
theorem summable_step_norm_of_telescoping
    {a ε ψ : ℕ → ℝ} {δ C : ℝ}
    (ha : ∀ k : ℕ, 0 ≤ a k) (hε_nn : ∀ k : ℕ, 0 ≤ ε k) (hε_sum : Summable ε)
    (hδ : 0 < δ) (hC : 0 ≤ C)
    (hrec : ∀ k : ℕ,
      a (k + 1) ≤
        (1 / 2 : ℝ) * (a k + ε k) + (C / δ) * (Real.sqrt (ψ k) - Real.sqrt (ψ (k + 1)))) :
    Summable a := by
  have hpartial : ∀ N : ℕ,
      ∑ k ∈ Finset.range N, a (k + 1) ≤
        a 0 + (∑' k, ε k) + 2 * (C / δ) * Real.sqrt (ψ 0) := by
    intro N
    have hsum :
        ∑ k ∈ Finset.range N, a (k + 1) ≤
          ∑ k ∈ Finset.range N,
            ((1 / 2 : ℝ) * (a k + ε k) +
              (C / δ) * (Real.sqrt (ψ k) - Real.sqrt (ψ (k + 1)))) :=
      Finset.sum_le_sum fun k _ ↦ hrec k
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    have ha_sum : ∑ k ∈ Finset.range N, a k ≤ a 0 + ∑ k ∈ Finset.range N, a (k + 1) := by
      have hshift :
          ∑ k ∈ Finset.range (N + 1), a k = ∑ k ∈ Finset.range N, a (k + 1) + a 0 :=
        Finset.sum_range_succ' a N
      have hle : ∑ k ∈ Finset.range N, a k ≤ ∑ k ∈ Finset.range (N + 1), a k := by
        rw [Finset.sum_range_succ]
        exact le_add_of_nonneg_right (ha N)
      linarith
    have hε_bound : ∑ k ∈ Finset.range N, ε k ≤ ∑' k, ε k :=
      hε_sum.sum_le_tsum (Finset.range N) fun k _ ↦ hε_nn k
    have htel :
        ∑ k ∈ Finset.range N, (Real.sqrt (ψ k) - Real.sqrt (ψ (k + 1))) ≤ Real.sqrt (ψ 0) := by
      have hid :
          ∑ k ∈ Finset.range N, (Real.sqrt (ψ k) - Real.sqrt (ψ (k + 1))) =
            Real.sqrt (ψ 0) - Real.sqrt (ψ N) :=
        Finset.sum_range_sub' (fun k ↦ Real.sqrt (ψ k)) N
      rw [hid]
      linarith [Real.sqrt_nonneg (ψ N)]
    have h1 : (1 / 2 : ℝ) * (∑ k ∈ Finset.range N, (a k + ε k)) ≤
        (1 / 2 : ℝ) * (a 0 + ∑ k ∈ Finset.range N, a (k + 1) + ∑' k, ε k) := by
      rw [Finset.sum_add_distrib]
      linarith
    have h2 : (C / δ) * ∑ k ∈ Finset.range N, (Real.sqrt (ψ k) - Real.sqrt (ψ (k + 1))) ≤
        (C / δ) * Real.sqrt (ψ 0) :=
      mul_le_mul_of_nonneg_left htel (div_nonneg hC hδ.le)
    linarith
  refine summable_of_sum_range_le
    (c := 2 * a 0 + (∑' k, ε k) + 2 * (C / δ) * Real.sqrt (ψ 0)) ha fun N ↦ ?_
  have h1 : ∑ k ∈ Finset.range (N + 1), a k = ∑ k ∈ Finset.range N, a (k + 1) + a 0 :=
    Finset.sum_range_succ' a N
  have h2 : ∑ k ∈ Finset.range (N + 1), a k = ∑ k ∈ Finset.range N, a k + a N :=
    Finset.sum_range_succ a N
  linarith [hpartial N, ha N]

/-- Theorem `thm:global-KL-bdd` (`PDQN.tex:2088-2207`), proved directly from its explicit
hypotheses `(i)`-`(iii)` + `Summable ε` + `IsPDQNExecution` + Assumptions 1-3 without invoking
the refuted `thm:outer-original-CCM`: the step sequence `{‖x^{(j+1)} - x^{(j)}‖}` is summable,
`x^{(j)} → x^*` and `y^{(j)} → x^*` for a common limit `x^* ∈ C ∩ C_s` with `g(x^*) = 0`, and
`x^*` is `BF`, `CC-AM`, `CC-M`, and `CC-S` stationary. -/
theorem thm_global_KL_bdd
    {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))} {s : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {r cHat ρmin ρmax τ γ ζ c lamMin lamMax : ℝ} {ε η : ℕ → ℝ}
    {H : ℕ → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    {ρ : ℕ → ℝ} {x0 y0 : EuclideanSpace ℝ (Fin n)}
    {xSeq ySeq : ℕ → EuclideanSpace ℝ (Fin n)}
    {xInner yInner : ℕ → ℕ → EuclideanSpace ℝ (Fin n)}
    {LInner : ℕ → ℕ → Finset (Fin n)} {termStep : ℕ → ℕ}
    {y0Inner : ℕ → EuclideanSpace ℝ (Fin n)} {restartFlag : ℕ → Bool}
    {upsilon : ℕ → ℝ}
    (hH : AssumptionHessian H lamMin lamMax)
    (hgrad : AssumptionGradGrowth C g γ ζ c lamMin lamMax ρmin)
    (hpen : AssumptionPenalty ρ ρmin ρmax lamMin lamMax γ ζ c)
    (hexec : IsPDQNExecution C s f g r cHat ρmin ρmax τ ε η H ρ x0 y0 xSeq ySeq xInner yInner
      LInner termStep y0Inner restartFlag upsilon)
    (hε_sum : Summable ε)
    (hi_bdd : ∃ K : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)),
      IsCompact K ∧ ∀ j : ℕ, (xSeq j, ySeq j) ∈ K)
    (hii_kl : ∃ δ > 0, ∃ κ ≥ 0,
      (∀ j ≥ 1,
        pdqnModel g (H (j - 1)) (ρ (j - 1)) (xSeq (j - 1)) (xSeq j) (ySeq j) -
          pdqnModel g (H j) (ρ j) (xSeq j) (xSeq (j + 1)) (ySeq (j + 1)) ≥
          δ * ‖xSeq (j + 1) - xSeq j‖ ^ 2) ∧
      (∀ j ≥ 1,
        gradNormpdqnModel g (H (j - 1)) (ρ (j - 1)) (xSeq (j - 1)) (xSeq j) (ySeq j) ≤
          κ * ‖xSeq j - xSeq (j - 1)‖ + ε (j - 1)))
    (hiii_agree : Tendsto (fun j ↦ ‖xSeq j - ySeq j‖) atTop (𝓝 0)) :
    Summable (fun j ↦ ‖xSeq (j + 1) - xSeq j‖) ∧
      ∃ xStar : EuclideanSpace ℝ (Fin n),
        Tendsto xSeq atTop (𝓝 xStar) ∧
        Tendsto ySeq atTop (𝓝 xStar) ∧
        xStar ∈ C ∩ cardinalitySet n s ∧
        g xStar = 0 ∧
        IsBasicFeasible C s g xStar ∧
        IsCCAMStationary C s g xStar ∧
        IsCCMStationary C s g xStar ∧
        IsCCSStationary C s g xStar := by
  have hH_def := hH; rw [assumptionHessian_def] at hH_def
  rcases hH_def with ⟨hlam_pos, _, hHj⟩
  have hgrad_def := hgrad; rw [assumptionGradGrowth_def] at hgrad_def
  rcases hgrad_def with ⟨⟨hC_sym1, _⟩, hg_cont, _⟩
  have hC_cl : IsClosed C := by rw [isType1Symmetric_def] at hC_sym1; exact hC_sym1.1
  have hpen_def := hpen; rw [assumptionPenalty_def] at hpen_def
  rcases hpen_def with ⟨hρmin_pos, _, hρ_bd, _⟩
  have hexec_def := hexec; rw [isPDQNExecution_def] at hexec_def
  rcases hexec_def with
    ⟨_, _, _, _, _, _, _, hε_pos, hε_lim, _, _, _, _, _, hy0_mem, _, hySeq0, _, _, hstep_exec⟩
  rcases hi_bdd with ⟨K, hK_cpt, hK_mem⟩
  rcases hii_kl with ⟨δ, hδ_pos, κ, hκ_nn, hsdc, hrrb⟩
  obtain ⟨G, hG_bd⟩ := (hK_cpt.image (hg_cont.comp continuous_fst)).isBounded.exists_norm_le
  have hg_bd : ∀ j : ℕ, ‖g (xSeq j)‖ ≤ G := fun j ↦
    hG_bd _ ⟨(xSeq j, ySeq j), hK_mem j, rfl⟩
  let a : ℕ → ℝ := fun k ↦ ‖xSeq (k + 1) - xSeq k‖
  let ψ : ℕ → ℝ := fun k ↦ pdqnModel g (H k) (ρ k) (xSeq k) (xSeq (k + 1)) (ySeq (k + 1))
  have hψ_step_dec : ∀ k : ℕ, δ * a (k + 1) ^ 2 ≤ ψ k - ψ (k + 1) := fun k ↦ by
    have hs := hsdc (k + 1) (by omega)
    simpa [a, ψ] using hs
  have hψ_anti : Antitone ψ := antitone_nat_of_succ_le fun k ↦ by
    have h1 := hψ_step_dec k
    have h2 : 0 ≤ δ * a (k + 1) ^ 2 := mul_nonneg hδ_pos.le (sq_nonneg _)
    linarith
  have hψ_lb : ∀ k : ℕ, -(G ^ 2) / (2 * lamMin) ≤ ψ k := fun k ↦ by
    have hquad := inner_add_half_quad_ge_neg_sq hlam_pos (fun v ↦ ((hHj k).2 v).1)
      (xSeq (k + 1) - xSeq k) (g (xSeq k))
    have hG_sq : ‖g (xSeq k)‖ ^ 2 ≤ G ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hg_bd k) 2
    have hdiv_le : -(G ^ 2) / (2 * lamMin) ≤ -(‖g (xSeq k)‖ ^ 2) / (2 * lamMin) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hpen_nn : 0 ≤ (1 / 2 : ℝ) * ρ k * ‖xSeq (k + 1) - ySeq (k + 1)‖ ^ 2 := by
      have hρk : 0 ≤ ρ k := hρmin_pos.le.trans (hρ_bd k).1
      positivity
    dsimp [ψ]; rw [pdqnModel_def]
    linarith
  have hψ_bdd : BddBelow (Set.range ψ) :=
    ⟨-(G ^ 2) / (2 * lamMin), by rintro _ ⟨k, rfl⟩; exact hψ_lb k⟩
  have hψ_conv : Tendsto ψ atTop (𝓝 (⨅ k : ℕ, ψ k)) := tendsto_atTop_ciInf hψ_anti hψ_bdd
  have hψ_diff_lim : Tendsto (fun k : ℕ ↦ ψ k - ψ (k + 1)) atTop (𝓝 0) := by
    have hshift : Tendsto (fun k : ℕ ↦ ψ (k + 1)) atTop (𝓝 (⨅ k : ℕ, ψ k)) :=
      (tendsto_add_atTop_iff_nat 1).2 hψ_conv
    simpa only [sub_self] using hψ_conv.sub hshift
  have ha_succ_sq_lim : Tendsto (fun k : ℕ ↦ a (k + 1) ^ 2) atTop (𝓝 0) := by
    have hbound : ∀ k : ℕ, 0 ≤ a (k + 1) ^ 2 := fun _ ↦ sq_nonneg _
    have hle : ∀ k : ℕ, a (k + 1) ^ 2 ≤ (ψ k - ψ (k + 1)) / δ := fun k ↦
      (le_div_iff₀' hδ_pos).2 (hψ_step_dec k)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hψ_diff_lim.div_const δ) hbound hle
  have ha_succ_lim : Tendsto (fun k : ℕ ↦ a (k + 1)) atTop (𝓝 0) := by
    have hsqrt := ha_succ_sq_lim.sqrt
    simpa only [a, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt
  have ha_lim : Tendsto a atTop (𝓝 0) := (tendsto_add_atTop_iff_nat 1).1 ha_succ_lim
  have hψ_zero : Tendsto ψ atTop (𝓝 0) := by
    have hagree1 : Tendsto (fun k : ℕ ↦ ‖xSeq (k + 1) - ySeq (k + 1)‖) atTop (𝓝 0) :=
      (tendsto_add_atTop_iff_nat 1).2 hiii_agree
    have hterm1 : Tendsto (fun k : ℕ ↦ ‖xSeq (k + 1) - xSeq k‖ * G) atTop (𝓝 0) := by
      simpa using ha_lim.mul_const G
    have hterm2 :
        Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) * lamMax * a k ^ 2) atTop (𝓝 0) := by
      have hsq : Tendsto (fun k : ℕ ↦ a k ^ 2) atTop (𝓝 0) := by
        simpa using ha_lim.pow 2
      simpa using hsq.const_mul ((1 / 2 : ℝ) * lamMax)
    have hterm3 :
        Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) * ρmax * ‖xSeq (k + 1) - ySeq (k + 1)‖ ^ 2)
          atTop (𝓝 0) := by
      have hsq : Tendsto (fun k : ℕ ↦ ‖xSeq (k + 1) - ySeq (k + 1)‖ ^ 2) atTop (𝓝 0) := by
        simpa using hagree1.pow 2
      simpa using hsq.const_mul ((1 / 2 : ℝ) * ρmax)
    have hrhs_lim :
        Tendsto (fun k : ℕ ↦
          a k * G + (1 / 2 : ℝ) * lamMax * a k ^ 2 +
            (1 / 2 : ℝ) * ρmax * ‖xSeq (k + 1) - ySeq (k + 1)‖ ^ 2)
          atTop (𝓝 0) := by
      simpa using (hterm1.add hterm2).add hterm3
    have hlhs_lim :
        Tendsto (fun k : ℕ ↦
          -(a k * G + (1 / 2 : ℝ) * lamMax * a k ^ 2 +
            (1 / 2 : ℝ) * ρmax * ‖xSeq (k + 1) - ySeq (k + 1)‖ ^ 2))
          atTop (𝓝 0) := by
      simpa using hrhs_lim.neg
    have hψ_le_abs : ∀ k : ℕ,
        |ψ k| ≤ a k * G + (1 / 2 : ℝ) * lamMax * a k ^ 2 +
          (1 / 2 : ℝ) * ρmax * ‖xSeq (k + 1) - ySeq (k + 1)‖ ^ 2 := by
      intro k
      dsimp [ψ]; rw [pdqnModel_def]
      have hb1 : |⟪xSeq (k + 1) - xSeq k, g (xSeq k)⟫_ℝ| ≤ a k * G :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hg_bd k) (norm_nonneg _))
      have hb2_nn : 0 ≤ ⟪xSeq (k + 1) - xSeq k, H k (xSeq (k + 1) - xSeq k)⟫_ℝ :=
        (mul_nonneg hlam_pos.le (sq_nonneg _)).trans (((hHj k).2 _).1)
      have hb2 : |(1 / 2 : ℝ) * ⟪xSeq (k + 1) - xSeq k, H k (xSeq (k + 1) - xSeq k)⟫_ℝ| ≤
          (1 / 2 : ℝ) * lamMax * a k ^ 2 := by
        rw [abs_of_nonneg (mul_nonneg (by norm_num) hb2_nn)]
        have hup := ((hHj k).2 (xSeq (k + 1) - xSeq k)).2
        dsimp [a]; linarith
      have hb3 : |(1 / 2 : ℝ) * ρ k * ‖xSeq (k + 1) - ySeq (k + 1)‖ ^ 2| ≤
          (1 / 2 : ℝ) * ρmax * ‖xSeq (k + 1) - ySeq (k + 1)‖ ^ 2 := by
        have hρk : 0 ≤ ρ k := hρmin_pos.le.trans (hρ_bd k).1
        rw [abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hρ_bd k).2 (by norm_num)) (sq_nonneg _)
      calc |⟪xSeq (k + 1) - xSeq k, g (xSeq k)⟫_ℝ +
            (1 / 2 : ℝ) * ⟪xSeq (k + 1) - xSeq k, H k (xSeq (k + 1) - xSeq k)⟫_ℝ +
            (1 / 2 : ℝ) * ρ k * ‖xSeq (k + 1) - ySeq (k + 1)‖ ^ 2|
          ≤ |⟪xSeq (k + 1) - xSeq k, g (xSeq k)⟫_ℝ +
              (1 / 2 : ℝ) * ⟪xSeq (k + 1) - xSeq k, H k (xSeq (k + 1) - xSeq k)⟫_ℝ| +
            |(1 / 2 : ℝ) * ρ k * ‖xSeq (k + 1) - ySeq (k + 1)‖ ^ 2| := abs_add_le _ _
        _ ≤ |⟪xSeq (k + 1) - xSeq k, g (xSeq k)⟫_ℝ| +
              |(1 / 2 : ℝ) * ⟪xSeq (k + 1) - xSeq k, H k (xSeq (k + 1) - xSeq k)⟫_ℝ| +
            |(1 / 2 : ℝ) * ρ k * ‖xSeq (k + 1) - ySeq (k + 1)‖ ^ 2| := by
              linarith [abs_add_le (⟪xSeq (k + 1) - xSeq k, g (xSeq k)⟫_ℝ)
                ((1 / 2 : ℝ) * ⟪xSeq (k + 1) - xSeq k, H k (xSeq (k + 1) - xSeq k)⟫_ℝ)]
        _ ≤ a k * G + (1 / 2 : ℝ) * lamMax * a k ^ 2 +
              (1 / 2 : ℝ) * ρmax * ‖xSeq (k + 1) - ySeq (k + 1)‖ ^ 2 := by linarith
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlhs_lim hrhs_lim
      (fun k ↦ neg_le_of_abs_le (hψ_le_abs k)) (fun k ↦ le_of_abs_le (hψ_le_abs k))
  have hψ_nn : ∀ k : ℕ, 0 ≤ ψ k := fun k ↦
    le_of_tendsto hψ_zero (eventually_atTop.2 ⟨k, fun m hm ↦ hψ_anti hm⟩)
  let Cconst : ℝ := κ + 2 + (κ + 1) / Real.sqrt ρmin
  have hCconst_nn : 0 ≤ Cconst := by positivity
  have hψ_root : ∀ k : ℕ, Real.sqrt (ψ k) ≤ Cconst * (a k + ε k) := by
    intro k
    have hexk := hstep_exec (k + 1) (by omega)
    rcases hexk with ⟨_, _, _, _, hgradX_le, _, hx_eq, hy_eq, _⟩
    have hgradX :
        ‖gradXpdqnModel g (H k) (ρ k) (xSeq k) (xSeq (k + 1)) (ySeq (k + 1))‖ ≤ ε k := by
      simpa [hx_eq, hy_eq] using hgradX_le
    have hrrb_k :
        gradNormpdqnModel g (H k) (ρ k) (xSeq k) (xSeq (k + 1)) (ySeq (k + 1)) ≤
          κ * a k + ε k := by
      simpa [a] using hrrb (k + 1) (by omega)
    have hsq := pdqnModel_le_sq_of_rrb g hlam_pos hρmin_pos (hρ_bd k).1
      (fun v ↦ ((hHj k).2 v).1) hκ_nn (hε_pos k).le hgradX hrrb_k
    have hrhs_nn : 0 ≤ Cconst * (a k + ε k) :=
      mul_nonneg hCconst_nn (add_nonneg (norm_nonneg _) (hε_pos k).le)
    rw [Real.sqrt_le_left hrhs_nn, mul_pow]
    exact hsq
  have hrec : ∀ k : ℕ,
      a (k + 1) ≤
        (1 / 2 : ℝ) * (a k + ε k) + (Cconst / δ) * (Real.sqrt (ψ k) - Real.sqrt (ψ (k + 1))) :=
    fun k ↦ step_norm_le_half_add_sqrt_sub
      (add_nonneg (norm_nonneg _) (hε_pos k).le) (hψ_nn k) (hψ_nn (k + 1))
      (hψ_anti (Nat.le_succ k)) hδ_pos hCconst_nn (hψ_step_dec k) (hψ_root k)
  have ha_sum : Summable a :=
    summable_step_norm_of_telescoping (fun _ ↦ norm_nonneg _) (fun k ↦ (hε_pos k).le) hε_sum
      hδ_pos hCconst_nn hrec
  have hx_cauchy : CauchySeq xSeq := by
    refine cauchySeq_of_summable_dist ?_
    convert ha_sum using 1
    ext j
    simp [a, dist_eq_norm, norm_sub_rev]
  obtain ⟨xStar, hx_lim⟩ := cauchySeq_tendsto_of_complete hx_cauchy
  have hxy_zero : Tendsto (fun j ↦ xSeq j - ySeq j) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.2 hiii_agree
  have hy_lim : Tendsto ySeq atTop (𝓝 xStar) := by
    have heq : ySeq = fun j ↦ xSeq j - (xSeq j - ySeq j) := funext fun j ↦ by abel
    rw [heq]
    simpa only [sub_zero] using hx_lim.sub hxy_zero
  have hy_mem : ∀ j : ℕ, ySeq j ∈ C ∩ cardinalitySet n s := by
    intro j
    rcases j with _ | k
    · rwa [hySeq0]
    · have hexk := hstep_exec (k + 1) (by omega)
      rcases hexk with ⟨_, hterm, hsteps, _, _, _, _, hy_eq, _⟩
      have hsk := hsteps (termStep (k + 1)) hterm le_rfl
      rw [isPDQNInnerStep_def] at hsk
      simpa [hy_eq] using hsk.2.2.1
  have hxStar_mem : xStar ∈ C ∩ cardinalitySet n s :=
    (hC_cl.inter (cardinalitySet_isClosed n s)).mem_of_tendsto hy_lim
      (Eventually.of_forall hy_mem)
  have hgradX_lim : Tendsto
      (fun j ↦ ‖gradXpdqnModel g (H (j - 1)) (ρ (j - 1)) (xSeq (j - 1)) (xSeq j) (ySeq j)‖)
      atTop (𝓝 0) := by
    have hle : ∀ k : ℕ,
        ‖gradXpdqnModel g (H k) (ρ k) (xSeq k) (xSeq (k + 1)) (ySeq (k + 1))‖ ≤ ε k := fun k ↦ by
      have hexk := hstep_exec (k + 1) (by omega)
      rcases hexk with ⟨_, _, _, _, hgradX_le, _, hx_eq, hy_eq, _⟩
      simpa [hx_eq, hy_eq] using hgradX_le
    have hshift : Tendsto (fun k : ℕ ↦
        ‖gradXpdqnModel g (H k) (ρ k) (xSeq k) (xSeq (k + 1)) (ySeq (k + 1))‖) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hε_lim
        (fun _ ↦ norm_nonneg _) hle
    exact (tendsto_add_atTop_iff_nat 1).1 hshift
  have hstep_lim : Tendsto (fun j ↦ ‖xSeq j - xSeq (j - 1)‖) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).1 ha_lim
  have hg_zero : g xStar = 0 :=
    grad_eq_zero_of_pdqn_agreement_and_step_zero hg_cont hH hρmin_pos hρ_bd
      hgradX_lim hiii_agree hstep_lim strictMono_id hx_lim
  have hstat := stationarity_of_mem_inter_cardinalitySet_of_grad_eq_zero hxStar_mem hg_zero
  exact ⟨ha_sum, xStar, hx_lim, hy_lim, hxStar_mem, hg_zero, hstat.1, hstat.2.1, hstat.2.2.1,
    hstat.2.2.2⟩

end GlobalKLBounded

/-! ### 3. Non-Degenerate Non-Vacuity Witness for `thm:global-KL-bdd` -/

section NonVacuity

private def klBox2 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∀ i : Fin 2, x i ∈ Set.Icc (-1 : ℝ) 1}

private def klObj (_ : EuclideanSpace ℝ (Fin 2)) : ℝ := 0

private def klGrad (_ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) := 0

private def klHess (_ : ℕ) : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))

private noncomputable def klRho (j : ℕ) : ℝ := if j = 0 then 3 else 4

private noncomputable def klEps (j : ℕ) : ℝ := (1 / 2 : ℝ) ^ (j + 1)

private noncomputable def klX0 : EuclideanSpace ℝ (Fin 2) :=
  (10 : ℝ) • EuclideanSpace.single (0 : Fin 2) 1

private noncomputable def klY0 : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single (0 : Fin 2) 1

private noncomputable def klDSeq : ℕ → ℝ
  | 0 => 9
  | j + 1 => klDSeq j / (1 + klRho j)

private lemma klDSeq_zero : klDSeq 0 = 9 := rfl

private lemma klDSeq_succ (j : ℕ) : klDSeq (j + 1) = klDSeq j / (1 + klRho j) := rfl

private noncomputable def klXSeq (j : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  (1 + klDSeq j) • EuclideanSpace.single (0 : Fin 2) 1

private noncomputable def klXInner (j ℓ : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  if ℓ = 0 then klXSeq j else klXSeq (j + 1)

private lemma klSingle_norm : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 0

private lemma klNorm_smul_single (a : ℝ) :
    ‖a • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = |a| := by
  rw [norm_smul, Real.norm_eq_abs, klSingle_norm, mul_one]

private lemma klDSeq_bounds (j : ℕ) :
    0 ≤ klDSeq j ∧ klDSeq j ≤ 9 * (1 / 4 : ℝ) ^ j ∧ klDSeq j ≤ 9 := by
  induction j with
  | zero => rw [klDSeq_zero]; norm_num
  | succ k ih =>
    rw [klDSeq_succ, klRho]
    have h4 : (4 : ℝ) ≤ 1 + if k = 0 then (3 : ℝ) else 4 := by split_ifs <;> norm_num
    have hd_nn : 0 ≤ klDSeq k / (1 + if k = 0 then (3 : ℝ) else 4) :=
      div_nonneg ih.1 (by linarith)
    have hd_geom : klDSeq k / (1 + if k = 0 then (3 : ℝ) else 4) ≤ 9 * (1 / 4 : ℝ) ^ (k + 1) := by
      rw [div_le_iff₀ (by linarith), pow_succ]
      nlinarith [ih.2.1, h4]
    have hd_le : klDSeq k / (1 + if k = 0 then (3 : ℝ) else 4) ≤ 9 := by
      have hp : (1 / 4 : ℝ) ^ (k + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      nlinarith
    exact ⟨hd_nn, hd_geom, hd_le⟩

private lemma klEps_antitone : Antitone klEps := fun a b hab ↦
  pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

private lemma klEps_pos (j : ℕ) : 0 < klEps j := by rw [klEps]; positivity

private lemma klEps_tendsto : Tendsto klEps atTop (𝓝 0) := by
  have heq : klEps = fun j ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ j := by
    ext j; rw [klEps, pow_succ']
  rw [heq]
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (1 / 2 : ℝ)

private lemma klEps_summable : Summable klEps := by
  have heq : klEps = fun j ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ j := by
    ext j; rw [klEps, pow_succ']
  rw [heq]
  exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 / 2 : ℝ)

private lemma klType2 : IsType2Symmetric klBox2 := by
  rw [isType2Symmetric_def, isType1Symmetric_def]
  have hcl : IsClosed klBox2 := by
    have heq : klBox2 = ⋂ i : Fin 2, (EuclideanSpace.proj i) ⁻¹' Set.Icc (-1 : ℝ) 1 := by
      ext x; simp [klBox2]
    rw [heq]
    exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (EuclideanSpace.proj i).continuous
  have hcvx : Convex ℝ klBox2 := fun x hx y hy u v hu hv huv i ↦
    convex_Icc (-1 : ℝ) 1 (hx i) (hy i) hu hv huv
  refine ⟨⟨hcl, hcvx, fun x π hx i ↦ by rw [permuteVec_apply]; exact hx (π i)⟩,
    fun x σ hσ hx i ↦ ?_⟩
  rw [signFlipVec_apply]
  rcases hx i with ⟨hlo, hhi⟩
  rcases hσ i with hi | hi <;> rw [hi] <;> constructor <;> linarith

private lemma klAssumptionHessian : AssumptionHessian klHess 1 1 := by
  rw [assumptionHessian_def]
  refine ⟨by norm_num, le_rfl, fun j ↦ ⟨?_, fun v ↦ ?_⟩⟩
  · rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y; rfl
  · simp only [klHess, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq, one_mul]
    exact ⟨le_rfl, le_rfl⟩

private lemma klAssumptionGradGrowth :
    AssumptionGradGrowth klBox2 klGrad 1 (Real.sqrt 2) 10 1 1 2 := by
  rw [assumptionGradGrowth_def]
  have hle : ∀ x ∈ klBox2, ‖x‖ ≤ Real.sqrt 2 := fun x hx ↦ by
    have h0 : x 0 ^ 2 ≤ 1 := by nlinarith only [(hx 0).1, (hx 0).2]
    have h1 : x 1 ^ 2 ≤ 1 := by nlinarith only [(hx 1).1, (hx 1).2]
    have hsq : ‖x‖ ^ 2 ≤ (Real.sqrt 2) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.sq_sqrt (by norm_num)]
      simp only [Real.norm_eq_abs, sq_abs]; linarith
    exact le_of_sq_le_sq hsq (Real.sqrt_nonneg 2)
  have hbdd : BddAbove (norm '' klBox2) := ⟨Real.sqrt 2, by rintro _ ⟨x, hx, rfl⟩; exact hle x hx⟩
  have hatt : ∃ x ∈ klBox2, ‖x‖ = Real.sqrt 2 := by
    refine ⟨WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ)), fun _ ↦ ⟨by norm_num, le_rfl⟩, ?_⟩
    have hsq : ‖WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ))‖ ^ 2 = (Real.sqrt 2) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.sq_sqrt (by norm_num)]
      simp; norm_num
    exact le_antisymm (le_of_sq_le_sq hsq.le (Real.sqrt_nonneg 2))
      (le_of_sq_le_sq hsq.symm.le (norm_nonneg _))
  have hcont : Continuous klGrad := by
    rw [show klGrad = fun _ ↦ (0 : EuclideanSpace ℝ (Fin 2)) from rfl]
    exact continuous_const
  have hsqrt1 : 1 ≤ Real.sqrt 2 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hth : barTheta 1 1 1 2 = 2 / 3 := by rw [barTheta_def]; norm_num
  have hkap : barKappa 1 1 2 (Real.sqrt 2) ≤ 1 := by
    rw [barKappa_def]
    have hdiv : 1 / Real.sqrt 2 ≤ 1 := (div_le_one (by positivity)).2 hsqrt1
    exact max_le le_rfl (max_le (by norm_num) (by linarith))
  refine ⟨⟨klType2.1, Or.inr klType2⟩, hcont, by norm_num, by norm_num,
    Or.inl ⟨hbdd, hle, fun _ ↦ hatt⟩,
    fun x _ ↦ by rw [klGrad, norm_zero]; norm_num,
    fun x _ ↦ by rw [klGrad, norm_zero]; exact mul_nonneg (by norm_num) (norm_nonneg x),
    by rw [hth]; linarith⟩

private lemma klAssumptionPenalty :
    AssumptionPenalty klRho 2 4 1 1 1 (Real.sqrt 2) 10 := by
  rw [assumptionPenalty_def, tildeTheta_def]
  have hsqrt1 : 1 ≤ Real.sqrt 2 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hth : barTheta 1 1 1 2 = 2 / 3 := by rw [barTheta_def]; norm_num
  have hkap : barKappa 1 1 2 (Real.sqrt 2) ≤ 1 := by
    rw [barKappa_def]
    have hdiv : 1 / Real.sqrt 2 ≤ 1 := (div_le_one (by positivity)).2 hsqrt1
    exact max_le le_rfl (max_le (by norm_num) (by linarith))
  refine ⟨by norm_num, by norm_num, fun j ↦ by rw [klRho]; split_ifs <;> norm_num,
    by norm_num, by rw [hth]; norm_num, by rw [hth]; linarith, by rw [hth]; linarith⟩

private lemma klY0_mem : klY0 ∈ klBox2 ∩ cardinalitySet 2 1 := by
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [klY0]; fin_cases i <;> simp
  · rw [mem_cardinalitySet_iff, ← card_supportSet_eq_l0Norm]
    have hsupp : supportSet klY0 = {0} := by
      ext i; rw [mem_supportSet_iff, Finset.mem_singleton, klY0]
      fin_cases i <;> simp
    rw [hsupp]; simp

private lemma klExec_gradX (k : ℕ) :
    gradXpdqnModel klGrad (klHess k) (klRho k) (klXSeq k) (klXSeq (k + 1)) klY0 = 0 := by
  have hk_ne : 1 + klRho k ≠ 0 := by rw [klRho]; split_ifs <;> norm_num
  have h1 : klXSeq (k + 1) - klXSeq k =
      (klDSeq (k + 1) - klDSeq k) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
    rw [klXSeq, klXSeq, ← sub_smul]; congr 1; ring
  have h2 : klXSeq (k + 1) - klY0 =
      klDSeq (k + 1) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
    rw [klXSeq, klY0, add_smul, one_smul, add_sub_cancel_left]
  rw [gradXpdqnModel_def, klGrad, klHess, h1, h2]
  simp only [ContinuousLinearMap.id_apply, zero_add]
  rw [smul_smul, ← add_smul, klDSeq_succ]
  have hc : (klDSeq k / (1 + klRho k) - klDSeq k) +
      klRho k * (klDSeq k / (1 + klRho k)) = 0 := by
    field_simp [hk_ne]; ring
  rw [hc, zero_smul]

private lemma klExec_model_val (k : ℕ) :
    pdqnModel klGrad (klHess k) (klRho k) (klXSeq k) (klXSeq (k + 1)) klY0 =
      (1 / 2 : ℝ) * (klRho k * (klRho k + 1)) * klDSeq (k + 1) ^ 2 := by
  have h1 : klXSeq (k + 1) - klXSeq k =
      (-(klRho k) * klDSeq (k + 1)) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
    rw [klXSeq, klXSeq, ← sub_smul, klDSeq_succ]
    have hk_ne : 1 + klRho k ≠ 0 := by rw [klRho]; split_ifs <;> norm_num
    congr 1; field_simp [hk_ne]; ring
  have h2 : klXSeq (k + 1) - klY0 =
      (klDSeq (k + 1)) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
    rw [klXSeq, klY0, add_smul, one_smul, add_sub_cancel_left]
  rw [pdqnModel_def, klGrad, klHess, h1, h2]
  simp only [ContinuousLinearMap.id_apply, inner_zero_right, zero_add,
    real_inner_self_eq_norm_sq, klNorm_smul_single, sq_abs]
  ring

private lemma klExec :
    IsPDQNExecution klBox2 1 klObj klGrad 2 1 2 4 (1 / 2) klEps klEps klHess klRho klX0 klY0
      klXSeq (fun _ ↦ klY0) klXInner (fun _ _ ↦ klY0) (fun _ _ ↦ {0})
      (fun _ ↦ 1) (fun _ ↦ klY0) (fun _ ↦ false) (fun _ ↦ 243 / 8) := by
  rw [isPDQNExecution_def]
  have hfg : ∀ x, HasGradientAt klObj (klGrad x) x := fun x ↦ by
    rw [show klObj = fun _ ↦ (0 : ℝ) from rfl, klGrad, hasGradientAt_iff_hasFDerivAt, map_zero]
    exact hasFDerivAt_const 0 x
  have hx0_eq : klXSeq 0 = klX0 := by rw [klXSeq, klDSeq_zero, klX0]; norm_num
  have hmin_of : ∀ j : ℕ,
      IsMinOn (fun x ↦ pdqnModel klGrad (klHess j) (klRho j) (klXSeq j) x klY0)
        Set.univ (klXSeq (j + 1)) := fun j ↦ by
    have hH := (klAssumptionHessian).2.2 j
    have hρ_pos : 0 < klRho j := by rw [klRho]; split_ifs <;> norm_num
    exact (isMinOn_pdqnModel_x_iff klGrad hH.1 (by linarith) (fun v ↦ (hH.2 v).1)
      (klXSeq j) (klXSeq (j + 1)) klY0).2 (klExec_gradX j)
  have hval0 : pdqnModel klGrad (klHess 0) (klRho 0) klX0 (klXSeq 1) klY0 = 243 / 8 := by
    rw [← hx0_eq, klExec_model_val 0, klDSeq_succ, klDSeq_zero, klRho]; norm_num
  have hmin0 : ∃ xm : EuclideanSpace ℝ (Fin 2),
      IsMinOn (fun x ↦ pdqnModel klGrad (klHess 0) (klRho 0) klX0 x klY0) Set.univ xm ∧
      max (klObj klX0) (max (pdqnModel klGrad (klHess 0) (klRho 0) klX0 xm klY0) 1) ≤
        (243 / 8 : ℝ) ∧ (0 : ℝ) < 243 / 8 :=
    ⟨klXSeq 1, hx0_eq ▸ hmin_of 0, by simp [klObj, hval0]; norm_num, by norm_num⟩
  refine ⟨hfg, by norm_num, by norm_num, by norm_num,
    by rw [klRho]; norm_num, by rw [klRho]; norm_num,
    klEps_antitone, klEps_pos, klEps_tendsto,
    klEps_antitone, klEps_pos, klEps_tendsto,
    by norm_num, by norm_num, klY0_mem, hx0_eq, rfl, rfl, hmin0, fun j hj ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.1 hj)
  change
    klY0 = klY0 ∧ 1 ≤ (1 : ℕ) ∧
      (∀ ℓ, 1 ≤ ℓ → ℓ ≤ 1 →
        IsPDQNInnerStep klBox2 1 klGrad (klHess k) (klRho k) (klXSeq k) klY0
          (klXInner k ℓ) klY0 ({0} : Finset (Fin 2))) ∧
      (∀ ℓ, 1 ≤ ℓ → ℓ < 1 →
        klEps k < ‖gradXpdqnModel klGrad (klHess k) (klRho k) (klXSeq k) (klXInner k ℓ) klY0‖) ∧
      ‖gradXpdqnModel klGrad (klHess k) (klRho k) (klXSeq k) (klXInner k 1) klY0‖ ≤ klEps k ∧
      klRho (k + 1) = max 2 (min (2 * klRho k) 4) ∧
      klXSeq (k + 1) = klXInner k 1 ∧ klY0 = klY0 ∧
      (∃ xminCheck,
        IsMinOn (fun x ↦ pdqnModel klGrad (klHess (k + 1)) (klRho (k + 1))
          (klXSeq (k + 1)) x klY0) Set.univ xminCheck ∧
        (false = true ↔
          (243 / 8 : ℝ) < pdqnModel klGrad (klHess (k + 1)) (klRho (k + 1))
            (klXSeq (k + 1)) xminCheck klY0 ∨
          (1 / 2 : ℝ) * ‖klXSeq k - klY0‖ + klEps (k + 1) < ‖klXSeq (k + 1) - klY0‖)) ∧
      klY0 = (if false then klY0 else klY0) ∧
      (∃ xminUpd,
        IsMinOn (fun x ↦ pdqnModel klGrad (klHess (k + 1)) (klRho (k + 1))
          (klXSeq (k + 1)) x klY0) Set.univ xminUpd ∧
        (243 / 8 : ℝ) = max (243 / 8 : ℝ) (max (klObj (klXSeq (k + 1)))
          (pdqnModel klGrad (klHess (k + 1)) (klRho (k + 1))
            (klXSeq (k + 1)) xminUpd klY0)))
  have hk_pos : 0 < klRho k := by rw [klRho]; split_ifs <;> norm_num
  have hinner_step : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ 1 →
      IsPDQNInnerStep klBox2 1 klGrad (klHess k) (klRho k) (klXSeq k) klY0
        (klXInner k ℓ) klY0 ({0} : Finset (Fin 2)) := by
    intro ℓ hℓ1 hℓ2
    obtain rfl : ℓ = 1 := le_antisymm hℓ2 hℓ1
    rw [isPDQNInnerStep_def]
    have hx_eq : klXInner k 1 = klXSeq (k + 1) := by
      rw [klXInner, ite_eq_right_iff.mpr (by omega)]
    have hgrad0 := klExec_gradX k
    have hsort : IsSortingPerm
        (-symTransform klBox2 (-gradXpdqnModel klGrad (klHess k) (klRho k) (klXSeq k)
          (klXInner k 1) klY0)) (Equiv.refl (Fin 2)) := by
      rw [hx_eq, hgrad0, neg_zero, isSortingPerm_def]
      intro a b _
      rw [symTransform_def]
      split_ifs <;> simp [absVec_apply]
    have hsupp_y0 : supportSet klY0 = {0} := by
      ext i; rw [mem_supportSet_iff, Finset.mem_singleton, klY0]; fin_cases i <;> simp
    have hL_eq :
        ({0} : Finset (Fin 2)) = supportSet klY0 ∪ permSegment (Equiv.refl (Fin 2)) 3 2 := by
      rw [permSegment_def, ite_eq_right_iff.mpr (by omega), Finset.union_empty, hsupp_y0]
    refine ⟨fun x ↦ hx_eq ▸ hmin_of k (Set.mem_univ x),
      ⟨Equiv.refl (Fin 2), hsort, 3, by omega, by omega, hL_eq, by simp⟩,
      klY0_mem, by rw [hsupp_y0], fun y hy hsub ↦ ?_⟩
    have hy1 : y 1 = 0 := by
      by_contra hne
      have hmem := hsub (mem_supportSet_iff.2 hne)
      simp at hmem
    have hy0_le : y 0 ≤ 1 := (hy.1 0).2
    have hsq : ‖klXInner k 1 - klY0‖ ^ 2 ≤ ‖klXInner k 1 - y‖ ^ 2 := by
      rw [hx_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_two, Fin.sum_univ_two]
      have hx0 : klXSeq (k + 1) 0 = 1 + klDSeq (k + 1) := by simp [klXSeq]
      have hx1 : klXSeq (k + 1) 1 = 0 := by simp [klXSeq]
      have hy0_0 : klY0 0 = 1 := by simp [klY0]
      have hy0_1 : klY0 1 = 0 := by simp [klY0]
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, hx0, hx1, hy0_0, hy0_1, hy1, sub_zero]
      have hd_nn := (klDSeq_bounds (k + 1)).1
      nlinarith [sq_nonneg (1 - y 0)]
    rw [pdqnModel_def, pdqnModel_def]
    linarith [mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) * klRho k)]
  have hstop : ‖gradXpdqnModel klGrad (klHess k) (klRho k) (klXSeq k) (klXInner k 1) klY0‖ ≤
      klEps k := by
    rw [klXInner, ite_eq_right_iff.mpr (by omega), klExec_gradX k, norm_zero]
    exact (klEps_pos k).le
  have hx_eq : klXSeq (k + 1) = klXInner k 1 := by
    rw [klXInner, ite_eq_right_iff.mpr (by omega)]
  have hnext_le :
      pdqnModel klGrad (klHess (k + 1)) (klRho (k + 1)) (klXSeq (k + 1)) (klXSeq (k + 2)) klY0 ≤
        243 / 8 := by
    rw [klExec_model_val (k + 1), show klRho (k + 1) = 4 from by rw [klRho]; simp,
      klDSeq_succ, show klRho (k + 1) = 4 from by rw [klRho]; simp]
    have hd1 : klDSeq (k + 1) ≤ 9 / 4 := by
      have hpow : klDSeq (k + 1) ≤ 9 * (1 / 4 : ℝ) ^ (k + 1) := (klDSeq_bounds (k + 1)).2.1
      have hle : (1 / 4 : ℝ) ^ (k + 1) ≤ 1 / 4 := by
        simpa using pow_le_pow_of_le_one (by norm_num) (by norm_num : (1 / 4 : ℝ) ≤ 1)
          (by omega : 1 ≤ k + 1)
      nlinarith
    have hd1_nn := (klDSeq_bounds (k + 1)).1
    nlinarith [sq_nonneg (klDSeq (k + 1))]
  have hgap : ‖klXSeq (k + 1) - klY0‖ ≤ (1 / 2 : ℝ) * ‖klXSeq k - klY0‖ + klEps (k + 1) := by
    have hnorm_gap : ∀ m, ‖klXSeq m - klY0‖ = klDSeq m := fun m ↦ by
      rw [klXSeq, klY0, add_smul, one_smul, add_sub_cancel_left, klNorm_smul_single,
        abs_of_nonneg (klDSeq_bounds m).1]
    rw [hnorm_gap (k + 1), hnorm_gap k, klDSeq_succ, klRho]
    have heta : 0 < klEps (k + 1) := klEps_pos (k + 1)
    have hd_nn := (klDSeq_bounds k).1
    split_ifs <;> linarith
  have hrho_step : klRho (k + 1) = max 2 (min (2 * klRho k) 4) := by
    rw [klRho, klRho, ite_eq_right_iff.mpr (by omega)]
    split_ifs <;> norm_num
  refine ⟨rfl, le_rfl, hinner_step, fun _ h1 h2 ↦ absurd h2 (by omega), hstop,
    hrho_step, hx_eq, rfl, ⟨klXSeq (k + 2), hmin_of (k + 1), ?_⟩, rfl,
    ⟨klXSeq (k + 2), hmin_of (k + 1), ?_⟩⟩
  · exact ⟨fun h ↦ absurd h Bool.false_ne_true,
      fun h ↦ h.elim (fun h1 ↦ by linarith) (fun h2 ↦ by linarith)⟩
  · rw [klObj]; symm; exact max_eq_left (max_le (by norm_num) hnext_le)

/-- Joint non-vacuity witness for `thm_global_KL_bdd`: on `C = [-1, 1]^2` (`n = 2`, `s = 1`) with
`f = 0`, `H = I`, `x0 = (10, 0)`, and `y0 = (1, 0)`, Assumptions 1-3, `IsPDQNExecution`,
`Summable ε`, `(i)` compactness, `(ii)` `(e.sdc)` and `(e.rrb)`, and `(iii)` agreement all hold
simultaneously, and the sequence converges to `x^* = (1, 0) ≠ 0`. -/
theorem thm_global_KL_bdd_nonvacuity :
    ∃ (C : Set (EuclideanSpace ℝ (Fin 2))) (s : ℕ)
      (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (r cHat ρmin ρmax τ γ ζ c lamMin lamMax : ℝ) (ε η : ℕ → ℝ)
      (H : ℕ → (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)))
      (ρ : ℕ → ℝ) (x0 y0 : EuclideanSpace ℝ (Fin 2))
      (xSeq ySeq : ℕ → EuclideanSpace ℝ (Fin 2))
      (xInner yInner : ℕ → ℕ → EuclideanSpace ℝ (Fin 2))
      (LInner : ℕ → ℕ → Finset (Fin 2)) (termStep : ℕ → ℕ)
      (y0Inner : ℕ → EuclideanSpace ℝ (Fin 2)) (restartFlag : ℕ → Bool)
      (upsilon : ℕ → ℝ),
      0 < s ∧ s < 2 ∧ IsType1Symmetric C ∧ IsType2Symmetric C ∧ (interior C).Nonempty ∧
      AssumptionHessian H lamMin lamMax ∧
      AssumptionGradGrowth C g γ ζ c lamMin lamMax ρmin ∧
      AssumptionPenalty ρ ρmin ρmax lamMin lamMax γ ζ c ∧
      IsPDQNExecution C s f g r cHat ρmin ρmax τ ε η H ρ x0 y0 xSeq ySeq xInner yInner
        LInner termStep y0Inner restartFlag upsilon ∧
      Summable ε ∧
      (∃ K : Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)),
        IsCompact K ∧ ∀ j : ℕ, (xSeq j, ySeq j) ∈ K) ∧
      (∃ δ > 0, ∃ κ ≥ 0,
        (∀ j ≥ 1,
          pdqnModel g (H (j - 1)) (ρ (j - 1)) (xSeq (j - 1)) (xSeq j) (ySeq j) -
            pdqnModel g (H j) (ρ j) (xSeq j) (xSeq (j + 1)) (ySeq (j + 1)) ≥
            δ * ‖xSeq (j + 1) - xSeq j‖ ^ 2) ∧
        (∀ j ≥ 1,
          gradNormpdqnModel g (H (j - 1)) (ρ (j - 1)) (xSeq (j - 1)) (xSeq j) (ySeq j) ≤
            κ * ‖xSeq j - xSeq (j - 1)‖ + ε (j - 1))) ∧
      Tendsto (fun j ↦ ‖xSeq j - ySeq j‖) atTop (𝓝 0) ∧
      x0 ≠ y0 ∧ y0 ≠ 0 ∧ Tendsto xSeq atTop (𝓝 y0) := by
  have hint : (interior klBox2).Nonempty := by
    refine ⟨0, mem_interior.2 ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, fun x hx i ↦ ?_,
      Metric.isOpen_ball, Metric.mem_ball_self zero_lt_one⟩⟩
    rw [Metric.mem_ball, dist_zero_right] at hx
    exact abs_le.1 (by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le x i).trans hx.le)
  have hK : ∃ K : Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)),
      IsCompact K ∧ ∀ j : ℕ, (klXSeq j, klY0) ∈ K := by
    refine ⟨Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 10 ×ˢ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      (isCompact_closedBall _ _).prod (isCompact_closedBall _ _), fun j ↦ ⟨?_, ?_⟩⟩
    · rw [Metric.mem_closedBall, dist_zero_right, klXSeq, klNorm_smul_single]
      have hb := (klDSeq_bounds j).1; have hb2 := (klDSeq_bounds j).2.2
      rw [abs_of_nonneg (by linarith)]; linarith
    · rw [Metric.mem_closedBall, dist_zero_right, klY0, klSingle_norm]
  have hagree_norm : ∀ j : ℕ, ‖klXSeq j - klY0‖ = klDSeq j := fun j ↦ by
    rw [klXSeq, klY0, add_smul, one_smul, add_sub_cancel_left, klNorm_smul_single,
      abs_of_nonneg (klDSeq_bounds j).1]
  have hagree_lim : Tendsto (fun j ↦ ‖klXSeq j - klY0‖) atTop (𝓝 0) := by
    have hrhs : Tendsto (fun j : ℕ ↦ 9 * (1 / 4 : ℝ) ^ j) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
        (by norm_num : (1 / 4 : ℝ) < 1)).const_mul 9
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs
      (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
    rw [hagree_norm j]; exact (klDSeq_bounds j).2.1
  have hkl :
      ∃ δ > 0, ∃ κ ≥ 0,
        (∀ j ≥ 1,
          pdqnModel klGrad (klHess (j - 1)) (klRho (j - 1)) (klXSeq (j - 1)) (klXSeq j) klY0 -
            pdqnModel klGrad (klHess j) (klRho j) (klXSeq j) (klXSeq (j + 1)) klY0 ≥
            δ * ‖klXSeq (j + 1) - klXSeq j‖ ^ 2) ∧
        (∀ j ≥ 1,
          gradNormpdqnModel klGrad (klHess (j - 1)) (klRho (j - 1))
            (klXSeq (j - 1)) (klXSeq j) klY0 ≤
            κ * ‖klXSeq j - klXSeq (j - 1)‖ + klEps (j - 1)) := by
    refine ⟨1, zero_lt_one, 1, zero_le_one, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.1 hj)
      simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
      rw [klExec_model_val k, klExec_model_val (k + 1)]
      have hrho_next : klRho (k + 1) = 4 := by rw [klRho]; simp
      have hd_next : klDSeq (k + 2) = klDSeq (k + 1) / 5 := by
        rw [klDSeq_succ, hrho_next]; ring
      have hstep_sq : ‖klXSeq (k + 2) - klXSeq (k + 1)‖ ^ 2 =
          (16 / 25 : ℝ) * klDSeq (k + 1) ^ 2 := by
        have hdiff : klXSeq (k + 2) - klXSeq (k + 1) =
            (-(4 / 5 : ℝ) * klDSeq (k + 1)) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
          rw [klXSeq, klXSeq, ← sub_smul, hd_next]; congr 1; ring
        rw [hdiff, klNorm_smul_single, sq_abs]; ring
      rw [hrho_next, hd_next, hstep_sq, klRho]
      have hd_sq_nn : 0 ≤ klDSeq (k + 1) ^ 2 := sq_nonneg _
      split_ifs <;> nlinarith
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.1 hj)
      simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
      rw [gradNormpdqnModel_def, klExec_gradX k, gradYpdqnModel_def]
      have hnormL2 :
          ‖WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin 2)), klRho k • (klY0 - klXSeq (k + 1)))‖ =
            klRho k * klDSeq (k + 1) := by
        have hρ_nn : 0 ≤ klRho k := by rw [klRho]; split_ifs <;> norm_num
        rw [WithLp.norm_toLp_snd 2 (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)),
          norm_smul, Real.norm_of_nonneg hρ_nn, norm_sub_rev, hagree_norm (k + 1)]
      have hstep_eq : ‖klXSeq (k + 1) - klXSeq k‖ = klRho k * klDSeq (k + 1) := by
        have hdiff : klXSeq (k + 1) - klXSeq k =
            (-(klRho k) * klDSeq (k + 1)) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
          have hk_ne : 1 + klRho k ≠ 0 := by rw [klRho]; split_ifs <;> norm_num
          rw [klXSeq, klXSeq, ← sub_smul, klDSeq_succ]; congr 1; field_simp [hk_ne]; ring
        have hρ_nn : 0 ≤ klRho k := by rw [klRho]; split_ifs <;> norm_num
        have hd_nn := (klDSeq_bounds (k + 1)).1
        rw [hdiff, klNorm_smul_single, abs_of_nonpos (by nlinarith)]; ring
      rw [hnormL2, hstep_eq]
      linarith [klEps_pos k]
  have hne_x0y0 : klX0 ≠ klY0 := by
    intro h
    have h0 := congr_fun (congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ (z : Fin 2 → ℝ)) h) 0
    simp [klX0, klY0] at h0
  have hne_y0 : klY0 ≠ 0 := by
    intro h
    have h0 := congr_fun (congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ (z : Fin 2 → ℝ)) h) 0
    simp [klY0] at h0
  have hx_tend : Tendsto klXSeq atTop (𝓝 klY0) :=
    tendsto_iff_norm_sub_tendsto_zero.2 hagree_lim
  exact ⟨klBox2, 1, klObj, klGrad, 2, 1, 2, 4, 1 / 2, 1, Real.sqrt 2, 10, 1, 1,
    klEps, klEps, klHess, klRho, klX0, klY0, klXSeq, (fun _ ↦ klY0), klXInner, (fun _ _ ↦ klY0),
    (fun _ _ ↦ {0}), (fun _ ↦ 1), (fun _ ↦ klY0), (fun _ ↦ false), (fun _ ↦ 243 / 8),
    by norm_num, by norm_num, klType2.1, klType2, hint, klAssumptionHessian,
    klAssumptionGradGrowth, klAssumptionPenalty, klExec, klEps_summable, hK, hkl,
    hagree_lim, hne_x0y0, hne_y0, hx_tend⟩

end NonVacuity

end Papers.arxiv_2601_12383
