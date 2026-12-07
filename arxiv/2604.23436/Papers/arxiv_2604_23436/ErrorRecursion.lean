module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoxuan Wang, Xinchen Du, Sen Na,
   "Inference of Online Newton Methods with Nesterov's Accelerated Sketching", arXiv:2604.23436
   (v2), https://arxiv.org/abs/2604.23436. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticApproximation.MartingaleDifference
public import Papers.arxiv_2604_23436.ParameterConvergence

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.ConditionalExpectation
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Iterate Error Recursion and Conditional $q$-th Moment Noise Bounds (Lemmas B.3 and B.4)

This module formalizes Appendix B.4 and B.5 (`\label{lem:error_recursion}`, `\label{lem:B1}`,
`appendix.tex:763–786, 853–858, 923–961`) of Wang–Du–Na (`arXiv:2604.23436v2`), proved under
standard Lean axioms:

1. **Lemma B.3 (`\label{lem:error_recursion}`)**:
   martingale-difference noise `newtonNoise` ($\boldsymbol{\theta}_t$), higher-order remainder
   `newtonRemainder` ($\boldsymbol{\delta}_t$), linear iterate error decomposition
   `iterate_sub_eq_linear_recursion` (`\eqref{equ:xt_recursion}`), simplified noise identity
   `newtonNoise_eq_simplified` (`appendix.tex:1887`), martingale-difference property
   `isMartingaleDifference_newtonNoise`, and deterministic quadratic/bilinear remainder bound
   `norm_newtonRemainder_le` (`\eqref{equ:delta_bound}`).
2. **Lemma B.4 (`\label{lem:B1}`)**:
   inductive $L^q$ iterate integrability `integrable_norm_iterate_sub_rpow` and conditional $q$-th
   moment noise bound `condExp_norm_newtonNoise_rpow_le`.

## Source correspondence

- Appendix B.3–B.4 (`appendix.tex`, lines 763–786, 923–945):
  `newtonNoise`, `newtonRemainder`, `iterate_sub_eq_linear_recursion`, `newtonNoise_eq_simplified`,
  `isMartingaleDifference_newtonNoise`, `norm_newtonRemainder_le`.
- Appendix B.3 & B.5 (`appendix.tex`, lines 853–858, 947–961):
  `integrable_norm_iterate_sub_rpow`, `condExp_norm_newtonNoise_rpow_le`.

## Formalization notes

None.
-/

@[expose] public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory
open scoped InnerProductSpace Matrix.Norms.L2Operator MatrixOrder Topology

namespace Papers.arxiv_2604_23436

section Helpers

variable {d s τ : ℕ}

private lemma mul_toEuclideanLin_eq (A C : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    (A * C).toEuclideanLin v = A.toEuclideanLin (C.toEuclideanLin v) := by
  apply WithLp.ofLp_injective 2; change (A * C) *ᵥ v.ofLp = A *ᵥ (C *ᵥ v.ofLp); rw [mulVec_mulVec]

private lemma one_toEuclideanLin_eq (v : EuclideanSpace ℝ (Fin d)) :
    (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin v = v := by simp

private lemma norm_toEuclideanLin_le (A : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : ‖A.toEuclideanLin v‖ ≤ ‖A‖ * ‖v‖ := A.l2_opNorm_mulVec v

private noncomputable def matVecCLM :
    Matrix (Fin d) (Fin d) ℝ →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M.toEuclideanLin.toContinuousLinearMap,
      map_add' := fun _ _ ↦ by ext v i; simp, map_smul' := fun _ _ ↦ by ext v i; simp }

private lemma matVecCLM_apply (M : Matrix (Fin d) (Fin d) ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    matVecCLM M v = M.toEuclideanLin v := rfl

private lemma measurable_matrix_inv_fin :
    Measurable (Inv.inv : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ) := by
  rw [show (Inv.inv : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ) =
      fun M ↦ M.det⁻¹ • M.adjugate by ext M i j; simp [Matrix.inv_def, Ring.inverse_eq_inv']]
  have hadj : Continuous (Matrix.adjugate : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ by
      simp only [Matrix.adjugate_apply]
      refine Continuous.matrix_det (continuous_pi fun r ↦ continuous_pi fun c ↦ ?_)
      by_cases h : r = j
      · subst h; simp only [Matrix.updateRow_self]; exact continuous_const
      · simp only [Matrix.updateRow_ne h]; fun_prop
  exact (measurable_inv.comp continuous_id.matrix_det.measurable).smul hadj.measurable

private lemma onlineNewtonDir_eq_neg_mul {μ_S : Measure (Matrix (Fin d) (Fin s) ℝ)}
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : IsUnit B)
    (g : EuclideanSpace ℝ (Fin d)) (S_tuple : Fin τ → Matrix (Fin d) (Fin s) ℝ) :
    onlineNewtonDir μ_S τ B g S_tuple =
      -(((1 - sketchMarginalOpOfTuple μ_S τ B S_tuple) * B⁻¹).toEuclideanLin g) := by
  have hna := naSketch_eq_neg_one_sub_sketchMarginalOp_mulVec hB g.ofLp (sketchParamAlpha μ_S B)
    (sketchParamBeta μ_S B) (sketchParamGamma μ_S B)
    (fun j ↦ if h : j < τ then S_tuple ⟨j, h⟩ else 0) τ
  rw [show (fun j ↦ sketchProj B (if h : j < τ then S_tuple ⟨j, h⟩ else 0)) =
      (fun j ↦ if h : j < τ then sketchProj B (S_tuple ⟨j, h⟩) else 0) by
    ext j; split_ifs <;> simp] at hna
  rw [mul_toEuclideanLin_eq]; exact WithLp.ofLp_injective 2 hna

private lemma norm_onlineNewtonDir_le {μ_S : Measure (Matrix (Fin d) (Fin s) ℝ)}
    [IsProbabilityMeasure μ_S] {B : Matrix (Fin d) (Fin d) ℝ} {γ_H γ_S : ℝ}
    (hγH : 0 < γ_H) (hγS : 0 < γ_S) (hB_symm : B.IsSymm) (hB_lo : γ_H • 1 ≤ B)
    (hZ_lo : γ_S • 1 ≤ expectedSketchProj μ_S B id)
    (g : EuclideanSpace ℝ (Fin d)) (S_tuple : Fin τ → Matrix (Fin d) (Fin s) ℝ) :
    ‖onlineNewtonDir μ_S τ B g S_tuple‖ ≤ ((1 + sketchOpBound γ_S τ) / γ_H) * ‖g‖ := by
  rw [onlineNewtonDir_eq_neg_mul (posDef_of_smul_one_le hγH hB_lo).isUnit g S_tuple, norm_neg]
  have h1K : ‖(1 : Matrix (Fin d) (Fin d) ℝ) - sketchMarginalOpOfTuple μ_S τ B S_tuple‖ ≤
      1 + sketchOpBound γ_S τ :=
    (norm_sub_le _ _).trans <| add_le_add Matrix.l2_opNorm_one_le <|
      (norm_sketchMarginalOpOfTuple_le hB_symm hγS hZ_lo τ S_tuple).trans_eq
        (sketchOpBound_def γ_S τ).symm
  refine (norm_toEuclideanLin_le _ g).trans <| mul_le_mul_of_nonneg_right ?_ (norm_nonneg g)
  exact (norm_mul_le _ _).trans <| (mul_le_mul h1K (norm_inv_le_of_smul_one_le hγH hB_lo)
    (norm_nonneg _) (by linarith [sketchOpBound_nonneg γ_S τ])).trans_eq (by ring)

private lemma rpow_le_of_le_linear_add {z a b A D q : ℝ} (hz : 0 ≤ z) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : 0 ≤ A) (hD : 0 ≤ D) (hq : 1 ≤ q) (hle : z ≤ A * a + D * b) :
    z ^ q ≤ 2 ^ (q - 1) * A ^ q * a ^ q + 2 ^ (q - 1) * D ^ q * b ^ q := by
  have hc := (convexOn_rpow hq).2 (Set.mem_Ici.mpr (mul_nonneg hA ha))
    (Set.mem_Ici.mpr (mul_nonneg hD hb)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hc
  rw [show (1 / 2 : ℝ) * (A * a) + (1 / 2) * (D * b) = (A * a + D * b) / 2 by ring,
    Real.div_rpow (by positivity) zero_le_two] at hc
  have hm := mul_le_mul_of_nonneg_left hc (Real.rpow_pos_of_pos zero_lt_two q).le
  rw [mul_div_cancel₀ _ (Real.rpow_pos_of_pos zero_lt_two q).ne'] at hm
  refine ((Real.rpow_le_rpow hz hle (by linarith)).trans hm).trans_eq ?_
  rw [show (1 / 2 : ℝ) * (A * a) ^ q + (1 / 2) * (D * b) ^ q =
      (2 : ℝ) ^ (-1 : ℝ) * ((A * a) ^ q + (D * b) ^ q) by rw [Real.rpow_neg_one]; ring,
    ← mul_assoc, ← Real.rpow_add zero_lt_two, sub_eq_add_neg, Real.mul_rpow hA ha,
    Real.mul_rpow hD hb]; ring

private lemma condExp_grad_noise_eq_zero {Ω : Type*} {m0 : MeasurableSpace Ω}
    {P : Measure[m0] Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m0}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {t : ℕ}
    (hgrad_sm : StronglyMeasurable[ℱ t] (fun ω ↦ gradient f (x t ω))) (hg_int : Integrable (g t) P)
    (hgrad_int : Integrable (fun ω ↦ gradient f (x t ω)) P)
    (hg_ce : P[g t | ℱ t] =ᵐ[P] fun ω ↦ gradient f (x t ω)) :
    P[fun ω ↦ g t ω - gradient f (x t ω) | ℱ t] =ᵐ[P] 0 := by
  have hgr := condExp_of_stronglyMeasurable (ℱ.le t) hgrad_sm hgrad_int
  filter_upwards [condExp_sub hg_int hgrad_int (ℱ t), hg_ce] with ω hs hgc
  change P[g t - fun ω' ↦ gradient f (x t ω') | ℱ t] ω = 0
  rw [hs, Pi.sub_apply, hgc, hgr, sub_self]

private lemma measurable_onlineNewtonDir_at {Ω : Type*} {m : MeasurableSpace Ω}
    {μ_S : Measure (Matrix (Fin d) (Fin s) ℝ)} [SFinite μ_S]
    {B0 : Ω → Matrix (Fin d) (Fin d) ℝ} {g0 : Ω → EuclideanSpace ℝ (Fin d)}
    {S0 : Fin τ → Ω → Matrix (Fin d) (Fin s) ℝ}
    (hB : Measurable[m] B0) (hg : Measurable[m] g0) (hS : ∀ j : Fin τ, Measurable[m] (S0 j)) :
    Measurable[m] (fun ω ↦ onlineNewtonDir μ_S τ (B0 ω) (g0 ω) (fun j ↦ S0 j ω)) :=
  (measurable_onlineNewtonDir μ_S τ).comp
    ((hB.prodMk hg).prodMk (@Measurable.of_eval _ _ _ m _ _ hS))

private lemma measurable_one_sub_K_mul_inv {Ω : Type*} {m : MeasurableSpace Ω}
    {μ_S : Measure (Matrix (Fin d) (Fin s) ℝ)} [SFinite μ_S]
    {B0 : Ω → Matrix (Fin d) (Fin d) ℝ} (hB : Measurable[m] B0) :
    Measurable[m] (fun ω ↦ (1 - sketchExpectedMarginalOp μ_S τ (B0 ω)) * (B0 ω)⁻¹) :=
  (continuous_fst.matrix_mul continuous_snd).measurable.comp
    (((continuous_const.sub continuous_id).measurable.comp
      ((measurable_sketchExpectedMarginalOp μ_S τ).comp hB)).prodMk
      (measurable_matrix_inv_fin.comp hB))

private lemma stronglyMeasurable_matVecCLM {Ω : Type*} {m : MeasurableSpace Ω}
    {M0 : Ω → Matrix (Fin d) (Fin d) ℝ} {v0 : Ω → EuclideanSpace ℝ (Fin d)}
    (hM : Measurable[m] M0) (hv : Measurable[m] v0) :
    StronglyMeasurable[m] (fun ω ↦ matVecCLM (M0 ω) (v0 ω)) :=
  (matVecCLM.continuous₂.measurable.comp (hM.prodMk hv)).stronglyMeasurable

end Helpers

/-! ### 1. Lemma B.3 (`lem:error_recursion`): Error Recursion, Martingale Noise, and Remainder -/

section ErrorRecursion

variable {Ω : Type*} {d s τ : ℕ} {μ_S : Measure (Matrix (Fin d) (Fin s) ℝ)}

/-- **Online Newton martingale-difference noise** $\boldsymbol{\theta}_t$ (`\eqref{rec:def:b}`,
`appendix.tex:771`). -/
noncomputable def newtonNoise (μ_S : Measure (Matrix (Fin d) (Fin s) ℝ)) (τ : ℕ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x g : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (B : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ) (S : ℕ → Fin τ → Ω → Matrix (Fin d) (Fin s) ℝ)
    (t : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  -(((1 - sketchExpectedMarginalOp μ_S τ (B t ω)) * (B t ω)⁻¹).toEuclideanLin
      (g t ω - gradient f (x t ω))) +
    (onlineNewtonDir μ_S τ (B t ω) (g t ω) (fun j ↦ S t j ω) -
      (1 - sketchExpectedMarginalOp μ_S τ (B t ω)).toEuclideanLin
        (-((B t ω)⁻¹.toEuclideanLin (g t ω))))

/-- Definitional expansion of `newtonNoise`. -/
theorem newtonNoise_def (μ_S : Measure (Matrix (Fin d) (Fin s) ℝ)) (τ : ℕ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x g : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (B : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ) (S : ℕ → Fin τ → Ω → Matrix (Fin d) (Fin s) ℝ)
    (t : ℕ) (ω : Ω) :
    newtonNoise μ_S τ f x g B S t ω =
      -(((1 - sketchExpectedMarginalOp μ_S τ (B t ω)) * (B t ω)⁻¹).toEuclideanLin
          (g t ω - gradient f (x t ω))) +
        (onlineNewtonDir μ_S τ (B t ω) (g t ω) (fun j ↦ S t j ω) -
          (1 - sketchExpectedMarginalOp μ_S τ (B t ω)).toEuclideanLin
            (-((B t ω)⁻¹.toEuclideanLin (g t ω)))) := rfl

/-- **Online Newton higher-order approximation remainder** $\boldsymbol{\delta}_t$
(`\eqref{rec:def:c}`, `appendix.tex:772`). -/
noncomputable def newtonRemainder (μ_S : Measure (Matrix (Fin d) (Fin s) ℝ)) (τ : ℕ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (H : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (xStar : EuclideanSpace ℝ (Fin d)) (x : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (B : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ) (t : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  (sketchExpectedMarginalOp μ_S τ (B t ω) - sketchExpectedMarginalOp μ_S τ (H xStar)).toEuclideanLin
      (x t ω - xStar) - (1 - sketchExpectedMarginalOp μ_S τ (B t ω)).toEuclideanLin
      ((H xStar)⁻¹.toEuclideanLin (gradient f (x t ω) - (H xStar).toEuclideanLin (x t ω - xStar))) -
    (1 - sketchExpectedMarginalOp μ_S τ (B t ω)).toEuclideanLin
      (((B t ω)⁻¹ - (H xStar)⁻¹).toEuclideanLin (gradient f (x t ω)))

/-- Definitional expansion of `newtonRemainder`. -/
theorem newtonRemainder_def (μ_S : Measure (Matrix (Fin d) (Fin s) ℝ)) (τ : ℕ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (H : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (xStar : EuclideanSpace ℝ (Fin d)) (x : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (B : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ) (t : ℕ) (ω : Ω) :
    newtonRemainder μ_S τ f H xStar x B t ω =
      (sketchExpectedMarginalOp μ_S τ (B t ω) -
          sketchExpectedMarginalOp μ_S τ (H xStar)).toEuclideanLin (x t ω - xStar) -
        (1 - sketchExpectedMarginalOp μ_S τ (B t ω)).toEuclideanLin
          ((H xStar)⁻¹.toEuclideanLin
            (gradient f (x t ω) - (H xStar).toEuclideanLin (x t ω - xStar))) -
        (1 - sketchExpectedMarginalOp μ_S τ (B t ω)).toEuclideanLin
          (((B t ω)⁻¹ - (H xStar)⁻¹).toEuclideanLin (gradient f (x t ω))) := rfl

variable {f : EuclideanSpace ℝ (Fin d) → ℝ}
  {H : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {xStar : EuclideanSpace ℝ (Fin d)}
  {φ : ℕ → ℝ} {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
  {B : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ} {S : ℕ → Fin τ → Ω → Matrix (Fin d) (Fin s) ℝ}

/-- **Lemma B.3 algebraic identity (`\eqref{equ:xt_recursion}`, `appendix.tex:766, 926–935`)**. -/
theorem iterate_sub_eq_linear_recursion (hBstar : IsUnit (H xStar)) {t : ℕ} {ω : Ω}
    (hstep : x (t + 1) ω =
      x t ω + φ t • onlineNewtonDir μ_S τ (B t ω) (g t ω) (fun j ↦ S t j ω)) :
    x (t + 1) ω - xStar =
      (1 - φ t • (1 - sketchExpectedMarginalOp μ_S τ (H xStar))).toEuclideanLin (x t ω - xStar) +
        φ t • newtonNoise μ_S τ f x g B S t ω +
        φ t • newtonRemainder μ_S τ f H xStar x B t ω := by
  set K := sketchExpectedMarginalOp μ_S τ (B t ω)
  set Ks := sketchExpectedMarginalOp μ_S τ (H xStar); set Δ := x t ω - xStar
  set gf := gradient f (x t ω)
  have hBinv : (H xStar)⁻¹.toEuclideanLin ((H xStar).toEuclideanLin Δ) = Δ := by
    rw [← mul_toEuclideanLin_eq, Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hBstar),
      one_toEuclideanLin_eq]
  have hnoise : newtonNoise μ_S τ f x g B S t ω =
      onlineNewtonDir μ_S τ (B t ω) (g t ω) (fun j ↦ S t j ω) +
        (1 - K).toEuclideanLin ((B t ω)⁻¹.toEuclideanLin gf) := by
    simp only [newtonNoise, mul_toEuclideanLin_eq, map_sub, map_neg]; abel
  have hrem : newtonRemainder μ_S τ f H xStar x B t ω =
      (1 - Ks).toEuclideanLin Δ - (1 - K).toEuclideanLin ((B t ω)⁻¹.toEuclideanLin gf) := by
    change (K - Ks).toEuclideanLin Δ - (1 - K).toEuclideanLin
        ((H xStar)⁻¹.toEuclideanLin (gf - (H xStar).toEuclideanLin Δ)) -
        (1 - K).toEuclideanLin (((B t ω)⁻¹ - (H xStar)⁻¹).toEuclideanLin gf) = _
    rw [map_sub (H xStar)⁻¹.toEuclideanLin, hBinv]
    simp only [map_sub, LinearMap.sub_apply, one_toEuclideanLin_eq]; abel
  rw [hstep, hnoise, hrem]
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, one_toEuclideanLin_eq,
    smul_add, smul_sub]
  change x t ω + φ t • onlineNewtonDir μ_S τ (B t ω) (g t ω) (fun j ↦ S t j ω) - xStar = _
  dsimp only [Δ]; abel

/-- **Simplified representation of `newtonNoise`** (`appendix.tex:1887`). -/
theorem newtonNoise_eq_simplified {t : ℕ} {ω : Ω} (hB : IsUnit (B t ω)) :
    newtonNoise μ_S τ f x g B S t ω =
      -(((1 - sketchMarginalOpOfTuple μ_S τ (B t ω) (fun j ↦ S t j ω)) * (B t ω)⁻¹).toEuclideanLin
          (g t ω - gradient f (x t ω))) +
        (((sketchMarginalOpOfTuple μ_S τ (B t ω) (fun j ↦ S t j ω) -
            sketchExpectedMarginalOp μ_S τ (B t ω)) * (B t ω)⁻¹).toEuclideanLin
          (gradient f (x t ω))) := by
  simp only [newtonNoise, onlineNewtonDir_eq_neg_mul hB, mul_toEuclideanLin_eq, map_sub, map_neg,
    LinearMap.sub_apply, one_toEuclideanLin_eq]; abel

private lemma stronglyMeasurable_newtonNoise_at {m0 : MeasurableSpace Ω} {ℱ : Filtration ℕ m0}
    [SFinite μ_S] {t : ℕ} (hgrad_cont : Continuous (gradient f)) (hx : Measurable[ℱ t] (x t))
    (hB : Measurable[ℱ t] (B t)) (hg : StronglyMeasurable[ℱ (t + 1)] (g t))
    (hS : ∀ j : Fin τ, Measurable[ℱ (t + 1)] (S t j)) :
    StronglyMeasurable[ℱ (t + 1)] (newtonNoise μ_S τ f x g B S t) := by
  have hB' := hB.mono (ℱ.mono (Nat.le_succ t)) le_rfl
  have hM' := measurable_one_sub_K_mul_inv (μ_S := μ_S) (τ := τ) hB'
  rw [show newtonNoise μ_S τ f x g B S t = fun ω ↦
      -matVecCLM ((1 - sketchExpectedMarginalOp μ_S τ (B t ω)) * (B t ω)⁻¹)
        (g t ω - gradient f (x t ω)) + (onlineNewtonDir μ_S τ (B t ω) (g t ω) (fun j ↦ S t j ω) -
        (-matVecCLM ((1 - sketchExpectedMarginalOp μ_S τ (B t ω)) * (B t ω)⁻¹) (g t ω))) from
    funext fun ω ↦ by simp only [newtonNoise, matVecCLM_apply, map_neg, ← mul_toEuclideanLin_eq]]
  exact (stronglyMeasurable_matVecCLM hM' (hg.measurable.sub
    (hgrad_cont.measurable.comp (hx.mono (ℱ.mono (Nat.le_succ t)) le_rfl)))).neg.add
    ((measurable_onlineNewtonDir_at (μ_S := μ_S) hB' hg.measurable hS).stronglyMeasurable.sub
      (stronglyMeasurable_matVecCLM hM' hg.measurable).neg)

/-- **Lemma B.3 martingale-difference property (`appendix.tex:768, 937–940`)**:
`(newtonNoise μ_S τ f x g B S, ℱ)` is a martingale difference sequence under `P`. -/
theorem isMartingaleDifference_newtonNoise {m0 : MeasurableSpace Ω} {P : Measure[m0] Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ m0} {γ_H Υ_H Υ_L q_g C_g1 C_g2 γ_S Υ_S q_S : ℝ}
    {H_est : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hf : IsStronglyConvexSmoothObjective f H γ_H Υ_H Υ_L)
    (hGrad : GradNoiseMomentBound P ℱ f xStar x g q_g C_g1 C_g2)
    (hSketch : SketchAssumption P ℱ g H_est B S μ_S γ_S Υ_S q_S)
    (hx_meas : ∀ t, Measurable[ℱ t] (x t)) (hB_meas : ∀ t, Measurable[ℱ t] (B t))
    (hH_meas : ∀ t, Measurable[ℱ (t + 1)] (H_est t)) (hB_symm : ∀ t, ∀ᵐ ω ∂P, (B t ω).IsSymm)
    (hB_lo : ∀ t, ∀ᵐ ω ∂P, γ_H • 1 ≤ B t ω) :
    IsMartingaleDifference (newtonNoise μ_S τ f x g B S) ℱ P := by
  have : IsProbabilityMeasure μ_S := hSketch.1; have hγH := hf.1; have hγS := hSketch.2.1
  set c_z : ℝ := (1 + sketchOpBound γ_S τ) / γ_H
  let M : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ :=
    fun t ω ↦ (1 - sketchExpectedMarginalOp μ_S τ (B t ω)) * (B t ω)⁻¹
  have hM_meas : ∀ t, Measurable[ℱ t] (M t) := fun t ↦ measurable_one_sub_K_mul_inv (hB_meas t)
  have hM_bd : ∀ t, ∀ᵐ ω ∂P, ‖M t ω‖ ≤ c_z := fun t ↦ by
    filter_upwards [hB_symm t, hB_lo t, (hSketch.2.2.2.2.2.2 t).2.2.2.2] with ω hBs hBlo hZl
    exact (norm_mul_le _ _).trans <| (mul_le_mul ((norm_sub_le (1 : Matrix (Fin d) (Fin d) ℝ) _
      ).trans <| add_le_add Matrix.l2_opNorm_one_le <| (norm_sketchExpectedMarginalOp_le hBs hγS
        hZl τ).trans_eq (sketchOpBound_def γ_S τ).symm) (norm_inv_le_of_smul_one_le hγH hBlo)
      (norm_nonneg _) (by linarith [sketchOpBound_nonneg γ_S τ])).trans_eq
      (by dsimp only [c_z]; ring)
  let u : ℕ → Ω → EuclideanSpace ℝ (Fin d) :=
    fun t ω ↦ -matVecCLM (M t ω) (g t ω - gradient f (x t ω))
  let r : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun t ω ↦
    onlineNewtonDir μ_S τ (B t ω) (g t ω) (fun j ↦ S t j ω) -
      (1 - sketchExpectedMarginalOp μ_S τ (B t ω)).toEuclideanLin
        (-((B t ω)⁻¹.toEuclideanLin (g t ω)))
  have hnr : ∀ t, newtonNoise μ_S τ f x g B S t = u t + r t := fun t ↦
    funext fun ω ↦ by simp only [newtonNoise, u, r, M, Pi.add_apply, matVecCLM_apply]
  have hpart : ∀ t, Integrable (u t) P ∧ Integrable (r t) P ∧ P[u t | ℱ t] =ᵐ[P] 0 := fun t ↦ by
    rcases hGrad.2.2.2 t with ⟨hg_int, hg_sm, _, hg_ce, _⟩
    have hgrad_m : Measurable[ℱ t] (fun ω ↦ gradient f (x t ω)) :=
      hf.2.2.2.1.continuous_gradient.measurable.comp (hx_meas t)
    have hgrad_int : Integrable (fun ω ↦ gradient f (x t ω)) P := integrable_condExp.congr hg_ce
    have hdiff_int : Integrable (fun ω ↦ g t ω - gradient f (x t ω)) P := hg_int.sub hgrad_int
    have hM_m0 : Measurable[m0] (M t) := (hM_meas t).mono (ℱ.le t) le_rfl
    have hbil_int : Integrable (fun ω ↦ matVecCLM (M t ω) (g t ω - gradient f (x t ω))) P :=
      (hdiff_int.norm.const_mul c_z).mono' (stronglyMeasurable_matVecCLM hM_m0
        ((hg_sm.measurable.mono (ℱ.le (t + 1)) le_rfl).sub
          (hgrad_m.mono (ℱ.le t) le_rfl))).aestronglyMeasurable
        ((hM_bd t).mono fun ω hMω ↦ by
          rw [matVecCLM_apply]; exact (norm_toEuclideanLin_le (M t ω) _).trans
            (mul_le_mul_of_nonneg_right hMω (norm_nonneg _)))
    have hr_int : Integrable (r t) P := by
      have hz_int : Integrable (fun ω ↦
          onlineNewtonDir μ_S τ (B t ω) (g t ω) (fun j ↦ S t j ω)) P :=
        (hg_int.norm.const_mul c_z).mono' ((measurable_onlineNewtonDir_at (μ_S := μ_S)
          ((hB_meas t).mono (ℱ.mono (Nat.le_succ t)) le_rfl) hg_sm.measurable
          (hSketch.2.2.2.2.2.2 t).2.2.1).mono (ℱ.le (t + 1)) le_rfl).aestronglyMeasurable
          (by filter_upwards [hB_symm t, hB_lo t, (hSketch.2.2.2.2.2.2 t).2.2.2.2] with
                ω hBs hBlo hZl using norm_onlineNewtonDir_le hγH hγS hBs hBlo hZl (g t ω) _)
      have hMg_int : Integrable (fun ω ↦ matVecCLM (M t ω) (g t ω)) P :=
        (hg_int.norm.const_mul c_z).mono' (stronglyMeasurable_matVecCLM hM_m0
          (hg_sm.measurable.mono (ℱ.le (t + 1)) le_rfl)).aestronglyMeasurable
          ((hM_bd t).mono fun ω hMω ↦ by
            rw [matVecCLM_apply]; exact (norm_toEuclideanLin_le (M t ω) (g t ω)).trans
              (mul_le_mul_of_nonneg_right hMω (norm_nonneg _)))
      rw [show r t = (fun ω ↦ onlineNewtonDir μ_S τ (B t ω) (g t ω) (fun j ↦ S t j ω)) -
          fun ω ↦ -matVecCLM (M t ω) (g t ω) from funext fun ω ↦ by
        simp only [r, M, Pi.sub_apply, matVecCLM_apply, map_neg, ← mul_toEuclideanLin_eq]]
      exact hz_int.sub hMg_int.neg
    refine ⟨hbil_int.neg, hr_int, ?_⟩
    filter_upwards [condExp_neg (fun ω ↦ matVecCLM (M t ω) (g t ω - gradient f (x t ω))) (ℱ t),
      condExp_bilin_of_stronglyMeasurable_left matVecCLM (hM_meas t).stronglyMeasurable hbil_int
        hdiff_int,
      condExp_grad_noise_eq_zero hgrad_m.stronglyMeasurable hg_int hgrad_int hg_ce] with ω hn hp hd0
    change P[-(fun ω' ↦ matVecCLM (M t ω') (g t ω' - gradient f (x t ω'))) | ℱ t] ω = 0
    rw [hn, Pi.neg_apply, hp, hd0, Pi.zero_apply, map_zero, neg_zero]
  refine isMartingaleDifference_iff.mpr
    ⟨fun t ↦ stronglyMeasurable_newtonNoise_at hf.2.2.2.1.continuous_gradient (hx_meas t)
       (hB_meas t) (hGrad.2.2.2 t).2.1 (hSketch.2.2.2.2.2.2 t).2.2.1,
     fun t ↦ by rw [hnr t]; exact (hpart t).1.add (hpart t).2.1, fun t ↦ ?_⟩
  rcases hGrad.2.2.2 t with ⟨hg_int, hg_sm, _, _, _⟩; rw [hnr t]
  filter_upwards [condExp_add (hpart t).1 (hpart t).2.1 (ℱ t), (hpart t).2.2,
    condExp_sketchResidual_eq_zero hSketch hγH (hB_meas t) hg_sm.measurable hg_int (hH_meas t)
      (hB_symm t) (hB_lo t)] with ω ha hu hr
  rw [ha, Pi.add_apply, hu, hr, Pi.zero_apply, add_zero]

/-- **Deterministic remainder bound (`\eqref{equ:delta_bound}`, `appendix.tex:778–786`)**. -/
theorem norm_newtonRemainder_le [IsProbabilityMeasure μ_S] {γ_H Υ_H Υ_L γ_S Υ_S : ℝ}
    (hf : IsStronglyConvexSmoothObjective f H γ_H Υ_H Υ_L) (hxStar : gradient f xStar = 0)
    (hγS : 0 < γ_S) (hΥS : 0 < Υ_S)
    (hInt_cond : Integrable (fun M : Matrix (Fin d) (Fin s) ℝ ↦ ‖M‖ * ‖M.pinv‖) μ_S)
    (hΥ_S : (∫ M : Matrix (Fin d) (Fin s) ℝ, ‖M‖ * ‖M.pinv‖ ∂μ_S) ≤ Υ_S)
    (hZstar_lo : γ_S • 1 ≤ expectedSketchProj μ_S (H xStar) id) (τ : ℕ) :
    ∃ C_δ > 0, ∀ (x : ℕ → Ω → EuclideanSpace ℝ (Fin d))
      (B : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ) (t : ℕ) (ω : Ω),
      (B t ω).IsSymm → γ_H • 1 ≤ B t ω → γ_S • 1 ≤ expectedSketchProj μ_S (B t ω) id →
      ‖sketchExpectedMarginalOp μ_S τ (B t ω)‖ ≤ 1 / 2 →
      ‖newtonRemainder μ_S τ f H xStar x B t ω‖ ≤
        C_δ * ‖x t ω - xStar‖ ^ 2 + C_δ * ‖B t ω - H xStar‖ * ‖x t ω - xStar‖ := by
  have hγH := hf.1; have hΥH := hγH.trans hf.2.1; have hΥL := hf.2.2.1
  obtain ⟨C_op, hCop, hop_bd⟩ := norm_sketchExpectedMarginalOp_sub_le hγH hγS hΥS hInt_cond hΥ_S τ
  set C_δ : ℝ := max (3 * Υ_L / (4 * γ_H)) (C_op + 3 * Υ_H / (2 * γ_H ^ 2))
  refine ⟨C_δ, lt_of_lt_of_le (by positivity) (le_max_right _ _),
    fun x B t ω hBs hBlo hZlo hK_le ↦ ?_⟩
  set K := sketchExpectedMarginalOp μ_S τ (B t ω)
  set Ks := sketchExpectedMarginalOp μ_S τ (H xStar); set Bt := B t ω; set Bs := H xStar
  set Δ := x t ω - xStar; set gf := gradient f (x t ω)
  have hBss : Bs.IsSymm := (hf.2.2.2.1.2 xStar).2
  have hBslo : γ_H • 1 ≤ Bs := (hf.2.2.2.2.1 xStar).1
  have h1K : ‖(1 : Matrix (Fin d) (Fin d) ℝ) - K‖ ≤ 3 / 2 := (norm_sub_le _ _).trans <| by
    have h1 : ‖(1 : Matrix (Fin d) (Fin d) ℝ)‖ ≤ 1 := Matrix.l2_opNorm_one_le
    linarith only [hK_le, h1]
  have ht1 : ‖(K - Ks).toEuclideanLin Δ‖ ≤ C_op * ‖Bt - Bs‖ * ‖Δ‖ :=
    (norm_toEuclideanLin_le (K - Ks) Δ).trans <| mul_le_mul_of_nonneg_right
      (hop_bd Bt Bs hBs hBss hBlo hBslo hZlo hZstar_lo) (norm_nonneg _)
  have ht2 : ‖(1 - K).toEuclideanLin (Bs⁻¹.toEuclideanLin (gf - Bs.toEuclideanLin Δ))‖ ≤
      (3 * Υ_L / (4 * γ_H)) * ‖Δ‖ ^ 2 :=
    ((norm_toEuclideanLin_le (1 - K) _).trans <| mul_le_mul h1K
      ((norm_toEuclideanLin_le Bs⁻¹ _).trans <| mul_le_mul (norm_inv_le_of_smul_one_le hγH hBslo)
        (hessian_taylor_remainder hf hxStar (x t ω)) (norm_nonneg _) (by positivity))
      (norm_nonneg _) (by norm_num)).trans_eq (by ring)
  have ht3 : ‖(1 - K).toEuclideanLin ((Bt⁻¹ - Bs⁻¹).toEuclideanLin gf)‖ ≤
      (3 * Υ_H / (2 * γ_H ^ 2)) * ‖Bt - Bs‖ * ‖Δ‖ :=
    ((norm_toEuclideanLin_le (1 - K) _).trans <| mul_le_mul h1K
      ((norm_toEuclideanLin_le (Bt⁻¹ - Bs⁻¹) gf).trans <| mul_le_mul
        (norm_inv_sub_inv_le hγH hBlo hBslo)
        (by simpa only [hxStar, sub_zero] using gradient_lipschitz hf xStar (x t ω))
        (norm_nonneg _) (by positivity)) (norm_nonneg _) (by norm_num)).trans_eq (by ring)
  rw [newtonRemainder]
  have htri := (norm_sub_le ((K - Ks).toEuclideanLin Δ -
      (1 - K).toEuclideanLin (Bs⁻¹.toEuclideanLin (gf - Bs.toEuclideanLin Δ)))
      ((1 - K).toEuclideanLin ((Bt⁻¹ - Bs⁻¹).toEuclideanLin gf))).trans
    (add_le_add (norm_sub_le _ _) le_rfl)
  linarith only [htri, ht1, ht2, ht3,
    mul_le_mul_of_nonneg_right (le_max_left (3 * Υ_L / (4 * γ_H))
      (C_op + 3 * Υ_H / (2 * γ_H ^ 2))) (sq_nonneg ‖Δ‖),
    mul_le_mul_of_nonneg_right (le_max_right (3 * Υ_L / (4 * γ_H))
      (C_op + 3 * Υ_H / (2 * γ_H ^ 2))) (mul_nonneg (norm_nonneg (Bt - Bs)) (norm_nonneg Δ)),
    show (C_op + 3 * Υ_H / (2 * γ_H ^ 2)) * (‖Bt - Bs‖ * ‖Δ‖) =
      C_op * ‖Bt - Bs‖ * ‖Δ‖ + 3 * Υ_H / (2 * γ_H ^ 2) * ‖Bt - Bs‖ * ‖Δ‖ by ring,
    show C_δ * (‖Bt - Bs‖ * ‖Δ‖) = C_δ * ‖Bt - Bs‖ * ‖Δ‖ by ring]

end ErrorRecursion

/-! ### 2. Lemma B.4 (`lem:B1`): Conditional $q$-th Moment Bound for `newtonNoise` -/

section NoiseMomentBound

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {d s τ : ℕ} {P : Measure[m0] Ω}
  {ℱ : Filtration ℕ m0} {μ_S : Measure (Matrix (Fin d) (Fin s) ℝ)}
  {f : EuclideanSpace ℝ (Fin d) → ℝ} {H : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {γ_H Υ_H Υ_L q C_g1 C_g2 γ_S Υ_S q_S : ℝ} {xStar : EuclideanSpace ℝ (Fin d)}
  {B₀ : Matrix (Fin d) (Fin d) ℝ} {φ : ℕ → ℝ} {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
  {H_est B : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ} {S : ℕ → Fin τ → Ω → Matrix (Fin d) (Fin s) ℝ}

/-- **Inductive $q$-th moment integrability of iterates**: for any `q ≥ 1` and stepsize schedule
`φ : ℕ → ℝ`, if `‖x 0 - xStar‖ ^ q` is integrable then `‖x t - xStar‖ ^ q` is integrable for every
`t : ℕ`. -/
theorem integrable_norm_iterate_sub_rpow
    (hf : IsStronglyConvexSmoothObjective f H γ_H Υ_H Υ_L) (hxStar : gradient f xStar = 0)
    (hGrad : GradNoiseMomentBound P ℱ f xStar x g q C_g1 C_g2)
    (hSketch : SketchAssumption P ℱ g H_est B S μ_S γ_S Υ_S q_S)
    (htraj : IsOnlineNewtonTrajectory ℱ μ_S B₀ φ x g H_est B S) (hB₀s : B₀.IsSymm)
    (hB₀ : γ_H • 1 ≤ B₀ ∧ B₀ ≤ Υ_H • 1) (hH_meas : ∀ t, Measurable[ℱ (t + 1)] (H_est t))
    (hH_bd : ∀ t ω, (H_est t ω).IsSymm ∧ γ_H • 1 ≤ H_est t ω ∧ H_est t ω ≤ Υ_H • 1)
    (hInt0 : Integrable (fun ω ↦ ‖x 0 ω - xStar‖ ^ q) P) :
    ∀ t, Integrable (fun ω ↦ ‖x t ω - xStar‖ ^ q) P := by
  have : IsProbabilityMeasure μ_S := hSketch.1
  have hγH := hf.1; have hΥH := hγH.trans hf.2.1; have hγS := hSketch.2.1; have hq := hGrad.1
  have hx_meas := htraj.measurable_iterate (fun i ↦ (hGrad.2.2.2 i).2.1.measurable) hH_meas
    (fun i ↦ (hSketch.2.2.2.2.2.2 i).2.2.1)
  set c_z : ℝ := (1 + sketchOpBound γ_S τ) / γ_H
  have hcz_nn : 0 ≤ c_z := div_nonneg (by linarith [sketchOpBound_nonneg γ_S τ]) hγH.le
  intro t; induction t with
  | zero => exact hInt0
  | succ k ih =>
    set A : ℝ := 1 + |φ k| * c_z * Υ_H; set D : ℝ := |φ k| * c_z
    refine ((ih.const_mul (2 ^ (q - 1) * A ^ q)).add
      ((hGrad.2.2.2 k).2.2.1.const_mul (2 ^ (q - 1) * D ^ q))).mono'
      ((((hx_meas (k + 1)).mono (ℱ.le (k + 1)) le_rfl).sub
        (measurable_const (a := xStar))).norm.pow_const q).aestronglyMeasurable ?_
    filter_upwards [(hSketch.2.2.2.2.2.2 k).2.2.2.2] with ω hZl
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) q)]
    have hb := hessianAvg_bounds hγH hf.2.1.le hB₀s hB₀ (fun i ↦ hH_bd i ω) k
    rw [← htraj.2.1 k ω] at hb
    have hz_bd := norm_onlineNewtonDir_le hγH hγS hb.1 hb.2.1 hZl (g k ω) (fun j ↦ S k j ω)
    have hgrad_bd : ‖gradient f (x k ω)‖ ≤ Υ_H * ‖x k ω - xStar‖ := by
      simpa only [hxStar, sub_zero] using gradient_lipschitz hf xStar (x k ω)
    have hg_bd : ‖g k ω‖ ≤ ‖g k ω - gradient f (x k ω)‖ + Υ_H * ‖x k ω - xStar‖ := by
      have h1 := norm_add_le (g k ω - gradient f (x k ω)) (gradient f (x k ω))
      rw [sub_add_cancel] at h1; linarith only [h1, hgrad_bd]
    refine rpow_le_of_le_linear_add (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
      (by positivity) (by positivity) hq ?_
    rw [show x (k + 1) ω - xStar = (x k ω - xStar) +
        φ k • onlineNewtonDir μ_S τ (B k ω) (g k ω) (fun j ↦ S k j ω) by rw [htraj.2.2 k ω]; abel]
    have hsm : ‖φ k • onlineNewtonDir μ_S τ (B k ω) (g k ω) (fun j ↦ S k j ω)‖ ≤
        |φ k| * (c_z * ‖g k ω‖) := by
      rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left hz_bd (abs_nonneg _)
    have h2 := (norm_add_le (x k ω - xStar)
      (φ k • onlineNewtonDir μ_S τ (B k ω) (g k ω) (fun j ↦ S k j ω))).trans (add_le_add le_rfl hsm)
    have h3 := mul_le_mul_of_nonneg_left hg_bd (mul_nonneg (abs_nonneg (φ k)) hcz_nn)
    dsimp only [A, D, c_z] at h2 h3 ⊢; linarith only [h2, h3]

/-- **Lemma B.4 (`\label{lem:B1}`, `appendix.tex:853–858, 947–961`)**:
for any `q ≥ 1` (in particular `q = 2`, `q = q_g > 2`, and `q = 4`), under Assumptions 3.1–3.4 and
`‖K_t‖ ≤ 1 / 2`, there exist `C_q1, C_q2 > 0` such that `‖newtonNoise ... t‖ ^ q` is integrable and
`P[fun ω ↦ ‖newtonNoise ... t ω‖ ^ q | ℱ t] ≤ᵐ[P] fun ω ↦ C_q1 * ‖x t ω - xStar‖ ^ q + C_q2`. -/
theorem condExp_norm_newtonNoise_rpow_le [IsProbabilityMeasure P]
    (hf : IsStronglyConvexSmoothObjective f H γ_H Υ_H Υ_L) (hxStar : gradient f xStar = 0)
    (hGrad : GradNoiseMomentBound P ℱ f xStar x g q C_g1 C_g2)
    (hSketch : SketchAssumption P ℱ g H_est B S μ_S γ_S Υ_S q_S)
    (hx_meas : ∀ t, Measurable[ℱ t] (x t)) (hB_meas : ∀ t, Measurable[ℱ t] (B t))
    (hB_symm : ∀ t, ∀ᵐ ω ∂P, (B t ω).IsSymm) (hB_lo : ∀ t, ∀ᵐ ω ∂P, γ_H • 1 ≤ B t ω)
    (hK_le : ∀ t, ∀ᵐ ω ∂P, ‖sketchExpectedMarginalOp μ_S τ (B t ω)‖ ≤ 1 / 2)
    (hInt_x : ∀ t, Integrable (fun ω ↦ ‖x t ω - xStar‖ ^ q) P) :
    ∃ C_q1 > 0, ∃ C_q2 > 0, ∀ t,
      Integrable (fun ω ↦ ‖newtonNoise μ_S τ f x g B S t ω‖ ^ q) P ∧
      P[fun ω ↦ ‖newtonNoise μ_S τ f x g B S t ω‖ ^ q | ℱ t] ≤ᵐ[P]
        fun ω ↦ C_q1 * ‖x t ω - xStar‖ ^ q + C_q2 := by
  have : IsProbabilityMeasure μ_S := hSketch.1
  have hγH := hf.1; have hΥH := hγH.trans hf.2.1; have hγS := hSketch.2.1; have hq := hGrad.1
  have hCg1 := hGrad.2.1; have hCg2 := hGrad.2.2.1; have hCK_nn := sketchOpBound_nonneg γ_S τ
  set A : ℝ := (1 + sketchOpBound γ_S τ) / γ_H
  set D : ℝ := ((sketchOpBound γ_S τ + 1 / 2) * Υ_H) / γ_H
  have hA_pos : 0 < A := div_pos (by linarith only [hCK_nn]) hγH
  have hD_pos : 0 < D := div_pos (mul_pos (by linarith only [hCK_nn]) hΥH) hγH
  refine ⟨2 ^ (q - 1) * (A ^ q * C_g1 + D ^ q), by positivity, 2 ^ (q - 1) * A ^ q * C_g2,
    by positivity, fun t ↦ ?_⟩
  rcases hGrad.2.2.2 t with ⟨_, hg_sm, hg_rpow_int, _, hg_mom⟩
  have hnoise_pt : ∀ᵐ ω ∂P, ‖newtonNoise μ_S τ f x g B S t ω‖ ^ q ≤
      2 ^ (q - 1) * A ^ q * ‖g t ω - gradient f (x t ω)‖ ^ q +
        2 ^ (q - 1) * D ^ q * ‖x t ω - xStar‖ ^ q := by
    filter_upwards [hB_symm t, hB_lo t, (hSketch.2.2.2.2.2.2 t).2.2.2.2, hK_le t] with
      ω hBs hBlo hZl hKw
    rw [newtonNoise_eq_simplified (posDef_of_smul_one_le hγH hBlo).isUnit]
    set Kt := sketchMarginalOpOfTuple μ_S τ (B t ω) (fun j ↦ S t j ω)
    set Bt := B t ω; set Δ := x t ω - xStar; set gf := gradient f (x t ω); set η := g t ω - gf
    have hKt : ‖Kt‖ ≤ sketchOpBound γ_S τ :=
      (norm_sketchMarginalOpOfTuple_le hBs hγS hZl τ _).trans_eq (sketchOpBound_def γ_S τ).symm
    have hBinv := norm_inv_le_of_smul_one_le hγH hBlo
    have ht1 : ‖-(((1 - Kt) * Bt⁻¹).toEuclideanLin η)‖ ≤ A * ‖η‖ := by
      rw [norm_neg]
      exact (norm_toEuclideanLin_le ((1 - Kt) * Bt⁻¹) η).trans <| mul_le_mul_of_nonneg_right
        ((norm_mul_le _ _).trans <| (mul_le_mul ((norm_sub_le _ _).trans
          (add_le_add Matrix.l2_opNorm_one_le hKt)) hBinv (norm_nonneg _)
          (by linarith only [hCK_nn])).trans_eq (by dsimp only [A]; ring)) (norm_nonneg _)
    have ht2 : ‖((Kt - sketchExpectedMarginalOp μ_S τ Bt) * Bt⁻¹).toEuclideanLin gf‖ ≤ D * ‖Δ‖ :=
      ((norm_toEuclideanLin_le ((Kt - sketchExpectedMarginalOp μ_S τ Bt) * Bt⁻¹) gf).trans <|
        mul_le_mul ((norm_mul_le _ _).trans <| mul_le_mul
          ((norm_sub_le _ _).trans (add_le_add hKt hKw)) hBinv (norm_nonneg _)
          (by linarith only [hCK_nn]))
          (by simpa only [hxStar, sub_zero] using gradient_lipschitz hf xStar (x t ω))
          (norm_nonneg _) (by positivity)).trans_eq (by dsimp only [D]; ring)
    exact rpow_le_of_le_linear_add (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
      hA_pos.le hD_pos.le hq ((norm_add_le _ _).trans (add_le_add ht1 ht2))
  have hInt1 := hg_rpow_int.const_mul (2 ^ (q - 1) * A ^ q)
  have hInt2 := (hInt_x t).const_mul (2 ^ (q - 1) * D ^ q)
  have hInt_n : Integrable (fun ω ↦ ‖newtonNoise μ_S τ f x g B S t ω‖ ^ q) P :=
    (hInt1.add hInt2).mono' (((stronglyMeasurable_newtonNoise_at hf.2.2.2.1.continuous_gradient
      (hx_meas t) (hB_meas t) hg_sm (hSketch.2.2.2.2.2.2 t).2.2.1).mono
      (ℱ.le (t + 1))).norm.measurable.pow_const q).aestronglyMeasurable
      (hnoise_pt.mono fun ω hω ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) q)]; exact hω)
  refine ⟨hInt_n, ?_⟩
  have hx_sm : StronglyMeasurable[ℱ t] (fun ω ↦ ‖x t ω - xStar‖ ^ q) :=
    (((hx_meas t).stronglyMeasurable.sub stronglyMeasurable_const).norm.measurable.pow_const
      q).stronglyMeasurable
  have hce_x := condExp_of_stronglyMeasurable (ℱ.le t) hx_sm (hInt_x t)
  filter_upwards [condExp_mono (m := ℱ t) hInt_n (hInt1.add hInt2) hnoise_pt,
    condExp_add hInt1 hInt2 (ℱ t),
    condExp_smul (2 ^ (q - 1) * A ^ q) (fun ω ↦ ‖g t ω - gradient f (x t ω)‖ ^ q) (ℱ t),
    condExp_smul (2 ^ (q - 1) * D ^ q) (fun ω ↦ ‖x t ω - xStar‖ ^ q) (ℱ t), hg_mom] with
      ω hm ha hs1 hs2 hgm
  simp only [Pi.add_apply] at ha
  have hs1' : P[fun ω ↦ 2 ^ (q - 1) * A ^ q * ‖g t ω - gradient f (x t ω)‖ ^ q | ℱ t] ω =
      2 ^ (q - 1) * A ^ q * P[fun ω ↦ ‖g t ω - gradient f (x t ω)‖ ^ q | ℱ t] ω := by
    change P[(2 ^ (q - 1) * A ^ q) • fun ω ↦ ‖g t ω - gradient f (x t ω)‖ ^ q | ℱ t] ω = _
    rw [hs1, Pi.smul_apply, smul_eq_mul]
  have hs2' : P[fun ω ↦ 2 ^ (q - 1) * D ^ q * ‖x t ω - xStar‖ ^ q | ℱ t] ω =
      2 ^ (q - 1) * D ^ q * ‖x t ω - xStar‖ ^ q := by
    change P[(2 ^ (q - 1) * D ^ q) • fun ω ↦ ‖x t ω - xStar‖ ^ q | ℱ t] ω = _
    rw [hs2, Pi.smul_apply, hce_x, smul_eq_mul]
  linarith only [hm, ha, hs1', hs2',
    mul_le_mul_of_nonneg_left hgm (by positivity : 0 ≤ 2 ^ (q - 1) * A ^ q)]

end NoiseMomentBound

end Papers.arxiv_2604_23436
