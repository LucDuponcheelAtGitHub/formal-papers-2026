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

public import Papers.arxiv_2604_23436.OnlineNewton
public import Papers.arxiv_2604_23436.SpectralRecursion
public import Papers.arxiv_2604_23436.StepBoundsAndLyapunov

import PaperLib.Probability.StochasticApproximation.RobbinsSiegmund
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Probability.ConditionalExpectation
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Global Almost-Sure Convergence and Second-Moment Boundedness (Theorem 3.8)

This module formalizes Section 3.3, Appendix A.5, and the global $L^2$ iterate boundedness
`\eqref{equ:53}` of Wang–Du–Na (`arXiv:2604.23436v2`), proved under standard Lean axioms:

1. **Spectral contraction under the sketching-step condition**
   (`norm_sketchExpectedMarginalOp_le_of_tau_cond`):
   $\|K_t\| \le \gamma_H / (2 \Upsilon_H)$ whenever
   $\tau (1 - \sqrt{\mu_t / \nu_t})^{\tau - 2} \le \gamma_H / (4 \Upsilon_H)$.
2. **One-step conditional descent (`\eqref{equ:50}`, `\eqref{equ:51}`)**
   (`condExp_objective_gap_le`):
   inductive $L^1$ integrability and conditional supermartingale inequality for $f(x_t) - f^\star$.
3. **Theorem 3.8 (`\label{thm:as_convergence}`)** (`tendsto_iterate_ae_of_onlineNewton`):
   global almost-sure convergence $f(x_t) - f^\star \to 0$ and $x_t \to x^\star$ via the
   Robbins–Siegmund theorem.
4. **Global $L^2$ convergence and uniform boundedness (`\eqref{equ:53}`)**
   (`tendsto_integral_objective_gap_and_l2_bound`):
   $\mathbb{E}[f(x_t) - f^\star] \to 0$ and $\sup_t \mathbb{E}[\|x_t - x^\star\|^2] < \infty$.

## Source correspondence

- Section 3.3 (`main.tex`, lines 401–406) and Appendix A.5 (`appendix.tex`, lines 465–524):
  `norm_sketchExpectedMarginalOp_le_of_tau_cond`, `condExp_objective_gap_le`,
  `tendsto_iterate_ae_of_onlineNewton`.
- Appendix B.3 (`appendix.tex`, lines 820–831, `\eqref{equ:53}`):
  `tendsto_integral_objective_gap_and_l2_bound`.

## Formalization notes

None.
-/

@[expose] public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory
open scoped InnerProductSpace Matrix.Norms.L2Operator MatrixOrder Topology

namespace Papers.arxiv_2604_23436

section GlobalAlmostSureConvergence

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {d s τ : ℕ}
  {P : Measure[m0] Ω} {ℱ : Filtration ℕ m0} {μ_S : Measure (Matrix (Fin d) (Fin s) ℝ)}

private lemma mul_toEuclideanLin_eq (A C : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    (A * C).toEuclideanLin v = A.toEuclideanLin (C.toEuclideanLin v) := by
  apply WithLp.ofLp_injective 2; change (A * C) *ᵥ v.ofLp = A *ᵥ (C *ᵥ v.ofLp); rw [mulVec_mulVec]

private lemma one_toEuclideanLin_eq (v : EuclideanSpace ℝ (Fin d)) :
    (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin v = v := by simp

private lemma norm_toEuclideanLin_le (A : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : ‖A.toEuclideanLin v‖ ≤ ‖A‖ * ‖v‖ := A.l2_opNorm_mulVec v

private lemma norm_le_of_smul_bounds {M : Matrix (Fin d) (Fin d) ℝ} {γ_H Υ_H : ℝ}
    (hγH : 0 < γ_H) (hγΥ : γ_H ≤ Υ_H) (hlo : γ_H • 1 ≤ M) (hhi : M ≤ Υ_H • 1) : ‖M‖ ≤ Υ_H := by
  have hpd := posDef_of_smul_one_le hγH hlo
  have heq : ‖M‖ = hpd.posSemidef.isHermitian.isSymm.maxEigenvalue :=
    hpd.posSemidef.maxEigenvalue_eq_l2_opNorm.symm
  rw [heq]; rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [IsSymm.maxEigenvalue_def, Set.range_eq_empty, Real.sSup_empty]; linarith
  · have _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    refine hpd.posSemidef.isHermitian.isSymm.maxEigenvalue_le_of_forall_le_dotProduct fun c ↦ ?_
    simpa [star_trivial, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, sub_nonneg]
      using (Matrix.le_iff.mp hhi).dotProduct_mulVec_nonneg c

private lemma onlineNewtonDir_eq_neg_mul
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

private lemma norm_onlineNewtonDir_le [IsProbabilityMeasure μ_S]
    {B : Matrix (Fin d) (Fin d) ℝ} {γ_H γ_S : ℝ}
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

private lemma condExp_grad_noise_eq_zero [IsProbabilityMeasure P]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {t : ℕ}
    (hgrad_sm : StronglyMeasurable[ℱ t] (fun ω ↦ gradient f (x t ω))) (hg_int : Integrable (g t) P)
    (hgrad_int : Integrable (fun ω ↦ gradient f (x t ω)) P)
    (hg_ce : P[g t | ℱ t] =ᵐ[P] fun ω ↦ gradient f (x t ω)) :
    P[fun ω ↦ g t ω - gradient f (x t ω) | ℱ t] =ᵐ[P] 0 := by
  have hgr := condExp_of_stronglyMeasurable (ℱ.le t) hgrad_sm hgrad_int
  filter_upwards [condExp_sub hg_int hgrad_int (ℱ t), hg_ce] with ω hs hgc
  change P[g t - fun ω' ↦ gradient f (x t ω') | ℱ t] ω = 0
  rw [hs, Pi.sub_apply, hgc, hgr, sub_self]

private lemma measurable_onlineNewtonDir_at {m : MeasurableSpace Ω} [SFinite μ_S]
    {B0 : Ω → Matrix (Fin d) (Fin d) ℝ} {g0 : Ω → EuclideanSpace ℝ (Fin d)}
    {S0 : Fin τ → Ω → Matrix (Fin d) (Fin s) ℝ}
    (hB : Measurable[m] B0) (hg : Measurable[m] g0) (hS : ∀ j : Fin τ, Measurable[m] (S0 j)) :
    Measurable[m] (fun ω ↦ onlineNewtonDir μ_S τ (B0 ω) (g0 ω) (fun j ↦ S0 j ω)) :=
  (measurable_onlineNewtonDir μ_S τ).comp
    ((hB.prodMk hg).prodMk (@Measurable.of_eval _ _ _ m _ _ hS))

private lemma inv_inner_ge_inv_upper {B : Matrix (Fin d) (Fin d) ℝ} {γ_H Υ_H : ℝ}
    (hγH : 0 < γ_H) (hγΥ : γ_H ≤ Υ_H) (hBlo : γ_H • 1 ≤ B) (hBhi : B ≤ Υ_H • 1)
    (v : EuclideanSpace ℝ (Fin d)) : (1 / Υ_H) * ‖v‖ ^ 2 ≤ ⟪v, B⁻¹.toEuclideanLin v⟫_ℝ := by
  have hΥH : 0 < Υ_H := hγH.trans_le hγΥ; have hBpd := posDef_of_smul_one_le hγH hBlo
  set S := CFC.sqrt B; have hSS : S * S = B := CFC.sqrt_mul_sqrt_self B hBpd.posSemidef.nonneg
  have hSu : IsUnit S.det := (isUnit_iff_isUnit_det S).mp (hBpd.isStrictlyPositive.isUnit_cfcSqrt B)
  have hSs : Sᵀ = S := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian.eq
  have hSn : ‖S‖ ^ 2 ≤ Υ_H := by
    rw [sq, ← l2_opNorm_conjTranspose_mul_self, conjTranspose_eq_transpose_of_trivial, hSs, hSS]
    exact norm_le_of_smul_bounds hγH hγΥ hBlo hBhi
  have hSi : S⁻¹ * S⁻¹ = B⁻¹ := (Matrix.inv_eq_right_inv <| by
    rw [← hSS]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc S S⁻¹ S⁻¹, mul_nonsing_inv S hSu, Matrix.one_mul,
      mul_nonsing_inv S hSu]).symm
  set w := S⁻¹.toEuclideanLin v
  have hSw : S.toEuclideanLin w = v := by
    rw [← mul_toEuclideanLin_eq, mul_nonsing_inv S hSu, one_toEuclideanLin_eq]
  have hw : ‖w‖ ^ 2 = ⟪v, B⁻¹.toEuclideanLin v⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, star_trivial]
    change dotProduct (S⁻¹ *ᵥ v.ofLp) (S⁻¹ *ᵥ v.ofLp) = dotProduct (B⁻¹ *ᵥ v.ofLp) v.ofLp
    rw [dotProduct_mulVec, ← mulVec_transpose, transpose_nonsing_inv, hSs, mulVec_mulVec, hSi,
      dotProduct_comm]
  have hv := (((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr
    (hSw ▸ norm_toEuclideanLin_le S w)).trans_eq (mul_pow _ _ _)).trans
    (mul_le_mul_of_nonneg_right hSn (sq_nonneg _))
  rw [← hw, one_div_mul_eq_div, div_le_iff₀ hΥH]; linarith only [hv]

/-- Spectral contraction bound for `sketchExpectedMarginalOp μ_S τ B` under the paper's `τ`
condition. -/
theorem norm_sketchExpectedMarginalOp_le_of_tau_cond [IsProbabilityMeasure μ_S]
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.IsSymm) {γ_S γ_H Υ_H : ℝ}
    (hγS : 0 < γ_S) (hγH : 0 < γ_H) (hΥH : 0 < Υ_H)
    (hZ_lo : γ_S • 1 ≤ expectedSketchProj μ_S B id) {τ : ℕ} (hτ : 2 ≤ τ)
    (hτ_cond : (τ : ℝ) *
      (1 - Real.sqrt (sketchParamMu μ_S B / sketchParamNu μ_S B)) ^ (τ - 2) ≤ γ_H / (4 * Υ_H)) :
    ‖sketchExpectedMarginalOp μ_S τ B‖ ≤ γ_H / (2 * Υ_H) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [show sketchExpectedMarginalOp μ_S τ B = 0 from Subsingleton.elim _ _, norm_zero]
    positivity
  have _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hb := expectedSketchProj_and_param_bounds hB hγS hZ_lo
  change ‖expectedMarginalOp (paramAlpha (sketchParamMu μ_S B) (sketchParamNu μ_S B))
    (paramBeta (sketchParamMu μ_S B) (sketchParamNu μ_S B))
    (paramGamma (sketchParamMu μ_S B) (sketchParamNu μ_S B))
    (expectedSketchProj μ_S B id) τ‖ ≤ γ_H / (2 * Υ_H)
  rw [sketchParamMu_eq_paramMu (μ_S := μ_S) hB] at hτ_cond ⊢
  linarith only [norm_expectedMarginalOp_le hb.1 hγS hZ_lo hb.2.2.1
    (hb.2.2.2.2.2.2 inferInstance).2.2.1 hτ, mul_le_mul_of_nonneg_left hτ_cond zero_le_two,
    show 2 * (γ_H / (4 * Υ_H)) = γ_H / (2 * Υ_H) by ring]

private noncomputable def shiftFiltration (ℱ : Filtration ℕ m0) (t₀ : ℕ) : Filtration ℕ m0 where
  seq n := ℱ (t₀ + n); mono' _ _ h := ℱ.mono (Nat.add_le_add_left h t₀); le' n := ℱ.le (t₀ + n)

section ConvergenceTheorems

variable {f : EuclideanSpace ℝ (Fin d) → ℝ}
  {H : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {γ_H Υ_H Υ_L C_g1 C_g2 γ_S Υ_S q_S C_φ φ : ℝ}
  {xStar : EuclideanSpace ℝ (Fin d)} {B₀ : Matrix (Fin d) (Fin d) ℝ}
  {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {H_est B : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ}
  {S : ℕ → Fin τ → Ω → Matrix (Fin d) (Fin s) ℝ}

private lemma sq_norm_sub_xStar_le_gap (hf : IsStronglyConvexSmoothObjective f H γ_H Υ_H Υ_L)
    (hxStar : gradient f xStar = 0) (y : EuclideanSpace ℝ (Fin d)) :
    ‖y - xStar‖ ^ 2 ≤ (2 / γ_H) * (f y - f xStar) := by
  have hγH := hf.1
  linarith only [mul_le_mul_of_nonneg_left (objective_gap_and_grad_bounds hf hxStar y).1
    (by positivity : (0 : ℝ) ≤ 2 / γ_H),
    show 2 / γ_H * (γ_H / 2 * ‖y - xStar‖ ^ 2) = ‖y - xStar‖ ^ 2 by field_simp [hγH.ne']]

private lemma integrable_grad_sq_of_gap (hf : IsStronglyConvexSmoothObjective f H γ_H Υ_H Υ_L)
    (hxStar : gradient f xStar = 0) {y : Ω → EuclideanSpace ℝ (Fin d)} (hy : Measurable[m0] y)
    (hInt : Integrable (fun ω ↦ f (y ω) - f xStar) P) :
    Integrable (fun ω ↦ ‖gradient f (y ω)‖ ^ 2) P := by
  have hΥH : 0 < Υ_H := hf.1.trans hf.2.1
  refine (hInt.const_mul (2 * Υ_H)).mono'
    ((hf.2.2.2.1.continuous_gradient.measurable.comp hy).stronglyMeasurable.norm.pow
      2).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have h := mul_le_mul_of_nonneg_left (objective_gap_and_grad_bounds hf hxStar (y ω)).2.2.1
    (by positivity : (0 : ℝ) ≤ 2 * Υ_H)
  rwa [← mul_assoc, mul_one_div_cancel (by positivity : 2 * Υ_H ≠ 0), one_mul] at h

/-- **One-step conditional descent (`\eqref{equ:50}`, `\eqref{equ:51}`) and inductive integrability
of the objective gap (`appendix.tex:465–521`)**. -/
theorem condExp_objective_gap_le [IsProbabilityMeasure P]
    (hf : IsStronglyConvexSmoothObjective f H γ_H Υ_H Υ_L) (hxStar : gradient f xStar = 0)
    (hGrad : GradNoiseMomentBound P ℱ f xStar x g 2 C_g1 C_g2)
    (hSketch : SketchAssumption P ℱ g H_est B S μ_S γ_S Υ_S q_S)
    (htraj : IsOnlineNewtonTrajectory ℱ μ_S B₀ (stepSize C_φ φ) x g H_est B S) (hB₀s : B₀.IsSymm)
    (hB₀ : γ_H • 1 ≤ B₀ ∧ B₀ ≤ Υ_H • 1) (hH_meas : ∀ t, Measurable[ℱ (t + 1)] (H_est t))
    (hH_bd : ∀ t ω, (H_est t ω).IsSymm ∧ γ_H • 1 ≤ H_est t ω ∧ H_est t ω ≤ Υ_H • 1)
    (hCφ : 0 < C_φ) (hφ1 : 1 / 2 < φ) (hInt0 : Integrable (fun ω ↦ f (x 0 ω) - f xStar) P)
    (hτ : 2 ≤ τ) (hτ_cond : ∀ t, ∀ᵐ ω ∂P, (τ : ℝ) *
      (1 - Real.sqrt (sketchParamMu μ_S (B t ω) / sketchParamNu μ_S (B t ω))) ^ (τ - 2) ≤
        γ_H / (4 * Υ_H)) :
    (∀ t, Integrable (fun ω ↦ f (x t ω) - f xStar) P) ∧
    (∀ t, P[fun ω ↦ f (x (t + 1) ω) - f xStar | ℱ t] ≤ᵐ[P] fun ω ↦
      (f (x t ω) - f xStar) - (stepSize C_φ φ t / (2 * Υ_H)) * ‖gradient f (x t ω)‖ ^ 2 +
        (((γ_H ^ 2 + C_g1) * Υ_H * (1 + sketchOpBound γ_S τ) ^ 2) / (2 * γ_H ^ 4)) *
          stepSize C_φ φ t ^ 2 * ‖gradient f (x t ω)‖ ^ 2 +
        (Υ_H * (1 + sketchOpBound γ_S τ) ^ 2 * C_g2 / (2 * γ_H ^ 2)) *
          stepSize C_φ φ t ^ 2) ∧
    ∃ t₀ : ℕ, ∀ t ≥ t₀,
      P[fun ω ↦ f (x (t + 1) ω) - f xStar | ℱ t] ≤ᵐ[P] fun ω ↦
        (f (x t ω) - f xStar) - (stepSize C_φ φ t / (4 * Υ_H)) * ‖gradient f (x t ω)‖ ^ 2 +
          (Υ_H * (1 + sketchOpBound γ_S τ) ^ 2 * C_g2 / (2 * γ_H ^ 2)) *
            stepSize C_φ φ t ^ 2 := by
  have : IsProbabilityMeasure μ_S := hSketch.1
  have hγH := hf.1; have hΥH := hγH.trans hf.2.1; have hγS := hSketch.2.1
  have hCg1 := hGrad.2.1; have hCg2 := hGrad.2.2.1
  have hB_meas := htraj.measurable_hessianAvg hH_meas
  have hx_meas := htraj.measurable_iterate (fun i ↦ (hGrad.2.2.2 i).2.1.measurable) hH_meas
    (fun i ↦ (hSketch.2.2.2.2.2.2 i).2.2.1)
  have hB_bd : ∀ t ω, (B t ω).IsSymm ∧ γ_H • 1 ≤ B t ω ∧ B t ω ≤ Υ_H • 1 := fun t ω ↦ by
    have hb := hessianAvg_bounds hγH hf.2.1.le hB₀s hB₀ (fun i ↦ hH_bd i ω) t
    rw [htraj.2.1 t ω]; exact ⟨hb.1, hb.2.1, hb.2.2.1⟩
  let z : ℕ → Ω → EuclideanSpace ℝ (Fin d) :=
    fun t ω ↦ onlineNewtonDir μ_S τ (B t ω) (g t ω) (fun j ↦ S t j ω)
  have hstep : ∀ t, Integrable (fun ω ↦ f (x t ω) - f xStar) P →
      Integrable (fun ω ↦ f (x (t + 1) ω) - f xStar) P ∧
      P[fun ω ↦ f (x (t + 1) ω) - f xStar | ℱ t] ≤ᵐ[P] fun ω ↦
        (f (x t ω) - f xStar) - (stepSize C_φ φ t / (2 * Υ_H)) * ‖gradient f (x t ω)‖ ^ 2 +
          (((γ_H ^ 2 + C_g1) * Υ_H * (1 + sketchOpBound γ_S τ) ^ 2) / (2 * γ_H ^ 4)) *
            stepSize C_φ φ t ^ 2 * ‖gradient f (x t ω)‖ ^ 2 +
          (Υ_H * (1 + sketchOpBound γ_S τ) ^ 2 * C_g2 / (2 * γ_H ^ 2)) *
            stepSize C_φ φ t ^ 2 := by
    intro t hInt_t; rcases hGrad.2.2.2 t with ⟨hg_int, hg_sm, hg_sq_rpow, hg_ce, hg_mom⟩
    have hg_sq : Integrable (fun ω ↦ ‖g t ω - gradient f (x t ω)‖ ^ 2) P := by
      simpa only [Real.rpow_two] using hg_sq_rpow
    have hgrad_sm : StronglyMeasurable[ℱ t] (fun ω ↦ gradient f (x t ω)) :=
      (hf.2.2.2.1.continuous_gradient.measurable.comp (hx_meas t)).stronglyMeasurable
    have hgrad_sq_int :=
      integrable_grad_sq_of_gap hf hxStar ((hx_meas t).mono (ℱ.le t) le_rfl) hInt_t
    have hgrad_L2 : MemLp (fun ω ↦ gradient f (x t ω)) 2 P :=
      (memLp_two_iff_integrable_sq_norm (hgrad_sm.mono (ℱ.le t)).aestronglyMeasurable).mpr
        hgrad_sq_int
    have hdiff_L2 : MemLp (fun ω ↦ g t ω - gradient f (x t ω)) 2 P :=
      (memLp_two_iff_integrable_sq_norm
        ((hg_sm.mono (ℱ.le (t + 1))).sub (hgrad_sm.mono (ℱ.le t))).aestronglyMeasurable).mpr hg_sq
    have hg_L2 : MemLp (g t) 2 P := by
      rw [show g t = (fun ω ↦ g t ω - gradient f (x t ω)) + fun ω ↦ gradient f (x t ω) by ext; simp]
      exact hdiff_L2.add hgrad_L2
    have hg_norm_sq_int := (memLp_two_iff_integrable_sq_norm hg_L2.aestronglyMeasurable).mp hg_L2
    set c_z : ℝ := (1 + sketchOpBound γ_S τ) / γ_H
    have hcz_nn : 0 ≤ c_z := div_nonneg (by linarith [sketchOpBound_nonneg γ_S τ]) hγH.le
    have hz_meas := measurable_onlineNewtonDir_at (μ_S := μ_S)
      ((hB_meas t).mono (ℱ.mono (Nat.le_succ t)) le_rfl) hg_sm.measurable
      (hSketch.2.2.2.2.2.2 t).2.2.1
    have hz_ae_bd : ∀ᵐ ω ∂P, ‖z t ω‖ ≤ c_z * ‖g t ω‖ :=
      (hSketch.2.2.2.2.2.2 t).2.2.2.2.mono fun ω hZl ↦
        norm_onlineNewtonDir_le hγH hγS (hB_bd t ω).1 (hB_bd t ω).2.1 hZl (g t ω) _
    have hz_sq_int : Integrable (fun ω ↦ ‖z t ω‖ ^ 2) P :=
      (hg_norm_sq_int.const_mul (c_z ^ 2)).mono'
        ((hz_meas.mono (ℱ.le (t + 1)) le_rfl).stronglyMeasurable.norm.pow 2).aestronglyMeasurable
        (hz_ae_bd.mono fun ω hω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _), ← mul_pow]
          exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hcz_nn (norm_nonneg _))).mpr hω)
    have hz_L2 : MemLp (z t) 2 P :=
      (memLp_two_iff_integrable_sq_norm
        (hz_meas.mono (ℱ.le (t + 1)) le_rfl).aestronglyMeasurable).mpr hz_sq_int
    have hinner_int : Integrable (fun ω ↦ ⟪gradient f (x t ω), z t ω⟫_ℝ) P :=
      memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hgrad_L2 hz_L2)
    have hφ_pos := stepSize_pos (φ := φ) hCφ t
    have hdesc : ∀ ω, f (x (t + 1) ω) - f xStar ≤ (f (x t ω) - f xStar) +
        stepSize C_φ φ t * ⟪gradient f (x t ω), z t ω⟫_ℝ +
          (Υ_H / 2) * stepSize C_φ φ t ^ 2 * ‖z t ω‖ ^ 2 := fun ω ↦ by
      have hd := descent_lemma hf (x t ω) (stepSize C_φ φ t • z t ω) xStar
      rw [← htraj.2.2 t ω, inner_smul_right, norm_smul, Real.norm_of_nonneg hφ_pos.le,
        mul_pow] at hd; linarith only [hd]
    have hInt_succ : Integrable (fun ω ↦ f (x (t + 1) ω) - f xStar) P :=
      ((hInt_t.add (hinner_int.const_mul _)).add (hz_sq_int.const_mul _)).mono'
        ((hf.2.2.2.1.continuous.measurable.comp ((hx_meas (t + 1)).mono (ℱ.le (t + 1)) le_rfl)).sub
          (measurable_const (a := f xStar))).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg <| (mul_nonneg (by positivity) (sq_nonneg _)).trans
            (objective_gap_and_grad_bounds hf hxStar (x (t + 1) ω)).1]; exact hdesc ω)
    refine ⟨hInt_succ, ?_⟩
    have hce_inner : P[fun ω ↦ ⟪gradient f (x t ω), z t ω⟫_ℝ | ℱ t] ≤ᵐ[P]
        fun ω ↦ -(1 / (2 * Υ_H)) * ‖gradient f (x t ω)‖ ^ 2 := by
      filter_upwards [condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hgrad_sm hinner_int
          (hz_L2.integrable one_le_two),
        condExp_onlineNewtonDir_eq hGrad hSketch hγH (hB_meas t) (hH_meas t)
          (Eventually.of_forall fun ω ↦ (hB_bd t ω).1)
          (Eventually.of_forall fun ω ↦ (hB_bd t ω).2.1),
        (hSketch.2.2.2.2.2.2 t).2.2.2.2, hτ_cond t] with ω hp hcz hZl hτw
      change P[fun ω ↦ ((innerSL ℝ) (gradient f (x t ω))) (z t ω) | ℱ t] ω ≤ _
      rw [hp, hcz]; set v := gradient f (x t ω); set K := sketchExpectedMarginalOp μ_S τ (B t ω)
      have hK_le :=
        norm_sketchExpectedMarginalOp_le_of_tau_cond (hB_bd t ω).1 hγS hγH hΥH hZl hτ hτw
      have hsplit : ⟪v, -(((1 - K) * (B t ω)⁻¹).toEuclideanLin v)⟫_ℝ =
          -⟪v, (B t ω)⁻¹.toEuclideanLin v⟫_ℝ + ⟪v, (K * (B t ω)⁻¹).toEuclideanLin v⟫_ℝ := by
        rw [Matrix.sub_mul, Matrix.one_mul, map_sub, LinearMap.sub_apply, inner_neg_right,
          inner_sub_right]; ring
      have h2 : ⟪v, (K * (B t ω)⁻¹).toEuclideanLin v⟫_ℝ ≤ (1 / (2 * Υ_H)) * ‖v‖ ^ 2 := calc
        _ ≤ ‖v‖ * ‖(K * (B t ω)⁻¹).toEuclideanLin v‖ := real_inner_le_norm _ _
        _ ≤ ‖v‖ * (((γ_H / (2 * Υ_H)) * (1 / γ_H)) * ‖v‖) := mul_le_mul_of_nonneg_left
            ((norm_toEuclideanLin_le _ v).trans <| mul_le_mul_of_nonneg_right
              ((norm_mul_le _ _).trans <| mul_le_mul hK_le
                (norm_inv_le_of_smul_one_le hγH (hB_bd t ω).2.1) (norm_nonneg _) (by positivity))
              (norm_nonneg v)) (norm_nonneg v)
        _ = (1 / (2 * Υ_H)) * ‖v‖ ^ 2 := by field_simp [hγH.ne', hΥH.ne']
      change ⟪v, -(((1 - K) * (B t ω)⁻¹).toEuclideanLin v)⟫_ℝ ≤ -(1 / (2 * Υ_H)) * ‖v‖ ^ 2
      rw [hsplit]
      linarith only [inv_inner_ge_inv_upper hγH hf.2.1.le (hB_bd t ω).2.1 (hB_bd t ω).2.2 v, h2,
        show -(1 / Υ_H) * ‖v‖ ^ 2 + (1 / (2 * Υ_H)) * ‖v‖ ^ 2 = -(1 / (2 * Υ_H)) * ‖v‖ ^ 2 by
          field_simp [hΥH.ne']; ring]
    have hce_g_sq : P[fun ω ↦ ‖g t ω‖ ^ 2 | ℱ t] ≤ᵐ[P] fun ω ↦
        (1 + C_g1 / γ_H ^ 2) * ‖gradient f (x t ω)‖ ^ 2 + C_g2 := by
      have hcross_int : Integrable (fun ω ↦ 2 * ⟪gradient f (x t ω),
          g t ω - gradient f (x t ω)⟫_ℝ) P :=
        (memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hgrad_L2 hdiff_L2)).const_mul 2
      have hdecomp : (fun ω ↦ ‖g t ω‖ ^ 2) = ((fun ω ↦ ‖gradient f (x t ω)‖ ^ 2) +
          fun ω ↦ 2 * ⟪gradient f (x t ω), g t ω - gradient f (x t ω)⟫_ℝ) +
          fun ω ↦ ‖g t ω - gradient f (x t ω)‖ ^ 2 := by
        ext ω; conv_lhs =>
          rw [show g t ω = gradient f (x t ω) + (g t ω - gradient f (x t ω)) by abel,
            norm_add_sq_real]
        simp only [Pi.add_apply]
      have hce_cross0 : P[fun ω ↦ 2 * ⟪gradient f (x t ω), g t ω - gradient f (x t ω)⟫_ℝ | ℱ t]
          =ᵐ[P] 0 := by
        filter_upwards [condExp_smul (μ := P) (2 : ℝ)
            (fun ω ↦ ⟪gradient f (x t ω), g t ω - gradient f (x t ω)⟫_ℝ) (ℱ t),
          condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hgrad_sm
            (memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hgrad_L2 hdiff_L2))
            (hdiff_L2.integrable one_le_two),
          condExp_grad_noise_eq_zero hgrad_sm hg_int (hgrad_L2.integrable one_le_two) hg_ce] with
            ω hs hb hd0
        change P[(2 : ℝ) • fun ω' ↦ ⟪gradient f (x t ω'),
            g t ω' - gradient f (x t ω')⟫_ℝ | ℱ t] ω = 0
        rw [hs, Pi.smul_apply]
        change (2 : ℝ) • P[fun ω' ↦ (innerSL ℝ (gradient f (x t ω')))
            (g t ω' - gradient f (x t ω')) | ℱ t] ω = 0
        rw [hb, hd0, Pi.zero_apply, map_zero, smul_zero]
      have hce_gr : P[fun ω ↦ ‖gradient f (x t ω)‖ ^ 2 | ℱ t] = fun ω ↦ ‖gradient f (x t ω)‖ ^ 2 :=
        condExp_of_stronglyMeasurable (ℱ.le t) (hgrad_sm.norm.pow 2) hgrad_sq_int
      have hadd := (condExp_add (hgrad_sq_int.add hcross_int) hg_sq (ℱ t)).trans
        ((condExp_add hgrad_sq_int hcross_int (ℱ t)).add EventuallyEq.rfl)
      rw [← hdecomp] at hadd
      filter_upwards [hadd, hce_cross0, (by simpa only [Real.rpow_two] using hg_mom :
        P[fun ω ↦ ‖g t ω - gradient f (x t ω)‖ ^ 2 | ℱ t] ≤ᵐ[P] _)] with ω ha hc hm
      rw [ha, Pi.add_apply, Pi.add_apply, hce_gr, hc, Pi.zero_apply, add_zero]
      have hx_le : ‖x t ω - xStar‖ ^ 2 ≤ (1 / γ_H ^ 2) * ‖gradient f (x t ω)‖ ^ 2 := by
        have h1 := mul_norm_le_norm_gradient_sub hf xStar (x t ω); rw [hxStar, sub_zero] at h1
        have h2 := (sq_le_sq₀ (by positivity) (norm_nonneg _)).mpr h1
        rw [mul_pow] at h2; rwa [one_div_mul_eq_div, le_div_iff₀ (sq_pos_of_pos hγH), mul_comm]
      linarith only [hm, mul_le_mul_of_nonneg_left hx_le hCg1.le,
        show C_g1 * ((1 / γ_H ^ 2) * ‖gradient f (x t ω)‖ ^ 2) =
          (C_g1 / γ_H ^ 2) * ‖gradient f (x t ω)‖ ^ 2 by ring]
    have hce_z_sq : P[fun ω ↦ ‖z t ω‖ ^ 2 | ℱ t] ≤ᵐ[P] fun ω ↦
        c_z ^ 2 * ((1 + C_g1 / γ_H ^ 2) * ‖gradient f (x t ω)‖ ^ 2 + C_g2) := by
      filter_upwards [condExp_mono (m := ℱ t) hz_sq_int (hg_norm_sq_int.const_mul (c_z ^ 2))
          (hz_ae_bd.mono fun ω hω ↦ by
            dsimp only; rw [← mul_pow]
            exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hcz_nn (norm_nonneg _))).mpr hω),
        condExp_smul (c_z ^ 2) (fun ω ↦ ‖g t ω‖ ^ 2) (ℱ t), hce_g_sq] with ω h1 h2 h3
      exact (h1.trans_eq h2).trans (mul_le_mul_of_nonneg_left h3 (sq_nonneg c_z))
    have hce_V : P[fun ω ↦ f (x t ω) - f xStar | ℱ t] = fun ω ↦ f (x t ω) - f xStar :=
      condExp_of_stronglyMeasurable (ℱ.le t)
        ((hf.2.2.2.1.continuous.measurable.comp (hx_meas t)).sub
          (measurable_const (a := f xStar))).stronglyMeasurable hInt_t
    have hadd_all := (condExp_add (hInt_t.add (hinner_int.const_mul (stepSize C_φ φ t)))
      (hz_sq_int.const_mul ((Υ_H / 2) * stepSize C_φ φ t ^ 2)) (ℱ t)).trans
      ((condExp_add hInt_t (hinner_int.const_mul (stepSize C_φ φ t)) (ℱ t)).add EventuallyEq.rfl)
    filter_upwards [condExp_mono (m := ℱ t) hInt_succ
        ((hInt_t.add (hinner_int.const_mul (stepSize C_φ φ t))).add
          (hz_sq_int.const_mul ((Υ_H / 2) * stepSize C_φ φ t ^ 2))) (Eventually.of_forall hdesc),
      hadd_all,
      condExp_smul (stepSize C_φ φ t) (fun ω ↦ ⟪gradient f (x t ω), z t ω⟫_ℝ) (ℱ t),
      condExp_smul ((Υ_H / 2) * stepSize C_φ φ t ^ 2) (fun ω ↦ ‖z t ω‖ ^ 2) (ℱ t),
      hce_inner, hce_z_sq] with ω hma ha hs1 hs2 hi hz2
    rw [hce_V] at ha; simp only [Pi.add_apply] at ha
    have hs1' : P[fun ω ↦ stepSize C_φ φ t * ⟪gradient f (x t ω), z t ω⟫_ℝ | ℱ t] ω =
        stepSize C_φ φ t * P[fun ω ↦ ⟪gradient f (x t ω), z t ω⟫_ℝ | ℱ t] ω := hs1
    have hs2' : P[fun ω ↦ (Υ_H / 2) * stepSize C_φ φ t ^ 2 * ‖z t ω‖ ^ 2 | ℱ t] ω =
        (Υ_H / 2) * stepSize C_φ φ t ^ 2 * P[fun ω ↦ ‖z t ω‖ ^ 2 | ℱ t] ω := hs2
    have halg : (Υ_H / 2) * stepSize C_φ φ t ^ 2 *
          (c_z ^ 2 * ((1 + C_g1 / γ_H ^ 2) * ‖gradient f (x t ω)‖ ^ 2 + C_g2)) =
        (((γ_H ^ 2 + C_g1) * Υ_H * (1 + sketchOpBound γ_S τ) ^ 2) / (2 * γ_H ^ 4)) *
            stepSize C_φ φ t ^ 2 * ‖gradient f (x t ω)‖ ^ 2 +
          (Υ_H * (1 + sketchOpBound γ_S τ) ^ 2 * C_g2 / (2 * γ_H ^ 2)) * stepSize C_φ φ t ^ 2 := by
      dsimp only [c_z]; field_simp [hγH.ne']
    linarith only [hma, ha, hs1', hs2', mul_le_mul_of_nonneg_left hi hφ_pos.le,
      mul_le_mul_of_nonneg_left hz2 (by positivity : 0 ≤ (Υ_H / 2) * stepSize C_φ φ t ^ 2), halg,
      show stepSize C_φ φ t * (-(1 / (2 * Υ_H)) * ‖gradient f (x t ω)‖ ^ 2) =
        -(stepSize C_φ φ t / (2 * Υ_H)) * ‖gradient f (x t ω)‖ ^ 2 by ring]
  have hInt_all : ∀ t, Integrable (fun ω ↦ f (x t ω) - f xStar) P := fun t ↦ by
    induction t with | zero => exact hInt0 | succ k ih => exact (hstep k ih).1
  refine ⟨hInt_all, fun t ↦ (hstep t (hInt_all t)).2, ?_⟩
  set C_rem := ((γ_H ^ 2 + C_g1) * Υ_H * (1 + sketchOpBound γ_S τ) ^ 2) / (2 * γ_H ^ 4)
  have hlim : Tendsto (fun t ↦ C_rem * stepSize C_φ φ t) atTop (𝓝 0) := by
    simpa only [mul_zero] using (stepSize_tendsto_zero (C_φ := C_φ) (by linarith)).const_mul C_rem
  obtain ⟨t₀, ht₀⟩ := (hlim.eventually (gt_mem_nhds
    (by positivity : (0 : ℝ) < 1 / (4 * Υ_H)))).exists_forall_of_atTop
  refine ⟨t₀, fun t ht ↦ (hstep t (hInt_all t)).2.mono fun ω hω ↦ ?_⟩
  have hlt : C_rem * stepSize C_φ φ t ^ 2 ≤ stepSize C_φ φ t / (4 * Υ_H) := by
    have := mul_le_mul_of_nonneg_right (ht₀ t ht).le (stepSize_pos (φ := φ) hCφ t).le
    nlinarith [show stepSize C_φ φ t / (4 * Υ_H) = 1 / (4 * Υ_H) * stepSize C_φ φ t by ring]
  have hmul := mul_le_mul_of_nonneg_right hlt (sq_nonneg ‖gradient f (x t ω)‖)
  dsimp only [C_rem] at hω hmul ⊢
  rw [show stepSize C_φ φ t / (2 * Υ_H) =
      stepSize C_φ φ t / (4 * Υ_H) + stepSize C_φ φ t / (4 * Υ_H) by ring, add_mul] at hω
  linarith only [hω, hmul]

/-- **Theorem 3.8 (`\label{thm:as_convergence}`, `main.tex:401–403`, `appendix.tex:465–524`)**:
almost-sure convergence `f (x t ω) - f xStar → 0` and `x t ω → xStar`. -/
theorem tendsto_iterate_ae_of_onlineNewton [IsProbabilityMeasure P]
    (hf : IsStronglyConvexSmoothObjective f H γ_H Υ_H Υ_L) (hxStar : gradient f xStar = 0)
    (hGrad : GradNoiseMomentBound P ℱ f xStar x g 2 C_g1 C_g2)
    (hSketch : SketchAssumption P ℱ g H_est B S μ_S γ_S Υ_S q_S)
    (htraj : IsOnlineNewtonTrajectory ℱ μ_S B₀ (stepSize C_φ φ) x g H_est B S) (hB₀s : B₀.IsSymm)
    (hB₀ : γ_H • 1 ≤ B₀ ∧ B₀ ≤ Υ_H • 1) (hH_meas : ∀ t, Measurable[ℱ (t + 1)] (H_est t))
    (hH_bd : ∀ t ω, (H_est t ω).IsSymm ∧ γ_H • 1 ≤ H_est t ω ∧ H_est t ω ≤ Υ_H • 1)
    (hCφ : 0 < C_φ) (hφ1 : 1 / 2 < φ) (hφ2 : φ ≤ 1)
    (hInt0 : Integrable (fun ω ↦ f (x 0 ω) - f xStar) P) (hτ : 2 ≤ τ)
    (hτ_cond : ∀ t, ∀ᵐ ω ∂P, (τ : ℝ) *
      (1 - Real.sqrt (sketchParamMu μ_S (B t ω) / sketchParamNu μ_S (B t ω))) ^ (τ - 2) ≤
        γ_H / (4 * Υ_H)) :
    (∀ᵐ ω ∂P, Tendsto (fun t ↦ f (x t ω) - f xStar) atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂P, Tendsto (fun t ↦ x t ω) atTop (𝓝 xStar)) := by
  have : IsProbabilityMeasure μ_S := hSketch.1
  have hγH := hf.1; have hΥH := hγH.trans hf.2.1; have hCg2 := hGrad.2.2.1
  have hx_meas := htraj.measurable_iterate (fun i ↦ (hGrad.2.2.2 i).2.1.measurable) hH_meas
    (fun i ↦ (hSketch.2.2.2.2.2.2 i).2.2.1)
  obtain ⟨hInt_all, _, t₀, ht₀⟩ := condExp_objective_gap_le hf hxStar hGrad hSketch htraj
    hB₀s hB₀ hH_meas hH_bd hCφ hφ1 hInt0 hτ hτ_cond
  let ℱ' := shiftFiltration ℱ t₀; let V : ℕ → Ω → ℝ := fun n ω ↦ f (x (t₀ + n) ω) - f xStar
  let D : ℕ → Ω → ℝ := fun n ω ↦
    (stepSize C_φ φ (t₀ + n) / (4 * Υ_H)) * ‖gradient f (x (t₀ + n) ω)‖ ^ 2
  set C_ξ := Υ_H * (1 + sketchOpBound γ_S τ) ^ 2 * C_g2 / (2 * γ_H ^ 2)
  let ξ : ℕ → Ω → ℝ := fun n _ ↦ C_ξ * stepSize C_φ φ (t₀ + n) ^ 2
  have hASM : IsAlmostSupermartingale V (0 : ℕ → Ω → ℝ) D ξ ℱ' P :=
    isAlmostSupermartingale_iff.mpr
      ⟨fun n ↦ ((hf.2.2.2.1.continuous.measurable.comp (hx_meas (t₀ + n))).sub
          (measurable_const (a := f xStar))).stronglyMeasurable,
        stronglyAdapted_zero ℝ ℱ',
        fun n ↦ stronglyMeasurable_const.mul ((hf.2.2.2.1.continuous_gradient.measurable.comp
          (hx_meas (t₀ + n))).stronglyMeasurable.norm.pow 2),
        fun _ ↦ stronglyMeasurable_const, fun n ↦ hInt_all (t₀ + n),
        fun n ↦ Eventually.of_forall fun ω ↦ (mul_nonneg (by positivity) (sq_nonneg _)).trans
          (objective_gap_and_grad_bounds hf hxStar (x (t₀ + n) ω)).1,
        fun _ ↦ EventuallyLE.rfl,
        fun n ↦ Eventually.of_forall fun _ ↦ by
          simp only [D, Pi.zero_apply]; have := stepSize_pos (φ := φ) hCφ (t₀ + n); positivity,
        fun n ↦ Eventually.of_forall fun _ ↦ by
          simp only [ξ, C_ξ, Pi.zero_apply]; have := sketchOpBound_nonneg γ_S τ; positivity,
        fun n ↦ by simpa only [ℱ', shiftFiltration, V, D, ξ, C_ξ, Pi.zero_apply, add_zero, one_mul,
          Nat.add_assoc] using ht₀ (t₀ + n) (Nat.le_add_right t₀ n)⟩
  obtain ⟨hD_ae, hV_ae⟩ := hASM.ae_summable_and_exists_tendsto
    (Eventually.of_forall fun _ ↦ summable_zero) (Eventually.of_forall fun _ ↦
      (((summable_nat_add_iff t₀).mpr (summable_stepSize_sq hCφ hφ1)).congr
        fun n ↦ by rw [Nat.add_comm]).mul_left C_ξ)
  have hgap_ae : ∀ᵐ ω ∂P, Tendsto (fun t ↦ f (x t ω) - f xStar) atTop (𝓝 0) := by
    filter_upwards [hD_ae, hV_ae] with ω hDω ⟨v, hv0, hv_lim⟩
    have hv_zero : v = 0 := by
      by_contra hv_ne; have hv_pos : 0 < v := lt_of_le_of_ne hv0 (Ne.symm hv_ne)
      obtain ⟨N, hN⟩ :=
        (hv_lim.eventually (lt_mem_nhds (half_lt_self hv_pos))).exists_forall_of_atTop
      have hstep_sum : Summable (fun k ↦ stepSize C_φ φ (t₀ + N + k)) := by
        refine Summable.of_nonneg_of_le (fun _ ↦ (stepSize_pos hCφ _).le) (fun k ↦ ?_)
          ((((summable_nat_add_iff N).mpr hDω).congr fun k ↦ by rw [Nat.add_comm]).mul_left
            (4 * Υ_H / (γ_H * v)))
        have hgrad_lb : γ_H * v ≤ ‖gradient f (x (t₀ + (N + k)) ω)‖ ^ 2 := by
          have h := mul_le_mul_of_nonneg_left ((hN (N + k) (Nat.le_add_right N k)).le.trans
            (objective_gap_and_grad_bounds hf hxStar (x (t₀ + (N + k)) ω)).2.1)
            (by positivity : (0 : ℝ) ≤ 2 * γ_H)
          linarith only [h, show 2 * γ_H * (v / 2) = γ_H * v by ring,
            show 2 * γ_H * (1 / (2 * γ_H) * ‖gradient f (x (t₀ + (N + k)) ω)‖ ^ 2) =
              ‖gradient f (x (t₀ + (N + k)) ω)‖ ^ 2 by field_simp [hγH.ne']]
        dsimp only [D]; rw [Nat.add_assoc]
        have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgrad_lb
          (div_nonneg (stepSize_pos (φ := φ) hCφ (t₀ + (N + k))).le
            (by positivity : (0 : ℝ) ≤ 4 * Υ_H))) (by positivity : (0 : ℝ) ≤ 4 * Υ_H / (γ_H * v))
        linarith only [hmul,
          show 4 * Υ_H / (γ_H * v) * (stepSize C_φ φ (t₀ + (N + k)) / (4 * Υ_H) * (γ_H * v)) =
            stepSize C_φ φ (t₀ + (N + k)) by field_simp [hΥH.ne', hγH.ne', hv_pos.ne']]
      exact not_summable_stepSize hCφ hφ2
        ((summable_nat_add_iff (t₀ + N)).mp (hstep_sum.congr fun k ↦ by rw [Nat.add_comm]))
    subst hv_zero
    exact (tendsto_add_atTop_iff_nat t₀).mp (hv_lim.congr fun n ↦ by simp only [V, Nat.add_comm])
  refine ⟨hgap_ae, hgap_ae.mono fun ω hgap ↦ ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun t ↦ ‖x t ω - xStar‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ sq_nonneg _) (fun t ↦ sq_norm_sub_xStar_le_gap hf hxStar (x t ω))
      (by simpa only [mul_zero] using hgap.const_mul (2 / γ_H))
  simpa only [Real.sqrt_zero] using ((Real.continuous_sqrt.tendsto 0).comp hsq).congr fun t ↦
    Real.sqrt_sq (norm_nonneg _)

/-- **Global $L^2$ convergence and boundedness (`\eqref{equ:53}`, `appendix.tex:820–831`)**. -/
theorem tendsto_integral_objective_gap_and_l2_bound [IsProbabilityMeasure P]
    (hf : IsStronglyConvexSmoothObjective f H γ_H Υ_H Υ_L) (hxStar : gradient f xStar = 0)
    (hGrad : GradNoiseMomentBound P ℱ f xStar x g 2 C_g1 C_g2)
    (hSketch : SketchAssumption P ℱ g H_est B S μ_S γ_S Υ_S q_S)
    (htraj : IsOnlineNewtonTrajectory ℱ μ_S B₀ (stepSize C_φ φ) x g H_est B S) (hB₀s : B₀.IsSymm)
    (hB₀ : γ_H • 1 ≤ B₀ ∧ B₀ ≤ Υ_H • 1) (hH_meas : ∀ t, Measurable[ℱ (t + 1)] (H_est t))
    (hH_bd : ∀ t ω, (H_est t ω).IsSymm ∧ γ_H • 1 ≤ H_est t ω ∧ H_est t ω ≤ Υ_H • 1)
    (hCφ : 0 < C_φ) (hφ1 : 1 / 2 < φ) (hφ2 : φ ≤ 1)
    (hInt0 : Integrable (fun ω ↦ f (x 0 ω) - f xStar) P) (hτ : 2 ≤ τ)
    (hτ_cond : ∀ t, ∀ᵐ ω ∂P, (τ : ℝ) *
      (1 - Real.sqrt (sketchParamMu μ_S (B t ω) / sketchParamNu μ_S (B t ω))) ^ (τ - 2) ≤
        γ_H / (4 * Υ_H)) :
    Tendsto (fun t ↦ ∫ ω, (f (x t ω) - f xStar) ∂P) atTop (𝓝 0) ∧
      ∃ M ≥ 0, ∀ t, ∫ ω, ‖x t ω - xStar‖ ^ 2 ∂P ≤ M := by
  have : IsProbabilityMeasure μ_S := hSketch.1
  have hγH := hf.1; have hΥH := hγH.trans hf.2.1; have hCg2 := hGrad.2.2.1
  have hx_meas := htraj.measurable_iterate (fun i ↦ (hGrad.2.2.2 i).2.1.measurable) hH_meas
    (fun i ↦ (hSketch.2.2.2.2.2.2 i).2.2.1)
  obtain ⟨hInt_all, _, t₀, ht₀⟩ := condExp_objective_gap_le hf hxStar hGrad hSketch htraj
    hB₀s hB₀ hH_meas hH_bd hCφ hφ1 hInt0 hτ hτ_cond
  let u : ℕ → ℝ := fun t ↦ ∫ ω, (f (x t ω) - f xStar) ∂P
  set K_c := Υ_H * (1 + sketchOpBound γ_S τ) ^ 2 * C_g2 / (2 * γ_H ^ 2)
  have hrec : ∀ t ≥ t₀, u (t + 1) ≤ (1 - (γ_H / (2 * Υ_H)) * stepSize C_φ φ t) * u t +
      K_c * stepSize C_φ φ t ^ 2 := fun t ht ↦ by
    have hgrad_sq_int := integrable_grad_sq_of_gap hf hxStar
      ((hx_meas t).mono (ℱ.le t) le_rfl) (hInt_all t)
    have hsub_int : Integrable (fun ω ↦ (f (x t ω) - f xStar) -
        (stepSize C_φ φ t / (4 * Υ_H)) * ‖gradient f (x t ω)‖ ^ 2) P :=
      (hInt_all t).sub (hgrad_sq_int.const_mul _)
    have hint_le := integral_mono_ae integrable_condExp
      (g := fun ω ↦ ((f (x t ω) - f xStar) - (stepSize C_φ φ t / (4 * Υ_H)) *
        ‖gradient f (x t ω)‖ ^ 2) + K_c * stepSize C_φ φ t ^ 2)
      (hsub_int.add (integrable_const _)) (ht₀ t ht)
    rw [integral_condExp (ℱ.le t), integral_add hsub_int (integrable_const _),
      integral_sub (hInt_all t) (hgrad_sq_int.const_mul _), integral_const_mul, integral_const,
      probReal_univ, one_smul] at hint_le
    have hpl : 2 * γ_H * u t ≤ ∫ ω, ‖gradient f (x t ω)‖ ^ 2 ∂P := by
      rw [← integral_const_mul]
      refine integral_mono ((hInt_all t).const_mul (2 * γ_H)) hgrad_sq_int fun ω ↦ ?_
      have h := mul_le_mul_of_nonneg_left (objective_gap_and_grad_bounds hf hxStar (x t ω)).2.1
        (by positivity : (0 : ℝ) ≤ 2 * γ_H)
      rwa [← mul_assoc, mul_one_div_cancel (by positivity : 2 * γ_H ≠ 0), one_mul] at h
    have hmul := mul_le_mul_of_nonneg_left hpl
      (div_nonneg (stepSize_pos (φ := φ) hCφ t).le (by positivity : (0 : ℝ) ≤ 4 * Υ_H))
    dsimp only [u] at hint_le hmul ⊢
    linarith only [hint_le, hmul,
      show stepSize C_φ φ t / (4 * Υ_H) * (2 * γ_H * ∫ ω, (f (x t ω) - f xStar) ∂P) =
        (γ_H / (2 * Υ_H)) * stepSize C_φ φ t * ∫ ω, (f (x t ω) - f xStar) ∂P by ring]
  obtain ⟨hlim, M₀, hM₀, hbd⟩ := tendsto_zero_of_stepSize_rec
    (fun t ↦ integral_nonneg fun ω ↦ (mul_nonneg (by positivity) (sq_nonneg _)).trans
      (objective_gap_and_grad_bounds hf hxStar (x t ω)).1) hCφ hφ1 hφ2 (by positivity)
    (by have := sketchOpBound_nonneg γ_S τ; dsimp only [K_c]; positivity) hrec
  refine ⟨hlim, (2 / γ_H) * M₀, by positivity, fun t ↦ ?_⟩
  have hx_sm := (((hx_meas t).mono (ℱ.le t) le_rfl).sub
    (measurable_const (a := xStar))).stronglyMeasurable
  have hx_sq_int : Integrable (fun ω ↦ ‖x t ω - xStar‖ ^ 2) P :=
    ((hInt_all t).const_mul (2 / γ_H)).mono' (hx_sm.norm.pow 2).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact sq_norm_sub_xStar_le_gap hf hxStar (x t ω))
  have hle : ∫ ω, ‖x t ω - xStar‖ ^ 2 ∂P ≤ (2 / γ_H) * u t := by
    rw [← integral_const_mul]
    exact integral_mono hx_sq_int ((hInt_all t).const_mul _) fun ω ↦
      sq_norm_sub_xStar_le_gap hf hxStar (x t ω)
  exact hle.trans (mul_le_mul_of_nonneg_left (hbd t) (by positivity))

end ConvergenceTheorems

end GlobalAlmostSureConvergence

end Papers.arxiv_2604_23436
