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

public import Papers.arxiv_2604_23436.SampleRealization

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Asymptotic Conditional Noise Covariance Limits (Lemmas B.6 and B.7)

This module formalizes Appendix B.7 and B.8 (`\label{lem:3}`, `\label{lem:2}`,
`appendix.tex:1037–1042, 1251–1384`) of Wang–Du–Na (`arXiv:2604.23436v2`), proved under standard
Lean axioms:

1. **Conditional gradient-noise covariance and sandwich matrix $\Omega_t$
   (`appendix.tex:1266–1291, 1325`)**:
   `condGradNoiseCov`, `condSandwichCov`, conditional second-moment identity
   `condGradNoiseCov_ae_eq`, deterministic sample-gradient outer-product perturbation bound
   `norm_integral_vecMulVec_grad_sub_le` (`\eqref{equ:67}`–`\eqref{equ:69}`), and almost-sure
   convergence `tendsto_condGradNoiseCov_ae` (`\eqref{equ:70}`) and `tendsto_condSandwichCov_ae`
   ($\Omega_t \xrightarrow{\text{a.s.}} \Omega^\star$ and `\eqref{equ:71}`).
2. **Lemma B.7 (`\label{lem:2}`, `appendix.tex:1325–1384`)**:
   `tendsto_condExp_centered_sketchMarginalOp_sandwich_ae`, proving almost-sure convergence
   $\mathbb{E}[(\tilde{K}_t - K_t) \Omega_t (\tilde{K}_t - K_t)^\top \mid \mathcal{F}_{t-1}]
   \xrightarrow{\text{a.s.}} \mathbb{E}[(\tilde{K}^\star - K^\star) \Omega^\star
   (\tilde{K}^\star - K^\star)^\top]$.
3. **Lemma B.6 (`\label{lem:3}`, `appendix.tex:1037–1042, 1251–1349`)**:
   `tendsto_condExp_newtonNoise_cov_ae`, proving almost-sure convergence of the conditional
   martingale-difference noise covariance
   $\mathbb{E}[\boldsymbol{\theta}_t \boldsymbol{\theta}_t^\top \mid \mathcal{F}_{t-1}]
   \xrightarrow{\text{a.s.}} \Gamma^\star$.

## Source correspondence

- Appendix B.7 (`appendix.tex`, lines 1266–1291, `\eqref{equ:67}`–`\eqref{equ:71}`):
  `condGradNoiseCov`, `condSandwichCov`, `condGradNoiseCov_ae_eq`,
  `norm_integral_vecMulVec_grad_sub_le`, `tendsto_condGradNoiseCov_ae`,
  `tendsto_condSandwichCov_ae`.
- Appendix B.7–B.8 (`appendix.tex`, lines 1325–1384, `\label{lem:2}`):
  `tendsto_condExp_centered_sketchMarginalOp_sandwich_ae`.
- Appendix B.6–B.7 (`appendix.tex`, lines 1037–1042, 1251–1349, `\label{lem:3}`):
  `tendsto_condExp_newtonNoise_cov_ae`.

## Formalization notes

None.
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory
open scoped InnerProductSpace Matrix.Norms.L2Operator MatrixOrder Topology

namespace Papers.arxiv_2604_23436

/-! ### 1. Conditional Gradient-Noise Covariance and Sandwich Matrix $\Omega_t$ -/

section CondSandwichDefinitions

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {d : ℕ}

/-- **Conditional gradient-noise covariance**
$\mathbb{E}[(g_t - \nabla f(x_t))(g_t - \nabla f(x_t))^\top \mid \mathcal{F}_{t-1}]$
(`appendix.tex:1257, 1266, 1286`), where Lean `ℱ t` models $\mathcal{F}_{t-1}$. -/
noncomputable def condGradNoiseCov (P : Measure[m0] Ω) (ℱ : Filtration ℕ m0)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x g : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (t : ℕ) : Ω → Matrix (Fin d) (Fin d) ℝ :=
  P[fun ω ↦ Matrix.vecMulVec (g t ω - gradient f (x t ω)).ofLp
    (g t ω - gradient f (x t ω)).ofLp | ℱ t]

/-- Definitional expansion of `condGradNoiseCov`. -/
theorem condGradNoiseCov_def (P : Measure[m0] Ω) (ℱ : Filtration ℕ m0)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    condGradNoiseCov P ℱ f x g t =
      P[fun ω ↦ Matrix.vecMulVec (g t ω - gradient f (x t ω)).ofLp
        (g t ω - gradient f (x t ω)).ofLp | ℱ t] := by rfl

/-- **Conditional gradient-noise sandwich matrix**
$\Omega_t \coloneqq B_t^{-1} \mathbb{E}[(g_t - \nabla f_t)(g_t - \nabla f_t)^\top \mid
\mathcal{F}_{t-1}] B_t^{-1}$ (`\label{lem:2}`, `appendix.tex:1326`). -/
noncomputable def condSandwichCov (P : Measure[m0] Ω) (ℱ : Filtration ℕ m0)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x g : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (B : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ) (t : ℕ) (ω : Ω) : Matrix (Fin d) (Fin d) ℝ :=
  (B t ω)⁻¹ * condGradNoiseCov P ℱ f x g t ω * (B t ω)⁻¹

/-- Definitional expansion of `condSandwichCov`. -/
theorem condSandwichCov_def (P : Measure[m0] Ω) (ℱ : Filtration ℕ m0)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x g : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (B : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ) (t : ℕ) (ω : Ω) :
    condSandwichCov P ℱ f x g B t ω =
      (B t ω)⁻¹ * condGradNoiseCov P ℱ f x g t ω * (B t ω)⁻¹ := by rfl

end CondSandwichDefinitions

section MeasurabilityAndMatrixHelpers

variable {d s τ : ℕ}

private lemma measurable_comp_fun {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {f : β → γ} {g : α → β} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x ↦ f (g x)) := by
  simpa only [Function.comp_def] using hf.comp hg

private lemma measurable_comp₂ {α β₁ β₂ γ : Type*} [MeasurableSpace α] [MeasurableSpace β₁]
    [MeasurableSpace β₂] [MeasurableSpace γ] {f : β₁ → β₂ → γ} {g₁ : α → β₁} {g₂ : α → β₂}
    (hf : Measurable (Function.uncurry f)) (hg₁ : Measurable g₁) (hg₂ : Measurable g₂) :
    Measurable (fun x ↦ f (g₁ x) (g₂ x)) := by
  simpa only [Function.comp_def, Function.uncurry] using hf.comp (hg₁.prodMk hg₂)

private lemma measurable_mat_sub {X : Type*} [MeasurableSpace X] {m n : ℕ}
    {A B : X → Matrix (Fin m) (Fin n) ℝ} (hA : Measurable A) (hB : Measurable B) :
    Measurable (fun x ↦ A x - B x) :=
  Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
    ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hA)).sub
      ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hB))

private lemma measurable_mat_mul {X : Type*} [MeasurableSpace X] {l m n : ℕ}
    {A : X → Matrix (Fin l) (Fin m) ℝ} {B : X → Matrix (Fin m) (Fin n) ℝ}
    (hA : Measurable A) (hB : Measurable B) : Measurable (fun x ↦ A x * B x) :=
  Measurable.of_eval fun i ↦ Measurable.of_eval fun k ↦
    Finset.measurable_sum Finset.univ fun j _ ↦
      ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hA)).mul
        ((measurable_pi_apply k).comp ((measurable_pi_apply j).comp hB))

private lemma measurable_mat_transpose {X : Type*} [MeasurableSpace X] {m n : ℕ}
    {A : X → Matrix (Fin m) (Fin n) ℝ} (hA : Measurable A) :
    Measurable (fun x ↦ (A x)ᵀ) :=
  Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
    (measurable_pi_apply i).comp ((measurable_pi_apply j).comp hA)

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

private lemma measurable_vecMulVec {X : Type*} [MeasurableSpace X]
    {u v : X → EuclideanSpace ℝ (Fin d)} (hu : Measurable u) (hv : Measurable v) :
    Measurable (fun x ↦ Matrix.vecMulVec (u x).ofLp (v x).ofLp) := by
  have hu' := measurable_comp_fun (f := WithLp.ofLp) (PiLp.continuous_ofLp 2 _).measurable hu
  have hv' := measurable_comp_fun (f := WithLp.ofLp) (PiLp.continuous_ofLp 2 _).measurable hv
  exact Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
    ((measurable_pi_apply i).comp hu').mul ((measurable_pi_apply j).comp hv')

private lemma measurable_toEuclideanLin_apply {X : Type*} [MeasurableSpace X]
    {M : X → Matrix (Fin d) (Fin d) ℝ} {v : X → EuclideanSpace ℝ (Fin d)}
    (hM : Measurable M) (hv : Measurable v) :
    Measurable (fun x ↦ (M x).toEuclideanLin (v x)) := by
  have hv' := measurable_comp_fun (f := WithLp.ofLp) (PiLp.continuous_ofLp 2 _).measurable hv
  have hmv : Measurable (fun x ↦ M x *ᵥ (v x).ofLp) :=
    Measurable.of_eval fun i ↦ Finset.measurable_sum Finset.univ fun j _ ↦
      ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hM)).mul
        ((measurable_pi_apply j).comp hv')
  exact measurable_comp_fun (f := WithLp.toLp 2) (PiLp.continuous_toLp 2 _).measurable hmv

private lemma norm_toEuclideanLin_le (A : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : ‖A.toEuclideanLin v‖ ≤ ‖A‖ * ‖v‖ := A.l2_opNorm_mulVec v

private lemma opNorm_vecMulVec_mul_le (u v : EuclideanSpace ℝ (Fin d)) :
    ‖Matrix.vecMulVec u.ofLp v.ofLp‖ ≤ ‖u‖ * ‖v‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
  have hmul : (Matrix.vecMulVec u.ofLp v.ofLp).toEuclideanLin w = ⟪v, w⟫_ℝ • u := by
    apply WithLp.ofLp_injective 2; ext i
    change (Matrix.vecMulVec u.ofLp v.ofLp *ᵥ w.ofLp) i = ⟪v, w⟫_ℝ * u.ofLp i
    simp only [Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  change ‖(Matrix.vecMulVec u.ofLp v.ofLp).toEuclideanLin w‖ ≤ (‖u‖ * ‖v‖) * ‖w‖
  rw [hmul, norm_smul, Real.norm_eq_abs]
  nlinarith [abs_real_inner_le_norm v w, norm_nonneg u]

private lemma opNorm_vecMulVec_sub_le (a b : EuclideanSpace ℝ (Fin d)) :
    ‖Matrix.vecMulVec a.ofLp a.ofLp - Matrix.vecMulVec b.ofLp b.ofLp‖ ≤
      2 * ‖b‖ * ‖a - b‖ + ‖a - b‖ ^ 2 := by
  have hdecomp : Matrix.vecMulVec a.ofLp a.ofLp - Matrix.vecMulVec b.ofLp b.ofLp =
      Matrix.vecMulVec (a - b).ofLp b.ofLp + Matrix.vecMulVec b.ofLp (a - b).ofLp +
        Matrix.vecMulVec (a - b).ofLp (a - b).ofLp := by
    ext i j
    change a.ofLp i * a.ofLp j - b.ofLp i * b.ofLp j =
      (a.ofLp i - b.ofLp i) * b.ofLp j + b.ofLp i * (a.ofLp j - b.ofLp j) +
        (a.ofLp i - b.ofLp i) * (a.ofLp j - b.ofLp j)
    ring
  rw [hdecomp]
  have h1 := opNorm_vecMulVec_mul_le (a - b) b
  have h2 := opNorm_vecMulVec_mul_le b (a - b)
  have h3 := opNorm_vecMulVec_mul_le (a - b) (a - b)
  have htri := (norm_add_le (Matrix.vecMulVec (a - b).ofLp b.ofLp +
      Matrix.vecMulVec b.ofLp (a - b).ofLp)
    (Matrix.vecMulVec (a - b).ofLp (a - b).ofLp)).trans (add_le_add (norm_add_le _ _) le_rfl)
  linarith [htri, h1, h2, h3, sq ‖a - b‖]

private lemma norm_mul_mul_le {A B C : Matrix (Fin d) (Fin d) ℝ} {a b c : ℝ}
    (ha : ‖A‖ ≤ a) (hb : ‖B‖ ≤ b) (hc : ‖C‖ ≤ c) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) :
    ‖A * B * C‖ ≤ a * b * c :=
  (norm_mul_le _ _).trans <| mul_le_mul ((norm_mul_le _ _).trans <|
    mul_le_mul ha hb (norm_nonneg _) ha0) hc (norm_nonneg _) (mul_nonneg ha0 hb0)

private lemma tendsto_mat_mul {ι : Type*} {l : Filter ι}
    {A B : ι → Matrix (Fin d) (Fin d) ℝ} {A₀ B₀ : Matrix (Fin d) (Fin d) ℝ}
    (hA : Tendsto A l (𝓝 A₀)) (hB : Tendsto B l (𝓝 B₀)) :
    Tendsto (fun t ↦ A t * B t) l (𝓝 (A₀ * B₀)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at hA hB ⊢
  have hlim : Tendsto (fun t ↦ ‖A t - A₀‖ * ‖B t - B₀‖ + ‖A t - A₀‖ * ‖B₀‖ +
      ‖A₀‖ * ‖B t - B₀‖) l (𝓝 0) := by
    simpa using ((hA.mul hB).add (hA.mul_const ‖B₀‖)).add (hB.const_mul ‖A₀‖)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_) hlim
  have hsplit : A t * B t - A₀ * B₀ =
      (A t - A₀) * (B t - B₀) + (A t - A₀) * B₀ + A₀ * (B t - B₀) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub]; abel
  rw [hsplit]
  have htri := (norm_add_le ((A t - A₀) * (B t - B₀) + (A t - A₀) * B₀)
    (A₀ * (B t - B₀))).trans (add_le_add (norm_add_le _ _) le_rfl)
  linarith [htri, norm_mul_le (A t - A₀) (B t - B₀), norm_mul_le (A t - A₀) B₀,
    norm_mul_le A₀ (B t - B₀)]

private lemma sq_le_one_add_rpow {r q : ℝ} (hr : 0 ≤ r) (hq : 2 ≤ q) :
    r ^ 2 ≤ 1 + r ^ q := by
  by_cases hr1 : r ≤ 1
  · nlinarith [Real.rpow_nonneg hr q]
  · push Not at hr1
    have hle := Real.rpow_le_rpow_of_exponent_le hr1.le hq
    rw [Real.rpow_two] at hle; linarith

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

private noncomputable def centeredSandwichMap
    (μ_S : Measure (Matrix (Fin d) (Fin s) ℝ)) (τ : ℕ)
    (q : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ)
    (S_t : Fin τ → Matrix (Fin d) (Fin s) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (sketchMarginalOpOfTuple μ_S τ q.1 S_t - sketchExpectedMarginalOp μ_S τ q.1) * q.2 *
    (sketchMarginalOpOfTuple μ_S τ q.1 S_t - sketchExpectedMarginalOp μ_S τ q.1)ᵀ

private lemma measurable_uncurry_centeredSandwichMap
    {μ_S : Measure (Matrix (Fin d) (Fin s) ℝ)} [SFinite μ_S] :
    Measurable (Function.uncurry (centeredSandwichMap μ_S τ)) := by
  let Dom := (Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ) ×
    (Fin τ → Matrix (Fin d) (Fin s) ℝ)
  have hB : Measurable (fun p : Dom ↦ p.1.1) := measurable_fst.fst
  have hΩ : Measurable (fun p : Dom ↦ p.1.2) := measurable_fst.snd
  have hS : Measurable (fun p : Dom ↦ p.2) := measurable_snd
  have hKt : Measurable (fun p : Dom ↦ sketchMarginalOpOfTuple μ_S τ p.1.1 p.2) :=
    measurable_comp₂ (measurable_sketchMarginalOpOfTuple μ_S τ) hB hS
  have hK : Measurable (fun p : Dom ↦ sketchExpectedMarginalOp μ_S τ p.1.1) :=
    measurable_comp_fun (f := sketchExpectedMarginalOp μ_S τ)
      (measurable_sketchExpectedMarginalOp μ_S τ) hB
  have hD := measurable_mat_sub hKt hK
  exact measurable_mat_mul (measurable_mat_mul hD hΩ) (measurable_mat_transpose hD)

private lemma norm_sketchCentered_le {μ_S : Measure (Matrix (Fin d) (Fin s) ℝ)}
    [IsProbabilityMeasure μ_S] {B_val : Matrix (Fin d) (Fin d) ℝ} (hBs : B_val.IsSymm)
    {γ_S : ℝ} (hγS : 0 < γ_S)
    (hZ : γ_S • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ expectedSketchProj μ_S B_val id)
    (S_t : Fin τ → Matrix (Fin d) (Fin s) ℝ) :
    ‖sketchMarginalOpOfTuple μ_S τ B_val S_t - sketchExpectedMarginalOp μ_S τ B_val‖ ≤
      2 * sketchOpBound γ_S τ ∧
    ‖(sketchMarginalOpOfTuple μ_S τ B_val S_t - sketchExpectedMarginalOp μ_S τ B_val)ᵀ‖ ≤
      2 * sketchOpBound γ_S τ := by
  have hD : ‖sketchMarginalOpOfTuple μ_S τ B_val S_t - sketchExpectedMarginalOp μ_S τ B_val‖ ≤
      2 * sketchOpBound γ_S τ :=
    (norm_sub_le _ _).trans <| (add_le_add
      ((norm_sketchMarginalOpOfTuple_le hBs hγS hZ τ S_t).trans_eq (sketchOpBound_def γ_S τ).symm)
      ((norm_sketchExpectedMarginalOp_le hBs hγS hZ τ).trans_eq
        (sketchOpBound_def γ_S τ).symm)).trans_eq (by ring)
  exact ⟨hD, by simpa [conjTranspose_eq_transpose_of_trivial] using
    (Matrix.l2_opNorm_conjTranspose _).le.trans hD⟩

private lemma integrable_centeredSandwichMap {μ_S : Measure (Matrix (Fin d) (Fin s) ℝ)}
    [IsProbabilityMeasure μ_S] {B_val : Matrix (Fin d) (Fin d) ℝ} (hBs : B_val.IsSymm)
    {γ_S : ℝ} (hγS : 0 < γ_S)
    (hZ : γ_S • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ expectedSketchProj μ_S B_val id)
    (M : Matrix (Fin d) (Fin d) ℝ) :
    Integrable (centeredSandwichMap μ_S τ (B_val, M)) (Measure.pi fun _ : Fin τ ↦ μ_S) ∧
      ‖∫ S_t, centeredSandwichMap μ_S τ (B_val, M) S_t ∂(Measure.pi fun _ : Fin τ ↦ μ_S)‖ ≤
        (2 * sketchOpBound γ_S τ) ^ 2 * ‖M‖ := by
  have hm : Measurable (centeredSandwichMap μ_S τ (B_val, M)) :=
    measurable_comp₂ (f := centeredSandwichMap μ_S τ) measurable_uncurry_centeredSandwichMap
      (measurable_const (a := (B_val, M))) measurable_id
  have hpt : ∀ S_t : Fin τ → Matrix (Fin d) (Fin s) ℝ,
      ‖centeredSandwichMap μ_S τ (B_val, M) S_t‖ ≤ (2 * sketchOpBound γ_S τ) ^ 2 * ‖M‖ :=
    fun S_t ↦ by
      obtain ⟨hD, hDtr⟩ := norm_sketchCentered_le hBs hγS hZ S_t
      exact (norm_mul_mul_le hD le_rfl hDtr (by linarith [sketchOpBound_nonneg γ_S τ])
        (norm_nonneg _)).trans_eq (by ring)
  have hInt : Integrable (centeredSandwichMap μ_S τ (B_val, M))
      (Measure.pi fun _ : Fin τ ↦ μ_S) :=
    Integrable.of_bound hm.aestronglyMeasurable _ (Eventually.of_forall hpt)
  refine ⟨hInt, ?_⟩
  simpa [integral_const, probReal_univ] using
    (norm_integral_le_integral_norm _).trans (integral_mono hInt.norm (integrable_const _) hpt)

private lemma integral_one_sub_sketchMarginalOp_sandwich_eq
    {μ_S : Measure (Matrix (Fin d) (Fin s) ℝ)} [IsProbabilityMeasure μ_S]
    {B_val : Matrix (Fin d) (Fin d) ℝ} (hBs : B_val.IsSymm) {γ_S : ℝ} (hγS : 0 < γ_S)
    (hZ : γ_S • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ expectedSketchProj μ_S B_val id)
    (M : Matrix (Fin d) (Fin d) ℝ) :
    ∫ S_t, (1 - sketchMarginalOpOfTuple μ_S τ B_val S_t) * M *
        (1 - sketchMarginalOpOfTuple μ_S τ B_val S_t)ᵀ
        ∂(Measure.pi fun _ : Fin τ ↦ μ_S) =
      (1 - sketchExpectedMarginalOp μ_S τ B_val) * M *
          (1 - sketchExpectedMarginalOp μ_S τ B_val) +
        ∫ S_t, centeredSandwichMap μ_S τ (B_val, M) S_t
          ∂(Measure.pi fun _ : Fin τ ↦ μ_S) := by
  let ν := Measure.pi fun _ : Fin τ ↦ μ_S
  set K := sketchExpectedMarginalOp μ_S τ B_val
  have hK_symm : Kᵀ = K :=
    (isSymm_expectedMarginalOp (posDef_of_smul_one_le hγS hZ).isHermitian.isSymm
      (sketchParamAlpha μ_S B_val) (sketchParamBeta μ_S B_val)
      (sketchParamGamma μ_S B_val) τ).eq
  have h1K_tr : (1 - K)ᵀ = 1 - K := by rw [transpose_sub, transpose_one, hK_symm]
  have hK_m : Measurable (fun S_t : Fin τ → Matrix (Fin d) (Fin s) ℝ ↦
      sketchMarginalOpOfTuple μ_S τ B_val S_t) :=
    measurable_comp₂ (measurable_sketchMarginalOpOfTuple μ_S τ)
      (measurable_const (a := B_val)) measurable_id
  have hK_int : Integrable (fun S_t ↦ sketchMarginalOpOfTuple μ_S τ B_val S_t) ν :=
    Integrable.of_bound hK_m.aestronglyMeasurable _
      (Eventually.of_forall (norm_sketchMarginalOpOfTuple_le hBs hγS hZ τ))
  have hdiff_int : Integrable (fun S_t ↦ sketchMarginalOpOfTuple μ_S τ B_val S_t - K) ν :=
    hK_int.sub (integrable_const K)
  have hdiff_zero : ∫ S_t, (sketchMarginalOpOfTuple μ_S τ B_val S_t - K) ∂ν = 0 := by
    rw [integral_sub hK_int (integrable_const K), integral_sketchMarginalOpOfTuple_pi hBs τ,
      integral_const, probReal_univ, one_smul, sub_self]
  let L₁ : Matrix (Fin d) (Fin d) ℝ →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun D ↦ (1 - K) * M * Dᵀ
        map_add' := fun A B ↦ by rw [transpose_add, Matrix.mul_add]
        map_smul' := fun r A ↦ by rw [transpose_smul, Matrix.mul_smul, RingHom.id_apply] }
  let L₂ : Matrix (Fin d) (Fin d) ℝ →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun D ↦ D * M * (1 - K)
        map_add' := fun A B ↦ by rw [Matrix.add_mul, Matrix.add_mul]
        map_smul' := fun r A ↦ by rw [Matrix.smul_mul, Matrix.smul_mul, RingHom.id_apply] }
  have hcent_int := (integrable_centeredSandwichMap (τ := τ) hBs hγS hZ M).1
  have hpoint : ∀ S_t,
      (1 - sketchMarginalOpOfTuple μ_S τ B_val S_t) * M *
        (1 - sketchMarginalOpOfTuple μ_S τ B_val S_t)ᵀ =
      ((1 - K) * M * (1 - K) + centeredSandwichMap μ_S τ (B_val, M) S_t) -
        L₁ (sketchMarginalOpOfTuple μ_S τ B_val S_t - K) -
        L₂ (sketchMarginalOpOfTuple μ_S τ B_val S_t - K) := fun S_t ↦ by
    set Kt := sketchMarginalOpOfTuple μ_S τ B_val S_t
    change (1 - Kt) * M * (1 - Kt)ᵀ =
      ((1 - K) * M * (1 - K) + (Kt - K) * M * (Kt - K)ᵀ) -
        (1 - K) * M * (Kt - K)ᵀ - (Kt - K) * M * (1 - K)
    have h1 : 1 - Kt = (1 - K) - (Kt - K) := by abel
    rw [h1, transpose_sub (1 - K), transpose_sub Kt, h1K_tr]
    noncomm_ring
  simp_rw [hpoint]
  have hi1 : Integrable (fun S_t ↦ (1 - K) * M * (1 - K) +
      centeredSandwichMap μ_S τ (B_val, M) S_t) ν := (integrable_const _).add hcent_int
  have hi2 : Integrable (fun S_t ↦ (1 - K) * M * (1 - K) +
      centeredSandwichMap μ_S τ (B_val, M) S_t -
      L₁ (sketchMarginalOpOfTuple μ_S τ B_val S_t - K)) ν :=
    hi1.sub (L₁.integrable_comp hdiff_int)
  rw [integral_sub hi2 (L₂.integrable_comp hdiff_int),
    integral_sub hi1 (L₁.integrable_comp hdiff_int),
    integral_add (integrable_const _) hcent_int,
    integral_const, probReal_univ, one_smul,
    L₁.integral_comp_comm hdiff_int, L₂.integral_comp_comm hdiff_int,
    hdiff_zero, map_zero, map_zero, sub_zero, sub_zero]

end MeasurabilityAndMatrixHelpers

/-! ### 2. Sample-Realization Trajectory Consequences and `\eqref{equ:67}`–`\eqref{equ:71}` -/

section MainLimits

variable {Ω Ξ : Type*} {m0 : MeasurableSpace Ω} [MeasurableSpace Ξ] {d s τ : ℕ}
  {P : Measure[m0] Ω} {ℱ : Filtration ℕ m0} {μ_ξ : Measure Ξ}
  {μ_S : Measure (Matrix (Fin d) (Fin s) ℝ)} {f : EuclideanSpace ℝ (Fin d) → ℝ}
  {H : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
  {HF : EuclideanSpace ℝ (Fin d) → Ξ → Matrix (Fin d) (Fin d) ℝ}
  {γ_H Υ_H Υ_L q_g C_g1 C_g2 γ_S Υ_S q_S C_φ φ : ℝ}
  {xStar : EuclideanSpace ℝ (Fin d)} {B₀ : Matrix (Fin d) (Fin d) ℝ}
  {ξ : ℕ → Ω → Ξ} {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
  {H_est B : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ}
  {S : ℕ → Fin τ → Ω → Matrix (Fin d) (Fin s) ℝ}

private lemma measurable_traj_of_sampleModel [SFinite μ_S] {φ_seq : ℕ → ℝ}
    (hModel : IsSampleRealizationModel P ℱ μ_ξ f H F HF γ_H Υ_H Υ_L ξ x g H_est S)
    (htraj : IsOnlineNewtonTrajectory ℱ μ_S B₀ φ_seq x g H_est B S)
    (hS_meas : ∀ i (j : Fin τ), Measurable[ℱ (i + 1)] (S i j)) :
    (∀ t, Measurable[ℱ t] (x t)) ∧ (∀ t, Measurable[ℱ (t + 1)] (H_est t)) ∧
      (∀ t, Measurable[ℱ t] (B t)) := by
  have hx_all : ∀ n, Measurable[ℱ n] (x n) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      cases n with
      | zero => exact htraj.1
      | succ k =>
        have hxk : Measurable[ℱ k] (x k) := ih k (Nat.lt_succ_self k)
        have hgk : Measurable[ℱ (k + 1)] (g k) := hModel.measurable_gradEst_at hxk
        have hBk : Measurable[ℱ k] (B k) := by
          rw [show B k = fun ω ↦ hessianAvg B₀ (fun i ↦ H_est i ω) k from funext (htraj.2.1 k)]
          cases k with
          | zero => exact measurable_const
          | succ m =>
            refine @measurable_comp_fun Ω _ _ (ℱ (m + 1)) _ _
              (fun M : Matrix (Fin d) (Fin d) ℝ ↦ ((1 : ℝ) / ((m + 1 : ℕ) : ℝ)) • M) _
              ((continuous_const (y := ((1 : ℝ) / ((m + 1 : ℕ) : ℝ)))).smul
                continuous_id).measurable ?_
            simp_rw [← Finset.sum_apply]
            exact Finset.sum_induction _ (Measurable[ℱ (m + 1)]) (fun _ _ ha hb ↦ ha.add hb)
              measurable_const fun i hi ↦
                (hModel.measurable_hessianEst_at
                  (ih i (Nat.lt_succ_of_lt (Finset.mem_range.mp hi)))).mono
                  (ℱ.mono (Finset.mem_range.mp hi)) le_rfl
        rw [show x (k + 1) = fun ω ↦
            x k ω + φ_seq k • onlineNewtonDir μ_S τ (B k ω) (g k ω) (fun j ↦ S k j ω) from
          funext (htraj.2.2 k)]
        exact (hxk.mono (ℱ.mono (Nat.le_succ k)) le_rfl).add
          (((measurable_onlineNewtonDir μ_S τ).comp
            (((hBk.mono (ℱ.mono (Nat.le_succ k)) le_rfl).prodMk hgk).prodMk
              (@Measurable.of_eval _ _ _ (ℱ (k + 1)) _ _ fun j ↦ hS_meas k j))).const_smul
            (φ_seq k))
  have hH_all : ∀ t, Measurable[ℱ (t + 1)] (H_est t) :=
    fun t ↦ hModel.measurable_hessianEst_at (hx_all t)
  exact ⟨hx_all, hH_all, htraj.measurable_hessianAvg hH_all⟩

private lemma condExp_hessianEst_ae_eq [IsProbabilityMeasure P]
    (hModel : IsSampleRealizationModel P ℱ μ_ξ f H F HF γ_H Υ_H Υ_L ξ x g H_est S)
    {t : ℕ} (hx : Measurable[ℱ t] (x t)) :
    P[H_est t | ℱ t] =ᵐ[P] fun ω ↦ H (x t ω) := by
  have : IsProbabilityMeasure μ_ξ := hModel.1
  have hf := hModel.2.1.1
  rcases hModel.2.2.2.2.2.2 t with ⟨hξ_m, hξ_law, hind_ξ, _, _, hH_eq⟩
  have hHest_int : Integrable (H_est t) P :=
    Integrable.of_bound
      ((hModel.measurable_hessianEst_at hx).mono (ℱ.le (t + 1)) le_rfl).aestronglyMeasurable Υ_H
      (Eventually.of_forall fun ω ↦ norm_le_of_smul_bounds hf.1 hf.2.1.le
        (hModel.hessianEst_bounds t ω).2.1 (hModel.hessianEst_bounds t ω).2.2)
  have heq : H_est t = fun ω ↦ HF (x t ω) (ξ t ω) := funext hH_eq
  rw [heq] at hHest_int ⊢
  filter_upwards [condExp_comp_indep_eq_integral (P := P) (m := ℱ t) (ℱ.le t) hx
    (hξ_m.mono (ℱ.le (t + 1)) le_rfl) hind_ξ (Φ := HF)
    hModel.2.2.2.1.stronglyMeasurable hHest_int] with ω hω
  rw [hω, hξ_law, ← (hModel.2.2.2.2.2.1 (x t ω)).2]

private lemma gradNoiseMomentBound_two_of_sampleModel [IsProbabilityMeasure P]
    (hModel : IsSampleRealizationModel P ℱ μ_ξ f H F HF γ_H Υ_H Υ_L ξ x g H_est S)
    (hxStar : gradient f xStar = 0)
    (hGrad : GradNoiseMomentBound P ℱ f xStar x g q_g C_g1 C_g2) (hq2 : 2 ≤ q_g)
    (hx_meas : ∀ t, Measurable[ℱ t] (x t)) :
    ∃ C1 C2 : ℝ, GradNoiseMomentBound P ℱ f xStar x g 2 C1 C2 := by
  have : IsProbabilityMeasure μ_ξ := hModel.1
  have hf := hModel.2.1.1
  have hΥH : 0 < Υ_H := hf.1.trans hf.2.1
  have hL2_star := hModel.memLp_two_grad_xStar hGrad hq2 (hx_meas 0)
  have hsq_star_int : Integrable (fun z ↦ ‖gradient (fun u ↦ F u z) xStar‖ ^ 2) μ_ξ :=
    (memLp_two_iff_integrable_sq_norm hL2_star.aestronglyMeasurable).mp hL2_star
  set C1 : ℝ := 8 * Υ_H ^ 2 + 1
  set C2 : ℝ := 2 * (∫ z, ‖gradient (fun u ↦ F u z) xStar‖ ^ 2 ∂μ_ξ) + 1
  have hC1_pos : 0 < C1 := by dsimp [C1]; positivity
  have hC2_pos : 0 < C2 := by
    have hnn : 0 ≤ ∫ z, ‖gradient (fun u ↦ F u z) xStar‖ ^ 2 ∂μ_ξ :=
      integral_nonneg fun _ ↦ sq_nonneg _
    dsimp [C2]; positivity
  refine ⟨C1, C2, by norm_num, hC1_pos, hC2_pos, fun t ↦ ?_⟩
  rcases hGrad.2.2.2 t with ⟨hg_int, hg_sm, hg_rpow_int, hg_ce, _⟩
  rcases hModel.2.2.2.2.2.2 t with ⟨hξ_m, hξ_law, hind_ξ, _, hg_eq, _⟩
  have hdiff_m0 : Measurable[m0] (fun ω ↦ g t ω - gradient f (x t ω)) :=
    (hg_sm.measurable.mono (ℱ.le (t + 1)) le_rfl).sub
      (hf.2.2.2.1.continuous_gradient.measurable.comp ((hx_meas t).mono (ℱ.le t) le_rfl))
  have hsq_int : Integrable (fun ω ↦ ‖g t ω - gradient f (x t ω)‖ ^ (2 : ℝ)) P := by
    refine ((integrable_const (1 : ℝ)).add hg_rpow_int).mono'
      (hdiff_m0.norm.pow_const (2 : ℝ)).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) 2), Real.rpow_two]
    exact sq_le_one_add_rpow (norm_nonneg _) hq2
  refine ⟨hg_int, hg_sm, hsq_int, hg_ce, ?_⟩
  let Φ : EuclideanSpace ℝ (Fin d) → Ξ → ℝ :=
    fun y z ↦ ‖gradient (fun u ↦ F u z) y - gradient f y‖ ^ (2 : ℝ)
  have hΦ_m : Measurable (Function.uncurry Φ) :=
    (hModel.2.2.1.sub
      (hf.2.2.2.1.continuous_gradient.measurable.comp measurable_fst)).norm.pow_const (2 : ℝ)
  have hΦ_eq : (fun ω ↦ ‖g t ω - gradient f (x t ω)‖ ^ (2 : ℝ)) =
      fun ω ↦ Φ (x t ω) (ξ t ω) := funext fun ω ↦ by dsimp [Φ]; rw [hg_eq ω]
  rw [hΦ_eq] at hsq_int ⊢
  filter_upwards [condExp_comp_indep_eq_integral (P := P) (m := ℱ t) (ℱ.le t) (hx_meas t)
    (hξ_m.mono (ℱ.le (t + 1)) le_rfl) hind_ξ (Φ := Φ) hΦ_m.stronglyMeasurable hsq_int] with ω hω
  change P[fun ω' ↦ Φ (x t ω') (ξ t ω') | ℱ t] ω ≤ C1 * ‖x t ω - xStar‖ ^ (2 : ℝ) + C2
  rw [hω, hξ_law, Real.rpow_two]
  set y := x t ω
  have hpt : ∀ z : Ξ, Φ y z ≤
      8 * Υ_H ^ 2 * ‖y - xStar‖ ^ 2 + 2 * ‖gradient (fun u ↦ F u z) xStar‖ ^ 2 := fun z ↦ by
    dsimp only [Φ]; rw [Real.rpow_two]
    have h1 := hModel.2.1.gradient_realization_lipschitz z xStar y
    have h2 : ‖gradient f y‖ ≤ Υ_H * ‖y - xStar‖ := by
      simpa only [hxStar, sub_zero] using gradient_lipschitz hf xStar y
    have htri : ‖gradient (fun u ↦ F u z) y - gradient f y‖ ≤
        2 * Υ_H * ‖y - xStar‖ + ‖gradient (fun u ↦ F u z) xStar‖ := by
      have ha := norm_sub_le (gradient (fun u ↦ F u z) y) (gradient f y)
      have hb := norm_add_le (gradient (fun u ↦ F u z) y - gradient (fun u ↦ F u z) xStar)
        (gradient (fun u ↦ F u z) xStar)
      rw [sub_add_cancel] at hb; linarith
    have hsq_le : (2 * Υ_H * ‖y - xStar‖ + ‖gradient (fun u ↦ F u z) xStar‖) ^ 2 ≤
        8 * Υ_H ^ 2 * ‖y - xStar‖ ^ 2 + 2 * ‖gradient (fun u ↦ F u z) xStar‖ ^ 2 := by
      nlinarith [sq_nonneg (2 * Υ_H * ‖y - xStar‖ - ‖gradient (fun u ↦ F u z) xStar‖)]
    exact ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr htri).trans hsq_le
  have hrhs_int : Integrable
      (fun z ↦ 8 * Υ_H ^ 2 * ‖y - xStar‖ ^ 2 + 2 * ‖gradient (fun u ↦ F u z) xStar‖ ^ 2) μ_ξ :=
    (integrable_const _).add (hsq_star_int.const_mul 2)
  have hΦy_m : Measurable (Φ y) :=
    measurable_comp₂ (f := Φ) hΦ_m (measurable_const (a := y)) measurable_id
  have hΦy_int : Integrable (Φ y) μ_ξ :=
    hrhs_int.mono' hΦy_m.aestronglyMeasurable (Eventually.of_forall fun z ↦ by
      dsimp only [Φ]; rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) 2)]; exact hpt z)
  have hint_le := (integral_mono hΦy_int hrhs_int hpt).trans_eq <| by
    rw [integral_add (integrable_const _) (hsq_star_int.const_mul 2), integral_const,
      probReal_univ, one_smul, integral_const_mul]
  dsimp only [C1, C2]; nlinarith [sq_nonneg ‖y - xStar‖]

private lemma integrable_objGap_zero_of_rpow [IsProbabilityMeasure P]
    (hf : IsStronglyConvexSmoothObjective f H γ_H Υ_H Υ_L) (hxStar : gradient f xStar = 0)
    (hx0_m : Measurable[ℱ 0] (x 0)) (hq2 : 2 ≤ q_g)
    (hx0 : Integrable (fun ω ↦ ‖x 0 ω - xStar‖ ^ q_g) P) :
    Integrable (fun ω ↦ f (x 0 ω) - f xStar) P := by
  have hΥH : 0 < Υ_H := hf.1.trans hf.2.1
  have hx0_m0 : Measurable[m0] (x 0) := hx0_m.mono (ℱ.le 0) le_rfl
  have hx_sq : Integrable (fun ω ↦ ‖x 0 ω - xStar‖ ^ 2) P :=
    ((integrable_const (1 : ℝ)).add hx0).mono'
      (((hx0_m0.sub measurable_const).norm).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact sq_le_one_add_rpow (norm_nonneg _) hq2)
  refine (hx_sq.const_mul (Υ_H / 2)).mono'
    ((hf.2.2.2.1.continuous.measurable.comp hx0_m0).sub measurable_const).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  have hb := objective_gap_and_grad_bounds hf hxStar (x 0 ω)
  rw [Real.norm_of_nonneg ((mul_nonneg (div_nonneg hf.1.le zero_le_two) (sq_nonneg _)).trans hb.1)]
  exact hb.2.2.2

private lemma memLp_two_grad_at_point [IsProbabilityMeasure μ_ξ]
    (hStoch : IsStochasticObjective f H F HF γ_H Υ_H Υ_L)
    (hgrad_m : Measurable (Function.uncurry fun y z ↦ gradient (fun u ↦ F u z) y))
    (hL2_star : MemLp (fun z ↦ gradient (fun u ↦ F u z) xStar) 2 μ_ξ)
    (y : EuclideanSpace ℝ (Fin d)) :
    MemLp (fun z ↦ gradient (fun u ↦ F u z) y) 2 μ_ξ := by
  have hΥH : 0 < Υ_H := hStoch.1.1.trans hStoch.1.2.1
  have hdiff_m : Measurable (fun z : Ξ ↦
      gradient (fun u ↦ F u z) y - gradient (fun u ↦ F u z) xStar) :=
    (measurable_comp₂ (f := fun u z ↦ gradient (fun w ↦ F w z) u) hgrad_m
      (measurable_const (a := y)) measurable_id).sub
      (measurable_comp₂ (f := fun u z ↦ gradient (fun w ↦ F w z) u) hgrad_m
        (measurable_const (a := xStar)) measurable_id)
  have hdiff_L2 : MemLp (fun z ↦
      gradient (fun u ↦ F u z) y - gradient (fun u ↦ F u z) xStar) 2 μ_ξ :=
    (memLp_two_iff_integrable_sq_norm hdiff_m.aestronglyMeasurable).mpr <|
      Integrable.of_bound (hdiff_m.norm.pow_const 2).aestronglyMeasurable
        ((Υ_H * ‖y - xStar‖) ^ 2) (Eventually.of_forall fun z ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hΥH.le (norm_nonneg _))).mpr
            (hStoch.gradient_realization_lipschitz z xStar y))
  rw [show (fun z ↦ gradient (fun u ↦ F u z) y) =
      (fun z ↦ gradient (fun u ↦ F u z) y - gradient (fun u ↦ F u z) xStar) +
        fun z ↦ gradient (fun u ↦ F u z) xStar by ext z; simp]
  exact hdiff_L2.add hL2_star

/-- **Deterministic sample-gradient outer-product perturbation bound
(`\eqref{equ:67}`–`\eqref{equ:69}`, `appendix.tex:1267–1280`)**:
for every `y : EuclideanSpace ℝ (Fin d)`,
`‖(∫ z, ∇F(y; z) ∇F(y; z)ᵀ ∂μ_ξ) - (∫ z, ∇F(xStar; z) ∇F(xStar; z)ᵀ ∂μ_ξ)‖ ≤
  2 * Υ_H * (∫ z, ‖∇F(xStar; z)‖ ∂μ_ξ) * ‖y - xStar‖ + Υ_H ^ 2 * ‖y - xStar‖ ^ 2`. -/
theorem norm_integral_vecMulVec_grad_sub_le [IsProbabilityMeasure μ_ξ]
    (hStoch : IsStochasticObjective f H F HF γ_H Υ_H Υ_L)
    (hgrad_m : Measurable (Function.uncurry fun y z ↦ gradient (fun u ↦ F u z) y))
    (hL2_star : MemLp (fun z ↦ gradient (fun u ↦ F u z) xStar) 2 μ_ξ)
    (y : EuclideanSpace ℝ (Fin d)) :
    ‖(∫ z, Matrix.vecMulVec (gradient (fun u ↦ F u z) y).ofLp
          (gradient (fun u ↦ F u z) y).ofLp ∂μ_ξ) -
        (∫ z, Matrix.vecMulVec (gradient (fun u ↦ F u z) xStar).ofLp
          (gradient (fun u ↦ F u z) xStar).ofLp ∂μ_ξ)‖ ≤
      2 * Υ_H * (∫ z, ‖gradient (fun u ↦ F u z) xStar‖ ∂μ_ξ) * ‖y - xStar‖ +
        Υ_H ^ 2 * ‖y - xStar‖ ^ 2 := by
  have hΥH : 0 < Υ_H := hStoch.1.1.trans hStoch.1.2.1
  have hL2_y := memLp_two_grad_at_point hStoch hgrad_m hL2_star y
  have hInt_y := integrable_vecMulVec_grad_xStar (xStar := y) hL2_y
  have hInt_star := integrable_vecMulVec_grad_xStar hL2_star
  have hInt_norm : Integrable (fun z ↦ ‖gradient (fun u ↦ F u z) xStar‖) μ_ξ :=
    (hL2_star.integrable one_le_two).norm
  rw [← integral_sub hInt_y hInt_star]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hrhs_int : Integrable (fun z ↦
      (2 * Υ_H * ‖y - xStar‖) * ‖gradient (fun u ↦ F u z) xStar‖ +
        Υ_H ^ 2 * ‖y - xStar‖ ^ 2) μ_ξ :=
    (hInt_norm.const_mul _).add (integrable_const _)
  refine (integral_mono (hInt_y.sub hInt_star).norm hrhs_int fun z ↦ ?_).trans_eq ?_
  · simp only [Pi.sub_apply]
    have h1 := opNorm_vecMulVec_sub_le (gradient (fun u ↦ F u z) y)
      (gradient (fun u ↦ F u z) xStar)
    have hlip := hStoch.gradient_realization_lipschitz z xStar y
    have hsq : ‖gradient (fun u ↦ F u z) y - gradient (fun u ↦ F u z) xStar‖ ^ 2 ≤
        Υ_H ^ 2 * ‖y - xStar‖ ^ 2 := by
      simpa only [mul_pow] using
        (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hΥH.le (norm_nonneg _))).mpr hlip
    have hlin := mul_le_mul_of_nonneg_left hlip
      (mul_nonneg zero_le_two (norm_nonneg (gradient (fun u ↦ F u z) xStar)))
    linarith [h1, hsq, hlin,
      show 2 * ‖gradient (fun u ↦ F u z) xStar‖ * (Υ_H * ‖y - xStar‖) =
        2 * Υ_H * ‖y - xStar‖ * ‖gradient (fun u ↦ F u z) xStar‖ by ring]
  · rw [integral_add (hInt_norm.const_mul _) (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, one_smul]
    ring

private lemma condGradNoiseCov_ae_eq_raw [IsProbabilityMeasure P]
    (hModel : IsSampleRealizationModel P ℱ μ_ξ f H F HF γ_H Υ_H Υ_L ξ x g H_est S)
    (hGrad : GradNoiseMomentBound P ℱ f xStar x g q_g C_g1 C_g2) (hq2 : 2 ≤ q_g)
    {t : ℕ} (hx_t : Measurable[ℱ t] (x t)) :
    condGradNoiseCov P ℱ f x g t =ᵐ[P] fun ω ↦
      ∫ z, Matrix.vecMulVec
        (gradient (fun u ↦ F u z) (x t ω) - gradient f (x t ω)).ofLp
        (gradient (fun u ↦ F u z) (x t ω) - gradient f (x t ω)).ofLp ∂μ_ξ := by
  have : IsProbabilityMeasure μ_ξ := hModel.1
  have hf := hModel.2.1.1
  rcases hModel.2.2.2.2.2.2 t with ⟨hξ_m, hξ_law, hind_ξ, _, hg_eq, _⟩
  let Φ : EuclideanSpace ℝ (Fin d) → Ξ → Matrix (Fin d) (Fin d) ℝ :=
    fun y z ↦ Matrix.vecMulVec (gradient (fun u ↦ F u z) y - gradient f y).ofLp
      (gradient (fun u ↦ F u z) y - gradient f y).ofLp
  have hΦ_m : Measurable (Function.uncurry Φ) := by
    have hd : Measurable (fun p : EuclideanSpace ℝ (Fin d) × Ξ ↦
        gradient (fun u ↦ F u p.2) p.1 - gradient f p.1) :=
      hModel.2.2.1.sub (hf.2.2.2.1.continuous_gradient.measurable.comp measurable_fst)
    exact measurable_vecMulVec hd hd
  have hΦ_int : Integrable (fun ω ↦ Φ (x t ω) (ξ t ω)) P := by
    refine ((integrable_const (1 : ℝ)).add (hGrad.2.2.2 t).2.2.1).mono'
      (hΦ_m.comp ((hx_t.mono (ℱ.le t) le_rfl).prodMk
        (hξ_m.mono (ℱ.le (t + 1)) le_rfl))).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    dsimp only [Φ]; rw [← hg_eq ω]
    exact (opNorm_vecMulVec_mul_le _ _).trans
      ((sq ‖g t ω - gradient f (x t ω)‖).symm ▸ sq_le_one_add_rpow (norm_nonneg _) hq2)
  rw [condGradNoiseCov_def, show (fun ω ↦ Matrix.vecMulVec (g t ω - gradient f (x t ω)).ofLp
      (g t ω - gradient f (x t ω)).ofLp) = fun ω ↦ Φ (x t ω) (ξ t ω) from
    funext fun ω ↦ by dsimp [Φ]; rw [hg_eq ω]]
  filter_upwards [condExp_comp_indep_eq_integral (P := P) (m := ℱ t) (ℱ.le t) hx_t
    (hξ_m.mono (ℱ.le (t + 1)) le_rfl) hind_ξ (Φ := Φ) hΦ_m.stronglyMeasurable hΦ_int] with ω hω
  rwa [hξ_law] at hω

/-- **Conditional gradient-noise covariance evaluation (`appendix.tex:1266`)**:
under `IsSampleRealizationModel` with `q_g ≥ 2`, `condGradNoiseCov` evaluates a.e. to
`(∫ z, ∇F(x_t; z) ∇F(x_t; z)ᵀ ∂μ_ξ) - ∇f(x_t) ∇f(x_t)ᵀ`. -/
theorem condGradNoiseCov_ae_eq [IsProbabilityMeasure P]
    (hModel : IsSampleRealizationModel P ℱ μ_ξ f H F HF γ_H Υ_H Υ_L ξ x g H_est S)
    (hGrad : GradNoiseMomentBound P ℱ f xStar x g q_g C_g1 C_g2) (hq2 : 2 ≤ q_g)
    (hx0_m : Measurable[ℱ 0] (x 0)) {t : ℕ} (hx_t : Measurable[ℱ t] (x t)) :
    condGradNoiseCov P ℱ f x g t =ᵐ[P] fun ω ↦
      (∫ z, Matrix.vecMulVec (gradient (fun u ↦ F u z) (x t ω)).ofLp
          (gradient (fun u ↦ F u z) (x t ω)).ofLp ∂μ_ξ) -
        Matrix.vecMulVec (gradient f (x t ω)).ofLp (gradient f (x t ω)).ofLp := by
  have : IsProbabilityMeasure μ_ξ := hModel.1
  have hL2_star := hModel.memLp_two_grad_xStar hGrad hq2 hx0_m
  filter_upwards [condGradNoiseCov_ae_eq_raw hModel hGrad hq2 hx_t] with ω hω
  rw [hω]
  set y := x t ω
  set m := gradient f y
  have hL2_y := memLp_two_grad_at_point hModel.2.1 hModel.2.2.1 hL2_star y
  have hvv_int := integrable_vecMulVec_grad_xStar (xStar := y) hL2_y
  have hv_int := (hModel.2.2.2.2.1 y).1
  have hv_mean := (hModel.2.2.2.2.1 y).2
  let R₁ : EuclideanSpace ℝ (Fin d) →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ Matrix.vecMulVec v.ofLp m.ofLp
        map_add' := fun a b ↦ by ext i j; simp [Matrix.vecMulVec_apply, add_mul]
        map_smul' := fun r a ↦ by ext i j; simp [Matrix.vecMulVec_apply, mul_assoc] }
  let R₂ : EuclideanSpace ℝ (Fin d) →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ Matrix.vecMulVec m.ofLp v.ofLp
        map_add' := fun a b ↦ by ext i j; simp [Matrix.vecMulVec_apply, mul_add]
        map_smul' := fun r a ↦ by ext i j; simp [Matrix.vecMulVec_apply, mul_left_comm] }
  have hpt : ∀ z : Ξ,
      Matrix.vecMulVec (gradient (fun u ↦ F u z) y - m).ofLp
        (gradient (fun u ↦ F u z) y - m).ofLp =
      (Matrix.vecMulVec (gradient (fun u ↦ F u z) y).ofLp
          (gradient (fun u ↦ F u z) y).ofLp -
        R₁ (gradient (fun u ↦ F u z) y)) -
      R₂ (gradient (fun u ↦ F u z) y) + Matrix.vecMulVec m.ofLp m.ofLp := fun z ↦ by
    ext i j
    change ((gradient (fun u ↦ F u z) y).ofLp i - m.ofLp i) *
        ((gradient (fun u ↦ F u z) y).ofLp j - m.ofLp j) =
      (gradient (fun u ↦ F u z) y).ofLp i * (gradient (fun u ↦ F u z) y).ofLp j -
        (gradient (fun u ↦ F u z) y).ofLp i * m.ofLp j -
        m.ofLp i * (gradient (fun u ↦ F u z) y).ofLp j +
        m.ofLp i * m.ofLp j
    ring
  simp_rw [hpt]
  have hi1 : Integrable (fun z ↦
      Matrix.vecMulVec (gradient (fun u ↦ F u z) y).ofLp (gradient (fun u ↦ F u z) y).ofLp -
        R₁ (gradient (fun u ↦ F u z) y)) μ_ξ := hvv_int.sub (R₁.integrable_comp hv_int)
  have hi2 : Integrable (fun z ↦
      (Matrix.vecMulVec (gradient (fun u ↦ F u z) y).ofLp (gradient (fun u ↦ F u z) y).ofLp -
        R₁ (gradient (fun u ↦ F u z) y)) -
        R₂ (gradient (fun u ↦ F u z) y)) μ_ξ := hi1.sub (R₂.integrable_comp hv_int)
  rw [integral_add hi2 (integrable_const _), integral_sub hi1 (R₂.integrable_comp hv_int),
    integral_sub hvv_int (R₁.integrable_comp hv_int), R₁.integral_comp_comm hv_int,
    R₂.integral_comp_comm hv_int, ← hv_mean, integral_const, probReal_univ, one_smul]
  change (∫ z, Matrix.vecMulVec (gradient (fun u ↦ F u z) y).ofLp
      (gradient (fun u ↦ F u z) y).ofLp ∂μ_ξ) -
    Matrix.vecMulVec m.ofLp m.ofLp - Matrix.vecMulVec m.ofLp m.ofLp +
    Matrix.vecMulVec m.ofLp m.ofLp = _
  abel

/-- **Almost-sure convergence of `condGradNoiseCov` (`\eqref{equ:70}`,
`appendix.tex:1285–1287`)**:
$\mathbb{E}[(g_t - \nabla f_t)(g_t - \nabla f_t)^\top \mid \mathcal{F}_{t-1}]
\xrightarrow{\text{a.s.}} \mathbb{E}[\nabla F(x^\star; \xi)\nabla F(x^\star; \xi)^\top]$. -/
theorem tendsto_condGradNoiseCov_ae [IsProbabilityMeasure P]
    (hModel : IsSampleRealizationModel P ℱ μ_ξ f H F HF γ_H Υ_H Υ_L ξ x g H_est S)
    (hxStar : gradient f xStar = 0)
    (hGrad : GradNoiseMomentBound P ℱ f xStar x g q_g C_g1 C_g2) (hq2 : 2 ≤ q_g)
    (hSketch : SketchAssumption P ℱ g H_est B S μ_S γ_S Υ_S q_S)
    (htraj : IsOnlineNewtonTrajectory ℱ μ_S B₀ (stepSize C_φ φ) x g H_est B S)
    (hB₀s : B₀.IsSymm) (hB₀ : γ_H • 1 ≤ B₀ ∧ B₀ ≤ Υ_H • 1)
    (hCφ : 0 < C_φ) (hφ1 : 1 / 2 < φ) (hφ2 : φ ≤ 1)
    (hx0 : Integrable (fun ω ↦ ‖x 0 ω - xStar‖ ^ q_g) P) (hτ : 2 ≤ τ)
    (hτ_cond : ∀ t, ∀ᵐ ω ∂P, (τ : ℝ) *
      (1 - Real.sqrt (sketchParamMu μ_S (B t ω) / sketchParamNu μ_S (B t ω))) ^ (τ - 2) ≤
        γ_H / (4 * Υ_H)) :
    ∀ᵐ ω ∂P, Tendsto (fun t ↦ condGradNoiseCov P ℱ f x g t ω) atTop
      (𝓝 (∫ z, Matrix.vecMulVec (gradient (fun u ↦ F u z) xStar).ofLp
        (gradient (fun u ↦ F u z) xStar).ofLp ∂μ_ξ)) := by
  have : IsProbabilityMeasure μ_ξ := hModel.1
  have : IsProbabilityMeasure μ_S := hSketch.1
  have hf := hModel.2.1.1
  obtain ⟨hx_meas, hH_meas, _⟩ := measurable_traj_of_sampleModel hModel htraj
    (fun i ↦ (hSketch.2.2.2.2.2.2 i).2.2.1)
  obtain ⟨_, _, hGrad2⟩ := gradNoiseMomentBound_two_of_sampleModel hModel hxStar hGrad hq2 hx_meas
  have hInt0 := integrable_objGap_zero_of_rpow hf hxStar htraj.1 hq2 hx0
  have hx_ae := (tendsto_iterate_ae_of_onlineNewton hf hxStar hGrad2 hSketch htraj hB₀s hB₀
    hH_meas hModel.hessianEst_bounds hCφ hφ1 hφ2 hInt0 hτ hτ_cond).2
  have hce_all : ∀ᵐ ω ∂P, ∀ t, condGradNoiseCov P ℱ f x g t ω =
      (∫ z, Matrix.vecMulVec (gradient (fun u ↦ F u z) (x t ω)).ofLp
          (gradient (fun u ↦ F u z) (x t ω)).ofLp ∂μ_ξ) -
        Matrix.vecMulVec (gradient f (x t ω)).ofLp (gradient f (x t ω)).ofLp :=
    ae_all_iff.mpr fun t ↦ condGradNoiseCov_ae_eq hModel hGrad hq2 htraj.1 (hx_meas t)
  have hL2_star := hModel.memLp_two_grad_xStar hGrad hq2 htraj.1
  set M1 : ℝ := ∫ z, ‖gradient (fun u ↦ F u z) xStar‖ ∂μ_ξ
  filter_upwards [hx_ae, hce_all] with ω hxω hceω
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hd_zero : Tendsto (fun t ↦ ‖x t ω - xStar‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hxω
  have hmaj : Tendsto (fun t ↦
      (2 * Υ_H * M1 * ‖x t ω - xStar‖ + Υ_H ^ 2 * ‖x t ω - xStar‖ ^ 2) +
        (Υ_H * ‖x t ω - xStar‖) ^ 2) atTop (𝓝 0) := by
    simpa using ((hd_zero.const_mul (2 * Υ_H * M1)).add
      ((hd_zero.pow 2).const_mul (Υ_H ^ 2))).add ((hd_zero.const_mul Υ_H).pow 2)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_) hmaj
  rw [hceω t, sub_right_comm]
  refine (norm_sub_le _ _).trans (add_le_add
    (norm_integral_vecMulVec_grad_sub_le hModel.2.1 hModel.2.2.1 hL2_star (x t ω)) ?_)
  have hglip : ‖gradient f (x t ω)‖ ≤ Υ_H * ‖x t ω - xStar‖ := by
    simpa only [hxStar, sub_zero] using gradient_lipschitz hf xStar (x t ω)
  exact (opNorm_vecMulVec_mul_le _ _).trans
    ((sq ‖gradient f (x t ω)‖).symm ▸ (sq_le_sq₀ (norm_nonneg _) (by
      have := hf.1.trans hf.2.1; positivity)).mpr hglip)

/-- **Almost-sure convergence of `condSandwichCov` ($\Omega_t \xrightarrow{\text{a.s.}}
\Omega^\star$) and the mean term $\mathcal{J}_{1,t}$ (`\eqref{equ:71}`,
`appendix.tex:1288–1291, 1354`)**. -/
theorem tendsto_condSandwichCov_ae [IsProbabilityMeasure P]
    (hModel : IsSampleRealizationModel P ℱ μ_ξ f H F HF γ_H Υ_H Υ_L ξ x g H_est S)
    (hxStar : gradient f xStar = 0)
    (hGrad : GradNoiseMomentBound P ℱ f xStar x g q_g C_g1 C_g2) (hq2 : 2 ≤ q_g)
    (hSketch : SketchAssumption P ℱ g H_est B S μ_S γ_S Υ_S 1)
    (htraj : IsOnlineNewtonTrajectory ℱ μ_S B₀ (stepSize C_φ φ) x g H_est B S)
    (hB₀s : B₀.IsSymm) (hB₀ : γ_H • 1 ≤ B₀ ∧ B₀ ≤ Υ_H • 1)
    (hCφ : 0 < C_φ) (hφ1 : 1 / 2 < φ) (hφ2 : φ ≤ 1)
    (hx0 : Integrable (fun ω ↦ ‖x 0 ω - xStar‖ ^ q_g) P) (hτ : 2 ≤ τ)
    (hτ_cond : ∀ t, ∀ᵐ ω ∂P, (τ : ℝ) *
      (1 - Real.sqrt (sketchParamMu μ_S (B t ω) / sketchParamNu μ_S (B t ω))) ^ (τ - 2) ≤
        γ_H / (4 * Υ_H)) :
    (∀ᵐ ω ∂P, Tendsto (fun t ↦ condSandwichCov P ℱ f x g B t ω) atTop
        (𝓝 (avgSgdCov μ_ξ H F xStar))) ∧
      (∀ᵐ ω ∂P, Tendsto (fun t ↦
          (1 - sketchExpectedMarginalOp μ_S τ (B t ω)) *
            condSandwichCov P ℱ f x g B t ω *
            (1 - sketchExpectedMarginalOp μ_S τ (B t ω))) atTop
        (𝓝 ((1 - sketchExpectedMarginalOp μ_S τ (H xStar)) *
          avgSgdCov μ_ξ H F xStar *
          (1 - sketchExpectedMarginalOp μ_S τ (H xStar))))) := by
  have : IsProbabilityMeasure μ_S := hSketch.1
  have hf := hModel.2.1.1
  obtain ⟨hx_meas, hH_meas, _⟩ := measurable_traj_of_sampleModel hModel htraj
    (fun i ↦ (hSketch.2.2.2.2.2.2 i).2.2.1)
  obtain ⟨_, _, hGrad2⟩ := gradNoiseMomentBound_two_of_sampleModel hModel hxStar hGrad hq2 hx_meas
  have hInt0 := integrable_objGap_zero_of_rpow hf hxStar htraj.1 hq2 hx0
  have hBK := tendsto_hessianAvg_and_sketchOps_ae hf hxStar hGrad2 hSketch htraj hB₀s hB₀
    hH_meas hModel.hessianEst_bounds (fun t ↦ condExp_hessianEst_ae_eq hModel (hx_meas t))
    hCφ hφ1 hφ2 hInt0 hτ hτ_cond
  have hcov_ae := tendsto_condGradNoiseCov_ae hModel hxStar hGrad hq2 hSketch htraj hB₀s hB₀
    hCφ hφ1 hφ2 hx0 hτ hτ_cond
  have hBinv_ae : ∀ᵐ ω ∂P, Tendsto (fun t ↦ (B t ω)⁻¹) atTop (𝓝 (H xStar)⁻¹) := by
    filter_upwards [hBK.1] with ω hBω
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_)
      (by simpa only [mul_zero] using
        (tendsto_iff_norm_sub_tendsto_zero.mp hBω).const_mul (1 / γ_H ^ 2))
    have hb := hessianAvg_bounds hf.1 hf.2.1.le hB₀s hB₀
      (fun i ↦ hModel.hessianEst_bounds i ω) t
    rw [← htraj.2.1 t ω] at hb
    exact hb.2.2.2.2.2.2.2 (H xStar) (hf.2.2.2.2.1 xStar).1
  have hΩ_ae : ∀ᵐ ω ∂P, Tendsto (fun t ↦ condSandwichCov P ℱ f x g B t ω) atTop
      (𝓝 (avgSgdCov μ_ξ H F xStar)) := by
    filter_upwards [hBinv_ae, hcov_ae] with ω hBi hcov
    simp_rw [condSandwichCov_def, avgSgdCov_def]
    exact tendsto_mat_mul (tendsto_mat_mul hBi hcov) hBi
  refine ⟨hΩ_ae, ?_⟩
  filter_upwards [hBK.2.2.2.2, hΩ_ae] with ω hKω hΩω
  have h1K : Tendsto (fun t ↦ (1 : Matrix (Fin d) (Fin d) ℝ) -
      sketchExpectedMarginalOp μ_S τ (B t ω)) atTop
      (𝓝 (1 - sketchExpectedMarginalOp μ_S τ (H xStar))) :=
    tendsto_const_nhds.sub hKω
  exact tendsto_mat_mul (tendsto_mat_mul h1K hΩω) h1K

/-! ### 3. Lemma B.7 (`\label{lem:2}`): Centered Sketching Operator Sandwich Limit -/

private lemma integrable_sum_sketchCond_pi [IsProbabilityMeasure μ_S]
    (hInt_c : Integrable (fun M : Matrix (Fin d) (Fin s) ℝ ↦ ‖M‖ * ‖M.pinv‖) μ_S)
    (hΥ_c : (∫ M : Matrix (Fin d) (Fin s) ℝ, ‖M‖ * ‖M.pinv‖ ∂μ_S) ≤ Υ_S) :
    Integrable (fun S_t : Fin τ → Matrix (Fin d) (Fin s) ℝ ↦
        ∑ j : Fin τ, ‖S_t j‖ * ‖(S_t j).pinv‖) (Measure.pi fun _ : Fin τ ↦ μ_S) ∧
      (∫ S_t : Fin τ → Matrix (Fin d) (Fin s) ℝ,
        (∑ j : Fin τ, ‖S_t j‖ * ‖(S_t j).pinv‖) ∂(Measure.pi fun _ : Fin τ ↦ μ_S)) ≤
        (τ : ℝ) * Υ_S := by
  let ν := Measure.pi fun _ : Fin τ ↦ μ_S
  have hcond_m : Measurable (fun M : Matrix (Fin d) (Fin s) ℝ ↦ ‖M‖ * ‖M.pinv‖) :=
    continuous_id.norm.measurable.mul measurable_pinv.norm
  have hcoord : ∀ j : Fin τ,
      Integrable (fun S_t : Fin τ → Matrix (Fin d) (Fin s) ℝ ↦ ‖S_t j‖ * ‖(S_t j).pinv‖) ν ∧
        (∫ S_t, ‖S_t j‖ * ‖(S_t j).pinv‖ ∂ν) ≤ Υ_S := fun j ↦ by
    have hmp := (measurePreserving_eval (fun _ : Fin τ ↦ μ_S) j).map_eq
    have hi : Integrable (fun S_t : Fin τ → Matrix (Fin d) (Fin s) ℝ ↦
        ‖S_t j‖ * ‖(S_t j).pinv‖) ν :=
      (integrable_map_measure hcond_m.aestronglyMeasurable
        (measurable_pi_apply j).aemeasurable).mp (by rwa [hmp])
    have heq : (∫ S_t, ‖S_t j‖ * ‖(S_t j).pinv‖ ∂ν) = ∫ M, ‖M‖ * ‖M.pinv‖ ∂μ_S := by
      rw [← hmp, integral_map (measurable_pi_apply j).aemeasurable
        (by rw [hmp]; exact hcond_m.aestronglyMeasurable)]
    exact ⟨hi, heq.trans_le hΥ_c⟩
  have hfin : ∀ u : Finset (Fin τ),
      Integrable (fun S_t : Fin τ → Matrix (Fin d) (Fin s) ℝ ↦
        ∑ j ∈ u, ‖S_t j‖ * ‖(S_t j).pinv‖) ν ∧
        (∫ S_t, (∑ j ∈ u, ‖S_t j‖ * ‖(S_t j).pinv‖) ∂ν) ≤ (u.card : ℝ) * Υ_S := by
    intro u
    induction u using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, Finset.card_empty, Nat.cast_zero, zero_mul, integral_zero]
      exact ⟨integrable_zero _ _ _, le_rfl⟩
    | @insert a u ha ih =>
      simp_rw [Finset.sum_insert ha]
      refine ⟨(hcoord a).1.add ih.1, ?_⟩
      rw [integral_add (hcoord a).1 ih.1, Finset.card_insert_of_notMem ha, Nat.cast_add,
        Nat.cast_one]
      linarith [(hcoord a).2, ih.2]
  simpa only [Finset.card_univ, Fintype.card_fin] using hfin Finset.univ

private lemma condExp_centeredSandwich_ae_eq [IsProbabilityMeasure P]
    (hSketch : SketchAssumption P ℱ g H_est B S μ_S γ_S Υ_S 1) (hγH : 0 < γ_H)
    {t : ℕ} (hB_meas : Measurable[ℱ t] (B t))
    (hB_bd : ∀ ω, (B t ω).IsSymm ∧ γ_H • 1 ≤ B t ω) :
    P[fun ω' ↦
        (sketchMarginalOpOfTuple μ_S τ (B t ω') (fun j ↦ S t j ω') -
            sketchExpectedMarginalOp μ_S τ (B t ω')) *
          condSandwichCov P ℱ f x g B t ω' *
          (sketchMarginalOpOfTuple μ_S τ (B t ω') (fun j ↦ S t j ω') -
            sketchExpectedMarginalOp μ_S τ (B t ω'))ᵀ | ℱ t] =ᵐ[P]
      fun ω ↦ ∫ S_t, centeredSandwichMap μ_S τ (B t ω, condSandwichCov P ℱ f x g B t ω) S_t
        ∂(Measure.pi fun _ : Fin τ ↦ μ_S) := by
  have : IsProbabilityMeasure μ_S := hSketch.1
  have hγS := hSketch.2.1
  rcases hSketch.2.2.2.2.2.2 t with ⟨hiind_S, hlaw_S, hS_m, hind_S_half, hZ_lo⟩
  let S_tup : Ω → Fin τ → Matrix (Fin d) (Fin s) ℝ := fun ω j ↦ S t j ω
  have hS_m0 : Measurable[m0] S_tup :=
    Measurable.of_eval fun j ↦ (hS_m j).mono (ℱ.le (t + 1)) le_rfl
  have hS_pi : P.map S_tup = Measure.pi (fun _ : Fin τ ↦ μ_S) := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map fun j ↦ hS_m0.eval.aemeasurable).mp hiind_S]
    congr 1; funext j; exact hlaw_S j
  have hind_S : Indep (MeasurableSpace.comap S_tup inferInstance) (ℱ t) P :=
    indep_of_indep_of_le_right hind_S_half le_sup_left
  have hBinv_m : Measurable[ℱ t] (fun ω ↦ (B t ω)⁻¹) :=
    @measurable_comp_fun Ω _ _ (ℱ t) _ _ Inv.inv _ measurable_matrix_inv_fin hB_meas
  have hcov_m : Measurable[ℱ t] (condGradNoiseCov P ℱ f x g t) := by
    rw [condGradNoiseCov_def]; exact stronglyMeasurable_condExp.measurable
  have hΩ_m : Measurable[ℱ t] (condSandwichCov P ℱ f x g B t) :=
    @measurable_mat_mul Ω (ℱ t) d d d _ _
      (@measurable_mat_mul Ω (ℱ t) d d d _ _ hBinv_m hcov_m) hBinv_m
  let u : Ω → Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ :=
    fun ω ↦ (B t ω, condSandwichCov P ℱ f x g B t ω)
  have hu_m : Measurable[ℱ t] u := hB_meas.prodMk hΩ_m
  set C_D : ℝ := 2 * sketchOpBound γ_S τ
  have hcov_int : Integrable (condGradNoiseCov P ℱ f x g t) P := by
    rw [condGradNoiseCov_def]; exact integrable_condExp
  have hcomp_int : Integrable (fun ω ↦ centeredSandwichMap μ_S τ (u ω) (S_tup ω)) P := by
    refine (hcov_int.norm.const_mul (C_D ^ 2 * (1 / γ_H) ^ 2)).mono'
      ((measurable_uncurry_centeredSandwichMap (μ_S := μ_S) (τ := τ)).comp
        ((hu_m.mono (ℱ.le t) le_rfl).prodMk hS_m0)).aestronglyMeasurable ?_
    filter_upwards [hZ_lo] with ω hZl
    have hBinv := norm_inv_le_of_smul_one_le hγH (hB_bd ω).2
    have hΩ_bd : ‖condSandwichCov P ℱ f x g B t ω‖ ≤
        (1 / γ_H) ^ 2 * ‖condGradNoiseCov P ℱ f x g t ω‖ := by
      rw [condSandwichCov_def]
      exact (norm_mul_mul_le hBinv le_rfl hBinv (by positivity) (norm_nonneg _)).trans_eq (by ring)
    obtain ⟨hD, hDtr⟩ := norm_sketchCentered_le (hB_bd ω).1 hγS hZl (S_tup ω)
    exact (norm_mul_mul_le hD hΩ_bd hDtr (by linarith [sketchOpBound_nonneg γ_S τ])
      (by positivity)).trans_eq (by dsimp [C_D]; ring)
  filter_upwards [condExp_comp_indep_eq_integral (P := P) (m := ℱ t) (ℱ.le t) hu_m hS_m0 hind_S
    (Φ := centeredSandwichMap μ_S τ) measurable_uncurry_centeredSandwichMap.stronglyMeasurable
    hcomp_int] with ω hω
  simpa only [centeredSandwichMap, u, S_tup, hS_pi] using hω

/-- **Lemma B.7 (`\label{lem:2}`, `appendix.tex:1325–1384`)**:
under the conditions of Theorem 4.3 (`q_g ≥ 2`, `q_S = 1`),
$\mathbb{E}[(\tilde{K}_t - K_t) \Omega_t (\tilde{K}_t - K_t)^\top \mid \mathcal{F}_{t-1}]
\xrightarrow{\text{a.s.}} \mathbb{E}[(\tilde{K}^\star - K^\star) \Omega^\star
(\tilde{K}^\star - K^\star)^\top]$. -/
theorem tendsto_condExp_centered_sketchMarginalOp_sandwich_ae [IsProbabilityMeasure P]
    (hModel : IsSampleRealizationModel P ℱ μ_ξ f H F HF γ_H Υ_H Υ_L ξ x g H_est S)
    (hxStar : gradient f xStar = 0)
    (hGrad : GradNoiseMomentBound P ℱ f xStar x g q_g C_g1 C_g2) (hq2 : 2 ≤ q_g)
    (hSketch : SketchAssumption P ℱ g H_est B S μ_S γ_S Υ_S 1)
    (htraj : IsOnlineNewtonTrajectory ℱ μ_S B₀ (stepSize C_φ φ) x g H_est B S)
    (hB₀s : B₀.IsSymm) (hB₀ : γ_H • 1 ≤ B₀ ∧ B₀ ≤ Υ_H • 1)
    (hCφ : 0 < C_φ) (hφ1 : 1 / 2 < φ) (hφ2 : φ ≤ 1)
    (hx0 : Integrable (fun ω ↦ ‖x 0 ω - xStar‖ ^ q_g) P) (hτ : 2 ≤ τ)
    (hτ_cond : ∀ t, ∀ᵐ ω ∂P, (τ : ℝ) *
      (1 - Real.sqrt (sketchParamMu μ_S (B t ω) / sketchParamNu μ_S (B t ω))) ^ (τ - 2) ≤
        γ_H / (4 * Υ_H)) :
    ∀ᵐ ω ∂P, Tendsto (fun t ↦
        P[fun ω' ↦
          (sketchMarginalOpOfTuple μ_S τ (B t ω') (fun j ↦ S t j ω') -
              sketchExpectedMarginalOp μ_S τ (B t ω')) *
            condSandwichCov P ℱ f x g B t ω' *
            (sketchMarginalOpOfTuple μ_S τ (B t ω') (fun j ↦ S t j ω') -
              sketchExpectedMarginalOp μ_S τ (B t ω'))ᵀ | ℱ t] ω)
      atTop
      (𝓝 (∫ S_t,
        (sketchMarginalOpOfTuple μ_S τ (H xStar) S_t -
            sketchExpectedMarginalOp μ_S τ (H xStar)) *
          avgSgdCov μ_ξ H F xStar *
          (sketchMarginalOpOfTuple μ_S τ (H xStar) S_t -
            sketchExpectedMarginalOp μ_S τ (H xStar))ᵀ
        ∂(Measure.pi fun _ : Fin τ ↦ μ_S))) := by
  have : IsProbabilityMeasure μ_S := hSketch.1
  have hf := hModel.2.1.1
  have hγH := hf.1; have hγS := hSketch.2.1; have hΥS := hSketch.2.2.1
  have hBs_star := (hf.2.2.2.1.2 xStar).2; have hBlo_star := (hf.2.2.2.2.1 xStar).1
  obtain ⟨hx_meas, hH_meas, hB_meas⟩ := measurable_traj_of_sampleModel hModel htraj
    (fun i ↦ (hSketch.2.2.2.2.2.2 i).2.2.1)
  obtain ⟨_, _, hGrad2⟩ := gradNoiseMomentBound_two_of_sampleModel hModel hxStar hGrad hq2 hx_meas
  have hInt0 := integrable_objGap_zero_of_rpow hf hxStar htraj.1 hq2 hx0
  have hZstar_lo : γ_S • 1 ≤ expectedSketchProj μ_S (H xStar) id :=
    expectedSketchProj_xStar_lo_of_onlineNewton hf hxStar hGrad2 hSketch htraj hB₀s hB₀
      hH_meas hModel.hessianEst_bounds (fun t ↦ condExp_hessianEst_ae_eq hModel (hx_meas t))
      hCφ hφ1 hφ2 hInt0 hτ hτ_cond
  have hB_ae := (tendsto_hessianAvg_and_sketchOps_ae hf hxStar hGrad2 hSketch htraj hB₀s hB₀
    hH_meas hModel.hessianEst_bounds (fun t ↦ condExp_hessianEst_ae_eq hModel (hx_meas t))
    hCφ hφ1 hφ2 hInt0 hτ hτ_cond).1
  have hΩ_ae := (tendsto_condSandwichCov_ae hModel hxStar hGrad hq2 hSketch htraj hB₀s hB₀
    hCφ hφ1 hφ2 hx0 hτ hτ_cond).1
  have hInt_c : Integrable (fun M : Matrix (Fin d) (Fin s) ℝ ↦ ‖M‖ * ‖M.pinv‖) μ_S := by
    simpa only [Real.rpow_one] using hSketch.2.2.2.2.1
  have hΥ_c : (∫ M : Matrix (Fin d) (Fin s) ℝ, ‖M‖ * ‖M.pinv‖ ∂μ_S) ≤ Υ_S := by
    simpa only [Real.rpow_one] using hSketch.2.2.2.2.2.1
  obtain ⟨hSum_int, hSum_le⟩ := integrable_sum_sketchCond_pi (τ := τ) hInt_c hΥ_c
  obtain ⟨C_op, hCop, hop_bd⟩ := norm_sketchExpectedMarginalOp_sub_le hγH hγS hΥS hInt_c hΥ_c τ
  obtain ⟨C_rand, hCrand, hrand_bd⟩ := norm_sketchMarginalOpOfTuple_sub_le hγH hγS hΥS hInt_c hΥ_c τ
  have hB_bd : ∀ t ω, (B t ω).IsSymm ∧ γ_H • 1 ≤ B t ω := fun t ω ↦ by
    have hb := hessianAvg_bounds hγH hf.2.1.le hB₀s hB₀
      (fun i ↦ hModel.hessianEst_bounds i ω) t
    rw [← htraj.2.1 t ω] at hb; exact ⟨hb.1, hb.2.1⟩
  have hce_all : ∀ᵐ ω ∂P, ∀ t,
      P[fun ω' ↦
          (sketchMarginalOpOfTuple μ_S τ (B t ω') (fun j ↦ S t j ω') -
              sketchExpectedMarginalOp μ_S τ (B t ω')) *
            condSandwichCov P ℱ f x g B t ω' *
            (sketchMarginalOpOfTuple μ_S τ (B t ω') (fun j ↦ S t j ω') -
              sketchExpectedMarginalOp μ_S τ (B t ω'))ᵀ | ℱ t] ω =
        ∫ S_t, centeredSandwichMap μ_S τ (B t ω, condSandwichCov P ℱ f x g B t ω) S_t
          ∂(Measure.pi fun _ : Fin τ ↦ μ_S) :=
    ae_all_iff.mpr fun t ↦ condExp_centeredSandwich_ae_eq hSketch hγH (hB_meas t) (hB_bd t)
  have hZ_all : ∀ᵐ ω ∂P, ∀ t, γ_S • 1 ≤ expectedSketchProj μ_S (B t ω) id :=
    ae_all_iff.mpr fun t ↦ (hSketch.2.2.2.2.2.2 t).2.2.2.2
  let ν := Measure.pi fun _ : Fin τ ↦ μ_S
  set Ωs := avgSgdCov μ_ξ H F xStar
  set C_D : ℝ := 2 * sketchOpBound γ_S τ
  have hCD_nn : 0 ≤ C_D := by dsimp [C_D]; linarith [sketchOpBound_nonneg γ_S τ]
  set K_B : ℝ := 2 * C_D * ‖Ωs‖ * (C_rand * (1 + (τ : ℝ) * Υ_S) + C_op)
  filter_upwards [hB_ae, hΩ_ae, hce_all, hZ_all] with ω hBω hΩω hceω hZω
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hmaj : Tendsto (fun t ↦
      C_D ^ 2 * ‖condSandwichCov P ℱ f x g B t ω - Ωs‖ + K_B * ‖B t ω - H xStar‖)
      atTop (𝓝 0) := by
    simpa using ((tendsto_iff_norm_sub_tendsto_zero.mp hΩω).const_mul (C_D ^ 2)).add
      ((tendsto_iff_norm_sub_tendsto_zero.mp hBω).const_mul K_B)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_) hmaj
  rw [hceω t]
  set Ωt := condSandwichCov P ℱ f x g B t ω
  set dB := ‖B t ω - H xStar‖
  change ‖(∫ S_t, centeredSandwichMap μ_S τ (B t ω, Ωt) S_t ∂ν) -
      (∫ S_t, centeredSandwichMap μ_S τ (H xStar, Ωs) S_t ∂ν)‖ ≤ _
  have hInt1 := (integrable_centeredSandwichMap (τ := τ) (hB_bd t ω).1 hγS (hZω t) Ωt).1
  have hInt2 := (integrable_centeredSandwichMap (τ := τ) hBs_star hγS hZstar_lo Ωs).1
  rw [← integral_sub hInt1 hInt2]
  refine (norm_integral_le_integral_norm _).trans ?_
  set c₀ : ℝ := C_D ^ 2 * ‖Ωt - Ωs‖ + 2 * C_D * ‖Ωs‖ * (C_op + C_rand) * dB
  set c₁ : ℝ := 2 * C_D * ‖Ωs‖ * C_rand * dB
  have hc₁_int : Integrable (fun S_t : Fin τ → Matrix (Fin d) (Fin s) ℝ ↦
      c₁ * ∑ j : Fin τ, ‖S_t j‖ * ‖(S_t j).pinv‖) ν := hSum_int.const_mul c₁
  have hrhs_int : Integrable (fun S_t : Fin τ → Matrix (Fin d) (Fin s) ℝ ↦
      c₀ + c₁ * ∑ j : Fin τ, ‖S_t j‖ * ‖(S_t j).pinv‖) ν :=
    (integrable_const c₀).add hc₁_int
  have hpt : ∀ S_t : Fin τ → Matrix (Fin d) (Fin s) ℝ,
      ‖centeredSandwichMap μ_S τ (B t ω, Ωt) S_t - centeredSandwichMap μ_S τ (H xStar, Ωs) S_t‖ ≤
        c₀ + c₁ * ∑ j : Fin τ, ‖S_t j‖ * ‖(S_t j).pinv‖ := fun S_t ↦ by
    obtain ⟨hDt, hDt_tr⟩ := norm_sketchCentered_le (hB_bd t ω).1 hγS (hZω t) S_t
    obtain ⟨hDs, _⟩ := norm_sketchCentered_le hBs_star hγS hZstar_lo S_t
    set Dt := sketchMarginalOpOfTuple μ_S τ (B t ω) S_t - sketchExpectedMarginalOp μ_S τ (B t ω)
    set Ds := sketchMarginalOpOfTuple μ_S τ (H xStar) S_t - sketchExpectedMarginalOp μ_S τ (H xStar)
    have hDdiff : ‖Dt - Ds‖ ≤
        C_rand * dB * (1 + ∑ j : Fin τ, ‖S_t j‖ * ‖(S_t j).pinv‖) + C_op * dB := by
      have heq : Dt - Ds =
          (sketchMarginalOpOfTuple μ_S τ (B t ω) S_t -
              sketchMarginalOpOfTuple μ_S τ (H xStar) S_t) -
            (sketchExpectedMarginalOp μ_S τ (B t ω) -
              sketchExpectedMarginalOp μ_S τ (H xStar)) := by dsimp [Dt, Ds]; abel
      rw [heq]
      exact (norm_sub_le _ _).trans (add_le_add
        (hrand_bd (B t ω) (H xStar) (hB_bd t ω).1 hBs_star (hB_bd t ω).2 hBlo_star
          (hZω t) hZstar_lo S_t)
        (hop_bd (B t ω) (H xStar) (hB_bd t ω).1 hBs_star (hB_bd t ω).2 hBlo_star
          (hZω t) hZstar_lo))
    have hDdiff_tr : ‖(Dt - Ds)ᵀ‖ = ‖Dt - Ds‖ := by
      simpa [conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose (Dt - Ds)
    have halg : Dt * Ωt * Dtᵀ - Ds * Ωs * Dsᵀ =
        Dt * (Ωt - Ωs) * Dtᵀ + (Dt - Ds) * Ωs * Dtᵀ + Ds * Ωs * (Dt - Ds)ᵀ := by
      rw [transpose_sub Dt Ds]; noncomm_ring
    change ‖Dt * Ωt * Dtᵀ - Ds * Ωs * Dsᵀ‖ ≤ _
    rw [halg]
    have h2S_nn : 0 ≤ 2 * sketchOpBound γ_S τ := by linarith [sketchOpBound_nonneg γ_S τ]
    have ht1 := norm_mul_mul_le (B := Ωt - Ωs) hDt le_rfl hDt_tr h2S_nn (norm_nonneg _)
    have ht2 := norm_mul_mul_le (A := Dt - Ds) (B := Ωs) le_rfl le_rfl hDt_tr
      (norm_nonneg (Dt - Ds)) (norm_nonneg Ωs)
    have ht3 := norm_mul_mul_le (B := Ωs) hDs le_rfl hDdiff_tr.le h2S_nn (norm_nonneg Ωs)
    have htri := (norm_add_le (Dt * (Ωt - Ωs) * Dtᵀ + (Dt - Ds) * Ωs * Dtᵀ)
      (Ds * Ωs * (Dt - Ds)ᵀ)).trans (add_le_add (norm_add_le _ _) le_rfl)
    have hm := mul_le_mul_of_nonneg_left hDdiff
      (mul_nonneg (mul_nonneg zero_le_two hCD_nn) (norm_nonneg Ωs))
    dsimp only [C_D] at hm; dsimp only [c₀, c₁, C_D]
    linarith [htri, ht1, ht2, ht3, hm,
      show 2 * sketchOpBound γ_S τ * ‖Ωt - Ωs‖ * (2 * sketchOpBound γ_S τ) =
        (2 * sketchOpBound γ_S τ) ^ 2 * ‖Ωt - Ωs‖ by ring,
      show ‖Dt - Ds‖ * ‖Ωs‖ * (2 * sketchOpBound γ_S τ) +
          2 * sketchOpBound γ_S τ * ‖Ωs‖ * ‖Dt - Ds‖ =
        2 * (2 * sketchOpBound γ_S τ) * ‖Ωs‖ * ‖Dt - Ds‖ by ring,
      show 2 * (2 * sketchOpBound γ_S τ) * ‖Ωs‖ *
          (C_rand * dB * (1 + ∑ j : Fin τ, ‖S_t j‖ * ‖(S_t j).pinv‖) + C_op * dB) =
        2 * (2 * sketchOpBound γ_S τ) * ‖Ωs‖ * (C_op + C_rand) * dB +
          2 * (2 * sketchOpBound γ_S τ) * ‖Ωs‖ * C_rand * dB *
            ∑ j : Fin τ, ‖S_t j‖ * ‖(S_t j).pinv‖ by ring]
  have hInt_diff : Integrable (fun S_t ↦ ‖centeredSandwichMap μ_S τ (B t ω, Ωt) S_t -
      centeredSandwichMap μ_S τ (H xStar, Ωs) S_t‖) ν := by
    simpa only [Pi.sub_apply] using (hInt1.sub hInt2).norm
  have hint_le := (integral_mono hInt_diff hrhs_int hpt).trans_eq <| by
    rw [integral_add (integrable_const c₀) hc₁_int, integral_const, probReal_univ, one_smul,
      integral_const_mul]
  have hsum_mul := mul_le_mul_of_nonneg_left hSum_le (show 0 ≤ c₁ by dsimp [c₁]; positivity)
  dsimp only [ν, c₀, c₁, K_B, dB] at hint_le hsum_mul ⊢
  linarith [hint_le, hsum_mul,
    show 2 * C_D * ‖Ωs‖ * (C_op + C_rand) * ‖B t ω - H xStar‖ +
        2 * C_D * ‖Ωs‖ * C_rand * ‖B t ω - H xStar‖ * ((τ : ℝ) * Υ_S) =
      2 * C_D * ‖Ωs‖ * (C_rand * (1 + (τ : ℝ) * Υ_S) + C_op) * ‖B t ω - H xStar‖ by ring]

/-! ### 4. Lemma B.6 (`\label{lem:3}`): Conditional Newton Noise Covariance Limit -/

private noncomputable def newtonNoiseSampleMap
    (μ_S : Measure (Matrix (Fin d) (Fin s) ℝ)) (τ : ℕ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (q : EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ)
    (r : Ξ × (Fin τ → Matrix (Fin d) (Fin s) ℝ)) : EuclideanSpace ℝ (Fin d) :=
  -(((1 - sketchMarginalOpOfTuple μ_S τ q.2 r.2) * q.2⁻¹).toEuclideanLin
      (gradient (fun u ↦ F u r.1) q.1 - gradient f q.1)) +
    (((sketchMarginalOpOfTuple μ_S τ q.2 r.2 - sketchExpectedMarginalOp μ_S τ q.2) *
        q.2⁻¹).toEuclideanLin (gradient f q.1))

private lemma measurable_uncurry_newtonNoiseSampleMap [SFinite μ_S]
    (hgrad_f : Continuous (gradient f))
    (hgrad_F : Measurable (Function.uncurry fun y z ↦ gradient (fun u ↦ F u z) y)) :
    Measurable (Function.uncurry (newtonNoiseSampleMap μ_S τ f F)) := by
  let Dom := (EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ) ×
    (Ξ × (Fin τ → Matrix (Fin d) (Fin s) ℝ))
  have hy : Measurable (fun p : Dom ↦ p.1.1) := measurable_fst.fst
  have hB : Measurable (fun p : Dom ↦ p.1.2) := measurable_fst.snd
  have hz : Measurable (fun p : Dom ↦ p.2.1) := measurable_snd.fst
  have hS : Measurable (fun p : Dom ↦ p.2.2) := measurable_snd.snd
  have hKt : Measurable (fun p : Dom ↦ sketchMarginalOpOfTuple μ_S τ p.1.2 p.2.2) :=
    measurable_comp₂ (measurable_sketchMarginalOpOfTuple μ_S τ) hB hS
  have hK : Measurable (fun p : Dom ↦ sketchExpectedMarginalOp μ_S τ p.1.2) :=
    measurable_comp_fun (f := sketchExpectedMarginalOp μ_S τ)
      (measurable_sketchExpectedMarginalOp μ_S τ) hB
  have hBinv : Measurable (fun p : Dom ↦ p.1.2⁻¹) :=
    measurable_comp_fun (f := Inv.inv) measurable_matrix_inv_fin hB
  have hgf : Measurable (fun p : Dom ↦ gradient f p.1.1) :=
    measurable_comp_fun (f := gradient f) hgrad_f.measurable hy
  have hgF : Measurable (fun p : Dom ↦ gradient (fun u ↦ F u p.2.1) p.1.1) :=
    measurable_comp₂ (f := fun y z ↦ gradient (fun u ↦ F u z) y) hgrad_F hy hz
  have hM1 := measurable_mat_mul
    (measurable_mat_sub (measurable_const (a := (1 : Matrix (Fin d) (Fin d) ℝ))) hKt) hBinv
  have hM2 := measurable_mat_mul (measurable_mat_sub hKt hK) hBinv
  exact (measurable_toEuclideanLin_apply hM1 (hgF.sub hgf)).neg.add
    (measurable_toEuclideanLin_apply hM2 hgf)

private lemma vecMulVec_toEuclideanLin_conj (A : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    Matrix.vecMulVec (A.toEuclideanLin v).ofLp (A.toEuclideanLin v).ofLp =
      A * Matrix.vecMulVec v.ofLp v.ofLp * Aᵀ := by
  ext i j
  change (A *ᵥ v.ofLp) i * (A *ᵥ v.ofLp) j = (A * Matrix.vecMulVec v.ofLp v.ofLp * Aᵀ) i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.transpose_apply, Matrix.mulVec,
    dotProduct, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring

private lemma integral_newtonNoiseSampleMap_cov [IsProbabilityMeasure μ_ξ]
    [IsProbabilityMeasure μ_S]
    (hStoch : IsStochasticObjective f H F HF γ_H Υ_H Υ_L)
    (hgrad_F : Measurable (Function.uncurry fun y z ↦ gradient (fun u ↦ F u z) y))
    (hF_unbiased : ∀ y, Integrable (fun z ↦ gradient (fun u ↦ F u z) y) μ_ξ ∧
      gradient f y = ∫ z, gradient (fun u ↦ F u z) y ∂μ_ξ)
    (hL2_star : MemLp (fun z ↦ gradient (fun u ↦ F u z) xStar) 2 μ_ξ)
    (hγS : 0 < γ_S) {y : EuclideanSpace ℝ (Fin d)}
    {B_val Ω_y M_g : Matrix (Fin d) (Fin d) ℝ}
    (hBs : B_val.IsSymm) (hBlo : γ_H • 1 ≤ B_val)
    (hZ : γ_S • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ expectedSketchProj μ_S B_val id)
    (hΩ_y : Ω_y = B_val⁻¹ *
      (∫ z, Matrix.vecMulVec (gradient (fun u ↦ F u z) y - gradient f y).ofLp
        (gradient (fun u ↦ F u z) y - gradient f y).ofLp ∂μ_ξ) * B_val⁻¹)
    (hM_g : M_g = B_val⁻¹ * Matrix.vecMulVec (gradient f y).ofLp (gradient f y).ofLp * B_val⁻¹) :
    (∫ r, Matrix.vecMulVec (newtonNoiseSampleMap μ_S τ f F (y, B_val) r).ofLp
        (newtonNoiseSampleMap μ_S τ f F (y, B_val) r).ofLp
        ∂(μ_ξ.prod (Measure.pi fun _ : Fin τ ↦ μ_S))) =
      (1 - sketchExpectedMarginalOp μ_S τ B_val) * Ω_y *
          (1 - sketchExpectedMarginalOp μ_S τ B_val) +
        (∫ S_t, centeredSandwichMap μ_S τ (B_val, Ω_y) S_t
          ∂(Measure.pi fun _ : Fin τ ↦ μ_S)) +
        (∫ S_t, centeredSandwichMap μ_S τ (B_val, M_g) S_t
          ∂(Measure.pi fun _ : Fin τ ↦ μ_S)) := by
  let ν := Measure.pi fun _ : Fin τ ↦ μ_S
  have hγH := hStoch.1.1
  have hL2_y := memLp_two_grad_at_point hStoch hgrad_F hL2_star y
  set η : Ξ → EuclideanSpace ℝ (Fin d) := fun z ↦ gradient (fun u ↦ F u z) y - gradient f y
  have hη_L2 : MemLp η 2 μ_ξ := hL2_y.sub (memLp_const (gradient f y))
  have hη_sq_int : Integrable (fun z ↦ ‖η z‖ ^ 2) μ_ξ :=
    (memLp_two_iff_integrable_sq_norm hη_L2.aestronglyMeasurable).mp hη_L2
  have hη_int : Integrable η μ_ξ := (hF_unbiased y).1.sub (integrable_const _)
  have hη_zero : ∫ z, η z ∂μ_ξ = 0 := by
    rw [integral_sub (hF_unbiased y).1 (integrable_const _), ← (hF_unbiased y).2,
      integral_const, probReal_univ, one_smul, sub_self]
  have hη_m : Measurable η :=
    (measurable_comp₂ (f := fun u z ↦ gradient (fun w ↦ F w z) u) hgrad_F
      (measurable_const (a := y)) measurable_id).sub measurable_const
  have hη_vv_int : Integrable (fun z ↦ Matrix.vecMulVec (η z).ofLp (η z).ofLp) μ_ξ :=
    hη_sq_int.mono' (measurable_vecMulVec hη_m hη_m).aestronglyMeasurable
      (Eventually.of_forall fun z ↦ (opNorm_vecMulVec_mul_le _ _).trans_eq (sq ‖η z‖).symm)
  let Ψ : Ξ × (Fin τ → Matrix (Fin d) (Fin s) ℝ) → Matrix (Fin d) (Fin d) ℝ :=
    fun r ↦ Matrix.vecMulVec (newtonNoiseSampleMap μ_S τ f F (y, B_val) r).ofLp
      (newtonNoiseSampleMap μ_S τ f F (y, B_val) r).ofLp
  have hθ_m : Measurable (newtonNoiseSampleMap μ_S τ f F (y, B_val)) :=
    measurable_comp₂ (f := newtonNoiseSampleMap μ_S τ f F)
      (measurable_uncurry_newtonNoiseSampleMap hStoch.1.2.2.2.1.continuous_gradient hgrad_F)
      (measurable_const (a := (y, B_val))) measurable_id
  have hΨ_m : Measurable Ψ := measurable_vecMulVec hθ_m hθ_m
  set A_c : ℝ := (1 + sketchOpBound γ_S τ) / γ_H
  set D_c : ℝ := (2 * sketchOpBound γ_S τ) / γ_H
  have hBinv_bd := norm_inv_le_of_smul_one_le hγH hBlo
  have hBinv_tr : (B_val⁻¹)ᵀ = B_val⁻¹ := by rw [transpose_nonsing_inv, hBs.eq]
  have hΨ_int : Integrable Ψ (μ_ξ.prod ν) := by
    have hdom : Integrable (fun r : Ξ × (Fin τ → Matrix (Fin d) (Fin s) ℝ) ↦
        2 * A_c ^ 2 * ‖η r.1‖ ^ 2 + 2 * D_c ^ 2 * ‖gradient f y‖ ^ 2) (μ_ξ.prod ν) :=
      ((hη_sq_int.const_mul (2 * A_c ^ 2)).comp_fst ν).add (integrable_const _)
    refine hdom.mono' hΨ_m.aestronglyMeasurable (Eventually.of_forall fun r ↦ ?_)
    set Kt := sketchMarginalOpOfTuple μ_S τ B_val r.2
    set K := sketchExpectedMarginalOp μ_S τ B_val
    have h1K : ‖(1 : Matrix (Fin d) (Fin d) ℝ) - Kt‖ ≤ 1 + sketchOpBound γ_S τ :=
      (norm_sub_le _ _).trans <| add_le_add Matrix.l2_opNorm_one_le <|
        (norm_sketchMarginalOpOfTuple_le hBs hγS hZ τ r.2).trans_eq (sketchOpBound_def γ_S τ).symm
    have hDK : ‖Kt - K‖ ≤ 2 * sketchOpBound γ_S τ := (norm_sketchCentered_le hBs hγS hZ r.2).1
    have ht1 : ‖-(((1 - Kt) * B_val⁻¹).toEuclideanLin (η r.1))‖ ≤ A_c * ‖η r.1‖ := by
      rw [norm_neg]
      exact (norm_toEuclideanLin_le ((1 - Kt) * B_val⁻¹) (η r.1)).trans <|
        mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans <|
          (mul_le_mul h1K hBinv_bd (norm_nonneg _)
            (by linarith [sketchOpBound_nonneg γ_S τ])).trans_eq (by dsimp [A_c]; ring))
          (norm_nonneg _)
    have ht2 : ‖((Kt - K) * B_val⁻¹).toEuclideanLin (gradient f y)‖ ≤ D_c * ‖gradient f y‖ :=
      (norm_toEuclideanLin_le ((Kt - K) * B_val⁻¹) (gradient f y)).trans <|
        mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans <|
          (mul_le_mul hDK hBinv_bd (norm_nonneg _)
            (by linarith [sketchOpBound_nonneg γ_S τ])).trans_eq (by dsimp [D_c]; ring))
          (norm_nonneg _)
    have hnb : ‖newtonNoiseSampleMap μ_S τ f F (y, B_val) r‖ ≤
        A_c * ‖η r.1‖ + D_c * ‖gradient f y‖ := by
      change ‖-(((1 - Kt) * B_val⁻¹).toEuclideanLin (η r.1)) +
        ((Kt - K) * B_val⁻¹).toEuclideanLin (gradient f y)‖ ≤ _
      exact (norm_add_le _ _).trans (add_le_add ht1 ht2)
    have hAc_nn : 0 ≤ A_c := div_nonneg (by linarith [sketchOpBound_nonneg γ_S τ]) hγH.le
    have hDc_nn : 0 ≤ D_c := div_nonneg (by linarith [sketchOpBound_nonneg γ_S τ]) hγH.le
    have hsq2 : (A_c * ‖η r.1‖ + D_c * ‖gradient f y‖) ^ 2 ≤
        2 * A_c ^ 2 * ‖η r.1‖ ^ 2 + 2 * D_c ^ 2 * ‖gradient f y‖ ^ 2 := by
      nlinarith [sq_nonneg (A_c * ‖η r.1‖ - D_c * ‖gradient f y‖)]
    exact ((opNorm_vecMulVec_mul_le _ _).trans_eq (sq _).symm).trans
      (((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hnb).trans hsq2)
  change ∫ r, Ψ r ∂(μ_ξ.prod ν) = _
  rw [integral_prod_symm _ hΨ_int]
  have hInner : ∀ S_t : Fin τ → Matrix (Fin d) (Fin s) ℝ,
      ∫ z, Ψ (z, S_t) ∂μ_ξ =
        (1 - sketchMarginalOpOfTuple μ_S τ B_val S_t) * Ω_y *
          (1 - sketchMarginalOpOfTuple μ_S τ B_val S_t)ᵀ +
        centeredSandwichMap μ_S τ (B_val, M_g) S_t := fun S_t ↦ by
    set A₁ := (1 - sketchMarginalOpOfTuple μ_S τ B_val S_t) * B_val⁻¹
    set A₂ := (sketchMarginalOpOfTuple μ_S τ B_val S_t - sketchExpectedMarginalOp μ_S τ B_val) *
      B_val⁻¹
    set w₂ := A₂.toEuclideanLin (gradient f y)
    let L_conj : Matrix (Fin d) (Fin d) ℝ →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun M ↦ A₁ * M * A₁ᵀ
          map_add' := fun X Y ↦ by rw [Matrix.mul_add, Matrix.add_mul]
          map_smul' := fun r X ↦ by rw [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] }
    let C₁ : EuclideanSpace ℝ (Fin d) →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun v ↦ -Matrix.vecMulVec (A₁.toEuclideanLin v).ofLp w₂.ofLp
          map_add' := fun a b ↦ by
            rw [map_add]; ext i j; simp [Matrix.vecMulVec_apply, add_mul]; ring
          map_smul' := fun r a ↦ by
            rw [map_smul]; ext i j; simp [Matrix.vecMulVec_apply] }
    let C₂ : EuclideanSpace ℝ (Fin d) →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun v ↦ -Matrix.vecMulVec w₂.ofLp (A₁.toEuclideanLin v).ofLp
          map_add' := fun a b ↦ by
            rw [map_add]; ext i j; simp [Matrix.vecMulVec_apply, mul_add]; ring
          map_smul' := fun r a ↦ by
            rw [map_smul]; ext i j; simp [Matrix.vecMulVec_apply] }
    have hpt : ∀ z : Ξ, Ψ (z, S_t) =
        L_conj (Matrix.vecMulVec (η z).ofLp (η z).ofLp) + C₁ (η z) + C₂ (η z) +
          Matrix.vecMulVec w₂.ofLp w₂.ofLp := fun z ↦ by
      have hconj := vecMulVec_toEuclideanLin_conj A₁ (η z)
      ext i j
      have hcj : (A₁.toEuclideanLin (η z)).ofLp i * (A₁.toEuclideanLin (η z)).ofLp j =
          (A₁ * Matrix.vecMulVec (η z).ofLp (η z).ofLp * A₁ᵀ) i j :=
        congrFun (congrFun hconj i) j
      change (-(A₁.toEuclideanLin (η z)).ofLp i + w₂.ofLp i) *
          (-(A₁.toEuclideanLin (η z)).ofLp j + w₂.ofLp j) =
        (A₁ * Matrix.vecMulVec (η z).ofLp (η z).ofLp * A₁ᵀ) i j +
          -((A₁.toEuclideanLin (η z)).ofLp i * w₂.ofLp j) +
          -(w₂.ofLp i * (A₁.toEuclideanLin (η z)).ofLp j) +
          w₂.ofLp i * w₂.ofLp j
      linarith [hcj,
        show (-(A₁.toEuclideanLin (η z)).ofLp i + w₂.ofLp i) *
            (-(A₁.toEuclideanLin (η z)).ofLp j + w₂.ofLp j) =
          (A₁.toEuclideanLin (η z)).ofLp i * (A₁.toEuclideanLin (η z)).ofLp j -
            (A₁.toEuclideanLin (η z)).ofLp i * w₂.ofLp j -
            w₂.ofLp i * (A₁.toEuclideanLin (η z)).ofLp j +
            w₂.ofLp i * w₂.ofLp j by ring]
    simp_rw [hpt]
    have hi1 : Integrable (fun z ↦
        L_conj (Matrix.vecMulVec (η z).ofLp (η z).ofLp) + C₁ (η z)) μ_ξ :=
      (L_conj.integrable_comp hη_vv_int).add (C₁.integrable_comp hη_int)
    have hi2 : Integrable (fun z ↦
        L_conj (Matrix.vecMulVec (η z).ofLp (η z).ofLp) + C₁ (η z) + C₂ (η z)) μ_ξ :=
      hi1.add (C₂.integrable_comp hη_int)
    rw [integral_add hi2 (integrable_const _), integral_add hi1 (C₂.integrable_comp hη_int),
      integral_add (L_conj.integrable_comp hη_vv_int) (C₁.integrable_comp hη_int),
      L_conj.integral_comp_comm hη_vv_int, C₁.integral_comp_comm hη_int,
      C₂.integral_comp_comm hη_int, hη_zero, map_zero, map_zero, add_zero, add_zero,
      integral_const, probReal_univ, one_smul]
    have hw2_eq : Matrix.vecMulVec w₂.ofLp w₂.ofLp =
        centeredSandwichMap μ_S τ (B_val, M_g) S_t := by
      rw [vecMulVec_toEuclideanLin_conj A₂ (gradient f y), hM_g]
      dsimp only [A₂, centeredSandwichMap]
      rw [transpose_mul, hBinv_tr]; simp only [Matrix.mul_assoc]
    have hA1_eq : L_conj (∫ z, Matrix.vecMulVec (η z).ofLp (η z).ofLp ∂μ_ξ) =
        (1 - sketchMarginalOpOfTuple μ_S τ B_val S_t) * Ω_y *
          (1 - sketchMarginalOpOfTuple μ_S τ B_val S_t)ᵀ := by
      change A₁ * (∫ z, Matrix.vecMulVec (η z).ofLp (η z).ofLp ∂μ_ξ) * A₁ᵀ = _
      rw [hΩ_y]; dsimp only [A₁]
      rw [transpose_mul, hBinv_tr]; simp only [Matrix.mul_assoc]; rfl
    rw [hA1_eq, hw2_eq]
  simp_rw [hInner]
  rw [integral_add (integrable_sketchedNoiseCov_integrand hBs hγS hZ τ Ω_y)
      (integrable_centeredSandwichMap (τ := τ) hBs hγS hZ M_g).1,
    integral_one_sub_sketchMarginalOp_sandwich_eq hBs hγS hZ Ω_y]

/-- **Lemma B.6 (`\label{lem:3}`, `appendix.tex:1037–1042, 1251–1349`)**:
under the conditions of Theorem 4.3 (`q_g ≥ 2`, `q_S = 1`), the conditional covariance of the
martingale-difference noise `newtonNoise` converges almost surely to `sketchedNoiseCov`
($\Gamma^\star$):
$\mathbb{E}[\boldsymbol{\theta}_t \boldsymbol{\theta}_t^\top \mid \mathcal{F}_{t-1}]
\xrightarrow{\text{a.s.}} \Gamma^\star$. -/
theorem tendsto_condExp_newtonNoise_cov_ae [IsProbabilityMeasure P]
    (hModel : IsSampleRealizationModel P ℱ μ_ξ f H F HF γ_H Υ_H Υ_L ξ x g H_est S)
    (hxStar : gradient f xStar = 0)
    (hGrad : GradNoiseMomentBound P ℱ f xStar x g q_g C_g1 C_g2) (hq2 : 2 ≤ q_g)
    (hSketch : SketchAssumption P ℱ g H_est B S μ_S γ_S Υ_S 1)
    (htraj : IsOnlineNewtonTrajectory ℱ μ_S B₀ (stepSize C_φ φ) x g H_est B S)
    (hB₀s : B₀.IsSymm) (hB₀ : γ_H • 1 ≤ B₀ ∧ B₀ ≤ Υ_H • 1)
    (hCφ : 0 < C_φ) (hφ1 : 1 / 2 < φ) (hφ2 : φ ≤ 1)
    (hx0 : Integrable (fun ω ↦ ‖x 0 ω - xStar‖ ^ q_g) P) (hτ : 2 ≤ τ)
    (hτ_cond : ∀ t, ∀ᵐ ω ∂P, (τ : ℝ) *
      (1 - Real.sqrt (sketchParamMu μ_S (B t ω) / sketchParamNu μ_S (B t ω))) ^ (τ - 2) ≤
        γ_H / (4 * Υ_H)) :
    ∀ᵐ ω ∂P, Tendsto (fun t ↦
        P[fun ω' ↦ Matrix.vecMulVec (newtonNoise μ_S τ f x g B S t ω').ofLp
          (newtonNoise μ_S τ f x g B S t ω').ofLp | ℱ t] ω)
      atTop (𝓝 (sketchedNoiseCov μ_ξ μ_S τ H F xStar)) := by
  have : IsProbabilityMeasure μ_ξ := hModel.1
  have : IsProbabilityMeasure μ_S := hSketch.1
  have hf := hModel.2.1.1
  have hγH := hf.1; have hΥH := hγH.trans hf.2.1; have hγS := hSketch.2.1
  have hBs_star := (hf.2.2.2.1.2 xStar).2
  obtain ⟨hx_meas, hH_meas, hB_meas⟩ := measurable_traj_of_sampleModel hModel htraj
    (fun i ↦ (hSketch.2.2.2.2.2.2 i).2.2.1)
  obtain ⟨_, _, hGrad2⟩ := gradNoiseMomentBound_two_of_sampleModel hModel hxStar hGrad hq2 hx_meas
  have hInt0 := integrable_objGap_zero_of_rpow hf hxStar htraj.1 hq2 hx0
  have hZstar_lo : γ_S • 1 ≤ expectedSketchProj μ_S (H xStar) id :=
    expectedSketchProj_xStar_lo_of_onlineNewton hf hxStar hGrad2 hSketch htraj hB₀s hB₀
      hH_meas hModel.hessianEst_bounds (fun t ↦ condExp_hessianEst_ae_eq hModel (hx_meas t))
      hCφ hφ1 hφ2 hInt0 hτ hτ_cond
  have hx_ae := (tendsto_iterate_ae_of_onlineNewton hf hxStar hGrad2 hSketch htraj hB₀s hB₀
    hH_meas hModel.hessianEst_bounds hCφ hφ1 hφ2 hInt0 hτ hτ_cond).2
  have hJ1_ae := (tendsto_condSandwichCov_ae hModel hxStar hGrad hq2 hSketch htraj hB₀s hB₀
    hCφ hφ1 hφ2 hx0 hτ hτ_cond).2
  have hLemB7 := tendsto_condExp_centered_sketchMarginalOp_sandwich_ae hModel hxStar hGrad hq2
    hSketch htraj hB₀s hB₀ hCφ hφ1 hφ2 hx0 hτ hτ_cond
  have hB_bd : ∀ t ω, (B t ω).IsSymm ∧ γ_H • 1 ≤ B t ω ∧ IsUnit (B t ω) := fun t ω ↦ by
    have hb := hessianAvg_bounds hγH hf.2.1.le hB₀s hB₀
      (fun i ↦ hModel.hessianEst_bounds i ω) t
    rw [← htraj.2.1 t ω] at hb
    exact ⟨hb.1, hb.2.1, hb.2.2.2.2.1⟩
  have hK_half : ∀ t, ∀ᵐ ω ∂P, ‖sketchExpectedMarginalOp μ_S τ (B t ω)‖ ≤ 1 / 2 := fun t ↦ by
    filter_upwards [(hSketch.2.2.2.2.2.2 t).2.2.2.2, hτ_cond t] with ω hZl hτw
    refine (norm_sketchExpectedMarginalOp_le_of_tau_cond (hB_bd t ω).1 hγS hγH hΥH hZl hτ
      hτw).trans ?_
    rw [div_le_div_iff₀ (by positivity) zero_lt_two]; linarith [hf.2.1]
  have hx0_sq : Integrable (fun ω ↦ ‖x 0 ω - xStar‖ ^ (2 : ℝ)) P := by
    refine ((integrable_const (1 : ℝ)).add hx0).mono'
      ((((htraj.1.mono (ℱ.le 0) le_rfl).sub measurable_const).norm).pow_const
        (2 : ℝ)).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) 2), Real.rpow_two]
    exact sq_le_one_add_rpow (norm_nonneg _) hq2
  have hx_sq_all := integrable_norm_iterate_sub_rpow hf hxStar hGrad2 hSketch htraj hB₀s hB₀
    hH_meas hModel.hessianEst_bounds hx0_sq
  obtain ⟨_, _, _, _, hθ_mom⟩ := condExp_norm_newtonNoise_rpow_le hf hxStar hGrad2 hSketch
    hx_meas hB_meas (fun t ↦ Eventually.of_forall fun ω ↦ (hB_bd t ω).1)
    (fun t ↦ Eventually.of_forall fun ω ↦ (hB_bd t ω).2.1) hK_half hx_sq_all
  let ν := Measure.pi fun _ : Fin τ ↦ μ_S
  let Φ_cov : (EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ) →
      (Ξ × (Fin τ → Matrix (Fin d) (Fin s) ℝ)) → Matrix (Fin d) (Fin d) ℝ :=
    fun q r ↦ Matrix.vecMulVec (newtonNoiseSampleMap μ_S τ f F q r).ofLp
      (newtonNoiseSampleMap μ_S τ f F q r).ofLp
  have hΦ_cov_m : Measurable (Function.uncurry Φ_cov) := by
    have hθm := measurable_uncurry_newtonNoiseSampleMap (μ_S := μ_S) (τ := τ)
      hf.2.2.2.1.continuous_gradient hModel.2.2.1
    exact measurable_vecMulVec hθm hθm
  have hL2_star := hModel.memLp_two_grad_xStar hGrad hq2 htraj.1
  have hdecomp_all : ∀ᵐ ω ∂P, ∀ t,
      P[fun ω' ↦ Matrix.vecMulVec (newtonNoise μ_S τ f x g B S t ω').ofLp
          (newtonNoise μ_S τ f x g B S t ω').ofLp | ℱ t] ω =
        (1 - sketchExpectedMarginalOp μ_S τ (B t ω)) *
            condSandwichCov P ℱ f x g B t ω *
            (1 - sketchExpectedMarginalOp μ_S τ (B t ω)) +
          P[fun ω' ↦
            (sketchMarginalOpOfTuple μ_S τ (B t ω') (fun j ↦ S t j ω') -
                sketchExpectedMarginalOp μ_S τ (B t ω')) *
              condSandwichCov P ℱ f x g B t ω' *
              (sketchMarginalOpOfTuple μ_S τ (B t ω') (fun j ↦ S t j ω') -
                sketchExpectedMarginalOp μ_S τ (B t ω'))ᵀ | ℱ t] ω +
          ∫ S_t, centeredSandwichMap μ_S τ
            (B t ω, (B t ω)⁻¹ *
              Matrix.vecMulVec (gradient f (x t ω)).ofLp (gradient f (x t ω)).ofLp *
              (B t ω)⁻¹) S_t ∂ν := by
    refine ae_all_iff.mpr fun t ↦ ?_
    obtain ⟨hlaw_t, hind_t⟩ := hModel.law_and_indep_innovation hSketch t
    rcases hModel.2.2.2.2.2.2 t with ⟨hξ_m, _, _, _, hg_eq, _⟩
    have hv_m0 : Measurable[m0] (fun ω ↦ (ξ t ω, fun j : Fin τ ↦ S t j ω)) :=
      (hξ_m.mono (ℱ.le (t + 1)) le_rfl).prodMk
        (Measurable.of_eval fun j ↦ ((hSketch.2.2.2.2.2.2 t).2.2.1 j).mono (ℱ.le (t + 1)) le_rfl)
    have hu_m : Measurable[ℱ t] (fun ω ↦ (x t ω, B t ω)) := (hx_meas t).prodMk (hB_meas t)
    have hθ_eq : ∀ ω, newtonNoise μ_S τ f x g B S t ω =
        newtonNoiseSampleMap μ_S τ f F (x t ω, B t ω) (ξ t ω, fun j ↦ S t j ω) := fun ω ↦ by
      rw [newtonNoise_eq_simplified (hB_bd t ω).2.2, hg_eq ω]; rfl
    have hcov_eq : (fun ω' ↦ Matrix.vecMulVec (newtonNoise μ_S τ f x g B S t ω').ofLp
        (newtonNoise μ_S τ f x g B S t ω').ofLp) =
        fun ω' ↦ Φ_cov (x t ω', B t ω') (ξ t ω', fun j ↦ S t j ω') :=
      funext fun ω' ↦ by dsimp [Φ_cov]; rw [hθ_eq ω']
    have hΦ_int : Integrable (fun ω' ↦ Φ_cov (x t ω', B t ω')
        (ξ t ω', fun j ↦ S t j ω')) P := by
      refine (hθ_mom t).1.mono'
        (hΦ_cov_m.comp ((hu_m.mono (ℱ.le t) le_rfl).prodMk hv_m0)).aestronglyMeasurable
        (Eventually.of_forall fun ω' ↦ ?_)
      dsimp only [Φ_cov]; rw [← hθ_eq ω', Real.rpow_two]
      exact (opNorm_vecMulVec_mul_le _ _).trans_eq (sq _).symm
    rw [hcov_eq]
    filter_upwards [condExp_comp_indep_eq_integral (P := P) (m := ℱ t) (ℱ.le t) hu_m hv_m0 hind_t
      (Φ := Φ_cov) hΦ_cov_m.stronglyMeasurable hΦ_int,
      condGradNoiseCov_ae_eq_raw hModel hGrad hq2 (hx_meas t),
      condExp_centeredSandwich_ae_eq hSketch hγH (hB_meas t)
        (fun ω ↦ ⟨(hB_bd t ω).1, (hB_bd t ω).2.1⟩),
      (hSketch.2.2.2.2.2.2 t).2.2.2.2] with ω hce_θ hce_η hce_cent hZl
    rw [hce_θ, hlaw_t]
    have hΩ_eq : condSandwichCov P ℱ f x g B t ω =
        (B t ω)⁻¹ * (∫ z, Matrix.vecMulVec
          (gradient (fun u ↦ F u z) (x t ω) - gradient f (x t ω)).ofLp
          (gradient (fun u ↦ F u z) (x t ω) - gradient f (x t ω)).ofLp ∂μ_ξ) * (B t ω)⁻¹ := by
      rw [condSandwichCov_def, hce_η]
    have hfub := integral_newtonNoiseSampleMap_cov (τ := τ) hModel.2.1 hModel.2.2.1
      hModel.2.2.2.2.1 hL2_star hγS (hB_bd t ω).1 (hB_bd t ω).2.1 hZl hΩ_eq rfl
    dsimp only [Φ_cov]
    rw [hfub, ← hce_cent]
  set C_D : ℝ := 2 * sketchOpBound γ_S τ
  have hZ_all : ∀ᵐ ω ∂P, ∀ t, γ_S • 1 ≤ expectedSketchProj μ_S (B t ω) id :=
    ae_all_iff.mpr fun t ↦ (hSketch.2.2.2.2.2.2 t).2.2.2.2
  filter_upwards [hx_ae, hJ1_ae, hLemB7, hdecomp_all, hZ_all] with ω hxω hJ1ω hB7ω hdecω hZω
  have hrem_zero : Tendsto (fun t ↦
      ∫ S_t, centeredSandwichMap μ_S τ
        (B t ω, (B t ω)⁻¹ *
          Matrix.vecMulVec (gradient f (x t ω)).ofLp (gradient f (x t ω)).ofLp *
          (B t ω)⁻¹) S_t ∂ν) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hd0 : Tendsto (fun t ↦ ‖x t ω - xStar‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp hxω
    have hmaj : Tendsto (fun t ↦ (C_D / γ_H * Υ_H) ^ 2 * ‖x t ω - xStar‖ ^ 2) atTop (𝓝 0) := by
      simpa using (hd0.pow 2).const_mul ((C_D / γ_H * Υ_H) ^ 2)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_) hmaj
    rw [sub_zero]
    set M_g := (B t ω)⁻¹ *
      Matrix.vecMulVec (gradient f (x t ω)).ofLp (gradient f (x t ω)).ofLp * (B t ω)⁻¹
    have hMg_bd : ‖M_g‖ ≤ (1 / γ_H) ^ 2 * (Υ_H * ‖x t ω - xStar‖) ^ 2 := by
      have hBinv := norm_inv_le_of_smul_one_le hγH (hB_bd t ω).2.1
      have hglip : ‖gradient f (x t ω)‖ ≤ Υ_H * ‖x t ω - xStar‖ := by
        simpa only [hxStar, sub_zero] using gradient_lipschitz hf xStar (x t ω)
      have hvv : ‖Matrix.vecMulVec (gradient f (x t ω)).ofLp (gradient f (x t ω)).ofLp‖ ≤
          (Υ_H * ‖x t ω - xStar‖) ^ 2 :=
        ((opNorm_vecMulVec_mul_le _ _).trans_eq (sq _).symm).trans
          ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hglip)
      exact (norm_mul_mul_le hBinv hvv hBinv (by positivity) (by positivity)).trans_eq (by ring)
    exact ((integrable_centeredSandwichMap (τ := τ) (hB_bd t ω).1 hγS (hZω t) M_g).2).trans
      ((mul_le_mul_of_nonneg_left hMg_bd (sq_nonneg _)).trans_eq (by dsimp [C_D]; ring))
  have hsum_lim := (hJ1ω.add hB7ω).add hrem_zero
  rw [add_zero, ← sketchedNoiseCov_eq_add_centered hBs_star hγS hZstar_lo] at hsum_lim
  exact hsum_lim.congr fun t ↦ (hdecω t).symm

end MainLimits

end Papers.arxiv_2604_23436
