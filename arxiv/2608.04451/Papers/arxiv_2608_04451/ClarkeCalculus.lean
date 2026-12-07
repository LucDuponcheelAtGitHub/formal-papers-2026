module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gautam Neelakantan Memana, "A
   Counterexample to Fourier Alignment in Single-Neuron Modular Addition", arXiv:2608.04451v2,
   https://arxiv.org/abs/2608.04451v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_04451.Defs
public import PaperLib.Optimization.VariationalAnalysis.HilbertClarke
public import PaperLib.Analysis.ODE.DifferentialInclusion

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Clarke Calculus and Du–Hu–Lee Balance Invariant (`arXiv:2608.04451`)

Variational calculus and dynamical invariants for the single-neuron ReLU modular-addition
cross-entropy loss from `appendix.tex`: smooth single-example and
`smoothedLoss` gradients, slope monotonicity and convexity, local Lipschitz continuity and explicit
Clarke subdifferentials (`lem:app-kink`), Marchaud regularity, and Du–Hu–Lee balance invariant
(`lem:app-balance`). Local semiconvexity and Gronwall uniqueness appear in
`Papers.«arxiv-2608.04451».Semiconvexity`.

## Source correspondence

* `appendix.tex` (`\label{lem:app-kink}`, `\label{app:kink-subdiff}`, `\label{lem:app-balance}`,
  `\label{app:balance}`, `\label{app:udot}`–`\label{app:wdot}`)
-/

namespace Papers.arxiv_2608_04451

open Filter Function MeasureTheory ODE Set VariationalAnalysis
open Metric (ball ball_mem_nhds ball_subset_ball isOpen_ball mem_ball mem_ball_self)
open scoped InnerProductSpace NNReal Topology

public section

section SingleExampleDefs

/-- Single-gate ReLU cross-entropy loss at input `(a, b) ∈ C_p × C_p`. -/
noncomputable def gateLoss (p : ℕ) [NeZero p] (a b : ZMod p) (θ : ParamSpace p) : ℝ :=
  exampleLoss p (a + b) (act p θ a b) (wPart p θ)
/-- Smooth single-example cross-entropy loss on `WithLp 2 (ℝ × VecSpace p)`. -/
noncomputable def oneExampleLoss (p : ℕ) [NeZero p] (y : ZMod p)
    (q : WithLp 2 (ℝ × VecSpace p)) : ℝ := exampleLoss p y q.ofLp.1 q.ofLp.2
/-- ReLU-composed single-example loss $H_y(z, w) = \ell_y(\mathrm{ReLU}(z), w)$. -/
noncomputable def oneExampleReluLoss (p : ℕ) [NeZero p] (y : ZMod p)
    (q : WithLp 2 (ℝ × VecSpace p)) : ℝ := exampleLoss p y (Real.relu q.ofLp.1) q.ofLp.2
/-- Smooth gradient of `oneExampleLoss p y` in `WithLp 2 (ℝ × VecSpace p)`. -/
noncomputable def oneExampleGrad (p : ℕ) [NeZero p] (y : ZMod p)
    (q : WithLp 2 (ℝ × VecSpace p)) : WithLp 2 (ℝ × VecSpace p) :=
  WithLp.toLp 2 (lossSlope p y q.ofLp.1 q.ofLp.2, WithLp.toLp 2 fun c : ZMod p ↦
    q.ofLp.1 * (softmaxProb p q.ofLp.1 q.ofLp.2 c - if c = y then 1 else 0))
/-- Continuous linear map extracting `(preact p θ a b, wPart p θ)`. -/
noncomputable def gateAffineMap (p : ℕ) [NeZero p] (a b : ZMod p) :
    ParamSpace p →L[ℝ] WithLp 2 (ℝ × VecSpace p) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (VecSpace p)).symm.toContinuousLinearMap.comp
    ((((EuclideanSpace.proj a).comp (uPart p)) +
      ((EuclideanSpace.proj b).comp (vPart p))).prod (wPart p))
/-- Smoothed single-gate gradient contribution for activation value `h` and derivative `h'`. -/
noncomputable def smoothedGateGrad (p : ℕ) [NeZero p] (a b : ZMod p) (h h' : ℝ)
    (w : VecSpace p) : ParamSpace p :=
  ((p : ℝ) ^ 2)⁻¹ • mkParam p ((h' * lossSlope p (a + b) h w) • eVec p a)
    ((h' * lossSlope p (a + b) h w) • eVec p b)
    (WithLp.toLp 2 fun c : ZMod p ↦ h * (softmaxProb p h w c - if c = a + b then 1 else 0))
/-- Assembled per-gate Clarke subgradient with zero-kink selection coefficient `α a b ∈ [0, 1]`. -/
noncomputable def gateSubgrad (p : ℕ) [NeZero p] (θ : ParamSpace p)
    (α : ZMod p → ZMod p → ℝ) (a b : ZMod p) : ParamSpace p :=
  if 0 < preact p θ a b then gateGrad p a b (preact p θ a b) (wPart p θ)
  else if preact p θ a b = 0 then
    ((p : ℝ) ^ 2)⁻¹ • mkParam p ((α a b * kinkSlope p (a + b) (wPart p θ)) • eVec p a)
      ((α a b * kinkSlope p (a + b) (wPart p θ)) • eVec p b) 0
  else 0

end SingleExampleDefs

section SingleExampleLemmas

variable {p : ℕ} [NeZero p]

/-- Definitional formula for `gateLoss`. -/
theorem gateLoss_def (a b : ZMod p) (θ : ParamSpace p) :
    gateLoss p a b θ = exampleLoss p (a + b) (act p θ a b) (wPart p θ) := by rfl
/-- Full-table loss equals the uniform average of `gateLoss` over all `(a, b)`. -/
theorem lossFun_eq_sum_gateLoss (θ : ParamSpace p) : lossFun p θ =
    ((p : ℝ) ^ 2)⁻¹ * ∑ a : ZMod p, ∑ b : ZMod p, gateLoss p a b θ := by
  simp only [lossFun_def, gateLoss_def]
/-- Nonnegativity of `gateLoss`. -/
theorem gateLoss_nonneg (a b : ZMod p) (θ : ParamSpace p) : 0 ≤ gateLoss p a b θ :=
  exampleLoss_nonneg (a + b) (act p θ a b) (wPart p θ)
/-- Continuity of `exampleLoss p y` in `(h, w)`. -/
@[fun_prop] theorem continuous_exampleLoss (y : ZMod p) :
    Continuous (fun q : ℝ × VecSpace p ↦ exampleLoss p y q.1 q.2) := by
  simp_rw [exampleLoss_def]; exact (Real.continuousOn_log.comp_continuous (by fun_prop) fun q ↦
    by simp [(sum_exp_pos q.1 q.2).ne']).sub (by fun_prop)
/-- Continuity of `gateLoss p a b`. -/
@[fun_prop] theorem continuous_gateLoss (a b : ZMod p) : Continuous (gateLoss p a b) := by
  change Continuous fun θ ↦ gateLoss p a b θ; simp_rw [gateLoss_def]
  exact (continuous_exampleLoss (a + b)).comp ((continuous_act a b).prodMk (wPart p).continuous)
/-- On `preact p θ a b ≤ 0`, `gateLoss` takes the constant value `Real.log p`. -/
theorem gateLoss_eq_log_of_nonpos {θ : ParamSpace p} {a b : ZMod p} (h : preact p θ a b ≤ 0) :
    gateLoss p a b θ = Real.log p := by rw [gateLoss_def, act_def, Real.relu_of_nonpos h]; simp
/-- On `0 ≤ preact p θ a b`, `gateLoss` agrees with the smooth preactivated loss. -/
theorem gateLoss_eq_of_nonneg {θ : ParamSpace p} {a b : ZMod p} (h : 0 ≤ preact p θ a b) :
    gateLoss p a b θ = exampleLoss p (a + b) (preact p θ a b) (wPart p θ) := by
  rw [gateLoss_def, act_def, Real.relu_of_nonneg h]
/-- Definitional formula for `oneExampleLoss`. -/
theorem oneExampleLoss_def (y : ZMod p) (q : WithLp 2 (ℝ × VecSpace p)) :
    oneExampleLoss p y q = exampleLoss p y q.ofLp.1 q.ofLp.2 := by rfl
/-- Evaluation of `oneExampleLoss` on `WithLp.toLp 2 (h, w)`. -/
@[simp] theorem oneExampleLoss_toLp (y : ZMod p) (h : ℝ) (w : VecSpace p) :
    oneExampleLoss p y (WithLp.toLp 2 (h, w)) = exampleLoss p y h w := by rfl
/-- Definitional formula for `oneExampleReluLoss`. -/
theorem oneExampleReluLoss_def (y : ZMod p) (q : WithLp 2 (ℝ × VecSpace p)) :
    oneExampleReluLoss p y q = exampleLoss p y (Real.relu q.ofLp.1) q.ofLp.2 := by rfl
/-- Evaluation of `oneExampleReluLoss` on `WithLp.toLp 2 (z, w)`. -/
@[simp] theorem oneExampleReluLoss_toLp (y : ZMod p) (z : ℝ) (w : VecSpace p) :
    oneExampleReluLoss p y (WithLp.toLp 2 (z, w)) = exampleLoss p y (Real.relu z) w := by rfl
/-- On `q.ofLp.1 ≤ 0`, `oneExampleReluLoss` equals `Real.log p`. -/
theorem oneExampleReluLoss_of_nonpos {y : ZMod p} {q : WithLp 2 (ℝ × VecSpace p)}
    (hq : q.ofLp.1 ≤ 0) : oneExampleReluLoss p y q = Real.log p := by
  rw [oneExampleReluLoss_def, Real.relu_of_nonpos hq, exampleLoss_zero]
/-- On `0 ≤ q.ofLp.1`, `oneExampleReluLoss` agrees with `oneExampleLoss`. -/
theorem oneExampleReluLoss_of_nonneg {y : ZMod p} {q : WithLp 2 (ℝ × VecSpace p)}
    (hq : 0 ≤ q.ofLp.1) : oneExampleReluLoss p y q = oneExampleLoss p y q := by
  rw [oneExampleReluLoss_def, oneExampleLoss_def, Real.relu_of_nonneg hq]
/-- Definitional formula for `oneExampleGrad`. -/
theorem oneExampleGrad_def (y : ZMod p) (q : WithLp 2 (ℝ × VecSpace p)) :
    oneExampleGrad p y q = WithLp.toLp 2 (lossSlope p y q.ofLp.1 q.ofLp.2, WithLp.toLp 2 fun c ↦
      q.ofLp.1 * (softmaxProb p q.ofLp.1 q.ofLp.2 c - if c = y then 1 else 0)) := by rfl
/-- Evaluation of `oneExampleGrad` on `WithLp.toLp 2 (h, w)`. -/
@[simp] theorem oneExampleGrad_toLp (y : ZMod p) (h : ℝ) (w : VecSpace p) :
    oneExampleGrad p y (WithLp.toLp 2 (h, w)) = WithLp.toLp 2 (lossSlope p y h w,
      WithLp.toLp 2 fun c : ZMod p ↦ h * (softmaxProb p h w c - if c = y then 1 else 0)) := by rfl
/-- Evaluation of `gateAffineMap`. -/
@[simp] theorem gateAffineMap_apply (a b : ZMod p) (θ : ParamSpace p) :
    gateAffineMap p a b θ = WithLp.toLp 2 (preact p θ a b, wPart p θ) := by
  apply (WithLp.equiv 2 (ℝ × VecSpace p)).injective; ext <;> simp [gateAffineMap, preact_def]
/-- Relating `gateLoss` and `oneExampleReluLoss` via `gateAffineMap`. -/
theorem gateLoss_eq_oneExampleReluLoss_comp (a b : ZMod p) (θ : ParamSpace p) :
    gateLoss p a b θ = oneExampleReluLoss p (a + b) (gateAffineMap p a b θ) := by
  rw [gateLoss_def, oneExampleReluLoss_def, gateAffineMap_apply, act_def, WithLp.ofLp_toLp]
/-- Adjoint identity for `gateAffineMap`. -/
theorem inner_gateAffineMap_eq (a b : ZMod p) (ξ : WithLp 2 (ℝ × VecSpace p)) (θ : ParamSpace p) :
    ⟪ξ, gateAffineMap p a b θ⟫_ℝ =
      ⟪mkParam p (ξ.ofLp.1 • eVec p a) (ξ.ofLp.1 • eVec p b) ξ.ofLp.2, θ⟫_ℝ := by
  rw [WithLp.prod_inner_apply, gateAffineMap_apply, inner_eq_parts, uPart_mkParam, vPart_mkParam,
    wPart_mkParam, real_inner_smul_left, real_inner_smul_left, inner_eVec_left, inner_eVec_left]
  simp only [preact_def, RCLike.inner_apply, conj_trivial]; ring
/-- Definitional formula for `smoothedGateGrad`. -/
theorem smoothedGateGrad_def (a b : ZMod p) (h h' : ℝ) (w : VecSpace p) :
    smoothedGateGrad p a b h h' w = ((p : ℝ) ^ 2)⁻¹ • mkParam p
      ((h' * lossSlope p (a + b) h w) • eVec p a) ((h' * lossSlope p (a + b) h w) • eVec p b)
      (WithLp.toLp 2 fun c : ZMod p ↦
        h * (softmaxProb p h w c - if c = a + b then 1 else 0)) := by rfl
/-- At unit derivative `h' = 1`, `smoothedGateGrad` reduces to `gateGrad`. -/
@[simp] theorem smoothedGateGrad_one (a b : ZMod p) (h : ℝ) (w : VecSpace p) :
    smoothedGateGrad p a b h 1 w = gateGrad p a b h w := by
  simp [smoothedGateGrad_def, gateGrad_def]
/-- Definitional formula for `gateSubgrad`. -/
theorem gateSubgrad_def (θ : ParamSpace p) (α : ZMod p → ZMod p → ℝ) (a b : ZMod p) :
    gateSubgrad p θ α a b =
      if 0 < preact p θ a b then gateGrad p a b (preact p θ a b) (wPart p θ)
      else if preact p θ a b = 0 then
        ((p : ℝ) ^ 2)⁻¹ • mkParam p ((α a b * kinkSlope p (a + b) (wPart p θ)) • eVec p a)
          ((α a b * kinkSlope p (a + b) (wPart p θ)) • eVec p b) 0
      else 0 := by rfl
/-- Continuity of `softmaxProb` in `(h, w)`. -/
@[fun_prop] theorem continuous_softmaxProb (c : ZMod p) :
    Continuous (fun q : WithLp 2 (ℝ × VecSpace p) ↦ softmaxProb p q.ofLp.1 q.ofLp.2 c) := by
  simp_rw [softmaxProb_def]
  exact Continuous.div (by fun_prop) (by fun_prop) fun q ↦ (sum_exp_pos q.ofLp.1 q.ofLp.2).ne'
/-- Continuity of `lossSlope p y` in `(h, w)`. -/
@[fun_prop] theorem continuous_lossSlope (y : ZMod p) :
    Continuous (fun q : WithLp 2 (ℝ × VecSpace p) ↦ lossSlope p y q.ofLp.1 q.ofLp.2) := by
  simp_rw [lossSlope_def]; fun_prop
/-- Continuity of `kinkSlope p y` on `VecSpace p`. -/
@[fun_prop] theorem continuous_kinkSlope (y : ZMod p) : Continuous (kinkSlope p y) := by
  change Continuous fun w ↦ kinkSlope p y w; simp_rw [kinkSlope_def]
  exact continuous_meanWeight.sub (EuclideanSpace.proj y).continuous
/-- Continuity of `oneExampleGrad p y`. -/
@[fun_prop] theorem continuous_oneExampleGrad (y : ZMod p) : Continuous (oneExampleGrad p y) := by
  change Continuous fun q ↦ oneExampleGrad p y q; simp_rw [oneExampleGrad_def]; fun_prop
/-- Strict Fréchet derivative of `oneExampleLoss p y` at any `(h, w)`. -/
theorem hasStrictFDerivAt_oneExampleLoss (y : ZMod p) (q : WithLp 2 (ℝ × VecSpace p)) :
    HasStrictFDerivAt (oneExampleLoss p y) (innerSL ℝ (oneExampleGrad p y q)) q := by
  let E := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (VecSpace p)).toContinuousLinearMap
  let F := (ContinuousLinearMap.fst ℝ ℝ (VecSpace p)).comp E
  let W : ZMod p → WithLp 2 (ℝ × VecSpace p) →L[ℝ] ℝ :=
    fun c ↦ (EuclideanSpace.proj c).comp ((ContinuousLinearMap.snd ℝ ℝ (VecSpace p)).comp E)
  have hsub := ((HasStrictFDerivAt.fun_sum fun c _ ↦ ((F.hasStrictFDerivAt (x := q)).mul
    ((W c).hasStrictFDerivAt (x := q))).exp).log (sum_exp_pos q.ofLp.1 q.ofLp.2).ne').sub
    ((F.hasStrictFDerivAt (x := q)).mul ((W y).hasStrictFDerivAt (x := q)))
  refine (hsub.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ ?_)).congr_fderiv ?_
  · simp [oneExampleLoss_def, exampleLoss_def, F, W, E]
  · ext d
    have hF : ∀ x : WithLp 2 (ℝ × VecSpace p), F x = x.ofLp.1 := fun _ ↦ rfl
    have hW : ∀ (c : ZMod p) (x : WithLp 2 (ℝ × VecSpace p)), W c x = x.ofLp.2 c := fun _ _ ↦ rfl
    simp only [FunLike.coe_sub, Pi.sub_apply, Pi.mul_apply, smul_apply, FunLike.coe_sum,
      Finset.sum_apply, add_apply, smul_eq_mul, innerSL_apply_apply, WithLp.prod_inner_apply,
      oneExampleGrad_def, hF, hW, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      lossSlope_def, softmaxProb_def]
    set den : ℝ := ∑ x : ZMod p, Real.exp (q.ofLp.1 * q.ofLp.2 x)
    simp only [Finset.mul_sum, Finset.sum_sub_distrib, div_eq_mul_inv, mul_sub, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [Finset.sum_congr rfl (fun c _ ↦ show den⁻¹ * (Real.exp (q.ofLp.1 * q.ofLp.2 c) *
      (q.ofLp.1 * d.ofLp.2 c + q.ofLp.2 c * d.ofLp.1)) = d.ofLp.1 * (Real.exp (q.ofLp.1 *
      q.ofLp.2 c) * den⁻¹ * q.ofLp.2 c) + d.ofLp.2 c * (q.ofLp.1 * (Real.exp (q.ofLp.1 *
      q.ofLp.2 c) * den⁻¹)) by ring), Finset.sum_add_distrib]; ring
/-- Strict Fréchet derivative of `gateLoss p a b` on the active open region `0 < preact`. -/
theorem hasStrictFDerivAt_gateLoss_of_pos {a b : ZMod p} {θ : ParamSpace p}
    (hpos : 0 < preact p θ a b) : HasStrictFDerivAt (gateLoss p a b)
      (innerSL ℝ ((p : ℝ) ^ 2 • gateGrad p a b (preact p θ a b) (wPart p θ))) θ := by
  have hev : (fun θ' ↦ oneExampleLoss p (a + b) (gateAffineMap p a b θ')) =ᶠ[𝓝 θ]
      gateLoss p a b := by
    filter_upwards [(isOpen_lt continuous_const (continuous_preact a b)).mem_nhds hpos] with θ' hθ'
    rw [gateLoss_eq_of_nonneg hθ'.le, oneExampleLoss_def, gateAffineMap_apply, WithLp.ofLp_toLp]
  refine (((hasStrictFDerivAt_oneExampleLoss (a + b) (gateAffineMap p a b θ)).comp θ
    (gateAffineMap p a b).hasStrictFDerivAt).congr_of_eventuallyEq hev).congr_fderiv ?_
  ext δ; simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply]
  rw [inner_gateAffineMap_eq, oneExampleGrad_def, gateAffineMap_apply, WithLp.ofLp_toLp,
    WithLp.ofLp_toLp, gateGrad_def, smul_smul,
    mul_inv_cancel₀ (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne p))), one_smul]
/-- Strict Fréchet derivative of `gateLoss p a b` on `preact p θ a b < 0`. -/
theorem hasStrictFDerivAt_gateLoss_of_neg {a b : ZMod p} {θ : ParamSpace p}
    (hneg : preact p θ a b < 0) :
    HasStrictFDerivAt (gateLoss p a b) (0 : ParamSpace p →L[ℝ] ℝ) θ := by
  refine (hasStrictFDerivAt_const (Real.log p) θ).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_lt (continuous_preact a b) continuous_const).mem_nhds hneg] with θ' hθ'
  exact (gateLoss_eq_log_of_nonpos hθ'.le).symm
private noncomputable def reluLift {p : ℕ}
    (q : WithLp 2 (ℝ × VecSpace p)) : WithLp 2 (ℝ × VecSpace p) :=
  WithLp.toLp 2 (Real.relu q.ofLp.1, q.ofLp.2)
private lemma norm_reluLift_sub_le (q₁ q₂ : WithLp 2 (ℝ × VecSpace p)) :
    ‖reluLift q₁ - reluLift q₂‖ ≤ ‖q₁ - q₂‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
    WithLp.prod_norm_sq_eq_of_L2]
  simp only [reluLift, WithLp.sub_fst, WithLp.sub_snd, WithLp.toLp_fst, WithLp.toLp_snd,
    Real.norm_eq_abs, sq_abs]
  exact add_le_add (sq_le_sq.mpr (Real.abs_relu_sub_relu_le q₁.ofLp.1 q₂.ofLp.1)) le_rfl
private lemma hasStrictFDerivAt_zero_comp_nonexp {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : F → ℝ} {g : E → F} {x₀ : E}
    (hf : HasStrictFDerivAt f (0 : F →L[ℝ] ℝ) (g x₀)) (hg : ∀ x y, ‖g x - g y‖ ≤ ‖x - y‖) :
    HasStrictFDerivAt (fun x ↦ f (g x)) (0 : E →L[ℝ] ℝ) x₀ := by
  rw [HasStrictFDerivAt, hasFDerivAtFilter_iff_isLittleO, Asymptotics.isLittleO_iff] at hf ⊢
  intro c hc; obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hf hc)
  refine Metric.mem_nhds_iff.mpr ⟨r, hr, fun ⟨p₁, p₂⟩ hpq ↦ ?_⟩
  rw [mem_ball, Prod.dist_eq, dist_eq_norm, dist_eq_norm] at hpq; have hp := max_lt_iff.mp hpq
  have hbd : |f (g p₁) - f (g p₂)| ≤ c * ‖g p₁ - g p₂‖ := by
    have hmem : (g p₁, g p₂) ∈ ball (g x₀, g x₀) r := by
      rw [mem_ball, Prod.dist_eq, dist_eq_norm, dist_eq_norm]
      exact max_lt ((hg p₁ x₀).trans_lt hp.1) ((hg p₂ x₀).trans_lt hp.2)
    simpa [Real.norm_eq_abs] using hball hmem
  simpa [Real.norm_eq_abs] using hbd.trans (mul_le_mul_of_nonneg_left (hg p₁ p₂) hc.le)
/-- At `kinkSlope p y w = 0`, `oneExampleReluLoss p y` is strictly differentiable at `(0, w)`. -/
theorem hasStrictFDerivAt_oneExampleReluLoss_of_kink_zero (y : ZMod p) {w : VecSpace p}
    (hγ : kinkSlope p y w = 0) :
    HasStrictFDerivAt (oneExampleReluLoss p y)
      (0 : WithLp 2 (ℝ × VecSpace p) →L[ℝ] ℝ) (WithLp.toLp 2 (0, w)) := by
  let q₀ : WithLp 2 (ℝ × VecSpace p) := WithLp.toLp 2 (0, w)
  have hgrad0 : oneExampleGrad p y q₀ = 0 := by
    rw [oneExampleGrad_toLp, lossSlope_zero, hγ]
    apply (WithLp.equiv 2 (ℝ × VecSpace p)).injective; ext <;> simp
  have hf := hasStrictFDerivAt_oneExampleLoss y q₀
  rw [hgrad0, map_zero, show q₀ = reluLift q₀ from by simp [reluLift, q₀]] at hf
  exact (hasStrictFDerivAt_zero_comp_nonexp hf norm_reluLift_sub_le).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)
/-- At a zero-slope kink `preact = 0` and `kinkSlope = 0`, `gateLoss p a b` has strict fderiv
`0`. -/
theorem hasStrictFDerivAt_gateLoss_of_kink_zero {a b : ZMod p} {θ : ParamSpace p}
    (hz : preact p θ a b = 0) (hγ : kinkSlope p (a + b) (wPart p θ) = 0) :
    HasStrictFDerivAt (gateLoss p a b) (0 : ParamSpace p →L[ℝ] ℝ) θ := by
  have h1 : HasStrictFDerivAt (oneExampleReluLoss p (a + b))
      (0 : WithLp 2 (ℝ × VecSpace p) →L[ℝ] ℝ) (gateAffineMap p a b θ) := by
    rw [gateAffineMap_apply, hz]; exact hasStrictFDerivAt_oneExampleReluLoss_of_kink_zero (a + b) hγ
  have hcomp := h1.comp θ (gateAffineMap p a b).hasStrictFDerivAt
  rw [ContinuousLinearMap.zero_comp] at hcomp
  exact hcomp.congr_of_eventuallyEq
    (Eventually.of_forall fun θ' ↦ (gateLoss_eq_oneExampleReluLoss_comp a b θ').symm)
/-- Fréchet derivative of `smoothedLoss p σ` for any `σ` differentiable at every gate preact. -/
theorem hasFDerivAt_smoothedLoss {σ σ' : ℝ → ℝ} {θ : ParamSpace p}
    (hσ : ∀ a b : ZMod p, HasDerivAt σ (σ' (preact p θ a b)) (preact p θ a b)) :
    HasFDerivAt (smoothedLoss p σ) (innerSL ℝ (∑ a : ZMod p, ∑ b : ZMod p,
      smoothedGateGrad p a b (σ (preact p θ a b)) (σ' (preact p θ a b)) (wPart p θ))) θ := by
  have hterm : ∀ a b : ZMod p, HasFDerivAt
      (fun θ' ↦ exampleLoss p (a + b) (σ (preact p θ' a b)) (wPart p θ'))
      (innerSL ℝ ((p : ℝ) ^ 2 • smoothedGateGrad p a b
        (σ (preact p θ a b)) (σ' (preact p θ a b)) (wPart p θ))) θ := fun a b ↦ by
    let Lpre : ParamSpace p →L[ℝ] ℝ :=
      ((EuclideanSpace.proj a).comp (uPart p)) + ((EuclideanSpace.proj b).comp (vPart p))
    have hg₁ : HasFDerivAt (fun θ' ↦ σ (preact p θ' a b)) (σ' (preact p θ a b) • Lpre) θ :=
      (hσ a b).comp_hasFDerivAt θ ((by ext θ'; rw [preact_def]; rfl :
        (fun θ' : ParamSpace p ↦ preact p θ' a b) = Lpre) ▸ Lpre.hasFDerivAt)
    have hΦ : HasFDerivAt (fun θ' ↦ WithLp.toLp 2 (σ (preact p θ' a b), wPart p θ'))
        ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (VecSpace p)).symm.toContinuousLinearMap.comp
          ((σ' (preact p θ a b) • Lpre).prod (wPart p))) θ :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (VecSpace p)).symm.toContinuousLinearMap
        |>.hasFDerivAt.comp θ (hg₁.prodMk (wPart p).hasFDerivAt)
    refine ((hasStrictFDerivAt_oneExampleLoss (a + b) _).hasFDerivAt.comp θ hΦ).congr_fderiv ?_
    ext δ; have hp2 : (p : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne p))
    simp only [Lpre, ContinuousLinearMap.comp_apply, innerSL_apply_apply, WithLp.prod_inner_apply,
      oneExampleGrad_def, smoothedGateGrad_def, inner_eq_parts, uPart_mkParam, vPart_mkParam,
      wPart_mkParam, smul_smul, mul_inv_cancel₀ hp2, one_smul, ContinuousLinearEquiv.coe_coe,
      WithLp.prodContinuousLinearEquiv_symm_apply, ContinuousLinearMap.prod_apply, smul_apply,
      add_apply, smul_eq_mul, real_inner_smul_left, inner_eVec_left]
    change σ' (preact p θ a b) * (uPart p δ a + vPart p δ b) *
      lossSlope p (a + b) (σ (preact p θ a b)) (wPart p θ) + _ = _; ring
  have hsum := (HasFDerivAt.fun_sum (u := Finset.univ) fun a _ ↦
    HasFDerivAt.fun_sum (u := Finset.univ) fun b _ ↦ hterm a b).const_mul ((p : ℝ) ^ 2)⁻¹
  refine (hsum.congr_of_eventuallyEq (Eventually.of_forall fun θ' ↦
    smoothedLoss_def σ θ')).congr_fderiv ?_
  ext δ; have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply, innerSL_apply_apply, smul_eq_mul,
    sum_inner, real_inner_smul_left, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by field_simp [hp]
private lemma hasDerivAt_sum_exp (h : ℝ) (w : VecSpace p) :
    HasDerivAt (fun t : ℝ ↦ ∑ c : ZMod p, Real.exp (t * w c))
      (∑ c : ZMod p, Real.exp (h * w c) * w c) h := HasDerivAt.fun_sum fun c _ ↦ by
  simpa only [id_eq, one_mul, mul_comm (w c)] using ((hasDerivAt_id h).mul_const (w c)).exp
/-- Scalar derivative of `h ↦ exampleLoss p y h w` equals `lossSlope p y h w`. -/
theorem hasDerivAt_exampleLoss (y : ZMod p) (h : ℝ) (w : VecSpace p) :
    HasDerivAt (fun t : ℝ ↦ exampleLoss p y t w) (lossSlope p y h w) h := by
  have hsub := ((hasDerivAt_sum_exp h w).log (sum_exp_pos h w).ne').sub
    (by simpa only [id_eq, one_mul] using (hasDerivAt_id h).mul_const (w y))
  rw [show ((fun t : ℝ ↦ Real.log (∑ c : ZMod p, Real.exp (t * w c))) - fun t ↦ t * w y) =
      fun t : ℝ ↦ exampleLoss p y t w by ext t; simp [exampleLoss_def]] at hsub
  refine hsub.congr_deriv ?_; simp only [lossSlope_def, softmaxProb_def, Finset.sum_div]
  exact congrArg (· - w y) (Finset.sum_congr rfl fun c _ ↦ by ring)
/-- Scalar derivative of `h ↦ lossSlope p y h w` equals the softmax-weighted variance of `w`. -/
theorem hasDerivAt_lossSlope (y : ZMod p) (h : ℝ) (w : VecSpace p) :
    HasDerivAt (fun t : ℝ ↦ lossSlope p y t w) (∑ c : ZMod p, softmaxProb p h w c *
      (w c - ∑ d : ZMod p, softmaxProb p h w d * w d) ^ 2) h := by
  let S : ℝ → ℝ := fun t ↦ ∑ c : ZMod p, Real.exp (t * w c)
  let N : ℝ → ℝ := fun t ↦ ∑ c : ZMod p, Real.exp (t * w c) * w c
  have hS : HasDerivAt S (N h) h := hasDerivAt_sum_exp h w
  have hN : HasDerivAt N (∑ c : ZMod p, Real.exp (h * w c) * (w c) ^ 2) h :=
    HasDerivAt.fun_sum fun c _ ↦ by simpa only [id_eq, one_mul, mul_assoc, ← sq] using
      ((hasDerivAt_id h).mul_const (w c)).exp.mul_const (w c)
  have hdiv := (hN.div hS (sum_exp_pos h w).ne').sub_const (w y)
  rw [show (fun t : ℝ ↦ (N / S) t - w y) = fun t : ℝ ↦ lossSlope p y t w by
      ext t; simp only [Pi.div_apply, lossSlope_def, softmaxProb_def, N, S, Finset.sum_div]
      exact congrArg (· - w y) (Finset.sum_congr rfl fun c _ ↦ by ring)] at hdiv
  refine hdiv.congr_deriv ?_; set m : ℝ := ∑ d : ZMod p, softmaxProb p h w d * w d
  have h2 : ∑ c : ZMod p, softmaxProb p h w c * (2 * w c * m) = 2 * m ^ 2 := by
    rw [Finset.sum_congr rfl (fun _ _ ↦ show softmaxProb p h w _ * (2 * w _ * m) =
      (2 * m) * (softmaxProb p h w _ * w _) by ring), ← Finset.mul_sum]; change 2 * m * m = _; ring
  have hvar : ∑ c : ZMod p, softmaxProb p h w c * (w c - m) ^ 2 =
      (∑ c : ZMod p, softmaxProb p h w c * w c ^ 2) - m ^ 2 := by
    simp_rw [sub_sq, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, sum_softmaxProb]; linarith [h2]
  have hm : m = N h / S h := by
    simp only [m, softmaxProb_def, N, S, Finset.sum_div]
    exact Finset.sum_congr rfl fun c _ ↦ by ring
  have hsq : ∑ c : ZMod p, softmaxProb p h w c * w c ^ 2 =
      (∑ c : ZMod p, Real.exp (h * w c) * w c ^ 2) / S h := by
    simp only [softmaxProb_def, S, Finset.sum_div]; exact Finset.sum_congr rfl fun c _ ↦ by ring
  rw [hvar, hm, hsq]; have hS0 : S h ≠ 0 := (sum_exp_pos h w).ne'; field_simp [hS0]
/-- `h ↦ lossSlope p y h w` is monotone nondecreasing on `ℝ`. -/
theorem monotone_lossSlope (y : ZMod p) (w : VecSpace p) :
    Monotone (fun h : ℝ ↦ lossSlope p y h w) :=
  monotone_of_deriv_nonneg (fun h ↦ (hasDerivAt_lossSlope y h w).differentiableAt) fun h ↦ by
    rw [(hasDerivAt_lossSlope y h w).deriv]
    exact Finset.sum_nonneg fun c _ ↦ mul_nonneg (softmaxProb_pos h w c).le (sq_nonneg _)
/-- For `0 ≤ h`, `lossSlope p y h w` dominates `kinkSlope p y w`. -/
theorem kinkSlope_le_lossSlope_of_nonneg (y : ZMod p) {h : ℝ} (hh : 0 ≤ h) (w : VecSpace p) :
    kinkSlope p y w ≤ lossSlope p y h w := by
  simpa only [lossSlope_zero] using monotone_lossSlope y w hh
private lemma continuousOn_exampleLoss_fst (y : ZMod p) (w : VecSpace p) (s : Set ℝ) :
    ContinuousOn (fun u : ℝ ↦ exampleLoss p y u w) s :=
  (continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_exampleLoss y x w).continuousAt).continuousOn
/-- `h ↦ exampleLoss p y h w` is convex on `ℝ`. -/
theorem convexOn_exampleLoss (y : ZMod p) (w : VecSpace p) :
    ConvexOn ℝ univ (fun h : ℝ ↦ exampleLoss p y h w) := by
  rw [convexOn_iff_slope_mono_adjacent]; refine ⟨convex_univ, fun a b c _ _ hab hbc ↦ ?_⟩
  obtain ⟨c₁, hc₁, h1⟩ := exists_hasDerivAt_eq_slope _ (fun u ↦ lossSlope p y u w) hab
    (continuousOn_exampleLoss_fst y w _) fun x _ ↦ hasDerivAt_exampleLoss y x w
  obtain ⟨c₂, hc₂, h2⟩ := exists_hasDerivAt_eq_slope _ (fun u ↦ lossSlope p y u w) hbc
    (continuousOn_exampleLoss_fst y w _) fun x _ ↦ hasDerivAt_exampleLoss y x w
  rw [← h1, ← h2]; exact monotone_lossSlope y w (hc₁.2.le.trans hc₂.1.le)
/-- Global tangent lower bound `Real.log p + h * kinkSlope p y w ≤ exampleLoss p y h w`. -/
theorem exampleLoss_ge_log_add_mul_kinkSlope (y : ZMod p) (h : ℝ) (w : VecSpace p) :
    Real.log p + h * kinkSlope p y w ≤ exampleLoss p y h w := by
  rcases lt_trichotomy 0 h with hpos | rfl | hneg
  · obtain ⟨c, hc₁, hsl⟩ := exists_hasDerivAt_eq_slope _ (fun u ↦ lossSlope p y u w) hpos
      (continuousOn_exampleLoss_fst y w _) fun x _ ↦ hasDerivAt_exampleLoss y x w
    rw [exampleLoss_zero, sub_zero, eq_div_iff hpos.ne'] at hsl
    nlinarith [kinkSlope_le_lossSlope_of_nonneg y hc₁.1.le w]
  · simp
  · obtain ⟨c, hc₁, hsl⟩ := exists_hasDerivAt_eq_slope _ (fun u ↦ lossSlope p y u w) hneg
      (continuousOn_exampleLoss_fst y w _) fun x _ ↦ hasDerivAt_exampleLoss y x w
    rw [exampleLoss_zero, zero_sub, eq_div_iff (neg_ne_zero.mpr hneg.ne)] at hsl
    have hle : lossSlope p y c w ≤ kinkSlope p y w := by
      simpa only [lossSlope_zero] using monotone_lossSlope y w hc₁.2.le
    nlinarith

end SingleExampleLemmas

section ClarkeSubdiffResults

variable {p : ℕ} [NeZero p]

private lemma isLocallyLipschitzAt_of_hasStrictFDerivAt' {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} {L : E →L[ℝ] ℝ} {x : E} (hf : HasStrictFDerivAt f L x) :
    IsLocallyLipschitzAt f x := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hf.isLittleO.bound zero_lt_one)
  refine ⟨‖L‖ + 1, by positivity, ball x r, ball_mem_nhds x hr, fun y hy z hz ↦ ?_⟩
  have hbd : |f y - f z - L (y - z)| ≤ ‖y - z‖ := by
    have hm : (y, z) ∈ ball (x, x) r := by rw [mem_ball, Prod.dist_eq]; exact max_lt hy hz
    simpa [Real.norm_eq_abs] using hball hm
  have h1 := abs_add_le (f y - f z - L (y - z)) (L (y - z)); rw [sub_add_cancel] at h1
  have h2 : |L (y - z)| ≤ ‖L‖ * ‖y - z‖ := by simpa [Real.norm_eq_abs] using L.le_opNorm (y - z)
  linarith
private lemma continuous_reluLift :
    Continuous (reluLift : WithLp 2 (ℝ × VecSpace p) → WithLp 2 (ℝ × VecSpace p)) :=
  Metric.continuous_iff.mpr fun _ ε hε ↦ ⟨ε, hε, fun _ h ↦ (norm_reluLift_sub_le _ _).trans_lt h⟩
/-- Local Lipschitz continuity of `oneExampleLoss p y` at every point. -/
theorem isLocallyLipschitzAt_oneExampleLoss (y : ZMod p) (q : WithLp 2 (ℝ × VecSpace p)) :
    IsLocallyLipschitzAt (oneExampleLoss p y) q :=
  isLocallyLipschitzAt_of_hasStrictFDerivAt' (hasStrictFDerivAt_oneExampleLoss y q)
/-- Local Lipschitz continuity of `oneExampleReluLoss p y` at every point. -/
theorem isLocallyLipschitzAt_oneExampleReluLoss (y : ZMod p) (q : WithLp 2 (ℝ × VecSpace p)) :
    IsLocallyLipschitzAt (oneExampleReluLoss p y) q := by
  obtain ⟨K, hK, U, hU, hlip⟩ := isLocallyLipschitzAt_oneExampleLoss y (reluLift q)
  exact ⟨K, hK, reluLift ⁻¹' U, continuous_reluLift.continuousAt.preimage_mem_nhds hU,
    fun _ h₁ _ h₂ ↦ (hlip _ h₁ _ h₂).trans (mul_le_mul_of_nonneg_left (norm_reluLift_sub_le _ _)
      hK)⟩
/-- Local Lipschitz continuity of `gateLoss p a b` at every parameter vector. -/
theorem isLocallyLipschitzAt_gateLoss (a b : ZMod p) (θ : ParamSpace p) :
    IsLocallyLipschitzAt (gateLoss p a b) θ := by
  obtain ⟨K, hK, U, hU, hlip⟩ :=
    isLocallyLipschitzAt_oneExampleReluLoss (a + b) (gateAffineMap p a b θ)
  let A := gateAffineMap p a b
  refine ⟨K * ‖A‖, mul_nonneg hK (norm_nonneg _), A ⁻¹' U,
    A.continuous.continuousAt.preimage_mem_nhds hU, fun θ₁ h₁ θ₂ h₂ ↦ ?_⟩
  simp_rw [gateLoss_eq_oneExampleReluLoss_comp]; refine (hlip _ h₁ _ h₂).trans ?_; rw [← map_sub]
  exact (mul_le_mul_of_nonneg_left (A.le_opNorm _) hK).trans_eq (mul_assoc _ _ _).symm
private lemma isLocallyLipschitzAt_finset_sum {E ι : Type*} [SeminormedAddCommGroup E]
    (s : Finset ι) {f : ι → E → ℝ} {x : E} (hf : ∀ i ∈ s, IsLocallyLipschitzAt (f i) x) :
    IsLocallyLipschitzAt (fun y ↦ ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, le_rfl, univ, univ_mem, fun _ _ _ _ ↦ by simp⟩
  | insert i s hi ih =>
    rw [show (fun y ↦ ∑ j ∈ insert i s, f j y) = f i + fun y ↦ ∑ j ∈ s, f j y from
      funext fun y ↦ Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
/-- Local Lipschitz continuity of `lossFun p` at every parameter vector. -/
theorem isLocallyLipschitzAt_lossFun (θ : ParamSpace p) : IsLocallyLipschitzAt (lossFun p) θ := by
  obtain ⟨K, hK, U, hU, hlip⟩ := isLocallyLipschitzAt_finset_sum Finset.univ fun a _ ↦
    isLocallyLipschitzAt_finset_sum Finset.univ fun b _ ↦ isLocallyLipschitzAt_gateLoss a b θ
  refine ⟨|((p : ℝ) ^ 2)⁻¹| * K, mul_nonneg (abs_nonneg _) hK, U, hU, fun y hy z hz ↦ ?_⟩
  simp_rw [lossFun_eq_sum_gateLoss, ← mul_sub, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hlip y hy z hz) (abs_nonneg _)
private lemma oneExampleGrad_zero_eq (y : ZMod p) (w : VecSpace p) :
    oneExampleGrad p y (WithLp.toLp 2 (0, w)) = WithLp.toLp 2 (kinkSlope p y w, 0) := by
  rw [oneExampleGrad_toLp, lossSlope_zero]; apply (WithLp.equiv 2 (ℝ × VecSpace p)).injective
  ext <;> simp
private lemma mul_relu_sub_le_max {γ z₁ z₂ t d : ℝ} (ht : 0 < t) (hz : z₂ = z₁ + t * d) :
    γ * (Real.relu z₂ - Real.relu z₁) ≤ t * max (γ * d) 0 := by
  subst hz; have hab := abs_le.mp (Real.abs_relu_sub_relu_le (z₁ + t * d) z₁)
  rw [add_sub_cancel_left] at hab
  have h1 := le_max_left (γ * d) 0; have h2 := le_max_right (γ * d) 0
  rcases le_total 0 d with hd | hd
  · have h0 := sub_nonneg.mpr (Real.relu_mono (by nlinarith : z₁ ≤ z₁ + t * d))
    rw [abs_of_nonneg (mul_nonneg ht.le hd)] at hab; rcases le_total 0 γ with hγ | hγ <;> nlinarith
  · have h0 := sub_nonpos.mpr (Real.relu_mono (by nlinarith : z₁ + t * d ≤ z₁))
    rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos ht.le hd)] at hab
    rcases le_total 0 γ with hγ | hγ <;> nlinarith
private lemma ereal_limsup_le_of_eventually_le' {α : Type*} {l : Filter α} [l.NeBot]
    {u : α → EReal} {b : EReal} (h : ∀ᶠ x in l, u x ≤ b) : limsup u l ≤ b := by
  refine le_of_le_of_eq ?_ (limsup_const (f := l) b); rw [limsup_eq, limsup_eq]
  exact sInf_le_sInf fun _ hc ↦ (h.and hc).mono fun _ ⟨h₁, h₂⟩ ↦ h₁.trans h₂
private lemma limsup_comp_le_of_tendsto' {α β : Type*} {l : Filter α} {l' : Filter β}
    {Φ : α → β} (hΦ : Tendsto Φ l l') (g : β → EReal) : limsup (fun x ↦ g (Φ x)) l ≤ limsup g l' :=
  by rw [limsup_eq, limsup_eq]; exact sInf_le_sInf fun _ ha ↦ hΦ.eventually ha
private lemma le_clarkeDirDeriv_of_tendsto {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x u d : E} {l : ℝ}
    (ht : Tendsto (fun t : ℝ ↦ (f (x + t • u + t • d) - f (x + t • u)) / t) (𝓝[>] 0) (𝓝 l)) :
    (l : EReal) ≤ clarkeDirDeriv f x d := by
  have hlim0 : Tendsto (fun t : ℝ ↦ x + t • u) (𝓝 (0 : ℝ)) (𝓝 x) := by
    simpa using (by fun_prop : Continuous fun t : ℝ ↦ x + t • u).tendsto 0
  have h := limsup_comp_le_of_tendsto'
    ((hlim0.mono_left (nhdsWithin_le_nhds (s := Ioi 0))).prodMk tendsto_id)
    (fun pq : E × ℝ ↦ (((f (pq.1 + pq.2 • d) - f pq.1) / pq.2 : ℝ) : EReal))
  dsimp only [id_eq] at h
  rwa [show limsup (fun t : ℝ ↦ (((f (x + t • u + t • d) - f (x + t • u)) / t : ℝ) : EReal))
    (𝓝[>] 0) = (l : EReal) from ((continuous_coe_real_ereal.tendsto l).comp ht).limsup_eq] at h
/-- Exact Clarke directional derivative of `oneExampleReluLoss p y` at `(0, w₀)`. -/
theorem clarkeDirDeriv_oneExampleReluLoss_zero (y : ZMod p) (w₀ : VecSpace p)
    (d : WithLp 2 (ℝ × VecSpace p)) :
    clarkeDirDeriv (oneExampleReluLoss p y) (WithLp.toLp 2 (0, w₀)) d =
      ((max (kinkSlope p y w₀ * d.ofLp.1) 0 : ℝ) : EReal) := by
  let q₀ : WithLp 2 (ℝ × VecSpace p) := WithLp.toLp 2 (0, w₀); let γ := kinkSlope p y w₀
  obtain ⟨K, hK⟩ := isLocallyLipschitzAt_oneExampleReluLoss y q₀
  have hfix : reluLift q₀ = q₀ := by simp [reluLift, q₀]
  have hgrad0 : oneExampleGrad p y q₀ = WithLp.toLp 2 (γ, 0) := oneExampleGrad_zero_eq y w₀
  have hstrict : ∀ ε > 0, ∃ r > 0, ∀ p₁ ∈ ball q₀ r, ∀ p₂ ∈ ball q₀ r,
      |oneExampleLoss p y p₁ - oneExampleLoss p y p₂ - γ * (p₁.ofLp.1 - p₂.ofLp.1)| ≤
        ε * ‖p₁ - p₂‖ := fun ε hε ↦ by
    obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp
      ((hasStrictFDerivAt_oneExampleLoss y q₀).isLittleO.bound hε)
    refine ⟨r, hr, fun p₁ h₁ p₂ h₂ ↦ ?_⟩
    have hm : (p₁, p₂) ∈ ball (q₀, q₀) r := by rw [mem_ball, Prod.dist_eq]; exact max_lt h₁ h₂
    have herr := hb hm
    have hin : innerSL ℝ (oneExampleGrad p y q₀) (p₁ - p₂) = γ * (p₁.ofLp.1 - p₂.ofLp.1) := by
      rw [innerSL_apply_apply, hgrad0, WithLp.prod_inner_apply]; simp [RCLike.inner_apply, mul_comm]
    dsimp only [mem_ofPred_eq] at herr; rw [hin] at herr; rwa [Real.norm_eq_abs] at herr
  have hle : clarkeDirDeriv (oneExampleReluLoss p y) q₀ d ≤ ((max (γ * d.ofLp.1) 0 : ℝ) : EReal) :=
    by
      rw [← hK.coe_toReal_clarkeDirDeriv d, EReal.coe_le_coe_iff]
      refine le_of_forall_pos_le_add fun ε hε ↦ EReal.coe_le_coe_iff.mp ?_
      rw [hK.coe_toReal_clarkeDirDeriv d, clarkeDirDeriv_def]
      obtain ⟨r, hr, hst⟩ := hstrict (ε / (‖d‖ + 1)) (by positivity)
      refine ereal_limsup_le_of_eventually_le' ?_
      filter_upwards [prod_mem_prod (ball_mem_nhds q₀ (half_pos hr))
        (Ioo_mem_nhdsGT (div_pos hr (by positivity : 0 < 2 * (‖d‖ + 1))))] with pq ⟨hq, ht0, ht1⟩
      have hq_n : ‖pq.1 - q₀‖ < r / 2 := by simpa [mem_ball, dist_eq_norm] using hq
      have h2 : ‖pq.2 • d‖ < r / 2 := by
        rw [norm_smul, Real.norm_of_nonneg ht0.le]
        have hm : pq.2 * (‖d‖ + 1) < r / 2 :=
          (lt_div_iff₀ (by positivity : 0 < ‖d‖ + 1)).mp (div_mul_eq_div_div r 2 (‖d‖ + 1) ▸ ht1)
        exact (mul_le_mul_of_nonneg_left (by linarith) ht0.le).trans_lt hm
      have hqd_n : ‖pq.1 + pq.2 • d - q₀‖ < r := by
        rw [show pq.1 + pq.2 • d - q₀ = pq.2 • d + (pq.1 - q₀) by abel]
        exact (norm_add_le _ _).trans_lt ((add_lt_add h2 hq_n).trans_eq (add_halves r))
      let x₁ := reluLift pq.1; let x₂ := reluLift (pq.1 + pq.2 • d)
      have hx₂ : x₂ ∈ ball q₀ r := mem_ball.mpr <| by
        rw [dist_eq_norm, ← hfix]; exact (norm_reluLift_sub_le (pq.1 + pq.2 • d) q₀).trans_lt hqd_n
      have hx₁ : x₁ ∈ ball q₀ r := mem_ball.mpr <| by
        rw [dist_eq_norm, ← hfix]
        exact (norm_reluLift_sub_le pq.1 q₀).trans_lt (hq_n.trans (half_lt_self hr))
      have herr := hst x₂ hx₂ x₁ hx₁
      have hnr : ‖x₂ - x₁‖ ≤ pq.2 * ‖d‖ := (norm_reluLift_sub_le _ _).trans
        (by rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0.le])
      have herr_bd : ε / (‖d‖ + 1) * ‖x₂ - x₁‖ ≤ pq.2 * ε := by
        refine (mul_le_mul_of_nonneg_left hnr (by positivity)).trans ?_
        rw [← mul_assoc, mul_comm (ε / (‖d‖ + 1)) pq.2, mul_assoc]
        exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right zero_le_one) (by positivity)).trans_eq
            (div_mul_cancel₀ ε (by positivity))) ht0.le
      have hmain := mul_relu_sub_le_max (γ := γ) ht0 (z₁ := pq.1.ofLp.1)
        (z₂ := pq.1.ofLp.1 + pq.2 * d.ofLp.1) (d := d.ofLp.1) rfl
      change |oneExampleReluLoss p y (pq.1 + pq.2 • d) - oneExampleReluLoss p y pq.1 -
        γ * (Real.relu (pq.1.ofLp.1 + pq.2 * d.ofLp.1) - Real.relu pq.1.ofLp.1)| ≤ _ at herr
      rw [EReal.coe_le_coe_iff, div_le_iff₀ ht0]; linarith [(abs_le.mp herr).2]
  have h0_ge : (0 : EReal) ≤ clarkeDirDeriv (oneExampleReluLoss p y) q₀ d := by
    refine le_clarkeDirDeriv_of_tendsto (u := WithLp.toLp 2 (-1 - |d.ofLp.1|, 0))
      (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with t (_ : 0 < t)
    rw [oneExampleReluLoss_of_nonpos (by simp [q₀]; nlinarith [le_abs_self d.fst]),
      oneExampleReluLoss_of_nonpos (by simp [q₀]; nlinarith [abs_nonneg d.fst]), sub_self, zero_div]
  have hγ_ge : ((γ * d.ofLp.1 : ℝ) : EReal) ≤ clarkeDirDeriv (oneExampleReluLoss p y) q₀ d := by
    let u₂ : WithLp 2 (ℝ × VecSpace p) := WithLp.toLp 2 (1 + |d.ofLp.1|, 0)
    refine le_clarkeDirDeriv_of_tendsto (u := u₂) ?_; rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨r, hr, hst⟩ := hstrict (ε / (‖d‖ + 1)) (by positivity)
    filter_upwards [Ioo_mem_nhdsGT (div_pos hr (by positivity : 0 < ‖u₂‖ + ‖d‖ + 1))] with
      t ⟨ht0, ht1⟩
    let q₁ := q₀ + t • u₂
    have ht_lt : t * (‖u₂‖ + ‖d‖ + 1) < r := (lt_div_iff₀ (by positivity)).mp ht1
    have hq₁d : q₁ + t • d ∈ ball q₀ r := mem_ball.mpr <| by
      rw [dist_eq_norm, show q₁ + t • d - q₀ = t • u₂ + t • d by simp [q₁]; abel]
      refine (norm_add_le _ _).trans_lt ?_; rw [norm_smul, norm_smul, Real.norm_of_nonneg ht0.le]
      exact (le_of_eq (by ring : t * ‖u₂‖ + t * ‖d‖ = t * (‖u₂‖ + ‖d‖ + 1) - t)).trans_lt
        (by linarith)
    have hq₁ : q₁ ∈ ball q₀ r := mem_ball.mpr <| by
      rw [dist_eq_norm, show q₁ - q₀ = t • u₂ by simp [q₁], norm_smul, Real.norm_of_nonneg ht0.le]
      exact (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg d]) ht0.le).trans_lt ht_lt
    have herr := hst (q₁ + t • d) hq₁d q₁ hq₁
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0.le] at herr
    rw [Real.dist_eq, oneExampleReluLoss_of_nonneg (by simp [q₀, u₂]; nlinarith [neg_abs_le d.fst]),
      oneExampleReluLoss_of_nonneg (by simp [q₀, u₂]; nlinarith [abs_nonneg d.fst]),
      show (oneExampleLoss p y (q₁ + t • d) - oneExampleLoss p y q₁) / t - γ * d.ofLp.1 =
        (oneExampleLoss p y (q₁ + t • d) - oneExampleLoss p y q₁ -
          γ * ((q₁ + t • d).ofLp.1 - q₁.ofLp.1)) / t by simp; field_simp,
      abs_div, abs_of_pos ht0, div_lt_iff₀ ht0]
    have hlt : ε / (‖d‖ + 1) * (t * ‖d‖) < ε * t := by
      rw [show ε * t = ε / (‖d‖ + 1) * (t * (‖d‖ + 1)) by field_simp]
      exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left (lt_add_one _) ht0)
        (div_pos hε (by positivity))
    exact herr.trans_lt hlt
  rcases le_total (γ * d.ofLp.1) 0 with hgd | hgd
  · exact le_antisymm hle (by rwa [max_eq_right hgd, EReal.coe_zero])
  · exact le_antisymm hle (by rwa [max_eq_left hgd])
/-- Exact Clarke subdifferential of `oneExampleReluLoss p y` at `(0, w₀)` (`lem:app-kink`). -/
theorem clarkeGradSubdiff_oneExampleReluLoss_zero (y : ZMod p) (w₀ : VecSpace p) :
    clarkeGradSubdiff (oneExampleReluLoss p y) (WithLp.toLp 2 (0, w₀)) =
      {ξ | ∃ α ∈ Icc (0 : ℝ) 1, ξ = WithLp.toLp 2 (α * kinkSlope p y w₀, 0)} := by
  ext ξ; rw [mem_clarkeGradSubdiff_iff_forall_inner_le]
  simp only [clarkeDirDeriv_oneExampleReluLoss_zero, EReal.coe_le_coe_iff, mem_ofPred_eq]
  let γ := kinkSlope p y w₀; constructor
  · intro h
    have h2 : ξ.ofLp.2 = 0 := by
      have hd := h (WithLp.toLp 2 (0, ξ.ofLp.2)); rw [WithLp.prod_inner_apply] at hd
      simp only [RCLike.inner_apply, conj_trivial, mul_zero, zero_mul, zero_add, max_self,
        real_inner_self_eq_norm_sq] at hd
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hd (sq_nonneg _)))
    have hpos : ξ.ofLp.1 ≤ max γ 0 := by
      have hd := h (WithLp.toLp 2 (1, 0)); rw [WithLp.prod_inner_apply] at hd; simpa using hd
    have hneg : -ξ.ofLp.1 ≤ max (-γ) 0 := by
      have hd := h (WithLp.toLp 2 (-1, 0)); rw [WithLp.prod_inner_apply] at hd
      simpa [mul_neg] using hd
    have hmk : ∀ α : ℝ, ξ.ofLp.1 = α * γ → ξ = WithLp.toLp 2 (α * γ, 0) := fun α hα ↦ by
      apply (WithLp.equiv 2 (ℝ × VecSpace p)).injective; ext1 <;> [exact hα; exact h2]
    rcases lt_trichotomy γ 0 with hlt | heq | hgt
    · rw [max_eq_right hlt.le] at hpos; rw [max_eq_left (by linarith)] at hneg
      exact ⟨ξ.ofLp.1 / γ, ⟨div_nonneg_of_nonpos hpos hlt.le, (div_le_iff_of_neg hlt).mpr
        (by linarith)⟩, hmk _ (div_mul_cancel₀ _ hlt.ne).symm⟩
    · simp only [heq, neg_zero, max_self] at hpos hneg
      exact ⟨0, ⟨le_rfl, zero_le_one⟩, hmk 0 (by rw [zero_mul]; linarith)⟩
    · rw [max_eq_left hgt.le] at hpos; rw [max_eq_right (by linarith)] at hneg
      exact ⟨ξ.ofLp.1 / γ, ⟨div_nonneg (by linarith) hgt.le, (div_le_one hgt).mpr hpos⟩,
        hmk _ (div_mul_cancel₀ _ hgt.ne').symm⟩
  · rintro ⟨α, ⟨hα0, hα1⟩, rfl⟩ d; rw [WithLp.prod_inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, inner_zero_left, add_zero]
    change d.ofLp.1 * (α * γ) ≤ max (γ * d.ofLp.1) 0
    rw [show d.ofLp.1 * (α * γ) = α * (γ * d.ofLp.1) by ring]
    rcases le_total (γ * d.ofLp.1) 0 with hgd | hgd
    · exact (mul_nonpos_of_nonneg_of_nonpos hα0 hgd).trans (le_max_right _ _)
    · exact (mul_le_of_le_one_left hgd hα1).trans (le_max_left _ _)
private lemma tendsto_right_diff_of_hasFDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {L : E →L[ℝ] ℝ} {x d : E} (hf : HasFDerivAt f L x) :
    Tendsto (fun t : ℝ ↦ (f (x + t • d) - f x) / t) (𝓝[>] 0) (𝓝 (L d)) := by
  have hl : HasDerivAt (fun t : ℝ ↦ f (x + t • d)) (L d) 0 := by
    have ha : HasDerivAt (fun t : ℝ ↦ x + t • d) d 0 := by
      convert ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add x <;> simp
    convert (by simpa only [zero_smul, add_zero] using hf :
      HasFDerivAt f L (x + (0 : ℝ) • d)).comp_hasDerivAt 0 ha; simp
  refine ((hasDerivAt_iff_tendsto_slope.mp hl).comp (tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_id.mono_left nhdsWithin_le_nhds,
      eventually_of_mem self_mem_nhdsWithin fun _ (h : 0 < _) ↦ h.ne'⟩)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (_ : 0 < t); simp [slope_def_module, div_eq_inv_mul]
/-- Ordinary right directional derivative of `oneExampleReluLoss p y` at `(0, w₀)`. -/
theorem tendsto_oneExampleReluLoss_dirDeriv_zero (y : ZMod p) (w₀ : VecSpace p)
    (d : WithLp 2 (ℝ × VecSpace p)) :
    Tendsto (fun t : ℝ ↦ (oneExampleReluLoss p y (WithLp.toLp 2 (0, w₀) + t • d) -
        oneExampleReluLoss p y (WithLp.toLp 2 (0, w₀))) / t)
      (𝓝[>] 0) (𝓝 (kinkSlope p y w₀ * max d.ofLp.1 0)) := by
  let q₀ : WithLp 2 (ℝ × VecSpace p) := WithLp.toLp 2 (0, w₀)
  rcases le_or_gt d.ofLp.1 0 with hd | hd
  · rw [max_eq_right hd, mul_zero]; refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (_ : 0 < t)
    rw [oneExampleReluLoss_of_nonpos (by change 0 + t * d.ofLp.1 ≤ 0; nlinarith),
      oneExampleReluLoss_of_nonpos (by simp), sub_self, zero_div]
  · rw [max_eq_left hd.le]
    have hlim := tendsto_right_diff_of_hasFDerivAt
      (hasStrictFDerivAt_oneExampleLoss y q₀).hasFDerivAt (d := d)
    have hval : innerSL ℝ (oneExampleGrad p y q₀) d = kinkSlope p y w₀ * d.ofLp.1 := by
      rw [innerSL_apply_apply, oneExampleGrad_zero_eq, WithLp.prod_inner_apply]
      simp [RCLike.inner_apply, mul_comm]
    rw [hval] at hlim; refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (_ : 0 < t)
    rw [oneExampleReluLoss_of_nonneg (by change 0 ≤ 0 + t * d.ofLp.1; nlinarith),
      oneExampleReluLoss_of_nonneg (by simp)]
/-- When `0 ≤ kinkSlope p y w₀`, `oneExampleReluLoss p y` is Clarke regular at `(0, w₀)`. -/
theorem tendsto_oneExampleReluLoss_clarkeDirDeriv_zero (y : ZMod p) {w₀ : VecSpace p}
    (hγ : 0 ≤ kinkSlope p y w₀) (d : WithLp 2 (ℝ × VecSpace p)) :
    Tendsto (fun t : ℝ ↦ (((oneExampleReluLoss p y (WithLp.toLp 2 (0, w₀) + t • d) -
        oneExampleReluLoss p y (WithLp.toLp 2 (0, w₀))) / t : ℝ) : EReal))
      (𝓝[>] 0) (𝓝 (clarkeDirDeriv (oneExampleReluLoss p y) (WithLp.toLp 2 (0, w₀)) d)) := by
  rw [clarkeDirDeriv_oneExampleReluLoss_zero,
    show max (kinkSlope p y w₀ * d.ofLp.1) 0 = kinkSlope p y w₀ * max d.ofLp.1 0 by
      rcases le_total 0 d.ofLp.1 with hd | hd
      · rw [max_eq_left hd, max_eq_left (mul_nonneg hγ hd)]
      · rw [max_eq_right hd, mul_zero, max_eq_right (mul_nonpos_of_nonneg_of_nonpos hγ hd)]]
  exact (continuous_coe_real_ereal.tendsto _).comp (tendsto_oneExampleReluLoss_dirDeriv_zero y w₀ d)
private noncomputable def gateRightInv (a : ZMod p) :
    WithLp 2 (ℝ × VecSpace p) →L[ℝ] ParamSpace p :=
  LinearMap.mkContinuous
    { toFun := fun q ↦ mkParam p (q.ofLp.1 • eVec p a) 0 q.ofLp.2
      map_add' := fun _ _ ↦ by
        rw [WithLp.ofLp_add, Prod.fst_add, Prod.snd_add, add_smul, ← mkParam_add, add_zero]
      map_smul' := fun _ _ ↦ by
        rw [WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_smul,
          ← mkParam_smul, smul_zero, RingHom.id_apply] } 1
    (fun q ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_mkParam,
        WithLp.prod_norm_sq_eq_of_L2, norm_smul, norm_eVec, mul_one, norm_zero,
        zero_pow two_ne_zero, add_zero]; rfl)
private lemma gateAffineMap_gateRightInv (a b : ZMod p) (q : WithLp 2 (ℝ × VecSpace p)) :
    gateAffineMap p a b (gateRightInv a q) = q := by
  apply (WithLp.equiv 2 (ℝ × VecSpace p)).injective
  ext1 <;> [simp [gateAffineMap_apply, gateRightInv, preact_def, eVec_apply];
    (ext c; simp [gateAffineMap_apply, gateRightInv])]
/-- Clarke directional derivative invariance along `gateAffineMap`. -/
theorem clarkeDirDeriv_comp_gateAffineMap (a b : ZMod p) (θ δ : ParamSpace p) :
    clarkeDirDeriv (gateLoss p a b) θ δ = clarkeDirDeriv (oneExampleReluLoss p (a + b))
      (gateAffineMap p a b θ) (gateAffineMap p a b δ) := by
  let A := gateAffineMap p a b; let R := gateRightInv (p := p) a
  rw [show gateLoss p a b = fun θ' ↦ oneExampleReluLoss p (a + b) (A θ') from
    funext (gateLoss_eq_oneExampleReluLoss_comp a b), clarkeDirDeriv_def, clarkeDirDeriv_def]
  have h1 : Tendsto (fun pq : ParamSpace p × ℝ ↦ (A pq.1, pq.2))
      (𝓝 θ ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (A θ) ×ˢ 𝓝[>] (0 : ℝ)) :=
    (A.continuous.continuousAt.tendsto.comp tendsto_fst).prodMk tendsto_snd
  have hc0 : Tendsto (fun q : WithLp 2 (ℝ × VecSpace p) ↦ θ + R (q - A θ)) (𝓝 (A θ)) (𝓝 θ) := by
    simpa using (by fun_prop : Continuous fun q ↦ θ + R (q - A θ)).tendsto (A θ)
  have h2 : Tendsto (fun qr : WithLp 2 (ℝ × VecSpace p) × ℝ ↦ (θ + R (qr.1 - A θ), qr.2))
      (𝓝 (A θ) ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 θ ×ˢ 𝓝[>] (0 : ℝ)) := (hc0.comp tendsto_fst).prodMk tendsto_snd
  refine le_antisymm (le_of_eq_of_le ?_ (limsup_comp_le_of_tendsto' h1 _))
    (le_of_eq_of_le ?_ (limsup_comp_le_of_tendsto' h2 _))
  · congr 1; ext pq; simp only [A, map_add, map_smul]
  · congr 1; ext qr; simp only [A, R, map_add, map_sub, map_smul, gateAffineMap_gateRightInv,
      add_sub_cancel]
/-- On `0 < preact p θ a b`, `clarkeGradSubdiff (gateLoss p a b) θ` is the active singleton. -/
theorem clarkeGradSubdiff_gateLoss_pos {a b : ZMod p} {θ : ParamSpace p}
    (hpos : 0 < preact p θ a b) : clarkeGradSubdiff (gateLoss p a b) θ =
      {(p : ℝ) ^ 2 • gateGrad p a b (preact p θ a b) (wPart p θ)} :=
  (hasStrictFDerivAt_gateLoss_of_pos hpos).clarkeGradSubdiff_eq_singleton
/-- On `preact p θ a b < 0`, `clarkeGradSubdiff (gateLoss p a b) θ = {0}`. -/
theorem clarkeGradSubdiff_gateLoss_neg {a b : ZMod p} {θ : ParamSpace p}
    (hneg : preact p θ a b < 0) : clarkeGradSubdiff (gateLoss p a b) θ = {0} := by
  have h := hasStrictFDerivAt_gateLoss_of_neg hneg; rw [← map_zero (innerSL ℝ)] at h
  exact h.clarkeGradSubdiff_eq_singleton
/-- Explicit Clarke subdifferential of `gateLoss p a b` at a zero-preact kink (`lem:app-kink`). -/
theorem clarkeGradSubdiff_gateLoss_zero {a b : ZMod p} {θ : ParamSpace p}
    (hz : preact p θ a b = 0) :
    clarkeGradSubdiff (gateLoss p a b) θ = {ξ | ∃ α ∈ Icc (0 : ℝ) 1, ξ = mkParam p
      ((α * kinkSlope p (a + b) (wPart p θ)) • eVec p a)
      ((α * kinkSlope p (a + b) (wPart p θ)) • eVec p b) 0} := by
  let γ := kinkSlope p (a + b) (wPart p θ)
  ext ξ; rw [mem_clarkeGradSubdiff_iff_forall_inner_le]
  simp only [clarkeDirDeriv_comp_gateAffineMap, gateAffineMap_apply, hz,
    clarkeDirDeriv_oneExampleReluLoss_zero, EReal.coe_le_coe_iff, mem_ofPred_eq]
  constructor
  · intro h
    have hq : WithLp.toLp 2 (uPart p ξ a, wPart p ξ) ∈
        clarkeGradSubdiff (oneExampleReluLoss p (a + b)) (WithLp.toLp 2 (0, wPart p θ)) := by
      rw [mem_clarkeGradSubdiff_iff_forall_inner_le]; intro d
      rw [clarkeDirDeriv_oneExampleReluLoss_zero, EReal.coe_le_coe_iff]
      have hd := h (gateRightInv a d)
      have hpre : preact p (gateRightInv a d) a b = d.ofLp.1 := by
        simp [gateRightInv, preact_def, eVec_apply]
      have hin : ⟪WithLp.toLp 2 (uPart p ξ a, wPart p ξ), d⟫_ℝ = ⟪ξ, gateRightInv a d⟫_ℝ := by
        rw [WithLp.prod_inner_apply, inner_eq_parts]
        simp [gateRightInv, real_inner_smul_right, inner_eVec_right, RCLike.inner_apply, mul_comm]
      rwa [hpre, ← hin] at hd
    rw [clarkeGradSubdiff_oneExampleReluLoss_zero] at hq; obtain ⟨α, hα, hq_eq⟩ := hq
    have hu_a : uPart p ξ a = α * γ := by
      simpa using congrArg (fun x : WithLp 2 (ℝ × VecSpace p) ↦ x.ofLp.1) hq_eq
    have hw0 : wPart p ξ = 0 := by
      simpa using congrArg (fun x : WithLp 2 (ℝ × VecSpace p) ↦ x.ofLp.2) hq_eq
    have horth : ∀ δ : ParamSpace p, preact p δ a b = 0 → ⟪ξ, δ⟫_ℝ = 0 := fun δ hδ ↦ by
      have h1 := h δ; have h2 := h (-δ)
      have hneg : preact p (-δ) a b = 0 := by simp [preact_def] at hδ ⊢; linarith
      rw [hδ, mul_zero, max_self] at h1; rw [hneg, mul_zero, max_self, inner_neg_right] at h2
      linarith
    have hv_b : vPart p ξ b = α * γ := by
      have h0 := horth (mkParam p (eVec p a) (-eVec p b) 0) (by simp [preact_def, eVec_apply])
      rw [inner_eq_parts] at h0; simp only [uPart_mkParam, vPart_mkParam, wPart_mkParam,
        inner_neg_right, inner_eVec_right, inner_zero_right, add_zero] at h0; linarith
    refine ⟨α, hα, eq_of_parts_eq ?_ ?_ (by simpa using hw0)⟩
    · ext a'; by_cases ha' : a' = a
      · rw [ha', hu_a]; simp [γ, eVec_apply]
      · have h0 := horth (mkParam p (eVec p a') 0 0) (by simp [preact_def, eVec_apply, Ne.symm ha'])
        rw [inner_eq_parts] at h0; simpa [inner_eVec_right, eVec_apply, ha'] using h0
    · ext b'; by_cases hb' : b' = b
      · rw [hb', hv_b]; simp [γ, eVec_apply]
      · have h0 := horth (mkParam p 0 (eVec p b') 0) (by simp [preact_def, eVec_apply, Ne.symm hb'])
        rw [inner_eq_parts] at h0; simpa [inner_eVec_right, eVec_apply, hb'] using h0
  · rintro ⟨α, ⟨hα0, hα1⟩, rfl⟩ δ; rw [inner_eq_parts]
    simp only [uPart_mkParam, vPart_mkParam, wPart_mkParam, real_inner_smul_left, inner_eVec_left,
      inner_zero_left, add_zero, preact_def]
    rw [show α * γ * uPart p δ a + α * γ * vPart p δ b =
      α * (γ * (uPart p δ a + vPart p δ b)) by ring]
    rcases le_total (γ * (uPart p δ a + vPart p δ b)) 0 with hgd | hgd
    · exact (mul_nonpos_of_nonneg_of_nonpos hα0 hgd).trans (le_max_right _ _)
    · exact (mul_le_of_le_one_left hgd hα1).trans (le_max_left _ _)
/-- Clarke regularity of `gateLoss p a b` when zero preactivation has nonnegative kink slope. -/
theorem gateLoss_regular (a b : ZMod p) (θ δ : ParamSpace p)
    (hreg : preact p θ a b = 0 → 0 ≤ kinkSlope p (a + b) (wPart p θ)) :
    Tendsto (fun t : ℝ ↦ (((gateLoss p a b (θ + t • δ) - gateLoss p a b θ) / t : ℝ) : EReal))
      (𝓝[>] 0) (𝓝 (clarkeDirDeriv (gateLoss p a b) θ δ)) := by
  rcases lt_trichotomy (preact p θ a b) 0 with hneg | hz | hpos
  · rw [(hasStrictFDerivAt_gateLoss_of_neg hneg).clarkeDirDeriv_eq δ, zero_apply, EReal.coe_zero]
    refine tendsto_const_nhds.congr' ?_
    have ht0 : Tendsto (fun t : ℝ ↦ θ + t • δ) (𝓝[>] (0 : ℝ)) (𝓝 θ) := by
      simpa using (by fun_prop : Continuous fun t : ℝ ↦ θ + t • δ).tendsto 0
        |>.mono_left nhdsWithin_le_nhds
    filter_upwards [ht0.eventually ((isOpen_lt (continuous_preact a b) continuous_const).mem_nhds
      hneg)] with t ht
    rw [gateLoss_eq_log_of_nonpos ht.le, gateLoss_eq_log_of_nonpos hneg.le,
      sub_self, zero_div, EReal.coe_zero]
  · rw [clarkeDirDeriv_comp_gateAffineMap, gateAffineMap_apply, hz]
    refine (tendsto_oneExampleReluLoss_clarkeDirDeriv_zero (a + b) (hreg hz)
      (gateAffineMap p a b δ)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (_ : 0 < t)
    simp only [gateLoss_eq_oneExampleReluLoss_comp, map_add, map_smul, gateAffineMap_apply, hz]
  · have hstrict := hasStrictFDerivAt_gateLoss_of_pos hpos; rw [hstrict.clarkeDirDeriv_eq δ]
    exact (continuous_coe_real_ereal.tendsto _).comp
      (tendsto_right_diff_of_hasFDerivAt hstrict.hasFDerivAt)
private lemma clarkeGradSubdiff_finset_sum_subset {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (s : Finset ι) {f : ι → H → ℝ} {x : H}
    (hf : ∀ i ∈ s, IsLocallyLipschitzAt (f i) x) {ξ : H}
    (hξ : ξ ∈ clarkeGradSubdiff (fun y ↦ ∑ i ∈ s, f i y) x) :
    ∃ g : ι → H, (∀ i ∈ s, g i ∈ clarkeGradSubdiff (f i) x) ∧ ξ = ∑ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on generalizing ξ with
  | empty =>
    simp only [Finset.sum_empty, clarkeGradSubdiff_const, mem_singleton_iff] at hξ
    exact ⟨fun _ ↦ 0, by simp, by simp [hξ]⟩
  | insert i s hi ih =>
    rw [show (fun y ↦ ∑ j ∈ insert i s, f j y) = f i + fun y ↦ ∑ j ∈ s, f j y from
      funext fun y ↦ Finset.sum_insert hi] at hξ
    obtain ⟨g₁, hg₁, g₂, hg₂, rfl⟩ := mem_add.mp (clarkeGradSubdiff_add_subset
      (hf i (Finset.mem_insert_self i s)) (isLocallyLipschitzAt_finset_sum s fun j hj ↦
        hf j (Finset.mem_insert_of_mem hj)) hξ)
    obtain ⟨g, hg, hg₂_eq⟩ := ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)) hg₂
    refine ⟨fun j ↦ if j = i then g₁ else g j, fun j hj ↦ ?_, ?_⟩
    · rcases Finset.mem_insert.mp hj with rfl | hjs
      · simpa using hg₁
      · simp [show j ≠ i from fun h ↦ hi (h ▸ hjs), hg j hjs]
    · rw [Finset.sum_insert hi, ite_eq_left rfl, hg₂_eq]; congr 1
      exact Finset.sum_congr rfl fun j hj ↦ by simp [show j ≠ i from fun h ↦ hi (h ▸ hj)]
/-- Every Clarke subgradient of `lossFun p` at `θ` is a sum of per-gate subgradients with
zero-kink selection coefficients in `[0, 1]`. -/
theorem clarkeGradSubdiff_lossFun_subset {θ ξ : ParamSpace p}
    (hξ : ξ ∈ clarkeGradSubdiff (lossFun p) θ) :
    ∃ α : ZMod p → ZMod p → ℝ, (∀ a b, α a b ∈ Icc (0 : ℝ) 1) ∧
      ξ = ∑ a : ZMod p, ∑ b : ZMod p, gateSubgrad p θ α a b := by
  let S : ParamSpace p → ℝ := fun θ' ↦ ∑ k : ZMod p × ZMod p, gateLoss p k.1 k.2 θ'
  have hS_lip : IsLocallyLipschitzAt S θ :=
    isLocallyLipschitzAt_finset_sum Finset.univ fun k _ ↦ isLocallyLipschitzAt_gateLoss k.1 k.2 θ
  have hloss : lossFun p = ((p : ℝ) ^ 2)⁻¹ • S := by
    ext θ'; rw [Pi.smul_apply, smul_eq_mul, lossFun_eq_sum_gateLoss]
    exact congrArg (((p : ℝ) ^ 2)⁻¹ * ·)
      (Fintype.sum_prod_type (fun k : ZMod p × ZMod p ↦ gateLoss p k.1 k.2 θ')).symm
  rw [hloss, clarkeGradSubdiff_smul hS_lip] at hξ
  obtain ⟨η, hη, hξη⟩ := mem_smul_set.mp hξ
  obtain ⟨g, hg, rfl⟩ := clarkeGradSubdiff_finset_sum_subset Finset.univ
    (fun k _ ↦ isLocallyLipschitzAt_gateLoss k.1 k.2 θ) hη
  have hpick : ∀ a b : ZMod p, ∃ α₀ ∈ Icc (0 : ℝ) 1,
      ((p : ℝ) ^ 2)⁻¹ • g (a, b) = gateSubgrad p θ (fun _ _ ↦ α₀) a b := fun a b ↦ by
    have hgab := hg (a, b) (Finset.mem_univ _)
    rcases lt_trichotomy (preact p θ a b) 0 with hneg | hz | hpos
    · rw [clarkeGradSubdiff_gateLoss_neg hneg, mem_singleton_iff] at hgab
      exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [gateSubgrad_def, hgab, hneg.not_gt, hneg.ne]⟩
    · rw [clarkeGradSubdiff_gateLoss_zero hz] at hgab; obtain ⟨α₀, hα₀, hgeq⟩ := hgab
      exact ⟨α₀, hα₀, by simp [gateSubgrad_def, hz, hgeq]⟩
    · rw [clarkeGradSubdiff_gateLoss_pos hpos, mem_singleton_iff] at hgab
      have hp2 : ((p : ℝ) ^ 2) ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne p))
      exact ⟨0, ⟨le_rfl, zero_le_one⟩,
        by simp [gateSubgrad_def, hpos, hgab, smul_smul, inv_mul_cancel₀ hp2]⟩
  choose α hα_mem hα_eq using hpick; refine ⟨α, hα_mem, ?_⟩
  rw [← hξη, Fintype.sum_prod_type, Finset.smul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun b _ ↦ by rw [hα_eq a b]; simp [gateSubgrad_def]
private lemma smul_gateSubgrad_mem_clarkeGradSubdiff_gateLoss {θ : ParamSpace p}
    {α : ZMod p → ZMod p → ℝ} (hα : ∀ a b, α a b ∈ Icc (0 : ℝ) 1) (a b : ZMod p) :
    (p : ℝ) ^ 2 • gateSubgrad p θ α a b ∈ clarkeGradSubdiff (gateLoss p a b) θ := by
  have hp2 : ((p : ℝ) ^ 2) ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne p))
  rcases lt_trichotomy (preact p θ a b) 0 with hneg | hz | hpos
  · rw [clarkeGradSubdiff_gateLoss_neg hneg]; simp [gateSubgrad_def, hneg.not_gt, hneg.ne]
  · rw [clarkeGradSubdiff_gateLoss_zero hz]
    exact ⟨α a b, hα a b, by simp [gateSubgrad_def, hz, smul_smul, mul_inv_cancel₀ hp2]⟩
  · rw [clarkeGradSubdiff_gateLoss_pos hpos]; simp [gateSubgrad_def, hpos]
private lemma tendsto_finset_sum' {α ι M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] {l : Filter α} (s : Finset ι) {f : ι → α → M} {a : ι → M}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
/-- Independent selection at nonnegative-slope kinks (`lem:app-kink`): any `α a b ∈ [0, 1]` yields
a valid Clarke subgradient of `lossFun p` when zero-preact gates have nonnegative kink slopes. -/
theorem sum_gateSubgrad_mem_clarkeGradSubdiff_lossFun {θ : ParamSpace p}
    (hreg : ∀ a b : ZMod p, preact p θ a b = 0 → 0 ≤ kinkSlope p (a + b) (wPart p θ))
    {α : ZMod p → ZMod p → ℝ} (hα : ∀ a b, α a b ∈ Icc (0 : ℝ) 1) :
    (∑ a : ZMod p, ∑ b : ZMod p, gateSubgrad p θ α a b) ∈ clarkeGradSubdiff (lossFun p) θ := by
  rw [mem_clarkeGradSubdiff_iff_forall_inner_le]; intro δ
  have hbound : ⟪∑ a : ZMod p, ∑ b : ZMod p, gateSubgrad p θ α a b, δ⟫_ℝ ≤ ((p : ℝ) ^ 2)⁻¹ *
      ∑ a : ZMod p, ∑ b : ZMod p, (clarkeDirDeriv (gateLoss p a b) θ δ).toReal := by
    rw [Finset.mul_sum, sum_inner]; refine Finset.sum_le_sum fun a _ ↦ ?_
    rw [Finset.mul_sum, sum_inner]; refine Finset.sum_le_sum fun b _ ↦ ?_
    have hmem := (smul_gateSubgrad_mem_clarkeGradSubdiff_gateLoss (θ := θ) hα a b) δ
    obtain ⟨K, hK⟩ := isLocallyLipschitzAt_gateLoss a b θ
    rw [← hK.coe_toReal_clarkeDirDeriv δ, EReal.coe_le_coe_iff, innerSL_apply_apply,
      real_inner_smul_left] at hmem
    have hp2 : ((p : ℝ) ^ 2) ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne p))
    rw [← inv_mul_cancel_left₀ hp2 ⟪gateSubgrad p θ α a b, δ⟫_ℝ]
    exact mul_le_mul_of_nonneg_left hmem (inv_nonneg.mpr (sq_nonneg _))
  have hterm_tend : ∀ a b : ZMod p, Tendsto (fun t : ℝ ↦ (gateLoss p a b (θ + t • δ) -
      gateLoss p a b θ) / t) (𝓝[>] 0) (𝓝 (clarkeDirDeriv (gateLoss p a b) θ δ).toReal) := by
    intro a b; obtain ⟨K, hK⟩ := isLocallyLipschitzAt_gateLoss a b θ
    have hreg_ab := gateLoss_regular a b θ δ (hreg a b)
    rw [← hK.coe_toReal_clarkeDirDeriv δ] at hreg_ab; exact EReal.tendsto_coe.mp hreg_ab
  have hsum_tend : Tendsto (fun t : ℝ ↦ (lossFun p (θ + t • δ) - lossFun p θ) / t) (𝓝[>] 0)
      (𝓝 (((p : ℝ) ^ 2)⁻¹ * ∑ a : ZMod p, ∑ b : ZMod p,
        (clarkeDirDeriv (gateLoss p a b) θ δ).toReal)) := by
    refine ((tendsto_const_nhds (x := ((p : ℝ) ^ 2)⁻¹)).mul
      (tendsto_finset_sum' Finset.univ fun a _ ↦
        tendsto_finset_sum' Finset.univ fun b _ ↦ hterm_tend a b)).congr fun t ↦ ?_
    simp only [lossFun_eq_sum_gateLoss]; simp_rw [sub_div, Finset.sum_sub_distrib, ← Finset.sum_div]
    ring
  have hslice_le : limsup (fun t : ℝ ↦ (((lossFun p (θ + t • δ) - lossFun p θ) / t : ℝ) : EReal))
      (𝓝[>] 0) ≤ clarkeDirDeriv (lossFun p) θ δ := by
    rw [clarkeDirDeriv_def]; exact limsup_comp_le_of_tendsto' (tendsto_const_nhds.prodMk tendsto_id)
      (fun pq : ParamSpace p × ℝ ↦ (((lossFun p (pq.1 + pq.2 • δ) - lossFun p pq.1) / pq.2 : ℝ) :
        EReal))
  have hlim_eq := ((continuous_coe_real_ereal.tendsto _).comp hsum_tend).limsup_eq
  dsimp only [Function.comp_def] at hlim_eq; rw [hlim_eq] at hslice_le
  exact (EReal.coe_le_coe_iff.mpr hbound).trans hslice_le
/-- Away from all kink hyperplanes, `lossFun p` has strict Fréchet derivative `reluZeroGrad p θ`. -/
theorem hasStrictFDerivAt_lossFun_of_ne_zero {θ : ParamSpace p}
    (hne : ∀ a b : ZMod p, preact p θ a b ≠ 0) :
    HasStrictFDerivAt (lossFun p) (innerSL ℝ (reluZeroGrad p θ)) θ := by
  have hterm : ∀ a b : ZMod p, HasStrictFDerivAt (gateLoss p a b)
      (innerSL ℝ (if 0 < preact p θ a b then
        (p : ℝ) ^ 2 • gateGrad p a b (preact p θ a b) (wPart p θ) else 0)) θ := fun a b ↦ by
    split_ifs with hpos
    · exact hasStrictFDerivAt_gateLoss_of_pos hpos
    · simpa only [map_zero] using
        hasStrictFDerivAt_gateLoss_of_neg (lt_of_le_of_ne (not_lt.mp hpos) (hne a b))
  have hsum := (HasStrictFDerivAt.fun_sum (u := Finset.univ) fun a _ ↦
    HasStrictFDerivAt.fun_sum (u := Finset.univ) fun b _ ↦ hterm a b).const_mul ((p : ℝ) ^ 2)⁻¹
  refine (hsum.congr_of_eventuallyEq (Eventually.of_forall fun θ' ↦
    (lossFun_eq_sum_gateLoss θ').symm)).congr_fderiv ?_
  ext δ; have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply, innerSL_apply_apply, smul_eq_mul,
    reluZeroGrad_def, sum_inner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  split_ifs with hpos
  · rw [real_inner_smul_left]; field_simp [hp]
  · simp
/-- Away from all kink hyperplanes, `clarkeGradSubdiff (lossFun p) θ = {reluZeroGrad p θ}`. -/
theorem clarkeGradSubdiff_lossFun_eq_singleton_reluZeroGrad {θ : ParamSpace p}
    (hne : ∀ a b : ZMod p, preact p θ a b ≠ 0) :
    clarkeGradSubdiff (lossFun p) θ = {reluZeroGrad p θ} :=
  (hasStrictFDerivAt_lossFun_of_ne_zero hne).clarkeGradSubdiff_eq_singleton
private lemma abs_lossSlope_le (y : ZMod p) (h : ℝ) (w : VecSpace p) :
    |lossSlope p y h w| ≤ 2 * ‖w‖ := by
  rw [lossSlope_def]
  have hcoord : ∀ c : ZMod p, |w c| ≤ ‖w‖ := fun c ↦ Real.norm_eq_abs (w c) ▸ PiLp.norm_apply_le w c
  have hsum : |∑ c : ZMod p, softmaxProb p h w c * w c| ≤ ‖w‖ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ c : ZMod p, |softmaxProb p h w c * w c|
        ≤ ∑ c : ZMod p, softmaxProb p h w c * ‖w‖ := Finset.sum_le_sum fun c _ ↦ by
          rw [abs_mul, abs_of_nonneg (softmaxProb_pos h w c).le]
          exact mul_le_mul_of_nonneg_left (hcoord c) (softmaxProb_pos h w c).le
      _ = ‖w‖ := by rw [← Finset.sum_mul, sum_softmaxProb, one_mul]
  exact ((abs_sub _ _).trans (add_le_add hsum (hcoord y))).trans_eq (two_mul _).symm
private lemma norm_mkParam_le (u v w : VecSpace p) : ‖mkParam p u v w‖ ≤ ‖u‖ + ‖v‖ + ‖w‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), norm_sq_mkParam]
  nlinarith [norm_nonneg u, norm_nonneg v, norm_nonneg w]
private lemma abs_softmaxProb_sub_ite_le_one (h : ℝ) (w : VecSpace p) (c y : ZMod p) :
    |softmaxProb p h w c - if c = y then 1 else 0| ≤ 1 := by
  have h0 := (softmaxProb_pos h w c).le; have h1 := softmaxProb_le_one h w c
  split_ifs <;> exact abs_le.mpr ⟨by linarith, by linarith⟩
/-- Global linear growth bound on `clarkeGradSubdiff (lossFun p)`. -/
theorem norm_mem_clarkeGradSubdiff_lossFun_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ θ : ParamSpace p, ∀ ξ ∈ clarkeGradSubdiff (lossFun p) θ, ‖ξ‖ ≤ C * ‖θ‖ := by
  refine ⟨4 + 2 * Real.sqrt p, by positivity, fun θ ξ hξ ↦ ?_⟩
  obtain ⟨α, hα, rfl⟩ := clarkeGradSubdiff_lossFun_subset hξ
  have hgate : ∀ a b : ZMod p, ‖gateSubgrad p θ α a b‖ ≤
      ((p : ℝ) ^ 2)⁻¹ * ((4 + 2 * Real.sqrt p) * ‖θ‖) := fun a b ↦ by
    have hw_bd : ‖wPart p θ‖ ≤ ‖θ‖ := norm_wPart_le θ
    rcases lt_trichotomy (preact p θ a b) 0 with hneg | hz | hpos
    · simp only [gateSubgrad_def, hneg.not_gt, ↓reduceIte, hneg.ne, norm_zero]; positivity
    · simp only [gateSubgrad_def, hz, lt_self_iff_false, ↓reduceIte]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hk : |kinkSlope p (a + b) (wPart p θ)| ≤ 2 * ‖θ‖ :=
        lossSlope_zero (a + b) (wPart p θ) ▸ (abs_lossSlope_le _ 0 _).trans (by linarith)
      have hα1 : |α a b| ≤ 1 := abs_le.mpr ⟨by linarith [(hα a b).1], (hα a b).2⟩
      refine (norm_mkParam_le _ _ _).trans ?_
      rw [norm_zero, add_zero, norm_smul, norm_smul, norm_eVec, mul_one, norm_eVec, mul_one,
        Real.norm_eq_abs, abs_mul]
      have hprod : |α a b| * |kinkSlope p (a + b) (wPart p θ)| ≤ 2 * ‖θ‖ :=
        (mul_le_mul hα1 hk (abs_nonneg _) zero_le_one).trans (by linarith)
      nlinarith [Real.sqrt_nonneg p, norm_nonneg θ]
    · simp only [gateSubgrad_def, hpos, ↓reduceIte, gateGrad_def]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hls : |lossSlope p (a + b) (preact p θ a b) (wPart p θ)| ≤ 2 * ‖θ‖ :=
        (abs_lossSlope_le _ _ _).trans (by linarith)
      have hpre : |preact p θ a b| ≤ 2 * ‖θ‖ := by
        rw [preact_def]
        have hu : |uPart p θ a| ≤ ‖θ‖ := Real.norm_eq_abs (uPart p θ a) ▸
          (PiLp.norm_apply_le (uPart p θ) a).trans (norm_uPart_le θ)
        have hv : |vPart p θ b| ≤ ‖θ‖ := Real.norm_eq_abs (vPart p θ b) ▸
          (PiLp.norm_apply_le (vPart p θ) b).trans (norm_vPart_le θ)
        exact (abs_add_le _ _).trans ((add_le_add hu hv).trans_eq (two_mul _).symm)
      let wg : VecSpace p := WithLp.toLp 2 fun c : ZMod p ↦
        preact p θ a b * (softmaxProb p (preact p θ a b) (wPart p θ) c - if c = a + b then 1 else 0)
      have hwg : ‖wg‖ ≤ 2 * Real.sqrt p * ‖θ‖ := by
        rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq]
        have hterm_le : ∀ c : ZMod p, ‖wg c‖ ^ 2 ≤ (2 * ‖θ‖) ^ 2 := fun c ↦ by
          rw [Real.norm_eq_abs]; refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
          change |preact p θ a b * _| ≤ _; rw [abs_mul]
          exact (mul_le_mul hpre (abs_softmaxProb_sub_ite_le_one _ _ _ _)
            (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
        exact (Finset.sum_le_sum fun c _ ↦ hterm_le c).trans_eq
          (by simp [ZMod.card, mul_pow, Real.sq_sqrt (Nat.cast_nonneg p)]; ring)
      refine (norm_mkParam_le _ _ _).trans ?_
      rw [norm_smul, norm_smul, norm_eVec, mul_one, norm_eVec, mul_one, Real.norm_eq_abs]; linarith
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦ norm_sum_le _ _)).trans ?_
  refine (Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ hgate a b).trans_eq ?_
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p); simp [ZMod.card]; field_simp [hp]
/-- `clarkeGradSubdiff (lossFun p)` is a Marchaud map. -/
theorem isMarchaudMap_clarkeGradSubdiff_lossFun :
    IsMarchaudMap (clarkeGradSubdiff (lossFun p)) := by
  refine ⟨fun θ ↦ (isLocallyLipschitzAt_lossFun θ).nonempty_clarkeGradSubdiff,
    fun θ ↦ convex_clarkeGradSubdiff (lossFun p) θ, ?_, ?_⟩
  · rw [hasClosedGraphSetValued_iff, ← isSeqClosed_iff_isClosed]; rintro s ⟨θ, ξ⟩ hs hlim
    exact mem_clarkeGradSubdiff_of_tendsto (isLocallyLipschitzAt_lossFun θ)
      (continuous_fst.continuousAt.tendsto.comp hlim)
      (continuous_snd.continuousAt.tendsto.comp hlim) (Eventually.of_forall hs)
  · obtain ⟨C, hC0, hC⟩ := norm_mem_clarkeGradSubdiff_lossFun_le (p := p)
    refine fun θ ↦ ⟨Metric.ball θ 1, Metric.ball_mem_nhds θ zero_lt_one, C * (‖θ‖ + 1),
      fun θ' hθ' ξ hξ ↦ ?_⟩
    have hnorm : ‖θ'‖ ≤ ‖θ‖ + 1 := by
      have := Metric.mem_ball.mp hθ'; rw [dist_eq_norm] at this; linarith [norm_sub_norm_le θ' θ]
    exact (hC θ' ξ hξ).trans (mul_le_mul_of_nonneg_left hnorm hC0)

end ClarkeSubdiffResults

section BalanceInvariant

variable {p : ℕ} [NeZero p]

/-- Pointwise Du–Hu–Lee balance identity for every Clarke subgradient of `lossFun p`
(`lem:app-balance`). -/
theorem inner_parts_eq_of_mem_clarkeGradSubdiff {θ ξ : ParamSpace p}
    (hξ : ξ ∈ clarkeGradSubdiff (lossFun p) θ) :
    ⟪uPart p θ, uPart p ξ⟫_ℝ + ⟪vPart p θ, vPart p ξ⟫_ℝ = ⟪wPart p θ, wPart p ξ⟫_ℝ := by
  obtain ⟨α, _, rfl⟩ := clarkeGradSubdiff_lossFun_subset hξ
  simp only [map_sum, inner_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rcases lt_trichotomy (preact p θ a b) 0 with hneg | hz | hpos
  · simp [gateSubgrad_def, hneg.not_gt, hneg.ne]
  · simp only [gateSubgrad_def, hz, lt_self_iff_false, ↓reduceIte, map_smul, uPart_mkParam,
      vPart_mkParam, wPart_mkParam, real_inner_smul_right, inner_eVec_right, inner_zero_right,
      mul_zero]
    have hpre : uPart p θ a + vPart p θ b = 0 := by rwa [← preact_def]
    linear_combination ((p : ℝ) ^ 2)⁻¹ * (α a b * kinkSlope p (a + b) (wPart p θ)) * hpre
  · simp only [gateSubgrad_def, hpos, ↓reduceIte, gateGrad_def, map_smul, uPart_mkParam,
      vPart_mkParam, wPart_mkParam, real_inner_smul_right, inner_eVec_right]
    have hw : ⟪wPart p θ, WithLp.toLp 2 fun c : ZMod p ↦ preact p θ a b *
        (softmaxProb p (preact p θ a b) (wPart p θ) c - if c = a + b then 1 else 0)⟫_ℝ =
        preact p θ a b * lossSlope p (a + b) (preact p θ a b) (wPart p θ) := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, lossSlope_def, mul_sub,
        mul_ite, mul_one, mul_zero, sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun c _ ↦ by ring
    rw [hw, preact_def]; ring
/-- Norm-squared composition preserves `LipschitzOnWith` on bounded sets. -/
theorem lipschitzOnWith_norm_sq {E : Type*} [NormedAddCommGroup E] {K : ℝ≥0} {B : ℝ}
    (hB : 0 ≤ B) {f : ℝ → E} {s : Set ℝ} (hf : LipschitzOnWith K f s) (hb : ∀ t ∈ s, ‖f t‖ ≤ B) :
    LipschitzOnWith ((2 : ℝ≥0) * ⟨B, hB⟩ * K) (fun t ↦ ‖f t‖ ^ 2) s := by
  refine lipschitzOnWith_iff_dist_le_mul.mpr fun t₁ ht₁ t₂ ht₂ ↦ ?_
  rw [Real.dist_eq, show ‖f t₁‖ ^ 2 - ‖f t₂‖ ^ 2 = (‖f t₁‖ - ‖f t₂‖) * (‖f t₁‖ + ‖f t₂‖) by ring,
    abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  have h1 : |‖f t₁‖ - ‖f t₂‖| ≤ (K : ℝ) * dist t₁ t₂ := (abs_norm_sub_norm_le _ _).trans
    (by simpa [dist_eq_norm] using (lipschitzOnWith_iff_dist_le_mul.mp hf) t₁ ht₁ t₂ ht₂)
  exact (mul_le_mul h1 (show ‖f t₁‖ + ‖f t₂‖ ≤ 2 * B by linarith [hb t₁ ht₁, hb t₂ ht₂])
    (add_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)).trans_eq
    (by change (↑K * dist t₁ t₂) * (2 * B) = (2 * B * ↑K) * dist t₁ t₂; ring)
private lemma lipschitzOnWith_lin_norm_sq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) (hL : ∀ x, ‖L x‖ ≤ ‖x‖)
    {K : ℝ≥0} {B : ℝ} (hB : 0 ≤ B) {θ : ℝ → E} {s : Set ℝ} (hθ : LipschitzOnWith K θ s)
    (hb : ∀ t ∈ s, ‖θ t‖ ≤ B) :
    LipschitzOnWith ((2 : ℝ≥0) * ⟨B, hB⟩ * K) (fun t ↦ ‖L (θ t)‖ ^ 2) s :=
  lipschitzOnWith_norm_sq hB (one_mul K ▸ (LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa only [dist_eq_norm, NNReal.coe_one, one_mul, ← map_sub] using
      hL (x - y)).comp_lipschitzOnWith hθ) fun t ht ↦ (hL (θ t)).trans (hb t ht)
/-- Du–Hu–Lee balance invariant along finite-horizon Clarke differential inclusion solutions
(`lem:app-balance`). -/
theorem balance_invariant_of_isDiffInclusionSolOn {T : ℝ} (hT : 0 ≤ T) {θ : ℝ → ParamSpace p}
    (hθ : IsDiffInclusionSolOn (clarkeGradSubdiff (lossFun p)) T θ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖uPart p (θ t)‖ ^ 2 + ‖vPart p (θ t)‖ ^ 2 - ‖wPart p (θ t)‖ ^ 2 =
      ‖uPart p (θ 0)‖ ^ 2 + ‖vPart p (θ 0)‖ ^ 2 - ‖wPart p (θ 0)‖ ^ 2 := by
  obtain ⟨M, hM⟩ := hθ.lipschitzOnWith_of_isLocallyBounded
    isMarchaudMap_clarkeGradSubdiff_lossFun.isLocallyBounded hT
  obtain ⟨v, hv_int, hrep, hae⟩ := hθ
  let φ : ℝ → ℝ := fun s ↦ ‖uPart p (θ s)‖ ^ 2 + ‖vPart p (θ s)‖ ^ 2 - ‖wPart p (θ s)‖ ^ 2
  let B : ℝ := ‖θ 0‖ + (M : ℝ) * T; have hB : 0 ≤ B := by positivity
  have hsub : uIcc 0 t ⊆ Icc 0 T := uIcc_of_le ht.1 ▸ Icc_subset_Icc_right ht.2
  have hb' : ∀ s ∈ uIcc 0 t, ‖θ s‖ ≤ B := fun s hs ↦ by
    have hd := (lipschitzOnWith_iff_dist_le_mul.mp hM) s (hsub hs) 0 ⟨le_rfl, hT⟩
    rw [dist_eq_norm, Real.dist_eq, sub_zero, abs_of_nonneg (hsub hs).1] at hd
    nlinarith [norm_sub_norm_le (θ s) (θ 0), (hsub hs).2, M.coe_nonneg]
  have hftc := (((lipschitzOnWith_lin_norm_sq (uPart p) norm_uPart_le hB (hM.mono hsub) hb').add
    (lipschitzOnWith_lin_norm_sq (vPart p) norm_vPart_le hB (hM.mono hsub) hb')).sub
    (lipschitzOnWith_lin_norm_sq (wPart p) norm_wPart_le hB (hM.mono hsub)
      hb')).absolutelyContinuousOnInterval.integral_deriv_eq_sub
  have hae_deriv : ∀ᵐ s ∂(volume.restrict (Icc 0 T)), deriv φ s = 0 := by
    filter_upwards [IsAbsolutelyContinuousOn.ae_hasDerivAt hT hv_int hrep, hae] with s hs hmem
    have hdφ : HasDerivAt φ (2 * ⟪uPart p (θ s), uPart p (v s)⟫_ℝ +
        2 * ⟪vPart p (θ s), vPart p (v s)⟫_ℝ - 2 * ⟪wPart p (θ s), wPart p (v s)⟫_ℝ) s :=
      ((((uPart p).hasFDerivAt.comp_hasDerivAt s hs).norm_sq).add
        (((vPart p).hasFDerivAt.comp_hasDerivAt s hs).norm_sq)).sub
        (((wPart p).hasFDerivAt.comp_hasDerivAt s hs).norm_sq)
    have hbal := inner_parts_eq_of_mem_clarkeGradSubdiff hmem
    simp only [map_neg, inner_neg_right] at hbal; rw [hdφ.deriv]; linarith
  rw [ae_restrict_iff' measurableSet_Icc] at hae_deriv
  have hint0 := intervalIntegral.integral_congr_ae (hae_deriv.mono fun s hs hsu ↦ hs <|
    (uIoc_of_le ht.1 ▸ Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)) hsu)
  rw [intervalIntegral.integral_zero] at hint0; change φ t = φ 0; linarith
/-- Du–Hu–Lee balance invariant along global Clarke trajectories (`lem:app-balance`). -/
theorem balance_invariant_of_isClarkeTrajectory {θ : ℝ → ParamSpace p}
    (hθ : IsClarkeTrajectory p θ) {t : ℝ} (ht : 0 ≤ t) :
    ‖uPart p (θ t)‖ ^ 2 + ‖vPart p (θ t)‖ ^ 2 - ‖wPart p (θ t)‖ ^ 2 =
      ‖uPart p (θ 0)‖ ^ 2 + ‖vPart p (θ 0)‖ ^ 2 - ‖wPart p (θ 0)‖ ^ 2 :=
  balance_invariant_of_isDiffInclusionSolOn (by positivity : 0 ≤ max t 1)
    ((isClarkeTrajectory_iff.mp hθ).2 (max t 1) (by positivity)) ⟨ht, le_max_left t 1⟩

end BalanceInvariant

end

end Papers.arxiv_2608_04451
