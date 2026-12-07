module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabrizio Lillo, Giulia Livieri, Gianluca
   Palmari, "Online Learning of Scale Parameters in Score-Driven Filters", arXiv:2608.09218
   (v4), https://arxiv.org/abs/2608.09218. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Kernel.Condexp
public import Mathlib.Probability.Process.Filtration
public import Papers.arxiv_2608_09218.ConditionalGain

import PaperLib.Probability.Kernel.CondExpKernel
import PaperLib.Probability.Kernel.ParametricExpectation
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
import Mathlib.MeasureTheory.Measure.Trim
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import TauCeti.Analysis.Calculus.Gradient

/-!
# Score Pullback and Regular Conditional Kernel Disintegration

Formalization of Section 3.1 of Fabrizio Lillo, Giulia Livieri, and Gianluca Palmari, *"Online
Learning of Scale Parameters in Score-Driven Filters"* (`arXiv:2608.09218v4`), under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `stateScore`, `stateScore_eq_inv_smul_gradient`, `counterfactualNextScore`, `realizedGainGrad`,
  `norm_realizedGainGrad_le`.
- `hasGradientAt_realizedLoss`, `gradient_realizedLoss_eq`, `hasGradientAt_realizedLoss_of_ne_zero`.
- `realizedGainGrad_diagLoading`, `realizedGainGrad_scalarLoading`,
  `realizedGainGrad_scalarLoading_apply`, `realizedGainGrad_scalarUnscaled_apply`.
- `condLossVersion`, `condGradVersion`, `condLossVersion_ae_eq_condExp`,
  `condKernelLoss_ae_eq_condLossVersion`, `condKernelGrad_ae_eq_condGradVersion`.

## Source correspondence

- Section 3.1 (`eq:counterfactual_next_score`, `eq::gradientlogloss`, diagonal/scalar/unscaled
  score-pullback specializations, and regular conditional kernel disintegrations).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_09218

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology InnerProductSpace

noncomputable section

/-! ### 1. Pathwise score pullback (`eq:counterfactual_next_score`, `eq::gradientlogloss`) -/

section PathwisePullback

variable {𝒴 : Type*} {m k : ℕ}

/-- Likelihood score $s(y, \lambda) = \nabla_\lambda \log p(y \mid \lambda)$. -/
def stateScore (p : 𝒴 → EuclideanSpace ℝ (Fin m) → ℝ) (y : 𝒴)
    (lam : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  gradient (fun l ↦ Real.log (p y l)) lam

theorem stateScore_def (p : 𝒴 → EuclideanSpace ℝ (Fin m) → ℝ) (y : 𝒴)
    (lam : EuclideanSpace ℝ (Fin m)) :
    stateScore p y lam = gradient (fun l ↦ Real.log (p y l)) lam := rfl

/-- When $p(y, \cdot)$ is differentiable and nonzero at $\lambda$, the score equals
$p(y, \lambda)^{-1} \nabla_\lambda p(y, \lambda)$. -/
theorem stateScore_eq_inv_smul_gradient {p : 𝒴 → EuclideanSpace ℝ (Fin m) → ℝ} {y : 𝒴}
    {lam : EuclideanSpace ℝ (Fin m)} (hp : DifferentiableAt ℝ (p y) lam) (hpos : p y lam ≠ 0) :
    stateScore p y lam = (p y lam)⁻¹ • gradient (p y) lam :=
  ((Real.hasDerivAt_log hpos).comp_hasGradientAt hp.hasGradientAt).gradient

/-- Counterfactual next-period score $s_{t+1}(u) = s(y_{t+1}, \hat{\lambda}_t(u))$
(`eq:counterfactual_next_score`). -/
def counterfactualNextScore (p : 𝒴 → EuclideanSpace ℝ (Fin m) → ℝ) (yNext : 𝒴)
    (b : EuclideanSpace ℝ (Fin m)) (H : Matrix (Fin m) (Fin k) ℝ)
    (u : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin m) :=
  stateScore p yNext (hatLambda b H u)

theorem counterfactualNextScore_def (p : 𝒴 → EuclideanSpace ℝ (Fin m) → ℝ) (yNext : 𝒴)
    (b : EuclideanSpace ℝ (Fin m)) (H : Matrix (Fin m) (Fin k) ℝ)
    (u : EuclideanSpace ℝ (Fin k)) :
    counterfactualNextScore p yNext b H u = stateScore p yNext (hatLambda b H u) := rfl

/-- Realized gain-gradient pullback $G_{t+1}(u) = -H_t^\top s_{t+1}(u)$
(`eq::gradientlogloss`). -/
def realizedGainGrad (p : 𝒴 → EuclideanSpace ℝ (Fin m) → ℝ) (yNext : 𝒴)
    (b : EuclideanSpace ℝ (Fin m)) (H : Matrix (Fin m) (Fin k) ℝ)
    (u : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin k) :=
  -(H.transpose.toEuclideanLin (counterfactualNextScore p yNext b H u))

theorem realizedGainGrad_def (p : 𝒴 → EuclideanSpace ℝ (Fin m) → ℝ) (yNext : 𝒴)
    (b : EuclideanSpace ℝ (Fin m)) (H : Matrix (Fin m) (Fin k) ℝ)
    (u : EuclideanSpace ℝ (Fin k)) : realizedGainGrad p yNext b H u =
      -(H.transpose.toEuclideanLin (counterfactualNextScore p yNext b H u)) := rfl

theorem inner_transpose_toEuclideanLin (H : Matrix (Fin m) (Fin k) ℝ)
    (s : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin k)) :
    ⟪H.transpose.toEuclideanLin s, v⟫_ℝ = ⟪s, H.toEuclideanLin v⟫_ℝ := by
  have hconj : H.conjTranspose = H.transpose := by ext i j; simp
  rw [← hconj, Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  exact LinearMap.adjoint_inner_left H.toEuclideanLin v s

private lemma adjoint_toContinuousLinearMap_toEuclideanLin (H : Matrix (Fin m) (Fin k) ℝ) :
    (H.toEuclideanLin.toContinuousLinearMap).adjoint =
      H.transpose.toEuclideanLin.toContinuousLinearMap := by
  refine ContinuousLinearMap.ext fun s ↦ ext_inner_right ℝ fun v ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  exact (inner_transpose_toEuclideanLin H s v).symm

theorem opNorm_transpose_toEuclideanLin (H : Matrix (Fin m) (Fin k) ℝ) :
    ‖H.transpose.toEuclideanLin.toContinuousLinearMap‖ =
      ‖H.toEuclideanLin.toContinuousLinearMap‖ := by
  rw [← adjoint_toContinuousLinearMap_toEuclideanLin]
  exact LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint _

/-- Operator-norm score bound $\|G_{t+1}(u)\| \le \|H_t\|_{\mathrm{op}} \|s_{t+1}(u)\|$. -/
theorem norm_realizedGainGrad_le (p : 𝒴 → EuclideanSpace ℝ (Fin m) → ℝ) (yNext : 𝒴)
    (b : EuclideanSpace ℝ (Fin m)) (H : Matrix (Fin m) (Fin k) ℝ)
    (u : EuclideanSpace ℝ (Fin k)) :
    ‖realizedGainGrad p yNext b H u‖ ≤
      ‖H.toEuclideanLin.toContinuousLinearMap‖ * ‖counterfactualNextScore p yNext b H u‖ := by
  rw [realizedGainGrad_def, norm_neg, ← opNorm_transpose_toEuclideanLin H]
  exact H.transpose.toEuclideanLin.toContinuousLinearMap.le_opNorm _

/-- Pathwise chain-rule identity (`eq::gradientlogloss`). -/
theorem hasGradientAt_realizedLoss {p : 𝒴 → EuclideanSpace ℝ (Fin m) → ℝ} {yNext : 𝒴}
    {b : EuclideanSpace ℝ (Fin m)} {H : Matrix (Fin m) (Fin k) ℝ} {u : EuclideanSpace ℝ (Fin k)}
    (hlog : DifferentiableAt ℝ (fun l ↦ Real.log (p yNext l)) (hatLambda b H u)) :
    HasGradientAt (realizedLoss p yNext b H) (realizedGainGrad p yNext b H u) u := by
  have hL : HasFDerivAt (hatLambda b H) H.toEuclideanLin.toContinuousLinearMap u := by
    have hfun : hatLambda b H = fun v ↦ b + H.toEuclideanLin.toContinuousLinearMap v :=
      funext fun v ↦ hatLambda_def b H v
    rw [hfun]; exact H.toEuclideanLin.toContinuousLinearMap.hasFDerivAt.const_add b
  have hf : HasFDerivAt (fun l ↦ -Real.log (p yNext l))
      (-(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))
        (counterfactualNextScore p yNext b H u))) (hatLambda b H u) := by
    rw [counterfactualNextScore_def, stateScore_def]; exact hlog.hasGradientAt.hasFDerivAt.neg
  have hcomp : HasFDerivAt (realizedLoss p yNext b H)
      ((-(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))
        (counterfactualNextScore p yNext b H u))).comp
        H.toEuclideanLin.toContinuousLinearMap) u := by
    have hfun : realizedLoss p yNext b H = fun v ↦ -Real.log (p yNext (hatLambda b H v)) :=
      funext fun v ↦ realizedLoss_def p yNext b H v
    rw [hfun]; exact hf.comp u hL
  rw [hasGradientAt_iff_hasFDerivAt]; convert hcomp using 1; ext v
  simp only [InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.comp_apply,
    neg_apply, LinearMap.coe_toContinuousLinearMap']
  rw [realizedGainGrad_def, inner_neg_left, neg_inj]
  exact inner_transpose_toEuclideanLin H (counterfactualNextScore p yNext b H u) v

/-- Pathwise gradient identity $\nabla_u L_{t+1}(u) = G_{t+1}(u)$ (`eq::gradientlogloss`). -/
theorem gradient_realizedLoss_eq {p : 𝒴 → EuclideanSpace ℝ (Fin m) → ℝ} {yNext : 𝒴}
    {b : EuclideanSpace ℝ (Fin m)} {H : Matrix (Fin m) (Fin k) ℝ} {u : EuclideanSpace ℝ (Fin k)}
    (hlog : DifferentiableAt ℝ (fun l ↦ Real.log (p yNext l)) (hatLambda b H u)) :
    gradient (realizedLoss p yNext b H) u = realizedGainGrad p yNext b H u :=
  (hasGradientAt_realizedLoss hlog).gradient

theorem hasGradientAt_realizedLoss_of_ne_zero {p : 𝒴 → EuclideanSpace ℝ (Fin m) → ℝ} {yNext : 𝒴}
    {b : EuclideanSpace ℝ (Fin m)} {H : Matrix (Fin m) (Fin k) ℝ} {u : EuclideanSpace ℝ (Fin k)}
    (hp : DifferentiableAt ℝ (p yNext) (hatLambda b H u))
    (hpos : p yNext (hatLambda b H u) ≠ 0) :
    HasGradientAt (realizedLoss p yNext b H) (realizedGainGrad p yNext b H u) u :=
  hasGradientAt_realizedLoss
    ((Real.hasDerivAt_log hpos).comp_hasFDerivAt _ hp.hasFDerivAt).differentiableAt

theorem gradient_realizedLoss_eq_of_ne_zero {p : 𝒴 → EuclideanSpace ℝ (Fin m) → ℝ} {yNext : 𝒴}
    {b : EuclideanSpace ℝ (Fin m)} {H : Matrix (Fin m) (Fin k) ℝ} {u : EuclideanSpace ℝ (Fin k)}
    (hp : DifferentiableAt ℝ (p yNext) (hatLambda b H u))
    (hpos : p yNext (hatLambda b H u) ≠ 0) :
    gradient (realizedLoss p yNext b H) u = realizedGainGrad p yNext b H u :=
  (hasGradientAt_realizedLoss_of_ne_zero hp hpos).gradient

/-- Diagonal gain specialization (`main.tex:630–634`): $G_{t+1}(u) = -d_t \odot s_{t+1}(u)$. -/
theorem realizedGainGrad_diagLoading (p : 𝒴 → EuclideanSpace ℝ (Fin m) → ℝ) (yNext : 𝒴)
    (b d u : EuclideanSpace ℝ (Fin m)) :
    realizedGainGrad p yNext b (diagLoading d) u =
      -hadamard d (counterfactualNextScore p yNext b (diagLoading d) u) := by
  rw [realizedGainGrad_def, diagLoading_def, Matrix.diagonal_transpose,
    ← hadamard_eq_diagonal_toEuclideanLin]

@[simp]
theorem realizedGainGrad_diagLoading_apply (p : 𝒴 → EuclideanSpace ℝ (Fin m) → ℝ) (yNext : 𝒴)
    (b d u : EuclideanSpace ℝ (Fin m)) (j : Fin m) :
    realizedGainGrad p yNext b (diagLoading d) u j =
      -(d j * counterfactualNextScore p yNext b (diagLoading d) u j) := by
  rw [realizedGainGrad_diagLoading, PiLp.neg_apply, hadamard_apply]

/-- Common scalar gain specialization (`main.tex:634–636`):
$G_{t+1}(u)_0 = -\langle d_t, s_{t+1}(u)\rangle$. -/
@[simp]
theorem realizedGainGrad_scalarLoading_apply (p : 𝒴 → EuclideanSpace ℝ (Fin m) → ℝ) (yNext : 𝒴)
    (b d : EuclideanSpace ℝ (Fin m)) (u : EuclideanSpace ℝ (Fin 1)) :
    realizedGainGrad p yNext b (scalarLoading d) u 0 =
      -⟪d, counterfactualNextScore p yNext b (scalarLoading d) u⟫_ℝ := by
  rw [realizedGainGrad_def, PiLp.neg_apply, neg_inj, Matrix.toLpLin_apply, PiLp.inner_apply]
  simp [scalarLoading_def, Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm]

theorem realizedGainGrad_scalarLoading (p : 𝒴 → EuclideanSpace ℝ (Fin m) → ℝ) (yNext : 𝒴)
    (b d : EuclideanSpace ℝ (Fin m)) (u : EuclideanSpace ℝ (Fin 1)) :
    realizedGainGrad p yNext b (scalarLoading d) u =
      WithLp.toLp 2 (fun _ ↦ -⟪d, counterfactualNextScore p yNext b (scalarLoading d) u⟫_ℝ) := by
  ext i; fin_cases i; exact realizedGainGrad_scalarLoading_apply p yNext b d u

/-- Scalar unscaled specialization (`main.tex:638–644`):
$G_{t+1}(u) = -s(y_t, \lambda_t) s(y_{t+1}, \hat{\lambda}_t(u))$. -/
theorem realizedGainGrad_scalarUnscaled_apply (p : 𝒴 → EuclideanSpace ℝ (Fin 1) → ℝ)
    (yCurr yNext : 𝒴) (lamCurr b u : EuclideanSpace ℝ (Fin 1)) :
    realizedGainGrad p yNext b
        (scalarLoading (scaledScore (1 : Matrix (Fin 1) (Fin 1) ℝ) (stateScore p yCurr lamCurr)))
        u 0 =
      -(stateScore p yCurr lamCurr 0) * counterfactualNextScore p yNext b
        (scalarLoading (scaledScore (1 : Matrix (Fin 1) (Fin 1) ℝ) (stateScore p yCurr lamCurr)))
        u 0 := by
  have hS : scaledScore (1 : Matrix (Fin 1) (Fin 1) ℝ) (stateScore p yCurr lamCurr) =
      stateScore p yCurr lamCurr := by rw [scaledScore_def]; simp
  rw [realizedGainGrad_scalarLoading_apply, hS, PiLp.inner_apply]; simp [mul_comm, neg_mul]

end PathwisePullback

/-! ### 2. Regular conditional kernel disintegration and measurable substitution -/

section ConditionalKernelVersions

/-- Any $m$-measurable map into a second-countable Hausdorff Borel space is a.s. constant on the
fibers of `condExpKernel P m ω`. -/
theorem ae_ae_eq_self_condExpKernel {Ω E : Type*} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] (hm : m ≤ mΩ) (P : Measure Ω)
    [IsFiniteMeasure P] [TopologicalSpace E] [SecondCountableTopology E] [T2Space E]
    [MeasurableSpace E] [BorelSpace E] {g : Ω → E} (hg : Measurable[m] g) :
    ∀ᵐ ω ∂P, ∀ᵐ ω' ∂(condExpKernel P m ω), g ω' = g ω := by
  let S : Set (Ω × Ω) := {z | g z.2 = g z.1}
  have hg_mΩ : Measurable g := hg.mono hm le_rfl
  have hprod : @Measurable (Ω × Ω) (E × E) (m.prod mΩ) _ (fun z ↦ (g z.2, g z.1)) :=
    (hg_mΩ.comp (@measurable_snd Ω Ω m mΩ)).prodMk (hg.comp (@measurable_fst Ω Ω m mΩ))
  have hS : MeasurableSet[m.prod mΩ] S := isClosed_diagonal.measurableSet.preimage hprod
  have hdiag_meas : @Measurable Ω (Ω × Ω) mΩ (m.prod mΩ) Function.diag :=
    (measurable_id'' hm).prodMk (measurable_id : Measurable (id : Ω → Ω))
  have hdiag : (@Measure.map Ω (Ω × Ω) mΩ (m.prod mΩ) Function.diag P) Sᶜ = 0 := by
    rw [Measure.map_apply hdiag_meas hS.compl]
    have hempty : Function.diag ⁻¹' Sᶜ = (∅ : Set Ω) := by ext ω; simp [S, Function.diag]
    rw [hempty, measure_empty]
  have : IsFiniteMeasure (P.trim hm) :=
    ⟨by rw [trim_measurableSet_eq hm .univ]; exact measure_lt_top P Set.univ⟩
  have hae_compProd : ∀ᵐ z ∂((P.trim hm) ⊗ₘ condExpKernel P m), g z.2 = g z.1 := by
    rw [compProd_trim_condExpKernel hm]; exact ae_iff.mpr hdiag
  exact ae_of_ae_trim hm (Measure.ae_ae_of_ae_compProd hae_compProd)

/-- Matrix-valued fiberwise constancy for `condExpKernel`, proved entrywise. -/
theorem ae_ae_eq_self_condExpKernel_matrix {Ω : Type*} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] (hm : m ≤ mΩ) (P : Measure Ω)
    [IsFiniteMeasure P] {r c : ℕ} {H : Ω → Matrix (Fin r) (Fin c) ℝ} (hH : Measurable[m] H) :
    ∀ᵐ ω ∂P, ∀ᵐ ω' ∂(condExpKernel P m ω), H ω' = H ω := by
  have hcoord : ∀ i j, ∀ᵐ ω ∂P, ∀ᵐ ω' ∂(condExpKernel P m ω), H ω' i j = H ω i j :=
    fun i j ↦ ae_ae_eq_self_condExpKernel hm P
      ((@Matrix.measurable_apply (Fin r) (Fin c) ℝ _ i j).comp hH)
  filter_upwards [ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hcoord i j] with ω hω
  filter_upwards [ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hω i j] with ω' hω'
  ext i j; exact hω' i j

/-- Transport of a $P$-a.e. property onto `condExpKernel P m ω` fibers. -/
theorem ae_ae_condExpKernel_of_ae {Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] (hm : m ≤ mΩ) (P : Measure Ω) [IsFiniteMeasure P]
    {Q : Ω → Prop} (hQ : ∀ᵐ ω ∂P, Q ω) :
    ∀ᵐ ω ∂P, ∀ᵐ ω' ∂(condExpKernel P m ω), Q ω' := by
  have : IsFiniteMeasure (P.trim hm) :=
    ⟨by rw [trim_measurableSet_eq hm .univ]; exact measure_lt_top P Set.univ⟩
  have hcomp : ∀ᵐ ω' ∂((condExpKernel P m) ∘ₘ (P.trim hm)), Q ω' := by
    rwa [condExpKernel_comp_trim hm]
  exact ae_of_ae_trim hm (Measure.ae_ae_of_ae_comp hcomp)

/-- Almost everywhere strong measurability of $a \mapsto \nabla_x f(a, x)$ via coordinatewise
finite differences. -/
theorem aestronglyMeasurable_gradient_of_ae_differentiableAt {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {k : ℕ} {f : α → EuclideanSpace ℝ (Fin k) → ℝ}
    {x : EuclideanSpace ℝ (Fin k)} (hf_meas : ∀ y, Measurable (fun a ↦ f a y))
    (hf_diff : ∀ᵐ a ∂μ, DifferentiableAt ℝ (f a) x) :
    AEStronglyMeasurable (fun a ↦ gradient (f a) x) μ := by
  let e : Fin k → EuclideanSpace ℝ (Fin k) := fun j ↦ EuclideanSpace.single j (1 : ℝ)
  have hcoord : ∀ j : Fin k, AEStronglyMeasurable (fun a ↦ gradient (f a) x j) μ := fun j ↦ by
    let q : ℕ → α → ℝ := fun n a ↦
      ((n : ℝ) + 1) * (f a (x + (((n : ℝ) + 1)⁻¹) • e j) - f a x)
    have hq_meas : ∀ n : ℕ, AEStronglyMeasurable (q n) μ := fun n ↦
      ((measurable_const.mul ((hf_meas _).sub (hf_meas x))).stronglyMeasurable).aestronglyMeasurable
    have hlim : ∀ᵐ a ∂μ, Tendsto (fun n ↦ q n a) atTop (𝓝 (gradient (f a) x j)) := by
      filter_upwards [hf_diff] with a ha
      have hinner : ⟪gradient (f a) x, e j⟫_ℝ = gradient (f a) x j := by
        simpa [e] using EuclideanSpace.inner_single_right j (1 : ℝ) (gradient (f a) x)
      have hline : HasDerivAt (fun h : ℝ ↦ x + h • e j) (e j) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (e j)).const_add x
      have hcomp : HasDerivAt (fun h : ℝ ↦ f a (x + h • e j)) (gradient (f a) x j) 0 := by
        have hfx : HasFDerivAt (f a) (InnerProductSpace.toDual ℝ _ (gradient (f a) x))
            (x + (0 : ℝ) • e j) := by
          simpa only [zero_smul, add_zero] using ha.hasGradientAt.hasFDerivAt
        have hd := hfx.comp_hasDerivAt 0 hline
        rw [InnerProductSpace.toDual_apply_apply, hinner] at hd; exact hd
      have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝[>] (0 : ℝ)) :=
        tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds),
          Eventually.of_forall fun n ↦ inv_pos.mpr (by positivity)⟩
      refine (hcomp.tendsto_slope_zero_right.comp hinv).congr fun n ↦ ?_
      simp [q, smul_eq_mul]
    exact aestronglyMeasurable_of_tendsto_ae atTop hq_meas hlim
  have hsum : (fun a ↦ gradient (f a) x) = fun a ↦ ∑ j : Fin k, gradient (f a) x j • e j := by
    funext a; ext i; simp [e, Pi.single_apply]
  rw [hsum]; exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦ (hcoord j).smul_const _

/-- Almost everywhere strong measurability of the likelihood score. -/
theorem aestronglyMeasurable_stateScore_of_ae_differentiableAt {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {m : ℕ} {p : α → EuclideanSpace ℝ (Fin m) → ℝ}
    {lam : EuclideanSpace ℝ (Fin m)} (hp_meas : ∀ l, Measurable (fun a ↦ p a l))
    (hlog_diff : ∀ᵐ a ∂μ, DifferentiableAt ℝ (fun l ↦ Real.log (p a l)) lam) :
    AEStronglyMeasurable (fun a ↦ stateScore p a lam) μ :=
  aestronglyMeasurable_gradient_of_ae_differentiableAt
    (fun l ↦ Real.measurable_log.comp (hp_meas l)) hlog_diff

/-- General sub-$\sigma$-algebra regular conditional loss kernel integral. -/
def condKernelObj {Ω 𝒴 : Type*} (mσ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] (P : Measure Ω) [IsFiniteMeasure P] {m k : ℕ}
    (p : 𝒴 → EuclideanSpace ℝ (Fin m) → ℝ) (yNext : Ω → 𝒴)
    (b : Ω → EuclideanSpace ℝ (Fin m)) (H : Ω → Matrix (Fin m) (Fin k) ℝ)
    (ω : Ω) (u : EuclideanSpace ℝ (Fin k)) : ℝ :=
  ∫ ω', realizedLoss p (yNext ω') (b ω') (H ω') u ∂(condExpKernel P mσ ω)

theorem condKernelObj_def {Ω 𝒴 : Type*} (mσ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] (P : Measure Ω) [IsFiniteMeasure P] {m k : ℕ}
    (p : 𝒴 → EuclideanSpace ℝ (Fin m) → ℝ) (yNext : Ω → 𝒴) (b : Ω → EuclideanSpace ℝ (Fin m))
    (H : Ω → Matrix (Fin m) (Fin k) ℝ) (ω : Ω) (u : EuclideanSpace ℝ (Fin k)) :
    condKernelObj mσ P p yNext b H ω u =
      ∫ ω', realizedLoss p (yNext ω') (b ω') (H ω') u ∂(condExpKernel P mσ ω) := rfl

/-- General sub-$\sigma$-algebra regular conditional gradient kernel integral. -/
def condKernelGradObj {Ω 𝒴 : Type*} (mσ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] (P : Measure Ω) [IsFiniteMeasure P] {m k : ℕ}
    (p : 𝒴 → EuclideanSpace ℝ (Fin m) → ℝ) (yNext : Ω → 𝒴)
    (b : Ω → EuclideanSpace ℝ (Fin m)) (H : Ω → Matrix (Fin m) (Fin k) ℝ)
    (ω : Ω) (u : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin k) :=
  ∫ ω', realizedGainGrad p (yNext ω') (b ω') (H ω') u ∂(condExpKernel P mσ ω)

theorem condKernelGradObj_def {Ω 𝒴 : Type*} (mσ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] (P : Measure Ω) [IsFiniteMeasure P] {m k : ℕ}
    (p : 𝒴 → EuclideanSpace ℝ (Fin m) → ℝ) (yNext : Ω → 𝒴) (b : Ω → EuclideanSpace ℝ (Fin m))
    (H : Ω → Matrix (Fin m) (Fin k) ℝ) (ω : Ω) (u : EuclideanSpace ℝ (Fin k)) :
    condKernelGradObj mσ P p yNext b H ω u =
      ∫ ω', realizedGainGrad p (yNext ω') (b ω') (H ω') u ∂(condExpKernel P mσ ω) := rfl

/-- Canonical conditional loss version $J_{t+1\mid t}(\omega, u)$ with $\mathcal{F}_t$-fixed
$(b_t(\omega), H_t(\omega))$. -/
def condLossVersion {Ω 𝒴 : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    (ℱ : Filtration ℤ mΩ) (P : Measure Ω) [IsFiniteMeasure P] {m k : ℕ}
    (p : 𝒴 → EuclideanSpace ℝ (Fin m) → ℝ) (yNext : Ω → 𝒴)
    (b : Ω → EuclideanSpace ℝ (Fin m)) (H : Ω → Matrix (Fin m) (Fin k) ℝ) (t : ℤ)
    (ω : Ω) (u : EuclideanSpace ℝ (Fin k)) : ℝ :=
  ∫ ω', realizedLoss p (yNext ω') (b ω) (H ω) u ∂(condExpKernel P (ℱ t) ω)

theorem condLossVersion_def {Ω 𝒴 : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    (ℱ : Filtration ℤ mΩ) (P : Measure Ω) [IsFiniteMeasure P] {m k : ℕ}
    (p : 𝒴 → EuclideanSpace ℝ (Fin m) → ℝ) (yNext : Ω → 𝒴) (b : Ω → EuclideanSpace ℝ (Fin m))
    (H : Ω → Matrix (Fin m) (Fin k) ℝ) (t : ℤ) (ω : Ω) (u : EuclideanSpace ℝ (Fin k)) :
    condLossVersion ℱ P p yNext b H t ω u =
      ∫ ω', realizedLoss p (yNext ω') (b ω) (H ω) u ∂(condExpKernel P (ℱ t) ω) := rfl

/-- Canonical conditional gradient version with $\mathcal{F}_t$-fixed
$(b_t(\omega), H_t(\omega))$. -/
def condGradVersion {Ω 𝒴 : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    (ℱ : Filtration ℤ mΩ) (P : Measure Ω) [IsFiniteMeasure P] {m k : ℕ}
    (p : 𝒴 → EuclideanSpace ℝ (Fin m) → ℝ) (yNext : Ω → 𝒴)
    (b : Ω → EuclideanSpace ℝ (Fin m)) (H : Ω → Matrix (Fin m) (Fin k) ℝ) (t : ℤ)
    (ω : Ω) (u : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin k) :=
  ∫ ω', realizedGainGrad p (yNext ω') (b ω) (H ω) u ∂(condExpKernel P (ℱ t) ω)

theorem condGradVersion_def {Ω 𝒴 : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    (ℱ : Filtration ℤ mΩ) (P : Measure Ω) [IsFiniteMeasure P] {m k : ℕ}
    (p : 𝒴 → EuclideanSpace ℝ (Fin m) → ℝ) (yNext : Ω → 𝒴) (b : Ω → EuclideanSpace ℝ (Fin m))
    (H : Ω → Matrix (Fin m) (Fin k) ℝ) (t : ℤ) (ω : Ω) (u : EuclideanSpace ℝ (Fin k)) :
    condGradVersion ℱ P p yNext b H t ω u =
      ∫ ω', realizedGainGrad p (yNext ω') (b ω) (H ω) u ∂(condExpKernel P (ℱ t) ω) := rfl

/-- Conditional predictive gradient against a regular conditional kernel $\kappa$. -/
def condKernelGrad {Ω 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒴] {m k : ℕ}
    (κ : Kernel Ω 𝒴) (p : 𝒴 → EuclideanSpace ℝ (Fin m) → ℝ)
    (b : Ω → EuclideanSpace ℝ (Fin m)) (H : Ω → Matrix (Fin m) (Fin k) ℝ)
    (ω : Ω) (u : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin k) :=
  ∫ y, realizedGainGrad p y (b ω) (H ω) u ∂(κ ω)

theorem condKernelGrad_def {Ω 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒴] {m k : ℕ}
    (κ : Kernel Ω 𝒴) (p : 𝒴 → EuclideanSpace ℝ (Fin m) → ℝ) (b : Ω → EuclideanSpace ℝ (Fin m))
    (H : Ω → Matrix (Fin m) (Fin k) ℝ) (ω : Ω) (u : EuclideanSpace ℝ (Fin k)) :
    condKernelGrad κ p b H ω u = ∫ y, realizedGainGrad p y (b ω) (H ω) u ∂(κ ω) := rfl

theorem measurable_hatLambda_const {Ω : Type*} {m0 : MeasurableSpace Ω} {m k : ℕ}
    {b : Ω → EuclideanSpace ℝ (Fin m)} {H : Ω → Matrix (Fin m) (Fin k) ℝ}
    (hb : Measurable[m0] b) (hH : Measurable[m0] H) (u : EuclideanSpace ℝ (Fin k)) :
    Measurable[m0] (fun ω ↦ hatLambda (b ω) (H ω) u) := by
  refine hb.add ?_
  have hlin : (fun ω ↦ (H ω).toEuclideanLin u) =
      fun ω ↦ WithLp.toLp 2 (fun i : Fin m ↦ ∑ j : Fin k, H ω i j * u j) :=
    funext fun ω ↦ by ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [hlin]
  exact (@WithLp.measurable_toLp 2 (Fin m → ℝ) _).comp (@Measurable.of_eval Ω (Fin m) _ m0 _ _
    fun i ↦ Finset.measurable_sum Finset.univ fun j _ ↦
      ((@Matrix.measurable_apply (Fin m) (Fin k) ℝ _ i j).comp hH).mul measurable_const)

theorem measurable_realizedLoss_fixed {Ω 𝒴 : Type*} {m0 : MeasurableSpace Ω}
    [MeasurableSpace 𝒴] {m k : ℕ} {p : 𝒴 → EuclideanSpace ℝ (Fin m) → ℝ}
    {yNext : Ω → 𝒴} {b : Ω → EuclideanSpace ℝ (Fin m)} {H : Ω → Matrix (Fin m) (Fin k) ℝ}
    (hp : Measurable (Function.uncurry p)) (hyNext : Measurable[m0] yNext)
    (hb : Measurable[m0] b) (hH : Measurable[m0] H) (u : EuclideanSpace ℝ (Fin k)) :
    Measurable[m0] (fun ω ↦ realizedLoss p (yNext ω) (b ω) (H ω) u) := by
  have hfun : (fun ω ↦ realizedLoss p (yNext ω) (b ω) (H ω) u) =
      fun ω ↦ -Real.log (Function.uncurry p (yNext ω, hatLambda (b ω) (H ω) u)) :=
    funext fun ω ↦ realizedLoss_def p (yNext ω) (b ω) (H ω) u
  rw [hfun]; exact Real.measurable_log.neg.comp
    (hp.comp (hyNext.prodMk (measurable_hatLambda_const hb hH u)))

theorem stronglyMeasurable_condKernelObj {Ω 𝒴 : Type*} {mσ : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace 𝒴]
    (P : Measure Ω) [IsFiniteMeasure P] {m k : ℕ} {p : 𝒴 → EuclideanSpace ℝ (Fin m) → ℝ}
    {yNext : Ω → 𝒴} {b : Ω → EuclideanSpace ℝ (Fin m)} {H : Ω → Matrix (Fin m) (Fin k) ℝ}
    (hp : Measurable (Function.uncurry p)) (hyNext : Measurable yNext)
    (hb : Measurable b) (hH : Measurable H) (u : EuclideanSpace ℝ (Fin k)) :
    StronglyMeasurable[mσ] (fun ω ↦ condKernelObj mσ P p yNext b H ω u) :=
  (measurable_realizedLoss_fixed hp hyNext hb hH u).stronglyMeasurable.integral_condExpKernel

theorem stronglyMeasurable_condLossVersion {Ω 𝒴 : Type*} {mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] [MeasurableSpace 𝒴] (ℱ : Filtration ℤ mΩ) (P : Measure Ω)
    [IsFiniteMeasure P] {m k : ℕ} {p : 𝒴 → EuclideanSpace ℝ (Fin m) → ℝ}
    {yNext : Ω → 𝒴} {b : Ω → EuclideanSpace ℝ (Fin m)} {H : Ω → Matrix (Fin m) (Fin k) ℝ}
    (t : ℤ) (hp : Measurable (Function.uncurry p)) (hyNext : Measurable yNext)
    (hb : Measurable[ℱ t] b) (hH : Measurable[ℱ t] H) (u : EuclideanSpace ℝ (Fin k)) :
    StronglyMeasurable[ℱ t] (fun ω ↦ condLossVersion ℱ P p yNext b H t ω u) := by
  let f : Ω × Ω → ℝ := fun z ↦ realizedLoss p (yNext z.2) (b z.1) (H z.1) u
  have hm : Measurable[(ℱ t).prod mΩ] f := by
    have hfun : f = fun z ↦
        -Real.log (Function.uncurry p (yNext z.2, hatLambda (b z.1) (H z.1) u)) :=
      funext fun z ↦ realizedLoss_def p (yNext z.2) (b z.1) (H z.1) u
    rw [hfun]
    exact Real.measurable_log.neg.comp (hp.comp ((hyNext.comp (@measurable_snd Ω Ω (ℱ t) mΩ)).prodMk
      ((measurable_hatLambda_const hb hH u).comp (@measurable_fst Ω Ω (ℱ t) mΩ))))
  have hsm : StronglyMeasurable[(ℱ t).prod mΩ] f := hm.stronglyMeasurable
  exact @Kernel.stronglyMeasurable_parametricExpectation Ω Ω PUnit.{1} ℝ (ℱ t) mΩ _ _
    (condExpKernel P (ℱ t)) _ (fun ω ω' (_ : PUnit.{1}) ↦ f (ω, ω')) PUnit.unit hsm

theorem condLossVersion_ae_eq_condKernelObj {Ω 𝒴 : Type*} {mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] (ℱ : Filtration ℤ mΩ) (P : Measure Ω) [IsFiniteMeasure P]
    {m k : ℕ} (p : 𝒴 → EuclideanSpace ℝ (Fin m) → ℝ) (yNext : Ω → 𝒴)
    {b : Ω → EuclideanSpace ℝ (Fin m)} {H : Ω → Matrix (Fin m) (Fin k) ℝ} (t : ℤ)
    (hb : Measurable[ℱ t] b) (hH : Measurable[ℱ t] H) :
    ∀ᵐ ω ∂P, ∀ u, condLossVersion ℱ P p yNext b H t ω u =
      condKernelObj (ℱ t) P p yNext b H ω u := by
  filter_upwards [ae_ae_eq_self_condExpKernel (ℱ.le t) P hb,
    ae_ae_eq_self_condExpKernel_matrix (ℱ.le t) P hH] with ω hbw hHw u
  exact integral_congr_ae (by filter_upwards [hbw, hHw] with ω' hb' hH'; rw [hb', hH'])

theorem condGradVersion_ae_eq_condKernelGradObj {Ω 𝒴 : Type*} {mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] (ℱ : Filtration ℤ mΩ) (P : Measure Ω) [IsFiniteMeasure P]
    {m k : ℕ} (p : 𝒴 → EuclideanSpace ℝ (Fin m) → ℝ) (yNext : Ω → 𝒴)
    {b : Ω → EuclideanSpace ℝ (Fin m)} {H : Ω → Matrix (Fin m) (Fin k) ℝ} (t : ℤ)
    (hb : Measurable[ℱ t] b) (hH : Measurable[ℱ t] H) :
    ∀ᵐ ω ∂P, ∀ u, condGradVersion ℱ P p yNext b H t ω u =
      condKernelGradObj (ℱ t) P p yNext b H ω u := by
  filter_upwards [ae_ae_eq_self_condExpKernel (ℱ.le t) P hb,
    ae_ae_eq_self_condExpKernel_matrix (ℱ.le t) P hH] with ω hbw hHw u
  exact integral_congr_ae (by filter_upwards [hbw, hHw] with ω' hb' hH'; rw [hb', hH'])

theorem condKernelObj_ae_eq_condExp {Ω 𝒴 : Type*} {mσ : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] (hmσ : mσ ≤ mΩ) (P : Measure Ω)
    [IsFiniteMeasure P] {m k : ℕ} (p : 𝒴 → EuclideanSpace ℝ (Fin m) → ℝ) (yNext : Ω → 𝒴)
    (b : Ω → EuclideanSpace ℝ (Fin m)) (H : Ω → Matrix (Fin m) (Fin k) ℝ)
    {α : Ω → EuclideanSpace ℝ (Fin k)} (hα : Measurable[mσ] α)
    (hint : Integrable (fun ω ↦ realizedLoss p (yNext ω) (b ω) (H ω) (α ω)) P) :
    (fun ω ↦ condKernelObj mσ P p yNext b H ω (α ω)) =ᵐ[P]
      P[fun ω' ↦ realizedLoss p (yNext ω') (b ω') (H ω') (α ω') | mσ] := by
  refine EventuallyEq.trans ?_ (condExp_ae_eq_integral_condExpKernel hmσ hint).symm
  filter_upwards [ae_ae_eq_self_condExpKernel hmσ P hα] with ω hαw
  exact integral_congr_ae (hαw.mono fun _ hα' ↦ by rw [← hα'])

/-- Measurable substitution for `condLossVersion`: for any $\mathcal{F}_t$-measurable random gain
$\alpha$, $J_{t+1\mid t}(\omega, \alpha(\omega)) = \mathsf{E}_t[L_{t+1}(\alpha)]$ a.s. -/
theorem condLossVersion_ae_eq_condExp {Ω 𝒴 : Type*} {mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] (ℱ : Filtration ℤ mΩ) (P : Measure Ω) [IsFiniteMeasure P]
    {m k : ℕ} (p : 𝒴 → EuclideanSpace ℝ (Fin m) → ℝ) (yNext : Ω → 𝒴)
    {b : Ω → EuclideanSpace ℝ (Fin m)} {H : Ω → Matrix (Fin m) (Fin k) ℝ} (t : ℤ)
    (hb : Measurable[ℱ t] b) (hH : Measurable[ℱ t] H)
    {α : Ω → EuclideanSpace ℝ (Fin k)} (hα : Measurable[ℱ t] α)
    (hint : Integrable (fun ω ↦ realizedLoss p (yNext ω) (b ω) (H ω) (α ω)) P) :
    (fun ω ↦ condLossVersion ℱ P p yNext b H t ω (α ω)) =ᵐ[P]
      P[fun ω' ↦ realizedLoss p (yNext ω') (b ω') (H ω') (α ω') | ℱ t] :=
  EventuallyEq.trans
    ((condLossVersion_ae_eq_condKernelObj ℱ P p yNext t hb hH).mono fun ω h ↦ h (α ω))
    (condKernelObj_ae_eq_condExp (ℱ.le t) P p yNext b H hα hint)

theorem condLossVersion_const_ae_eq_condExpLoss {Ω 𝒴 : Type*} {mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] (ℱ : Filtration ℤ mΩ) (P : Measure Ω) [IsFiniteMeasure P]
    {m k : ℕ} (p : 𝒴 → EuclideanSpace ℝ (Fin m) → ℝ) (yNext : Ω → 𝒴)
    {b : Ω → EuclideanSpace ℝ (Fin m)} {H : Ω → Matrix (Fin m) (Fin k) ℝ} (t : ℤ)
    (hb : Measurable[ℱ t] b) (hH : Measurable[ℱ t] H) (u : EuclideanSpace ℝ (Fin k))
    (hint : Integrable (fun ω ↦ realizedLoss p (yNext ω) (b ω) (H ω) u) P) :
    (fun ω ↦ condLossVersion ℱ P p yNext b H t ω u) =ᵐ[P]
      condExpLoss ℱ P p yNext b H t u :=
  condLossVersion_ae_eq_condExp ℱ P p yNext t hb hH measurable_const hint

/-- Any $\mathcal{F}_t$-regular conditional law kernel $\kappa$ of $y_{t+1}$ agrees $P$-a.e.
with the pushforward of `condExpKernel P (ℱ t)` along `yNext`. -/
theorem condKernel_ae_eq_map_condExpKernel {Ω 𝒴 : Type*} {mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴]
    (ℱ : Filtration ℤ mΩ) (P : Measure Ω) [IsFiniteMeasure P] (t : ℤ)
    (κ : Kernel Ω 𝒴) [IsMarkovKernel κ] (yNext : Ω → 𝒴) (hyNext : Measurable yNext)
    (hκ_cond : ∀ s, MeasurableSet s →
      P[(yNext ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) | ℱ t] =ᵐ[P] fun ω ↦ (κ ω).real s) :
    ∀ᵐ ω ∂P, κ ω = (condExpKernel P (ℱ t) ω).map yNext := by
  let G := MeasurableSpace.countableGeneratingSet 𝒴
  have : Countable G := (MeasurableSpace.countable_countableGeneratingSet (α := 𝒴)).to_subtype
  let C : Set (Set 𝒴) :=
    Set.range (fun F : {F : Finset G // F.Nonempty} ↦ ⋂ s ∈ F.1, (s : Set 𝒴))
  have hG_meas : ∀ s ∈ G, MeasurableSet s :=
    fun s hs ↦ MeasurableSpace.measurableSet_countableGeneratingSet hs
  have hC_meas : ∀ s ∈ C, MeasurableSet s := by
    rintro _ ⟨F, rfl⟩
    exact MeasurableSet.biInter (Finset.countable_toSet F.1) fun s _ ↦ hG_meas s.1 s.2
  have hC_pi : IsPiSystem C := by
    rintro _ ⟨F₁, rfl⟩ _ ⟨F₂, rfl⟩ _; classical
    exact ⟨⟨F₁.1 ∪ F₂.1, F₁.2.mono Finset.subset_union_left⟩,
      by ext y; simp [Finset.mem_union, or_imp, forall_and]⟩
  have hgen : ‹MeasurableSpace 𝒴› = MeasurableSpace.generateFrom C := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le hC_meas)
    rw [← MeasurableSpace.generateFrom_countableGeneratingSet (α := 𝒴)]
    exact MeasurableSpace.generateFrom_le fun s hs ↦
      MeasurableSpace.measurableSet_generateFrom ⟨⟨{⟨s, hs⟩}, Finset.singleton_nonempty _⟩, by simp⟩
  have hae_C : ∀ s ∈ C, ∀ᵐ ω ∂P, κ ω s = (condExpKernel P (ℱ t) ω).map yNext s := fun s hs ↦ by
    have hsm := hC_meas s hs
    filter_upwards [hκ_cond s hsm, condExpKernel_ae_eq_condExp (μ := P) (ℱ.le t) (hyNext hsm)]
      with ω hω1 hω2
    have hreal : (κ ω).real s = ((condExpKernel P (ℱ t) ω).map yNext).real s := by
      rw [← hω1, Measure.real_def, Measure.map_apply hyNext hsm, ← Measure.real_def]
      simpa [Measure.real_def] using hω2.symm
    exact (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).mp hreal
  filter_upwards [(ae_ball_iff (Set.countable_range _)).mpr hae_C] with ω hω
  have : IsProbabilityMeasure ((condExpKernel P (ℱ t) ω).map yNext) :=
    ⟨by rw [Measure.map_apply hyNext MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  exact ext_of_generate_finite C hgen hC_pi hω (by simp)

theorem condKernelLoss_ae_eq_condLossVersion {Ω 𝒴 : Type*} {mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴]
    (ℱ : Filtration ℤ mΩ) (P : Measure Ω) [IsFiniteMeasure P] (t : ℤ)
    (κ : Kernel Ω 𝒴) [IsMarkovKernel κ] {m k : ℕ}
    (p : 𝒴 → EuclideanSpace ℝ (Fin m) → ℝ) (yNext : Ω → 𝒴) (hyNext : Measurable yNext)
    (hp : Measurable (Function.uncurry p))
    (b : Ω → EuclideanSpace ℝ (Fin m)) (H : Ω → Matrix (Fin m) (Fin k) ℝ)
    (hκ_cond : ∀ s, MeasurableSet s →
      P[(yNext ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) | ℱ t] =ᵐ[P] fun ω ↦ (κ ω).real s) :
    ∀ᵐ ω ∂P, ∀ u, condKernelLoss κ p b H ω u = condLossVersion ℱ P p yNext b H t ω u := by
  filter_upwards [condKernel_ae_eq_map_condExpKernel ℱ P t κ yNext hyNext hκ_cond] with ω hκω u
  rw [condKernelLoss_def, hκω, condLossVersion_def]
  have hm : Measurable (fun y ↦ realizedLoss p y (b ω) (H ω) u) := by
    have hfun : (fun y ↦ realizedLoss p y (b ω) (H ω) u) =
        fun y ↦ -Real.log (Function.uncurry p (y, hatLambda (b ω) (H ω) u)) :=
      funext fun y ↦ realizedLoss_def p y (b ω) (H ω) u
    rw [hfun]; exact Real.measurable_log.neg.comp (hp.comp (measurable_id.prodMk measurable_const))
  exact integral_map hyNext.aemeasurable hm.aestronglyMeasurable

theorem condKernelGrad_ae_eq_condGradVersion {Ω 𝒴 : Type*} {mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴]
    (ℱ : Filtration ℤ mΩ) (P : Measure Ω) [IsFiniteMeasure P] (t : ℤ)
    (κ : Kernel Ω 𝒴) [IsMarkovKernel κ] {m k : ℕ}
    (p : 𝒴 → EuclideanSpace ℝ (Fin m) → ℝ) (yNext : Ω → 𝒴) (hyNext : Measurable yNext)
    (hp : Measurable (Function.uncurry p))
    (b : Ω → EuclideanSpace ℝ (Fin m)) (H : Ω → Matrix (Fin m) (Fin k) ℝ)
    (hκ_cond : ∀ s, MeasurableSet s →
      P[(yNext ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) | ℱ t] =ᵐ[P] fun ω ↦ (κ ω).real s)
    (hdiff : ∀ᵐ ω ∂P, ∀ u, ∀ᵐ y ∂(κ ω),
      DifferentiableAt ℝ (fun l ↦ Real.log (p y l)) (hatLambda (b ω) (H ω) u)) :
    ∀ᵐ ω ∂P, ∀ u, condKernelGrad κ p b H ω u = condGradVersion ℱ P p yNext b H t ω u := by
  filter_upwards [condKernel_ae_eq_map_condExpKernel ℱ P t κ yNext hyNext hκ_cond,
    hdiff] with ω hκω hdw u
  rw [condKernelGrad_def, hκω, condGradVersion_def]
  have hm_score : AEStronglyMeasurable (fun y ↦ stateScore p y (hatLambda (b ω) (H ω) u))
      ((condExpKernel P (ℱ t) ω).map yNext) := by
    rw [← hκω]
    exact aestronglyMeasurable_stateScore_of_ae_differentiableAt
      (fun l ↦ hp.comp (measurable_id.prodMk measurable_const)) (hdw u)
  have hm_grad : AEStronglyMeasurable (fun y ↦ realizedGainGrad p y (b ω) (H ω) u)
      ((condExpKernel P (ℱ t) ω).map yNext) := by
    have hfun : (fun y ↦ realizedGainGrad p y (b ω) (H ω) u) =
        fun y ↦ -((H ω).transpose.toEuclideanLin.toContinuousLinearMap
          (stateScore p y (hatLambda (b ω) (H ω) u))) :=
      funext fun y ↦ by rw [realizedGainGrad_def, counterfactualNextScore_def]; rfl
    rw [hfun]
    have hcont := (H ω).transpose.toEuclideanLin.toContinuousLinearMap.continuous.neg
    exact hcont.comp_aestronglyMeasurable hm_score
  exact integral_map hyNext.aemeasurable hm_grad

end ConditionalKernelVersions


end

end Papers.arxiv_2608_09218
