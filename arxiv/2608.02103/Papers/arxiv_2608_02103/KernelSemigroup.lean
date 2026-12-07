module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Erik Bradley, Paulina Halwas, Ell
   Ari Nitsche, Ángel Morán Ledezma, "$p$-Adic Diffusion and Random Walks on $[0, 1]$",
   arXiv:2608.02103, https://arxiv.org/abs/2608.02103. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovProcess.Accessibility
public import PaperLib.Probability.SkorokhodSpace.UnitInterval
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Topology.UnitInterval
public import TauCeti.Probability.MarkovChain.StrongMarkov.Basic
public import TauCeti.Probability.Process.MarkovChain

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Kernel.MeasurableIntegral
import Papers.arxiv_2608_02103.CauchyUniqueness
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.Measure.Measurability
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gamma.Cdf
import TauCeti.Probability.Distributions.Gamma.Sum
import TauCeti.Probability.Kernel.Composition.Power

/-!
# Integral Kernel Operator, Feller Semigroup, and Jump Process on $[0, 1]$

Formalizes Section 2 (`boundedOp`, `OurOperator`, Remark on $L^2([0, 1])$, `CauchyProblem`,
Theorem `teo:2.1`) of Bradley, Halwas, Nitsche, and Morán Ledezma,
*"$p$-Adic Diffusion and Random Walks on $[0, 1]$"* (`arXiv:2608.02103v2`), under standard Lean
axioms. Main declarations: `kernelOp`, `kernelOpℂ`, `kernelOpCLM`, `kernelOpCLMOfContinuous`,
`kernelOpLpCLM`, `kernelOp_posMaxPrinciple`, `fellerOpSemigroup`, `fellerOpSemigroup_nonneg`,
`hasDerivAt_fellerOpSemigroup`, `cauchyProblem_unique`, `transitionProb`, `transitionKernel`,
`isFellerSemigroup_transitionKernel`, `uniformizedKernel`, `transitionProbMeas`,
`transitionKernelMeas`, `jumpLaw`, `jumpProcess`, `isCadlagOnIcc_jumpProcess`,
`map_jumpProcess_eq_transitionProbMeas`, `map_jumpProcess_eq_transitionProb`,
`exp_kernelOpLpCLM_ae_eq_transitionProbMeas`, and `strongMarkov_jumpChain`.
-/

public section
namespace Papers.arxiv_2608_02103
open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability Topology
open scoped ENNReal NNReal unitInterval CompactlySupported BoundedContinuousFunction

/-! ### 1. Integral Kernel Operator $\mathcal{W}$ on $C([0, 1])$ and $L^2([0, 1])$ -/
section KernelOperator

/-- Integral kernel operator `(𝒲 u) x = ∫ y : I, w (x, y) * (u y - u x)`. -/
noncomputable def kernelOp (w : I × I → ℝ) (u : I → ℝ) (x : I) : ℝ :=
  ∫ y : I, w (x, y) * (u y - u x)
/-- Definitional unfolding of `kernelOp`. -/
theorem kernelOp_def (w : I × I → ℝ) (u : I → ℝ) :
    kernelOp w u = fun x ↦ ∫ y : I, w (x, y) * (u y - u x) := by rfl
/-- Pointwise evaluation of `kernelOp`. -/
@[simp, grind =] theorem kernelOp_apply (w : I × I → ℝ) (u : I → ℝ) (x : I) :
    kernelOp w u x = ∫ y : I, w (x, y) * (u y - u x) := by rfl
/-- Complex integral kernel operator `(𝒲 u) x = ∫ y : I, (w (x, y) : ℂ) * (u y - u x)`. -/
noncomputable def kernelOpℂ (w : I × I → ℝ) (u : I → ℂ) (x : I) : ℂ :=
  ∫ y : I, (w (x, y) : ℂ) * (u y - u x)
/-- Definitional unfolding of `kernelOpℂ`. -/
theorem kernelOpℂ_def (w : I × I → ℝ) (u : I → ℂ) :
    kernelOpℂ w u = fun x ↦ ∫ y : I, (w (x, y) : ℂ) * (u y - u x) := by rfl
/-- Pointwise evaluation of `kernelOpℂ`. -/
@[simp, grind =] theorem kernelOpℂ_apply (w : I × I → ℝ) (u : I → ℂ) (x : I) :
    kernelOpℂ w u x = ∫ y : I, (w (x, y) : ℂ) * (u y - u x) := by rfl

private lemma int_mul_cont {w : I × I → ℝ} (hw : ∀ x, Integrable (fun y ↦ w (x, y)))
    (φ : C(I, ℝ)) (x : I) : Integrable (fun y ↦ w (x, y) * φ y) := by
  simpa [mul_comm] using
    (hw x).bdd_mul φ.continuous.aestronglyMeasurable (.of_forall fun y ↦ φ.norm_coe_le_norm y)
private lemma int_kdiff {w : I × I → ℝ} (hw : ∀ x, Integrable (fun y ↦ w (x, y)))
    (u : C(I, ℝ)) (x : I) : Integrable (fun y ↦ w (x, y) * (u y - u x)) :=
  ((int_mul_cont hw u x).sub ((hw x).mul_const (u x))).congr
    (.of_forall fun _ ↦ (mul_sub _ _ _).symm)

/-- Decomposition `kernelOp w u x = ∫ w(x, y) u(y) dy - (∫ w(x, y) dy) * u(x)` for `u : C(I, ℝ)`. -/
theorem kernelOp_eq_sub {w : I × I → ℝ} (hw_int : ∀ x, Integrable (fun y ↦ w (x, y)))
    (u : C(I, ℝ)) (x : I) :
    kernelOp w u x = (∫ y : I, w (x, y) * u y) - (∫ y : I, w (x, y)) * u x := by
  simp_rw [kernelOp_apply, mul_sub]
  rw [integral_sub (int_mul_cont hw_int u x) ((hw_int x).mul_const (u x)), integral_mul_const]

section KernelCLM
variable (w : I × I → ℝ) {M : ℝ} (hw_bdd : ∀ x y, |w (x, y)| ≤ M)
  (hw_int : ∀ x, Integrable (fun y ↦ w (x, y)))
  (hw_cont : ∀ φ : C(I, ℝ), Continuous fun x ↦ ∫ y : I, w (x, y) * φ y)
include hw_bdd hw_int hw_cont

/-- **Lemma 2.5 (`boundedOp`)**: bounded linear operator `kernelOp w` on `C(I, ℝ)`. -/
noncomputable def kernelOpCLM : C(I, ℝ) →L[ℝ] C(I, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨kernelOp w u, by
        have hc1 : Continuous fun x ↦ ∫ y : I, w (x, y) := by simpa using hw_cont 1
        rw [show kernelOp w u = fun x ↦ (∫ y : I, w (x, y) * u y) - (∫ y : I, w (x, y)) * u x
          from funext (kernelOp_eq_sub hw_int u)]
        exact (hw_cont u).sub (hc1.mul u.continuous)⟩
      map_add' := fun u v ↦ by
        ext x; simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply, kernelOp_apply]
        rw [← integral_add (int_kdiff hw_int u x) (int_kdiff hw_int v x)]
        exact integral_congr_ae (.of_forall fun y ↦ by ring)
      map_smul' := fun c u ↦ by
        ext x; simp only [ContinuousMap.coe_mk, ContinuousMap.smul_apply, smul_eq_mul,
          RingHom.id_apply, kernelOp_apply]
        rw [← integral_const_mul]; exact integral_congr_ae (.of_forall fun y ↦ by ring) }
    (2 * M) fun u ↦ by
      have hM : 0 ≤ M := (abs_nonneg _).trans (hw_bdd 0 0)
      rw [ContinuousMap.norm_le _ (by positivity)]; intro x
      refine abs_integral_le_integral_abs.trans ((integral_mono (int_kdiff hw_int u x).abs
        (integrable_const (M * (2 * ‖u‖))) fun y ↦ ?_).trans_eq (by simp; ring))
      rw [abs_mul]; refine mul_le_mul (hw_bdd x y) ?_ (abs_nonneg _) hM
      linarith [(abs_sub (u y) (u x)).trans (add_le_add (u.norm_coe_le_norm y)
        (u.norm_coe_le_norm x))]

/-- Pointwise evaluation of `kernelOpCLM`. -/
@[simp, grind =] theorem kernelOpCLM_apply (u : C(I, ℝ)) (x : I) :
    kernelOpCLM w hw_bdd hw_int hw_cont u x = kernelOp w u x := by rfl
/-- Operator norm bound `‖kernelOpCLM w ...‖ ≤ 2 * M`. -/
theorem norm_kernelOpCLM_le : ‖kernelOpCLM w hw_bdd hw_int hw_cont‖ ≤ 2 * M :=
  LinearMap.mkContinuous_norm_le _ (by have := (abs_nonneg _).trans (hw_bdd 0 0); positivity) _
/-- `kernelOpCLM` annihilates the constant function `1`. -/
@[simp] theorem kernelOpCLM_one : kernelOpCLM w hw_bdd hw_int hw_cont 1 = 0 := by
  ext x; simp [kernelOp_apply]
end KernelCLM

/-- Convenience constructor of `kernelOpCLM` for a continuous kernel `w : I × I → ℝ`. -/
noncomputable def kernelOpCLMOfContinuous {w : I × I → ℝ} (hw : Continuous w) :
    C(I, ℝ) →L[ℝ] C(I, ℝ) :=
  let wf : C(I × I, ℝ) := ⟨w, hw⟩
  kernelOpCLM w (M := ‖wf‖) (fun x y ↦ wf.norm_coe_le_norm (x, y))
    (fun _ ↦ (hw.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (.of_compactSpace _))
    fun φ ↦ continuous_iff_continuousAt.mpr fun _ ↦ continuousAt_of_dominated
      (bound := fun _ ↦ ‖wf‖ * ‖φ‖)
      (.of_forall fun _ ↦
        ((hw.comp (continuous_const.prodMk continuous_id)).mul φ.continuous).aestronglyMeasurable)
      (.of_forall fun x ↦ .of_forall fun y ↦ (Real.norm_eq_abs _).trans_le <| (abs_mul _ _).trans_le
        (mul_le_mul (wf.norm_coe_le_norm (x, y)) (φ.norm_coe_le_norm y) (abs_nonneg _)
          (norm_nonneg wf))) (integrable_const _) (.of_forall fun _ ↦
        ((hw.comp (continuous_id.prodMk continuous_const)).mul continuous_const).continuousAt)

/-- Pointwise evaluation of `kernelOpCLMOfContinuous`. -/
@[simp] theorem kernelOpCLMOfContinuous_apply {w : I × I → ℝ} (hw : Continuous w)
    (u : C(I, ℝ)) (x : I) :
    kernelOpCLMOfContinuous hw u x = kernelOp w u x := by
  dsimp [kernelOpCLMOfContinuous]; exact kernelOpCLM_apply w _ _ _ u x

/-- `kernelOpℂ w u` belongs to `L^2([0, 1])` with operator norm bound `2 * M`. -/
lemma memLp_kernelOpℂ (w : I × I → ℝ) {M : ℝ} (hw_meas : Measurable w)
    (hw_bdd : ∀ x y, |w (x, y)| ≤ M) (u : Lp ℂ 2 (volume : Measure I)) :
    MemLp (kernelOpℂ w (u : I → ℂ)) 2 (volume : Measure I) ∧
      eLpNorm (kernelOpℂ w (u : I → ℂ)) 2 (volume : Measure I) ≤
        ENNReal.ofReal (2 * M) * eLpNorm u 2 (volume : Measure I) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hw_bdd 0 0); let μ : Measure I := volume
  have hw_row : ∀ x : I, AEStronglyMeasurable (fun y : I ↦ (w (x, y) : ℂ)) μ := fun x ↦
    (Complex.measurable_ofReal.comp
      (hw_meas.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
  have hw_c : ∀ x y : I, ‖(w (x, y) : ℂ)‖ ≤ M := fun x y ↦ by simpa using hw_bdd x y
  have hu_int := memLp_one_iff_integrable.mp ((Lp.memLp u).mono_exponent one_le_two)
  have hT1 : eLpNorm (fun x : I ↦ ∫ y : I, (w (x, y) : ℂ) * (u : I → ℂ) y) 2 μ ≤
      ENNReal.ofReal M * eLpNorm u 2 μ := (eLpNorm_le_of_ae_bound (C := M * ‖u‖)
    (((Complex.measurable_ofReal.comp hw_meas).stronglyMeasurable.mul
      (Lp.stronglyMeasurable u).comp_snd).integral_prod_right').aestronglyMeasurable
    (.of_forall fun x ↦ by
      have hle := Lp.norm_integral_le_of_ae_norm_le_mul u (K := M)
        (g := fun y ↦ (w (x, y) : ℂ) * (u : I → ℂ) y) (.of_forall fun y ↦
          (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_right (hw_c x y) (norm_nonneg _)))
      rwa [show (μ Set.univ ^ (1 - 1 / (2 : ℝ≥0∞).toReal)).toReal = 1 by simp [μ], mul_one]
        at hle)).trans
    (by simp [μ, ENNReal.ofReal_mul hM, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top u)])
  have hT2 : eLpNorm (fun x : I ↦ Complex.ofReal (∫ y : I, w (x, y)) * (u : I → ℂ) x) 2 μ ≤
      ENNReal.ofReal M * eLpNorm u 2 μ := (eLpNorm_mono
    ((Complex.continuous_ofReal.comp_stronglyMeasurable
      hw_meas.stronglyMeasurable.integral_prod_right').aestronglyMeasurable.mul
      hu_int.aestronglyMeasurable) (g := M • (u : I → ℂ)) fun x ↦ by
        simp only [Pi.mul_apply, Pi.smul_apply, norm_mul, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg hM, Complex.norm_real]
        exact mul_le_mul_of_nonneg_right (abs_integral_le_integral_abs.trans ((integral_mono
          (Integrable.of_bound (hw_meas.comp (measurable_const.prodMk
            measurable_id)).aestronglyMeasurable.norm M (.of_forall fun y ↦ by
              simpa using hw_bdd x y)) (integrable_const M) (hw_bdd x)).trans_eq
            (by simp))) (norm_nonneg _)).trans_eq
    (by rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hM])
  have hnorm :
      eLpNorm (kernelOpℂ w (u : I → ℂ)) 2 μ ≤ ENNReal.ofReal (2 * M) * eLpNorm u 2 μ := by
    rw [show kernelOpℂ w (u : I → ℂ) = (fun x : I ↦ ∫ y : I, (w (x, y) : ℂ) * (u : I → ℂ) y) -
        (fun x : I ↦ Complex.ofReal (∫ y : I, w (x, y)) * (u : I → ℂ) x) from funext fun x ↦ by
      simp only [kernelOpℂ_apply, Pi.sub_apply, mul_sub]
      rw [integral_sub (hu_int.bdd_mul (hw_row x) (.of_forall (hw_c x)))
        ((Integrable.of_bound (hw_row x) M (.of_forall (hw_c x))).mul_const _),
        integral_mul_const, integral_complex_ofReal], two_mul, ENNReal.ofReal_add hM hM, add_mul]
    exact (eLpNorm_sub_le (p := (2 : ℝ≥0∞)) one_le_two).trans (add_le_add hT1 hT2)
  exact ⟨hnorm.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.eLpNorm_lt_top u)), hnorm⟩

/-- **Remark (boundedness on $L^2([0, 1], \mathbb{C})$)**: for measurable bounded `w`,
`kernelOpℂ w` defines a bounded `ℂ`-linear operator on `Lp ℂ 2 (volume : Measure I)`. -/
noncomputable def kernelOpLpCLM (w : I × I → ℝ) {M : ℝ} (hw_meas : Measurable w)
    (hw_bdd : ∀ x y, |w (x, y)| ≤ M) :
    MeasureTheory.Lp ℂ 2 (volume : Measure I) →L[ℂ] MeasureTheory.Lp ℂ 2 (volume : Measure I) := by
  let μ : Measure I := volume
  have hw_row : ∀ x : I, AEStronglyMeasurable (fun y : I ↦ (w (x, y) : ℂ)) μ := fun x ↦
    (Complex.measurable_ofReal.comp
      (hw_meas.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
  have hw_c : ∀ x y : I, ‖(w (x, y) : ℂ)‖ ≤ M := fun x y ↦ by simpa using hw_bdd x y
  have hint : ∀ (u : Lp ℂ 2 μ) (x : I),
      Integrable (fun y : I ↦ (w (x, y) : ℂ) * ((u : I → ℂ) y - (u : I → ℂ) x)) μ := fun u x ↦
    (((memLp_one_iff_integrable.mp ((Lp.memLp u).mono_exponent one_le_two)).bdd_mul (hw_row x)
      (.of_forall (hw_c x))).sub ((Integrable.of_bound (hw_row x) M
        (.of_forall (hw_c x))).mul_const ((u : I → ℂ) x))).congr
      (.of_forall fun _ ↦ (mul_sub _ _ _).symm)
  refine LinearMap.mkContinuous
    { toFun := fun u ↦ (memLp_kernelOpℂ w hw_meas hw_bdd u).1.toLp (kernelOpℂ w (u : I → ℂ))
      map_add' := fun u v ↦ by
        rw [← MemLp.toLp_add (memLp_kernelOpℂ w hw_meas hw_bdd u).1
            (memLp_kernelOpℂ w hw_meas hw_bdd v).1,
          MemLp.toLp_eq_toLp_iff]
        filter_upwards [Lp.coeFn_add u v] with x hx
        rw [Pi.add_apply, kernelOpℂ_apply, kernelOpℂ_apply, kernelOpℂ_apply,
          ← integral_add (hint u x) (hint v x)]
        refine integral_congr_ae ((Lp.coeFn_add u v).mono fun y hy ↦ ?_)
        change (w (x, y) : ℂ) * (((u + v : Lp ℂ 2 μ) : I → ℂ) y -
          ((u + v : Lp ℂ 2 μ) : I → ℂ) x) = _
        rw [hx, hy]; simp only [Pi.add_apply]; ring
      map_smul' := fun c u ↦ by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul c (memLp_kernelOpℂ w hw_meas hw_bdd u).1,
          MemLp.toLp_eq_toLp_iff]
        filter_upwards [Lp.coeFn_smul c u] with x hx
        rw [Pi.smul_apply, kernelOpℂ_apply, kernelOpℂ_apply, smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae ((Lp.coeFn_smul c u).mono fun y hy ↦ ?_)
        change (w (x, y) : ℂ) * (((c • u : Lp ℂ 2 μ) : I → ℂ) y -
          ((c • u : Lp ℂ 2 μ) : I → ℂ) x) = _
        rw [hx, hy]; simp only [Pi.smul_apply, smul_eq_mul]; ring } (2 * M) fun u ↦ by
    have hM : 0 ≤ M := (abs_nonneg _).trans (hw_bdd 0 0)
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [Lp.norm_def, eLpNorm_congr_ae (MemLp.coeFn_toLp (memLp_kernelOpℂ w hw_meas hw_bdd u).1),
      ← ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * M), Lp.norm_def (f := u),
      ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top u))
      (memLp_kernelOpℂ w hw_meas hw_bdd u).2

/-- Almost-everywhere representative of `kernelOpLpCLM`. -/
theorem kernelOpLpCLM_coeFn (w : I × I → ℝ) {M : ℝ} (hw_meas : Measurable w)
    (hw_bdd : ∀ x y, |w (x, y)| ≤ M) (u : Lp ℂ 2 (volume : Measure I)) :
    (kernelOpLpCLM w hw_meas hw_bdd u : I → ℂ) =ᵐ[volume] kernelOpℂ w (u : I → ℂ) := by
  dsimp only [kernelOpLpCLM]
  exact MemLp.coeFn_toLp (memLp_kernelOpℂ w hw_meas hw_bdd u).1
end KernelOperator

/-! ### 2. Positive Maximum Principle, Feller Semigroup $e^{t \mathcal{W}}$, and Cauchy Problem -/
section FellerSemigroupAndCauchy

/-- **Positive maximum principle**: if `w ≥ 0` and `u ∈ C(I, ℝ)` attains a non-negative global
maximum at `x₀ ∈ I`, then `(kernelOp w u) x₀ ≤ 0`. -/
theorem kernelOp_posMaxPrinciple {w : I × I → ℝ} (hw_nonneg : ∀ x y, 0 ≤ w (x, y))
    (u : C(I, ℝ)) {x₀ : I} (hmax : ∀ y : I, u y ≤ u x₀) (_hu₀ : 0 ≤ u x₀) :
    kernelOp w u x₀ ≤ 0 :=
  integral_nonpos fun y ↦ mul_nonpos_of_nonneg_of_nonpos (hw_nonneg x₀ y) (sub_nonpos.mpr (hmax y))

section FellerOps
variable (w : I × I → ℝ) {M : ℝ} (hw_bdd : ∀ x y, |w (x, y)| ≤ M)
  (hw_int : ∀ x, Integrable (fun y ↦ w (x, y)))
  (hw_cont : ∀ φ : C(I, ℝ), Continuous fun x ↦ ∫ y : I, w (x, y) * φ y)
include hw_bdd hw_int hw_cont

/-- The operator exponential semigroup `e^{t 𝒲}` on `C(I, ℝ)`. -/
noncomputable def fellerOpSemigroup (t : ℝ) : C(I, ℝ) →L[ℝ] C(I, ℝ) :=
  NormedSpace.exp (t • kernelOpCLM w hw_bdd hw_int hw_cont)
/-- Definitional unfolding of `fellerOpSemigroup`. -/
theorem fellerOpSemigroup_def (t : ℝ) :
    fellerOpSemigroup w hw_bdd hw_int hw_cont t =
      NormedSpace.exp (t • kernelOpCLM w hw_bdd hw_int hw_cont) := by rfl
/-- At `t = 0`, `fellerOpSemigroup` is the identity operator on `C(I, ℝ)`. -/
@[simp] theorem fellerOpSemigroup_zero :
    fellerOpSemigroup w hw_bdd hw_int hw_cont 0 = ContinuousLinearMap.id ℝ C(I, ℝ) := by
  rw [fellerOpSemigroup_def, zero_smul, NormedSpace.exp_zero]; rfl
/-- Semigroup composition law `e^{(s+t) 𝒲} = e^{s 𝒲} ∘ e^{t 𝒲}`. -/
theorem fellerOpSemigroup_add (s t : ℝ) :
    fellerOpSemigroup w hw_bdd hw_int hw_cont (s + t) =
      (fellerOpSemigroup w hw_bdd hw_int hw_cont s).comp
        (fellerOpSemigroup w hw_bdd hw_int hw_cont t) :=
  ContinuousLinearMap.exp_add_smul (kernelOpCLM w hw_bdd hw_int hw_cont) s t
/-- `fellerOpSemigroup` preserves the constant function `1`. -/
@[simp] theorem fellerOpSemigroup_one (t : ℝ) :
    fellerOpSemigroup w hw_bdd hw_int hw_cont t 1 = 1 :=
  ContinuousLinearMap.exp_apply_of_apply_eq_zero (by simp)
/-- Time derivative `d/ds (e^{s 𝒲} u₀) = 𝒲(e^{t 𝒲} u₀)`. -/
theorem hasDerivAt_fellerOpSemigroup (u₀ : C(I, ℝ)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ fellerOpSemigroup w hw_bdd hw_int hw_cont s u₀)
      (kernelOpCLM w hw_bdd hw_int hw_cont (fellerOpSemigroup w hw_bdd hw_int hw_cont t u₀)) t :=
  clmExp_hasDerivAt (kernelOpCLM w hw_bdd hw_int hw_cont) u₀ t
/-- **Uniqueness for the Cauchy problem (`CauchyProblem`)**: any path `u : ℝ → C(I, ℝ)`
with `u 0 = u₀` that is pointwise-in-`x` differentiable on `[0, ∞)` with
`∂_t u(t, x) = (𝒲 u(t))(x)` agrees with `fellerOpSemigroup ... t u₀`. -/
theorem cauchyProblem_unique {u₀ : C(I, ℝ)} {u : ℝ → C(I, ℝ)} (hu0 : u 0 = u₀)
    (hudiff : ∀ t ≥ 0, ∀ x : I,
      HasDerivWithinAt (fun s ↦ u s x) (kernelOp w (u t) x) (Set.Ici 0) t)
    {t : ℝ} (ht : 0 ≤ t) : u t = fellerOpSemigroup w hw_bdd hw_int hw_cont t u₀ :=
  exp_eq_of_pointwise_deriv (kernelOpCLM w hw_bdd hw_int hw_cont) hu0 hudiff ht

/-- Pointwise-in-`x` Cauchy problem uniqueness for `u : ℝ → I → ℝ` with `u(·, t) ∈ C([0, 1])`
and `u(x, ·)` differentiable on `[0, ∞)`. -/
theorem cauchyProblem_unique_fun {u₀ : C(I, ℝ)} {u : ℝ → I → ℝ}
    (hu0 : ∀ x : I, u 0 x = u₀ x) (hu_cont : ∀ t ≥ 0, Continuous (u t))
    (hudiff : ∀ t ≥ 0, ∀ x : I,
      HasDerivWithinAt (fun s ↦ u s x) (kernelOp w (u t) x) (Set.Ici 0) t)
    {t : ℝ} (ht : 0 ≤ t) (x : I) :
    u t x = fellerOpSemigroup w hw_bdd hw_int hw_cont t u₀ x := by
  let v : ℝ → C(I, ℝ) := fun s ↦ if hs : 0 ≤ s then ⟨u s, hu_cont s hs⟩ else u₀
  have hv0 : v 0 = u₀ := by ext y; simp [v, hu0]
  have hvdiff : ∀ s ≥ 0, ∀ y : I,
      HasDerivWithinAt (fun r ↦ v r y) (kernelOp w (v s) y) (Set.Ici 0) s := by
    intro s hs y
    have hker : kernelOp w (v s) y = kernelOp w (u s) y :=
      congrArg (fun (φ : I → ℝ) ↦ kernelOp w φ y) (funext fun z ↦ by simp [v, hs])
    rw [hker]
    exact HasDerivWithinAt.congr_of_mem (hudiff s hs y)
      (fun r hr ↦ by simp [v, show (0 : ℝ) ≤ r from hr]) hs
  have hv_eq := cauchyProblem_unique w hw_bdd hw_int hw_cont hv0 hvdiff ht
  simpa [v, ht] using congrArg (fun (φ : C(I, ℝ)) ↦ φ x) hv_eq
end FellerOps

section FellerPos
variable {w : I × I → ℝ} (hw_nonneg : ∀ x y, 0 ≤ w (x, y))
  {M : ℝ} (hw_bdd : ∀ x y, |w (x, y)| ≤ M) (hw_int : ∀ x, Integrable (fun y ↦ w (x, y)))
  (hw_cont : ∀ φ : C(I, ℝ), Continuous fun x ↦ ∫ y : I, w (x, y) * φ y)
include hw_nonneg hw_bdd hw_int hw_cont

/-- **Positivity preservation**: for `0 ≤ w` and `t ≥ 0`, `fellerOpSemigroup` preserves
non-negativity of continuous functions. -/
theorem fellerOpSemigroup_nonneg {t : ℝ} (ht : 0 ≤ t) {u : C(I, ℝ)} (hu : ∀ x, 0 ≤ u x) (x : I) :
    0 ≤ fellerOpSemigroup w hw_bdd hw_int hw_cont t u x := by
  let B : C(I, ℝ) →L[ℝ] C(I, ℝ) := kernelOpCLM w hw_bdd hw_int hw_cont + M • 1
  have hB_nonneg : ∀ v : C(I, ℝ), (∀ y, 0 ≤ v y) → ∀ y, 0 ≤ B v y := fun v hv y ↦ by
    have h1 : 0 ≤ ∫ z : I, w (y, z) * v z :=
      integral_nonneg fun z ↦ mul_nonneg (hw_nonneg y z) (hv z)
    have h2 : ∫ z : I, w (y, z) ≤ M := (integral_mono (hw_int y) (integrable_const M)
      fun z ↦ (le_abs_self _).trans (hw_bdd y z)).trans (by simp)
    rw [show B v y = kernelOp w v y + M * v y by simp [B, ContinuousLinearMap.one_def],
      kernelOp_eq_sub hw_int v y]; nlinarith [hv y]
  have hB_pow : ∀ n : ℕ, ∀ y, 0 ≤ ((B ^ n) u) y := fun n ↦ by
    induction n with
    | zero => simpa using hu
    | succ n ih =>
        intro y
        rw [pow_succ']
        exact hB_nonneg _ ih y
  let ev : (C(I, ℝ) →L[ℝ] C(I, ℝ)) →L[ℝ] ℝ :=
    (ContinuousMap.evalCLM ℝ x).comp (ContinuousLinearMap.apply ℝ C(I, ℝ) u)
  change 0 ≤ ev (fellerOpSemigroup w hw_bdd hw_int hw_cont t)
  rw [fellerOpSemigroup_def, clmExp_shift_tsum (kernelOpCLM w hw_bdd hw_int hw_cont) M t ev]
  refine mul_nonneg (Real.exp_pos _).le (tsum_nonneg fun n ↦ ?_)
  simp only [ev, Function.comp_apply, ContinuousLinearMap.coe_comp, ContinuousLinearMap.apply_apply,
    ContinuousMap.evalCLM_apply, smul_apply, smul_pow, ContinuousMap.smul_apply, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (mul_nonneg (pow_nonneg ht n) (hB_pow n x))

/-- Contraction bound `‖fellerOpSemigroup ... t u‖ ≤ ‖u‖` for `0 ≤ w` and `t ≥ 0`. -/
theorem norm_fellerOpSemigroup_le {t : ℝ} (ht : 0 ≤ t) (u : C(I, ℝ)) :
    ‖fellerOpSemigroup w hw_bdd hw_int hw_cont t u‖ ≤ ‖u‖ := by
  rw [ContinuousMap.norm_le _ (norm_nonneg u)]; intro x
  have hu_le : ∀ y, |u y| ≤ ‖u‖ := fun y ↦ (Real.norm_eq_abs (u y)).symm ▸ u.norm_coe_le_norm y
  have h1 := fellerOpSemigroup_nonneg hw_nonneg hw_bdd hw_int hw_cont ht (u := ‖u‖ • 1 - u)
    (fun y ↦ by simp [sub_nonneg.mpr ((le_abs_self _).trans (hu_le y))]) x
  have h2 := fellerOpSemigroup_nonneg hw_nonneg hw_bdd hw_int hw_cont ht (u := u + ‖u‖ • 1)
    (fun y ↦ by simp; linarith [neg_abs_le (u y), hu_le y]) x
  simp only [map_sub, map_add, map_smul, ContinuousMap.sub_apply, ContinuousMap.add_apply,
    ContinuousMap.smul_apply, smul_eq_mul, fellerOpSemigroup_one, ContinuousMap.one_apply,
    mul_one] at h1 h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩
end FellerPos
end FellerSemigroupAndCauchy

/-! ### 3. Riesz–Markov–Kakutani Transition Measures $p_t(x, \cdot)$ and Feller Semigroup -/
section TransitionSemigroup
variable {w : I × I → ℝ} (hw_nonneg : ∀ x y, 0 ≤ w (x, y))
  {M : ℝ} (hw_bdd : ∀ x y, |w (x, y)| ≤ M) (hw_int : ∀ x, Integrable (fun y ↦ w (x, y)))
  (hw_cont : ∀ φ : C(I, ℝ), Continuous fun x ↦ ∫ y : I, w (x, y) * φ y)
include hw_nonneg hw_bdd hw_int hw_cont

private def toCcI (u : C(I, ℝ)) : C_c(I, ℝ) := ⟨u, .of_compactSpace u⟩

/-- Positive linear functional `u₀ ↦ (e^{t 𝒲} u₀) x` on `C_c(I, ℝ)` for `t ≥ 0`. -/
noncomputable def transitionPosLinearMap {t : ℝ} (ht : 0 ≤ t) (x : I) : C_c(I, ℝ) →ₚ[ℝ] ℝ where
  toFun φ := fellerOpSemigroup w hw_bdd hw_int hw_cont t φ.toContinuousMap x
  map_add' φ ψ := by
    change (fellerOpSemigroup w hw_bdd hw_int hw_cont t
      (φ.toContinuousMap + ψ.toContinuousMap)) x = _
    simp
  map_smul' c φ := by
    change (fellerOpSemigroup w hw_bdd hw_int hw_cont t (c • φ.toContinuousMap)) x = _
    simp
  monotone' φ ψ hφψ := by
    simpa [sub_nonneg] using fellerOpSemigroup_nonneg hw_nonneg hw_bdd hw_int hw_cont ht
      (u := ψ.toContinuousMap - φ.toContinuousMap) (fun y ↦ sub_nonneg.mpr (hφψ y)) x

/-- Borel transition probability measure `p_t(x, ·)` representing `e^{t 𝒲}` via Riesz–Markov–
Kakutani for `t ≥ 0` (and `δ_x` for `t < 0`). -/
noncomputable def transitionProb (t : ℝ) (x : I) : Measure I :=
  if ht : 0 ≤ t then
    RealRMK.rieszMeasure (transitionPosLinearMap hw_nonneg hw_bdd hw_int hw_cont ht x)
  else Measure.dirac x
/-- For `0 ≤ t`, `transitionProb` equals the Riesz measure of `transitionPosLinearMap`. -/
theorem transitionProb_of_nonneg {t : ℝ} (ht : 0 ≤ t) (x : I) :
    transitionProb hw_nonneg hw_bdd hw_int hw_cont t x =
      RealRMK.rieszMeasure (transitionPosLinearMap hw_nonneg hw_bdd hw_int hw_cont ht x) := by
  simp only [transitionProb, ht, ↓reduceDIte]
/-- Semigroup representation `(e^{t 𝒲} u₀) x = ∫ y : I, u₀ y ∂(transitionProb ... t x)`. -/
theorem integral_transitionProb {t : ℝ} (ht : 0 ≤ t) (u₀ : C(I, ℝ)) (x : I) :
    ∫ y : I, u₀ y ∂(transitionProb hw_nonneg hw_bdd hw_int hw_cont t x) =
      fellerOpSemigroup w hw_bdd hw_int hw_cont t u₀ x := by
  rw [transitionProb_of_nonneg hw_nonneg hw_bdd hw_int hw_cont ht x]
  exact RealRMK.integral_rieszMeasure
    (transitionPosLinearMap hw_nonneg hw_bdd hw_int hw_cont ht x) (toCcI u₀)
/-- `transitionProb ... t x` is a Borel probability measure on `[0, 1]`. -/
instance isProbabilityMeasure_transitionProb (t : ℝ) (x : I) :
    IsProbabilityMeasure (transitionProb hw_nonneg hw_bdd hw_int hw_cont t x) := by
  by_cases ht : 0 ≤ t
  · have h1 := integral_transitionProb hw_nonneg hw_bdd hw_int hw_cont ht 1 x
    rw [fellerOpSemigroup_one] at h1
    have : IsFiniteMeasure (transitionProb hw_nonneg hw_bdd hw_int hw_cont t x) := by
      rw [transitionProb_of_nonneg hw_nonneg hw_bdd hw_int hw_cont ht x]; infer_instance
    change ∫ y : I, (1 : ℝ) ∂(transitionProb hw_nonneg hw_bdd hw_int hw_cont t x) = 1 at h1
    rw [integral_const, measureReal_def, smul_eq_mul, mul_one, ENNReal.toReal_eq_one_iff] at h1
    exact ⟨h1⟩
  · simp only [transitionProb, ht, ↓reduceDIte]; infer_instance

/-- Markov transition kernel `transitionKernel ... t : Kernel I I`. -/
noncomputable def transitionKernel (t : ℝ) : Kernel I I where
  toFun := transitionProb hw_nonneg hw_bdd hw_int hw_cont t
  measurable' := by
    refine measurable_measure_of_measurable_integral_boundedContinuousFunction fun g ↦ ?_
    by_cases ht : 0 ≤ t
    · simpa only [show (fun x ↦ ∫ y : I, g y ∂transitionProb hw_nonneg hw_bdd hw_int hw_cont t x) =
          fellerOpSemigroup w hw_bdd hw_int hw_cont t g.toContinuousMap from funext fun x ↦
        integral_transitionProb hw_nonneg hw_bdd hw_int hw_cont ht g.toContinuousMap x]
        using (fellerOpSemigroup w hw_bdd hw_int hw_cont t g.toContinuousMap).continuous.measurable
    · simp [transitionProb, ht, g.continuous.measurable]
/-- `transitionKernel ... t` is a Markov kernel for every `t : ℝ`. -/
instance isMarkovKernel_transitionKernel (t : ℝ) :
    IsMarkovKernel (transitionKernel hw_nonneg hw_bdd hw_int hw_cont t) :=
  ⟨fun x ↦ isProbabilityMeasure_transitionProb hw_nonneg hw_bdd hw_int hw_cont t x⟩

/-- **Feller semigroup property (`ProbabilityTheory.IsFellerSemigroup`)** for `transitionKernel`. -/
theorem isFellerSemigroup_transitionKernel :
    ProbabilityTheory.IsFellerSemigroup (transitionKernel hw_nonneg hw_bdd hw_int hw_cont) := by
  rw [ProbabilityTheory.isFellerSemigroup_iff]
  refine ⟨⟨fun t _ ↦ inferInstance, ?_, ?_⟩, ?_⟩
  · ext x : 1; refine Measure.ext_of_integral_eq_on_compactlySupported fun φ ↦ ?_
    change ∫ y : I, φ.toContinuousMap y ∂(transitionProb hw_nonneg hw_bdd hw_int hw_cont 0 x) = _
    rw [integral_transitionProb hw_nonneg hw_bdd hw_int hw_cont le_rfl φ.toContinuousMap x,
      fellerOpSemigroup_zero, ContinuousLinearMap.id_apply, Kernel.id_apply, integral_dirac]; rfl
  · intro s hs t ht; ext x : 1
    refine Measure.ext_of_integral_eq_on_compactlySupported fun φ ↦ ?_
    change ∫ z : I, φ.toContinuousMap z ∂
        (transitionProb hw_nonneg hw_bdd hw_int hw_cont (s + t) x) =
      ∫ z : I, φ.toContinuousMap z ∂((transitionKernel hw_nonneg hw_bdd hw_int hw_cont t ∘ₖ
        transitionKernel hw_nonneg hw_bdd hw_int hw_cont s) x)
    rw [integral_transitionProb hw_nonneg hw_bdd hw_int hw_cont (add_nonneg hs ht) _ x,
      Kernel.comp_apply, Measure.integral_bind
        (transitionKernel hw_nonneg hw_bdd hw_int hw_cont t).measurable.aemeasurable
        (φ.toContinuousMap.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)),
      show (fun y : I ↦ ∫ z : I, φ.toContinuousMap z ∂
          (transitionKernel hw_nonneg hw_bdd hw_int hw_cont t y)) =
          fellerOpSemigroup w hw_bdd hw_int hw_cont t φ.toContinuousMap from
        funext (integral_transitionProb hw_nonneg hw_bdd hw_int hw_cont ht φ.toContinuousMap)]
    change _ = ∫ y : I, (fellerOpSemigroup w hw_bdd hw_int hw_cont t φ.toContinuousMap) y ∂
      (transitionProb hw_nonneg hw_bdd hw_int hw_cont s x)
    rw [integral_transitionProb hw_nonneg hw_bdd hw_int hw_cont hs _ x,
      fellerOpSemigroup_add, ContinuousLinearMap.comp_apply]
  · intro t ht f
    simpa only [show
        (fun x ↦ ∫ y : I, f y ∂(transitionKernel hw_nonneg hw_bdd hw_int hw_cont t) x) =
          fellerOpSemigroup w hw_bdd hw_int hw_cont t f.toContinuousMap from funext fun x ↦
        integral_transitionProb hw_nonneg hw_bdd hw_int hw_cont ht f.toContinuousMap x]
      using (fellerOpSemigroup w hw_bdd hw_int hw_cont t f.toContinuousMap).continuous
end TransitionSemigroup

/-! ### 4. Uniformized Pure-Jump Strong Markov Process with Càdlàg Paths -/
section JumpProcess

private lemma row_integral_le {w : I × I → ℝ} {M : ℝ} (hw_bdd : ∀ x y, |w (x, y)| ≤ M)
    (hw_int : ∀ x, Integrable (fun y ↦ w (x, y))) (x : I) : ∫ y : I, w (x, y) ≤ M :=
  (integral_mono (hw_int x) (integrable_const M) fun y ↦
    (le_abs_self _).trans (hw_bdd x y)).trans (by simp)

/-- `n`-th jump time `S_n ω = ∑ k ∈ Finset.range n, ω.2 k`. -/
@[expose] def jumpTime (ω : (ℕ → I) × (ℕ → ℝ)) (n : ℕ) : ℝ := ∑ k ∈ Finset.range n, ω.2 k
/-- Definitional unfolding of `jumpTime`. -/
theorem jumpTime_def (ω : (ℕ → I) × (ℕ → ℝ)) (n : ℕ) :
    jumpTime ω n = ∑ k ∈ Finset.range n, ω.2 k := by rfl
/-- At index `0`, the jump time vanishes. -/
@[simp] theorem jumpTime_zero (ω : (ℕ → I) × (ℕ → ℝ)) : jumpTime ω 0 = 0 := by simp [jumpTime]
/-- Recurrence `jumpTime ω (n + 1) = jumpTime ω n + ω.2 n`. -/
theorem jumpTime_succ (ω : (ℕ → I) × (ℕ → ℝ)) (n : ℕ) :
    jumpTime ω (n + 1) = jumpTime ω n + ω.2 n := by simp [jumpTime, Finset.sum_range_succ]
theorem measurable_jumpTime (n : ℕ) :
    Measurable (fun ω : (ℕ → I) × (ℕ → ℝ) ↦ jumpTime ω n) :=
  Finset.measurable_sum _ fun k _ ↦ (measurable_pi_apply k).comp measurable_snd
/-- Jump count before or at time `t`: `sInf {n | t < jumpTime ω (n + 1)}`. -/
@[expose] noncomputable def jumpCount (ω : (ℕ → I) × (ℕ → ℝ)) (t : ℝ) : ℕ :=
  sInf {n : ℕ | t < jumpTime ω (n + 1)}
/-- Uniformized pure-jump process `X_t` on `[0, 1]` starting at `x`. -/
@[expose] noncomputable def jumpProcess (x : I) (ω : (ℕ → I) × (ℕ → ℝ)) (t : ℝ) : I := by
  classical
  exact if (∀ k, 0 < ω.2 k) ∧ (∀ T : ℕ, ∃ n, (T : ℝ) < jumpTime ω n) then
    ω.1 (jumpCount ω t) else x
/-- Definitional unfolding of `jumpProcess`. -/
theorem jumpProcess_def (x : I) (ω : (ℕ → I) × (ℕ → ℝ)) (t : ℝ) :
    jumpProcess x ω t = by
      classical
      exact if (∀ k, 0 < ω.2 k) ∧ (∀ T : ℕ, ∃ n, (T : ℝ) < jumpTime ω n) then
        ω.1 (jumpCount ω t) else x := by rfl
theorem jumpTime_strictMono {ω : (ℕ → I) × (ℕ → ℝ)} (hpos : ∀ k, 0 < ω.2 k) :
    StrictMono (jumpTime ω) :=
  strictMono_nat_of_lt_succ fun n ↦ by rw [jumpTime_succ]; exact lt_add_of_pos_right _ (hpos n)
theorem jumpCount_eq_zero_of_lt {ω : (ℕ → I) × (ℕ → ℝ)} (hpos : ∀ k, 0 < ω.2 k)
    {s : ℝ} (hs : s < 0) : jumpCount ω s = 0 :=
  Nat.le_zero.mp <| Nat.sInf_le <| by
    have : jumpTime ω 1 = ω.2 0 := by simp [jumpTime]
    change s < jumpTime ω 1; linarith [hpos 0]
theorem jumpCount_eq_iff {ω : (ℕ → I) × (ℕ → ℝ)} (hpos : ∀ k, 0 < ω.2 k)
    (hunb : ∀ T : ℕ, ∃ n, (T : ℝ) < jumpTime ω n) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    jumpCount ω t = n ↔ jumpTime ω n ≤ t ∧ t < jumpTime ω (n + 1) := by
  have hS : {m : ℕ | t < jumpTime ω (m + 1)}.Nonempty :=
    let ⟨T, hT⟩ := exists_nat_gt t; let ⟨N, hN⟩ := hunb T
    ⟨N, hT.trans (hN.trans_le ((jumpTime_strictMono hpos).monotone (Nat.le_succ N)))⟩
  refine ⟨?_, fun ⟨hle, hlt⟩ ↦ le_antisymm (Nat.sInf_le hlt) (le_csInf hS fun m hm ↦ ?_)⟩
  · rintro rfl; refine ⟨?_, Nat.sInf_mem hS⟩
    rcases eq_or_ne (jumpCount ω t) 0 with h0 | hn
    · rw [h0, jumpTime_zero]; exact ht
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn
      rw [hm]; by_contra! hlt; have hle_m : jumpCount ω t ≤ m := Nat.sInf_le hlt; omega
  · by_contra! hm_lt
    exact absurd (((jumpTime_strictMono hpos).monotone hm_lt).trans hle) (not_le.mpr hm)

/-- Coordinate evaluation `ω ↦ jumpProcess x ω t` is Borel measurable. -/
theorem measurable_jumpProcess_eval (x : I) (t : ℝ) :
    Measurable fun ω : (ℕ → I) × (ℕ → ℝ) ↦ jumpProcess x ω t := by
  classical
  let G : Set ((ℕ → I) × (ℕ → ℝ)) :=
    (⋂ k, {ω | 0 < ω.2 k}) ∩ (⋂ T : ℕ, ⋃ n : ℕ, {ω | (T : ℝ) < jumpTime ω n})
  have hG : MeasurableSet G := (MeasurableSet.iInter fun k ↦ measurableSet_lt measurable_const
    ((measurable_pi_apply k).comp measurable_snd)).inter (MeasurableSet.iInter fun T ↦
    .iUnion fun n ↦ measurableSet_lt measurable_const (measurable_jumpTime n))
  intro s hs
  have hbad : MeasurableSet (Gᶜ ∩ {ω : (ℕ → I) × (ℕ → ℝ) | x ∈ s}) :=
    hG.compl.inter (by by_cases hx : x ∈ s <;> simp [hx])
  have hGiff : ∀ ω, ω ∈ G ↔ (∀ k, 0 < ω.2 k) ∧ (∀ T : ℕ, ∃ n, (T : ℝ) < jumpTime ω n) := by
    simp [G]
  by_cases ht : 0 ≤ t
  · rw [show (fun ω ↦ jumpProcess x ω t) ⁻¹' s = (Gᶜ ∩ {ω | x ∈ s}) ∪ ⋃ n : ℕ,
        (G ∩ ({ω | jumpTime ω n ≤ t} ∩ {ω | t < jumpTime ω (n + 1)}) ∩ {ω | ω.1 n ∈ s}) by
      ext ω; by_cases hω : ω ∈ G
      · have hg := (hGiff ω).mp hω
        simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff,
          Set.mem_iUnion, Set.mem_ofPred_eq, hω, not_true_eq_false, false_and, true_and, false_or,
          show jumpProcess x ω t = ω.1 (jumpCount ω t) from ite_eq_left_iff.mpr fun h ↦ absurd hg h]
        exact ⟨fun h ↦ ⟨jumpCount ω t, (jumpCount_eq_iff hg.1 hg.2 ht _).mp rfl, h⟩,
          fun ⟨n, hn, hns⟩ ↦ by rwa [(jumpCount_eq_iff hg.1 hg.2 ht n).mpr hn]⟩
      · simp [jumpProcess, mt (hGiff ω).mpr hω, hω]]
    exact hbad.union (.iUnion fun n ↦ ((hG.inter ((measurableSet_le (measurable_jumpTime n)
      measurable_const).inter (measurableSet_lt measurable_const
      (measurable_jumpTime (n + 1))))).inter (hs.preimage
      ((measurable_pi_apply n).comp measurable_fst))))
  · rw [show (fun ω ↦ jumpProcess x ω t) ⁻¹' s = (Gᶜ ∩ {ω | x ∈ s}) ∪ (G ∩ {ω | ω.1 0 ∈ s}) by
      ext ω; by_cases hω : ω ∈ G
      · have hg := (hGiff ω).mp hω
        simp [jumpProcess, hg, hω, jumpCount_eq_zero_of_lt hg.1 (not_le.mp ht)]
      · simp [jumpProcess, mt (hGiff ω).mpr hω, hω]]
    exact hbad.union (hG.inter (hs.preimage ((measurable_pi_apply 0).comp measurable_fst)))

/-- **Càdlàg paths on `ℝ` (`IsCadlag`)**: every sample path `t ↦ (jumpProcess x ω t : ℝ)` is
right-continuous and admits finite left limits everywhere. -/
theorem isCadlag_jumpProcess (x : I) (ω : (ℕ → I) × (ℕ → ℝ)) :
    IsCadlag (fun t : ℝ ↦ (jumpProcess x ω t : ℝ)) := by
  classical
  by_cases hg : (∀ k, 0 < ω.2 k) ∧ (∀ T : ℕ, ∃ n, (T : ℝ) < jumpTime ω n)
  · rcases hg with ⟨hpos, hunb⟩; have hmono := jumpTime_strictMono hpos
    refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
    · by_cases ht : 0 ≤ t
      · let n := jumpCount ω t; obtain ⟨hle, hlt⟩ := (jumpCount_eq_iff hpos hunb ht n).mp rfl
        have hc : ∀ s ∈ Set.Ico t (jumpTime ω (n + 1)), (jumpProcess x ω s : ℝ) = (ω.1 n : ℝ) :=
          fun s hs ↦ by simp [jumpProcess, hpos, hunb,
            (jumpCount_eq_iff hpos hunb (ht.trans hs.1) n).mpr ⟨hle.trans hs.1, hs.2⟩]
        rw [ContinuousWithinAt, hc t ⟨le_rfl, hlt⟩]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hlt))]
          with s ⟨hs, hlt'⟩; exact (hc s ⟨hs.le, hlt'⟩).symm
      · have hc : ∀ s < (0 : ℝ), (jumpProcess x ω s : ℝ) = (ω.1 0 : ℝ) := fun s hs ↦ by
          simp [jumpProcess, hpos, hunb, jumpCount_eq_zero_of_lt hpos hs]
        rw [ContinuousWithinAt, hc t (not_le.mp ht)]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (not_le.mp ht))] with s hs
        exact (hc s hs).symm
    · by_cases ht : t ≤ 0
      · exact ⟨(ω.1 0 : ℝ), tendsto_const_nhds.congr' (eventually_nhdsWithin_iff.mpr (.of_forall
          fun s hs ↦ by
            simp [jumpProcess, hpos, hunb, jumpCount_eq_zero_of_lt hpos (hs.trans_le ht)]))⟩
      · obtain ⟨T, hT⟩ := exists_nat_gt t; obtain ⟨N, hN⟩ := hunb T
        let S := Finset.filter (fun n ↦ jumpTime ω n < t) (Finset.range (N + 1))
        have h0S : 0 ∈ S := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (Nat.zero_lt_succ N), by simpa using not_le.mp ht⟩
        let n := S.max' ⟨0, h0S⟩
        have hn_lt : jumpTime ω n < t := (Finset.mem_filter.mp (Finset.max'_mem S ⟨0, h0S⟩)).2
        have ht_le : t ≤ jumpTime ω (n + 1) := by
          by_contra! hgt
          have hle_N : n + 1 < N + 1 := by
            by_contra! hge
            exact absurd (hgt.trans (hT.trans hN)) (not_lt.mpr (hmono.monotone (by omega)))
          exact absurd (Finset.le_max' S (n + 1)
            (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hle_N, hgt⟩)) (by omega)
        refine ⟨(ω.1 n : ℝ), tendsto_const_nhds.congr' ?_⟩
        filter_upwards [inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Ioi_mem_nhds hn_lt))]
          with s ⟨hs_lt, hs_gt⟩
        have hs0 : 0 ≤ s := (jumpTime_zero ω ▸ hmono.monotone (Nat.zero_le n)).trans hs_gt.le
        simp [jumpProcess, hpos, hunb,
          (jumpCount_eq_iff hpos hunb hs0 n).mpr ⟨hs_gt.le, hs_lt.trans_le ht_le⟩]
  · rw [show (fun t : ℝ ↦ (jumpProcess x ω t : ℝ)) = fun _ ↦ (x : ℝ) from
      funext fun t ↦ by simp [jumpProcess, hg]]; exact IsCadlag.const

/-- **Càdlàg paths on `[0, 1]` (`ProbabilityTheory.IsCadlagOnIcc`)**: restriction of
`jumpProcess x ω` to `I = [0, 1]` belongs to `IsCadlagOnIcc`. -/
theorem isCadlagOnIcc_jumpProcess (x : I) (ω : (ℕ → I) × (ℕ → ℝ)) :
    ProbabilityTheory.IsCadlagOnIcc (fun t : I ↦ (jumpProcess x ω t : ℝ)) := by
  rw [ProbabilityTheory.isCadlagOnIcc_iff_isCadlag]; have hcad := isCadlag_jumpProcess x ω
  have ht : ∀ {s : Set ℝ} {t : I},
      Tendsto ((↑) : I → ℝ) (𝓝[Subtype.val ⁻¹' s] t) (𝓝[s] (t : ℝ)) := fun {s t} ↦
    tendsto_nhdsWithin_iff.mpr ⟨continuous_subtype_val.continuousAt.mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun _ hs ↦ hs⟩
  exact ⟨fun t ↦ (hcad.isRightContinuous (t : ℝ)).tendsto.comp ht,
    fun t ↦ let ⟨L, hL⟩ := hcad.tendsto_nhdsLT (t : ℝ); ⟨L, hL.comp ht⟩⟩

section Uniformized
variable {w : I × I → ℝ} {M : ℝ}
  (hw_nonneg : ∀ x y, 0 ≤ w (x, y)) (hM : 0 < M) (hw_bdd : ∀ x y, |w (x, y)| ≤ M)
  (hw_meas : Measurable w)

/-- Bounded Borel kernels `w : I × I → ℝ` are integrable along every fiber `y ↦ w (x, y)`. -/
theorem row_integrable_of_bdd {w : I × I → ℝ} {M : ℝ} (hw_meas : Measurable w)
    (hw_bdd : ∀ x y, |w (x, y)| ≤ M) (x : I) : Integrable (fun y ↦ w (x, y)) :=
  Integrable.of_bound
    (hw_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable (max M 0)
    (.of_forall fun y ↦ (Real.norm_eq_abs _).trans_le ((hw_bdd x y).trans (le_max_left _ _)))

/-- Uniformized Markov kernel `M⁻¹ • w(x, y) dy + (1 - (∫ w(x, y) dy) / M) • δ_x`
requiring only non-negativity, boundedness, and Borel measurability of `w`. -/
noncomputable def uniformizedKernel (_hw_nonneg : ∀ x y, 0 ≤ w (x, y)) (_hM : 0 < M)
    (_hw_bdd : ∀ x y, |w (x, y)| ≤ M) (hw_meas : Measurable w) : Kernel I I where
  toFun x := ENNReal.ofReal M⁻¹ • volume.withDensity (fun y ↦ ENNReal.ofReal (w (x, y))) +
    ENNReal.ofReal (1 - (∫ y : I, w (x, y)) / M) • Measure.dirac x
  measurable' := by
    classical
    refine (Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_).add
      (Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_)
    · simp only [smul_apply, smul_eq_mul, withDensity_apply _ hs]
      refine measurable_const.mul ?_
      have heq : (fun x : I ↦ ∫⁻ y in s, ENNReal.ofReal (w (x, y))) =
          fun x : I ↦ ∫⁻ y : I, (if y ∈ s then ENNReal.ofReal (w (x, y)) else 0) := by
        ext x; rw [← lintegral_indicator hs (fun y ↦ ENNReal.ofReal (w (x, y)))]
        refine lintegral_congr fun y ↦ ?_; by_cases hy : y ∈ s <;> simp [hy]
      rw [heq]
      exact Measurable.lintegral_prod_right' (Measurable.ite (hs.preimage measurable_snd)
        (ENNReal.continuous_ofReal.measurable.comp hw_meas) measurable_const)
    · simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
      exact (ENNReal.continuous_ofReal.measurable.comp (measurable_const.sub
        (hw_meas.stronglyMeasurable.integral_prod_right'.measurable.div_const M))).mul
        (measurable_one.indicator hs)

/-- Definitional unfolding of `uniformizedKernel`. -/
theorem uniformizedKernel_def (hw_nonneg : ∀ x y, 0 ≤ w (x, y)) (hM : 0 < M)
    (hw_bdd : ∀ x y, |w (x, y)| ≤ M) (hw_meas : Measurable w) (x : I) :
    uniformizedKernel hw_nonneg hM hw_bdd hw_meas x =
      ENNReal.ofReal M⁻¹ • volume.withDensity (fun y ↦ ENNReal.ofReal (w (x, y))) +
        ENNReal.ofReal (1 - (∫ y : I, w (x, y)) / M) • Measure.dirac x := by rfl

/-- `uniformizedKernel` is a Markov kernel whenever `0 ≤ w ≤ M`, `0 < M`, and `w` is
measurable. -/
instance isMarkovKernel_uniformizedKernel :
    IsMarkovKernel (uniformizedKernel hw_nonneg hM hw_bdd hw_meas) := by
  refine ⟨fun x ↦ ⟨?_⟩⟩
  have hw_int := row_integrable_of_bdd hw_meas hw_bdd
  change (ENNReal.ofReal M⁻¹ • volume.withDensity (fun y ↦ ENNReal.ofReal (w (x, y))) +
    ENNReal.ofReal (1 - (∫ y : I, w (x, y)) / M) • Measure.dirac x) Set.univ = 1
  simp only [add_apply, smul_apply, smul_eq_mul, withDensity_apply _ .univ, Measure.restrict_univ,
    Measure.dirac_apply' _ .univ, Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ofReal_integral_eq_lintegral_ofReal (hw_int x) (.of_forall (hw_nonneg x)),
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hM.le),
    ← ENNReal.ofReal_add (mul_nonneg (inv_nonneg.mpr hM.le) (integral_nonneg (hw_nonneg x)))
      (sub_nonneg.mpr ((div_le_one hM).mpr (row_integral_le hw_bdd hw_int x))),
    inv_mul_eq_div, add_sub_cancel, ENNReal.ofReal_one]

private lemma isFiniteMeasure_withDensity_ofReal {w : I × I → ℝ}
    (hw_nn : ∀ x y, 0 ≤ w (x, y)) (hw_i : ∀ x, Integrable (fun y ↦ w (x, y))) (x : I) :
    IsFiniteMeasure (volume.withDensity fun y : I ↦ ENNReal.ofReal (w (x, y))) :=
  isFiniteMeasure_withDensity <|
    (ofReal_integral_eq_lintegral_ofReal (hw_i x) (.of_forall (hw_nn x))).symm ▸
      ENNReal.ofReal_ne_top

/-- Integration against `uniformizedKernel` equals `(1 + M⁻¹ • W) φ x` for continuous `w`. -/
theorem integral_uniformizedKernel
    (hw_cont : ∀ φ : C(I, ℝ), Continuous fun x ↦ ∫ y : I, w (x, y) * φ y) (φ : C(I, ℝ)) (x : I) :
    ∫ y : I, φ y ∂(uniformizedKernel hw_nonneg hM hw_bdd hw_meas x) =
      ((1 + M⁻¹ • kernelOpCLM w hw_bdd (row_integrable_of_bdd hw_meas hw_bdd) hw_cont) φ) x := by
  have hw_int := row_integrable_of_bdd hw_meas hw_bdd
  let μ₁ := volume.withDensity (fun y : I ↦ ENNReal.ofReal (w (x, y)))
  have : IsFiniteMeasure μ₁ := isFiniteMeasure_withDensity_ofReal hw_nonneg hw_int x
  have := μ₁.smul_finite (c := ENNReal.ofReal M⁻¹) ENNReal.ofReal_ne_top
  have := (Measure.dirac x).smul_finite
    (c := ENNReal.ofReal (1 - (∫ y : I, w (x, y)) / M)) ENNReal.ofReal_ne_top
  change ∫ y : I, φ y ∂(ENNReal.ofReal M⁻¹ • μ₁ +
    ENNReal.ofReal (1 - (∫ y : I, w (x, y)) / M) • Measure.dirac x) = _
  rw [integral_add_measure (φ.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
      (φ.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)),
    integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hM.le),
    ENNReal.toReal_ofReal (sub_nonneg.mpr ((div_le_one hM).mpr (row_integral_le hw_bdd hw_int x))),
    TauCeti.Probability.integral_withDensity_ofReal (hw_int x).aestronglyMeasurable.aemeasurable
      (.of_forall (hw_nonneg x)), integral_dirac' _ _ φ.continuous.stronglyMeasurable]
  simp only [smul_eq_mul, add_apply, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply,
    smul_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply, kernelOpCLM_apply]
  rw [kernelOp_eq_sub hw_int φ x]; ring

/-- `n`-step transition integral of `uniformizedKernel` equals `((1 + M⁻¹ • W) ^ n) φ x`. -/
theorem integral_uniformizedKernel_pow
    (hw_cont : ∀ φ : C(I, ℝ), Continuous fun x ↦ ∫ y : I, w (x, y) * φ y)
    (n : ℕ) (φ : C(I, ℝ)) (x : I) :
    ∫ y : I, φ y ∂((uniformizedKernel hw_nonneg hM hw_bdd hw_meas ^ n) x) =
      (((1 + M⁻¹ • kernelOpCLM w hw_bdd (row_integrable_of_bdd hw_meas hw_bdd) hw_cont) ^ n) φ)
        x := by
  let K := uniformizedKernel hw_nonneg hM hw_bdd hw_meas
  let P := (1 : C(I, ℝ) →L[ℝ] C(I, ℝ)) +
    M⁻¹ • kernelOpCLM w hw_bdd (row_integrable_of_bdd hw_meas hw_bdd) hw_cont
  induction n generalizing φ x with
  | zero =>
      rw [pow_zero, pow_zero, Kernel.one_def, Kernel.id_apply, ContinuousLinearMap.one_def,
        ContinuousLinearMap.id_apply]
      exact integral_dirac' (φ : I → ℝ) x φ.continuous.stronglyMeasurable
  | succ n ih =>
      change ∫ y : I, φ y ∂((K ^ (n + 1)) x) = _; nth_rw 1 [Nat.add_comm n 1]
      rw [Kernel.pow_add, pow_one, Kernel.comp_apply, Measure.integral_bind
          K.measurable.aemeasurable
          (φ.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)),
        show (fun y : I ↦ ∫ z : I, φ z ∂(K y)) = fun y ↦ (P φ) y from
          funext (integral_uniformizedKernel hw_nonneg hM hw_bdd hw_meas hw_cont φ),
        ih (P φ) x, pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]

/-- Uniformized Borel transition probability measure
`∑' n, exp(-(M*t)) ((M*t)^n / n!) (K ^ n) x` for `t ≥ 0` (and `δ_x` for `t < 0`), requiring
only non-negativity, boundedness, and Borel measurability of `w`. -/
@[expose] noncomputable def transitionProbMeas (hw_nonneg : ∀ x y, 0 ≤ w (x, y)) (hM : 0 < M)
    (hw_bdd : ∀ x y, |w (x, y)| ≤ M) (hw_meas : Measurable w) (t : ℝ) (x : I) : Measure I :=
  if 0 ≤ t then
    Measure.sum fun n : ℕ ↦
      ENNReal.ofReal (Real.exp (-(M * t)) * ((M * t) ^ n / (n.factorial : ℝ))) •
        ((uniformizedKernel hw_nonneg hM hw_bdd hw_meas ^ n) x)
  else Measure.dirac x

/-- Definitional unfolding of `transitionProbMeas`. -/
theorem transitionProbMeas_def (hw_nonneg : ∀ x y, 0 ≤ w (x, y)) (hM : 0 < M)
    (hw_bdd : ∀ x y, |w (x, y)| ≤ M) (hw_meas : Measurable w) (t : ℝ) (x : I) :
    transitionProbMeas hw_nonneg hM hw_bdd hw_meas t x =
      if 0 ≤ t then
        Measure.sum fun n : ℕ ↦
          ENNReal.ofReal (Real.exp (-(M * t)) * ((M * t) ^ n / (n.factorial : ℝ))) •
            ((uniformizedKernel hw_nonneg hM hw_bdd hw_meas ^ n) x)
      else Measure.dirac x := by rfl

private lemma transitionProbMeas_of_nonneg (hw_nonneg : ∀ x y, 0 ≤ w (x, y)) (hM : 0 < M)
    (hw_bdd : ∀ x y, |w (x, y)| ≤ M) (hw_meas : Measurable w) {t : ℝ} (ht : 0 ≤ t) (x : I) :
    transitionProbMeas hw_nonneg hM hw_bdd hw_meas t x =
      Measure.sum fun n : ℕ ↦
        ENNReal.ofReal (Real.exp (-(M * t)) * ((M * t) ^ n / (n.factorial : ℝ))) •
          ((uniformizedKernel hw_nonneg hM hw_bdd hw_meas ^ n) x) := by
  simp only [transitionProbMeas_def, ht, ↓reduceIte]

private lemma poisson_hasSum_one (r : ℝ) :
    HasSum (fun n : ℕ ↦ Real.exp (-r) * (r ^ n / (n.factorial : ℝ))) 1 := by
  have h1 := (NormedSpace.expSeries_div_hasSum_exp r).mul_left (Real.exp (-r))
  rwa [← Real.exp_eq_exp_ℝ, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at h1

private lemma poisson_ofReal_tsum {r : ℝ} (hr : 0 ≤ r) :
    (∑' n : ℕ, ENNReal.ofReal (Real.exp (-r) * (r ^ n / (n.factorial : ℝ)))) = 1 := by
  have hhas : HasSum (fun n : ℕ ↦
      ENNReal.ofReal (Real.exp (-r) * (r ^ n / (n.factorial : ℝ)))) 1 := by
    have h0 := (ENNReal.continuous_ofReal.tendsto 1).comp (poisson_hasSum_one r)
    rw [ENNReal.ofReal_one] at h0
    refine h0.congr fun s ↦ ?_
    exact ENNReal.ofReal_sum_of_nonneg (s := s)
      (f := fun n : ℕ ↦ Real.exp (-r) * (r ^ n / (n.factorial : ℝ))) fun n _ ↦ by positivity
  exact hhas.tsum_eq

/-- `transitionProbMeas ... t x` is a Borel probability measure on `[0, 1]`. -/
instance isProbabilityMeasure_transitionProbMeas (t : ℝ) (x : I) :
    IsProbabilityMeasure (transitionProbMeas hw_nonneg hM hw_bdd hw_meas t x) := by
  by_cases ht : 0 ≤ t
  · refine ⟨?_⟩
    rw [transitionProbMeas_of_nonneg hw_nonneg hM hw_bdd hw_meas ht x, Measure.sum_apply _ .univ]
    simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact poisson_ofReal_tsum (mul_nonneg hM.le ht)
  · simp only [transitionProbMeas_def, ht, ↓reduceIte]; infer_instance

/-- Uniformized Markov transition kernel `transitionKernelMeas ... t : Kernel I I` requiring only
measurability and boundedness of `0 ≤ w ≤ M`. -/
@[expose] noncomputable def transitionKernelMeas (hw_nonneg : ∀ x y, 0 ≤ w (x, y)) (hM : 0 < M)
    (hw_bdd : ∀ x y, |w (x, y)| ≤ M) (hw_meas : Measurable w) (t : ℝ) : Kernel I I where
  toFun := transitionProbMeas hw_nonneg hM hw_bdd hw_meas t
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    by_cases ht : 0 ≤ t
    · simp only [transitionProbMeas_def, ht, ↓reduceIte, Measure.sum_apply _ hs, smul_apply,
        smul_eq_mul]
      exact Measurable.tsum fun n ↦
        measurable_const.mul ((uniformizedKernel hw_nonneg hM hw_bdd hw_meas ^ n).measurable_coe hs)
    · simp only [transitionProbMeas_def, ht, ↓reduceIte, Measure.dirac_apply' _ hs]
      exact measurable_one.indicator hs

/-- Definitional unfolding of `transitionKernelMeas`. -/
theorem transitionKernelMeas_def (hw_nonneg : ∀ x y, 0 ≤ w (x, y)) (hM : 0 < M)
    (hw_bdd : ∀ x y, |w (x, y)| ≤ M) (hw_meas : Measurable w) (t : ℝ) (x : I) :
    transitionKernelMeas hw_nonneg hM hw_bdd hw_meas t x =
      transitionProbMeas hw_nonneg hM hw_bdd hw_meas t x := by rfl

/-- `transitionKernelMeas ... t` is a Markov kernel for every `t : ℝ`. -/
instance isMarkovKernel_transitionKernelMeas (t : ℝ) :
    IsMarkovKernel (transitionKernelMeas hw_nonneg hM hw_bdd hw_meas t) :=
  ⟨fun x ↦ isProbabilityMeasure_transitionProbMeas hw_nonneg hM hw_bdd hw_meas t x⟩

/-- At `t = 0`, `transitionKernelMeas` is the identity kernel. -/
theorem transitionKernelMeas_zero :
    transitionKernelMeas hw_nonneg hM hw_bdd hw_meas 0 = Kernel.id := by
  ext x s hs
  rw [transitionKernelMeas_def, transitionProbMeas_of_nonneg hw_nonneg hM hw_bdd hw_meas le_rfl x,
    Measure.sum_apply _ hs, tsum_eq_single 0]
  · simp [Kernel.one_def, Kernel.id_apply]
  · intro n hn
    simp [hn]

private def natAntidiagSigmaEquiv : (Σ k : ℕ, Fin (k + 1)) ≃ ℕ × ℕ where
  toFun p := (p.2.1, p.1 - p.2.1)
  invFun p := ⟨p.1 + p.2, ⟨p.1, Nat.lt_succ_of_le (Nat.le_add_right _ _)⟩⟩
  left_inv p := by
    rcases p with ⟨k, ⟨i, hi⟩⟩
    refine Sigma.ext (Nat.add_sub_cancel' (Nat.le_of_lt_succ hi)) ?_
    exact (Fin.heq_ext_iff (congrArg Nat.succ (Nat.add_sub_cancel' (Nat.le_of_lt_succ hi)))).mpr rfl
  right_inv p := Prod.ext rfl (Nat.add_sub_cancel_left p.1 p.2)

private lemma poisson_cauchy_prod (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (k : ℕ) :
    ∑ i : Fin (k + 1), ENNReal.ofReal (Real.exp (-a) * (a ^ i.1 / (i.1.factorial : ℝ))) *
        ENNReal.ofReal (Real.exp (-b) * (b ^ (k - i.1) / ((k - i.1).factorial : ℝ))) =
      ENNReal.ofReal (Real.exp (-(a + b)) * ((a + b) ^ k / (k.factorial : ℝ))) := by
  have hprod (i : Fin (k + 1)) :
      ENNReal.ofReal (Real.exp (-a) * (a ^ i.1 / (i.1.factorial : ℝ))) *
          ENNReal.ofReal (Real.exp (-b) * (b ^ (k - i.1) / ((k - i.1).factorial : ℝ))) =
        ENNReal.ofReal ((Real.exp (-(a + b)) / (k.factorial : ℝ)) *
          ((k.choose i.1 : ℝ) * a ^ i.1 * b ^ (k - i.1))) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hch : (k.choose i.1 : ℝ) =
        (k.factorial : ℝ) / ((i.1.factorial : ℝ) * ((k - i.1).factorial : ℝ)) := by
      have hnat := Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ i.2)
      have hcast : (k.choose i.1 : ℝ) * ((i.1.factorial : ℝ) * ((k - i.1).factorial : ℝ)) =
          (k.factorial : ℝ) := by
        exact_mod_cast (mul_assoc (k.choose i.1) i.1.factorial (k - i.1).factorial).symm.trans hnat
      have hne : (i.1.factorial : ℝ) * ((k - i.1).factorial : ℝ) ≠ 0 := by positivity
      exact (eq_div_iff hne).mpr hcast
    rw [hch, neg_add, Real.exp_add]
    have hkne : (k.factorial : ℝ) ≠ 0 := by positivity
    field_simp [hkne]
  simp_rw [hprod]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by positivity]
  congr 1
  rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range
      (fun i ↦ (k.choose i : ℝ) * a ^ i * b ^ (k - i)) (k + 1),
    Finset.sum_congr rfl fun i _ ↦ (by ring : (k.choose i : ℝ) * a ^ i * b ^ (k - i) =
      a ^ i * b ^ (k - i) * (k.choose i : ℝ)),
    ← add_pow a b k]
  ring

/-- **Chapman–Kolmogorov semigroup identity** for `transitionKernelMeas`:
`transitionKernelMeas ... t ∘ₖ transitionKernelMeas ... s = transitionKernelMeas ... (s + t)`. -/
theorem transitionKernelMeas_comp {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    transitionKernelMeas hw_nonneg hM hw_bdd hw_meas t ∘ₖ
        transitionKernelMeas hw_nonneg hM hw_bdd hw_meas s =
      transitionKernelMeas hw_nonneg hM hw_bdd hw_meas (s + t) := by
  let K := uniformizedKernel hw_nonneg hM hw_bdd hw_meas
  let cs : ℕ → ℝ := fun n ↦ Real.exp (-(M * s)) * ((M * s) ^ n / (n.factorial : ℝ))
  let ct : ℕ → ℝ := fun n ↦ Real.exp (-(M * t)) * ((M * t) ^ n / (n.factorial : ℝ))
  ext x B hB
  rw [Kernel.comp_apply' _ _ _ hB, transitionKernelMeas_def,
    transitionProbMeas_of_nonneg hw_nonneg hM hw_bdd hw_meas hs x, lintegral_sum_measure]
  have hterm (m : ℕ) :
      ∫⁻ y, transitionKernelMeas hw_nonneg hM hw_bdd hw_meas t y B ∂
          (ENNReal.ofReal (cs m) • ((K ^ m) x)) =
        ∑' n : ℕ, ENNReal.ofReal (cs m) * ENNReal.ofReal (ct n) * ((K ^ (m + n)) x B) := by
    rw [lintegral_smul_measure, smul_eq_mul]
    have hfn : (fun y : I ↦ transitionKernelMeas hw_nonneg hM hw_bdd hw_meas t y B) =
        fun y : I ↦ ∑' n : ℕ, ENNReal.ofReal (ct n) * ((K ^ n) y B) := funext fun y ↦ by
      rw [transitionKernelMeas_def, transitionProbMeas_of_nonneg hw_nonneg hM hw_bdd hw_meas ht y,
        Measure.sum_apply _ hB]
      simp only [smul_apply, smul_eq_mul]; rfl
    have hts : (∫⁻ y : I, ∑' n : ℕ, ENNReal.ofReal (ct n) * ((K ^ n) y B) ∂((K ^ m) x)) =
        ∑' n : ℕ, ∫⁻ y : I, ENNReal.ofReal (ct n) * ((K ^ n) y B) ∂((K ^ m) x) :=
      lintegral_tsum fun n ↦
        (measurable_const.mul ((K ^ n).measurable_coe hB) :
          Measurable fun y : I ↦ ENNReal.ofReal (ct n) * ((K ^ n) y B)).aemeasurable
    rw [hfn, hts, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [lintegral_const_mul _ ((K ^ n).measurable_coe hB),
      Kernel.pow_add_apply_eq_lintegral K m n x hB]; ring
  have hsum_eq :
      (∑' m : ℕ, ∫⁻ y, transitionKernelMeas hw_nonneg hM hw_bdd hw_meas t y B ∂
          (ENNReal.ofReal (cs m) • ((K ^ m) x))) =
        ∑' m : ℕ, ∑' n : ℕ, ENNReal.ofReal (cs m) * ENNReal.ofReal (ct n) *
          ((K ^ (m + n)) x B) := tsum_congr hterm
  change (∑' m : ℕ, ∫⁻ y, transitionKernelMeas hw_nonneg hM hw_bdd hw_meas t y B ∂
      (ENNReal.ofReal (cs m) • ((K ^ m) x))) = _
  have hsig :
      (∑' p : Σ k : ℕ, Fin (k + 1), ENNReal.ofReal (cs (natAntidiagSigmaEquiv p).1) *
          ENNReal.ofReal (ct (natAntidiagSigmaEquiv p).2) *
          ((K ^ ((natAntidiagSigmaEquiv p).1 + (natAntidiagSigmaEquiv p).2)) x B)) =
        ∑' k : ℕ, ∑' i : Fin (k + 1), ENNReal.ofReal (cs (natAntidiagSigmaEquiv ⟨k, i⟩).1) *
          ENNReal.ofReal (ct (natAntidiagSigmaEquiv ⟨k, i⟩).2) *
          ((K ^ ((natAntidiagSigmaEquiv ⟨k, i⟩).1 + (natAntidiagSigmaEquiv ⟨k, i⟩).2)) x B) :=
    tsum_sigma' _
  rw [hsum_eq, ← tsum_prod' (f := fun p : ℕ × ℕ ↦
      ENNReal.ofReal (cs p.1) * ENNReal.ofReal (ct p.2) * ((K ^ (p.1 + p.2)) x B)),
    ← natAntidiagSigmaEquiv.tsum_eq, hsig, transitionKernelMeas_def,
    transitionProbMeas_of_nonneg hw_nonneg hM hw_bdd hw_meas (add_nonneg hs ht) x,
    Measure.sum_apply _ hB]
  refine tsum_congr fun k ↦ ?_; rw [tsum_fintype, smul_apply, smul_eq_mul]
  have hf_k (i : Fin (k + 1)) :
      (ENNReal.ofReal (cs (natAntidiagSigmaEquiv ⟨k, i⟩).1) *
          ENNReal.ofReal (ct (natAntidiagSigmaEquiv ⟨k, i⟩).2) *
          ((K ^ ((natAntidiagSigmaEquiv ⟨k, i⟩).1 + (natAntidiagSigmaEquiv ⟨k, i⟩).2)) x B)) =
        (ENNReal.ofReal (cs i.1) * ENNReal.ofReal (ct (k - i.1))) * ((K ^ k) x B) := by
    change ENNReal.ofReal (cs i.1) * ENNReal.ofReal (ct (k - i.1)) *
        ((K ^ (i.1 + (k - i.1))) x B) = _
    rw [Nat.add_sub_cancel' (Nat.le_of_lt_succ i.2)]
  simp_rw [hf_k, ← Finset.sum_mul]; dsimp only [cs, ct]
  rw [poisson_cauchy_prod (M * s) (M * t) (mul_nonneg hM.le hs) (mul_nonneg hM.le ht) k,
    ← mul_add M s t]

/-- When `w` also maps `C(I, ℝ)` continuously to `C(I, ℝ)`, the measurable transition kernel
`transitionProbMeas` coincides with the Riesz–Markov–Kakutani measure `transitionProb`. -/
theorem transitionProbMeas_eq_transitionProb
    (hw_cont : ∀ φ : C(I, ℝ), Continuous fun x ↦ ∫ y : I, w (x, y) * φ y) (t : ℝ) (x : I) :
    transitionProbMeas hw_nonneg hM hw_bdd hw_meas t x =
      transitionProb hw_nonneg hw_bdd (row_integrable_of_bdd hw_meas hw_bdd) hw_cont t x := by
  by_cases ht : 0 ≤ t
  · have hw_int := row_integrable_of_bdd hw_meas hw_bdd
    let K := uniformizedKernel hw_nonneg hM hw_bdd hw_meas
    let W := kernelOpCLM w hw_bdd hw_int hw_cont
    refine Measure.ext_of_integral_eq_on_compactlySupported fun φ₀ ↦ ?_
    let φ : C(I, ℝ) := φ₀.toContinuousMap
    change ∫ y : I, φ y ∂(transitionProbMeas hw_nonneg hM hw_bdd hw_meas t x) =
      ∫ y : I, φ y ∂(transitionProb hw_nonneg hw_bdd hw_int hw_cont t x)
    let μseq : ℕ → Measure I := fun n ↦
      ENNReal.ofReal (Real.exp (-(M * t)) * ((M * t) ^ n / (n.factorial : ℝ))) • ((K ^ n) x)
    have hsum_norm : Summable fun n : ℕ ↦ ∫ y : I, ‖(φ y : ℝ)‖ ∂(μseq n) := by
      refine (((poisson_hasSum_one (M * t)).summable).mul_left ‖φ‖).of_nonneg_of_le
        (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun n ↦ ?_
      dsimp only [μseq]
      rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact (integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) (integrable_const ‖φ‖)
        (.of_forall fun y ↦ φ.norm_coe_le_norm y)).trans (by simp)
    have hint_seq (n : ℕ) : Integrable (fun y : I ↦ φ y) (μseq n) :=
      (φ.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)).smul_measure
        ENNReal.ofReal_ne_top
    rw [transitionProbMeas_of_nonneg hw_nonneg hM hw_bdd hw_meas ht x,
      integral_sum_measure (integrable_sum_measure hint_seq hsum_norm),
      integral_transitionProb hw_nonneg hw_bdd hw_int hw_cont ht φ x]
    have hterm (n : ℕ) : ∫ y : I, φ y ∂(μseq n) =
        Real.exp (-(M * t)) * ((M * t) ^ n / (n.factorial : ℝ)) * (((1 + M⁻¹ • W) ^ n) φ x) := by
      dsimp only [μseq]
      rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
        integral_uniformizedKernel_pow hw_nonneg hM hw_bdd hw_meas hw_cont n φ x]
    simp_rw [hterm]
    let ev : (C(I, ℝ) →L[ℝ] C(I, ℝ)) →L[ℝ] ℝ :=
      (ContinuousMap.evalCLM ℝ x).comp (ContinuousLinearMap.apply ℝ C(I, ℝ) φ)
    change ∑' n : ℕ, Real.exp (-(M * t)) * ((M * t) ^ n / (n.factorial : ℝ)) *
        ev ((1 + M⁻¹ • W) ^ n) = ev (fellerOpSemigroup w hw_bdd hw_int hw_cont t)
    rw [fellerOpSemigroup_def]; exact (clmExp_shift_uniformized W hM.ne' t ev).symm
  · simp [transitionProbMeas_def, transitionProb, ht]

/-- Path law of the uniformized Markov chain `((X_n)_{n ≥ 0}, (τ_k)_{k ≥ 0})` on
`(ℕ → I) × (ℕ → ℝ)` with i.i.d. `Exp(M)` interarrival times. -/
@[expose] noncomputable def jumpLaw (hw_nonneg : ∀ x y, 0 ≤ w (x, y)) (hM : 0 < M)
    (hw_bdd : ∀ x y, |w (x, y)| ≤ M) (hw_meas : Measurable w) (x : I) :
    Measure ((ℕ → I) × (ℕ → ℝ)) :=
  (markovChainLaw (Measure.dirac x) (uniformizedKernel hw_nonneg hM hw_bdd hw_meas)).prod
    (Measure.infinitePi fun _ : ℕ ↦ expMeasure M)

/-- Definitional unfolding of `jumpLaw`. -/
theorem jumpLaw_def (hw_nonneg : ∀ x y, 0 ≤ w (x, y)) (hM : 0 < M)
    (hw_bdd : ∀ x y, |w (x, y)| ≤ M) (hw_meas : Measurable w) (x : I) :
    jumpLaw hw_nonneg hM hw_bdd hw_meas x =
      (markovChainLaw (Measure.dirac x) (uniformizedKernel hw_nonneg hM hw_bdd hw_meas)).prod
        (Measure.infinitePi fun _ : ℕ ↦ expMeasure M) := by rfl

/-- `jumpLaw ... x` is a probability measure. -/
instance isProbabilityMeasure_jumpLaw (x : I) :
    IsProbabilityMeasure (jumpLaw hw_nonneg hM hw_bdd hw_meas x) := by
  have := isProbabilityMeasure_expMeasure hM; unfold jumpLaw; infer_instance

/-- First coordinate process `ω ↦ ω.1` under `jumpLaw` has law
`markovChainLaw (Measure.dirac x) uniformizedKernel`. -/
theorem jumpLaw_map_fst (x : I) :
    (jumpLaw hw_nonneg hM hw_bdd hw_meas x).map Prod.fst =
      markovChainLaw (Measure.dirac x) (uniformizedKernel hw_nonneg hM hw_bdd hw_meas) := by
  have := isProbabilityMeasure_expMeasure hM; simp [jumpLaw]

theorem jumpLaw_hasLaw_interarrival (x : I) (k : ℕ) :
    HasLaw (fun ω : (ℕ → I) × (ℕ → ℝ) ↦ ω.2 k) (expMeasure M)
      (jumpLaw hw_nonneg hM hw_bdd hw_meas x) := by
  have := isProbabilityMeasure_expMeasure hM
  exact (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ expMeasure M) k).hasLaw.comp
    (measurePreserving_snd
      (μ := markovChainLaw (Measure.dirac x) (uniformizedKernel hw_nonneg hM hw_bdd hw_meas))
      (ν := Measure.infinitePi fun _ : ℕ ↦ expMeasure M)).hasLaw

theorem hasLaw_jumpTime (x : I) {n : ℕ} (hn : 0 < n) :
    HasLaw (fun ω ↦ jumpTime ω n) (gammaMeasure n M)
      (jumpLaw hw_nonneg hM hw_bdd hw_meas x) := by
  have := isProbabilityMeasure_expMeasure hM
  have hind : iIndepFun (fun (k : ℕ) (ω : (ℕ → I) × (ℕ → ℝ)) ↦ ω.2 k)
      (jumpLaw hw_nonneg hM hw_bdd hw_meas x) :=
    (iIndepFun_iff_hasLaw_Pi_infinitePi
      (jumpLaw_hasLaw_interarrival hw_nonneg hM hw_bdd hw_meas x)
      measurable_snd.aemeasurable).2 (measurePreserving_snd
        (μ := markovChainLaw (Measure.dirac x)
          (uniformizedKernel hw_nonneg hM hw_bdd hw_meas))
        (ν := Measure.infinitePi fun _ : ℕ ↦ expMeasure M)).hasLaw
  simpa [jumpTime, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] using
    hind.hasLaw_sum_gammaMeasure hM (Finset.nonempty_range_iff.mpr hn.ne')
      (fun _ _ ↦ zero_lt_one) fun k _ ↦ by
        simpa [expMeasure] using jumpLaw_hasLaw_interarrival hw_nonneg hM hw_bdd hw_meas x k

theorem jumpLaw_ae_good (x : I) :
    ∀ᵐ ω ∂(jumpLaw hw_nonneg hM hw_bdd hw_meas x),
      (∀ k, 0 < ω.2 k) ∧ (∀ T : ℕ, ∃ n, (T : ℝ) < jumpTime ω n) := by
  let P := jumpLaw hw_nonneg hM hw_bdd hw_meas x
  have hpos : ∀ᵐ ω ∂P, ∀ k, 0 < ω.2 k := ae_all_iff.mpr fun k ↦
    ae_pos_of_hasLaw_expMeasure (jumpLaw_hasLaw_interarrival hw_nonneg hM hw_bdd hw_meas x k)
  refine hpos.and (ae_all_iff.mpr fun T ↦ ?_)
  let E : ℕ → Set ((ℕ → I) × (ℕ → ℝ)) :=
    fun n ↦ (⋂ k, {ω | 0 < ω.2 k}) ∩ {ω | jumpTime ω (n + 1) ≤ T}
  have hE_meas : ∀ n, MeasurableSet (E n) := fun n ↦
    (MeasurableSet.iInter fun k ↦ measurableSet_lt measurable_const
      ((measurable_pi_apply k).comp measurable_snd)).inter
      (measurableSet_le (measurable_jumpTime (n + 1)) measurable_const)
  have hE_lim : Tendsto (fun n ↦ P (E n)) atTop (𝓝 0) := by
    have hsum : Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range n, (M * (T : ℝ)) ^ j / j.factorial)
        atTop (𝓝 (Real.exp (M * T))) :=
      congrFun Real.exp_eq_exp_ℝ (M * T) ▸ (NormedSpace.expSeries_div_hasSum_exp _).tendsto_sum_nat
    have hreg : Tendsto (fun n : ℕ ↦ regularizedGamma ((n + 1 : ℕ) : ℝ) (M * T)) atTop (𝓝 0) := by
      refine Tendsto.congr
        (fun n ↦ (regularizedGamma_natCast n.succ_ne_zero (by positivity)).symm) ?_
      have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((hsum.comp (tendsto_add_atTop_nat 1)).const_mul (Real.exp (-(M * T))))
      rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero, sub_self] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hreg) (fun _ ↦ bot_le) fun n ↦ ?_
    refine (measure_mono (s := E n) (t := {ω | jumpTime ω (n + 1) ≤ (T : ℝ)})
      fun _ hω ↦ hω.2).trans ?_
    rw [← ENNReal.ofReal_toReal (measure_ne_top P _), ← measureReal_def]
    simpa only [Nat.cast_succ] using ENNReal.ofReal_le_ofReal
      (TauCeti.Probability.measureReal_le_of_hasLaw_gammaMeasure (Nat.cast_pos.mpr n.succ_pos) hM
        (hasLaw_jumpTime hw_nonneg hM hw_bdd hw_meas x n.succ_pos) T).le
  have hae_not : ∀ᵐ ω ∂P, ω ∉ ⋂ n, E n := by
    rw [ae_iff, show ({a | ¬a ∉ ⋂ n, E n} : Set ((ℕ → I) × (ℕ → ℝ))) = ⋂ n, E n by ext; simp]
    refine tendsto_nhds_unique (tendsto_measure_iInter_atTop
      (fun n ↦ (hE_meas n).nullMeasurableSet) (fun m n hmn ω ⟨hk, hle⟩ ↦ ⟨hk, ?_⟩)
      ⟨0, measure_ne_top _ _⟩) hE_lim
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hmn))
      fun k _ _ ↦ (Set.mem_iInter.mp hk k).out.le).trans hle
  filter_upwards [hpos, hae_not] with ω hk hnot
  obtain ⟨n, hn⟩ := not_forall.mp (mt Set.mem_iInter.mpr hnot)
  exact ⟨n + 1, not_le.mp fun hle ↦ hn ⟨Set.mem_iInter.mpr hk, hle⟩⟩

/-- **Marginal law identification (measurable version)**: at every time `t ≥ 0`, the distribution
of `jumpProcess x · t` under `jumpLaw ... x` equals `transitionProbMeas ... t x`, with no
Feller-continuity assumption on `w`. -/
theorem map_jumpProcess_eq_transitionProbMeas (x : I) {t : ℝ} (ht : 0 ≤ t) :
    (jumpLaw hw_nonneg hM hw_bdd hw_meas x).map (fun ω ↦ jumpProcess x ω t) =
      transitionProbMeas hw_nonneg hM hw_bdd hw_meas t x := by
  let P := jumpLaw hw_nonneg hM hw_bdd hw_meas x
  let K := uniformizedKernel hw_nonneg hM hw_bdd hw_meas
  let μ_pi := Measure.infinitePi fun _ : ℕ ↦ expMeasure M
  have := isProbabilityMeasure_expMeasure hM
  let G : Set ((ℕ → I) × (ℕ → ℝ)) :=
    (⋂ k, {ω | 0 < ω.2 k}) ∩ (⋂ T : ℕ, ⋃ n : ℕ, {ω | (T : ℝ) < jumpTime ω n})
  have hG_meas : MeasurableSet G := (MeasurableSet.iInter fun k ↦ measurableSet_lt measurable_const
    ((measurable_pi_apply k).comp measurable_snd)).inter (MeasurableSet.iInter fun T ↦
    .iUnion fun n ↦ measurableSet_lt measurable_const (measurable_jumpTime n))
  have hG_ae : ∀ᵐ ω ∂P, ω ∈ G := by
    filter_upwards [jumpLaw_ae_good hw_nonneg hM hw_bdd hw_meas x] with ω hω
    simpa [G] using hω
  let S : ℕ → Set (ℕ → ℝ) := fun n ↦
    {v | (∑ k ∈ Finset.range n, v k) ≤ t ∧ t < ∑ k ∈ Finset.range (n + 1), v k}
  have hS_meas (n : ℕ) : MeasurableSet (S n) :=
    (measurableSet_le (Finset.measurable_sum _ fun k _ ↦ measurable_pi_apply k)
      measurable_const).inter (measurableSet_lt measurable_const
      (Finset.measurable_sum _ fun k _ ↦ measurable_pi_apply k))
  have hS_prob (n : ℕ) :
      μ_pi (S n) = ENNReal.ofReal (Real.exp (-(M * t)) * ((M * t) ^ n / (n.factorial : ℝ))) := by
    have hA_prob : P.real (Set.univ ×ˢ S n) =
        Real.exp (-(M * t)) * ((M * t) ^ n / (n.factorial : ℝ)) := by
      rcases eq_or_ne n 0 with rfl | hn
      · have heq : (Set.univ ×ˢ S 0 : Set ((ℕ → I) × (ℕ → ℝ))) = {ω | t < ω.2 0} := by
          ext ω; simp [S, ht]
        rw [heq, (jumpLaw_hasLaw_interarrival hw_nonneg hM hw_bdd hw_meas x 0).measureReal_eq
            measurableSet_Ioi, show {y : ℝ | t < y} = Set.Ioi t from rfl,
          TauCeti.Probability.measureReal_Ioi_expMeasure hM t,
          ite_eq_left_iff.mpr fun h ↦ absurd ht h]
        simp
      · have hae_pos : ∀ᵐ ω ∂P, 0 < ω.2 n := ae_pos_of_hasLaw_expMeasure
          (jumpLaw_hasLaw_interarrival hw_nonneg hM hw_bdd hw_meas x n)
        have hadd := measureReal_sdiff_add_inter (μ := P) (s := {ω | jumpTime ω n ≤ t})
          (t := {ω | jumpTime ω (n + 1) ≤ t})
          (measurableSet_le (measurable_jumpTime (n + 1)) measurable_const)
        have hinter : ({ω | jumpTime ω (n + 1) ≤ t} ∩ {ω | jumpTime ω n ≤ t} :
            Set ((ℕ → I) × (ℕ → ℝ))) =ᵐ[P] {ω | jumpTime ω (n + 1) ≤ t} :=
          hae_pos.mono fun ω hω ↦ by
            simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
            exact ⟨fun h ↦ h.1, fun h ↦
              ⟨h, (show jumpTime ω n ≤ jumpTime ω (n + 1) by rw [jumpTime_succ]; linarith).trans h⟩⟩
        rw [show {ω | jumpTime ω n ≤ t} \ {ω | jumpTime ω (n + 1) ≤ t} =
            (Set.univ ×ˢ S n : Set ((ℕ → I) × (ℕ → ℝ))) by ext ω; simp [S, jumpTime],
          Set.inter_comm, measureReal_congr hinter] at hadd
        rw [eq_sub_of_add_eq hadd, TauCeti.Probability.measureReal_le_of_hasLaw_gammaMeasure
            (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) hM
            (hasLaw_jumpTime hw_nonneg hM hw_bdd hw_meas x (Nat.pos_of_ne_zero hn)) t,
          TauCeti.Probability.measureReal_le_of_hasLaw_gammaMeasure (Nat.cast_pos.mpr n.succ_pos)
            hM (hasLaw_jumpTime hw_nonneg hM hw_bdd hw_meas x n.succ_pos) t,
          regularizedGamma_natCast hn (mul_nonneg hM.le ht),
          regularizedGamma_natCast n.succ_ne_zero (mul_nonneg hM.le ht), Finset.sum_range_succ]
        ring
    have hprod : P (Set.univ ×ˢ S n) = μ_pi (S n) := by
      change ((markovChainLaw (Measure.dirac x) K).prod μ_pi) (Set.univ ×ˢ S n) = _
      rw [Measure.prod_prod, measure_univ, one_mul]
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ_pi (S n)), ← hprod, ← measureReal_def, hA_prob]
  ext B hB
  rw [Measure.map_apply (measurable_jumpProcess_eval x t) hB,
    transitionProbMeas_of_nonneg hw_nonneg hM hw_bdd hw_meas ht x, Measure.sum_apply _ hB]
  let E : ℕ → Set ((ℕ → I) × (ℕ → ℝ)) := fun n ↦
    ((fun η : ℕ → I ↦ η n) ⁻¹' B) ×ˢ S n ∩ G
  have hE_meas (n : ℕ) : MeasurableSet (E n) :=
    (((hB.preimage (measurable_pi_apply n)).prod (hS_meas n)).inter hG_meas)
  have hE_disj : Pairwise fun m n ↦ Disjoint (E m) (E n) :=
    fun m n hmn ↦ Set.disjoint_left.mpr fun ω hm hn ↦ by
      have hg : (∀ k, 0 < ω.2 k) ∧ (∀ T : ℕ, ∃ k, (T : ℝ) < jumpTime ω k) := by
        simpa [G] using hm.2
      have hm' := (jumpCount_eq_iff hg.1 hg.2 ht m).mpr hm.1.2
      have hn' := (jumpCount_eq_iff hg.1 hg.2 ht n).mpr hn.1.2
      exact hmn (hm'.symm.trans hn')
  have hpre_ae : (fun ω ↦ jumpProcess x ω t) ⁻¹' B =ᵐ[P] ⋃ n : ℕ, E n := by
    filter_upwards [hG_ae] with ω hω
    have hg : (∀ k, 0 < ω.2 k) ∧ (∀ T : ℕ, ∃ k, (T : ℝ) < jumpTime ω k) := by simpa [G] using hω
    have hjp : jumpProcess x ω t = ω.1 (jumpCount ω t) := by simp [jumpProcess, hg]
    simp only [Set.mem_preimage, Set.mem_iUnion, E, Set.mem_inter_iff, Set.mem_prod, hjp]
    refine ⟨fun h ↦ ⟨jumpCount ω t, ⟨h, (jumpCount_eq_iff hg.1 hg.2 ht _).mp rfl⟩, hω⟩, ?_⟩
    rintro ⟨n, ⟨hnB, hnS⟩, _⟩
    rwa [(jumpCount_eq_iff hg.1 hg.2 ht n).mpr hnS]
  rw [measure_congr hpre_ae, measure_iUnion hE_disj hE_meas]
  refine tsum_congr fun n ↦ ?_
  have hdrop : E n =ᵐ[P] (((fun η : ℕ → I ↦ η n) ⁻¹' B) ×ˢ S n : Set ((ℕ → I) × (ℕ → ℝ))) := by
    filter_upwards [hG_ae] with ω hω
    dsimp only [E]
    rw [Set.mem_inter_iff]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hω⟩⟩
  rw [measure_congr hdrop]
  change ((markovChainLaw (Measure.dirac x) K).prod μ_pi)
      (((fun η : ℕ → I ↦ η n) ⁻¹' B) ×ˢ S n) = _
  rw [Measure.prod_prod, ← Measure.map_apply (measurable_pi_apply n) hB,
    Measure.markovChainLaw_map_eval, Measure.dirac_bind (K ^ n).measurable x, hS_prob n,
    smul_apply, smul_eq_mul, mul_comm]

/-- **Marginal law identification (Theorem 2.1)**: at every time `t ≥ 0`, when `w` is also
Feller-continuous, the distribution of `jumpProcess x · t` under `jumpLaw ... x` equals
`transitionProb ... t x`. -/
theorem map_jumpProcess_eq_transitionProb
    (hw_cont : ∀ φ : C(I, ℝ), Continuous fun x ↦ ∫ y : I, w (x, y) * φ y)
    (x : I) {t : ℝ} (ht : 0 ≤ t) :
    (jumpLaw hw_nonneg hM hw_bdd hw_meas x).map (fun ω ↦ jumpProcess x ω t) =
      transitionProb hw_nonneg hw_bdd (row_integrable_of_bdd hw_meas hw_bdd) hw_cont t x :=
  (map_jumpProcess_eq_transitionProbMeas hw_nonneg hM hw_bdd hw_meas x ht).trans
    (transitionProbMeas_eq_transitionProb hw_nonneg hM hw_bdd hw_meas hw_cont t x)

private lemma one_add_kernelOpLpCLM_ae_eq (u : Lp ℂ 2 (volume : Measure I)) :
    (((1 + (M⁻¹ : ℂ) • kernelOpLpCLM w hw_meas hw_bdd) u : Lp ℂ 2 volume) : I → ℂ) =ᵐ[volume]
      fun x : I ↦ ∫ y : I, (u : I → ℂ) y ∂(uniformizedKernel hw_nonneg hM hw_bdd hw_meas x) := by
  have hw_int := row_integrable_of_bdd hw_meas hw_bdd
  have hu_int : Integrable (u : I → ℂ) volume :=
    memLp_one_iff_integrable.mp ((Lp.memLp u).mono_exponent one_le_two)
  have h1 := Lp.coeFn_add u ((M⁻¹ : ℂ) • kernelOpLpCLM w hw_meas hw_bdd u)
  have h2 := Lp.coeFn_smul (M⁻¹ : ℂ) (kernelOpLpCLM w hw_meas hw_bdd u)
  have h3 := kernelOpLpCLM_coeFn w hw_meas hw_bdd u
  filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
  change ((u + (M⁻¹ : ℂ) • kernelOpLpCLM w hw_meas hw_bdd u : Lp ℂ 2 volume) : I → ℂ) x = _
  rw [hx1, Pi.add_apply, hx2, Pi.smul_apply, smul_eq_mul, hx3, kernelOpℂ_apply]
  have hw_c : ∀ y : I, ‖(w (x, y) : ℂ)‖ ≤ M := fun y ↦ by simpa using hw_bdd x y
  have hw_row : Measurable fun y : I ↦ (w (x, y) : ℂ) :=
    Complex.continuous_ofReal.measurable.comp (hw_meas.comp (measurable_const.prodMk measurable_id))
  have hw_row_r : Measurable fun y : I ↦ w (x, y) :=
    hw_meas.comp (measurable_const.prodMk measurable_id)
  have hwu : Integrable (fun y : I ↦ (w (x, y) : ℂ) * (u : I → ℂ) y) volume :=
    hu_int.bdd_mul hw_row.aestronglyMeasurable (.of_forall hw_c)
  have hwx : Integrable (fun y : I ↦ (w (x, y) : ℂ) * (u : I → ℂ) x) volume :=
    (Integrable.of_bound hw_row.aestronglyMeasurable M (.of_forall hw_c)).mul_const _
  simp_rw [mul_sub]
  rw [integral_sub hwu hwx, integral_mul_const, integral_complex_ofReal]
  let μ₁ := volume.withDensity (fun y ↦ ENNReal.ofReal (w (x, y)))
  have hμ₁_fin : IsFiniteMeasure μ₁ := isFiniteMeasure_withDensity_ofReal hw_nonneg hw_int x
  have := μ₁.smul_finite (c := ENNReal.ofReal M⁻¹) ENNReal.ofReal_ne_top
  have := (Measure.dirac x).smul_finite
    (c := ENNReal.ofReal (1 - (∫ y : I, w (x, y)) / M)) ENNReal.ofReal_ne_top
  have hu_μ₁ : Integrable (u : I → ℂ) μ₁ :=
    (TauCeti.Probability.integrable_withDensity_ofReal_iff hw_row_r.aemeasurable
      (.of_forall (hw_nonneg x))).mpr (by simpa [Complex.real_smul] using hwu)
  have hu_dirac : Integrable (u : I → ℂ) (Measure.dirac x) :=
    ⟨(Lp.stronglyMeasurable u).aestronglyMeasurable, by simp [HasFiniteIntegral]⟩
  rw [uniformizedKernel_def,
    integral_add_measure (hu_μ₁.smul_measure ENNReal.ofReal_ne_top)
      (hu_dirac.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hM.le),
    ENNReal.toReal_ofReal (sub_nonneg.mpr ((div_le_one hM).mpr (row_integral_le hw_bdd hw_int x))),
    TauCeti.Probability.integral_withDensity_ofReal hw_row_r.aemeasurable
      (.of_forall (hw_nonneg x)),
    integral_dirac' _ _ (Lp.stronglyMeasurable u)]
  simp only [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_div]
  ring

private lemma pow_one_add_kernelOpLpCLM_ae_eq {C : ℝ} (_hC : 0 ≤ C) {g : I → ℂ}
    (hg_meas : Measurable g) (hg_bdd : ∀ y, ‖g y‖ ≤ C)
    (gLp : Lp ℂ 2 (volume : Measure I)) (hgLp : (gLp : I → ℂ) =ᵐ[volume] g) (n : ℕ) :
    (((1 + (M⁻¹ : ℂ) • kernelOpLpCLM w hw_meas hw_bdd) ^ n) gLp : I → ℂ) =ᵐ[volume]
      fun x : I ↦ ∫ y : I, g y ∂((uniformizedKernel hw_nonneg hM hw_bdd hw_meas ^ n) x) := by
  let K := uniformizedKernel hw_nonneg hM hw_bdd hw_meas
  let P := (1 : Lp ℂ 2 (volume : Measure I) →L[ℂ] Lp ℂ 2 volume) +
    (M⁻¹ : ℂ) • kernelOpLpCLM w hw_meas hw_bdd
  have hw_int := row_integrable_of_bdd hw_meas hw_bdd
  induction n with
  | zero =>
    filter_upwards [hgLp] with x hx
    change (gLp : I → ℂ) x = ∫ y : I, g y ∂((1 : Kernel I I) x)
    rw [hx, Kernel.one_def, Kernel.id_apply, integral_dirac' _ _ hg_meas.stronglyMeasurable]
  | succ n ih =>
    let v := (P ^ n) gLp; let h_rhs : I → ℂ := fun y ↦ ∫ z : I, g z ∂((K ^ n) y)
    have hsm_rhs : StronglyMeasurable h_rhs := hg_meas.stronglyMeasurable.integral_kernel
    have hbdd_rhs : ∀ y : I, ‖h_rhs y‖ ≤ C := fun y ↦
      (norm_integral_le_of_norm_le_const (.of_forall hg_bdd)).trans_eq (by simp)
    filter_upwards [one_add_kernelOpLpCLM_ae_eq hw_nonneg hM hw_bdd hw_meas v, ih] with
      x hxv hxi
    have hpow_succ : ((P ^ (n + 1)) gLp : I → ℂ) x = (P v : I → ℂ) x := by rw [pow_succ']; rfl
    rw [hpow_succ, hxv]
    let μ₁ := volume.withDensity (fun y ↦ ENNReal.ofReal (w (x, y)))
    have : IsFiniteMeasure μ₁ := isFiniteMeasure_withDensity_ofReal hw_nonneg hw_int x
    have := μ₁.smul_finite (c := ENNReal.ofReal M⁻¹) ENNReal.ofReal_ne_top
    have := (Measure.dirac x).smul_finite
      (c := ENNReal.ofReal (1 - (∫ y : I, w (x, y)) / M)) ENNReal.ofReal_ne_top
    have hv_μ₁ : Integrable (v : I → ℂ) μ₁ := by
      have hw_r : Measurable fun y : I ↦ w (x, y) :=
        hw_meas.comp (measurable_const.prodMk measurable_id)
      have hv1 : Integrable (v : I → ℂ) volume :=
        memLp_one_iff_integrable.mp ((Lp.memLp v).mono_exponent one_le_two)
      have hwv := hv1.bdd_mul (Complex.continuous_ofReal.measurable.comp hw_r).aestronglyMeasurable
        (.of_forall fun y ↦ by simpa using hw_bdd x y)
      exact (TauCeti.Probability.integrable_withDensity_ofReal_iff hw_r.aemeasurable
        (.of_forall (hw_nonneg x))).mpr (by simpa [Complex.real_smul] using hwv)
    have hrhs_μ₁ : Integrable h_rhs μ₁ :=
      Integrable.of_bound hsm_rhs.aestronglyMeasurable C (.of_forall hbdd_rhs)
    have hv_dirac : Integrable (v : I → ℂ) (Measure.dirac x) :=
      ⟨(Lp.stronglyMeasurable v).aestronglyMeasurable, by simp [HasFiniteIntegral]⟩
    have hrhs_dirac : Integrable h_rhs (Measure.dirac x) :=
      ⟨hsm_rhs.aestronglyMeasurable, by simp [HasFiniteIntegral]⟩
    rw [uniformizedKernel_def,
      integral_add_measure (hv_μ₁.smul_measure ENNReal.ofReal_ne_top)
        (hv_dirac.smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure,
      integral_congr_ae (withDensity_absolutelyContinuous _ _ ih),
      integral_dirac' _ _ (Lp.stronglyMeasurable v), hxi]
    change (ENNReal.ofReal M⁻¹).toReal • ∫ y, h_rhs y ∂μ₁ +
        (ENNReal.ofReal (1 - (∫ y, w (x, y)) / M)).toReal • h_rhs x = _
    rw [← integral_dirac' h_rhs x hsm_rhs, ← integral_smul_measure, ← integral_smul_measure,
      ← integral_add_measure (hrhs_μ₁.smul_measure ENNReal.ofReal_ne_top)
        (hrhs_dirac.smul_measure ENNReal.ofReal_ne_top),
      ← uniformizedKernel_def hw_nonneg hM hw_bdd hw_meas]
    have hg_bind : Integrable g ((K x).bind ⇑(K ^ n)) :=
      Integrable.of_bound hg_meas.aestronglyMeasurable C (.of_forall hg_bdd)
    have hbind : ∫ y : I, h_rhs y ∂(K x) = ∫ z : I, g z ∂((K x).bind ⇑(K ^ n)) :=
      (Measure.integral_bind (K ^ n).measurable.aemeasurable hg_bind).symm
    have hcomp : (K x).bind ⇑(K ^ n) = (K ^ (n + 1)) x := by
      rw [pow_succ]; exact (Kernel.comp_apply (K ^ n) K x).symm
    rw [hbind, hcomp]

/-- **$L^2$ semigroup / transition-kernel compatibility**: for any bounded measurable real
observable `g` with `L^2` representative `u` and `t ≥ 0`,
`NormedSpace.exp (t • kernelOpLpCLM w hw_meas hw_bdd) u` equals
`x ↦ ∫ y, g y ∂(transitionProbMeas ... t x)` almost everywhere on `[0, 1]`. -/
theorem exp_kernelOpLpCLM_ae_eq_transitionProbMeas {C : ℝ} (g : I → ℝ) (hg_meas : Measurable g)
    (hg_bdd : ∀ y : I, |g y| ≤ C) (u : Lp ℂ 2 (volume : Measure I))
    (hu : (u : I → ℂ) =ᵐ[volume] fun y : I ↦ (g y : ℂ)) {t : ℝ} (ht : 0 ≤ t) :
    (NormedSpace.exp (t • kernelOpLpCLM w hw_meas hw_bdd) u : I → ℂ) =ᵐ[volume]
      fun x : I ↦
        ((∫ y : I, g y ∂(transitionProbMeas hw_nonneg hM hw_bdd hw_meas t x) : ℝ) : ℂ) := by
  let T := kernelOpLpCLM w hw_meas hw_bdd; let K := uniformizedKernel hw_nonneg hM hw_bdd hw_meas
  let P := (1 : Lp ℂ 2 (volume : Measure I) →L[ℂ] Lp ℂ 2 volume) + (M⁻¹ : ℂ) • T
  let c : ℕ → ℝ := fun n ↦ Real.exp (-(M * t)) * ((M * t) ^ n / (n.factorial : ℝ))
  let gc : I → ℂ := fun y ↦ (g y : ℂ)
  have hgc_meas : Measurable gc := Complex.continuous_ofReal.measurable.comp hg_meas
  have hC0 : 0 ≤ max C 0 := le_max_right C 0
  have hgc_bdd : ∀ y : I, ‖gc y‖ ≤ max C 0 := fun y ↦ by
    simpa [gc] using (hg_bdd y).trans (le_max_left C 0)
  let F_fn : I → ℂ := fun x ↦ ∫ y : I, gc y ∂(transitionProbMeas hw_nonneg hM hw_bdd hw_meas t x)
  have hF_meas : StronglyMeasurable F_fn := by
    change StronglyMeasurable fun x ↦ ∫ y : I, gc y ∂(transitionKernelMeas hw_nonneg hM hw_bdd
      hw_meas t x)
    exact hgc_meas.stronglyMeasurable.integral_kernel
  have hF_bdd : ∀ x : I, ‖F_fn x‖ ≤ max C 0 := fun x ↦
    (norm_integral_le_of_norm_le_const (.of_forall hgc_bdd)).trans_eq (by simp)
  let F : Lp ℂ 2 (volume : Measure I) :=
    (MemLp.of_bound hF_meas.aestronglyMeasurable (max C 0) (.of_forall hF_bdd)).toLp F_fn
  have hF_series (x : I) : F_fn x = ∑' n : ℕ, (c n : ℂ) * ∫ y : I, gc y ∂((K ^ n) x) := by
    let μseq : ℕ → Measure I := fun n ↦ ENNReal.ofReal (c n) • ((K ^ n) x)
    have hint_seq (n : ℕ) : Integrable gc (μseq n) :=
      (Integrable.of_bound hgc_meas.aestronglyMeasurable (max C 0)
        (.of_forall hgc_bdd)).smul_measure ENNReal.ofReal_ne_top
    have hsum_norm : Summable fun n : ℕ ↦ ∫ y : I, ‖gc y‖ ∂(μseq n) := by
      refine (((poisson_hasSum_one (M * t)).summable).mul_left (max C 0)).of_nonneg_of_le
        (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun n ↦ ?_
      dsimp only [μseq]
      rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right ((integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
        (integrable_const (max C 0)) (.of_forall hgc_bdd)).trans (by simp)) (by positivity)
    have hsum_meas : Measure.sum μseq = transitionProbMeas hw_nonneg hM hw_bdd hw_meas t x := by
      simp [transitionProbMeas_def, ht, μseq, c, K]
    rw [show F_fn x = ∫ y : I, gc y ∂(Measure.sum μseq) by simp [F_fn, hsum_meas],
      integral_sum_measure (integrable_sum_measure hint_seq hsum_norm)]
    refine tsum_congr fun n ↦ ?_; dsimp only [μseq]
    rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), Complex.real_smul]
  have hS_hasSum : HasSum (fun n : ℕ ↦ (c n : ℂ) • ((P ^ n) u)) (NormedSpace.exp (t • T) u) := by
    let 𝔸 := Lp ℂ 2 (volume : Measure I) →L[ℂ] Lp ℂ 2 (volume : Measure I)
    have hcomm : Commute (((-(M * t) : ℝ) : ℂ) • (1 : 𝔸)) ((M * t : ℂ) • P) :=
      (Commute.one_left _).smul_left _ |>.smul_right _
    have hexp1 : (Real.exp (-(M * t)) : ℂ) • (1 : 𝔸) =
        NormedSpace.exp (((-(M * t) : ℝ) : ℂ) • (1 : 𝔸)) := by
      have hc : NormedSpace.exp ((-(M * t) : ℝ) : ℂ) = (Real.exp (-(M * t)) : ℂ) := by
        rw [← Complex.exp_eq_exp_ℂ, Complex.ofReal_exp]
      rw [← hc, ← Algebra.algebraMap_eq_smul_one (R := ℂ) (A := 𝔸),
        ← Algebra.algebraMap_eq_smul_one (R := ℂ) (A := 𝔸), NormedSpace.algebraMap_exp_comm]
    have hshift : (Real.exp (-(M * t)) : ℂ) • NormedSpace.exp ((M * t : ℂ) • P) =
        NormedSpace.exp (t • T) := by
      have hrad : ∀ a : 𝔸, a ∈ Metric.eball 0 (NormedSpace.expSeries ℂ 𝔸).radius := fun a ↦
        (NormedSpace.expSeries_radius_eq_top ℂ 𝔸).symm ▸ edist_lt_top a 0
      rw [← smul_one_mul (Real.exp (-(M * t)) : ℂ) (NormedSpace.exp ((M * t : ℂ) • P)),
        hexp1, ← NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℂ) hcomm (hrad _) (hrad _)]
      congr 1; ext1 v
      simp only [add_apply, smul_apply, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply,
        P, smul_add, smul_smul]
      rw [show (M * t : ℂ) * (M⁻¹ : ℂ) = (t : ℂ) by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
        exact congrArg Complex.ofReal (by field_simp [hM.ne']),
        one_apply_eq_self, ← add_assoc, ← add_smul, Complex.ofReal_neg, Complex.ofReal_mul,
        neg_add_cancel, zero_smul, zero_add]
      change (algebraMap ℝ ℂ t) • T v = (t • T) v
      rw [algebraMap_smul]; rfl
    have hseries := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) ((M * t : ℂ) • P)).const_smul
      (Real.exp (-(M * t)) : ℂ)
    rw [hshift] at hseries
    refine (hseries.map (ContinuousLinearMap.apply ℂ (Lp ℂ 2 volume) u)
      (ContinuousLinearMap.apply ℂ (Lp ℂ 2 volume) u).continuous).congr_fun fun n ↦ ?_
    symm
    change (Real.exp (-(M * t)) : ℂ) • ((n.factorial : ℂ)⁻¹ • ((M * t : ℂ) • P) ^ n) u =
      (c n : ℂ) • ((P ^ n) u)
    rw [smul_pow, smul_smul, smul_apply, smul_smul]; congr 1; simp only [c]; push_cast; ring
  let S : ℕ → Lp ℂ 2 (volume : Measure I) := fun N ↦ ∑ n ∈ Finset.range N, (c n : ℂ) • ((P ^ n) u)
  have hS_F : Tendsto S atTop (𝓝 F) := by
    have htail : Tendsto (fun N : ℕ ↦ max C 0 * (1 - ∑ n ∈ Finset.range N, c n)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul
        ((tendsto_const_nhds (x := (1 : ℝ))).sub (poisson_hasSum_one (M * t)).tendsto_sum_nat))
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    filter_upwards [(Metric.tendsto_nhds.mp htail) ε hε] with N hN
    have htsum_tail : (∑' k : ℕ, c (k + N)) = 1 - ∑ n ∈ Finset.range N, c n := by
      have heq := (poisson_hasSum_one (M * t)).summable.sum_add_tsum_nat_add N
      rw [(poisson_hasSum_one (M * t)).tsum_eq] at heq; linarith
    have hrem_nn : 0 ≤ 1 - ∑ n ∈ Finset.range N, c n :=
      htsum_tail ▸ tsum_nonneg fun _ ↦ by positivity
    have htail_le : ‖S N - F‖ ≤ max C 0 * (1 - ∑ n ∈ Finset.range N, c n) := by
      have hpow_ae (n : ℕ) :
          ((P ^ n) u : I → ℂ) =ᵐ[volume] fun x : I ↦ ∫ y : I, gc y ∂((K ^ n) x) :=
        pow_one_add_kernelOpLpCLM_ae_eq hw_nonneg hM hw_bdd hw_meas hC0 hgc_meas hgc_bdd u hu n
      have hS_ae : (S N : I → ℂ) =ᵐ[volume]
          fun x : I ↦ ∑ n ∈ Finset.range N, (c n : ℂ) * ∫ y : I, gc y ∂((K ^ n) x) := by
        have hterm_ae : ∀ n ∈ Finset.range N,
            (((c n : ℂ) • ((P ^ n) u) : Lp ℂ 2 volume) : I → ℂ) =ᵐ[volume]
              fun x : I ↦ (c n : ℂ) * ∫ y : I, gc y ∂((K ^ n) x) := fun n _ ↦ by
          filter_upwards [Lp.coeFn_smul (c n : ℂ) ((P ^ n) u), hpow_ae n] with x h1 h2
          rw [h1, Pi.smul_apply, smul_eq_mul, h2]
        filter_upwards [Lp.coeFn_finsetSum (Finset.range N) (fun n ↦ (c n : ℂ) • ((P ^ n) u)),
          eventuallyEq_sum hterm_ae] with x h1 h2
        change ((∑ n ∈ Finset.range N, (c n : ℂ) • ((P ^ n) u) : Lp ℂ 2 volume) : I → ℂ) x = _
        rw [h1]; simpa only [Finset.sum_apply] using h2
      have hdiff_ae : ∀ᵐ x : I ∂volume, ‖(S N - F : Lp ℂ 2 volume) x‖ ≤
          max C 0 * (1 - ∑ n ∈ Finset.range N, c n) := by
        filter_upwards [Lp.coeFn_sub (S N) F, hS_ae, (MemLp.coeFn_toLp
          (MemLp.of_bound hF_meas.aestronglyMeasurable (max C 0) (.of_forall hF_bdd)))]
          with x hxsub hxS hxF
        rw [hxsub, Pi.sub_apply, hxS, hxF, hF_series x, norm_sub_rev]
        have hsum_c (k : ℕ) : ‖(c k : ℂ) * ∫ y : I, gc y ∂((K ^ k) x)‖ ≤ c k * max C 0 := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left ((norm_integral_le_of_norm_le_const
            (.of_forall hgc_bdd)).trans_eq (by simp)) (by positivity)
        have hsumm_x : Summable fun k : ℕ ↦ (c k : ℂ) * ∫ y : I, gc y ∂((K ^ k) x) :=
          ((poisson_hasSum_one (M * t)).summable.mul_right (max C 0)).of_norm_bounded hsum_c
        rw [← hsumm_x.sum_add_tsum_nat_add N, add_sub_cancel_left]
        have hsumm_shift := hsumm_x.comp_injective (add_left_injective N)
        refine (norm_tsum_le_tsum_norm hsumm_shift.norm).trans ?_
        refine (hsumm_shift.norm.tsum_le_tsum (fun k ↦ hsum_c (k + N))
          (((poisson_hasSum_one (M * t)).summable.comp_injective
            (add_left_injective N)).mul_right (max C 0))).trans_eq ?_
        rw [tsum_mul_right, htsum_tail, mul_comm]
      have hmu : measureUnivNNReal (volume : Measure I) = 1 := by
        rw [← ENNReal.coe_inj, coe_measureUnivNNReal, ENNReal.coe_one, measure_univ]
      simpa [hmu] using Lp.norm_le_of_ae_bound (μ := (volume : Measure I))
        (C := max C 0 * (1 - ∑ n ∈ Finset.range N, c n)) (mul_nonneg hC0 hrem_nn) hdiff_ae
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hC0 hrem_nn)] at hN
    rw [dist_eq_norm]; exact htail_le.trans_lt hN
  rw [tendsto_nhds_unique hS_hasSum.tendsto_sum_nat hS_F]
  filter_upwards [MemLp.coeFn_toLp
    (MemLp.of_bound hF_meas.aestronglyMeasurable (max C 0) (.of_forall hF_bdd))] with x hx
  rw [hx]; exact integral_complex_ofReal

/-- Specialization of `exp_kernelOpLpCLM_ae_eq_transitionProbMeas` to indicator functions:
`NormedSpace.exp (t • kernelOpLpCLM ...) (1_B)` equals `x ↦ (transitionProbMeas ... t x).real B`
almost everywhere on `[0, 1]`. -/
theorem exp_kernelOpLpCLM_indicator_ae_eq {B : Set I} (hB : MeasurableSet B) {t : ℝ} (ht : 0 ≤ t) :
    (NormedSpace.exp (t • kernelOpLpCLM w hw_meas hw_bdd)
        (indicatorConstLp 2 hB (measure_ne_top volume B) (1 : ℂ)) : I → ℂ) =ᵐ[volume]
      fun x : I ↦ ((transitionProbMeas hw_nonneg hM hw_bdd hw_meas t x).real B : ℂ) := by
  have hg_meas : Measurable (B.indicator (1 : I → ℝ)) := measurable_one.indicator hB
  have hg_bdd : ∀ y : I, |B.indicator (1 : I → ℝ) y| ≤ (1 : ℝ) := fun y ↦ by
    by_cases hy : y ∈ B <;> simp [hy]
  have hu : (indicatorConstLp 2 hB (measure_ne_top volume B) (1 : ℂ) : I → ℂ) =ᵐ[volume]
      fun y : I ↦ ((B.indicator (1 : I → ℝ) y : ℝ) : ℂ) := by
    filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hB) (hμs := measure_ne_top volume B)
      (c := (1 : ℂ))] with y hy
    by_cases h : y ∈ B <;> simp [hy, h]
  filter_upwards [exp_kernelOpLpCLM_ae_eq_transitionProbMeas hw_nonneg hM hw_bdd hw_meas
      (B.indicator 1) hg_meas hg_bdd _ hu ht] with x hx
  rw [hx, integral_indicator_one hB]

/-- **Strong Markov property (embedded chain)**: at any stopping time `τ` of a filtration `ℱ`
contained in the coordinate history of the embedded chain `X n ω := ω.1 n`, the shifted future
chain on `A ∩ {τ < ∞}` has the Markov chain law restarted from the stopped state `X τ`. -/
theorem strongMarkov_jumpChain (x : I)
    {ℱ : Filtration ℕ (inferInstance : MeasurableSpace ((ℕ → I) × (ℕ → ℝ)))}
    (hℱ : ∀ n, ℱ n ≤ MeasurableSpace.comap
      (fun (ω : (ℕ → I) × (ℕ → ℝ)) (i : Fin (n + 1)) ↦ ω.1 i.1) inferInstance)
    {τ : (ℕ → I) × (ℕ → ℝ) → WithTop ℕ} (hτ : IsStoppingTime ℱ τ)
    {A : Set ((ℕ → I) × (ℕ → ℝ))} (hA : MeasurableSet[hτ.measurableSpace] A) :
    ((jumpLaw hw_nonneg hM hw_bdd hw_meas x).restrict (A ∩ {ω | τ ω ≠ ⊤})).map
        (stoppedValue (processShift (fun n (ω : (ℕ → I) × (ℕ → ℝ)) ↦ ω.1 n)) τ) =
      markovChainLaw
        (((jumpLaw hw_nonneg hM hw_bdd hw_meas x).restrict (A ∩ {ω | τ ω ≠ ⊤})).map
          (stoppedValue (fun n (ω : (ℕ → I) × (ℕ → ℝ)) ↦ ω.1 n) τ))
        (uniformizedKernel hw_nonneg hM hw_bdd hw_meas) :=
  ProbabilityTheory.HasLaw.markovChainLaw_restrict_map_stoppedValue_processShift
    ⟨measurable_fst.aemeasurable, jumpLaw_map_fst hw_nonneg hM hw_bdd hw_meas x⟩
    (fun n ↦ (measurable_pi_apply n).comp measurable_fst) hℱ hτ hA
end Uniformized
end JumpProcess
end Papers.arxiv_2608_02103
