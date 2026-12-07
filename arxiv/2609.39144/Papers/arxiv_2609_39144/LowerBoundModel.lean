module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junghoon Seo, "Sharp Stationary Gaussian
   Approximation for Constant-Stepsize SGD", arXiv:2609.39144 (v2),
   https://arxiv.org/abs/2609.39144v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2609_39144.Metrics
public import Papers.arxiv_2609_39144.Setup

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Papers.arxiv_2609_39144.UniformErgodicity
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Lower-Bound Markovian SGD Model and Exact Moments (`arxiv-2609.39144`)

Four-state Markovian Rademacher SGD model, stationary weighted series, exact low-order moments,
and independent-sampling comparator in Appendices G.1--G.2 and G.4 (`main.tex` L1403--1558,
L1811--1816) of Junghoon Seo, *Sharp Stationary Gaussian Approximation for Constant-Stepsize SGD*
(`arXiv:2609.39144v2`). All proofs use only standard Lean axioms.
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal Gradient InnerProductSpace Matrix Matrix.Norms.L2Operator
open scoped NNReal RealInnerProductSpace

namespace Papers.arxiv_2609_39144

/-! ### 1. Quadratic Objective `quadObj` -/
section QuadObj

/-- Scalar quadratic objective `f(x) = (1 / 2) * ‖x‖ ^ 2` on `EuclideanSpace ℝ (Fin 1)`. -/
def quadObj (x : EuclideanSpace ℝ (Fin 1)) : ℝ := (1 / 2 : ℝ) * ‖x‖ ^ 2
theorem quadObj_def : quadObj = fun x : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 := by rfl
@[simp] theorem quadObj_apply (x : EuclideanSpace ℝ (Fin 1)) :
    quadObj x = (1 / 2 : ℝ) * ‖x‖ ^ 2 := by rfl

/-- Gradient of `quadObj`: `∇ quadObj x = x`. -/
theorem hasGradientAt_quadObj (x : EuclideanSpace ℝ (Fin 1)) : HasGradientAt quadObj x x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h0 := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (1 / 2 : ℝ)
  have hlin : (1 / 2 : ℝ) • ((2 : ℕ) • innerSL ℝ x) = InnerProductSpace.toDual ℝ _ x := by
    ext v; simp [smul_apply, smul_eq_mul]
  rwa [← quadObj_def, hlin] at h0

@[simp] theorem gradient_quadObj (x : EuclideanSpace ℝ (Fin 1)) : ∇ quadObj x = x :=
  (hasGradientAt_quadObj x).gradient

/-- Hessian matrix of `quadObj` is everywhere the `1 × 1` identity matrix. -/
theorem hessianMatrix_quadObj (x : EuclideanSpace ℝ (Fin 1)) :
    hessianMatrix quadObj x = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  have hf1 : fderiv ℝ quadObj = innerSL ℝ := funext fun y ↦ by
    have hd : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) y = innerSL ℝ y := by ext; simp
    simpa only [hd] using (hasGradientAt_quadObj y).hasFDerivAt.fderiv
  have hf2 : fderiv ℝ (fderiv ℝ quadObj) x = innerSL ℝ := by
    rw [hf1]; exact ContinuousLinearMap.fderiv (innerSL ℝ (E := EuclideanSpace ℝ (Fin 1)))
  ext i j; rw [Fin.eq_zero i, Fin.eq_zero j, hessianMatrix_apply, hf2, innerSL_apply_apply,
    real_inner_self_eq_norm_sq, PiLp.norm_single, norm_one, one_pow, Matrix.one_apply_eq]

/-- Objective assumptions hold for `quadObj` (`m = L = 1`, `M = 0`). -/
theorem objectiveAssumptions_quadObj : ObjectiveAssumptions quadObj 1 1 0 where
  hm := zero_lt_one; hmL := le_rfl; hM := le_rfl
  hf_c2 := contDiff_const.mul (contDiff_norm_sq ℝ)
  hhess_lower x := by simp [hessianMatrix_quadObj x]
  hhess_upper x := by simp [hessianMatrix_quadObj x]
  hhess_lip x y := by simp [hessianMatrix_quadObj]

/-- Unique global minimizer `0`, equilibrium Hessian `1`, and scaled map `(1 - α) y`. -/
theorem minimizer_quadObj : minimizer quadObj = 0 := by
  refine (eq_minimizer_of_isMinOn objectiveAssumptions_quadObj fun x _ ↦ ?_).symm
  change quadObj 0 ≤ quadObj x; simp [quadObj_apply]
theorem eqHessian_quadObj : eqHessian quadObj = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  rw [eqHessian_def, hessianMatrix_quadObj]
theorem scaledStepMap_quadObj {α : ℝ} (hα : 0 ≤ α) (y : EuclideanSpace ℝ (Fin 1)) :
    scaledStepMap quadObj α y = (1 - α) • y := by
  rw [scaledStepMap_def, minimizer_quadObj, zero_add, gradient_quadObj, smul_smul,
    Real.mul_self_sqrt hα]; module

end QuadObj

/-! ### 2. Four-State Markovian Rademacher Noise -/
section RademacherChain

/-- Rademacher sign map sending `true ↦ 1` and `false ↦ -1`. -/
def radSign (b : Bool) : ℝ := if b then 1 else -1
theorem radSign_def (b : Bool) : radSign b = if b then 1 else -1 := by rfl
@[simp] theorem radSign_true : radSign true = 1 := by rfl
@[simp] theorem radSign_false : radSign false = -1 := by rfl
@[simp] theorem radSign_not (b : Bool) : radSign (!b) = -radSign b := by cases b <;> norm_num
@[simp] theorem radSign_sq (b : Bool) : radSign b ^ 2 = 1 := by cases b <;> norm_num
@[simp] theorem abs_radSign (b : Bool) : |radSign b| = 1 := by cases b <;> norm_num

/-- Uniform Rademacher probability measure on `Bool`. -/
def rademacherMu : Measure Bool := Measure.uniformOfFinset (Finset.univ : Finset Bool)
theorem rademacherMu_def :
    rademacherMu = Measure.uniformOfFinset (Finset.univ : Finset Bool) := by rfl
instance isProbabilityMeasure_rademacherMu : IsProbabilityMeasure rademacherMu := by
  rw [rademacherMu_def]; infer_instance
theorem rademacherMu_apply_singleton (b : Bool) : rademacherMu {b} = (2 : ℝ≥0∞)⁻¹ := by
  rw [rademacherMu_def, Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ b)]; simp
theorem rademacherMu_map_not : rademacherMu.map Bool.not = rademacherMu :=
  Measure.ext_of_singleton fun b ↦ by
    rw [Measure.map_apply (measurable_of_countable Bool.not) (measurableSet_singleton b),
      show Bool.not ⁻¹' {b} = {!b} by ext c; cases b <;> cases c <;> simp,
      rademacherMu_apply_singleton, rademacherMu_apply_singleton]
theorem integral_rademacherMu {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (g : Bool → E) : ∫ b, g b ∂rademacherMu = (2 : ℝ)⁻¹ • (g true + g false) := by
  rw [rademacherMu_def, ← Finset.uniformOn_coe_finset_eq_uniformOfFinset, Finset.coe_univ,
    TauCeti.Probability.integral_uniformOn_univ, Fintype.sum_bool]; simp

/-- Uniform probability measure on `Bool × Bool`. -/
def rademacherPairPi : Measure (Bool × Bool) := rademacherMu.prod rademacherMu
theorem rademacherPairPi_def : rademacherPairPi = rademacherMu.prod rademacherMu := by rfl
instance isProbabilityMeasure_rademacherPairPi : IsProbabilityMeasure rademacherPairPi := by
  rw [rademacherPairPi_def]; infer_instance
theorem rademacherPairPi_apply_singleton (z : Bool × Bool) :
    rademacherPairPi {z} = (4 : ℝ≥0∞)⁻¹ := by
  rw [rademacherPairPi_def, ← Set.singleton_prod_singleton, Measure.prod_prod,
    rademacherMu_apply_singleton, rademacherMu_apply_singleton,
    ← ENNReal.mul_inv (by simp) (by simp)]; norm_num
theorem rademacherPairPi_map_flipSnd :
    rademacherPairPi.map (fun z : Bool × Bool ↦ (z.1, !z.2)) = rademacherPairPi := by
  rw [rademacherPairPi_def, show (fun z : Bool × Bool ↦ (z.1, !z.2)) = Prod.map id Bool.not by rfl,
    ← Measure.map_prod_map rademacherMu rademacherMu measurable_id
      (measurable_of_countable Bool.not), Measure.map_id, rademacherMu_map_not]
theorem integral_rademacherPairPi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (g : Bool × Bool → E) : ∫ z, g z ∂rademacherPairPi =
      (4 : ℝ)⁻¹ • (g (true, true) + g (true, false) + g (false, true) + g (false, false)) := by
  rw [rademacherPairPi_def, integral_prod _ .of_finite, integral_rademacherMu]
  simp_rw [integral_rademacherMu, smul_add, smul_smul]; norm_num; abel

/-- Four-state shift Markov kernel `P((a, b), ·)` moving to `(b, c)` with `c ~ rademacherMu`. -/
def rademacherPairKernel : Kernel (Bool × Bool) (Bool × Bool) :=
  Kernel.deterministic Prod.snd measurable_snd ×ₖ Kernel.const (Bool × Bool) rademacherMu
theorem rademacherPairKernel_def : rademacherPairKernel = Kernel.deterministic Prod.snd
    measurable_snd ×ₖ Kernel.const (Bool × Bool) rademacherMu := by rfl
instance isMarkovKernel_rademacherPairKernel : IsMarkovKernel rademacherPairKernel := by
  rw [rademacherPairKernel_def]; infer_instance
@[simp] theorem rademacherPairKernel_apply (p : Bool × Bool) :
    rademacherPairKernel p = rademacherMu.map (Prod.mk p.2) := by
  rw [rademacherPairKernel_def, Kernel.prod_apply, Kernel.deterministic_apply, Kernel.const_apply,
    Measure.dirac_prod]

private lemma rademacherPairKernel_singleton (z a b : Bool) :
    (rademacherMu.map (Prod.mk z)) {(a, b)} =
      ({a} : Set Bool).indicator (fun _ ↦ rademacherMu {b}) z := by
  rw [Measure.map_apply measurable_prodMk_left (measurableSet_singleton (a, b))]
  by_cases hz : z = a
  · subst hz; simp [show Prod.mk z ⁻¹' {(z, b)} = {b} by ext c; simp]
  · simp [hz, show Prod.mk z ⁻¹' {(a, b)} = ∅ by ext c; simp [hz]]

/-- Two-step mixing and invariance of `rademacherPairPi`. -/
theorem rademacherPairKernel_sq (z : Bool × Bool) :
    (rademacherPairKernel ^ 2) z = rademacherPairPi := by
  refine Measure.ext_of_singleton fun ⟨a, b⟩ ↦ ?_; rw [pow_two]
  change ((rademacherPairKernel ∘ₖ rademacherPairKernel) z) {(a, b)} = rademacherPairPi {(a, b)}
  rw [Kernel.comp_apply, Measure.bind_apply (measurableSet_singleton (a, b))
      rademacherPairKernel.aemeasurable, rademacherPairKernel_apply,
    lintegral_map (Kernel.measurable_coe _ (measurableSet_singleton _)) measurable_prodMk_left]
  simp_rw [rademacherPairKernel_apply, rademacherPairKernel_singleton]
  rw [lintegral_indicator_const (measurableSet_singleton a), ← Set.singleton_prod_singleton,
    rademacherPairPi_def, Measure.prod_prod, mul_comm]

theorem rademacherPairKernel_pow_ge_two {k : ℕ} (hk : 2 ≤ k) (z : Bool × Bool) :
    (rademacherPairKernel ^ k) z = rademacherPairPi := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk; rw [pow_add]
  change ((rademacherPairKernel ^ 2) ∘ₖ (rademacherPairKernel ^ m)) z = rademacherPairPi
  rw [Kernel.comp_apply, show (⇑(rademacherPairKernel ^ 2) : Bool × Bool → Measure (Bool × Bool)) =
      fun _ ↦ rademacherPairPi from funext rademacherPairKernel_sq,
    Measure.bind_const, measure_univ, one_smul]

theorem invariant_rademacherPairPi :
    ProbabilityTheory.Kernel.Invariant rademacherPairKernel rademacherPairPi := by
  change rademacherPairKernel ∘ₘ rademacherPairPi = rademacherPairPi
  refine Measure.ext_of_singleton fun ⟨a, b⟩ ↦ ?_
  rw [Measure.bind_apply (measurableSet_singleton (a, b)) rademacherPairKernel.aemeasurable]
  simp_rw [rademacherPairKernel_apply, rademacherPairKernel_singleton]
  rw [rademacherPairPi_def, ← lintegral_map (Measurable.indicator measurable_const
      (measurableSet_singleton a)) measurable_snd, Measure.map_snd_prod, measure_univ, one_smul,
    lintegral_indicator_const (measurableSet_singleton a), ← Set.singleton_prod_singleton,
    Measure.prod_prod, mul_comm]

/-- Uniform total-variation decay for `rademacherPairKernel` (`C_Z = 1, ρ = 1 / 2`). -/
theorem tvDist_rademacherPairKernel_pow_le (k : ℕ) (z : Bool × Bool) :
    MeasureTheory.tvDist ((rademacherPairKernel ^ k) z) rademacherPairPi ≤
      2 * 1 * (1 / 2 : ℝ) ^ k := by
  rcases k with _ | _ | k
  · simp only [pow_zero, mul_one, Kernel.one_def, Kernel.id_apply]
    rw [MeasureTheory.tvDist_dirac_left, measureReal_def, rademacherPairPi_apply_singleton]
    norm_num
  · simp only [zero_add, pow_one, tvDist_eq_tsum_abs_singleton, tsum_fintype, Fintype.sum_prod_type]
    have hpt : ∀ x : Bool × Bool, |((rademacherPairKernel z).real {x}) -
        (rademacherPairPi.real {x})| = |(if x.1 = z.2 then (1 / 2 : ℝ) else 0) - (1 / 4 : ℝ)| :=
      fun ⟨a, b⟩ ↦ by
        rw [measureReal_def, rademacherPairKernel_apply, rademacherPairKernel_singleton,
          measureReal_def, rademacherPairPi_apply_singleton]
        by_cases ha : z.2 = a <;> simp [ha, rademacherMu_apply_singleton, Ne.symm]
    simp_rw [hpt, Fintype.sum_bool]; cases z.2 <;> norm_num
  · rw [rademacherPairKernel_pow_ge_two (by omega) z, MeasureTheory.tvDist_self]; positivity

/-- Scalar and vector noise `ξ(a, b) = radSign b * (3 - radSign a) / 2`. -/
def rademacherScalarXi (z : Bool × Bool) : ℝ := radSign z.2 * (3 - radSign z.1) / 2
theorem rademacherScalarXi_def (z : Bool × Bool) :
    rademacherScalarXi z = radSign z.2 * (3 - radSign z.1) / 2 := by rfl
@[simp] theorem rademacherScalarXi_flipSnd (a b : Bool) :
    rademacherScalarXi (a, !b) = -rademacherScalarXi (a, b) := by
  simp only [rademacherScalarXi_def, radSign_not]; ring
theorem abs_rademacherScalarXi_le (z : Bool × Bool) : |rademacherScalarXi z| ≤ 2 := by
  rcases z with ⟨a, b⟩; cases a <;> cases b <;> norm_num [rademacherScalarXi_def]

/-- Vector-valued noise observable `ξ(a, b) ∈ ℝ^1` embedded along coordinate `0`. -/
def rademacherXi (z : Bool × Bool) : EuclideanSpace ℝ (Fin 1) :=
  rademacherScalarXi z • EuclideanSpace.single 0 1
theorem rademacherXi_def (z : Bool × Bool) :
    rademacherXi z = rademacherScalarXi z • EuclideanSpace.single 0 1 := by rfl
@[simp] theorem rademacherXi_apply_zero (z : Bool × Bool) :
    rademacherXi z 0 = rademacherScalarXi z := by simp [rademacherXi_def]
@[fun_prop] theorem measurable_rademacherXi : Measurable rademacherXi :=
  measurable_of_countable rademacherXi
theorem norm_rademacherXi_eq (z : Bool × Bool) : ‖rademacherXi z‖ = |rademacherScalarXi z| := by
  rw [rademacherXi_def, norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one]
theorem norm_rademacherXi_le (z : Bool × Bool) : ‖rademacherXi z‖ ≤ 2 := by
  rw [norm_rademacherXi_eq]; exact abs_rademacherScalarXi_le z
theorem integral_rademacherXi : ∫ z, rademacherXi z ∂rademacherPairPi = 0 := by
  rw [integral_rademacherPairPi]; simp only [rademacherXi_def, rademacherScalarXi_def, radSign_true,
    radSign_false]; rw [← add_smul, ← add_smul, ← add_smul, smul_smul]; norm_num

/-- Uniform ergodicity and bounded centered Markov noise assumptions hold for
`rademacherPairKernel`, `rademacherPairPi`, and `rademacherXi` with parameters
`C_Z = 1, ρ = 1 / 2, b = 2`. -/
theorem markovNoiseAssumptions_rademacher :
    MarkovNoiseAssumptions rademacherPairKernel rademacherPairPi rademacherXi 1 (1 / 2) 2 where
  hinv := invariant_rademacherPairPi; hρ := ⟨by norm_num, by norm_num⟩
  hTV := tvDist_rademacherPairKernel_pow_le; hξ_meas := measurable_rademacherXi
  hξ_mean := integral_rademacherXi; hξ_bdd := norm_rademacherXi_le

private lemma integral_rademacherXi_kernelPow {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (z : Bool × Bool) :
    ∫ u, rademacherXi u ∂((rademacherPairKernel ^ ℓ) z) = 0 := by
  rcases ℓ with _ | _ | k
  · omega
  · simp only [zero_add, pow_one, rademacherPairKernel_apply]
    rw [integral_map measurable_prodMk_left.aemeasurable
      measurable_rademacherXi.stronglyMeasurable.aestronglyMeasurable, integral_rademacherMu]
    ext i; simp [rademacherXi_def, rademacherScalarXi_def]; split_ifs <;> ring
  · rw [rademacherPairKernel_pow_ge_two (by omega) z, integral_rademacherXi]

/-- Autocovariance `Γ_0 = (5 / 2)` and `Γ_ℓ = 0` for `ℓ ≠ 0`. -/
theorem GammaLag_zero_rademacher :
    GammaLag rademacherPairKernel rademacherPairPi rademacherXi 0 =
      Matrix.of (fun _ _ ↦ (5 / 2 : ℝ)) := by
  have h0 := GammaLag_nat_eq_integral_kernelPow markovNoiseAssumptions_rademacher 0
  simp only [Nat.cast_zero, pow_zero, Kernel.one_def, Kernel.id_apply] at h0
  simp_rw [fun z ↦ integral_dirac' _ z measurable_rademacherXi.stronglyMeasurable] at h0
  rw [h0, integral_rademacherPairPi]; ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]
  simp [Matrix.vecMulVec_apply, rademacherXi_apply_zero, rademacherScalarXi_def]; norm_num

theorem GammaLag_ne_zero_rademacher {ℓ : ℤ} (hℓ : ℓ ≠ 0) :
    GammaLag rademacherPairKernel rademacherPairPi rademacherXi ℓ = 0 := by
  have hnat (n : ℕ) (hn : 1 ≤ n) :
      GammaLag rademacherPairKernel rademacherPairPi rademacherXi (n : ℤ) = 0 := by
    rw [GammaLag_nat_eq_integral_kernelPow markovNoiseAssumptions_rademacher n]
    simp_rw [integral_rademacherXi_kernelPow hn]; simp
  cases ℓ with
  | ofNat n => exact hnat n (Nat.pos_of_ne_zero (by simpa using hℓ))
  | negSucc n =>
    rw [show Int.negSucc n = -((n + 1 : ℕ) : ℤ) by rfl, GammaLag_neg _ _ _
      markovNoiseAssumptions_rademacher ((n + 1 : ℕ) : ℤ), hnat (n + 1) (by omega),
      Matrix.transpose_zero]

/-- Long-run covariance `Σ_M = (5 / 2)` and target `Σ = (5 / 4)`. -/
theorem sigmaM_rademacher :
    sigmaM rademacherPairKernel rademacherPairPi rademacherXi =
      Matrix.of (fun _ _ ↦ (5 / 2 : ℝ)) := by
  rw [sigmaM_def, tsum_eq_single (0 : ℤ) fun ℓ hℓ ↦ GammaLag_ne_zero_rademacher hℓ,
    GammaLag_zero_rademacher]

theorem posDef_sigmaM_rademacher :
    (sigmaM rademacherPairKernel rademacherPairPi rademacherXi).PosDef := by
  rw [sigmaM_rademacher, Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; rfl, fun x hx ↦ ?_⟩
  have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (funext fun i ↦ by rw [Fin.eq_zero i, h0]; rfl)
  simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_one, Matrix.of_apply]
  nlinarith [sq_pos_of_ne_zero hx0]

theorem targetSigma_quadObj_rademacher :
    targetSigma quadObj rademacherPairKernel rademacherPairPi rademacherXi =
      Matrix.of (fun _ _ ↦ (5 / 4 : ℝ)) := by
  rw [targetSigma_def]
  refine (posDef_eqHessian objectiveAssumptions_quadObj).lyapunovSolve_eq_of_eq ?_
  rw [eqHessian_quadObj, sigmaM_rademacher, one_mul, mul_one]
  ext i j; simp only [Matrix.add_apply, Matrix.of_apply]; norm_num

theorem posDef_targetSigma_quadObj_rademacher :
    (targetSigma quadObj rademacherPairKernel rademacherPairPi rademacherXi).PosDef :=
  posDef_targetSigma objectiveAssumptions_quadObj rademacherPairKernel rademacherPairPi
    rademacherXi posDef_sigmaM_rademacher

/-- Target Gaussian marginal `𝒩(0, 5 / 4)` and symmetry `𝔼[sin(G_0)] = 0`. -/
theorem targetGaussian_quadObj_rademacher_map_zero :
    (targetGaussian quadObj rademacherPairKernel rademacherPairPi rademacherXi).map (fun x ↦ x 0) =
      ProbabilityTheory.gaussianReal 0 (5 / 4 : NNReal) := by
  rw [targetGaussian_def, targetSigma_quadObj_rademacher]; refine Measure.ext_of_charFun ?_; ext t
  have hS_psd : (Matrix.of fun (_ _ : Fin 1) ↦ (5 / 4 : ℝ)).PosSemidef := by
    have hpd := posDef_targetSigma_quadObj_rademacher
    rw [targetSigma_quadObj_rademacher] at hpd; exact hpd.posSemidef
  have hm : Measurable (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
    (EuclideanSpace.proj (0 : Fin 1)).continuous.measurable
  rw [MeasureTheory.charFun_apply_real, integral_map hm.aemeasurable (by fun_prop),
    charFun_gaussianReal, show (∫ x : EuclideanSpace ℝ (Fin 1),
        Complex.exp (↑t * ↑(x 0) * Complex.I) ∂ProbabilityTheory.multivariateGaussian 0
          (Matrix.of fun _ _ ↦ (5 / 4 : ℝ))) = charFun (ProbabilityTheory.multivariateGaussian 0
          (Matrix.of fun _ _ ↦ (5 / 4 : ℝ))) (t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) from
      by rw [MeasureTheory.charFun_apply]; exact integral_congr_ae (ae_of_all _ fun x ↦ by
        simp [PiLp.inner_apply, PiLp.single_apply, mul_comm]),
    charFun_multivariateGaussian hS_psd]
  congr 1; simp [dotProduct, Matrix.mulVec, PiLp.single_apply]; ring

theorem integral_sin_targetGaussian_quadObj_rademacher :
    ∫ x, Real.sin (x 0)
      ∂(targetGaussian quadObj rademacherPairKernel rademacherPairPi rademacherXi) = 0 := by
  let γ := targetGaussian quadObj rademacherPairKernel rademacherPairPi rademacherXi
  have hmap : γ.map Neg.neg = γ := by
    simpa [γ, targetGaussian_def] using map_scale_add_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin 1)) (-1 : ℝ) posDef_targetSigma_quadObj_rademacher.posSemidef
  have hm : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin 1) ↦ Real.sin (x 0))
      (γ.map Neg.neg) := by
    rw [hmap]
    exact (Real.continuous_sin.comp
      (EuclideanSpace.proj (0 : Fin 1)).continuous).aestronglyMeasurable
  have hneg : ∫ x, Real.sin (x 0) ∂γ = - ∫ x, Real.sin (x 0) ∂γ := calc
    ∫ x, Real.sin (x 0) ∂γ = ∫ x, Real.sin (x 0) ∂(γ.map Neg.neg) := by rw [hmap]
    _ = ∫ x, Real.sin ((-x) 0) ∂γ := integral_map measurable_neg.aemeasurable hm
    _ = - ∫ x, Real.sin (x 0) ∂γ := by simp_rw [PiLp.neg_apply, Real.sin_neg, integral_neg]
  linarith

end RademacherChain

/-! ### 3. Marginal and Mixed Moments -/
section MarginalAndMixedMoments

/-- Exact first, second, and third marginal moments. -/
theorem integral_rademacherScalarXi : ∫ z, rademacherScalarXi z ∂rademacherPairPi = 0 := by
  rw [integral_rademacherPairPi]; simp [rademacherScalarXi_def]; norm_num
theorem integral_sq_rademacherScalarXi :
    ∫ z, rademacherScalarXi z ^ 2 ∂rademacherPairPi = 5 / 2 := by
  rw [integral_rademacherPairPi]; simp [rademacherScalarXi_def]; norm_num
theorem integral_cube_rademacherScalarXi :
    ∫ z, rademacherScalarXi z ^ 3 ∂rademacherPairPi = 0 := by
  rw [integral_rademacherPairPi]; simp [rademacherScalarXi_def]; norm_num

/-- Mixed third-order temporal moment `𝔼[ξ(Z_0) ξ(Z_1)^2] = -9 / 4`. -/
theorem integral_mixed_rademacherScalarXi :
    ∫ ω : ℕ → Bool × Bool, rademacherScalarXi (ω 0) * rademacherScalarXi (ω 1) ^ 2
      ∂(TauCeti.Probability.markovChainLaw rademacherPairPi rademacherPairKernel) =
      -(9 / 4 : ℝ) := by
  let μ := TauCeti.Probability.markovChainLaw rademacherPairPi rademacherPairKernel
  let f : (Bool × Bool) × (Bool × Bool) → ℝ :=
    fun p ↦ rademacherScalarXi p.1 * rademacherScalarXi p.2 ^ 2
  have hpair : μ.map (fun ω : ℕ → Bool × Bool ↦ (ω 0, ω 1)) =
      rademacherPairPi ⊗ₘ rademacherPairKernel := by
    rw [TauCeti.Probability.markovChainLaw_map_pair_succ rademacherPairPi rademacherPairKernel 0,
      TauCeti.Probability.markovChainLaw_map_eval_zero]
  rw [← integral_map (φ := fun ω : ℕ → Bool × Bool ↦ (ω 0, ω 1))
        ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1)).aemeasurable
        (measurable_of_countable f).aestronglyMeasurable,
    hpair, Measure.integral_compProd .of_finite]
  have hinner (z : Bool × Bool) :
      ∫ p, f (z, p) ∂(rademacherPairKernel z) =
        rademacherScalarXi z * ((3 - radSign z.2) / 2) ^ 2 := by
    dsimp only [f]
    rw [rademacherPairKernel_apply, integral_map measurable_prodMk_left.aemeasurable
      (measurable_of_countable _).aestronglyMeasurable, integral_rademacherMu]
    simp [rademacherScalarXi_def]; ring
  rw [integral_congr_ae (ae_of_all _ hinner), integral_rademacherPairPi]
  simp [rademacherScalarXi_def]; norm_num

end MarginalAndMixedMoments

/-! ### 4. Weighted-Series Helpers & Backward Stationary Series -/
section WeightedSeriesHelpers

private lemma norm_geom_term_le {r a : ℝ} (hr : 0 ≤ r) (ha : |a| ≤ 2) (j : ℕ) :
    ‖r ^ j * a‖ ≤ 2 * r ^ j := by
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hr, mul_comm 2]
  exact mul_le_mul_of_nonneg_left ha (pow_nonneg hr j)

private lemma norm_geom_prod_le {r a b : ℝ} (hr : 0 ≤ r) (ha : |a| ≤ 2) (hb : |b| ≤ 2)
    (j k : ℕ) : ‖r ^ j * a * (r ^ k * b)‖ ≤ 4 * (r ^ j * r ^ k) := by
  rw [norm_mul]; exact (mul_le_mul (norm_geom_term_le hr ha j) (norm_geom_term_le hr hb k)
    (norm_nonneg _) (by positivity)).trans_eq (by ring)

private lemma summable_geomWeighted {Ω : Type*} (ζ : Ω → ℕ → ℝ) (hζ_bdd : ∀ ω j, |ζ ω j| ≤ 2)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (ω : Ω) : Summable fun j : ℕ ↦ (1 - α) ^ j * ζ ω j :=
  .of_norm_bounded ((summable_geometric_of_lt_one (sub_nonneg.mpr hα.2.le)
    (sub_lt_self 1 hα.1)).mul_left 2)
    fun j ↦ norm_geom_term_le (sub_nonneg.mpr hα.2.le) (hζ_bdd ω j) j

private lemma abs_geomWeighted_le {Ω : Type*} (ζ : Ω → ℕ → ℝ) (hζ_bdd : ∀ ω j, |ζ ω j| ≤ 2)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (ω : Ω) :
    |Real.sqrt α * ∑' j : ℕ, (1 - α) ^ j * ζ ω j| ≤ 2 / Real.sqrt α := by
  have hr0 : 0 ≤ 1 - α := sub_nonneg.mpr hα.2.le; have hr1 : 1 - α < 1 := sub_lt_self 1 hα.1
  have hsqrt : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα.1
  have hs := (summable_geomWeighted ζ hζ_bdd hα ω).norm
  have hle : |∑' j : ℕ, (1 - α) ^ j * ζ ω j| ≤ 2 / α := by
    refine (norm_tsum_le_tsum_norm hs).trans ((Summable.tsum_le_tsum (fun j ↦
      norm_geom_term_le hr0 (hζ_bdd ω j) j) hs ((summable_geometric_of_lt_one hr0 hr1).mul_left
        2)).trans_eq ?_)
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, sub_sub_cancel, div_eq_mul_inv]
  rw [abs_mul, abs_of_nonneg hsqrt.le]
  refine (mul_le_mul_of_nonneg_left hle hsqrt.le).trans_eq ?_
  rw [mul_div_assoc', div_eq_div_iff hα.1.ne' hsqrt.ne', mul_right_comm, Real.mul_self_sqrt hα.1.le,
    mul_comm]

private lemma integral_sq_geomWeighted {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (ζ : Ω → ℕ → ℝ) (hζ_meas : ∀ j, Measurable fun ω ↦ ζ ω j)
    (hζ_bdd : ∀ ω j, |ζ ω j| ≤ 2) (hζ_sq : ∀ j, ∫ ω, ζ ω j ^ 2 ∂μ = 5 / 2)
    (hζ_ne : ∀ j k, j ≠ k → ∫ ω, ζ ω j * ζ ω k ∂μ = 0) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ∫ ω, (Real.sqrt α * ∑' j : ℕ, (1 - α) ^ j * ζ ω j) ^ 2 ∂μ = 5 / (2 * (2 - α)) := by
  let r : ℝ := 1 - α; have hr0 : 0 ≤ r := sub_nonneg.mpr hα.2.le
  have hr1 : r < 1 := sub_lt_self 1 hα.1
  have hgeom : Summable fun j : ℕ ↦ r ^ j := summable_geometric_of_lt_one hr0 hr1
  let F : ℕ × ℕ → Ω → ℝ := fun p ω ↦ r ^ p.1 * ζ ω p.1 * (r ^ p.2 * ζ ω p.2)
  have hF_bdd : ∀ p ω, ‖F p ω‖ ≤ 4 * (r ^ p.1 * r ^ p.2) := fun p ω ↦
    norm_geom_prod_le hr0 (hζ_bdd ω p.1) (hζ_bdd ω p.2) p.1 p.2
  have hF_int : ∀ p, Integrable (F p) μ := fun p ↦ .of_bound ((measurable_const.mul
    (hζ_meas p.1)).mul (measurable_const.mul (hζ_meas p.2))).aestronglyMeasurable
    (4 * (r ^ p.1 * r ^ p.2)) (ae_of_all _ (hF_bdd p))
  have hF_sum : Summable fun p : ℕ × ℕ ↦ ∫ ω, ‖F p ω‖ ∂μ := .of_nonneg_of_le
    (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
    (fun p ↦ (integral_mono (hF_int p).norm (integrable_const _) (hF_bdd p)).trans_eq (by simp))
    ((hgeom.mul_of_nonneg hgeom (fun _ ↦ pow_nonneg hr0 _) (fun _ ↦ pow_nonneg hr0 _)).mul_left 4)
  have hsq : (fun ω ↦ (Real.sqrt α * ∑' j : ℕ, (1 - α) ^ j * ζ ω j) ^ 2) =
      fun ω ↦ α * ∑' p : ℕ × ℕ, F p ω := funext fun ω ↦ by
    have hs := (summable_geomWeighted ζ hζ_bdd hα ω).norm
    rw [mul_pow, Real.sq_sqrt hα.1.le, sq, tsum_mul_tsum_of_summable_norm hs hs]
  rw [hsq, integral_const_mul, ← integral_tsum_of_summable_integral_norm hF_int hF_sum]
  have hterm : (fun p : ℕ × ℕ ↦ ∫ ω, F p ω ∂μ) =
      fun p ↦ if p.1 = p.2 then r ^ (2 * p.1) * (5 / 2 : ℝ) else 0 := funext fun ⟨j, k⟩ ↦ by
    rw [show (fun ω ↦ F (j, k) ω) = fun ω ↦ (r ^ j * r ^ k) * (ζ ω j * ζ ω k) by
      funext ω; simp only [F]; ring, integral_const_mul]
    by_cases hjk : j = k
    · subst hjk; simp [← sq, hζ_sq, ← pow_mul, mul_comm j 2]
    · simp [hjk, hζ_ne j k hjk]
  have hinj : Function.Injective (fun j : ℕ ↦ (j, j)) := fun _ _ h ↦ (Prod.mk.inj h).1
  have htsum : (∑' p : ℕ × ℕ, if p.1 = p.2 then r ^ (2 * p.1) * (5 / 2 : ℝ) else 0) =
      ∑' j : ℕ, r ^ (2 * j) * (5 / 2 : ℝ) := by
    rw [← hinj.tsum_eq fun ⟨j, k⟩ hmem ↦ by
      simp only [Function.mem_support, ne_eq] at hmem
      split_ifs at hmem with hjk; exacts [⟨j, Prod.ext rfl hjk⟩, absurd rfl hmem]]
    simp
  rw [hterm, htsum, tsum_mul_right, show (fun j : ℕ ↦ r ^ (2 * j)) = fun j ↦ (r ^ 2) ^ j by
      funext j; rw [pow_mul],
    tsum_geometric_of_lt_one (sq_nonneg r) (pow_lt_one₀ hr0 hr1 (by norm_num)),
    show 1 - r ^ 2 = α * (2 - α) by simp only [r]; ring]
  field_simp [hα.1.ne', show (2 - α : ℝ) ≠ 0 by linarith [hα.2]]

end WeightedSeriesHelpers

section BackwardSeries

/-- Probability law `Measure.infinitePi (fun _ ↦ rademacherMu)` of `(ε_j)_{j ≥ 0}`. -/
def radSeqLaw : Measure (ℕ → Bool) := Measure.infinitePi (fun _ : ℕ ↦ rademacherMu)
theorem radSeqLaw_def : radSeqLaw = Measure.infinitePi (fun _ : ℕ ↦ rademacherMu) := by rfl
instance isProbabilityMeasure_radSeqLaw : IsProbabilityMeasure radSeqLaw := by
  rw [radSeqLaw_def]; infer_instance

private def flipAt (idx : ℕ) (ω : ℕ → Bool) (k : ℕ) : Bool := if k = idx then !(ω k) else ω k
private lemma measurable_flipAt (idx : ℕ) : Measurable (flipAt idx) :=
  measurable_pi_iff.mpr fun k ↦ by dsimp [flipAt]; split_ifs <;> fun_prop
private lemma radSeqLaw_map_flipAt (idx : ℕ) : radSeqLaw.map (flipAt idx) = radSeqLaw := by
  rw [radSeqLaw_def, show flipAt idx = fun ω k ↦ (if k = idx then Bool.not else id) (ω k) by
      funext ω k; unfold flipAt; split_ifs <;> rfl,
    Measure.infinitePi_map_pi (fun _ : ℕ ↦ rademacherMu) fun _ ↦ measurable_of_countable _]
  congr 1; funext j; split_ifs <;> [exact rademacherMu_map_not; exact Measure.map_id]

/-- Reversed-time 1-dependent noise `ζ_j = ε_j (3 - ε_{j+1}) / 2`. -/
def zetaBackward (ω : ℕ → Bool) (j : ℕ) : ℝ := radSign (ω j) * (3 - radSign (ω (j + 1))) / 2
theorem zetaBackward_def (ω : ℕ → Bool) (j : ℕ) :
    zetaBackward ω j = radSign (ω j) * (3 - radSign (ω (j + 1))) / 2 := by rfl
theorem zetaBackward_eq_rademacherScalarXi (ω : ℕ → Bool) (j : ℕ) :
    zetaBackward ω j = rademacherScalarXi (ω (j + 1), ω j) := by rfl
theorem abs_zetaBackward_le (ω : ℕ → Bool) (j : ℕ) : |zetaBackward ω j| ≤ 2 :=
  abs_rademacherScalarXi_le (ω (j + 1), ω j)
@[fun_prop] theorem measurable_zetaBackward (j : ℕ) :
    Measurable (fun ω : ℕ → Bool ↦ zetaBackward ω j) :=
  ((measurable_of_countable radSign |>.comp (measurable_pi_apply j)).mul (measurable_const.sub
    (measurable_of_countable radSign |>.comp (measurable_pi_apply (j + 1))))).div_const 2
private lemma zetaBackward_flipAt_self (ω : ℕ → Bool) (j : ℕ) :
    zetaBackward (flipAt j ω) j = -zetaBackward ω j := by simp [zetaBackward_def, flipAt]; ring
private lemma zetaBackward_flipAt_of_ne {m idx : ℕ} (h0 : m ≠ idx) (h1 : m + 1 ≠ idx)
    (ω : ℕ → Bool) : zetaBackward (flipAt idx ω) m = zetaBackward ω m := by
  simp [zetaBackward_def, flipAt, h0, h1]

/-- Stationary backward weighted series `Y_α = √α ∑_{j ≥ 0} (1 - α)^j ζ_j`. -/
def lowerScaledVar (α : ℝ) (ω : ℕ → Bool) : ℝ :=
  Real.sqrt α * ∑' j : ℕ, (1 - α) ^ j * zetaBackward ω j
theorem lowerScaledVar_def (α : ℝ) (ω : ℕ → Bool) :
    lowerScaledVar α ω = Real.sqrt α * ∑' j : ℕ, (1 - α) ^ j * zetaBackward ω j := by rfl
@[fun_prop] theorem measurable_lowerScaledVar (α : ℝ) : Measurable (lowerScaledVar α) :=
  measurable_const.mul (Measurable.tsum fun j ↦ measurable_const.mul (measurable_zetaBackward j))
theorem summable_lowerScaledVar_term {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (ω : ℕ → Bool) :
    Summable fun j : ℕ ↦ (1 - α) ^ j * zetaBackward ω j :=
  summable_geomWeighted zetaBackward abs_zetaBackward_le hα ω
theorem hasSum_lowerScaledVar {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (ω : ℕ → Bool) :
    HasSum (fun j : ℕ ↦ (Real.sqrt α * (1 - α) ^ j) * zetaBackward ω j) (lowerScaledVar α ω) := by
  simpa only [mul_assoc, lowerScaledVar_def] using
    (summable_lowerScaledVar_term hα ω).hasSum.mul_left (Real.sqrt α)
theorem abs_lowerScaledVar_le {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (ω : ℕ → Bool) :
    |lowerScaledVar α ω| ≤ 2 / Real.sqrt α :=
  abs_geomWeighted_le zetaBackward abs_zetaBackward_le hα ω
theorem memLp_lowerScaledVar {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (p : ℝ≥0∞) :
    MemLp (lowerScaledVar α) p radSeqLaw :=
  MemLp.of_bound (measurable_lowerScaledVar α).aestronglyMeasurable (2 / Real.sqrt α)
    (ae_of_all _ fun ω ↦ abs_lowerScaledVar_le hα ω)

private def consBool (p : Bool × (ℕ → Bool)) (k : ℕ) : Bool := if k = 0 then p.1 else p.2 (k - 1)

/-- One-step shift recurrence for `lowerScaledVar` when prepending a fresh sign `η₀`. -/
theorem lowerScaledVar_cons {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (η₀ : Bool) (ω : ℕ → Bool) :
    lowerScaledVar α (fun k ↦ if k = 0 then η₀ else ω (k - 1)) =
      (1 - α) * lowerScaledVar α ω + Real.sqrt α * rademacherScalarXi (ω 0, η₀) := by
  have hsum := summable_lowerScaledVar_term hα (consBool (η₀, ω))
  rw [lowerScaledVar_def]
  change Real.sqrt α * ∑' j : ℕ, (1 - α) ^ j * zetaBackward (consBool (η₀, ω)) j = _
  rw [hsum.tsum_eq_zero_add,
    show (1 - α) ^ 0 * zetaBackward (consBool (η₀, ω)) 0 = rademacherScalarXi (ω 0, η₀) by
      simp [zetaBackward_def, rademacherScalarXi_def, consBool],
    show (fun j : ℕ ↦ (1 - α) ^ (j + 1) * zetaBackward (consBool (η₀, ω)) (j + 1)) =
      fun j ↦ (1 - α) * ((1 - α) ^ j * zetaBackward ω j) from funext fun j ↦ by
        simp [zetaBackward_def, consBool, pow_succ', mul_assoc],
    tsum_mul_left, lowerScaledVar_def]; ring

private lemma measurable_consBool : Measurable consBool := measurable_pi_iff.mpr fun i ↦ by
  by_cases hi : i = 0
  · subst hi; simp only [consBool, ↓reduceIte]; exact measurable_fst
  · simp only [consBool, hi, ↓reduceIte]; exact (measurable_pi_apply (i - 1)).comp measurable_snd

private lemma radSeqLaw_map_cons : (rademacherMu.prod radSeqLaw).map consBool = radSeqLaw := by
  rw [radSeqLaw_def]
  refine Measure.eq_infinitePi (fun _ : ℕ ↦ rademacherMu) fun s t ht ↦ ?_
  rw [Measure.map_apply measurable_consBool (MeasurableSet.pi s.countable_toSet fun i _ ↦ ht i)]
  let s' : Finset ℕ := s.preimage Nat.succ Nat.succ_injective.injOn
  have hpre : consBool ⁻¹' Set.pi (s : Set ℕ) t =
      (if 0 ∈ s then t 0 else Set.univ) ×ˢ Set.pi (s' : Set ℕ) (fun j ↦ t (j + 1)) := by
    ext ⟨η₀, ω⟩; simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, s',
      consBool, Finset.mem_preimage]
    refine ⟨fun h ↦ ⟨by split_ifs with h0; exacts [h 0 h0, trivial],
      fun j hj ↦ by simpa using h (j + 1) hj⟩, fun ⟨h0, hs'⟩ i hi ↦ ?_⟩
    rcases i with _ | j; · simpa [hi] using h0
    · simpa using hs' j hi
  rw [hpre, Measure.prod_prod, Measure.infinitePi_pi (fun _ : ℕ ↦ rademacherMu) fun j _ ↦ ht _]
  have hprod : ∏ j ∈ s', rademacherMu (t (j + 1)) = ∏ i ∈ s.erase 0, rademacherMu (t i) := by
    refine Finset.prod_bij (fun j _ ↦ Nat.succ j) (fun j hj ↦ Finset.mem_erase.mpr
      ⟨Nat.succ_ne_zero j, Finset.mem_preimage.mp hj⟩) (fun _ _ _ _ h ↦ by omega) (fun i hi ↦ ?_)
      (fun _ _ ↦ rfl)
    rcases Finset.mem_erase.mp hi with ⟨hi0, his⟩
    exact ⟨i - 1, Finset.mem_preimage.mpr
      (by rw [show Nat.succ (i - 1) = i by omega]; exact his), by omega⟩
  rw [hprod]; split_ifs with h0
  · rw [Finset.mul_prod_erase s (fun i ↦ rademacherMu (t i)) h0]
  · rw [measure_univ, one_mul, Finset.erase_eq_of_notMem h0]

/-- Explicit joint stationary law `ϖ_α` on `EuclideanSpace ℝ (Fin 1) × (Bool × Bool)`. -/
def lowerJointLaw (α : ℝ) : Measure (EuclideanSpace ℝ (Fin 1) × (Bool × Bool)) :=
  (rademacherMu.prod radSeqLaw).map
    (fun p : Bool × (ℕ → Bool) ↦ (lowerScaledVar α p.2 • EuclideanSpace.single 0 1, (p.2 0, p.1)))
theorem lowerJointLaw_def (α : ℝ) : lowerJointLaw α = (rademacherMu.prod radSeqLaw).map
    (fun p : Bool × (ℕ → Bool) ↦
      (lowerScaledVar α p.2 • EuclideanSpace.single 0 1, (p.2 0, p.1))) := by rfl
private lemma measurable_lowerJointMap (α : ℝ) :
    Measurable (fun p : Bool × (ℕ → Bool) ↦
      (lowerScaledVar α p.2 • EuclideanSpace.single (0 : Fin 1) (1 : ℝ), (p.2 0, p.1))) :=
  (((measurable_lowerScaledVar α).comp measurable_snd).smul_const _).prodMk
    (((measurable_pi_apply 0).comp measurable_snd).prodMk measurable_fst)
instance isProbabilityMeasure_lowerJointLaw (α : ℝ) : IsProbabilityMeasure (lowerJointLaw α) := by
  rw [lowerJointLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_lowerJointMap α).aemeasurable).mpr
    inferInstance

theorem map_fst_lowerJointLaw (α : ℝ) : (lowerJointLaw α).map Prod.fst =
    radSeqLaw.map (fun ω ↦ lowerScaledVar α ω • EuclideanSpace.single 0 1) := by
  rw [lowerJointLaw_def, Measure.map_map measurable_fst (measurable_lowerJointMap α),
    show (Prod.fst ∘ fun p : Bool × (ℕ → Bool) ↦
        (lowerScaledVar α p.2 • EuclideanSpace.single (0 : Fin 1) (1 : ℝ), (p.2 0, p.1))) =
      (fun ω ↦ lowerScaledVar α ω • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) ∘ Prod.snd by rfl,
    ← Measure.map_map ((measurable_lowerScaledVar α).smul_const _) measurable_snd,
    Measure.map_snd_prod, measure_univ, one_smul]

theorem map_eval_zero_fst_lowerJointLaw (α : ℝ) :
    (lowerJointLaw α).map (fun p ↦ p.1 0) = radSeqLaw.map (lowerScaledVar α) := by
  have hp : Measurable (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) :=
    (EuclideanSpace.proj (0 : Fin 1)).continuous.measurable
  rw [show (fun p : EuclideanSpace ℝ (Fin 1) × (Bool × Bool) ↦ p.1 0) =
        (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) ∘ Prod.fst by rfl,
    ← Measure.map_map hp measurable_fst, map_fst_lowerJointLaw,
    Measure.map_map hp ((measurable_lowerScaledVar α).smul_const _)]
  congr 1; funext ω; simp

theorem map_snd_lowerJointLaw (α : ℝ) : (lowerJointLaw α).map Prod.snd = rademacherPairPi := by
  have hpm : Measurable (Prod.map (id : Bool → Bool) fun ω : ℕ → Bool ↦ ω 0) :=
    measurable_id.prodMap (measurable_pi_apply 0)
  rw [lowerJointLaw_def, Measure.map_map measurable_snd (measurable_lowerJointMap α),
    show (Prod.snd ∘ fun p : Bool × (ℕ → Bool) ↦
        (lowerScaledVar α p.2 • EuclideanSpace.single (0 : Fin 1) (1 : ℝ), (p.2 0, p.1))) =
      Prod.swap ∘ Prod.map (id : Bool → Bool) (fun ω : ℕ → Bool ↦ ω 0) by rfl,
    ← Measure.map_map measurable_swap hpm, ← Measure.map_prod_map rademacherMu radSeqLaw
      measurable_id (measurable_pi_apply 0), Measure.map_id, radSeqLaw_def,
    Measure.infinitePi_map_eval, Measure.prod_swap, rademacherPairPi_def]

theorem ae_norm_le_lowerJointLaw {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ᵐ p ∂lowerJointLaw α, ‖p.1‖ ≤ 2 / Real.sqrt α := by
  have hs : MeasurableSet
      {p : EuclideanSpace ℝ (Fin 1) × (Bool × Bool) | ‖p.1‖ ≤ 2 / Real.sqrt α} :=
    measurableSet_le (continuous_norm.comp continuous_fst).measurable measurable_const
  rw [lowerJointLaw_def, ae_map_iff (measurable_lowerJointMap α).aemeasurable hs]
  refine ae_of_all _ fun p ↦ ?_
  change ‖lowerScaledVar α p.2 • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ ≤ 2 / Real.sqrt α
  rw [norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one]
  exact abs_lowerScaledVar_le hα p.2

theorem hasFiniteFirstYMoment_lowerJointLaw {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    HasFiniteFirstYMoment (lowerJointLaw α) :=
  hasFiniteFirstYMoment_of_ae_norm_le (ae_norm_le_lowerJointLaw hα)

/-- Explicit `jointSgdKernel`-invariance of `lowerJointLaw α` for `α ∈ (0, 1)`. -/
theorem invariant_lowerJointLaw {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ProbabilityTheory.Kernel.Invariant
      (jointSgdKernel quadObj rademacherPairKernel rademacherXi α measurable_rademacherXi)
      (lowerJointLaw α) := by
  let K := jointSgdKernel quadObj rademacherPairKernel rademacherXi α measurable_rademacherXi
  let φ : Bool × (ℕ → Bool) → EuclideanSpace ℝ (Fin 1) × (Bool × Bool) :=
    fun p ↦ (lowerScaledVar α p.2 • EuclideanSpace.single 0 1, (p.2 0, p.1))
  have hφ : Measurable φ := measurable_lowerJointMap α
  have hstep : ∀ p : Bool × (ℕ → Bool),
      K (φ p) = rademacherMu.map (fun η₁ ↦ φ (η₁, consBool p)) := fun ⟨η₀, ω⟩ ↦ by
    rw [jointSgdKernel_apply, rademacherPairKernel_apply,
      Measure.map_map (measurable_jointSgdStep _ _ _ _) measurable_prodMk_left]
    congr 1; funext η₁; simp only [Function.comp_apply, φ, jointSgdStep_def,
      scaledStepMap_quadObj hα.1.le, rademacherXi_def, smul_smul, ← add_smul]
    rw [← lowerScaledVar_cons hα η₀ ω]; rfl
  change K ∘ₘ lowerJointLaw α = lowerJointLaw α; rw [lowerJointLaw_def]
  change K ∘ₘ (rademacherMu.prod radSeqLaw).map φ = (rademacherMu.prod radSeqLaw).map φ
  rw [Measure.bind_map hφ.aemeasurable K.aemeasurable]
  have hsm : Measurable (Prod.map (id : Bool → Bool) consBool) :=
    measurable_id.prodMap measurable_consBool
  have hbind : (fun p : Bool × (ℕ → Bool) ↦ K (φ p)) ∘ₘ (rademacherMu.prod radSeqLaw) =
      ((rademacherMu.prod (rademacherMu.prod radSeqLaw)).map
        (Prod.map (id : Bool → Bool) consBool)).map φ := by
    rw [Measure.map_map hφ hsm]; ext s hs
    rw [show (fun p : Bool × (ℕ → Bool) ↦ K (φ p)) = K ∘ φ by rfl, Measure.bind_apply hs
      (K.aemeasurable.comp_measurable hφ), Measure.map_apply (hφ.comp hsm) hs,
      Measure.prod_apply_symm (hs.preimage (hφ.comp hsm))]
    refine lintegral_congr_ae (ae_of_all _ fun p ↦ ?_); dsimp only [Function.comp_apply]
    have hpf : Measurable fun η₁ ↦ φ (η₁, consBool p) :=
      hφ.comp (measurable_id.prodMk measurable_const)
    rw [hstep, Measure.map_apply hpf hs]; rfl
  rw [hbind]; congr 1
  rw [← Measure.map_prod_map rademacherMu (rademacherMu.prod radSeqLaw)
    measurable_id measurable_consBool, Measure.map_id, radSeqLaw_map_cons]

private lemma integral_flipAt_vanish {idx : ℕ} {g : (ℕ → Bool) → ℝ} (hg_meas : Measurable g)
    (hg_flip : ∀ ω : ℕ → Bool, g (flipAt idx ω) = -g ω) : ∫ ω, g ω ∂radSeqLaw = 0 := by
  have hI : ∫ ω, g ω ∂radSeqLaw = - ∫ ω, g ω ∂radSeqLaw := calc
    ∫ ω, g ω ∂radSeqLaw = ∫ ω, g ω ∂(radSeqLaw.map (flipAt idx)) := by rw [radSeqLaw_map_flipAt]
    _ = ∫ ω, g (flipAt idx ω) ∂radSeqLaw :=
        integral_map (measurable_flipAt idx).aemeasurable hg_meas.aestronglyMeasurable
    _ = - ∫ ω, g ω ∂radSeqLaw := by simp_rw [hg_flip]; exact integral_neg _
  linarith

theorem integral_zetaBackward (j : ℕ) : ∫ ω, zetaBackward ω j ∂radSeqLaw = 0 :=
  integral_flipAt_vanish (measurable_zetaBackward j) fun ω ↦ zetaBackward_flipAt_self ω j

theorem integral_sq_zetaBackward (j : ℕ) : ∫ ω, zetaBackward ω j ^ 2 ∂radSeqLaw = 5 / 2 := by
  have hpair : radSeqLaw.map (fun ω : ℕ → Bool ↦ (ω (j + 1), ω j)) = rademacherPairPi := by
    rw [radSeqLaw_def, Measure.infinitePi_map_eval_prod (by omega : j + 1 ≠ j),
      rademacherPairPi_def]
  have hm : AEStronglyMeasurable (fun z : Bool × Bool ↦ rademacherScalarXi z ^ 2)
      (radSeqLaw.map fun ω : ℕ → Bool ↦ (ω (j + 1), ω j)) :=
    (measurable_of_countable _).aestronglyMeasurable
  simp_rw [zetaBackward_eq_rademacherScalarXi]
  rw [← integral_map (φ := fun ω : ℕ → Bool ↦ (ω (j + 1), ω j))
      ((measurable_pi_apply (j + 1)).prodMk (measurable_pi_apply j)).aemeasurable hm,
    hpair, integral_sq_rademacherScalarXi]

theorem integral_cube_zetaBackward (j : ℕ) : ∫ ω, zetaBackward ω j ^ 3 ∂radSeqLaw = 0 :=
  integral_flipAt_vanish ((measurable_zetaBackward j).pow_const 3) fun ω ↦ by
    rw [zetaBackward_flipAt_self, neg_pow, show (-1 : ℝ) ^ 3 = -1 by norm_num, neg_one_mul]

theorem integral_zetaBackward_mul_of_ne {j k : ℕ} (hjk : j ≠ k) :
    ∫ ω, zetaBackward ω j * zetaBackward ω k ∂radSeqLaw = 0 := by
  wlog hlt : j < k generalizing j k
  · simpa only [mul_comm] using this hjk.symm (lt_of_le_of_ne (not_lt.mp hlt) hjk.symm)
  exact integral_flipAt_vanish ((measurable_zetaBackward j).mul (measurable_zetaBackward k))
    fun ω ↦ by
      rw [zetaBackward_flipAt_self, zetaBackward_flipAt_of_ne (by omega) (by omega), neg_mul]

theorem integral_sq_zetaBackward_mul_succ (j : ℕ) :
    ∫ ω, zetaBackward ω j ^ 2 * zetaBackward ω (j + 1) ∂radSeqLaw = -(9 / 4 : ℝ) := by
  have hpair : radSeqLaw.map (fun ω : ℕ → Bool ↦ (ω (j + 1), ω (j + 2))) = rademacherPairPi := by
    rw [radSeqLaw_def, Measure.infinitePi_map_eval_prod (by omega : j + 1 ≠ j + 2),
      rademacherPairPi_def]
  let g : Bool × Bool → ℝ :=
    fun p ↦ ((3 - radSign p.1) / 2) ^ 2 * (radSign p.1 * (3 - radSign p.2) / 2)
  have hrew : (fun ω : ℕ → Bool ↦ zetaBackward ω j ^ 2 * zetaBackward ω (j + 1)) =
      fun ω ↦ g (ω (j + 1), ω (j + 2)) := funext fun ω ↦ by
    simp only [zetaBackward_def, g, mul_pow, div_pow]; rw [radSign_sq]; ring
  rw [hrew, ← integral_map (φ := fun ω : ℕ → Bool ↦ (ω (j + 1), ω (j + 2)))
      ((measurable_pi_apply (j + 1)).prodMk (measurable_pi_apply (j + 2))).aemeasurable
      (measurable_of_countable g).aestronglyMeasurable,
    hpair, integral_rademacherPairPi]; simp [g]; norm_num

theorem integral_zetaBackward_mul_sq_succ (j : ℕ) :
    ∫ ω, zetaBackward ω j * zetaBackward ω (j + 1) ^ 2 ∂radSeqLaw = 0 :=
  integral_flipAt_vanish
    ((measurable_zetaBackward j).mul ((measurable_zetaBackward (j + 1)).pow_const 2))
    fun ω ↦ by
      rw [zetaBackward_flipAt_self, zetaBackward_flipAt_of_ne (by omega) (by omega), neg_mul]

private lemma integral_zetaBackward_triple (a b c : ℕ) :
    ∫ ω, zetaBackward ω a * zetaBackward ω b * zetaBackward ω c ∂radSeqLaw =
      if (a = b ∧ c = a + 1) ∨ (a = c ∧ b = a + 1) ∨ (b = c ∧ a = b + 1) then -(9 / 4 : ℝ)
      else 0 := by
  by_cases h1 : a = b ∧ c = a + 1
  · rcases h1 with ⟨rfl, rfl⟩; simpa [sq] using integral_sq_zetaBackward_mul_succ a
  by_cases h2 : a = c ∧ b = a + 1
  · rcases h2 with ⟨rfl, rfl⟩; simpa [sq, mul_right_comm] using integral_sq_zetaBackward_mul_succ a
  by_cases h3 : b = c ∧ a = b + 1
  · rcases h3 with ⟨rfl, rfl⟩
    simpa [sq, mul_assoc, mul_comm] using integral_sq_zetaBackward_mul_succ b
  simp only [h1, h2, h3, or_self, ↓reduceIte]
  have hpair {x y : ℕ} (hxy : x < y) (hne : y ≠ x + 1)
      (heq : ∀ ω, zetaBackward ω a * zetaBackward ω b * zetaBackward ω c =
        zetaBackward ω y * (zetaBackward ω x * zetaBackward ω x)) :
      ∫ ω, zetaBackward ω a * zetaBackward ω b * zetaBackward ω c ∂radSeqLaw = 0 := by
    rw [funext heq]; refine integral_flipAt_vanish (idx := y) (by fun_prop) fun ω ↦ ?_
    rw [zetaBackward_flipAt_self, zetaBackward_flipAt_of_ne hxy.ne hne.symm, neg_mul]
  by_cases hab : a = b ∧ a < c
  · exact hpair hab.2 (fun h ↦ h1 ⟨hab.1, h⟩) fun _ ↦ by rw [hab.1]; ring
  by_cases hac : a = c ∧ a < b
  · exact hpair hac.2 (fun h ↦ h2 ⟨hac.1, h⟩) fun _ ↦ by rw [hac.1]; ring
  by_cases hbc : b = c ∧ b < a
  · exact hpair hbc.2 (fun h ↦ h3 ⟨hbc.1, h⟩) fun _ ↦ by rw [hbc.1]; ring
  let idx := min a (min b c)
  refine integral_flipAt_vanish (idx := idx) (by fun_prop) fun ω ↦ ?_
  have hm (k : ℕ) (hk : idx ≤ k) : zetaBackward (flipAt idx ω) k =
      (if k = idx then (-1 : ℝ) else 1) * zetaBackward ω k := by
    split_ifs with heq
    · subst heq; rw [zetaBackward_flipAt_self]; ring
    · rw [zetaBackward_flipAt_of_ne heq (by omega), one_mul]
  obtain ⟨hia, hib, hic⟩ : idx ≤ a ∧ idx ≤ b ∧ idx ≤ c := ⟨min_le_left _ _, (min_le_right _ _).trans
    (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have hneg1 : (if a = idx then (-1 : ℝ) else 1) * (if b = idx then -1 else 1) *
      (if c = idx then -1 else 1) = -1 := by
    have hmin : a = idx ∨ b = idx ∨ c = idx := by simp only [idx]; omega
    by_cases ha : a = idx <;> by_cases hb : b = idx <;> by_cases hc : c = idx <;>
      simp only [ha, hb, hc, ↓reduceIte]
    · norm_num
    · exact absurd ⟨ha.trans hb.symm, by omega⟩ hab
    · exact absurd ⟨ha.trans hc.symm, by omega⟩ hac
    · norm_num
    · exact absurd ⟨hb.trans hc.symm, by omega⟩ hbc
    · norm_num
    · norm_num
    · exfalso; rcases hmin with h | h | h <;> contradiction
  rw [hm a hia, hm b hib, hm c hic]
  calc _ = ((if a = idx then (-1 : ℝ) else 1) * (if b = idx then -1 else 1) *
        (if c = idx then -1 else 1)) *
        (zetaBackward ω a * zetaBackward ω b * zetaBackward ω c) := by ring
    _ = -1 * _ := by rw [hneg1]
    _ = _ := by ring

/-- Exact second and third moments of `lowerScaledVar`. -/
theorem integral_sq_lowerScaledVar {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ∫ ω, lowerScaledVar α ω ^ 2 ∂radSeqLaw = 5 / (2 * (2 - α)) :=
  integral_sq_geomWeighted zetaBackward measurable_zetaBackward abs_zetaBackward_le
    integral_sq_zetaBackward (fun _ _ h ↦ integral_zetaBackward_mul_of_ne h) hα

theorem integral_cube_lowerScaledVar {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ∫ ω, lowerScaledVar α ω ^ 3 ∂radSeqLaw =
      -(27 / 4 : ℝ) * α ^ (3 / 2 : ℝ) * (1 - α) / (1 - (1 - α) ^ 3) := by
  let r : ℝ := 1 - α; have hr0 : 0 ≤ r := sub_nonneg.mpr hα.2.le
  have hr1 : r < 1 := sub_lt_self 1 hα.1
  have hgeom : Summable fun j : ℕ ↦ r ^ j := summable_geometric_of_lt_one hr0 hr1
  have hgeom2 : Summable fun p : ℕ × ℕ ↦ r ^ p.1 * r ^ p.2 :=
    hgeom.mul_of_nonneg hgeom (fun _ ↦ pow_nonneg hr0 _) (fun _ ↦ pow_nonneg hr0 _)
  let F : ℕ × ℕ × ℕ → (ℕ → Bool) → ℝ := fun q ω ↦
    (r ^ q.1 * zetaBackward ω q.1) *
      ((r ^ q.2.1 * zetaBackward ω q.2.1) * (r ^ q.2.2 * zetaBackward ω q.2.2))
  have hF_bdd : ∀ q ω, ‖F q ω‖ ≤ 8 * (r ^ q.1 * (r ^ q.2.1 * r ^ q.2.2)) := fun q ω ↦ by
    rw [norm_mul]; exact (mul_le_mul (norm_geom_term_le hr0 (abs_zetaBackward_le ω q.1) q.1)
      (norm_geom_prod_le hr0 (abs_zetaBackward_le ω q.2.1) (abs_zetaBackward_le ω q.2.2)
        q.2.1 q.2.2) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hF_int : ∀ q, Integrable (F q) radSeqLaw := fun q ↦ .of_bound
    ((measurable_const.mul (measurable_zetaBackward q.1)).mul ((measurable_const.mul
      (measurable_zetaBackward q.2.1)).mul (measurable_const.mul
        (measurable_zetaBackward q.2.2)))).aestronglyMeasurable
    (8 * (r ^ q.1 * (r ^ q.2.1 * r ^ q.2.2))) (ae_of_all _ (hF_bdd q))
  have hF_sum : Summable fun q : ℕ × ℕ × ℕ ↦ ∫ ω, ‖F q ω‖ ∂radSeqLaw :=
    .of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun q ↦ (integral_mono (hF_int q).norm (integrable_const _) (hF_bdd q)).trans_eq (by simp))
      ((hgeom.mul_of_nonneg hgeom2 (fun _ ↦ pow_nonneg hr0 _)
        (fun p ↦ mul_nonneg (pow_nonneg hr0 p.1) (pow_nonneg hr0 p.2))).mul_left 8)
  have hcube : (fun ω ↦ lowerScaledVar α ω ^ 3) =
      fun ω ↦ Real.sqrt α ^ 3 * ∑' q : ℕ × ℕ × ℕ, F q ω := funext fun ω ↦ by
    have hs1 := (summable_lowerScaledVar_term hα ω).norm
    have hs2 : Summable fun p : ℕ × ℕ ↦
        ‖(r ^ p.1 * zetaBackward ω p.1) * (r ^ p.2 * zetaBackward ω p.2)‖ :=
      .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ norm_geom_prod_le hr0
        (abs_zetaBackward_le ω p.1) (abs_zetaBackward_le ω p.2) p.1 p.2) (hgeom2.mul_left 4)
    rw [lowerScaledVar_def, mul_pow, show (∑' j : ℕ, (1 - α) ^ j * zetaBackward ω j) ^ 3 =
        (∑' j : ℕ, r ^ j * zetaBackward ω j) *
          ((∑' j : ℕ, r ^ j * zetaBackward ω j) * (∑' j : ℕ, r ^ j * zetaBackward ω j)) by ring,
      tsum_mul_tsum_of_summable_norm hs1 hs1, tsum_mul_tsum_of_summable_norm hs1 hs2]
  rw [hcube, integral_const_mul, ← integral_tsum_of_summable_integral_norm hF_int hF_sum]
  let φ : Fin 3 × ℕ → ℕ × ℕ × ℕ
    | (0, j) => (j, j, j + 1) | (1, j) => (j, j + 1, j) | (2, j) => (j + 1, j, j)
  have hφ : Function.Injective φ := fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h ↦ by
    fin_cases i₁ <;> fin_cases i₂ <;> simp only [φ, Prod.mk.injEq] at h <;>
      first | (have hj : j₁ = j₂ := by omega); subst hj; rfl | omega
  have hint_eq : ∀ a b c, ∫ ω, F (a, b, c) ω ∂radSeqLaw = (r ^ a * r ^ b * r ^ c) *
      ∫ ω, zetaBackward ω a * zetaBackward ω b * zetaBackward ω c ∂radSeqLaw := fun a b c ↦ by
    rw [show (fun ω ↦ F (a, b, c) ω) = fun ω ↦ (r ^ a * r ^ b * r ^ c) *
        (zetaBackward ω a * zetaBackward ω b * zetaBackward ω c) by funext ω; simp only [F]; ring,
      integral_const_mul]
  have hsupp : Function.support (fun q : ℕ × ℕ × ℕ ↦ ∫ ω, F q ω ∂radSeqLaw) ⊆ Set.range φ := by
    rintro ⟨a, b, c⟩ hq
    simp only [Function.mem_support, ne_eq, hint_eq, integral_zetaBackward_triple] at hq
    split_ifs at hq with hcond
    · rcases hcond with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [⟨(0, a), rfl⟩, ⟨(1, a), rfl⟩, ⟨(2, b), rfl⟩]
    · exact absurd (mul_zero _) hq
  have h3 : Summable fun j : ℕ ↦ (r ^ 3) ^ j :=
    summable_geometric_of_lt_one (pow_nonneg hr0 3) (pow_lt_one₀ hr0 hr1 (by norm_num))
  let ψ : Fin 3 × ℕ → ℝ := fun p ↦ (-(9 / 4 : ℝ) * r) * (r ^ 3) ^ p.2
  have hψ_eq : (fun p : Fin 3 × ℕ ↦ ∫ ω, F (φ p) ω ∂radSeqLaw) = ψ := funext fun ⟨i, j⟩ ↦ by
    have hpow : (r ^ 3) ^ j = r ^ j * r ^ j * r ^ j := by
      rw [show r ^ 3 = r * r * r by ring, mul_pow, mul_pow]
    fin_cases i <;> dsimp only [φ, ψ] <;> rw [hint_eq, integral_zetaBackward_triple] <;>
      simp only [or_true, true_or, and_self, ↓reduceIte] <;> rw [pow_succ r j, hpow] <;> ring
  have hψ_sum : Summable ψ := by
    simpa [ψ] using ((Summable.of_finite (f := fun _ : Fin 3 ↦ (1 : ℝ))).mul_of_nonneg h3
      (fun _ ↦ zero_le_one) (fun _ ↦ pow_nonneg (pow_nonneg hr0 3) _)).mul_left (-(9 / 4 : ℝ) * r)
  rw [← hφ.tsum_eq hsupp, hψ_eq, hψ_sum.tsum_prod' fun _ ↦ h3.mul_left _, tsum_fintype]
  simp only [ψ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    tsum_mul_left, tsum_geometric_of_lt_one (pow_nonneg hr0 3) (pow_lt_one₀ hr0 hr1 (by norm_num)),
    show Real.sqrt α ^ 3 = α ^ (3 / 2 : ℝ) by
      simpa using (Real.rpow_div_two_eq_sqrt (3 : ℝ) hα.1.le).symm]
  have hr3 : 1 - r ^ 3 ≠ 0 := sub_ne_zero.mpr (pow_lt_one₀ hr0 hr1 (by norm_num)).ne'
  dsimp only [r] at hr3 ⊢; field_simp [hr3]; ring

end BackwardSeries

/-! ### 5. Independent Comparator -/
section IndependentComparator

/-- Probability law and i.i.d. noise sequence `ζ̃_j` with the same marginal law as `ζ_k`. -/
def indepLaw : Measure (ℕ → Bool × Bool) := Measure.infinitePi (fun _ : ℕ ↦ rademacherPairPi)
theorem indepLaw_def : indepLaw = Measure.infinitePi (fun _ : ℕ ↦ rademacherPairPi) := by rfl
instance isProbabilityMeasure_indepLaw : IsProbabilityMeasure indepLaw := by
  rw [indepLaw_def]; infer_instance

/-- Independent i.i.d. copy `ζ̃_j` with the same one-time marginal distribution as `ζ_k`. -/
def zetaIndep (ω : ℕ → Bool × Bool) (j : ℕ) : ℝ := rademacherScalarXi (ω j)
theorem zetaIndep_def (ω : ℕ → Bool × Bool) (j : ℕ) : zetaIndep ω j = rademacherScalarXi (ω j) := by
  rfl
@[fun_prop] theorem measurable_zetaIndep (j : ℕ) :
    Measurable (fun ω : ℕ → Bool × Bool ↦ zetaIndep ω j) :=
  (measurable_of_countable rademacherScalarXi).comp (measurable_pi_apply j)
theorem abs_zetaIndep_le (ω : ℕ → Bool × Bool) (j : ℕ) : |zetaIndep ω j| ≤ 2 :=
  abs_rademacherScalarXi_le (ω j)

theorem iIndepFun_zetaIndep : ProbabilityTheory.iIndepFun (fun j ω ↦ zetaIndep ω j) indepLaw := by
  rw [indepLaw_def]
  exact ProbabilityTheory.iIndepFun_infinitePi fun _ ↦ measurable_of_countable rademacherScalarXi

theorem map_zetaIndep_eq_map_zetaBackward (j k : ℕ) :
    indepLaw.map (fun ω ↦ zetaIndep ω j) = radSeqLaw.map (fun ω ↦ zetaBackward ω k) := by
  have h1 : indepLaw.map (fun ω ↦ zetaIndep ω j) = rademacherPairPi.map rademacherScalarXi := by
    rw [show (fun ω : ℕ → Bool × Bool ↦ zetaIndep ω j) = rademacherScalarXi ∘ (fun ω ↦ ω j) by rfl,
      ← Measure.map_map (measurable_of_countable rademacherScalarXi) (measurable_pi_apply j),
      indepLaw_def, Measure.infinitePi_map_eval]
  have h2 : radSeqLaw.map (fun ω ↦ zetaBackward ω k) = rademacherPairPi.map rademacherScalarXi := by
    rw [show (fun ω : ℕ → Bool ↦ zetaBackward ω k) =
        rademacherScalarXi ∘ (fun ω ↦ (ω (k + 1), ω k)) by rfl,
      ← Measure.map_map (measurable_of_countable rademacherScalarXi)
        ((measurable_pi_apply (k + 1)).prodMk (measurable_pi_apply k)),
      radSeqLaw_def, Measure.infinitePi_map_eval_prod (by omega : k + 1 ≠ k), rademacherPairPi_def]
  rw [h1, h2]

/-- Independent comparator series `Ỹ_α = √α ∑_{j ≥ 0} (1 - α)^j ζ̃_j`. -/
def indepScaledVar (α : ℝ) (ω : ℕ → Bool × Bool) : ℝ :=
  Real.sqrt α * ∑' j : ℕ, (1 - α) ^ j * zetaIndep ω j
theorem indepScaledVar_def (α : ℝ) (ω : ℕ → Bool × Bool) :
    indepScaledVar α ω = Real.sqrt α * ∑' j : ℕ, (1 - α) ^ j * zetaIndep ω j := by rfl
@[fun_prop] theorem measurable_indepScaledVar (α : ℝ) : Measurable (indepScaledVar α) :=
  measurable_const.mul (Measurable.tsum fun j ↦ measurable_const.mul (measurable_zetaIndep j))
theorem summable_indepScaledVar_term {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (ω : ℕ → Bool × Bool) :
    Summable fun j : ℕ ↦ (1 - α) ^ j * zetaIndep ω j :=
  summable_geomWeighted zetaIndep abs_zetaIndep_le hα ω
theorem abs_indepScaledVar_le {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (ω : ℕ → Bool × Bool) :
    |indepScaledVar α ω| ≤ 2 / Real.sqrt α :=
  abs_geomWeighted_le zetaIndep abs_zetaIndep_le hα ω
theorem memLp_indepScaledVar {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (p : ℝ≥0∞) :
    MemLp (indepScaledVar α) p indepLaw :=
  MemLp.of_bound (measurable_indepScaledVar α).aestronglyMeasurable (2 / Real.sqrt α)
    (ae_of_all _ fun ω ↦ abs_indepScaledVar_le hα ω)

private lemma integral_sq_zetaIndep (j : ℕ) : ∫ ω, zetaIndep ω j ^ 2 ∂indepLaw = 5 / 2 := by
  have hm : AEStronglyMeasurable (fun z : Bool × Bool ↦ rademacherScalarXi z ^ 2)
      (indepLaw.map (fun ω : ℕ → Bool × Bool ↦ ω j)) :=
    (measurable_of_countable _).aestronglyMeasurable
  simp_rw [zetaIndep_def]
  rw [← integral_map (φ := fun ω : ℕ → Bool × Bool ↦ ω j) (measurable_pi_apply j).aemeasurable hm,
    indepLaw_def, Measure.infinitePi_map_eval]
  exact integral_sq_rademacherScalarXi

private def flipSndIf (P : ℕ → Prop) [DecidablePred P] (ω : ℕ → Bool × Bool) (m : ℕ) :
    Bool × Bool := if P m then ((ω m).1, !(ω m).2) else ω m

private lemma integral_flipSndIf_vanish (P : ℕ → Prop) [DecidablePred P]
    {g : (ℕ → Bool × Bool) → ℝ} (hg_meas : Measurable g)
    (hg_flip : ∀ ω, g (flipSndIf P ω) = -g ω) : ∫ ω, g ω ∂indepLaw = 0 := by
  have hmeas : Measurable (flipSndIf P) := measurable_pi_iff.mpr fun m ↦ by
    dsimp [flipSndIf]; split_ifs
    · exact (measurable_of_countable fun z : Bool × Bool ↦ (z.1, !z.2)).comp (measurable_pi_apply m)
    · exact measurable_pi_apply m
  have hmap : indepLaw.map (flipSndIf P) = indepLaw := by
    rw [indepLaw_def, show flipSndIf P = fun ω m ↦
        (if P m then (fun z : Bool × Bool ↦ (z.1, !z.2)) else id) (ω m) by
        funext ω m; unfold flipSndIf; split_ifs <;> rfl,
      Measure.infinitePi_map_pi (fun _ : ℕ ↦ rademacherPairPi)
        (f := fun m (z : Bool × Bool) ↦
          (if P m then (fun z : Bool × Bool ↦ (z.1, !z.2)) else id) z)
        fun _ ↦ measurable_of_countable _]
    congr 1; funext m; split_ifs <;> [exact rademacherPairPi_map_flipSnd; exact Measure.map_id]
  have hI : ∫ ω, g ω ∂indepLaw = - ∫ ω, g ω ∂indepLaw := calc
    ∫ ω, g ω ∂indepLaw = ∫ ω, g ω ∂(indepLaw.map (flipSndIf P)) := by rw [hmap]
    _ = ∫ ω, g (flipSndIf P ω) ∂indepLaw :=
        integral_map hmeas.aemeasurable hg_meas.aestronglyMeasurable
    _ = - ∫ ω, g ω ∂indepLaw := by simp_rw [hg_flip]; exact integral_neg _
  linarith

private lemma integral_zetaIndep_mul_of_ne {j k : ℕ} (hjk : j ≠ k) :
    ∫ ω, zetaIndep ω j * zetaIndep ω k ∂indepLaw = 0 :=
  integral_flipSndIf_vanish (· = j) ((measurable_zetaIndep j).mul (measurable_zetaIndep k))
    fun ω ↦ by simp [zetaIndep_def, flipSndIf, hjk.symm]

/-- Second moment `5 / (2 (2 - α))` and vanishing sine expectation `𝔼[sin(Ỹ_α)] = 0`. -/
theorem integral_sq_indepScaledVar {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ∫ ω, indepScaledVar α ω ^ 2 ∂indepLaw = 5 / (2 * (2 - α)) :=
  integral_sq_geomWeighted zetaIndep measurable_zetaIndep abs_zetaIndep_le
    integral_sq_zetaIndep (fun _ _ h ↦ integral_zetaIndep_mul_of_ne h) hα

theorem integral_sin_indepScaledVar (α : ℝ) : ∫ ω, Real.sin (indepScaledVar α ω) ∂indepLaw = 0 :=
  integral_flipSndIf_vanish (fun _ ↦ True)
    (Real.continuous_sin.measurable.comp (measurable_indepScaledVar α)) fun ω ↦ by
    simp [indepScaledVar_def, zetaIndep_def, flipSndIf, mul_neg, tsum_neg, Real.sin_neg]

end IndependentComparator

end Papers.arxiv_2609_39144
