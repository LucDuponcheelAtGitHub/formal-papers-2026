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

public import Papers.arxiv_2609_39144.LowerBoundModel

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Characteristic-Function Recursion for the Lower-Bound Chain (`arxiv-2609.39144`)

Formalization of Appendix G.3 (`main.tex` L1560--1796) of Junghoon Seo, *Sharp Stationary
Gaussian Approximation for Constant-Stepsize SGD* (`arXiv:2609.39144v2`):

- Finite truncations `lowerTruncVar` and two-state characteristic-function recursion
  `cfStatePlus`, `cfStateMinus`, `cfSum`, `cfDiff` (`\eqref{eq:lower-s-rec}`,
  `\eqref{eq:lower-d-rec}`).
- Trigonometric Taylor bounds (`\eqref{eq:lower-ab-exp}`--`\eqref{eq:lower-ce-exp}`) and coarse
  ratio estimates `cfRatio` (`\eqref{eq:lower-chi-coarse}`).
- Sharpened ratio expansion (`\eqref{eq:lower-chi-exp}`), one-step factor `cfFactor`
  (`\eqref{eq:lower-g-exp}`), Lemma `lem_lower_cf_recursion` (`lem:lower-cf-recursion`,
  `\eqref{eq:lower-cf-expansion}`), and `integral_sin_lowerScaledVar_sub_le`
  (`\eqref{eq:lower-sine-app}`).

All proofs use only standard Lean axioms.
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators

namespace Papers.arxiv_2609_39144

/-! ### 1. Weights, Finite Truncations, and Two-State CF Recursion -/
section Recursion

/-- Decay weight `θ_j = √α (1 - α)^j` in the backward stationary series. -/
def lowerTheta (α : ℝ) (j : ℕ) : ℝ := Real.sqrt α * (1 - α) ^ j

theorem lowerTheta_def : lowerTheta = fun α j ↦ Real.sqrt α * (1 - α) ^ j := by rfl

@[simp] theorem lowerTheta_apply (α : ℝ) (j : ℕ) :
    lowerTheta α j = Real.sqrt α * (1 - α) ^ j := by rfl

theorem lowerTheta_zero (α : ℝ) : lowerTheta α 0 = Real.sqrt α := by simp

theorem lowerTheta_succ (α : ℝ) (j : ℕ) :
    lowerTheta α (j + 1) = (1 - α) * lowerTheta α j := by
  simp only [lowerTheta_apply, pow_succ']; ring

theorem lowerTheta_nonneg {α : ℝ} (hα : α ≤ 1) (j : ℕ) : 0 ≤ lowerTheta α j :=
  mul_nonneg (Real.sqrt_nonneg α) (pow_nonneg (sub_nonneg.mpr hα) j)

theorem lowerTheta_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (j : ℕ) : 0 < lowerTheta α j :=
  mul_pos (Real.sqrt_pos.mpr hα0) (pow_pos (sub_pos.mpr hα1) j)

theorem lowerTheta_le_sqrt {α : ℝ} (_hα0 : 0 ≤ α) (hα1 : α ≤ 1) (j : ℕ) :
    lowerTheta α j ≤ Real.sqrt α := by
  rw [lowerTheta_apply]
  exact mul_le_of_le_one_right (Real.sqrt_nonneg α)
    (pow_le_one₀ (sub_nonneg.mpr hα1) (by linarith))

theorem lowerTheta_pred_le {α : ℝ} (_hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) {j : ℕ} (hj : 1 ≤ j) :
    lowerTheta α (j - 1) ≤ 2 * lowerTheta α j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [add_comm 1 k, Nat.add_sub_cancel, lowerTheta_succ]
  have h0 := lowerTheta_nonneg (by linarith : α ≤ 1) k
  nlinarith

/-- Finite truncation `Y_{α,N} = ∑_{k=0}^{N-1} θ_k ζ_k` of `lowerScaledVar`. -/
def lowerTruncVar (α : ℝ) (N : ℕ) (ω : ℕ → Bool) : ℝ :=
  ∑ k ∈ Finset.range N, lowerTheta α k * zetaBackward ω k

theorem lowerTruncVar_def :
    lowerTruncVar = fun α N ω ↦ ∑ k ∈ Finset.range N, lowerTheta α k * zetaBackward ω k := by
  rfl

@[simp] theorem lowerTruncVar_apply (α : ℝ) (N : ℕ) (ω : ℕ → Bool) :
    lowerTruncVar α N ω = ∑ k ∈ Finset.range N, lowerTheta α k * zetaBackward ω k := by rfl

theorem lowerTruncVar_zero (α : ℝ) (ω : ℕ → Bool) : lowerTruncVar α 0 ω = 0 := by simp

theorem lowerTruncVar_succ (α : ℝ) (N : ℕ) (ω : ℕ → Bool) :
    lowerTruncVar α (N + 1) ω = lowerTruncVar α N ω + lowerTheta α N * zetaBackward ω N := by
  simp [Finset.sum_range_succ]

@[fun_prop] theorem measurable_lowerTruncVar (α : ℝ) (N : ℕ) :
    Measurable (lowerTruncVar α N) := by
  simp_rw [lowerTruncVar_def]
  exact Finset.measurable_sum _ fun k _ ↦ measurable_const.mul (measurable_zetaBackward k)

theorem tendsto_lowerTruncVar {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (ω : ℕ → Bool) :
    Tendsto (fun N ↦ lowerTruncVar α N ω) atTop (𝓝 (lowerScaledVar α ω)) := by
  simpa [lowerTruncVar_def, lowerTheta_def] using (hasSum_lowerScaledVar hα ω).tendsto_sum_nat

/-- Positive terminal-sign state `u_j^+ = 𝔼[exp(i Y_{α,j}) 1_{ε_j = 1}]`. -/
def cfStatePlus (α : ℝ) (j : ℕ) : ℂ :=
  ∫ ω, Complex.exp (Complex.I * lowerTruncVar α j ω) *
    (if ω j = true then 1 else 0) ∂radSeqLaw

theorem cfStatePlus_def : cfStatePlus = fun α j ↦
    ∫ ω, Complex.exp (Complex.I * lowerTruncVar α j ω) *
      (if ω j = true then 1 else 0) ∂radSeqLaw := by rfl

@[simp] theorem cfStatePlus_apply (α : ℝ) (j : ℕ) : cfStatePlus α j =
    ∫ ω, Complex.exp (Complex.I * lowerTruncVar α j ω) *
      (if ω j = true then 1 else 0) ∂radSeqLaw := by rfl

/-- Negative terminal-sign state `u_j^- = 𝔼[exp(i Y_{α,j}) 1_{ε_j = -1}]`. -/
def cfStateMinus (α : ℝ) (j : ℕ) : ℂ :=
  ∫ ω, Complex.exp (Complex.I * lowerTruncVar α j ω) *
    (if ω j = false then 1 else 0) ∂radSeqLaw

theorem cfStateMinus_def : cfStateMinus = fun α j ↦
    ∫ ω, Complex.exp (Complex.I * lowerTruncVar α j ω) *
      (if ω j = false then 1 else 0) ∂radSeqLaw := by rfl

@[simp] theorem cfStateMinus_apply (α : ℝ) (j : ℕ) : cfStateMinus α j =
    ∫ ω, Complex.exp (Complex.I * lowerTruncVar α j ω) *
      (if ω j = false then 1 else 0) ∂radSeqLaw := by rfl

/-- Sum `s_j = u_j^+ + u_j^- = 𝔼[exp(i Y_{α,j})]`. -/
def cfSum (α : ℝ) (j : ℕ) : ℂ := cfStatePlus α j + cfStateMinus α j

theorem cfSum_def : cfSum = fun α j ↦ cfStatePlus α j + cfStateMinus α j := by rfl

@[simp] theorem cfSum_apply (α : ℝ) (j : ℕ) :
    cfSum α j = cfStatePlus α j + cfStateMinus α j := by rfl

/-- Difference `d_j = u_j^+ - u_j^-`. -/
def cfDiff (α : ℝ) (j : ℕ) : ℂ := cfStatePlus α j - cfStateMinus α j

theorem cfDiff_def : cfDiff = fun α j ↦ cfStatePlus α j - cfStateMinus α j := by rfl

@[simp] theorem cfDiff_apply (α : ℝ) (j : ℕ) :
    cfDiff α j = cfStatePlus α j - cfStateMinus α j := by rfl

/-- Trigonometric recursion coefficient `a(t) = (cos t + cos(2t)) / 2`. -/
def cfCoeffA (t : ℝ) : ℝ := (Real.cos t + Real.cos (2 * t)) / 2

theorem cfCoeffA_def : cfCoeffA = fun t ↦ (Real.cos t + Real.cos (2 * t)) / 2 := by rfl

@[simp] theorem cfCoeffA_apply (t : ℝ) :
    cfCoeffA t = (Real.cos t + Real.cos (2 * t)) / 2 := by rfl

/-- Trigonometric recursion coefficient `b(t) = (sin t + sin(2t)) / 2`. -/
def cfCoeffB (t : ℝ) : ℝ := (Real.sin t + Real.sin (2 * t)) / 2

theorem cfCoeffB_def : cfCoeffB = fun t ↦ (Real.sin t + Real.sin (2 * t)) / 2 := by rfl

@[simp] theorem cfCoeffB_apply (t : ℝ) :
    cfCoeffB t = (Real.sin t + Real.sin (2 * t)) / 2 := by rfl

/-- Trigonometric recursion coefficient `c(t) = (cos t - cos(2t)) / 2`. -/
def cfCoeffC (t : ℝ) : ℝ := (Real.cos t - Real.cos (2 * t)) / 2

theorem cfCoeffC_def : cfCoeffC = fun t ↦ (Real.cos t - Real.cos (2 * t)) / 2 := by rfl

@[simp] theorem cfCoeffC_apply (t : ℝ) :
    cfCoeffC t = (Real.cos t - Real.cos (2 * t)) / 2 := by rfl

/-- Trigonometric recursion coefficient `e(t) = (sin t - sin(2t)) / 2`. -/
def cfCoeffE (t : ℝ) : ℝ := (Real.sin t - Real.sin (2 * t)) / 2

theorem cfCoeffE_def : cfCoeffE = fun t ↦ (Real.sin t - Real.sin (2 * t)) / 2 := by rfl

@[simp] theorem cfCoeffE_apply (t : ℝ) :
    cfCoeffE t = (Real.sin t - Real.sin (2 * t)) / 2 := by rfl

private lemma integrable_cfTerm (α : ℝ) (j : ℕ) (b : Bool) :
    Integrable (fun ω : ℕ → Bool ↦
      Complex.exp (Complex.I * lowerTruncVar α j ω) *
        (if ω j = b then 1 else 0)) radSeqLaw := by
  refine .of_bound (Measurable.aestronglyMeasurable ?_) 1 (ae_of_all _ fun ω ↦ ?_)
  · exact ((Complex.continuous_exp.measurable.comp (measurable_const.mul
      (Complex.continuous_ofReal.measurable.comp (measurable_lowerTruncVar α j)))).mul
      (Measurable.ite (measurableSet_eq_fun (measurable_pi_apply j) measurable_const)
        measurable_const measurable_const))
  · rw [norm_mul, mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I]
    split_ifs <;> simp

theorem cfSum_eq (α : ℝ) (j : ℕ) :
    cfSum α j = ∫ ω, Complex.exp (Complex.I * lowerTruncVar α j ω) ∂radSeqLaw := by
  rw [cfSum_apply, cfStatePlus_apply, cfStateMinus_apply,
    ← integral_add (integrable_cfTerm α j true) (integrable_cfTerm α j false)]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  cases hω : ω j
  · simp only [hω, Bool.false_eq_true, ↓reduceIte, mul_zero, zero_add, mul_one]
  · simp only [hω, ↓reduceIte, mul_one, Bool.true_eq_false, mul_zero, add_zero]

private lemma integral_bool_ind (b : Bool) :
    ∫ ω : ℕ → Bool, (if ω 0 = b then (1 : ℂ) else 0) ∂radSeqLaw = 1 / 2 := by
  have hm : AEStronglyMeasurable (fun x : Bool ↦ if x = b then (1 : ℂ) else 0)
      (radSeqLaw.map fun ω : ℕ → Bool ↦ ω 0) :=
    (measurable_of_countable _).aestronglyMeasurable
  change ∫ ω : ℕ → Bool, (fun x : Bool ↦ if x = b then (1 : ℂ) else 0) (ω 0) ∂radSeqLaw = 1 / 2
  rw [← integral_map (φ := fun ω : ℕ → Bool ↦ ω 0) (measurable_pi_apply 0).aemeasurable hm,
    radSeqLaw_def, Measure.infinitePi_map_eval, integral_rademacherMu]
  cases b <;> norm_num

theorem cfSum_zero (α : ℝ) : cfSum α 0 = 1 := by
  rw [cfSum_apply, cfStatePlus_apply, cfStateMinus_apply]
  simp only [lowerTruncVar_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
  rw [integral_bool_ind true, integral_bool_ind false]; norm_num

theorem cfDiff_zero (α : ℝ) : cfDiff α 0 = 0 := by
  rw [cfDiff_apply, cfStatePlus_apply, cfStateMinus_apply]
  simp only [lowerTruncVar_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
  rw [integral_bool_ind true, integral_bool_ind false]; norm_num

private lemma integral_restrict_Iic_succ (j : ℕ) (f : (Π _ : Finset.Iic (j + 1), Bool) → ℂ) :
    ∫ ω, f ((Finset.Iic (j + 1)).restrict ω) ∂radSeqLaw =
      (1 / 2 : ℂ) *
        (∫ ω, f ((Finset.Iic (j + 1)).restrict (Function.update ω (j + 1) true)) ∂radSeqLaw +
         ∫ ω, f ((Finset.Iic (j + 1)).restrict (Function.update ω (j + 1) false)) ∂radSeqLaw) := by
  let μ₀ : ℕ → Measure Bool := fun _ ↦ rademacherMu
  let μj : Measure (Π _ : Finset.Iic j, Bool) := Measure.pi (fun i ↦ μ₀ i.1)
  let e : (Π _ : Finset.Iic j, Bool) × Bool → (Π _ : Finset.Iic (j + 1), Bool) :=
    fun p ↦ _root_.IicProdIoc (X := fun _ : ℕ ↦ Bool) j (j + 1)
      (p.1, MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ Bool) j p.2)
  have h1 : ∫ ω, f ((Finset.Iic (j + 1)).restrict ω) ∂radSeqLaw =
      ∫ x, f x ∂Measure.pi (fun i : Finset.Iic (j + 1) ↦ μ₀ i.1) := by
    rw [radSeqLaw_def]
    exact integral_restrict_infinitePi μ₀ (measurable_of_countable f).aestronglyMeasurable
  have hp : (μj.prod rademacherMu).map
      (Prod.map id (MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ Bool) j)) =
      μj.prod ((μ₀ (j + 1)).map (MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ Bool) j)) := by
    rw [← Measure.map_prod_map μj rademacherMu measurable_id
      (MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ Bool) j).measurable, Measure.map_id]
  have he_pre : Measurable (Prod.map
      (id : (Π _ : Finset.Iic j, Bool) → (Π _ : Finset.Iic j, Bool))
      (MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ Bool) j)) :=
    measurable_id.prodMap (MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ Bool) j).measurable
  have hmap : Measure.pi (fun i : Finset.Iic (j + 1) ↦ μ₀ i.1) = (μj.prod rademacherMu).map e := by
    rw [← Measure.pi_prod_map_IicProdIoc (μ := μ₀) (a := j) (b := j + 1),
      ← Measure.map_piSingleton μ₀ j, ← hp,
      Measure.map_map (_root_.measurable_IicProdIoc (X := fun _ : ℕ ↦ Bool) (m := j) (n := j + 1))
        he_pre]
    rfl
  have he : Measurable e := _root_.measurable_IicProdIoc.comp
    (measurable_id.prodMap (MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ Bool) j).measurable)
  rw [h1, hmap, integral_map he.aemeasurable (measurable_of_countable f).aestronglyMeasurable,
    integral_prod _ .of_finite]
  simp_rw [integral_rademacherMu]
  have h_smul (y : Π _ : Finset.Iic j, Bool) :
      (2 : ℝ)⁻¹ • (f (e (y, true)) + f (e (y, false))) =
        (1 / 2 : ℂ) * (f (e (y, true)) + f (e (y, false))) := by
    rw [Complex.real_smul]; push_cast; ring
  simp_rw [h_smul]
  rw [integral_const_mul, integral_add (.of_finite) (.of_finite)]
  have hbranch (b : Bool) :
      ∫ y : Π _ : Finset.Iic j, Bool, f (e (y, b)) ∂μj =
        ∫ ω, f ((Finset.Iic (j + 1)).restrict (Function.update ω (j + 1) b)) ∂radSeqLaw := by
    have hpt (ω : ℕ → Bool) :
        e ((Finset.Iic j).restrict ω, b) =
          (Finset.Iic (j + 1)).restrict (Function.update ω (j + 1) b) := by
      funext i
      dsimp only [e, _root_.IicProdIoc, Finset.restrict]
      by_cases hi : i.1 ≤ j
      · have hne : i.1 ≠ j + 1 := by omega
        simp only [hi, ↓reduceDIte, Function.update_of_ne hne]
      · have heq : i.1 = j + 1 := by have := Finset.mem_Iic.mp i.2; omega
        simp only [hi, ↓reduceDIte]
        have hpi : ∀ k (hk : k ∈ Finset.Ioc j (j + 1)),
            MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ Bool) j b ⟨k, hk⟩ = b := by
          intro k hk
          obtain rfl : k = j + 1 := by simp only [Finset.mem_Ioc] at hk; omega
          rfl
        rw [hpi i.1 _, show Function.update ω (j + 1) b i.1 = b by
          rw [heq, Function.update_self]]
    have hback := integral_restrict_infinitePi μ₀ (s := Finset.Iic j)
      (f := fun y : Π _ : Finset.Iic j, Bool ↦ f (e (y, b)))
      (measurable_of_countable _).aestronglyMeasurable
    rw [← radSeqLaw_def] at hback
    rw [← hback]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ by simp_rw [hpt])
  rw [hbranch true, hbranch false]

private def lowerTruncVarFin (α : ℝ) (N : ℕ) (x : Π _ : Finset.Iic N, Bool) : ℝ :=
  ∑ k ∈ Finset.range N, lowerTheta α k *
    (radSign (if h : k ≤ N then x ⟨k, Finset.mem_Iic.mpr h⟩ else false) *
      (3 - radSign (if h : k + 1 ≤ N then x ⟨k + 1, Finset.mem_Iic.mpr h⟩ else false)) / 2)

private lemma lowerTruncVarFin_restrict (α : ℝ) (N : ℕ) (ω : ℕ → Bool) :
    lowerTruncVarFin α N ((Finset.Iic N).restrict ω) = lowerTruncVar α N ω := by
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hlt : k < N := Finset.mem_range.mp hk
  simp [hlt.le, hlt, zetaBackward_def]

private lemma lowerTruncVar_update_succ (α : ℝ) (j : ℕ) (b : Bool) (ω : ℕ → Bool) :
    lowerTruncVar α (j + 1) (Function.update ω (j + 1) b) =
      lowerTruncVar α j ω + lowerTheta α j * (radSign (ω j) * (3 - radSign b) / 2) := by
  rw [lowerTruncVar_succ]
  have hhead : lowerTruncVar α j (Function.update ω (j + 1) b) = lowerTruncVar α j ω := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hlt : k < j := Finset.mem_range.mp hk
    simp only [zetaBackward_def, Function.update_of_ne (show k ≠ j + 1 by omega),
      Function.update_of_ne (show k + 1 ≠ j + 1 by omega)]
  have htail : zetaBackward (Function.update ω (j + 1) b) j =
      radSign (ω j) * (3 - radSign b) / 2 := by
    simp only [zetaBackward_def, Function.update_of_ne (show j ≠ j + 1 by omega),
      Function.update_self]
  rw [hhead, htail]

private lemma cfState_step (α : ℝ) (j : ℕ) (b₀ : Bool) :
    (∫ ω, Complex.exp (Complex.I * lowerTruncVar α (j + 1) ω) *
        (if ω (j + 1) = b₀ then 1 else 0) ∂radSeqLaw) =
      (1 / 2 : ℂ) *
        (Complex.exp (Complex.I * (lowerTheta α j * ((3 - radSign b₀) / 2))) * cfStatePlus α j +
         Complex.exp (-Complex.I * (lowerTheta α j * ((3 - radSign b₀) / 2))) *
           cfStateMinus α j) := by
  let f : (Π _ : Finset.Iic (j + 1), Bool) → ℂ := fun x ↦
    Complex.exp (Complex.I * lowerTruncVarFin α (j + 1) x) *
      (if x ⟨j + 1, Finset.mem_Iic.mpr le_rfl⟩ = b₀ then 1 else 0)
  have hlhs : (fun ω : ℕ → Bool ↦
      Complex.exp (Complex.I * lowerTruncVar α (j + 1) ω) *
        (if ω (j + 1) = b₀ then 1 else 0)) =
      fun ω ↦ f ((Finset.Iic (j + 1)).restrict ω) := funext fun ω ↦ by
    simp [f, lowerTruncVarFin_restrict]
  rw [hlhs, integral_restrict_Iic_succ j f]
  have hbranch (b : Bool) :
      ∫ ω, f ((Finset.Iic (j + 1)).restrict (Function.update ω (j + 1) b)) ∂radSeqLaw =
        if b = b₀ then
          Complex.exp (Complex.I * (lowerTheta α j * ((3 - radSign b₀) / 2))) * cfStatePlus α j +
          Complex.exp (-Complex.I * (lowerTheta α j * ((3 - radSign b₀) / 2))) *
            cfStateMinus α j
        else 0 := by
    by_cases hbb : b = b₀
    · subst hbb
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      have hterm (ω : ℕ → Bool) :
          f ((Finset.Iic (j + 1)).restrict (Function.update ω (j + 1) b)) =
            Complex.exp (Complex.I * (lowerTheta α j * ((3 - radSign b) / 2))) *
              (Complex.exp (Complex.I * lowerTruncVar α j ω) * (if ω j = true then 1 else 0)) +
            Complex.exp (-Complex.I * (lowerTheta α j * ((3 - radSign b) / 2))) *
              (Complex.exp (Complex.I * lowerTruncVar α j ω) *
                (if ω j = false then 1 else 0)) := by
        dsimp only [f, Finset.restrict]
        rw [lowerTruncVarFin_restrict, lowerTruncVar_update_succ]
        simp only [Function.update_self, ↓reduceIte, mul_one]
        cases hω : ω j
        · simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, zero_add, mul_one, radSign_false]
          push_cast
          rw [mul_add, Complex.exp_add,
            mul_comm (Complex.exp (Complex.I * ↑(lowerTruncVar α j ω)))]
          congr 2; ring
        · simp only [↓reduceIte, mul_one, Bool.true_eq_false, mul_zero, add_zero, radSign_true]
          push_cast
          rw [mul_add, Complex.exp_add,
            mul_comm (Complex.exp (Complex.I * ↑(lowerTruncVar α j ω)))]
          congr 2; ring
      simp_rw [hterm]
      rw [integral_add ((integrable_cfTerm α j true).const_mul _)
          ((integrable_cfTerm α j false).const_mul _),
        integral_const_mul, integral_const_mul, ← cfStatePlus_apply, ← cfStateMinus_apply]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hbb]
      have h0 : (fun ω : ℕ → Bool ↦
          f ((Finset.Iic (j + 1)).restrict (Function.update ω (j + 1) b))) = fun _ ↦ 0 :=
        funext fun ω ↦ by
          dsimp only [f, Finset.restrict]
          simp only [Function.update_self, ite_eq_right_iff.mpr fun h ↦ absurd h hbb, mul_zero]
      rw [h0, integral_zero]
  rw [hbranch true, hbranch false]
  cases b₀ <;> simp only [Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte, zero_add, add_zero]

theorem cfStatePlus_succ (α : ℝ) (j : ℕ) :
    cfStatePlus α (j + 1) = (1 / 2 : ℂ) *
      (Complex.exp (Complex.I * lowerTheta α j) * cfStatePlus α j +
       Complex.exp (-Complex.I * lowerTheta α j) * cfStateMinus α j) := by
  have h := cfState_step α j true
  rw [cfStatePlus_apply, h, radSign_true]
  push_cast
  congr 4 <;> ring

theorem cfStateMinus_succ (α : ℝ) (j : ℕ) :
    cfStateMinus α (j + 1) = (1 / 2 : ℂ) *
      (Complex.exp (2 * Complex.I * lowerTheta α j) * cfStatePlus α j +
       Complex.exp (-2 * Complex.I * lowerTheta α j) * cfStateMinus α j) := by
  have h := cfState_step α j false
  rw [cfStateMinus_apply, h, radSign_false]
  push_cast
  congr 4 <;> ring

private lemma cfExp_expand (t : ℝ) :
    Complex.exp (Complex.I * t) = Real.cos t + Complex.I * Real.sin t ∧
    Complex.exp (-Complex.I * t) = Real.cos t - Complex.I * Real.sin t ∧
    Complex.exp (2 * Complex.I * t) = Real.cos (2 * t) + Complex.I * Real.sin (2 * t) ∧
    Complex.exp (-2 * Complex.I * t) = Real.cos (2 * t) - Complex.I * Real.sin (2 * t) := by
  have h (c : ℝ) : Complex.exp ((c : ℂ) * Complex.I) = Real.cos c + Complex.I * Real.sin c := by
    rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mul_comm]; exact h t
  · rw [show -Complex.I * t = ((-t : ℝ) : ℂ) * Complex.I by push_cast; ring, h (-t),
      Real.cos_neg, Real.sin_neg]; push_cast; ring
  · rw [show 2 * Complex.I * t = ((2 * t : ℝ) : ℂ) * Complex.I by push_cast; ring, h (2 * t)]
  · rw [show -2 * Complex.I * t = ((-(2 * t) : ℝ) : ℂ) * Complex.I by push_cast; ring, h (-(2 * t)),
      Real.cos_neg, Real.sin_neg]; push_cast; ring

theorem cfSum_succ (α : ℝ) (j : ℕ) :
    cfSum α (j + 1) =
      (cfCoeffA (lowerTheta α j) : ℂ) * cfSum α j +
      Complex.I * (cfCoeffB (lowerTheta α j) : ℂ) * cfDiff α j := by
  obtain ⟨h1, h2, h3, h4⟩ := cfExp_expand (lowerTheta α j)
  rw [cfSum_apply, cfStatePlus_succ, cfStateMinus_succ, cfSum_apply, cfDiff_apply,
    cfCoeffA_apply, cfCoeffB_apply, h1, h2, h3, h4]
  push_cast; ring

theorem cfDiff_succ (α : ℝ) (j : ℕ) :
    cfDiff α (j + 1) =
      (cfCoeffC (lowerTheta α j) : ℂ) * cfSum α j +
      Complex.I * (cfCoeffE (lowerTheta α j) : ℂ) * cfDiff α j := by
  obtain ⟨h1, h2, h3, h4⟩ := cfExp_expand (lowerTheta α j)
  rw [cfDiff_apply, cfStatePlus_succ, cfStateMinus_succ, cfSum_apply, cfDiff_apply,
    cfCoeffC_apply, cfCoeffE_apply, h1, h2, h3, h4]
  push_cast; ring

end Recursion

/-! ### 2. Trigonometric Taylor Bounds and Coarse Ratio Estimate -/
section TaylorAndCoarse

private lemma abs_sin_sub_self_le {x : ℝ} (hx : |x| ≤ 1) :
    |Real.sin x - x| ≤ |x| ^ 3 * (53 / 300) := by
  have h := Real.sin_bound hx
  have h2 : |x| ^ 2 ≤ 1 := by rw [sq_abs]; exact (sq_le_one_iff_abs_le_one x).mpr hx
  have h5 : |x| ^ 5 ≤ |x| ^ 3 := by
    calc |x| ^ 5 = |x| ^ 3 * |x| ^ 2 := by ring
      _ ≤ |x| ^ 3 * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = |x| ^ 3 := mul_one _
  calc |Real.sin x - x| = |(Real.sin x - (x - x ^ 3 / 6)) - x ^ 3 / 6| := by ring_nf
    _ ≤ |Real.sin x - (x - x ^ 3 / 6)| + |x ^ 3 / 6| := abs_sub _ _
    _ ≤ |x| ^ 5 / 100 + |x| ^ 3 / 6 := by
      gcongr; rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    _ ≤ |x| ^ 3 / 100 + |x| ^ 3 / 6 := by gcongr
    _ = |x| ^ 3 * (53 / 300) := by ring

private lemma abs_cos_avg_sub_le (s : ℝ) (hs : |s| = 1) {t : ℝ} (ht : |t| ≤ 1 / 2) :
    |(Real.cos t + s * Real.cos (2 * t)) / 2 -
      ((1 - t ^ 2 / 2) + s * (1 - (2 * t) ^ 2 / 2)) / 2| ≤ t ^ 4 := by
  have ht1 : |t| ≤ 1 := ht.trans (by norm_num)
  have ht2 : |2 * t| ≤ 1 := by rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num]; linarith
  have h1 := Real.cos_bound ht1; have h2 := Real.cos_bound ht2
  have hp1 : |t| ^ 4 = t ^ 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
  have hp2 : |2 * t| ^ 4 = (2 * t) ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
  rw [hp1] at h1; rw [hp2] at h2
  have hrew : (Real.cos t + s * Real.cos (2 * t)) / 2 -
        ((1 - t ^ 2 / 2) + s * (1 - (2 * t) ^ 2 / 2)) / 2 =
      ((Real.cos t - (1 - t ^ 2 / 2)) + s * (Real.cos (2 * t) - (1 - (2 * t) ^ 2 / 2))) / 2 := by
    ring
  rw [hrew, abs_div, show |(2 : ℝ)| = 2 by norm_num]
  calc |Real.cos t - (1 - t ^ 2 / 2) + s * (Real.cos (2 * t) - (1 - (2 * t) ^ 2 / 2))| / 2
      ≤ (|Real.cos t - (1 - t ^ 2 / 2)| + |s * (Real.cos (2 * t) - (1 - (2 * t) ^ 2 / 2))|) / 2 :=
        by gcongr; exact abs_add_le _ _
    _ = (|Real.cos t - (1 - t ^ 2 / 2)| + |Real.cos (2 * t) - (1 - (2 * t) ^ 2 / 2)|) / 2 := by
        rw [abs_mul, hs, one_mul]
    _ ≤ (t ^ 4 * (5 / 96) + (2 * t) ^ 4 * (5 / 96)) / 2 := by gcongr
    _ = t ^ 4 * (85 / 192) := by ring
    _ ≤ t ^ 4 := by nlinarith [pow_nonneg (sq_nonneg t) 2]

private lemma abs_sin_avg_sub_le (s : ℝ) (hs : |s| = 1) {t : ℝ} (ht : |t| ≤ 1 / 2) :
    |(Real.sin t + s * Real.sin (2 * t)) / 2 - (t + s * (2 * t)) / 2| ≤ |t| ^ 3 := by
  have ht1 : |t| ≤ 1 := ht.trans (by norm_num)
  have ht2 : |2 * t| ≤ 1 := by rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num]; linarith
  have h1 := abs_sin_sub_self_le ht1; have h2 := abs_sin_sub_self_le ht2
  rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num] at h2
  have hrew : (Real.sin t + s * Real.sin (2 * t)) / 2 - (t + s * (2 * t)) / 2 =
      ((Real.sin t - t) + s * (Real.sin (2 * t) - 2 * t)) / 2 := by ring
  rw [hrew, abs_div, show |(2 : ℝ)| = 2 by norm_num]
  calc |Real.sin t - t + s * (Real.sin (2 * t) - 2 * t)| / 2
      ≤ (|Real.sin t - t| + |s * (Real.sin (2 * t) - 2 * t)|) / 2 := by
        gcongr; exact abs_add_le _ _
    _ = (|Real.sin t - t| + |Real.sin (2 * t) - 2 * t|) / 2 := by rw [abs_mul, hs, one_mul]
    _ ≤ (|t| ^ 3 * (53 / 300) + (2 * |t|) ^ 3 * (53 / 300)) / 2 := by gcongr
    _ = |t| ^ 3 * (477 / 600) := by ring
    _ ≤ |t| ^ 3 := by nlinarith [pow_nonneg (abs_nonneg t) 3]

theorem abs_cfCoeffA_sub_le {t : ℝ} (ht : |t| ≤ 1 / 2) :
    |cfCoeffA t - (1 - 5 / 4 * t ^ 2)| ≤ t ^ 4 := by
  have h := abs_cos_avg_sub_le 1 (by norm_num) ht
  rw [cfCoeffA_apply]; convert h using 2; ring

theorem abs_cfCoeffC_sub_le {t : ℝ} (ht : |t| ≤ 1 / 2) :
    |cfCoeffC t - 3 / 4 * t ^ 2| ≤ t ^ 4 := by
  have h := abs_cos_avg_sub_le (-1) (by norm_num) ht
  rw [cfCoeffC_apply]; convert h using 2; ring

theorem abs_cfCoeffB_sub_le {t : ℝ} (ht : |t| ≤ 1 / 2) :
    |cfCoeffB t - 3 / 2 * t| ≤ |t| ^ 3 := by
  have h := abs_sin_avg_sub_le 1 (by norm_num) ht
  rw [cfCoeffB_apply]; convert h using 2; ring

theorem abs_cfCoeffE_sub_le {t : ℝ} (ht : |t| ≤ 1 / 2) :
    |cfCoeffE t - -(1 / 2) * t| ≤ |t| ^ 3 := by
  have h := abs_sin_avg_sub_le (-1) (by norm_num) ht
  rw [cfCoeffE_apply]; convert h using 2; ring

private lemma abs_cfCoeffA_sub_one_le {t : ℝ} (ht : |t| ≤ 1 / 2) :
    |cfCoeffA t - 1| ≤ 2 * t ^ 2 := by
  have h := abs_cfCoeffA_sub_le ht
  have hsq : t ^ 2 ≤ 1 / 4 := by nlinarith [abs_le.mp ht]
  have h4 : t ^ 4 ≤ 1 / 4 * t ^ 2 := by nlinarith [sq_nonneg t]
  calc |cfCoeffA t - 1| = |(cfCoeffA t - (1 - 5 / 4 * t ^ 2)) - 5 / 4 * t ^ 2| := by ring_nf
    _ ≤ |cfCoeffA t - (1 - 5 / 4 * t ^ 2)| + |5 / 4 * t ^ 2| := abs_sub _ _
    _ = |cfCoeffA t - (1 - 5 / 4 * t ^ 2)| + 5 / 4 * t ^ 2 := by
      rw [show |5 / 4 * t ^ 2| = 5 / 4 * t ^ 2 from abs_of_nonneg (by positivity)]
    _ ≤ t ^ 4 + 5 / 4 * t ^ 2 := add_le_add h le_rfl
    _ ≤ 2 * t ^ 2 := by linarith [sq_nonneg t]

private lemma abs_cfCoeffB_le {t : ℝ} (ht : |t| ≤ 1 / 2) : |cfCoeffB t| ≤ 2 * |t| := by
  have h := abs_cfCoeffB_sub_le ht
  have h2 : |t| ^ 2 ≤ 1 / 4 := by rw [sq_abs]; nlinarith [abs_le.mp ht]
  have h3 : |t| ^ 3 ≤ 1 / 4 * |t| := by
    calc |t| ^ 3 = |t| * |t| ^ 2 := by ring
      _ ≤ |t| * (1 / 4) := mul_le_mul_of_nonneg_left h2 (abs_nonneg t)
      _ = 1 / 4 * |t| := by ring
  calc |cfCoeffB t| = |(cfCoeffB t - 3 / 2 * t) + 3 / 2 * t| := by ring_nf
    _ ≤ |cfCoeffB t - 3 / 2 * t| + |3 / 2 * t| := abs_add_le _ _
    _ = |cfCoeffB t - 3 / 2 * t| + 3 / 2 * |t| := by
      rw [abs_mul, show |(3 / 2 : ℝ)| = 3 / 2 by norm_num]
    _ ≤ |t| ^ 3 + 3 / 2 * |t| := add_le_add h le_rfl
    _ ≤ 2 * |t| := by linarith [abs_nonneg t]

private lemma abs_cfCoeffC_le {t : ℝ} (ht : |t| ≤ 1 / 2) : |cfCoeffC t| ≤ t ^ 2 := by
  have h := abs_cfCoeffC_sub_le ht
  have hsq : t ^ 2 ≤ 1 / 4 := by nlinarith [abs_le.mp ht]
  have h4 : t ^ 4 ≤ 1 / 4 * t ^ 2 := by nlinarith [sq_nonneg t]
  calc |cfCoeffC t| = |(cfCoeffC t - 3 / 4 * t ^ 2) + 3 / 4 * t ^ 2| := by ring_nf
    _ ≤ |cfCoeffC t - 3 / 4 * t ^ 2| + |3 / 4 * t ^ 2| := abs_add_le _ _
    _ = |cfCoeffC t - 3 / 4 * t ^ 2| + 3 / 4 * t ^ 2 := by
      rw [show |3 / 4 * t ^ 2| = 3 / 4 * t ^ 2 from abs_of_nonneg (by positivity)]
    _ ≤ t ^ 4 + 3 / 4 * t ^ 2 := add_le_add h le_rfl
    _ ≤ t ^ 2 := by linarith

private lemma abs_cfCoeffE_le {t : ℝ} (ht : |t| ≤ 1 / 2) : |cfCoeffE t| ≤ |t| := by
  have h := abs_cfCoeffE_sub_le ht
  have h2 : |t| ^ 2 ≤ 1 / 4 := by rw [sq_abs]; nlinarith [abs_le.mp ht]
  have h3 : |t| ^ 3 ≤ 1 / 4 * |t| := by
    calc |t| ^ 3 = |t| * |t| ^ 2 := by ring
      _ ≤ |t| * (1 / 4) := mul_le_mul_of_nonneg_left h2 (abs_nonneg t)
      _ = 1 / 4 * |t| := by ring
  calc |cfCoeffE t| = |(cfCoeffE t - -(1 / 2) * t) + -(1 / 2) * t| := by ring_nf
    _ ≤ |cfCoeffE t - -(1 / 2) * t| + |-(1 / 2) * t| := abs_add_le _ _
    _ = |cfCoeffE t - -(1 / 2) * t| + 1 / 2 * |t| := by
      rw [abs_mul, abs_neg, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]
    _ ≤ |t| ^ 3 + 1 / 2 * |t| := add_le_add h le_rfl
    _ ≤ |t| := by linarith [abs_nonneg t]

/-- Normalized terminal-state imbalance `χ_j = d_j / s_j`. -/
def cfRatio (α : ℝ) (j : ℕ) : ℂ := cfDiff α j / cfSum α j

theorem cfRatio_def : cfRatio = fun α j ↦ cfDiff α j / cfSum α j := by rfl

@[simp] theorem cfRatio_apply (α : ℝ) (j : ℕ) : cfRatio α j = cfDiff α j / cfSum α j := by rfl

theorem cfRatio_zero (α : ℝ) : cfRatio α 0 = 0 := by
  rw [cfRatio_apply, cfDiff_zero, zero_div]

private lemma lowerTheta_bounds {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) (1 / 4096)) (j : ℕ) :
    0 ≤ lowerTheta α j ∧ lowerTheta α j ≤ 1 / 64 ∧ |lowerTheta α j| ≤ 1 / 2 := by
  have h0 : 0 ≤ lowerTheta α j := lowerTheta_nonneg (by linarith [hα.2] : α ≤ 1) j
  have hsqrt : Real.sqrt α ≤ 1 / 64 := by
    rw [show (1 / 64 : ℝ) = Real.sqrt (1 / 4096) by
      rw [show (1 / 4096 : ℝ) = (1 / 64) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hα.2
  have hle : lowerTheta α j ≤ 1 / 64 :=
    (lowerTheta_le_sqrt hα.1.le (by linarith [hα.2]) j).trans hsqrt
  exact ⟨h0, hle, (abs_of_nonneg h0).trans_le (hle.trans (by norm_num))⟩

private lemma cfCoarseStep {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) (1 / 4096)) (j : ℕ)
    (hs : cfSum α j ≠ 0) (hprev : ‖cfRatio α j‖ ≤ 48 * lowerTheta α j ^ 2) :
    1 / 2 ≤ ‖(cfCoeffA (lowerTheta α j) : ℂ) +
        Complex.I * cfCoeffB (lowerTheta α j) * cfRatio α j‖ ∧
      cfSum α (j + 1) ≠ 0 ∧ ‖cfRatio α (j + 1)‖ ≤ 12 * lowerTheta α j ^ 2 := by
  obtain ⟨ht0, htle, hthalf⟩ := lowerTheta_bounds hα j
  set t : ℝ := lowerTheta α j
  have ht2 : t ^ 2 ≤ 1 / 4096 := by nlinarith
  have ha := abs_cfCoeffA_sub_one_le hthalf
  have hb : |cfCoeffB t| ≤ 2 * t := by
    simpa only [abs_of_nonneg ht0] using abs_cfCoeffB_le hthalf
  have hc := abs_cfCoeffC_le hthalf
  have he : |cfCoeffE t| ≤ t := by
    simpa only [abs_of_nonneg ht0] using abs_cfCoeffE_le hthalf
  set den : ℂ := (cfCoeffA t : ℂ) + Complex.I * cfCoeffB t * cfRatio α j
  set num : ℂ := (cfCoeffC t : ℂ) + Complex.I * cfCoeffE t * cfRatio α j
  have hden_sub : ‖den - 1‖ ≤ 2 * t ^ 2 + (2 * t) * (48 * t ^ 2) := by
    rw [show den - 1 = ((cfCoeffA t - 1 : ℝ) : ℂ) + Complex.I * cfCoeffB t * cfRatio α j by
      dsimp only [den]; push_cast; ring]
    calc _ ≤ ‖((cfCoeffA t - 1 : ℝ) : ℂ)‖ + ‖Complex.I * cfCoeffB t * cfRatio α j‖ :=
          norm_add_le _ _
      _ = |cfCoeffA t - 1| + |cfCoeffB t| * ‖cfRatio α j‖ := by
          simp only [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, one_mul]
      _ ≤ 2 * t ^ 2 + (2 * t) * (48 * t ^ 2) := by gcongr
  have hden_ge : 1 / 2 ≤ ‖den‖ := by
    have := norm_sub_norm_le (1 : ℂ) den
    rw [norm_one, norm_sub_rev] at this
    have : 2 * t ^ 2 + 2 * t * (48 * t ^ 2) ≤ 1 / 2 := by nlinarith
    linarith
  have hnum_le : ‖num‖ ≤ 2 * t ^ 2 := by
    calc ‖num‖ ≤ ‖(cfCoeffC t : ℂ)‖ + ‖Complex.I * cfCoeffE t * cfRatio α j‖ := norm_add_le _ _
      _ = |cfCoeffC t| + |cfCoeffE t| * ‖cfRatio α j‖ := by
          simp only [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, one_mul]
      _ ≤ t ^ 2 + t * (48 * t ^ 2) := by gcongr
      _ ≤ 2 * t ^ 2 := by nlinarith
  have hs_succ : cfSum α (j + 1) = cfSum α j * den := by
    rw [cfSum_succ]; dsimp only [den, t]; rw [cfRatio_apply]; field_simp [hs]
  have hd_succ : cfDiff α (j + 1) = cfSum α j * num := by
    rw [cfDiff_succ]; dsimp only [num, t]; rw [cfRatio_apply]; field_simp [hs]
  have hs_ne : cfSum α (j + 1) ≠ 0 := by
    rw [hs_succ]; exact mul_ne_zero hs fun h0 ↦ by rw [h0, norm_zero] at hden_ge; linarith
  have hchi_norm : ‖cfRatio α (j + 1)‖ ≤ 12 * t ^ 2 := by
    rw [cfRatio_apply, hd_succ, hs_succ, mul_div_mul_left _ _ hs, norm_div]
    calc ‖num‖ / ‖den‖ ≤ (2 * t ^ 2) / (1 / 2) :=
          div_le_div₀ (by positivity) hnum_le (by norm_num) hden_ge
      _ ≤ 12 * t ^ 2 := by nlinarith
  exact ⟨hden_ge, hs_ne, hchi_norm⟩

private lemma cfSum_ne_zero_and_coarse {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) (1 / 4096)) (j : ℕ) :
    cfSum α j ≠ 0 ∧ (1 ≤ j → ‖cfRatio α j‖ ≤ 12 * lowerTheta α (j - 1) ^ 2) := by
  induction j with
  | zero => exact ⟨by rw [cfSum_zero]; exact one_ne_zero, fun h ↦ by omega⟩
  | succ k ih =>
    have hprev : ‖cfRatio α k‖ ≤ 48 * lowerTheta α k ^ 2 := by
      rcases k with _ | m
      · rw [cfRatio_zero, norm_zero]; positivity
      · have h1 := ih.2 (by omega)
        have hpred := lowerTheta_pred_le hα.1.le (by linarith [hα.2]) (by omega : 1 ≤ m + 1)
        have hm0 := lowerTheta_nonneg (by linarith [hα.2] : α ≤ 1) m
        rw [Nat.add_sub_cancel] at h1 hpred
        calc ‖cfRatio α (m + 1)‖ ≤ 12 * lowerTheta α m ^ 2 := h1
          _ ≤ 12 * (2 * lowerTheta α (m + 1)) ^ 2 := by gcongr
          _ = 48 * lowerTheta α (m + 1) ^ 2 := by ring
    obtain ⟨_, hs_ne, hchi⟩ := cfCoarseStep hα k ih.1 hprev
    exact ⟨hs_ne, fun _ ↦ hchi⟩

theorem cfSum_ne_zero {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) (1 / 4096)) (j : ℕ) :
    cfSum α j ≠ 0 := (cfSum_ne_zero_and_coarse hα j).1

theorem norm_cfRatio_coarse_le {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) (1 / 4096)) (j : ℕ) :
    ‖cfRatio α (j + 1)‖ ≤ 12 * lowerTheta α j ^ 2 :=
  (cfSum_ne_zero_and_coarse hα (j + 1)).2 (by omega)

private lemma cfRatio_prev_coarse {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) (1 / 4096)) (j : ℕ) :
    ‖cfRatio α j‖ ≤ 48 * lowerTheta α j ^ 2 := by
  rcases j with _ | m
  · rw [cfRatio_zero, norm_zero]; positivity
  · have h1 := norm_cfRatio_coarse_le hα m
    have hpred := lowerTheta_pred_le hα.1.le (by linarith [hα.2]) (by omega : 1 ≤ m + 1)
    have hm0 := lowerTheta_nonneg (by linarith [hα.2] : α ≤ 1) m
    rw [Nat.add_sub_cancel] at hpred
    calc ‖cfRatio α (m + 1)‖ ≤ 12 * lowerTheta α m ^ 2 := h1
      _ ≤ 12 * (2 * lowerTheta α (m + 1)) ^ 2 := by gcongr
      _ = 48 * lowerTheta α (m + 1) ^ 2 := by ring

theorem one_half_le_norm_cfStepDenom {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) (1 / 4096)) (j : ℕ) :
    1 / 2 ≤ ‖(cfCoeffA (lowerTheta α j) : ℂ) +
      Complex.I * cfCoeffB (lowerTheta α j) * cfRatio α j‖ :=
  (cfCoarseStep hα j (cfSum_ne_zero hα j) (cfRatio_prev_coarse hα j)).1

end TaylorAndCoarse

/-! ### 3. Sharpened Ratio, Factor, and Logarithm Series -/
section SharpRatioAndLog

private lemma cfStep_re_im (a b : ℝ) (z : ℂ) :
    ((a : ℂ) + Complex.I * (b : ℂ) * z).re = a - b * z.im ∧
      ((a : ℂ) + Complex.I * (b : ℂ) * z).im = b * z.re := by
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  constructor <;> ring

private lemma abs_cfCoeffA_le_two {t : ℝ} (ht : |t| ≤ 1 / 2) : |cfCoeffA t| ≤ 2 := by
  have hsq : t ^ 2 ≤ 1 / 4 := by nlinarith [abs_le.mp ht]
  have h2 := (abs_sub_abs_le_abs_sub (cfCoeffA t) 1).trans (abs_cfCoeffA_sub_one_le ht)
  rw [abs_one] at h2; linarith

private lemma cfRatio_succ_eq_div {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) (1 / 4096)) (j : ℕ) :
    cfRatio α (j + 1) =
      ((cfCoeffC (lowerTheta α j) : ℂ) + Complex.I * cfCoeffE (lowerTheta α j) * cfRatio α j) /
      ((cfCoeffA (lowerTheta α j) : ℂ) + Complex.I * cfCoeffB (lowerTheta α j) * cfRatio α j) := by
  have hs := cfSum_ne_zero hα j
  rw [cfRatio_apply, cfDiff_succ, cfSum_succ, cfRatio_apply]
  field_simp [hs]

theorem abs_im_cfRatio_le {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) (1 / 4096)) {j : ℕ} (hj : 1 ≤ j) :
    |(cfRatio α j).im| ≤ 600 * lowerTheta α (j - 1) ^ 3 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [add_comm 1 m, Nat.add_sub_cancel]
  rcases m with _ | k
  · rw [cfRatio_succ_eq_div hα 0, cfRatio_zero]
    simp only [mul_zero, add_zero, ← Complex.ofReal_div, Complex.ofReal_im, abs_zero]
    have ht0 := lowerTheta_nonneg (by linarith [hα.2] : α ≤ 1) 0; positivity
  · set m := k + 1; set t := lowerTheta α m
    obtain ⟨ht0, htle, hthalf⟩ := lowerTheta_bounds hα m
    have hc_le := cfRatio_prev_coarse hα m
    have hx_le : |(cfRatio α m).re| ≤ 48 * t ^ 2 := (Complex.abs_re_le_norm _).trans hc_le
    have hy_le : |(cfRatio α m).im| ≤ 48 * t ^ 2 := (Complex.abs_im_le_norm _).trans hc_le
    have ha := abs_cfCoeffA_le_two hthalf
    have hb : |cfCoeffB t| ≤ 2 * t := by
      simpa only [abs_of_nonneg ht0] using abs_cfCoeffB_le hthalf
    have hc := abs_cfCoeffC_le hthalf
    have he : |cfCoeffE t| ≤ t := by
      simpa only [abs_of_nonneg ht0] using abs_cfCoeffE_le hthalf
    set num : ℂ := (cfCoeffC t : ℂ) + Complex.I * cfCoeffE t * cfRatio α m
    set den : ℂ := (cfCoeffA t : ℂ) + Complex.I * cfCoeffB t * cfRatio α m
    have hns : 1 / 4 ≤ Complex.normSq den := by
      rw [Complex.normSq_eq_norm_sq]; nlinarith [one_half_le_norm_cfStepDenom hα m]
    have hnum_re := (cfStep_re_im (cfCoeffC t) (cfCoeffE t) (cfRatio α m)).1
    have hnum_im := (cfStep_re_im (cfCoeffC t) (cfCoeffE t) (cfRatio α m)).2
    have hden_re := (cfStep_re_im (cfCoeffA t) (cfCoeffB t) (cfRatio α m)).1
    have hden_im := (cfStep_re_im (cfCoeffA t) (cfCoeffB t) (cfRatio α m)).2
    change num.re = _ at hnum_re; change num.im = _ at hnum_im
    change den.re = _ at hden_re; change den.im = _ at hden_im
    have h1 : |num.im| ≤ 48 * t ^ 3 := by
      rw [hnum_im, abs_mul]
      calc _ ≤ t * (48 * t ^ 2) := by gcongr
        _ = _ := by ring
    have h2 : |den.re| ≤ 3 := by
      rw [hden_re]
      calc _ ≤ |cfCoeffA t| + |cfCoeffB t * (cfRatio α m).im| := abs_sub _ _
        _ = |cfCoeffA t| + |cfCoeffB t| * |(cfRatio α m).im| := by rw [abs_mul]
        _ ≤ 2 + (2 * t) * (48 * t ^ 2) := by gcongr
        _ ≤ 3 := by nlinarith
    have h3 : |num.re| ≤ 2 * t ^ 2 := by
      rw [hnum_re]
      calc _ ≤ |cfCoeffC t| + |cfCoeffE t * (cfRatio α m).im| := abs_sub _ _
        _ = |cfCoeffC t| + |cfCoeffE t| * |(cfRatio α m).im| := by rw [abs_mul]
        _ ≤ t ^ 2 + t * (48 * t ^ 2) := by gcongr
        _ ≤ 2 * t ^ 2 := by nlinarith
    have h4 : |den.im| ≤ 96 * t ^ 3 := by
      rw [hden_im, abs_mul]
      calc _ ≤ (2 * t) * (48 * t ^ 2) := by gcongr
        _ = _ := by ring
    have htop : |num.im * den.re - num.re * den.im| ≤ 150 * t ^ 3 := by
      calc _ ≤ |num.im * den.re| + |num.re * den.im| := abs_sub _ _
        _ = |num.im| * |den.re| + |num.re| * |den.im| := by rw [abs_mul, abs_mul]
        _ ≤ (48 * t ^ 3) * 3 + (2 * t ^ 2) * (96 * t ^ 3) := by gcongr
        _ = 144 * t ^ 3 + 192 * t ^ 5 := by ring
        _ ≤ 150 * t ^ 3 := by nlinarith [show t ^ 2 ≤ 1 / 4096 by nlinarith, pow_nonneg ht0 3]
    rw [cfRatio_succ_eq_div hα m]
    change |(num / den).im| ≤ 600 * t ^ 3
    rw [Complex.div_im, ← sub_div, abs_div, abs_of_pos (by linarith : 0 < Complex.normSq den)]
    calc _ ≤ (150 * t ^ 3) / (1 / 4) := div_le_div₀ (by positivity) htop (by norm_num) hns
      _ = 600 * t ^ 3 := by ring

theorem abs_re_cfRatio_sub_le {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) (1 / 4096)) {j : ℕ} (hj : 1 ≤ j) :
    |(cfRatio α j).re - (3 / 4) * lowerTheta α (j - 1) ^ 2| ≤
      60000 * lowerTheta α (j - 1) ^ 4 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [add_comm 1 m, Nat.add_sub_cancel]
  rcases m with _ | k
  · set t := lowerTheta α 0
    obtain ⟨ht0, htle, hthalf⟩ := lowerTheta_bounds hα 0
    have ha1 := abs_cfCoeffA_sub_one_le hthalf
    have hca : (1 / 2 : ℝ) ≤ cfCoeffA t := by
      have ht2 : t ^ 2 ≤ 1 / 4096 := by nlinarith
      linarith [(abs_sub_le_iff.mp ha1).2]
    rw [cfRatio_succ_eq_div hα 0, cfRatio_zero]
    simp only [mul_zero, add_zero, ← Complex.ofReal_div, Complex.ofReal_re]
    rw [show cfCoeffC t / cfCoeffA t - 3 / 4 * t ^ 2 =
        ((cfCoeffC t - 3 / 4 * t ^ 2) + 3 / 4 * t ^ 2 * (1 - cfCoeffA t)) / cfCoeffA t by
        field_simp [show cfCoeffA t ≠ 0 by linarith]; ring,
      abs_div, abs_of_pos (by linarith : 0 < cfCoeffA t)]
    have hnum : |cfCoeffC t - 3 / 4 * t ^ 2 + 3 / 4 * t ^ 2 * (1 - cfCoeffA t)| ≤
        5 / 2 * t ^ 4 := by
      calc _ ≤ |cfCoeffC t - 3 / 4 * t ^ 2| + |3 / 4 * t ^ 2 * (1 - cfCoeffA t)| :=
            abs_add_le _ _
        _ = |cfCoeffC t - 3 / 4 * t ^ 2| + 3 / 4 * t ^ 2 * |1 - cfCoeffA t| := by
            rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 3 / 4 * t ^ 2)]
        _ ≤ t ^ 4 + (3 / 4 * t ^ 2) * (2 * t ^ 2) := by
            gcongr
            · exact abs_cfCoeffC_sub_le hthalf
            · rw [abs_sub_comm]; exact ha1
        _ = 5 / 2 * t ^ 4 := by ring
    calc _ ≤ (5 / 2 * t ^ 4) / (1 / 2) := div_le_div₀ (by positivity) hnum (by norm_num) hca
      _ ≤ 60000 * t ^ 4 := by nlinarith [pow_nonneg (sq_nonneg t) 2]
  · set m := k + 1; set t := lowerTheta α m
    obtain ⟨ht0, htle, hthalf⟩ := lowerTheta_bounds hα m
    have ht2 : t ^ 2 ≤ 1 / 4096 := by nlinarith only [ht0, htle]
    have hc_le := cfRatio_prev_coarse hα m
    have hx_le : |(cfRatio α m).re| ≤ 48 * t ^ 2 := (Complex.abs_re_le_norm _).trans hc_le
    have hy_le : |(cfRatio α m).im| ≤ 48 * t ^ 2 := (Complex.abs_im_le_norm _).trans hc_le
    have hy_sharp : |(cfRatio α m).im| ≤ 4800 * t ^ 3 := by
      have h1 := abs_im_cfRatio_le hα (by omega : 1 ≤ m)
      have hpred := lowerTheta_pred_le hα.1.le (by linarith [hα.2]) (by omega : 1 ≤ m)
      have hm0 := lowerTheta_nonneg (by linarith [hα.2] : α ≤ 1) (m - 1)
      calc _ ≤ 600 * lowerTheta α (m - 1) ^ 3 := h1
        _ ≤ 600 * (2 * t) ^ 3 := by gcongr
        _ = 4800 * t ^ 3 := by ring
    have ha := abs_cfCoeffA_le_two hthalf
    have ha1 : |1 - cfCoeffA t| ≤ 2 * t ^ 2 := by
      rw [abs_sub_comm]; exact abs_cfCoeffA_sub_one_le hthalf
    have hb : |cfCoeffB t| ≤ 2 * t := by
      simpa only [abs_of_nonneg ht0] using abs_cfCoeffB_le hthalf
    have he : |cfCoeffE t| ≤ t := by
      simpa only [abs_of_nonneg ht0] using abs_cfCoeffE_le hthalf
    set num : ℂ := (cfCoeffC t : ℂ) + Complex.I * cfCoeffE t * cfRatio α m
    set den : ℂ := (cfCoeffA t : ℂ) + Complex.I * cfCoeffB t * cfRatio α m
    set δ : ℂ := num - ((3 / 4 * t ^ 2 : ℝ) : ℂ) * den
    have hden_ge := one_half_le_norm_cfStepDenom hα m
    have hden_ne : den ≠ 0 := by
      intro h0; change 1 / 2 ≤ ‖den‖ at hden_ge; rw [h0, norm_zero] at hden_ge; linarith
    have hns : 1 / 4 ≤ Complex.normSq den := by
      rw [Complex.normSq_eq_norm_sq]; nlinarith only [hden_ge]
    have hnum_re := (cfStep_re_im (cfCoeffC t) (cfCoeffE t) (cfRatio α m)).1
    have hnum_im := (cfStep_re_im (cfCoeffC t) (cfCoeffE t) (cfRatio α m)).2
    have hden_re := (cfStep_re_im (cfCoeffA t) (cfCoeffB t) (cfRatio α m)).1
    have hden_im := (cfStep_re_im (cfCoeffA t) (cfCoeffB t) (cfRatio α m)).2
    change num.re = _ at hnum_re; change num.im = _ at hnum_im
    change den.re = _ at hden_re; change den.im = _ at hden_im
    have hden_re_le : |den.re| ≤ 3 := by
      rw [hden_re]
      calc _ ≤ |cfCoeffA t| + |cfCoeffB t * (cfRatio α m).im| := abs_sub _ _
        _ = |cfCoeffA t| + |cfCoeffB t| * |(cfRatio α m).im| := by rw [abs_mul]
        _ ≤ 2 + (2 * t) * (48 * t ^ 2) := by gcongr
        _ ≤ 3 := by nlinarith only [ht0, htle, ht2]
    have hden_im_le : |den.im| ≤ 96 * t ^ 3 := by
      rw [hden_im, abs_mul]
      calc _ ≤ (2 * t) * (48 * t ^ 2) := by gcongr
        _ = _ := by ring
    have hδ_re : δ.re = (cfCoeffC t - 3 / 4 * t ^ 2) + 3 / 4 * t ^ 2 * (1 - cfCoeffA t) -
        cfCoeffE t * (cfRatio α m).im + 3 / 4 * t ^ 2 * (cfCoeffB t * (cfRatio α m).im) := by
      dsimp only [δ]
      rw [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        hnum_re, hden_re]; ring
    have hδ_re_le : |δ.re| ≤ 4805 * t ^ 4 := by
      rw [hδ_re]
      have h1 : |cfCoeffC t - 3 / 4 * t ^ 2 + 3 / 4 * t ^ 2 * (1 - cfCoeffA t)| ≤
          5 / 2 * t ^ 4 := by
        calc _ ≤ |cfCoeffC t - 3 / 4 * t ^ 2| + |3 / 4 * t ^ 2 * (1 - cfCoeffA t)| :=
              abs_add_le _ _
          _ = |cfCoeffC t - 3 / 4 * t ^ 2| + 3 / 4 * t ^ 2 * |1 - cfCoeffA t| := by
              rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 3 / 4 * t ^ 2)]
          _ ≤ t ^ 4 + (3 / 4 * t ^ 2) * (2 * t ^ 2) := by
              gcongr; exact abs_cfCoeffC_sub_le hthalf
          _ = 5 / 2 * t ^ 4 := by ring
      have h2 : |cfCoeffE t * (cfRatio α m).im| ≤ 4800 * t ^ 4 := by
        rw [abs_mul]
        calc _ ≤ t * (4800 * t ^ 3) := by gcongr
          _ = _ := by ring
      have h3 : |3 / 4 * t ^ 2 * (cfCoeffB t * (cfRatio α m).im)| ≤ 2 * t ^ 4 := by
        rw [abs_mul, abs_mul (cfCoeffB t), abs_of_nonneg (by positivity : 0 ≤ 3 / 4 * t ^ 2)]
        calc _ ≤ 3 / 4 * t ^ 2 * ((2 * t) * (48 * t ^ 2)) := by gcongr
          _ = 72 * t ^ 5 := by ring
          _ ≤ 2 * t ^ 4 := by nlinarith only [ht0, htle, pow_nonneg ht0 4]
      calc _ ≤ (|cfCoeffC t - 3 / 4 * t ^ 2 + 3 / 4 * t ^ 2 * (1 - cfCoeffA t)| +
              |cfCoeffE t * (cfRatio α m).im|) +
            |3 / 4 * t ^ 2 * (cfCoeffB t * (cfRatio α m).im)| :=
            (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
        _ ≤ (5 / 2 * t ^ 4 + 4800 * t ^ 4) + 2 * t ^ 4 := by gcongr
        _ ≤ 4805 * t ^ 4 := by linarith [pow_nonneg ht0 4]
    have hδ_im : δ.im = (cfCoeffE t - 3 / 4 * t ^ 2 * cfCoeffB t) * (cfRatio α m).re := by
      dsimp only [δ]
      rw [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        hnum_im, hden_im]; ring
    have hδ_im_le : |δ.im| ≤ 49 * t ^ 3 := by
      rw [hδ_im, abs_mul]
      have hfac : |cfCoeffE t - 3 / 4 * t ^ 2 * cfCoeffB t| ≤ (1 + 3 / 2 * t ^ 2) * t := by
        calc _ ≤ |cfCoeffE t| + |3 / 4 * t ^ 2 * cfCoeffB t| := abs_sub _ _
          _ = |cfCoeffE t| + 3 / 4 * t ^ 2 * |cfCoeffB t| := by
              rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 3 / 4 * t ^ 2)]
          _ ≤ t + (3 / 4 * t ^ 2) * (2 * t) := by gcongr
          _ = (1 + 3 / 2 * t ^ 2) * t := by ring
      calc _ ≤ ((1 + 3 / 2 * t ^ 2) * t) * (48 * t ^ 2) := by gcongr
        _ = (48 + 72 * t ^ 2) * t ^ 3 := by ring
        _ ≤ 49 * t ^ 3 := mul_le_mul_of_nonneg_right (by linarith [ht2]) (pow_nonneg ht0 3)
    have hrew : cfRatio α (m + 1) - ((3 / 4 * t ^ 2 : ℝ) : ℂ) = δ / den := by
      rw [cfRatio_succ_eq_div hα m]
      change num / den - ((3 / 4 * t ^ 2 : ℝ) : ℂ) = δ / den
      dsimp only [δ]; field_simp [hden_ne]
    have hre_eq : (cfRatio α (m + 1)).re - 3 / 4 * t ^ 2 = (δ / den).re := by
      rw [← hrew, Complex.sub_re, Complex.ofReal_re]
    rw [hre_eq, Complex.div_re, ← add_div, abs_div,
      abs_of_pos (by linarith : 0 < Complex.normSq den)]
    have htop : |δ.re * den.re + δ.im * den.im| ≤ 15000 * t ^ 4 := by
      calc _ ≤ |δ.re * den.re| + |δ.im * den.im| := abs_add_le _ _
        _ = |δ.re| * |den.re| + |δ.im| * |den.im| := by rw [abs_mul, abs_mul]
        _ ≤ (4805 * t ^ 4) * 3 + (49 * t ^ 3) * (96 * t ^ 3) := by gcongr
        _ = (14415 + 4704 * t ^ 2) * t ^ 4 := by ring
        _ ≤ 15000 * t ^ 4 :=
          mul_le_mul_of_nonneg_right (by linarith [ht2]) (pow_nonneg ht0 4)
    calc _ ≤ (15000 * t ^ 4) / (1 / 4) := div_le_div₀ (by positivity) htop (by norm_num) hns
      _ = 60000 * t ^ 4 := by ring

/-- One-step characteristic-function factor `g_j = s_{j+1} / s_j`. -/
def cfFactor (α : ℝ) (j : ℕ) : ℂ := cfSum α (j + 1) / cfSum α j

theorem cfFactor_def : cfFactor = fun α j ↦ cfSum α (j + 1) / cfSum α j := by rfl

@[simp] theorem cfFactor_apply (α : ℝ) (j : ℕ) :
    cfFactor α j = cfSum α (j + 1) / cfSum α j := by rfl

theorem norm_cfFactor_sub_le {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) (1 / 4096)) (j : ℕ) :
    ‖cfFactor α j - (1 - (5 / 4 : ℂ) * (lowerTheta α j : ℂ) ^ 2 + Complex.I *
        (if 1 ≤ j then (9 / 8 : ℂ) * lowerTheta α j * lowerTheta α (j - 1) ^ 2 else 0))‖ ≤
      40000 * lowerTheta α j ^ 4 := by
  have hs := cfSum_ne_zero hα j
  have hfac : cfFactor α j =
      (cfCoeffA (lowerTheta α j) : ℂ) + Complex.I * cfCoeffB (lowerTheta α j) * cfRatio α j := by
    rw [cfFactor_apply, cfSum_succ, cfRatio_apply]; field_simp [hs]
  obtain ⟨ht0, htle, hthalf⟩ := lowerTheta_bounds hα j
  set t := lowerTheta α j
  rw [hfac]
  rcases j with _ | m
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), mul_zero, add_zero, cfRatio_zero,
      mul_zero, add_zero, show (cfCoeffA t : ℂ) - (1 - (5 / 4 : ℂ) * (t : ℂ) ^ 2) =
        ((cfCoeffA t - (1 - 5 / 4 * t ^ 2) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs]
    calc _ ≤ t ^ 4 := abs_cfCoeffA_sub_le hthalf
      _ ≤ 40000 * t ^ 4 := by nlinarith [pow_nonneg (sq_nonneg t) 2]
  · set j := m + 1
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h]
    have hb_sub := abs_cfCoeffB_sub_le hthalf
    rw [abs_of_nonneg ht0] at hb_sub
    have hb : |cfCoeffB t| ≤ 2 * t := by
      simpa only [abs_of_nonneg ht0] using abs_cfCoeffB_le hthalf
    have hpred := lowerTheta_pred_le hα.1.le (by linarith [hα.2]) (by omega : 1 ≤ j)
    have hprev0 := lowerTheta_nonneg (by linarith [hα.2] : α ≤ 1) (j - 1)
    have hx_le : |(cfRatio α j).re| ≤ 48 * t ^ 2 :=
      (Complex.abs_re_le_norm _).trans (cfRatio_prev_coarse hα j)
    have hy_le : |(cfRatio α j).im| ≤ 4800 * t ^ 3 := by
      calc _ ≤ 600 * lowerTheta α (j - 1) ^ 3 := abs_im_cfRatio_le hα (by omega : 1 ≤ j)
        _ ≤ 600 * (2 * t) ^ 3 := by gcongr
        _ = 4800 * t ^ 3 := by ring
    have hx_sharp : |(cfRatio α j).re - 3 / 4 * lowerTheta α (j - 1) ^ 2| ≤ 960000 * t ^ 4 := by
      calc _ ≤ 60000 * lowerTheta α (j - 1) ^ 4 := abs_re_cfRatio_sub_le hα (by omega : 1 ≤ j)
        _ ≤ 60000 * (2 * t) ^ 4 := by gcongr
        _ = 960000 * t ^ 4 := by ring
    rw [show (1 - (5 / 4 : ℂ) * (t : ℂ) ^ 2 +
          Complex.I * ((9 / 8 : ℂ) * (t : ℂ) * (lowerTheta α (j - 1) : ℂ) ^ 2)) =
        ((1 - 5 / 4 * t ^ 2 : ℝ) : ℂ) +
          Complex.I * ((9 / 8 * t * lowerTheta α (j - 1) ^ 2 : ℝ) : ℂ) by push_cast; ring]
    set err : ℂ := ((cfCoeffA t : ℂ) + Complex.I * cfCoeffB t * cfRatio α j) -
      (((1 - 5 / 4 * t ^ 2 : ℝ) : ℂ) +
        Complex.I * ((9 / 8 * t * lowerTheta α (j - 1) ^ 2 : ℝ) : ℂ))
    have h1 := cfStep_re_im (cfCoeffA t) (cfCoeffB t) (cfRatio α j)
    have h2 := cfStep_re_im (1 - 5 / 4 * t ^ 2) (9 / 8 * t * lowerTheta α (j - 1) ^ 2) 1
    simp only [mul_one] at h2
    have hre : err.re = (cfCoeffA t - (1 - 5 / 4 * t ^ 2)) - cfCoeffB t * (cfRatio α j).im := by
      dsimp only [err]; rw [Complex.sub_re, h1.1, h2.1, Complex.one_im, mul_zero, sub_zero]; ring
    have him : err.im = (cfCoeffB t - 3 / 2 * t) * (cfRatio α j).re +
        (3 / 2 * t) * ((cfRatio α j).re - 3 / 4 * lowerTheta α (j - 1) ^ 2) := by
      dsimp only [err]; rw [Complex.sub_im, h1.2, h2.2, Complex.one_re, mul_one]; ring
    have hre_le : |err.re| ≤ 9601 * t ^ 4 := by
      rw [hre]
      calc _ ≤ |cfCoeffA t - (1 - 5 / 4 * t ^ 2)| + |cfCoeffB t * (cfRatio α j).im| :=
            abs_sub _ _
        _ = |cfCoeffA t - (1 - 5 / 4 * t ^ 2)| + |cfCoeffB t| * |(cfRatio α j).im| := by
            rw [abs_mul]
        _ ≤ t ^ 4 + (2 * t) * (4800 * t ^ 3) := by gcongr; exact abs_cfCoeffA_sub_le hthalf
        _ = 9601 * t ^ 4 := by ring
    have him_le : |err.im| ≤ 22501 * t ^ 4 := by
      rw [him]
      calc _ ≤ |cfCoeffB t - 3 / 2 * t| * |(cfRatio α j).re| +
            |(3 / 2 * t) * ((cfRatio α j).re - 3 / 4 * lowerTheta α (j - 1) ^ 2)| := by
            rw [← abs_mul]; exact abs_add_le _ _
        _ = |cfCoeffB t - 3 / 2 * t| * |(cfRatio α j).re| +
            (3 / 2 * t) * |(cfRatio α j).re - 3 / 4 * lowerTheta α (j - 1) ^ 2| := by
            rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 3 / 2 * t)]
        _ ≤ t ^ 3 * (48 * t ^ 2) + (3 / 2 * t) * (960000 * t ^ 4) := by gcongr
        _ = (48 * t + 1440000 * t) * t ^ 4 := by ring
        _ ≤ 22501 * t ^ 4 := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg ht0 4)
    calc ‖err‖ ≤ |err.re| + |err.im| := Complex.norm_le_abs_re_add_abs_im err
      _ ≤ 9601 * t ^ 4 + 22501 * t ^ 4 := add_le_add hre_le him_le
      _ ≤ 40000 * t ^ 4 := by nlinarith [pow_nonneg (sq_nonneg t) 2]

theorem norm_cfFactor_sub_one_le {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) (1 / 4096)) (j : ℕ) :
    ‖cfFactor α j - 1‖ ≤ 12 * lowerTheta α j ^ 2 ∧ ‖cfFactor α j - 1‖ ≤ 1 / 2 := by
  obtain ⟨ht0, htle, _⟩ := lowerTheta_bounds hα j
  set t := lowerTheta α j
  have ht2 : t ^ 2 ≤ 1 / 4096 := by nlinarith
  set main : ℂ := -(5 / 4 : ℂ) * (t : ℂ) ^ 2 + Complex.I *
    (if 1 ≤ j then (9 / 8 : ℂ) * (t : ℂ) * (lowerTheta α (j - 1) : ℂ) ^ 2 else 0)
  have hmain_le : ‖main‖ ≤ (5 / 4 + 9 / 2 * t) * t ^ 2 := by
    calc ‖main‖ ≤ ‖-(5 / 4 : ℂ) * (t : ℂ) ^ 2‖ + ‖Complex.I *
            (if 1 ≤ j then (9 / 8 : ℂ) * (t : ℂ) * (lowerTheta α (j - 1) : ℂ) ^ 2 else 0)‖ :=
          norm_add_le _ _
      _ ≤ 5 / 4 * t ^ 2 + 9 / 2 * t ^ 3 := by
        rw [norm_mul, norm_neg, show ‖(5 / 4 : ℂ)‖ = 5 / 4 by norm_num, norm_pow,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0]
        gcongr
        rw [norm_mul, Complex.norm_I, one_mul]
        split_ifs with hj
        · have hpred := lowerTheta_pred_le hα.1.le (by linarith [hα.2]) hj
          have hprev0 := lowerTheta_nonneg (by linarith [hα.2] : α ≤ 1) (j - 1)
          rw [norm_mul, norm_mul, show ‖(9 / 8 : ℂ)‖ = 9 / 8 by norm_num,
            Complex.norm_real, norm_pow, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_eq_abs, abs_of_nonneg ht0, abs_of_nonneg hprev0]
          calc _ ≤ 9 / 8 * t * (2 * t) ^ 2 := by gcongr
            _ = _ := by ring
        · rw [norm_zero]; positivity
      _ = (5 / 4 + 9 / 2 * t) * t ^ 2 := by ring
  have hbound : ‖cfFactor α j - 1‖ ≤ 12 * t ^ 2 := by
    calc ‖cfFactor α j - 1‖ ≤ ‖cfFactor α j - (1 + main)‖ + ‖main‖ := by
          rw [show cfFactor α j - 1 = (cfFactor α j - (1 + main)) + main by ring]
          exact norm_add_le _ _
      _ ≤ 40000 * t ^ 4 + (5 / 4 + 9 / 2 * t) * t ^ 2 := by
        refine add_le_add ?_ hmain_le
        simpa only [show 1 + main = 1 - (5 / 4 : ℂ) * (t : ℂ) ^ 2 + Complex.I *
          (if 1 ≤ j then (9 / 8 : ℂ) * (t : ℂ) * (lowerTheta α (j - 1) : ℂ) ^ 2 else 0) by
            dsimp only [main]; ring] using norm_cfFactor_sub_le hα j
      _ ≤ 12 * t ^ 2 := by
        have : 40000 * t ^ 2 + 5 / 4 + 9 / 2 * t ≤ 12 := by nlinarith
        nlinarith [sq_nonneg t]
  exact ⟨hbound, hbound.trans (by nlinarith)⟩

private lemma lowerTheta_pow_eq {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (k : ℕ) :
    (fun j : ℕ ↦ lowerTheta α j ^ (2 * k)) = fun j ↦ α ^ k * ((1 - α) ^ (2 * k)) ^ j :=
  funext fun j ↦ by
    have hsq : Real.sqrt α ^ (2 * k) = α ^ k := by
      rw [pow_mul, Real.sq_sqrt hα.1.le]
    rw [lowerTheta_apply, mul_pow, hsq, ← pow_mul, ← pow_mul, mul_comm j (2 * k)]

private lemma summable_lowerTheta_sq {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Summable fun j : ℕ ↦ lowerTheta α j ^ 2 := by
  have hr0 : 0 ≤ (1 - α) ^ 2 := sq_nonneg (1 - α)
  have hr1 : (1 - α) ^ 2 < 1 := by nlinarith [hα.1, hα.2]
  simpa only [pow_one, mul_one, lowerTheta_pow_eq hα 1] using
    (summable_geometric_of_lt_one hr0 hr1).mul_left α

private lemma tsum_lowerTheta_sq {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ∑' j : ℕ, lowerTheta α j ^ 2 = 1 / (2 - α) := by
  have hr0 : 0 ≤ (1 - α) ^ 2 := sq_nonneg (1 - α)
  have hr1 : (1 - α) ^ 2 < 1 := by nlinarith [hα.1, hα.2]
  rw [show (fun j : ℕ ↦ lowerTheta α j ^ 2) = fun j ↦ α * ((1 - α) ^ 2) ^ j by
      simpa only [mul_one, pow_one] using lowerTheta_pow_eq hα 1,
    tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1,
    show 1 - (1 - α) ^ 2 = α * (2 - α) by ring]
  field_simp [hα.1.ne', show (2 - α : ℝ) ≠ 0 by linarith [hα.2]]

private lemma summable_lowerTheta_mixed {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Summable fun j : ℕ ↦
      if 1 ≤ j then lowerTheta α j * lowerTheta α (j - 1) ^ 2 else 0 := by
  have hr0 : 0 ≤ 1 - α := sub_nonneg.mpr hα.2.le
  have hr1 : 1 - α < 1 := sub_lt_self 1 hα.1
  have h3 : Summable fun k : ℕ ↦ (Real.sqrt α ^ 3 * (1 - α)) * ((1 - α) ^ 3) ^ k :=
    (summable_geometric_of_lt_one (pow_nonneg hr0 3) (pow_lt_one₀ hr0 hr1 (by norm_num))).mul_left _
  rw [← summable_nat_add_iff 1]
  refine h3.congr fun k ↦ ?_
  rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h, Nat.add_sub_cancel, lowerTheta_apply,
    lowerTheta_apply, ← pow_mul, show (1 - α) ^ (3 * k) = (1 - α) ^ k * (1 - α) ^ (2 * k) by
      rw [← pow_add]; congr 1; omega]
  rw [pow_succ']
  ring

private lemma tsum_lowerTheta_mixed {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    (∑' j : ℕ, if 1 ≤ j then lowerTheta α j * lowerTheta α (j - 1) ^ 2 else 0) =
      α ^ (3 / 2 : ℝ) * (1 - α) / (1 - (1 - α) ^ 3) := by
  have hr0 : 0 ≤ 1 - α := sub_nonneg.mpr hα.2.le
  have hr1 : 1 - α < 1 := sub_lt_self 1 hα.1
  have hs := summable_lowerTheta_mixed hα
  rw [hs.tsum_eq_zero_add, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), zero_add]
  simp_rw [Nat.add_sub_cancel]
  have hfun : (fun k : ℕ ↦ if 1 ≤ k + 1 then lowerTheta α (k + 1) * lowerTheta α k ^ 2 else 0) =
      fun k ↦ (α ^ (3 / 2 : ℝ) * (1 - α)) * ((1 - α) ^ 3) ^ k := funext fun k ↦ by
    have hsqrt3 : Real.sqrt α ^ 3 = α ^ (3 / 2 : ℝ) := by
      simpa using (Real.rpow_div_two_eq_sqrt (3 : ℝ) hα.1.le).symm
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h, lowerTheta_apply, lowerTheta_apply,
      ← hsqrt3, ← pow_mul, pow_succ', show (1 - α) ^ (3 * k) =
        (1 - α) ^ k * ((1 - α) ^ k) ^ 2 by rw [← pow_mul, ← pow_add]; congr 1; omega]
    ring
  rw [hfun, tsum_mul_left, tsum_geometric_of_lt_one (pow_nonneg hr0 3)
    (pow_lt_one₀ hr0 hr1 (by norm_num)), ← div_eq_mul_inv]

private lemma summable_lowerTheta_pow4 {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Summable fun j : ℕ ↦ lowerTheta α j ^ 4 := by
  have hr0 : 0 ≤ (1 - α) ^ 4 := pow_nonneg (sub_nonneg.mpr hα.2.le) 4
  have hr1 : (1 - α) ^ 4 < 1 :=
    pow_lt_one₀ (sub_nonneg.mpr hα.2.le) (sub_lt_self 1 hα.1) (by norm_num)
  simpa only [lowerTheta_pow_eq hα 2] using (summable_geometric_of_lt_one hr0 hr1).mul_left (α ^ 2)

private lemma tsum_lowerTheta_pow4_le {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ∑' j : ℕ, lowerTheta α j ^ 4 ≤ α := by
  have hr0 : 0 ≤ 1 - α := sub_nonneg.mpr hα.2.le
  have hr1 : 1 - α < 1 := sub_lt_self 1 hα.1
  rw [show (fun j : ℕ ↦ lowerTheta α j ^ 4) = fun j ↦ α ^ 2 * ((1 - α) ^ 4) ^ j by
      simpa only using lowerTheta_pow_eq hα 2,
    tsum_mul_left, tsum_geometric_of_lt_one (pow_nonneg hr0 4)
      (pow_lt_one₀ hr0 hr1 (by norm_num))]
  have hle : (1 - α) ^ 4 ≤ 1 - α := by
    simpa only [pow_one] using pow_le_pow_of_le_one hr0 hr1.le (m := 1) (n := 4) (by norm_num)
  have hden : α ≤ 1 - (1 - α) ^ 4 := by linarith
  calc α ^ 2 * (1 - (1 - α) ^ 4)⁻¹ = α ^ 2 / (1 - (1 - α) ^ 4) := by ring
    _ ≤ α ^ 2 / α := div_le_div₀ (sq_nonneg α) (le_refl (α ^ 2)) hα.1 hden
    _ = α := by field_simp [hα.1.ne']

theorem tendsto_cfSum {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun N ↦ cfSum α N) atTop
      (𝓝 (∫ ω, Complex.exp (Complex.I * lowerScaledVar α ω) ∂radSeqLaw)) := by
  have hrew : (fun N ↦ cfSum α N) =
      fun N ↦ ∫ ω, Complex.exp (Complex.I * lowerTruncVar α N ω) ∂radSeqLaw :=
    funext (cfSum_eq α)
  rw [hrew]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) (fun N ↦ ?_)
    (integrable_const (1 : ℝ)) (fun N ↦ ae_of_all _ fun ω ↦ ?_) (ae_of_all _ fun ω ↦ ?_)
  · exact (Complex.continuous_exp.measurable.comp (measurable_const.mul
      (Complex.continuous_ofReal.measurable.comp (measurable_lowerTruncVar α N))))
      |>.aestronglyMeasurable
  · rw [mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I]
  · refine Complex.continuous_exp.continuousAt.tendsto.comp ?_
    exact tendsto_const_nhds.mul
      (Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_lowerTruncVar hα ω))

theorem exp_tsum_log_cfFactor {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) (1 / 4096)) :
    Summable (fun j : ℕ ↦ Complex.log (cfFactor α j)) ∧
      Complex.exp (∑' j : ℕ, Complex.log (cfFactor α j)) =
        ∫ ω, Complex.exp (Complex.I * lowerScaledVar α ω) ∂radSeqLaw := by
  have hα' : α ∈ Set.Ioo (0 : ℝ) 1 := ⟨hα.1, hα.2.trans_lt (by norm_num)⟩
  have hsum : Summable (fun j : ℕ ↦ Complex.log (cfFactor α j)) := by
    refine .of_norm_bounded ((summable_lowerTheta_sq hα').mul_left 18) fun j ↦ ?_
    obtain ⟨h12, hhalf⟩ := norm_cfFactor_sub_one_le hα j
    have hlog := Complex.norm_log_one_add_half_le_self hhalf
    rw [add_sub_cancel] at hlog
    calc ‖Complex.log (cfFactor α j)‖ ≤ 3 / 2 * ‖cfFactor α j - 1‖ := hlog
      _ ≤ 3 / 2 * (12 * lowerTheta α j ^ 2) := by gcongr
      _ = 18 * lowerTheta α j ^ 2 := by ring
  have hprod (N : ℕ) :
      Complex.exp (∑ j ∈ Finset.range N, Complex.log (cfFactor α j)) = cfSum α N := by
    rw [Complex.exp_sum]
    induction N with
    | zero => simp only [Finset.prod_range_zero, cfSum_zero]
    | succ k ih =>
      rw [Finset.prod_range_succ, ih]
      have hne : cfFactor α k ≠ 0 := fun h0 ↦ by
        have := (norm_cfFactor_sub_one_le hα k).2
        rw [h0, zero_sub, norm_neg, norm_one] at this; linarith
      rw [Complex.exp_log hne, cfFactor_apply, mul_div_cancel₀ _ (cfSum_ne_zero hα k)]
  have ht1 : Tendsto (fun N ↦ Complex.exp (∑ j ∈ Finset.range N, Complex.log (cfFactor α j)))
      atTop (𝓝 (Complex.exp (∑' j : ℕ, Complex.log (cfFactor α j)))) :=
    Complex.continuous_exp.continuousAt.tendsto.comp hsum.hasSum.tendsto_sum_nat
  have ht2 : Tendsto (fun N ↦ Complex.exp (∑ j ∈ Finset.range N, Complex.log (cfFactor α j)))
      atTop (𝓝 (∫ ω, Complex.exp (Complex.I * lowerScaledVar α ω) ∂radSeqLaw)) := by
    simp_rw [hprod]; exact tendsto_cfSum hα'
  exact ⟨hsum, tendsto_nhds_unique ht1 ht2⟩

/-- Near-identity logarithm expansion of `𝔼[exp(i Y_α)]` with `O(α)` remainder. -/
theorem lem_lower_cf_recursion :
    ∃ α₁ > 0, ∃ C > 0, ∀ α ∈ Set.Ioc (0 : ℝ) α₁, ∃ L_α : ℂ,
      Complex.exp L_α = (∫ ω, Complex.exp (Complex.I * lowerScaledVar α ω) ∂radSeqLaw) ∧
      ‖L_α - (-(1 / 2 : ℂ) * ∫ ω, lowerScaledVar α ω ^ 2 ∂radSeqLaw -
        (Complex.I / 6) * ∫ ω, lowerScaledVar α ω ^ 3 ∂radSeqLaw)‖ ≤ C * α := by
  refine ⟨1 / 4096, by norm_num, 40144, by norm_num, fun α hα ↦ ?_⟩
  have hα' : α ∈ Set.Ioo (0 : ℝ) 1 := ⟨hα.1, hα.2.trans_lt (by norm_num)⟩
  obtain ⟨hlog_sum, hexp⟩ := exp_tsum_log_cfFactor hα
  refine ⟨∑' j : ℕ, Complex.log (cfFactor α j), hexp, ?_⟩
  let m₁ : ℕ → ℂ := fun j ↦ -(5 / 4 : ℂ) * (lowerTheta α j : ℂ) ^ 2
  let m₂ : ℕ → ℂ := fun j ↦
    Complex.I * (if 1 ≤ j then (9 / 8 : ℂ) * lowerTheta α j * lowerTheta α (j - 1) ^ 2 else 0)
  have hm₁_sum : Summable m₁ :=
    ((Complex.ofRealCLM.summable (summable_lowerTheta_sq hα')).mul_left
      (-(5 / 4 : ℂ))).congr fun j ↦ by simp only [m₁, Complex.ofRealCLM_apply]; push_cast; rfl
  have hm₂_sum : Summable m₂ := by
    refine ((Complex.ofRealCLM.summable (summable_lowerTheta_mixed hα')).mul_left
      (Complex.I * (9 / 8 : ℂ))).congr fun j ↦ ?_
    dsimp only [m₂]; rw [Complex.ofRealCLM_apply]; split_ifs <;> push_cast <;> ring
  have hm₁_val : ∑' j : ℕ, m₁ j = -(1 / 2 : ℂ) * (∫ ω, lowerScaledVar α ω ^ 2 ∂radSeqLaw : ℝ) := by
    rw [integral_sq_lowerScaledVar hα']
    have hts := tsum_lowerTheta_sq hα'
    have hc := Complex.ofRealCLM.map_tsum (summable_lowerTheta_sq hα')
    simp_rw [m₁]
    rw [tsum_mul_left, show (fun j : ℕ ↦ (lowerTheta α j : ℂ) ^ 2) =
        fun j ↦ Complex.ofRealCLM (lowerTheta α j ^ 2) by
          funext j; rw [Complex.ofRealCLM_apply]; push_cast; rfl,
      ← hc, hts, Complex.ofRealCLM_apply]
    push_cast
    have h2 : (2 - (α : ℂ)) ≠ 0 := by exact_mod_cast show (2 - α : ℝ) ≠ 0 by linarith [hα'.2]
    field_simp [h2]; ring
  have hm₂_val : ∑' j : ℕ, m₂ j =
      -((Complex.I / 6) * (∫ ω, lowerScaledVar α ω ^ 3 ∂radSeqLaw : ℝ)) := by
    rw [integral_cube_lowerScaledVar hα']
    have hts := tsum_lowerTheta_mixed hα'
    have hc := Complex.ofRealCLM.map_tsum (summable_lowerTheta_mixed hα')
    have hrew : (∑' j : ℕ, m₂ j) = Complex.I * (9 / 8 : ℂ) *
        ∑' j : ℕ, Complex.ofRealCLM
          (if 1 ≤ j then lowerTheta α j * lowerTheta α (j - 1) ^ 2 else 0) := by
      rw [← tsum_mul_left]; refine tsum_congr fun j ↦ ?_
      dsimp only [m₂]; rw [Complex.ofRealCLM_apply]; split_ifs <;> push_cast <;> ring
    rw [hrew, ← hc, hts, Complex.ofRealCLM_apply]; push_cast
    have h3 : (1 - (1 - (α : ℂ)) ^ 3) ≠ 0 := by
      exact_mod_cast show 1 - (1 - α) ^ 3 ≠ 0 from
        sub_ne_zero.mpr (pow_lt_one₀ (sub_nonneg.mpr hα'.2.le) (sub_lt_self 1 hα'.1)
          (by norm_num)).ne'
    field_simp [h3]; ring
  have hdiff : (∑' j : ℕ, Complex.log (cfFactor α j)) -
      (-(1 / 2 : ℂ) * (∫ ω, lowerScaledVar α ω ^ 2 ∂radSeqLaw : ℝ) -
        (Complex.I / 6) * (∫ ω, lowerScaledVar α ω ^ 3 ∂radSeqLaw : ℝ)) =
      ∑' j : ℕ, (Complex.log (cfFactor α j) - (m₁ j + m₂ j)) := by
    nth_rw 2 [sub_eq_add_neg]
    rw [← hm₁_val, ← hm₂_val, ← hm₁_sum.tsum_add hm₂_sum,
      ← hlog_sum.tsum_sub (hm₁_sum.add hm₂_sum)]
  have hterm_le (j : ℕ) :
      ‖Complex.log (cfFactor α j) - (m₁ j + m₂ j)‖ ≤ 40144 * lowerTheta α j ^ 4 := by
    obtain ⟨h12, hhalf⟩ := norm_cfFactor_sub_one_le hα j
    have hlog := Complex.norm_log_one_add_sub_self_le (z := cfFactor α j - 1)
      (lt_of_le_of_lt hhalf (by norm_num))
    rw [add_sub_cancel] at hlog
    have hinv_pos : 0 ≤ (1 - ‖cfFactor α j - 1‖)⁻¹ := inv_nonneg.mpr (by linarith [hhalf])
    have hinv : (1 - ‖cfFactor α j - 1‖)⁻¹ ≤ 2 := by
      rw [inv_le_iff_one_le_mul₀ (by linarith [hhalf])]; linarith [hhalf]
    have hlog' : ‖Complex.log (cfFactor α j) - (cfFactor α j - 1)‖ ≤ 144 * lowerTheta α j ^ 4 :=
      hlog.trans (by
        calc ‖cfFactor α j - 1‖ ^ 2 * (1 - ‖cfFactor α j - 1‖)⁻¹ / 2
            ≤ (12 * lowerTheta α j ^ 2) ^ 2 * 2 / 2 := by gcongr
          _ = 144 * lowerTheta α j ^ 4 := by ring)
    have hrew : (cfFactor α j - 1) - (m₁ j + m₂ j) =
        cfFactor α j - (1 - (5 / 4 : ℂ) * (lowerTheta α j : ℂ) ^ 2 + Complex.I *
          (if 1 ≤ j then (9 / 8 : ℂ) * lowerTheta α j * lowerTheta α (j - 1) ^ 2 else 0)) := by
      simp only [m₁, m₂]; ring
    calc ‖Complex.log (cfFactor α j) - (m₁ j + m₂ j)‖
        = ‖(Complex.log (cfFactor α j) - (cfFactor α j - 1)) +
            ((cfFactor α j - 1) - (m₁ j + m₂ j))‖ := by ring_nf
      _ ≤ ‖Complex.log (cfFactor α j) - (cfFactor α j - 1)‖ +
            ‖(cfFactor α j - 1) - (m₁ j + m₂ j)‖ := norm_add_le _ _
      _ ≤ 144 * lowerTheta α j ^ 4 + 40000 * lowerTheta α j ^ 4 := by
          rw [hrew]; exact add_le_add hlog' (norm_cfFactor_sub_le hα j)
      _ = 40144 * lowerTheta α j ^ 4 := by ring
  have hsum_err : Summable (fun j : ℕ ↦ Complex.log (cfFactor α j) - (m₁ j + m₂ j)) :=
    hlog_sum.sub (hm₁_sum.add hm₂_sum)
  rw [hdiff]
  calc ‖∑' j : ℕ, (Complex.log (cfFactor α j) - (m₁ j + m₂ j))‖
      ≤ ∑' j : ℕ, ‖Complex.log (cfFactor α j) - (m₁ j + m₂ j)‖ :=
        norm_tsum_le_tsum_norm hsum_err.norm
    _ ≤ ∑' j : ℕ, 40144 * lowerTheta α j ^ 4 :=
        hsum_err.norm.tsum_le_tsum hterm_le ((summable_lowerTheta_pow4 hα').mul_left 40144)
    _ = 40144 * ∑' j : ℕ, lowerTheta α j ^ 4 := tsum_mul_left
    _ ≤ 40144 * α := mul_le_mul_of_nonneg_left (tsum_lowerTheta_pow4_le hα') (by positivity)

end SharpRatioAndLog

/-! ### 4. Sine Expectation Expansion -/
section SineExpansion

/-- Asymptotic expansion `𝔼[sin(Y_α)] = (3 / 8) exp(-5 / 8) √α + O(α)` as `α ↓ 0`. -/
theorem integral_sin_lowerScaledVar_sub_le :
    ∃ α₁ > 0, ∃ C > 0, ∀ α ∈ Set.Ioc (0 : ℝ) α₁,
      |(∫ ω, Real.sin (lowerScaledVar α ω) ∂radSeqLaw) -
        (3 / 8 : ℝ) * Real.exp (-(5 / 8 : ℝ)) * Real.sqrt α| ≤ C * α := by
  obtain ⟨α₀, hα₀, C₀, hC₀, hcf⟩ := lem_lower_cf_recursion
  let α₁ : ℝ := min α₀ (min (1 / 16) (1 / (4 * (C₀ + 2) + 1) ^ 2))
  refine ⟨α₁, by positivity, C₀ + 2 + (C₀ + 3) ^ 2, by positivity, fun α hα ↦ ?_⟩
  have hα_16 : α ≤ 1 / 16 := hα.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hα_bd : α ≤ 1 / (4 * (C₀ + 2) + 1) ^ 2 :=
    hα.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hα_oo : α ∈ Set.Ioo (0 : ℝ) 1 := ⟨hα.1, hα_16.trans_lt (by norm_num)⟩
  obtain ⟨L_α, hexp, hL_err⟩ := hcf α ⟨hα.1, hα.2.trans (min_le_left _ _)⟩
  have hvar : |-(1 / 2 : ℝ) * (∫ ω, lowerScaledVar α ω ^ 2 ∂radSeqLaw) - (-(5 / 8 : ℝ))| ≤ α := by
    have h2a : (0 : ℝ) < 2 - α := by linarith
    rw [integral_sq_lowerScaledVar hα_oo,
      show -(1 / 2 : ℝ) * (5 / (2 * (2 - α))) - (-(5 / 8 : ℝ)) =
        -(5 / (8 * (2 - α)) * α) by field_simp [h2a.ne']; ring,
      abs_neg, abs_of_nonneg (mul_nonneg (div_nonneg (by norm_num) (by linarith)) hα.1.le)]
    have hle : 5 / (8 * (2 - α)) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    nlinarith [hα.1]
  have hcube : |-(1 / 6 : ℝ) * (∫ ω, lowerScaledVar α ω ^ 3 ∂radSeqLaw) -
      (3 / 8 : ℝ) * Real.sqrt α| ≤ α := by
    rw [integral_cube_lowerScaledVar hα_oo]
    have hden_ge : (3 / 2 : ℝ) ≤ 3 - 3 * α + α ^ 2 := by nlinarith [sq_nonneg α]
    have hden_ne : (3 - 3 * α + α ^ 2 : ℝ) ≠ 0 := by linarith
    have hsqrt : α ^ (3 / 2 : ℝ) = α * Real.sqrt α := by
      have : Real.sqrt α ^ 3 = α ^ (3 / 2 : ℝ) := by
        simpa using (Real.rpow_div_two_eq_sqrt (3 : ℝ) hα.1.le).symm
      rw [← this, show Real.sqrt α ^ 3 = Real.sqrt α ^ 2 * Real.sqrt α by ring,
        Real.sq_sqrt hα.1.le]
    rw [show 1 - (1 - α) ^ 3 = α * (3 - 3 * α + α ^ 2) by ring, hsqrt]
    have heq : -(1 / 6 : ℝ) * (-(27 / 4 : ℝ) * (α * Real.sqrt α) * (1 - α) /
          (α * (3 - 3 * α + α ^ 2))) - (3 / 8 : ℝ) * Real.sqrt α =
        -(3 / 8 * Real.sqrt α * α ^ 2 / (3 - 3 * α + α ^ 2)) := by
      apply mul_right_cancel₀ (mul_ne_zero hα.1.ne' hden_ne)
      have hL : -(1 / 6 : ℝ) * (-(27 / 4 : ℝ) * (α * Real.sqrt α) * (1 - α) /
            (α * (3 - 3 * α + α ^ 2))) * (α * (3 - 3 * α + α ^ 2)) =
          9 / 8 * (α * Real.sqrt α) * (1 - α) := by
        rw [mul_assoc (-(1 / 6 : ℝ)), div_mul_cancel₀ _ (mul_ne_zero hα.1.ne' hden_ne)]; ring
      have hR : -(3 / 8 * Real.sqrt α * α ^ 2 / (3 - 3 * α + α ^ 2)) *
            (α * (3 - 3 * α + α ^ 2)) =
          -(3 / 8 * Real.sqrt α * α ^ 3) := by
        rw [neg_mul, mul_comm α (3 - 3 * α + α ^ 2), ← mul_assoc, div_mul_cancel₀ _ hden_ne]; ring
      rw [sub_mul, hL, hR]; ring
    rw [heq, abs_neg, abs_div, abs_of_pos (by linarith : 0 < 3 - 3 * α + α ^ 2),
      abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg α)) (sq_nonneg α))]
    have hnum : 3 / 8 * Real.sqrt α * α ^ 2 ≤ α := by
      have hsq : Real.sqrt α ≤ 1 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
      nlinarith [Real.sqrt_nonneg α, hα.1]
    calc _ ≤ α / (3 / 2) := div_le_div₀ hα.1.le hnum (by norm_num) hden_ge
      _ ≤ α := by linarith [hα.1]
  set w : ℂ := L_α - (-(5 / 8 : ℂ))
  have hw_sub : ‖w - (3 * Complex.I / 8 : ℂ) * Real.sqrt α‖ ≤ (C₀ + 2) * α := by
    set M : ℂ := -(1 / 2 : ℂ) * (∫ ω, lowerScaledVar α ω ^ 2 ∂radSeqLaw : ℝ) -
      (Complex.I / 6) * (∫ ω, lowerScaledVar α ω ^ 3 ∂radSeqLaw : ℝ)
    have hM : ‖M - (-(5 / 8 : ℂ) + (3 * Complex.I / 8 : ℂ) * Real.sqrt α)‖ ≤ 2 * α := by
      let r₁ : ℝ := -(1 / 2 : ℝ) * ∫ ω, lowerScaledVar α ω ^ 2 ∂radSeqLaw - (-(5 / 8 : ℝ))
      let r₂ : ℝ := -(1 / 6 : ℝ) * ∫ ω, lowerScaledVar α ω ^ 3 ∂radSeqLaw -
        (3 / 8 : ℝ) * Real.sqrt α
      rw [show M - (-(5 / 8 : ℂ) + (3 * Complex.I / 8 : ℂ) * Real.sqrt α) =
          (r₁ : ℂ) + Complex.I * (r₂ : ℂ) by dsimp only [M, r₁, r₂]; push_cast; ring]
      calc _ ≤ ‖(r₁ : ℂ)‖ + ‖Complex.I * (r₂ : ℂ)‖ := norm_add_le _ _
        _ = |r₁| + |r₂| := by
          rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, one_mul,
            Complex.norm_real, Real.norm_eq_abs]
        _ ≤ α + α := add_le_add hvar hcube
        _ = 2 * α := by ring
    calc ‖w - (3 * Complex.I / 8 : ℂ) * Real.sqrt α‖
        = ‖(L_α - M) + (M - (-(5 / 8 : ℂ) + (3 * Complex.I / 8 : ℂ) * Real.sqrt α))‖ := by
          dsimp only [w]; ring_nf
      _ ≤ ‖L_α - M‖ + ‖M - (-(5 / 8 : ℂ) + (3 * Complex.I / 8 : ℂ) * Real.sqrt α)‖ :=
          norm_add_le _ _
      _ ≤ C₀ * α + 2 * α := add_le_add hL_err hM
      _ = (C₀ + 2) * α := by ring
  have hw_norm_le : ‖w‖ ≤ (3 / 8) * Real.sqrt α + (C₀ + 2) * α := by
    calc ‖w‖ = ‖(w - (3 * Complex.I / 8 : ℂ) * Real.sqrt α) +
            (3 * Complex.I / 8 : ℂ) * Real.sqrt α‖ := by ring_nf
      _ ≤ ‖w - (3 * Complex.I / 8 : ℂ) * Real.sqrt α‖ +
            ‖(3 * Complex.I / 8 : ℂ) * Real.sqrt α‖ := norm_add_le _ _
      _ ≤ (C₀ + 2) * α + 3 / 8 * Real.sqrt α := by
        gcongr
        rw [show (3 * Complex.I / 8 : ℂ) * Real.sqrt α =
            (((3 / 8 : ℝ) * Real.sqrt α : ℝ) : ℂ) * Complex.I by push_cast; ring,
          norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by positivity)]
      _ = 3 / 8 * Real.sqrt α + (C₀ + 2) * α := by ring
  have hw_le_1 : ‖w‖ ≤ 1 := by
    have hsqrt_16 : Real.sqrt α ≤ 1 / 4 := by
      rw [show (1 / 4 : ℝ) = Real.sqrt (1 / 16) by
        rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt hα_16
    have h1 : α ≤ 1 / (4 * (C₀ + 2) + 1) := hα_bd.trans
      (div_le_div_of_nonneg_left zero_le_one (by linarith) (by nlinarith))
    have h2 : (C₀ + 2) * α ≤ (C₀ + 2) / (4 * (C₀ + 2) + 1) := by
      rw [← mul_one_div]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : (C₀ + 2) / (4 * (C₀ + 2) + 1) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith
  have hw_sq : ‖w‖ ^ 2 ≤ (C₀ + 3) ^ 2 * α := by
    have hα_le_sqrt : α ≤ Real.sqrt α := by
      have hsqrt1 : Real.sqrt α ≤ 1 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
      nlinarith [Real.sq_sqrt hα.1.le, Real.sqrt_nonneg α]
    have h1 : ‖w‖ ≤ (C₀ + 3) * Real.sqrt α := by nlinarith [Real.sqrt_nonneg α]
    calc ‖w‖ ^ 2 ≤ ((C₀ + 3) * Real.sqrt α) ^ 2 := by gcongr
      _ = (C₀ + 3) ^ 2 * α := by rw [mul_pow, Real.sq_sqrt hα.1.le]
  have hexp_w : ‖Complex.exp w - (1 + w)‖ ≤ (C₀ + 3) ^ 2 * α := by
    have hb := Complex.exp_bound hw_le_1 (n := 2) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one] at hb
    have hcoef : ((Nat.succ 2 : ℕ) : ℝ) * (((Nat.factorial 2 : ℕ) : ℝ) * ((2 : ℕ) : ℝ))⁻¹ ≤ 1 := by
      norm_num
    calc _ ≤ ‖w‖ ^ 2 * (((Nat.succ 2 : ℕ) : ℝ) *
            (((Nat.factorial 2 : ℕ) : ℝ) * ((2 : ℕ) : ℝ))⁻¹) := hb
      _ ≤ ‖w‖ ^ 2 * 1 := mul_le_mul_of_nonneg_left hcoef (sq_nonneg _)
      _ ≤ (C₀ + 3) ^ 2 * α := by linarith
  have he58 : Complex.exp (-(5 / 8 : ℂ)) = (Real.exp (-(5 / 8 : ℝ)) : ℂ) := by
    rw [show -(5 / 8 : ℂ) = ((-(5 / 8 : ℝ) : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_exp]
  have hcf_err : ‖(∫ ω, Complex.exp (Complex.I * lowerScaledVar α ω) ∂radSeqLaw) -
      Complex.exp (-(5 / 8 : ℂ)) * (1 + (3 * Complex.I / 8 : ℂ) * Real.sqrt α)‖ ≤
      (C₀ + 2 + (C₀ + 3) ^ 2) * α := by
    rw [← hexp, show Complex.exp L_α = Complex.exp (-(5 / 8 : ℂ)) * Complex.exp w by
        rw [← Complex.exp_add]; congr 1; dsimp only [w]; ring,
      ← mul_sub, norm_mul, he58, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hsub : ‖Complex.exp w - (1 + (3 * Complex.I / 8 : ℂ) * Real.sqrt α)‖ ≤
        (C₀ + 2 + (C₀ + 3) ^ 2) * α := by
      calc _ = ‖(Complex.exp w - (1 + w)) + (w - (3 * Complex.I / 8 : ℂ) * Real.sqrt α)‖ := by
            ring_nf
        _ ≤ ‖Complex.exp w - (1 + w)‖ + ‖w - (3 * Complex.I / 8 : ℂ) * Real.sqrt α‖ :=
            norm_add_le _ _
        _ ≤ (C₀ + 3) ^ 2 * α + (C₀ + 2) * α := add_le_add hexp_w hw_sub
        _ = (C₀ + 2 + (C₀ + 3) ^ 2) * α := by ring
    calc _ ≤ 1 * ((C₀ + 2 + (C₀ + 3) ^ 2) * α) :=
          mul_le_mul (Real.exp_le_one_iff.mpr (by norm_num)) hsub (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  have hint_sin : (∫ ω, Complex.exp (Complex.I * lowerScaledVar α ω) ∂radSeqLaw).im =
      ∫ ω, Real.sin (lowerScaledVar α ω) ∂radSeqLaw := by
    have hint : Integrable (fun ω ↦ Complex.exp (Complex.I * lowerScaledVar α ω)) radSeqLaw :=
      .of_bound ((Complex.continuous_exp.measurable.comp (measurable_const.mul
        (Complex.continuous_ofReal.measurable.comp (measurable_lowerScaledVar α))))
        |>.aestronglyMeasurable) 1 (ae_of_all _ fun ω ↦ by
          rw [mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I])
    refine (ContinuousLinearMap.integral_comp_comm Complex.imCLM hint).symm.trans
      (integral_congr_ae (ae_of_all _ fun ω ↦ ?_))
    change (Complex.exp (Complex.I * (lowerScaledVar α ω : ℂ))).im = Real.sin (lowerScaledVar α ω)
    rw [mul_comm, Complex.exp_mul_I, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      ← Complex.ofReal_sin, ← Complex.ofReal_cos, Complex.ofReal_im, Complex.ofReal_re]
    ring
  have him_target : (Complex.exp (-(5 / 8 : ℂ)) *
        (1 + (3 * Complex.I / 8 : ℂ) * Real.sqrt α)).im =
      (3 / 8 : ℝ) * Real.exp (-(5 / 8 : ℝ)) * Real.sqrt α := by
    rw [he58, show (3 * Complex.I / 8 : ℂ) * Real.sqrt α =
        (((3 / 8 * Real.sqrt α : ℝ)) : ℂ) * Complex.I by push_cast; ring]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.add_im, Complex.one_im, Complex.I_im, Complex.I_re]
    ring
  calc |(∫ ω, Real.sin (lowerScaledVar α ω) ∂radSeqLaw) -
        (3 / 8 : ℝ) * Real.exp (-(5 / 8 : ℝ)) * Real.sqrt α|
      = |((∫ ω, Complex.exp (Complex.I * lowerScaledVar α ω) ∂radSeqLaw) -
          Complex.exp (-(5 / 8 : ℂ)) * (1 + (3 * Complex.I / 8 : ℂ) * Real.sqrt α)).im| := by
        rw [Complex.sub_im, hint_sin, him_target]
    _ ≤ ‖(∫ ω, Complex.exp (Complex.I * lowerScaledVar α ω) ∂radSeqLaw) -
          Complex.exp (-(5 / 8 : ℂ)) * (1 + (3 * Complex.I / 8 : ℂ) * Real.sqrt α)‖ :=
        Complex.abs_im_le_norm _
    _ ≤ (C₀ + 2 + (C₀ + 3) ^ 2) * α := hcf_err

end SineExpansion

end Papers.arxiv_2609_39144
