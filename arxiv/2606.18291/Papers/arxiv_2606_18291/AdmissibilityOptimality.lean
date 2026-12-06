module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriela Lopez, Hector Carmenate, Jyrko
   Correa-Morris, "A Generalized Transform Framework for a Nonlinear Model of Cancer Dynamics",
   arXiv:2606.18291, https://arxiv.org/abs/2606.18291. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_18291.GeneralizedLaplace
public import Papers.arxiv_2606_18291.LogisticAlleeGLAP
public import Papers.arxiv_2606_18291.MuScaledTransform
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Parametric Admissibility, Minimizer Existence, and Interior Optimality

Formalizes the parametric generalized transform family, admissibility conditions, finiteness and
continuity of the first-order GLAP approximation $S_1$, existence of admissible minimizers on
compact sets, exact characterization of the admissible parameter region, and interior first-order
optimality conditions for the transform-parameter least-squares objective (under standard Lean
axioms).

## Source correspondence

Sections 4, 6, and 9 and Subsection 9.2 of Lopez, Carmenate, and Correa-Morris
(`arXiv:2606.18291`):
* Kernel and deformed variables: `paramKernel`, `paramTimeScale`, `paramMuTimeScale`,
  `paramOmega`, `paramKernel_alpha_one`, `paramMuTimeScale_one`, `hasDerivAt_paramMuTimeScale`,
  `strictMonoOn_paramMuTimeScale`, `paramMuTimeScale_eq_integral`,
  `paramTimeScale_eq_genTimeScale`.
* Admissibility and objective: `IsParamRegime`, `IsParamAdmissible`, `yCrit`, `dataObjectiveSq`,
  `dataObjective`.
* `\label{thm:admissibility_finiteness_S1}`: `admissibility_finiteness_S1`,
  `admissibility_finiteness_S1_paramMuTimeScale`.
* `\label{thm:admissible_minimizer}`: `admissible_minimizer`,
  `admissible_minimizer_paramMuTimeScale`.
* `\label{prop:admissible_region_parametric_kernel}`: `admissible_region_parametric_kernel`.
* `\label{thm:interior_optimality_transform_region}` & remark: `isOpen_paramAdmissibleSet`,
  `interior_optimality_transform_region`, `isLocalMin_dataObjective_iff`,
  `isMinOn_dataObjective_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_18291

open Filter MeasureTheory Set
open scoped Topology Interval

/-! ### 1. Parametric Kernel and Deformed Time Variables -/

/-- Parametric deformation kernel `T(t, α; z) = σ^(1 - α) * (1 + c * (1 - α) * t)^p` for
`z = (α, c, σ, p) : Fin 4 → ℝ`. -/
noncomputable def paramKernel (z : Fin 4 → ℝ) (t : ℝ) : ℝ :=
  z 2 ^ (1 - z 0) * (1 + z 1 * (1 - z 0) * t) ^ z 3
/-- Definitional unfolding lemma for `paramKernel`. -/
theorem paramKernel_def (z : Fin 4 → ℝ) :
    paramKernel z = fun t ↦ z 2 ^ (1 - z 0) * (1 + z 1 * (1 - z 0) * t) ^ z 3 := by rfl
/-- Pointwise evaluation formula for `paramKernel`. -/
@[grind =] theorem paramKernel_apply (z : Fin 4 → ℝ) (t : ℝ) :
    paramKernel z t = z 2 ^ (1 - z 0) * (1 + z 1 * (1 - z 0) * t) ^ z 3 := by rfl
/-- At `t = 0`, `paramKernel z 0 = z 2 ^ (1 - z 0)`. -/
@[simp] theorem paramKernel_zero (z : Fin 4 → ℝ) : paramKernel z 0 = z 2 ^ (1 - z 0) := by
  simp [paramKernel_apply]
/-- Classical consistency: when `α = z 0 = 1`, `paramKernel z t = 1` for all `t`. -/
theorem paramKernel_alpha_one {z : Fin 4 → ℝ} (hα : z 0 = 1) (t : ℝ) :
    paramKernel z t = 1 := by simp [paramKernel_apply, hα]
/-- Positivity of `paramKernel z t` when `σ = z 2 > 0` and `1 + c * (1 - α) * t > 0`. -/
theorem paramKernel_pos {z : Fin 4 → ℝ} {t : ℝ} (hσ : 0 < z 2)
    (ht : 0 < 1 + z 1 * (1 - z 0) * t) : 0 < paramKernel z t :=
  mul_pos (Real.rpow_pos_of_pos hσ _) (Real.rpow_pos_of_pos ht _)
/-- Continuity of `paramKernel z` on `{t : ℝ | 0 < 1 + z 1 * (1 - z 0) * t}`. -/
theorem continuousOn_paramKernel (z : Fin 4 → ℝ) :
    ContinuousOn (paramKernel z) {t : ℝ | 0 < 1 + z 1 * (1 - z 0) * t} :=
  continuousOn_const.mul
    (ContinuousOn.rpow_const (by fun_prop) fun _ ht ↦ Or.inl (mem_ofPred.mp ht).ne')

/-- Closed-form parametric deformed time variable
`x_z(t) = σ^(α - 1) * ((1 + c * (1 - α) * t)^(1 - p) - 1) / (c * (1 - α) * (1 - p))`. -/
noncomputable def paramTimeScale (z : Fin 4 → ℝ) (t : ℝ) : ℝ :=
  z 2 ^ (z 0 - 1) *
    (((1 + z 1 * (1 - z 0) * t) ^ (1 - z 3) - 1) / (z 1 * (1 - z 0) * (1 - z 3)))
/-- Definitional unfolding lemma for `paramTimeScale`. -/
theorem paramTimeScale_def (z : Fin 4 → ℝ) : paramTimeScale z = fun t ↦ z 2 ^ (z 0 - 1) *
    (((1 + z 1 * (1 - z 0) * t) ^ (1 - z 3) - 1) / (z 1 * (1 - z 0) * (1 - z 3))) := by rfl
/-- Pointwise evaluation formula for `paramTimeScale`. -/
@[grind =] theorem paramTimeScale_apply (z : Fin 4 → ℝ) (t : ℝ) : paramTimeScale z t =
    z 2 ^ (z 0 - 1) *
      (((1 + z 1 * (1 - z 0) * t) ^ (1 - z 3) - 1) / (z 1 * (1 - z 0) * (1 - z 3))) := by rfl
/-- At `t = 0`, `paramTimeScale z 0 = 0`. -/
@[simp] theorem paramTimeScale_zero (z : Fin 4 → ℝ) : paramTimeScale z 0 = 0 := by
  simp [paramTimeScale_apply]

/-- Parametric $\mu$-scaled deformed time variable
`y_{μ, z}(t) = μ * paramTimeScale z (t / μ)`. -/
noncomputable def paramMuTimeScale (z : Fin 4 → ℝ) (μ t : ℝ) : ℝ :=
  μ * paramTimeScale z (t / μ)
/-- Definitional unfolding lemma for `paramMuTimeScale`. -/
theorem paramMuTimeScale_def (z : Fin 4 → ℝ) (μ : ℝ) :
    paramMuTimeScale z μ = fun t ↦ μ * paramTimeScale z (t / μ) := by rfl
/-- Pointwise evaluation formula for `paramMuTimeScale`. -/
@[grind =] theorem paramMuTimeScale_apply (z : Fin 4 → ℝ) (μ t : ℝ) :
    paramMuTimeScale z μ t = μ * paramTimeScale z (t / μ) := by rfl
/-- At `t = 0`, `paramMuTimeScale z μ 0 = 0`. -/
@[simp] theorem paramMuTimeScale_zero (z : Fin 4 → ℝ) (μ : ℝ) : paramMuTimeScale z μ 0 = 0 := by
  simp [paramMuTimeScale_apply]
/-- At `μ = 1`, `paramMuTimeScale` reduces to `paramTimeScale`. -/
theorem paramMuTimeScale_one (z : Fin 4 → ℝ) (t : ℝ) :
    paramMuTimeScale z 1 t = paramTimeScale z t := by simp [paramMuTimeScale_apply]

/-- Normalized $\sigma$-independent factor `Ω_{α, c, p, μ}(t)` satisfying
`paramMuTimeScale z μ t = z 2 ^ (z 0 - 1) * paramOmega z μ t`. -/
noncomputable def paramOmega (z : Fin 4 → ℝ) (μ t : ℝ) : ℝ :=
  μ * (((1 + z 1 * (1 - z 0) * (t / μ)) ^ (1 - z 3) - 1) / (z 1 * (1 - z 0) * (1 - z 3)))
/-- Definitional unfolding lemma for `paramOmega`. -/
theorem paramOmega_def (z : Fin 4 → ℝ) (μ : ℝ) : paramOmega z μ = fun t ↦ μ *
    (((1 + z 1 * (1 - z 0) * (t / μ)) ^ (1 - z 3) - 1) / (z 1 * (1 - z 0) * (1 - z 3))) := by rfl
/-- Pointwise evaluation formula for `paramOmega`. -/
@[grind =] theorem paramOmega_apply (z : Fin 4 → ℝ) (μ t : ℝ) : paramOmega z μ t = μ *
    (((1 + z 1 * (1 - z 0) * (t / μ)) ^ (1 - z 3) - 1) / (z 1 * (1 - z 0) * (1 - z 3))) := by rfl
/-- At `t = 0`, `paramOmega z μ 0 = 0`. -/
@[simp] theorem paramOmega_zero (z : Fin 4 → ℝ) (μ : ℝ) : paramOmega z μ 0 = 0 := by
  simp [paramOmega_apply]
/-- Factorization `y_{μ, z}(t) = σ^(α - 1) * Ω_{α, c, p, μ}(t)`. -/
theorem paramMuTimeScale_eq_sigma_mul_paramOmega (z : Fin 4 → ℝ) (μ t : ℝ) :
    paramMuTimeScale z μ t = z 2 ^ (z 0 - 1) * paramOmega z μ t := by
  rw [paramMuTimeScale_apply, paramTimeScale_apply, paramOmega_apply]; ring

/-- Derivative of `paramTimeScale z` at `t`: `x'_z(t) = (paramKernel z t)⁻¹`. -/
theorem hasDerivAt_paramTimeScale {z : Fin 4 → ℝ} {t : ℝ} (hα : z 0 ≠ 1) (hc : z 1 ≠ 0)
    (hp : z 3 ≠ 1) (hσ : 0 < z 2) (ht : 0 < 1 + z 1 * (1 - z 0) * t) :
    HasDerivAt (paramTimeScale z) (paramKernel z t)⁻¹ t := by
  have hlin : HasDerivAt (fun ω : ℝ ↦ 1 + z 1 * (1 - z 0) * ω) (z 1 * (1 - z 0)) t := by
    simpa using ((hasDerivAt_id t).const_mul (z 1 * (1 - z 0))).const_add 1
  refine ((((hlin.rpow_const (p := 1 - z 3) (Or.inl ht.ne')).sub_const 1).div_const
    (z 1 * (1 - z 0) * (1 - z 3))).const_mul (z 2 ^ (z 0 - 1))).congr_deriv ?_
  rw [paramKernel_apply, show 1 - z 3 - 1 = -z 3 by ring, Real.rpow_neg ht.le,
    show z 0 - 1 = -(1 - z 0) by ring, Real.rpow_neg hσ.le]
  field_simp [hc, sub_ne_zero.mpr hα.symm, sub_ne_zero.mpr hp.symm,
    (Real.rpow_pos_of_pos hσ (1 - z 0)).ne', (Real.rpow_pos_of_pos ht (z 3)).ne']

/-- Derivative of `paramOmega z μ` at `t`: `Ω'_{α, c, p, μ}(t) = (1 + c*(1-α)*(t/μ))^(-p)`. -/
theorem hasDerivAt_paramOmega {z : Fin 4 → ℝ} {μ t : ℝ} (hα : z 0 ≠ 1) (hc : z 1 ≠ 0)
    (hp : z 3 ≠ 1) (hμ : μ ≠ 0) (ht : 0 < 1 + z 1 * (1 - z 0) * (t / μ)) :
    HasDerivAt (paramOmega z μ) ((1 + z 1 * (1 - z 0) * (t / μ)) ^ z 3)⁻¹ t := by
  have hdiv : HasDerivAt (fun ω : ℝ ↦ 1 + z 1 * (1 - z 0) * (ω / μ))
      (z 1 * (1 - z 0) * μ⁻¹) t := by
    simpa [mul_one] using
      (((hasDerivAt_id t).div_const μ).const_mul (z 1 * (1 - z 0))).const_add 1
  refine ((((hdiv.rpow_const (p := 1 - z 3) (Or.inl ht.ne')).sub_const 1).div_const
    (z 1 * (1 - z 0) * (1 - z 3))).const_mul μ).congr_deriv ?_
  rw [show 1 - z 3 - 1 = -z 3 by ring, Real.rpow_neg ht.le]
  field_simp [hc, sub_ne_zero.mpr hα.symm, sub_ne_zero.mpr hp.symm, hμ,
    (Real.rpow_pos_of_pos ht (z 3)).ne']

/-- Derivative of `paramMuTimeScale z μ` at `t`: `y'_{μ, z}(t) = (paramKernel z (t / μ))⁻¹`. -/
theorem hasDerivAt_paramMuTimeScale {z : Fin 4 → ℝ} {μ t : ℝ} (hα : z 0 ≠ 1) (hc : z 1 ≠ 0)
    (hp : z 3 ≠ 1) (hσ : 0 < z 2) (hμ : μ ≠ 0) (ht : 0 < 1 + z 1 * (1 - z 0) * (t / μ)) :
    HasDerivAt (paramMuTimeScale z μ) (paramKernel z (t / μ))⁻¹ t := by
  refine ((by simpa only [Function.comp_def, id_eq, one_div] using
    (hasDerivAt_paramTimeScale hα hc hp hσ ht).comp t ((hasDerivAt_id t).div_const μ) :
      HasDerivAt (fun y ↦ paramTimeScale z (y / μ)) _ t).const_mul μ).congr_deriv ?_
  field_simp [hμ]

private lemma convex_affine_pos (a b : ℝ) : Convex ℝ {t : ℝ | 0 < 1 + a * (t / b)} := by
  intro x hx y hy u v hu hv huv
  simp only [mem_ofPred, smul_eq_mul] at hx hy ⊢
  have hcomb : u * (1 + a * (x / b)) + v * (1 + a * (y / b)) =
      1 + a * ((u * x + v * y) / b) := by linear_combination huv
  rw [← hcomb]
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · rw [zero_add] at huv; simpa [huv] using hy
  · exact add_pos_of_pos_of_nonneg (mul_pos hu_pos hx) (mul_nonneg hv hy.le)

/-- `paramMuTimeScale z μ` is strictly increasing on any `Icc 0 tf` on which
`1 + c * (1 - α) * (t / μ) > 0`. -/
theorem strictMonoOn_paramMuTimeScale {z : Fin 4 → ℝ} {μ tf : ℝ} (hα : z 0 ≠ 1) (hc : z 1 ≠ 0)
    (hp : z 3 ≠ 1) (hσ : 0 < z 2) (hμ : μ ≠ 0)
    (ht : ∀ t ∈ Icc (0 : ℝ) tf, 0 < 1 + z 1 * (1 - z 0) * (t / μ)) :
    StrictMonoOn (paramMuTimeScale z μ) (Icc 0 tf) :=
  (strictMonoOn_of_deriv_pos (convex_affine_pos _ _)
    (fun _ h ↦ (hasDerivAt_paramMuTimeScale hα hc hp hσ hμ h).continuousAt.continuousWithinAt)
    fun _ h ↦ by
      rw [(hasDerivAt_paramMuTimeScale hα hc hp hσ hμ (interior_subset h)).deriv, inv_pos]
      exact paramKernel_pos hσ (interior_subset h)).mono fun _ h ↦ ht _ h

/-- `paramOmega z μ` is strictly increasing on any `Icc 0 tf` on which
`1 + c * (1 - α) * (t / μ) > 0`. -/
theorem strictMonoOn_paramOmega {z : Fin 4 → ℝ} {μ tf : ℝ} (hα : z 0 ≠ 1) (hc : z 1 ≠ 0)
    (hp : z 3 ≠ 1) (hμ : μ ≠ 0)
    (ht : ∀ t ∈ Icc (0 : ℝ) tf, 0 < 1 + z 1 * (1 - z 0) * (t / μ)) :
    StrictMonoOn (paramOmega z μ) (Icc 0 tf) :=
  (strictMonoOn_of_deriv_pos (convex_affine_pos _ _)
    (fun _ h ↦ (hasDerivAt_paramOmega hα hc hp hμ h).continuousAt.continuousWithinAt)
    fun _ h ↦ by
      rw [(hasDerivAt_paramOmega hα hc hp hμ (interior_subset h)).deriv, inv_pos]
      exact Real.rpow_pos_of_pos (interior_subset h) _).mono fun _ h ↦ ht _ h

/-- Affine positivity on `[0, tf]` is equivalent to endpoint positivity at `tf` (for `tf ≥ 0`). -/
theorem forall_Icc_one_add_pos_iff {c a μ tf : ℝ} (htf : 0 ≤ tf) :
    (∀ t ∈ Icc (0 : ℝ) tf, 0 < 1 + c * (1 - a) * (t / μ)) ↔
      0 < 1 + c * (1 - a) * (tf / μ) := by
  refine ⟨fun h ↦ h tf ⟨htf, le_rfl⟩, fun htf_pos t ht ↦ ?_⟩
  rcases eq_or_lt_of_le htf with rfl | htf_gt
  · simp [le_antisymm ht.2 ht.1]
  · rw [show 1 + c * (1 - a) * (t / μ) = (1 - t / tf) + (t / tf) * (1 + c * (1 - a) * (tf / μ))
      by field_simp [htf_gt.ne']; ring]
    rcases eq_or_lt_of_le (div_nonneg ht.1 htf_gt.le) with h2 | h2
    · simp [← h2]
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr ((div_le_one htf_gt).mpr ht.2))
        (mul_pos h2 htf_pos)

/-- Positivity of `paramOmega z μ tf` for `0 < tf` when `1 + c * (1 - α) * (tf / μ) > 0`. -/
theorem paramOmega_pos {z : Fin 4 → ℝ} {μ tf : ℝ} (htf : 0 < tf) (hα : z 0 ≠ 1) (hc : z 1 ≠ 0)
    (hp : z 3 ≠ 1) (hμ : μ ≠ 0) (ht : 0 < 1 + z 1 * (1 - z 0) * (tf / μ)) :
    0 < paramOmega z μ tf := by
  simpa only [paramOmega_zero] using strictMonoOn_paramOmega hα hc hp hμ
    ((forall_Icc_one_add_pos_iff htf.le).mpr ht) ⟨le_rfl, htf.le⟩ ⟨htf.le, le_rfl⟩ htf

/-- Fundamental Theorem of Calculus representation of `paramTimeScale z t`. -/
theorem paramTimeScale_eq_integral {z : Fin 4 → ℝ} {t : ℝ} (hα : z 0 ≠ 1) (hc : z 1 ≠ 0)
    (hp : z 3 ≠ 1) (hσ : 0 < z 2) (ht : ∀ ω ∈ uIcc (0 : ℝ) t, 0 < 1 + z 1 * (1 - z 0) * ω) :
    paramTimeScale z t = ∫ ω in (0 : ℝ)..t, (paramKernel z ω)⁻¹ := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun ω hω ↦ hasDerivAt_paramTimeScale hα hc hp hσ (ht ω hω))
    (((continuousOn_paramKernel z).mono fun ω hω ↦ ht ω hω).inv₀
      fun ω hω ↦ (paramKernel_pos hσ (ht ω hω)).ne').intervalIntegrable,
    paramTimeScale_zero, sub_zero]

/-- Fundamental Theorem of Calculus representation of `paramMuTimeScale z μ t`. -/
theorem paramMuTimeScale_eq_integral {z : Fin 4 → ℝ} {μ t : ℝ} (hα : z 0 ≠ 1) (hc : z 1 ≠ 0)
    (hp : z 3 ≠ 1) (hσ : 0 < z 2) (hμ : μ ≠ 0)
    (ht : ∀ ω ∈ uIcc (0 : ℝ) t, 0 < 1 + z 1 * (1 - z 0) * (ω / μ)) :
    paramMuTimeScale z μ t = ∫ ω in (0 : ℝ)..t, (paramKernel z (ω / μ))⁻¹ := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun ω hω ↦ hasDerivAt_paramMuTimeScale hα hc hp hσ hμ (ht ω hω))
    (((continuousOn_paramKernel z).comp (continuousOn_id.div_const μ) fun ω hω ↦ ht ω hω).inv₀
      fun ω hω ↦ (paramKernel_pos hσ (ht ω hω)).ne').intervalIntegrable,
    paramMuTimeScale_zero, sub_zero]

/-- Identification `paramTimeScale z t = genTimeScale (fun ω _ ↦ paramKernel z ω) (z 0) t`. -/
theorem paramTimeScale_eq_genTimeScale {z : Fin 4 → ℝ} {t : ℝ} (hα : z 0 ≠ 1) (hc : z 1 ≠ 0)
    (hp : z 3 ≠ 1) (hσ : 0 < z 2) (ht : ∀ ω ∈ uIcc (0 : ℝ) t, 0 < 1 + z 1 * (1 - z 0) * ω) :
    paramTimeScale z t = genTimeScale (fun ω _ ↦ paramKernel z ω) (z 0) t := by
  rw [genTimeScale_apply, paramTimeScale_eq_integral hα hc hp hσ ht]

/-- Identification
`paramMuTimeScale z μ t = muTimeScale (fun ω _ ↦ paramKernel z ω) (z 0) μ t`. -/
theorem paramMuTimeScale_eq_muTimeScale {z : Fin 4 → ℝ} {μ t : ℝ} (hα : z 0 ≠ 1) (hc : z 1 ≠ 0)
    (hp : z 3 ≠ 1) (hσ : 0 < z 2)
    (ht : ∀ ω ∈ uIcc (0 : ℝ) (t / μ), 0 < 1 + z 1 * (1 - z 0) * ω) :
    paramMuTimeScale z μ t = muTimeScale (fun ω _ ↦ paramKernel z ω) (z 0) μ t := by
  rw [muTimeScale_apply, paramMuTimeScale_apply, paramTimeScale_eq_genTimeScale hα hc hp hσ ht]

/-- Joint `C¹` regularity of `(z, t) ↦ paramMuTimeScale z μ t` on `(Fin 4 → ℝ) × ℝ` whenever
`z 0 ≠ 1`, `z 1 ≠ 0`, `z 3 ≠ 1`, `z 2 ≠ 0`, and `1 + z 1 * (1 - z 0) * (t / μ) ≠ 0`. -/
theorem contDiffAt_paramMuTimeScale_prod {z : Fin 4 → ℝ} {μ t : ℝ} (hα : z 0 ≠ 1) (hc : z 1 ≠ 0)
    (hp : z 3 ≠ 1) (hσ : z 2 ≠ 0) (ht : 1 + z 1 * (1 - z 0) * (t / μ) ≠ 0) :
    ContDiffAt ℝ 1 (fun q : (Fin 4 → ℝ) × ℝ ↦ paramMuTimeScale q.1 μ q.2) (z, t) := by
  have hproj (k : Fin 4) : ContDiff ℝ 1 (fun q : (Fin 4 → ℝ) × ℝ ↦ q.1 k) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) k).comp
      (ContinuousLinearMap.fst ℝ (Fin 4 → ℝ) ℝ)).contDiff
  have h1 : ContDiff ℝ 1 (fun _ : (Fin 4 → ℝ) × ℝ ↦ (1 : ℝ)) := contDiff_const
  have hsnd : ContDiff ℝ 1 (fun q : (Fin 4 → ℝ) × ℝ ↦ q.2) := contDiff_snd
  have hbase := (h1.add (((hproj 1).mul (h1.sub (hproj 0))).mul
    (hsnd.div_const μ))).contDiffAt (x := (z, t))
  have hquot := ((hbase.rpow ((h1.sub (hproj 3)).contDiffAt (x := (z, t))) ht).sub
    (h1.contDiffAt (x := (z, t)))).div
    ((((hproj 1).mul (h1.sub (hproj 0))).mul (h1.sub (hproj 3))).contDiffAt (x := (z, t)))
    (mul_ne_zero (mul_ne_zero hc (sub_ne_zero.mpr hα.symm)) (sub_ne_zero.mpr hp.symm))
  simpa only [paramMuTimeScale_apply, paramTimeScale_apply, Pi.div_apply] using
    (contDiffAt_const (c := μ)).mul
      ((((hproj 2).contDiffAt (x := (z, t))).rpow
        (((hproj 0).sub h1).contDiffAt (x := (z, t))) hσ).mul hquot)

/-- Joint continuity of `(z, t) ↦ paramMuTimeScale z μ t` at any non-singular point `(z, t)`. -/
theorem continuousAt_paramMuTimeScale_prod {z : Fin 4 → ℝ} {μ t : ℝ} (hα : z 0 ≠ 1) (hc : z 1 ≠ 0)
    (hp : z 3 ≠ 1) (hσ : z 2 ≠ 0) (ht : 1 + z 1 * (1 - z 0) * (t / μ) ≠ 0) :
    ContinuousAt (fun q : (Fin 4 → ℝ) × ℝ ↦ paramMuTimeScale q.1 μ q.2) (z, t) :=
  (contDiffAt_paramMuTimeScale_prod hα hc hp hσ ht).continuousAt

/-- `C¹` regularity of `z ↦ paramMuTimeScale z μ t` on `Fin 4 → ℝ` at any non-singular `z`. -/
theorem contDiffAt_paramMuTimeScale {z : Fin 4 → ℝ} {μ t : ℝ} (hα : z 0 ≠ 1) (hc : z 1 ≠ 0)
    (hp : z 3 ≠ 1) (hσ : z 2 ≠ 0) (ht : 1 + z 1 * (1 - z 0) * (t / μ) ≠ 0) :
    ContDiffAt ℝ 1 (fun w : Fin 4 → ℝ ↦ paramMuTimeScale w μ t) z := by
  simpa only [Function.comp_def, id_eq] using
    (contDiffAt_paramMuTimeScale_prod hα hc hp hσ ht).comp z
      (contDiffAt_id.prodMk (contDiffAt_const (c := t)))

/-- Differentiability of `z ↦ paramMuTimeScale z μ t` at any non-singular `z`. -/
theorem differentiableAt_paramMuTimeScale {z : Fin 4 → ℝ} {μ t : ℝ} (hα : z 0 ≠ 1)
    (hc : z 1 ≠ 0) (hp : z 3 ≠ 1) (hσ : z 2 ≠ 0) (ht : 1 + z 1 * (1 - z 0) * (t / μ) ≠ 0) :
    DifferentiableAt ℝ (fun w : Fin 4 → ℝ ↦ paramMuTimeScale w μ t) z :=
  (contDiffAt_paramMuTimeScale hα hc hp hσ ht).differentiableAt_one

/-- `C¹` regularity of `z ↦ paramTimeScale z t` at any non-singular `z`. -/
theorem contDiffAt_paramTimeScale {z : Fin 4 → ℝ} {t : ℝ} (hα : z 0 ≠ 1) (hc : z 1 ≠ 0)
    (hp : z 3 ≠ 1) (hσ : z 2 ≠ 0) (ht : 1 + z 1 * (1 - z 0) * t ≠ 0) :
    ContDiffAt ℝ 1 (fun w : Fin 4 → ℝ ↦ paramTimeScale w t) z := by
  simpa only [← paramMuTimeScale_one] using
    contDiffAt_paramMuTimeScale hα hc hp hσ (by simpa using ht)

/-! ### 2. Admissibility Predicates, Critical Threshold, and Objective -/

/-- Standing parametric regime `0 < α < 1`, `σ > 0`, `c ≠ 0`, `p ≠ 1` for
`z = (α, c, σ, p) : Fin 4 → ℝ`. -/
def IsParamRegime (z : Fin 4 → ℝ) : Prop :=
  0 < z 0 ∧ z 0 < 1 ∧ 0 < z 2 ∧ z 1 ≠ 0 ∧ z 3 ≠ 1
/-- Definitional characterization of `IsParamRegime`. -/
theorem isParamRegime_def (z : Fin 4 → ℝ) :
    IsParamRegime z ↔ 0 < z 0 ∧ z 0 < 1 ∧ 0 < z 2 ∧ z 1 ≠ 0 ∧ z 3 ≠ 1 := by rfl
/-- Simp characterization of `IsParamRegime`. -/
@[simp, grind =] theorem isParamRegime_iff (z : Fin 4 → ℝ) :
    IsParamRegime z ↔ 0 < z 0 ∧ z 0 < 1 ∧ 0 < z 2 ∧ z 1 ≠ 0 ∧ z 3 ≠ 1 := by rfl

/-- Concrete `IsGenLaplaceKernel` witness for `paramKernel z` when `c > 0` and `p < 1`. -/
theorem isGenLaplaceKernel_paramKernel {z : Fin 4 → ℝ} (hz : IsParamRegime z) (hc : 0 < z 1)
    (hp : z 3 < 1) : IsGenLaplaceKernel (fun ω _ ↦ paramKernel z ω) (z 0) := by
  rcases hz with ⟨_, hα1, hσ, hc0, hp1⟩
  have h1α : 0 < 1 - z 0 := sub_pos.mpr hα1
  have hIoi : ∀ ω ∈ Ioi (0 : ℝ), 0 < 1 + z 1 * (1 - z 0) * ω :=
    fun _ h ↦ add_pos_of_pos_of_nonneg zero_lt_one (mul_pos (mul_pos hc h1α) (mem_Ioi.mp h)).le
  have hIcc : ∀ ω ∈ Icc (0 : ℝ) 1, 0 < 1 + z 1 * (1 - z 0) * ω :=
    fun _ h ↦ add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (mul_pos hc h1α).le h.1)
  refine ⟨(continuousOn_paramKernel z).mono fun _ h ↦ hIoi _ h,
    fun _ h ↦ paramKernel_pos hσ (hIoi _ h), ⟨1, zero_lt_one, ?_⟩, ?_⟩
  · rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le zero_le_one]
      exact ((continuousOn_paramKernel z).mono fun _ h ↦ hIcc _ h).inv₀
        fun _ h ↦ (paramKernel_pos hσ (hIcc _ h)).ne')
  · have hpow := (tendsto_rpow_atTop (sub_pos.mpr hp)).comp
      (((tendsto_id.const_mul_atTop (mul_pos hc h1α)).atTop_add
        (tendsto_const_nhds (x := (1 : ℝ)))).congr fun _ ↦ add_comm _ _)
    have hlim : Tendsto (paramTimeScale z) atTop atTop :=
      (((hpow.atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))).atTop_div_const
        (mul_pos (mul_pos hc h1α) (sub_pos.mpr hp))).const_mul_atTop
        (Real.rpow_pos_of_pos hσ (z 0 - 1))).congr fun t ↦ by
          rw [paramTimeScale_apply]; simp only [Function.comp_apply, id_eq]; ring
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    refine paramTimeScale_eq_integral hα1.ne hc0 hp1 hσ fun ω hω ↦ ?_
    rw [uIcc_of_le ht] at hω
    exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (mul_pos hc h1α).le hω.1)

/-- Admissibility of parametric transform vector `(z, μ)` on `[0, tf]`. -/
def IsParamAdmissible (a b c d η : ℝ) (z : Fin 4 → ℝ) (μ tf : ℝ) : Prop :=
  IsParamRegime z ∧ 0 < μ ∧
    (∀ t ∈ Icc (0 : ℝ) tf, 0 < 1 + z 1 * (1 - z 0) * (t / μ)) ∧
    (∀ t ∈ Icc (0 : ℝ) tf, 0 < glapH1 a b c d η +
      glapH3 a b c d * Real.exp (-alleeK1 a b c d * paramMuTimeScale z μ t))
/-- Definitional characterization of `IsParamAdmissible`. -/
theorem isParamAdmissible_def (a b c d η : ℝ) (z : Fin 4 → ℝ) (μ tf : ℝ) :
    IsParamAdmissible a b c d η z μ tf ↔
      IsParamRegime z ∧ 0 < μ ∧
        (∀ t ∈ Icc (0 : ℝ) tf, 0 < 1 + z 1 * (1 - z 0) * (t / μ)) ∧
        (∀ t ∈ Icc (0 : ℝ) tf, 0 < glapH1 a b c d η +
          glapH3 a b c d * Real.exp (-alleeK1 a b c d * paramMuTimeScale z μ t)) := by rfl
/-- Equational characterization of `IsParamAdmissible`. -/
@[grind =] theorem isParamAdmissible_iff (a b c d η : ℝ) (z : Fin 4 → ℝ) (μ tf : ℝ) :
    IsParamAdmissible a b c d η z μ tf ↔
      IsParamRegime z ∧ 0 < μ ∧
        (∀ t ∈ Icc (0 : ℝ) tf, 0 < 1 + z 1 * (1 - z 0) * (t / μ)) ∧
        (∀ t ∈ Icc (0 : ℝ) tf, 0 < glapH1 a b c d η +
          glapH3 a b c d * Real.exp (-alleeK1 a b c d * paramMuTimeScale z μ t)) := by rfl

/-- Extract `0 < glapH1 a b c d η + glapH3 a b c d` from admissibility on `[0, tf]` (`0 ≤ tf`). -/
theorem IsParamAdmissible.h1_add_h3_pos {a b c d η : ℝ} {z : Fin 4 → ℝ} {μ tf : ℝ}
    (hadm : IsParamAdmissible a b c d η z μ tf) (htf : 0 ≤ tf) :
    0 < glapH1 a b c d η + glapH3 a b c d := by
  simpa only [paramMuTimeScale_zero, mul_zero, Real.exp_zero, mul_one] using
    hadm.2.2.2 0 ⟨le_rfl, htf⟩

/-- Continuity of `t ↦ paramMuTimeScale z μ t` on `[0, tf]` from admissibility. -/
theorem IsParamAdmissible.continuousOn_paramMuTimeScale {a b c d η : ℝ} {z : Fin 4 → ℝ}
    {μ tf : ℝ} (hadm : IsParamAdmissible a b c d η z μ tf) :
    ContinuousOn (paramMuTimeScale z μ) (Icc 0 tf) := by
  rcases hadm with ⟨⟨_, hα1, hσ, hc, hp⟩, hμ, haff, _⟩
  exact fun _ h ↦ (hasDerivAt_paramMuTimeScale hα1.ne hc hp hσ hμ.ne'
    (haff _ h)).continuousAt.continuousWithinAt

/-- Admissibility at `μ = 1` expressed directly via `paramTimeScale`. -/
theorem isParamAdmissible_one_iff (a b c d η : ℝ) (z : Fin 4 → ℝ) (tf : ℝ) :
    IsParamAdmissible a b c d η z 1 tf ↔
      IsParamRegime z ∧ (∀ t ∈ Icc (0 : ℝ) tf, 0 < 1 + z 1 * (1 - z 0) * t) ∧
        (∀ t ∈ Icc (0 : ℝ) tf, 0 < glapH1 a b c d η +
          glapH3 a b c d * Real.exp (-alleeK1 a b c d * paramTimeScale z t)) := by
  simp [isParamAdmissible_iff, zero_lt_one, paramMuTimeScale_one]

/-- Critical transformed-time threshold `y_crit = -log (-h₁ / h₃) / k₁`. -/
noncomputable def yCrit (a b c d η : ℝ) : ℝ :=
  -Real.log (-(glapH1 a b c d η) / glapH3 a b c d) / alleeK1 a b c d
/-- Definitional unfolding lemma for `yCrit`. -/
theorem yCrit_def (a b c d η : ℝ) :
    yCrit a b c d η = -Real.log (-(glapH1 a b c d η) / glapH3 a b c d) / alleeK1 a b c d := by rfl
/-- Pointwise evaluation formula for `yCrit`. -/
@[grind =] theorem yCrit_apply (a b c d η : ℝ) :
    yCrit a b c d η = -Real.log (-(glapH1 a b c d η) / glapH3 a b c d) / alleeK1 a b c d := by rfl

/-- Positivity of `yCrit` under `k₁ > 0`, `h₃ > 0`, `h₁ < 0`, `h₁ + h₃ > 0`. -/
theorem yCrit_pos {a b c d η : ℝ} (hk1 : 0 < alleeK1 a b c d) (hh3 : 0 < glapH3 a b c d)
    (hh1 : glapH1 a b c d η < 0) (hsum : 0 < glapH1 a b c d η + glapH3 a b c d) :
    0 < yCrit a b c d η := by
  rw [yCrit_apply]
  exact div_pos (neg_pos.mpr (Real.log_neg (div_pos (neg_pos.mpr hh1) hh3)
    ((div_lt_one hh3).mpr (by linarith)))) hk1

/-- Equivalence `0 < h₁ + h₃ * exp (-k₁ * y) ↔ y < y_crit` when `k₁ > 0`, `h₃ > 0`, `h₁ < 0`. -/
theorem pos_h1_add_h3_exp_iff_lt_yCrit {a b c d η y : ℝ} (hk1 : 0 < alleeK1 a b c d)
    (hh3 : 0 < glapH3 a b c d) (hh1 : glapH1 a b c d η < 0) :
    0 < glapH1 a b c d η + glapH3 a b c d * Real.exp (-alleeK1 a b c d * y) ↔
      y < yCrit a b c d η := by
  have h1 : 0 < glapH1 a b c d η + glapH3 a b c d * Real.exp (-alleeK1 a b c d * y) ↔
      -(glapH1 a b c d η) / glapH3 a b c d < Real.exp (-alleeK1 a b c d * y) := by
    rw [div_lt_iff₀' hh3]; constructor <;> intro h <;> linarith
  rw [h1, ← Real.log_lt_iff_lt_exp (div_pos (neg_pos.mpr hh1) hh3), yCrit_apply, lt_div_iff₀' hk1]
  constructor <;> intro h <;> linarith

/-- `yCrit` is a root of `h₁ + h₃ * exp (-k₁ * y) = 0`. -/
theorem h1_add_h3_exp_yCrit {a b c d η : ℝ} (hk1 : alleeK1 a b c d ≠ 0)
    (hh3 : 0 < glapH3 a b c d) (hh1 : glapH1 a b c d η < 0) :
    glapH1 a b c d η + glapH3 a b c d * Real.exp (-alleeK1 a b c d * yCrit a b c d η) = 0 := by
  rw [yCrit_apply, show -alleeK1 a b c d *
      (-Real.log (-(glapH1 a b c d η) / glapH3 a b c d) / alleeK1 a b c d) =
      Real.log (-(glapH1 a b c d η) / glapH3 a b c d) by field_simp [hk1],
    Real.exp_log (div_pos (neg_pos.mpr hh1) hh3)]
  field_simp [hh3.ne']; ring

/-- Mean squared data-fitting objective `Q(r) = (1 / m) * ∑ i, (S₁(r(t_i)) - N_i^data)^2`. -/
noncomputable def dataObjectiveSq (a b c d η : ℝ) (r : ℝ → ℝ) (m : ℕ)
    (tData nData : Fin m → ℝ) : ℝ :=
  (m : ℝ)⁻¹ * ∑ i : Fin m, (alleeS1Var a b c d η (r (tData i)) - nData i) ^ 2
/-- Definitional unfolding lemma for `dataObjectiveSq`. -/
theorem dataObjectiveSq_def (a b c d η : ℝ) (r : ℝ → ℝ) (m : ℕ) (tData nData : Fin m → ℝ) :
    dataObjectiveSq a b c d η r m tData nData =
      (m : ℝ)⁻¹ * ∑ i : Fin m, (alleeS1Var a b c d η (r (tData i)) - nData i) ^ 2 := by rfl
/-- Pointwise evaluation formula for `dataObjectiveSq`. -/
@[grind =] theorem dataObjectiveSq_apply (a b c d η : ℝ) (r : ℝ → ℝ) (m : ℕ)
    (tData nData : Fin m → ℝ) : dataObjectiveSq a b c d η r m tData nData =
      (m : ℝ)⁻¹ * ∑ i : Fin m, (alleeS1Var a b c d η (r (tData i)) - nData i) ^ 2 := by rfl
/-- Empty-dataset evaluation `dataObjectiveSq ... 0 ... = 0`. -/
@[simp] theorem dataObjectiveSq_zero (a b c d η : ℝ) (r : ℝ → ℝ) (tData nData : Fin 0 → ℝ) :
    dataObjectiveSq a b c d η r 0 tData nData = 0 := by simp [dataObjectiveSq_apply]
/-- Nonnegativity of `dataObjectiveSq`. -/
theorem dataObjectiveSq_nonneg (a b c d η : ℝ) (r : ℝ → ℝ) (m : ℕ)
    (tData nData : Fin m → ℝ) : 0 ≤ dataObjectiveSq a b c d η r m tData nData :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Root-mean-square data-fitting objective `J(r) = √(Q(r))`. -/
noncomputable def dataObjective (a b c d η : ℝ) (r : ℝ → ℝ) (m : ℕ)
    (tData nData : Fin m → ℝ) : ℝ :=
  Real.sqrt (dataObjectiveSq a b c d η r m tData nData)
/-- Definitional unfolding lemma for `dataObjective`. -/
theorem dataObjective_def (a b c d η : ℝ) (r : ℝ → ℝ) (m : ℕ) (tData nData : Fin m → ℝ) :
    dataObjective a b c d η r m tData nData =
      Real.sqrt (dataObjectiveSq a b c d η r m tData nData) := by rfl
/-- Pointwise evaluation formula for `dataObjective`. -/
@[grind =] theorem dataObjective_apply (a b c d η : ℝ) (r : ℝ → ℝ) (m : ℕ)
    (tData nData : Fin m → ℝ) : dataObjective a b c d η r m tData nData =
      Real.sqrt (dataObjectiveSq a b c d η r m tData nData) := by rfl
/-- Empty-dataset evaluation `dataObjective ... 0 ... = 0`. -/
@[simp] theorem dataObjective_zero (a b c d η : ℝ) (r : ℝ → ℝ) (tData nData : Fin 0 → ℝ) :
    dataObjective a b c d η r 0 tData nData = 0 := by simp [dataObjective_apply]
/-- Nonnegativity of `dataObjective`. -/
theorem dataObjective_nonneg (a b c d η : ℝ) (r : ℝ → ℝ) (m : ℕ)
    (tData nData : Fin m → ℝ) : 0 ≤ dataObjective a b c d η r m tData nData := Real.sqrt_nonneg _
/-- Squaring `dataObjective` recovers `dataObjectiveSq`. -/
theorem dataObjective_sq (a b c d η : ℝ) (r : ℝ → ℝ) (m : ℕ) (tData nData : Fin m → ℝ) :
    dataObjective a b c d η r m tData nData ^ 2 = dataObjectiveSq a b c d η r m tData nData :=
  Real.sq_sqrt (dataObjectiveSq_nonneg a b c d η r m tData nData)

/-! ### 3. Admissibility, Continuity, and Finiteness of `S₁` -/

/-- Positivity `N₀(ρ) + d > 0` from `h₁ + h₃ * exp (-k₁ * ρ) > 0`. -/
theorem alleeN0Var_add_pos_of_exp_pos {a b c d η ρ : ℝ}
    (hdenom : 0 < glapH1 a b c d η + glapH3 a b c d * Real.exp (-alleeK1 a b c d * ρ)) :
    0 < alleeN0Var a b c d η ρ + d := by
  have hfac : glapH1 a b c d η * Real.exp (alleeK1 a b c d * ρ) + glapH3 a b c d =
      Real.exp (alleeK1 a b c d * ρ) *
        (glapH1 a b c d η + glapH3 a b c d * Real.exp (-alleeK1 a b c d * ρ)) := by
    rw [neg_mul, Real.exp_neg]; field_simp [Real.exp_ne_zero (alleeK1 a b c d * ρ)]
  rw [alleeN0Var_apply, add_assoc, ← glapH3_eq_glapH2_add, hfac]
  exact mul_pos (Real.exp_pos _) hdenom

/-- Positivity of the logarithmic argument `(h₁ + h₃ * exp (-k₁ * ρ)) / (h₁ + h₃)` in `N₁`. -/
theorem allee_log_arg_pos {a b c d η ρ : ℝ} (h0 : 0 < glapH1 a b c d η + glapH3 a b c d)
    (hdenom : 0 < glapH1 a b c d η + glapH3 a b c d * Real.exp (-alleeK1 a b c d * ρ)) :
    0 < (glapH1 a b c d η + glapH3 a b c d * Real.exp (-alleeK1 a b c d * ρ)) /
      (glapH1 a b c d η + glapH3 a b c d) := div_pos hdenom h0

/-- Continuity of `t ↦ N₀(r t)` on `[0, tf]`. -/
theorem continuousOn_alleeN0Var_comp {a b c d η tf : ℝ} {r : ℝ → ℝ}
    (hr : ContinuousOn r (Icc 0 tf)) :
    ContinuousOn (fun t ↦ alleeN0Var a b c d η (r t)) (Icc 0 tf) := by
  simp_rw [alleeN0Var_apply]
  exact (continuousOn_const.mul (continuousOn_const.mul hr).rexp).add continuousOn_const

/-- `C¹` regularity of `alleeS1Var` at any `ρ` with `h₁ + h₃ ≠ 0` and
`h₁ + h₃ * exp (-k₁ * ρ) ≠ 0`. -/
theorem contDiffAt_alleeS1Var {a b c d η ρ : ℝ} (h0 : glapH1 a b c d η + glapH3 a b c d ≠ 0)
    (hdenom : glapH1 a b c d η + glapH3 a b c d * Real.exp (-alleeK1 a b c d * ρ) ≠ 0) :
    ContDiffAt ℝ 1 (alleeS1Var a b c d η) ρ := by
  have hN0 : ContDiffAt ℝ 1 (alleeN0Var a b c d η) ρ := by
    rw [alleeN0Var_def]
    exact ((contDiff_const.mul ((contDiff_const.mul contDiff_id).exp)).add
      contDiff_const).contDiffAt
  rw [alleeS1Var_def]
  exact hN0.add (contDiffAt_alleeN1Var h0 hdenom)

/-- Continuity of `t ↦ N₁(r t)` on `[0, tf]`. -/
theorem continuousOn_alleeN1Var_comp {a b c d η tf : ℝ} {r : ℝ → ℝ}
    (hr : ContinuousOn r (Icc 0 tf)) (h0 : glapH1 a b c d η + glapH3 a b c d ≠ 0)
    (hdenom : ∀ t ∈ Icc (0 : ℝ) tf,
      glapH1 a b c d η + glapH3 a b c d * Real.exp (-alleeK1 a b c d * r t) ≠ 0) :
    ContinuousOn (fun t ↦ alleeN1Var a b c d η (r t)) (Icc 0 tf) := fun t ht ↦
  (contDiffAt_alleeN1Var h0 (hdenom t ht)).continuousAt.comp_continuousWithinAt (hr t ht)

/-- Continuity of `t ↦ S₁(r t)` on `[0, tf]`. -/
theorem continuousOn_alleeS1Var_comp {a b c d η tf : ℝ} {r : ℝ → ℝ}
    (hr : ContinuousOn r (Icc 0 tf)) (h0 : glapH1 a b c d η + glapH3 a b c d ≠ 0)
    (hdenom : ∀ t ∈ Icc (0 : ℝ) tf,
      glapH1 a b c d η + glapH3 a b c d * Real.exp (-alleeK1 a b c d * r t) ≠ 0) :
    ContinuousOn (fun t ↦ alleeS1Var a b c d η (r t)) (Icc 0 tf) := fun t ht ↦
  (contDiffAt_alleeS1Var h0 (hdenom t ht)).continuousAt.comp_continuousWithinAt (hr t ht)

/-- Explicit bound on `dataObjective` in terms of uniform bounds on `S₁ ∘ r` and `nData`. -/
theorem dataObjective_le_of_bdd {a b c d η : ℝ} {r : ℝ → ℝ} {m : ℕ}
    {tData nData : Fin m → ℝ} {M B : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hS : ∀ i : Fin m, |alleeS1Var a b c d η (r (tData i))| ≤ M)
    (hN : ∀ i : Fin m, |nData i| ≤ B) :
    dataObjective a b c d η r m tData nData ≤ M + B := by
  rw [dataObjective_apply, dataObjectiveSq_apply]
  refine (Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq (add_nonneg hM hB))
  have hsum : (∑ i : Fin m, (alleeS1Var a b c d η (r (tData i)) - nData i) ^ 2) ≤
      (m : ℝ) * (M + B) ^ 2 := by
    calc ∑ i : Fin m, (alleeS1Var a b c d η (r (tData i)) - nData i) ^ 2
        ≤ ∑ _i : Fin m, (M + B) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          have habs := (abs_sub _ _).trans (add_le_add (hS i) (hN i))
          simpa only [sq_abs] using sq_le_sq' (neg_le_of_abs_le habs) (le_of_abs_le habs)
      _ = (m : ℝ) * (M + B) ^ 2 := by simp
  rcases eq_or_ne m 0 with rfl | hm
  · simp [sq_nonneg]
  · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
    exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hm_pos.le)).trans_eq
      (inv_mul_cancel_left₀ hm_pos.ne' _)

/-- Admissibility implies positivity, continuity, and boundedness of `N₀ ∘ r`, `(N₀ ∘ r + d)⁻¹`,
`N₁ ∘ r`, `S₁ ∘ r` on `[0, tf]`, together with explicit finiteness of `dataObjective`. -/
theorem admissibility_finiteness_S1 {a b c d η tf : ℝ} {r : ℝ → ℝ} (m : ℕ)
    (tData nData : Fin m → ℝ) (htf : 0 ≤ tf) (hr_cont : ContinuousOn r (Icc 0 tf))
    (h0 : 0 < glapH1 a b c d η + glapH3 a b c d)
    (hdenom : ∀ t ∈ Icc (0 : ℝ) tf,
      0 < glapH1 a b c d η + glapH3 a b c d * Real.exp (-alleeK1 a b c d * r t))
    (htData : ∀ i : Fin m, tData i ∈ Icc 0 tf) :
    (∀ t ∈ Icc (0 : ℝ) tf, 0 < alleeN0Var a b c d η (r t) + d) ∧
    (∃ m₀ > 0, ∀ t ∈ Icc (0 : ℝ) tf, m₀ ≤ alleeN0Var a b c d η (r t) + d) ∧
    (∀ t ∈ Icc (0 : ℝ) tf, 0 < (glapH1 a b c d η +
      glapH3 a b c d * Real.exp (-alleeK1 a b c d * r t)) / (glapH1 a b c d η + glapH3 a b c d)) ∧
    ContinuousOn (fun t ↦ alleeN0Var a b c d η (r t)) (Icc 0 tf) ∧
    ContinuousOn (fun t ↦ (alleeN0Var a b c d η (r t) + d)⁻¹) (Icc 0 tf) ∧
    ContinuousOn (fun t ↦ alleeN1Var a b c d η (r t)) (Icc 0 tf) ∧
    ContinuousOn (fun t ↦ alleeS1Var a b c d η (r t)) (Icc 0 tf) ∧
    BddAbove ((fun t ↦ |alleeN0Var a b c d η (r t)|) '' Icc 0 tf) ∧
    BddAbove ((fun t ↦ (alleeN0Var a b c d η (r t) + d)⁻¹) '' Icc 0 tf) ∧
    BddAbove ((fun t ↦ |alleeN1Var a b c d η (r t)|) '' Icc 0 tf) ∧
    BddAbove ((fun t ↦ |alleeS1Var a b c d η (r t)|) '' Icc 0 tf) ∧
    0 ≤ dataObjective a b c d η r m tData nData ∧
    ∃ M ≥ 0, (∀ t ∈ Icc (0 : ℝ) tf, |alleeS1Var a b c d η (r t)| ≤ M) ∧
      dataObjective a b c d η r m tData nData ≤ M + ∑ i : Fin m, |nData i| := by
  have hpos : ∀ t ∈ Icc (0 : ℝ) tf, 0 < alleeN0Var a b c d η (r t) + d :=
    fun t ht ↦ alleeN0Var_add_pos_of_exp_pos (hdenom t ht)
  have hcontN0 : ContinuousOn (fun t ↦ alleeN0Var a b c d η (r t)) (Icc 0 tf) :=
    continuousOn_alleeN0Var_comp hr_cont
  have hcontAdd := hcontN0.add (continuousOn_const (c := d))
  have hcontInv := hcontAdd.inv₀ fun t ht ↦ (hpos t ht).ne'
  have hcontN1 := continuousOn_alleeN1Var_comp hr_cont h0.ne' fun t ht ↦ (hdenom t ht).ne'
  have hcontS1 := continuousOn_alleeS1Var_comp hr_cont h0.ne' fun t ht ↦ (hdenom t ht).ne'
  obtain ⟨tMin, htMin, hMin⟩ := isCompact_Icc.exists_isMinOn ⟨0, le_rfl, htf⟩ hcontAdd
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcontS1
  have hM_le : ∀ t ∈ Icc (0 : ℝ) tf, |alleeS1Var a b c d η (r t)| ≤ max M 0 := fun t ht ↦
    le_trans (by simpa only [Real.norm_eq_abs] using hM t ht) (le_max_left M 0)
  refine ⟨hpos, ⟨_, hpos tMin htMin, fun _ ht ↦ hMin ht⟩,
    fun t ht ↦ allee_log_arg_pos h0 (hdenom t ht), hcontN0, hcontInv, hcontN1, hcontS1,
    isCompact_Icc.bddAbove_image hcontN0.abs, isCompact_Icc.bddAbove_image hcontInv,
    isCompact_Icc.bddAbove_image hcontN1.abs, isCompact_Icc.bddAbove_image hcontS1.abs,
    dataObjective_nonneg a b c d η r m tData nData, max M 0, le_max_right M 0, hM_le,
    dataObjective_le_of_bdd (le_max_right M 0) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      (fun i ↦ hM_le (tData i) (htData i))
      fun i ↦ Finset.single_le_sum (fun j _ ↦ abs_nonneg (nData j)) (Finset.mem_univ i)⟩

/-- Specialization of `admissibility_finiteness_S1` to `paramMuTimeScale z μ` under
`IsParamAdmissible`. -/
theorem admissibility_finiteness_S1_paramMuTimeScale {a b c d η μ tf : ℝ} {z : Fin 4 → ℝ}
    (m : ℕ) (tData nData : Fin m → ℝ) (htf : 0 ≤ tf)
    (hadm : IsParamAdmissible a b c d η z μ tf) (htData : ∀ i : Fin m, tData i ∈ Icc 0 tf) :
    (∀ t ∈ Icc (0 : ℝ) tf, 0 < alleeN0Var a b c d η (paramMuTimeScale z μ t) + d) ∧
    (∃ m₀ > 0, ∀ t ∈ Icc (0 : ℝ) tf, m₀ ≤ alleeN0Var a b c d η (paramMuTimeScale z μ t) + d) ∧
    (∀ t ∈ Icc (0 : ℝ) tf, 0 < (glapH1 a b c d η +
      glapH3 a b c d * Real.exp (-alleeK1 a b c d * paramMuTimeScale z μ t)) /
        (glapH1 a b c d η + glapH3 a b c d)) ∧
    ContinuousOn (fun t ↦ alleeN0Var a b c d η (paramMuTimeScale z μ t)) (Icc 0 tf) ∧
    ContinuousOn (fun t ↦ (alleeN0Var a b c d η (paramMuTimeScale z μ t) + d)⁻¹) (Icc 0 tf) ∧
    ContinuousOn (fun t ↦ alleeN1Var a b c d η (paramMuTimeScale z μ t)) (Icc 0 tf) ∧
    ContinuousOn (fun t ↦ alleeS1Var a b c d η (paramMuTimeScale z μ t)) (Icc 0 tf) ∧
    BddAbove ((fun t ↦ |alleeN0Var a b c d η (paramMuTimeScale z μ t)|) '' Icc 0 tf) ∧
    BddAbove ((fun t ↦ (alleeN0Var a b c d η (paramMuTimeScale z μ t) + d)⁻¹) '' Icc 0 tf) ∧
    BddAbove ((fun t ↦ |alleeN1Var a b c d η (paramMuTimeScale z μ t)|) '' Icc 0 tf) ∧
    BddAbove ((fun t ↦ |alleeS1Var a b c d η (paramMuTimeScale z μ t)|) '' Icc 0 tf) ∧
    0 ≤ dataObjective a b c d η (paramMuTimeScale z μ) m tData nData ∧
    ∃ M ≥ 0, (∀ t ∈ Icc (0 : ℝ) tf, |alleeS1Var a b c d η (paramMuTimeScale z μ t)| ≤ M) ∧
      dataObjective a b c d η (paramMuTimeScale z μ) m tData nData ≤
        M + ∑ i : Fin m, |nData i| :=
  admissibility_finiteness_S1 m tData nData htf hadm.continuousOn_paramMuTimeScale
    (hadm.h1_add_h3_pos htf) hadm.2.2.2 htData

/-! ### 4. Automatic Continuity and Existence of Admissible Minimizers -/

/-- Automatic `C¹` regularity of `z ↦ S₁(y_{μ, z}(t))` at any admissible `(z, μ)` for
`t ∈ [0, tf]`. -/
theorem contDiffAt_alleeS1Var_comp_paramMuTimeScale {a b c d η μ tf t : ℝ} {z : Fin 4 → ℝ}
    (htf : 0 ≤ tf) (hadm : IsParamAdmissible a b c d η z μ tf) (ht : t ∈ Icc (0 : ℝ) tf) :
    ContDiffAt ℝ 1 (fun w : Fin 4 → ℝ ↦ alleeS1Var a b c d η (paramMuTimeScale w μ t)) z := by
  have hS := contDiffAt_alleeS1Var (hadm.h1_add_h3_pos htf).ne' (hadm.2.2.2 t ht).ne'
  rcases hadm with ⟨⟨_, hα1, hσ, hc, hp⟩, _, haff, _⟩
  exact hS.comp z (contDiffAt_paramMuTimeScale hα1.ne hc hp hσ.ne' (haff t ht).ne')

/-- Automatic continuity of `z ↦ S₁(y_{μ, z}(t))` on any admissible parameter set. -/
theorem continuousAt_alleeS1Var_comp_paramMuTimeScale {a b c d η μ tf t : ℝ} {z : Fin 4 → ℝ}
    (htf : 0 ≤ tf) (hadm : IsParamAdmissible a b c d η z μ tf) (ht : t ∈ Icc (0 : ℝ) tf) :
    ContinuousAt (fun w : Fin 4 → ℝ ↦ alleeS1Var a b c d η (paramMuTimeScale w μ t)) z :=
  (contDiffAt_alleeS1Var_comp_paramMuTimeScale htf hadm ht).continuousAt

/-- Existence of a minimizer of `dataObjective` over a nonempty compact subset `K` for a general
parameterized transformed variable `r : P → ℝ → ℝ` with continuous evaluations `p ↦ r p (t_i)`. -/
theorem admissible_minimizer {P : Type*} [TopologicalSpace P] {a b c d η tf : ℝ}
    {r : P → ℝ → ℝ} {K : Set P} (m : ℕ) (tData nData : Fin m → ℝ) (htf : 0 ≤ tf)
    (hK_ne : K.Nonempty) (hK_comp : IsCompact K)
    (hr_cont_t : ∀ p ∈ K, ContinuousOn (r p) (Icc 0 tf))
    (hr_cont_p : ∀ i : Fin m, ContinuousOn (fun p ↦ r p (tData i)) K)
    (h0 : 0 < glapH1 a b c d η + glapH3 a b c d)
    (hdenom : ∀ p ∈ K, ∀ t ∈ Icc (0 : ℝ) tf,
      0 < glapH1 a b c d η + glapH3 a b c d * Real.exp (-alleeK1 a b c d * r p t))
    (htData : ∀ i : Fin m, tData i ∈ Icc 0 tf) :
    ∃ pStar ∈ K, IsMinOn (fun p ↦ dataObjective a b c d η (r p) m tData nData) K pStar ∧
      ContinuousOn (fun t ↦ alleeS1Var a b c d η (r pStar t)) (Icc 0 tf) ∧
      BddAbove ((fun t ↦ |alleeS1Var a b c d η (r pStar t)|) '' Icc 0 tf) ∧
      ∃ M ≥ 0, (∀ t ∈ Icc (0 : ℝ) tf, |alleeS1Var a b c d η (r pStar t)| ≤ M) ∧
        dataObjective a b c d η (r pStar) m tData nData ≤ M + ∑ i : Fin m, |nData i| := by
  have hS (i : Fin m) : ContinuousOn (fun p ↦ alleeS1Var a b c d η (r p (tData i))) K :=
    fun p hp ↦ (contDiffAt_alleeS1Var h0.ne'
      (hdenom p hp (tData i) (htData i)).ne').continuousAt.comp_continuousWithinAt
      (f := fun q ↦ r q (tData i)) (hr_cont_p i p hp)
  have hQ : ContinuousOn (fun p ↦ dataObjectiveSq a b c d η (r p) m tData nData) K := by
    simp_rw [dataObjectiveSq_def]
    refine continuousOn_const.mul (Finset.induction (by simp [continuousOn_const])
      (fun i s his ih ↦ by
        simp only [Finset.sum_insert his]
        exact (((hS i).sub continuousOn_const).pow 2).add ih) Finset.univ)
  obtain ⟨pStar, hpStar, hmin⟩ := hK_comp.exists_isMinOn hK_ne hQ.sqrt
  have hfin := admissibility_finiteness_S1 m tData nData htf (hr_cont_t pStar hpStar) h0
    (hdenom pStar hpStar) htData
  exact ⟨pStar, hpStar, hmin, hfin.2.2.2.2.2.2.1, hfin.2.2.2.2.2.2.2.2.2.2.1,
    hfin.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-- Existence of a minimizer of `dataObjective` over any nonempty compact admissible subset
`K ⊆ {z | IsParamAdmissible a b c d η z μ tf}`, with automatic parameter continuity. -/
theorem admissible_minimizer_paramMuTimeScale {a b c d η μ tf : ℝ} {K : Set (Fin 4 → ℝ)}
    (m : ℕ) (tData nData : Fin m → ℝ) (htf : 0 ≤ tf) (hK_ne : K.Nonempty)
    (hK_comp : IsCompact K) (hK_adm : K ⊆ {z : Fin 4 → ℝ | IsParamAdmissible a b c d η z μ tf})
    (htData : ∀ i : Fin m, tData i ∈ Icc 0 tf) :
    ∃ zStar ∈ K,
      IsMinOn (fun z ↦ dataObjective a b c d η (paramMuTimeScale z μ) m tData nData) K zStar ∧
      ContinuousOn (fun t ↦ alleeS1Var a b c d η (paramMuTimeScale zStar μ t)) (Icc 0 tf) ∧
      BddAbove ((fun t ↦ |alleeS1Var a b c d η (paramMuTimeScale zStar μ t)|) '' Icc 0 tf) ∧
      ∃ M ≥ 0, (∀ t ∈ Icc (0 : ℝ) tf, |alleeS1Var a b c d η (paramMuTimeScale zStar μ t)| ≤ M) ∧
        dataObjective a b c d η (paramMuTimeScale zStar μ) m tData nData ≤
          M + ∑ i : Fin m, |nData i| := by
  have ⟨z₀, hz₀⟩ := hK_ne
  refine admissible_minimizer m tData nData htf hK_ne hK_comp
    (fun z hz ↦ (hK_adm hz).continuousOn_paramMuTimeScale)
    (fun i z hz ↦ ?_) ((hK_adm hz₀).h1_add_h3_pos htf) (fun z hz ↦ (hK_adm hz).2.2.2) htData
  obtain ⟨⟨_, hα1, hσ, hc, hp⟩, _, haff, _⟩ := hK_adm hz
  exact (contDiffAt_paramMuTimeScale hα1.ne hc hp hσ.ne'
    (haff (tData i) (htData i)).ne').continuousAt.continuousWithinAt

/-! ### 5. Exact Admissible Region for the Parametric Kernel -/

/-- Equivalent `σ`-threshold characterization `y_{μ, z}(tf) < y_crit ↔ (Ω / y_crit)^(1-α)⁻¹ < σ`
under `0 < tf`, `IsParamRegime z`, `0 < μ`, and `0 < 1 + c * (1 - α) * (tf / μ)`. -/
theorem paramMuTimeScale_lt_yCrit_iff {a b c d η μ tf : ℝ} {z : Fin 4 → ℝ} (htf : 0 < tf)
    (hz : IsParamRegime z) (hμ : 0 < μ) (hk1 : 0 < alleeK1 a b c d)
    (hh3 : 0 < glapH3 a b c d) (hh1 : glapH1 a b c d η < 0)
    (hsum : 0 < glapH1 a b c d η + glapH3 a b c d)
    (haff : 0 < 1 + z 1 * (1 - z 0) * (tf / μ)) :
    paramMuTimeScale z μ tf < yCrit a b c d η ↔
      (paramOmega z μ tf / yCrit a b c d η) ^ (1 - z 0)⁻¹ < z 2 := by
  obtain ⟨_, hα1, hσ, hc, hp⟩ := hz
  have h1α : 0 < 1 - z 0 := sub_pos.mpr hα1
  have hyCrit : 0 < yCrit a b c d η := yCrit_pos hk1 hh3 hh1 hsum
  have hΩ : 0 < paramOmega z μ tf := paramOmega_pos htf hα1.ne hc hp hμ.ne' haff
  have hσpow : 0 < z 2 ^ (1 - z 0) := Real.rpow_pos_of_pos hσ _
  rw [paramMuTimeScale_eq_sigma_mul_paramOmega, show z 0 - 1 = -(1 - z 0) by ring,
    Real.rpow_neg hσ.le, inv_mul_eq_div, div_lt_iff₀ hσpow, ← div_lt_iff₀' hyCrit,
    ← Real.rpow_lt_rpow_iff (div_pos hΩ hyCrit).le hσpow.le (inv_pos.mpr h1α),
    Real.rpow_rpow_inv hσ.le h1α.ne']

/-- Exact characterization of the parametric admissible region on `[0, tf]` (`0 < tf`). -/
theorem admissible_region_parametric_kernel {a b c d η μ tf : ℝ} {z : Fin 4 → ℝ}
    (htf : 0 < tf) (hz : IsParamRegime z) (hμ : 0 < μ) (hk1 : 0 < alleeK1 a b c d)
    (hh3 : 0 < glapH3 a b c d) (hh1 : glapH1 a b c d η < 0)
    (hsum : 0 < glapH1 a b c d η + glapH3 a b c d) :
    0 < yCrit a b c d η ∧
    (IsParamAdmissible a b c d η z μ tf ↔
      0 < 1 + z 1 * (1 - z 0) * (tf / μ) ∧ paramMuTimeScale z μ tf < yCrit a b c d η) ∧
    paramMuTimeScale z μ tf = z 2 ^ (z 0 - 1) * paramOmega z μ tf ∧
    (0 < 1 + z 1 * (1 - z 0) * (tf / μ) → 0 < paramOmega z μ tf ∧
      (paramMuTimeScale z μ tf < yCrit a b c d η ↔
        (paramOmega z μ tf / yCrit a b c d η) ^ (1 - z 0)⁻¹ < z 2)) := by
  have hyCrit : 0 < yCrit a b c d η := yCrit_pos hk1 hh3 hh1 hsum
  have ⟨_, hα1, hσ, hc, hp⟩ := hz
  have hiff : IsParamAdmissible a b c d η z μ tf ↔
      0 < 1 + z 1 * (1 - z 0) * (tf / μ) ∧ paramMuTimeScale z μ tf < yCrit a b c d η := by
    rw [isParamAdmissible_iff]
    refine ⟨fun ⟨_, _, haff, hlog⟩ ↦ ⟨haff tf ⟨htf.le, le_rfl⟩,
      (pos_h1_add_h3_exp_iff_lt_yCrit hk1 hh3 hh1).mp (hlog tf ⟨htf.le, le_rfl⟩)⟩,
      fun ⟨haff_tf, hy_tf⟩ ↦ ?_⟩
    have haff_all :=
      (forall_Icc_one_add_pos_iff (c := z 1) (a := z 0) (μ := μ) htf.le).mpr haff_tf
    have hmono := strictMonoOn_paramMuTimeScale hα1.ne hc hp hσ hμ.ne' haff_all
    refine ⟨hz, hμ, haff_all, fun t ht ↦ ?_⟩
    rw [pos_h1_add_h3_exp_iff_lt_yCrit hk1 hh3 hh1]
    exact (hmono.monotoneOn ht ⟨htf.le, le_rfl⟩ ht.2).trans_lt hy_tf
  exact ⟨hyCrit, hiff, paramMuTimeScale_eq_sigma_mul_paramOmega z μ tf, fun haff ↦
    ⟨paramOmega_pos htf hα1.ne hc hp hμ.ne' haff,
      paramMuTimeScale_lt_yCrit_iff htf hz hμ hk1 hh3 hh1 hsum haff⟩⟩

/-! ### 6. Openness of the Admissible Set and Interior First-Order Optimality -/

/-- The admissible parameter set `{z : Fin 4 → ℝ | IsParamAdmissible a b c d η z μ tf}` is open
in `Fin 4 → ℝ`. -/
theorem isOpen_paramAdmissibleSet (a b c d η μ tf : ℝ) :
    IsOpen {z : Fin 4 → ℝ | IsParamAdmissible a b c d η z μ tf} := by
  by_cases hμ : 0 < μ
  · have hopenReg : IsOpen {z : Fin 4 → ℝ | IsParamRegime z} := by
      simpa only [isParamRegime_def, ofPred_and] using
        (isOpen_lt continuous_const (continuous_apply 0)).inter
        ((isOpen_lt (continuous_apply 0) continuous_const).inter
        ((isOpen_lt continuous_const (continuous_apply 2)).inter
        ((isOpen_ne_fun (continuous_apply 1) continuous_const).inter
         (isOpen_ne_fun (continuous_apply 3) continuous_const))))
    by_cases htf : 0 ≤ tf
    · rw [isOpen_iff_mem_nhds]; intro z hz
      have hF : ∀ t : ↥(Icc (0 : ℝ) tf), ∃ U V,
          z ∈ U ∧ IsOpen U ∧ t.1 ∈ V ∧ IsOpen V ∧ ∀ w ∈ U, ∀ s ∈ V, 0 < glapH1 a b c d η +
            glapH3 a b c d * Real.exp (-alleeK1 a b c d * paramMuTimeScale w μ s) := fun t ↦ by
        obtain ⟨⟨_, hα1, hσ, hc, hp⟩, _, haff, hlog⟩ := hz
        have hcont : ContinuousAt (fun q : (Fin 4 → ℝ) × ℝ ↦ glapH1 a b c d η +
            glapH3 a b c d * Real.exp (-alleeK1 a b c d * paramMuTimeScale q.1 μ q.2)) (z, t.1) :=
          continuousAt_const.add (continuousAt_const.mul ((continuousAt_const.mul
            (continuousAt_paramMuTimeScale_prod hα1.ne hc hp hσ.ne' (haff t.1 t.2).ne')).rexp))
        rcases mem_nhds_prod_iff'.mp (hcont (isOpen_Ioi.mem_nhds (hlog t.1 t.2))) with
          ⟨U, V, hUo, hzU, hVo, htV, hUV⟩
        exact ⟨U, V, hzU, hUo, htV, hVo, fun w hw s hs ↦ hUV (mk_mem_prod hw hs)⟩
      choose U V hzU hU_open htV hV_open hUV using hF
      obtain ⟨s, hs⟩ := isCompact_Icc.elim_finite_subcover (fun t : ↥(Icc (0 : ℝ) tf) ↦ V t)
        hV_open fun t ht ↦ mem_iUnion.mpr ⟨⟨t, ht⟩, htV ⟨t, ht⟩⟩
      refine mem_nhds_iff.mpr ⟨{w | IsParamRegime w} ∩
          {w | 0 < 1 + w 1 * (1 - w 0) * (tf / μ)} ∩ ⋂ t ∈ s, U t, fun w hw ↦ ⟨hw.1.1, hμ,
            (forall_Icc_one_add_pos_iff htf).mpr hw.1.2, fun t ht ↦ by
              rcases mem_iUnion₂.mp (hs ht) with ⟨t₀, ht₀s, htV₀⟩
              exact hUV t₀ w (mem_iInter₂.mp hw.2 t₀ ht₀s) t htV₀⟩,
          (hopenReg.inter (isOpen_lt continuous_const (by fun_prop))).inter
            (isOpen_biInter_finset fun _ _ ↦ hU_open _),
          ⟨⟨hz.1, hz.2.2.1 tf ⟨htf, le_rfl⟩⟩, mem_iInter₂.mpr fun t _ ↦ hzU t⟩⟩
    · convert hopenReg using 1
      ext z; simp [isParamAdmissible_iff, hμ, Icc_eq_empty (not_le.mpr (lt_of_not_ge htf))]
  · convert isOpen_empty using 1; ext z; simp [isParamAdmissible_iff, hμ]

/-- Explicit `HasFDerivAt` chain-rule formula for the squared least-squares objective `Q_μ` at any
admissible parameter vector `z`. -/
theorem hasFDerivAt_dataObjectiveSq_paramMuTimeScale {a b c d η μ tf : ℝ} {z : Fin 4 → ℝ}
    (m : ℕ) (tData nData : Fin m → ℝ) (htf : 0 ≤ tf)
    (hadm : IsParamAdmissible a b c d η z μ tf) (htData : ∀ i : Fin m, tData i ∈ Icc 0 tf) :
    HasFDerivAt (fun w ↦ dataObjectiveSq a b c d η (paramMuTimeScale w μ) m tData nData)
      ((2 / (m : ℝ)) • ∑ i : Fin m,
        ((alleeS1Var a b c d η (paramMuTimeScale z μ (tData i)) - nData i) *
          deriv (alleeS1Var a b c d η) (paramMuTimeScale z μ (tData i))) •
            fderiv ℝ (fun w ↦ paramMuTimeScale w μ (tData i)) z) z := by
  have h0 := (hadm.h1_add_h3_pos htf).ne'
  obtain ⟨⟨_, hα1, hσ, hc, hp⟩, _, haff, hlog⟩ := hadm
  have hterm : ∀ i ∈ Finset.univ, HasFDerivAt
      (fun w ↦ (alleeS1Var a b c d η (paramMuTimeScale w μ (tData i)) - nData i) ^ 2)
      ((2 * ((alleeS1Var a b c d η (paramMuTimeScale z μ (tData i)) - nData i) *
        deriv (alleeS1Var a b c d η) (paramMuTimeScale z μ (tData i)))) •
          fderiv ℝ (fun w ↦ paramMuTimeScale w μ (tData i)) z) z := fun i _ ↦ by
    have hy := differentiableAt_paramMuTimeScale hα1.ne hc hp hσ.ne'
      (haff (tData i) (htData i)).ne'
    have hS := contDiffAt_alleeS1Var h0 (hlog (tData i) (htData i)).ne'
    refine ((hasDerivAt_pow 2 _).comp_hasFDerivAt z ((hS.differentiableAt_one.hasDerivAt
      |>.comp_hasFDerivAt z hy.hasFDerivAt).sub_const (nData i))).congr_fderiv ?_
    rw [smul_smul]; congr 1; norm_num; ring
  have hscaled := (HasFDerivAt.sum hterm).const_smul (m : ℝ)⁻¹
  simp_rw [Finset.sum_fn, dataObjectiveSq_def] at hscaled ⊢
  exact hscaled.congr_fderiv (by
    rw [Finset.smul_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [smul_smul, smul_smul]; congr 1; ring)

/-- Differentiability of `Q_μ` at any admissible `z`. -/
theorem differentiableAt_dataObjectiveSq_paramMuTimeScale {a b c d η μ tf : ℝ} {z : Fin 4 → ℝ}
    (m : ℕ) (tData nData : Fin m → ℝ) (htf : 0 ≤ tf)
    (hadm : IsParamAdmissible a b c d η z μ tf) (htData : ∀ i : Fin m, tData i ∈ Icc 0 tf) :
    DifferentiableAt ℝ
      (fun w ↦ dataObjectiveSq a b c d η (paramMuTimeScale w μ) m tData nData) z :=
  (hasFDerivAt_dataObjectiveSq_paramMuTimeScale m tData nData htf hadm htData).differentiableAt

/-- First-order interior optimality conditions for a local minimizer `zStar` of the squared
least-squares objective `Q_μ`. -/
theorem interior_optimality_transform_region {a b c d η μ tf : ℝ} {zStar : Fin 4 → ℝ}
    (m : ℕ) (tData nData : Fin m → ℝ) (htf : 0 ≤ tf)
    (hadm : IsParamAdmissible a b c d η zStar μ tf) (htData : ∀ i : Fin m, tData i ∈ Icc 0 tf)
    (hmin : IsLocalMin
      (fun z ↦ dataObjectiveSq a b c d η (paramMuTimeScale z μ) m tData nData) zStar) :
    fderiv ℝ (fun z ↦ dataObjectiveSq a b c d η (paramMuTimeScale z μ) m tData nData) zStar = 0 ∧
      (∀ ϑ : Fin 4, fderiv ℝ (fun z ↦
        dataObjectiveSq a b c d η (paramMuTimeScale z μ) m tData nData) zStar
          (Pi.single ϑ 1) = 0) ∧
      (∀ ϑ : Fin 4, ∑ i : Fin m,
        (alleeS1Var a b c d η (paramMuTimeScale zStar μ (tData i)) - nData i) *
          deriv (alleeS1Var a b c d η) (paramMuTimeScale zStar μ (tData i)) *
            fderiv ℝ (fun z ↦ paramMuTimeScale z μ (tData i)) zStar (Pi.single ϑ 1) = 0) := by
  have hfderiv := hmin.fderiv_eq_zero
  refine ⟨hfderiv, fun ϑ ↦ by simp [hfderiv], fun ϑ ↦ ?_⟩
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · have hfd :=
      (hasFDerivAt_dataObjectiveSq_paramMuTimeScale m tData nData htf hadm htData).fderiv
    rw [hfderiv] at hfd
    have heval := congrArg (fun L : (Fin 4 → ℝ) →L[ℝ] ℝ ↦ L (Pi.single ϑ 1)) hfd.symm
    simp only [zero_apply, smul_apply, sum_apply, smul_eq_mul] at heval
    simpa only [← mul_assoc] using
      (mul_eq_zero.mp heval).resolve_left (div_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr hm))

/-- Variant of `interior_optimality_transform_region` starting from a constrained local minimizer
within `D_μ = {z | IsParamAdmissible a b c d η z μ tf}`, using openness of `D_μ`. -/
theorem interior_optimality_transform_region_within {a b c d η μ tf : ℝ} {zStar : Fin 4 → ℝ}
    (m : ℕ) (tData nData : Fin m → ℝ) (htf : 0 ≤ tf)
    (hadm : IsParamAdmissible a b c d η zStar μ tf) (htData : ∀ i : Fin m, tData i ∈ Icc 0 tf)
    (hmin : IsMinFilter
      (fun z ↦ dataObjectiveSq a b c d η (paramMuTimeScale z μ) m tData nData)
      (𝓝[{z : Fin 4 → ℝ | IsParamAdmissible a b c d η z μ tf}] zStar) zStar) :
    fderiv ℝ (fun z ↦ dataObjectiveSq a b c d η (paramMuTimeScale z μ) m tData nData) zStar = 0 ∧
      (∀ ϑ : Fin 4, fderiv ℝ (fun z ↦
        dataObjectiveSq a b c d η (paramMuTimeScale z μ) m tData nData) zStar
          (Pi.single ϑ 1) = 0) ∧
      (∀ ϑ : Fin 4, ∑ i : Fin m,
        (alleeS1Var a b c d η (paramMuTimeScale zStar μ (tData i)) - nData i) *
          deriv (alleeS1Var a b c d η) (paramMuTimeScale zStar μ (tData i)) *
            fderiv ℝ (fun z ↦ paramMuTimeScale z μ (tData i)) zStar (Pi.single ϑ 1) = 0) :=
  interior_optimality_transform_region m tData nData htf hadm htData (by
    rwa [IsLocalMin, ← (isOpen_paramAdmissibleSet a b c d η μ tf).nhdsWithin_eq hadm])

/-- Global minimizer equivalence between `J = √Q` and `Q` on any set `K`. -/
theorem isMinOn_dataObjective_iff {P : Type*} {a b c d η : ℝ} {r : P → ℝ → ℝ} (m : ℕ)
    (tData nData : Fin m → ℝ) (K : Set P) (pStar : P) :
    IsMinOn (fun p ↦ dataObjective a b c d η (r p) m tData nData) K pStar ↔
      IsMinOn (fun p ↦ dataObjectiveSq a b c d η (r p) m tData nData) K pStar := by
  simp only [IsMinOn, IsMinFilter, eventually_principal, dataObjective_apply]
  exact ⟨fun h p hp ↦ (Real.sqrt_le_sqrt_iff (dataObjectiveSq_nonneg ..)).mp (h p hp),
    fun h p hp ↦ Real.sqrt_le_sqrt (h p hp)⟩

/-- Local minimizer equivalence between `J = √Q` and `Q`. -/
theorem isLocalMin_dataObjective_iff {P : Type*} [TopologicalSpace P] {a b c d η : ℝ}
    {r : P → ℝ → ℝ} (m : ℕ) (tData nData : Fin m → ℝ) (pStar : P) :
    IsLocalMin (fun p ↦ dataObjective a b c d η (r p) m tData nData) pStar ↔
      IsLocalMin (fun p ↦ dataObjectiveSq a b c d η (r p) m tData nData) pStar := by
  simp only [IsLocalMin, IsMinFilter, dataObjective_apply]
  exact ⟨fun h ↦ h.mono fun p hp ↦ (Real.sqrt_le_sqrt_iff (dataObjectiveSq_nonneg ..)).mp hp,
    fun h ↦ h.mono fun p hp ↦ Real.sqrt_le_sqrt hp⟩

/-- When `Q_μ(z) > 0`, `J_μ = √Q_μ` is differentiable at `z` with
`fderiv ℝ J_μ z = (2 * J_μ z)⁻¹ • fderiv ℝ Q_μ z`. -/
theorem hasFDerivAt_dataObjective_of_pos {a b c d η μ tf : ℝ} {z : Fin 4 → ℝ} (m : ℕ)
    (tData nData : Fin m → ℝ) (htf : 0 ≤ tf) (hadm : IsParamAdmissible a b c d η z μ tf)
    (htData : ∀ i : Fin m, tData i ∈ Icc 0 tf)
    (hpos : 0 < dataObjectiveSq a b c d η (paramMuTimeScale z μ) m tData nData) :
    HasFDerivAt (fun w ↦ dataObjective a b c d η (paramMuTimeScale w μ) m tData nData)
      ((2 * dataObjective a b c d η (paramMuTimeScale z μ) m tData nData)⁻¹ •
        fderiv ℝ (fun w ↦ dataObjectiveSq a b c d η (paramMuTimeScale w μ) m tData nData) z) z :=
  by simpa only [Function.comp_def, dataObjective_def, one_div] using
    (Real.hasDerivAt_sqrt hpos.ne').comp_hasFDerivAt z
      (hasFDerivAt_dataObjectiveSq_paramMuTimeScale m tData nData
        htf hadm htData).differentiableAt.hasFDerivAt

/-- When `Q_μ(z*) > 0`, `IsLocalMin J_μ z*` and `IsLocalMin Q_μ z*` coincide and yield
`fderiv ℝ J_μ z* = 0`. -/
theorem isLocalMin_dataObjective_of_pos {a b c d η μ tf : ℝ} {zStar : Fin 4 → ℝ} (m : ℕ)
    (tData nData : Fin m → ℝ) (htf : 0 ≤ tf) (hadm : IsParamAdmissible a b c d η zStar μ tf)
    (htData : ∀ i : Fin m, tData i ∈ Icc 0 tf)
    (hpos : 0 < dataObjectiveSq a b c d η (paramMuTimeScale zStar μ) m tData nData) :
    (IsLocalMin (fun z ↦ dataObjective a b c d η (paramMuTimeScale z μ) m tData nData) zStar ↔
      IsLocalMin (fun z ↦ dataObjectiveSq a b c d η (paramMuTimeScale z μ) m tData nData) zStar) ∧
    (IsLocalMin (fun z ↦ dataObjective a b c d η (paramMuTimeScale z μ) m tData nData) zStar →
      fderiv ℝ (fun z ↦
        dataObjective a b c d η (paramMuTimeScale z μ) m tData nData) zStar = 0) :=
  ⟨isLocalMin_dataObjective_iff m tData nData zStar, fun hmin ↦ by
    have hfd := (hasFDerivAt_dataObjective_of_pos m tData nData htf hadm htData hpos).fderiv
    have h0 := (isLocalMin_dataObjective_iff m tData nData zStar).mp hmin |>.fderiv_eq_zero
    rw [h0, smul_zero] at hfd; exact hfd⟩

end Papers.arxiv_2606_18291
