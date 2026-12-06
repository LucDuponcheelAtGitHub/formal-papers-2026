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

public import Papers.arxiv_2606_18291.AdmissibilityOptimality
public import Papers.arxiv_2606_18291.LogisticAlleeGLAP
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.UniformSpace.CompactConvergence

/-!
# Banach Fixed-Point Convergence and Adomian Consistency for the Transformed Model

Formalizes the Banach fixed-point framework for the transformed Volterra correction equation on
$R_z = [0, r_{\max}]$, recovery of the transformed logistic--Allee ODE, uniform Picard
convergence, identification of the Adomian series limit with the unique admissible fixed point,
and a posteriori and first-order truncation error estimates, under standard Lean axioms.

## Source correspondence

Section 9 of Lopez, Carmenate, and Correa-Morris
(`arXiv:2606.18291`):
* `\label{thm:fixed_point_convergence_transform_adomian}` and remark: `volterraGamma_eq_sSup`,
  `volterraOp_mapsTo_closedBall`, `volterraOp_lipschitzOn_closedBall`,
  `volterraOp_contractingWith`, `volterraOp_existsUnique_fixedPoint`,
  `fixedPoint_add_alleeN0Var_zero`, `fixedPoint_volterra_eq`, `fixedPoint_hasDerivWithinAt_ode`,
  `tendsto_picardSeq_fixedPoint`, `tendsto_picardSeq_comp`,
  `tendsto_picardSeq_comp_paramMuTimeScale`, `adomianLimit_eq_fixedPoint`,
  `adomian_first_term_eq_alleeN1Var`.
* `\label{cor:first_order_truncation_estimate}`: `picardSeq_dist_fixedPoint_le`,
  `picardSeq_one_eq_alleeN1Var`, `first_order_truncation_estimate`,
  `first_order_truncation_estimate_paramMuTimeScale`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_18291

open Filter MeasureTheory Set
open scoped Topology Interval NNReal

/-! ### 1. Volterra Constants and Domain Bounds -/

private lemma continuous_alleeN0Var (a b c d η : ℝ) : Continuous (alleeN0Var a b c d η) := by
  simp_rw [alleeN0Var_def]
  exact (continuous_const.mul (continuous_const.mul continuous_id).rexp).add continuous_const

/-- Continuous restriction of `alleeN0Var a b c d η` to `[0, r_max]`. -/
noncomputable def alleeN0C (a b c d η r_max : ℝ) : C(↥(Icc (0 : ℝ) r_max), ℝ) :=
  ⟨fun ρ ↦ alleeN0Var a b c d η ρ.1,
    (continuous_alleeN0Var a b c d η).comp continuous_subtype_val⟩
/-- Definitional unfolding lemma for `alleeN0C`. -/
theorem alleeN0C_def (a b c d η r_max : ℝ) : (alleeN0C a b c d η r_max :
    ↥(Icc (0 : ℝ) r_max) → ℝ) = fun ρ ↦ alleeN0Var a b c d η ρ.1 := by rfl
/-- Pointwise evaluation formula for `alleeN0C`. -/
@[grind =] theorem alleeN0C_apply (a b c d η r_max : ℝ) (ρ : ↥(Icc (0 : ℝ) r_max)) :
    alleeN0C a b c d η r_max ρ = alleeN0Var a b c d η ρ.1 := by rfl

/-- Admissible denominator margin `m_z(R) = min_{ρ ∈ [0, r_max]} (N₀(ρ) + d) - R`. -/
noncomputable def volterraMinMargin (a b c d η r_max R : ℝ) : ℝ :=
  sInf ((fun ρ ↦ alleeN0Var a b c d η ρ + d) '' Icc 0 r_max) - R
/-- Definitional unfolding lemma for `volterraMinMargin`. -/
theorem volterraMinMargin_def (a b c d η r_max : ℝ) : volterraMinMargin a b c d η r_max =
    fun R ↦ sInf ((fun ρ ↦ alleeN0Var a b c d η ρ + d) '' Icc 0 r_max) - R := by rfl
/-- Equational rewrite lemma for `volterraMinMargin`. -/
@[grind =] theorem volterraMinMargin_apply (a b c d η r_max R : ℝ) : volterraMinMargin a b c d
    η r_max R = sInf ((fun ρ ↦ alleeN0Var a b c d η ρ + d) '' Icc 0 r_max) - R := by rfl

/-- Admissible amplitude bound `M_z(R) = max_{ρ ∈ [0, r_max]} |N₀(ρ)| + R`. -/
noncomputable def volterraMaxBound (a b c d η r_max R : ℝ) : ℝ :=
  sSup ((fun ρ ↦ |alleeN0Var a b c d η ρ|) '' Icc 0 r_max) + R
/-- Definitional unfolding lemma for `volterraMaxBound`. -/
theorem volterraMaxBound_def (a b c d η r_max : ℝ) : volterraMaxBound a b c d η r_max =
    fun R ↦ sSup ((fun ρ ↦ |alleeN0Var a b c d η ρ|) '' Icc 0 r_max) + R := by rfl
/-- Equational rewrite lemma for `volterraMaxBound`. -/
@[grind =] theorem volterraMaxBound_apply (a b c d η r_max R : ℝ) : volterraMaxBound a b c d
    η r_max R = sSup ((fun ρ ↦ |alleeN0Var a b c d η ρ|) '' Icc 0 r_max) + R := by rfl

/-- Exponential integral factor `Γ_z = (exp(k₁ * r_max) - 1) / k₁`. -/
noncomputable def volterraGamma (k₁ r_max : ℝ) : ℝ := (Real.exp (k₁ * r_max) - 1) / k₁
/-- Definitional unfolding lemma for `volterraGamma`. -/
theorem volterraGamma_def (k₁ : ℝ) :
    volterraGamma k₁ = fun r_max ↦ (Real.exp (k₁ * r_max) - 1) / k₁ := by rfl
/-- Equational rewrite lemma for `volterraGamma`. -/
@[grind =] theorem volterraGamma_apply (k₁ r_max : ℝ) :
    volterraGamma k₁ r_max = (Real.exp (k₁ * r_max) - 1) / k₁ := by rfl
/-- Value of `volterraGamma` at `r_max = 0`. -/
@[simp] theorem volterraGamma_zero (k₁ : ℝ) : volterraGamma k₁ 0 = 0 := by
  simp [volterraGamma_apply]

/-- Contraction constant `δ_z(R) = Γ_z * (|k₂| / m_z(R)² + 2 * |k₃| * M_z(R))`. -/
noncomputable def volterraContractionConst (a b c d η r_max R : ℝ) : ℝ :=
  volterraGamma (alleeK1 a b c d) r_max * (|alleeK2 a b c d| / volterraMinMargin a b c d η
    r_max R ^ 2 + 2 * |alleeK3 a b| * volterraMaxBound a b c d η r_max R)
/-- Definitional unfolding lemma for `volterraContractionConst`. -/
theorem volterraContractionConst_def (a b c d η r_max : ℝ) :
    volterraContractionConst a b c d η r_max = fun R ↦ volterraGamma (alleeK1 a b c d) r_max *
      (|alleeK2 a b c d| / volterraMinMargin a b c d η r_max R ^ 2 +
        2 * |alleeK3 a b| * volterraMaxBound a b c d η r_max R) := by rfl
/-- Equational rewrite lemma for `volterraContractionConst`. -/
@[grind =] theorem volterraContractionConst_apply (a b c d η r_max R : ℝ) :
    volterraContractionConst a b c d η r_max R = volterraGamma (alleeK1 a b c d) r_max *
      (|alleeK2 a b c d| / volterraMinMargin a b c d η r_max R ^ 2 +
        2 * |alleeK3 a b| * volterraMaxBound a b c d η r_max R) := by rfl
/-- At `r_max = 0`, the contraction constant vanishes. -/
@[simp] theorem volterraContractionConst_zero (a b c d η R : ℝ) :
    volterraContractionConst a b c d η 0 R = 0 := by simp [volterraContractionConst_apply]

/-- Exact evaluation `∫_0^ρ exp(k₁ * (ρ - ξ)) dξ = (exp(k₁ * ρ) - 1) / k₁` for `k₁ ≠ 0`. -/
theorem integral_exp_sub_eq {k₁ : ℝ} (hk1 : k₁ ≠ 0) (ρ : ℝ) :
    ∫ ξ in (0 : ℝ)..ρ, Real.exp (k₁ * (ρ - ξ)) = (Real.exp (k₁ * ρ) - 1) / k₁ := by
  have hF : ∀ ξ ∈ uIcc (0 : ℝ) ρ, HasDerivAt (fun x ↦ -Real.exp (k₁ * (ρ - x)) / k₁)
      (Real.exp (k₁ * (ρ - ξ))) ξ := fun ξ _ ↦ ((((hasDerivAt_const ξ ρ).sub
        (hasDerivAt_id ξ)).const_mul k₁).exp.neg.div_const k₁).congr_deriv (by
          dsimp; field_simp [hk1]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (Continuous.intervalIntegrable
    (by fun_prop) 0 ρ), sub_self, mul_zero, Real.exp_zero, sub_zero]; field_simp [hk1]; ring

/-- Nonnegativity of `volterraGamma k₁ r_max` for `k₁ > 0` and `r_max ≥ 0`. -/
theorem volterraGamma_nonneg {k₁ r_max : ℝ} (hk1 : 0 < k₁) (hr : 0 ≤ r_max) :
    0 ≤ volterraGamma k₁ r_max :=
  div_nonneg (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hk1.le hr))) hk1.le

/-- Pointwise kernel integral bound `∫_0^ρ exp(k₁ * (ρ - ξ)) dξ ≤ Γ_z` for `ρ ∈ [0, r_max]`. -/
theorem integral_exp_sub_le_volterraGamma {k₁ r_max ρ : ℝ} (hk1 : 0 < k₁)
    (hρ : ρ ∈ Icc (0 : ℝ) r_max) :
    ∫ ξ in (0 : ℝ)..ρ, Real.exp (k₁ * (ρ - ξ)) ≤ volterraGamma k₁ r_max := by
  rw [integral_exp_sub_eq hk1.ne', volterraGamma_apply]; have := hk1.le; gcongr; exact hρ.2

/-- Exact supremum characterization `Γ_z = sup_{ρ ∈ [0, r_max]} ∫_0^ρ exp(k₁ * (ρ - ξ)) dξ`. -/
theorem volterraGamma_eq_sSup {k₁ r_max : ℝ} (hk1 : 0 < k₁) (hr : 0 ≤ r_max) :
    sSup ((fun ρ ↦ ∫ ξ in (0 : ℝ)..ρ, Real.exp (k₁ * (ρ - ξ))) '' Icc 0 r_max) =
      volterraGamma k₁ r_max :=
  le_antisymm (csSup_le ((nonempty_Icc.mpr hr).image _) fun _ ⟨_, hρ, hy⟩ ↦
      hy ▸ integral_exp_sub_le_volterraGamma hk1 hρ)
    (le_csSup ⟨volterraGamma k₁ r_max, fun _ ⟨_, hρ, hy⟩ ↦ hy ▸
      integral_exp_sub_le_volterraGamma hk1 hρ⟩ ⟨r_max, right_mem_Icc.mpr hr, by
        simp [integral_exp_sub_eq hk1.ne', volterraGamma_apply]⟩)

/-- Lower bound `m_z(R) ≤ N₀(ξ) + U(ξ) + d` for `U ∈ closedBall 0 R` and `ξ ∈ [0, r_max]`. -/
theorem volterraMinMargin_le_add {a b c d η r_max R ξ : ℝ} {U : C(↥(Icc (0 : ℝ) r_max), ℝ)}
    (hU : U ∈ Metric.closedBall 0 R) (hξ : ξ ∈ Icc (0 : ℝ) r_max) :
    volterraMinMargin a b c d η r_max R ≤ alleeN0Var a b c d η ξ + U ⟨ξ, hξ⟩ + d := by
  have hU_ge := neg_le_of_abs_le ((Real.norm_eq_abs _ ▸ U.norm_coe_le_norm ⟨ξ, hξ⟩).trans
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hU))
  have hsInf : sInf ((fun ρ ↦ alleeN0Var a b c d η ρ + d) '' Icc 0 r_max) ≤
      alleeN0Var a b c d η ξ + d := csInf_le (isCompact_Icc.bddBelow_image
    ((continuous_alleeN0Var a b c d η).add continuous_const).continuousOn) ⟨ξ, hξ, rfl⟩
  rw [volterraMinMargin_apply]; linarith

/-- Lower bound `m_z(R) ≤ N₀(ξ) + d` when `0 ≤ R` and `ξ ∈ [0, r_max]`. -/
theorem volterraMinMargin_le_add_zero {a b c d η r_max R ξ : ℝ} (hR : 0 ≤ R)
    (hξ : ξ ∈ Icc (0 : ℝ) r_max) :
    volterraMinMargin a b c d η r_max R ≤ alleeN0Var a b c d η ξ + d := by
  simpa using volterraMinMargin_le_add
    (Metric.mem_closedBall_self (x := (0 : C(↥(Icc (0 : ℝ) r_max), ℝ))) hR) hξ

/-- Amplitude bound `|N₀(ξ) + U(ξ)| ≤ M_z(R)` for `U ∈ closedBall 0 R` and `ξ ∈ [0, r_max]`. -/
theorem abs_add_le_volterraMaxBound {a b c d η r_max R ξ : ℝ} {U : C(↥(Icc (0 : ℝ) r_max), ℝ)}
    (hU : U ∈ Metric.closedBall 0 R) (hξ : ξ ∈ Icc (0 : ℝ) r_max) :
    |alleeN0Var a b c d η ξ + U ⟨ξ, hξ⟩| ≤ volterraMaxBound a b c d η r_max R :=
  volterraMaxBound_apply a b c d η r_max R ▸ (abs_add_le _ _).trans (add_le_add
    (le_csSup (isCompact_Icc.bddAbove_image
      (continuous_alleeN0Var a b c d η).abs.continuousOn) ⟨ξ, hξ, rfl⟩)
    ((Real.norm_eq_abs _ ▸ U.norm_coe_le_norm ⟨ξ, hξ⟩).trans
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hU)))

/-- Nonnegativity of `volterraMaxBound` when `0 ≤ r_max` and `0 ≤ R`. -/
theorem volterraMaxBound_nonneg {a b c d η r_max R : ℝ} (hr : 0 ≤ r_max) (hR : 0 ≤ R) :
    0 ≤ volterraMaxBound a b c d η r_max R := (abs_nonneg _).trans <| by
  simpa using abs_add_le_volterraMaxBound
    (Metric.mem_closedBall_self (x := (0 : C(↥(Icc (0 : ℝ) r_max), ℝ))) hR) (left_mem_Icc.mpr hr)

/-- Nonnegativity of `volterraContractionConst` when `0 < k₁`, `0 ≤ r_max`, and `0 ≤ R`. -/
theorem volterraContractionConst_nonneg {a b c d η r_max R : ℝ} (hk1 : 0 < alleeK1 a b c d)
    (hr : 0 ≤ r_max) (hR : 0 ≤ R) : 0 ≤ volterraContractionConst a b c d η r_max R := by
  have := volterraGamma_nonneg hk1 hr; have := volterraMaxBound_nonneg (a := a) (b := b)
    (c := c) (d := d) (η := η) hr hR; rw [volterraContractionConst_apply]; positivity

/-! ### 2. Volterra Integral Operator, Invariance, and Contraction (Steps A--C) -/

/-- Nonlinear integrand `k₂ / (N₀(ξ) + U(ξ) + d) - k₃ * (N₀(ξ) + U(ξ))²` via `Set.projIcc`. -/
noncomputable def volterraIntegrand (a b c d η r_max : ℝ) (hr : 0 ≤ r_max)
    (U : C(↥(Icc (0 : ℝ) r_max), ℝ)) (ξ : ℝ) : ℝ :=
  alleeK2 a b c d / (alleeN0Var a b c d η ξ + U (Set.projIcc 0 r_max hr ξ) + d) -
    alleeK3 a b * (alleeN0Var a b c d η ξ + U (Set.projIcc 0 r_max hr ξ)) ^ 2
/-- Definitional unfolding lemma for `volterraIntegrand`. -/
theorem volterraIntegrand_def (a b c d η r_max : ℝ) (hr : 0 ≤ r_max)
    (U : C(↥(Icc (0 : ℝ) r_max), ℝ)) : volterraIntegrand a b c d η r_max hr U = fun ξ ↦
      alleeK2 a b c d / (alleeN0Var a b c d η ξ + U (Set.projIcc 0 r_max hr ξ) + d) -
        alleeK3 a b * (alleeN0Var a b c d η ξ + U (Set.projIcc 0 r_max hr ξ)) ^ 2 := by rfl
/-- Equational rewrite lemma for `volterraIntegrand`. -/
@[grind =] theorem volterraIntegrand_apply (a b c d η r_max : ℝ) (hr : 0 ≤ r_max)
    (U : C(↥(Icc (0 : ℝ) r_max), ℝ)) (ξ : ℝ) : volterraIntegrand a b c d η r_max hr U ξ =
      alleeK2 a b c d / (alleeN0Var a b c d η ξ + U (Set.projIcc 0 r_max hr ξ) + d) -
        alleeK3 a b * (alleeN0Var a b c d η ξ + U (Set.projIcc 0 r_max hr ξ)) ^ 2 := by rfl

/-- Raw real-valued Volterra integral evaluation `∫_0^ρ exp(k₁*(ρ - ξ)) * g_U(ξ) dξ`. -/
noncomputable def volterraRaw (a b c d η r_max : ℝ) (hr : 0 ≤ r_max)
    (U : C(↥(Icc (0 : ℝ) r_max), ℝ)) (ρ : ℝ) : ℝ :=
  ∫ ξ in (0 : ℝ)..ρ, Real.exp (alleeK1 a b c d * (ρ - ξ)) *
    volterraIntegrand a b c d η r_max hr U ξ
/-- Definitional unfolding lemma for `volterraRaw`. -/
theorem volterraRaw_def (a b c d η r_max : ℝ) (hr : 0 ≤ r_max)
    (U : C(↥(Icc (0 : ℝ) r_max), ℝ)) : volterraRaw a b c d η r_max hr U = fun ρ ↦
      ∫ ξ in (0 : ℝ)..ρ, Real.exp (alleeK1 a b c d * (ρ - ξ)) *
        volterraIntegrand a b c d η r_max hr U ξ := by rfl
/-- Equational rewrite lemma for `volterraRaw`. -/
@[grind =] theorem volterraRaw_apply (a b c d η r_max : ℝ) (hr : 0 ≤ r_max)
    (U : C(↥(Icc (0 : ℝ) r_max), ℝ)) (ρ : ℝ) : volterraRaw a b c d η r_max hr U ρ =
      ∫ ξ in (0 : ℝ)..ρ, Real.exp (alleeK1 a b c d * (ρ - ξ)) *
        volterraIntegrand a b c d η r_max hr U ξ := by rfl
/-- At `ρ = 0`, `volterraRaw` vanishes. -/
@[simp] theorem volterraRaw_zero (a b c d η r_max : ℝ) (hr : 0 ≤ r_max)
    (U : C(↥(Icc (0 : ℝ) r_max), ℝ)) :
    volterraRaw a b c d η r_max hr U 0 = 0 := by simp [volterraRaw_apply]

/-- Volterra fixed-point operator `𝒜_z : C([0, r_max], ℝ) → C([0, r_max], ℝ)`. -/
noncomputable def volterraOp (a b c d η r_max : ℝ) (hr : 0 ≤ r_max)
    (U : C(↥(Icc (0 : ℝ) r_max), ℝ)) : C(↥(Icc (0 : ℝ) r_max), ℝ) :=
  let _ := Classical.propDecidable
  if h : Continuous (fun ρ : ↥(Icc (0 : ℝ) r_max) ↦ volterraRaw a b c d η r_max hr U ρ.1) then
    ⟨_, h⟩ else 0
/-- Definitional unfolding lemma for `volterraOp`. -/
theorem volterraOp_def (a b c d η r_max : ℝ) (hr : 0 ≤ r_max)
    (U : C(↥(Icc (0 : ℝ) r_max), ℝ)) : volterraOp a b c d η r_max hr U =
      let _ := Classical.propDecidable
      if h : Continuous (fun ρ : ↥(Icc (0 : ℝ) r_max) ↦ volterraRaw a b c d η r_max hr U ρ.1)
        then ⟨_, h⟩ else 0 := by rfl
/-- Equational rewrite lemma for `volterraOp`. -/
@[grind =] theorem volterraOp_apply (a b c d η r_max : ℝ) (hr : 0 ≤ r_max)
    (U : C(↥(Icc (0 : ℝ) r_max), ℝ)) (ρ : ↥(Icc (0 : ℝ) r_max)) :
    volterraOp a b c d η r_max hr U ρ = let _ := Classical.propDecidable
      if Continuous (fun r : ↥(Icc (0 : ℝ) r_max) ↦ volterraRaw a b c d η r_max hr U r.1) then
        volterraRaw a b c d η r_max hr U ρ.1 else 0 := by rw [volterraOp_def]; split_ifs <;> rfl
/-- At `ρ = 0`, `volterraOp` vanishes unconditionally. -/
@[simp] theorem volterraOp_zero (a b c d η r_max : ℝ) (hr : 0 ≤ r_max)
    (U : C(↥(Icc (0 : ℝ) r_max), ℝ)) :
    volterraOp a b c d η r_max hr U ⟨0, left_mem_Icc.mpr hr⟩ = 0 := by
  rw [volterraOp_apply]; split_ifs <;> simp

/-- Continuity of `volterraIntegrand` on `[0, r_max]` when `N₀ + U + d ≠ 0` on `[0, r_max]`. -/
theorem continuousOn_volterraIntegrand {a b c d η r_max : ℝ} (hr : 0 ≤ r_max)
    {U : C(↥(Icc (0 : ℝ) r_max), ℝ)}
    (hdenom : ∀ ξ, (hξ : ξ ∈ Icc (0 : ℝ) r_max) → alleeN0Var a b c d η ξ + U ⟨ξ, hξ⟩ + d ≠ 0) :
    ContinuousOn (volterraIntegrand a b c d η r_max hr U) (Icc 0 r_max) := by
  have hsum := (continuous_alleeN0Var a b c d η).add
    (U.continuous.comp (continuous_projIcc (h := hr)))
  rw [volterraIntegrand_def]; refine ContinuousOn.sub (continuousOn_const.div
    (hsum.add continuous_const).continuousOn fun ξ hξ ↦ by
      simpa only [Set.projIcc_of_mem hr hξ] using hdenom ξ hξ)
    (continuous_const.mul (hsum.pow 2)).continuousOn

/-- Factorization `volterraRaw ... U ρ = exp(k₁ * ρ) * ∫_0^ρ exp(-k₁ * ξ) * g_U(ξ) dξ`. -/
theorem volterraRaw_eq_exp_mul_integral (a b c d η r_max : ℝ) (hr : 0 ≤ r_max)
    (U : C(↥(Icc (0 : ℝ) r_max), ℝ)) (ρ : ℝ) :
    volterraRaw a b c d η r_max hr U ρ = Real.exp (alleeK1 a b c d * ρ) * ∫ ξ in (0 : ℝ)..ρ,
      Real.exp (-alleeK1 a b c d * ξ) * volterraIntegrand a b c d η r_max hr U ξ := by
  rw [volterraRaw_apply, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun ξ _ ↦ by
    rw [show alleeK1 a b c d * (ρ - ξ) = alleeK1 a b c d * ρ + -alleeK1 a b c d * ξ by ring,
      Real.exp_add, mul_assoc]

/-- Continuity of `ρ ↦ volterraRaw ... U ρ` on `↥(Icc 0 r_max)` when `N₀ + U + d ≠ 0`. -/
theorem continuous_volterraRaw_of_ne_zero {a b c d η r_max : ℝ} (hr : 0 ≤ r_max)
    {U : C(↥(Icc (0 : ℝ) r_max), ℝ)}
    (hdenom : ∀ ξ, (hξ : ξ ∈ Icc (0 : ℝ) r_max) → alleeN0Var a b c d η ξ + U ⟨ξ, hξ⟩ + d ≠ 0) :
    Continuous (fun ρ : ↥(Icc (0 : ℝ) r_max) ↦ volterraRaw a b c d η r_max hr U ρ.1) := by
  have hprim : ContinuousOn (fun ρ ↦ ∫ ξ in (0 : ℝ)..ρ, Real.exp (-alleeK1 a b c d * ξ) *
      volterraIntegrand a b c d η r_max hr U ξ) (Icc 0 r_max) := uIcc_of_le hr ▸
    intervalIntegral.continuousOn_primitive_interval' ((uIcc_of_le hr ▸
      ((continuous_const.mul continuous_id).rexp.continuousOn.mul
        (continuousOn_volterraIntegrand hr hdenom))).intervalIntegrable) left_mem_uIcc
  exact (continuousOn_iff_continuous_domRestrict.mp ((continuous_const.mul
    continuous_id).rexp.continuousOn.mul hprim)).congr fun ρ ↦
      (volterraRaw_eq_exp_mul_integral a b c d η r_max hr U ρ.1).symm

/-- Evaluation of `volterraOp` as the raw integral whenever `N₀ + U + d ≠ 0` on `[0, r_max]`. -/
theorem volterraOp_apply_of_ne_zero {a b c d η r_max : ℝ} (hr : 0 ≤ r_max)
    {U : C(↥(Icc (0 : ℝ) r_max), ℝ)}
    (hdenom : ∀ ξ, (hξ : ξ ∈ Icc (0 : ℝ) r_max) → alleeN0Var a b c d η ξ + U ⟨ξ, hξ⟩ + d ≠ 0)
    (ρ : ↥(Icc (0 : ℝ) r_max)) :
    volterraOp a b c d η r_max hr U ρ = volterraRaw a b c d η r_max hr U ρ.1 := by
  classical
  rw [volterraOp_apply, ite_eq_left_iff.mpr fun hn ↦
    False.elim (hn (continuous_volterraRaw_of_ne_zero hr hdenom))]

/-- Evaluation of `volterraOp` on `closedBall 0 R` when `m_z(R) > 0`. -/
theorem volterraOp_apply_of_mem_closedBall {a b c d η r_max R : ℝ} (hr : 0 ≤ r_max)
    (hm : 0 < volterraMinMargin a b c d η r_max R) {U : C(↥(Icc (0 : ℝ) r_max), ℝ)}
    (hU : U ∈ Metric.closedBall 0 R) (ρ : ↥(Icc (0 : ℝ) r_max)) :
    volterraOp a b c d η r_max hr U ρ = volterraRaw a b c d η r_max hr U ρ.1 :=
  volterraOp_apply_of_ne_zero hr (fun _ hξ ↦ (hm.trans_le (volterraMinMargin_le_add hU hξ)).ne') ρ

private lemma intervalIntegrable_volterra_of_mem_closedBall {a b c d η r_max R : ℝ}
    (hr : 0 ≤ r_max) (hm : 0 < volterraMinMargin a b c d η r_max R)
    {U : C(↥(Icc (0 : ℝ) r_max), ℝ)} (hU : U ∈ Metric.closedBall 0 R)
    {ρ : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) r_max) : IntervalIntegrable (fun ξ ↦ Real.exp
      (alleeK1 a b c d * (ρ - ξ)) * volterraIntegrand a b c d η r_max hr U ξ) volume 0 ρ :=
  ((((continuous_const.mul (continuous_const.sub continuous_id)).rexp.continuousOn).mul
      (continuousOn_volterraIntegrand hr fun _ hξ ↦ (hm.trans_le
        (volterraMinMargin_le_add hU hξ)).ne')).mono (uIcc_of_le hρ.1 ▸ Icc_subset_Icc le_rfl
    hρ.2)).intervalIntegrable

private lemma abs_integral_exp_sub_mul_le {k₁ r_max ρ C : ℝ} (hk1 : 0 < k₁) (hC : 0 ≤ C)
    {g : ℝ → ℝ} (hg_int : IntervalIntegrable (fun ξ ↦ Real.exp (k₁ * (ρ - ξ)) * g ξ) volume 0 ρ)
    (hρ : ρ ∈ Icc (0 : ℝ) r_max) (h_pt : ∀ ξ ∈ Icc (0 : ℝ) ρ, |g ξ| ≤ C) :
    |∫ ξ in (0 : ℝ)..ρ, Real.exp (k₁ * (ρ - ξ)) * g ξ| ≤ volterraGamma k₁ r_max * C :=
  (Real.norm_eq_abs _ ▸ intervalIntegral.norm_integral_le_integral_norm hρ.1).trans <|
    (intervalIntegral.integral_mono_on hρ.1 hg_int.norm (((continuous_const.mul
      (continuous_const.sub continuous_id)).rexp.mul continuous_const).intervalIntegrable 0 ρ)
      fun ξ hξ ↦ by rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
                    exact mul_le_mul_of_nonneg_left (h_pt ξ hξ) (Real.exp_pos _).le).trans <| by
      change (∫ ξ in (0 : ℝ)..ρ, Real.exp (k₁ * (ρ - ξ)) * C) ≤ _
      rw [intervalIntegral.integral_mul_const]
      exact mul_le_mul_of_nonneg_right (integral_exp_sub_le_volterraGamma hk1 hρ) hC

/-- **Step A (Invariance of the admissible ball)**: `𝒜_z(B_R) ⊆ B_R`. -/
theorem volterraOp_mapsTo_closedBall {a b c d η r_max R : ℝ} (hk1 : 0 < alleeK1 a b c d)
    (hr : 0 ≤ r_max) (hR : 0 < R) (hm : 0 < volterraMinMargin a b c d η r_max R)
    (hbound : volterraGamma (alleeK1 a b c d) r_max * (|alleeK2 a b c d| / volterraMinMargin
      a b c d η r_max R + |alleeK3 a b| * volterraMaxBound a b c d η r_max R ^ 2) ≤ R) :
    MapsTo (volterraOp a b c d η r_max hr) (Metric.closedBall 0 R) (Metric.closedBall 0 R) := by
  intro U hU; rw [Metric.mem_closedBall, dist_zero_right, ContinuousMap.norm_le _ hR.le]; intro ρ
  rw [volterraOp_apply_of_mem_closedBall hr hm hU, volterraRaw_apply, Real.norm_eq_abs]
  refine (abs_integral_exp_sub_mul_le hk1 (by positivity)
    (intervalIntegrable_volterra_of_mem_closedBall hr hm hU ρ.2) ρ.2 fun ξ hξ ↦ ?_).trans hbound
  have hξm : ξ ∈ Icc (0 : ℝ) r_max := ⟨hξ.1, hξ.2.trans ρ.2.2⟩
  rw [volterraIntegrand_apply, Set.projIcc_of_mem hr hξm]; refine (abs_sub _ _).trans <|
    add_le_add (by rw [abs_div, abs_of_pos (hm.trans_le (volterraMinMargin_le_add hU hξm))]
                   gcongr; exact volterraMinMargin_le_add hU hξm)
      (by rw [abs_mul, abs_pow]; gcongr; exact abs_add_le_volterraMaxBound hU hξm)

private lemma abs_volterraIntegrand_sub_le {a b c d η r_max R : ℝ} (hr : 0 ≤ r_max) (hR : 0 ≤ R)
    (hm : 0 < volterraMinMargin a b c d η r_max R) {U V : C(↥(Icc (0 : ℝ) r_max), ℝ)}
    (hU : U ∈ Metric.closedBall 0 R) (hV : V ∈ Metric.closedBall 0 R)
    {ξ : ℝ} (hξm : ξ ∈ Icc (0 : ℝ) r_max) :
    |volterraIntegrand a b c d η r_max hr U ξ - volterraIntegrand a b c d η r_max hr V ξ| ≤
      (|alleeK2 a b c d| / volterraMinMargin a b c d η r_max R ^ 2 +
        2 * |alleeK3 a b| * volterraMaxBound a b c d η r_max R) * dist U V := by
  let k2 := alleeK2 a b c d; let k3 := alleeK3 a b
  let m := volterraMinMargin a b c d η r_max R; let M := volterraMaxBound a b c d η r_max R
  let u := alleeN0Var a b c d η ξ + U ⟨ξ, hξm⟩; let v := alleeN0Var a b c d η ξ + V ⟨ξ, hξm⟩
  have := volterraMaxBound_nonneg (a := a) (b := b) (c := c) (d := d) (η := η) hr hR
  have hu_m : m ≤ u + d := volterraMinMargin_le_add hU hξm
  have hv_m : m ≤ v + d := volterraMinMargin_le_add hV hξm
  have huv : |u - v| ≤ dist U V := by
    simpa [u, v, ← Real.dist_eq] using ContinuousMap.dist_apply_le_dist (f := U) (g := V) ⟨ξ, hξm⟩
  have hinv : |k2 / (u + d) - k2 / (v + d)| ≤ (|k2| / m ^ 2) * |u - v| := by
    rw [div_sub_div _ _ (hm.trans_le hu_m).ne' (hm.trans_le hv_m).ne', abs_div,
      show k2 * (v + d) - (u + d) * k2 = k2 * (v - u) by ring, abs_mul, abs_sub_comm v u,
      abs_of_pos (mul_pos (hm.trans_le hu_m) (hm.trans_le hv_m)), mul_div_right_comm]
    gcongr; nlinarith
  have hsq : |k3 * u ^ 2 - k3 * v ^ 2| ≤ (2 * |k3| * M) * |u - v| := by
    rw [show k3 * u ^ 2 - k3 * v ^ 2 = k3 * (u + v) * (u - v) by ring, abs_mul, abs_mul,
      show (2 * |k3| * M) * |u - v| = |k3| * (2 * M) * |u - v| by ring]
    gcongr; exact (abs_add_le u v).trans ((add_le_add (abs_add_le_volterraMaxBound hU hξm)
      (abs_add_le_volterraMaxBound hV hξm)).trans_eq (two_mul M).symm)
  rw [volterraIntegrand_apply, volterraIntegrand_apply, Set.projIcc_of_mem hr hξm,
    show k2 / (u + d) - k3 * u ^ 2 - (k2 / (v + d) - k3 * v ^ 2) =
      (k2 / (u + d) - k2 / (v + d)) - (k3 * u ^ 2 - k3 * v ^ 2) by ring]
  exact ((abs_sub _ _).trans (add_le_add hinv hsq)).trans (by rw [← add_mul]; gcongr)

/-- **Step B (Lipschitz contraction bound on `B_R`)**:
`‖𝒜_z(U) - 𝒜_z(V)‖ ≤ δ_z(R) * ‖U - V‖` for all `U, V ∈ B_R`. -/
theorem volterraOp_lipschitzOn_closedBall {a b c d η r_max R : ℝ}
    (hk1 : 0 < alleeK1 a b c d) (hr : 0 ≤ r_max) (hR : 0 ≤ R)
    (hm : 0 < volterraMinMargin a b c d η r_max R) {U V : C(↥(Icc (0 : ℝ) r_max), ℝ)}
    (hU : U ∈ Metric.closedBall 0 R) (hV : V ∈ Metric.closedBall 0 R) :
    dist (volterraOp a b c d η r_max hr U) (volterraOp a b c d η r_max hr V) ≤
      volterraContractionConst a b c d η r_max R * dist U V := by
  have := volterraMaxBound_nonneg (a := a) (b := b) (c := c) (d := d) (η := η) hr hR
  rw [ContinuousMap.dist_le (mul_nonneg (volterraContractionConst_nonneg hk1 hr hR) dist_nonneg)]
  intro ρ; rw [volterraOp_apply_of_mem_closedBall hr hm hU, volterraOp_apply_of_mem_closedBall hr
    hm hV, volterraRaw_apply, volterraRaw_apply, Real.dist_eq]
  have hint_U := intervalIntegrable_volterra_of_mem_closedBall hr hm hU ρ.2
  have hint_V := intervalIntegrable_volterra_of_mem_closedBall hr hm hV ρ.2
  rw [← intervalIntegral.integral_sub hint_U hint_V, intervalIntegral.integral_congr
    fun ξ _ ↦ (mul_sub _ _ _).symm]
  exact (abs_integral_exp_sub_mul_le hk1 (by positivity) ((hint_U.sub hint_V).congr_ae
    (ae_of_all _ fun ξ ↦ (mul_sub _ _ _).symm)) ρ.2 fun ξ hξ ↦ abs_volterraIntegrand_sub_le hr hR
    hm hU hV ⟨hξ.1, hξ.2.trans ρ.2.2⟩).trans_eq (by rw [volterraContractionConst_apply]; ring)

/-- Continuity of `volterraOp` on `Metric.closedBall 0 R` when `k₁ > 0` and `m_z(R) > 0`. -/
theorem volterraOp_continuousOn_closedBall {a b c d η r_max R : ℝ}
    (hk1 : 0 < alleeK1 a b c d) (hr : 0 ≤ r_max) (hR : 0 ≤ R)
    (hm : 0 < volterraMinMargin a b c d η r_max R) :
    ContinuousOn (volterraOp a b c d η r_max hr) (Metric.closedBall 0 R) :=
  (LipschitzOnWith.of_dist_le' fun _ hU _ hV ↦
    volterraOp_lipschitzOn_closedBall hk1 hr hR hm hU hV).continuousOn

/-- **Step B (Contraction witness on `B_R`)**: `ContractingWith` for the restriction of `𝒜_z`
to `Metric.closedBall 0 R` when `δ_z(R) < 1`. -/
theorem volterraOp_contractingWith {a b c d η r_max R : ℝ} (hk1 : 0 < alleeK1 a b c d)
    (hr : 0 ≤ r_max) (hR : 0 ≤ R) (hm : 0 < volterraMinMargin a b c d η r_max R)
    (hMapsTo : MapsTo (volterraOp a b c d η r_max hr) (Metric.closedBall 0 R)
      (Metric.closedBall 0 R)) (hδ : volterraContractionConst a b c d η r_max R < 1) :
    ContractingWith ⟨volterraContractionConst a b c d η r_max R,
        volterraContractionConst_nonneg hk1 hr hR⟩ (hMapsTo.restrict
      (volterraOp a b c d η r_max hr) (Metric.closedBall 0 R) (Metric.closedBall 0 R)) :=
  ⟨NNReal.coe_lt_coe.mp hδ, LipschitzWith.of_dist_le_mul fun U V ↦
    volterraOp_lipschitzOn_closedBall hk1 hr hR hm U.2 V.2⟩

private lemma completeSpace_closedBall_continuousMap (r_max R : ℝ) :
    CompleteSpace ↥(Metric.closedBall (0 : C(↥(Icc (0 : ℝ) r_max), ℝ)) R) :=
  have : CompleteSpace C(↥(Icc (0 : ℝ) r_max), ℝ) := (ContinuousMap.isometryEquivBoundedOfCompact
    ↥(Icc (0 : ℝ) r_max) ℝ).completeSpace_iff.mpr inferInstance
  Metric.isClosed_closedBall.isComplete.completeSpace_coe

private lemma nonempty_closedBall_continuousMap (r_max : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    Nonempty ↥(Metric.closedBall (0 : C(↥(Icc (0 : ℝ) r_max), ℝ)) R) :=
  ⟨⟨0, Metric.mem_closedBall_self hR⟩⟩

/-- **Step C (Existence and uniqueness of fixed point)**: `𝒜_z` has a unique fixed point `U*`
in `B_R`. -/
theorem volterraOp_existsUnique_fixedPoint {a b c d η r_max R : ℝ} (hk1 : 0 < alleeK1 a b c d)
    (hr : 0 ≤ r_max) (hR : 0 < R) (hm : 0 < volterraMinMargin a b c d η r_max R)
    (hbound : volterraGamma (alleeK1 a b c d) r_max * (|alleeK2 a b c d| / volterraMinMargin
      a b c d η r_max R + |alleeK3 a b| * volterraMaxBound a b c d η r_max R ^ 2) ≤ R)
    (hδ : volterraContractionConst a b c d η r_max R < 1) :
    ∃! UStar ∈ Metric.closedBall (0 : C(↥(Icc (0 : ℝ) r_max), ℝ)) R,
      volterraOp a b c d η r_max hr UStar = UStar := by
  have hC := volterraOp_contractingWith hk1 hr hR.le hm
    (volterraOp_mapsTo_closedBall hk1 hr hR hm hbound) hδ
  have := completeSpace_closedBall_continuousMap r_max R
  have := nonempty_closedBall_continuousMap r_max hR.le
  exact ⟨(hC.fixedPoint _).1, ⟨(hC.fixedPoint _).2, Subtype.ext_iff.mp hC.fixedPoint_isFixedPt⟩,
    fun V ⟨hV, hV_fix⟩ ↦ congrArg Subtype.val
      (hC.fixedPoint_unique (x := ⟨V, hV⟩) (Subtype.ext hV_fix))⟩

/-! ### 3. Recovery of the Transformed Volterra and Differential Equations (Step D) -/

/-- Initial condition `(N₀ + U*)(0) = η` for any fixed point `U*` of `volterraOp`. -/
theorem fixedPoint_add_alleeN0Var_zero {a b c d η r_max : ℝ} (hr : 0 ≤ r_max)
    {UStar : C(↥(Icc (0 : ℝ) r_max), ℝ)} (hU_fix : volterraOp a b c d η r_max hr UStar = UStar) :
    alleeN0Var a b c d η 0 + UStar ⟨0, left_mem_Icc.mpr hr⟩ = η := by
  rw [alleeN0Var_zero, ← hU_fix, volterraOp_zero, add_zero]

/-- Recovery of the transformed Volterra integral equation on `[0, r_max]` for `N* = N₀ + U*`. -/
theorem fixedPoint_volterra_eq {a b c d η r_max R : ℝ} (hr : 0 ≤ r_max)
    (hm : 0 < volterraMinMargin a b c d η r_max R) {UStar : C(↥(Icc (0 : ℝ) r_max), ℝ)}
    (hU_mem : UStar ∈ Metric.closedBall (0 : C(↥(Icc (0 : ℝ) r_max), ℝ)) R)
    (hU_fix : volterraOp a b c d η r_max hr UStar = UStar) :
    let NStar : ℝ → ℝ := fun ρ ↦ alleeN0Var a b c d η ρ + UStar (Set.projIcc 0 r_max hr ρ)
    NStar 0 = η ∧ (∀ ρ ∈ Icc (0 : ℝ) r_max, 0 < NStar ρ + d) ∧
      (∀ ρ ∈ Icc (0 : ℝ) r_max, NStar ρ = alleeN0Var a b c d η ρ + ∫ ξ in (0 : ℝ)..ρ,
        Real.exp (alleeK1 a b c d * (ρ - ξ)) *
          (alleeK2 a b c d / (NStar ξ + d) - alleeK3 a b * NStar ξ ^ 2)) := by
  intro NStar; refine ⟨?_, fun ρ hρ ↦ ?_, fun ρ hρ ↦ ?_⟩
  · dsimp [NStar]; rw [Set.projIcc_of_mem hr (left_mem_Icc.mpr hr)]
    exact fixedPoint_add_alleeN0Var_zero hr hU_fix
  · dsimp [NStar]; rw [Set.projIcc_of_mem hr hρ]
    exact hm.trans_le (volterraMinMargin_le_add hU_mem hρ)
  · have hfix := congrArg (fun F : C(↥(Icc (0 : ℝ) r_max), ℝ) ↦ F ⟨ρ, hρ⟩) hU_fix.symm
    rw [volterraOp_apply_of_mem_closedBall hr hm hU_mem, volterraRaw_apply] at hfix
    dsimp [NStar]; rw [Set.projIcc_of_mem hr hρ, hfix]; rfl

/-- **Step D (Recovery of the transformed ODE)**: `N*(ρ) = N₀(ρ) + U*(ρ)` satisfies
`HasDerivWithinAt N* (k₁ N*(ρ) + k₂ / (N*(ρ) + d) - k₃ (N*(ρ))² - k₄) (Icc 0 r_max) ρ`. -/
theorem fixedPoint_hasDerivWithinAt_ode {a b c d η r_max R : ℝ} (hk1 : alleeK1 a b c d ≠ 0)
    (hr : 0 ≤ r_max) (hm : 0 < volterraMinMargin a b c d η r_max R)
    {UStar : C(↥(Icc (0 : ℝ) r_max), ℝ)}
    (hU_mem : UStar ∈ Metric.closedBall (0 : C(↥(Icc (0 : ℝ) r_max), ℝ)) R)
    (hU_fix : volterraOp a b c d η r_max hr UStar = UStar) {ρ : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) r_max) :
    let NStar : ℝ → ℝ := fun x ↦ alleeN0Var a b c d η x + UStar (Set.projIcc 0 r_max hr x)
    HasDerivWithinAt NStar (alleeK1 a b c d * NStar ρ + alleeK2 a b c d / (NStar ρ + d) -
      alleeK3 a b * NStar ρ ^ 2 - alleeK4 a b c d) (Icc 0 r_max) ρ := by
  intro NStar; let k1 := alleeK1 a b c d; let g := volterraIntegrand a b c d η r_max hr UStar
  let h : ℝ → ℝ := fun ξ ↦ Real.exp (-k1 * ξ) * g ξ
  have hh_c : ContinuousOn h (Icc 0 r_max) := (continuous_const.mul
    continuous_id).rexp.continuousOn.mul (continuousOn_volterraIntegrand hr fun _ hξ ↦
      (hm.trans_le (volterraMinMargin_le_add hU_mem hξ)).ne')
  have : Fact (ρ ∈ Icc (0 : ℝ) r_max) := ⟨hρ⟩
  have hprim : HasDerivWithinAt (fun x ↦ ∫ ξ in (0 : ℝ)..x, h ξ) (h ρ) (Icc 0 r_max) ρ :=
    intervalIntegral.integral_hasDerivWithinAt_right ((hh_c.mono (uIcc_of_le hρ.1 ▸
      Icc_subset_Icc le_rfl hρ.2)).intervalIntegrable)
      (hh_c.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc ρ) (hh_c ρ hρ)
  have hU_eq : ∀ x ∈ Icc (0 : ℝ) r_max, UStar (Set.projIcc 0 r_max hr x) = Real.exp (k1 * x) *
      ∫ ξ in (0 : ℝ)..x, h ξ := fun x hx ↦ by
    have hfix := congrArg (fun F : C(↥(Icc (0 : ℝ) r_max), ℝ) ↦ F ⟨x, hx⟩) hU_fix.symm
    rw [Set.projIcc_of_mem hr hx, hfix, volterraOp_apply_of_mem_closedBall hr hm hU_mem]
    exact volterraRaw_eq_exp_mul_integral a b c d η r_max hr UStar x
  have hU_d : HasDerivWithinAt (fun x ↦ UStar (Set.projIcc 0 r_max hr x))
      (k1 * UStar (Set.projIcc 0 r_max hr ρ) + g ρ) (Icc 0 r_max) ρ := by
    have hexp : HasDerivWithinAt (fun x ↦ Real.exp (k1 * x)) (k1 * Real.exp (k1 * ρ))
        (Icc 0 r_max) ρ := (by simpa [mul_comm] using
          ((hasDerivAt_id ρ).const_mul k1).exp : HasDerivAt _ _ ρ).hasDerivWithinAt
    refine ((hexp.mul hprim).congr hU_eq (hU_eq ρ hρ)).congr_deriv ?_
    rw [hU_eq ρ hρ]; dsimp [h]; rw [← mul_assoc, ← Real.exp_add,
      show k1 * ρ + -k1 * ρ = 0 by ring, Real.exp_zero, one_mul]; ring
  have hN0_d : HasDerivWithinAt (alleeN0Var a b c d η)
      (k1 * alleeN0Var a b c d η ρ - alleeK4 a b c d) (Icc 0 r_max) ρ := by
    refine ((alleeN0Var_def a b c d η).symm ▸
      (((hasDerivAt_id ρ).const_mul k1).exp.const_mul (glapH1 a b c d η)).add_const
        (glapH2 a b c d)).hasDerivWithinAt.congr_deriv ?_
    dsimp [k1]; rw [alleeN0Var_apply, glapH2_apply]; field_simp [hk1]; ring
  exact (hN0_d.add hU_d).congr_deriv (by dsimp [NStar, g, k1]; rw [volterraIntegrand_apply]; ring)

/-- Variant of `fixedPoint_hasDerivWithinAt_ode` stated in terms of `alleePolyRhs`. -/
theorem fixedPoint_hasDerivWithinAt_alleePolyRhs {a b c d η r_max R : ℝ}
    (hk1 : alleeK1 a b c d ≠ 0) (hr : 0 ≤ r_max)
    (hm : 0 < volterraMinMargin a b c d η r_max R) {UStar : C(↥(Icc (0 : ℝ) r_max), ℝ)}
    (hU_mem : UStar ∈ Metric.closedBall (0 : C(↥(Icc (0 : ℝ) r_max), ℝ)) R)
    (hU_fix : volterraOp a b c d η r_max hr UStar = UStar) {ρ : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) r_max) :
    let NStar : ℝ → ℝ := fun x ↦ alleeN0Var a b c d η x + UStar (Set.projIcc 0 r_max hr x)
    HasDerivWithinAt NStar (alleePolyRhs a b c d (NStar ρ)) (Icc 0 r_max) ρ := by
  intro NStar; convert fixedPoint_hasDerivWithinAt_ode hk1 hr hm hU_mem hU_fix hρ using 1
  rw [alleePolyRhs_apply, div_eq_mul_inv]

/-- Variant of `fixedPoint_hasDerivWithinAt_ode` stated in terms of `alleeRhs` when `b ≠ 0`. -/
theorem fixedPoint_hasDerivWithinAt_alleeRhs {a b c d η r_max R : ℝ} (hb : b ≠ 0)
    (hk1 : alleeK1 a b c d ≠ 0) (hr : 0 ≤ r_max)
    (hm : 0 < volterraMinMargin a b c d η r_max R) {UStar : C(↥(Icc (0 : ℝ) r_max), ℝ)}
    (hU_mem : UStar ∈ Metric.closedBall (0 : C(↥(Icc (0 : ℝ) r_max), ℝ)) R)
    (hU_fix : volterraOp a b c d η r_max hr UStar = UStar) {ρ : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) r_max) :
    let NStar : ℝ → ℝ := fun x ↦ alleeN0Var a b c d η x + UStar (Set.projIcc 0 r_max hr x)
    HasDerivWithinAt NStar (alleeRhs a b c d (NStar ρ)) (Icc 0 r_max) ρ := by
  intro NStar; rw [alleeRhs_eq_alleePolyRhs hb (by
    dsimp [NStar]; rw [Set.projIcc_of_mem hr hρ]
    exact (hm.trans_le (volterraMinMargin_le_add hU_mem hρ)).ne')]
  exact fixedPoint_hasDerivWithinAt_alleePolyRhs hk1 hr hm hU_mem hU_fix hρ

/-! ### 4. Picard Convergence on `R_z` and `[0, t_f]` (Step E) -/

/-- Picard iteration sequence `Ũ_0 = 0`, `Ũ_{n+1} = 𝒜_z(Ũ_n)` in `C([0, r_max], ℝ)`. -/
noncomputable def picardSeq (a b c d η r_max : ℝ) (hr : 0 ≤ r_max) (n : ℕ) :
    C(↥(Icc (0 : ℝ) r_max), ℝ) := (volterraOp a b c d η r_max hr)^[n] 0
/-- Definitional unfolding lemma for `picardSeq`. -/
theorem picardSeq_def (a b c d η r_max : ℝ) (hr : 0 ≤ r_max) :
    picardSeq a b c d η r_max hr = fun n ↦ (volterraOp a b c d η r_max hr)^[n] 0 := by rfl
/-- Equational rewrite lemma for `picardSeq`. -/
@[grind =] theorem picardSeq_apply (a b c d η r_max : ℝ) (hr : 0 ≤ r_max) (n : ℕ) :
    picardSeq a b c d η r_max hr n = (volterraOp a b c d η r_max hr)^[n] 0 := by rfl
/-- Zeroth Picard iterate `Ũ_0 = 0`. -/
@[simp] theorem picardSeq_zero (a b c d η r_max : ℝ) (hr : 0 ≤ r_max) :
    picardSeq a b c d η r_max hr 0 = 0 := by rw [picardSeq_apply]; rfl
/-- Recursive step `Ũ_{n+1} = 𝒜_z(Ũ_n)`. -/
@[simp] theorem picardSeq_succ (a b c d η r_max : ℝ) (hr : 0 ≤ r_max) (n : ℕ) :
    picardSeq a b c d η r_max hr (n + 1) = volterraOp a b c d η r_max hr
      (picardSeq a b c d η r_max hr n) := by
  rw [picardSeq_apply, picardSeq_apply, Function.iterate_succ_apply']

/-- Every Picard iterate stays in `closedBall 0 R` when `𝒜_z` maps `closedBall 0 R` to itself. -/
theorem picardSeq_mem_closedBall {a b c d η r_max R : ℝ} {hr : 0 ≤ r_max} (hR : 0 ≤ R)
    (hMapsTo : MapsTo (volterraOp a b c d η r_max hr) (Metric.closedBall 0 R)
      (Metric.closedBall 0 R)) (n : ℕ) : picardSeq a b c d η r_max hr n ∈ Metric.closedBall 0 R :=
  Nat.rec (by rw [picardSeq_zero]; exact Metric.mem_closedBall_self hR)
    (fun n ih ↦ by rw [picardSeq_succ]; exact hMapsTo ih) n

/-- **Step E (Uniform Picard convergence on `R_z`)**: `‖Ũ_n - U*‖ → 0` and
`‖(N₀ + Ũ_n) - (N₀ + U*)‖ → 0` in `C([0, r_max], ℝ)`. -/
theorem tendsto_picardSeq_fixedPoint {a b c d η r_max R : ℝ} (hk1 : 0 < alleeK1 a b c d)
    (hr : 0 ≤ r_max) (hR : 0 < R) (hm : 0 < volterraMinMargin a b c d η r_max R)
    (hbound : volterraGamma (alleeK1 a b c d) r_max * (|alleeK2 a b c d| / volterraMinMargin
      a b c d η r_max R + |alleeK3 a b| * volterraMaxBound a b c d η r_max R ^ 2) ≤ R)
    (hδ : volterraContractionConst a b c d η r_max R < 1) {UStar : C(↥(Icc (0 : ℝ) r_max), ℝ)}
    (hU_mem : UStar ∈ Metric.closedBall (0 : C(↥(Icc (0 : ℝ) r_max), ℝ)) R)
    (hU_fix : volterraOp a b c d η r_max hr UStar = UStar) :
    Tendsto (fun n ↦ picardSeq a b c d η r_max hr n) atTop (𝓝 UStar) ∧
      Tendsto (fun n ↦ ‖picardSeq a b c d η r_max hr n - UStar‖) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ‖(alleeN0C a b c d η r_max + picardSeq a b c d η r_max hr n) -
        (alleeN0C a b c d η r_max + UStar)‖) atTop (𝓝 0) := by
  have hC := volterraOp_contractingWith hk1 hr hR.le hm
    (volterraOp_mapsTo_closedBall hk1 hr hR hm hbound) hδ
  have := completeSpace_closedBall_continuousMap r_max R
  have := nonempty_closedBall_continuousMap r_max hR.le
  have hsub := hC.tendsto_iterate_fixedPoint ⟨0, Metric.mem_closedBall_self hR.le⟩
  rw [(hC.fixedPoint_unique (x := ⟨UStar, hU_mem⟩) (Subtype.ext hU_fix)).symm] at hsub
  have htend : Tendsto (fun n ↦ picardSeq a b c d η r_max hr n) atTop (𝓝 UStar) :=
    ((continuous_subtype_val.tendsto ⟨UStar, hU_mem⟩).comp hsub).congr fun n ↦ by
      simp only [Function.comp_apply, MapsTo.iterate_restrict, MapsTo.val_restrict_apply,
        ← picardSeq_apply]
  have hnorm : Tendsto (fun n ↦ ‖picardSeq a b c d η r_max hr n - UStar‖) atTop (𝓝 0) := by
    simpa only [dist_eq_norm] using tendsto_iff_dist_tendsto_zero.mp htend
  exact ⟨htend, hnorm, hnorm.congr fun n ↦ by simp only [add_sub_add_left_eq_sub]⟩

/-- **Step E (Composition with `r`)**: uniform convergence of `N₀(r t) + Ũ_n(r t)` to
`N₀(r t) + U*(r t)` on `Icc 0 tf` for any `r` mapping `Icc 0 tf` into `Icc 0 r_max`, with equality
of the supremum norm when `r` maps onto `Icc 0 r_max`. -/
theorem tendsto_picardSeq_comp {a b c d η r_max R tf : ℝ} (hk1 : 0 < alleeK1 a b c d)
    (hr : 0 ≤ r_max) (hR : 0 < R) (hm : 0 < volterraMinMargin a b c d η r_max R)
    (hbound : volterraGamma (alleeK1 a b c d) r_max * (|alleeK2 a b c d| / volterraMinMargin
      a b c d η r_max R + |alleeK3 a b| * volterraMaxBound a b c d η r_max R ^ 2) ≤ R)
    (hδ : volterraContractionConst a b c d η r_max R < 1) {UStar : C(↥(Icc (0 : ℝ) r_max), ℝ)}
    (hU_mem : UStar ∈ Metric.closedBall (0 : C(↥(Icc (0 : ℝ) r_max), ℝ)) R)
    (hU_fix : volterraOp a b c d η r_max hr UStar = UStar)
    {r : ℝ → ℝ} (hr_map : MapsTo r (Icc (0 : ℝ) tf) (Icc (0 : ℝ) r_max)) :
    (∀ (n : ℕ) (t : ℝ), t ∈ Icc (0 : ℝ) tf → |(alleeN0Var a b c d η (r t) + picardSeq a b c d η
      r_max hr n (Set.projIcc 0 r_max hr (r t))) - (alleeN0Var a b c d η (r t) + UStar
        (Set.projIcc 0 r_max hr (r t)))| ≤ ‖picardSeq a b c d η r_max hr n - UStar‖) ∧
    (∀ n : ℕ, sSup ((fun t ↦ |(alleeN0Var a b c d η (r t) + picardSeq a b c d η r_max hr n
      (Set.projIcc 0 r_max hr (r t))) - (alleeN0Var a b c d η (r t) + UStar (Set.projIcc 0 r_max
        hr (r t)))|) '' Icc 0 tf) ≤ ‖picardSeq a b c d η r_max hr n - UStar‖) ∧
    (SurjOn r (Icc (0 : ℝ) tf) (Icc (0 : ℝ) r_max) → ∀ n : ℕ, sSup ((fun t ↦ |(alleeN0Var a b c d
      η (r t) + picardSeq a b c d η r_max hr n (Set.projIcc 0 r_max hr (r t))) - (alleeN0Var a b c
        d η (r t) + UStar (Set.projIcc 0 r_max hr (r t)))|) '' Icc 0 tf) =
          ‖picardSeq a b c d η r_max hr n - UStar‖) ∧
    Tendsto (fun n : ℕ ↦ sSup ((fun t ↦ |(alleeN0Var a b c d η (r t) + picardSeq a b c d η r_max
      hr n (Set.projIcc 0 r_max hr (r t))) - (alleeN0Var a b c d η (r t) + UStar (Set.projIcc 0
        r_max hr (r t)))|) '' Icc 0 tf)) atTop (𝓝 0) := by
  let P := picardSeq a b c d η r_max hr
  let diff : ℕ → ℝ → ℝ := fun n t ↦ |(alleeN0Var a b c d η (r t) + P n (Set.projIcc 0 r_max hr
    (r t))) - (alleeN0Var a b c d η (r t) + UStar (Set.projIcc 0 r_max hr (r t)))|
  have h_pt : ∀ n t, t ∈ Icc (0 : ℝ) tf → diff n t ≤ ‖P n - UStar‖ := fun n t _ ↦ by
    simpa [diff, Real.norm_eq_abs] using
      ContinuousMap.norm_coe_le_norm (P n - UStar) (Set.projIcc 0 r_max hr (r t))
  have h_sup : ∀ n, sSup (diff n '' Icc 0 tf) ≤ ‖P n - UStar‖ := fun n ↦
    Real.sSup_le (fun _ ⟨t, ht, hy⟩ ↦ hy ▸ h_pt n t ht) (norm_nonneg _)
  have h_nn : ∀ n, 0 ≤ sSup (diff n '' Icc 0 tf) := fun n ↦
    Real.sSup_nonneg fun _ ⟨_, _, hy⟩ ↦ hy ▸ abs_nonneg _
  refine ⟨h_pt, h_sup, fun hsurj n ↦ le_antisymm (h_sup n) ((ContinuousMap.norm_le _
      (h_nn n)).mpr fun ρ ↦ ?_), tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_picardSeq_fixedPoint hk1 hr hR hm hbound hδ hU_mem hU_fix).2.1 h_nn h_sup⟩
  obtain ⟨t, ht, hrt⟩ := hsurj ρ.2
  have hsub : (⟨r t, hr_map ht⟩ : ↥(Icc (0 : ℝ) r_max)) = ρ := Subtype.ext hrt
  have heq : ‖(P n - UStar) ρ‖ = diff n t := by
    simp [diff, Real.norm_eq_abs, Set.projIcc_of_mem hr (hr_map ht), hsub]
  exact heq ▸ le_csSup ⟨‖P n - UStar‖, fun _ ⟨s, hs, hy⟩ ↦ hy ▸ h_pt n s hs⟩ ⟨t, ht, rfl⟩

/-- Admissible `paramMuTimeScale z μ` maps `[0, tf]` onto `[0, paramMuTimeScale z μ tf]`. -/
theorem paramMuTimeScale_mapsTo_and_surjOn {a b c d η μ tf : ℝ} {z : Fin 4 → ℝ} (htf : 0 ≤ tf)
    (hadm : IsParamAdmissible a b c d η z μ tf) : 0 ≤ paramMuTimeScale z μ tf ∧
      MapsTo (paramMuTimeScale z μ) (Icc 0 tf) (Icc 0 (paramMuTimeScale z μ tf)) ∧
      SurjOn (paramMuTimeScale z μ) (Icc 0 tf) (Icc 0 (paramMuTimeScale z μ tf)) := by
  obtain ⟨hreg, hμ, haff, _⟩ := (isParamAdmissible_iff a b c d η z μ tf).mp hadm
  obtain ⟨_, hα1, hσ, hc, hp⟩ := (isParamRegime_iff z).mp hreg
  have hmono := (strictMonoOn_paramMuTimeScale hα1.ne hc hp hσ hμ.ne' haff).monotoneOn
  refine ⟨by simpa only [paramMuTimeScale_zero] using hmono ⟨le_rfl, htf⟩ ⟨htf, le_rfl⟩ htf,
    fun t ht ↦ ⟨by simpa only [paramMuTimeScale_zero] using hmono ⟨le_rfl, htf⟩ ht ht.1,
      hmono ht ⟨htf, le_rfl⟩ ht.2⟩,
    by have hiv := intermediate_value_Icc htf hadm.continuousOn_paramMuTimeScale
       rwa [paramMuTimeScale_zero] at hiv⟩

/-- **Step E (`paramMuTimeScale` specialization)**: uniform convergence of `N₀(y_{μ,z}(t)) +
Ũ_n(y_{μ,z}(t))` on `[0, tf]` under `IsParamAdmissible`, with exact supremum equality. -/
theorem tendsto_picardSeq_comp_paramMuTimeScale {a b c d η μ tf R : ℝ} {z : Fin 4 → ℝ}
    (hk1 : 0 < alleeK1 a b c d) (htf : 0 ≤ tf) (hadm : IsParamAdmissible a b c d η z μ tf)
    (hR : 0 < R) (hm : 0 < volterraMinMargin a b c d η (paramMuTimeScale z μ tf) R)
    (hbound : volterraGamma (alleeK1 a b c d) (paramMuTimeScale z μ tf) * (|alleeK2 a b c d| /
      volterraMinMargin a b c d η (paramMuTimeScale z μ tf) R + |alleeK3 a b| *
        volterraMaxBound a b c d η (paramMuTimeScale z μ tf) R ^ 2) ≤ R)
    (hδ : volterraContractionConst a b c d η (paramMuTimeScale z μ tf) R < 1)
    {UStar : C(↥(Icc (0 : ℝ) (paramMuTimeScale z μ tf)), ℝ)} (hU_mem : UStar ∈ Metric.closedBall
      (0 : C(↥(Icc (0 : ℝ) (paramMuTimeScale z μ tf)), ℝ)) R)
    (hU_fix : volterraOp a b c d η (paramMuTimeScale z μ tf)
      (paramMuTimeScale_mapsTo_and_surjOn htf hadm).1 UStar = UStar) :
    let r_max := paramMuTimeScale z μ tf
    let hr := (paramMuTimeScale_mapsTo_and_surjOn htf hadm).1
    (∀ n : ℕ, sSup ((fun t ↦ |(alleeN0Var a b c d η (paramMuTimeScale z μ t) + picardSeq a b c d
        η r_max hr n (Set.projIcc 0 r_max hr (paramMuTimeScale z μ t))) -
      (alleeN0Var a b c d η (paramMuTimeScale z μ t) + UStar (Set.projIcc 0 r_max hr
        (paramMuTimeScale z μ t)))|) '' Icc 0 tf) = ‖picardSeq a b c d η r_max hr n - UStar‖) ∧
    Tendsto (fun n : ℕ ↦ sSup ((fun t ↦ |(alleeN0Var a b c d η (paramMuTimeScale z μ t) +
        picardSeq a b c d η r_max hr n (Set.projIcc 0 r_max hr (paramMuTimeScale z μ t))) -
      (alleeN0Var a b c d η (paramMuTimeScale z μ t) + UStar (Set.projIcc 0 r_max hr
        (paramMuTimeScale z μ t)))|) '' Icc 0 tf)) atTop (𝓝 0) :=
  have hms := paramMuTimeScale_mapsTo_and_surjOn htf hadm
  have hcomp := tendsto_picardSeq_comp hk1 hms.1 hR hm hbound hδ hU_mem hU_fix hms.2.1
  ⟨hcomp.2.2.1 hms.2.2, hcomp.2.2.2⟩

/-! ### 5. Identification of the Adomian Series Limit (Step F) -/

private lemma intervalIntegrable_exp_sub_comb {k₁ r_max : ℝ} (hr : 0 ≤ r_max) (k₂ k₃ : ℝ)
    (F G : C(↥(Icc (0 : ℝ) r_max), ℝ)) (ρ : ℝ) : IntervalIntegrable (fun ξ ↦
      Real.exp (k₁ * (ρ - ξ)) * (k₂ * F (Set.projIcc 0 r_max hr ξ) -
        k₃ * G (Set.projIcc 0 r_max hr ξ))) volume 0 ρ :=
  ((continuous_const.mul (continuous_const.sub continuous_id)).rexp.mul
    ((continuous_const.mul (F.continuous.comp (continuous_projIcc (h := hr)))).sub
      (continuous_const.mul (G.continuous.comp
        (continuous_projIcc (h := hr)))))).intervalIntegrable 0 ρ

private lemma integral_exp_sub_split_eq {a b c d η r_max : ℝ} (hr : 0 ≤ r_max)
    (hk1 : alleeK1 a b c d ≠ 0) (hh3 : glapH3 a b c d ≠ 0)
    (hdenom : ∀ ξ ∈ Icc (0 : ℝ) r_max, alleeN0Var a b c d η ξ + d ≠ 0)
    {A B : C(↥(Icc (0 : ℝ) r_max), ℝ)}
    (hA : ∀ ρ : ↥(Icc (0 : ℝ) r_max), A ρ = (alleeN0Var a b c d η ρ.1 + d)⁻¹)
    (hB : ∀ ρ : ↥(Icc (0 : ℝ) r_max), B ρ = (alleeN0Var a b c d η ρ.1) ^ 2)
    (ρ : ↥(Icc (0 : ℝ) r_max)) : (∫ ξ in (0 : ℝ)..(ρ : ℝ), Real.exp (alleeK1 a b c d *
      ((ρ : ℝ) - ξ)) * (alleeK2 a b c d * A (Set.projIcc 0 r_max hr ξ) -
        alleeK3 a b * B (Set.projIcc 0 r_max hr ξ))) = alleeN1Var a b c d η ρ.1 := by
  have hint (k : ℝ) (F : C(↥(Icc (0 : ℝ) r_max), ℝ)) : IntervalIntegrable (fun ξ ↦ Real.exp
      (alleeK1 a b c d * (ρ.1 - ξ)) * (k * F (Set.projIcc 0 r_max hr ξ))) volume 0 ρ.1 := by
    simpa using intervalIntegrable_exp_sub_comb (k₁ := alleeK1 a b c d) hr k 0 F 0 ρ.1
  rw [alleeN1Var_eq_conv ρ.2.1 hk1 hh3 fun ξ hξ ↦ by
      simpa only [alleeN0Var_apply, add_assoc, ← glapH3_eq_glapH2_add] using
        hdenom ξ ⟨hξ.1, hξ.2.trans ρ.2.2⟩,
    intervalIntegral.integral_congr fun ξ _ ↦ mul_sub _ _ _, intervalIntegral.integral_sub
      (hint _ A) (hint _ B), ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  congr 1 <;> refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_ <;> rw [uIcc_of_le ρ.2.1] at hξ
  · rw [Set.projIcc_of_mem hr ⟨hξ.1, hξ.2.trans ρ.2.2⟩, hA, alleeN0Var_apply, add_assoc,
      ← glapH3_eq_glapH2_add]; ring
  · rw [Set.projIcc_of_mem hr ⟨hξ.1, hξ.2.trans ρ.2.2⟩, hB, alleeN0Var_apply]; ring

/-- **Step F (Identification of the Adomian series limit)**: if the Adomian partial sums
`∑_{k=1}^m N_k` remain in `B_R` and converge uniformly on `R_z` to `U_A`, and the Adomian
series `∑ A_n` and `∑ B_n` converge uniformly on `R_z` to `(N₀ + U_A + d)⁻¹` and
`(N₀ + U_A)²`, then `U_A = U*`. -/
theorem adomianLimit_eq_fixedPoint {a b c d η r_max R : ℝ} (hk1 : 0 < alleeK1 a b c d)
    (hr : 0 ≤ r_max) (hR : 0 ≤ R) (hm : 0 < volterraMinMargin a b c d η r_max R)
    (hδ : volterraContractionConst a b c d η r_max R < 1) {UStar : C(↥(Icc (0 : ℝ) r_max), ℝ)}
    (hU_mem : UStar ∈ Metric.closedBall (0 : C(↥(Icc (0 : ℝ) r_max), ℝ)) R)
    (hU_fix : volterraOp a b c d η r_max hr UStar = UStar)
    {Nseq Aseq Bseq : ℕ → C(↥(Icc (0 : ℝ) r_max), ℝ)} {U_A : C(↥(Icc (0 : ℝ) r_max), ℝ)}
    (hN_rec : ∀ (n : ℕ) (ρ : ↥(Icc (0 : ℝ) r_max)), Nseq (n + 1) ρ = ∫ ξ in (0 : ℝ)..(ρ : ℝ),
      Real.exp (alleeK1 a b c d * ((ρ : ℝ) - ξ)) * (alleeK2 a b c d *
        Aseq n (Set.projIcc 0 r_max hr ξ) - alleeK3 a b * Bseq n (Set.projIcc 0 r_max hr ξ)))
    (hU_ball : ∀ m : ℕ, 1 ≤ m →
      (∑ k ∈ Finset.Icc 1 m, Nseq k) ∈ Metric.closedBall (0 : C(↥(Icc (0 : ℝ) r_max), ℝ)) R)
    (hU_tendsto : Tendsto (fun m ↦ ∑ k ∈ Finset.Icc 1 m, Nseq k) atTop (𝓝 U_A))
    (hA_tendsto : TendstoUniformly (fun m (ρ : ↥(Icc (0 : ℝ) r_max)) ↦ ∑ n ∈ Finset.range m,
      Aseq n ρ) (fun ρ ↦ (alleeN0Var a b c d η ρ.1 + U_A ρ + d)⁻¹) atTop)
    (hB_tendsto : TendstoUniformly (fun m (ρ : ↥(Icc (0 : ℝ) r_max)) ↦ ∑ n ∈ Finset.range m,
      Bseq n ρ) (fun ρ ↦ (alleeN0Var a b c d η ρ.1 + U_A ρ) ^ 2) atTop) :
    U_A ∈ Metric.closedBall (0 : C(↥(Icc (0 : ℝ) r_max), ℝ)) R ∧
      volterraOp a b c d η r_max hr U_A = U_A ∧ U_A = UStar := by
  let k1 := alleeK1 a b c d; let k2 := alleeK2 a b c d; let k3 := alleeK3 a b
  have hU_A_mem : U_A ∈ Metric.closedBall (0 : C(↥(Icc (0 : ℝ) r_max), ℝ)) R :=
    Metric.isClosed_closedBall.mem_of_tendsto hU_tendsto (eventually_atTop.mpr ⟨1, hU_ball⟩)
  have hsum_eq : ∀ (m : ℕ) (ρ : ↥(Icc (0 : ℝ) r_max)), (∑ k ∈ Finset.Icc 1 m, Nseq k) ρ =
      ∫ ξ in (0 : ℝ)..(ρ : ℝ), Real.exp (k1 * ((ρ : ℝ) - ξ)) *
        (k2 * (∑ n ∈ Finset.range m, Aseq n) (Set.projIcc 0 r_max hr ξ) -
          k3 * (∑ n ∈ Finset.range m, Bseq n) (Set.projIcc 0 r_max hr ξ)) := fun m ρ ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos m), ContinuousMap.add_apply, ih, hN_rec m ρ,
        ← intervalIntegral.integral_add (intervalIntegrable_exp_sub_comb hr k2 k3 _ _ ρ.1)
          (intervalIntegrable_exp_sub_comb hr k2 k3 (Aseq m) (Bseq m) ρ.1)]
      exact intervalIntegral.integral_congr fun ξ _ ↦ by simp [Finset.sum_range_succ]; ring
  have hfix_pt : ∀ ρ : ↥(Icc (0 : ℝ) r_max),
      volterraOp a b c d η r_max hr U_A ρ = U_A ρ := fun ρ ↦ tendsto_nhds_unique (by
    rw [Metric.tendsto_atTop]; intro ε hε
    let Γ := volterraGamma k1 r_max; have hΓ_nn := volterraGamma_nonneg hk1 hr
    let ηε : ℝ := ε / (2 * (Γ + 1) * (|k2| + |k3| + 1)); have hηε : 0 < ηε := by positivity
    obtain ⟨N1, hN1⟩ := eventually_atTop.mp ((Metric.tendstoUniformly_iff.mp hA_tendsto) ηε hηε)
    obtain ⟨N2, hN2⟩ := eventually_atTop.mp ((Metric.tendstoUniformly_iff.mp hB_tendsto) ηε hηε)
    refine ⟨max N1 N2, fun m hm_ge ↦ ?_⟩
    rw [hsum_eq m ρ, volterraOp_apply_of_mem_closedBall hr hm hU_A_mem, volterraRaw_apply,
      Real.dist_eq]
    let SA := ∑ n ∈ Finset.range m, Aseq n; let SB := ∑ n ∈ Finset.range m, Bseq n
    have hint_m := intervalIntegrable_exp_sub_comb (k₁ := k1) hr k2 k3 SA SB ρ.1
    have hint_A := intervalIntegrable_volterra_of_mem_closedBall hr hm hU_A_mem ρ.2
    let g_diff : ℝ → ℝ := fun ξ ↦ (k2 * SA (Set.projIcc 0 r_max hr ξ) -
      k3 * SB (Set.projIcc 0 r_max hr ξ)) - volterraIntegrand a b c d η r_max hr U_A ξ
    have hint_g : IntervalIntegrable (fun ξ ↦ Real.exp (k1 * (ρ.1 - ξ)) * g_diff ξ) volume 0
        ρ.1 := (hint_m.sub hint_A).congr_ae
      (ae_of_all _ fun ξ ↦ by dsimp [g_diff, k1, k2, k3]; ring)
    rw [← intervalIntegral.integral_sub hint_m hint_A, intervalIntegral.integral_congr (g := fun
      ξ ↦ Real.exp (k1 * (ρ.1 - ξ)) * g_diff ξ) fun ξ _ ↦ by dsimp [g_diff, k1, k2, k3]; ring]
    have hm1 := le_trans (le_max_left _ _) hm_ge; have hm2 := le_trans (le_max_right _ _) hm_ge
    have h_le := abs_integral_exp_sub_mul_le hk1 (C := (|k2| + |k3|) * ηε) (by positivity)
      hint_g ρ.2 fun ξ hξ ↦ by
        have hξm : ξ ∈ Icc (0 : ℝ) r_max := ⟨hξ.1, hξ.2.trans ρ.2.2⟩
        have hA_d : |SA ⟨ξ, hξm⟩ - (alleeN0Var a b c d η ξ + U_A ⟨ξ, hξm⟩ + d)⁻¹| < ηε := by
          simpa [← Real.dist_eq, dist_comm, SA] using hN1 m hm1 ⟨ξ, hξm⟩
        have hB_d : |SB ⟨ξ, hξm⟩ - (alleeN0Var a b c d η ξ + U_A ⟨ξ, hξm⟩) ^ 2| < ηε := by
          simpa [← Real.dist_eq, dist_comm, SB] using hN2 m hm2 ⟨ξ, hξm⟩
        rw [show g_diff ξ = k2 * (SA ⟨ξ, hξm⟩ - (alleeN0Var a b c d η ξ + U_A ⟨ξ, hξm⟩ + d)⁻¹) -
            k3 * (SB ⟨ξ, hξm⟩ - (alleeN0Var a b c d η ξ + U_A ⟨ξ, hξm⟩) ^ 2) by
          dsimp [g_diff]; rw [volterraIntegrand_apply, Set.projIcc_of_mem hr hξm, div_eq_mul_inv]
          ring]
        exact (abs_sub _ _).trans <| by
          rw [abs_mul, abs_mul]; nlinarith [abs_nonneg k2, abs_nonneg k3]
    refine h_le.trans_lt (calc Γ * ((|k2| + |k3|) * ηε)
      _ ≤ (Γ + 1) * ((|k2| + |k3| + 1) * ηε) := mul_le_mul (by linarith)
          (mul_le_mul_of_nonneg_right (by linarith) hηε.le) (by positivity) (by positivity)
      _ = ε / 2 := by dsimp [ηε]; field_simp [show Γ + 1 ≠ 0 by linarith]
      _ < ε := half_lt_self hε) :
      Tendsto (fun m ↦ (∑ k ∈ Finset.Icc 1 m, Nseq k) ρ) atTop
        (𝓝 (volterraOp a b c d η r_max hr U_A ρ)))
    (tendsto_iff_dist_tendsto_zero.mpr <| tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds (tendsto_iff_dist_tendsto_zero.mp hU_tendsto)
      (fun _ ↦ dist_nonneg) fun m ↦ ContinuousMap.dist_apply_le_dist ρ)
  have hU_A_fix : volterraOp a b c d η r_max hr U_A = U_A := DFunLike.ext _ _ hfix_pt
  have hdist := (congrArg₂ dist hU_A_fix.symm hU_fix.symm).trans_le
    (volterraOp_lipschitzOn_closedBall hk1 hr hR hm hU_A_mem hU_mem)
  exact ⟨hU_A_mem, hU_A_fix, dist_eq_zero.mp (by nlinarith [dist_nonneg (x := U_A) (y := UStar)])⟩

/-- Identification of the first Adomian term `N₁` with `alleeN1Var` and `S₁ = N₀ + N₁` when `A₀`
and `B₀` match `(N₀ + d)⁻¹` and `N₀²`. -/
theorem adomian_first_term_eq_alleeN1Var {a b c d η r_max : ℝ} (hr : 0 ≤ r_max)
    (hk1 : alleeK1 a b c d ≠ 0) (hh3 : glapH3 a b c d ≠ 0)
    (hdenom : ∀ ξ ∈ Icc (0 : ℝ) r_max, alleeN0Var a b c d η ξ + d ≠ 0)
    {Nseq Aseq Bseq : ℕ → C(↥(Icc (0 : ℝ) r_max), ℝ)}
    (hN_rec : ∀ (n : ℕ) (ρ : ↥(Icc (0 : ℝ) r_max)), Nseq (n + 1) ρ = ∫ ξ in (0 : ℝ)..(ρ : ℝ),
      Real.exp (alleeK1 a b c d * ((ρ : ℝ) - ξ)) * (alleeK2 a b c d *
        Aseq n (Set.projIcc 0 r_max hr ξ) - alleeK3 a b * Bseq n (Set.projIcc 0 r_max hr ξ)))
    (hA0 : ∀ ρ : ↥(Icc (0 : ℝ) r_max), Aseq 0 ρ = (alleeN0Var a b c d η ρ.1 + d)⁻¹)
    (hB0 : ∀ ρ : ↥(Icc (0 : ℝ) r_max), Bseq 0 ρ = (alleeN0Var a b c d η ρ.1) ^ 2)
    (ρ : ↥(Icc (0 : ℝ) r_max)) : Nseq 1 ρ = alleeN1Var a b c d η ρ.1 ∧
      alleeN0Var a b c d η ρ.1 + Nseq 1 ρ = alleeS1Var a b c d η ρ.1 :=
  have h1 := (hN_rec 0 ρ).trans (integral_exp_sub_split_eq hr hk1 hh3 hdenom hA0 hB0 ρ)
  ⟨h1, by rw [h1, alleeS1Var_apply]⟩

/-! ### 6. A Posteriori and First-Order Truncation Error Estimates (Corollary) -/

/-- **A posteriori fixed-point error estimate**: for every `n ≥ 1`,
`‖Ũ_n - U*‖ ≤ (δ_z(R) / (1 - δ_z(R))) * ‖Ũ_n - Ũ_{n-1}‖`. -/
theorem picardSeq_dist_fixedPoint_le {a b c d η r_max R : ℝ} (hk1 : 0 < alleeK1 a b c d)
    (hr : 0 ≤ r_max) (hR : 0 < R) (hm : 0 < volterraMinMargin a b c d η r_max R)
    (hbound : volterraGamma (alleeK1 a b c d) r_max * (|alleeK2 a b c d| / volterraMinMargin
      a b c d η r_max R + |alleeK3 a b| * volterraMaxBound a b c d η r_max R ^ 2) ≤ R)
    (hδ : volterraContractionConst a b c d η r_max R < 1) {UStar : C(↥(Icc (0 : ℝ) r_max), ℝ)}
    (hU_mem : UStar ∈ Metric.closedBall (0 : C(↥(Icc (0 : ℝ) r_max), ℝ)) R)
    (hU_fix : volterraOp a b c d η r_max hr UStar = UStar) {n : ℕ} (hn : 1 ≤ n) :
    ‖picardSeq a b c d η r_max hr n - UStar‖ ≤ (volterraContractionConst a b c d η r_max R /
      (1 - volterraContractionConst a b c d η r_max R)) *
        ‖picardSeq a b c d η r_max hr n - picardSeq a b c d η r_max hr (n - 1)‖ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  have hMaps := volterraOp_mapsTo_closedBall hk1 hr hR hm hbound
  have hC := volterraOp_contractingWith hk1 hr hR.le hm hMaps hδ
  have := completeSpace_closedBall_continuousMap r_max R
  let x0 : ↥(Metric.closedBall (0 : C(↥(Icc (0 : ℝ) r_max), ℝ)) R) :=
    ⟨0, Metric.mem_closedBall_self hR.le⟩
  have := nonempty_closedBall_continuousMap r_max hR.le
  let Rop := hMaps.restrict (volterraOp a b c d η r_max hr) (Metric.closedBall 0 R)
    (Metric.closedBall 0 R)
  have hap := hC.aposteriori_dist_iterate_fixedPoint_le x0 (m + 1)
  rw [(hC.fixedPoint_unique (x := ⟨UStar, hU_mem⟩) (Subtype.ext hU_fix)).symm] at hap
  have hcomb := hap.trans ((div_le_div_iff_of_pos_right (sub_pos.mpr hδ)).mpr (show
      dist (Rop^[m + 1] x0) (Rop^[m + 2] x0) ≤ volterraContractionConst a b c d η r_max R *
        dist (Rop^[m] x0) (Rop^[m + 1] x0) from by
    rw [Function.iterate_succ_apply' _ (m + 1), Function.iterate_succ_apply' _ m]
    exact hC.dist_le_mul _ _))
  rw [Subtype.dist_eq, dist_comm (Rop^[m] x0), Subtype.dist_eq] at hcomb
  simp only [Rop, MapsTo.iterate_restrict, MapsTo.val_restrict_apply, x0, ← picardSeq_apply,
    dist_eq_norm] at hcomb
  exact hcomb.trans_eq (by simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]; ring)

/-- Identification of the first Picard iterate `Ũ_1 = 𝒜_z(0)` with `alleeN1Var`. -/
theorem picardSeq_one_eq_alleeN1Var {a b c d η r_max : ℝ} (hr : 0 ≤ r_max)
    (hk1 : alleeK1 a b c d ≠ 0) (hh3 : glapH3 a b c d ≠ 0)
    (hdenom : ∀ ξ ∈ Icc (0 : ℝ) r_max, alleeN0Var a b c d η ξ + d ≠ 0)
    (ρ : ↥(Icc (0 : ℝ) r_max)) : picardSeq a b c d η r_max hr 1 ρ = alleeN1Var a b c d η ρ.1 := by
  rw [picardSeq_succ, picardSeq_zero, volterraOp_apply_of_ne_zero hr (fun ξ hξ ↦ by
    simpa using hdenom ξ hξ), volterraRaw_apply]
  refine (intervalIntegral.integral_congr fun ξ hξ ↦ ?_).trans (integral_exp_sub_split_eq hr hk1
    hh3 hdenom (A := ⟨fun x ↦ (alleeN0Var a b c d η x.1 + d)⁻¹, ((continuous_alleeN0Var a b c d
      η).comp continuous_subtype_val |>.add continuous_const).inv₀ fun x ↦ hdenom x.1 x.2⟩)
    (B := ⟨fun x ↦ alleeN0Var a b c d η x.1 ^ 2,
      ((continuous_alleeN0Var a b c d η).comp continuous_subtype_val).pow 2⟩)
    (fun _ ↦ rfl) (fun _ ↦ rfl) ρ)
  rw [uIcc_of_le ρ.2.1] at hξ
  simp [volterraIntegrand_apply, Set.projIcc_of_mem hr ⟨hξ.1, hξ.2.trans ρ.2.2⟩, div_eq_mul_inv]

/-- Identification `Ũ_1 = alleeN1Var` under exponential admissibility on `[0, r_max]`. -/
theorem picardSeq_one_eq_alleeN1Var_of_exp_pos {a b c d η r_max : ℝ} (hr : 0 ≤ r_max)
    (hk1 : alleeK1 a b c d ≠ 0) (hh3 : glapH3 a b c d ≠ 0) (hdenom : ∀ ρ ∈ Icc (0 : ℝ) r_max,
      0 < glapH1 a b c d η + glapH3 a b c d * Real.exp (-alleeK1 a b c d * ρ))
    (ρ : ↥(Icc (0 : ℝ) r_max)) : picardSeq a b c d η r_max hr 1 ρ = alleeN1Var a b c d η ρ.1 :=
  picardSeq_one_eq_alleeN1Var hr hk1 hh3
    (fun ξ hξ ↦ (alleeN0Var_add_pos_of_exp_pos (hdenom ξ hξ)).ne') ρ

/-- **Corollary (First-order truncation error bounds)**: bounds on `‖U* - N₁‖`, `‖N* - S₁‖`,
pointwise error on `[0, r_max]`, and composed error on `[0, tf]`. -/
theorem first_order_truncation_estimate {a b c d η r_max R : ℝ} (hk1 : 0 < alleeK1 a b c d)
    (hr : 0 ≤ r_max) (hR : 0 < R) (hh3 : glapH3 a b c d ≠ 0)
    (hm : 0 < volterraMinMargin a b c d η r_max R)
    (hbound : volterraGamma (alleeK1 a b c d) r_max * (|alleeK2 a b c d| / volterraMinMargin
      a b c d η r_max R + |alleeK3 a b| * volterraMaxBound a b c d η r_max R ^ 2) ≤ R)
    (hδ : volterraContractionConst a b c d η r_max R < 1) {UStar : C(↥(Icc (0 : ℝ) r_max), ℝ)}
    (hU_mem : UStar ∈ Metric.closedBall (0 : C(↥(Icc (0 : ℝ) r_max), ℝ)) R)
    (hU_fix : volterraOp a b c d η r_max hr UStar = UStar) :
    let δ := volterraContractionConst a b c d η r_max R
    let N1 := picardSeq a b c d η r_max hr 1
    (∀ ρ : ↥(Icc (0 : ℝ) r_max), N1 ρ = alleeN1Var a b c d η ρ.1) ∧
    ‖UStar - N1‖ ≤ (δ / (1 - δ)) * ‖N1‖ ∧ ‖(alleeN0C a b c d η r_max + UStar) -
      (alleeN0C a b c d η r_max + N1)‖ ≤ (δ / (1 - δ)) * ‖N1‖ ∧
    (∀ (ρ : ℝ) (hρ : ρ ∈ Icc (0 : ℝ) r_max), |(alleeN0Var a b c d η ρ + UStar ⟨ρ, hρ⟩) -
      alleeS1Var a b c d η ρ| ≤ (δ / (1 - δ)) * ‖N1‖) ∧
    (∀ {tf : ℝ} {r : ℝ → ℝ}, MapsTo r (Icc (0 : ℝ) tf) (Icc (0 : ℝ) r_max) →
      (∀ t ∈ Icc (0 : ℝ) tf, |(alleeN0Var a b c d η (r t) + UStar (Set.projIcc 0 r_max hr (r t)))
        - alleeS1Var a b c d η (r t)| ≤ (δ / (1 - δ)) * ‖N1‖) ∧
      sSup ((fun t ↦ |(alleeN0Var a b c d η (r t) + UStar (Set.projIcc 0 r_max hr (r t))) -
        alleeS1Var a b c d η (r t)|) '' Icc 0 tf) ≤ (δ / (1 - δ)) * ‖N1‖) := by
  intro δ N1
  have hN1_eq : ∀ ρ : ↥(Icc (0 : ℝ) r_max), N1 ρ = alleeN1Var a b c d η ρ.1 :=
    picardSeq_one_eq_alleeN1Var hr hk1.ne' hh3
      (fun ξ hξ ↦ (hm.trans_le (volterraMinMargin_le_add_zero hR.le hξ)).ne')
  have h_est : ‖UStar - N1‖ ≤ (δ / (1 - δ)) * ‖N1‖ := by
    simpa only [Nat.sub_self, picardSeq_zero, sub_zero, norm_sub_rev] using
      picardSeq_dist_fixedPoint_le hk1 hr hR hm hbound hδ hU_mem hU_fix (n := 1) le_rfl
  refine ⟨hN1_eq, h_est, by simpa only [add_sub_add_left_eq_sub] using h_est, fun ρ hρ ↦ by
    simpa [alleeS1Var_apply, ← hN1_eq ⟨ρ, hρ⟩, Real.norm_eq_abs] using
      (ContinuousMap.norm_coe_le_norm (UStar - N1) ⟨ρ, hρ⟩).trans h_est, fun {tf r} hr_map ↦ ?_⟩
  have hpt : ∀ t ∈ Icc (0 : ℝ) tf, |(alleeN0Var a b c d η (r t) + UStar (Set.projIcc 0 r_max hr
      (r t))) - alleeS1Var a b c d η (r t)| ≤ (δ / (1 - δ)) * ‖N1‖ := fun t ht ↦ by
    simpa [alleeS1Var_apply, ← hN1_eq ⟨r t, hr_map ht⟩, Set.projIcc_of_mem hr (hr_map ht),
      Real.norm_eq_abs] using (ContinuousMap.norm_coe_le_norm (UStar - N1) ⟨r t, hr_map ht⟩).trans
        h_est
  exact ⟨hpt, Real.sSup_le (fun _ ⟨t, ht, hy⟩ ↦ hy ▸ hpt t ht) (mul_nonneg (div_nonneg
    (volterraContractionConst_nonneg hk1 hr hR.le) (sub_pos.mpr hδ).le) (norm_nonneg _))⟩

/-- **Corollary (`paramMuTimeScale` specialization)**: first-order truncation bound on `[0, tf]`
for `y_{μ, z}` under `IsParamAdmissible`. -/
theorem first_order_truncation_estimate_paramMuTimeScale {a b c d η μ tf R : ℝ}
    {z : Fin 4 → ℝ} (hk1 : 0 < alleeK1 a b c d) (htf : 0 ≤ tf)
    (hadm : IsParamAdmissible a b c d η z μ tf) (hR : 0 < R) (hh3 : glapH3 a b c d ≠ 0)
    (hm : 0 < volterraMinMargin a b c d η (paramMuTimeScale z μ tf) R)
    (hbound : volterraGamma (alleeK1 a b c d) (paramMuTimeScale z μ tf) * (|alleeK2 a b c d| /
      volterraMinMargin a b c d η (paramMuTimeScale z μ tf) R + |alleeK3 a b| *
        volterraMaxBound a b c d η (paramMuTimeScale z μ tf) R ^ 2) ≤ R)
    (hδ : volterraContractionConst a b c d η (paramMuTimeScale z μ tf) R < 1)
    {UStar : C(↥(Icc (0 : ℝ) (paramMuTimeScale z μ tf)), ℝ)} (hU_mem : UStar ∈ Metric.closedBall
      (0 : C(↥(Icc (0 : ℝ) (paramMuTimeScale z μ tf)), ℝ)) R)
    (hU_fix : volterraOp a b c d η (paramMuTimeScale z μ tf) (paramMuTimeScale_mapsTo_and_surjOn
      htf hadm).1 UStar = UStar) : let r_max := paramMuTimeScale z μ tf
    let hr := (paramMuTimeScale_mapsTo_and_surjOn htf hadm).1
    let δ := volterraContractionConst a b c d η r_max R; let N1 := picardSeq a b c d η r_max hr 1
    (∀ t ∈ Icc (0 : ℝ) tf, |(alleeN0Var a b c d η (paramMuTimeScale z μ t) + UStar (Set.projIcc 0
      r_max hr (paramMuTimeScale z μ t))) - alleeS1Var a b c d η (paramMuTimeScale z μ t)| ≤
        (δ / (1 - δ)) * ‖N1‖) ∧ sSup ((fun t ↦ |(alleeN0Var a b c d η (paramMuTimeScale z μ t) +
      UStar (Set.projIcc 0 r_max hr (paramMuTimeScale z μ t))) -
        alleeS1Var a b c d η (paramMuTimeScale z μ t)|) '' Icc 0 tf) ≤ (δ / (1 - δ)) * ‖N1‖ :=
  have hms := paramMuTimeScale_mapsTo_and_surjOn htf hadm
  (first_order_truncation_estimate hk1 hms.1 hR hh3 hm hbound hδ hU_mem hU_fix).2.2.2.2 hms.2.1

end Papers.arxiv_2606_18291
