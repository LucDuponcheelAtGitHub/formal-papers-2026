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
public import Papers.arxiv_2606_18291.MuScaledCancerModel
public import Papers.arxiv_2606_18291.BromwichResidueInversion
public import Papers.arxiv_2606_18291.AdmissibilityOptimality
public import Papers.arxiv_2606_18291.FixedPointAdomian
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Topology.ContinuousMap.Compact
public import TauCeti.Analysis.Contour.Residue.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Intended-Domain Non-Vacuity Witnesses and Source Erratum Counterexample

Provides concrete intended-domain instantiations of the main theorems of Lopez, Carmenate, and
Correa-Morris (`arXiv:2606.18291`) and a compiling counterexample on canonical carriers for the
source Exponential Order Theorem Part 1, under standard Lean axioms.

## Source correspondence

* `\label{t:mu_exponential_order}` Part 1 erratum & repaired witnesses: `invSqrtFun`,
  `exponentialOrder_part1_counterexample`, `hasMuGenLaplace_khalil_muEigenfunc_witness`,
  `invFourthRootFun`, `hasMuGenLaplace_khalil_quarterInv_witness`.
* `\label{thm:admissibility_finiteness_S1}`, `\label{thm:admissible_minimizer}`:
  `alleeWitness_coeffs`, `witnessParamVec`, `admissibleBox`, `isParamAdmissible_witnessParamVec`,
  `alleeS1Var_witness_admissible_finiteness`, `admissibleBox_nontrivial_compact_subset`,
  `admissibleBox_minimizer_exists`, `muScaledCancerModel_khalil_witness`.
* `\label{thm:fixed_point_convergence_transform_adomian}`,
  `\label{cor:first_order_truncation_estimate}`: `volterraGamma_witness_le`,
  `volterraMinMargin_witness_ge`, `volterraMaxBound_witness_eq`,
  `volterra_witness_contraction_bounds`, `volterra_witness_fixedPoint_and_ode`,
  `volterra_witness_paramMuTimeScale_convergence`.
* `\label{t:inverse_mu}`, `\label{t:residue_mu_transform}`:
  `rationalTwoPole_khalil_muGenLaplace_witness`, `rationalTwoPole_khalil_inverse_mu_witness`,
  `rationalTwoPole_khalil_residue_witness`.

## Formalization Notes

In `\label{t:mu_exponential_order}` Part 1, assuming only Lebesgue local integrability on
`[0, ∞)` with an exponential-order bound for `t ≥ t₀ > 0` does not guarantee integrability of
`f(t) / T(t / μ, α)` on `(0, t₀]`: for `T(ω, a) = ω^(1 - a)`, `α = 1/2`, `μ = 1`, and
`f(t) = t^(-1/2)` on `(0, ∞)`, every stated hypothesis holds while `CC_{T,1}^{1/2}[f](1, 1)`
fails to exist because `exp(-2√t) * t⁻¹` is not integrable on `(0, 1]`.
-/

public section

namespace Papers.arxiv_2606_18291

open Complex Filter MeasureTheory Set
open scoped Topology Interval

/-! ### 1. Exponential-Order Counterexample and Repaired Instantiations -/

section ExponentialOrderErratum

/-- Test function `f(t) = t ^ (-1 / 2)` for `t > 0` and `0` otherwise. -/
noncomputable def invSqrtFun (t : ℝ) : ℝ := if 0 < t then t ^ (-(1 / 2 : ℝ)) else 0
/-- Definitional unfolding lemma for `invSqrtFun`. -/
theorem invSqrtFun_def :
    invSqrtFun = fun t : ℝ ↦ if 0 < t then t ^ (-(1 / 2 : ℝ)) else 0 := by rfl
/-- Pointwise evaluation formula for `invSqrtFun`. -/
@[grind =] theorem invSqrtFun_apply (t : ℝ) :
    invSqrtFun t = if 0 < t then t ^ (-(1 / 2 : ℝ)) else 0 := by rfl
/-- Evaluation of `invSqrtFun` for `t > 0`. -/
theorem invSqrtFun_of_pos {t : ℝ} (ht : 0 < t) : invSqrtFun t = t ^ (-(1 / 2 : ℝ)) := by
  rw [invSqrtFun_apply, ite_eq_left_iff.mpr fun h ↦ absurd ht h]

/-- `invSqrtFun` is Borel measurable on `ℝ`. -/
theorem measurable_invSqrtFun : Measurable invSqrtFun := by
  rw [invSqrtFun_def]
  exact Measurable.ite measurableSet_Ioi (measurable_id.pow_const _) measurable_const

private lemma integrableOn_rpow_Ioc_of_gt_neg_one {p b : ℝ} (hp : -1 < p) (hb : 0 ≤ b) :
    IntegrableOn (fun t : ℝ ↦ if 0 < t then t ^ p else 0) (Ioc 0 b) :=
  ((intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mp
    (intervalIntegral.intervalIntegrable_rpow' hp (a := 0) (b := b))).congr_fun
      (fun _ ht ↦ (ite_eq_left_iff.mpr fun h ↦ absurd ht.1 h).symm) measurableSet_Ioc

/-- For every `b ≥ 0`, `invSqrtFun` is integrable on `(0, b]`. -/
theorem integrableOn_invSqrtFun_Ioc {b : ℝ} (hb : 0 ≤ b) :
    IntegrableOn invSqrtFun (Ioc 0 b) := by
  rw [invSqrtFun_def]; exact integrableOn_rpow_Ioc_of_gt_neg_one (by norm_num) hb

/-- `invSqrtFun` is locally integrable on `[0, ∞)` with respect to Lebesgue measure. -/
theorem locallyIntegrableOn_invSqrtFun : LocallyIntegrableOn invSqrtFun (Ici 0) := fun x hx ↦
  ⟨Icc 0 (x + 1),
    mem_nhdsWithin.mpr ⟨Iio (x + 1), isOpen_Iio, by simp, fun _ hy ↦ ⟨hy.2, hy.1.le⟩⟩,
    by rw [integrableOn_Icc_iff_integrableOn_Ioc]
       exact integrableOn_invSqrtFun_Ioc (by linarith [mem_Ici.mp hx])⟩

private lemma genTimeScale_khalil_half {t : ℝ} (ht : 0 ≤ t) :
    genTimeScale (fun ω a ↦ ω ^ (1 - a)) (1 / 2) t = 2 * t ^ (1 / 2 : ℝ) := by
  rw [genTimeScale_apply, intervalIntegral.integral_congr_ae (ae_of_all _ fun ω hω ↦ show
      (ω ^ (1 - (1 / 2 : ℝ)))⁻¹ = ω ^ (-(1 / 2 : ℝ)) by
    rw [uIoc_of_le ht] at hω; rw [← Real.rpow_neg hω.1.le]; congr 1; norm_num),
    integral_rpow (Or.inl (by norm_num)), Real.zero_rpow (by norm_num)]
  norm_num; ring

/-- On `[1, ∞)`, `|invSqrtFun t| ≤ 1 * E_{1/2}(0, t)` for the Khalil kernel. -/
theorem abs_invSqrtFun_le_genEigenfunc {t : ℝ} (ht : 1 ≤ t) :
    |invSqrtFun t| ≤
      1 * genEigenfunc (fun ω a ↦ ω ^ (1 - a)) (1 / 2) ((1 : ℝ) * 0) (t / 1) := by
  have ht0 : 0 < t := by linarith
  rw [invSqrtFun_of_pos ht0, mul_zero, genEigenfunc_apply, zero_mul, Real.exp_zero, mul_one,
    abs_of_pos (Real.rpow_pos_of_pos ht0 _)]
  exact Real.rpow_le_one_of_one_le_of_nonpos ht (by norm_num)

/-- Negation of the unguarded conclusion: `CC_{T,1}^{1/2}[invSqrtFun](1, 1)` does not exist for
the Khalil kernel `T(ω, a) = ω ^ (1 - a)`. -/
theorem not_hasMuGenLaplace_invSqrtFun :
    ¬ HasMuGenLaplace (fun ω a ↦ ω ^ (1 - a)) (1 / 2) 1 invSqrtFun (1 : ℂ) := by
  intro hhas; rw [hasMuGenLaplace_iff] at hhas
  have hconst_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-2) * t⁻¹) (Ioc 0 1) := by
    refine (hhas.mono_set (Ioc_subset_Ioi_self : Ioc (0 : ℝ) 1 ⊆ Ioi 0)).norm.mono'
      ((continuousOn_const.mul (continuousOn_id.inv₀ fun t (ht : t ∈ Ioc (0 : ℝ) 1) ↦
        ht.1.ne')).aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht0 : 0 < t := ht.1
    have hT : 0 < (t / 1) ^ (1 - (1 / 2 : ℝ)) := Real.rpow_pos_of_pos (by linarith) _
    simp only [Real.norm_eq_abs, norm_mul, muEigenfuncℂ_apply, Complex.norm_exp, norm_inv,
      Complex.norm_real]
    have hre : ((-1 : ℂ) * (muTimeScale (fun ω a ↦ ω ^ (1 - a)) (1 / 2) 1 t : ℂ)).re =
        -(2 * t ^ (1 / 2 : ℝ)) := by
      rw [muTimeScale_one, genTimeScale_khalil_half ht0.le]; simp
    have hpow : t ^ (-(1 / 2 : ℝ)) * ((t / 1) ^ (1 - (1 / 2 : ℝ)))⁻¹ = t⁻¹ := by
      rw [div_one, ← Real.rpow_neg ht0.le, ← Real.rpow_add ht0]
      norm_num; exact Real.rpow_neg_one t
    have hle_sqrt : t ^ (1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one ht0.le ht.2 (by norm_num)
    rw [hre, invSqrtFun_of_pos ht0, abs_of_pos (Real.exp_pos _), abs_of_pos ht0,
      abs_of_pos (Real.rpow_pos_of_pos ht0 _), abs_of_pos hT, mul_assoc, hpow]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (inv_pos.mpr ht0).le
  have hinv_int : IntegrableOn (fun t : ℝ ↦ t⁻¹) (Ioc 0 1) :=
    IntegrableOn.congr_fun (Integrable.const_mul hconst_int (Real.exp 2))
      (fun t _ ↦ by rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul])
      measurableSet_Ioc
  have hint_iv := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hinv_int
  rw [intervalIntegrable_inv_iff] at hint_iv
  rcases hint_iv with h01 | h0mem <;> [norm_num at h01; exact h0mem (by simp)]

/-- Counterexample witnessing all hypotheses of the unguarded Exponential Order Theorem Part 1
while falsifying existence of `CC_{T, 1}^{1/2}[invSqrtFun](1, 1)`. -/
theorem exponentialOrder_part1_counterexample :
    IsGenLaplaceKernel (fun ω a ↦ ω ^ (1 - a)) (1 / 2) ∧
      ((0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1) ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) ≤ 1 ∧
      (0 : ℝ) < (1 : ℂ).re ∧ Measurable invSqrtFun ∧
      LocallyIntegrableOn invSqrtFun (Ici 0) ∧
      (∀ b ≥ (0 : ℝ), IntegrableOn invSqrtFun (Ioc 0 b)) ∧
      (∀ t ≥ (1 : ℝ),
        |invSqrtFun t| ≤ 1 * genEigenfunc (fun ω a ↦ ω ^ (1 - a)) (1 / 2) ((1 : ℝ) * 0) (t / 1)) ∧
      ¬ HasMuGenLaplace (fun ω a ↦ ω ^ (1 - a)) (1 / 2) 1 invSqrtFun (1 : ℂ) :=
  ⟨isGenLaplaceKernel_khalil (by norm_num), ⟨by norm_num, by norm_num⟩, zero_lt_one,
    zero_lt_one, zero_le_one, by simp, measurable_invSqrtFun, locallyIntegrableOn_invSqrtFun,
    fun _ hb ↦ integrableOn_invSqrtFun_Ioc hb, fun _ ht ↦ abs_invSqrtFun_le_genEigenfunc ht,
    not_hasMuGenLaplace_invSqrtFun⟩

/-- Repaired Exponential Order Part 1 witness for the continuous decay function `E_{1/2}(-1, t)`
under the Khalil kernel (`α = 1/2`, `μ = 1`, `c = -1`, `s = 0`). -/
theorem hasMuGenLaplace_khalil_muEigenfunc_witness :
    HasMuGenLaplace (fun ω a ↦ ω ^ (1 - a)) (1 / 2) 1
      (muEigenfunc (fun ω a ↦ ω ^ (1 - a)) (1 / 2) 1 (-1)) (0 : ℂ) := by
  have hK := isGenLaplaceKernel_khalil (α := (1 / 2 : ℝ)) (by norm_num)
  have hcont : ContinuousOn (muEigenfunc (fun ω a ↦ ω ^ (1 - a)) (1 / 2) 1 (-1)) (Ici 0) := by
    rw [muEigenfunc_def]; exact Real.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (hK.continuousOn_muTimeScale zero_lt_one))
  refine hK.hasMuGenLaplace_of_exponentialOrder_of_continuousOn zero_lt_one
    ((hcont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi) zero_le_one
    (hcont.mono Icc_subset_Ici_self) zero_lt_one (M := 1) (c := -1) (fun t _ ↦ ?_) (by simp)
  rw [← muEigenfunc_eq_genEigenfunc, one_mul,
    abs_of_pos (by rw [muEigenfunc_apply]; exact Real.exp_pos _)]

/-- Unbounded test function `f(t) = t ^ (-1 / 4)` for `t > 0` and `0` otherwise. -/
noncomputable def invFourthRootFun (t : ℝ) : ℝ := if 0 < t then t ^ (-(1 / 4 : ℝ)) else 0
/-- Definitional unfolding lemma for `invFourthRootFun`. -/
theorem invFourthRootFun_def :
    invFourthRootFun = fun t : ℝ ↦ if 0 < t then t ^ (-(1 / 4 : ℝ)) else 0 := by rfl
/-- Pointwise evaluation formula for `invFourthRootFun`. -/
@[grind =] theorem invFourthRootFun_apply (t : ℝ) :
    invFourthRootFun t = if 0 < t then t ^ (-(1 / 4 : ℝ)) else 0 := by rfl

/-- Repaired Exponential Order Part 1 witness on `invFourthRootFun` (unbounded at `0`), where
`f(t) / T(t, 1/2) = t ^ (-3 / 4)` is integrable on `(0, 1]`. -/
theorem hasMuGenLaplace_khalil_quarterInv_witness :
    HasMuGenLaplace (fun ω a ↦ ω ^ (1 - a)) (1 / 2) 1 invFourthRootFun (1 : ℂ) := by
  have hK := isGenLaplaceKernel_khalil (α := (1 / 2 : ℝ)) (by norm_num)
  have hloc : IntegrableOn
      (fun t ↦ invFourthRootFun t * ((t / 1) ^ (1 - (1 / 2 : ℝ)))⁻¹) (Ioc 0 1) := by
    refine (integrableOn_rpow_Ioc_of_gt_neg_one (p := -(3 / 4 : ℝ)) (by norm_num)
      zero_le_one).congr_fun (fun t ht ↦ ?_) measurableSet_Ioc
    have ht0 : 0 < t := ht.1; dsimp only
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ht0 h, invFourthRootFun_apply,
      ite_eq_left_iff.mpr fun h ↦ absurd ht0 h, div_one, ← Real.rpow_neg ht0.le,
      ← Real.rpow_add ht0]; congr 1; norm_num
  refine hK.hasMuGenLaplace_of_exponentialOrder zero_lt_one (by rw [invFourthRootFun_def]; exact
    (Measurable.ite measurableSet_Ioi (measurable_id.pow_const _)
      measurable_const).aestronglyMeasurable) zero_le_one hloc zero_lt_one (M := 1) (c := 0)
    (fun t ht ↦ ?_) (by simp)
  have ht0 : 0 < t := by linarith
  rw [invFourthRootFun_apply, ite_eq_left_iff.mpr fun h ↦ absurd ht0 h, mul_zero,
    genEigenfunc_apply, zero_mul, Real.exp_zero, mul_one, abs_of_pos (Real.rpow_pos_of_pos ht0 _)]
  exact Real.rpow_le_one_of_one_le_of_nonpos ht (by norm_num)

end ExponentialOrderErratum

/-! ### 2. Logistic-Allee Parameters and Parametric Admissibility Witnesses -/

section ParametricAdmissibilityWitness

/-- Model coefficients `k₁..k₄` and `h₁..h₃` at `a = 1, b = 10, c = 1, d = 1, η = 1`. -/
theorem alleeWitness_coeffs :
    alleeK1 1 10 1 1 = 6 / 5 ∧ alleeK2 1 10 1 1 = 11 / 5 ∧
      alleeK3 1 10 = 1 / 10 ∧ alleeK4 1 10 1 1 = 11 / 5 ∧
      glapH1 1 10 1 1 1 = -(5 / 6) ∧ glapH2 1 10 1 1 = 11 / 6 ∧
      glapH3 1 10 1 1 = 17 / 6 ∧ glapH1 1 10 1 1 1 + glapH3 1 10 1 1 = 2 := by
  rw [alleeK1_apply, alleeK2_apply, alleeK3_apply, alleeK4_apply,
    glapH1_apply, glapH2_apply, glapH3_apply, alleeK1_apply, alleeK4_apply]; norm_num

/-- Concrete interior transform parameter vector `z₀ = (1/2, 2, 2500, 2)`. -/
noncomputable def witnessParamVec : Fin 4 → ℝ := ![1 / 2, 2, 2500, 2]
/-- Definitional unfolding lemma for `witnessParamVec`. -/
theorem witnessParamVec_def : witnessParamVec = ![1 / 2, 2, 2500, 2] := by rfl
/-- Pointwise coordinate evaluation lemma for `witnessParamVec`. -/
@[grind =] theorem witnessParamVec_apply (i : Fin 4) :
    witnessParamVec i = (![1 / 2, 2, 2500, 2] : Fin 4 → ℝ) i := by rfl

/-- Exact evaluation `paramMuTimeScale witnessParamVec 1 1 = 1 / 100`. -/
theorem paramMuTimeScale_witnessParamVec :
    paramMuTimeScale witnessParamVec 1 1 = 1 / 100 := by
  rw [paramMuTimeScale_one, paramTimeScale_apply]
  simp only [witnessParamVec_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [show (2500 : ℝ) = 50 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
    show (2 : ℝ) * ((1 / 2 : ℝ) - 1) = -1 by norm_num, Real.rpow_neg_one,
    show (1 + (2 : ℝ) * (1 - 1 / 2) * 1) = 2 by norm_num,
    show (1 - (2 : ℝ)) = -1 by norm_num, Real.rpow_neg_one]; norm_num

/-- Non-singleton 4D compact box `[1/4, 3/4] × [1, 2] × [2500, 5000] × [2, 3]`. -/
noncomputable def admissibleBox : Set (Fin 4 → ℝ) :=
  Set.pi Set.univ ![Icc (1 / 4) (3 / 4), Icc 1 2, Icc 2500 5000, Icc 2 3]
/-- Definitional unfolding lemma for `admissibleBox`. -/
theorem admissibleBox_def : admissibleBox =
    Set.pi Set.univ ![Icc (1 / 4) (3 / 4), Icc 1 2, Icc 2500 5000, Icc 2 3] := by rfl

/-- Membership equivalence for `admissibleBox`. -/
theorem mem_admissibleBox_iff (z : Fin 4 → ℝ) :
    z ∈ admissibleBox ↔ z 0 ∈ Icc (1 / 4 : ℝ) (3 / 4) ∧ z 1 ∈ Icc (1 : ℝ) 2 ∧
      z 2 ∈ Icc (2500 : ℝ) 5000 ∧ z 3 ∈ Icc (2 : ℝ) 3 := by
  rw [admissibleBox_def, Set.mem_univ_pi]
  exact ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ i ↦ by fin_cases i <;> assumption⟩

private lemma paramMuTimeScale_le_of_mem_admissibleBox {z : Fin 4 → ℝ} (hz : z ∈ admissibleBox) :
    IsParamRegime z ∧ (∀ t ∈ Icc (0 : ℝ) 1, 0 < 1 + z 1 * (1 - z 0) * (t / 1)) ∧
      paramMuTimeScale z 1 1 ≤ 4 / 7 := by
  obtain ⟨⟨h0l, h0u⟩, ⟨h1l, _⟩, ⟨h2l, _⟩, ⟨h3l, _⟩⟩ := (mem_admissibleBox_iff z).mp hz
  have hreg : IsParamRegime z :=
    (isParamRegime_iff z).mpr ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have haff : ∀ t ∈ Icc (0 : ℝ) 1, 0 < 1 + z 1 * (1 - z 0) * (t / 1) := fun t ht ↦ by
    have := mul_nonneg (mul_nonneg (by linarith : 0 ≤ z 1) (by linarith : 0 ≤ 1 - z 0))
      (by linarith [ht.1] : 0 ≤ t / 1); linarith
  have hsig : z 2 ^ (z 0 - 1) ≤ 1 / 7 := by
    have h7pow : (7 : ℝ) ≤ z 2 ^ (1 / 4 : ℝ) :=
      (show ((7 : ℝ) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) = 7 by
          rw [← Real.rpow_mul (by norm_num)]; norm_num).symm.trans_le
        (Real.rpow_le_rpow (by positivity)
          (by rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; linarith)
          (by norm_num))
    have hle1 := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ z 2)
      (by linarith : z 0 - 1 ≤ -(1 / 4 : ℝ))
    rw [Real.rpow_neg (by linarith)] at hle1
    exact hle1.trans (((inv_le_inv₀ (Real.rpow_pos_of_pos (by linarith) _) (by norm_num)).mpr
      h7pow).trans (by norm_num))
  have hOm : paramOmega z 1 1 ≤ 4 := by
    rw [paramOmega_apply, one_mul, div_one, mul_one]
    have h10_ge : 1 / 4 ≤ z 1 * (1 - z 0) := by nlinarith
    have hden_pos : 0 < z 1 * (1 - z 0) * (z 3 - 1) := mul_pos (by linarith) (by linarith)
    have hden_ge : 1 / 4 ≤ z 1 * (1 - z 0) * (z 3 - 1) := by nlinarith
    have hnum_le : 1 - (1 + z 1 * (1 - z 0)) ^ (1 - z 3) ≤ 1 := by
      linarith [Real.rpow_pos_of_pos (by linarith : 0 < 1 + z 1 * (1 - z 0)) (1 - z 3)]
    rw [show z 1 * (1 - z 0) * (1 - z 3) = -(z 1 * (1 - z 0) * (z 3 - 1)) by ring,
      div_neg, ← neg_div, neg_sub]
    exact (div_le_div_of_nonneg_right hnum_le hden_pos.le).trans
      ((one_div_le hden_pos (by norm_num)).mpr hden_ge |>.trans (by norm_num))
  have hOm_nn := (paramOmega_pos zero_lt_one (by linarith) (by linarith) (by linarith)
    one_ne_zero (haff 1 ⟨zero_le_one, le_rfl⟩)).le
  exact ⟨hreg, haff, by
    rw [paramMuTimeScale_eq_sigma_mul_paramOmega]
    exact (mul_le_mul hsig hOm hOm_nn (by norm_num)).trans (by norm_num)⟩

/-- Every parameter vector in `admissibleBox` is admissible for `a = 1, b = 10, c = 1, d = 1,
η = 1` at `μ = 1`, `tf = 1`. -/
theorem isParamAdmissible_of_mem_admissibleBox {z : Fin 4 → ℝ} (hz : z ∈ admissibleBox) :
    IsParamAdmissible 1 10 1 1 1 z 1 1 := by
  obtain ⟨hreg, haff, hy_le⟩ := paramMuTimeScale_le_of_mem_admissibleBox hz
  obtain ⟨_, hα1, hσ, hc, hp⟩ := (isParamRegime_iff z).mp hreg
  have hmono := (strictMonoOn_paramMuTimeScale hα1.ne hc hp hσ one_ne_zero haff).monotoneOn
  obtain ⟨hk1, _, _, _, hh1, _, hh3, _⟩ := alleeWitness_coeffs
  refine (isParamAdmissible_iff ..).mpr ⟨hreg, zero_lt_one, haff, fun t ht ↦ ?_⟩
  have hyt := (hmono ht ⟨zero_le_one, le_rfl⟩ ht.2).trans hy_le
  have hexp_ge := (show (1 / 3 : ℝ) < Real.exp (-1) by
      rw [Real.exp_neg, one_div]
      exact (inv_lt_inv₀ (by norm_num) (Real.exp_pos 1)).mpr Real.exp_one_lt_three).trans_le
    (Real.exp_le_exp.mpr (by rw [hk1]; linarith :
      -1 ≤ -alleeK1 1 10 1 1 * paramMuTimeScale z 1 t))
  rw [hh1, hh3]; nlinarith

/-- Concrete admissibility witness at `witnessParamVec = (1/2, 2, 2500, 2)`. -/
theorem isParamAdmissible_witnessParamVec :
    IsParamAdmissible 1 10 1 1 1 witnessParamVec 1 1 :=
  isParamAdmissible_of_mem_admissibleBox (by
    rw [mem_admissibleBox_iff]; simp [witnessParamVec_apply]; norm_num)

/-- Finiteness, positivity, continuity, and boundedness of `S₁(y_{1, z₀}(·))` on `[0, 1]`. -/
theorem alleeS1Var_witness_admissible_finiteness (m : ℕ) (tData nData : Fin m → ℝ)
    (htData : ∀ i : Fin m, tData i ∈ Icc (0 : ℝ) 1) :
    (∀ t ∈ Icc (0 : ℝ) 1, 0 < alleeN0Var 1 10 1 1 1 (paramMuTimeScale witnessParamVec 1 t) + 1) ∧
    (∃ m₀ > 0, ∀ t ∈ Icc (0 : ℝ) 1,
      m₀ ≤ alleeN0Var 1 10 1 1 1 (paramMuTimeScale witnessParamVec 1 t) + 1) ∧
    ContinuousOn (fun t ↦ alleeS1Var 1 10 1 1 1 (paramMuTimeScale witnessParamVec 1 t))
      (Icc 0 1) ∧
    BddAbove ((fun t ↦ |alleeS1Var 1 10 1 1 1 (paramMuTimeScale witnessParamVec 1 t)|) ''
      Icc 0 1) ∧
    0 ≤ dataObjective 1 10 1 1 1 (paramMuTimeScale witnessParamVec 1) m tData nData ∧
    ∃ M ≥ 0,
      (∀ t ∈ Icc (0 : ℝ) 1, |alleeS1Var 1 10 1 1 1 (paramMuTimeScale witnessParamVec 1 t)| ≤ M) ∧
      dataObjective 1 10 1 1 1 (paramMuTimeScale witnessParamVec 1) m tData nData ≤
        M + ∑ i : Fin m, |nData i| :=
  have hfin := admissibility_finiteness_S1_paramMuTimeScale m tData nData zero_le_one
    isParamAdmissible_witnessParamVec htData
  ⟨hfin.1, hfin.2.1, hfin.2.2.2.2.2.2.1, hfin.2.2.2.2.2.2.2.2.2.2.1,
    hfin.2.2.2.2.2.2.2.2.2.2.2.1, hfin.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-- `admissibleBox` is non-singleton, compact, and contained in the admissible parameter set. -/
theorem admissibleBox_nontrivial_compact_subset :
    witnessParamVec ∈ admissibleBox ∧ admissibleBox.Nontrivial ∧ IsCompact admissibleBox ∧
      admissibleBox ⊆ {z : Fin 4 → ℝ | IsParamAdmissible 1 10 1 1 1 z 1 1} := by
  have hmem : witnessParamVec ∈ admissibleBox := by
    rw [mem_admissibleBox_iff]; simp [witnessParamVec_apply]; norm_num
  have hne : witnessParamVec ≠ ![3 / 4, 2, 5000, 3] := fun heq ↦ by
    have h0 := congrFun heq 0; simp [witnessParamVec_apply] at h0; norm_num at h0
  exact ⟨hmem, ⟨witnessParamVec, hmem, ![3 / 4, 2, 5000, 3],
      (mem_admissibleBox_iff _).mpr (by norm_num), hne⟩,
    by rw [admissibleBox_def]
       exact isCompact_univ_pi fun i ↦ by fin_cases i <;> exact isCompact_Icc,
    fun _ hz ↦ isParamAdmissible_of_mem_admissibleBox hz⟩

/-- Existence of a least-squares minimizer over `admissibleBox` for any dataset on `[0, 1]`. -/
theorem admissibleBox_minimizer_exists (m : ℕ) (tData nData : Fin m → ℝ)
    (htData : ∀ i : Fin m, tData i ∈ Icc (0 : ℝ) 1) :
    ∃ zStar ∈ admissibleBox,
      IsMinOn (fun z ↦ dataObjective 1 10 1 1 1 (paramMuTimeScale z 1) m tData nData)
        admissibleBox zStar ∧
      ContinuousOn (fun t ↦ alleeS1Var 1 10 1 1 1 (paramMuTimeScale zStar 1 t)) (Icc 0 1) ∧
      BddAbove ((fun t ↦ |alleeS1Var 1 10 1 1 1 (paramMuTimeScale zStar 1 t)|) '' Icc 0 1) := by
  obtain ⟨hmem, _, hcomp, hadm⟩ := admissibleBox_nontrivial_compact_subset
  obtain ⟨zStar, hzStar, hmin, hcont, hbdd, _⟩ := admissible_minimizer_paramMuTimeScale m
    tData nData zero_le_one ⟨witnessParamVec, hmem⟩ hcomp hadm htData
  exact ⟨zStar, hzStar, hmin, hcont, hbdd⟩

/-- Concrete instantiation of the `μ`-scaled cancer model transform for `muGlapN0` under the
Khalil kernel at `α = 1/2`, `μ = 1`, `a = 1, b = 10, c = 1, d = 1, η = 1`. -/
theorem muScaledCancerModel_khalil_witness {s : ℂ} (hs : (6 / 5 : ℝ) < s.re) :
    HasMuGenLaplace (fun ω a ↦ ω ^ (1 - a)) (1 / 2) 1 (muGlapN0 (fun ω a ↦ ω ^ (1 - a))
      (1 / 2) 1 1 10 1 1 1) s ∧
      muGenLaplace (fun ω a ↦ ω ^ (1 - a)) (1 / 2) 1 (muGlapN0 (fun ω a ↦ ω ^ (1 - a))
        (1 / 2) 1 1 10 1 1 1) s =
        (1 : ℂ) / (s - (6 / 5 : ℂ)) - (11 / 5 : ℂ) / (s * (s - (6 / 5 : ℂ))) := by
  obtain ⟨hk1, _, _, hk4, _⟩ := alleeWitness_coeffs
  have hres := (isGenLaplaceKernel_khalil (α := (1 / 2 : ℝ)) (by norm_num)).muGenLaplace_muGlapN0
    zero_lt_one (a := 1) (b := 10) (c := 1) (d := 1) (η := 1) (by linarith)
    (by rw [hk1, max_eq_right (by norm_num)]; exact hs)
  exact ⟨hres.1, by rw [hres.2, hk1, hk4]; push_cast; ring⟩

end ParametricAdmissibilityWitness

/-! ### 3. Contraction-Ball, Fixed-Point, Picard, and ODE Witnesses -/

section FixedPointWitness

private lemma exp_k1_rho_bounds {ρ : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) (1 / 100)) :
    1 ≤ Real.exp (alleeK1 1 10 1 1 * ρ) ∧ Real.exp (alleeK1 1 10 1 1 * ρ) ≤ 250 / 247 := by
  obtain ⟨hk1, _⟩ := alleeWitness_coeffs; rw [hk1]
  have := (Real.exp_le_exp.mpr (by linarith [hρ.2] : (6 / 5 : ℝ) * ρ ≤ 3 / 250)).trans
    (Real.exp_bound_div_one_sub_of_interval (x := (3 / 250 : ℝ)) (by norm_num) (by norm_num))
  exact ⟨Real.one_le_exp (by linarith [hρ.1]), by linarith⟩

/-- Explicit upper bound `volterraGamma (alleeK1 1 10 1 1) (1 / 100) ≤ 5 / 494`. -/
theorem volterraGamma_witness_le :
    volterraGamma (alleeK1 1 10 1 1) (1 / 100) ≤ 5 / 494 := by
  obtain ⟨hk1, _⟩ := alleeWitness_coeffs
  rw [volterraGamma_apply, hk1, show (6 / 5 : ℝ) * (1 / 100) = 3 / 250 by norm_num]
  have := Real.exp_bound_div_one_sub_of_interval (x := (3 / 250 : ℝ)) (by norm_num) (by norm_num)
  linarith

/-- Explicit lower bound `5 / 6 ≤ volterraMinMargin 1 10 1 1 1 (1 / 100) 1`. -/
theorem volterraMinMargin_witness_ge :
    5 / 6 ≤ volterraMinMargin 1 10 1 1 1 (1 / 100) 1 := by
  obtain ⟨_, _, _, _, hh1, hh2, _⟩ := alleeWitness_coeffs; rw [volterraMinMargin_apply]
  have hle : 11 / 6 ≤ sInf ((fun ρ ↦ alleeN0Var 1 10 1 1 1 ρ + 1) '' Icc 0 (1 / 100)) := by
    refine le_csInf ⟨alleeN0Var 1 10 1 1 1 0 + 1, ⟨0, ⟨le_rfl, by norm_num⟩, rfl⟩⟩ ?_
    rintro _ ⟨ρ, hρ, rfl⟩
    have := (exp_k1_rho_bounds hρ).2; dsimp only; rw [alleeN0Var_apply, hh1, hh2]; linarith
  linarith

/-- Exact evaluation `volterraMaxBound 1 10 1 1 1 (1 / 100) 1 = 2`. -/
theorem volterraMaxBound_witness_eq :
    volterraMaxBound 1 10 1 1 1 (1 / 100) 1 = 2 := by
  obtain ⟨_, _, _, _, hh1, hh2, _⟩ := alleeWitness_coeffs; rw [volterraMaxBound_apply]
  have hbd : ∀ y ∈ (fun ρ ↦ |alleeN0Var 1 10 1 1 1 ρ|) '' Icc 0 (1 / 100), y ≤ 1 := by
    rintro _ ⟨ρ, hρ, rfl⟩; obtain ⟨h1, h2⟩ := exp_k1_rho_bounds hρ
    dsimp only; rw [alleeN0Var_apply, hh1, hh2]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [le_antisymm (Real.sSup_le hbd zero_le_one)
    (le_csSup ⟨1, hbd⟩ ⟨0, ⟨le_rfl, by norm_num⟩, by simp⟩)]; norm_num

/-- Verification of the Volterra ball-invariance bound and strict contraction inequality
`volterraContractionConst 1 10 1 1 1 (1 / 100) 1 < 1` at `R = 1`, `r_max = 1 / 100`. -/
theorem volterra_witness_contraction_bounds :
    0 < volterraMinMargin 1 10 1 1 1 (1 / 100) 1 ∧
      volterraGamma (alleeK1 1 10 1 1) (1 / 100) *
        (|alleeK2 1 10 1 1| / volterraMinMargin 1 10 1 1 1 (1 / 100) 1 +
          |alleeK3 1 10| * volterraMaxBound 1 10 1 1 1 (1 / 100) 1 ^ 2) ≤ 1 ∧
      volterraContractionConst 1 10 1 1 1 (1 / 100) 1 < 1 := by
  obtain ⟨hk1, hk2, hk3, _⟩ := alleeWitness_coeffs
  have hm := volterraMinMargin_witness_ge
  have hM := volterraMaxBound_witness_eq; have hΓ_le := volterraGamma_witness_le
  refine ⟨by linarith, ?_, ?_⟩
  · rw [hk2, hk3, hM, abs_of_pos (by norm_num), abs_of_pos (by norm_num)]
    have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 11 / 5) (by norm_num) hm
    exact (mul_le_mul hΓ_le (by linarith : (11 / 5 : ℝ) /
      volterraMinMargin 1 10 1 1 1 (1 / 100) 1 + (1 / 10) * 2 ^ 2 ≤ 76 / 25)
      (by positivity) (by norm_num)).trans (by norm_num)
  · rw [volterraContractionConst_apply, hk2, hk3, hM, abs_of_pos (by norm_num),
      abs_of_pos (by norm_num)]
    have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 11 / 5) (by norm_num)
      (by nlinarith : (5 / 6 : ℝ) ^ 2 ≤ volterraMinMargin 1 10 1 1 1 (1 / 100) 1 ^ 2)
    exact (mul_le_mul hΓ_le (by linarith : (11 / 5 : ℝ) /
      volterraMinMargin 1 10 1 1 1 (1 / 100) 1 ^ 2 + 2 * (1 / 10) * 2 ≤ 446 / 125)
      (by positivity) (by norm_num)).trans_lt (by norm_num)

/-- Ball invariance, unique fixed point `U* ∈ closedBall 0 1`, uniform Picard convergence,
first-order Adomian truncation bound, and logistic-Allee ODE satisfaction on `[0, 1 / 100]`. -/
theorem volterra_witness_fixedPoint_and_ode :
    let r_max : ℝ := 1 / 100
    let hr : 0 ≤ r_max := by norm_num
    MapsTo (volterraOp 1 10 1 1 1 r_max hr) (Metric.closedBall 0 1) (Metric.closedBall 0 1) ∧
    ∃! UStar ∈ Metric.closedBall (0 : C(↥(Icc (0 : ℝ) r_max), ℝ)) 1,
      volterraOp 1 10 1 1 1 r_max hr UStar = UStar ∧
      Tendsto (fun n ↦ picardSeq 1 10 1 1 1 r_max hr n) atTop (𝓝 UStar) ∧
      (let N1 := picardSeq 1 10 1 1 1 r_max hr 1
       let δ := volterraContractionConst 1 10 1 1 1 r_max 1
       (∀ ρ : ↥(Icc (0 : ℝ) r_max), N1 ρ = alleeN1Var 1 10 1 1 1 ρ.1) ∧
       ‖UStar - N1‖ ≤ (δ / (1 - δ)) * ‖N1‖) ∧
      (let NStar : ℝ → ℝ := fun ρ ↦ alleeN0Var 1 10 1 1 1 ρ + UStar (Set.projIcc 0 r_max hr ρ)
       NStar 0 = 1 ∧ (∀ ρ ∈ Icc (0 : ℝ) r_max, 0 < NStar ρ + 1) ∧
       (∀ ρ ∈ Icc (0 : ℝ) r_max,
         HasDerivWithinAt NStar (alleeK1 1 10 1 1 * NStar ρ + alleeK2 1 10 1 1 / (NStar ρ + 1) -
           alleeK3 1 10 * NStar ρ ^ 2 - alleeK4 1 10 1 1) (Icc 0 r_max) ρ) ∧
       (∀ ρ ∈ Icc (0 : ℝ) r_max,
         HasDerivWithinAt NStar (alleeRhs 1 10 1 1 (NStar ρ)) (Icc 0 r_max) ρ)) := by
  intro r_max hr
  obtain ⟨hk1, _, _, _, _, _, hh3, _⟩ := alleeWitness_coeffs
  have hk1_pos : 0 < alleeK1 1 10 1 1 := by linarith
  obtain ⟨hm, hbound, hδ⟩ := volterra_witness_contraction_bounds
  refine ⟨volterraOp_mapsTo_closedBall hk1_pos hr zero_lt_one hm hbound, ?_⟩
  obtain ⟨UStar, ⟨hU_mem, hU_fix⟩, hU_uniq⟩ :=
    volterraOp_existsUnique_fixedPoint hk1_pos hr zero_lt_one hm hbound hδ
  have htrunc := first_order_truncation_estimate hk1_pos hr zero_lt_one (by linarith) hm hbound
    hδ hU_mem hU_fix
  have hvolt := fixedPoint_volterra_eq hr hm hU_mem hU_fix
  refine ⟨UStar, ⟨hU_mem, hU_fix,
    (tendsto_picardSeq_fixedPoint hk1_pos hr zero_lt_one hm hbound hδ hU_mem hU_fix).1,
    ⟨htrunc.1, htrunc.2.1⟩, hvolt.1, hvolt.2.1,
    fun ρ hρ ↦ fixedPoint_hasDerivWithinAt_ode hk1_pos.ne' hr hm hU_mem hU_fix hρ,
    fun ρ hρ ↦ fixedPoint_hasDerivWithinAt_alleeRhs (by norm_num) hk1_pos.ne' hr hm hU_mem
      hU_fix hρ⟩, fun V ⟨hV_mem, hV_fix, _⟩ ↦ hU_uniq V ⟨hV_mem, hV_fix⟩⟩

/-- Composed Picard convergence and `N₁` truncation estimate along `paramMuTimeScale` on `[0, 1]`
at `witnessParamVec`. -/
theorem volterra_witness_paramMuTimeScale_convergence :
    let r_max := paramMuTimeScale witnessParamVec 1 1
    let hr := (paramMuTimeScale_mapsTo_and_surjOn zero_le_one isParamAdmissible_witnessParamVec).1
    ∃ UStar ∈ Metric.closedBall (0 : C(↥(Icc (0 : ℝ) r_max), ℝ)) 1,
      volterraOp 1 10 1 1 1 r_max hr UStar = UStar ∧
      Tendsto (fun n : ℕ ↦ sSup ((fun t ↦
        |(alleeN0Var 1 10 1 1 1 (paramMuTimeScale witnessParamVec 1 t) +
          picardSeq 1 10 1 1 1 r_max hr n (Set.projIcc 0 r_max hr
            (paramMuTimeScale witnessParamVec 1 t))) -
         (alleeN0Var 1 10 1 1 1 (paramMuTimeScale witnessParamVec 1 t) +
          UStar (Set.projIcc 0 r_max hr (paramMuTimeScale witnessParamVec 1 t)))|) '' Icc 0 1))
        atTop (𝓝 0) ∧
      sSup ((fun t ↦
        |(alleeN0Var 1 10 1 1 1 (paramMuTimeScale witnessParamVec 1 t) +
          UStar (Set.projIcc 0 r_max hr (paramMuTimeScale witnessParamVec 1 t))) -
         alleeS1Var 1 10 1 1 1 (paramMuTimeScale witnessParamVec 1 t)|) '' Icc 0 1) ≤
        (volterraContractionConst 1 10 1 1 1 r_max 1 /
          (1 - volterraContractionConst 1 10 1 1 1 r_max 1)) *
          ‖picardSeq 1 10 1 1 1 r_max hr 1‖ := by
  intro r_max hr
  obtain ⟨hk1, _, _, _, _, _, hh3, _⟩ := alleeWitness_coeffs
  obtain ⟨hm, hbound, hδ⟩ := volterra_witness_contraction_bounds
  have hm' : 0 < volterraMinMargin 1 10 1 1 1 r_max 1 := by
    simpa only [r_max, paramMuTimeScale_witnessParamVec] using hm
  have hbound' : volterraGamma (alleeK1 1 10 1 1) r_max *
      (|alleeK2 1 10 1 1| / volterraMinMargin 1 10 1 1 1 r_max 1 +
        |alleeK3 1 10| * volterraMaxBound 1 10 1 1 1 r_max 1 ^ 2) ≤ 1 := by
    simpa only [r_max, paramMuTimeScale_witnessParamVec] using hbound
  have hδ' : volterraContractionConst 1 10 1 1 1 r_max 1 < 1 := by
    simpa only [r_max, paramMuTimeScale_witnessParamVec] using hδ
  obtain ⟨UStar, ⟨hU_mem, hU_fix⟩, _⟩ :=
    volterraOp_existsUnique_fixedPoint (by linarith) hr zero_lt_one hm' hbound' hδ'
  exact ⟨UStar, hU_mem, hU_fix,
    (tendsto_picardSeq_comp_paramMuTimeScale (by linarith) zero_le_one
      isParamAdmissible_witnessParamVec zero_lt_one hm' hbound' hδ' hU_mem hU_fix).2,
    (first_order_truncation_estimate_paramMuTimeScale (by linarith) zero_le_one
      isParamAdmissible_witnessParamVec zero_lt_one (by linarith) hm' hbound' hδ'
      hU_mem hU_fix).2⟩

end FixedPointWitness

/-! ### 4. Rational Two-Pole $\mu$-Transform and Residue Inversion Witnesses -/

section RationalResidueWitness

/-- Khalil-kernel (`α = 1/2`, `μ = 2`) existence and closed-form evaluation of `CC_{T,2}^{1/2}`
on `f(t) = E_{1/2}(-2, t/2) - E_{1/2}(-4, t/2)`. -/
theorem rationalTwoPole_khalil_muGenLaplace_witness {s : ℂ} (hs : (-1 : ℝ) < s.re) :
    HasMuGenLaplace (fun ω a ↦ ω ^ (1 - a)) (1 / 2) 2
      (fun t ↦ muEigenfunc (fun ω a ↦ ω ^ (1 - a)) (1 / 2) 2 (-1) t -
        muEigenfunc (fun ω a ↦ ω ^ (1 - a)) (1 / 2) 2 (-2) t) s ∧
      muGenLaplace (fun ω a ↦ ω ^ (1 - a)) (1 / 2) 2
        (fun t ↦ muEigenfunc (fun ω a ↦ ω ^ (1 - a)) (1 / 2) 2 (-1) t -
          muEigenfunc (fun ω a ↦ ω ^ (1 - a)) (1 / 2) 2 (-2) t) s =
        (2 : ℂ) / ((s + 1) * (s + 2)) :=
  hasMuGenLaplace_and_eq_rationalTwoPole (isGenLaplaceKernel_khalil (by norm_num))
    (by norm_num) hs

/-- Concrete instantiation of Bromwich inversion for the Khalil kernel (`α = 1/2`, `μ = 2`) on
`f(t) = E_{1/2}(-2, t/2) - E_{1/2}(-4, t/2)`. -/
theorem rationalTwoPole_khalil_inverse_mu_witness {a t : ℝ} (ha : -(1 / 2 : ℝ) < a)
    (ht : 0 ≤ t) :
    let T : ℝ → ℝ → ℝ := fun ω a ↦ ω ^ (1 - a)
    let f : ℝ → ℝ := fun u ↦ muEigenfunc T (1 / 2) 2 (-1) u - muEigenfunc T (1 / 2) 2 (-2) u
    (f t : ℂ) = (2 : ℂ)⁻¹ * verticalLineIntegral a
        (fun s ↦ Complex.exp (s * (muTimeScale T (1 / 2) 2 t : ℂ)) *
          muGenLaplace T (1 / 2) 2 f s) ∧
      Tendsto (fun R : ℝ ↦ (2 : ℂ)⁻¹ * bromwichPV a R
          (fun s ↦ Complex.exp (s * (muTimeScale T (1 / 2) 2 t : ℂ)) *
            muGenLaplace T (1 / 2) 2 f s))
        atTop (𝓝 (f t : ℂ)) := by
  intro T f
  have hK : IsGenLaplaceKernel T (1 / 2) := isGenLaplaceKernel_khalil (by norm_num)
  have hc (c : ℝ) : ContinuousOn (muEigenfunc T (1 / 2) 2 c) (Ici 0) := by
    rw [muEigenfunc_def]; exact Real.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (hK.continuousOn_muTimeScale (by norm_num)))
  have hdecay : HasHalfPlaneDecay (-(1 / 2 : ℝ)) 0 (muGenLaplace T (1 / 2) 2 f) :=
    hasHalfPlaneDecay_congr (hasHalfPlaneDecay_rationalTwoPole 2) fun z hz ↦
      ((hasMuGenLaplace_and_eq_rationalTwoPole hK (by norm_num) (by linarith)).2).symm
  have hf_int : HasMuGenLaplace T (1 / 2) 2 f (0 : ℂ) :=
    (hasMuGenLaplace_and_eq_rationalTwoPole hK (by norm_num) (by simp)).1
  exact ⟨hK.eq_inv_mu_mul_verticalLineIntegral_muGenLaplace (by norm_num)
      ((hc (-1)).sub (hc (-2))) hdecay (by norm_num) hf_int ha ht,
    hK.tendsto_bromwichPV_muGenLaplace (by norm_num) ((hc (-1)).sub (hc (-2))) hdecay
      (by norm_num) hf_int ha ht⟩

/-- Concrete instantiation of residue inversion for the Khalil kernel (`α = 1/2`, `μ = 2`) on
`f(t) = E_{1/2}(-2, t/2) - E_{1/2}(-4, t/2)`. -/
theorem rationalTwoPole_khalil_residue_witness {a t : ℝ} (ha : -(1 / 2 : ℝ) < a)
    (ht : 0 < t) :
    let T : ℝ → ℝ → ℝ := fun ω a ↦ ω ^ (1 - a)
    let f : ℝ → ℝ := fun u ↦ muEigenfunc T (1 / 2) 2 (-1) u - muEigenfunc T (1 / 2) 2 (-2) u
    Tendsto (fun R : ℝ ↦ (2 : ℂ)⁻¹ * bromwichPV a R
        (fun s ↦ Complex.exp (s * (muTimeScale T (1 / 2) 2 t : ℂ)) *
          ((2 : ℂ) / ((s + 1) * (s + 2)))))
        atTop (𝓝 (f t : ℂ)) ∧
      (f t : ℂ) = (2 : ℂ)⁻¹ * ∑ k ∈ ({(-1 : ℂ), (-2 : ℂ)} : Finset ℂ),
        TauCeti.Contour.residue
          (fun s : ℂ ↦ Complex.exp (s * (muTimeScale T (1 / 2) 2 t : ℂ)) *
            ((2 : ℂ) / ((s + 1) * (s + 2)))) k :=
  tendsto_bromwichPV_rationalTwoPole (isGenLaplaceKernel_khalil (by norm_num)) (by norm_num) ha ht

end RationalResidueWitness

end Papers.arxiv_2606_18291
