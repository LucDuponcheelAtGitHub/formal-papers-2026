module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard De la cruz, Rakib Mondal, Wladimir
   Neves, "Wave interactions and stability of Riemann solutions for a nonautonomous
   Chromatography-type system of Langmuir isotherm", arXiv:2607.29029v1,
   https://arxiv.org/abs/2607.29029v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_29029.Case5DeltaSplitting

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Case 5 Source Discrepancy Counterexample and Vanishing-Perturbation Stability

This module formalizes:
1. A concrete counterexample (`not_isDistributionalWeakSolution_case5_unnormalizedWeight`,
   `not_isCauchyWeakSolution_case5_unnormalizedWeight`) demonstrating that the unnormalized
   post-interaction weight `\alpha(t_{*1}) h(t)` written in Eq. (29) leaves a nonzero
   distributional jump residual at `(x_{*1}, t_{*1})`.
2. Convergence of the normalized Case 5 perturbed Riemann solution (`case5SolV`, `case5SolVMeasure`,
   `case5SolWMeasure`, and `case5SolWReg` when `0 < vMinus`) to the unperturbed Riemann solution as
   `ε → 0⁺` (`tendsto_case5Sol_as_eps_zero`).

## Main declarations

* `Papers.arxiv_2607_29029.case5CounterexampleSigma`,
  `Papers.arxiv_2607_29029.unnormalizedCase5WMeasure`,
  `Papers.arxiv_2607_29029.not_isDistributionalWeakSolution_case5_unnormalizedWeight`,
  `Papers.arxiv_2607_29029.not_isCauchyWeakSolution_case5_unnormalizedWeight`: concrete
  counterexample for Eq. (29) on `arXiv:2607.29029v1`.
* `Papers.arxiv_2607_29029.tendsto_case5Sol_as_eps_zero`: `L¹_loc` and `M_loc` stability as
  `ε → 0⁺` for all `0 ≤ vMinus`, `vMid = 0`, `0 < vPlus`.

## Source correspondence

* Case 5 vanishing-perturbation stability in `L¹_loc` and `M_loc`: Section 3, Theorem 3.1
  specialized to `0 ≤ vMinus`, `vMid = 0`, `0 < vPlus` (`main.tex`,
  lines 281–287, 737–887).

## Formalization Notes

* Section 3, Case 5 (Eq. (29), `main.tex` lines 810, 825, 838; Table 6 data):
  replacing the normalized weight `(α(t_{*1}) / h(t_{*1})) * h(t)` by `α(t_{*1}) * h(t)` leaves a
  nonzero jump residual `h(t_{*1}) * (1 - h(t_{*1})) * φ(x_{*1}, t_{*1}) > 0`, formalized by
  `not_isDistributionalWeakSolution_case5_unnormalizedWeight` and
  `not_isCauchyWeakSolution_case5_unnormalizedWeight`.
-/

public section

namespace Papers.arxiv_2607_29029

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ContDiff Topology ENNReal

/-! ### 5. Source Discrepancy Counterexample (Eq. (29) Unnormalized Weight) -/

/-- Concrete globally continuous damping rate `σ(t) = 0.0880 / (1 + max t 0) ^ 2` matching the
bounded-growth test rate `0.0880 / (1 + t) ^ 2` on `t ≥ 0`. -/
noncomputable def case5CounterexampleSigma (t : ℝ) : ℝ :=
  (88 / 1000 : ℝ) / (1 + max t 0) ^ 2

theorem case5CounterexampleSigma_def (t : ℝ) :
    case5CounterexampleSigma t = (88 / 1000 : ℝ) / (1 + max t 0) ^ 2 := by
  unfold case5CounterexampleSigma; rfl

theorem continuous_case5CounterexampleSigma : Continuous case5CounterexampleSigma :=
  continuous_const.div
    ((continuous_const.add (continuous_id.max continuous_const)).pow 2)
    fun t ↦ (sq_pos_of_pos (by linarith [le_max_right t 0])).ne'

theorem case5CounterexampleSigma_pos (t : ℝ) : 0 < case5CounterexampleSigma t :=
  div_pos (by norm_num) (sq_pos_of_pos (by linarith [le_max_right t 0]))

/-- Unnormalized post-interaction singular weight on initial data
`(vMinus, vMid, vPlus) = (1, 0, 3)`, `(wMinus, wMid, wPlus) = (2, 1, 1)`, `ε = 1 / 2`, where the
`t ≥ t_{*1}` branch uses `α(t_{*1}) * h(t)` instead of `(α(t_{*1}) / h(t_{*1})) * h(t)`. -/
noncomputable def unnormalizedCase5DeltaWeight (t : ℝ) : ℝ :=
  let t₁ := Classical.choose (existsUnique_case5_t1 continuous_case5CounterexampleSigma
    (tendsto_rescaledTime_atTop_of_nonneg continuous_case5CounterexampleSigma
      fun s _ ↦ (case5CounterexampleSigma_pos s).le)
    (by norm_num : (0 : ℝ) < 3) (by norm_num : (0 : ℝ) < 1 / 2)).exists
  if 0 ≤ t then
    let h := dampingFactor case5CounterexampleSigma t
    let τ := max (rescaledTime case5CounterexampleSigma t) 0
    if τ < case5Tau1 3 (1 / 2) then
      h * (1 * 3 / (1 + 3)) * τ
    else
      dampingFactor case5CounterexampleSigma t₁ * h
  else 0

theorem isLocallyBoundedCurveWeight_unnormalizedCase5 :
    IsLocallyBoundedCurveWeight (Set.Ici 0)
      (case5DeltaCurve case5CounterexampleSigma 3 (1 / 2))
      unnormalizedCase5DeltaWeight := by
  have hσ := continuous_case5CounterexampleSigma
  let t₁ := Classical.choose (existsUnique_case5_t1 hσ
    (tendsto_rescaledTime_atTop_of_nonneg hσ fun s _ ↦ (case5CounterexampleSigma_pos s).le)
    (by norm_num : (0 : ℝ) < 3) (by norm_num : (0 : ℝ) < 1 / 2)).exists
  have mh : Measurable (dampingFactor case5CounterexampleSigma) :=
    (continuous_dampingFactor hσ).measurable
  have mτ : Measurable (fun t ↦ max (rescaledTime case5CounterexampleSigma t) 0) :=
    (continuous_rescaledTime hσ).measurable.max measurable_const
  refine ⟨measurableSet_Ici, Subset.rfl,
    (continuous_case5DeltaCurve hσ 3 (1 / 2)).measurable, ?_, fun T _ ↦ ?_⟩
  · unfold unnormalizedCase5DeltaWeight
    exact Measurable.ite measurableSet_Ici
      (Measurable.ite (measurableSet_lt mτ measurable_const) ((mh.mul_const _).mul mτ)
        (mh.const_mul _)) measurable_const
  · obtain ⟨Ch, hCh⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
      (continuous_dampingFactor hσ).continuousOn
    have hτ1_pos : 0 < case5Tau1 3 (1 / 2) := case5Tau1_pos (by norm_num) (by norm_num)
    refine ⟨max Ch 0 * max (case5Tau1 3 (1 / 2)) (dampingFactor case5CounterexampleSigma t₁),
      mul_nonneg (le_max_right Ch 0) (hτ1_pos.le.trans (le_max_left _ _)), fun t ht ↦ ?_⟩
    have hh_le : dampingFactor case5CounterexampleSigma t ≤ max Ch 0 :=
      ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hCh t ht.2)).trans
        (le_max_left Ch 0)
    have hh_nn := dampingFactor_nonneg case5CounterexampleSigma t
    have ht0 : 0 ≤ t := ht.1
    dsimp only [unnormalizedCase5DeltaWeight]
    rw [ite_eq_left_iff.mpr fun h ↦ (h ht0).elim]
    split_ifs with hlt
    · have hτ_nn : 0 ≤ max (rescaledTime case5CounterexampleSigma t) 0 := le_max_right _ _
      rw [abs_of_nonneg (by positivity)]
      calc dampingFactor case5CounterexampleSigma t * (1 * 3 / (1 + 3)) *
              max (rescaledTime case5CounterexampleSigma t) 0
          ≤ dampingFactor case5CounterexampleSigma t * 1 * case5Tau1 3 (1 / 2) := by nlinarith
        _ ≤ max Ch 0 * max (case5Tau1 3 (1 / 2)) _ := by
          rw [mul_one]; exact mul_le_mul hh_le (le_max_left _ _) hτ1_pos.le (le_max_right Ch 0)
    · have ht1_nn := dampingFactor_nonneg case5CounterexampleSigma t₁
      rw [abs_of_nonneg (mul_nonneg ht1_nn hh_nn), mul_comm]
      exact mul_le_mul hh_le (le_max_right _ _) ht1_nn (le_max_right Ch 0)

/-- Second-component Radon measure built with `unnormalizedCase5DeltaWeight` on the Case 5
counterexample data `(1, 0, 3), (2, 1, 1), ε = 1 / 2`. -/
noncomputable def unnormalizedCase5WMeasure :
    LocallyFiniteRadonMeasure ClosedUpperHalfPlane :=
  radonOfSpacetimeFun (case5SolWReg case5CounterexampleSigma 1 2 1 3 1 (1 / 2))
      (isLocallyBoundedOnHalfPlane_case5SolWReg continuous_case5CounterexampleSigma 2 1 1
        zero_le_one (by norm_num) (1 / 2)) +
    radonOfSpacetimeCurve (Set.Ici 0)
      (case5DeltaCurve case5CounterexampleSigma 3 (1 / 2))
      unnormalizedCase5DeltaWeight isLocallyBoundedCurveWeight_unnormalizedCase5

/-- The unnormalized post-interaction weight `α(t_{*1}) * h(t)` fails to satisfy
`IsDistributionalWeakSolution` on the Case 5 initial data `(1, 0, 3), (2, 1, 1), ε = 1 / 2` under
`case5CounterexampleSigma`, leaving a nonzero jump residual
`h(t_{*1}) * (1 - h(t_{*1})) * φ(x_{*1}, t_{*1}) > 0`. -/
theorem not_isDistributionalWeakSolution_case5_unnormalizedWeight :
    ¬ IsDistributionalWeakSolution case5CounterexampleSigma
      (case5SolV case5CounterexampleSigma 1 3 (1 / 2)) unnormalizedCase5WMeasure := by
  intro hweak
  have hσ := continuous_case5CounterexampleSigma
  have hex := existsUnique_case5_t1 hσ
    (tendsto_rescaledTime_atTop_of_nonneg hσ fun s _ ↦ (case5CounterexampleSigma_pos s).le)
    (by norm_num : (0 : ℝ) < 3) (by norm_num : (0 : ℝ) < 1 / 2)
  let t₁ := Classical.choose hex.exists
  have ht₁_spec : 0 < t₁ ∧ rescaledTime case5CounterexampleSigma t₁ = case5Tau1 3 (1 / 2) :=
    Classical.choose_spec hex.exists
  have ht₁_pos := ht₁_spec.1
  have h_lt_one : dampingFactor case5CounterexampleSigma t₁ < 1 := by
    have hint_pos : 0 < ∫ s in (0 : ℝ)..t₁, case5CounterexampleSigma s :=
      intervalIntegral.integral_pos ht₁_pos (hσ.continuousOn)
        (fun s _ ↦ (case5CounterexampleSigma_pos s).le)
        ⟨t₁ / 2, ⟨by linarith, by linarith⟩, case5CounterexampleSigma_pos _⟩
    rw [dampingFactor_def]; exact Real.exp_lt_one_iff.mpr (by linarith)
  let c : ℝ × ℝ := (case5X1 3 (1 / 2), t₁)
  let bump : ContDiffBump c := ⟨t₁ / 4, t₁ / 2, by linarith, by linarith⟩
  have hsub : tsupport (bump : ℝ × ℝ → ℝ) ⊆ upperHalfPlane := by
    rw [bump.tsupport_eq]; intro p hp
    rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff] at hp
    have hd : |p.2 - t₁| ≤ t₁ / 2 := by simpa [c, bump, Real.dist_eq] using hp.2
    simp only [SetLike.mem_coe, mem_upperHalfPlane]; linarith [(abs_le.mp hd).1]
  let φ : TestFunction upperHalfPlane ℝ ⊤ :=
    ⟨bump, bump.contDiff, bump.hasCompactSupport, hsub⟩
  have hφ_c : φ c = 1 := bump.one_of_mem_closedBall (Metric.mem_closedBall_self bump.rIn_pos.le)
  have hφ_cd : ContDiff ℝ ∞ (φ : ℝ × ℝ → ℝ) := φ.contDiff
  have hφ_supp : HasCompactSupport (φ : ℝ × ℝ → ℝ) := φ.hasCompactSupport
  have hφ_zero : ∀ x : ℝ, φ (x, 0) = 0 := fun x ↦ φ.zero_on_compl (by simp [mem_upperHalfPlane])
  have hv_bdd := isLocallyBoundedOnHalfPlane_case5SolV hσ (vMinus := 1) (vPlus := 3)
    zero_le_one (by norm_num) (1 / 2)
  have hv_nn : ∀ x t : ℝ, 0 ≤ t → 0 ≤ case5SolV case5CounterexampleSigma 1 3 (1 / 2) x t :=
    fun x t _ ↦ case5SolV_nonneg _ zero_le_one (by norm_num) _ x t
  have hnorm_zero := (isCauchyWeakSolution_case5Sol hσ 2 1 1
    (vMinus := 1) (vPlus := 3) (ε := 1 / 2) zero_le_one (by norm_num) (by norm_num)).2
    (φ : ℝ × ℝ → ℝ) hφ_cd hφ_supp |>.2
  simp only [hφ_zero, mul_zero, integral_zero, add_zero] at hnorm_zero
  have hunnorm_zero : unnormalizedCase5WMeasure.borelIntegral (fun p ↦
      partialT φ p.1.1 p.1.2 +
        (1 / (dampingFactor case5CounterexampleSigma p.1.2 +
          case5SolV case5CounterexampleSigma 1 3 (1 / 2) p.1.1 p.1.2)) *
          partialX φ p.1.1 p.1.2 - case5CounterexampleSigma p.1.2 * φ p.1) = 0 := by
    obtain ⟨_, h2⟩ := (isDistributionalWeakSolution_iff.mp hweak).2.2 φ
    obtain ⟨hm, hs, M, hM⟩ := testOpIntegrand_regularity hσ hv_bdd hv_nn hφ_cd hφ_supp
    let g₂ : ClosedUpperHalfPlane → ℝ := fun p ↦ case5CounterexampleSigma p.1.2 * φ p.1
    have hg₂_cont : Continuous g₂ :=
      (hσ.comp (continuous_snd.comp continuous_subtype_val)).mul
        (hφ_cd.continuous.comp continuous_subtype_val)
    have hg₂_supp : HasCompactSupport g₂ := by
      have hK : IsCompact (Subtype.val ⁻¹' (tsupport (φ : ℝ × ℝ → ℝ)) : Set ClosedUpperHalfPlane) :=
        isClosed_closedUpperHalfPlaneSet.isClosedEmbedding_subtypeVal.isCompact_preimage hφ_supp
      refine hK.of_isClosed_subset (isClosed_tsupport g₂) (closure_minimal ?_ hK.isClosed)
      intro p hp; by_contra hnot
      exact hp (by dsimp [g₂]; rw [image_eq_zero_of_notMem_tsupport hnot, mul_zero])
    obtain ⟨M₂, hM₂⟩ := hg₂_cont.bounded_above_of_compact_support hg₂_supp
    have hb₂ : ∃ B : ℝ, ∀ p, |g₂ p| ≤ B := ⟨M₂, fun p ↦ by simpa [Real.norm_eq_abs] using hM₂ p⟩
    let g₀ : ClosedUpperHalfPlane → ℝ := fun p ↦ partialT φ p.1.1 p.1.2 +
      (1 / (dampingFactor case5CounterexampleSigma p.1.2 +
        case5SolV case5CounterexampleSigma 1 3 (1 / 2) p.1.1 p.1.2)) * partialX φ p.1.1 p.1.2 -
      g₂ p
    have hadd : unnormalizedCase5WMeasure.borelIntegral (fun p ↦ g₀ p + g₂ p) =
        unnormalizedCase5WMeasure.borelIntegral g₀ +
          unnormalizedCase5WMeasure.borelIntegral g₂ := by
      simp only [LocallyFiniteRadonMeasure.borelIntegral_def]
      rw [integral_add
          (LocallyFiniteRadonMeasure.integrable_of_measurable_hasCompactSupport_bounded
            hm hs ⟨M, hM⟩ _)
          (LocallyFiniteRadonMeasure.integrable_of_measurable_hasCompactSupport_bounded
            hg₂_cont.measurable hg₂_supp hb₂ _),
        integral_add
          (LocallyFiniteRadonMeasure.integrable_of_measurable_hasCompactSupport_bounded
            hm hs ⟨M, hM⟩ _)
          (LocallyFiniteRadonMeasure.integrable_of_measurable_hasCompactSupport_bounded
            hg₂_cont.measurable hg₂_supp hb₂ _)]
      ring
    have heq : (fun p ↦ g₀ p + g₂ p) = fun p ↦ partialT φ p.1.1 p.1.2 +
        (1 / (dampingFactor case5CounterexampleSigma p.1.2 +
          case5SolV case5CounterexampleSigma 1 3 (1 / 2) p.1.1 p.1.2)) *
          partialX φ p.1.1 p.1.2 := funext fun p ↦ sub_add_cancel _ _
    rw [heq, h2] at hadd; change unnormalizedCase5WMeasure.borelIntegral g₀ = 0; linarith
  have hw_bdd := isLocallyBoundedOnHalfPlane_case5SolWReg hσ 2 1 1 (vMinus := 1) (vPlus := 3)
    zero_le_one (by norm_num) (1 / 2)
  have hα_norm := isLocallyBoundedCurveWeight_case5Delta hσ 1 2 1 (vPlus := 3) (by norm_num) (1 / 2)
  have hα_un := isLocallyBoundedCurveWeight_unnormalizedCase5
  rw [unnormalizedCase5WMeasure, borelIntegral_testOp_eq hσ hv_bdd hv_nn hw_bdd hα_un hφ_cd hφ_supp]
    at hunnorm_zero
  rw [case5SolWMeasure_def, borelIntegral_testOp_eq hσ hv_bdd hv_nn hw_bdd hα_norm hφ_cd hφ_supp]
    at hnorm_zero
  let γ := case5DeltaCurve case5CounterexampleSigma 3 (1 / 2)
  let op : ℝ → ℝ := fun t ↦ partialT φ (γ t) t +
    (1 / (dampingFactor case5CounterexampleSigma t +
      case5SolV case5CounterexampleSigma 1 3 (1 / 2) (γ t) t)) * partialX φ (γ t) t -
    case5CounterexampleSigma t * φ (γ t, t)
  have hdiff_zero : (∫ t in Set.Ici (0 : ℝ), unnormalizedCase5DeltaWeight t * op t) -
      ∫ t in Set.Ici (0 : ℝ), case5DeltaWeight case5CounterexampleSigma 1 2 1 3 (1 / 2) t * op t =
      0 := by linarith
  have hint_un : IntegrableOn (fun t ↦ unnormalizedCase5DeltaWeight t * op t) (Set.Ioi 0) :=
    integrableOn_Ioi_curveTest hσ hv_bdd hv_nn hα_un hφ_cd hφ_supp
  have hint_nm : IntegrableOn
      (fun t ↦ case5DeltaWeight case5CounterexampleSigma 1 2 1 3 (1 / 2) t * op t) (Set.Ioi 0) :=
    integrableOn_Ioi_curveTest hσ hv_bdd hv_nn hα_norm hφ_cd hφ_supp
  rw [Measure.restrict_congr_set Ioi_ae_eq_Ici.symm, ← integral_sub hint_un hint_nm] at hdiff_zero
  let Δα : ℝ → ℝ := fun t ↦
    unnormalizedCase5DeltaWeight t - case5DeltaWeight case5CounterexampleSigma 1 2 1 3 (1 / 2) t
  have hΔα_lt : ∀ {t : ℝ}, 0 ≤ t → t < t₁ → Δα t = 0 := fun {t} ht0 hlt ↦ by
    have hτ_lt : max (rescaledTime case5CounterexampleSigma t) 0 < case5Tau1 3 (1 / 2) := by
      rw [max_eq_left ((rescaledTime_nonneg_iff hσ).mpr ht0), ← ht₁_spec.2]
      exact strictMono_rescaledTime hσ hlt
    have hε : (0 : ℝ) < 1 / 2 := by norm_num
    simp only [Δα, unnormalizedCase5DeltaWeight, case5DeltaWeight_def, hε, ht0, and_self, hτ_lt,
      ↓reduceIte]
    ring
  have hΔα_ge : ∀ {t : ℝ}, t₁ ≤ t →
      Δα t = (dampingFactor case5CounterexampleSigma t₁ - 1) *
        dampingFactor case5CounterexampleSigma t := fun {t} hge ↦ by
    have ht0 : 0 ≤ t := ht₁_pos.le.trans hge
    have hτ_ge : ¬ max (rescaledTime case5CounterexampleSigma t) 0 < case5Tau1 3 (1 / 2) := by
      rw [max_eq_left ((rescaledTime_nonneg_iff hσ).mpr ht0), ← ht₁_spec.2, not_lt]
      exact (strictMono_rescaledTime hσ).monotone hge
    have hε : (0 : ℝ) < 1 / 2 := by norm_num
    have hvm : (1 : ℝ) ≠ 0 := one_ne_zero
    simp only [Δα, unnormalizedCase5DeltaWeight, case5DeltaWeight_def, hε, ht0, and_self, hτ_ge,
      hvm, ↓reduceIte, t₁]
    ring
  let S_Δ : ℝ → ℝ := fun t ↦ Δα t * φ (γ t, t)
  have hS0 : S_Δ 0 = 0 := by simp [S_Δ, hΔα_lt le_rfl ht₁_pos]
  have hcont_φγ : Continuous (fun t ↦ φ (γ t, t)) :=
    hφ_cd.continuous.comp ((continuous_case5DeltaCurve hσ 3 (1 / 2)).prodMk continuous_id)
  have hcont_left : ContinuousOn S_Δ (Set.Ico 0 t₁) :=
    (continuousOn_const (c := (0 : ℝ))).congr fun t ht ↦ by simp [S_Δ, hΔα_lt ht.1 ht.2]
  let c₀ := dampingFactor case5CounterexampleSigma t₁ - 1
  have hcont_right : ContinuousOn S_Δ (Set.Ioi t₁) :=
    (((continuous_const (y := c₀)).mul (continuous_dampingFactor hσ)).mul hcont_φγ).continuousOn
      |>.congr fun t (ht : t₁ < t) ↦ by simp [S_Δ, c₀, hΔα_ge ht.le]
  have hlim_left : Tendsto S_Δ (𝓝[<] t₁) (𝓝 0) := by
    refine (tendsto_const_nhds (x := (0 : ℝ))).congr' ?_
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds ht₁_pos), self_mem_nhdsWithin] with t ht0
      (hlt : t < t₁)
    exact (by simp [S_Δ, hΔα_lt ht0.le hlt] : (0 : ℝ) = S_Δ t)
  have hlim_right : Tendsto S_Δ (𝓝[>] t₁)
      (𝓝 (c₀ * dampingFactor case5CounterexampleSigma t₁ * φ (γ t₁, t₁))) := by
    refine ((((continuous_const (y := c₀)).mul (continuous_dampingFactor hσ)).mul
      hcont_φγ).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t₁ < t)
    simp [S_Δ, c₀, hΔα_ge ht.le]
  obtain ⟨_, T, _, hT, hbox⟩ := exists_box_of_hasCompactSupport_prod hφ_supp
  have hvan : ∃ T₀ > t₁, ∀ t ≥ T₀, S_Δ t = 0 ∧ Δα t * op t = 0 :=
    ⟨max T t₁ + 1, by linarith [le_max_right T t₁], fun t ht ↦ by
      have hnot : t ∉ Icc (-T) T := fun h ↦ by linarith [h.2, le_max_left T t₁]
      obtain ⟨h1, h2, h3⟩ := hbox (γ t) t (Or.inr hnot)
      simp [S_Δ, op, h1, h2, h3]⟩
  have hderiv : ∀ t ∈ Set.Ioi 0 \ (({t₁} : Set ℝ) ∪ (∅ : Finset ℝ)),
      HasDerivAt S_Δ (Δα t * op t) t := fun t ht ↦ by
    rcases ht with ⟨ht_pos, ht_ne⟩
    have hne : t ≠ t₁ := by simpa using ht_ne
    rcases hne.lt_or_gt with hlt | hgt
    · have hev0 : S_Δ =ᶠ[𝓝 t] fun _ ↦ 0 := by
        filter_upwards [Ioo_mem_nhds ht_pos hlt] with s hs
        simp [S_Δ, hΔα_lt hs.1.le hs.2]
      rw [hΔα_lt ht_pos.le hlt, zero_mul]
      exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev0
    · have hγ_ev : γ =ᶠ[𝓝 t] fun s ↦ contactCurve2 (1 / 2) 3
          (rescaledTime case5CounterexampleSigma s) := by
        filter_upwards [Ioi_mem_nhds ht_pos] with s hs
        simp [γ, case5DeltaCurve_def, max_eq_left ((rescaledTime_pos_iff hσ).mpr hs).le]
      have hd_γ : HasDerivAt γ
          (1 / (dampingFactor case5CounterexampleSigma t +
            case5SolV case5CounterexampleSigma 1 3 (1 / 2) (γ t) t)) t := by
        refine ((hasDerivAt_contactCurve2_rescaledTime hσ (1 / 2) 3 t).congr_of_eventuallyEq
          hγ_ev).congr_deriv ?_
        rw [case5SolV_on_deltaCurve _ zero_le_one (by norm_num) (by norm_num) t, charSpeed2_def]
        have hh_ne := dampingFactor_ne_zero case5CounterexampleSigma t
        field_simp [hh_ne]
      have hd_Δ : HasDerivAt Δα (-case5CounterexampleSigma t * Δα t) t := by
        have hΔ_ev : Δα =ᶠ[𝓝 t] fun s ↦ c₀ * dampingFactor case5CounterexampleSigma s := by
          filter_upwards [Ioi_mem_nhds hgt] with s hs; exact hΔα_ge hs.le
        rw [hΔα_ge hgt.le]
        exact ((hasDerivAt_dampingFactor hσ t).const_mul c₀).congr_of_eventuallyEq hΔ_ev
          |>.congr_deriv (by ring)
      exact (hasDerivAt_curveDirac_pairing case5CounterexampleSigma hφ_cd hd_γ hd_Δ).congr_deriv
        (by dsimp only [op]; ring)
  have hint_Δ : IntegrableOn (fun t ↦ Δα t * op t) (Set.Ioi 0) :=
    (Integrable.sub hint_un hint_nm).congr (Eventually.of_forall fun t ↦ (sub_mul _ _ _).symm)
  have hjump := setIntegral_Ioi_eq_jump_of_tendsto ht₁_pos hcont_left hcont_right
    hlim_left hlim_right hvan hint_Δ ∅ hderiv
  have hIoi_eq : (∫ t in Set.Ioi (0 : ℝ), Δα t * op t) = 0 := by
    simpa [Δα, sub_mul] using hdiff_zero
  rw [hIoi_eq, hS0, add_zero, zero_sub] at hjump
  have hγ_t₁ : (γ t₁, t₁) = c := by
    refine Prod.ext ?_ rfl
    have hτ1_pos : 0 < case5Tau1 3 (1 / 2) := case5Tau1_pos (by norm_num) (by norm_num)
    simp only [γ, case5DeltaCurve_def, show (0 : ℝ) < 1 / 2 by norm_num, ↓reduceIte,
      ht₁_spec.2, max_eq_left hτ1_pos.le]
    exact (case5_firstInteraction_eq (by norm_num : (0 : ℝ) < 3) (1 / 2)).2
  rw [hγ_t₁, hφ_c, mul_one] at hjump
  have hpos : 0 < (1 - dampingFactor case5CounterexampleSigma t₁) *
      dampingFactor case5CounterexampleSigma t₁ :=
    mul_pos (sub_pos.mpr h_lt_one) (dampingFactor_pos _ t₁)
  dsimp only [c₀] at hjump; linarith

/-- Corollary: `unnormalizedCase5WMeasure` also fails to be a global Cauchy weak solution on the
Case 5 initial data `(1, 0, 3), (2, 1, 1), ε = 1 / 2` under `case5CounterexampleSigma`. -/
theorem not_isCauchyWeakSolution_case5_unnormalizedWeight :
    ¬ IsCauchyWeakSolution case5CounterexampleSigma
      (perturbedInitV 1 0 3 (1 / 2)) (perturbedInitW 2 1 1 (1 / 2))
      (case5SolV case5CounterexampleSigma 1 3 (1 / 2)) unnormalizedCase5WMeasure :=
  fun hcauchy ↦ not_isDistributionalWeakSolution_case5_unnormalizedWeight
    hcauchy.isDistributionalWeakSolution

/-! ### 6. Asymptotic `L¹_loc` and `M_loc` Stability as `ε → 0⁺` in Case 5 -/

private lemma tendsto_case5_curves_eps_zero {vMinus vPlus τ : ℝ} (hτ : 0 ≤ τ) :
    Tendsto (fun ε ↦ case5Tau1 vPlus ε) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun ε ↦ case5Tau2 vMinus vPlus ε) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun ε ↦ charCurve1 (-ε) vMinus τ) (𝓝[>] 0) (𝓝 (charCurve1 0 vMinus τ)) ∧
    Tendsto (fun ε ↦ contactCurve2 ε vPlus τ) (𝓝[>] 0) (𝓝 (contactCurve2 0 vPlus τ)) ∧
    (0 < vPlus → Tendsto (fun ε ↦ case5ShockPenetrationX vPlus ε τ) (𝓝[>] 0)
      (𝓝 (charCurve1 0 vPlus τ))) ∧
    (0 < vPlus → vMinus < vPlus → Tendsto (fun ε ↦ case5PostShock2X vMinus vPlus ε τ) (𝓝[>] 0)
      (𝓝 (shockCurve1 0 vMinus vPlus τ))) := by
  have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hτ1 : Tendsto (fun ε ↦ case5Tau1 vPlus ε) (𝓝[>] 0) (𝓝 0) := by
    simp_rw [case5Tau1_def]
    simpa using (((tendsto_const_nhds (x := (2 : ℝ)).mul hid).mul
      (tendsto_const_nhds (x := 1 + vPlus))).div_const vPlus)
  have hτ2 : Tendsto (fun ε ↦ case5Tau2 vMinus vPlus ε) (𝓝[>] 0) (𝓝 0) := by
    simp_rw [case5Tau2_def]; simpa using (tendsto_const_nhds.mul hτ1)
  refine ⟨hτ1, hτ2, ?_, ?_, fun _ ↦ ?_, fun _ _ ↦ ?_⟩
  · simp_rw [charCurve1_def]; simpa using hid.neg.add tendsto_const_nhds
  · simp_rw [contactCurve2_def]; simpa using hid.add tendsto_const_nhds
  · simp_rw [case5ShockPenetrationX_def]
    have hp : Tendsto (fun ε ↦ 2 * ε * (1 + vPlus) * vPlus) (𝓝[>] 0) (𝓝 0) := by
      simpa using (((tendsto_const_nhds (x := (2 : ℝ)).mul hid).mul
        (tendsto_const_nhds (x := 1 + vPlus))).mul (tendsto_const_nhds (x := vPlus)))
    have hinner : Tendsto (fun ε ↦ Real.sqrt (2 * ε * (1 + vPlus) * vPlus)) (𝓝[>] 0) (𝓝 0) := by
      simpa using hp.sqrt
    have hlim := hid.neg.add ((tendsto_const_nhds (x := 1 / (1 + vPlus) ^ 2)).mul
      (((tendsto_const_nhds (x := Real.sqrt τ)).add hinner).pow 2))
    have heq : -(0 : ℝ) + 1 / (1 + vPlus) ^ 2 * (Real.sqrt τ + 0) ^ 2 =
        charCurve1 0 vPlus τ := by
      rw [charCurve1_def, neg_zero, zero_add, zero_add, add_zero, Real.sq_sqrt hτ,
        one_div_mul_eq_div]
    rwa [heq] at hlim
  · have hx2 : Tendsto (fun ε ↦ case5X2 vMinus vPlus ε) (𝓝[>] 0) (𝓝 0) := by
      simp_rw [case5X2_def, charCurve1_def]
      simpa using hid.neg.add (hτ2.div_const ((1 + vMinus) ^ 2))
    simp_rw [case5PostShock2X_def]
    have hlim := hx2.add (((tendsto_const_nhds (x := τ)).sub hτ2).div_const
      ((1 + vPlus) * (1 + vMinus)))
    have heq : 0 + (τ - 0) / ((1 + vPlus) * (1 + vMinus)) = shockCurve1 0 vMinus vPlus τ := by
      rw [shockCurve1_def]; ring
    rwa [heq] at hlim

/-- Asymptotic stability of the Case 5 perturbed Riemann solution as `ε → 0⁺`:
1. `case5SolV` converges to `riemannSolV` in `L¹([-R, R] × [0, T])` for every `R, T ≥ 0`;
2. `case5SolVMeasure` converges to `riemannSolVMeasure` in `M_loc(ClosedUpperHalfPlane)`;
3. `case5SolWMeasure` converges to `riemannSolWMeasure` in `M_loc(ClosedUpperHalfPlane)`;
4. when `0 < vMinus`, `case5SolWReg` also converges to `riemannSolWReg` in `L¹([-R, R] × [0, T])`
   while the singular delta-contact mass vanishes in `M_loc`. -/
theorem tendsto_case5Sol_as_eps_zero {σ : ℝ → ℝ} (hσ : Continuous σ)
    {vMinus : ℝ} (wMinus wMid : ℝ) {vPlus : ℝ} (wPlus : ℝ)
    (hvMinus : 0 ≤ vMinus) (hvPlus : 0 < vPlus) :
    (∀ R T : ℝ, 0 ≤ R → 0 ≤ T →
      Tendsto (fun ε ↦ ∫ t in Icc 0 T, ∫ x in Icc (-R) R,
        |case5SolV σ vMinus vPlus ε x t - riemannSolV σ vMinus vPlus x t|) (𝓝[>] 0) (𝓝 0)) ∧
    Tendsto (fun ε ↦ case5SolVMeasure hσ hvMinus hvPlus ε) (𝓝[>] 0)
      (𝓝 (riemannSolVMeasure hσ hvMinus hvPlus.le)) ∧
    Tendsto (fun ε ↦ case5SolWMeasure hσ wMinus wMid wPlus hvMinus hvPlus ε) (𝓝[>] 0)
      (𝓝 (riemannSolWMeasure hσ vMinus wMinus wPlus hvPlus.le)) ∧
    (0 < vMinus → ∀ R T : ℝ, 0 ≤ R → 0 ≤ T →
      Tendsto (fun ε ↦ ∫ t in Icc 0 T, ∫ x in Icc (-R) R,
        |case5SolWReg σ vMinus wMinus wMid vPlus wPlus ε x t -
          riemannSolWReg σ vMinus wMinus vPlus wPlus x t|) (𝓝[>] 0) (𝓝 0)) := by
  have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  let γLim : Fin 4 → ℝ → ℝ
    | 0 => fun t ↦ charCurve1 0 vMinus (rescaledTime σ t)
    | 1 => fun t ↦ charCurve1 0 vPlus (rescaledTime σ t)
    | 2 => fun t ↦ shockCurve1 0 vMinus vPlus (rescaledTime σ t)
    | 3 => fun t ↦ contactCurve2 0 vPlus (rescaledTime σ t)
  have hγ_meas : ∀ k : Fin 4, Measurable (γLim k) := fun k ↦ by
    fin_cases k
    · exact ((continuous_charCurve1_tau 0 vMinus).comp (continuous_rescaledTime hσ)).measurable
    · exact ((continuous_charCurve1_tau 0 vPlus).comp (continuous_rescaledTime hσ)).measurable
    · have heq : γLim 2 = fun t ↦ 0 + rescaledTime σ t / ((1 + vMinus) * (1 + vPlus)) :=
        funext fun t ↦ shockCurve1_def _ _ _ _
      rw [heq]; exact (continuous_const.add ((continuous_rescaledTime hσ).div_const _)).measurable
    · exact ((continuous_contactCurve2_tau 0 vPlus).comp (continuous_rescaledTime hσ)).measurable
  have hunif_v : ∀ R T : ℝ, 0 ≤ R → 0 ≤ T → ∃ M : ℝ, 0 ≤ M ∧
      ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ x ∈ Icc (-R) R, ∀ t ∈ Icc 0 T,
        |case5SolV σ vMinus vPlus ε x t| ≤ M := fun R T _ hT ↦ by
    obtain ⟨M, hM0, hM⟩ := exists_bound_dampingFactor_mul_compact hσ
      (hvMinus.trans (le_max_left vMinus vPlus)) R hT
    exact ⟨M, hM0, fun ε _ x hx t ht ↦
      (abs_case5SolV_le σ hvMinus hvPlus ε x t).trans (hM x hx t ht)⟩
  have hunif_w : ∀ R T : ℝ, 0 ≤ R → 0 ≤ T → ∃ M : ℝ, 0 ≤ M ∧
      ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ x ∈ Icc (-R) R, ∀ t ∈ Icc 0 T,
        |case5SolWReg σ vMinus wMinus wMid vPlus wPlus ε x t| ≤ M := fun R T _ hT ↦ by
    obtain ⟨M, hM0, hM⟩ := exists_bound_dampingFactor_mul_compact hσ
      ((abs_nonneg wMinus).trans (le_max_left |wMinus|
        (max |wMid| (max |wPlus| |vPlus * wMinus / vMinus|)))) R hT
    exact ⟨M, hM0, fun ε _ x hx t ht ↦
      (abs_case5SolWReg_le σ wMinus wMid wPlus hvMinus hvPlus ε x t).trans (hM x hx t ht)⟩
  have hpt_vw : ∀ x t : ℝ, 0 < t → (∀ k : Fin 4, x ≠ γLim k t) →
      Tendsto (fun ε ↦ case5SolV σ vMinus vPlus ε x t) (𝓝[>] 0)
        (𝓝 (riemannSolV σ vMinus vPlus x t)) ∧
      Tendsto (fun ε ↦ case5SolWReg σ vMinus wMinus wMid vPlus wPlus ε x t) (𝓝[>] 0)
        (𝓝 (riemannSolWReg σ vMinus wMinus vPlus wPlus x t)) := fun x t ht hne ↦ by
    have hτ_pos : 0 < rescaledTime σ t := (rescaledTime_pos_iff hσ).mpr ht
    have hne0 := hne 0; have hne1 := hne 1; have hne2 := hne 2; have hne3 := hne 3
    dsimp only [γLim] at hne0 hne1 hne2 hne3
    obtain ⟨hτ1_lim, hτ2_lim, hc1m_lim, hc2_lim, hpen_lim, hpost_lim⟩ :=
      tendsto_case5_curves_eps_zero (vMinus := vMinus) (vPlus := vPlus) hτ_pos.le
    have hev_ε : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
    have hev_τ1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), case5Tau1 vPlus ε < rescaledTime σ t :=
      hτ1_lim.eventually (Iio_mem_nhds hτ_pos)
    rcases hvMinus.eq_or_lt with rfl | hvm
    · have hev_gt : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          contactCurve2 ε vPlus (rescaledTime σ t) < -ε + rescaledTime σ t := by
        have hlim_diff : Tendsto (fun ε ↦ (-ε + rescaledTime σ t) -
            contactCurve2 ε vPlus (rescaledTime σ t)) (𝓝[>] 0)
            (𝓝 (rescaledTime σ t - contactCurve2 0 vPlus (rescaledTime σ t))) := by
          simpa using (hid.neg.add tendsto_const_nhds).sub hc2_lim
        have hpos_diff : 0 < rescaledTime σ t - contactCurve2 0 vPlus (rescaledTime σ t) := by
          rw [contactCurve2_def, zero_add]
          have : rescaledTime σ t / (1 + vPlus) < rescaledTime σ t :=
            div_lt_self hτ_pos (by linarith)
          linarith
        exact (hlim_diff.eventually (Ioi_mem_nhds hpos_diff)).mono fun _ h ↦ sub_pos.mp h
      have hv_eq : (fun ε ↦ case5SolV σ 0 vPlus ε x t) =ᶠ[𝓝[>] 0]
          fun ε ↦ if x < contactCurve2 ε vPlus (rescaledTime σ t) then 0
            else dampingFactor σ t * vPlus := by
        filter_upwards [hev_ε] with ε (hε : 0 < ε)
        simp [case5SolV_def, hε, max_eq_left hτ_pos.le]
      have hw_eq : (fun ε ↦ case5SolWReg σ 0 wMinus wMid vPlus wPlus ε x t) =ᶠ[𝓝[>] 0]
          fun ε ↦ if x < contactCurve2 ε vPlus (rescaledTime σ t) then dampingFactor σ t * wMinus
            else dampingFactor σ t * wPlus := by
        filter_upwards [hev_ε, hev_gt] with ε (hε : 0 < ε) hgt
        simp only [case5SolWReg_def, hε, ↓reduceIte, max_eq_left hτ_pos.le, min_eq_right hgt.le]
        by_cases hx : x < contactCurve2 ε vPlus (rescaledTime σ t) <;> simp [hx]
      have hv_r : riemannSolV σ 0 vPlus x t =
          if x < contactCurve2 0 vPlus (rescaledTime σ t) then 0
          else dampingFactor σ t * vPlus := by
        rw [riemannSolV_def, ite_eq_right_iff.mpr (fun h ↦ (not_lt.mpr hvPlus.le h).elim),
          shockCurve1_zero_left, mul_zero]
      have hw_r : riemannSolWReg σ 0 wMinus vPlus wPlus x t =
          if x < contactCurve2 0 vPlus (rescaledTime σ t) then dampingFactor σ t * wMinus
          else dampingFactor σ t * wPlus := by
        rw [riemannSolWReg_def, ite_eq_right_iff.mpr (fun h ↦ (not_lt.mpr hvPlus.le h).elim),
          ite_eq_right_iff.mpr (fun h ↦ (hvPlus.ne h).elim)]
        simp
      rw [hv_r, hw_r]
      exact ⟨(tendsto_ite_lt_eps hc2_lim hne3 (fun _ ↦ tendsto_const_nhds)
          (fun _ ↦ tendsto_const_nhds)).congr' hv_eq.symm,
        (tendsto_ite_lt_eps hc2_lim hne3 (fun _ ↦ tendsto_const_nhds)
          (fun _ ↦ tendsto_const_nhds)).congr' hw_eq.symm⟩
    · by_cases hv_lt : vMinus < vPlus
      · have hev_τ2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), case5Tau2 vMinus vPlus ε < rescaledTime σ t :=
          hτ2_lim.eventually (Iio_mem_nhds hτ_pos)
        have hv_eq : (fun ε ↦ case5SolV σ vMinus vPlus ε x t) =ᶠ[𝓝[>] 0]
            fun ε ↦ if x < case5PostShock2X vMinus vPlus ε (rescaledTime σ t) then
              dampingFactor σ t * vMinus else dampingFactor σ t * vPlus := by
          filter_upwards [hev_ε, hev_τ2] with ε hε hs2
          exact (case5Sol_postExit_subcase51 hσ wMinus wMid wPlus hvm hv_lt hε hs2.le).1
        have hw_eq : (fun ε ↦ case5SolWReg σ vMinus wMinus wMid vPlus wPlus ε x t) =ᶠ[𝓝[>] 0]
            fun ε ↦ if x < case5PostShock2X vMinus vPlus ε (rescaledTime σ t) then
              dampingFactor σ t * wMinus
            else if x < contactCurve2 ε vPlus (rescaledTime σ t) then
              dampingFactor σ t * (vPlus * wMinus / vMinus)
            else dampingFactor σ t * wPlus := by
          filter_upwards [hev_ε, hev_τ2] with ε hε hs2
          exact (case5Sol_postExit_subcase51 hσ wMinus wMid wPlus hvm hv_lt hε hs2.le).2.1
        have hv_r : riemannSolV σ vMinus vPlus x t =
            if x < shockCurve1 0 vMinus vPlus (rescaledTime σ t) then dampingFactor σ t * vMinus
            else dampingFactor σ t * vPlus := by
          rw [riemannSolV_def, ite_eq_right_iff.mpr (fun h ↦ (lt_asymm hv_lt h).elim)]
        have hw_r : riemannSolWReg σ vMinus wMinus vPlus wPlus x t =
            if x < shockCurve1 0 vMinus vPlus (rescaledTime σ t) then dampingFactor σ t * wMinus
            else if x < contactCurve2 0 vPlus (rescaledTime σ t) then
              dampingFactor σ t * (vPlus * wMinus / vMinus)
            else dampingFactor σ t * wPlus := by
          simp [riemannSolWReg_def, not_lt.mpr hv_lt.le, hv_lt.ne, hvm.ne']
        rw [hv_r, hw_r]
        exact ⟨(tendsto_ite_lt_eps (hpost_lim hvPlus hv_lt) hne2 (fun _ ↦ tendsto_const_nhds)
            (fun _ ↦ tendsto_const_nhds)).congr' hv_eq.symm,
          (tendsto_ite_lt_eps (hpost_lim hvPlus hv_lt) hne2 (fun _ ↦ tendsto_const_nhds)
            (fun _ ↦ tendsto_ite_lt_eps hc2_lim hne3 (fun _ ↦ tendsto_const_nhds)
              (fun _ ↦ tendsto_const_nhds))).congr' hw_eq.symm⟩
      · have hv_le : vPlus ≤ vMinus := not_lt.mp hv_lt
        have hv_eq : (fun ε ↦ case5SolV σ vMinus vPlus ε x t) =ᶠ[𝓝[>] 0]
            fun ε ↦ if x < charCurve1 (-ε) vMinus (rescaledTime σ t) then dampingFactor σ t * vMinus
              else if x < case5ShockPenetrationX vPlus ε (rescaledTime σ t) then
                dampingFactor σ t * rarefactionStateV (-ε) x (rescaledTime σ t)
              else dampingFactor σ t * vPlus := by
          filter_upwards [hev_ε, hev_τ1] with ε hε hs1
          exact (case5Sol_postSplit_subcase52 hσ wMinus wMid wPlus hvPlus hv_le hε hs1.le).1
        have hw_eq : (fun ε ↦ case5SolWReg σ vMinus wMinus wMid vPlus wPlus ε x t) =ᶠ[𝓝[>] 0]
            fun ε ↦ if x < charCurve1 (-ε) vMinus (rescaledTime σ t) then dampingFactor σ t * wMinus
              else if x < case5ShockPenetrationX vPlus ε (rescaledTime σ t) then
                dampingFactor σ t * (wMinus / vMinus * rarefactionStateV (-ε) x (rescaledTime σ t))
              else if x < contactCurve2 ε vPlus (rescaledTime σ t) then
                dampingFactor σ t * (vPlus * wMinus / vMinus)
              else dampingFactor σ t * wPlus := by
          filter_upwards [hev_ε, hev_τ1] with ε hε hs1
          exact (case5Sol_postSplit_subcase52 hσ wMinus wMid wPlus hvPlus hv_le hε hs1.le).2.1
        have hrare_lim : charCurve1 0 vMinus (rescaledTime σ t) < x →
            Tendsto (fun ε ↦ rarefactionStateV (-ε) x (rescaledTime σ t)) (𝓝[>] 0)
              (𝓝 (rarefactionStateV 0 x (rescaledTime σ t))) := fun hx_gt ↦ by
          have hx_pos : 0 < x := by
            rw [charCurve1_def, zero_add] at hx_gt
            exact (div_pos hτ_pos (sq_pos_of_pos (by linarith))).trans hx_gt
          simp_rw [rarefactionStateV_def]
          have hq : Tendsto (fun ε ↦ rescaledTime σ t / (x - -ε)) (𝓝[>] 0)
              (𝓝 (rescaledTime σ t / (x - 0))) := by
            have hd : Tendsto (fun ε ↦ x - -ε) (𝓝[>] 0) (𝓝 (x - 0)) := by
              simpa using (tendsto_const_nhds (x := x)).sub hid.neg
            exact (tendsto_const_nhds (x := rescaledTime σ t)).div hd (by simpa using hx_pos.ne')
          exact (((Real.continuous_sqrt.tendsto _).comp hq).sub (tendsto_const_nhds (x := (1 : ℝ))))
        rcases hv_le.eq_or_lt with rfl | hv_gt
        · have hv_r : riemannSolV σ vPlus vPlus x t =
              if x < charCurve1 0 vPlus (rescaledTime σ t) then dampingFactor σ t * vPlus
              else if x < charCurve1 0 vPlus (rescaledTime σ t) then
                dampingFactor σ t * rarefactionStateV 0 x (rescaledTime σ t)
              else dampingFactor σ t * vPlus := by
            rw [riemannSolV_of_eq]; by_cases hx : x < charCurve1 0 vPlus (rescaledTime σ t) <;>
              simp [hx]
          have hw_r : riemannSolWReg σ vPlus wMinus vPlus wPlus x t =
              if x < charCurve1 0 vPlus (rescaledTime σ t) then dampingFactor σ t * wMinus
              else if x < charCurve1 0 vPlus (rescaledTime σ t) then
                dampingFactor σ t * (wMinus / vPlus * rarefactionStateV 0 x (rescaledTime σ t))
              else if x < contactCurve2 0 vPlus (rescaledTime σ t) then
                dampingFactor σ t * (vPlus * wMinus / vPlus)
              else dampingFactor σ t * wPlus := by
            rw [mul_div_cancel_left₀ wMinus hvPlus.ne']
            by_cases hx2 : x < contactCurve2 0 vPlus (rescaledTime σ t)
            · rw [riemannSolWReg_of_eq_left σ vPlus wMinus wPlus hx2]
              by_cases hx1 : x < charCurve1 0 vPlus (rescaledTime σ t) <;> simp [hx1, hx2]
            · rw [riemannSolWReg_of_eq_right σ vPlus wMinus wPlus (not_lt.mp hx2)]
              have hlt_c : charCurve1 0 vPlus (rescaledTime σ t) < x :=
                (charCurve1_lt_contactCurve2 hvPlus hτ_pos).trans_le (not_lt.mp hx2)
              simp [not_lt.mpr hlt_c.le, hx2]
          rw [hv_r, hw_r]
          exact ⟨(tendsto_ite_lt_eps hc1m_lim hne0 (fun _ ↦ tendsto_const_nhds)
              (fun hx0 ↦ tendsto_ite_lt_eps (hpen_lim hvPlus) hne1
                (fun hx1 ↦ (lt_asymm hx0 hx1).elim) (fun _ ↦ tendsto_const_nhds))).congr'
              hv_eq.symm,
            (tendsto_ite_lt_eps hc1m_lim hne0 (fun _ ↦ tendsto_const_nhds)
              (fun hx0 ↦ tendsto_ite_lt_eps (hpen_lim hvPlus) hne1
                (fun hx1 ↦ (lt_asymm hx0 hx1).elim)
                (fun _ ↦ tendsto_ite_lt_eps hc2_lim hne3 (fun _ ↦ tendsto_const_nhds)
                  (fun _ ↦ tendsto_const_nhds)))).congr' hw_eq.symm⟩
        · simp only [riemannSolV_def, riemannSolWReg_def, hv_gt, ↓reduceIte]
          exact ⟨(tendsto_ite_lt_eps hc1m_lim hne0 (fun _ ↦ tendsto_const_nhds)
              (fun hx0 ↦ tendsto_ite_lt_eps (hpen_lim hvPlus) hne1
                (fun _ ↦ tendsto_const_nhds.mul (hrare_lim hx0))
                (fun _ ↦ tendsto_const_nhds))).congr' hv_eq.symm,
            (tendsto_ite_lt_eps hc1m_lim hne0 (fun _ ↦ tendsto_const_nhds)
              (fun hx0 ↦ tendsto_ite_lt_eps (hpen_lim hvPlus) hne1
                (fun _ ↦ tendsto_const_nhds.mul (tendsto_const_nhds.mul (hrare_lim hx0)))
                (fun _ ↦ tendsto_ite_lt_eps hc2_lim hne3 (fun _ ↦ tendsto_const_nhds)
                  (fun _ ↦ tendsto_const_nhds)))).congr' hw_eq.symm⟩
  have hv_ae := ae_tendsto_of_pointwise_off_curves γLim hγ_meas fun x t ht hne ↦
    (hpt_vw x t ht hne).1
  have hw_ae := ae_tendsto_of_pointwise_off_curves γLim hγ_meas fun x t ht hne ↦
    (hpt_vw x t ht hne).2
  have hv_conv := tendsto_L1_compact_of_uniformBound_and_ae zero_lt_one
    (fun ε ↦ isLocallyBoundedOnHalfPlane_case5SolV hσ hvMinus hvPlus ε)
    (isLocallyBoundedOnHalfPlane_riemannSolV hσ hvMinus hvPlus.le) hunif_v hv_ae
  have hw_reg_conv := tendsto_L1_compact_of_uniformBound_and_ae zero_lt_one
    (fun ε ↦ isLocallyBoundedOnHalfPlane_case5SolWReg hσ wMinus wMid wPlus hvMinus hvPlus ε)
    (isLocallyBoundedOnHalfPlane_riemannSolWReg hσ vMinus wMinus wPlus hvPlus.le) hunif_w hw_ae
  have hcurve_conv : Tendsto (fun ε ↦ radonOfSpacetimeCurve (Set.Ici 0)
      (case5DeltaCurve σ vPlus ε) (case5DeltaWeight σ vMinus wMinus wMid vPlus ε)
      (isLocallyBoundedCurveWeight_case5Delta hσ vMinus wMinus wMid hvPlus ε)) (𝓝[>] 0)
      (𝓝 (radonOfSpacetimeCurve (Set.Ici 0)
        (fun t ↦ contactCurve2 0 vPlus (rescaledTime σ t))
        (riemannDeltaWeight σ vMinus wMinus vPlus)
        (isLocallyBoundedCurveWeight_riemannDelta hσ vMinus wMinus vPlus))) := by
    simp_rw [radonOfSpacetimeCurve_Ici_eq_Ioi]
    have hγ_pt : ∀ᵐ t : ℝ ∂volume, 0 < t →
        Tendsto (fun ε ↦ case5DeltaCurve σ vPlus ε t) (𝓝[>] 0)
          (𝓝 (contactCurve2 0 vPlus (rescaledTime σ t))) :=
      Eventually.of_forall fun t ht ↦ by
        have hτ_pos : 0 < rescaledTime σ t := (rescaledTime_pos_iff hσ).mpr ht
        have heq : (fun ε ↦ case5DeltaCurve σ vPlus ε t) =ᶠ[𝓝[>] 0]
            fun ε ↦ contactCurve2 ε vPlus (rescaledTime σ t) := by
          filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
          simp [case5DeltaCurve_def, hε, max_eq_left hτ_pos.le]
        exact (tendsto_case5_curves_eps_zero (vMinus := vMinus) hτ_pos.le).2.2.2.1.congr' heq.symm
    have hunif_α : ∀ T : ℝ, 0 ≤ T → ∃ M : ℝ, 0 ≤ M ∧
        ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Ioi 0 ∩ Icc 0 T,
          |case5DeltaWeight σ vMinus wMinus wMid vPlus ε t| ≤ M := fun T _ ↦ by
      obtain ⟨Ch, hCh⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
        (continuous_dampingFactor hσ).continuousOn
      let Mh := max Ch 0
      let τT := max (rescaledTime σ T) 0
      have hMh0 : 0 ≤ Mh := le_max_right Ch 0
      have hτT0 : 0 ≤ τT := le_max_right _ _
      have hτ1_1_nn : 0 ≤ case5Tau1 vPlus 1 := (case5Tau1_pos hvPlus zero_lt_one).le
      have hextra_nn : 0 ≤ Mh * |wMinus * vPlus / (1 + vPlus)| * (τT + case5Tau1 vPlus 1) :=
        mul_nonneg (mul_nonneg hMh0 (abs_nonneg _)) (add_nonneg hτT0 hτ1_1_nn)
      refine ⟨2 * |wMid| * Mh + Mh * |wMinus * vPlus / (1 + vPlus)| * (τT + case5Tau1 vPlus 1),
        add_nonneg (mul_nonneg (mul_nonneg zero_le_two (abs_nonneg _)) hMh0) hextra_nn,
        fun ε hε t ht ↦ ?_⟩
      have hh_nn := dampingFactor_nonneg σ t
      have hh_le : dampingFactor σ t ≤ Mh :=
        ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hCh t ht.2)).trans
          (le_max_left Ch 0)
      have hτ_nn : 0 ≤ rescaledTime σ t := (rescaledTime_nonneg_iff hσ).mpr ht.1.le
      have hτ_le : rescaledTime σ t ≤ τT :=
        ((strictMono_rescaledTime hσ).monotone ht.2.2).trans (le_max_left _ _)
      have hτ1_le : case5Tau1 vPlus ε ≤ case5Tau1 vPlus 1 := by
        rw [case5Tau1_def, case5Tau1_def]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith [hε.2]) (by linarith)) hvPlus.le
      have h2ε_pos : 0 < 2 * ε := mul_pos two_pos hε.1
      simp only [case5DeltaWeight_def, hε.1, ht.1.le, and_self, max_eq_left hτ_nn, ↓reduceIte]
      split_ifs with hlt
      · have hrew : dampingFactor σ t * (wMid * vPlus / (1 + vPlus)) * rescaledTime σ t =
            (2 * ε) * wMid * dampingFactor σ t * (rescaledTime σ t / case5Tau1 vPlus ε) := by
          rw [case5Tau1_def]
          have h1vp : 1 + vPlus ≠ 0 := by linarith
          field_simp [hvPlus.ne', h1vp, hε.1.ne']
        have hrat : rescaledTime σ t / case5Tau1 vPlus ε ≤ 1 :=
          (div_le_one (case5Tau1_pos hvPlus hε.1)).mpr hlt.le
        have hrat_nn := div_nonneg hτ_nn (case5Tau1_pos hvPlus hε.1).le
        rw [hrew, abs_mul, abs_mul, abs_mul, abs_of_pos h2ε_pos, abs_of_nonneg hh_nn,
          abs_of_nonneg hrat_nn]
        have h1 : (2 * ε) * |wMid| * dampingFactor σ t * (rescaledTime σ t / case5Tau1 vPlus ε) ≤
            (2 * 1) * |wMid| * Mh * 1 := by
          refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right (by linarith [hε.2])
            (abs_nonneg _)) hh_le hh_nn (by positivity)) hrat hrat_nn (by positivity)
        linarith
      · refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_mul, abs_of_pos h2ε_pos, abs_of_nonneg hh_nn]
          exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith [hε.2]) (abs_nonneg wMid))
            hh_le hh_nn (mul_nonneg zero_le_two (abs_nonneg wMid))
        · rw [abs_mul, abs_mul, abs_of_nonneg hh_nn]
          have habs_sub : |rescaledTime σ t - case5Tau1 vPlus ε| ≤ τT + case5Tau1 vPlus 1 := by
            have h01 : 0 ≤ case5Tau1 vPlus ε := (case5Tau1_pos hvPlus hε.1).le
            exact (abs_sub _ _).trans (add_le_add (by rw [abs_of_nonneg hτ_nn]; exact hτ_le)
              (by rw [abs_of_nonneg h01]; exact hτ1_le))
          exact mul_le_mul (mul_le_mul_of_nonneg_right hh_le (abs_nonneg _)) habs_sub
            (abs_nonneg _) (mul_nonneg hMh0 (abs_nonneg _))
      · have h1 : |(2 * ε) * wMid * dampingFactor σ t| ≤ 2 * |wMid| * Mh := by
          rw [abs_mul, abs_mul, abs_of_pos h2ε_pos, abs_of_nonneg hh_nn]
          exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith [hε.2]) (abs_nonneg wMid))
            hh_le hh_nn (mul_nonneg zero_le_two (abs_nonneg wMid))
        linarith
    have hα_pt : ∀ᵐ t : ℝ ∂volume, 0 < t →
        Tendsto (fun ε ↦ case5DeltaWeight σ vMinus wMinus wMid vPlus ε t) (𝓝[>] 0)
          (𝓝 (riemannDeltaWeight σ vMinus wMinus vPlus t)) :=
      Eventually.of_forall fun t ht ↦ by
        have hτ_pos : 0 < rescaledTime σ t := (rescaledTime_pos_iff hσ).mpr ht
        have hev_τ1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), case5Tau1 vPlus ε < rescaledTime σ t :=
          (tendsto_case5_curves_eps_zero (vMinus := vMinus) hτ_pos.le).1.eventually
            (Iio_mem_nhds hτ_pos)
        rcases hvMinus.eq_or_lt with rfl | hvm
        · rw [riemannDeltaWeight_of_deltaShock σ wMinus rfl hvPlus ht.le]
          have heq : (fun ε ↦ case5DeltaWeight σ 0 wMinus wMid vPlus ε t) =ᶠ[𝓝[>] 0]
              fun ε ↦ 2 * ε * wMid * dampingFactor σ t +
                dampingFactor σ t * (wMinus * vPlus / (1 + vPlus)) *
                  (rescaledTime σ t - case5Tau1 vPlus ε) := by
            filter_upwards [self_mem_nhdsWithin, hev_τ1] with ε (hε : 0 < ε) hs1
            simp [case5DeltaWeight_def, hε, ht.le, max_eq_left hτ_pos.le, not_lt.mpr hs1.le]
          have hlim := ((((tendsto_const_nhds (x := (2 : ℝ))).mul hid).mul
            (tendsto_const_nhds (x := wMid))).mul
            (tendsto_const_nhds (x := dampingFactor σ t))).add
            (((tendsto_const_nhds (x := dampingFactor σ t)).mul
              (tendsto_const_nhds (x := wMinus * vPlus / (1 + vPlus)))).mul
              ((tendsto_const_nhds (x := rescaledTime σ t)).sub
                (tendsto_case5_curves_eps_zero (vMinus := 0) (vPlus := vPlus) hτ_pos.le).1))
          simpa using hlim.congr' heq.symm
        · rw [riemannDeltaWeight_of_classical σ wMinus t (Or.inl hvm.ne')]
          have heq : (fun ε ↦ case5DeltaWeight σ vMinus wMinus wMid vPlus ε t) =ᶠ[𝓝[>] 0]
              fun ε ↦ 2 * ε * wMid * dampingFactor σ t := by
            filter_upwards [self_mem_nhdsWithin, hev_τ1] with ε (hε : 0 < ε) hs1
            simp [case5DeltaWeight_def, hε, ht.le, max_eq_left hτ_pos.le, not_lt.mpr hs1.le,
              hvm.ne']
          have hlim := (((tendsto_const_nhds (x := (2 : ℝ))).mul hid).mul
            (tendsto_const_nhds (x := wMid))).mul (tendsto_const_nhds (x := dampingFactor σ t))
          simpa using hlim.congr' heq.symm
    exact tendsto_radonOfSpacetimeCurve_of_pointwise zero_lt_one _ _ hunif_α hγ_pt hα_pt
  refine ⟨hv_conv.1, ?_, ?_, fun _ R T hR hT ↦ hw_reg_conv.1 R T hR hT⟩
  · simp_rw [case5SolVMeasure_def, riemannSolVMeasure_def]
    exact hv_conv.2
  · simp_rw [case5SolWMeasure_def, riemannSolWMeasure_def]
    exact hw_reg_conv.2.add hcurve_conv

end Papers.arxiv_2607_29029
