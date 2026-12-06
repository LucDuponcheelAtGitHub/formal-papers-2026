module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zakaria Derbazi, "A Probabilistic Sign Rule
   for Quotients of Positive Series and Integral Transforms", arXiv:2607.02511,
   https://arxiv.org/abs/2607.02511. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2607_02511.Basics
public import TauCeti.Probability.StochasticOrder
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Moments.Covariance

/-!
# Stochastic Orders, Parameter Regularity, and Chebyshev Covariance Inequality

This module formalizes the stochastic-order, regularity, and Chebyshev inequality foundations for
`Papers.arxiv_2607_02511` in Lean with standard axioms, building on `Basics.lean`.

## Main declarations

* `Papers.arxiv_2607_02511.StochasticLe`, `Papers.arxiv_2607_02511.DensityLikelihoodRatioLe`:
  usual stochastic order and likelihood-ratio order on $J$, including the expectation
  characterization `stochasticLe_iff_forall_monotoneOn_integral_le`, likelihood-ratio to usual
  stochastic order implication `stochasticLe_of_densityLikelihoodRatioLe`, and weight-ratio
  ordering `stochasticLe_inducedLaw_of_monotoneOn_weightRatio`.
* `Papers.arxiv_2607_02511.HasDerivDomination`, `Papers.arxiv_2607_02511.HasParamRegularity`,
  `Papers.arxiv_2607_02511.HasMixedRegularity`: parameter regularity assumptions, dominated
  differentiation under the integral sign, and symmetry of mixed second derivatives.
* `Papers.arxiv_2607_02511.two_mul_covariance_eq_integral_prod`,
  `Papers.arxiv_2607_02511.chebyshev_covariance_nonneg`,
  `Papers.arxiv_2607_02511.chebyshev_covariance_pos`: Chebyshev covariance inequality and its
  strict inequality on nondegenerate supports.

## Source correspondence

* Section 2, Preliminaries:
  * Definition 2.1: `StochasticLe`, `DensityLikelihoodRatioLe`,
    `stochasticLe_iff_forall_monotoneOn_integral_le`.
  * Lemma 2.2: `stochasticLe_of_densityLikelihoodRatioLe`.
  * Lemma 2.3: `stochasticLe_inducedLaw_of_monotoneOn_weightRatio`,
    `HasLaw.integral_comp_le_of_monotoneOn_weightRatio`.
  * Assumptions 2.4–2.5:
    `HasParamRegularity`, `HasMixedRegularity`, `HasDerivDomination.hasDerivAt_setIntegral`.
  * Lemma 2.8: `chebyshev_covariance_nonneg`, `chebyshev_covariance_pos`.

## Formalization Notes

None in this module.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology ContDiff

namespace Papers.arxiv_2607_02511

/-! ### 1. Usual Stochastic Order and Likelihood-Ratio Order -/

/-- Usual stochastic order $P_2 \le_{\mathrm{st}} P_1$ on an ordered support $J \subseteq \alpha$:
for every $t \in J$, $P_2([t, \infty) \cap J) \le P_1([t, \infty) \cap J)$. -/
@[expose, nolint defsWithUnderscore]
def StochasticLe {α : Type*} [Preorder α] [MeasurableSpace α] (J : Set α) (P₂ P₁ : Measure α) :
    Prop :=
  ∀ t ∈ J, P₂ (Set.Ici t ∩ J) ≤ P₁ (Set.Ici t ∩ J)

/-- Unfolding identity for `StochasticLe`. -/
theorem stochasticLe_def {α : Type*} [Preorder α] [MeasurableSpace α] (J : Set α)
    (P₂ P₁ : Measure α) :
    StochasticLe J P₂ P₁ ↔ ∀ t ∈ J, P₂ (Set.Ici t ∩ J) ≤ P₁ (Set.Ici t ∩ J) :=
  Iff.rfl

/-- `StochasticLe` is reflexive. -/
theorem stochasticLe_refl {α : Type*} [Preorder α] [MeasurableSpace α] (J : Set α)
    (P : Measure α) :
    StochasticLe J P P :=
  fun _ _ ↦ le_rfl

/-- `StochasticLe` is transitive. -/
theorem stochasticLe_trans {α : Type*} [Preorder α] [MeasurableSpace α] {J : Set α}
    {P₃ P₂ P₁ : Measure α} (h₃₂ : StochasticLe J P₃ P₂) (h₂₁ : StochasticLe J P₂ P₁) :
    StochasticLe J P₃ P₁ :=
  fun t ht ↦ (h₃₂ t ht).trans (h₂₁ t ht)

/-- Every upward-closed subset $S \subseteq J$ in a second-countable Borel linear order is
measurable and satisfies $P_2(S) \le P_1(S)$ whenever $P_2 \le_{\mathrm{st}} P_1$. -/
private theorem stochasticLe_upwardClosed_le {α : Type*} [TopologicalSpace α] [LinearOrder α]
    [OrderTopology α] [SecondCountableTopology α] [MeasurableSpace α] [BorelSpace α]
    {J : Set α} (hJ : MeasurableSet J) {P₂ P₁ : Measure α} (hst : StochasticLe J P₂ P₁)
    {S : Set α} (hSJ : S ⊆ J) (hup : ∀ x ∈ S, ∀ y ∈ J, x ≤ y → y ∈ S) :
    MeasurableSet S ∧ P₂ S ≤ P₁ S := by
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · simp
  by_cases hmin : ∃ m ∈ S, ∀ x ∈ S, m ≤ x
  · obtain ⟨m, hmS, hmin'⟩ := hmin
    have hSeq : S = Set.Ici m ∩ J := by
      ext x
      exact ⟨fun hx ↦ ⟨hmin' x hx, hSJ hx⟩, fun ⟨hmx, hxJ⟩ ↦ hup m hmS x hxJ hmx⟩
    rw [hSeq]
    exact ⟨measurableSet_Ici.inter hJ, hst m (hSJ hmS)⟩
  · push Not at hmin
    have : Nonempty S := hSne.to_subtype
    let e : ℕ → S := TopologicalSpace.denseSeq S
    have hd : DenseRange e := TopologicalSpace.denseRange_denseSeq S
    let b : ℕ → α := fun n ↦
      (Finset.range (n + 1)).inf' Finset.nonempty_range_add_one (fun k ↦ (e k : α))
    have hb_mem : ∀ n, b n ∈ S := by
      intro n
      obtain ⟨k, _, hk⟩ :=
        Finset.exists_mem_eq_inf' Finset.nonempty_range_add_one (fun k ↦ (e k : α))
      change (Finset.range (n + 1)).inf' Finset.nonempty_range_add_one (fun k ↦ (e k : α)) =
        (e k : α) at hk
      rw [show b n = (e k : α) from hk]
      exact (e k).2
    have hb_anti : Antitone b := by
      intro m n hmn
      refine Finset.le_inf' Finset.nonempty_range_add_one _ fun k hk ↦ ?_
      exact Finset.inf'_le (fun j ↦ (e j : α))
        (Finset.range_mono (Nat.add_le_add_right hmn 1) hk)
    have hSeq : S = ⋃ n : ℕ, Set.Ici (b n) ∩ J := by
      ext x
      simp only [mem_iUnion, mem_inter_iff, mem_Ici]
      refine ⟨fun hx ↦ ?_, fun ⟨n, hbn, hxJ⟩ ↦ hup (b n) (hb_mem n) x hxJ hbn⟩
      obtain ⟨y, hyS, hyx⟩ := hmin x hx
      let U : Set S := {z : S | (z : α) < x}
      have hUopen : IsOpen U := isOpen_Iio.preimage continuous_subtype_val
      have hUne : U.Nonempty := ⟨⟨y, hyS⟩, hyx⟩
      obtain ⟨k, hk⟩ := hd.exists_mem_open hUopen hUne
      refine ⟨k, ?_, hSJ hx⟩
      have hk_le : b k ≤ (e k : α) :=
        Finset.inf'_le (fun j ↦ (e j : α)) (Finset.mem_range.mpr (Nat.lt_succ_self k))
      exact hk_le.trans (le_of_lt hk)
    have hmeas : ∀ n, MeasurableSet (Set.Ici (b n) ∩ J) := fun _ ↦ measurableSet_Ici.inter hJ
    have hmono : Monotone (fun n ↦ Set.Ici (b n) ∩ J) := fun m n hmn z hz ↦
      ⟨(hb_anti hmn).trans hz.1, hz.2⟩
    refine ⟨hSeq ▸ MeasurableSet.iUnion hmeas, ?_⟩
    rw [hSeq]
    exact le_of_tendsto_of_tendsto (tendsto_measure_iUnion_atTop hmono)
      (tendsto_measure_iUnion_atTop hmono) (Eventually.of_forall fun n ↦ hst (b n) (hSJ (hb_mem n)))

/-- Expectation comparison under `StochasticLe`: if $P_2 \le_{\mathrm{st}} P_1$ on $J$ and $h$ is
nondecreasing on $J$, then $\int h\,\mathrm{d}P_2 \le \int h\,\mathrm{d}P_1$. -/
theorem integral_le_of_stochasticLe_of_monotoneOn {α : Type*} [TopologicalSpace α]
    [LinearOrder α] [OrderTopology α] [SecondCountableTopology α] [MeasurableSpace α]
    [BorelSpace α] {J : Set α} (hJ : MeasurableSet J) {P₂ P₁ : Measure α}
    [IsProbabilityMeasure P₂] [IsProbabilityMeasure P₁] (hP₂ : P₂ Jᶜ = 0) (hP₁ : P₁ Jᶜ = 0)
    (hst : StochasticLe J P₂ P₁) {h : α → ℝ} (hh : MonotoneOn h J) (hint₂ : Integrable h P₂)
    (hint₁ : Integrable h P₁) :
    ∫ x, h x ∂P₂ ≤ ∫ x, h x ∂P₁ := by
  classical
  let h' : α → ℝ := J.piecewise h (fun _ ↦ 0)
  have hh'_meas : Measurable h' := by
    refine measurable_of_Ici fun y ↦ ?_
    have hset : h' ⁻¹' Set.Ici y =
        if y ≤ 0 then ({x ∈ J | y ≤ h x} ∪ Jᶜ) else {x ∈ J | y ≤ h x} := by
      ext x
      by_cases hx : x ∈ J <;> split_ifs with hy <;> simp [h', hx, hy]
    rw [hset]
    have hup : MeasurableSet {x ∈ J | y ≤ h x} :=
      (stochasticLe_upwardClosed_le hJ hst (S := {x ∈ J | y ≤ h x})
        (fun _ hx ↦ hx.1) (fun u hu v hv huv ↦ ⟨hv, hu.2.trans (hh hu.1 hv huv)⟩)).1
    split_ifs
    · exact hup.union hJ.compl
    · exact hup
  have hae₂ : h' =ᵐ[P₂] h := by
    rw [EventuallyEq, ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) hP₂
    by_contra hxJ
    rw [mem_compl_iff, not_not] at hxJ
    exact hx (Set.piecewise_eq_of_mem J h (fun _ ↦ 0) hxJ)
  have hae₁ : h' =ᵐ[P₁] h := by
    rw [EventuallyEq, ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) hP₁
    by_contra hxJ
    rw [mem_compl_iff, not_not] at hxJ
    exact hx (Set.piecewise_eq_of_mem J h (fun _ ↦ 0) hxJ)
  let Q₂ : Measure ℝ := P₂.map h'
  let Q₁ : Measure ℝ := P₁.map h'
  have hcdf : ∀ y : ℝ, cdf Q₁ y ≤ cdf Q₂ y := by
    intro y
    have htail : ∀ (P : Measure α) [IsProbabilityMeasure P], P Jᶜ = 0 →
        cdf (P.map h') y = 1 - P.real {x ∈ J | y < h x} := by
      intro P _ hPJc
      rw [cdf_eq_real]
      have hcompl : (P.map h').real (Set.Iic y) = 1 - (P.map h').real (Set.Ioi y) := by
        have hu := probReal_univ (μ := P.map h')
        have hdisj : Disjoint (Set.Iic y) (Set.Ioi y) :=
          disjoint_left.mpr fun z hz1 hz2 ↦ not_le_of_gt hz2 hz1
        have hpart := measureReal_union (μ := P.map h') hdisj measurableSet_Ioi
        rw [Iic_union_Ioi, hu] at hpart
        linarith
      rw [hcompl, map_measureReal_apply hh'_meas measurableSet_Ioi]
      congr 1
      have hsymm : h' ⁻¹' Set.Ioi y =
          if 0 ≤ y then {x ∈ J | y < h x} else ({x ∈ J | y < h x} ∪ Jᶜ) := by
        ext x
        by_cases hx : x ∈ J <;> split_ifs with hy <;> simp [h', hx, hy, not_le.mp]
      rw [hsymm]
      split_ifs with hy
      · rfl
      · have hPJc_real : P.real Jᶜ = 0 := by simp [Measure.real, hPJc]
        have hdisj : Disjoint {x ∈ J | y < h x} Jᶜ :=
          disjoint_left.mpr fun x hx hxJc ↦ hxJc hx.1
        rw [measureReal_union hdisj hJ.compl, hPJc_real, add_zero]
    rw [htail P₁ hP₁, htail P₂ hP₂]
    have hS := stochasticLe_upwardClosed_le hJ hst (S := {x ∈ J | y < h x}) (fun _ hx ↦ hx.1)
      (fun u hu v hv huv ↦ ⟨hv, hu.2.trans_le (hh hu.1 hv huv)⟩)
    have hreal_le : P₂.real {x ∈ J | y < h x} ≤ P₁.real {x ∈ J | y < h x} :=
      ENNReal.toReal_mono (measure_ne_top P₁ _) hS.2
    linarith
  obtain ⟨π, hπ, hπle⟩ :=
    (Measure.exists_isCoupling_ae_fst_le_snd_iff_cdf_le Q₂ Q₁).mpr hcdf
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have hint_Q₂ : Integrable id Q₂ :=
    (integrable_map_measure aestronglyMeasurable_id hh'_meas.aemeasurable).mpr
      (hint₂.congr hae₂.symm)
  have hint_Q₁ : Integrable id Q₁ :=
    (integrable_map_measure aestronglyMeasurable_id hh'_meas.aemeasurable).mpr
      (hint₁.congr hae₁.symm)
  have hint_fst : Integrable (fun z : ℝ × ℝ ↦ z.1) π :=
    hπ.measurePreserving_fst.integrable_comp_of_integrable hint_Q₂
  have hint_snd : Integrable (fun z : ℝ × ℝ ↦ z.2) π :=
    hπ.measurePreserving_snd.integrable_comp_of_integrable hint_Q₁
  have hfst_eq : ∫ z : ℝ × ℝ, z.1 ∂π = ∫ y, y ∂Q₂ := by
    have hm := hπ.measurePreserving_fst.map_eq
    have ha : AEStronglyMeasurable (fun y : ℝ ↦ y) (Measure.map Prod.fst π) := by
      rw [hm]
      exact aestronglyMeasurable_id
    rw [← integral_map measurable_fst.aemeasurable ha, hm]
  have hsnd_eq : ∫ z : ℝ × ℝ, z.2 ∂π = ∫ y, y ∂Q₁ := by
    have hm := hπ.measurePreserving_snd.map_eq
    have ha : AEStronglyMeasurable (fun y : ℝ ↦ y) (Measure.map Prod.snd π) := by
      rw [hm]
      exact aestronglyMeasurable_id
    rw [← integral_map measurable_snd.aemeasurable ha, hm]
  calc
    ∫ x, h x ∂P₂ = ∫ x, h' x ∂P₂ := integral_congr_ae hae₂.symm
    _ = ∫ y, y ∂Q₂ := (integral_map hh'_meas.aemeasurable aestronglyMeasurable_id).symm
    _ = ∫ z, z.1 ∂π := hfst_eq.symm
    _ ≤ ∫ z, z.2 ∂π := integral_mono_ae hint_fst hint_snd hπle
    _ = ∫ y, y ∂Q₁ := hsnd_eq
    _ = ∫ x, h' x ∂P₁ := integral_map hh'_meas.aemeasurable aestronglyMeasurable_id
    _ = ∫ x, h x ∂P₁ := integral_congr_ae hae₁

/-- Reversed expectation comparison under `StochasticLe` for nonincreasing test functions on $J$. -/
theorem integral_ge_of_stochasticLe_of_antitoneOn {α : Type*} [TopologicalSpace α]
    [LinearOrder α] [OrderTopology α] [SecondCountableTopology α] [MeasurableSpace α]
    [BorelSpace α] {J : Set α} (hJ : MeasurableSet J) {P₂ P₁ : Measure α}
    [IsProbabilityMeasure P₂] [IsProbabilityMeasure P₁] (hP₂ : P₂ Jᶜ = 0) (hP₁ : P₁ Jᶜ = 0)
    (hst : StochasticLe J P₂ P₁) {h : α → ℝ} (hh : AntitoneOn h J) (hint₂ : Integrable h P₂)
    (hint₁ : Integrable h P₁) :
    ∫ x, h x ∂P₁ ≤ ∫ x, h x ∂P₂ := by
  have hneg : MonotoneOn (fun x ↦ -h x) J := fun x hx y hy hxy ↦ neg_le_neg (hh hx hy hxy)
  have hle := integral_le_of_stochasticLe_of_monotoneOn hJ hP₂ hP₁ hst hneg hint₂.neg hint₁.neg
  simp only [integral_neg] at hle
  linarith

/-- Full characterization of the usual stochastic order $P_2 \le_{\mathrm{st}} P_1$ on $J$ by
expectations of nondecreasing integrable functions. -/
theorem stochasticLe_iff_forall_monotoneOn_integral_le {α : Type*} [TopologicalSpace α]
    [LinearOrder α] [OrderTopology α] [SecondCountableTopology α] [MeasurableSpace α]
    [BorelSpace α] {J : Set α} (hJ : MeasurableSet J) {P₂ P₁ : Measure α}
    [IsProbabilityMeasure P₂] [IsProbabilityMeasure P₁] (hP₂ : P₂ Jᶜ = 0) (hP₁ : P₁ Jᶜ = 0) :
    StochasticLe J P₂ P₁ ↔
      ∀ h : α → ℝ, MonotoneOn h J → Integrable h P₂ → Integrable h P₁ →
        ∫ x, h x ∂P₂ ≤ ∫ x, h x ∂P₁ := by
  refine ⟨fun hst h hh hi₂ hi₁ ↦
    integral_le_of_stochasticLe_of_monotoneOn hJ hP₂ hP₁ hst hh hi₂ hi₁, fun hexp t _ ↦ ?_⟩
  classical
  let ind : α → ℝ := (Set.Ici t).indicator (fun _ ↦ (1 : ℝ))
  have hind_mono : MonotoneOn ind J := by
    intro x _ y _ hxy
    by_cases hxt : t ≤ x
    · have hyt : t ≤ y := hxt.trans hxy
      simp [ind, hxt, hyt]
    · by_cases hyt : t ≤ y <;> simp [ind, hxt, hyt]
  have hind_int₂ : Integrable ind P₂ := (integrable_const (1 : ℝ)).indicator measurableSet_Ici
  have hind_int₁ : Integrable ind P₁ := (integrable_const (1 : ℝ)).indicator measurableSet_Ici
  have hle := hexp ind hind_mono hind_int₂ hind_int₁
  have heval : ∀ (P : Measure α) [IsProbabilityMeasure P], P Jᶜ = 0 →
      ∫ x, ind x ∂P = P.real (Set.Ici t ∩ J) := by
    intro P _ hPJc
    rw [integral_indicator measurableSet_Ici, setIntegral_const, smul_eq_mul, mul_one]
    have hpart : Set.Ici t = (Set.Ici t ∩ J) ∪ (Set.Ici t ∩ Jᶜ) := by
      rw [← inter_union_distrib_left, union_compl_self, inter_univ]
    have hdisj : Disjoint (Set.Ici t ∩ J) (Set.Ici t ∩ Jᶜ) :=
      disjoint_left.mpr fun x hx₁ hx₂ ↦ hx₂.2 hx₁.2
    have hnull : P.real (Set.Ici t ∩ Jᶜ) = 0 := by
      simp [Measure.real, measure_mono_null inter_subset_right hPJc]
    have hm2 : MeasurableSet (Set.Ici t ∩ Jᶜ) := measurableSet_Ici.inter hJ.compl
    conv_lhs => rw [hpart]
    rw [measureReal_union hdisj hm2, hnull, add_zero]
  rw [heval P₂ hP₂, heval P₁ hP₁, Measure.real, Measure.real] at hle
  exact (ENNReal.toReal_le_toReal (measure_ne_top P₂ _) (measure_ne_top P₁ _)).mp hle

/-- Random-variable (`HasLaw`) form of expectation comparison under `StochasticLe`. -/
theorem integral_comp_le_of_stochasticLe {α Ω₁ Ω₂ : Type*} [TopologicalSpace α]
    [LinearOrder α] [OrderTopology α] [SecondCountableTopology α] [MeasurableSpace α]
    [BorelSpace α] [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {ℙ₁ : Measure Ω₁} {ℙ₂ : Measure Ω₂}
    {X₁ : Ω₁ → α} {X₂ : Ω₂ → α} {J : Set α} (hJ : MeasurableSet J) {P₂ P₁ : Measure α}
    [IsProbabilityMeasure P₂] [IsProbabilityMeasure P₁] (hP₂ : P₂ Jᶜ = 0) (hP₁ : P₁ Jᶜ = 0)
    (hX₂ : HasLaw X₂ P₂ ℙ₂) (hX₁ : HasLaw X₁ P₁ ℙ₁) (hst : StochasticLe J P₂ P₁)
    {h : α → ℝ} (hh : MonotoneOn h J) (hint₂ : Integrable h P₂) (hint₁ : Integrable h P₁) :
    ∫ a, h (X₂ a) ∂ℙ₂ ≤ ∫ a, h (X₁ a) ∂ℙ₁ := by
  have h2 : ∫ a, h (X₂ a) ∂ℙ₂ = ∫ x, h x ∂P₂ := by
    rw [← hX₂.map_eq, integral_map hX₂.aemeasurable]
    rw [hX₂.map_eq]
    exact hint₂.aestronglyMeasurable
  have h1 : ∫ a, h (X₁ a) ∂ℙ₁ = ∫ x, h x ∂P₁ := by
    rw [← hX₁.map_eq, integral_map hX₁.aemeasurable]
    rw [hX₁.map_eq]
    exact hint₁.aestronglyMeasurable
  rw [h2, h1]
  exact integral_le_of_stochasticLe_of_monotoneOn hJ hP₂ hP₁ hst hh hint₂ hint₁

/-- Likelihood-ratio order $P_2 \le_{\mathrm{lr}} P_1$ for densities $p_2, p_1 : \alpha \to
\mathbb{R}$ on $J$: the extended-real ratio $\mathrm{ofReal}(p_1(t)) / \mathrm{ofReal}(p_2(t))$ is
nondecreasing on $\{t \in J \mid p_1(t) > 0 \lor p_2(t) > 0\}$, with the conventions $0 / 0 = 0$
and $c / 0 = +\infty$ for $c > 0$. -/
@[expose, nolint defsWithUnderscore]
def DensityLikelihoodRatioLe {α : Type*} [Preorder α] (J : Set α) (p₂ p₁ : α → ℝ) : Prop :=
  MonotoneOn (fun t ↦ ENNReal.ofReal (p₁ t) / ENNReal.ofReal (p₂ t))
    {t ∈ J | 0 < p₁ t ∨ 0 < p₂ t}

/-- Unfolding identity for `DensityLikelihoodRatioLe`. -/
theorem densityLikelihoodRatioLe_def {α : Type*} [Preorder α] (J : Set α) (p₂ p₁ : α → ℝ) :
    DensityLikelihoodRatioLe J p₂ p₁ ↔
      MonotoneOn (fun t ↦ ENNReal.ofReal (p₁ t) / ENNReal.ofReal (p₂ t))
        {t ∈ J | 0 < p₁ t ∨ 0 < p₂ t} :=
  Iff.rfl

/-- Cross-multiplication characterization of `DensityLikelihoodRatioLe` for nonnegative densities on
a linearly ordered support $J$: $P_2 \le_{\mathrm{lr}} P_1$ iff $p_1(s) p_2(t) \le p_1(t) p_2(s)$
for all $s, t \in J$ with $s \le t$. -/
theorem densityLikelihoodRatioLe_iff_mul_le {α : Type*} [LinearOrder α] {J : Set α}
    {p₂ p₁ : α → ℝ} (hp : ∀ t ∈ J, 0 ≤ p₂ t ∧ 0 ≤ p₁ t) :
    DensityLikelihoodRatioLe J p₂ p₁ ↔
      ∀ s ∈ J, ∀ t ∈ J, s ≤ t → p₁ s * p₂ t ≤ p₁ t * p₂ s := by
  rw [densityLikelihoodRatioLe_def]
  constructor
  · intro hlr s hs t ht hst
    obtain ⟨hp₂s, hp₁s⟩ := hp s hs
    obtain ⟨hp₂t, hp₁t⟩ := hp t ht
    rcases eq_or_lt_of_le hp₁s with hp₁s0 | hp₁s_pos
    · rw [← hp₁s0, zero_mul]
      exact mul_nonneg hp₁t hp₂s
    rcases eq_or_lt_of_le hp₂t with hp₂t0 | hp₂t_pos
    · rw [← hp₂t0, mul_zero]
      exact mul_nonneg hp₁t hp₂s
    have hs_mem : s ∈ {u ∈ J | 0 < p₁ u ∨ 0 < p₂ u} := ⟨hs, Or.inl hp₁s_pos⟩
    have ht_mem : t ∈ {u ∈ J | 0 < p₁ u ∨ 0 < p₂ u} := ⟨ht, Or.inr hp₂t_pos⟩
    have hdiv : ENNReal.ofReal (p₁ s) / ENNReal.ofReal (p₂ s) ≤
        ENNReal.ofReal (p₁ t) / ENNReal.ofReal (p₂ t) := hlr hs_mem ht_mem hst
    rcases eq_or_lt_of_le hp₂s with hp₂s0 | hp₂s_pos
    · exfalso
      have htop : ENNReal.ofReal (p₁ s) / ENNReal.ofReal (p₂ s) = ⊤ := by
        rw [← hp₂s0, ENNReal.ofReal_zero, ENNReal.div_zero (ENNReal.ofReal_pos.mpr hp₁s_pos).ne']
      rw [htop, top_le_iff] at hdiv
      have hlt : ENNReal.ofReal (p₁ t) / ENNReal.ofReal (p₂ t) < ⊤ :=
        ENNReal.div_lt_top ENNReal.ofReal_ne_top (ENNReal.ofReal_pos.mpr hp₂t_pos).ne'
      exact hlt.ne hdiv
    · rw [← ENNReal.ofReal_div_of_pos hp₂s_pos, ← ENNReal.ofReal_div_of_pos hp₂t_pos,
        ENNReal.ofReal_le_ofReal_iff (div_nonneg hp₁t hp₂t)] at hdiv
      exact (div_le_div_iff₀ hp₂s_pos hp₂t_pos).mp hdiv
  · intro hmul s hs t ht hst
    obtain ⟨hp₂s, hp₁s⟩ := hp s hs.1
    obtain ⟨hp₂t, hp₁t⟩ := hp t ht.1
    have hineq := hmul s hs.1 t ht.1 hst
    change ENNReal.ofReal (p₁ s) / ENNReal.ofReal (p₂ s) ≤
      ENNReal.ofReal (p₁ t) / ENNReal.ofReal (p₂ t)
    rcases eq_or_lt_of_le hp₂t with hp₂t0 | hp₂t_pos
    · have hp₁t_pos : 0 < p₁ t := ht.2.resolve_right (by linarith)
      have htop : ENNReal.ofReal (p₁ t) / ENNReal.ofReal (p₂ t) = ⊤ := by
        rw [← hp₂t0, ENNReal.ofReal_zero, ENNReal.div_zero (ENNReal.ofReal_pos.mpr hp₁t_pos).ne']
      rw [htop]
      exact le_top
    · rcases eq_or_lt_of_le hp₂s with hp₂s0 | hp₂s_pos
      · have hp₁s_pos : 0 < p₁ s := hs.2.resolve_right (by linarith)
        exfalso
        rw [← hp₂s0, mul_zero] at hineq
        linarith [mul_pos hp₁s_pos hp₂t_pos]
      · rw [← ENNReal.ofReal_div_of_pos hp₂s_pos, ← ENNReal.ofReal_div_of_pos hp₂t_pos]
        exact ENNReal.ofReal_le_ofReal ((div_le_div_iff₀ hp₂s_pos hp₂t_pos).mpr hineq)

/-- Likelihood-ratio order implies usual stochastic order: if $p_2, p_1$ are nonnegative integrable
densities on $(J, \mu)$ defining probability laws $P_2, P_1$ and $P_2 \le_{\mathrm{lr}} P_1$, then
$P_2 \le_{\mathrm{st}} P_1$. -/
theorem stochasticLe_of_densityLikelihoodRatioLe {α : Type*} [TopologicalSpace α] [LinearOrder α]
    [ClosedIciTopology α] [MeasurableSpace α] [OpensMeasurableSpace α] {μ : Measure α}
    {J : Set α} (hJ : MeasurableSet J) {p₂ p₁ : α → ℝ} (hp₂_nn : ∀ t ∈ J, 0 ≤ p₂ t)
    (hp₁_nn : ∀ t ∈ J, 0 ≤ p₁ t) (hp₂_int : IntegrableOn p₂ J μ) (hp₁_int : IntegrableOn p₁ J μ)
    [IsProbabilityMeasure ((μ.restrict J).withDensity (fun t ↦ ENNReal.ofReal (p₂ t)))]
    [IsProbabilityMeasure ((μ.restrict J).withDensity (fun t ↦ ENNReal.ofReal (p₁ t)))]
    (hlr : DensityLikelihoodRatioLe J p₂ p₁) :
    StochasticLe J ((μ.restrict J).withDensity (fun t ↦ ENNReal.ofReal (p₂ t)))
      ((μ.restrict J).withDensity (fun t ↦ ENNReal.ofReal (p₁ t))) := by
  have hmul := (densityLikelihoodRatioLe_iff_mul_le (fun t ht ↦ ⟨hp₂_nn t ht, hp₁_nn t ht⟩)).mp hlr
  set P₂ := (μ.restrict J).withDensity (fun t ↦ ENNReal.ofReal (p₂ t))
  set P₁ := (μ.restrict J).withDensity (fun t ↦ ENNReal.ofReal (p₁ t))
  intro t _
  let A := Set.Iio t ∩ J
  let B := Set.Ici t ∩ J
  have hA : MeasurableSet A := measurableSet_Iio.inter hJ
  have hB : MeasurableSet B := measurableSet_Ici.inter hJ
  have hAB_disj : Disjoint A B :=
    disjoint_left.mpr fun x hxA hxB ↦ not_le_of_gt hxA.1 hxB.1
  have hAB_union : A ∪ B = J := by
    rw [← union_inter_distrib_right, Iio_union_Ici, univ_inter]
  have hcompl_zero : ∀ (p : α → ℝ),
      ((μ.restrict J).withDensity (fun x ↦ ENNReal.ofReal (p x))) Jᶜ = 0 := by
    intro p
    rw [withDensity_apply _ hJ.compl, Measure.restrict_restrict hJ.compl, compl_inter_self,
      Measure.restrict_empty, lintegral_zero_measure]
  have hmass : ∀ (p : α → ℝ), (∀ x ∈ J, 0 ≤ p x) → IntegrableOn p J μ →
      ∀ S ⊆ J, MeasurableSet S →
        ((μ.restrict J).withDensity (fun x ↦ ENNReal.ofReal (p x))).real S =
          ∫ x in S, p x ∂μ := by
    intro p hp hi S hSJ hS
    rw [Measure.real, withDensity_apply _ hS, Measure.restrict_restrict hS,
      inter_eq_left.mpr hSJ]
    have hnn : 0 ≤ᵐ[μ.restrict S] p := (ae_restrict_mem hS).mono fun x hx ↦ hp x (hSJ hx)
    rw [← ofReal_integral_eq_lintegral_ofReal (hi.mono_set hSJ) hnn,
      ENNReal.toReal_ofReal (setIntegral_nonneg hS fun x hx ↦ hp x (hSJ hx))]
  have hsum_one : ∀ (p : α → ℝ)
      [IsProbabilityMeasure ((μ.restrict J).withDensity (fun x ↦ ENNReal.ofReal (p x)))],
      ((μ.restrict J).withDensity (fun x ↦ ENNReal.ofReal (p x))).real A +
      ((μ.restrict J).withDensity (fun x ↦ ENNReal.ofReal (p x))).real B = 1 := by
    intro p _
    let P := (μ.restrict J).withDensity (fun x ↦ ENNReal.ofReal (p x))
    have hu := probReal_univ (μ := P)
    have hP_J : P.real J = 1 := by
      have hpart := measureReal_union (μ := P) disjoint_compl_right hJ.compl
      have hJc : P.real Jᶜ = 0 := by simp [Measure.real, P, hcompl_zero p]
      rw [union_compl_self, hu, hJc, add_zero] at hpart
      exact hpart.symm
    have hPJ : P.real J = P.real A + P.real B := by
      conv_lhs => rw [← hAB_union]
      exact measureReal_union hAB_disj hB
    exact hPJ.symm.trans hP_J
  have hA₂ : P₂.real A = ∫ x in A, p₂ x ∂μ := hmass p₂ hp₂_nn hp₂_int A inter_subset_right hA
  have hB₂ : P₂.real B = ∫ x in B, p₂ x ∂μ := hmass p₂ hp₂_nn hp₂_int B inter_subset_right hB
  have hA₁ : P₁.real A = ∫ x in A, p₁ x ∂μ := hmass p₁ hp₁_nn hp₁_int A inter_subset_right hA
  have hB₁ : P₁.real B = ∫ x in B, p₁ x ∂μ := hmass p₁ hp₁_nn hp₁_int B inter_subset_right hB
  have hI₂A : IntegrableOn p₂ A μ := hp₂_int.mono_set inter_subset_right
  have hI₂B : IntegrableOn p₂ B μ := hp₂_int.mono_set inter_subset_right
  have hI₁A : IntegrableOn p₁ A μ := hp₁_int.mono_set inter_subset_right
  have hI₁B : IntegrableOn p₁ B μ := hp₁_int.mono_set inter_subset_right
  have hineq : ∀ x ∈ A, (∫ y in B, p₂ y ∂μ) * p₁ x ≤ (∫ y in B, p₁ y ∂μ) * p₂ x := by
    intro x hx
    rw [← integral_mul_const, ← integral_mul_const]
    refine setIntegral_mono_on (hI₂B.mul_const _) (hI₁B.mul_const _) hB fun y hy ↦ ?_
    have hle := hmul x hx.2 y hy.2 (hx.1.le.trans hy.1)
    linarith
  have hint_AB : (∫ y in B, p₂ y ∂μ) * (∫ x in A, p₁ x ∂μ) ≤
      (∫ y in B, p₁ y ∂μ) * (∫ x in A, p₂ x ∂μ) := by
    rw [← integral_const_mul, ← integral_const_mul]
    exact setIntegral_mono_on (hI₁A.const_mul _) (hI₂A.const_mul _) hA hineq
  have hcross : P₂.real B * P₁.real A ≤ P₁.real B * P₂.real A := by
    simpa [hA₂, hB₂, hA₁, hB₁] using hint_AB
  have hsum₂ : P₂.real A + P₂.real B = 1 := hsum_one p₂
  have hsum₁ : P₁.real A + P₁.real B = 1 := hsum_one p₁
  have hle_real : P₂.real B ≤ P₁.real B := by
    have h1 : P₂.real B * (1 - P₁.real B) ≤ P₁.real B * (1 - P₂.real B) := by
      rw [show 1 - P₁.real B = P₁.real A by linarith, show 1 - P₂.real B = P₂.real A by linarith]
      exact hcross
    linarith
  rw [Measure.real, Measure.real] at hle_real
  exact (ENNReal.toReal_le_toReal (measure_ne_top P₂ _) (measure_ne_top P₁ _)).mp hle_real

/-- Weight-ratio order implies likelihood-ratio order on $J$ when the weight ratio
$\ell_{\theta_1, \theta_2}$ is nondecreasing. -/
theorem densityLikelihoodRatioLe_inducedLaw_of_monotoneOn_weightRatio {α : Type*} [LinearOrder α]
    [MeasurableSpace α] (μ : Measure α) {J : Set α} {w : ℝ → ℝ → α → ℝ} {l θ₁ θ₂ : ℝ}
    (hw₁ : ∀ t ∈ J, 0 ≤ w l θ₁ t) (hw₂ : ∀ t ∈ J, 0 ≤ w l θ₂ t)
    (hΦ₁ : 0 < weightIntegral μ J w l θ₁) (hΦ₂ : 0 < weightIntegral μ J w l θ₂)
    (hw_pos : ∀ t ∈ J, 0 < w l θ₂ t) (hl : MonotoneOn (weightRatio w l θ₁ θ₂) J) :
    DensityLikelihoodRatioLe J (fun t ↦ w l θ₂ t / weightIntegral μ J w l θ₂)
      (fun t ↦ w l θ₁ t / weightIntegral μ J w l θ₁) := by
  rw [densityLikelihoodRatioLe_iff_mul_le]
  · intro s hs t ht hst
    have hrat := hl hs ht hst
    simp only [weightRatio_apply] at hrat
    have hmul : w l θ₁ s * w l θ₂ t ≤ w l θ₁ t * w l θ₂ s :=
      (div_le_div_iff₀ (hw_pos s hs) (hw_pos t ht)).mp hrat
    calc
      (w l θ₁ s / weightIntegral μ J w l θ₁) * (w l θ₂ t / weightIntegral μ J w l θ₂)
          = (w l θ₁ s * w l θ₂ t) / (weightIntegral μ J w l θ₁ * weightIntegral μ J w l θ₂) := by
        ring
      _ ≤ (w l θ₁ t * w l θ₂ s) / (weightIntegral μ J w l θ₁ * weightIntegral μ J w l θ₂) :=
        div_le_div_of_nonneg_right hmul (mul_pos hΦ₁ hΦ₂).le
      _ = (w l θ₁ t / weightIntegral μ J w l θ₁) * (w l θ₂ s / weightIntegral μ J w l θ₂) := by
        ring
  · intro t ht
    exact ⟨div_nonneg (hw₂ t ht) hΦ₂.le, div_nonneg (hw₁ t ht) hΦ₁.le⟩

/-- If the weight ratio $\ell_{\theta_1, \theta_2}$ is nondecreasing on $J$, then
$P_{\theta_2} \le_{\mathrm{st}} P_{\theta_1}$ on $J$. -/
theorem stochasticLe_inducedLaw_of_monotoneOn_weightRatio {α : Type*} [TopologicalSpace α]
    [LinearOrder α] [ClosedIciTopology α] [MeasurableSpace α] [OpensMeasurableSpace α]
    {μ : Measure α} {J : Set α} (hJ : MeasurableSet J) {w : ℝ → ℝ → α → ℝ} {l θ₁ θ₂ : ℝ}
    (hint₁ : IntegrableOn (w l θ₁) J μ) (hint₂ : IntegrableOn (w l θ₂) J μ)
    (hΦ₁ : 0 < weightIntegral μ J w l θ₁) (hΦ₂ : 0 < weightIntegral μ J w l θ₂)
    (hw₁ : ∀ t ∈ J, 0 ≤ w l θ₁ t) (hw₂ : ∀ t ∈ J, 0 < w l θ₂ t)
    (hl : MonotoneOn (weightRatio w l θ₁ θ₂) J) :
    StochasticLe J (inducedLaw μ J w l θ₂) (inducedLaw μ J w l θ₁) := by
  have : IsProbabilityMeasure
      ((μ.restrict J).withDensity
        (fun t ↦ ENNReal.ofReal (w l θ₁ t / weightIntegral μ J w l θ₁))) :=
    isProbabilityMeasure_inducedLaw hJ hint₁ hΦ₁ hw₁
  have : IsProbabilityMeasure
      ((μ.restrict J).withDensity
        (fun t ↦ ENNReal.ofReal (w l θ₂ t / weightIntegral μ J w l θ₂))) :=
    isProbabilityMeasure_inducedLaw hJ hint₂ hΦ₂ (fun t ht ↦ (hw₂ t ht).le)
  have hlr := densityLikelihoodRatioLe_inducedLaw_of_monotoneOn_weightRatio μ hw₁
    (fun t ht ↦ (hw₂ t ht).le) hΦ₁ hΦ₂ hw₂ hl
  exact stochasticLe_of_densityLikelihoodRatioLe hJ
    (fun t ht ↦ div_nonneg (hw₂ t ht).le hΦ₂.le) (fun t ht ↦ div_nonneg (hw₁ t ht) hΦ₁.le)
    (hint₂.div_const _) (hint₁.div_const _) hlr

/-- Dual of `stochasticLe_inducedLaw_of_monotoneOn_weightRatio`: if $\ell_{\theta_1, \theta_2}$
is nonincreasing on $J$, then $P_{\theta_1} \le_{\mathrm{st}} P_{\theta_2}$ on $J$. -/
theorem stochasticLe_inducedLaw_of_antitoneOn_weightRatio {α : Type*} [TopologicalSpace α]
    [LinearOrder α] [ClosedIciTopology α] [MeasurableSpace α] [OpensMeasurableSpace α]
    {μ : Measure α} {J : Set α} (hJ : MeasurableSet J) {w : ℝ → ℝ → α → ℝ} {l θ₁ θ₂ : ℝ}
    (hint₁ : IntegrableOn (w l θ₁) J μ) (hint₂ : IntegrableOn (w l θ₂) J μ)
    (hΦ₁ : 0 < weightIntegral μ J w l θ₁) (hΦ₂ : 0 < weightIntegral μ J w l θ₂)
    (hw₁ : ∀ t ∈ J, 0 < w l θ₁ t) (hw₂ : ∀ t ∈ J, 0 < w l θ₂ t)
    (hl : AntitoneOn (weightRatio w l θ₁ θ₂) J) :
    StochasticLe J (inducedLaw μ J w l θ₁) (inducedLaw μ J w l θ₂) := by
  have hl' : MonotoneOn (weightRatio w l θ₂ θ₁) J := by
    intro s hs t ht hst
    simp only [weightRatio_apply]
    rw [← inv_div (w l θ₁ s) (w l θ₂ s), ← inv_div (w l θ₁ t) (w l θ₂ t)]
    exact inv_anti₀ (div_pos (hw₁ t ht) (hw₂ t ht)) (hl hs ht hst)
  exact stochasticLe_inducedLaw_of_monotoneOn_weightRatio hJ hint₂ hint₁ hΦ₂ hΦ₁
    (fun t ht ↦ (hw₂ t ht).le) hw₁ hl'

/-- Random-variable (`HasLaw`) expectation corollary of weight-ratio monotonicity. -/
theorem integral_comp_le_of_monotoneOn_weightRatio {α Ω₁ Ω₂ : Type*} [TopologicalSpace α]
    [LinearOrder α] [OrderTopology α] [SecondCountableTopology α] [MeasurableSpace α]
    [BorelSpace α] [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {ℙ₁ : Measure Ω₁} {ℙ₂ : Measure Ω₂}
    {X₁ : Ω₁ → α} {X₂ : Ω₂ → α} {μ : Measure α} {J : Set α} (hJ : MeasurableSet J)
    {w : ℝ → ℝ → α → ℝ} {l θ₁ θ₂ : ℝ}
    (hint₁ : IntegrableOn (w l θ₁) J μ) (hint₂ : IntegrableOn (w l θ₂) J μ)
    (hΦ₁ : 0 < weightIntegral μ J w l θ₁) (hΦ₂ : 0 < weightIntegral μ J w l θ₂)
    (hw₁ : ∀ t ∈ J, 0 ≤ w l θ₁ t) (hw₂ : ∀ t ∈ J, 0 < w l θ₂ t)
    (hX₂ : HasLaw X₂ (inducedLaw μ J w l θ₂) ℙ₂)
    (hX₁ : HasLaw X₁ (inducedLaw μ J w l θ₁) ℙ₁)
    (hl : MonotoneOn (weightRatio w l θ₁ θ₂) J) {h : α → ℝ} (hh : MonotoneOn h J)
    (hInt₂ : Integrable h (inducedLaw μ J w l θ₂))
    (hInt₁ : Integrable h (inducedLaw μ J w l θ₁)) :
    ∫ a, h (X₂ a) ∂ℙ₂ ≤ ∫ a, h (X₁ a) ∂ℙ₁ := by
  have : IsProbabilityMeasure (inducedLaw μ J w l θ₁) :=
    isProbabilityMeasure_inducedLaw hJ hint₁ hΦ₁ hw₁
  have : IsProbabilityMeasure (inducedLaw μ J w l θ₂) :=
    isProbabilityMeasure_inducedLaw hJ hint₂ hΦ₂ (fun t ht ↦ (hw₂ t ht).le)
  have hst := stochasticLe_inducedLaw_of_monotoneOn_weightRatio hJ hint₁ hint₂ hΦ₁ hΦ₂ hw₁ hw₂ hl
  exact integral_comp_le_of_stochasticLe hJ (inducedLaw_compl_eq_zero hJ w l θ₂)
    (inducedLaw_compl_eq_zero hJ w l θ₁) hX₂ hX₁ hst hh hInt₂ hInt₁

/-! ### 2. Regularity Conditions and Differentiation Under the Integral -/

/-- Dominated $C^1$ parameter regularity condition for differentiation under the set integral
$\int_J u(r, t)\,\mathrm{d}\mu(t)$ over $r \in \Lambda$. -/
structure HasDerivDomination {α : Type*} [MeasurableSpace α] (μ : Measure α) (J : Set α)
    (Λ : Set ℝ) (u : ℝ → α → ℝ) : Prop where
  contDiffOn : ∀ t ∈ J, ContDiffOn ℝ 1 (fun r ↦ u r t) Λ
  integrableOn : ∀ r ∈ Λ, IntegrableOn (u r) J μ
  exists_majorant : ∀ a b : ℝ, a ≤ b → Set.Icc a b ⊆ Λ →
    ∃ m : α → ℝ, IntegrableOn m J μ ∧
      ∀ᵐ t ∂(μ.restrict J), ∀ r ∈ Set.Icc a b, |deriv (fun s ↦ u s t) r| ≤ m t

/-- First-order parameter regularity of a positive weight family $v(r, t) > 0$:
$r \mapsto \log v(r, t)$ is $C^1$ on $\Lambda$, $v(r, \cdot)$ is $\mu$-integrable on $J$, and
$\partial_r v$ admits an $L^1(J, \mu)$ majorant on every compact subinterval $[a, b] \subseteq
\Lambda$. -/
structure HasParamRegularity {α : Type*} [MeasurableSpace α] (μ : Measure α) (J : Set α)
    (Λ : Set ℝ) (v : ℝ → α → ℝ) : Prop where
  pos : ∀ r ∈ Λ, ∀ t ∈ J, 0 < v r t
  contDiffOn_log : ∀ t ∈ J, ContDiffOn ℝ 1 (fun r ↦ Real.log (v r t)) Λ
  integrableOn : ∀ r ∈ Λ, IntegrableOn (v r) J μ
  exists_majorant : ∀ a b : ℝ, a ≤ b → Set.Icc a b ⊆ Λ →
    ∃ m : α → ℝ, IntegrableOn m J μ ∧
      ∀ᵐ t ∂(μ.restrict J), ∀ r ∈ Set.Icc a b, |deriv (fun s ↦ v s t) r| ≤ m t

/-- Pointwise equivalence between uniform majorization by $m(t)$ on $[a, b]$ and majorization of
$\sup_{r \in [a, b]} |\partial_r v(r, t)|$ on an open domain $\Lambda$. -/
theorem hasParamRegularity_majorant_iff_sSup {α : Type*}
    {J : Set α} {Λ : Set ℝ} {v : ℝ → α → ℝ} (hΛ : IsOpen Λ)
    (hpos : ∀ r ∈ Λ, ∀ t ∈ J, 0 < v r t)
    (hlog : ∀ t ∈ J, ContDiffOn ℝ 1 (fun r ↦ Real.log (v r t)) Λ)
    {a b : ℝ} (hab : a ≤ b) (hsub : Set.Icc a b ⊆ Λ) {m : α → ℝ} :
    (∀ t ∈ J, ∀ r ∈ Set.Icc a b, |deriv (fun s ↦ v s t) r| ≤ m t) ↔
      ∀ t ∈ J, sSup ((fun r ↦ |deriv (fun s ↦ v s t) r|) '' Set.Icc a b) ≤ m t := by
  constructor
  · intro h t ht
    have hne : ((fun r ↦ |deriv (fun s ↦ v s t) r|) '' Set.Icc a b).Nonempty :=
      ⟨|deriv (fun s ↦ v s t) a|, a, Set.left_mem_Icc.mpr hab, rfl⟩
    exact csSup_le hne fun y ⟨r, hr, hy⟩ ↦ hy ▸ h t ht r hr
  · intro h t ht r hr
    have hcd_v : ContDiffOn ℝ 1 (fun s ↦ v s t) Λ := by
      have heq : EqOn (fun s ↦ v s t) (fun s ↦ Real.exp (Real.log (v s t))) Λ :=
        fun s hs ↦ (Real.exp_log (hpos s hs t ht)).symm
      exact (hlog t ht).exp.congr heq
    have hcont_deriv : ContinuousOn (fun s ↦ |deriv (fun r ↦ v r t) s|) (Set.Icc a b) := by
      have hfderiv : ContinuousOn (fun s ↦ fderivWithin ℝ (fun r ↦ v r t) Λ s 1) Λ :=
        (hcd_v.continuousOn_fderivWithin hΛ.uniqueDiffOn le_rfl).clm_apply continuousOn_const
      have hcongr : EqOn (deriv (fun r ↦ v r t))
          (fun s ↦ fderivWithin ℝ (fun r ↦ v r t) Λ s 1) Λ := fun s hs ↦ by
        change deriv (fun r ↦ v r t) s = fderivWithin ℝ (fun r ↦ v r t) Λ s 1
        rw [fderivWithin_of_isOpen hΛ hs, fderiv_apply_one_eq_deriv]
      exact (hfderiv.congr hcongr).abs.mono hsub
    have hbdd : BddAbove ((fun s ↦ |deriv (fun r ↦ v r t) s|) '' Set.Icc a b) :=
      (isCompact_Icc.image_of_continuousOn hcont_deriv).bddAbove
    exact (le_csSup hbdd (mem_image_of_mem _ hr)).trans (h t ht)

/-- On an open parameter domain $\Lambda$, `HasParamRegularity` implies `HasDerivDomination`
since $v(r, t) = \exp(\log v(r, t))$ is $C^1$ in $r$. -/
theorem HasParamRegularity.hasDerivDomination {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {J : Set α} {Λ : Set ℝ} {v : ℝ → α → ℝ} (hv : HasParamRegularity μ J Λ v) :
    HasDerivDomination μ J Λ v where
  contDiffOn t ht := by
    have heq : EqOn (fun r ↦ v r t) (fun r ↦ Real.exp (Real.log (v r t))) Λ :=
      fun r hr ↦ (Real.exp_log (hv.pos r hr t ht)).symm
    exact (hv.contDiffOn_log t ht).exp.congr heq
  integrableOn := hv.integrableOn
  exists_majorant := hv.exists_majorant

/-- Dominated differentiation under the set integral $\partial_\lambda \int_J u(\lambda, t)\,
\mathrm{d}\mu(t) = \int_J \partial_\lambda u(\lambda, t)\,\mathrm{d}\mu(t)$ on an open set
$\Lambda \subseteq \mathbb{R}$. -/
theorem HasDerivDomination.hasDerivAt_setIntegral {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {J : Set α} (hJ : MeasurableSet J) {Λ : Set ℝ} (hΛ : IsOpen Λ)
    {u : ℝ → α → ℝ} (hu : HasDerivDomination μ J Λ u) {l : ℝ} (hl : l ∈ Λ) :
    IntegrableOn (fun t ↦ deriv (fun s ↦ u s t) l) J μ ∧
      HasDerivAt (fun r ↦ ∫ t in J, u r t ∂μ)
        (∫ t in J, deriv (fun s ↦ u s t) l ∂μ) l := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hΛ l hl
  let δ := ε / 2
  have hδ : 0 < δ := half_pos hε
  have hIcc_sub : Set.Icc (l - δ) (l + δ) ⊆ Λ := fun r hr ↦ by
    refine hball ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have h1 : l - δ ≤ r := hr.1
    have h2 : r ≤ l + δ := hr.2
    have h3 : δ < ε := half_lt_self hε
    constructor <;> linarith
  have hball_sub : Metric.ball l δ ⊆ Set.Icc (l - δ) (l + δ) := fun r hr ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hr
    exact ⟨by linarith, by linarith⟩
  obtain ⟨m, hm_int, hm_bound⟩ := hu.exists_majorant (l - δ) (l + δ) (by linarith) hIcc_sub
  have hmeas_F : ∀ᶠ r in 𝓝 l, AEStronglyMeasurable (u r) (μ.restrict J) :=
    eventually_of_mem (hΛ.mem_nhds hl) fun r hr ↦ (hu.integrableOn r hr).aestronglyMeasurable
  have hdiff_all : ∀ t ∈ J, ∀ r ∈ Metric.ball l δ,
      HasDerivAt (fun s ↦ u s t) (deriv (fun s ↦ u s t) r) r := by
    intro t ht r hr
    have hrΛ : r ∈ Λ := hIcc_sub (hball_sub hr)
    exact ((hu.contDiffOn t ht).differentiableOn one_ne_zero r hrΛ).differentiableAt
      (hΛ.mem_nhds hrΛ) |>.hasDerivAt
  have hF'_meas : AEStronglyMeasurable (fun t ↦ deriv (fun s ↦ u s t) l) (μ.restrict J) := by
    let g : ℕ → α → ℝ := fun n t ↦
      ((n : ℝ) + 1) * (u (l + 1 / ((n : ℝ) + 1)) t - u l t)
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    have hg_meas : ∀ k ≥ N, AEStronglyMeasurable (g k) (μ.restrict J) := by
      intro k hk
      have hk_dist : l + 1 / ((k : ℝ) + 1) ∈ Λ := by
        refine hball ?_
        have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (one_div_pos.mpr hk_pos)]
        have hkN : (N : ℝ) + 1 ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hk 1
        exact (one_div_le_one_div_of_le (by positivity) hkN).trans_lt hN
      exact ((hu.integrableOn _ hk_dist).aestronglyMeasurable.sub
        (hu.integrableOn l hl).aestronglyMeasurable).const_mul _
    have hshift : ∀ k : ℕ, AEStronglyMeasurable (g (k + N)) (μ.restrict J) :=
      fun k ↦ hg_meas (k + N) (Nat.le_add_left N k)
    have htend : ∀ᵐ t ∂(μ.restrict J),
        Tendsto (fun k ↦ g (k + N) t) atTop (𝓝 (deriv (fun s ↦ u s t) l)) := by
      filter_upwards [ae_restrict_mem hJ] with t ht
      have hderiv := hdiff_all t ht l (Metric.mem_ball_self hδ)
      have hslope := hderiv.tendsto_slope_zero_right
      have hseq : Tendsto (fun k : ℕ ↦ (1 : ℝ) / (((k + N : ℕ) : ℝ) + 1)) atTop (𝓝[>] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Eventually.of_forall fun k ↦ Set.mem_Ioi.mpr (by positivity)⟩
        have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
        have hadd := (hnat.comp (tendsto_add_atTop_nat N)).atTop_add
          (tendsto_const_nhds (x := (1 : ℝ)))
        exact (tendsto_inv_atTop_zero.comp hadd).congr fun k ↦ by simp [one_div]
      have hcomp := hslope.comp hseq
      refine hcomp.congr fun k ↦ ?_
      change (((1 : ℝ) / (((k + N : ℕ) : ℝ) + 1))⁻¹ •
        (u (l + (1 : ℝ) / (((k + N : ℕ) : ℝ) + 1)) t - u l t)) = g (k + N) t
      simp only [smul_eq_mul, g, Nat.cast_add, one_div, inv_inv]
    exact aestronglyMeasurable_of_tendsto_ae atTop hshift htend
  have hbound_ae : ∀ᵐ t ∂(μ.restrict J), ∀ r ∈ Metric.ball l δ,
      ‖deriv (fun s ↦ u s t) r‖ ≤ m t := by
    filter_upwards [hm_bound] with t ht r hr
    exact ht r (hball_sub hr)
  have hdiff_ae : ∀ᵐ t ∂(μ.restrict J), ∀ r ∈ Metric.ball l δ,
      HasDerivAt (fun s ↦ u s t) (deriv (fun s ↦ u s t) r) r :=
    (ae_restrict_mem hJ).mono fun t ht r hr ↦ hdiff_all t ht r hr
  exact hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds l hδ)
    hmeas_F (hu.integrableOn l hl) hF'_meas hbound_ae hm_int hdiff_ae

/-- Corollary of `HasDerivDomination.hasDerivAt_setIntegral` for `HasParamRegularity`. -/
theorem HasParamRegularity.hasDerivAt_weightIntegral {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {J : Set α} (hJ : MeasurableSet J) {Λ : Set ℝ} (hΛ : IsOpen Λ)
    {v : ℝ → α → ℝ} (hv : HasParamRegularity μ J Λ v) {l : ℝ} (hl : l ∈ Λ) :
    IntegrableOn (fun t ↦ deriv (fun s ↦ v s t) l) J μ ∧
      HasDerivAt (oneParamIntegral μ J v)
        (∫ t in J, deriv (fun s ↦ v s t) l ∂μ) l :=
  hv.hasDerivDomination.hasDerivAt_setIntegral hJ hΛ hl

/-- Two-parameter mixed regularity of a positive weight family $w_{\lambda, \theta}(t) > 0$:
positivity on $\Lambda \times \Theta \times J$, first-order parameter regularity in $\lambda$ (for
each $\theta \in \Theta$) and in $\theta$ (for each $\lambda \in \Lambda$), joint $C^2$ regularity
of $(\lambda, \theta) \mapsto \log w_{\lambda, \theta}(t)$ on $\Lambda \times \Theta$, and
compact-rectangle $L^1(J, \mu)$ domination of the mixed second partial $\partial_\lambda
\partial_\theta w_{\lambda, \theta}(t)$. -/
structure HasMixedRegularity {α : Type*} [MeasurableSpace α] (μ : Measure α) (J : Set α)
    (Λ Θ : Set ℝ) (w : ℝ → ℝ → α → ℝ) : Prop where
  pos : ∀ l ∈ Λ, ∀ θ ∈ Θ, ∀ t ∈ J, 0 < w l θ t
  regularity_lambda : ∀ θ ∈ Θ, HasParamRegularity μ J Λ (fun l t ↦ w l θ t)
  regularity_theta : ∀ l ∈ Λ, HasParamRegularity μ J Θ (fun θ t ↦ w l θ t)
  contDiffOn_log : ∀ t ∈ J, ContDiffOn ℝ 2 (Function.uncurry fun l θ ↦ Real.log (w l θ t))
    (Λ ×ˢ Θ)
  exists_mixed_majorant : ∀ a₁ b₁ a₂ b₂ : ℝ, a₁ ≤ b₁ → a₂ ≤ b₂ →
    Set.Icc a₁ b₁ ⊆ Λ → Set.Icc a₂ b₂ ⊆ Θ →
      ∃ m : α → ℝ, IntegrableOn m J μ ∧
        ∀ᵐ t ∂(μ.restrict J), ∀ l ∈ Set.Icc a₁ b₁, ∀ θ ∈ Set.Icc a₂ b₂,
          |deriv (fun r₁ ↦ deriv (fun r₂ ↦ w r₁ r₂ t) θ) l| ≤ m t

/-- Joint $C^2$ regularity of $(\lambda, \theta) \mapsto w_{\lambda, \theta}(t)$ on
$\Lambda \times \Theta$ under `HasMixedRegularity`. -/
theorem HasMixedRegularity.contDiffOn_weight {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {J : Set α} {Λ Θ : Set ℝ} {w : ℝ → ℝ → α → ℝ} (hw : HasMixedRegularity μ J Λ Θ w)
    {t : α} (ht : t ∈ J) :
    ContDiffOn ℝ 2 (Function.uncurry fun l θ ↦ w l θ t) (Λ ×ˢ Θ) := by
  have heq : EqOn (Function.uncurry fun l θ ↦ w l θ t)
      (fun p : ℝ × ℝ ↦ Real.exp (Real.log (w p.1 p.2 t))) (Λ ×ˢ Θ) :=
    fun p hp ↦ (Real.exp_log (hw.pos p.1 hp.1 p.2 hp.2 t ht)).symm
  exact (hw.contDiffOn_log t ht).exp.congr heq

/-- Helper extracting mixed second partial derivative symmetry from `ContDiffOn ℝ 2` on an open
product $U \times V \subseteq \mathbb{R} \times \mathbb{R}$. -/
private theorem deriv_deriv_comm_of_contDiffOn {f : ℝ × ℝ → ℝ} {U V : Set ℝ} (hU : IsOpen U)
    (hV : IsOpen V) (hf : ContDiffOn ℝ 2 f (U ×ˢ V)) {x y : ℝ} (hx : x ∈ U) (hy : y ∈ V) :
    deriv (fun r₁ ↦ deriv (fun r₂ ↦ f (r₁, r₂)) y) x =
      deriv (fun r₂ ↦ deriv (fun r₁ ↦ f (r₁, r₂)) x) y := by
  have hopen : IsOpen (U ×ˢ V) := hU.prod hV
  have hcd_at : ContDiffAt ℝ 2 f (x, y) := hf.contDiffAt (hopen.mem_nhds ⟨hx, hy⟩)
  have hsymm := (hcd_at.isSymmSndFDerivAt (by simp)).eq (1, 0) (0, 1)
  have hdiff_at : ∀ᶠ p in 𝓝 (x, y), DifferentiableAt ℝ f p := by
    filter_upwards [hopen.mem_nhds ⟨hx, hy⟩] with p hp
    exact (hf.contDiffAt (hopen.mem_nhds hp)).differentiableAt two_ne_zero
  let inl : ℝ →L[ℝ] ℝ × ℝ := ContinuousLinearMap.inl ℝ ℝ ℝ
  let inr : ℝ →L[ℝ] ℝ × ℝ := ContinuousLinearMap.inr ℝ ℝ ℝ
  have hf_snd : ∀ᶠ r₁ in 𝓝 x,
      deriv (fun r₂ ↦ f (r₁, r₂)) y = fderiv ℝ f (r₁, y) (0, 1) := by
    have htend : Tendsto (fun r₁ : ℝ ↦ (r₁, y)) (𝓝 x) (𝓝 (x, y)) :=
      (continuous_id.prodMk continuous_const).continuousAt
    filter_upwards [htend hdiff_at] with r₁ hr₁
    have hcomp : HasFDerivAt (fun r₂ ↦ f (r₁, r₂)) ((fderiv ℝ f (r₁, y)).comp inr) y :=
      hr₁.hasFDerivAt.comp y (hasFDerivAt_prodMk_right r₁ y)
    rw [← fderiv_apply_one_eq_deriv, hcomp.fderiv]
    simp [inr]
  have hf_fst : ∀ᶠ r₂ in 𝓝 y,
      deriv (fun r₁ ↦ f (r₁, r₂)) x = fderiv ℝ f (x, r₂) (1, 0) := by
    have htend : Tendsto (fun r₂ : ℝ ↦ (x, r₂)) (𝓝 y) (𝓝 (x, y)) :=
      (continuous_const.prodMk continuous_id).continuousAt
    filter_upwards [htend hdiff_at] with r₂ hr₂
    have hcomp : HasFDerivAt (fun r₁ ↦ f (r₁, r₂)) ((fderiv ℝ f (x, r₂)).comp inl) x :=
      hr₂.hasFDerivAt.comp x (hasFDerivAt_prodMk_left x r₂)
    rw [← fderiv_apply_one_eq_deriv, hcomp.fderiv]
    simp [inl]
  have hf'diff : DifferentiableAt ℝ (fderiv ℝ f) (x, y) :=
    (hcd_at.fderiv_right (le_refl 2)).differentiableAt one_ne_zero
  have hleft_eq : deriv (fun r₁ ↦ deriv (fun r₂ ↦ f (r₁, r₂)) y) x =
      fderiv ℝ (fderiv ℝ f) (x, y) (1, 0) (0, 1) := by
    rw [Filter.EventuallyEq.deriv_eq hf_snd]
    have hcomp_fderiv : HasFDerivAt (fun r₁ ↦ fderiv ℝ f (r₁, y))
        ((fderiv ℝ (fderiv ℝ f) (x, y)).comp inl) x :=
      hf'diff.hasFDerivAt.comp x (hasFDerivAt_prodMk_left x y)
    have heval : HasDerivAt (fun r₁ ↦ fderiv ℝ f (r₁, y) (0, 1))
        (((ContinuousLinearMap.apply ℝ ℝ (0, 1)).comp
          ((fderiv ℝ (fderiv ℝ f) (x, y)).comp inl)) 1) x := by
      simpa only [Function.comp_def, ContinuousLinearMap.apply_apply] using
        ((ContinuousLinearMap.apply ℝ ℝ (0, 1)).hasFDerivAt.comp x hcomp_fderiv).hasDerivAt
    rw [heval.deriv]
    simp [inl]
  have hright_eq : deriv (fun r₂ ↦ deriv (fun r₁ ↦ f (r₁, r₂)) x) y =
      fderiv ℝ (fderiv ℝ f) (x, y) (0, 1) (1, 0) := by
    rw [Filter.EventuallyEq.deriv_eq hf_fst]
    have hcomp_fderiv : HasFDerivAt (fun r₂ ↦ fderiv ℝ f (x, r₂))
        ((fderiv ℝ (fderiv ℝ f) (x, y)).comp inr) y :=
      hf'diff.hasFDerivAt.comp y (hasFDerivAt_prodMk_right x y)
    have heval : HasDerivAt (fun r₂ ↦ fderiv ℝ f (x, r₂) (1, 0))
        (((ContinuousLinearMap.apply ℝ ℝ (1, 0)).comp
          ((fderiv ℝ (fderiv ℝ f) (x, y)).comp inr)) 1) y := by
      simpa only [Function.comp_def, ContinuousLinearMap.apply_apply] using
        ((ContinuousLinearMap.apply ℝ ℝ (1, 0)).hasFDerivAt.comp y hcomp_fderiv).hasDerivAt
    rw [heval.deriv]
    simp [inr]
  rw [hleft_eq, hright_eq, hsymm]

/-- Clairaut symmetry of mixed second partial derivatives of $\log w_{\lambda, \theta}(t)$ on
open parameter domains $\Lambda, \Theta \subseteq \mathbb{R}$. -/
theorem HasMixedRegularity.deriv_theta_lambda_log_comm {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {J : Set α} {Λ Θ : Set ℝ} (hΛ : IsOpen Λ) (hΘ : IsOpen Θ)
    {w : ℝ → ℝ → α → ℝ} (hw : HasMixedRegularity μ J Λ Θ w) {l θ : ℝ} (hl : l ∈ Λ) (hθ : θ ∈ Θ)
    {t : α} (ht : t ∈ J) :
    deriv (fun r₁ ↦ thetaKernel w r₁ θ t) l = deriv (fun r₂ ↦ lambdaKernel w l r₂ t) θ :=
  deriv_deriv_comm_of_contDiffOn hΛ hΘ (hw.contDiffOn_log t ht) hl hθ

/-- Clairaut symmetry of mixed second partial derivatives of $w_{\lambda, \theta}(t)$ on open
parameter domains $\Lambda, \Theta \subseteq \mathbb{R}$. -/
theorem HasMixedRegularity.deriv_deriv_weight_comm {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {J : Set α} {Λ Θ : Set ℝ} (hΛ : IsOpen Λ) (hΘ : IsOpen Θ)
    {w : ℝ → ℝ → α → ℝ} (hw : HasMixedRegularity μ J Λ Θ w) {l θ : ℝ} (hl : l ∈ Λ) (hθ : θ ∈ Θ)
    {t : α} (ht : t ∈ J) :
    deriv (fun r₁ ↦ deriv (fun r₂ ↦ w r₁ r₂ t) θ) l =
      deriv (fun r₂ ↦ deriv (fun r₁ ↦ w r₁ r₂ t) l) θ :=
  deriv_deriv_comm_of_contDiffOn hΛ hΘ (hw.contDiffOn_weight ht) hl hθ

/-! ### 3. Chebyshev Integral Inequality -/

/-- Symmetrized product-measure identity for covariance: for any probability measure $P$ and
functions $f, g$ with $f, g, f g \in L^1(P)$,
$2\,\mathrm{Cov}_P(f, g) = \int (f(x) - f(y))(g(x) - g(y))\,\mathrm{d}(P \otimes P)(x, y)$. -/
theorem two_mul_covariance_eq_integral_prod {α : Type*} [MeasurableSpace α] (P : Measure α)
    [IsProbabilityMeasure P] {f g : α → ℝ} (hf : Integrable f P) (hg : Integrable g P)
    (hfg : Integrable (fun x ↦ f x * g x) P) :
    2 * cov[f, g; P] = ∫ z : α × α, (f z.1 - f z.2) * (g z.1 - g z.2) ∂(P.prod P) := by
  have hcov : cov[f, g; P] = ∫ x, f x * g x ∂P - (∫ x, f x ∂P) * (∫ x, g x ∂P) := by
    rw [covariance]
    have hid : (fun x ↦ (f x - ∫ y, f y ∂P) * (g x - ∫ y, g y ∂P)) =
        fun x ↦ f x * g x - (∫ y, g y ∂P) * f x - (∫ y, f y ∂P) * g x +
          (∫ y, f y ∂P) * (∫ y, g y ∂P) := by
      ext x
      ring
    simp_rw [hid]
    rw [integral_add, integral_sub, integral_sub, integral_const_mul, integral_const_mul,
      integral_const, probReal_univ, one_smul]
    · ring
    · exact hfg
    · exact hf.const_mul _
    · exact hfg.sub (hf.const_mul _)
    · exact hg.const_mul _
    · exact (hfg.sub (hf.const_mul _)).sub (hg.const_mul _)
    · exact integrable_const _
  have hint1 : Integrable (fun z : α × α ↦ f z.1 * g z.1) (P.prod P) := hfg.comp_fst P
  have hint2 : Integrable (fun z : α × α ↦ f z.1 * g z.2) (P.prod P) := hf.mul_prod hg
  have hint3 : Integrable (fun z : α × α ↦ f z.2 * g z.1) (P.prod P) :=
    (hg.mul_prod hf).congr (ae_of_all _ fun z ↦ mul_comm (g z.1) (f z.2))
  have hint4 : Integrable (fun z : α × α ↦ f z.2 * g z.2) (P.prod P) := hfg.comp_snd P
  have heq : (fun z : α × α ↦ (f z.1 - f z.2) * (g z.1 - g z.2)) =
      fun z ↦ f z.1 * g z.1 - f z.1 * g z.2 - f z.2 * g z.1 + f z.2 * g z.2 := by
    ext z
    ring
  rw [heq, integral_add, integral_sub, integral_sub]
  · have hi1 : ∫ z : α × α, f z.1 * g z.1 ∂(P.prod P) = ∫ x, f x * g x ∂P := by
      have hm := (measurePreserving_fst (μ := P) (ν := P)).map_eq
      have ha : AEStronglyMeasurable (fun x ↦ f x * g x) (Measure.map Prod.fst (P.prod P)) := by
        rw [hm]
        exact hfg.aestronglyMeasurable
      rw [← integral_map measurable_fst.aemeasurable ha, hm]
    have hi4 : ∫ z : α × α, f z.2 * g z.2 ∂(P.prod P) = ∫ x, f x * g x ∂P := by
      have hm := (measurePreserving_snd (μ := P) (ν := P)).map_eq
      have ha : AEStronglyMeasurable (fun x ↦ f x * g x) (Measure.map Prod.snd (P.prod P)) := by
        rw [hm]
        exact hfg.aestronglyMeasurable
      rw [← integral_map measurable_snd.aemeasurable ha, hm]
    have hi2 : ∫ z : α × α, f z.1 * g z.2 ∂(P.prod P) = (∫ x, f x ∂P) * (∫ x, g x ∂P) :=
      integral_prod_mul f g
    have hi3 : ∫ z : α × α, f z.2 * g z.1 ∂(P.prod P) = (∫ x, f x ∂P) * (∫ x, g x ∂P) := by
      have : (fun z : α × α ↦ f z.2 * g z.1) = fun z ↦ g z.1 * f z.2 := by
        ext z
        ring
      rw [this, integral_prod_mul g f, mul_comm]
    rw [hi1, hi2, hi3, hi4, hcov]
    ring
  · exact hint1
  · exact hint2
  · exact hint1.sub hint2
  · exact hint3
  · exact (hint1.sub hint2).sub hint3
  · exact hint4

/-- Chebyshev integral inequality when both functions are monotone on $J$. -/
theorem covariance_nonneg_of_monotoneOn {α : Type*} [LinearOrder α] [MeasurableSpace α]
    {P : Measure α} [IsProbabilityMeasure P] {J : Set α} (hP : P Jᶜ = 0) {f g : α → ℝ}
    (hf_int : Integrable f P) (hg_int : Integrable g P)
    (hfg_int : Integrable (fun x ↦ f x * g x) P) (hf : MonotoneOn f J) (hg : MonotoneOn g J) :
    0 ≤ cov[f, g; P] := by
  have h2 := two_mul_covariance_eq_integral_prod P hf_int hg_int hfg_int
  have hP2 : (P.prod P) (J ×ˢ J)ᶜ = 0 := by
    have hsub : (J ×ˢ J)ᶜ = (Jᶜ ×ˢ univ) ∪ (univ ×ˢ Jᶜ) := by
      ext ⟨x, y⟩
      simp only [mem_compl_iff, mem_prod, not_and, mem_union, mem_univ, and_true, true_and]
      tauto
    rw [hsub]
    refine measure_union_null ?_ ?_
    · rw [Measure.prod_prod, hP, zero_mul]
    · rw [Measure.prod_prod, hP, mul_zero]
  have hae : ∀ᵐ z ∂(P.prod P), 0 ≤ (f z.1 - f z.2) * (g z.1 - g z.2) := by
    have hmem : ∀ᵐ z ∂(P.prod P), z ∈ J ×ˢ J := by
      rw [ae_iff]
      exact hP2
    filter_upwards [hmem] with ⟨x, y⟩ ⟨hx, hy⟩
    rcases le_total x y with hxy | hyx
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hf hx hy hxy))
        (sub_nonpos.mpr (hg hx hy hxy))
    · exact mul_nonneg (sub_nonneg.mpr (hf hy hx hyx)) (sub_nonneg.mpr (hg hy hx hyx))
  have hint_nn := integral_nonneg_of_ae hae
  linarith

/-- Chebyshev integral inequality (signed form): if $P$ is a probability measure supported on $J$,
$f, g, fg \in L^1(P)$, and both $f$ and $g$ are monotone or antitone on $J$, then
$\varepsilon_f\,\varepsilon_g\,\mathrm{Cov}_P(f, g) \ge 0$. -/
theorem chebyshev_covariance_nonneg {α : Type*} [LinearOrder α] [MeasurableSpace α]
    {P : Measure α} [IsProbabilityMeasure P] {J : Set α} (hP : P Jᶜ = 0) {f g : α → ℝ}
    (hf_int : Integrable f P) (hg_int : Integrable g P)
    (hfg_int : Integrable (fun x ↦ f x * g x) P)
    (hf : MonotoneOn f J ∨ AntitoneOn f J) (hg : MonotoneOn g J ∨ AntitoneOn g J) :
    0 ≤ monotonicitySignOn J f * monotonicitySignOn J g * cov[f, g; P] := by
  have hcov_nn_mono_anti : ∀ {u v : α → ℝ}, Integrable u P → Integrable v P →
      Integrable (fun x ↦ u x * v x) P → MonotoneOn u J → AntitoneOn v J → cov[u, v; P] ≤ 0 := by
    intro u v hu hv huv hum hva
    have hneg : MonotoneOn (fun x ↦ -v x) J := fun x hx y hy hxy ↦ neg_le_neg (hva hx hy hxy)
    have huv' : Integrable (fun x ↦ u x * -v x) P :=
      huv.neg.congr (ae_of_all _ fun x ↦ by dsimp; ring)
    have hnn := covariance_nonneg_of_monotoneOn hP hu hv.neg huv' hum hneg
    have hcov_neg : cov[u, fun x ↦ -v x; P] = -cov[u, v; P] := covariance_fun_neg_right
    change 0 ≤ cov[u, fun x ↦ -v x; P] at hnn
    linarith
  rcases hf with hfm | hfa <;> rcases hg with hgm | hga
  · rcases monotonicitySignOn_eq_one_or_zero_of_monotoneOn hfm with hf1 | ⟨hf0, _⟩
    · rcases monotonicitySignOn_eq_one_or_zero_of_monotoneOn hgm with hg1 | ⟨hg0, _⟩
      · rw [hf1, hg1, one_mul, one_mul]
        exact covariance_nonneg_of_monotoneOn hP hf_int hg_int hfg_int hfm hgm
      · simp [hg0]
    · simp [hf0]
  · rcases monotonicitySignOn_eq_one_or_zero_of_monotoneOn hfm with hf1 | ⟨hf0, _⟩
    · rcases monotonicitySignOn_eq_neg_one_or_zero_of_antitoneOn hga with hg1 | ⟨hg0, _⟩
      · rw [hf1, hg1]
        have hle := hcov_nn_mono_anti hf_int hg_int hfg_int hfm hga
        linarith
      · simp [hg0]
    · simp [hf0]
  · rcases monotonicitySignOn_eq_neg_one_or_zero_of_antitoneOn hfa with hf1 | ⟨hf0, _⟩
    · rcases monotonicitySignOn_eq_one_or_zero_of_monotoneOn hgm with hg1 | ⟨hg0, _⟩
      · rw [hf1, hg1]
        have hle := hcov_nn_mono_anti hg_int hf_int (by simpa [mul_comm] using hfg_int) hgm hfa
        rw [covariance_comm] at hle
        linarith
      · simp [hg0]
    · simp [hf0]
  · rcases monotonicitySignOn_eq_neg_one_or_zero_of_antitoneOn hfa with hf1 | ⟨hf0, _⟩
    · rcases monotonicitySignOn_eq_neg_one_or_zero_of_antitoneOn hga with hg1 | ⟨hg0, _⟩
      · rw [hf1, hg1]
        have hfm' : MonotoneOn (fun x ↦ -f x) J := fun x hx y hy hxy ↦ neg_le_neg (hfa hx hy hxy)
        have hgm' : MonotoneOn (fun x ↦ -g x) J := fun x hx y hy hxy ↦ neg_le_neg (hga hx hy hxy)
        have hfg' : Integrable (fun x ↦ (-f x) * (-g x)) P := by
          simpa only [neg_mul_neg] using hfg_int
        have hnn := covariance_nonneg_of_monotoneOn hP hf_int.neg hg_int.neg hfg' hfm' hgm'
        have hce : cov[fun x ↦ -f x, fun x ↦ -g x; P] = cov[f, g; P] := by
          rw [covariance_fun_neg_left, covariance_fun_neg_right, neg_neg]
        change 0 ≤ cov[fun x ↦ -f x, fun x ↦ -g x; P] at hnn
        linarith
      · simp [hg0]
    · simp [hf0]

/-- Chebyshev inequality for global monotone/antitone functions (`J = Set.univ`). -/
theorem chebyshev_covariance_nonneg_univ {α : Type*} [LinearOrder α] [MeasurableSpace α]
    {P : Measure α} [IsProbabilityMeasure P] {f g : α → ℝ} (hf_int : Integrable f P)
    (hg_int : Integrable g P) (hfg_int : Integrable (fun x ↦ f x * g x) P)
    (hf : Monotone f ∨ Antitone f) (hg : Monotone g ∨ Antitone g) :
    0 ≤ monotonicitySign f * monotonicitySign g * cov[f, g; P] := by
  have hP : P (Set.univ : Set α)ᶜ = 0 := by simp
  have hf' : MonotoneOn f Set.univ ∨ AntitoneOn f Set.univ :=
    hf.imp (fun h ↦ h.monotoneOn _) (fun h ↦ h.antitoneOn _)
  have hg' : MonotoneOn g Set.univ ∨ AntitoneOn g Set.univ :=
    hg.imp (fun h ↦ h.monotoneOn _) (fun h ↦ h.antitoneOn _)
  simpa only [monotonicitySignOn_univ] using
    chebyshev_covariance_nonneg hP hf_int hg_int hfg_int hf' hg'

/-- Random-variable (`HasLaw`) form of Chebyshev's covariance inequality. -/
theorem hasLaw_chebyshev_covariance_nonneg {α Ω : Type*} [LinearOrder α] [MeasurableSpace α]
    [MeasurableSpace Ω] {P_amb : Measure Ω} {X : Ω → α} {P : Measure α} [IsProbabilityMeasure P]
    {J : Set α} (hP : P Jᶜ = 0) (hX : HasLaw X P P_amb) {f g : α → ℝ}
    (hf_int : Integrable f P) (hg_int : Integrable g P)
    (hfg_int : Integrable (fun x ↦ f x * g x) P)
    (hf : MonotoneOn f J ∨ AntitoneOn f J) (hg : MonotoneOn g J ∨ AntitoneOn g J) :
    0 ≤ monotonicitySignOn J f * monotonicitySignOn J g * cov[f ∘ X, g ∘ X; P_amb] := by
  have hcov_eq : cov[f ∘ X, g ∘ X; P_amb] = cov[f, g; P] := by
    have hmap : P_amb.map X = P := hX.map_eq
    have hf_m : AEStronglyMeasurable f (P_amb.map X) := by
      rw [hmap]
      exact hf_int.aestronglyMeasurable
    have hg_m : AEStronglyMeasurable g (P_amb.map X) := by
      rw [hmap]
      exact hg_int.aestronglyMeasurable
    have hcov := covariance_map hf_m hg_m hX.aemeasurable
    rw [hmap] at hcov
    exact hcov.symm
  rw [hcov_eq]
  exact chebyshev_covariance_nonneg hP hf_int hg_int hfg_int hf hg

/-- Strict Chebyshev integral inequality: when $f$ and $g$ are strictly monotone (or strictly
antitone) on $J$ and $P$ is a probability measure supported on $J$ whose topological support has at
least two points, $0 < \varepsilon_f\,\varepsilon_g\,\mathrm{Cov}_P(f, g)$. -/
theorem chebyshev_covariance_pos {α : Type*} [TopologicalSpace α] [LinearOrder α]
    [OrderTopology α] [SecondCountableTopology α] [MeasurableSpace α] [BorelSpace α]
    {P : Measure α} [IsProbabilityMeasure P] {J : Set α} (hJ : MeasurableSet J)
    (hP : P Jᶜ = 0) {f g : α → ℝ} (hf_int : Integrable f P) (hg_int : Integrable g P)
    (hfg_int : Integrable (fun x ↦ f x * g x) P)
    (hf : StrictMonoOn f J ∨ StrictAntiOn f J) (hg : StrictMonoOn g J ∨ StrictAntiOn g J)
    (hsupp : P.support.Nontrivial) :
    0 < monotonicitySignOn J f * monotonicitySignOn J g * cov[f, g; P] := by
  obtain ⟨a, ha, b, hb, hab⟩ := hsupp
  obtain ⟨x₁, hx₁, x₂, hx₂, hx12⟩ : ∃ x₁ ∈ P.support, ∃ x₂ ∈ P.support, x₁ < x₂ := by
    rcases lt_or_gt_of_ne hab with hlt | hlt
    · exact ⟨a, ha, b, hb, hlt⟩
    · exact ⟨b, hb, a, ha, hlt⟩
  obtain ⟨U₁, U₂, hU₁open, hU₂open, hx₁U₁, hx₂U₂, hU_lt⟩ :
      ∃ U₁ U₂ : Set α, IsOpen U₁ ∧ IsOpen U₂ ∧ x₁ ∈ U₁ ∧ x₂ ∈ U₂ ∧
        ∀ u ∈ U₁, ∀ v ∈ U₂, u < v := by
    by_cases hmid : ∃ m : α, x₁ < m ∧ m < x₂
    · obtain ⟨m, hm1, hm2⟩ := hmid
      exact ⟨Set.Iio m, Set.Ioi m, isOpen_Iio, isOpen_Ioi, hm1, hm2, fun u hu v hv ↦ hu.trans hv⟩
    · push Not at hmid
      refine ⟨Set.Iio x₂, Set.Ioi x₁, isOpen_Iio, isOpen_Ioi, hx12, hx12, fun u hu v hv ↦ ?_⟩
      by_contra hle
      have hvu : v ≤ u := le_of_not_gt hle
      exact not_lt_of_ge (hmid v hv) (hvu.trans_lt hu)
  have hPU₁ : 0 < P (U₁ ∩ J) := by
    have hpos : 0 < P U₁ := (Measure.mem_support_iff_forall x₁).mp hx₁ U₁ (hU₁open.mem_nhds hx₁U₁)
    have hpart : U₁ = (U₁ ∩ J) ∪ (U₁ ∩ Jᶜ) := by
      rw [← inter_union_distrib_left, union_compl_self, inter_univ]
    have hnull : P (U₁ ∩ Jᶜ) = 0 := measure_mono_null inter_subset_right hP
    have hle : P U₁ ≤ P (U₁ ∩ J) + P (U₁ ∩ Jᶜ) := by
      conv_lhs => rw [hpart]
      exact measure_union_le _ _
    rw [hnull, add_zero] at hle
    exact hpos.trans_le hle
  have hPU₂ : 0 < P (U₂ ∩ J) := by
    have hpos : 0 < P U₂ := (Measure.mem_support_iff_forall x₂).mp hx₂ U₂ (hU₂open.mem_nhds hx₂U₂)
    have hpart : U₂ = (U₂ ∩ J) ∪ (U₂ ∩ Jᶜ) := by
      rw [← inter_union_distrib_left, union_compl_self, inter_univ]
    have hnull : P (U₂ ∩ Jᶜ) = 0 := measure_mono_null inter_subset_right hP
    have hle : P U₂ ≤ P (U₂ ∩ J) + P (U₂ ∩ Jᶜ) := by
      conv_lhs => rw [hpart]
      exact measure_union_le _ _
    rw [hnull, add_zero] at hle
    exact hpos.trans_le hle
  have hJ_nontriv : J.Nontrivial := by
    have h1ne : (U₁ ∩ J).Nonempty := by
      by_contra he
      rw [Set.not_nonempty_iff_eq_empty.mp he, measure_empty] at hPU₁
      exact hPU₁.false
    have h2ne : (U₂ ∩ J).Nonempty := by
      by_contra he
      rw [Set.not_nonempty_iff_eq_empty.mp he, measure_empty] at hPU₂
      exact hPU₂.false
    obtain ⟨u, hu1, huJ⟩ := h1ne
    obtain ⟨v, hv2, hvJ⟩ := h2ne
    exact ⟨u, huJ, v, hvJ, (hU_lt u hu1 v hv2).ne⟩
  have hcov_pos_of_strictMono : ∀ {u v : α → ℝ}, Integrable u P → Integrable v P →
      Integrable (fun x ↦ u x * v x) P → StrictMonoOn u J → StrictMonoOn v J →
      0 < cov[u, v; P] := by
    intro u v hu hv huv hus hvs
    have h2 := two_mul_covariance_eq_integral_prod P hu hv huv
    let φ : α × α → ℝ := fun z ↦ (u z.1 - u z.2) * (v z.1 - v z.2)
    have hφ_int : Integrable φ (P.prod P) := by
      have hid : φ = fun z ↦ u z.1 * v z.1 - u z.1 * v z.2 - u z.2 * v z.1 + u z.2 * v z.2 := by
        ext z
        ring
      rw [hid]
      have h3 : Integrable (fun z : α × α ↦ u z.2 * v z.1) (P.prod P) :=
        (hv.mul_prod hu).congr (ae_of_all _ fun z ↦ mul_comm (v z.1) (u z.2))
      exact (((huv.comp_fst P).sub (hu.mul_prod hv)).sub h3).add (huv.comp_snd P)
    have hP2 : (P.prod P) (J ×ˢ J)ᶜ = 0 := by
      have hsub : (J ×ˢ J)ᶜ = (Jᶜ ×ˢ univ) ∪ (univ ×ˢ Jᶜ) := by
        ext ⟨x, y⟩
        simp only [mem_compl_iff, mem_prod, not_and, mem_union, mem_univ, and_true, true_and]
        tauto
      rw [hsub]
      refine measure_union_null ?_ ?_
      · rw [Measure.prod_prod, hP, zero_mul]
      · rw [Measure.prod_prod, hP, mul_zero]
    have hφ_nn : 0 ≤ᵐ[P.prod P] φ := by
      have hmem : ∀ᵐ z ∂(P.prod P), z ∈ J ×ˢ J := by
        rw [ae_iff]
        exact hP2
      filter_upwards [hmem] with ⟨x, y⟩ ⟨hx, hy⟩
      rcases le_total x y with hxy | hyx
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hus.monotoneOn hx hy hxy))
          (sub_nonpos.mpr (hvs.monotoneOn hx hy hxy))
      · exact mul_nonneg (sub_nonneg.mpr (hus.monotoneOn hy hx hyx))
          (sub_nonneg.mpr (hvs.monotoneOn hy hx hyx))
    let A := (U₁ ∩ J) ×ˢ (U₂ ∩ J)
    have hA_meas : MeasurableSet A := (hU₁open.measurableSet.inter hJ).prod
      (hU₂open.measurableSet.inter hJ)
    have hA_pos : 0 < (P.prod P) A := by
      rw [Measure.prod_prod]
      exact ENNReal.mul_pos hPU₁.ne' hPU₂.ne'
    have hset_int : 0 < ∫ z in A, φ z ∂(P.prod P) := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_restrict_of_ae hφ_nn) hφ_int.integrableOn]
      have hsub : A ⊆ Function.support φ ∩ A := by
        intro ⟨x, y⟩ ⟨⟨hx1, hxJ⟩, ⟨hy2, hyJ⟩⟩
        refine ⟨?_, ⟨⟨hx1, hxJ⟩, ⟨hy2, hyJ⟩⟩⟩
        have hlt : x < y := hU_lt x hx1 y hy2
        have hdu : u x - u y < 0 := sub_neg.mpr (hus hxJ hyJ hlt)
        have hdv : v x - v y < 0 := sub_neg.mpr (hvs hxJ hyJ hlt)
        exact (mul_pos_of_neg_of_neg hdu hdv).ne'
      exact hA_pos.trans_le (measure_mono hsub)
    have hmono_int : ∫ z in A, φ z ∂(P.prod P) ≤ ∫ z, φ z ∂(P.prod P) :=
      setIntegral_le_integral hφ_int hφ_nn
    linarith
  rcases hf with hfs | hfa <;> rcases hg with hgs | hga
  · rw [monotonicitySignOn_of_strictMonoOn hJ_nontriv hfs,
      monotonicitySignOn_of_strictMonoOn hJ_nontriv hgs, one_mul, one_mul]
    exact hcov_pos_of_strictMono hf_int hg_int hfg_int hfs hgs
  · rw [monotonicitySignOn_of_strictMonoOn hJ_nontriv hfs,
      monotonicitySignOn_of_strictAntiOn hJ_nontriv hga]
    have hgs' : StrictMonoOn (fun x ↦ -g x) J := fun x hx y hy hxy ↦ neg_lt_neg (hga hx hy hxy)
    have hfg' : Integrable (fun x ↦ f x * (-g x)) P :=
      hfg_int.neg.congr (ae_of_all _ fun x ↦ by dsimp; ring)
    have hpos := hcov_pos_of_strictMono hf_int hg_int.neg hfg' hfs hgs'
    have hneg : cov[f, fun x ↦ -g x; P] = -cov[f, g; P] := covariance_fun_neg_right
    change 0 < cov[f, fun x ↦ -g x; P] at hpos
    linarith
  · rw [monotonicitySignOn_of_strictAntiOn hJ_nontriv hfa,
      monotonicitySignOn_of_strictMonoOn hJ_nontriv hgs]
    have hfs' : StrictMonoOn (fun x ↦ -f x) J := fun x hx y hy hxy ↦ neg_lt_neg (hfa hx hy hxy)
    have hfg' : Integrable (fun x ↦ (-f x) * g x) P :=
      hfg_int.neg.congr (ae_of_all _ fun x ↦ by dsimp; ring)
    have hpos := hcov_pos_of_strictMono hf_int.neg hg_int hfg' hfs' hgs
    have hneg : cov[fun x ↦ -f x, g; P] = -cov[f, g; P] := covariance_fun_neg_left
    change 0 < cov[fun x ↦ -f x, g; P] at hpos
    linarith
  · rw [monotonicitySignOn_of_strictAntiOn hJ_nontriv hfa,
      monotonicitySignOn_of_strictAntiOn hJ_nontriv hga]
    have hfs' : StrictMonoOn (fun x ↦ -f x) J := fun x hx y hy hxy ↦ neg_lt_neg (hfa hx hy hxy)
    have hgs' : StrictMonoOn (fun x ↦ -g x) J := fun x hx y hy hxy ↦ neg_lt_neg (hga hx hy hxy)
    have hfg' : Integrable (fun x ↦ (-f x) * (-g x)) P := by
      simpa only [neg_mul_neg] using hfg_int
    have hpos := hcov_pos_of_strictMono hf_int.neg hg_int.neg hfg' hfs' hgs'
    have hce : cov[fun x ↦ -f x, fun x ↦ -g x; P] = cov[f, g; P] := by
      rw [covariance_fun_neg_left, covariance_fun_neg_right, neg_neg]
    change 0 < cov[fun x ↦ -f x, fun x ↦ -g x; P] at hpos
    linarith

end Papers.arxiv_2607_02511
