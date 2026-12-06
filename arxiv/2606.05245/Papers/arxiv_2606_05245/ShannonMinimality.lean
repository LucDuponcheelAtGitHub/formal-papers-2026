module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Frydrych, "The Extremum Stack as
   Optimal Memory for Rate-Independent Sequence Models: Information-Theoretic Foundations and
   Online Complexity", arXiv:2606.05245 (v2), https://arxiv.org/abs/2606.05245. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_05245.CharacterisationAndKolmogorov
public import PaperLib.InformationTheory.Entropy.Conditional

/-!
# Shannon Minimality of the Extremum Stack

Formalizes Section 6 (`\label{sec:shannon}`, lines 944–1076) of
`preisach_unified_NN.tex` (`arXiv:2606.05245v2`, Piotr Frydrych)
on `Dynamics.PreisachGrid`, `Dynamics.NonemptyWord`, `Dynamics.ExtremumStack`,
`InformationTheory.mutualInfoRV`, `InformationTheory.shannonEntropyRVReal`, and
`InformationTheory.condEntropyRVReal`, using only standard Lean axioms.

## Main declarations and source correspondence

- **Section 6.1 (`\label{thm:mi}`, lines 960–989)**:
  - Case-2 disproof `not_thm_mi` (and `not_thm_mi_grid`, `not_thm_mi_forall`): for every `L ≥ 2`,
    on the two-point uniform measure `miTwoPointMeasure hL` on `Fin 5 → PreisachGrid L`,
    `totalVariationRat` (and `totalVariationGrid`, `totalVariationReal`) is computable and
    stuttering rate-independent, yet `mutualInfoRV stack F P = 0` while
    `mutualInfoRV id F P = ENNReal.ofReal (Real.log 2) ≠ 0`.
  - Repaired Theorem 6.1 `mutualInfo_eq_of_stackFactor_map`, `mutualInfo_eq_of_stackFactor`, and
    `mutualInfo_eq_of_preisachOperator`: for every stack-factorizable functional (including
    `Dynamics.preisachOperator μ`), `MI(u; F(u)) = MI(stack(u); F(u))`.
- **Section 6.2 (`\label{def:suff_R}`, Remark 6.4, lines 1005–1017)**:
  - `IsRSufficient`, `isRSufficient_iff_condEntropyRVReal_eq_zero`, `not_isRSufficient_stack`,
    `IsRSufficientWip`, and `isRSufficientWip_stack`.
- **Theorem 6.5 (`\label{thm:minimal}`, lines 1019–1045) and Corollary 6.6 (`\label{cor:unique}`,
  lines 1047–1061)**:
  - `exists_measurable_stack_of_isRSufficientWip`, `shannon_minimality_wip`,
    `shannon_minimality`, `shannon_uniqueness_wip`, `shannon_uniqueness`,
    `shannon_uniqueness_ae`, and `exists_nondegenerate_shannon_minimality_and_uniqueness`.
-/

public section

namespace Papers.arxiv_2606_05245

open scoped ENNReal NNReal
open Computability Dynamics InformationTheory MeasureTheory

/-! ### 1. Auxiliary Finite-Range Compression and Conditional Entropy Equivalences -/

section MeasureAndEntropyHelpers

private theorem measurable_of_finite_domain {X Y : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] (f : X → Y) : Measurable f :=
  fun s _ ↦ (Set.toFinite (f ⁻¹' s)).measurableSet

private theorem measurable_retract_range {X Y : Type*} [Finite X] [Nonempty X] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (g : X → Y) :
    ∃ j : Y → Set.range g, Measurable j ∧ ∀ r : Set.range g, j r.1 = r := by
  classical
  let r₀ : Set.range g := ⟨g (Classical.arbitrary X), Set.mem_range_self _⟩
  refine ⟨fun y ↦ if h : y ∈ Set.range g then ⟨y, h⟩ else r₀, fun s _ ↦ ?_, fun r ↦ ?_⟩
  · by_cases hr₀ : r₀ ∈ s
    · have hpre : (fun y ↦ if h : y ∈ Set.range g then (⟨y, h⟩ : Set.range g) else r₀) ⁻¹' s =
          (Subtype.val '' s) ∪ (Set.range g)ᶜ := by
        ext y; simp only [Set.mem_preimage, Set.mem_union, Set.mem_image, Set.mem_compl_iff]
        by_cases hy : y ∈ Set.range g
        · simp only [hy, not_true_eq_false, or_false]
          exact ⟨fun hys ↦ ⟨⟨y, hy⟩, hys, rfl⟩,
            fun ⟨⟨z, _⟩, hzs, hzy⟩ ↦ by subst hzy; exact hzs⟩
        · simp [hy, hr₀]
      rw [hpre]
      exact (Set.toFinite _).measurableSet.union (Set.finite_range g).measurableSet.compl
    · have hpre : (fun y ↦ if h : y ∈ Set.range g then (⟨y, h⟩ : Set.range g) else r₀) ⁻¹' s =
          Subtype.val '' s := by
        ext y; simp only [Set.mem_preimage, Set.mem_image]
        by_cases hy : y ∈ Set.range g
        · simp only [hy, ↓reduceDIte]
          exact ⟨fun hys ↦ ⟨⟨y, hy⟩, hys, rfl⟩,
            fun ⟨⟨z, _⟩, hzs, hzy⟩ ↦ by subst hzy; exact hzs⟩
        · simp only [hy, ↓reduceDIte, hr₀, false_iff, not_exists, not_and]
          intro ⟨z, hz⟩ _ hzy; exact hy (hzy ▸ hz)
      rw [hpre]; exact (Set.toFinite _).measurableSet
  · simp [r.2]

private theorem mutualInfoRV_comp_rangeFactorization {Ω X Y Z : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] [Finite Y] [Nonempty Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace Z] [MeasurableSingletonClass Z] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → X} {V : Ω → Y} (hU : AEMeasurable U P) (hV : AEMeasurable V P) (g : Y → Z) :
    mutualInfoRV U (fun ω ↦ g (V ω)) P =
      mutualInfoRV U (fun ω ↦ Set.rangeFactorization g (V ω)) P := by
  let gR := Set.rangeFactorization g
  have hgR : Measurable gR := measurable_of_finite_domain gR
  obtain ⟨j, hj, hjr⟩ := measurable_retract_range g
  have h1 : mutualInfoRV U (Subtype.val ∘ (gR ∘ V)) P ≤ mutualInfoRV U (gR ∘ V) P :=
    mutualInfoRV_comp_le hU (hgR.comp_aemeasurable hV) measurable_id measurable_subtype_coe
  have h2 : mutualInfoRV U (j ∘ (g ∘ V)) P ≤ mutualInfoRV U (g ∘ V) P :=
    mutualInfoRV_comp_le hU ((measurable_of_finite_domain g).comp_aemeasurable hV)
      measurable_id hj
  have hcomp : j ∘ (g ∘ V) = gR ∘ V := funext fun ω ↦ hjr (gR (V ω))
  rw [hcomp] at h2
  exact le_antisymm h1 h2

private theorem mutualInfoRV_eq_of_factor_fintype {Ω X Y R : Type*} [MeasurableSpace Ω]
    [Finite X] [Finite Y] [Finite R] [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] [MeasurableSpace R]
    [MeasurableSingletonClass R] {P : Measure Ω} [IsProbabilityMeasure P] {U : Ω → X}
    (hu : AEMeasurable U P) (sFn : X → Y) (hsFn : Measurable sFn) (gR : Y → R)
    (hgR : Measurable gR) :
    mutualInfoRV U (fun ω ↦ gR (sFn (U ω))) P =
      mutualInfoRV (fun ω ↦ sFn (U ω)) (fun ω ↦ gR (sFn (U ω))) P := by
  let _ : Fintype X := Fintype.ofFinite X
  let _ : Fintype Y := Fintype.ofFinite Y
  let _ : Fintype R := Fintype.ofFinite R
  let S : Ω → Y := sFn ∘ U
  let Z : Ω → R := gR ∘ S
  have hS : AEMeasurable S P := hsFn.comp_aemeasurable hu
  have hZ : AEMeasurable Z P := hgR.comp_aemeasurable hS
  have hc1 : condEntropyRVReal Z U P = 0 := by
    change condEntropyRVReal ((gR ∘ sFn) ∘ U) U P = 0
    exact condEntropyRVReal_comp_self (hgR.comp hsFn) hu
  have hc2 : condEntropyRVReal Z S P = 0 := condEntropyRVReal_comp_self hgR hS
  have hfin1 : mutualInfoRV Z U P ≠ ⊤ := mutualInfoRV_ne_top_of_fintype Z U P
  have hfin2 : mutualInfoRV Z S P ≠ ⊤ := mutualInfoRV_ne_top_of_fintype Z S P
  have htoReal : (mutualInfoRV Z U P).toReal = (mutualInfoRV Z S P).toReal := by
    rw [toReal_mutualInfoRV_eq_sub_condEntropyRVReal hZ hu,
      toReal_mutualInfoRV_eq_sub_condEntropyRVReal hZ hS, hc1, hc2]
  change mutualInfoRV U Z P = mutualInfoRV S Z P
  rw [mutualInfoRV_comm hu hZ, mutualInfoRV_comm hS hZ]
  exact (ENNReal.toReal_eq_toReal_iff' hfin1 hfin2).mp htoReal

/-- Under a probability measure, conditional Shannon entropy of finite-alphabet random variables
vanishes if and only if the first variable agrees $P$-a.e. with a measurable function of the
second. -/
theorem condEntropyRVReal_eq_zero_iff_ae_eq {Ω X Y : Type*} [MeasurableSpace Ω] [Fintype X]
    [Nonempty X] [Fintype Y] [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {U : Ω → X} {V : Ω → Y} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    condEntropyRVReal U V P = 0 ↔ ∃ ψ : Y → X, Measurable ψ ∧ ∀ᵐ ω ∂P, U ω = ψ (V ω) := by
  constructor
  · intro h0
    let U₀ := hU.mk U; let V₀ := hV.mk V
    have hU₀ : Measurable U₀ := hU.measurable_mk
    have hV₀ : Measurable V₀ := hV.measurable_mk
    have haeU : U =ᵐ[P] U₀ := hU.ae_eq_mk
    have haeV : V =ᵐ[P] V₀ := hV.ae_eq_mk
    have haeUV : (fun ω ↦ (U ω, V ω)) =ᵐ[P] (fun ω ↦ (U₀ ω, V₀ ω)) :=
      haeU.mp (haeV.mono fun ω hVω hUω ↦ Prod.ext hUω hVω)
    have hcond0 : condEntropyRVReal U₀ V₀ P = 0 := by
      rw [condEntropyRVReal_def, ← Measure.map_congr haeUV]; exact h0
    have hmeas := (condEntropyRVReal_eq_zero_iff_measureReal
      hU₀.aemeasurable hV₀.aemeasurable).mp hcond0
    classical
    let x₀ : X := Classical.arbitrary X
    let ψ : Y → X := fun y ↦ if hy : P.real (V₀ ⁻¹' {y}) ≠ 0 then
      Classical.choose (hmeas y hy) else x₀
    have hEy : ∀ y : Y, P (V₀ ⁻¹' {y} \ (U₀ ⁻¹' {ψ y} ∩ V₀ ⁻¹' {y})) = 0 := fun y ↦ by
      by_cases hy : P.real (V₀ ⁻¹' {y}) = 0
      · have hV0 : P (V₀ ⁻¹' {y}) = 0 := by
          rw [Measure.real, ENNReal.toReal_eq_zero_iff] at hy
          exact hy.resolve_right (measure_ne_top P _)
        exact measure_mono_null Set.sdiff_subset hV0
      · have hx := Classical.choose_spec (hmeas y hy)
        have hψy : ψ y = Classical.choose (hmeas y hy) := by simp [ψ, hy]
        have heq_m : P (U₀ ⁻¹' {ψ y} ∩ V₀ ⁻¹' {y}) = P (V₀ ⁻¹' {y}) := by
          rw [← hψy, Measure.real, Measure.real] at hx
          exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top P _) (measure_ne_top P _)).mp hx
        rw [measure_sdiff Set.inter_subset_right
          ((hU₀ (measurableSet_singleton _)).inter
            (hV₀ (measurableSet_singleton _))).nullMeasurableSet
          (measure_ne_top P _), heq_m, tsub_self]
    have hnull0 : P {ω | U₀ ω ≠ ψ (V₀ ω)} = 0 := by
      refine measure_mono_null (fun ω (hω : U₀ ω ≠ ψ (V₀ ω)) ↦ ?_) (measure_iUnion_null hEy)
      exact Set.mem_iUnion.mpr ⟨V₀ ω, rfl, fun h ↦ hω h.1⟩
    have hae0 : ∀ᵐ ω ∂P, U₀ ω = ψ (V₀ ω) := ae_iff.mpr hnull0
    refine ⟨ψ, measurable_of_finite_domain ψ, ?_⟩
    exact haeU.mp (haeV.mp (hae0.mono fun ω h0ω hVω hUω ↦ by rw [hUω, hVω, h0ω]))
  · rintro ⟨ψ, hψ, hae⟩
    have haeUV : (fun ω ↦ (U ω, V ω)) =ᵐ[P] (fun ω ↦ ((ψ ∘ V) ω, V ω)) :=
      hae.mono fun ω hω ↦ Prod.ext hω rfl
    rw [condEntropyRVReal_def, Measure.map_congr haeUV, ← condEntropyRVReal_def]
    exact condEntropyRVReal_comp_self hψ hV

private theorem uniqueness_entropy_step {Ω X Y R : Type*} [MeasurableSpace Ω] [Finite X]
    [Finite Y] [Nonempty Y] [Finite R] [Nonempty R] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace R] [MeasurableSingletonClass R] {P : Measure Ω} [IsProbabilityMeasure P]
    {u : Ω → X} {sFn : X → Y} {gR : X → R} (hu : AEMeasurable u P) (hsFn : Measurable sFn)
    (hgR : Measurable gR) {φ : R → Y} (hφ : Measurable φ)
    (hae_φ : ∀ᵐ ω ∂P, sFn (u ω) = φ (gR (u ω)))
    (hmi : mutualInfoRV u (gR ∘ u) P = mutualInfoRV u (sFn ∘ u) P) :
    ∃ ψ : Y → R, Measurable ψ ∧ ∀ᵐ ω ∂P, gR (u ω) = ψ (sFn (u ω)) := by
  let _ : Fintype X := Fintype.ofFinite X
  let _ : Fintype Y := Fintype.ofFinite Y
  let _ : Fintype R := Fintype.ofFinite R
  let stack : Ω → Y := sFn ∘ u
  let S' : Ω → R := gR ∘ u
  have hstack : AEMeasurable stack P := hsFn.comp_aemeasurable hu
  have hS' : AEMeasurable S' P := hgR.comp_aemeasurable hu
  have htoReal : (mutualInfoRV S' u P).toReal = (mutualInfoRV stack u P).toReal := by
    rw [mutualInfoRV_comm hS' hu, mutualInfoRV_comm hstack hu, hmi]
  have hent_eq : shannonEntropyRVReal S' P = shannonEntropyRVReal stack P := by
    rw [toReal_mutualInfoRV_eq_sub_condEntropyRVReal hS' hu,
      toReal_mutualInfoRV_eq_sub_condEntropyRVReal hstack hu,
      condEntropyRVReal_comp_self hgR hu, condEntropyRVReal_comp_self hsFn hu] at htoReal
    linarith
  have hc_st_S' : condEntropyRVReal stack S' P = 0 :=
    (condEntropyRVReal_eq_zero_iff_ae_eq hstack hS').mpr ⟨φ, hφ, hae_φ⟩
  have hchain : shannonEntropyRVReal S' P + condEntropyRVReal stack S' P =
      shannonEntropyRVReal stack P + condEntropyRVReal S' stack P := by
    rw [← shannonEntropyRVReal_prod_eq_right hstack hS',
      shannonEntropyRVReal_prod_eq_left hstack hS']
  have hc_S'_st : condEntropyRVReal S' stack P = 0 := by linarith
  exact (condEntropyRVReal_eq_zero_iff_ae_eq hS' hstack).mp hc_S'_st

private theorem ae_twoPointDirac_iff {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (w₀ w₁ : α) (Q : α → Prop) :
    (∀ᵐ u ∂((2⁻¹ : ℝ≥0) • Measure.dirac w₀ + (2⁻¹ : ℝ≥0) • Measure.dirac w₁), Q u) ↔
      Q w₀ ∧ Q w₁ := by
  have hhalf : ((2⁻¹ : ℝ≥0) : ℝ≥0∞) ≠ 0 := by norm_num
  rw [ae_iff, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ (Set.toFinite _).measurableSet,
    Measure.dirac_apply' _ (Set.toFinite _).measurableSet,
    add_eq_zero, ENNReal.smul_def, smul_eq_mul, ENNReal.smul_def, smul_eq_mul,
    mul_eq_zero, mul_eq_zero, or_iff_right hhalf, or_iff_right hhalf]
  by_cases h1 : Q w₀ <;> by_cases h2 : Q w₁ <;> simp [h1, h2]

private theorem mutualInfoRV_bool_dirac_twoPoint {α : Type*} [Finite α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {w₀ w₁ : α} (hne : w₀ ≠ w₁) :
    let P : Measure α := (2⁻¹ : ℝ≥0) • Measure.dirac w₀ + (2⁻¹ : ℝ≥0) • Measure.dirac w₁
    mutualInfoRV id (fun u ↦ decide (u = w₀)) P = ENNReal.ofReal (Real.log 2) := by
  intro P
  let _ : Fintype α := Fintype.ofFinite α
  let _ : IsProbabilityMeasure P := ⟨by
    rw [add_apply, smul_apply, smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Measure.dirac_apply' _ MeasurableSet.univ]
    simp [ENNReal.smul_def, ENNReal.inv_two_add_inv_two]⟩
  let b : α → Bool := fun u ↦ decide (u = w₀)
  have hb_meas : Measurable b := measurable_of_finite_domain b
  have hcomm : mutualInfoRV id b P = mutualInfoRV b id P :=
    mutualInfoRV_comm aemeasurable_id hb_meas.aemeasurable
  have hfin : mutualInfoRV b id P ≠ ⊤ := mutualInfoRV_ne_top_of_fintype b id P
  have hcond : condEntropyRVReal b id P = 0 := by
    change condEntropyRVReal (b ∘ id) id P = 0
    exact condEntropyRVReal_comp_self hb_meas aemeasurable_id
  have hpre_t : b ⁻¹' {true} = {w₀} := by ext u; simp [b]
  have hpre_f : b ⁻¹' {false} = ({w₀} : Set α)ᶜ := by ext u; simp [b]
  have hmt : (P.map b).real {true} = 2⁻¹ := by
    dsimp only [P]
    rw [Measure.real, Measure.map_apply hb_meas (measurableSet_singleton true), hpre_t,
      add_apply, smul_apply, smul_apply,
      Measure.dirac_apply' _ (measurableSet_singleton _),
      Measure.dirac_apply' _ (measurableSet_singleton _)]
    have hw : w₁ ∉ ({w₀} : Set α) := hne.symm
    simp [hw]
  have hmf : (P.map b).real {false} = 2⁻¹ := by
    dsimp only [P]
    rw [Measure.real, Measure.map_apply hb_meas (measurableSet_singleton false), hpre_f,
      add_apply, smul_apply, smul_apply,
      Measure.dirac_apply' _ (measurableSet_singleton _).compl,
      Measure.dirac_apply' _ (measurableSet_singleton _).compl]
    have hw : w₁ ∈ ({w₀} : Set α)ᶜ := hne.symm
    simp [hw]
  have hent : shannonEntropyRVReal b P = Real.log 2 := by
    rw [shannonEntropyRVReal_def, shannonEntropyReal_def, Fintype.sum_bool, hmt, hmf,
      Real.negMulLog_def]
    simp only [Real.log_inv]; ring
  rw [hcomm, ← ENNReal.ofReal_toReal hfin,
    toReal_mutualInfoRV_eq_sub_condEntropyRVReal hb_meas.aemeasurable aemeasurable_id,
    hcond, sub_zero, hent]

private theorem mutualInfoRV_twoPoint_eq_log_two {α β : Type*} [Finite α]
    [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace β]
    [MeasurableSingletonClass β] {w₀ w₁ : α} (hne : w₀ ≠ w₁) (Y : α → β) (hsep : Y w₀ ≠ Y w₁) :
    let P : Measure α := (2⁻¹ : ℝ≥0) • Measure.dirac w₀ + (2⁻¹ : ℝ≥0) • Measure.dirac w₁
    mutualInfoRV id Y P = ENNReal.ofReal (Real.log 2) := by
  intro P
  classical
  let _ : IsProbabilityMeasure P := ⟨by
    rw [add_apply, smul_apply, smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Measure.dirac_apply' _ MeasurableSet.univ]
    simp [ENNReal.smul_def, ENNReal.inv_two_add_inv_two]⟩
  let b : α → Bool := fun u ↦ decide (u = w₀)
  let decY : β → Bool := fun y ↦ if y = Y w₀ then true else false
  let toB : Bool → β := fun t ↦ if t then Y w₀ else Y w₁
  have hdecY : Measurable decY :=
    Measurable.ite (measurableSet_singleton (Y w₀)) measurable_const measurable_const
  have hb_meas : Measurable b := measurable_of_finite_domain b
  have hY_meas : Measurable Y := measurable_of_finite_domain Y
  have hdec_ae : (decY ∘ Y) =ᵐ[P] b := by
    rw [Filter.EventuallyEq, ae_twoPointDirac_iff]
    exact ⟨by simp [decY, b], by simp [decY, b, hsep.symm, hne.symm]⟩
  have htoB_ae : (toB ∘ (decY ∘ Y)) =ᵐ[P] Y := by
    rw [Filter.EventuallyEq, ae_twoPointDirac_iff]
    exact ⟨by simp [toB, decY], by simp [toB, decY, hsep.symm]⟩
  have h1 : mutualInfoRV id (decY ∘ Y) P ≤ mutualInfoRV id Y P :=
    mutualInfoRV_comp_le aemeasurable_id hY_meas.aemeasurable measurable_id hdecY
  have h2 : mutualInfoRV id Y P ≤ mutualInfoRV id (decY ∘ Y) P := by
    have hmap : P.map (fun ω ↦ (id ω, Y ω)) = P.map (fun ω ↦ (id ω, (toB ∘ (decY ∘ Y)) ω)) :=
      Measure.map_congr (htoB_ae.symm.mono fun u hu ↦ Prod.ext rfl hu)
    rw [mutualInfoRV_def, hmap, ← mutualInfoRV_def]
    exact mutualInfoRV_comp_le aemeasurable_id (hdecY.comp hY_meas).aemeasurable
      measurable_id (measurable_of_finite_domain toB)
  have hmap2 : P.map (fun ω ↦ (id ω, (decY ∘ Y) ω)) = P.map (fun ω ↦ (id ω, b ω)) :=
    Measure.map_congr (hdec_ae.mono fun u hu ↦ Prod.ext rfl hu)
  have hmi_eq : mutualInfoRV id Y P = mutualInfoRV id b P :=
    (le_antisymm h2 h1).trans (by rw [mutualInfoRV_def, hmap2, ← mutualInfoRV_def])
  exact hmi_eq.trans (mutualInfoRV_bool_dirac_twoPoint hne)

end MeasureAndEntropyHelpers

/-! ### 2. Theorem 6.1: Case-2 Disproof and Stack-Factorizable Repair -/

section MutualInformationEquality

private theorem exists_code_of_computable {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → β} (hf : Computable f) :
    ∃ c : Nat.Partrec.Code, ∀ a : α, Encodable.encode (f a) ∈ c.eval (Encodable.encode a) := by
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp hf
  exact ⟨c, fun a ↦ by have h := congr_fun hc (Encodable.encode a); simp [h, Encodable.encodek]⟩

private theorem computable_ratRawEncode :
    Computable (fun q : ℚ ↦ @Encodable.encode ℚ Rat.instEncodable q) :=
  (Primrec₂.natPair.to_comp.comp (Computable.encode.comp Computability.computable_rat_num)
    Computability.computable_rat_den).of_eq fun _ ↦ rfl

private theorem exists_code_of_computable_rat {α : Type*} [Primcodable α] {f : α → ℚ}
    (hf : Computable f) : ∃ c : Nat.Partrec.Code, ∀ a : α,
      @Encodable.encode ℚ Rat.instEncodable (f a) ∈ c.eval (Encodable.encode a) :=
  exists_code_of_computable (computable_ratRawEncode.comp hf)

/-- First 5-step grid sequence `[0, 1, 0, 0, 0]` separating `IsRateIndependent` from
`IsStackFactorizable`. -/
def miWitnessU (L : ℕ) : Fin 5 → PreisachGrid L :=
  ![PreisachGrid.zero L, PreisachGrid.one L, PreisachGrid.zero L,
    PreisachGrid.zero L, PreisachGrid.zero L]

/-- Definitional expansion of `miWitnessU`. -/
theorem miWitnessU_def (L : ℕ) :
    miWitnessU L = ![PreisachGrid.zero L, PreisachGrid.one L, PreisachGrid.zero L,
      PreisachGrid.zero L, PreisachGrid.zero L] := by
  unfold miWitnessU; rfl

/-- Second 5-step grid sequence `[0, 1, 0, 1/L, 0]` sharing the terminal stack of `miWitnessU L`
while having strictly larger discrete total variation. -/
def miWitnessV {L : ℕ} (hL : 2 ≤ L) : Fin 5 → PreisachGrid L :=
  ![PreisachGrid.zero L, PreisachGrid.one L, PreisachGrid.zero L,
    ⟨1, by omega⟩, PreisachGrid.zero L]

/-- Definitional expansion of `miWitnessV`. -/
theorem miWitnessV_def {L : ℕ} (hL : 2 ≤ L) :
    miWitnessV hL = ![PreisachGrid.zero L, PreisachGrid.one L, PreisachGrid.zero L,
      ⟨1, by omega⟩, PreisachGrid.zero L] := by
  unfold miWitnessV; rfl

/-- `miWitnessU L` and `miWitnessV hL` are distinct sequences on `Fin 5 → PreisachGrid L`. -/
theorem miWitnessU_ne_miWitnessV {L : ℕ} (hL : 2 ≤ L) : miWitnessU L ≠ miWitnessV hL := by
  intro h
  have h3 := congrArg PreisachGrid.index (congrFun h 3)
  simp [miWitnessU_def, miWitnessV_def] at h3

/-- Uniform two-point probability measure on `Fin 5 → PreisachGrid L` supported on
`{miWitnessU L, miWitnessV hL}`. -/
noncomputable def miTwoPointMeasure {L : ℕ} (hL : 2 ≤ L) :
    Measure (Fin 5 → PreisachGrid L) :=
  (2⁻¹ : ℝ≥0) • Measure.dirac (miWitnessU L) + (2⁻¹ : ℝ≥0) • Measure.dirac (miWitnessV hL)

/-- Definitional expansion of `miTwoPointMeasure`. -/
theorem miTwoPointMeasure_def {L : ℕ} (hL : 2 ≤ L) :
    miTwoPointMeasure hL =
      (2⁻¹ : ℝ≥0) • Measure.dirac (miWitnessU L) +
        (2⁻¹ : ℝ≥0) • Measure.dirac (miWitnessV hL) := by
  unfold miTwoPointMeasure; rfl

/-- `miTwoPointMeasure hL` is a probability measure on `Fin 5 → PreisachGrid L`. -/
theorem isProbabilityMeasure_miTwoPointMeasure {L : ℕ} (hL : 2 ≤ L) :
    IsProbabilityMeasure (miTwoPointMeasure hL) := by
  refine ⟨?_⟩
  rw [miTwoPointMeasure_def, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Measure.dirac_apply' _ MeasurableSet.univ]
  simp [ENNReal.smul_def, ENNReal.inv_two_add_inv_two]

private theorem ae_miTwoPointMeasure_iff {L : ℕ} (hL : 2 ≤ L)
    (Q : (Fin 5 → PreisachGrid L) → Prop) :
    (∀ᵐ u ∂(miTwoPointMeasure hL), Q u) ↔ Q (miWitnessU L) ∧ Q (miWitnessV hL) := by
  rw [miTwoPointMeasure_def]; exact ae_twoPointDirac_iff (miWitnessU L) (miWitnessV hL) Q

private theorem step_pairs_lt_head {L : ℕ} {s : ExtremumStack (PreisachGrid L)}
    {x : PreisachGrid L} {top : PreisachGrid L × PreisachGrid L}
    {rest : List (PreisachGrid L × PreisachGrid L)}
    (hp : s.pairs = top :: rest) (hlt : x < s.currentLevel) (hnot : ¬ top.2 < x) :
    (s.step x).pairs = [(top.1, x)] := by
  obtain ⟨hrest, hp2, _⟩ := ExtremumStack.stepWithOps_of_lt hlt
  have hf : decide (top.2 < x) = false := decide_eq_false hnot
  have htake : s.pairs.takeWhile (fun p ↦ decide (p.2 < x)) = [] := by
    rw [hp, List.takeWhile_cons, hf]; rfl
  have hdrop : s.pairs.dropWhile (fun p ↦ decide (p.2 < x)) = top :: rest := by
    rw [hp, List.dropWhile_cons, hf]; rfl
  rw [hp2, htake, show (s.pairs.dropWhile (fun p ↦ decide (p.2 < x))).head hrest = top by
    rw [List.head_eq_iff_head?_eq_some, hdrop]; rfl]; rfl

private theorem stackProcess_miWitnessU_two {L : ℕ} (hL : 2 ≤ L) :
    (stackProcess (miWitnessU L) 2).pairs = [(PreisachGrid.one L, PreisachGrid.zero L)] := by
  let u := miWitnessU L
  have h01 : PreisachGrid.zero L < PreisachGrid.one L := show (0 : ℕ) < L by omega
  have hs0 : stackProcess u 0 = ExtremumStack.singleton (PreisachGrid.zero L) :=
    stackProcess_zero u
  have h1 : stackProcess u 1 = (stackProcess u 0).step (PreisachGrid.one L) :=
    stackProcess_succ u 0
  have hs1 : (stackProcess u 1).pairs = [(PreisachGrid.one L, PreisachGrid.one L)] := by
    obtain ⟨hp, _⟩ := ExtremumStack.stepWithOps_of_gt
      (show (stackProcess u 0).currentLevel < PreisachGrid.one L by
        rw [hs0, ExtremumStack.currentLevel_singleton]; exact h01)
    rw [h1, hp, hs0, ExtremumStack.pairs_singleton, List.takeWhile_cons,
      decide_eq_false (not_lt.mpr h01.le)]; rfl
  have h2 : stackProcess u 2 = (stackProcess u 1).step (PreisachGrid.zero L) :=
    stackProcess_succ u 1
  change (stackProcess u 2).pairs = _; rw [h2]
  exact step_pairs_lt_head hs1 (by simp [u, miWitnessU_def, h01]) (not_lt.mpr h01.le)

/-- `miWitnessU L` and `miWitnessV hL` induce the exact same terminal `extremumStack`. -/
theorem extremumStack_miWitnessU_eq_miWitnessV {L : ℕ} (hL : 2 ≤ L) :
    extremumStack (NonemptyWord.ofFn (miWitnessU L)) =
      extremumStack (NonemptyWord.ofFn (miWitnessV hL)) := by
  rw [← stackProcess_last, ← stackProcess_last]
  let u := miWitnessU L; let v := miWitnessV hL
  have hu3 : stackProcess u 3 = (stackProcess u 2).step (PreisachGrid.zero L) :=
    stackProcess_succ u 2
  have hu4 : stackProcess u 4 = (stackProcess u 3).step (PreisachGrid.zero L) :=
    stackProcess_succ u 3
  rw [ExtremumStack.step_of_eq (by simp [u, miWitnessU_def])] at hu3
  rw [hu3, ExtremumStack.step_of_eq (by simp [u, miWitnessU_def])] at hu4
  have hp0 : ((NonemptyWord.ofFn v).«prefix» 2) = ((NonemptyWord.ofFn u).«prefix» 2) := by
    ext1; simp only [NonemptyWord.toList_prefix, NonemptyWord.toList_ofFn]
    refine List.ext_getElem (by simp) fun i hi₁ _ ↦ ?_
    simp only [List.length_take, List.length_ofFn] at hi₁
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> rfl
  have hv2 : stackProcess v 2 = stackProcess u 2 := by
    rw [stackProcess_def, stackProcess_def, ← extremumStack_prefix_ofFn,
      ← extremumStack_prefix_ofFn, Fin.val_two, hp0]
  have hv2p : (stackProcess v 2).pairs = [(PreisachGrid.one L, PreisachGrid.zero L)] := by
    rw [hv2, stackProcess_miWitnessU_two hL]
  obtain ⟨hp3, _⟩ := ExtremumStack.stepWithOps_of_gt
    (show (stackProcess v 2).currentLevel < (⟨1, by omega⟩ : PreisachGrid L) by
      simp [v, miWitnessV_def])
  have hv3 : stackProcess v 3 = (stackProcess v 2).step ⟨1, by omega⟩ := stackProcess_succ v 2
  have hs3p : (stackProcess v 3).pairs =
      [(PreisachGrid.one L, PreisachGrid.zero L), (⟨1, by omega⟩, ⟨1, by omega⟩)] := by
    rw [hv3, hp3, hv2p, List.takeWhile_cons, decide_eq_true
      (show (⟨1, by omega⟩ : PreisachGrid L) < PreisachGrid.one L from show (1 : ℕ) < L by omega)]
    rfl
  have hv4 : stackProcess v 4 = (stackProcess v 3).step (PreisachGrid.zero L) :=
    stackProcess_succ v 3
  change stackProcess u (Fin.last 4) = stackProcess v (Fin.last 4)
  change stackProcess u 4 = stackProcess v 4
  rw [hu4]; ext1; rw [hv4]
  exact ((step_pairs_lt_head hs3p (by simp [v, miWitnessV_def]) (lt_irrefl _)).trans
    (stackProcess_miWitnessU_two hL).symm).symm

/-- Discrete total variation values at `miWitnessU L` and `miWitnessV hL` are distinct. -/
theorem totalVariationGrid_miWitnessU_ne_miWitnessV {L : ℕ} (hL : 2 ≤ L) :
    totalVariationGrid (NonemptyWord.ofFn (miWitnessU L)) ≠
      totalVariationGrid (NonemptyWord.ofFn (miWitnessV hL)) := by
  intro h
  simp only [totalVariationGrid_def, miWitnessU_def, miWitnessV_def, NonemptyWord.toList_ofFn,
    List.ofFn_succ, List.ofFn_zero, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ,
    totalVariationList_cons_cons, totalVariationList_singleton, PreisachGrid.index_zero,
    PreisachGrid.index_one, Nat.cast_zero, sub_zero, zero_sub, Int.natAbs_natCast,
    Int.natAbs_neg] at h
  change L + L + 0 + 0 + 0 = L + L + 1 + 1 + 0 at h; omega

/-- Mutual information between the terminal extremum stack and any measurable function of the
input under `miTwoPointMeasure hL` is zero. -/
theorem mutualInfoRV_stack_eq_zero_of_miTwoPoint {L : ℕ} (hL : 2 ≤ L) {β : Type*}
    [MeasurableSpace β] (Y : (Fin 5 → PreisachGrid L) → β) :
    mutualInfoRV (fun u ↦ extremumStack (NonemptyWord.ofFn u)) Y (miTwoPointMeasure hL) = 0 := by
  let _ : IsProbabilityMeasure (miTwoPointMeasure hL) := isProbabilityMeasure_miTwoPointMeasure hL
  let s₀ := extremumStack (NonemptyWord.ofFn (miWitnessU L))
  have hae : (fun u ↦ extremumStack (NonemptyWord.ofFn u)) =ᵐ[miTwoPointMeasure hL]
      (fun _ ↦ s₀) := by
    rw [Filter.EventuallyEq, ae_miTwoPointMeasure_iff]
    exact ⟨rfl, (extremumStack_miWitnessU_eq_miWitnessV hL).symm⟩
  have hmap : (miTwoPointMeasure hL).map (fun u ↦ (extremumStack (NonemptyWord.ofFn u), Y u)) =
      (miTwoPointMeasure hL).map (fun u ↦ (s₀, Y u)) :=
    Measure.map_congr (hae.mono fun u hu ↦ Prod.ext hu rfl)
  rw [mutualInfoRV_def, hmap, ← mutualInfoRV_def,
    mutualInfoRV_eq_zero_iff_indepFun measurable_const.aemeasurable
      (measurable_of_finite_domain Y).aemeasurable]
  exact ProbabilityTheory.indepFun_const_left s₀ Y

/-- Under `miTwoPointMeasure hL`, any measurable observable `Y` separating `miWitnessU L` and
`miWitnessV hL` has mutual information `ENNReal.ofReal (Real.log 2)` with the full input. -/
theorem mutualInfoRV_id_eq_log_two_of_miTwoPoint {L : ℕ} (hL : 2 ≤ L) {β : Type*}
    [MeasurableSpace β] [MeasurableSingletonClass β] (Y : (Fin 5 → PreisachGrid L) → β)
    (hsep : Y (miWitnessU L) ≠ Y (miWitnessV hL)) :
    mutualInfoRV id Y (miTwoPointMeasure hL) = ENNReal.ofReal (Real.log 2) := by
  rw [miTwoPointMeasure_def]
  exact mutualInfoRV_twoPoint_eq_log_two (miWitnessU_ne_miWitnessV hL) Y hsep

/-- Case-2 disproof of Theorem 6.1 (`\label{thm:mi}`, lines 960–989) for `totalVariationRat`
(and `totalVariationReal`): for every `L ≥ 2`, there exists a computable rate-independent and
stuttering rate-independent functional and a probability measure `P` on `Fin 5 → PreisachGrid L`
for which `MI(stack; F) = 0` whereas `MI(u; F) = ENNReal.ofReal (Real.log 2) ≠ 0`. -/
theorem not_thm_mi {L : ℕ} (hL : 2 ≤ L) :
    ∃ (n : ℕ) (P : Measure (Fin (n + 1) → PreisachGrid L)) (_ : IsProbabilityMeasure P)
      (c : Nat.Partrec.Code) (F_rat : NonemptyWord (PreisachGrid L) → ℚ),
      IsComputableRIRat L c F_rat ∧
      IsStutterRateIndependent (fun w ↦ (F_rat w : ℝ)) ∧
      mutualInfoRV (fun u ↦ extremumStack (NonemptyWord.ofFn u))
        (fun u ↦ (F_rat (NonemptyWord.ofFn u) : ℝ)) P = 0 ∧
      mutualInfoRV id (fun u ↦ (F_rat (NonemptyWord.ofFn u) : ℝ)) P =
        ENNReal.ofReal (Real.log 2) ∧
      mutualInfoRV id (fun u ↦ (F_rat (NonemptyWord.ofFn u) : ℝ)) P ≠
        mutualInfoRV (fun u ↦ extremumStack (NonemptyWord.ofFn u))
          (fun u ↦ (F_rat (NonemptyWord.ofFn u) : ℝ)) P := by
  obtain ⟨c, hc⟩ := exists_code_of_computable_rat (computable_totalVariationRat L)
  have hri : IsRateIndependent (fun w ↦ (totalVariationRat (L := L) w : ℝ)) := by
    simpa [coe_totalVariationRat] using isRateIndependent_totalVariationReal L
  have hst : IsStutterRateIndependent (fun w ↦ (totalVariationRat (L := L) w : ℝ)) := by
    simpa [coe_totalVariationRat] using isStutterRateIndependent_totalVariationReal L
  have hsep : (totalVariationRat (NonemptyWord.ofFn (miWitnessU L)) : ℝ) ≠
      (totalVariationRat (NonemptyWord.ofFn (miWitnessV hL)) : ℝ) := by
    rw [coe_totalVariationRat, coe_totalVariationRat, totalVariationReal_def,
      totalVariationReal_def]
    intro h
    exact totalVariationGrid_miWitnessU_ne_miWitnessV hL
      (Nat.cast_injective (mul_right_cancel₀ (gridStep_pos (by omega)).ne' h))
  have hmi_stack : mutualInfoRV (fun u ↦ extremumStack (NonemptyWord.ofFn u))
      (fun u ↦ (totalVariationRat (NonemptyWord.ofFn u) : ℝ)) (miTwoPointMeasure hL) = 0 :=
    mutualInfoRV_stack_eq_zero_of_miTwoPoint hL _
  have hmi_id : mutualInfoRV id (fun u ↦ (totalVariationRat (NonemptyWord.ofFn u) : ℝ))
      (miTwoPointMeasure hL) = ENNReal.ofReal (Real.log 2) :=
    mutualInfoRV_id_eq_log_two_of_miTwoPoint hL _ hsep
  have hne0 : ENNReal.ofReal (Real.log 2) ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr (Real.log_pos (by norm_num))
  exact ⟨4, miTwoPointMeasure hL, isProbabilityMeasure_miTwoPointMeasure hL, c, totalVariationRat,
    (isComputableRIRat_def L c totalVariationRat).mpr ⟨hc, hri⟩, hst, hmi_stack, hmi_id,
    by rw [hmi_id, hmi_stack]; exact hne0⟩

/-- Case-2 disproof of Theorem 6.1 formulated directly for the discrete
computable rate-independent functional `totalVariationGrid`. -/
theorem not_thm_mi_grid {L : ℕ} (hL : 2 ≤ L) :
    Computable (totalVariationGrid (L := L)) ∧
    IsRateIndependent (fun w : NonemptyWord (PreisachGrid L) ↦ (totalVariationGrid w : ℝ)) ∧
    IsStutterRateIndependent (fun w : NonemptyWord (PreisachGrid L) ↦
      (totalVariationGrid w : ℝ)) ∧
    mutualInfoRV (fun u ↦ extremumStack (NonemptyWord.ofFn u))
      (fun u ↦ totalVariationGrid (NonemptyWord.ofFn u)) (miTwoPointMeasure hL) = 0 ∧
    mutualInfoRV id (fun u ↦ totalVariationGrid (NonemptyWord.ofFn u)) (miTwoPointMeasure hL) =
      ENNReal.ofReal (Real.log 2) ∧
    mutualInfoRV id (fun u ↦ totalVariationGrid (NonemptyWord.ofFn u)) (miTwoPointMeasure hL) ≠
      0 := by
  have hri : IsRateIndependent
      (fun w : NonemptyWord (PreisachGrid L) ↦ (totalVariationGrid w : ℝ)) := by
    rw [isRateIndependent_def]; intro u v huv
    rw [totalVariationGrid_eq_of_unwipedExtrema_eq huv]
  have hmi_id := mutualInfoRV_id_eq_log_two_of_miTwoPoint hL
    (fun u ↦ totalVariationGrid (NonemptyWord.ofFn u))
    (totalVariationGrid_miWitnessU_ne_miWitnessV hL)
  refine ⟨(primrec_totalVariationGrid L).to_comp, hri, hri.stutter,
    mutualInfoRV_stack_eq_zero_of_miTwoPoint hL _, hmi_id, ?_⟩
  rw [hmi_id]; exact ENNReal.ofReal_ne_zero_iff.mpr (Real.log_pos (by norm_num))

/-- Direct negation of the literal universal statement of Theorem 6.1. -/
theorem not_thm_mi_forall {L : ℕ} (hL : 2 ≤ L) :
    ¬ (∀ (n : ℕ) (P : Measure (Fin (n + 1) → PreisachGrid L)) [IsProbabilityMeasure P]
        (c : Nat.Partrec.Code) (F_rat : NonemptyWord (PreisachGrid L) → ℚ),
          IsComputableRIRat L c F_rat →
          IsStutterRateIndependent (fun w ↦ (F_rat w : ℝ)) →
          mutualInfoRV id (fun u ↦ (F_rat (NonemptyWord.ofFn u) : ℝ)) P =
            mutualInfoRV (fun u ↦ extremumStack (NonemptyWord.ofFn u))
              (fun u ↦ (F_rat (NonemptyWord.ofFn u) : ℝ)) P) := by
  intro hall
  obtain ⟨n, P, hP, c, F_rat, hRI, hst, _, _, hne⟩ := not_thm_mi hL
  exact hne (hall n P c F_rat hRI hst)

/-- Sharp repair of Theorem 6.1: for any functional `F` factoring through
`extremumStack` into a measurable singleton space `β`, `MI(u; F(u)) = MI(stack(u); F(u))`. -/
theorem mutualInfo_eq_of_stackFactor_map {L n : ℕ} {Ω β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β] [MeasurableSingletonClass β] {P : Measure Ω} [IsProbabilityMeasure P]
    {u : Ω → Fin (n + 1) → PreisachGrid L} (hu : AEMeasurable u P)
    {F : NonemptyWord (PreisachGrid L) → β}
    (hF : ∃ g : ExtremumStack (PreisachGrid L) → β, ∀ w, F w = g (extremumStack w)) :
    mutualInfoRV u (fun ω ↦ F (NonemptyWord.ofFn (u ω))) P =
      mutualInfoRV (fun ω ↦ extremumStack (NonemptyWord.ofFn (u ω)))
        (fun ω ↦ F (NonemptyWord.ofFn (u ω))) P := by
  obtain ⟨g, hg⟩ := hF
  let stackFn : (Fin (n + 1) → PreisachGrid L) → ExtremumStack (PreisachGrid L) :=
    fun x ↦ extremumStack (NonemptyWord.ofFn x)
  have hstack_meas : Measurable stackFn := measurable_of_finite_domain stackFn
  have hstack : AEMeasurable (fun ω ↦ stackFn (u ω)) P := hstack_meas.comp_aemeasurable hu
  have hFeq : (fun ω ↦ F (NonemptyWord.ofFn (u ω))) = fun ω ↦ g (stackFn (u ω)) :=
    funext fun ω ↦ hg (NonemptyWord.ofFn (u ω))
  rw [hFeq]
  classical
  let gR := Set.rangeFactorization g
  have hgR_meas : Measurable gR := measurable_of_finite_domain gR
  rw [mutualInfoRV_comp_rangeFactorization hu hstack g,
    mutualInfoRV_comp_rangeFactorization hstack hstack g]
  exact mutualInfoRV_eq_of_factor_fintype hu stackFn hstack_meas gR hgR_meas

/-- Sharp repair of Theorem 6.1 for every `IsStackFactorizable` real-valued
grid functional `F`. -/
theorem mutualInfo_eq_of_stackFactor {L n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {u : Ω → Fin (n + 1) → PreisachGrid L} (hu : AEMeasurable u P)
    {F : NonemptyWord (PreisachGrid L) → ℝ} (hF : IsStackFactorizable F) :
    mutualInfoRV u (fun ω ↦ F (NonemptyWord.ofFn (u ω))) P =
      mutualInfoRV (fun ω ↦ extremumStack (NonemptyWord.ofFn (u ω)))
        (fun ω ↦ F (NonemptyWord.ofFn (u ω))) P :=
  mutualInfo_eq_of_stackFactor_map hu ((isStackFactorizable_iff_factors F).mp hF)

/-- Instantiation of `mutualInfo_eq_of_stackFactor` on the continuous Preisach operator
`Dynamics.preisachOperator μ`. -/
theorem mutualInfo_eq_of_preisachOperator {L n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {u : Ω → Fin (n + 1) → PreisachGrid L}
    (hu : AEMeasurable u P) (μ : MeasureTheory.Lp ℝ 2 (volume.restrict preisachTriangle)) :
    mutualInfoRV u (fun ω ↦ preisachOperator μ (NonemptyWord.ofFn (u ω)).toRealWord.toList) P =
      mutualInfoRV (fun ω ↦ extremumStack (NonemptyWord.ofFn (u ω)))
        (fun ω ↦ preisachOperator μ (NonemptyWord.ofFn (u ω)).toRealWord.toList) P :=
  mutualInfo_eq_of_stackFactor_map hu
    ⟨fun s ↦ preisachStackEval μ s.toReal, fun w ↦ preisachOperator_grid_eq_preisachStackEval μ w⟩

end MutualInformationEquality

/-! ### 3. $\mathcal{R}$-Sufficiency and Remark 6.4 Refutation -/

section RSufficiency

/-- Definition 6.3 (`\label{def:suff_R}`, lines 1005–1010): a statistic `S : Ω → σ` is
$\mathcal{R}$-sufficient for `u` under `P` if every computable rate-independent rational
functional `F` coincides $P$-a.e. with a measurable function of `S`. -/
def IsRSufficient {L n : ℕ} {Ω σ : Type*} [MeasurableSpace Ω] [MeasurableSpace σ]
    (u : Ω → Fin (n + 1) → PreisachGrid L) (S : Ω → σ) (P : Measure Ω) : Prop :=
  ∀ (c : Nat.Partrec.Code) (F : NonemptyWord (PreisachGrid L) → ℚ),
    IsComputableRIRat L c F →
      ∃ ψ : σ → ℚ, Measurable ψ ∧ ∀ᵐ ω ∂P, F (NonemptyWord.ofFn (u ω)) = ψ (S ω)

/-- Definitional expansion of `IsRSufficient`. -/
theorem isRSufficient_def {L n : ℕ} {Ω σ : Type*} [MeasurableSpace Ω] [MeasurableSpace σ]
    (u : Ω → Fin (n + 1) → PreisachGrid L) (S : Ω → σ) (P : Measure Ω) :
    IsRSufficient u S P ↔
      ∀ (c : Nat.Partrec.Code) (F : NonemptyWord (PreisachGrid L) → ℚ),
        IsComputableRIRat L c F →
          ∃ ψ : σ → ℚ, Measurable ψ ∧ ∀ᵐ ω ∂P, F (NonemptyWord.ofFn (u ω)) = ψ (S ω) :=
  Iff.rfl

/-- Every observable `u` is `IsRSufficient` for itself under any measure `P`. -/
theorem isRSufficient_self {L n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (u : Ω → Fin (n + 1) → PreisachGrid L) (P : Measure Ω) : IsRSufficient u u P :=
  fun _ F _ ↦ ⟨fun x ↦ F (NonemptyWord.ofFn x), measurable_of_finite_domain _,
    Filter.Eventually.of_forall fun _ ↦ rfl⟩

private theorem ae_factor_iff_condEntropyRVReal_range_eq_zero {Ω X σ : Type*}
    [MeasurableSpace Ω] [Fintype X] [Nonempty X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype σ] [MeasurableSpace σ] [MeasurableSingletonClass σ] {P : Measure Ω}
    [IsProbabilityMeasure P] {u : Ω → X} {S : Ω → σ} (hu : AEMeasurable u P)
    (hS : AEMeasurable S P) (f : X → ℚ) :
    (∃ ψ : σ → ℚ, Measurable ψ ∧ ∀ᵐ ω ∂P, f (u ω) = ψ (S ω)) ↔
      condEntropyRVReal (fun ω ↦ Set.rangeFactorization f (u ω)) S P = 0 := by
  have hfR : AEMeasurable (fun ω ↦ Set.rangeFactorization f (u ω)) P :=
    (measurable_of_finite_domain (Set.rangeFactorization f)).comp_aemeasurable hu
  rw [condEntropyRVReal_eq_zero_iff_ae_eq hfR hS]
  constructor
  · rintro ⟨ψ, _, hae⟩
    classical
    let r₀ : Set.range f := ⟨f (Classical.arbitrary X), Set.mem_range_self _⟩
    let ψ' : σ → Set.range f := fun s ↦ if h : ψ s ∈ Set.range f then ⟨ψ s, h⟩ else r₀
    refine ⟨ψ', measurable_of_finite_domain ψ', hae.mono fun ω hω ↦ ?_⟩
    have hmem : ψ (S ω) ∈ Set.range f := ⟨u ω, hω⟩
    exact Subtype.ext (by simp [ψ', ← hω])
  · rintro ⟨ψ', hψ', hae⟩
    refine ⟨Subtype.val ∘ ψ', measurable_subtype_coe.comp hψ', hae.mono fun ω hω ↦ ?_⟩
    exact congrArg Subtype.val hω

/-- Equivalence between `IsRSufficient` and vanishing conditional Shannon entropy
$H(F[u](n) \mid S) = 0$ on finite statistic alphabets `σ`. -/
theorem isRSufficient_iff_condEntropyRVReal_eq_zero {L n : ℕ} {Ω σ : Type*}
    [MeasurableSpace Ω] [Fintype σ] [MeasurableSpace σ] [MeasurableSingletonClass σ]
    {P : Measure Ω} [IsProbabilityMeasure P] {u : Ω → Fin (n + 1) → PreisachGrid L}
    {S : Ω → σ} (hu : AEMeasurable u P) (hS : AEMeasurable S P) :
    IsRSufficient u S P ↔
      ∀ (c : Nat.Partrec.Code) (F : NonemptyWord (PreisachGrid L) → ℚ),
        IsComputableRIRat L c F →
          condEntropyRVReal
            (fun ω ↦ Set.rangeFactorization (fun x ↦ F (NonemptyWord.ofFn x)) (u ω)) S P = 0 := by
  rw [isRSufficient_def]
  refine forall₂_congr fun _ F ↦ imp_congr_right fun _ ↦ ?_
  exact ae_factor_iff_condEntropyRVReal_range_eq_zero hu hS (fun x ↦ F (NonemptyWord.ofFn x))

/-- Case-2 refutation of Remark 6.4 (lines 1012–1017): for every `L ≥ 2`, the terminal extremum
stack is not `IsRSufficient` on `miTwoPointMeasure hL`. -/
theorem not_isRSufficient_stack {L : ℕ} (hL : 2 ≤ L) :
    ¬ IsRSufficient (id : (Fin 5 → PreisachGrid L) → Fin 5 → PreisachGrid L)
      (fun u ↦ extremumStack (NonemptyWord.ofFn u)) (miTwoPointMeasure hL) := by
  intro hsuff
  obtain ⟨c, hc⟩ := exists_code_of_computable_rat (computable_totalVariationRat L)
  have hri : IsRateIndependent (fun w ↦ (totalVariationRat (L := L) w : ℝ)) := by
    simpa [coe_totalVariationRat] using isRateIndependent_totalVariationReal L
  obtain ⟨ψ, _, hae⟩ := hsuff c totalVariationRat
    ((isComputableRIRat_def L c totalVariationRat).mpr ⟨hc, hri⟩)
  rw [ae_miTwoPointMeasure_iff] at hae
  have hrat : totalVariationRat (NonemptyWord.ofFn (miWitnessU L)) =
      totalVariationRat (NonemptyWord.ofFn (miWitnessV hL)) := by
    dsimp only [id] at hae
    rw [hae.1, hae.2, extremumStack_miWitnessU_eq_miWitnessV hL]
  have hreal : totalVariationReal (NonemptyWord.ofFn (miWitnessU L)) =
      totalVariationReal (NonemptyWord.ofFn (miWitnessV hL)) := by
    rw [← coe_totalVariationRat, ← coe_totalVariationRat, hrat]
  rw [totalVariationReal_def, totalVariationReal_def] at hreal
  exact totalVariationGrid_miWitnessU_ne_miWitnessV hL
    (Nat.cast_injective (mul_right_cancel₀ (gridStep_pos (by omega)).ne' hreal))

/-- Repaired wiping-out sufficiency predicate `IsRSufficientWip`: `S` determines every
computable stack-factorizable rational functional `IsComputableRIWipRat L c F`. -/
def IsRSufficientWip {L n : ℕ} {Ω σ : Type*} [MeasurableSpace Ω] [MeasurableSpace σ]
    (u : Ω → Fin (n + 1) → PreisachGrid L) (S : Ω → σ) (P : Measure Ω) : Prop :=
  ∀ (c : Nat.Partrec.Code) (F : NonemptyWord (PreisachGrid L) → ℚ),
    IsComputableRIWipRat L c F →
      ∃ ψ : σ → ℚ, Measurable ψ ∧ ∀ᵐ ω ∂P, F (NonemptyWord.ofFn (u ω)) = ψ (S ω)

/-- Definitional expansion of `IsRSufficientWip`. -/
theorem isRSufficientWip_def {L n : ℕ} {Ω σ : Type*} [MeasurableSpace Ω] [MeasurableSpace σ]
    (u : Ω → Fin (n + 1) → PreisachGrid L) (S : Ω → σ) (P : Measure Ω) :
    IsRSufficientWip u S P ↔
      ∀ (c : Nat.Partrec.Code) (F : NonemptyWord (PreisachGrid L) → ℚ),
        IsComputableRIWipRat L c F →
          ∃ ψ : σ → ℚ, Measurable ψ ∧ ∀ᵐ ω ∂P, F (NonemptyWord.ofFn (u ω)) = ψ (S ω) :=
  Iff.rfl

/-- Every `IsRSufficient` statistic is also `IsRSufficientWip`. -/
theorem IsRSufficient.isRSufficientWip {L n : ℕ} {Ω σ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace σ] {u : Ω → Fin (n + 1) → PreisachGrid L} {S : Ω → σ} {P : Measure Ω}
    (hsuff : IsRSufficient u S P) : IsRSufficientWip u S P := fun c F hF ↦ by
  obtain ⟨hc, hF_st⟩ := (isComputableRIWipRat_def L c F).mp hF
  exact hsuff c F ((isComputableRIRat_def L c F).mpr ⟨hc, hF_st.isRateIndependent⟩)

/-- Repaired Remark 6.4: the terminal extremum stack is `IsRSufficientWip` for every sequence
and every measure `P`. -/
theorem isRSufficientWip_stack {L n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (u : Ω → Fin (n + 1) → PreisachGrid L) (P : Measure Ω) :
    IsRSufficientWip u (fun ω ↦ extremumStack (NonemptyWord.ofFn (u ω))) P := by
  intro c F hF
  obtain ⟨_, hF_st⟩ := (isComputableRIWipRat_def L c F).mp hF
  refine ⟨fun s ↦ F s.canonicalWord, fun _ _ ↦ trivial, Filter.Eventually.of_forall fun ω ↦ ?_⟩
  exact Rat.cast_injective (hF_st.eq_canonicalWord (NonemptyWord.ofFn (u ω)))

end RSufficiency

/-! ### 4. Theorem 6.5 and Corollary 6.6 -/

section ShannonMinimalityAndUniqueness

private def indicatorRat (L : ℕ) (p : PreisachGrid L × PreisachGrid L)
    (w : NonemptyWord (PreisachGrid L)) : ℚ :=
  if stackIndicatorBool L p w then 1 else 0

private theorem computable_indicatorRat (L : ℕ) (p : PreisachGrid L × PreisachGrid L) :
    Computable (indicatorRat L p) :=
  (Computable.cond (primrec_stackIndicatorBool L p).to_comp
    (Computable.const (1 : ℚ)) (Computable.const (0 : ℚ))).of_eq fun w ↦ by
    dsimp only [indicatorRat]; cases stackIndicatorBool L p w <;> rfl

private theorem isComputableRIWipRat_indicatorRat (L : ℕ) (p : PreisachGrid L × PreisachGrid L) :
    ∃ c : Nat.Partrec.Code, IsComputableRIWipRat L c (indicatorRat L p) := by
  obtain ⟨c, hc⟩ := exists_code_of_computable_rat (computable_indicatorRat L p)
  have hF : IsStackFactorizable (fun w ↦ (indicatorRat L p w : ℝ)) := by
    have heq : (fun w ↦ (indicatorRat L p w : ℝ)) = stackIndicator L p := by
      ext w; dsimp only [indicatorRat]; rw [stackIndicator_def]; split_ifs <;> simp
    rw [heq]; exact isStackFactorizable_stackIndicator L p
  exact ⟨c, (isComputableRIWipRat_def L c (indicatorRat L p)).mpr ⟨hc, hF⟩⟩

/-- Measurable stack reconstruction from any `IsRSufficientWip` statistic via the finite
indicator family `stackIndicatorBool` and `Dynamics.stackOfIndicators`. -/
theorem exists_measurable_stack_of_isRSufficientWip {L n : ℕ} {Ω σ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace σ]
    {P : Measure Ω} {u : Ω → Fin (n + 1) → PreisachGrid L} {S : Ω → σ}
    (hsuff : IsRSufficientWip u S P) :
    ∃ Φ : σ → ExtremumStack (PreisachGrid L), Measurable Φ ∧
      ∀ᵐ ω ∂P, extremumStack (NonemptyWord.ofFn (u ω)) = Φ (S ω) := by
  have hfam : ∀ p : PreisachGrid L × PreisachGrid L, ∃ ψ : σ → ℚ, Measurable ψ ∧
      ∀ᵐ ω ∂P, indicatorRat L p (NonemptyWord.ofFn (u ω)) = ψ (S ω) := fun p ↦ by
    obtain ⟨c, hRI⟩ := isComputableRIWipRat_indicatorRat L p
    exact hsuff c (indicatorRat L p) hRI
  choose ψ hψ_meas hψ_ae using hfam
  let χ : σ → (PreisachGrid L × PreisachGrid L → Bool) := fun s p ↦ decide (ψ p s = 1)
  have hχ_meas : Measurable χ := by
    refine Measurable.of_eval fun p ↦ ?_
    have heq : (fun s ↦ χ s p) = by
        classical exact fun s ↦ if ψ p s = 1 then true else false := by
      funext s; dsimp only [χ]; simp
    rw [heq]
    classical
    exact Measurable.ite ((hψ_meas p) (measurableSet_singleton 1))
      measurable_const measurable_const
  let decodeS : (PreisachGrid L × PreisachGrid L → Bool) → ExtremumStack (PreisachGrid L) :=
    fun c ↦ (stackOfIndicators c).getD (ExtremumStack.singleton (PreisachGrid.zero L))
  let Φ : σ → ExtremumStack (PreisachGrid L) := fun s ↦ decodeS (χ s)
  have hΦ_meas : Measurable Φ := (measurable_of_finite_domain decodeS).comp hχ_meas
  have hae_all : ∀ᵐ ω ∂P, ∀ p : PreisachGrid L × PreisachGrid L,
      indicatorRat L p (NonemptyWord.ofFn (u ω)) = ψ p (S ω) :=
    Filter.eventually_all.mpr hψ_ae
  refine ⟨Φ, hΦ_meas, hae_all.mono fun ω hω ↦ ?_⟩
  have hχ_eq : χ (S ω) = fun p ↦ decide (p ∈ (extremumStack (NonemptyWord.ofFn (u ω))).pairs) := by
    ext p
    have hp := hω p
    dsimp only [χ, indicatorRat] at hp ⊢
    rw [stackIndicatorBool_def] at hp
    by_cases hmem : p ∈ (extremumStack (NonemptyWord.ofFn (u ω))).pairs
    · simp only [hmem, decide_true, ↓reduceIte] at hp
      simp [hmem, ← hp]
    · simp only [hmem, decide_false, Bool.false_eq_true, ↓reduceIte] at hp
      simp [hmem, ← hp]
  dsimp only [Φ, decodeS]
  rw [hχ_eq, stackOfIndicators_pairs, Option.getD_some]

/-- Repaired Theorem 6.5 (`\label{thm:minimal}`, lines 1019–1045): `extremumStack` minimizes
`mutualInfoRV u S P` among all `IsRSufficientWip` statistics `S`. -/
theorem shannon_minimality_wip {L n : ℕ} {Ω σ : Type*} [MeasurableSpace Ω] [MeasurableSpace σ]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {u : Ω → Fin (n + 1) → PreisachGrid L} {S : Ω → σ}
    (hu : AEMeasurable u P) (hS : AEMeasurable S P) (hsuff : IsRSufficientWip u S P) :
    mutualInfoRV u (fun ω ↦ extremumStack (NonemptyWord.ofFn (u ω))) P ≤ mutualInfoRV u S P := by
  obtain ⟨Φ, hΦ, hae⟩ := exists_measurable_stack_of_isRSufficientWip hsuff
  have hmap : P.map (fun ω ↦ (u ω, extremumStack (NonemptyWord.ofFn (u ω)))) =
      P.map (fun ω ↦ (u ω, (Φ ∘ S) ω)) :=
    Measure.map_congr (hae.mono fun ω hω ↦ Prod.ext rfl hω)
  rw [mutualInfoRV_def, hmap, ← mutualInfoRV_def]
  exact mutualInfoRV_comp_le hu hS measurable_id hΦ

/-- Theorem 6.5 (`\label{thm:minimal}`, lines 1019–1045): for every `IsRSufficient` statistic
`S`, `MI(u; stack(u)) ≤ MI(u; S)`. -/
theorem shannon_minimality {L n : ℕ} {Ω σ : Type*} [MeasurableSpace Ω] [MeasurableSpace σ]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {u : Ω → Fin (n + 1) → PreisachGrid L} {S : Ω → σ}
    (hu : AEMeasurable u P) (hS : AEMeasurable S P) (hsuff : IsRSufficient u S P) :
    mutualInfoRV u (fun ω ↦ extremumStack (NonemptyWord.ofFn (u ω))) P ≤ mutualInfoRV u S P :=
  shannon_minimality_wip hu hS hsuff.isRSufficientWip

/-- Repaired Corollary 6.6 (`\label{cor:unique}`, lines 1047–1061): any `IsRSufficientWip`
statistic `S = g ∘ u` attaining `MI(u; S) = MI(u; stack(u))` determines and is determined by
`extremumStack` $P$-a.e. via measurable maps. -/
theorem shannon_uniqueness_wip {L n : ℕ} {Ω σ : Type*} [MeasurableSpace Ω] [MeasurableSpace σ]
    [MeasurableSingletonClass σ] {P : Measure Ω} [IsProbabilityMeasure P]
    {u : Ω → Fin (n + 1) → PreisachGrid L} {g : (Fin (n + 1) → PreisachGrid L) → σ}
    (hu : AEMeasurable u P) (hsuff : IsRSufficientWip u (g ∘ u) P)
    (hmi : mutualInfoRV u (g ∘ u) P =
      mutualInfoRV u (fun ω ↦ extremumStack (NonemptyWord.ofFn (u ω))) P) :
    (∃ Φ : σ → ExtremumStack (PreisachGrid L), Measurable Φ ∧
      ∀ᵐ ω ∂P, extremumStack (NonemptyWord.ofFn (u ω)) = Φ ((g ∘ u) ω)) ∧
    (∃ Ψ : ExtremumStack (PreisachGrid L) → σ, Measurable Ψ ∧
      ∀ᵐ ω ∂P, (g ∘ u) ω = Ψ (extremumStack (NonemptyWord.ofFn (u ω)))) := by
  obtain ⟨Φ, hΦ, hae_Φ⟩ := exists_measurable_stack_of_isRSufficientWip hsuff
  refine ⟨⟨Φ, hΦ, hae_Φ⟩, ?_⟩
  classical
  let sFn : (Fin (n + 1) → PreisachGrid L) → ExtremumStack (PreisachGrid L) :=
    fun x ↦ extremumStack (NonemptyWord.ofFn x)
  let gR : (Fin (n + 1) → PreisachGrid L) → Set.range g := Set.rangeFactorization g
  have hmi_S' : mutualInfoRV u (gR ∘ u) P = mutualInfoRV u (sFn ∘ u) P :=
    (mutualInfoRV_comp_rangeFactorization hu hu g).symm.trans hmi
  obtain ⟨Ψ', _, hae_Ψ'⟩ := uniqueness_entropy_step hu (measurable_of_finite_domain sFn)
    (measurable_of_finite_domain gR) (measurable_of_finite_domain (Φ ∘ Subtype.val))
    hae_Φ hmi_S'
  refine ⟨Subtype.val ∘ Ψ', fun _ _ ↦ trivial, hae_Ψ'.mono fun ω hω ↦ ?_⟩
  exact congrArg Subtype.val hω

/-- Corollary 6.6 (`\label{cor:unique}`, lines 1047–1061): if `S = g ∘ u` is `IsRSufficient` and
attains `MI(u; S) = MI(u; stack(u))`, then `S` and `stack(u)` are measurable functions of each
other $P$-a.e. -/
theorem shannon_uniqueness {L n : ℕ} {Ω σ : Type*} [MeasurableSpace Ω] [MeasurableSpace σ]
    [MeasurableSingletonClass σ] {P : Measure Ω} [IsProbabilityMeasure P]
    {u : Ω → Fin (n + 1) → PreisachGrid L} {g : (Fin (n + 1) → PreisachGrid L) → σ}
    (hu : AEMeasurable u P) (hsuff : IsRSufficient u (g ∘ u) P)
    (hmi : mutualInfoRV u (g ∘ u) P =
      mutualInfoRV u (fun ω ↦ extremumStack (NonemptyWord.ofFn (u ω))) P) :
    (∃ Φ : σ → ExtremumStack (PreisachGrid L), Measurable Φ ∧
      ∀ᵐ ω ∂P, extremumStack (NonemptyWord.ofFn (u ω)) = Φ ((g ∘ u) ω)) ∧
    (∃ Ψ : ExtremumStack (PreisachGrid L) → σ, Measurable Ψ ∧
      ∀ᵐ ω ∂P, (g ∘ u) ω = Ψ (extremumStack (NonemptyWord.ofFn (u ω)))) :=
  shannon_uniqueness_wip hu hsuff.isRSufficientWip hmi

/-- Corollary 6.6 when `S` agrees $P$-a.e. with a function `g ∘ u`. -/
theorem shannon_uniqueness_ae {L n : ℕ} {Ω σ : Type*} [MeasurableSpace Ω] [MeasurableSpace σ]
    [MeasurableSingletonClass σ] {P : Measure Ω} [IsProbabilityMeasure P]
    {u : Ω → Fin (n + 1) → PreisachGrid L} {S : Ω → σ}
    (hu : AEMeasurable u P) (hSu : ∃ g : (Fin (n + 1) → PreisachGrid L) → σ,
      ∀ᵐ ω ∂P, S ω = g (u ω)) (hsuff : IsRSufficient u S P)
    (hmi : mutualInfoRV u S P =
      mutualInfoRV u (fun ω ↦ extremumStack (NonemptyWord.ofFn (u ω))) P) :
    (∃ Φ : σ → ExtremumStack (PreisachGrid L), Measurable Φ ∧
      ∀ᵐ ω ∂P, extremumStack (NonemptyWord.ofFn (u ω)) = Φ (S ω)) ∧
    (∃ Ψ : ExtremumStack (PreisachGrid L) → σ, Measurable Ψ ∧
      ∀ᵐ ω ∂P, S ω = Ψ (extremumStack (NonemptyWord.ofFn (u ω)))) := by
  obtain ⟨g, hg⟩ := hSu
  have hsuff_g : IsRSufficient u (g ∘ u) P := fun c F hRI ↦ by
    obtain ⟨ψ, hψ, hae⟩ := hsuff c F hRI
    exact ⟨ψ, hψ, hg.mp (hae.mono fun ω h1 h2 ↦ by rw [h1, h2]; rfl)⟩
  have hmap_S : P.map (fun ω ↦ (u ω, S ω)) = P.map (fun ω ↦ (u ω, (g ∘ u) ω)) :=
    Measure.map_congr (hg.mono fun ω hω ↦ Prod.ext rfl hω)
  have hmi_g : mutualInfoRV u (g ∘ u) P =
      mutualInfoRV u (fun ω ↦ extremumStack (NonemptyWord.ofFn (u ω))) P := by
    rwa [mutualInfoRV_def, ← hmap_S, ← mutualInfoRV_def]
  obtain ⟨⟨Φ, hΦ, h1⟩, ⟨Ψ, hΨ, h2⟩⟩ := shannon_uniqueness hu hsuff_g hmi_g
  refine ⟨⟨Φ, hΦ, hg.mp (h1.mono fun ω h1ω h2ω ↦ by rw [h1ω, h2ω]; rfl)⟩,
    ⟨Ψ, hΨ, hg.mp (h2.mono fun ω h1ω h2ω ↦ by rw [h2ω, ← h1ω]; rfl)⟩⟩

/-- Non-degenerate joint witness for `IsRSufficient`, `IsRSufficientWip`, `shannon_minimality`,
and `shannon_uniqueness`: for `2 ≤ L`, on `Fin 4 → PreisachGrid L` with uniform mass on
`{![0, 1, 0, 0], ![0, 1, 0, 1/L]}` (depth-1 vs. depth-2 stacks), the canonical stack is
`IsRSufficient`, attains `MI > 0`, and satisfies equality in Shannon minimality. -/
theorem exists_nondegenerate_shannon_minimality_and_uniqueness {L : ℕ} (hL : 2 ≤ L) :
    ∃ (P : Measure (Fin 4 → PreisachGrid L)) (_ : IsProbabilityMeasure P),
      let stack : (Fin 4 → PreisachGrid L) → ExtremumStack (PreisachGrid L) :=
        fun u ↦ extremumStack (NonemptyWord.ofFn u)
      IsRSufficient id stack P ∧ IsRSufficientWip id stack P ∧
      0 < mutualInfoRV id stack P ∧ mutualInfoRV id stack P = ENNReal.ofReal (Real.log 2) := by
  let z := PreisachGrid.zero L
  let o := PreisachGrid.one L
  let u₀ : Fin 4 → PreisachGrid L := ![z, o, z, z]
  let u₁ : Fin 4 → PreisachGrid L := ![z, o, z, ⟨1, by omega⟩]
  let P : Measure (Fin 4 → PreisachGrid L) :=
    (2⁻¹ : ℝ≥0) • Measure.dirac u₀ + (2⁻¹ : ℝ≥0) • Measure.dirac u₁
  let _ : IsProbabilityMeasure P := ⟨by
    rw [add_apply, smul_apply, smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Measure.dirac_apply' _ MeasurableSet.univ]
    simp [ENNReal.smul_def, ENNReal.inv_two_add_inv_two]⟩
  have hne : u₀ ≠ u₁ := fun h ↦ by
    have hi := congrArg PreisachGrid.index (congrFun h 3)
    simp [u₀, u₁, z] at hi
  let stack : (Fin 4 → PreisachGrid L) → ExtremumStack (PreisachGrid L) :=
    fun u ↦ extremumStack (NonemptyWord.ofFn u)
  have hcur0 : (stack u₀).currentLevel = z := by
    simp [stack, u₀, z]
  have hcur1 : (stack u₁).currentLevel = ⟨1, by omega⟩ := by
    simp [stack, u₁]
  have hstack_ne : stack u₀ ≠ stack u₁ := fun h ↦ by
    have hc := congrArg ExtremumStack.currentLevel h
    rw [hcur0, hcur1] at hc
    have hi := congrArg PreisachGrid.index hc
    simp [z] at hi
  have hsuff : IsRSufficient id stack P := fun _ F _ ↦ by
    classical
    let ψ : ExtremumStack (PreisachGrid L) → ℚ := fun s ↦
      if s = stack u₀ then F (NonemptyWord.ofFn u₀) else F (NonemptyWord.ofFn u₁)
    refine ⟨ψ, fun _ _ ↦ trivial, ?_⟩
    rw [ae_twoPointDirac_iff]
    exact ⟨by simp [ψ], by simp [ψ, hstack_ne.symm]⟩
  have hval : mutualInfoRV id stack P = ENNReal.ofReal (Real.log 2) :=
    mutualInfoRV_twoPoint_eq_log_two hne stack hstack_ne
  have hpos : 0 < mutualInfoRV id stack P := by
    rw [hval, pos_iff_ne_zero]; exact ENNReal.ofReal_ne_zero_iff.mpr (Real.log_pos (by norm_num))
  exact ⟨P, inferInstance, hsuff, hsuff.isRSufficientWip, hpos, hval⟩

end ShannonMinimalityAndUniqueness

end Papers.arxiv_2606_05245

end
