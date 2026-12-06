module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yassine El Gantouh, Jun Zheng, Guchuan Zhu,
   Dingshi Li, "A Spectral-based ISS small-gain theorem for boundary control systems with
   infinite couplings", arXiv:2604.11031v1, https://arxiv.org/abs/2604.11031. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Semigroups.Spectral
public import Papers.arxiv_2604_11031.ExtrapolatedInputMaps

import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

/-!
# Admissibility Lifting, Infinite-Time and Zero-Class Admissibility, and Continuity

This module upgrades Weiss $L^p$-admissibility via the closed graph theorem to bounded linear
maps `liftedInputMapCLM`, develops admissibility constants, infinite-time and zero-class
admissibility, and proves continuity on $[0, \infty)$ of mild solutions under standard Lean
axioms.

## Main declarations

- **Lifted input maps and admissibility constants**: `liftedInputMapCLM`, `liftedInputMap`,
  `admissibilityConst`, `norm_liftedInputMap_le`, `admissibilityConst_mono`,
  `admissibilityConst_add_le`.
- **Infinite-time and zero-class admissibility**: `IsInfiniteTimeLpAdmissible`,
  `infiniteTimeConst`, `IsZeroClassLpAdmissible`,
  `IsLpAdmissible.isInfiniteTimeLpAdmissible_of_growthBound_lt_zero`,
  `IsLpAdmissible.isZeroClassLpAdmissible_of_lt`.
- **Mild solutions and continuity**: `mildSolution`,
  `IsLpAdmissible.continuousOn_liftedInputMap_of_ne_top`,
  `IsZeroClassLpAdmissible.continuousOn_liftedInputMap`,
  `IsLpAdmissible.continuousOn_mildSolution`, `IsZeroClassLpAdmissible.continuousOn_mildSolution`.

## Source correspondence

Reference: `Yassine_ISS.tex`, Section 2.2, Definition 2.1, Remark 2.1, Definition 2.2, and
Remark 2.2.
-/

public section

noncomputable section

open Filter Set Topology MeasureTheory TauCeti.Semigroups
open scoped NNReal ENNReal

namespace Papers.arxiv_2604_11031

section Admissibility

section AdmissibilityComplete

variable {X Y U : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]

/-- Closed-graph upgrade of Weiss $L^p$-admissibility: the unique $X$-valued lift of $\Phi_t^A$ is
a continuous linear map `Lp Y p posRayMeasure →L[ℝ] X`. -/
def liftedInputMapCLM {T : StronglyContinuousSemigroup X} {B : Y →L[ℝ] ExtrapolationSpace T}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hadm : IsLpAdmissible T B p) (t : ℝ) :
    Lp Y p posRayMeasure →L[ℝ] X :=
  if ht : 0 < t then
    let g : Lp Y p posRayMeasure →ₗ[ℝ] X :=
      { toFun := fun v ↦ (hadm t ht v).choose
        map_add' := fun u w ↦ ExtrapolationSpace.embed_injective T <| by
          rw [map_add, (hadm t ht (u + w)).choose_spec, (hadm t ht u).choose_spec,
            (hadm t ht w).choose_spec, ← inputMapCLM_apply T B p t,
            ← inputMapCLM_apply T B p t, ← inputMapCLM_apply T B p t, map_add]
        map_smul' := fun c u ↦ ExtrapolationSpace.embed_injective T <| by
          rw [map_smul, (hadm t ht (c • u)).choose_spec, (hadm t ht u).choose_spec,
            ← inputMapCLM_apply T B p t, ← inputMapCLM_apply T B p t, map_smul, RingHom.id_apply] }
    ContinuousLinearMap.ofSeqClosedGraph (g := g) fun u v x hu hx ↦
      ExtrapolationSpace.embed_injective T <| by
        have h1 : Tendsto (fun n ↦ ExtrapolationSpace.embed T (g (u n))) atTop
            (𝓝 (ExtrapolationSpace.embed T x)) :=
          ((ExtrapolationSpace.embed T).continuous.tendsto x).comp hx
        have h2 : Tendsto (fun n ↦ ExtrapolationSpace.embed T (g (u n))) atTop
            (𝓝 (inputMapCLM T B p t v)) := by
          have heq : (fun n ↦ ExtrapolationSpace.embed T (g (u n))) =
              fun n ↦ inputMapCLM T B p t (u n) :=
            funext fun n ↦ (hadm t ht (u n)).choose_spec.trans
              (inputMapCLM_apply T B p t (u n)).symm
          rw [heq]; exact ((inputMapCLM T B p t).continuous.tendsto v).comp hu
        exact (tendsto_nhds_unique h1 h2).trans
          ((inputMapCLM_apply T B p t v).trans (hadm t ht v).choose_spec.symm)
  else 0

theorem embed_liftedInputMapCLM {T : StronglyContinuousSemigroup X}
    {B : Y →L[ℝ] ExtrapolationSpace T} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hadm : IsLpAdmissible T B p) (t : ℝ) (v : Lp Y p posRayMeasure) :
    ExtrapolationSpace.embed T (liftedInputMapCLM hadm t v) = inputMap T B t v := by
  rw [liftedInputMapCLM]; split_ifs with ht
  · exact (hadm t ht v).choose_spec
  · rw [zero_apply, map_zero, inputMap_of_nonpos T B (not_lt.mp ht)]

@[simp]
theorem liftedInputMapCLM_of_nonpos {T : StronglyContinuousSemigroup X}
    {B : Y →L[ℝ] ExtrapolationSpace T} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hadm : IsLpAdmissible T B p) {t : ℝ} (ht : t ≤ 0) :
    liftedInputMapCLM hadm t = 0 := dite_eq_right (not_lt.mpr ht)

/-- Lifted $X$-valued input map evaluated on a locally $L^p$ control via truncation to $(0, t]$. -/
def liftedInputMap {T : StronglyContinuousSemigroup X} {B : Y →L[ℝ] ExtrapolationSpace T}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hadm : IsLpAdmissible T B p) (t : ℝ)
    {v : ℝ → Y} (hv : MemLpLoc p v) : X :=
  liftedInputMapCLM hadm t (truncateToPosRayLp hv t)

theorem liftedInputMap_def {T : StronglyContinuousSemigroup X} {B : Y →L[ℝ] ExtrapolationSpace T}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hadm : IsLpAdmissible T B p) (t : ℝ)
    {v : ℝ → Y} (hv : MemLpLoc p v) :
    liftedInputMap hadm t hv = liftedInputMapCLM hadm t (truncateToPosRayLp hv t) := by rfl

@[simp]
theorem embed_liftedInputMap {T : StronglyContinuousSemigroup X}
    {B : Y →L[ℝ] ExtrapolationSpace T} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hadm : IsLpAdmissible T B p) (t : ℝ) {v : ℝ → Y} (hv : MemLpLoc p v) :
    ExtrapolationSpace.embed T (liftedInputMap hadm t hv) = inputMap T B t v :=
  (embed_liftedInputMapCLM hadm t (truncateToPosRayLp hv t)).trans
    (inputMap_truncateToPosRayLp T B hv t)

theorem liftedInputMap_coe_lp {T : StronglyContinuousSemigroup X}
    {B : Y →L[ℝ] ExtrapolationSpace T} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hadm : IsLpAdmissible T B p) (t : ℝ) (v : Lp Y p posRayMeasure) :
    liftedInputMap hadm t (lp_memLpLoc v) = liftedInputMapCLM hadm t v :=
  ExtrapolationSpace.embed_injective T <|
    (embed_liftedInputMap hadm t (lp_memLpLoc v)).trans (embed_liftedInputMapCLM hadm t v).symm

@[simp]
theorem liftedInputMap_of_nonpos {T : StronglyContinuousSemigroup X}
    {B : Y →L[ℝ] ExtrapolationSpace T} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hadm : IsLpAdmissible T B p) {t : ℝ} (ht : t ≤ 0) {v : ℝ → Y} (hv : MemLpLoc p v) :
    liftedInputMap hadm t hv = 0 := by
  rw [liftedInputMap_def, liftedInputMapCLM_of_nonpos hadm ht, zero_apply]

/-- Minimal finite-horizon $L^p$-admissibility constant
$c_p(t) := \|\Phi_t^A\|_{\mathcal{L}(L^p(\mathbb{R}_+; Y), X)}$. -/
def admissibilityConst {T : StronglyContinuousSemigroup X} {B : Y →L[ℝ] ExtrapolationSpace T}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hadm : IsLpAdmissible T B p) (t : ℝ) : ℝ :=
  ‖liftedInputMapCLM hadm t‖

theorem admissibilityConst_def {T : StronglyContinuousSemigroup X}
    {B : Y →L[ℝ] ExtrapolationSpace T} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hadm : IsLpAdmissible T B p) (t : ℝ) :
    admissibilityConst hadm t = ‖liftedInputMapCLM hadm t‖ := by rfl

theorem admissibilityConst_nonneg {T : StronglyContinuousSemigroup X}
    {B : Y →L[ℝ] ExtrapolationSpace T} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hadm : IsLpAdmissible T B p) (t : ℝ) : 0 ≤ admissibilityConst hadm t := norm_nonneg _

@[simp]
theorem admissibilityConst_of_nonpos {T : StronglyContinuousSemigroup X}
    {B : Y →L[ℝ] ExtrapolationSpace T} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hadm : IsLpAdmissible T B p) {t : ℝ} (ht : t ≤ 0) :
    admissibilityConst hadm t = 0 := by
  rw [admissibilityConst_def, liftedInputMapCLM_of_nonpos hadm ht, norm_zero]

/-- **Causality and finite-horizon norm bound** (Remark 2.1(i)):
$\|\Phi_t^A v\|_X \le c_p(t) \|v\|_{L^p(0, t; Y)}$. -/
theorem norm_liftedInputMap_le {T : StronglyContinuousSemigroup X}
    {B : Y →L[ℝ] ExtrapolationSpace T} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hadm : IsLpAdmissible T B p) (t : ℝ) {v : ℝ → Y} (hv : MemLpLoc p v) :
    ‖liftedInputMap hadm t hv‖ ≤ admissibilityConst hadm t * lpNormOn p t v := by
  rw [liftedInputMap_def, admissibilityConst_def, ← norm_truncateToPosRayLp hv t]
  exact (liftedInputMapCLM hadm t).le_opNorm (truncateToPosRayLp hv t)

/-- $X$-valued cocycle identity for `liftedInputMap`:
$\Phi_{t + h}^A v = T(h) \Phi_t^A v + \Phi_h^A(v(\cdot + t))$ for $t, h \ge 0$. -/
theorem liftedInputMap_add_time {T : StronglyContinuousSemigroup X}
    {B : Y →L[ℝ] ExtrapolationSpace T} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hadm : IsLpAdmissible T B p) {t h : ℝ} (ht : 0 ≤ t) (hh : 0 ≤ h)
    {v : ℝ → Y} (hv : MemLpLoc p v) :
    liftedInputMap hadm (t + h) hv =
      T.realOperator h (liftedInputMap hadm t hv) + liftedInputMap hadm h (hv.shift ht) := by
  apply ExtrapolationSpace.embed_injective T
  rw [map_add, embed_liftedInputMap, embed_liftedInputMap,
    T.realOperator_def, ← ExtrapolationSpace.semigroup_apply_embed,
    ← (ExtrapolationSpace.semigroup T).realOperator_def, embed_liftedInputMap]
  exact inputMap_add_time T B ht hh hv

/-- Monotonicity of `admissibilityConst hadm`. -/
theorem admissibilityConst_mono {T : StronglyContinuousSemigroup X}
    {B : Y →L[ℝ] ExtrapolationSpace T} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hadm : IsLpAdmissible T B p) : Monotone (admissibilityConst hadm) := by
  intro t₁ t₂ hle
  rcases le_or_gt t₁ 0 with ht₁ | ht₁
  · rw [admissibilityConst_of_nonpos hadm ht₁]; exact admissibilityConst_nonneg hadm t₂
  refine ContinuousLinearMap.opNorm_le_bound _ (admissibilityConst_nonneg hadm t₂) fun v ↦ ?_
  let h : ℝ := t₂ - t₁
  have hh : 0 ≤ h := sub_nonneg.mpr hle
  let w : Lp Y p posRayMeasure := extendZeroLeftLp v hh
  let wf : ℝ → Y := w
  let vf : ℝ → Y := v
  have hc := inputMap_add_time T B hh ht₁.le (lp_memLpLoc w)
  rw [show h + t₁ = t₂ by dsimp [h]; ring] at hc
  have hw_ae : wf =ᵐ[posRayMeasure] Set.indicator (Set.Ioi h) (fun s : ℝ ↦ vf (s - h)) :=
    coeFn_extendZeroLeftLp v hh
  have hw_zero : inputMap T B h wf = 0 := by
    refine (inputMap_congr_ae_intervalMeasure T B h ?_).trans (inputMap_zero_fun T B h)
    rw [intervalMeasure_eq_posRayMeasure_restrict]
    filter_upwards [ae_restrict_of_ae hw_ae, ae_restrict_mem measurableSet_Ioc] with s hs hsmem
    rw [hs, Set.indicator_of_notMem (not_lt.mpr hsmem.2)]; rfl
  have hw_shift : inputMap T B t₁ (fun s ↦ wf (s + h)) = inputMap T B t₁ vf := by
    refine inputMap_congr_ae_intervalMeasure T B t₁ ?_
    rw [intervalMeasure_def]
    have hw_ae_vol : wf =ᵐ[volume.restrict (Set.Ioi 0)]
        Set.indicator (Set.Ioi h) (fun s : ℝ ↦ vf (s - h)) := by
      simpa [posRayMeasure_def] using hw_ae
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioi] at hw_ae_vol
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [(quasiMeasurePreserving_add_right volume h).ae hw_ae_vol] with s hs hsmem
    rw [hs (by simp only [Set.mem_Ioi]; linarith [hsmem.1]),
      Set.indicator_of_mem (by simp only [Set.mem_Ioi]; linarith [hsmem.1]), add_sub_cancel_right]
  rw [hw_zero, map_zero, zero_add, hw_shift] at hc
  have hlifted : liftedInputMapCLM hadm t₁ v = liftedInputMapCLM hadm t₂ w :=
    ExtrapolationSpace.embed_injective T
      ((embed_liftedInputMapCLM hadm t₁ v).trans (hc.symm.trans
        (embed_liftedInputMapCLM hadm t₂ w).symm))
  have hnorm_w : ‖w‖ = ‖v‖ := by
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hw_ae,
      eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioi.nullMeasurableSet,
      show (fun s : ℝ ↦ vf (s - h)) = vf ∘ fun s ↦ s + -h by ext s; simp [sub_eq_add_neg],
      eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable v)
        (measurePreserving_sub_right_posRay hh)]
  rw [hlifted, ← hnorm_w]; exact (liftedInputMapCLM hadm t₂).le_opNorm w

/-- Subadditivity-with-growth: $c_p(t + h) \le \|T(h)\| c_p(t) + c_p(h)$ for $t, h \ge 0$. -/
theorem admissibilityConst_add_le {T : StronglyContinuousSemigroup X}
    {B : Y →L[ℝ] ExtrapolationSpace T} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hadm : IsLpAdmissible T B p) {t h : ℝ} (ht : 0 ≤ t) (hh : 0 ≤ h) :
    admissibilityConst hadm (t + h) ≤
      ‖T.realOperator h‖ * admissibilityConst hadm t + admissibilityConst hadm h := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by
    positivity [admissibilityConst_nonneg hadm t, admissibilityConst_nonneg hadm h]) fun v ↦ ?_
  have hc : liftedInputMapCLM hadm (t + h) v =
      T.realOperator h (liftedInputMapCLM hadm t v) +
        liftedInputMapCLM hadm h (shiftLeftLp v ht) := by
    apply ExtrapolationSpace.embed_injective T
    rw [map_add, embed_liftedInputMapCLM, embed_liftedInputMapCLM,
      T.realOperator_def, ← ExtrapolationSpace.semigroup_apply_embed,
      ← (ExtrapolationSpace.semigroup T).realOperator_def, embed_liftedInputMapCLM,
      inputMap_congr_ae_posRay T B h (coeFn_shiftLeftLp v ht)]
    exact inputMap_add_time T B ht hh (lp_memLpLoc v)
  have hshift_le : ‖shiftLeftLp v ht‖ ≤ ‖v‖ := by
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (coeFn_shiftLeftLp v ht)]
    refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top v) ?_
    have hmp : MeasurePreserving (fun s : ℝ ↦ s + t) posRayMeasure
        (volume.restrict (Set.Ioi t)) := by
      refine ⟨measurable_add_const t, ?_⟩
      rw [posRayMeasure_def]; ext A hA
      rw [Measure.map_apply (measurable_add_const t) hA, Measure.restrict_apply hA,
        Measure.restrict_apply (measurable_add_const t hA)]
      have hset : (fun s : ℝ ↦ s + t) ⁻¹' A ∩ Set.Ioi 0 =
          (fun s : ℝ ↦ s + t) ⁻¹' (A ∩ Set.Ioi t) := by
        ext s; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioi]
        exact ⟨fun ⟨h1, _⟩ ↦ ⟨h1, by linarith⟩, fun ⟨h1, _⟩ ↦ ⟨h1, by linarith⟩⟩
      rw [hset, measure_preimage_add_right]
    have hv_rest : AEStronglyMeasurable v (volume.restrict (Set.Ioi t)) :=
      (Lp.aestronglyMeasurable v).mono_measure <| by
        rw [posRayMeasure_def]; exact Measure.restrict_mono (Set.Ioi_subset_Ioi ht) le_rfl
    change eLpNorm ((v : ℝ → Y) ∘ fun s ↦ s + t) p posRayMeasure ≤ _
    rw [eLpNorm_comp_measurePreserving hv_rest hmp]
    exact eLpNorm_mono_measure v <| by
      rw [posRayMeasure_def]; exact Measure.restrict_mono (Set.Ioi_subset_Ioi ht) le_rfl
  rw [hc]
  calc ‖T.realOperator h (liftedInputMapCLM hadm t v) +
          liftedInputMapCLM hadm h (shiftLeftLp v ht)‖
      ≤ ‖T.realOperator h (liftedInputMapCLM hadm t v)‖ +
          ‖liftedInputMapCLM hadm h (shiftLeftLp v ht)‖ := norm_add_le _ _
    _ ≤ ‖T.realOperator h‖ * (admissibilityConst hadm t * ‖v‖) +
          admissibilityConst hadm h * ‖v‖ := by
        gcongr
        · exact ((T.realOperator h).le_opNorm _).trans
            (mul_le_mul_of_nonneg_left ((liftedInputMapCLM hadm t).le_opNorm v) (norm_nonneg _))
        · exact ((liftedInputMapCLM hadm h).le_opNorm _).trans
            (mul_le_mul_of_nonneg_left hshift_le (admissibilityConst_nonneg hadm h))
    _ = (‖T.realOperator h‖ * admissibilityConst hadm t + admissibilityConst hadm h) * ‖v‖ := by
        ring

/-- **Definition 2.2(1)**: Infinite-time $L^p$-admissibility of $(A, B)$. -/
@[expose] def IsInfiniteTimeLpAdmissible (T : StronglyContinuousSemigroup X)
    (B : Y →L[ℝ] ExtrapolationSpace T) (p : ℝ≥0∞) [Fact (1 ≤ p)] : Prop :=
  ∃ hadm : IsLpAdmissible T B p, BddAbove (Set.range (admissibilityConst hadm))

theorem isInfiniteTimeLpAdmissible_def (T : StronglyContinuousSemigroup X)
    (B : Y →L[ℝ] ExtrapolationSpace T) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsInfiniteTimeLpAdmissible T B p =
      ∃ hadm : IsLpAdmissible T B p, BddAbove (Set.range (admissibilityConst hadm)) := by rfl

@[simp, grind =]
theorem isInfiniteTimeLpAdmissible_iff (T : StronglyContinuousSemigroup X)
    (B : Y →L[ℝ] ExtrapolationSpace T) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsInfiniteTimeLpAdmissible T B p ↔
      ∃ hadm : IsLpAdmissible T B p, BddAbove (Set.range (admissibilityConst hadm)) := Iff.rfl

theorem IsInfiniteTimeLpAdmissible.isLpAdmissible {T : StronglyContinuousSemigroup X}
    {B : Y →L[ℝ] ExtrapolationSpace T} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hinf : IsInfiniteTimeLpAdmissible T B p) : IsLpAdmissible T B p := hinf.choose

/-- Infinite-time admissibility constant $\kappa_\infty := \sup_{t \in \mathbb{R}} c_p(t)$. -/
def infiniteTimeConst {T : StronglyContinuousSemigroup X} {B : Y →L[ℝ] ExtrapolationSpace T}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hinf : IsInfiniteTimeLpAdmissible T B p) : ℝ :=
  sSup (Set.range (admissibilityConst hinf.isLpAdmissible))

theorem admissibilityConst_le_infiniteTimeConst {T : StronglyContinuousSemigroup X}
    {B : Y →L[ℝ] ExtrapolationSpace T} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hinf : IsInfiniteTimeLpAdmissible T B p) (t : ℝ) :
    admissibilityConst hinf.isLpAdmissible t ≤ infiniteTimeConst hinf :=
  le_csSup hinf.choose_spec ⟨t, rfl⟩

theorem infiniteTimeConst_nonneg {T : StronglyContinuousSemigroup X}
    {B : Y →L[ℝ] ExtrapolationSpace T} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hinf : IsInfiniteTimeLpAdmissible T B p) : 0 ≤ infiniteTimeConst hinf :=
  (admissibilityConst_nonneg hinf.isLpAdmissible 0).trans
    (admissibilityConst_le_infiniteTimeConst hinf 0)

theorem norm_liftedInputMap_le_infiniteTimeConst {T : StronglyContinuousSemigroup X}
    {B : Y →L[ℝ] ExtrapolationSpace T} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hinf : IsInfiniteTimeLpAdmissible T B p) (t : ℝ) {v : ℝ → Y} (hv : MemLpLoc p v) :
    ‖liftedInputMap hinf.isLpAdmissible t hv‖ ≤ infiniteTimeConst hinf * lpNormOn p t v :=
  (norm_liftedInputMap_le hinf.isLpAdmissible t hv).trans
    (mul_le_mul_of_nonneg_right (admissibilityConst_le_infiniteTimeConst hinf t)
      (lpNormOn_nonneg p t v))

/-- **Definition 2.2(2)**: Zero-class $L^p$-admissibility of $(A, B)$. -/
@[expose] def IsZeroClassLpAdmissible (T : StronglyContinuousSemigroup X)
    (B : Y →L[ℝ] ExtrapolationSpace T) (p : ℝ≥0∞) [Fact (1 ≤ p)] : Prop :=
  ∃ hadm : IsLpAdmissible T B p, Tendsto (admissibilityConst hadm) (𝓝[>] 0) (𝓝 0)

theorem isZeroClassLpAdmissible_def (T : StronglyContinuousSemigroup X)
    (B : Y →L[ℝ] ExtrapolationSpace T) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsZeroClassLpAdmissible T B p =
      ∃ hadm : IsLpAdmissible T B p, Tendsto (admissibilityConst hadm) (𝓝[>] 0) (𝓝 0) := by rfl

@[simp, grind =]
theorem isZeroClassLpAdmissible_iff (T : StronglyContinuousSemigroup X)
    (B : Y →L[ℝ] ExtrapolationSpace T) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsZeroClassLpAdmissible T B p ↔
      ∃ hadm : IsLpAdmissible T B p, Tendsto (admissibilityConst hadm) (𝓝[>] 0) (𝓝 0) := Iff.rfl

theorem IsZeroClassLpAdmissible.isLpAdmissible {T : StronglyContinuousSemigroup X}
    {B : Y →L[ℝ] ExtrapolationSpace T} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hzc : IsZeroClassLpAdmissible T B p) : IsLpAdmissible T B p := hzc.choose

theorem IsZeroClassLpAdmissible.tendsto_admissibilityConst {T : StronglyContinuousSemigroup X}
    {B : Y →L[ℝ] ExtrapolationSpace T} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hzc : IsZeroClassLpAdmissible T B p) :
    Tendsto (admissibilityConst hzc.isLpAdmissible) (𝓝[>] 0) (𝓝 0) := hzc.choose_spec

/-- **Remark 2.2(i)**: If $\omega_0(T) < 0$, Weiss $L^p$-admissibility implies infinite-time
$L^p$-admissibility. -/
theorem IsLpAdmissible.isInfiniteTimeLpAdmissible_of_growthBound_lt_zero
    {T : StronglyContinuousSemigroup X} {B : Y →L[ℝ] ExtrapolationSpace T}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hadm : IsLpAdmissible T B p) (hω : T.growthBound < 0) :
    IsInfiniteTimeLpAdmissible T B p := by
  have hstab := T.isUniformlyExponentiallyStable_iff_growthBound_lt_zero.mpr hω
  obtain ⟨a, ha, M, hb⟩ := T.isUniformlyExponentiallyStable_iff.mp hstab
  obtain ⟨k, hk⟩ := exists_nat_gt (Real.log (2 * M) / a)
  let δ : ℝ := (k : ℝ) + 1
  have hδ_pos : 0 < δ := by positivity
  have hnorm_δ : ‖T.realOperator δ‖ ≤ 1 / 2 := by
    refine (hb.bound δ hδ_pos.le).trans ?_
    have hlog_lt : Real.log (2 * M) < a * δ := by
      have h1 : Real.log (2 * M) < (k : ℝ) * a := (div_lt_iff₀ ha).mp hk
      dsimp [δ]; linarith
    have h2M_pos : 0 < 2 * M := by linarith [hb.one_le]
    have hexp_gt : 2 * M < Real.exp (a * δ) := (Real.log_lt_iff_lt_exp h2M_pos).mp hlog_lt
    rw [show -a * δ = -(a * δ) by ring, Real.exp_neg, le_div_iff₀ two_pos]
    calc M * (Real.exp (a * δ))⁻¹ * 2 = (2 * M) / Real.exp (a * δ) := by ring
      _ ≤ 1 := div_le_one_of_le₀ hexp_gt.le (Real.exp_pos _).le
  have hind : ∀ n : ℕ, admissibilityConst hadm ((n : ℝ) * δ) ≤ 2 * admissibilityConst hadm δ := by
    intro n; induction n with
    | zero =>
      rw [Nat.cast_zero, zero_mul, admissibilityConst_of_nonpos hadm le_rfl]
      linarith [admissibilityConst_nonneg hadm δ]
    | succ m ih =>
      have hstep := admissibilityConst_add_le hadm (by positivity : 0 ≤ (m : ℝ) * δ) hδ_pos.le
      rw [show (m : ℝ) * δ + δ = ((m + 1 : ℕ) : ℝ) * δ by push_cast; ring] at hstep
      calc admissibilityConst hadm (((m + 1 : ℕ) : ℝ) * δ)
          ≤ ‖T.realOperator δ‖ * admissibilityConst hadm ((m : ℝ) * δ) +
              admissibilityConst hadm δ := hstep
        _ ≤ (1 / 2) * (2 * admissibilityConst hadm δ) + admissibilityConst hadm δ := by
            gcongr; exact admissibilityConst_nonneg hadm _
        _ = 2 * admissibilityConst hadm δ := by ring
  refine ⟨hadm, 2 * admissibilityConst hadm δ, ?_⟩
  rintro _ ⟨t, rfl⟩
  rcases le_or_gt t 0 with ht | ht
  · rw [admissibilityConst_of_nonpos hadm ht]; linarith [admissibilityConst_nonneg hadm δ]
  · obtain ⟨n, hn⟩ := exists_nat_gt (t / δ)
    exact (admissibilityConst_mono hadm (le_of_lt ((div_lt_iff₀ hδ_pos).mp hn))).trans (hind n)

/-- **Remark 2.2(ii)**: Hölder exponent upgrade — if $(A, B)$ is Weiss $L^p$-admissible and
$1 \le p < q \le \infty$, then $(A, B)$ is zero-class $L^q$-admissible. -/
theorem IsLpAdmissible.isZeroClassLpAdmissible_of_lt {T : StronglyContinuousSemigroup X}
    {B : Y →L[ℝ] ExtrapolationSpace T} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hadm : IsLpAdmissible T B p) (hpq : p < q) :
    IsZeroClassLpAdmissible T B q := by
  have hp_ne_top : p ≠ ⊤ := ne_top_of_lt hpq
  have hp_pos : 0 < p.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne' hp_ne_top
  set α : ℝ := 1 / p.toReal - 1 / q.toReal
  have hα_pos : 0 < α := by
    dsimp [α]
    rcases eq_or_ne q ⊤ with rfl | hq_top
    · simp only [ENNReal.toReal_top, div_zero, sub_zero]; exact div_pos one_pos hp_pos
    · exact sub_pos.mpr (one_div_lt_one_div_of_lt hp_pos
        ((ENNReal.toReal_lt_toReal hp_ne_top hq_top).mpr hpq))
  have hloc_q_to_p : ∀ v : Lp Y q posRayMeasure, MemLpLoc p v := fun v τ _ ↦
    ((lp_memLpLoc v).memLp_intervalMeasure τ).mono_exponent hpq.le
  have hadm_q : IsLpAdmissible T B q := fun t _ v ↦
    ⟨liftedInputMap hadm t (hloc_q_to_p v), embed_liftedInputMap hadm t (hloc_q_to_p v)⟩
  have hconst_bound : ∀ t : ℝ, 0 < t → t ≤ 1 →
      admissibilityConst hadm_q t ≤ admissibilityConst hadm 1 * t ^ α := by
    intro t ht ht1
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (admissibilityConst_nonneg hadm 1) (Real.rpow_nonneg ht.le α)) fun v ↦ ?_
    have heq : liftedInputMapCLM hadm_q t v = liftedInputMap hadm t (hloc_q_to_p v) :=
      ExtrapolationSpace.embed_injective T
        ((embed_liftedInputMapCLM hadm_q t v).trans
          (embed_liftedInputMap hadm t (hloc_q_to_p v)).symm)
    have hv_q := (lp_memLpLoc v).memLp_intervalMeasure t
    have hcmp := MeasureTheory.eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpq.le
      hv_q.aestronglyMeasurable
    rw [intervalMeasure_univ] at hcmp
    have hfin : eLpNorm v q (intervalMeasure t) * ENNReal.ofReal t ^ α ≠ ⊤ :=
      ENNReal.mul_ne_top hv_q.eLpNorm_ne_top
        (ENNReal.rpow_ne_top_of_nonneg hα_pos.le ENNReal.ofReal_ne_top)
    have hlp_le : lpNormOn p t v ≤ ‖v‖ * t ^ α := by
      calc lpNormOn p t v
          ≤ (eLpNorm v q (intervalMeasure t) * ENNReal.ofReal t ^ α).toReal :=
            ENNReal.toReal_mono hfin hcmp
        _ = lpNormOn q t v * t ^ α := by
            rw [ENNReal.toReal_mul, ← lpNormOn_def, ← ENNReal.toReal_rpow,
              ENNReal.toReal_ofReal ht.le]
        _ ≤ ‖v‖ * t ^ α := by gcongr; exact lpNormOn_coe_lp_le t v
    rw [heq]
    calc ‖liftedInputMap hadm t (hloc_q_to_p v)‖
        ≤ admissibilityConst hadm t * lpNormOn p t v := norm_liftedInputMap_le hadm t _
      _ ≤ admissibilityConst hadm 1 * (‖v‖ * t ^ α) :=
          mul_le_mul (admissibilityConst_mono hadm ht1) hlp_le
            (lpNormOn_nonneg p t v) (admissibilityConst_nonneg hadm 1)
      _ = (admissibilityConst hadm 1 * t ^ α) * ‖v‖ := by ring
  refine ⟨hadm_q, squeeze_zero' (g := fun t : ℝ ↦ admissibilityConst hadm 1 * t ^ α)
    (Eventually.of_forall fun t ↦ admissibilityConst_nonneg hadm_q t) ?_ ?_⟩
  · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht; exact hconst_bound t ht.1 ht.2
  · have htend : Tendsto (fun t : ℝ ↦ t ^ α) (𝓝[>] 0) (𝓝 0) :=
      ((Real.continuousAt_rpow_const 0 α (Or.inr hα_pos.le)).tendsto.mono_left
        nhdsWithin_le_nhds).trans (by rw [Real.zero_rpow hα_pos.ne'])
    simpa only [mul_zero] using htend.const_mul (admissibilityConst hadm 1)

/-- Mild state trajectory $z(t) = T(t) z_0 + \Phi_t^A(K u) \in X$. -/
def mildSolution {T : StronglyContinuousSemigroup X} {B : Y →L[ℝ] ExtrapolationSpace T}
    {K : U →L[ℝ] Y} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hadm : IsLpAdmissible T (B.comp K) p) (z₀ : X) {u : ℝ → U} (hu : MemLpLoc p u) (t : ℝ) : X :=
  T.realOperator t z₀ + liftedInputMap hadm t hu

omit [CompleteSpace Y] in
theorem mildSolution_def {T : StronglyContinuousSemigroup X} {B : Y →L[ℝ] ExtrapolationSpace T}
    {K : U →L[ℝ] Y} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hadm : IsLpAdmissible T (B.comp K) p) (z₀ : X) {u : ℝ → U} (hu : MemLpLoc p u) (t : ℝ) :
    mildSolution hadm z₀ hu t = T.realOperator t z₀ + liftedInputMap hadm t hu := by rfl

omit [CompleteSpace Y] in
@[simp]
theorem mildSolution_zero {T : StronglyContinuousSemigroup X} {B : Y →L[ℝ] ExtrapolationSpace T}
    {K : U →L[ℝ] Y} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hadm : IsLpAdmissible T (B.comp K) p) (z₀ : X) {u : ℝ → U} (hu : MemLpLoc p u) :
    mildSolution hadm z₀ hu 0 = z₀ := by
  rw [mildSolution_def, T.realOperator_zero_apply, liftedInputMap_of_nonpos hadm le_rfl, add_zero]

omit [CompleteSpace Y] in
@[simp]
theorem embed_mildSolution {T : StronglyContinuousSemigroup X} {B : Y →L[ℝ] ExtrapolationSpace T}
    {K : U →L[ℝ] Y} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hadm : IsLpAdmissible T (B.comp K) p) (z₀ : X) {u : ℝ → U} (hu : MemLpLoc p u) (t : ℝ) :
    ExtrapolationSpace.embed T (mildSolution hadm z₀ hu t) =
      mildTrajectoryExtrapolated T B K z₀ u t := by
  rw [mildSolution_def, map_add, embed_liftedInputMap, mildTrajectoryExtrapolated_def]

private theorem continuousOn_liftedInputMap_of_continuous
    {T : StronglyContinuousSemigroup X} {B : Y →L[ℝ] ExtrapolationSpace T}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hadm : IsLpAdmissible T B p)
    {g : ℝ → Y} (hg : Continuous g) :
    ContinuousOn (fun t ↦ liftedInputMap hadm t (Continuous.memLpLoc hg)) (Set.Ici 0) := by
  intro t₀ ht₀
  have ht₀_nn : 0 ≤ t₀ := ht₀
  let L : ℝ := t₀ + 1
  have hL_pos : 0 < L := by dsimp [L]; linarith
  suffices hIcc : ContinuousOn (fun t ↦ liftedInputMap hadm t (Continuous.memLpLoc hg))
      (Set.Icc 0 L) by
    have hnhds : Set.Icc 0 L ∈ 𝓝[Set.Ici 0] t₀ := by
      rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
      exact ⟨Set.Iio L, Iio_mem_nhds (by dsimp [L]; linarith),
        fun x ⟨hx1, hx2⟩ ↦ ⟨hx2, hx1.le⟩⟩
    exact (hIcc t₀ ⟨ht₀_nn, by dsimp [L]; linarith⟩).mono_of_mem_nhdsWithin hnhds
  rw [Metric.continuousOn_iff]
  intro t₁ ht₁ ε hε
  let C_L : ℝ := admissibilityConst hadm L
  let R : ℝ := L ^ (1 / p.toReal) + 1
  have hR_pos : 0 < R := by linarith [Real.rpow_nonneg hL_pos.le (1 / p.toReal)]
  let η : ℝ := ε / (3 * (C_L + 1) * R)
  have hη_pos : 0 < η := div_pos hε (by positivity [admissibilityConst_nonneg hadm L])
  obtain ⟨δ_u, hδ_u_pos, hδ_u⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a := (0 : ℝ)) (b := L)).uniformContinuousOn_of_continuous hg.continuousOn)
    η hη_pos
  obtain ⟨N, hN⟩ := exists_nat_gt (L / δ_u)
  let M : ℕ := N + 1
  have hM_pos : 0 < (M : ℝ) := by positivity
  have hmesh : L / (M : ℝ) < δ_u := by
    rw [div_lt_iff₀ hM_pos]; have := (div_lt_iff₀ hδ_u_pos).mp hN; dsimp [M]; push_cast; linarith
  let a : ℕ → ℝ := fun k ↦ (k : ℝ) * L / (M : ℝ)
  let φ : ℝ → Y := fun s ↦ ∑ k ∈ Finset.range M,
    (Set.Ioc (a k) (a (k + 1))).indicator (fun _ ↦ g (a (k + 1))) s
  have ha_mono : ∀ k : ℕ, a k ≤ a (k + 1) := fun k ↦
    div_le_div_of_nonneg_right (by push_cast; linarith) hM_pos.le
  have ha_nonneg : ∀ k : ℕ, 0 ≤ a k := fun k ↦ by dsimp [a]; positivity
  have hdisj : ∀ (j k : ℕ), j < k →
      Disjoint (Set.Ioc (a j) (a (j + 1))) (Set.Ioc (a k) (a (k + 1))) := fun j k hjk ↦ by
    refine Set.Ioc_disjoint_Ioc_of_le (div_le_div_of_nonneg_right ?_ hM_pos.le)
    have hle_nat : ((j + 1 : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (Nat.succ_le_of_lt hjk)
    exact mul_le_mul_of_nonneg_right hle_nat hL_pos.le
  have hcov : ∀ s ∈ Set.Ioc 0 L, ∃ k ∈ Finset.range M, s ∈ Set.Ioc (a k) (a (k + 1)) := by
    intro s ⟨hs0, hsL⟩
    let q : ℝ := s * (M : ℝ) / L
    have hq_pos : 0 < q := by positivity
    have hq_le : q ≤ M := by dsimp [q]; rw [div_le_iff₀ hL_pos]; nlinarith
    let k : ℕ := Nat.ceil q - 1
    have hceil_pos : 1 ≤ Nat.ceil q := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hq_pos).ne'
    have hceil_le : Nat.ceil q ≤ M := Nat.ceil_le.mpr hq_le
    refine ⟨k, Finset.mem_range.mpr (by omega), ?_, ?_⟩
    · dsimp [a]; rw [div_lt_iff₀ hM_pos]
      have hlt_q : (k : ℝ) < q := by
        have hk_eq : (k : ℝ) = (Nat.ceil q : ℝ) - (1 : ℕ) := Nat.cast_sub hceil_pos
        rw [Nat.cast_one] at hk_eq; rw [hk_eq]
        linarith [Nat.ceil_lt_add_one hq_pos.le]
      linarith [(lt_div_iff₀ hL_pos).mp hlt_q]
    · dsimp [a]; rw [le_div_iff₀ hM_pos, show k + 1 = Nat.ceil q from Nat.sub_add_cancel hceil_pos]
      linarith [(div_le_iff₀ hL_pos).mp (Nat.le_ceil q)]
  have hφ_approx : ∀ s ∈ Set.Ioc 0 L, ‖g s - φ s‖ ≤ η := by
    intro s hs
    obtain ⟨k₀, hk₀_mem, hk₀_s⟩ := hcov s hs
    have hφ_val : φ s = g (a (k₀ + 1)) := by
      dsimp [φ]; rw [Finset.sum_eq_single k₀]
      · exact Set.indicator_of_mem hk₀_s _
      · intro j _ hne
        refine Set.indicator_of_notMem (fun hjs ↦ ?_) _
        rcases lt_trichotomy j k₀ with hlt | rfl | hgt
        · exact Set.disjoint_left.mp (hdisj j k₀ hlt) hjs hk₀_s
        · exact hne rfl
        · exact Set.disjoint_left.mp (hdisj k₀ j hgt) hk₀_s hjs
      · intro hnot; exact absurd hk₀_mem hnot
    rw [hφ_val]
    have ha_mem : a (k₀ + 1) ∈ Set.Icc 0 L := by
      refine ⟨ha_nonneg _, ?_⟩; dsimp [a]; rw [div_le_iff₀ hM_pos]
      have : ((k₀ + 1 : ℕ) : ℝ) ≤ M := Nat.cast_le.mpr (Finset.mem_range.mp hk₀_mem)
      nlinarith
    have hdist_sa : dist s (a (k₀ + 1)) < δ_u := by
      rw [Real.dist_eq, abs_of_nonpos (by linarith [hk₀_s.2]), neg_sub]
      have hlen : a (k₀ + 1) - a k₀ = L / (M : ℝ) := by
        dsimp [a]; push_cast; rw [add_mul, one_mul, add_div]; ring
      linarith [hk₀_s.1]
    have hdu := hδ_u s ⟨hs.1.le, hs.2⟩ (a (k₀ + 1)) ha_mem hdist_sa
    rw [dist_eq_norm] at hdu
    exact hdu.le
  have hφ_loc : MemLpLoc p φ := fun τ _ ↦
    memLp_finset_sum_posRay (Finset.range M) fun k _ ↦
      memLp_indicator_const p measurableSet_Ioc.nullMeasurableSet (g (a (k + 1)))
        (Or.inr (measure_ne_top _ _))
  let ψ : ℝ → X := fun t ↦
    ∑ k ∈ Finset.range M, stepLifted T (B (g (a (k + 1)))) (a k) (a (k + 1)) t
  have hψ_cont : Continuous ψ :=
    continuous_finsetSum _ fun k _ ↦ continuous_stepLifted T _ _ _
  have hψ_eq : ∀ t ∈ Set.Icc 0 L, liftedInputMap hadm t hφ_loc = ψ t := by
    intro t _
    apply ExtrapolationSpace.embed_injective T
    rw [embed_liftedInputMap, map_sum]
    simp_rw [embed_stepLifted T _ (ha_nonneg _) (ha_mono _)]
    have h_int_sum :
        ∫ s in Set.Ioc 0 t, ∑ k ∈ Finset.range M,
          (Set.Ioc (a k) (a (k + 1))).indicator
            (fun s ↦ (ExtrapolationSpace.semigroup T).realOperator (t - s)
              (B (g (a (k + 1))))) s =
          ∑ k ∈ Finset.range M, ∫ s in Set.Ioc 0 t,
            (Set.Ioc (a k) (a (k + 1))).indicator
              (fun s ↦ (ExtrapolationSpace.semigroup T).realOperator (t - s)
                (B (g (a (k + 1))))) s :=
      MeasureTheory.integral_finsetSum (Finset.range M) fun k _ ↦
        (((ExtrapolationSpace.semigroup T).continuous_realOperator_apply _).comp
          (continuous_const.sub continuous_id)).integrableOn_Ioc.indicator measurableSet_Ioc
    rw [inputMap_def, ← h_int_sum]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    dsimp [φ]; rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hks : s ∈ Set.Ioc (a k) (a (k + 1))
    · simp [hks]
    · simp [hks]
  have herr : ∀ t ∈ Set.Icc 0 L,
      ‖liftedInputMap hadm t (Continuous.memLpLoc hg) - ψ t‖ ≤ ε / 3 := by
    intro t ht_mem
    rw [← hψ_eq t ht_mem]
    have hdiff_loc : MemLpLoc p (g - φ) := (Continuous.memLpLoc hg).sub hφ_loc
    have hsub_eq : liftedInputMap hadm t (Continuous.memLpLoc hg) - liftedInputMap hadm t hφ_loc =
        liftedInputMap hadm t hdiff_loc := by
      apply ExtrapolationSpace.embed_injective T
      rw [map_sub, embed_liftedInputMap, embed_liftedInputMap, embed_liftedInputMap]
      have hadd := inputMap_add T B t hdiff_loc hφ_loc
      rw [sub_add_cancel] at hadd
      exact (eq_sub_of_add_eq hadd.symm).symm
    rw [hsub_eq]
    have hlp_diff : lpNormOn p t (g - φ) ≤ η * R := by
      rcases le_or_gt t 0 with ht_le | ht_pos
      · rw [lpNormOn_of_nonpos p ht_le]; positivity
      have hdiff_mem := hdiff_loc.memLp_intervalMeasure t
      have hae_bd : ∀ᵐ s ∂(intervalMeasure t), ‖(g - φ) s‖ ≤ η := by
        rw [intervalMeasure_def]
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        exact hφ_approx s ⟨hs.1, hs.2.trans ht_mem.2⟩
      have htop_le : eLpNorm (g - φ) ⊤ (intervalMeasure t) ≤ ENNReal.ofReal η := by
        rw [eLpNorm_exponent_top hdiff_mem.aestronglyMeasurable]
        exact eLpNormEssSup_le_of_ae_bound hae_bd
      have hcmp := MeasureTheory.eLpNorm_le_eLpNorm_mul_rpow_measure_univ
        (le_top : p ≤ ⊤) hdiff_mem.aestronglyMeasurable
      have htop0 : (1 : ℝ) / (⊤ : ℝ≥0∞).toReal = 0 := by simp
      rw [htop0, sub_zero, intervalMeasure_univ] at hcmp
      have hle_enn : eLpNorm (g - φ) p (intervalMeasure t) ≤
          ENNReal.ofReal η * ENNReal.ofReal t ^ (1 / p.toReal) :=
        hcmp.trans (mul_le_mul' htop_le le_rfl)
      have hfin : ENNReal.ofReal η * ENNReal.ofReal t ^ (1 / p.toReal) ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
      calc lpNormOn p t (g - φ)
          ≤ (ENNReal.ofReal η * ENNReal.ofReal t ^ (1 / p.toReal)).toReal :=
            ENNReal.toReal_mono hfin hle_enn
        _ = η * t ^ (1 / p.toReal) := by
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hη_pos.le, ← ENNReal.toReal_rpow,
              ENNReal.toReal_ofReal ht_pos.le]
        _ ≤ η * L ^ (1 / p.toReal) := by gcongr; exact ht_mem.2
        _ ≤ η * R := by dsimp [R]; nlinarith
    have hC1_pos : 0 < C_L + 1 := by linarith [admissibilityConst_nonneg hadm L]
    calc ‖liftedInputMap hadm t hdiff_loc‖
        ≤ admissibilityConst hadm t * lpNormOn p t (g - φ) := norm_liftedInputMap_le hadm t _
      _ ≤ C_L * (η * R) :=
          mul_le_mul (admissibilityConst_mono hadm ht_mem.2) hlp_diff
            (lpNormOn_nonneg _ _ _) (admissibilityConst_nonneg hadm L)
      _ ≤ (C_L + 1) * (η * R) := by nlinarith [hη_pos, hR_pos]
      _ = ε / 3 := by dsimp [η]; field_simp [hC1_pos.ne', hR_pos.ne']
  obtain ⟨δ_ψ, hδ_ψ_pos, hδ_ψ⟩ :=
    Metric.continuousAt_iff.mp (hψ_cont.continuousAt (x := t₁)) (ε / 3) (by linarith)
  refine ⟨δ_ψ, hδ_ψ_pos, fun t₂ ht₂ hdist ↦ ?_⟩
  have h1 := herr t₂ ht₂
  have h2 : ‖ψ t₂ - ψ t₁‖ < ε / 3 := by simpa [dist_eq_norm] using hδ_ψ hdist
  have h3 := herr t₁ ht₁
  rw [dist_eq_norm]
  calc ‖liftedInputMap hadm t₂ (Continuous.memLpLoc hg) -
          liftedInputMap hadm t₁ (Continuous.memLpLoc hg)‖
      = ‖(liftedInputMap hadm t₂ (Continuous.memLpLoc hg) - ψ t₂) + (ψ t₂ - ψ t₁) +
          (ψ t₁ - liftedInputMap hadm t₁ (Continuous.memLpLoc hg))‖ := by abel_nf
    _ ≤ ‖liftedInputMap hadm t₂ (Continuous.memLpLoc hg) - ψ t₂‖ + ‖ψ t₂ - ψ t₁‖ +
          ‖liftedInputMap hadm t₁ (Continuous.memLpLoc hg) - ψ t₁‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_sub_rev (ψ t₁)]; gcongr; exact norm_add_le _ _
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

/-- **Weiss (1989), Proposition 2.3**: For $1 \le p < \infty$, Weiss $L^p$-admissibility implies
continuity of `liftedInputMap` on `[0, ∞)`. -/
theorem IsLpAdmissible.continuousOn_liftedInputMap_of_ne_top
    {T : StronglyContinuousSemigroup X} {B : Y →L[ℝ] ExtrapolationSpace T}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hadm : IsLpAdmissible T B p) (hp : p ≠ ⊤)
    {v : ℝ → Y} (hv : MemLpLoc p v) :
    ContinuousOn (fun t ↦ liftedInputMap hadm t hv) (Set.Ici 0) := by
  intro t₀ ht₀
  have ht₀_nn : 0 ≤ t₀ := ht₀
  let L : ℝ := t₀ + 1
  have hL_pos : 0 < L := by dsimp [L]; linarith
  suffices hIcc : ContinuousOn (fun t ↦ liftedInputMap hadm t hv) (Set.Icc 0 L) by
    have hnhds : Set.Icc 0 L ∈ 𝓝[Set.Ici 0] t₀ := by
      rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
      exact ⟨Set.Iio L, Iio_mem_nhds (by dsimp [L]; linarith),
        fun x ⟨hx1, hx2⟩ ↦ ⟨hx2, hx1.le⟩⟩
    exact (hIcc t₀ ⟨ht₀_nn, by dsimp [L]; linarith⟩).mono_of_mem_nhdsWithin hnhds
  rw [Metric.continuousOn_iff]
  intro t₁ ht₁ ε hε
  let C_L : ℝ := admissibilityConst hadm L
  have hC1_pos : 0 < C_L + 1 := by linarith [admissibilityConst_nonneg hadm L]
  let η : ℝ := ε / (3 * (C_L + 1))
  have hη_pos : 0 < η := div_pos hε (by positivity)
  have hreg : (intervalMeasure L).WeaklyRegular := by rw [intervalMeasure_def]; infer_instance
  obtain ⟨g, hg_err, _⟩ :=
    (hv L hL_pos).exists_boundedContinuous_eLpNorm_sub_le hp (ENNReal.ofReal_pos.mpr hη_pos).ne'
  let gf : ℝ → Y := g
  have hgf_cont : Continuous gf := g.continuous
  have hcont_g := continuousOn_liftedInputMap_of_continuous hadm hgf_cont
  have herr : ∀ t ∈ Set.Icc 0 L,
      ‖liftedInputMap hadm t hv - liftedInputMap hadm t (Continuous.memLpLoc hgf_cont)‖ ≤
        ε / 3 := by
    intro t ht_mem
    have hdiff_loc : MemLpLoc p (v - gf) := hv.sub (Continuous.memLpLoc hgf_cont)
    have hsub_eq : liftedInputMap hadm t hv -
          liftedInputMap hadm t (Continuous.memLpLoc hgf_cont) =
        liftedInputMap hadm t hdiff_loc := by
      apply ExtrapolationSpace.embed_injective T
      rw [map_sub, embed_liftedInputMap, embed_liftedInputMap, embed_liftedInputMap]
      have hadd := inputMap_add T B t hdiff_loc (Continuous.memLpLoc hgf_cont)
      rw [sub_add_cancel] at hadd
      exact (eq_sub_of_add_eq hadd.symm).symm
    rw [hsub_eq]
    have hlp_le : lpNormOn p t (v - gf) ≤ η :=
      (lpNormOn_mono_time ht_mem.2 hdiff_loc).trans <| by
        rw [lpNormOn_def]
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hg_err).trans
          (ENNReal.toReal_ofReal hη_pos.le).le
    calc ‖liftedInputMap hadm t hdiff_loc‖
        ≤ admissibilityConst hadm t * lpNormOn p t (v - gf) := norm_liftedInputMap_le hadm t _
      _ ≤ C_L * η :=
          mul_le_mul (admissibilityConst_mono hadm ht_mem.2) hlp_le
            (lpNormOn_nonneg _ _ _) (admissibilityConst_nonneg hadm L)
      _ ≤ (C_L + 1) * η := by nlinarith [hη_pos]
      _ = ε / 3 := by dsimp [η]; field_simp [hC1_pos.ne']
  obtain ⟨δ_g, hδ_g_pos, hδ_g⟩ := Metric.continuousWithinAt_iff.mp
    (hcont_g t₁ ht₁.1) (ε / 3) (by linarith)
  refine ⟨δ_g, hδ_g_pos, fun t₂ ht₂ hdist ↦ ?_⟩
  have h1 := herr t₂ ht₂
  have h2 : ‖liftedInputMap hadm t₂ (Continuous.memLpLoc hgf_cont) -
      liftedInputMap hadm t₁ (Continuous.memLpLoc hgf_cont)‖ < ε / 3 := by
    simpa [dist_eq_norm] using hδ_g ht₂.1 hdist
  have h3 := herr t₁ ht₁
  rw [dist_eq_norm]
  calc ‖liftedInputMap hadm t₂ hv - liftedInputMap hadm t₁ hv‖
      = ‖(liftedInputMap hadm t₂ hv - liftedInputMap hadm t₂ (Continuous.memLpLoc hgf_cont)) +
          (liftedInputMap hadm t₂ (Continuous.memLpLoc hgf_cont) -
            liftedInputMap hadm t₁ (Continuous.memLpLoc hgf_cont)) +
          (liftedInputMap hadm t₁ (Continuous.memLpLoc hgf_cont) -
            liftedInputMap hadm t₁ hv)‖ := by abel_nf
    _ ≤ ‖liftedInputMap hadm t₂ hv - liftedInputMap hadm t₂ (Continuous.memLpLoc hgf_cont)‖ +
          ‖liftedInputMap hadm t₂ (Continuous.memLpLoc hgf_cont) -
            liftedInputMap hadm t₁ (Continuous.memLpLoc hgf_cont)‖ +
          ‖liftedInputMap hadm t₁ hv - liftedInputMap hadm t₁ (Continuous.memLpLoc hgf_cont)‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_sub_rev (liftedInputMap hadm t₁ (Continuous.memLpLoc hgf_cont))]
        gcongr; exact norm_add_le _ _
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

/-- Under **zero-class** $L^p$-admissibility (for all $1 \le p \le \infty$; Remark 2.2(iii)),
`liftedInputMap` is continuous on `[0, ∞)` for every $v \in L^p_{\mathrm{loc}}(\mathbb{R}_+; Y)$. -/
theorem IsZeroClassLpAdmissible.continuousOn_liftedInputMap
    {T : StronglyContinuousSemigroup X} {B : Y →L[ℝ] ExtrapolationSpace T}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hzc : IsZeroClassLpAdmissible T B p)
    {v : ℝ → Y} (hv : MemLpLoc p v) :
    ContinuousOn (fun t ↦ liftedInputMap hzc.isLpAdmissible t hv) (Set.Ici 0) := by
  rcases eq_or_ne p ⊤ with rfl | hp_ne_top
  · let hadm := hzc.isLpAdmissible
    let f : ℝ → X := fun t ↦ liftedInputMap hadm t hv
    intro t₀ ht₀
    have ht₀_nn : 0 ≤ t₀ := ht₀
    have hright : ContinuousWithinAt f (Set.Ici t₀) t₀ := by
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      let R : ℝ := lpNormOn (⊤ : ℝ≥0∞) (t₀ + 1) v + 1
      have hR_pos : 0 < R := by linarith [lpNormOn_nonneg (⊤ : ℝ≥0∞) (t₀ + 1) v]
      obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp
        (T.realOperator_continuousAt_zero (f t₀)) (ε / 2) (half_pos hε)
      have hzc_ev : ∀ᶠ h : ℝ in 𝓝[>] 0, admissibilityConst hadm h < ε / (2 * R) :=
        hzc.tendsto_admissibilityConst.eventually (gt_mem_nhds (div_pos hε (by positivity)))
      obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.mem_nhdsWithin_iff.mp hzc_ev
      refine ⟨min (min δ₁ δ₂) 1, by positivity, fun t ht hdist ↦ ?_⟩
      rcases eq_or_lt_of_le (ht : t₀ ≤ t) with rfl | ht_gt
      · simp [hε]
      let h : ℝ := t - t₀
      have hh_pos : 0 < h := sub_pos.mpr ht_gt
      have hd_abs : h < min (min δ₁ δ₂) 1 := by
        have : |t - t₀| < min (min δ₁ δ₂) 1 := by rwa [Real.dist_eq] at hdist
        rwa [abs_of_pos hh_pos] at this
      have hh_lt_δ₁ : h < δ₁ :=
        lt_of_lt_of_le hd_abs ((min_le_left _ _).trans (min_le_left _ _))
      have hh_lt_δ₂ : h < δ₂ :=
        lt_of_lt_of_le hd_abs ((min_le_left _ _).trans (min_le_right _ _))
      have hh_le_one : h ≤ 1 := le_of_lt (lt_of_lt_of_le hd_abs (min_le_right _ _))
      have hf_eq : f t = T.realOperator h (f t₀) + liftedInputMap hadm h (hv.shift ht₀_nn) := by
        dsimp [f]; conv_lhs => rw [show t = t₀ + h by dsimp [h]; ring]
        exact liftedInputMap_add_time hadm ht₀_nn hh_pos.le hv
      have hnorm_shift : lpNormOn (⊤ : ℝ≥0∞) h (fun s ↦ v (s + t₀)) ≤ R := by
        have hth : t₀ + h ≤ t₀ + 1 := by dsimp [h]; linarith
        linarith [lpNormOn_shift_le ht₀_nn hh_pos.le hth hv]
      have hadm_lt : admissibilityConst hadm h < ε / (2 * R) :=
        hδ₂ ⟨by rwa [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_pos hh_pos], hh_pos⟩
      have hterm1 : ‖T.realOperator h (f t₀) - f t₀‖ < ε / 2 := by
        simpa [T.realOperator_zero_apply, dist_eq_norm] using
          hδ₁ (by rwa [Real.dist_0_eq_abs, abs_of_pos hh_pos])
      rw [dist_eq_norm, hf_eq, show (T.realOperator h (f t₀) +
          liftedInputMap hadm h (hv.shift ht₀_nn)) - f t₀ =
        (T.realOperator h (f t₀) - f t₀) + liftedInputMap hadm h (hv.shift ht₀_nn) by abel]
      calc ‖(T.realOperator h (f t₀) - f t₀) + liftedInputMap hadm h (hv.shift ht₀_nn)‖
          ≤ ‖T.realOperator h (f t₀) - f t₀‖ + ‖liftedInputMap hadm h (hv.shift ht₀_nn)‖ :=
            norm_add_le _ _
        _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le hterm1 <|
            (norm_liftedInputMap_le hadm h _).trans <|
              (mul_le_mul hadm_lt.le hnorm_shift (lpNormOn_nonneg _ _ _) (by positivity)).trans_eq
                (by field_simp [hR_pos.ne'])
        _ = ε := add_halves ε
    rcases eq_or_lt_of_le ht₀_nn with rfl | ht₀_pos
    · exact hright
    have hleft : ContinuousWithinAt f (Set.Iic t₀) t₀ := by
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      let R : ℝ := lpNormOn (⊤ : ℝ≥0∞) t₀ v + 1
      have hR_pos : 0 < R := by linarith [lpNormOn_nonneg (⊤ : ℝ≥0∞) t₀ v]
      have hzc_ev : ∀ᶠ r : ℝ in 𝓝[>] 0, admissibilityConst hadm r < ε / (3 * R) :=
        hzc.tendsto_admissibilityConst.eventually (gt_mem_nhds (div_pos hε (by positivity)))
      obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.mem_nhdsWithin_iff.mp hzc_ev
      let r : ℝ := min (δ₀ / 2) (t₀ / 2)
      have hr_pos : 0 < r := by positivity
      have hr_lt_δ₀ : r < δ₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₀_pos)
      have hr_lt_t₀ : r < t₀ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self ht₀_pos)
      let a₀ : ℝ := t₀ - r
      have ha₀_pos : 0 < a₀ := sub_pos.mpr hr_lt_t₀
      obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp
        (T.continuous_realOperator_apply (f a₀)).continuousAt (ε / 3) (by linarith)
      refine ⟨min δ₁ r, by positivity, fun t ht hdist ↦ ?_⟩
      rcases eq_or_lt_of_le (ht : t ≤ t₀) with rfl | ht_lt
      · simp [hε]
      have hgap : t₀ - t < min δ₁ r := by
        have : |t - t₀| < min δ₁ r := by rwa [Real.dist_eq] at hdist
        rwa [abs_sub_comm, abs_of_pos (sub_pos.mpr ht_lt)] at this
      let u : ℝ := t - a₀
      have hu_pos : 0 < u := by
        dsimp [u, a₀]; linarith [lt_of_lt_of_le hgap (min_le_right _ _)]
      have hu_le_r : u ≤ r := by dsimp [u, a₀]; linarith
      have hft : f t = T.realOperator u (f a₀) +
          liftedInputMap hadm u (hv.shift ha₀_pos.le) := by
        dsimp [f]; conv_lhs => rw [show t = a₀ + u by dsimp [u]; ring]
        exact liftedInputMap_add_time hadm ha₀_pos.le hu_pos.le hv
      have hft₀ : f t₀ = T.realOperator r (f a₀) +
          liftedInputMap hadm r (hv.shift ha₀_pos.le) := by
        dsimp [f]; conv_lhs => rw [show t₀ = a₀ + r by dsimp [a₀]; ring]
        exact liftedInputMap_add_time hadm ha₀_pos.le hr_pos.le hv
      have horb_diff : ‖T.realOperator u (f a₀) - T.realOperator r (f a₀)‖ < ε / 3 := by
        have hd : dist u r < δ₁ := by
          rw [Real.dist_eq, show u - r = -(t₀ - t) by dsimp [u, a₀]; ring, abs_neg,
            abs_of_pos (sub_pos.mpr ht_lt)]
          exact lt_of_lt_of_le hgap (min_le_left _ _)
        simpa [dist_eq_norm] using hδ₁ hd
      have hadm_r : admissibilityConst hadm r < ε / (3 * R) :=
        hδ₀ ⟨by rwa [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_pos hr_pos], hr_pos⟩
      have hadm_u : admissibilityConst hadm u < ε / (3 * R) :=
        lt_of_le_of_lt (admissibilityConst_mono hadm hu_le_r) hadm_r
      have htail_u : ‖liftedInputMap hadm u (hv.shift ha₀_pos.le)‖ ≤ ε / 3 := by
        have hth : a₀ + u ≤ t₀ := by dsimp [u, a₀]; linarith
        have hnorm_u : lpNormOn (⊤ : ℝ≥0∞) u (fun s ↦ v (s + a₀)) ≤ R := by
          linarith [lpNormOn_shift_le ha₀_pos.le hu_pos.le hth hv]
        exact (norm_liftedInputMap_le hadm u _).trans <|
          (mul_le_mul hadm_u.le hnorm_u (lpNormOn_nonneg _ _ _) (by positivity)).trans_eq
            (by field_simp [hR_pos.ne'])
      have htail_r : ‖liftedInputMap hadm r (hv.shift ha₀_pos.le)‖ ≤ ε / 3 := by
        have hth : a₀ + r ≤ t₀ := by dsimp [a₀]; linarith
        have hnorm_r : lpNormOn (⊤ : ℝ≥0∞) r (fun s ↦ v (s + a₀)) ≤ R := by
          linarith [lpNormOn_shift_le ha₀_pos.le hr_pos.le hth hv]
        exact (norm_liftedInputMap_le hadm r _).trans <|
          (mul_le_mul hadm_r.le hnorm_r (lpNormOn_nonneg _ _ _) (by positivity)).trans_eq
            (by field_simp [hR_pos.ne'])
      rw [dist_eq_norm, hft, hft₀,
        show (T.realOperator u (f a₀) + liftedInputMap hadm u (hv.shift ha₀_pos.le)) -
            (T.realOperator r (f a₀) + liftedInputMap hadm r (hv.shift ha₀_pos.le)) =
          (T.realOperator u (f a₀) - T.realOperator r (f a₀)) +
            liftedInputMap hadm u (hv.shift ha₀_pos.le) -
            liftedInputMap hadm r (hv.shift ha₀_pos.le) by abel]
      calc ‖(T.realOperator u (f a₀) - T.realOperator r (f a₀)) +
              liftedInputMap hadm u (hv.shift ha₀_pos.le) -
              liftedInputMap hadm r (hv.shift ha₀_pos.le)‖
          ≤ ‖T.realOperator u (f a₀) - T.realOperator r (f a₀)‖ +
              ‖liftedInputMap hadm u (hv.shift ha₀_pos.le)‖ +
              ‖liftedInputMap hadm r (hv.shift ha₀_pos.le)‖ := by
            refine (norm_sub_le _ _).trans ?_; gcongr; exact norm_add_le _ _
        _ < ε / 3 + ε / 3 + ε / 3 := by linarith
        _ = ε := by ring
    exact (continuousAt_iff_continuous_left_right.mpr ⟨hleft, hright⟩).continuousWithinAt
  · exact hzc.isLpAdmissible.continuousOn_liftedInputMap_of_ne_top hp_ne_top hv

omit [CompleteSpace Y] in
/-- Continuity on `[0, ∞)` of `mildSolution` for $1 \le p < \infty$ (Remark 2.1(ii)). -/
theorem IsLpAdmissible.continuousOn_mildSolution
    {T : StronglyContinuousSemigroup X} {B : Y →L[ℝ] ExtrapolationSpace T}
    {K : U →L[ℝ] Y} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hadm : IsLpAdmissible T (B.comp K) p) (hp : p ≠ ⊤)
    (z₀ : X) {u : ℝ → U} (hu : MemLpLoc p u) :
    ContinuousOn (mildSolution hadm z₀ hu) (Set.Ici 0) :=
  (T.realOperator_continuousOn_Ici z₀).add (hadm.continuousOn_liftedInputMap_of_ne_top hp hu)

omit [CompleteSpace Y] in
/-- Continuity on `[0, ∞)` of `mildSolution` under zero-class $L^p$-admissibility for all
$1 \le p \le \infty$ (Remark 2.2(iii)). -/
theorem IsZeroClassLpAdmissible.continuousOn_mildSolution
    {T : StronglyContinuousSemigroup X} {B : Y →L[ℝ] ExtrapolationSpace T}
    {K : U →L[ℝ] Y} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hzc : IsZeroClassLpAdmissible T (B.comp K) p)
    (z₀ : X) {u : ℝ → U} (hu : MemLpLoc p u) :
    ContinuousOn (mildSolution hzc.isLpAdmissible z₀ hu) (Set.Ici 0) :=
  (T.realOperator_continuousOn_Ici z₀).add (hzc.continuousOn_liftedInputMap hu)

end AdmissibilityComplete
end Admissibility

end Papers.arxiv_2604_11031

end
