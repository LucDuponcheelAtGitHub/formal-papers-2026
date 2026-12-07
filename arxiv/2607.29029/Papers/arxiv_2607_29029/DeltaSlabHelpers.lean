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

public import Papers.arxiv_2607_29029.WeakFormulation

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Multi-Slab Curve-Cauchy Helpers and Delta-Shock Mutual Exclusion

This module provides Remark 3 (`not_both_initial_deltaShock`) together with reusable multi-slab
spacetime differentiation and Cauchy weak-form identities for piecewise smooth and rarefaction-fan
sectors bounded by continuous curves, shared across the nonclassical delta-shock regimes (Cases 5,
6, and 7) of the perturbed Riemann problem for the nonautonomous chromatography system.

## Main declarations

* `Papers.arxiv_2607_29029.not_both_initial_deltaShock`: mutual exclusion of simultaneous
  initial delta-shock waves from the two local Riemann problems at `x = -ε` and `x = ε`.
* `Papers.arxiv_2607_29029.cauchy_v_identity_of_hasDerivAt_off_finset`,
  `Papers.arxiv_2607_29029.cauchy_w_identity_of_hasDerivAt_off_finset`: multi-slab Cauchy
  weak-form identities assembling piecewise time-derivatives off a finite set of interaction times.
* `Papers.arxiv_2607_29029.hasDerivAt_slab_twoConst`,
  `Papers.arxiv_2607_29029.hasDerivAt_slab_threeConst`,
  `Papers.arxiv_2607_29029.hasDerivAt_slab_rareLeft`: time-derivative formulas for two-constant,
  three-constant, and left-rarefaction slabs.

## Source correspondence

* Mutual exclusion of simultaneous initial delta shocks: Section 3, Remark 4 (`main.tex`,
  lines 1105–1107).
* Weak formulation and slab integration-by-parts decomposition across wave curves: Section 3
  (Eqs. (30a)–(30b), `main.tex`, lines 814–820).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_29029

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ContDiff Topology ENNReal

/-! ### 1. Mutual Exclusion of Simultaneous Initial Delta Shocks and Multi-Slab Helpers -/

/-- The two local Riemann problems at `x = -ε` and `x = ε` cannot simultaneously generate initial
delta-shock waves, since the left delta-shock condition requires `0 < vMid` whereas the right
delta-shock condition requires `vMid = 0`. -/
theorem not_both_initial_deltaShock (vMinus vMid vPlus : ℝ) :
    ¬ ((vMinus = 0 ∧ 0 < vMid) ∧ (vMid = 0 ∧ 0 < vPlus)) := by
  rintro ⟨⟨_, hvMid_pos⟩, ⟨hvMid_zero, _⟩⟩; exact hvMid_pos.ne' hvMid_zero

theorem isLocallyBoundedCurveWeight_Ioi_of_Ici {γ α : ℝ → ℝ}
    (h : IsLocallyBoundedCurveWeight (Set.Ici 0) γ α) :
    IsLocallyBoundedCurveWeight (Set.Ioi 0) γ α :=
  ⟨measurableSet_Ioi, Ioi_subset_Ici_self, h.2.2.1, h.2.2.2.1,
    fun T hT ↦ let ⟨M, hM0, hM⟩ := h.2.2.2.2 T hT; ⟨M, hM0, fun t ht ↦ hM t ⟨ht.1.le, ht.2⟩⟩⟩

theorem radonOfSpacetimeCurve_Ici_eq_Ioi {γ α : ℝ → ℝ}
    (h : IsLocallyBoundedCurveWeight (Set.Ici 0) γ α) :
    radonOfSpacetimeCurve (Set.Ici 0) γ α h =
      radonOfSpacetimeCurve (Set.Ioi 0) γ α (isLocallyBoundedCurveWeight_Ioi_of_Ici h) := by
  ext f; rw [radonOfSpacetimeCurve_apply, radonOfSpacetimeCurve_apply,
    Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]

/-- Singleton `Finset` containing the unique physical time `t` with `rescaledTime σ t = τ₀`,
if any. -/
noncomputable def invRescaledFinset (σ : ℝ → ℝ) (τ₀ : ℝ) : Finset ℝ := by
  classical
  exact if h : ∃ t : ℝ, rescaledTime σ t = τ₀ then {Classical.choose h} else ∅

theorem rescaledTime_ne_of_notMem_invRescaledFinset {σ : ℝ → ℝ} (hσ : Continuous σ)
    {τ₀ t : ℝ} (ht : t ∉ invRescaledFinset σ τ₀) : rescaledTime σ t ≠ τ₀ := by
  intro heq; have hex : ∃ s : ℝ, rescaledTime σ s = τ₀ := ⟨t, heq⟩
  have hteq : t = Classical.choose hex :=
    (strictMono_rescaledTime hσ).injective (heq.trans (Classical.choose_spec hex).symm)
  exact ht (by simp [invRescaledFinset, hex, hteq])

theorem eventually_rescaledTime_lt_or_gt {σ : ℝ → ℝ} (hσ : Continuous σ) {τ₀ t : ℝ}
    (hne : rescaledTime σ t ≠ τ₀) :
    (rescaledTime σ t < τ₀ ∧ ∀ᶠ s in 𝓝 t, rescaledTime σ s < τ₀) ∨
      (τ₀ < rescaledTime σ t ∧ ∀ᶠ s in 𝓝 t, τ₀ < rescaledTime σ s) :=
  hne.lt_or_gt.imp
    (fun hlt ↦ ⟨hlt,
      (continuous_rescaledTime hσ).continuousAt.preimage_mem_nhds (Iio_mem_nhds hlt)⟩)
    (fun hgt ↦ ⟨hgt,
      (continuous_rescaledTime hσ).continuousAt.preimage_mem_nhds (Ioi_mem_nhds hgt)⟩)

theorem tendsto_ite_lt_nhdsWithin {γ f g : ℝ → ℝ} {t₀ x a b : ℝ}
    (hγ : ContinuousAt γ t₀) (hne : x ≠ γ t₀)
    (hf : x < γ t₀ → Tendsto f (nhdsWithin t₀ (Set.Ici 0)) (𝓝 a))
    (hg : γ t₀ < x → Tendsto g (nhdsWithin t₀ (Set.Ici 0)) (𝓝 b)) :
    Tendsto (fun t ↦ if x < γ t then f t else g t) (nhdsWithin t₀ (Set.Ici 0))
      (𝓝 (if x < γ t₀ then a else b)) := by
  rcases hne.lt_or_gt with hlt | hgt
  · simp only [hlt, ↓reduceIte]
    have hev : ∀ᶠ t in nhdsWithin t₀ (Set.Ici 0), x < γ t :=
      nhdsWithin_le_nhds (hγ.preimage_mem_nhds (Ioi_mem_nhds hlt))
    exact (hf hlt).congr' (hev.mono fun _ ht ↦ by simp [ht])
  · simp only [not_lt.mpr hgt.le, ↓reduceIte]
    have hev : ∀ᶠ t in nhdsWithin t₀ (Set.Ici 0), ¬ x < γ t :=
      Filter.Eventually.mono (nhdsWithin_le_nhds (hγ.preimage_mem_nhds (Iio_mem_nhds hgt)))
        fun _ ht ↦ not_lt.mpr ht.le
    exact (hg hgt).congr' (hev.mono fun _ ht ↦ by simp [ht])

theorem tendsto_ite_lt_eps {γ f g : ℝ → ℝ} {γ₀ x a b : ℝ}
    (hγ : Tendsto γ (𝓝[>] 0) (𝓝 γ₀)) (hne : x ≠ γ₀)
    (hf : x < γ₀ → Tendsto f (𝓝[>] 0) (𝓝 a))
    (hg : γ₀ < x → Tendsto g (𝓝[>] 0) (𝓝 b)) :
    Tendsto (fun ε ↦ if x < γ ε then f ε else g ε) (𝓝[>] 0)
      (𝓝 (if x < γ₀ then a else b)) := by
  rcases hne.lt_or_gt with hlt | hgt
  · simp only [hlt, ↓reduceIte]
    exact (hf hlt).congr' ((hγ.eventually (Ioi_mem_nhds hlt)).mono fun _ h ↦ by simp [h])
  · simp only [not_lt.mpr hgt.le, ↓reduceIte]
    exact (hg hgt).congr' (((hγ.eventually (Iio_mem_nhds hgt)).mono
      fun _ h ↦ not_lt.mpr h.le).mono fun _ h ↦ by simp [h])

theorem integral_split_one (a : ℝ) {H : ℝ → ℝ} (hH : Integrable H) :
    ∫ x : ℝ, H x = (∫ x in Set.Iic a, H x) + ∫ x in Set.Ioi a, H x :=
  (intervalIntegral.integral_Iic_add_Ioi hH.integrableOn hH.integrableOn).symm

theorem integral_split_two {a b : ℝ} (hab : a ≤ b) {H : ℝ → ℝ} (hH : Integrable H) :
    ∫ x : ℝ, H x = (∫ x in Set.Iic a, H x) + (∫ x in Set.Ioc a b, H x) +
      ∫ x in Set.Ioi b, H x := by
  rw [integral_split_one a hH]; nth_rw 1 [← Ioc_union_Ioi_eq_Ioi hab]
  rw [setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hH.integrableOn hH.integrableOn,
    add_assoc]

theorem integral_split_three {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    {H : ℝ → ℝ} (hH : Integrable H) :
    ∫ x : ℝ, H x = (∫ x in Set.Iic a, H x) + (∫ x in Set.Ioc a b, H x) +
      (∫ x in Set.Ioc b c, H x) + ∫ x in Set.Ioi c, H x := by
  rw [integral_split_two hab hH]; nth_rw 1 [← Ioc_union_Ioi_eq_Ioi hbc]
  rw [setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hH.integrableOn hH.integrableOn]
  ring

theorem integral_split_four {a b c d : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    {H : ℝ → ℝ} (hH : Integrable H) :
    ∫ x : ℝ, H x = (∫ x in Set.Iic a, H x) + (∫ x in Set.Ioc a b, H x) +
      (∫ x in Set.Ioc b c, H x) + (∫ x in Set.Ioc c d, H x) + ∫ x in Set.Ioi d, H x := by
  rw [integral_split_three hab hbc hH]; nth_rw 1 [← Ioc_union_Ioi_eq_Ioi hcd]
  rw [setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hH.integrableOn hH.integrableOn]
  ring

theorem exists_bound_dampingFactor_mul_compact {σ : ℝ → ℝ} (hσ : Continuous σ)
    {B : ℝ} (hB : 0 ≤ B) (R : ℝ) {T : ℝ} (_hT : 0 ≤ T) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Set.Icc (-R) R, ∀ t ∈ Set.Icc 0 T, dampingFactor σ t * B ≤ M := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    (continuous_dampingFactor hσ).continuousOn
  refine ⟨max C 0 * B, mul_nonneg (le_max_right C 0) hB, fun _ _ t ht ↦ mul_le_mul_of_nonneg_right
    (((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hC t ht)).trans (le_max_left C 0))
    hB⟩

theorem integrable_mul_psi_of_bound {σ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsLocallyBoundedOnHalfPlane u)
    {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hsupp : HasCompactSupport ψ)
    {B : ℝ} (hub : ∀ x t : ℝ, |u x t| ≤ dampingFactor σ t * B) (s : ℝ) :
    Integrable (fun x : ℝ ↦ u x s * ψ (x, s)) :=
  ((integrability_psi_and_partials_slices hψ hsupp s).1.norm.const_mul
    (dampingFactor σ s * B)).mono'
    ((hu.1.comp (measurable_id.prodMk measurable_const)).mul
      (hψ.continuous.comp (continuous_id.prodMk continuous_const)).measurable).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_right (hub x s) (abs_nonneg _))

theorem integrableOn_Ioi_curveTest {σ : ℝ → ℝ} (hσ : Continuous σ)
    {v : ℝ → ℝ → ℝ} (hv : IsLocallyBoundedOnHalfPlane v)
    (hv_nn : ∀ x t : ℝ, 0 ≤ t → 0 ≤ v x t)
    {γ α : ℝ → ℝ} (hα : IsLocallyBoundedCurveWeight (Set.Ici 0) γ α)
    {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hsupp : HasCompactSupport ψ) :
    IntegrableOn (fun s : ℝ ↦ α s * (partialT ψ (γ s) s +
      (1 / (dampingFactor σ s + v (γ s) s)) * partialX ψ (γ s) s - σ s * ψ (γ s, s)))
      (Set.Ioi 0) := by
  obtain ⟨hm, _, M_op, hM_op⟩ := testOpIntegrand_regularity hσ hv hv_nn hψ hsupp
  obtain ⟨_, T, _, hT, hbox⟩ := exists_box_of_hasCompactSupport_prod hsupp
  obtain ⟨M_α, hM_α0, hM_α⟩ := hα.2.2.2.2 (T + 1) (by linarith)
  let gCurve : ℝ → ℝ := fun s ↦ α s * (partialT ψ (γ s) s +
    (1 / (dampingFactor σ s + v (γ s) s)) * partialX ψ (γ s) s - σ s * ψ (γ s, s))
  let emb : ℝ → ClosedUpperHalfPlane := fun s ↦ ⟨(γ (max s 0), max s 0), le_max_right _ _⟩
  have hemb : Measurable emb := Measurable.subtype_mk
    ((hα.2.2.1.comp (measurable_id.max measurable_const)).prodMk
      (measurable_id.max measurable_const))
  have haesm : AEStronglyMeasurable gCurve (volume.restrict (Set.Ioi 0)) := by
    have heq : gCurve =ᶠ[ae (volume.restrict (Set.Ioi 0))] fun s ↦
        α s * (fun p : ClosedUpperHalfPlane ↦ partialT ψ p.1.1 p.1.2 +
          (1 / (dampingFactor σ p.1.2 + v p.1.1 p.1.2)) * partialX ψ p.1.1 p.1.2 -
          σ p.1.2 * ψ p.1) (emb s) :=
      (ae_restrict_iff' measurableSet_Ioi).mpr <| Eventually.of_forall fun s (hs : 0 < s) ↦ by
        dsimp only [gCurve, emb]; rw [max_eq_left hs.le]
    exact (hα.2.2.2.1.mul (hm.comp hemb)).aestronglyMeasurable.congr heq.symm
  have hind : (Set.Ioc 0 (T + 1)).indicator gCurve =ᶠ[ae (volume.restrict (Set.Ioi 0))] gCurve :=
    (ae_restrict_iff' measurableSet_Ioi).mpr <| Eventually.of_forall fun s (hs : 0 < s) ↦ by
      by_cases hsT : s ≤ T + 1
      · exact indicator_of_mem (s := Set.Ioc 0 (T + 1)) ⟨hs, hsT⟩ _
      · rw [indicator_of_notMem (s := Set.Ioc 0 (T + 1)) (fun h ↦ hsT h.2)]
        obtain ⟨h1, h2, h3⟩ := hbox (γ s) s (Or.inr fun h ↦ by linarith [h.2])
        simp [gCurve, h1, h2, h3]
  rw [IntegrableOn, integrable_congr hind.symm, integrable_indicator_iff measurableSet_Ioc]
  refine (integrableOn_const (C := M_α * max M_op 0)
    (((Measure.restrict_apply_le _ _).trans_lt measure_Ioc_lt_top).ne)).mono' haesm.restrict ?_
  rw [Measure.restrict_restrict measurableSet_Ioc,
    ae_restrict_iff' (measurableSet_Ioc.inter measurableSet_Ioi)]
  refine Eventually.of_forall fun s hs ↦ ?_
  rw [Real.norm_eq_abs]; dsimp only [gCurve]; rw [abs_mul]
  exact mul_le_mul (hM_α s ⟨hs.2.le, ⟨hs.2.le, hs.1.2⟩⟩)
    ((hM_op ⟨(γ s, s), hs.2.le⟩).trans (le_max_left M_op 0)) (abs_nonneg _) hM_α0

theorem cauchy_v_identity_of_hasDerivAt_off_finset {σ : ℝ → ℝ} (hσ : Continuous σ)
    {v₀ : ℝ → ℝ} {v : ℝ → ℝ → ℝ} (hv : IsLocallyBoundedOnHalfPlane v)
    (hv_nn : ∀ x t : ℝ, 0 ≤ t → 0 ≤ v x t) (hv0 : ∀ x : ℝ, v x 0 = v₀ x)
    {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hsupp : HasCompactSupport ψ)
    (hS_cont : ContinuousOn (fun s : ℝ ↦ ∫ x : ℝ, v x s * ψ (x, s)) (Set.Ici 0))
    (E : Finset ℝ)
    (hderiv : ∀ t ∈ Set.Ioi 0 \ (E : Set ℝ),
      HasDerivAt (fun s : ℝ ↦ ∫ x : ℝ, v x s * ψ (x, s))
        (∫ x : ℝ, (v x t * partialT ψ x t +
          langmuirFluxV (dampingFactor σ t) (v x t) * partialX ψ x t -
          σ t * v x t * ψ (x, t))) t) :
    (∫ t in Set.Ioi (0 : ℝ), ∫ x : ℝ, (v x t * partialT ψ x t +
        langmuirFluxV (dampingFactor σ t) (v x t) * partialX ψ x t -
        σ t * v x t * ψ (x, t))) + ∫ x : ℝ, v₀ x * ψ (x, 0) = 0 := by
  let S : ℝ → ℝ := fun s ↦ ∫ x : ℝ, v x s * ψ (x, s)
  let g : ℝ → ℝ := fun s ↦ ∫ x : ℝ, (v x s * partialT ψ x s +
    langmuirFluxV (dampingFactor σ s) (v x s) * partialX ψ x s - σ s * v x s * ψ (x, s))
  have hS0 : S 0 = ∫ x : ℝ, v₀ x * ψ (x, 0) := by dsimp only [S]; congr 1 with x; rw [hv0]
  have hg_int : IntegrableOn g (Set.Ioi 0) := by
    have heq : g = fun s ↦ ∫ x : ℝ, (v x s * partialT ψ x s +
        langmuirFluxW (dampingFactor σ s) (v x s) (v x s) * partialX ψ x s -
        σ s * v x s * ψ (x, s)) := by dsimp only [g]; simp_rw [langmuirFluxV_def, langmuirFluxW_def]
    rw [heq]; exact integrableOn_Ioi_slice_bulkTest hσ hv hv_nn hv hψ hsupp
  obtain ⟨_, T, _, hT, hbox⟩ := exists_box_of_hasCompactSupport_prod hsupp
  have hvan : ∃ T₀ > 0, ∀ t ≥ T₀, S t = 0 ∧ g t = 0 := ⟨T + 1, by linarith, fun t ht ↦ by
    have hnot : t ∉ Icc (-T) T := fun h ↦ by linarith [h.2]
    have hz1 : ∀ x : ℝ, v x t * ψ (x, t) = 0 := fun x ↦ by rw [(hbox x t (Or.inr hnot)).1, mul_zero]
    have hz2 : ∀ x : ℝ, v x t * partialT ψ x t +
        langmuirFluxV (dampingFactor σ t) (v x t) * partialX ψ x t -
        σ t * v x t * ψ (x, t) = 0 := fun x ↦ by
      obtain ⟨h1, h2, h3⟩ := hbox x t (Or.inr hnot); simp [h1, h2, h3]
    simp only [S, g, hz1, hz2, integral_zero, and_self]⟩
  rw [← hS0]
  exact setIntegral_Ioi_eq_neg_zero_of_hasDerivAt_off_finset hS_cont hvan hg_int E hderiv

theorem cauchy_w_identity_of_hasDerivAt_off_finset {σ : ℝ → ℝ} (hσ : Continuous σ)
    {w₀ : ℝ → ℝ} {v wReg : ℝ → ℝ → ℝ} {γ α : ℝ → ℝ}
    (hv : IsLocallyBoundedOnHalfPlane v) (hv_nn : ∀ x t : ℝ, 0 ≤ t → 0 ≤ v x t)
    (hw : IsLocallyBoundedOnHalfPlane wReg)
    (hα : IsLocallyBoundedCurveWeight (Set.Ici 0) γ α)
    (hγ_cont : Continuous γ) (hα_cont : Continuous α)
    (hw0 : ∀ x : ℝ, wReg x 0 = w₀ x) (hα0 : α 0 = 0)
    {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hsupp : HasCompactSupport ψ)
    (hS_bulk_cont : ContinuousOn (fun s : ℝ ↦ ∫ x : ℝ, wReg x s * ψ (x, s)) (Set.Ici 0))
    (E : Finset ℝ)
    (hderiv : ∀ t ∈ Set.Ioi 0 \ (E : Set ℝ),
      HasDerivAt (fun s : ℝ ↦ (∫ x : ℝ, wReg x s * ψ (x, s)) + α s * ψ (γ s, s))
        ((∫ x : ℝ, (wReg x t * partialT ψ x t +
            langmuirFluxW (dampingFactor σ t) (v x t) (wReg x t) * partialX ψ x t -
            σ t * wReg x t * ψ (x, t))) +
          α t * (partialT ψ (γ t) t +
            (1 / (dampingFactor σ t + v (γ t) t)) * partialX ψ (γ t) t -
            σ t * ψ (γ t, t))) t) :
    ((radonOfSpacetimeFun wReg hw + radonOfSpacetimeCurve (Set.Ici 0) γ α hα).borelIntegral
      (fun p ↦ partialT ψ p.1.1 p.1.2 +
        (1 / (dampingFactor σ p.1.2 + v p.1.1 p.1.2)) * partialX ψ p.1.1 p.1.2 -
        σ p.1.2 * ψ p.1)) + ∫ x : ℝ, w₀ x * ψ (x, 0) = 0 := by
  rw [borelIntegral_testOp_eq hσ hv hv_nn hw hα hψ hsupp]
  let gBulk : ℝ → ℝ := fun s ↦ ∫ x : ℝ, (wReg x s * partialT ψ x s +
    langmuirFluxW (dampingFactor σ s) (v x s) (wReg x s) * partialX ψ x s -
    σ s * wReg x s * ψ (x, s))
  let gCurve : ℝ → ℝ := fun s ↦ α s * (partialT ψ (γ s) s +
    (1 / (dampingFactor σ s + v (γ s) s)) * partialX ψ (γ s) s - σ s * ψ (γ s, s))
  let S : ℝ → ℝ := fun s ↦ (∫ x : ℝ, wReg x s * ψ (x, s)) + α s * ψ (γ s, s)
  have hgBulk_int : IntegrableOn gBulk (Set.Ioi 0) :=
    integrableOn_Ioi_slice_bulkTest hσ hv hv_nn hw hψ hsupp
  have hgCurve_int : IntegrableOn gCurve (Set.Ioi 0) :=
    integrableOn_Ioi_curveTest hσ hv hv_nn hα hψ hsupp
  have hS_cont : ContinuousOn S (Set.Ici 0) :=
    hS_bulk_cont.add (hα_cont.mul (hψ.continuous.comp (hγ_cont.prodMk continuous_id))).continuousOn
  have hS0 : S 0 = ∫ x : ℝ, w₀ x * ψ (x, 0) := by
    dsimp only [S]; rw [hα0, zero_mul, add_zero]; congr 1 with x; rw [hw0]
  obtain ⟨_, T, _, hT, hbox⟩ := exists_box_of_hasCompactSupport_prod hsupp
  have hvan : ∃ T₀ > 0, ∀ t ≥ T₀, S t = 0 ∧ gBulk t + gCurve t = 0 :=
    ⟨T + 1, by linarith, fun t ht ↦ by
      have hnot : t ∉ Icc (-T) T := fun h ↦ by linarith [h.2]
      obtain ⟨h1, h2, h3⟩ := hbox (γ t) t (Or.inr hnot)
      have hz1 : ∀ x : ℝ, wReg x t * ψ (x, t) = 0 := fun x ↦ by
        rw [(hbox x t (Or.inr hnot)).1, mul_zero]
      have hz2 : ∀ x : ℝ, wReg x t * partialT ψ x t +
          langmuirFluxW (dampingFactor σ t) (v x t) (wReg x t) * partialX ψ x t -
          σ t * wReg x t * ψ (x, t) = 0 := fun x ↦ by
        obtain ⟨hx1, hx2, hx3⟩ := hbox x t (Or.inr hnot); simp [hx1, hx2, hx3]
      simp only [S, gBulk, gCurve, hz1, hz2, integral_zero, h1, h2, h3,
        mul_zero, sub_zero, add_zero, and_self]⟩
  have hmain := setIntegral_Ioi_eq_neg_zero_of_hasDerivAt_off_finset
    (g := fun s ↦ gBulk s + gCurve s) hS_cont hvan (hgBulk_int.add hgCurve_int) E hderiv
  change (∫ s in Set.Ioi (0 : ℝ), gBulk s + gCurve s) + S 0 = 0 at hmain
  rw [integral_add hgBulk_int hgCurve_int, hS0] at hmain
  have hcurve_set : ∫ t in Set.Ici (0 : ℝ), gCurve t = ∫ t in Set.Ioi (0 : ℝ), gCurve t := by
    rw [Measure.restrict_congr_set Ioi_ae_eq_Ici]
  change (∫ s in Set.Ioi (0 : ℝ), gBulk s) + (∫ s in Set.Ici (0 : ℝ), gCurve s) + _ = 0
  rwa [hcurve_set]

theorem hasDerivAt_slab_twoConst {σ : ℝ → ℝ} (hσ : Continuous σ)
    {u f : ℝ → ℝ → ℝ} {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hsupp : HasCompactSupport ψ)
    {γ : ℝ → ℝ} {γ' t U₀ U₁ Φ₀ Φ₁ : ℝ}
    (hu_int : ∀ s : ℝ, Integrable (fun x ↦ u x s * ψ (x, s)))
    (hg_int : Integrable (fun x ↦ u x t * partialT ψ x t + f x t * partialX ψ x t -
      σ t * u x t * ψ (x, t)))
    (hγ : HasDerivAt γ γ' t)
    (hu : ∀ᶠ s in 𝓝 t, ∀ x : ℝ, x ≠ γ s →
      u x s = if x < γ s then dampingFactor σ s * U₀ else dampingFactor σ s * U₁)
    (hf : ∀ x : ℝ, x ≠ γ t → f x t = if x < γ t then Φ₀ else Φ₁) :
    HasDerivAt (fun s ↦ ∫ x : ℝ, u x s * ψ (x, s))
      ((∫ x : ℝ, (u x t * partialT ψ x t + f x t * partialX ψ x t - σ t * u x t * ψ (x, t))) +
        ((Φ₁ - dampingFactor σ t * U₁ * γ') - (Φ₀ - dampingFactor σ t * U₀ * γ')) *
          ψ (γ t, t)) t := by
  have hS : ∀ᶠ s in 𝓝 t, (∫ x : ℝ, u x s * ψ (x, s)) =
      (∫ x in Set.Iic (γ s), (dampingFactor σ s * U₀) * ψ (x, s)) +
      ∫ x in Set.Ioi (γ s), (dampingFactor σ s * U₁) * ψ (x, s) := by
    filter_upwards [hu] with s hus
    rw [integral_split_one (γ s) (hu_int s)]; congr 1
    · refine setIntegral_congr_off_finite measurableSet_Iic {γ s} fun x hx ↦ ?_
      have hne : x ≠ γ s := by simpa using hx.2
      rw [hus x hne, ite_eq_left_iff.mpr (fun h ↦ (h (lt_of_le_of_ne hx.1 hne)).elim)]
    · refine setIntegral_congr_off_finite measurableSet_Ioi ∅ fun x hx ↦ ?_
      have hgt : γ s < x := hx.1
      rw [hus x hgt.ne', ite_eq_right_iff.mpr (fun h ↦ (lt_asymm h hgt).elim)]
  have hut := hu.self_of_nhds
  have hg : (∫ x : ℝ, (u x t * partialT ψ x t + f x t * partialX ψ x t -
      σ t * u x t * ψ (x, t))) =
      (∫ x in Set.Iic (γ t), ((dampingFactor σ t * U₀) * partialT ψ x t + Φ₀ * partialX ψ x t -
        σ t * (dampingFactor σ t * U₀) * ψ (x, t))) +
      ∫ x in Set.Ioi (γ t), ((dampingFactor σ t * U₁) * partialT ψ x t + Φ₁ * partialX ψ x t -
        σ t * (dampingFactor σ t * U₁) * ψ (x, t)) := by
    rw [integral_split_one (γ t) hg_int]; congr 1
    · refine setIntegral_congr_off_finite measurableSet_Iic {γ t} fun x hx ↦ ?_
      have hne : x ≠ γ t := by simpa using hx.2
      have hlt : x < γ t := lt_of_le_of_ne hx.1 hne
      simp only [hut x hne, hf x hne, hlt, ↓reduceIte]
    · refine setIntegral_congr_off_finite measurableSet_Ioi ∅ fun x hx ↦ ?_
      have hgt : γ t < x := hx.1; have hnot : ¬ x < γ t := not_lt.mpr hgt.le
      simp only [hut x hgt.ne', hf x hgt.ne', hnot, ↓reduceIte]
  rw [hg]
  exact ((hasDerivAt_leftRay_const hσ hψ hsupp hγ (U₀ := U₀) (Φ₀ := Φ₀)).add
    (hasDerivAt_rightRay_const hσ hψ hsupp hγ (U₀ := U₁) (Φ₀ := Φ₁))).congr_of_eventuallyEq hS
    |>.congr_deriv (by ring)

theorem hasDerivAt_slab_threeConst {σ : ℝ → ℝ} (hσ : Continuous σ)
    {u f : ℝ → ℝ → ℝ} {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hsupp : HasCompactSupport ψ)
    {γ₁ γ₂ : ℝ → ℝ} {γ₁' γ₂' t U₀ U₁ U₂ Φ₀ Φ₁ Φ₂ : ℝ}
    (hu_int : ∀ s : ℝ, Integrable (fun x ↦ u x s * ψ (x, s)))
    (hg_int : Integrable (fun x ↦ u x t * partialT ψ x t + f x t * partialX ψ x t -
      σ t * u x t * ψ (x, t)))
    (hγ₁ : HasDerivAt γ₁ γ₁' t) (hγ₂ : HasDerivAt γ₂ γ₂' t)
    (hord : ∀ᶠ s in 𝓝 t, γ₁ s ≤ γ₂ s)
    (hu : ∀ᶠ s in 𝓝 t, ∀ x : ℝ, x ≠ γ₁ s → x ≠ γ₂ s →
      u x s = if x < γ₁ s then dampingFactor σ s * U₀
        else if x < γ₂ s then dampingFactor σ s * U₁ else dampingFactor σ s * U₂)
    (hf : ∀ x : ℝ, x ≠ γ₁ t → x ≠ γ₂ t →
      f x t = if x < γ₁ t then Φ₀ else if x < γ₂ t then Φ₁ else Φ₂) :
    HasDerivAt (fun s ↦ ∫ x : ℝ, u x s * ψ (x, s))
      ((∫ x : ℝ, (u x t * partialT ψ x t + f x t * partialX ψ x t - σ t * u x t * ψ (x, t))) +
        ((Φ₁ - dampingFactor σ t * U₁ * γ₁') - (Φ₀ - dampingFactor σ t * U₀ * γ₁')) *
          ψ (γ₁ t, t) +
        ((Φ₂ - dampingFactor σ t * U₂ * γ₂') - (Φ₁ - dampingFactor σ t * U₁ * γ₂')) *
          ψ (γ₂ t, t)) t := by
  have hS : ∀ᶠ s in 𝓝 t, (∫ x : ℝ, u x s * ψ (x, s)) =
      (∫ x in Set.Iic (γ₁ s), (dampingFactor σ s * U₀) * ψ (x, s)) +
      (∫ x in Set.Ioc (γ₁ s) (γ₂ s), (dampingFactor σ s * U₁) * ψ (x, s)) +
      ∫ x in Set.Ioi (γ₂ s), (dampingFactor σ s * U₂) * ψ (x, s) := by
    filter_upwards [hord, hu] with s hs_ord hus
    rw [integral_split_two hs_ord (hu_int s)]; congr 1
    · congr 1
      · refine setIntegral_congr_off_finite measurableSet_Iic {γ₁ s, γ₂ s} fun x hx ↦ ?_
        simp only [Set.mem_sdiff, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
          mem_singleton_iff, not_or] at hx
        simp only [hus x hx.2.1 hx.2.2, lt_of_le_of_ne hx.1 hx.2.1, ↓reduceIte]
      · refine setIntegral_congr_off_finite measurableSet_Ioc {γ₁ s, γ₂ s} fun x hx ↦ ?_
        simp only [Set.mem_sdiff, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
          mem_singleton_iff, not_or] at hx
        simp only [hus x hx.2.1 hx.2.2, not_lt.mpr hx.1.1.le,
          lt_of_le_of_ne hx.1.2 hx.2.2, ↓reduceIte]
    · refine setIntegral_congr_off_finite measurableSet_Ioi {γ₁ s, γ₂ s} fun x hx ↦ ?_
      simp only [Set.mem_sdiff, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
        mem_singleton_iff, not_or] at hx
      simp only [hus x hx.2.1 hx.2.2, not_lt.mpr (hs_ord.trans hx.1.le),
        not_lt.mpr hx.1.le, ↓reduceIte]
  have hut := hu.self_of_nhds; have hord_t := hord.self_of_nhds
  have hg : (∫ x : ℝ, (u x t * partialT ψ x t + f x t * partialX ψ x t -
      σ t * u x t * ψ (x, t))) =
      (∫ x in Set.Iic (γ₁ t), ((dampingFactor σ t * U₀) * partialT ψ x t + Φ₀ * partialX ψ x t -
        σ t * (dampingFactor σ t * U₀) * ψ (x, t))) +
      (∫ x in Set.Ioc (γ₁ t) (γ₂ t), ((dampingFactor σ t * U₁) * partialT ψ x t +
        Φ₁ * partialX ψ x t - σ t * (dampingFactor σ t * U₁) * ψ (x, t))) +
      ∫ x in Set.Ioi (γ₂ t), ((dampingFactor σ t * U₂) * partialT ψ x t + Φ₂ * partialX ψ x t -
        σ t * (dampingFactor σ t * U₂) * ψ (x, t)) := by
    rw [integral_split_two hord_t hg_int]; congr 1
    · congr 1
      · refine setIntegral_congr_off_finite measurableSet_Iic {γ₁ t, γ₂ t} fun x hx ↦ ?_
        simp only [Set.mem_sdiff, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
          mem_singleton_iff, not_or] at hx
        simp only [hut x hx.2.1 hx.2.2, hf x hx.2.1 hx.2.2, lt_of_le_of_ne hx.1 hx.2.1, ↓reduceIte]
      · refine setIntegral_congr_off_finite measurableSet_Ioc {γ₁ t, γ₂ t} fun x hx ↦ ?_
        simp only [Set.mem_sdiff, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
          mem_singleton_iff, not_or] at hx
        simp only [hut x hx.2.1 hx.2.2, hf x hx.2.1 hx.2.2, not_lt.mpr hx.1.1.le,
          lt_of_le_of_ne hx.1.2 hx.2.2, ↓reduceIte]
    · refine setIntegral_congr_off_finite measurableSet_Ioi {γ₁ t, γ₂ t} fun x hx ↦ ?_
      simp only [Set.mem_sdiff, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
        mem_singleton_iff, not_or] at hx
      simp only [hut x hx.2.1 hx.2.2, hf x hx.2.1 hx.2.2, not_lt.mpr (hord_t.trans hx.1.le),
        not_lt.mpr hx.1.le, ↓reduceIte]
  rw [hg]
  exact (((hasDerivAt_leftRay_const hσ hψ hsupp hγ₁ (U₀ := U₀) (Φ₀ := Φ₀)).add
    (hasDerivAt_midSector_const hσ hψ hsupp hγ₁ hγ₂ (U₀ := U₁) (Φ₀ := Φ₁) hord)).add
    (hasDerivAt_rightRay_const hσ hψ hsupp hγ₂ (U₀ := U₂) (Φ₀ := Φ₂))).congr_of_eventuallyEq hS
    |>.congr_deriv (by ring)

theorem hasDerivAt_slab_rareLeft {σ : ℝ → ℝ} (hσ : Continuous σ)
    {u f : ℝ → ℝ → ℝ} {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hsupp : HasCompactSupport ψ)
    {x₀ r t : ℝ} (ht : 0 < t)
    {γ₀ γ₁ γ₂ : ℝ → ℝ} {γ₀' γ₁' γ₂' U₀ U₁ U₂ Φ₀ Φ₁ Φ₂ : ℝ}
    (hx₀ : x₀ < γ₀ t)
    (hu_int : ∀ s : ℝ, Integrable (fun x ↦ u x s * ψ (x, s)))
    (hg_int : Integrable (fun x ↦ u x t * partialT ψ x t + f x t * partialX ψ x t -
      σ t * u x t * ψ (x, t)))
    (hγ₀ : HasDerivAt γ₀ γ₀' t) (hγ₁ : HasDerivAt γ₁ γ₁' t) (hγ₂ : HasDerivAt γ₂ γ₂' t)
    (hord : ∀ᶠ s in 𝓝 t, γ₀ s ≤ γ₁ s ∧ γ₁ s ≤ γ₂ s)
    (hu : ∀ᶠ s in 𝓝 t, ∀ x : ℝ, x ≠ γ₀ s → x ≠ γ₁ s → x ≠ γ₂ s →
      u x s = if x < γ₀ s then dampingFactor σ s * U₀
        else if x < γ₁ s then dampingFactor σ s * (r * rarefactionStateV x₀ x (rescaledTime σ s))
        else if x < γ₂ s then dampingFactor σ s * U₁ else dampingFactor σ s * U₂)
    (hf : ∀ x : ℝ, x ≠ γ₀ t → x ≠ γ₁ t → x ≠ γ₂ t →
      f x t = if x < γ₀ t then Φ₀
        else if x < γ₁ t then r * auxFluxV (rarefactionStateV x₀ x (rescaledTime σ t))
        else if x < γ₂ t then Φ₁ else Φ₂) :
    let V₀ := rarefactionStateV x₀ (γ₀ t) (rescaledTime σ t)
    let V₁ := rarefactionStateV x₀ (γ₁ t) (rescaledTime σ t)
    HasDerivAt (fun s ↦ ∫ x : ℝ, u x s * ψ (x, s))
      ((∫ x : ℝ, (u x t * partialT ψ x t + f x t * partialX ψ x t - σ t * u x t * ψ (x, t))) +
        ((r * auxFluxV V₀ - dampingFactor σ t * (r * V₀) * γ₀') -
          (Φ₀ - dampingFactor σ t * U₀ * γ₀')) * ψ (γ₀ t, t) +
        ((Φ₁ - dampingFactor σ t * U₁ * γ₁') -
          (r * auxFluxV V₁ - dampingFactor σ t * (r * V₁) * γ₁')) * ψ (γ₁ t, t) +
        ((Φ₂ - dampingFactor σ t * U₂ * γ₂') - (Φ₁ - dampingFactor σ t * U₁ * γ₂')) *
          ψ (γ₂ t, t)) t := by
  intro V₀ V₁
  have hS : ∀ᶠ s in 𝓝 t, (∫ x : ℝ, u x s * ψ (x, s)) =
      (∫ x in Set.Iic (γ₀ s), (dampingFactor σ s * U₀) * ψ (x, s)) +
      (∫ x in Set.Ioc (γ₀ s) (γ₁ s),
        (dampingFactor σ s * (r * rarefactionStateV x₀ x (rescaledTime σ s))) * ψ (x, s)) +
      (∫ x in Set.Ioc (γ₁ s) (γ₂ s), (dampingFactor σ s * U₁) * ψ (x, s)) +
      ∫ x in Set.Ioi (γ₂ s), (dampingFactor σ s * U₂) * ψ (x, s) := by
    filter_upwards [hord, hu] with s hs_ord hus
    rw [integral_split_three hs_ord.1 hs_ord.2 (hu_int s)]
    congr 1
    · congr 1
      · congr 1
        · refine setIntegral_congr_off_finite measurableSet_Iic {γ₀ s, γ₁ s, γ₂ s} fun x hx ↦ ?_
          simp only [Set.mem_sdiff, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
            mem_singleton_iff, not_or] at hx
          simp only [hus x hx.2.1 hx.2.2.1 hx.2.2.2, lt_of_le_of_ne hx.1 hx.2.1, ↓reduceIte]
        · refine setIntegral_congr_off_finite measurableSet_Ioc {γ₀ s, γ₁ s, γ₂ s} fun x hx ↦ ?_
          simp only [Set.mem_sdiff, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
            mem_singleton_iff, not_or] at hx
          simp only [hus x hx.2.1 hx.2.2.1 hx.2.2.2, not_lt.mpr hx.1.1.le,
            lt_of_le_of_ne hx.1.2 hx.2.2.1, ↓reduceIte]
      · refine setIntegral_congr_off_finite measurableSet_Ioc {γ₀ s, γ₁ s, γ₂ s} fun x hx ↦ ?_
        simp only [Set.mem_sdiff, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
          mem_singleton_iff, not_or] at hx
        simp only [hus x hx.2.1 hx.2.2.1 hx.2.2.2, not_lt.mpr (hs_ord.1.trans hx.1.1.le),
          not_lt.mpr hx.1.1.le, lt_of_le_of_ne hx.1.2 hx.2.2.2, ↓reduceIte]
    · refine setIntegral_congr_off_finite measurableSet_Ioi {γ₀ s, γ₁ s, γ₂ s} fun x hx ↦ ?_
      simp only [Set.mem_sdiff, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
        mem_singleton_iff, not_or] at hx
      simp only [hus x hx.2.1 hx.2.2.1 hx.2.2.2,
        not_lt.mpr ((hs_ord.1.trans hs_ord.2).trans hx.1.le),
        not_lt.mpr (hs_ord.2.trans hx.1.le), not_lt.mpr hx.1.le, ↓reduceIte]
  have hut := hu.self_of_nhds; have hord_t := hord.self_of_nhds
  have hg : (∫ x : ℝ, (u x t * partialT ψ x t + f x t * partialX ψ x t -
      σ t * u x t * ψ (x, t))) =
      (∫ x in Set.Iic (γ₀ t), ((dampingFactor σ t * U₀) * partialT ψ x t + Φ₀ * partialX ψ x t -
        σ t * (dampingFactor σ t * U₀) * ψ (x, t))) +
      (∫ x in Set.Ioc (γ₀ t) (γ₁ t),
        ((dampingFactor σ t * (r * rarefactionStateV x₀ x (rescaledTime σ t))) * partialT ψ x t +
          (r * auxFluxV (rarefactionStateV x₀ x (rescaledTime σ t))) * partialX ψ x t -
          σ t * (dampingFactor σ t * (r * rarefactionStateV x₀ x (rescaledTime σ t))) *
            ψ (x, t))) +
      (∫ x in Set.Ioc (γ₁ t) (γ₂ t), ((dampingFactor σ t * U₁) * partialT ψ x t +
        Φ₁ * partialX ψ x t - σ t * (dampingFactor σ t * U₁) * ψ (x, t))) +
      ∫ x in Set.Ioi (γ₂ t), ((dampingFactor σ t * U₂) * partialT ψ x t + Φ₂ * partialX ψ x t -
        σ t * (dampingFactor σ t * U₂) * ψ (x, t)) := by
    rw [integral_split_three hord_t.1 hord_t.2 hg_int]
    congr 1
    · congr 1
      · congr 1
        · refine setIntegral_congr_off_finite measurableSet_Iic {γ₀ t, γ₁ t, γ₂ t} fun x hx ↦ ?_
          simp only [Set.mem_sdiff, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
            mem_singleton_iff, not_or] at hx
          simp only [hut x hx.2.1 hx.2.2.1 hx.2.2.2, hf x hx.2.1 hx.2.2.1 hx.2.2.2,
            lt_of_le_of_ne hx.1 hx.2.1, ↓reduceIte]
        · refine setIntegral_congr_off_finite measurableSet_Ioc {γ₀ t, γ₁ t, γ₂ t} fun x hx ↦ ?_
          simp only [Set.mem_sdiff, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
            mem_singleton_iff, not_or] at hx
          simp only [hut x hx.2.1 hx.2.2.1 hx.2.2.2, hf x hx.2.1 hx.2.2.1 hx.2.2.2,
            not_lt.mpr hx.1.1.le, lt_of_le_of_ne hx.1.2 hx.2.2.1, ↓reduceIte]
      · refine setIntegral_congr_off_finite measurableSet_Ioc {γ₀ t, γ₁ t, γ₂ t} fun x hx ↦ ?_
        simp only [Set.mem_sdiff, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
          mem_singleton_iff, not_or] at hx
        simp only [hut x hx.2.1 hx.2.2.1 hx.2.2.2, hf x hx.2.1 hx.2.2.1 hx.2.2.2,
          not_lt.mpr (hord_t.1.trans hx.1.1.le), not_lt.mpr hx.1.1.le,
          lt_of_le_of_ne hx.1.2 hx.2.2.2, ↓reduceIte]
    · refine setIntegral_congr_off_finite measurableSet_Ioi {γ₀ t, γ₁ t, γ₂ t} fun x hx ↦ ?_
      simp only [Set.mem_sdiff, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
        mem_singleton_iff, not_or] at hx
      simp only [hut x hx.2.1 hx.2.2.1 hx.2.2.2, hf x hx.2.1 hx.2.2.1 hx.2.2.2,
        not_lt.mpr ((hord_t.1.trans hord_t.2).trans hx.1.le),
        not_lt.mpr (hord_t.2.trans hx.1.le), not_lt.mpr hx.1.le, ↓reduceIte]
  rw [hg]
  exact ((((hasDerivAt_leftRay_const hσ hψ hsupp hγ₀ (U₀ := U₀) (Φ₀ := Φ₀)).add
    (hasDerivAt_midSector_rarefaction hσ hψ (x₀ := x₀) (r := r) ht hx₀ hγ₀ hγ₁
      (hord.mono fun _ h ↦ h.1))).add
    (hasDerivAt_midSector_const hσ hψ hsupp hγ₁ hγ₂ (U₀ := U₁) (Φ₀ := Φ₁)
      (hord.mono fun _ h ↦ h.2))).add
    (hasDerivAt_rightRay_const hσ hψ hsupp hγ₂ (U₀ := U₂) (Φ₀ := Φ₂))).congr_of_eventuallyEq hS
    |>.congr_deriv (by dsimp only [V₀, V₁]; ring)


end Papers.arxiv_2607_29029
