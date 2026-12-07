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

public import Papers.arxiv_2607_29029.ClassicalRarefactionSolution
public import Papers.arxiv_2607_29029.WeakFormulation

import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Order.Basic

/-!
# Classical Rarefaction Cauchy and Distributional Weak Solutions

Verifies that the explicit classical rarefaction interaction solution
`(classicalRareSolV, classicalRareSolWMeasure)` satisfies the global Cauchy weak formulation
(`isCauchyWeakSolution_classicalRareSol`) and the open upper half-plane distributional weak
formulation (`isDistributionalWeakSolution_classicalRareSol`) for every `0 < ε` across Cases 3
and 4 under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_29029.isCauchyWeakSolution_classicalRareSol`: global Cauchy weak solution
  theorem across all classical rarefaction regimes for `0 < ε`.
* `Papers.arxiv_2607_29029.isDistributionalWeakSolution_classicalRareSol`: global
  distributional weak solution theorem on the open upper half-plane for `0 < ε`.

## Source correspondence

* Theorem 3.1, Eq. (30b) — global weak
  solution verification in Cases 3 and 4.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_29029

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

/-! ### 2. Global Cauchy and Distributional Weak Solution Verification (`0 < ε`) -/

private noncomputable def tauPreimageFinset (σ : ℝ → ℝ) (c : ℝ) : Finset ℝ := by
  classical
  exact if h : ∃ t : ℝ, rescaledTime σ t = c then {h.choose} else ∅

private lemma rescaledTime_ne_of_notMem_tauPreimageFinset {σ : ℝ → ℝ} (hσ : Continuous σ)
    {c t : ℝ} (ht : t ∉ tauPreimageFinset σ c) : rescaledTime σ t ≠ c := by
  classical
  intro heq
  have ht_eq := (strictMono_rescaledTime hσ).injective
    (heq.trans (⟨t, heq⟩ : ∃ s, rescaledTime σ s = c).choose_spec.symm)
  exact ht (by simp [tauPreimageFinset, show ∃ s, rescaledTime σ s = c from ⟨t, heq⟩, ht_eq])

private lemma tendsto_ite_lt_within {γ f g : ℝ → ℝ} {t₀ x a b : ℝ}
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

private lemma tendsto_rareState_within {σ : ℝ → ℝ} (hσ : Continuous σ) {x₀ v₁ v₂ x t₀ : ℝ}
    (hv₂ : 0 ≤ v₂) (hv₁₂ : v₂ ≤ v₁) (h1 : charCurve1 x₀ v₁ (rescaledTime σ t₀) < x)
    (h2 : x < charCurve1 x₀ v₂ (rescaledTime σ t₀)) :
    Tendsto (fun t ↦ rarefactionStateV x₀ x (rescaledTime σ t)) (nhdsWithin t₀ (Set.Ici 0))
      (𝓝 (rarefactionStateV x₀ x (rescaledTime σ t₀))) := by
  have hlt_c := h1.trans h2
  have hv_lt : v₂ < v₁ := by
    by_contra hge; rw [le_antisymm hv₁₂ (not_lt.mp hge)] at hlt_c; exact lt_irrefl _ hlt_c
  have hτ0 := classicalRare_tau_pos_of_charCurve1_lt hv₂ hv_lt hlt_c
  have hx₀ : x₀ < x :=
    (by rw [charCurve1_def]; linarith [div_nonneg hτ0.le (sq_nonneg (1 + v₁))] :
      x₀ ≤ charCurve1 x₀ v₁ (rescaledTime σ t₀)).trans_lt h1
  simp_rw [rarefactionStateV_def]
  exact (((((continuous_rescaledTime hσ).continuousAt.div continuousAt_const
    (sub_ne_zero.mpr hx₀.ne')).sqrt).sub continuousAt_const)).continuousWithinAt

private lemma tendsto_classicalRareAuxV_within {σ : ℝ → ℝ} (hσ : Continuous σ)
    {vMinus vMid vPlus ε x t₀ : ℝ}
    (hreg : (0 < vMinus ∧ 0 ≤ vPlus ∧ vPlus ≤ vMid) ∨ (vMinus = 0 ∧ vMid = 0 ∧ vPlus = 0))
    (hε : 0 < ε) (hne_sc : x ≠ case3ShockCurve vMinus vMid vPlus ε (rescaledTime σ t₀))
    (hne_m0 : x ≠ charCurve1 (-ε) vMinus (rescaledTime σ t₀))
    (hne_d0 : x ≠ charCurve1 (-ε) vMid (rescaledTime σ t₀))
    (hne_d1 : x ≠ charCurve1 ε vMid (rescaledTime σ t₀))
    (hne_p1 : x ≠ charCurve1 ε vPlus (rescaledTime σ t₀)) :
    Tendsto (fun t ↦ classicalRareAuxV vMinus vMid vPlus ε x (rescaledTime σ t))
      (nhdsWithin t₀ (Set.Ici 0))
      (𝓝 (classicalRareAuxV vMinus vMid vPlus ε x (rescaledTime σ t₀))) := by
  have hvPlus := vPlus_nonneg_of_classicalRare hreg
  have hvpm : vPlus ≤ vMid := by rcases hreg with ⟨_, _, h⟩ | ⟨_, rfl, rfl⟩ <;> linarith
  have hc1 : ∀ y v, ContinuousAt (fun t ↦ charCurve1 y v (rescaledTime σ t)) t₀ := fun y v ↦
    (hasDerivAt_charCurve1_rescaledTime hσ y v t₀).continuousAt
  simp_rw [classicalRareAuxV_def]
  by_cases hlt : vMinus < vMid
  · have hvMinus : 0 < vMinus := by rcases hreg with ⟨hm, _⟩ | ⟨rfl, rfl, _⟩ <;> linarith
    have hsc : ContinuousAt (fun t ↦ case3ShockCurve vMinus vMid vPlus ε (rescaledTime σ t)) t₀ :=
      ((continuous_case3ShockCurve (vPlus := vPlus) hvMinus hlt hε).comp
        (continuous_rescaledTime hσ)).continuousAt
    simp only [hlt, ↓reduceIte]
    exact tendsto_ite_lt_within hsc hne_sc (fun _ ↦ tendsto_const_nhds) fun _ ↦
      tendsto_ite_lt_within (hc1 ε vMid) hne_d1 (fun _ ↦ tendsto_const_nhds) fun hx_d1 ↦
        tendsto_ite_lt_within (hc1 ε vPlus) hne_p1
          (fun hx_p1 ↦ tendsto_rareState_within hσ hvPlus hvpm hx_d1 hx_p1)
          (fun _ ↦ tendsto_const_nhds)
  · simp only [hlt, ↓reduceIte]
    exact tendsto_ite_lt_within (hc1 (-ε) vMinus) hne_m0 (fun _ ↦ tendsto_const_nhds) fun hx_m0 ↦
      tendsto_ite_lt_within (hc1 (-ε) vMid) hne_d0
        (fun hx_d0 ↦ tendsto_rareState_within hσ (hvPlus.trans hvpm) (not_lt.mp hlt) hx_m0 hx_d0)
        fun _ ↦ tendsto_ite_lt_within (hc1 ε vMid) hne_d1 (fun _ ↦ tendsto_const_nhds) fun hx_d1 ↦
          tendsto_ite_lt_within (hc1 ε vPlus) hne_p1
            (fun hx_p1 ↦ tendsto_rareState_within hσ hvPlus hvpm hx_d1 hx_p1)
            (fun _ ↦ tendsto_const_nhds)

private lemma continuousOn_slice_classicalRareSolV {σ : ℝ → ℝ} (hσ : Continuous σ)
    {vMinus vMid vPlus ε : ℝ}
    (hreg : (0 < vMinus ∧ 0 ≤ vPlus ∧ vPlus ≤ vMid) ∨ (vMinus = 0 ∧ vMid = 0 ∧ vPlus = 0))
    (hε : 0 < ε) {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hsupp : HasCompactSupport ψ) :
    ContinuousOn (fun t : ℝ ↦ ∫ x : ℝ, classicalRareSolV σ vMinus vMid vPlus ε x t * ψ (x, t))
      (Set.Ici 0) := by
  refine continuousOn_sliceIntegral_of_tendsto_off_finite
    (isLocallyBoundedOnHalfPlane_classicalRareSolV hσ ε hreg) hψ.continuous hsupp
    fun t₀ _ ↦ ⟨{case3ShockCurve vMinus vMid vPlus ε (rescaledTime σ t₀),
      charCurve1 (-ε) vMinus (rescaledTime σ t₀), charCurve1 (-ε) vMid (rescaledTime σ t₀),
      charCurve1 ε vMid (rescaledTime σ t₀), charCurve1 ε vPlus (rescaledTime σ t₀)},
      fun x hxF ↦ ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxF
  rcases hxF with ⟨h1, h2, h3, h4, h5⟩
  simp_rw [classicalRareSolV_def]
  exact (continuous_dampingFactor hσ).continuousAt.continuousWithinAt.mul
    (tendsto_classicalRareAuxV_within hσ hreg hε h1 h2 h3 h4 h5)

private lemma continuousOn_slice_classicalRareSolW {σ : ℝ → ℝ} (hσ : Continuous σ)
    {vMinus vMid vPlus ε : ℝ} (wMinus wMid wPlus : ℝ)
    (hreg : (0 < vMinus ∧ 0 ≤ vPlus ∧ vPlus ≤ vMid) ∨ (vMinus = 0 ∧ vMid = 0 ∧ vPlus = 0))
    (hε : 0 < ε) {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hsupp : HasCompactSupport ψ) :
    ContinuousOn (fun t : ℝ ↦ ∫ x : ℝ,
      classicalRareSolW σ vMinus wMinus vMid wMid vPlus wPlus ε x t * ψ (x, t)) (Set.Ici 0) := by
  refine continuousOn_sliceIntegral_of_tendsto_off_finite
    (isLocallyBoundedOnHalfPlane_classicalRareSolW hσ wMinus wMid wPlus ε hreg)
    hψ.continuous hsupp fun t₀ _ ↦
      ⟨{case3ShockCurve vMinus vMid vPlus ε (rescaledTime σ t₀),
        charCurve1 (-ε) vMinus (rescaledTime σ t₀), charCurve1 (-ε) vMid (rescaledTime σ t₀),
        charCurve1 ε vMid (rescaledTime σ t₀), charCurve1 ε vPlus (rescaledTime σ t₀),
        leftContactCurve vMid vPlus ε (rescaledTime σ t₀),
        contactCurve2 ε vPlus (rescaledTime σ t₀)}, fun x hxF ↦ ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxF
  rcases hxF with ⟨h1, h2, h3, h4, h5, h6, h7⟩
  have hV := tendsto_classicalRareAuxV_within hσ hreg hε h1 h2 h3 h4 h5
  have hlc : ContinuousAt (fun t ↦ leftContactCurve vMid vPlus ε (rescaledTime σ t)) t₀ :=
    ((continuous_leftContactCurve (vMid := vMid) (vPlus_nonneg_of_classicalRare hreg) hε).comp
      (continuous_rescaledTime hσ)).continuousAt
  have hc2 := (hasDerivAt_contactCurve2_rescaledTime hσ ε vPlus t₀).continuousAt
  simp_rw [classicalRareSolW_def, classicalRareAuxW_def]
  refine (continuous_dampingFactor hσ).continuousAt.continuousWithinAt.mul
    (tendsto_ite_lt_within hlc h6 (fun _ ↦ ?_) (fun _ ↦
      tendsto_ite_lt_within hc2 h7 (fun _ ↦ ?_) (fun _ ↦ tendsto_const_nhds)))
  · split_ifs <;> [exact tendsto_const_nhds; exact tendsto_const_nhds.mul hV]
  · split_ifs <;> [exact tendsto_const_nhds.mul hV; exact tendsto_const_nhds]

private lemma classicalRare_support_vanish {σ : ℝ → ℝ} (u f : ℝ → ℝ → ℝ) {ψ : ℝ × ℝ → ℝ}
    (hsupp : HasCompactSupport ψ) :
    ∃ T₀ > 0, ∀ t ≥ T₀, (∫ x : ℝ, u x t * ψ (x, t) = 0) ∧
      (∫ x : ℝ, (u x t * partialT ψ x t + f x t * partialX ψ x t -
        σ t * u x t * ψ (x, t)) = 0) := by
  obtain ⟨_, T, _, _, hbox⟩ := exists_box_of_hasCompactSupport_prod hsupp
  refine ⟨T + 1, by linarith, fun t ht ↦ ?_⟩
  have hnot : t ∉ Icc (-T) T := fun h ↦ by linarith [h.2]
  have hz1 : ∀ x : ℝ, u x t * ψ (x, t) = 0 := fun x ↦ by rw [(hbox x t (Or.inr hnot)).1, mul_zero]
  have hz2 : ∀ x : ℝ, u x t * partialT ψ x t + f x t * partialX ψ x t -
      σ t * u x t * ψ (x, t) = 0 := fun x ↦ by
    obtain ⟨h1, h2, h3⟩ := hbox x t (Or.inr hnot); simp [h1, h2, h3]
  simp only [hz1, hz2, integral_zero, and_self]

private lemma split_line_one (a : ℝ) {H : ℝ → ℝ} (hH : Integrable H) :
    ∫ x : ℝ, H x = (∫ x in Set.Iic a, H x) + ∫ x in Set.Ioi a, H x :=
  (intervalIntegral.integral_Iic_add_Ioi hH.integrableOn hH.integrableOn).symm

private lemma split_line_two {a b : ℝ} (hab : a ≤ b) {H : ℝ → ℝ} (hH : Integrable H) :
    ∫ x : ℝ, H x = (∫ x in Set.Iic a, H x) + (∫ x in Set.Ioc a b, H x) +
      ∫ x in Set.Ioi b, H x := by
  rw [split_line_one a hH]; nth_rw 1 [← Ioc_union_Ioi_eq_Ioi hab]
  rw [setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hH.integrableOn hH.integrableOn,
    add_assoc]

private lemma split_line_three {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    {H : ℝ → ℝ} (hH : Integrable H) :
    ∫ x : ℝ, H x = (∫ x in Set.Iic a, H x) + (∫ x in Set.Ioc a b, H x) +
      (∫ x in Set.Ioc b c, H x) + ∫ x in Set.Ioi c, H x := by
  rw [split_line_two hab hH]; nth_rw 1 [← Ioc_union_Ioi_eq_Ioi hbc]
  rw [setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hH.integrableOn hH.integrableOn]
  ring

private lemma rh_shock_cancel {h v₁ v₂ : ℝ} (hh : h ≠ 0) (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂) :
    (langmuirFluxV h (h * v₂) - h * v₂ * (1 / ((1 + v₁) * (1 + v₂) * h))) -
      (langmuirFluxV h (h * v₁) - h * v₁ * (1 / ((1 + v₁) * (1 + v₂) * h))) = 0 := by
  rw [langmuirFluxV_mul_eq hh, langmuirFluxV_mul_eq hh, auxFluxV_def, auxFluxV_def]
  have h1 : 1 + v₁ ≠ 0 := by linarith
  have h2 : 1 + v₂ ≠ 0 := by linarith
  field_simp [h1, h2, hh]; ring

private lemma rare_boundary_cancel {h v : ℝ} (hh : h ≠ 0) :
    (auxFluxV v - h * v * charSpeed1 h v) -
      (langmuirFluxV h (h * v) - h * v * charSpeed1 h v) = 0 := by
  rw [langmuirFluxV_mul_eq hh]; ring

private lemma contact_boundary_cancel {h v w : ℝ} (hh : h ≠ 0) (hv : 0 ≤ v) :
    langmuirFluxW h (h * v) (h * w) - h * w * charSpeed2 h v = 0 := by
  rw [langmuirFluxW_def, charSpeed2_def]
  have h1 : 1 + v ≠ 0 := by linarith
  have h2 : h + h * v ≠ 0 := by rw [show h + h * v = h * (1 + v) by ring]; exact mul_ne_zero hh h1
  field_simp [hh, h1, h2]; ring

private lemma langmuirFluxW_const_mul (h v r : ℝ) :
    langmuirFluxW h v (r * v) = r * langmuirFluxV h v := by
  rw [langmuirFluxW_def, langmuirFluxV_def]; ring

private lemma integrable_mul_psi {u : ℝ → ℝ → ℝ} (hu : Measurable (uncurry u)) {ψ : ℝ × ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hsupp : HasCompactSupport ψ) {s C : ℝ} (hC : ∀ x, |u x s| ≤ C) :
    Integrable (fun x ↦ u x s * ψ (x, s)) :=
  ((integrability_psi_and_partials_slices hψ hsupp s).1.norm.const_mul C).mono'
    ((hu.comp (measurable_id.prodMk measurable_const)).mul
      (hψ.continuous.comp
        (continuous_id.prodMk continuous_const)).measurable).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_right (hC x) (abs_nonneg _))

private lemma hasDerivAt_w_Iic_const {σ : ℝ → ℝ} (hσ : Continuous σ) {ψ : ℝ × ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hsupp : HasCompactSupport ψ) {v w : ℝ → ℝ → ℝ}
    {γ : ℝ → ℝ} {γ' t V₀ W₀ : ℝ} (hγ : HasDerivAt γ γ' t)
    (hv : ∀ x < γ t, v x t = dampingFactor σ t * V₀)
    (hw : ∀ᶠ s in 𝓝 t, ∀ x < γ s, w x s = dampingFactor σ s * W₀) :
    let Φt := langmuirFluxW (dampingFactor σ t) (dampingFactor σ t * V₀) (dampingFactor σ t * W₀)
    HasDerivAt (fun s ↦ ∫ x in Set.Iic (γ s), w x s * ψ (x, s))
      ((∫ x in Set.Iic (γ t), (w x t * partialT ψ x t +
          langmuirFluxW (dampingFactor σ t) (v x t) (w x t) * partialX ψ x t -
          σ t * w x t * ψ (x, t))) - (Φt - dampingFactor σ t * W₀ * γ') * ψ (γ t, t)) t := by
  intro Φt
  have hev : (fun s ↦ ∫ x in Set.Iic (γ s), w x s * ψ (x, s)) =ᶠ[𝓝 t]
      fun s ↦ ∫ x in Set.Iic (γ s), (dampingFactor σ s * W₀) * ψ (x, s) :=
    hw.mono fun s hs ↦ setIntegral_congr_off_finite measurableSet_Iic {γ s} fun x hx ↦ by
      rw [hs x (lt_of_le_of_ne hx.1 (by simpa using hx.2))]
  have hg : ∫ x in Set.Iic (γ t),
        ((dampingFactor σ t * W₀) * partialT ψ x t + Φt * partialX ψ x t -
          σ t * (dampingFactor σ t * W₀) * ψ (x, t)) =
      ∫ x in Set.Iic (γ t), (w x t * partialT ψ x t +
        langmuirFluxW (dampingFactor σ t) (v x t) (w x t) * partialX ψ x t -
        σ t * w x t * ψ (x, t)) :=
    setIntegral_congr_off_finite measurableSet_Iic {γ t} fun x hx ↦ by
      have hlt := lt_of_le_of_ne hx.1 (by simpa using hx.2)
      rw [hw.self_of_nhds x hlt, hv x hlt]
  exact ((hasDerivAt_leftRay_const hσ hψ hsupp hγ (U₀ := W₀)
    (Φ₀ := Φt)).congr_of_eventuallyEq hev).congr_deriv (by rw [hg])

private lemma hasDerivAt_w_Ioi_const {σ : ℝ → ℝ} (hσ : Continuous σ) {ψ : ℝ × ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hsupp : HasCompactSupport ψ) {v w : ℝ → ℝ → ℝ}
    {γ : ℝ → ℝ} {γ' t V₀ W₀ : ℝ} (hγ : HasDerivAt γ γ' t)
    (hv : ∀ x > γ t, v x t = dampingFactor σ t * V₀)
    (hw : ∀ᶠ s in 𝓝 t, ∀ x > γ s, w x s = dampingFactor σ s * W₀) :
    let Φt := langmuirFluxW (dampingFactor σ t) (dampingFactor σ t * V₀) (dampingFactor σ t * W₀)
    HasDerivAt (fun s ↦ ∫ x in Set.Ioi (γ s), w x s * ψ (x, s))
      ((∫ x in Set.Ioi (γ t), (w x t * partialT ψ x t +
          langmuirFluxW (dampingFactor σ t) (v x t) (w x t) * partialX ψ x t -
          σ t * w x t * ψ (x, t))) + (Φt - dampingFactor σ t * W₀ * γ') * ψ (γ t, t)) t := by
  intro Φt
  have hev : (fun s ↦ ∫ x in Set.Ioi (γ s), w x s * ψ (x, s)) =ᶠ[𝓝 t]
      fun s ↦ ∫ x in Set.Ioi (γ s), (dampingFactor σ s * W₀) * ψ (x, s) :=
    hw.mono fun s hs ↦ setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by rw [hs x hx]
  have hg : ∫ x in Set.Ioi (γ t),
        ((dampingFactor σ t * W₀) * partialT ψ x t + Φt * partialX ψ x t -
          σ t * (dampingFactor σ t * W₀) * ψ (x, t)) =
      ∫ x in Set.Ioi (γ t), (w x t * partialT ψ x t +
        langmuirFluxW (dampingFactor σ t) (v x t) (w x t) * partialX ψ x t -
        σ t * w x t * ψ (x, t)) :=
    setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by rw [hw.self_of_nhds x hx, hv x hx]
  exact ((hasDerivAt_rightRay_const hσ hψ hsupp hγ (U₀ := W₀)
    (Φ₀ := Φt)).congr_of_eventuallyEq hev).congr_deriv (by rw [hg])

private lemma hasDerivAt_w_Ioc_const {σ : ℝ → ℝ} (hσ : Continuous σ) {ψ : ℝ × ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hsupp : HasCompactSupport ψ) {v w : ℝ → ℝ → ℝ}
    {γ₁ γ₂ : ℝ → ℝ} {γ₁' γ₂' t V₀ W₀ : ℝ} (hγ₁ : HasDerivAt γ₁ γ₁' t) (hγ₂ : HasDerivAt γ₂ γ₂' t)
    (hγ_le : ∀ᶠ s in 𝓝 t, γ₁ s ≤ γ₂ s)
    (hv : ∀ x ∈ Set.Ioo (γ₁ t) (γ₂ t), v x t = dampingFactor σ t * V₀)
    (hw : ∀ᶠ s in 𝓝 t, ∀ x ∈ Set.Ioo (γ₁ s) (γ₂ s), w x s = dampingFactor σ s * W₀) :
    let Φt := langmuirFluxW (dampingFactor σ t) (dampingFactor σ t * V₀) (dampingFactor σ t * W₀)
    HasDerivAt (fun s ↦ ∫ x in Set.Ioc (γ₁ s) (γ₂ s), w x s * ψ (x, s))
      ((∫ x in Set.Ioc (γ₁ t) (γ₂ t), (w x t * partialT ψ x t +
          langmuirFluxW (dampingFactor σ t) (v x t) (w x t) * partialX ψ x t -
          σ t * w x t * ψ (x, t))) - (Φt - dampingFactor σ t * W₀ * γ₂') * ψ (γ₂ t, t) +
        (Φt - dampingFactor σ t * W₀ * γ₁') * ψ (γ₁ t, t)) t := by
  intro Φt
  have hev : (fun s ↦ ∫ x in Set.Ioc (γ₁ s) (γ₂ s), w x s * ψ (x, s)) =ᶠ[𝓝 t]
      fun s ↦ ∫ x in Set.Ioc (γ₁ s) (γ₂ s), (dampingFactor σ s * W₀) * ψ (x, s) :=
    hw.mono fun s hs ↦ setIntegral_congr_off_finite measurableSet_Ioc {γ₂ s} fun x hx ↦ by
      rw [hs x ⟨hx.1.1, lt_of_le_of_ne hx.1.2 (by simpa using hx.2)⟩]
  have hg : ∫ x in Set.Ioc (γ₁ t) (γ₂ t), ((dampingFactor σ t * W₀) * partialT ψ x t +
        Φt * partialX ψ x t - σ t * (dampingFactor σ t * W₀) * ψ (x, t)) =
      ∫ x in Set.Ioc (γ₁ t) (γ₂ t), (w x t * partialT ψ x t +
        langmuirFluxW (dampingFactor σ t) (v x t) (w x t) * partialX ψ x t -
        σ t * w x t * ψ (x, t)) :=
    setIntegral_congr_off_finite measurableSet_Ioc {γ₂ t} fun x hx ↦ by
      have hm : x ∈ Set.Ioo (γ₁ t) (γ₂ t) := ⟨hx.1.1, lt_of_le_of_ne hx.1.2 (by simpa using hx.2)⟩
      rw [hw.self_of_nhds x hm, hv x hm]
  exact ((hasDerivAt_midSector_const hσ hψ hsupp hγ₁ hγ₂ (U₀ := W₀) (Φ₀ := Φt)
    hγ_le).congr_of_eventuallyEq hev).congr_deriv (by rw [hg])

private lemma hasDerivAt_v_Iic_const {σ : ℝ → ℝ} (hσ : Continuous σ) {ψ : ℝ × ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hsupp : HasCompactSupport ψ) {v : ℝ → ℝ → ℝ}
    {γ : ℝ → ℝ} {γ' t U₀ : ℝ} (hγ : HasDerivAt γ γ' t)
    (hu : ∀ᶠ s in 𝓝 t, ∀ x < γ s, v x s = dampingFactor σ s * U₀) :
    let Φt := langmuirFluxV (dampingFactor σ t) (dampingFactor σ t * U₀)
    HasDerivAt (fun s ↦ ∫ x in Set.Iic (γ s), v x s * ψ (x, s))
      ((∫ x in Set.Iic (γ t), (v x t * partialT ψ x t +
          langmuirFluxV (dampingFactor σ t) (v x t) * partialX ψ x t -
          σ t * v x t * ψ (x, t))) - (Φt - dampingFactor σ t * U₀ * γ') * ψ (γ t, t)) t := by
  simpa only [langmuirFluxV_def, langmuirFluxW_def] using
    hasDerivAt_w_Iic_const hσ hψ hsupp hγ hu.self_of_nhds hu

private lemma hasDerivAt_v_Ioi_const {σ : ℝ → ℝ} (hσ : Continuous σ) {ψ : ℝ × ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hsupp : HasCompactSupport ψ) {v : ℝ → ℝ → ℝ}
    {γ : ℝ → ℝ} {γ' t U₀ : ℝ} (hγ : HasDerivAt γ γ' t)
    (hu : ∀ᶠ s in 𝓝 t, ∀ x > γ s, v x s = dampingFactor σ s * U₀) :
    let Φt := langmuirFluxV (dampingFactor σ t) (dampingFactor σ t * U₀)
    HasDerivAt (fun s ↦ ∫ x in Set.Ioi (γ s), v x s * ψ (x, s))
      ((∫ x in Set.Ioi (γ t), (v x t * partialT ψ x t +
          langmuirFluxV (dampingFactor σ t) (v x t) * partialX ψ x t -
          σ t * v x t * ψ (x, t))) + (Φt - dampingFactor σ t * U₀ * γ') * ψ (γ t, t)) t := by
  simpa only [langmuirFluxV_def, langmuirFluxW_def] using
    hasDerivAt_w_Ioi_const hσ hψ hsupp hγ hu.self_of_nhds hu

private lemma hasDerivAt_v_Ioc_const {σ : ℝ → ℝ} (hσ : Continuous σ) {ψ : ℝ × ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hsupp : HasCompactSupport ψ) {v : ℝ → ℝ → ℝ}
    {γ₁ γ₂ : ℝ → ℝ} {γ₁' γ₂' t U₀ : ℝ} (hγ₁ : HasDerivAt γ₁ γ₁' t) (hγ₂ : HasDerivAt γ₂ γ₂' t)
    (hγ_le : ∀ᶠ s in 𝓝 t, γ₁ s ≤ γ₂ s)
    (hu : ∀ᶠ s in 𝓝 t, ∀ x ∈ Set.Ioo (γ₁ s) (γ₂ s), v x s = dampingFactor σ s * U₀) :
    let Φt := langmuirFluxV (dampingFactor σ t) (dampingFactor σ t * U₀)
    HasDerivAt (fun s ↦ ∫ x in Set.Ioc (γ₁ s) (γ₂ s), v x s * ψ (x, s))
      ((∫ x in Set.Ioc (γ₁ t) (γ₂ t), (v x t * partialT ψ x t +
          langmuirFluxV (dampingFactor σ t) (v x t) * partialX ψ x t -
          σ t * v x t * ψ (x, t))) - (Φt - dampingFactor σ t * U₀ * γ₂') * ψ (γ₂ t, t) +
        (Φt - dampingFactor σ t * U₀ * γ₁') * ψ (γ₁ t, t)) t := by
  simpa only [langmuirFluxV_def, langmuirFluxW_def] using
    hasDerivAt_w_Ioc_const hσ hψ hsupp hγ₁ hγ₂ hγ_le hu.self_of_nhds hu

private lemma hasDerivAt_v_Ioc_rare {σ : ℝ → ℝ} (hσ : Continuous σ) {ψ : ℝ × ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) {v : ℝ → ℝ → ℝ} {x₀ t : ℝ} (ht : 0 < t)
    {γ₁ γ₂ : ℝ → ℝ} {γ₁' γ₂' : ℝ} (hγ₁ : HasDerivAt γ₁ γ₁' t) (hγ₂ : HasDerivAt γ₂ γ₂' t)
    (hx₀ : x₀ < γ₁ t) (hγ_le : ∀ᶠ s in 𝓝 t, γ₁ s ≤ γ₂ s)
    (hu : ∀ᶠ s in 𝓝 t, ∀ x ∈ Set.Ioo (γ₁ s) (γ₂ s),
      v x s = dampingFactor σ s * rarefactionStateV x₀ x (rescaledTime σ s)) :
    let R : ℝ → ℝ := fun x ↦ rarefactionStateV x₀ x (rescaledTime σ t)
    HasDerivAt (fun s ↦ ∫ x in Set.Ioc (γ₁ s) (γ₂ s), v x s * ψ (x, s))
      ((∫ x in Set.Ioc (γ₁ t) (γ₂ t), (v x t * partialT ψ x t +
          langmuirFluxV (dampingFactor σ t) (v x t) * partialX ψ x t -
          σ t * v x t * ψ (x, t))) -
        (auxFluxV (R (γ₂ t)) - dampingFactor σ t * R (γ₂ t) * γ₂') * ψ (γ₂ t, t) +
        (auxFluxV (R (γ₁ t)) - dampingFactor σ t * R (γ₁ t) * γ₁') * ψ (γ₁ t, t)) t := by
  intro R; have hh_ne := dampingFactor_ne_zero σ t
  have hev : (fun s ↦ ∫ x in Set.Ioc (γ₁ s) (γ₂ s), v x s * ψ (x, s)) =ᶠ[𝓝 t]
      fun s ↦ ∫ x in Set.Ioc (γ₁ s) (γ₂ s),
        (dampingFactor σ s * (1 * rarefactionStateV x₀ x (rescaledTime σ s))) * ψ (x, s) :=
    hu.mono fun s hs ↦ setIntegral_congr_off_finite measurableSet_Ioc {γ₂ s} fun x hx ↦ by
      rw [hs x ⟨hx.1.1, lt_of_le_of_ne hx.1.2 (by simpa using hx.2)⟩, one_mul]
  have hg : ∫ x in Set.Ioc (γ₁ t) (γ₂ t), ((dampingFactor σ t * (1 * R x)) * partialT ψ x t +
        (1 * auxFluxV (R x)) * partialX ψ x t -
        σ t * (dampingFactor σ t * (1 * R x)) * ψ (x, t)) =
      ∫ x in Set.Ioc (γ₁ t) (γ₂ t), (v x t * partialT ψ x t +
        langmuirFluxV (dampingFactor σ t) (v x t) * partialX ψ x t - σ t * v x t * ψ (x, t)) :=
    setIntegral_congr_off_finite measurableSet_Ioc {γ₂ t} fun x hx ↦ by
      rw [hu.self_of_nhds x ⟨hx.1.1, lt_of_le_of_ne hx.1.2 (by simpa using hx.2)⟩,
        langmuirFluxV_mul_eq hh_ne, one_mul, one_mul]
  exact ((hasDerivAt_midSector_rarefaction hσ hψ ht (r := 1) hx₀ hγ₁ hγ₂
    hγ_le).congr_of_eventuallyEq hev).congr_deriv (by dsimp only [R] at hg ⊢; rw [hg]; ring)

private lemma hasDerivAt_Ioi_rare_then_const {σ : ℝ → ℝ} (hσ : Continuous σ) {ψ : ℝ × ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hsupp : HasCompactSupport ψ) {v : ℝ → ℝ → ℝ} {ε vPlus t : ℝ}
    (hv_int : ∀ s, Integrable (fun x ↦ v x s * ψ (x, s)))
    (hg_int : Integrable (fun x ↦ v x t * partialT ψ x t +
      langmuirFluxV (dampingFactor σ t) (v x t) * partialX ψ x t - σ t * v x t * ψ (x, t)))
    (ht_pos : 0 < t) (hvPlus : 0 ≤ vPlus) {γ : ℝ → ℝ} {γ' : ℝ}
    (hγ : HasDerivAt γ γ' t) (hx₀ : ε < γ t)
    (hγ_le : ∀ᶠ s in 𝓝 t, γ s ≤ charCurve1 ε vPlus (rescaledTime σ s))
    (huR : ∀ᶠ s in 𝓝 t, ∀ x ∈ Set.Ioo (γ s) (charCurve1 ε vPlus (rescaledTime σ s)),
      v x s = dampingFactor σ s * rarefactionStateV ε x (rescaledTime σ s))
    (huP : ∀ᶠ s in 𝓝 t, ∀ x > charCurve1 ε vPlus (rescaledTime σ s),
      v x s = dampingFactor σ s * vPlus) :
    let R₀ := rarefactionStateV ε (γ t) (rescaledTime σ t)
    HasDerivAt (fun s ↦ ∫ x in Set.Ioi (γ s), v x s * ψ (x, s))
      ((∫ x in Set.Ioi (γ t), (v x t * partialT ψ x t +
          langmuirFluxV (dampingFactor σ t) (v x t) * partialX ψ x t - σ t * v x t * ψ (x, t))) +
        (auxFluxV R₀ - dampingFactor σ t * R₀ * γ') * ψ (γ t, t)) t := by
  intro R₀
  have hτ_pos := (rescaledTime_pos_iff hσ).mpr ht_pos
  have hd1 := hasDerivAt_v_Ioc_rare hσ hψ (v := v) (x₀ := ε) ht_pos hγ
    (hasDerivAt_charCurve1_rescaledTime hσ ε vPlus t) hx₀ hγ_le huR
  have hd2 := hasDerivAt_v_Ioi_const hσ hψ hsupp (v := v) (U₀ := vPlus)
    (hasDerivAt_charCurve1_rescaledTime hσ ε vPlus t) huP
  refine (hd1.add hd2).congr_of_eventuallyEq (hγ_le.mono fun s hle ↦ ?_) |>.congr_deriv ?_
  · dsimp only [Pi.add_apply]
    rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi (hv_int s).integrableOn
      (hv_int s).integrableOn, Ioc_union_Ioi_eq_Ioi hle]
  · rw [← Ioc_union_Ioi_eq_Ioi hγ_le.self_of_nhds,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hg_int.integrableOn
        hg_int.integrableOn]
    have hr := rarefactionStateV_charCurve1 ε hvPlus hτ_pos
    have hb := rare_boundary_cancel (dampingFactor_ne_zero σ t) (v := vPlus)
    dsimp only [R₀] at *; simp_rw [hr] at *
    linear_combination -hb * ψ (charCurve1 ε vPlus (rescaledTime σ t), t)

private lemma hasDerivAt_slice_classicalRareSolV {σ : ℝ → ℝ} (hσ : Continuous σ)
    {vMinus vMid vPlus ε : ℝ}
    (hreg : (0 < vMinus ∧ 0 ≤ vPlus ∧ vPlus ≤ vMid) ∨ (vMinus = 0 ∧ vMid = 0 ∧ vPlus = 0))
    (hε : 0 < ε) {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hsupp : HasCompactSupport ψ)
    {t : ℝ} (ht_pos : 0 < t) (hne3 : rescaledTime σ t ≠ case3ShockEntryTau vMinus vMid ε)
    (hne4 : rescaledTime σ t ≠ case3ShockExitTau vMinus vMid vPlus ε) :
    HasDerivAt (fun s ↦ ∫ x : ℝ, classicalRareSolV σ vMinus vMid vPlus ε x s * ψ (x, s))
      (∫ x : ℝ, (classicalRareSolV σ vMinus vMid vPlus ε x t * partialT ψ x t +
        langmuirFluxV (dampingFactor σ t) (classicalRareSolV σ vMinus vMid vPlus ε x t) *
          partialX ψ x t -
        σ t * classicalRareSolV σ vMinus vMid vPlus ε x t * ψ (x, t))) t := by
  let v := classicalRareSolV σ vMinus vMid vPlus ε
  have hv_bdd := isLocallyBoundedOnHalfPlane_classicalRareSolV hσ ε hreg
  have hv_nn : ∀ x s : ℝ, 0 ≤ s → 0 ≤ v x s := fun x s _ ↦ classicalRareSolV_nonneg σ ε hreg x s
  have hτ_pos := (rescaledTime_pos_iff hσ).mpr ht_pos
  have hh_ne := dampingFactor_ne_zero σ t
  have hev_pos : ∀ᶠ s in 𝓝 t, 0 < rescaledTime σ s :=
    (continuous_rescaledTime hσ).continuousAt.preimage_mem_nhds (Ioi_mem_nhds hτ_pos)
  have hv_int : ∀ s : ℝ, Integrable (fun x ↦ v x s * ψ (x, s)) := fun s ↦
    integrable_mul_psi hv_bdd.1 hψ hsupp (fun x ↦ abs_classicalRareSolV_le σ ε hreg x s)
  have hg_int : Integrable (fun x ↦ v x t * partialT ψ x t +
      langmuirFluxV (dampingFactor σ t) (v x t) * partialX ψ x t - σ t * v x t * ψ (x, t)) := by
    simpa [langmuirFluxV_def, langmuirFluxW_def] using
      integrable_slice_bulkTest hσ hv_bdd hv_nn hv_bdd hψ hsupp ht_pos.le
  have hvMinus_nn := vMinus_nonneg_of_classicalRare hreg
  have hvPlus_nn := vPlus_nonneg_of_classicalRare hreg
  have hvpm : vPlus ≤ vMid := by rcases hreg with ⟨_, _, h⟩ | ⟨_, rfl, rfl⟩ <;> linarith
  have hvMid_nn := hvPlus_nn.trans hvpm
  by_cases hlt : vMinus < vMid
  · have hvMinus : 0 < vMinus := by rcases hreg with ⟨hm, _⟩ | ⟨rfl, rfl, _⟩ <;> linarith
    rcases hvpm.eq_or_lt with rfl | hpm
    · let γ₀ : ℝ → ℝ := fun s ↦ shockCurve1 (-ε) vMinus vPlus (rescaledTime σ s)
      have huL : ∀ᶠ s in 𝓝 t, ∀ x < γ₀ s, v x s = dampingFactor σ s * vMinus :=
        Eventually.of_forall fun s x hx ↦ by
          dsimp [v, γ₀] at hx ⊢; rw [classicalRareSolV_def, classicalRareAuxV_def]
          simp [hlt, case3ShockCurve_def, hx]
      have huR : ∀ᶠ s in 𝓝 t, ∀ x > γ₀ s, v x s = dampingFactor σ s * vPlus :=
        Eventually.of_forall fun s x hx ↦ by
          dsimp [v, γ₀] at hx ⊢; rw [classicalRareSolV_def, classicalRareAuxV_def]
          simp only [hlt, case3ShockCurve_def, lt_irrefl, not_lt.mpr hx.le, ↓reduceIte]
          split_ifs <;> rfl
      have hd0 := hasDerivAt_v_Iic_const hσ hψ hsupp (v := v) (U₀ := vMinus)
        (hasDerivAt_shockCurve1_rescaledTime hσ (-ε) vMinus vPlus t) huL
      have hd1 := hasDerivAt_v_Ioi_const hσ hψ hsupp (v := v) (U₀ := vPlus)
        (hasDerivAt_shockCurve1_rescaledTime hσ (-ε) vMinus vPlus t) huR
      refine (hd0.add hd1).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ split_line_one (γ₀ s) (hv_int s)) |>.congr_deriv ?_
      rw [split_line_one (γ₀ t) hg_int]; dsimp only [γ₀]
      linear_combination rh_shock_cancel hh_ne hvMinus_nn hvPlus_nn *
        ψ (shockCurve1 (-ε) vMinus vPlus (rescaledTime σ t), t)
    · rcases hne3.lt_or_gt with hτ_lt3 | hτ_gt3
      · let γ₀ : ℝ → ℝ := fun s ↦ shockCurve1 (-ε) vMinus vMid (rescaledTime σ s)
        let γ₁ : ℝ → ℝ := fun s ↦ charCurve1 ε vMid (rescaledTime σ s)
        let γ₂ : ℝ → ℝ := fun s ↦ charCurve1 ε vPlus (rescaledTime σ s)
        have hev3 : ∀ᶠ s in 𝓝 t, rescaledTime σ s < case3ShockEntryTau vMinus vMid ε :=
          (continuous_rescaledTime hσ).continuousAt.preimage_mem_nhds (Iio_mem_nhds hτ_lt3)
        have hev01 : ∀ᶠ s in 𝓝 t, γ₀ s ≤ γ₁ s :=
          hev3.mono fun s hs ↦ (shockCurve1_lt_charCurve1_before_entry hvMinus hlt hs).le
        have hev12 : ∀ᶠ s in 𝓝 t, γ₁ s ≤ γ₂ s :=
          hev_pos.mono fun s hs ↦ (charCurve1_lt_charCurve1 (x₀ := ε) (by linarith) hpm hs).le
        have hsc_eq : ∀ {s}, rescaledTime σ s < case3ShockEntryTau vMinus vMid ε →
            case3ShockCurve vMinus vMid vPlus ε (rescaledTime σ s) = γ₀ s := fun hs ↦ by
          simp [case3ShockCurve_def, hpm, hs, γ₀]
        have hd0 := hasDerivAt_v_Iic_const hσ hψ hsupp (v := v) (U₀ := vMinus)
          (hasDerivAt_shockCurve1_rescaledTime hσ (-ε) vMinus vMid t)
          (hev3.mono fun s hs x hx ↦ by
            dsimp [v]; rw [classicalRareSolV_def, classicalRareAuxV_def]
            simp [hlt, hsc_eq hs, γ₀, hx])
        have hd1 := hasDerivAt_v_Ioc_const hσ hψ hsupp (v := v) (U₀ := vMid)
          (hasDerivAt_shockCurve1_rescaledTime hσ (-ε) vMinus vMid t)
          (hasDerivAt_charCurve1_rescaledTime hσ ε vMid t) hev01
          (hev3.mono fun s hs x hx ↦ by
            dsimp [v]; rw [classicalRareSolV_def, classicalRareAuxV_def]
            simp [hlt, hsc_eq hs, γ₀, not_lt.mpr hx.1.le, hx.2])
        have hdR := hasDerivAt_Ioi_rare_then_const hσ hψ hsupp (v := v) hv_int hg_int ht_pos
          hvPlus_nn (hasDerivAt_charCurve1_rescaledTime hσ ε vMid t)
          (by rw [charCurve1_def]; linarith [div_pos hτ_pos (sq_pos_of_pos (by linarith :
            0 < 1 + vMid))]) hev12
          ((hev3.and hev01).mono fun s ⟨hs, h01⟩ x hx ↦ by
            dsimp [v]; rw [classicalRareSolV_def, classicalRareAuxV_def]
            simp [hlt, hsc_eq hs, not_lt.mpr (h01.trans hx.1.le), not_lt.mpr hx.1.le, hx.2])
          ((hev3.and (hev01.and hev12)).mono fun s ⟨hs, h01, h12⟩ x hx ↦ by
            dsimp [v]; rw [classicalRareSolV_def, classicalRareAuxV_def]
            simp [hlt, hsc_eq hs, not_lt.mpr ((h01.trans h12).trans hx.le),
              not_lt.mpr (h12.trans hx.le), not_lt.mpr hx.le, γ₁])
        refine ((hd0.add hd1).add hdR).congr_of_eventuallyEq
          (hev01.mono fun s h01 ↦ split_line_two h01 (hv_int s)) |>.congr_deriv ?_
        rw [split_line_two hev01.self_of_nhds hg_int]; dsimp only [γ₀, γ₁]
        have hr1 := rarefactionStateV_charCurve1 ε hvMid_nn hτ_pos
        simp_rw [hr1] at *
        linear_combination rh_shock_cancel hh_ne hvMinus_nn hvMid_nn *
            ψ (shockCurve1 (-ε) vMinus vMid (rescaledTime σ t), t) +
          rare_boundary_cancel hh_ne (v := vMid) *
            ψ (charCurve1 ε vMid (rescaledTime σ t), t)
      · by_cases hpost : vMinus < vPlus ∧ case3ShockExitTau vMinus vMid vPlus ε < rescaledTime σ t
        · rcases hpost with ⟨hmp, hτ_gt4⟩
          let γ₀ : ℝ → ℝ := fun s ↦ case3ShockAfterExitX vMinus vMid vPlus ε (rescaledTime σ s)
          have hev4 : ∀ᶠ s in 𝓝 t, case3ShockExitTau vMinus vMid vPlus ε < rescaledTime σ s :=
            (continuous_rescaledTime hσ).continuousAt.preimage_mem_nhds (Ioi_mem_nhds hτ_gt4)
          have hd0 := hasDerivAt_v_Iic_const hσ hψ hsupp (v := v) (U₀ := vMinus)
            (hasDerivAt_case3ShockAfterExitX_rescaledTime hσ vMinus vMid vPlus ε t)
            (hev4.mono fun s hs x hx ↦ by
              dsimp [v]; rw [classicalRareSolV_subcase31_after_exit σ hvMinus hmp hpm hε hs.le]
              simp [hx])
          have hd1 := hasDerivAt_v_Ioi_const hσ hψ hsupp (v := v) (U₀ := vPlus)
            (hasDerivAt_case3ShockAfterExitX_rescaledTime hσ vMinus vMid vPlus ε t)
            (hev4.mono fun s hs x hx ↦ by
              dsimp [v]; rw [classicalRareSolV_subcase31_after_exit σ hvMinus hmp hpm hε hs.le]
              simp [not_lt.mpr hx.le])
          refine (hd0.add hd1).congr_of_eventuallyEq
            (Eventually.of_forall fun s ↦ split_line_one (γ₀ s) (hv_int s)) |>.congr_deriv ?_
          rw [split_line_one (γ₀ t) hg_int]; dsimp only [γ₀]
          linear_combination rh_shock_cancel hh_ne hvMinus_nn hvPlus_nn *
            ψ (case3ShockAfterExitX vMinus vMid vPlus ε (rescaledTime σ t), t)
        · let γ₀ : ℝ → ℝ := fun s ↦ case3ShockPenetrationX vMinus vMid ε (rescaledTime σ s)
          let γ₁ : ℝ → ℝ := fun s ↦ charCurve1 ε vPlus (rescaledTime σ s)
          have hev_gt3 : ∀ᶠ s in 𝓝 t, case3ShockEntryTau vMinus vMid ε < rescaledTime σ s :=
            (continuous_rescaledTime hσ).continuousAt.preimage_mem_nhds (Ioi_mem_nhds hτ_gt3)
          have hev_not4 : ∀ᶠ s in 𝓝 t,
              ¬ (vMinus < vPlus ∧ case3ShockExitTau vMinus vMid vPlus ε ≤ rescaledTime σ s) := by
            by_cases hmp : vMinus < vPlus
            · filter_upwards [(continuous_rescaledTime hσ).continuousAt.preimage_mem_nhds
                (Iio_mem_nhds (hne4.lt_or_gt.resolve_right fun h ↦ hpost ⟨hmp, h⟩))] with
                s hs ⟨_, hge⟩
              exact not_lt.mpr hge hs
            · exact Eventually.of_forall fun _ ⟨h, _⟩ ↦ hmp h
          have hev01 : ∀ᶠ s in 𝓝 t, γ₀ s ≤ γ₁ s :=
            (hev_pos.and (hev_gt3.and hev_not4)).mono fun s ⟨hs_pos, hs3, hsnot4⟩ ↦ by
              have hrad := (rad_lt_case3ShockEntryTau hvMinus hlt hε).trans hs3
              by_cases hmp : vMinus < vPlus
              · exact (case3ShockPenetrationX_lt_charCurve1_front hvMinus hmp hpm hε hrad
                  (lt_of_not_ge fun hge ↦ hsnot4 ⟨hmp, hge⟩)).le
              · exact (case3ShockPenetrationX_lt_charCurve1_asymptote hvMinus hlt hε hrad).le.trans
                  (classicalRare_charCurve1_le_charCurve1 ε (by linarith)
                    (not_lt.mp hmp) hs_pos.le)
          have hv_pen : ∀ {s x}, case3ShockEntryTau vMinus vMid ε < rescaledTime σ s →
              ¬ (vMinus < vPlus ∧ case3ShockExitTau vMinus vMid vPlus ε ≤ rescaledTime σ s) →
              v x s = if x < γ₀ s then dampingFactor σ s * vMinus
                else if x < γ₁ s then dampingFactor σ s * rarefactionStateV ε x (rescaledTime σ s)
                else dampingFactor σ s * vPlus := fun {s x} hs3 hsnot4 ↦ by
            have hsc : case3ShockCurve vMinus vMid vPlus ε (rescaledTime σ s) = γ₀ s := by
              rw [case3ShockCurve_def]; simp only [hpm, not_lt.mpr hs3.le, ↓reduceIte]
              exact ite_eq_right_iff.mpr fun h ↦ (hsnot4 h).elim
            have htail := charCurve1_lt_case3ShockPenetrationX hvMinus hlt hε hs3
            dsimp [v]; rw [classicalRareSolV_def, classicalRareAuxV_def]
            simp only [hlt, hsc, ↓reduceIte]
            by_cases hx0 : x < γ₀ s <;> [simp [hx0];
              simp [hx0, not_lt.mpr (htail.le.trans (not_lt.mp hx0)), γ₁]]
          have hrad_t := (rad_lt_case3ShockEntryTau hvMinus hlt hε).trans hτ_gt3
          have hd0 := hasDerivAt_v_Iic_const hσ hψ hsupp (v := v) (U₀ := vMinus)
            (hasDerivAt_case3ShockPenetrationX_rescaledTime hσ hvMinus hlt hε hrad_t)
            ((hev_gt3.and hev_not4).mono fun s ⟨hs3, hnot4⟩ x hx ↦ by
              rw [hv_pen hs3 hnot4]; simp [γ₀, hx])
          have hdR := hasDerivAt_Ioi_rare_then_const hσ hψ hsupp (v := v) hv_int hg_int ht_pos
            hvPlus_nn (hasDerivAt_case3ShockPenetrationX_rescaledTime hσ hvMinus hlt hε hrad_t)
            (eps_lt_case3ShockPenetrationX hvMinus hlt hε hrad_t) hev01
            ((hev_gt3.and hev_not4).mono fun s ⟨hs3, hnot4⟩ x hx ↦ by
              rw [hv_pen hs3 hnot4]; simp [γ₀, γ₁, not_lt.mpr hx.1.le, hx.2])
            ((hev_gt3.and (hev_not4.and hev01)).mono fun s ⟨hs3, hnot4, h01⟩ x hx ↦ by
              rw [hv_pen hs3 hnot4]; simp [not_lt.mpr (h01.trans hx.le), γ₁, not_lt.mpr hx.le])
          refine (hd0.add hdR).congr_of_eventuallyEq
            (Eventually.of_forall fun s ↦ split_line_one (γ₀ s) (hv_int s)) |>.congr_deriv ?_
          rw [split_line_one (γ₀ t) hg_int]; dsimp only [γ₀]
          set VS := rarefactionStateV ε (case3ShockPenetrationX vMinus vMid ε (rescaledTime σ t))
            (rescaledTime σ t)
          have hVS_gt := vMinus_lt_rarefactionStateV_case3ShockPenetrationX hvMinus hlt hε hrad_t
          have hb0 : (auxFluxV VS - dampingFactor σ t * VS *
                (1 / ((1 + vMinus) * (1 + VS) * dampingFactor σ t))) -
              (langmuirFluxV (dampingFactor σ t) (dampingFactor σ t * vMinus) -
                dampingFactor σ t * vMinus *
                  (1 / ((1 + vMinus) * (1 + VS) * dampingFactor σ t))) = 0 := by
            rw [langmuirFluxV_mul_eq hh_ne, auxFluxV_def, auxFluxV_def]
            have h1m : 1 + vMinus ≠ 0 := by linarith
            have h1s : 1 + VS ≠ 0 := by linarith
            field_simp [hh_ne, h1m, h1s]; ring
          linear_combination hb0 * ψ (case3ShockPenetrationX vMinus vMid ε (rescaledTime σ t), t)
  · have hdm : vMid ≤ vMinus := not_lt.mp hlt
    let γ₀ : ℝ → ℝ := fun s ↦ charCurve1 (-ε) vMinus (rescaledTime σ s)
    let γ₁ : ℝ → ℝ := fun s ↦ charCurve1 (-ε) vMid (rescaledTime σ s)
    let γ₂ : ℝ → ℝ := fun s ↦ charCurve1 ε vMid (rescaledTime σ s)
    let γ₃ : ℝ → ℝ := fun s ↦ charCurve1 ε vPlus (rescaledTime σ s)
    have hev01 : ∀ᶠ s in 𝓝 t, γ₀ s ≤ γ₁ s :=
      hev_pos.mono fun s hs ↦ classicalRare_charCurve1_le_charCurve1 (-ε) (by linarith) hdm hs.le
    have hev12 : ∀ᶠ s in 𝓝 t, γ₁ s ≤ γ₂ s := Eventually.of_forall fun s ↦ by
      dsimp [γ₁, γ₂]; rw [charCurve1_def, charCurve1_def]; linarith
    have hev23 : ∀ᶠ s in 𝓝 t, γ₂ s ≤ γ₃ s :=
      hev_pos.mono fun s hs ↦ classicalRare_charCurve1_le_charCurve1 ε (by linarith) hvpm hs.le
    have hd0 := hasDerivAt_v_Iic_const hσ hψ hsupp (v := v) (U₀ := vMinus)
      (hasDerivAt_charCurve1_rescaledTime hσ (-ε) vMinus t)
      (Eventually.of_forall fun s x hx ↦ by
        dsimp [v]; rw [classicalRareSolV_def, classicalRareAuxV_def]; simp [hlt, hx])
    have hd1 := hasDerivAt_v_Ioc_rare hσ hψ (v := v) (x₀ := -ε) ht_pos
      (hasDerivAt_charCurve1_rescaledTime hσ (-ε) vMinus t)
      (hasDerivAt_charCurve1_rescaledTime hσ (-ε) vMid t)
      (by rw [charCurve1_def]; linarith [div_pos hτ_pos (sq_pos_of_pos (by linarith :
        0 < 1 + vMinus))]) hev01
      (Eventually.of_forall fun s x hx ↦ by
        dsimp [v]; rw [classicalRareSolV_def, classicalRareAuxV_def]
        simp [hlt, not_lt.mpr hx.1.le, hx.2])
    have hd2 := hasDerivAt_v_Ioc_const hσ hψ hsupp (v := v) (U₀ := vMid)
      (hasDerivAt_charCurve1_rescaledTime hσ (-ε) vMid t)
      (hasDerivAt_charCurve1_rescaledTime hσ ε vMid t) hev12
      (hev01.mono fun s h01 x hx ↦ by
        dsimp [v]; rw [classicalRareSolV_def, classicalRareAuxV_def]
        simp [hlt, γ₀, not_lt.mpr (h01.trans hx.1.le), not_lt.mpr hx.1.le, hx.2])
    have hdR := hasDerivAt_Ioi_rare_then_const hσ hψ hsupp (v := v) hv_int hg_int ht_pos hvPlus_nn
      (hasDerivAt_charCurve1_rescaledTime hσ ε vMid t)
      (by rw [charCurve1_def]; linarith [div_pos hτ_pos (sq_pos_of_pos (by linarith :
        0 < 1 + vMid))]) hev23
      ((hev01.and hev12).mono fun s ⟨h01, h12⟩ x hx ↦ by
        dsimp [v]; rw [classicalRareSolV_def, classicalRareAuxV_def]
        simp [hlt, γ₀, γ₁, not_lt.mpr ((h01.trans h12).trans hx.1.le),
          not_lt.mpr (h12.trans hx.1.le), not_lt.mpr hx.1.le, hx.2])
      ((hev01.and (hev12.and hev23)).mono fun s ⟨h01, h12, h23⟩ x hx ↦ by
        dsimp [v]; rw [classicalRareSolV_def, classicalRareAuxV_def]
        simp [hlt, γ₀, γ₁, γ₂, not_lt.mpr (((h01.trans h12).trans h23).trans hx.le),
          not_lt.mpr ((h12.trans h23).trans hx.le), not_lt.mpr (h23.trans hx.le),
          not_lt.mpr hx.le])
    refine (((hd0.add hd1).add hd2).add hdR).congr_of_eventuallyEq
      ((hev01.and hev12).mono fun s ⟨h01, h12⟩ ↦ split_line_three h01 h12 (hv_int s))
      |>.congr_deriv ?_
    rw [split_line_three hev01.self_of_nhds hev12.self_of_nhds hg_int]
    dsimp only [γ₀, γ₁, γ₂]
    have hr0 := rarefactionStateV_charCurve1 (-ε) hvMinus_nn hτ_pos
    have hr1 := rarefactionStateV_charCurve1 (-ε) hvMid_nn hτ_pos
    have hr2 := rarefactionStateV_charCurve1 ε hvMid_nn hτ_pos
    have hb0 := rare_boundary_cancel hh_ne (v := vMinus)
    have hb1 := rare_boundary_cancel hh_ne (v := vMid)
    simp_rw [hr0, hr1, hr2] at *
    linear_combination hb0 * ψ (charCurve1 (-ε) vMinus (rescaledTime σ t), t) -
      hb1 * ψ (charCurve1 (-ε) vMid (rescaledTime σ t), t) +
      hb1 * ψ (charCurve1 ε vMid (rescaledTime σ t), t)

private lemma classicalRareAuxV_of_leftContactCurve_le {vMinus vMid vPlus ε x τ : ℝ}
    (hvMinus : 0 < vMinus) (hvPlus : 0 ≤ vPlus) (hvpm : vPlus ≤ vMid) (hε : 0 < ε) (hτ : 0 < τ)
    (hx : leftContactCurve vMid vPlus ε τ ≤ x) :
    classicalRareAuxV vMinus vMid vPlus ε x τ =
      if x < charCurve1 ε vMid τ then vMid
      else if x < charCurve1 ε vPlus τ then rarefactionStateV ε x τ else vPlus := by
  rw [classicalRareAuxV_def]
  by_cases hlt : vMinus < vMid
  · simp [hlt, not_lt.mpr ((case3ShockCurve_lt_leftContactCurve hvMinus hlt hvPlus hvpm hε
      hτ).le.trans hx)]
  · have hc_le := charCurve1_neg_le_leftContactCurve hvPlus hvpm hε hτ.le
    simp [hlt, not_lt.mpr (((classicalRare_charCurve1_le_charCurve1 (-ε) (by linarith)
      (not_lt.mp hlt) hτ.le).trans hc_le).trans hx), not_lt.mpr (hc_le.trans hx)]

private lemma hasDerivAt_Ioc_rare_then_const {σ : ℝ → ℝ} (hσ : Continuous σ) {ψ : ℝ × ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hsupp : HasCompactSupport ψ) {v : ℝ → ℝ → ℝ} {ε vPlus t : ℝ}
    (hv_int : ∀ s, Integrable (fun x ↦ v x s * ψ (x, s)))
    (hg_int : Integrable (fun x ↦ v x t * partialT ψ x t +
      langmuirFluxV (dampingFactor σ t) (v x t) * partialX ψ x t - σ t * v x t * ψ (x, t)))
    (ht_pos : 0 < t) (hvPlus : 0 ≤ vPlus) {γ₁ γ₂ : ℝ → ℝ} {γ₁' γ₂' : ℝ}
    (hγ₁ : HasDerivAt γ₁ γ₁' t) (hγ₂ : HasDerivAt γ₂ γ₂' t) (hx₀ : ε < γ₁ t)
    (h01 : ∀ᶠ s in 𝓝 t, γ₁ s ≤ charCurve1 ε vPlus (rescaledTime σ s))
    (h12 : ∀ᶠ s in 𝓝 t, charCurve1 ε vPlus (rescaledTime σ s) ≤ γ₂ s)
    (huR : ∀ᶠ s in 𝓝 t, ∀ x ∈ Set.Ioo (γ₁ s) (charCurve1 ε vPlus (rescaledTime σ s)),
      v x s = dampingFactor σ s * rarefactionStateV ε x (rescaledTime σ s))
    (huP : ∀ᶠ s in 𝓝 t, ∀ x ∈ Set.Ioo (charCurve1 ε vPlus (rescaledTime σ s)) (γ₂ s),
      v x s = dampingFactor σ s * vPlus) :
    let R₀ := rarefactionStateV ε (γ₁ t) (rescaledTime σ t)
    let Φ₁ := langmuirFluxV (dampingFactor σ t) (dampingFactor σ t * vPlus)
    HasDerivAt (fun s ↦ ∫ x in Set.Ioc (γ₁ s) (γ₂ s), v x s * ψ (x, s))
      ((∫ x in Set.Ioc (γ₁ t) (γ₂ t), (v x t * partialT ψ x t +
          langmuirFluxV (dampingFactor σ t) (v x t) * partialX ψ x t - σ t * v x t * ψ (x, t))) -
        (Φ₁ - dampingFactor σ t * vPlus * γ₂') * ψ (γ₂ t, t) +
        (auxFluxV R₀ - dampingFactor σ t * R₀ * γ₁') * ψ (γ₁ t, t)) t := by
  intro R₀ Φ₁
  have hd0 := hasDerivAt_v_Ioc_rare hσ hψ (v := v) (x₀ := ε) ht_pos hγ₁
    (hasDerivAt_charCurve1_rescaledTime hσ ε vPlus t) hx₀ h01 huR
  have hd1 := hasDerivAt_v_Ioc_const hσ hψ hsupp (v := v) (U₀ := vPlus)
    (hasDerivAt_charCurve1_rescaledTime hσ ε vPlus t) hγ₂ h12 huP
  refine (hd0.add hd1).congr_of_eventuallyEq ((h01.and h12).mono fun s ⟨ha, hb⟩ ↦ by
    dsimp only [Pi.add_apply]
    rw [← setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hv_int s).integrableOn (hv_int s).integrableOn, Ioc_union_Ioc_eq_Ioc ha hb])
    |>.congr_deriv ?_
  rw [← Ioc_union_Ioc_eq_Ioc h01.self_of_nhds h12.self_of_nhds,
    setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hg_int.integrableOn
      hg_int.integrableOn]
  have hr := rarefactionStateV_charCurve1 ε hvPlus ((rescaledTime_pos_iff hσ).mpr ht_pos)
  have hb := rare_boundary_cancel (dampingFactor_ne_zero σ t) (v := vPlus)
  dsimp only [R₀, Φ₁] at *; simp_rw [hr] at *
  linear_combination -hb * ψ (charCurve1 ε vPlus (rescaledTime σ t), t)

private lemma hasDerivAt_midContact_V {σ : ℝ → ℝ} (hσ : Continuous σ) {vMinus vMid vPlus ε : ℝ}
    (hvMinus : 0 < vMinus) (hvPlus : 0 ≤ vPlus) (hvpm : vPlus ≤ vMid) (hε : 0 < ε)
    {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hsupp : HasCompactSupport ψ) {t : ℝ} (ht_pos : 0 < t)
    (hne1 : rescaledTime σ t ≠ contactEntryTau vMid ε)
    (hne2 : rescaledTime σ t ≠ contactExitTau vMid vPlus ε) :
    let v := classicalRareSolV σ vMinus vMid vPlus ε
    let γL : ℝ → ℝ := fun s ↦ leftContactCurve vMid vPlus ε (rescaledTime σ s)
    let γR : ℝ → ℝ := fun s ↦ contactCurve2 ε vPlus (rescaledTime σ s)
    HasDerivAt (fun s ↦ ∫ x in Set.Ioc (γL s) (γR s), v x s * ψ (x, s))
      (∫ x in Set.Ioc (γL t) (γR t), (v x t * partialT ψ x t +
        langmuirFluxV (dampingFactor σ t) (v x t) * partialX ψ x t - σ t * v x t * ψ (x, t))) t :=
  by
  intro v γL γR
  have hreg : (0 < vMinus ∧ 0 ≤ vPlus ∧ vPlus ≤ vMid) ∨ (vMinus = 0 ∧ vMid = 0 ∧ vPlus = 0) :=
    Or.inl ⟨hvMinus, hvPlus, hvpm⟩
  have hv_bdd := isLocallyBoundedOnHalfPlane_classicalRareSolV hσ ε hreg
  have hτ_pos := (rescaledTime_pos_iff hσ).mpr ht_pos
  have hh_ne := dampingFactor_ne_zero σ t
  have hev_pos : ∀ᶠ s in 𝓝 t, 0 < rescaledTime σ s :=
    (continuous_rescaledTime hσ).continuousAt.preimage_mem_nhds (Ioi_mem_nhds hτ_pos)
  have hv_int : ∀ s : ℝ, Integrable (fun x ↦ v x s * ψ (x, s)) := fun s ↦
    integrable_mul_psi hv_bdd.1 hψ hsupp (fun x ↦ abs_classicalRareSolV_le σ ε hreg x s)
  have hg_int : Integrable (fun x ↦ v x t * partialT ψ x t +
      langmuirFluxV (dampingFactor σ t) (v x t) * partialX ψ x t - σ t * v x t * ψ (x, t)) := by
    simpa [langmuirFluxV_def, langmuirFluxW_def] using integrable_slice_bulkTest hσ hv_bdd
      (fun x s _ ↦ classicalRareSolV_nonneg σ ε hreg x s) hv_bdd hψ hsupp ht_pos.le
  have hcb : ∀ u : ℝ, 0 ≤ u → langmuirFluxV (dampingFactor σ t) (dampingFactor σ t * u) -
      dampingFactor σ t * u * charSpeed2 (dampingFactor σ t) u = 0 := fun u hu ↦ by
    simpa [langmuirFluxV_def, langmuirFluxW_def] using contact_boundary_cancel hh_ne hu (w := u)
  rcases hvpm.eq_or_lt with rfl | hpm
  · have hγL_eq : γL = fun s ↦ contactCurve2 (-ε) vPlus (rescaledTime σ s) :=
      funext fun s ↦ by simp [γL, leftContactCurve_def]
    rw [hγL_eq]
    have hev_le : ∀ᶠ s in 𝓝 t, contactCurve2 (-ε) vPlus (rescaledTime σ s) ≤ γR s :=
      Eventually.of_forall fun s ↦ by
        dsimp [γR]; rw [contactCurve2_def, contactCurve2_def]; linarith
    refine (hasDerivAt_v_Ioc_const hσ hψ hsupp (v := v) (U₀ := vPlus)
      (hasDerivAt_contactCurve2_rescaledTime hσ (-ε) vPlus t)
      (hasDerivAt_contactCurve2_rescaledTime hσ ε vPlus t) hev_le
      (hev_pos.mono fun s hs x hx ↦ by
        dsimp [v]; rw [classicalRareSolV_def, classicalRareAuxV_of_leftContactCurve_le hvMinus
          hvPlus le_rfl hε hs ((congrFun hγL_eq s).le.trans hx.1.le)]
        split_ifs <;> rfl)).congr_deriv (by rw [hcb vPlus hvPlus]; ring)
  · have hvMid : 0 < vMid := hvPlus.trans_lt hpm
    have hc1p_le_R : ∀ {s}, 0 < rescaledTime σ s →
        charCurve1 ε vPlus (rescaledTime σ s) ≤ γR s :=
      fun hs ↦ classicalRare_charCurve1_le_contactCurve2 ε hvPlus hs.le
    rcases hne1.lt_or_gt with hτ_lt1 | hτ_gt1
    · let c₀ : ℝ → ℝ := fun s ↦ contactCurve2 (-ε) vMid (rescaledTime σ s)
      let c₁ : ℝ → ℝ := fun s ↦ charCurve1 ε vMid (rescaledTime σ s)
      let c₂ : ℝ → ℝ := fun s ↦ charCurve1 ε vPlus (rescaledTime σ s)
      have hev1 : ∀ᶠ s in 𝓝 t, rescaledTime σ s < contactEntryTau vMid ε :=
        (continuous_rescaledTime hσ).continuousAt.preimage_mem_nhds (Iio_mem_nhds hτ_lt1)
      have hγL_eq : ∀ {s}, rescaledTime σ s < contactEntryTau vMid ε → γL s = c₀ s :=
        fun hs ↦ by simp [γL, leftContactCurve_def, hpm, hs, c₀]
      have hev01 : ∀ᶠ s in 𝓝 t, c₀ s ≤ c₁ s := hev1.mono fun s hs ↦ by
        have heq := contactCurve2_contactEntryTau hvMid ε
        have heq' := charCurve1_contactEntryTau hvMid ε
        dsimp [c₀, c₁]; rw [contactCurve2_def] at heq ⊢; rw [charCurve1_def] at heq' ⊢
        have hsl := div_le_div_of_nonneg_left (sub_nonneg.mpr hs.le)
          (by positivity : 0 < 1 + vMid) (by nlinarith : 1 + vMid ≤ (1 + vMid) ^ 2)
        rw [sub_div, sub_div] at hsl; linarith
      have hev12 : ∀ᶠ s in 𝓝 t, c₁ s ≤ c₂ s :=
        hev_pos.mono fun _ hs ↦ (charCurve1_lt_charCurve1 (x₀ := ε) (by linarith) hpm hs).le
      have hev23 := hev_pos.mono fun _ hs ↦ hc1p_le_R hs
      have hd0 := hasDerivAt_v_Ioc_const hσ hψ hsupp (v := v) (U₀ := vMid)
        (hasDerivAt_contactCurve2_rescaledTime hσ (-ε) vMid t)
        (hasDerivAt_charCurve1_rescaledTime hσ ε vMid t) hev01
        ((hev_pos.and hev1).mono fun s ⟨hs_pos, hs1⟩ x hx ↦ by
          dsimp [v]; rw [classicalRareSolV_def, classicalRareAuxV_of_leftContactCurve_le hvMinus
            hvPlus hvpm hε hs_pos ((hγL_eq hs1).le.trans hx.1.le)]; simp [hx.2])
      have hdR := hasDerivAt_Ioc_rare_then_const hσ hψ hsupp (v := v) hv_int hg_int ht_pos hvPlus
        (hasDerivAt_charCurve1_rescaledTime hσ ε vMid t)
        (hasDerivAt_contactCurve2_rescaledTime hσ ε vPlus t)
        (by rw [charCurve1_def]; linarith [div_pos hτ_pos (sq_pos_of_pos (by linarith :
          0 < 1 + vMid))]) hev12 hev23
        ((hev_pos.and (hev1.and hev01)).mono fun s ⟨hs_pos, hs1, h01⟩ x hx ↦ by
          dsimp [v]; rw [classicalRareSolV_def, classicalRareAuxV_of_leftContactCurve_le hvMinus
            hvPlus hvpm hε hs_pos ((hγL_eq hs1).le.trans (h01.trans hx.1.le))]
          simp [not_lt.mpr hx.1.le, hx.2])
        ((hev_pos.and (hev1.and (hev01.and hev12))).mono fun s ⟨hs_pos, hs1, h01, h12⟩ x hx ↦ by
          dsimp [v]; rw [classicalRareSolV_def, classicalRareAuxV_of_leftContactCurve_le hvMinus
            hvPlus hvpm hε hs_pos ((hγL_eq hs1).le.trans ((h01.trans h12).trans hx.1.le))]
          simp [c₁, not_lt.mpr (h12.trans hx.1.le), not_lt.mpr hx.1.le])
      refine (hd0.add hdR).congr_of_eventuallyEq
        ((hev1.and (hev01.and (hev12.and hev23))).mono fun s ⟨hs1, h01, h12, h23⟩ ↦ by
          dsimp only [Pi.add_apply]
          rw [hγL_eq hs1, ← setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
            (hv_int s).integrableOn (hv_int s).integrableOn,
            Ioc_union_Ioc_eq_Ioc h01 (h12.trans h23)])
        |>.congr_deriv ?_
      rw [hγL_eq hτ_lt1, ← Ioc_union_Ioc_eq_Ioc hev01.self_of_nhds
          (hev12.self_of_nhds.trans hev23.self_of_nhds),
        setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hg_int.integrableOn
          hg_int.integrableOn]
      dsimp only [c₀, c₁]; rw [rarefactionStateV_charCurve1 ε hvMid.le hτ_pos,
        hcb vMid hvMid.le, hcb vPlus hvPlus]
      linear_combination rare_boundary_cancel hh_ne (v := vMid) *
        ψ (charCurve1 ε vMid (rescaledTime σ t), t)
    · by_cases hpost2 : 0 < vPlus ∧ contactExitTau vMid vPlus ε < rescaledTime σ t
      · rcases hpost2 with ⟨hvp, hτ_gt2⟩
        let c₀ : ℝ → ℝ := fun s ↦ contactAfterExitX vMid vPlus ε (rescaledTime σ s)
        have hev2 : ∀ᶠ s in 𝓝 t, contactExitTau vMid vPlus ε < rescaledTime σ s :=
          (continuous_rescaledTime hσ).continuousAt.preimage_mem_nhds (Ioi_mem_nhds hτ_gt2)
        have hγL_eq : ∀ {s}, contactExitTau vMid vPlus ε < rescaledTime σ s → γL s = c₀ s :=
          fun hs ↦ by
            simp [γL, leftContactCurve_def, hpm,
              not_lt.mpr ((contactEntryTau_lt_contactExitTau hvp hpm hε).le.trans hs.le), hvp,
              hs.le, c₀]
        have hev_le : ∀ᶠ s in 𝓝 t, c₀ s ≤ γR s := Eventually.of_forall fun s ↦ by
          have hsub := contactCurve2_sub_contactAfterExitX (vMid := vMid) hvp ε (rescaledTime σ s)
          have hpos : 0 < 2 * ε * vMid / vPlus := by positivity
          dsimp [c₀, γR]; linarith
        refine ((hasDerivAt_v_Ioc_const hσ hψ hsupp (v := v) (U₀ := vPlus)
          (hasDerivAt_contactAfterExitX_rescaledTime hσ vMid vPlus ε t)
          (hasDerivAt_contactCurve2_rescaledTime hσ ε vPlus t) hev_le
          (hev2.mono fun s hs x hx ↦ by
            have hs_pos := (contactEntryTau_pos hvMid hε).trans
              ((contactEntryTau_lt_contactExitTau hvp hpm hε).trans hs)
            have hfront := (charCurve1_lt_contactAfterExitX hvp hs).trans hx.1
            have htail := (charCurve1_lt_charCurve1 (x₀ := ε) (by linarith) hpm hs_pos).trans hfront
            dsimp [v]; rw [classicalRareSolV_def, classicalRareAuxV_of_leftContactCurve_le hvMinus
              hvPlus hvpm hε hs_pos ((hγL_eq hs).le.trans hx.1.le)]
            simp [not_lt.mpr htail.le, not_lt.mpr hfront.le])).congr_of_eventuallyEq
          (hev2.mono fun s hs ↦ by rw [hγL_eq hs])).congr_deriv ?_
        rw [hγL_eq hτ_gt2, hcb vPlus hvPlus]; ring
      · let c₀ : ℝ → ℝ := fun s ↦ contactPenetrationX vMid ε (rescaledTime σ s)
        let c₁ : ℝ → ℝ := fun s ↦ charCurve1 ε vPlus (rescaledTime σ s)
        have hev_gt1 : ∀ᶠ s in 𝓝 t, contactEntryTau vMid ε < rescaledTime σ s :=
          (continuous_rescaledTime hσ).continuousAt.preimage_mem_nhds (Ioi_mem_nhds hτ_gt1)
        have hev_not2 : ∀ᶠ s in 𝓝 t,
            ¬ (0 < vPlus ∧ contactExitTau vMid vPlus ε ≤ rescaledTime σ s) := by
          by_cases hvp : 0 < vPlus
          · filter_upwards [(continuous_rescaledTime hσ).continuousAt.preimage_mem_nhds
              (Iio_mem_nhds (hne2.lt_or_gt.resolve_right fun h ↦ hpost2 ⟨hvp, h⟩))] with
              s hs ⟨_, hge⟩
            exact not_lt.mpr hge hs
          · exact Eventually.of_forall fun _ ⟨h, _⟩ ↦ hvp h
        have hγL_eq : ∀ {s}, contactEntryTau vMid ε < rescaledTime σ s →
            ¬ (0 < vPlus ∧ contactExitTau vMid vPlus ε ≤ rescaledTime σ s) → γL s = c₀ s :=
          fun hs1 hsnot2 ↦ by
            rw [show γL _ = _ from leftContactCurve_def vMid vPlus ε (rescaledTime σ _)]
            simp only [hpm, not_lt.mpr hs1.le, ↓reduceIte]
            exact ite_eq_right_iff.mpr fun h ↦ (hsnot2 h).elim
        have hev01 : ∀ᶠ s in 𝓝 t, c₀ s ≤ c₁ s :=
          (hev_gt1.and hev_not2).mono fun s ⟨hs1, hsnot2⟩ ↦ by
            have hrad := (two_mul_eps_mul_lt_contactEntryTau hvMid hε).trans hs1
            rcases hvPlus.eq_or_lt with rfl | hvp
            · rw [show c₁ s = contactCurve2 ε 0 (rescaledTime σ s) by
                dsimp [c₁]; rw [charCurve1_def, contactCurve2_def]; simp]
              exact (contactPenetrationX_lt_contactCurve2_zero hvMid hε hrad).le
            · exact (contactPenetrationX_lt_charCurve1_front hvMid hvp hε hrad
                (lt_of_not_ge fun hge ↦ hsnot2 ⟨hvp, hge⟩)).le
        have hev12 := hev_pos.mono fun _ hs ↦ hc1p_le_R hs
        have hrad_t := (two_mul_eps_mul_lt_contactEntryTau hvMid hε).trans hτ_gt1
        refine ((hasDerivAt_Ioc_rare_then_const hσ hψ hsupp (v := v) hv_int hg_int ht_pos hvPlus
          (hasDerivAt_contactPenetrationX_rescaledTime hσ hvMid hε hrad_t)
          (hasDerivAt_contactCurve2_rescaledTime hσ ε vPlus t)
          (eps_lt_contactPenetrationX hvMid hε hrad_t) hev01 hev12
          ((hev_pos.and (hev_gt1.and hev_not2)).mono fun s ⟨hs_pos, hs1, hsnot2⟩ x hx ↦ by
            have htail := (charCurve1_lt_contactPenetrationX hvMid hε hs1).trans hx.1
            dsimp [v]; rw [classicalRareSolV_def,
              classicalRareAuxV_of_leftContactCurve_le hvMinus hvPlus hvpm hε hs_pos
                ((hγL_eq hs1 hsnot2).le.trans hx.1.le)]
            simp [not_lt.mpr htail.le, hx.2])
          ((hev_pos.and (hev_gt1.and (hev_not2.and hev01))).mono
            fun s ⟨hs_pos, hs1, hsnot2, h01⟩ x hx ↦ by
              have htail :=
                ((charCurve1_lt_contactPenetrationX hvMid hε hs1).le.trans h01).trans_lt hx.1
              dsimp [v]; rw [classicalRareSolV_def,
                classicalRareAuxV_of_leftContactCurve_le hvMinus hvPlus hvpm hε hs_pos
                  ((hγL_eq hs1 hsnot2).le.trans (h01.trans hx.1.le))]
              simp [not_lt.mpr htail.le, not_lt.mpr hx.1.le])).congr_of_eventuallyEq
          ((hev_gt1.and hev_not2).mono fun s ⟨hs1, hsnot2⟩ ↦ by
            rw [hγL_eq hs1 hsnot2])).congr_deriv ?_
        rw [hγL_eq hτ_gt1 hev_not2.self_of_nhds, hcb vPlus hvPlus]
        set Vr := rarefactionStateV ε (contactPenetrationX vMid ε (rescaledTime σ t))
          (rescaledTime σ t)
        have hVr_pos := rarefactionStateV_contactPenetrationX_pos hvMid hε hrad_t
        have hb0 : auxFluxV Vr - dampingFactor σ t * Vr *
            (1 / ((1 + Vr) * dampingFactor σ t)) = 0 := by
          rw [auxFluxV_def]; have h1v : 1 + Vr ≠ 0 := by linarith
          field_simp [hh_ne, h1v]; ring
        rw [hb0]; ring

private lemma hasDerivAt_midContact_scaledV {σ : ℝ → ℝ} (hσ : Continuous σ)
    {vMinus vMid vPlus ε : ℝ} (r : ℝ)
    (hvMinus : 0 < vMinus) (hvPlus : 0 ≤ vPlus) (hvpm : vPlus ≤ vMid) (hε : 0 < ε)
    {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hsupp : HasCompactSupport ψ)
    {t : ℝ} (ht_pos : 0 < t) (hne1 : rescaledTime σ t ≠ contactEntryTau vMid ε)
    (hne2 : rescaledTime σ t ≠ contactExitTau vMid vPlus ε) :
    let v := classicalRareSolV σ vMinus vMid vPlus ε
    let γL : ℝ → ℝ := fun s ↦ leftContactCurve vMid vPlus ε (rescaledTime σ s)
    let γR : ℝ → ℝ := fun s ↦ contactCurve2 ε vPlus (rescaledTime σ s)
    HasDerivAt (fun s ↦ ∫ x in Set.Ioc (γL s) (γR s), (r * v x s) * ψ (x, s))
      (∫ x in Set.Ioc (γL t) (γR t), ((r * v x t) * partialT ψ x t +
        langmuirFluxW (dampingFactor σ t) (v x t) (r * v x t) * partialX ψ x t -
        σ t * (r * v x t) * ψ (x, t))) t := by
  refine ((hasDerivAt_midContact_V hσ hvMinus hvPlus hvpm hε hψ hsupp ht_pos hne1 hne2).const_mul
    r).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_) |>.congr_deriv ?_
  · dsimp only; rw [← integral_const_mul]; congr 1 with x; ring
  · rw [← integral_const_mul]; congr 1 with x; rw [langmuirFluxW_const_mul]; ring

private lemma hasDerivAt_rightContact_const {σ : ℝ → ℝ} (hσ : Continuous σ)
    {vMinus vMid vPlus ε : ℝ} (w₀ : ℝ)
    (hvMinus : 0 < vMinus) (hvPlus : 0 ≤ vPlus) (hvpm : vPlus ≤ vMid) (hε : 0 < ε)
    {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hsupp : HasCompactSupport ψ) {t : ℝ} (ht_pos : 0 < t) :
    let v := classicalRareSolV σ vMinus vMid vPlus ε
    let γR : ℝ → ℝ := fun s ↦ contactCurve2 ε vPlus (rescaledTime σ s)
    HasDerivAt (fun s ↦ ∫ x in Set.Ioi (γR s), (dampingFactor σ s * w₀) * ψ (x, s))
      (∫ x in Set.Ioi (γR t), ((dampingFactor σ t * w₀) * partialT ψ x t +
        langmuirFluxW (dampingFactor σ t) (v x t) (dampingFactor σ t * w₀) * partialX ψ x t -
        σ t * (dampingFactor σ t * w₀) * ψ (x, t))) t := by
  have hτ_pos := (rescaledTime_pos_iff hσ).mpr ht_pos
  have hv_on : ∀ x > contactCurve2 ε vPlus (rescaledTime σ t),
      classicalRareSolV σ vMinus vMid vPlus ε x t = dampingFactor σ t * vPlus := fun x hx ↦ by
    have hge := (leftContactCurve_lt_contactCurve2 hvPlus hvpm hε hτ_pos.le).le.trans hx.le
    have hc1p := (classicalRare_charCurve1_le_contactCurve2 ε hvPlus hτ_pos.le).trans hx.le
    have hc1d := (classicalRare_charCurve1_le_charCurve1 ε (by linarith) hvpm hτ_pos.le).trans hc1p
    rw [classicalRareSolV_def,
      classicalRareAuxV_of_leftContactCurve_le hvMinus hvPlus hvpm hε hτ_pos hge]
    simp [not_lt.mpr hc1d, not_lt.mpr hc1p]
  refine (hasDerivAt_w_Ioi_const hσ hψ hsupp (hasDerivAt_contactCurve2_rescaledTime hσ ε vPlus t)
    (v := classicalRareSolV σ vMinus vMid vPlus ε) (w := fun x s ↦ dampingFactor σ s * w₀)
    (V₀ := vPlus) (W₀ := w₀) hv_on (Eventually.of_forall fun _ _ _ ↦ rfl)).congr_deriv ?_
  rw [contact_boundary_cancel (dampingFactor_ne_zero σ t) hvPlus (w := w₀)]; ring

/-- **Global Cauchy Weak Solution Theorem (`0 < ε`)**: across all classical rarefaction regimes
(`(0 < vMinus ∧ 0 ≤ vPlus ∧ vPlus ≤ vMid) ∨ (vMinus = 0 ∧ vMid = 0 ∧ vPlus = 0)`),
`(classicalRareSolV, classicalRareSolWMeasure)` is a global Cauchy weak solution of the
nonautonomous Langmuir chromatography system with three-state perturbed Riemann initial data
`(perturbedInitV, perturbedInitW)`. -/
theorem isCauchyWeakSolution_classicalRareSol {σ : ℝ → ℝ} (hσ : Continuous σ)
    {vMinus vMid vPlus ε : ℝ} (wMinus wMid wPlus : ℝ)
    (hreg : (0 < vMinus ∧ 0 ≤ vPlus ∧ vPlus ≤ vMid) ∨ (vMinus = 0 ∧ vMid = 0 ∧ vPlus = 0))
    (hε : 0 < ε) :
    IsCauchyWeakSolution σ (perturbedInitV vMinus vMid vPlus ε)
      (perturbedInitW wMinus wMid wPlus ε) (classicalRareSolV σ vMinus vMid vPlus ε)
      (classicalRareSolWMeasure hσ wMinus wMid wPlus ε hreg) := by
  let v := classicalRareSolV σ vMinus vMid vPlus ε
  let w := classicalRareSolW σ vMinus wMinus vMid wMid vPlus wPlus ε
  have hv_bdd := isLocallyBoundedOnHalfPlane_classicalRareSolV hσ ε hreg
  have hw_bdd := isLocallyBoundedOnHalfPlane_classicalRareSolW hσ wMinus wMid wPlus ε hreg
  have hv_nn : ∀ x t : ℝ, 0 ≤ t → 0 ≤ v x t := fun x t _ ↦ classicalRareSolV_nonneg σ ε hreg x t
  refine isCauchyWeakSolution_of_cauchyIdentities hσ _ _ hv_bdd hv_nn _ fun ψ hψ hsupp ↦ ?_
  let EV : Finset ℝ := tauPreimageFinset σ (case3ShockEntryTau vMinus vMid ε) ∪
    tauPreimageFinset σ (case3ShockExitTau vMinus vMid vPlus ε)
  let EW : Finset ℝ := EV ∪ tauPreimageFinset σ (contactEntryTau vMid ε) ∪
    tauPreimageFinset σ (contactExitTau vMid vPlus ε)
  constructor
  · let SV : ℝ → ℝ := fun s ↦ ∫ x : ℝ, v x s * ψ (x, s)
    let gV : ℝ → ℝ := fun s ↦ ∫ x : ℝ, (v x s * partialT ψ x s +
      langmuirFluxV (dampingFactor σ s) (v x s) * partialX ψ x s - σ s * v x s * ψ (x, s))
    have hSV0 : SV 0 = ∫ x : ℝ, perturbedInitV vMinus vMid vPlus ε x * ψ (x, 0) := by
      dsimp only [SV, v]; simp_rw [classicalRareSolV_zero σ hreg hε]
    have hgV_Ioi : IntegrableOn gV (Set.Ioi 0) := by
      have hgV_eq : gV = fun s ↦ ∫ x : ℝ, (v x s * partialT ψ x s +
          langmuirFluxW (dampingFactor σ s) (v x s) (v x s) * partialX ψ x s -
          σ s * v x s * ψ (x, s)) := by
        dsimp only [gV]; simp_rw [langmuirFluxV_def, langmuirFluxW_def]
      rw [hgV_eq]; exact integrableOn_Ioi_slice_bulkTest hσ hv_bdd hv_nn hv_bdd hψ hsupp
    rw [← hSV0]
    refine setIntegral_Ioi_eq_neg_zero_of_hasDerivAt_off_finset (g := gV)
      (continuousOn_slice_classicalRareSolV hσ hreg hε hψ hsupp)
      (classicalRare_support_vanish v (fun x s ↦ langmuirFluxV (dampingFactor σ s) (v x s)) hsupp)
      hgV_Ioi EV fun t ht ↦ ?_
    have htE : t ∉ EV := ht.2
    simp only [EV, Finset.mem_union, not_or] at htE
    exact hasDerivAt_slice_classicalRareSolV hσ hreg hε hψ hsupp ht.1
      (rescaledTime_ne_of_notMem_tauPreimageFinset hσ htE.1)
      (rescaledTime_ne_of_notMem_tauPreimageFinset hσ htE.2)
  · rw [classicalRareSolWMeasure_def, borelIntegral_testOp_fun_eq hσ hv_bdd hv_nn hw_bdd hψ hsupp]
    let SW : ℝ → ℝ := fun s ↦ ∫ x : ℝ, w x s * ψ (x, s)
    let gW : ℝ → ℝ := fun s ↦ ∫ x : ℝ, (w x s * partialT ψ x s +
      langmuirFluxW (dampingFactor σ s) (v x s) (w x s) * partialX ψ x s -
      σ s * w x s * ψ (x, s))
    have hSW0 : SW 0 = ∫ x : ℝ, perturbedInitW wMinus wMid wPlus ε x * ψ (x, 0) := by
      dsimp only [SW, w]; simp_rw [classicalRareSolW_zero σ wMinus wMid wPlus hreg hε]
    rw [← hSW0]
    refine setIntegral_Ioi_eq_neg_zero_of_hasDerivAt_off_finset (g := gW)
      (continuousOn_slice_classicalRareSolW hσ wMinus wMid wPlus hreg hε hψ hsupp)
      (classicalRare_support_vanish w
        (fun x s ↦ langmuirFluxW (dampingFactor σ s) (v x s) (w x s)) hsupp)
      (integrableOn_Ioi_slice_bulkTest hσ hv_bdd hv_nn hw_bdd hψ hsupp) EW fun t ht ↦ ?_
    have ht_pos : 0 < t := ht.1
    have htE : t ∉ EW := ht.2
    simp only [EW, EV, Finset.mem_union, not_or] at htE
    rcases htE with ⟨⟨⟨ht3, ht4⟩, ht1⟩, ht2⟩
    have hne3 := rescaledTime_ne_of_notMem_tauPreimageFinset hσ ht3
    have hne4 := rescaledTime_ne_of_notMem_tauPreimageFinset hσ ht4
    have hne1 := rescaledTime_ne_of_notMem_tauPreimageFinset hσ ht1
    have hne2 := rescaledTime_ne_of_notMem_tauPreimageFinset hσ ht2
    have hτ_pos : 0 < rescaledTime σ t := (rescaledTime_pos_iff hσ).mpr ht_pos
    have hh_ne := dampingFactor_ne_zero σ t
    have hev_pos : ∀ᶠ s in 𝓝 t, 0 < rescaledTime σ s :=
      (continuous_rescaledTime hσ).continuousAt.preimage_mem_nhds (Ioi_mem_nhds hτ_pos)
    have hψ_meas : ∀ s : ℝ, Measurable (fun x ↦ ψ (x, s)) := fun s ↦
      (hψ.continuous.comp (continuous_id.prodMk continuous_const)).measurable
    have hv_int : ∀ s : ℝ, Integrable (fun x ↦ v x s * ψ (x, s)) := fun s ↦
      ((integrability_psi_and_partials_slices hψ hsupp s).1.norm.const_mul
        (dampingFactor σ s * max vMinus vMid)).mono'
        ((hv_bdd.1.comp (measurable_id.prodMk measurable_const)).mul
          (hψ_meas s)).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right (abs_classicalRareSolV_le σ ε hreg x s) (abs_nonneg _))
    have hw_int : ∀ s : ℝ, Integrable (fun x ↦ w x s * ψ (x, s)) := fun s ↦
      ((integrability_psi_and_partials_slices hψ hsupp s).1.norm.const_mul
        (dampingFactor σ s * max (max |wMinus| |wMid|)
          (max |wPlus| (max |wMinus / vMinus| |wMid / vMid| * max vMinus vMid)))).mono'
        ((hw_bdd.1.comp (measurable_id.prodMk measurable_const)).mul
          (hψ_meas s)).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right
            (abs_classicalRareSolW_le σ wMinus wMid wPlus ε hreg x s) (abs_nonneg _))
    have hgW_int : Integrable (fun x ↦ w x t * partialT ψ x t +
        langmuirFluxW (dampingFactor σ t) (v x t) (w x t) * partialX ψ x t -
        σ t * w x t * ψ (x, t)) :=
      integrable_slice_bulkTest hσ hv_bdd hv_nn hw_bdd hψ hsupp ht_pos.le
    rcases hreg with ⟨hvMinus, hvPlus, hvpm⟩ | ⟨rfl, rfl, rfl⟩
    · let rL := wMinus / vMinus
      let γL : ℝ → ℝ := fun s ↦ leftContactCurve vMid vPlus ε (rescaledTime σ s)
      let γR : ℝ → ℝ := fun s ↦ contactCurve2 ε vPlus (rescaledTime σ s)
      have hev_le : ∀ᶠ s in 𝓝 t, γL s ≤ γR s := hev_pos.mono fun s hs ↦
        (leftContactCurve_lt_contactCurve2 hvPlus hvpm hε hs.le).le
      have hv_on_R : ∀ {s x}, 0 < rescaledTime σ s → x ∈ Set.Ioi (γR s) →
          v x s = dampingFactor σ s * vPlus := fun {s x} hs hx ↦ by
        have hge := (leftContactCurve_lt_contactCurve2 hvPlus hvpm hε hs.le).le.trans hx.le
        have hc1p : charCurve1 ε vPlus (rescaledTime σ s) ≤ x :=
          (by dsimp [γR]; rw [charCurve1_def, contactCurve2_def]
              exact add_le_add_right
                (div_le_div_of_nonneg_left hs.le (by linarith) (by nlinarith)) ε :
            charCurve1 ε vPlus (rescaledTime σ s) ≤ γR s).trans hx.le
        have hc1d : charCurve1 ε vMid (rescaledTime σ s) ≤ x :=
          (by rw [charCurve1_def, charCurve1_def]
              exact add_le_add_right
                (div_le_div_of_nonneg_left hs.le (sq_pos_of_pos (by linarith)) (by nlinarith)) ε :
            charCurve1 ε vMid (rescaledTime σ s) ≤
              charCurve1 ε vPlus (rescaledTime σ s)).trans hc1p
        dsimp [v]; rw [classicalRareSolV_def,
          classicalRareAuxV_of_leftContactCurve_le hvMinus hvPlus hvpm hε hs hge]
        simp [not_lt.mpr hc1d, not_lt.mpr hc1p]
      have hrv_int : ∀ s : ℝ, Integrable (fun x ↦ (rL * v x s) * ψ (x, s)) := fun s ↦ by
        simpa only [mul_assoc] using (hv_int s).const_mul rL
      have hrg_int : Integrable (fun x ↦ (rL * v x t) * partialT ψ x t +
          langmuirFluxW (dampingFactor σ t) (v x t) (rL * v x t) * partialX ψ x t -
          σ t * (rL * v x t) * ψ (x, t)) := by
        have hv_bulk : Integrable (fun x ↦ v x t * partialT ψ x t +
            langmuirFluxV (dampingFactor σ t) (v x t) * partialX ψ x t -
            σ t * v x t * ψ (x, t)) := by
          simpa [langmuirFluxV_def, langmuirFluxW_def] using
            integrable_slice_bulkTest hσ hv_bdd hv_nn hv_bdd hψ hsupp ht_pos.le
        refine (hv_bulk.const_mul rL).congr (Eventually.of_forall fun x ↦ ?_)
        dsimp only; rw [langmuirFluxW_const_mul]; ring
      have hdL : HasDerivAt (fun s ↦ ∫ x in Set.Iic (γL s), w x s * ψ (x, s))
          (∫ x in Set.Iic (γL t), (w x t * partialT ψ x t +
            langmuirFluxW (dampingFactor σ t) (v x t) (w x t) * partialX ψ x t -
            σ t * w x t * ψ (x, t))) t := by
        have hd_all : HasDerivAt (fun s ↦ ∫ x : ℝ, (rL * v x s) * ψ (x, s))
            (∫ x : ℝ, ((rL * v x t) * partialT ψ x t +
              langmuirFluxW (dampingFactor σ t) (v x t) (rL * v x t) * partialX ψ x t -
              σ t * (rL * v x t) * ψ (x, t))) t := by
          refine ((hasDerivAt_slice_classicalRareSolV hσ (Or.inl ⟨hvMinus, hvPlus, hvpm⟩) hε hψ
            hsupp ht_pos hne3 hne4).const_mul rL).congr_of_eventuallyEq
            (Eventually.of_forall fun s ↦ ?_) |>.congr_deriv ?_
          · dsimp only [v]; rw [← integral_const_mul]; congr 1 with x; ring
          · dsimp only [v]; rw [← integral_const_mul]; congr 1 with x
            rw [langmuirFluxW_const_mul]; ring
        have hd_mid := hasDerivAt_midContact_scaledV hσ rL hvMinus hvPlus hvpm hε hψ hsupp ht_pos
          hne1 hne2
        have hd_right : HasDerivAt (fun s ↦ ∫ x in Set.Ioi (γR s), (rL * v x s) * ψ (x, s))
            (∫ x in Set.Ioi (γR t), ((rL * v x t) * partialT ψ x t +
              langmuirFluxW (dampingFactor σ t) (v x t) (rL * v x t) * partialX ψ x t -
              σ t * (rL * v x t) * ψ (x, t))) t := by
          refine (hasDerivAt_rightContact_const hσ (rL * vPlus) hvMinus hvPlus hvpm hε hψ hsupp
            ht_pos).congr_of_eventuallyEq (hev_pos.mono fun s hs ↦
              setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_) |>.congr_deriv
              (setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_)
          · dsimp only [v] at *; rw [hv_on_R hs hx]; ring
          · dsimp only [v] at *; rw [hv_on_R hτ_pos hx,
              show dampingFactor σ t * (rL * vPlus) = rL * (dampingFactor σ t * vPlus) by ring]
        have hw_left : ∀ s, ∀ x < γL s, w x s = rL * v x s := fun s x hx ↦ by
          dsimp [w, v, rL, γL] at hx ⊢
          rw [classicalRareSolW_def, classicalRareAuxW_def, classicalRareSolV_def]
          simp [hx, hvMinus.ne']; ring
        refine (hd_all.sub (hd_mid.add hd_right)).congr_of_eventuallyEq
          (hev_le.mono fun s hle ↦ ?_) |>.congr_deriv ?_
        · dsimp only [Pi.sub_apply, Pi.add_apply, v, γL, γR] at *
          rw [split_line_two hle (hrv_int s)]
          have heq : ∫ x in Set.Iic (γL s), w x s * ψ (x, s) =
              ∫ x in Set.Iic (γL s), (rL * v x s) * ψ (x, s) :=
            setIntegral_congr_off_finite measurableSet_Iic {γL s} fun x hx ↦ by
              rw [hw_left s x (lt_of_le_of_ne hx.1 (by simpa using hx.2))]
          rw [heq]; ring
        · dsimp only [v, γL, γR] at *
          rw [split_line_two hev_le.self_of_nhds hrg_int]
          have heq : ∫ x in Set.Iic (γL t), (w x t * partialT ψ x t +
                langmuirFluxW (dampingFactor σ t) (v x t) (w x t) * partialX ψ x t -
                σ t * w x t * ψ (x, t)) =
              ∫ x in Set.Iic (γL t), ((rL * v x t) * partialT ψ x t +
                langmuirFluxW (dampingFactor σ t) (v x t) (rL * v x t) * partialX ψ x t -
                σ t * (rL * v x t) * ψ (x, t)) :=
            setIntegral_congr_off_finite measurableSet_Iic {γL t} fun x hx ↦ by
              rw [hw_left t x (lt_of_le_of_ne hx.1 (by simpa using hx.2))]
          rw [← heq]; ring
      have hdM : HasDerivAt (fun s ↦ ∫ x in Set.Ioc (γL s) (γR s), w x s * ψ (x, s))
          (∫ x in Set.Ioc (γL t) (γR t), (w x t * partialT ψ x t +
            langmuirFluxW (dampingFactor σ t) (v x t) (w x t) * partialX ψ x t -
            σ t * w x t * ψ (x, t))) t := by
        rcases hvpm.eq_or_lt with rfl | hpm
        · have hγL_eq : γL = fun s ↦ contactCurve2 (-ε) vPlus (rescaledTime σ s) :=
            funext fun s ↦ by simp [γL, leftContactCurve_def]
          have hw_mid : ∀ s, ∀ x ∈ Set.Ioo (γL s) (γR s), w x s = dampingFactor σ s * wMid :=
            fun s x hx ↦ by
              dsimp [w]; rw [classicalRareSolW_def, classicalRareAuxW_def]
              simp [γL, γR] at hx; simp [not_lt.mpr hx.1.le, hx.2]
          have hv_mid : ∀ x ∈ Set.Ioo (γL t) (γR t), v x t = dampingFactor σ t * vPlus :=
            fun x hx ↦ by
              dsimp [v]; rw [classicalRareSolV_def,
                classicalRareAuxV_of_leftContactCurve_le hvMinus hvPlus le_rfl hε hτ_pos hx.1.le]
              split_ifs <;> rfl
          have hev_eq : (fun s ↦ ∫ x in Set.Ioc (γL s) (γR s), w x s * ψ (x, s)) =ᶠ[𝓝 t]
              fun s ↦ ∫ x in Set.Ioc (contactCurve2 (-ε) vPlus (rescaledTime σ s)) (γR s),
                (dampingFactor σ s * wMid) * ψ (x, s) :=
            Eventually.of_forall fun s ↦ by
              dsimp only; rw [← congrFun hγL_eq s]
              exact setIntegral_congr_off_finite measurableSet_Ioc {γR s} fun x hx ↦ by
                rw [hw_mid s x ⟨hx.1.1, lt_of_le_of_ne hx.1.2 (by simpa using hx.2)⟩]
          have hg_eq : ∫ x in Set.Ioc (contactCurve2 (-ε) vPlus (rescaledTime σ t)) (γR t),
                ((dampingFactor σ t * wMid) * partialT ψ x t +
                  langmuirFluxW (dampingFactor σ t) (dampingFactor σ t * vPlus)
                    (dampingFactor σ t * wMid) * partialX ψ x t -
                  σ t * (dampingFactor σ t * wMid) * ψ (x, t)) =
              ∫ x in Set.Ioc (γL t) (γR t), (w x t * partialT ψ x t +
                langmuirFluxW (dampingFactor σ t) (v x t) (w x t) * partialX ψ x t -
                σ t * w x t * ψ (x, t)) := by
            rw [← congrFun hγL_eq t]
            exact setIntegral_congr_off_finite measurableSet_Ioc {γR t} fun x hx ↦ by
              have hmem : x ∈ Set.Ioo (γL t) (γR t) :=
                ⟨hx.1.1, lt_of_le_of_ne hx.1.2 (by simpa using hx.2)⟩
              rw [hw_mid t x hmem, hv_mid x hmem]
          refine ((hasDerivAt_midSector_const hσ hψ hsupp
            (hasDerivAt_contactCurve2_rescaledTime hσ (-ε) vPlus t)
            (hasDerivAt_contactCurve2_rescaledTime hσ ε vPlus t) (U₀ := wMid)
            (Φ₀ := langmuirFluxW (dampingFactor σ t) (dampingFactor σ t * vPlus)
              (dampingFactor σ t * wMid))
            (by simpa [hγL_eq] using hev_le)).congr_of_eventuallyEq hev_eq).congr_deriv ?_
          rw [hg_eq, contact_boundary_cancel hh_ne hvPlus (w := wMid)]; ring
        · have hw_mid : ∀ s, ∀ x ∈ Set.Ioo (γL s) (γR s), w x s = (wMid / vMid) * v x s :=
            fun s x hx ↦ by
              dsimp [w, v]
              rw [classicalRareSolW_def, classicalRareAuxW_def, classicalRareSolV_def]
              simp [γL, γR] at hx; simp [not_lt.mpr hx.1.le, hx.2, hpm]; ring
          refine (hasDerivAt_midContact_scaledV hσ (wMid / vMid) hvMinus hvPlus hvpm hε hψ hsupp
            ht_pos hne1 hne2).congr_of_eventuallyEq (Eventually.of_forall fun s ↦
              setIntegral_congr_off_finite measurableSet_Ioc {γR s} fun x hx ↦ ?_) |>.congr_deriv
              (setIntegral_congr_off_finite measurableSet_Ioc {γR t} fun x hx ↦ ?_)
          · rw [hw_mid s x ⟨hx.1.1, lt_of_le_of_ne hx.1.2 (by simpa using hx.2)⟩]
          · rw [hw_mid t x ⟨hx.1.1, lt_of_le_of_ne hx.1.2 (by simpa using hx.2)⟩]
      have hdR : HasDerivAt (fun s ↦ ∫ x in Set.Ioi (γR s), w x s * ψ (x, s))
          (∫ x in Set.Ioi (γR t), (w x t * partialT ψ x t +
            langmuirFluxW (dampingFactor σ t) (v x t) (w x t) * partialX ψ x t -
            σ t * w x t * ψ (x, t))) t := by
        have hw_right : ∀ {s x}, γL s ≤ γR s → x ∈ Set.Ioi (γR s) →
            w x s = dampingFactor σ s * wPlus := fun {s x} hle hx ↦ by
          dsimp [w]; rw [classicalRareSolW_def, classicalRareAuxW_def]
          simp [γL, γR] at hle hx; simp [not_lt.mpr (hle.trans hx.le), not_lt.mpr hx.le]
        refine (hasDerivAt_rightContact_const hσ wPlus hvMinus hvPlus hvpm hε hψ hsupp
          ht_pos).congr_of_eventuallyEq (hev_le.mono fun s hle ↦
            setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_) |>.congr_deriv
            (setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_)
        · rw [hw_right hle hx]
        · rw [hw_right hev_le.self_of_nhds hx]
      refine ((hdL.add hdM).add hdR).congr_of_eventuallyEq
        (hev_le.mono fun s hle ↦ split_line_two hle (hw_int s)) |>.congr_deriv ?_
      dsimp only [gW]; rw [split_line_two hev_le.self_of_nhds hgW_int]
    · have hv_zero : ∀ x s, v x s = dampingFactor σ s * 0 := fun x s ↦ by
        have hb := classicalRareAuxV_mem_Icc ε x (rescaledTime σ s) (Or.inr ⟨rfl, rfl, rfl⟩)
        simp only [min_self, max_self] at hb
        dsimp [v]; rw [classicalRareSolV_def, le_antisymm hb.2 hb.1, mul_zero]
      let γ₀ : ℝ → ℝ := fun s ↦ contactCurve2 (-ε) 0 (rescaledTime σ s)
      let γ₁ : ℝ → ℝ := fun s ↦ contactCurve2 ε 0 (rescaledTime σ s)
      have hev01 : ∀ᶠ s in 𝓝 t, γ₀ s ≤ γ₁ s := Eventually.of_forall fun s ↦ by
        dsimp [γ₀, γ₁]; rw [contactCurve2_def, contactCurve2_def]; linarith
      have hw0 : ∀ s, ∀ x < γ₀ s, w x s = dampingFactor σ s * wMinus := fun s x hx ↦ by
        dsimp [w]; rw [classicalRareSolW_def, classicalRareAuxW_def]
        simp [leftContactCurve_def, γ₀] at hx ⊢; simp [hx]
      have hw1 : ∀ s, ∀ x ∈ Set.Ioo (γ₀ s) (γ₁ s), w x s = dampingFactor σ s * wMid :=
        fun s x hx ↦ by
          dsimp [w]; rw [classicalRareSolW_def, classicalRareAuxW_def]
          simp [leftContactCurve_def, γ₀, γ₁] at hx ⊢; simp [not_lt.mpr hx.1.le, hx.2]
      have hw2 : ∀ s, ∀ x > γ₁ s, w x s = dampingFactor σ s * wPlus := fun s x hx ↦ by
        have h01 : γ₀ s ≤ γ₁ s := by
          dsimp [γ₀, γ₁]; rw [contactCurve2_def, contactCurve2_def]; linarith
        dsimp [w]; rw [classicalRareSolW_def, classicalRareAuxW_def]
        simp [leftContactCurve_def, γ₀, γ₁] at h01 hx ⊢
        simp [not_lt.mpr (h01.trans hx.le), not_lt.mpr hx.le]
      have hd0 : HasDerivAt (fun s ↦ ∫ x in Set.Iic (γ₀ s), w x s * ψ (x, s))
          (∫ x in Set.Iic (γ₀ t), (w x t * partialT ψ x t +
            langmuirFluxW (dampingFactor σ t) (v x t) (w x t) * partialX ψ x t -
            σ t * w x t * ψ (x, t))) t := by
        refine ((hasDerivAt_leftRay_const hσ hψ hsupp
          (hasDerivAt_contactCurve2_rescaledTime hσ (-ε) 0 t) (U₀ := wMinus)
          (Φ₀ := langmuirFluxW (dampingFactor σ t) (dampingFactor σ t * 0)
            (dampingFactor σ t * wMinus))).congr_of_eventuallyEq
          (Eventually.of_forall fun s ↦ setIntegral_congr_off_finite measurableSet_Iic {γ₀ s}
            fun x hx ↦ ?_)).congr_deriv ?_
        · rw [hw0 s x (lt_of_le_of_ne hx.1 (by simpa using hx.2))]
        · rw [contact_boundary_cancel hh_ne le_rfl (w := wMinus), zero_mul, sub_zero]
          exact setIntegral_congr_off_finite measurableSet_Iic {γ₀ t} fun x hx ↦ by
            rw [hw0 t x (lt_of_le_of_ne hx.1 (by simpa using hx.2)), hv_zero x t]
      have hd1 : HasDerivAt (fun s ↦ ∫ x in Set.Ioc (γ₀ s) (γ₁ s), w x s * ψ (x, s))
          (∫ x in Set.Ioc (γ₀ t) (γ₁ t), (w x t * partialT ψ x t +
            langmuirFluxW (dampingFactor σ t) (v x t) (w x t) * partialX ψ x t -
            σ t * w x t * ψ (x, t))) t := by
        refine ((hasDerivAt_midSector_const hσ hψ hsupp
          (hasDerivAt_contactCurve2_rescaledTime hσ (-ε) 0 t)
          (hasDerivAt_contactCurve2_rescaledTime hσ ε 0 t) (U₀ := wMid)
          (Φ₀ := langmuirFluxW (dampingFactor σ t) (dampingFactor σ t * 0)
            (dampingFactor σ t * wMid)) hev01).congr_of_eventuallyEq
          (Eventually.of_forall fun s ↦ setIntegral_congr_off_finite measurableSet_Ioc {γ₁ s}
            fun x hx ↦ ?_)).congr_deriv ?_
        · rw [hw1 s x ⟨hx.1.1, lt_of_le_of_ne hx.1.2 (by simpa using hx.2)⟩]
        · rw [contact_boundary_cancel hh_ne le_rfl (w := wMid)]
          simp only [zero_mul, sub_zero, add_zero]
          exact setIntegral_congr_off_finite measurableSet_Ioc {γ₁ t} fun x hx ↦ by
            rw [hw1 t x ⟨hx.1.1, lt_of_le_of_ne hx.1.2 (by simpa using hx.2)⟩, hv_zero x t]
      have hd2 : HasDerivAt (fun s ↦ ∫ x in Set.Ioi (γ₁ s), w x s * ψ (x, s))
          (∫ x in Set.Ioi (γ₁ t), (w x t * partialT ψ x t +
            langmuirFluxW (dampingFactor σ t) (v x t) (w x t) * partialX ψ x t -
            σ t * w x t * ψ (x, t))) t := by
        refine ((hasDerivAt_rightRay_const hσ hψ hsupp
          (hasDerivAt_contactCurve2_rescaledTime hσ ε 0 t) (U₀ := wPlus)
          (Φ₀ := langmuirFluxW (dampingFactor σ t) (dampingFactor σ t * 0)
            (dampingFactor σ t * wPlus))).congr_of_eventuallyEq
          (Eventually.of_forall fun s ↦ setIntegral_congr_fun measurableSet_Ioi
            fun x hx ↦ ?_)).congr_deriv ?_
        · rw [hw2 s x hx]
        · rw [contact_boundary_cancel hh_ne le_rfl (w := wPlus), zero_mul, add_zero]
          exact setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by rw [hw2 t x hx, hv_zero x t]
      refine ((hd0.add hd1).add hd2).congr_of_eventuallyEq
        (hev01.mono fun s h01 ↦ split_line_two h01 (hw_int s)) |>.congr_deriv ?_
      dsimp only [gW]; rw [split_line_two hev01.self_of_nhds hgW_int]

/-- **Global Distributional Weak Solution Theorem (`0 < ε`)**: on the open upper half-plane,
`(classicalRareSolV, classicalRareSolWMeasure)` satisfies `IsDistributionalWeakSolution` across
all classical rarefaction regimes. -/
theorem isDistributionalWeakSolution_classicalRareSol {σ : ℝ → ℝ} (hσ : Continuous σ)
    {vMinus vMid vPlus ε : ℝ} (wMinus wMid wPlus : ℝ)
    (hreg : (0 < vMinus ∧ 0 ≤ vPlus ∧ vPlus ≤ vMid) ∨ (vMinus = 0 ∧ vMid = 0 ∧ vPlus = 0))
    (hε : 0 < ε) :
    IsDistributionalWeakSolution σ (classicalRareSolV σ vMinus vMid vPlus ε)
      (classicalRareSolWMeasure hσ wMinus wMid wPlus ε hreg) :=
  (isCauchyWeakSolution_classicalRareSol hσ wMinus wMid wPlus hreg hε).isDistributionalWeakSolution

end Papers.arxiv_2607_29029
