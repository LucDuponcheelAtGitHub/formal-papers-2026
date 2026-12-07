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

public import Papers.arxiv_2607_29029.Case7Kinematics

import Papers.arxiv_2607_29029.Case5DeltaSplitting
import Papers.arxiv_2607_29029.Case5Kinematics

/-!
# Case 7 Global Weak Solution Verification and `ε → 0⁺` Stability

This module proves that the unified Regime D2 (`vMinus = 0`, `0 ≤ vPlus < vMid`) solution
constructed in `Case7Kinematics` satisfies both the global Cauchy and open-upper-half-plane
distributional weak formulations (`isCauchyWeakSolution_case7Sol`,
`isDistributionalWeakSolution_case7Sol`) and converges as `ε → 0⁺` to the unperturbed Riemann
solution in `L¹_loc` and `M_loc` (`tendsto_case7Sol_as_eps_zero`).

## Main declarations

* `Papers.arxiv_2607_29029.isCauchyWeakSolution_case7Sol`: global Cauchy weak solution in
  Regime D2 (`vMinus = 0`, `0 ≤ vPlus < vMid`, `0 < ε`).
* `Papers.arxiv_2607_29029.isDistributionalWeakSolution_case7Sol`: global distributional weak
  solution in Regime D2.
* `Papers.arxiv_2607_29029.tendsto_case7Sol_as_eps_zero`: `L¹_loc` and `M_loc` convergence to
  the unperturbed Riemann solution as `ε → 0⁺`.

## Source correspondence

* Case 7 global weak-solution verification and vanishing-perturbation
  stability for Regime D2 (`vMinus = 0`, `0 ≤ vPlus < vMid`): Section 3,
  Case 7 (Eq. (41)–Eq. (51), `main.tex`, lines 281–287, 988–1103).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_29029

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ContDiff Topology ENNReal

/-! ### 4. Global Cauchy and Distributional Weak Solution Verification in Regime D2 -/

private lemma hasDerivAt_slab_rareMid {σ : ℝ → ℝ} (hσ : Continuous σ)
    {u f : ℝ → ℝ → ℝ} {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hsupp : HasCompactSupport ψ)
    {x₀ r t : ℝ} (ht : 0 < t)
    {γ₀ γ₁ γ₂ γ₃ : ℝ → ℝ} {γ₀' γ₁' γ₂' γ₃' U₀ U₁ U₂ U₃ Φ₀ Φ₁ Φ₂ Φ₃ : ℝ}
    (hx₀ : x₀ < γ₁ t)
    (hu_int : ∀ s : ℝ, Integrable (fun x ↦ u x s * ψ (x, s)))
    (hg_int : Integrable (fun x ↦ u x t * partialT ψ x t + f x t * partialX ψ x t -
      σ t * u x t * ψ (x, t)))
    (hγ₀ : HasDerivAt γ₀ γ₀' t) (hγ₁ : HasDerivAt γ₁ γ₁' t)
    (hγ₂ : HasDerivAt γ₂ γ₂' t) (hγ₃ : HasDerivAt γ₃ γ₃' t)
    (hord : ∀ᶠ s in 𝓝 t, γ₀ s ≤ γ₁ s ∧ γ₁ s ≤ γ₂ s ∧ γ₂ s ≤ γ₃ s)
    (hu : ∀ᶠ s in 𝓝 t, ∀ x : ℝ, x ≠ γ₀ s → x ≠ γ₁ s → x ≠ γ₂ s → x ≠ γ₃ s →
      u x s = if x < γ₀ s then dampingFactor σ s * U₀
        else if x < γ₁ s then dampingFactor σ s * U₁
        else if x < γ₂ s then
          dampingFactor σ s * (r * rarefactionStateV x₀ x (rescaledTime σ s))
        else if x < γ₃ s then dampingFactor σ s * U₂ else dampingFactor σ s * U₃)
    (hf : ∀ x : ℝ, x ≠ γ₀ t → x ≠ γ₁ t → x ≠ γ₂ t → x ≠ γ₃ t →
      f x t = if x < γ₀ t then Φ₀
        else if x < γ₁ t then Φ₁
        else if x < γ₂ t then r * auxFluxV (rarefactionStateV x₀ x (rescaledTime σ t))
        else if x < γ₃ t then Φ₂ else Φ₃) :
    let V₁ := rarefactionStateV x₀ (γ₁ t) (rescaledTime σ t)
    let V₂ := rarefactionStateV x₀ (γ₂ t) (rescaledTime σ t)
    HasDerivAt (fun s ↦ ∫ x : ℝ, u x s * ψ (x, s))
      ((∫ x : ℝ, (u x t * partialT ψ x t + f x t * partialX ψ x t - σ t * u x t * ψ (x, t))) +
        ((Φ₁ - dampingFactor σ t * U₁ * γ₀') - (Φ₀ - dampingFactor σ t * U₀ * γ₀')) *
          ψ (γ₀ t, t) +
        ((r * auxFluxV V₁ - dampingFactor σ t * (r * V₁) * γ₁') -
          (Φ₁ - dampingFactor σ t * U₁ * γ₁')) * ψ (γ₁ t, t) +
        ((Φ₂ - dampingFactor σ t * U₂ * γ₂') -
          (r * auxFluxV V₂ - dampingFactor σ t * (r * V₂) * γ₂')) * ψ (γ₂ t, t) +
        ((Φ₃ - dampingFactor σ t * U₃ * γ₃') - (Φ₂ - dampingFactor σ t * U₂ * γ₃')) *
          ψ (γ₃ t, t)) t := by
  intro V₁ V₂
  have hS : ∀ᶠ s in 𝓝 t, (∫ x : ℝ, u x s * ψ (x, s)) =
      (∫ x in Set.Iic (γ₀ s), (dampingFactor σ s * U₀) * ψ (x, s)) +
      (∫ x in Set.Ioc (γ₀ s) (γ₁ s), (dampingFactor σ s * U₁) * ψ (x, s)) +
      (∫ x in Set.Ioc (γ₁ s) (γ₂ s),
        (dampingFactor σ s * (r * rarefactionStateV x₀ x (rescaledTime σ s))) * ψ (x, s)) +
      (∫ x in Set.Ioc (γ₂ s) (γ₃ s), (dampingFactor σ s * U₂) * ψ (x, s)) +
      ∫ x in Set.Ioi (γ₃ s), (dampingFactor σ s * U₃) * ψ (x, s) := by
    filter_upwards [hord, hu] with s hs hus
    rw [integral_split_four hs.1 hs.2.1 hs.2.2 (hu_int s)]
    refine congrArg₂ (· + ·)
      (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_) ?_ <;>
      refine setIntegral_congr_off_finite (by measurability) {γ₀ s, γ₁ s, γ₂ s, γ₃ s}
        fun x hx ↦ ?_ <;>
      simp only [Set.mem_sdiff, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
        mem_singleton_iff, not_or] at hx <;>
      rw [hus x hx.2.1 hx.2.2.1 hx.2.2.2.1 hx.2.2.2.2]
    · simp only [lt_of_le_of_ne hx.1 hx.2.1, ↓reduceIte]
    · simp only [not_lt.mpr hx.1.1.le, lt_of_le_of_ne hx.1.2 hx.2.2.1, ↓reduceIte]
    · simp only [not_lt.mpr (hs.1.trans hx.1.1.le), not_lt.mpr hx.1.1.le,
        lt_of_le_of_ne hx.1.2 hx.2.2.2.1, ↓reduceIte]
    · simp only [not_lt.mpr ((hs.1.trans hs.2.1).trans hx.1.1.le),
        not_lt.mpr (hs.2.1.trans hx.1.1.le), not_lt.mpr hx.1.1.le,
        lt_of_le_of_ne hx.1.2 hx.2.2.2.2, ↓reduceIte]
    · simp only [not_lt.mpr (((hs.1.trans hs.2.1).trans hs.2.2).trans hx.1.le),
        not_lt.mpr ((hs.2.1.trans hs.2.2).trans hx.1.le), not_lt.mpr (hs.2.2.trans hx.1.le),
        not_lt.mpr hx.1.le, ↓reduceIte]
  have hut := hu.self_of_nhds; have hord_t := hord.self_of_nhds
  have hg : (∫ x : ℝ, (u x t * partialT ψ x t + f x t * partialX ψ x t -
      σ t * u x t * ψ (x, t))) =
      (∫ x in Set.Iic (γ₀ t), ((dampingFactor σ t * U₀) * partialT ψ x t + Φ₀ * partialX ψ x t -
        σ t * (dampingFactor σ t * U₀) * ψ (x, t))) +
      (∫ x in Set.Ioc (γ₀ t) (γ₁ t), ((dampingFactor σ t * U₁) * partialT ψ x t +
        Φ₁ * partialX ψ x t - σ t * (dampingFactor σ t * U₁) * ψ (x, t))) +
      (∫ x in Set.Ioc (γ₁ t) (γ₂ t),
        ((dampingFactor σ t * (r * rarefactionStateV x₀ x (rescaledTime σ t))) * partialT ψ x t +
          (r * auxFluxV (rarefactionStateV x₀ x (rescaledTime σ t))) * partialX ψ x t -
          σ t * (dampingFactor σ t * (r * rarefactionStateV x₀ x (rescaledTime σ t))) *
            ψ (x, t))) +
      (∫ x in Set.Ioc (γ₂ t) (γ₃ t), ((dampingFactor σ t * U₂) * partialT ψ x t +
        Φ₂ * partialX ψ x t - σ t * (dampingFactor σ t * U₂) * ψ (x, t))) +
      ∫ x in Set.Ioi (γ₃ t), ((dampingFactor σ t * U₃) * partialT ψ x t + Φ₃ * partialX ψ x t -
        σ t * (dampingFactor σ t * U₃) * ψ (x, t)) := by
    rw [integral_split_four hord_t.1 hord_t.2.1 hord_t.2.2 hg_int]
    refine congrArg₂ (· + ·)
      (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_) ?_ <;>
      refine setIntegral_congr_off_finite (by measurability) {γ₀ t, γ₁ t, γ₂ t, γ₃ t}
        fun x hx ↦ ?_ <;>
      simp only [Set.mem_sdiff, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
        mem_singleton_iff, not_or] at hx <;>
      rw [hut x hx.2.1 hx.2.2.1 hx.2.2.2.1 hx.2.2.2.2, hf x hx.2.1 hx.2.2.1 hx.2.2.2.1 hx.2.2.2.2]
    · simp only [lt_of_le_of_ne hx.1 hx.2.1, ↓reduceIte]
    · simp only [not_lt.mpr hx.1.1.le, lt_of_le_of_ne hx.1.2 hx.2.2.1, ↓reduceIte]
    · simp only [not_lt.mpr (hord_t.1.trans hx.1.1.le), not_lt.mpr hx.1.1.le,
        lt_of_le_of_ne hx.1.2 hx.2.2.2.1, ↓reduceIte]
    · simp only [not_lt.mpr ((hord_t.1.trans hord_t.2.1).trans hx.1.1.le),
        not_lt.mpr (hord_t.2.1.trans hx.1.1.le), not_lt.mpr hx.1.1.le,
        lt_of_le_of_ne hx.1.2 hx.2.2.2.2, ↓reduceIte]
    · simp only [not_lt.mpr (((hord_t.1.trans hord_t.2.1).trans hord_t.2.2).trans hx.1.le),
        not_lt.mpr ((hord_t.2.1.trans hord_t.2.2).trans hx.1.le),
        not_lt.mpr (hord_t.2.2.trans hx.1.le), not_lt.mpr hx.1.le, ↓reduceIte]
  rw [hg]
  exact (((((hasDerivAt_leftRay_const hσ hψ hsupp hγ₀ (U₀ := U₀) (Φ₀ := Φ₀)).add
    (hasDerivAt_midSector_const hσ hψ hsupp hγ₀ hγ₁ (U₀ := U₁) (Φ₀ := Φ₁)
      (hord.mono fun _ h ↦ h.1))).add
    (hasDerivAt_midSector_rarefaction hσ hψ (x₀ := x₀) (r := r) ht hx₀ hγ₁ hγ₂
      (hord.mono fun _ h ↦ h.2.1))).add
    (hasDerivAt_midSector_const hσ hψ hsupp hγ₂ hγ₃ (U₀ := U₂) (Φ₀ := Φ₂)
      (hord.mono fun _ h ↦ h.2.2))).add
    (hasDerivAt_rightRay_const hσ hψ hsupp hγ₃ (U₀ := U₃) (Φ₀ := Φ₃))).congr_of_eventuallyEq hS
    |>.congr_deriv (by dsimp only [V₁, V₂]; ring)

private lemma continuousOn_slice_case7SolV {σ : ℝ → ℝ} (hσ : Continuous σ)
    {vMid vPlus ε : ℝ} (hvPlus : 0 ≤ vPlus) (hv : vPlus < vMid) (hε : 0 < ε)
    {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hsupp : HasCompactSupport ψ) :
    ContinuousOn (fun t : ℝ ↦ ∫ x : ℝ, case7SolV σ vMid vPlus ε x t * ψ (x, t))
      (Set.Ici 0) := by
  refine continuousOn_sliceIntegral_of_tendsto_off_finite
    (isLocallyBoundedOnHalfPlane_case7SolV hσ hvPlus hv ε) hψ.continuous hsupp fun t₀ _ ↦ ?_
  let τ : ℝ → ℝ := fun t ↦ max (rescaledTime σ t) 0
  have hτ_cont : Continuous τ := (continuous_rescaledTime hσ).max continuous_const
  have hh : ContinuousAt (dampingFactor σ) t₀ := (continuous_dampingFactor hσ).continuousAt
  refine ⟨{case7Curve0 vMid vPlus ε (τ t₀), case7Curve1 vMid vPlus ε (τ t₀),
    case7Curve2 vMid vPlus ε (τ t₀)}, fun x hxF ↦ ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxF
  rcases hxF with ⟨hne0, hne1, hne2⟩
  have hc0 := ((continuous_case7Curve0 hvPlus hv hε).comp hτ_cont).continuousAt (x := t₀)
  have hc1 := ((continuous_case7Curve1 hvPlus hv hε).comp hτ_cont).continuousAt (x := t₀)
  have hc2 := ((continuous_case7Curve2 hvPlus hv hε).comp hτ_cont).continuousAt (x := t₀)
  change Tendsto (fun t ↦ case7SolV σ vMid vPlus ε x t) _ _
  simp_rw [case7SolV_def]; simp only [hε, ↓reduceIte]
  exact tendsto_ite_lt_nhdsWithin hc0 hne0 (fun _ ↦ tendsto_const_nhds)
    (fun _ ↦ tendsto_ite_lt_nhdsWithin hc1 hne1
      (fun _ ↦ (hh.mul continuousAt_const).continuousWithinAt)
      (fun hx1 ↦ tendsto_ite_lt_nhdsWithin hc2 hne2
        (fun _ ↦ tendsto_rareBranch_shifted hσ 1 ε x t₀
          ((eps_le_case7Curve1 (le_max_right _ _)).trans_lt hx1))
        (fun _ ↦ (hh.mul continuousAt_const).continuousWithinAt)))

private lemma continuousOn_slice_case7SolWReg {σ : ℝ → ℝ} (hσ : Continuous σ)
    (wMinus : ℝ) {vMid : ℝ} (wMid : ℝ) {vPlus : ℝ} (wPlus : ℝ)
    {ε : ℝ} (hvPlus : 0 ≤ vPlus) (hv : vPlus < vMid) (hε : 0 < ε)
    {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hsupp : HasCompactSupport ψ) :
    ContinuousOn
      (fun t : ℝ ↦ ∫ x : ℝ, case7SolWReg σ wMinus vMid wMid vPlus wPlus ε x t * ψ (x, t))
      (Set.Ici 0) := by
  refine continuousOn_sliceIntegral_of_tendsto_off_finite
    (isLocallyBoundedOnHalfPlane_case7SolWReg hσ wMinus wMid wPlus hvPlus hv ε)
    hψ.continuous hsupp fun t₀ _ ↦ ?_
  let τ : ℝ → ℝ := fun t ↦ max (rescaledTime σ t) 0
  have hτ_cont : Continuous τ := (continuous_rescaledTime hσ).max continuous_const
  have hh : ContinuousAt (dampingFactor σ) t₀ := (continuous_dampingFactor hσ).continuousAt
  refine ⟨{case7Curve0 vMid vPlus ε (τ t₀), case7Curve1 vMid vPlus ε (τ t₀),
    case7Curve2 vMid vPlus ε (τ t₀), case7Curve3 vPlus ε (τ t₀)}, fun x hxF ↦ ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxF
  rcases hxF with ⟨hne0, hne1, hne2, hne3⟩
  have hc0 := ((continuous_case7Curve0 hvPlus hv hε).comp hτ_cont).continuousAt (x := t₀)
  have hc1 := ((continuous_case7Curve1 hvPlus hv hε).comp hτ_cont).continuousAt (x := t₀)
  have hc2 := ((continuous_case7Curve2 hvPlus hv hε).comp hτ_cont).continuousAt (x := t₀)
  have hc3 := ((continuous_case7Curve3 vPlus ε).comp hτ_cont).continuousAt (x := t₀)
  change Tendsto (fun t ↦ case7SolWReg σ wMinus vMid wMid vPlus wPlus ε x t) _ _
  simp_rw [case7SolWReg_def]; simp only [hε, ↓reduceIte]
  exact tendsto_ite_lt_nhdsWithin hc0 hne0
    (fun _ ↦ (hh.mul continuousAt_const).continuousWithinAt)
    (fun _ ↦ tendsto_ite_lt_nhdsWithin hc1 hne1
      (fun _ ↦ (hh.mul continuousAt_const).continuousWithinAt)
      (fun hx1 ↦ tendsto_ite_lt_nhdsWithin hc2 hne2
        (fun _ ↦ tendsto_rareBranch_shifted hσ (wMid / vMid) ε x t₀
          ((eps_le_case7Curve1 (le_max_right _ _)).trans_lt hx1))
        (fun _ ↦ tendsto_ite_lt_nhdsWithin hc3 hne3
          (fun _ ↦ (hh.mul continuousAt_const).continuousWithinAt)
          (fun _ ↦ (hh.mul continuousAt_const).continuousWithinAt))))

private lemma contactCurve2_neg_lt_charCurve1_preEntry {vMid ε τ : ℝ} (hvMid : 0 < vMid)
    (hτ : τ < contactEntryTau vMid ε) :
    contactCurve2 (-ε) vMid τ < charCurve1 ε vMid τ := by
  have h1m : 0 < 1 + vMid := by linarith
  rw [contactCurve2_def, charCurve1_def]; rw [contactEntryTau_def] at hτ
  have hle : τ * vMid < 2 * ε * (1 + vMid) ^ 2 := (lt_div_iff₀ hvMid).mp hτ
  have hsub : (ε + τ / (1 + vMid) ^ 2) - (-ε + τ / (1 + vMid)) =
      (2 * ε * (1 + vMid) ^ 2 - τ * vMid) / (1 + vMid) ^ 2 := by
    field_simp [h1m.ne']; ring
  linarith [div_pos (by linarith : 0 < 2 * ε * (1 + vMid) ^ 2 - τ * vMid) (sq_pos_of_pos h1m)]

private lemma eventually_penetration_case7 {σ : ℝ → ℝ} (hσ : Continuous σ)
    {vMid vPlus ε t : ℝ} (hvMid : 0 < vMid) (hε : 0 < ε)
    (ht_not : t ∉ ((if 0 < vPlus then invRescaledFinset σ (contactExitTau vMid vPlus ε)
      else ∅ : Finset ℝ) : Set ℝ))
    (hev1 : ∀ᶠ s in 𝓝 t, contactEntryTau vMid ε < rescaledTime σ s)
    (hv2_branch : ¬ (0 < vPlus ∧ contactExitTau vMid vPlus ε < rescaledTime σ t)) :
    ∀ᶠ s in 𝓝 t, ¬ (0 < vPlus ∧ contactExitTau vMid vPlus ε ≤ rescaledTime σ s) ∧
      2 * ε * vMid < rescaledTime σ s := by
  have hev_rad : ∀ᶠ s in 𝓝 t, 2 * ε * vMid < rescaledTime σ s :=
    hev1.mono fun _ hs1 ↦ (two_mul_eps_mul_lt_contactEntryTau hvMid hε).trans hs1
  by_cases hvp : 0 < vPlus
  · have hnot2 : t ∉ invRescaledFinset σ (contactExitTau vMid vPlus ε) := by
      simpa [hvp] using ht_not
    have hne2 := rescaledTime_ne_of_notMem_invRescaledFinset hσ hnot2
    have hlt2 : rescaledTime σ t < contactExitTau vMid vPlus ε :=
      lt_of_le_of_ne (not_lt.mp fun hgt2 ↦ hv2_branch ⟨hvp, hgt2⟩) hne2
    have hev_lt2 :=
      (continuous_rescaledTime hσ).continuousAt.preimage_mem_nhds (Iio_mem_nhds hlt2)
    filter_upwards [hev_lt2, hev_rad] with s hs2 hs_rad
    exact ⟨fun h ↦ (not_le_of_gt hs2) h.2, hs_rad⟩
  · filter_upwards [hev_rad] with s hs_rad
    exact ⟨fun h ↦ hvp h.1, hs_rad⟩

private lemma case7_v_cauchy_eq {σ : ℝ → ℝ} (hσ : Continuous σ) {vMid vPlus ε : ℝ}
    (hvPlus : 0 ≤ vPlus) (hv : vPlus < vMid) (hε : 0 < ε)
    {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hsupp : HasCompactSupport ψ) :
    (∫ t in Set.Ioi (0 : ℝ), ∫ x : ℝ, (case7SolV σ vMid vPlus ε x t * partialT ψ x t +
        langmuirFluxV (dampingFactor σ t) (case7SolV σ vMid vPlus ε x t) * partialX ψ x t -
        σ t * case7SolV σ vMid vPlus ε x t * ψ (x, t))) +
      ∫ x : ℝ, perturbedInitV 0 vMid vPlus ε x * ψ (x, 0) = 0 := by
  have hvMid : 0 < vMid := hvPlus.trans_lt hv
  have hv_bdd := isLocallyBoundedOnHalfPlane_case7SolV hσ hvPlus hv ε
  have hv_nn : ∀ x t : ℝ, 0 ≤ t → 0 ≤ case7SolV σ vMid vPlus ε x t :=
    fun x t _ ↦ case7SolV_nonneg σ hvPlus hv ε x t
  let E : Finset ℝ := invRescaledFinset σ (contactEntryTau vMid ε) ∪
    if 0 < vPlus then invRescaledFinset σ (contactExitTau vMid vPlus ε) else ∅
  refine cauchy_v_identity_of_hasDerivAt_off_finset hσ hv_bdd hv_nn
    (case7SolV_zero σ hvPlus hv hε) hψ hsupp
    (continuousOn_slice_case7SolV hσ hvPlus hv hε hψ hsupp) E fun t ht ↦ ?_
  rcases ht with ⟨ht_pos, ht_not⟩
  simp only [E, Finset.coe_union, mem_union, not_or] at ht_not
  have hτ_pos : 0 < rescaledTime σ t := (rescaledTime_pos_iff hσ).mpr ht_pos
  have hev_pos : ∀ᶠ s in 𝓝 t, 0 < s := Ioi_mem_nhds ht_pos
  have hh_ne := (dampingFactor_pos σ t).ne'
  have h1m : 1 + vMid ≠ 0 := by linarith
  have h1p : 1 + vPlus ≠ 0 := by linarith
  have hv_int := integrable_mul_psi_of_bound hv_bdd hψ hsupp (abs_case7SolV_le σ hvPlus hv ε)
  have hg_int : Integrable (fun x ↦ case7SolV σ vMid vPlus ε x t * partialT ψ x t +
      langmuirFluxV (dampingFactor σ t) (case7SolV σ vMid vPlus ε x t) * partialX ψ x t -
      σ t * case7SolV σ vMid vPlus ε x t * ψ (x, t)) := by
    simpa [langmuirFluxV_def, langmuirFluxW_def] using
      integrable_slice_bulkTest hσ hv_bdd hv_nn hv_bdd hψ hsupp ht_pos.le
  let fV : ℝ → ℝ → ℝ := fun x s ↦
    langmuirFluxV (dampingFactor σ s) (case7SolV σ vMid vPlus ε x s)
  have hne1 := rescaledTime_ne_of_notMem_invRescaledFinset hσ ht_not.1
  rcases eventually_rescaledTime_lt_or_gt hσ hne1 with ⟨hlt1, hev1⟩ | ⟨hgt1, hev1⟩
  · let γ₀ : ℝ → ℝ := fun s ↦ contactCurve2 (-ε) vMid (rescaledTime σ s)
    let γ₁ : ℝ → ℝ := fun s ↦ charCurve1 ε vMid (rescaledTime σ s)
    let γ₂ : ℝ → ℝ := fun s ↦ charCurve1 ε vPlus (rescaledTime σ s)
    have hx₀_lt : ε < γ₁ t := by
      dsimp only [γ₁]; rw [charCurve1_def]
      linarith [div_pos hτ_pos (sq_pos_of_pos (by linarith : 0 < 1 + vMid))]
    have hord : ∀ᶠ s in 𝓝 t, γ₀ s ≤ γ₁ s ∧ γ₁ s ≤ γ₂ s ∧ γ₂ s ≤ γ₂ s := by
      filter_upwards [hev_pos, hev1] with s hs hs1
      have hτs := (rescaledTime_pos_iff hσ).mpr hs
      have hm := case7Curves_mono hvPlus hv hε hτs.le
      rw [case7Curve0_preEntry hv hs1, case7Curve1_preEntry hvMid hv hs1,
        case7Curve2_preEntry hvPlus hv hε hτs.le hs1] at hm
      exact ⟨hm.1, hm.2.1, le_rfl⟩
    have hu : ∀ᶠ s in 𝓝 t, ∀ x : ℝ, x ≠ γ₀ s → x ≠ γ₁ s → x ≠ γ₂ s → x ≠ γ₂ s →
        case7SolV σ vMid vPlus ε x s =
          if x < γ₀ s then dampingFactor σ s * 0
          else if x < γ₁ s then dampingFactor σ s * vMid
          else if x < γ₂ s then
            dampingFactor σ s * (1 * rarefactionStateV ε x (rescaledTime σ s))
          else if x < γ₂ s then dampingFactor σ s * vPlus else dampingFactor σ s * vPlus := by
      filter_upwards [hev_pos, hev1] with s hs hs1 x _ _ _ _
      have hτs := (rescaledTime_pos_iff hσ).mpr hs
      rw [case7SolV_def, ite_eq_left_iff.mpr fun h ↦ (h hε).elim]
      simp only [max_eq_left hτs.le, case7Curve0_preEntry hv hs1,
        case7Curve1_preEntry hvMid hv hs1,
        case7Curve2_preEntry hvPlus hv hε hτs.le hs1, mul_zero, γ₀, γ₁, γ₂]
      split_ifs <;> rfl
    refine (hasDerivAt_slab_rareMid hσ (f := fV) hψ hsupp (x₀ := ε) (r := 1) ht_pos hx₀_lt
      hv_int hg_int (hasDerivAt_contactCurve2_rescaledTime hσ (-ε) vMid t)
      (hasDerivAt_charCurve1_rescaledTime hσ ε vMid t)
      (hasDerivAt_charCurve1_rescaledTime hσ ε vPlus t)
      (hasDerivAt_charCurve1_rescaledTime hσ ε vPlus t) hord hu
      (Φ₀ := 0) (Φ₁ := auxFluxV vMid) (Φ₂ := auxFluxV vPlus) (Φ₃ := auxFluxV vPlus)
      fun x hx0 hx1 hx2 _ ↦ ?_).congr_deriv ?_
    · dsimp only [fV]; rw [(hu.self_of_nhds) x hx0 hx1 hx2 hx2]; split_ifs
      · simp
      · exact langmuirFluxV_mul_eq hh_ne vMid
      · rw [one_mul, one_mul]; exact langmuirFluxV_mul_eq hh_ne _
      · exact langmuirFluxV_mul_eq hh_ne vPlus
    · dsimp only [fV, γ₀, γ₁, γ₂]
      rw [rarefactionStateV_charCurve1 ε hvMid.le hτ_pos,
        rarefactionStateV_charCurve1 ε hvPlus hτ_pos, add_assoc, add_assoc, add_assoc]
      nth_rw 2 [← add_zero (∫ x : ℝ, _)]; congrm (∫ x : ℝ, _) + ?_
      rw [auxFluxV_def vMid, auxFluxV_def vPlus, charSpeed2_def (dampingFactor σ t) vMid]
      field_simp [h1m, h1p, hh_ne]; ring
  · by_cases hv2_branch : 0 < vPlus ∧ contactExitTau vMid vPlus ε < rescaledTime σ t
    · have hev2 : ∀ᶠ s in 𝓝 t, contactExitTau vMid vPlus ε < rescaledTime σ s :=
        (continuous_rescaledTime hσ).continuousAt.preimage_mem_nhds (Ioi_mem_nhds hv2_branch.2)
      have hu : ∀ᶠ s in 𝓝 t, ∀ x : ℝ,
          x ≠ contactAfterExitX vMid vPlus ε (rescaledTime σ s) →
          case7SolV σ vMid vPlus ε x s =
            if x < contactAfterExitX vMid vPlus ε (rescaledTime σ s) then
              dampingFactor σ s * 0
            else dampingFactor σ s * vPlus := by
        filter_upwards [hev2] with s hs2 x _
        simpa using (case7Sol_postExit hσ 0 0 0 hv2_branch.1 hv hε hs2.le).1
      refine (hasDerivAt_slab_twoConst hσ (f := fV) hψ hsupp hv_int hg_int
        (hasDerivAt_contactAfterExitX_rescaledTime hσ vMid vPlus ε t) hu
        (Φ₀ := 0) (Φ₁ := auxFluxV vPlus) fun x hx ↦ ?_).congr_deriv ?_
      · dsimp only [fV]; simp only [(hu.self_of_nhds) x hx, mul_zero]; split_ifs
        · exact langmuirFluxV_zero_right _
        · exact langmuirFluxV_mul_eq hh_ne vPlus
      · dsimp only [fV]; nth_rw 2 [← add_zero (∫ x : ℝ, _)]; congrm (∫ x : ℝ, _) + ?_
        rw [auxFluxV_def, charSpeed2_def]; field_simp [h1p, hh_ne]; ring
    · have hev_pen := eventually_penetration_case7 hσ hvMid hε ht_not.2 hev1 hv2_branch
      let γ₀ : ℝ → ℝ := fun s ↦ contactPenetrationX vMid ε (rescaledTime σ s)
      let γ₁ : ℝ → ℝ := fun s ↦ charCurve1 ε vPlus (rescaledTime σ s)
      have hτ_rad : 2 * ε * vMid < rescaledTime σ t := (hev_pen.self_of_nhds).2
      have hx₀_lt : ε < γ₀ t := eps_lt_contactPenetrationX hvMid hε hτ_rad
      have hord : ∀ᶠ s in 𝓝 t, γ₀ s ≤ γ₁ s ∧ γ₁ s ≤ γ₁ s := by
        filter_upwards [hev_pos, hev1, hev_pen] with s hs hs1 hp
        have hm := case7Curves_mono hvPlus hv hε ((rescaledTime_pos_iff hσ).mpr hs).le
        rw [case7Curve0_penetration hv hs1.le hp.1,
          case7Curve1_penetration hvPlus hv hε hs1.le hp.1,
          case7Curve2_penetration hvPlus hv hε hs1.le hp.1] at hm
        exact ⟨hm.1.trans hm.2.1, le_rfl⟩
      have hu : ∀ᶠ s in 𝓝 t, ∀ x : ℝ, x ≠ γ₀ s → x ≠ γ₁ s → x ≠ γ₁ s →
          case7SolV σ vMid vPlus ε x s =
            if x < γ₀ s then dampingFactor σ s * 0
            else if x < γ₁ s then
              dampingFactor σ s * (1 * rarefactionStateV ε x (rescaledTime σ s))
            else if x < γ₁ s then dampingFactor σ s * vPlus else dampingFactor σ s * vPlus := by
        filter_upwards [hev_pos, hev1, hev_pen] with s hs hs1 hp x _ _ _
        have hτs := (rescaledTime_pos_iff hσ).mpr hs
        rw [case7SolV_def, ite_eq_left_iff.mpr fun h ↦ (h hε).elim]
        simp only [max_eq_left hτs.le, case7Curve0_penetration hv hs1.le hp.1,
          case7Curve1_penetration hvPlus hv hε hs1.le hp.1,
          case7Curve2_penetration hvPlus hv hε hs1.le hp.1, mul_zero, γ₀, γ₁]
        by_cases h0 : x < contactPenetrationX vMid ε (rescaledTime σ s)
        · simp [h0]
        · by_cases h1 : x < charCurve1 ε vPlus (rescaledTime σ s) <;> simp [h0, h1]
      refine (hasDerivAt_slab_rareLeft hσ (f := fV) hψ hsupp (x₀ := ε) (r := 1) ht_pos hx₀_lt
        hv_int hg_int (hasDerivAt_contactPenetrationX_rescaledTime hσ hvMid hε hτ_rad)
        (hasDerivAt_charCurve1_rescaledTime hσ ε vPlus t)
        (hasDerivAt_charCurve1_rescaledTime hσ ε vPlus t) hord hu
        (Φ₀ := 0) (Φ₁ := auxFluxV vPlus) (Φ₂ := auxFluxV vPlus)
        fun x hx0 hx1 _ ↦ ?_).congr_deriv ?_
      · dsimp only [fV]; rw [(hu.self_of_nhds) x hx0 hx1 hx1]; split_ifs
        · simp
        · rw [one_mul, one_mul]; exact langmuirFluxV_mul_eq hh_ne _
        · exact langmuirFluxV_mul_eq hh_ne vPlus
      · let Vr := rarefactionStateV ε (γ₀ t) (rescaledTime σ t)
        have hVr_pos : 0 < Vr := rarefactionStateV_contactPenetrationX_pos hvMid hε hτ_rad
        have h1Vr : 1 + Vr ≠ 0 := by linarith
        dsimp only [γ₀, Vr] at h1Vr; dsimp only [fV, γ₀, γ₁, Vr]
        rw [add_assoc, add_assoc]; nth_rw 2 [← add_zero (∫ x : ℝ, _)]
        congrm (∫ x : ℝ, _) + ?_
        rw [rarefactionStateV_charCurve1 ε hvPlus hτ_pos]; simp only [auxFluxV_def]
        field_simp [h1Vr, hh_ne]; ring

private lemma case7_w_cauchy_eq {σ : ℝ → ℝ} (hσ : Continuous σ) (wMinus : ℝ)
    {vMid : ℝ} (wMid : ℝ) {vPlus : ℝ} (wPlus : ℝ) {ε : ℝ}
    (hvPlus : 0 ≤ vPlus) (hv : vPlus < vMid) (hε : 0 < ε)
    {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hsupp : HasCompactSupport ψ) :
    ((case7SolWMeasure hσ wMinus wMid wPlus hvPlus hv ε).borelIntegral (fun p ↦
        partialT ψ p.1.1 p.1.2 +
          (1 / (dampingFactor σ p.1.2 + case7SolV σ vMid vPlus ε p.1.1 p.1.2)) *
            partialX ψ p.1.1 p.1.2 - σ p.1.2 * ψ p.1)) +
      ∫ x : ℝ, perturbedInitW wMinus wMid wPlus ε x * ψ (x, 0) = 0 := by
  rw [case7SolWMeasure_def]
  have hvMid : 0 < vMid := hvPlus.trans_lt hv
  have hv_bdd := isLocallyBoundedOnHalfPlane_case7SolV hσ hvPlus hv ε
  have hv_nn : ∀ x t : ℝ, 0 ≤ t → 0 ≤ case7SolV σ vMid vPlus ε x t :=
    fun x t _ ↦ case7SolV_nonneg σ hvPlus hv ε x t
  have hw_bdd := isLocallyBoundedOnHalfPlane_case7SolWReg hσ wMinus wMid wPlus hvPlus hv ε
  have hα_bdd := isLocallyBoundedCurveWeight_case7Delta hσ wMinus hvPlus hv ε
  let E : Finset ℝ := invRescaledFinset σ (contactEntryTau vMid ε) ∪
    if 0 < vPlus then invRescaledFinset σ (contactExitTau vMid vPlus ε) else ∅
  refine cauchy_w_identity_of_hasDerivAt_off_finset hσ hv_bdd hv_nn hw_bdd hα_bdd
    (continuous_case7DeltaCurve hσ hvPlus hv ε)
    (continuous_case7DeltaWeight hσ wMinus hvPlus hv ε)
    (case7SolWReg_zero σ wMinus wMid wPlus hvPlus hv hε)
    (case7DeltaWeight_zero σ wMinus hvPlus hv ε) hψ hsupp
    (continuousOn_slice_case7SolWReg hσ wMinus wMid wPlus hvPlus hv hε hψ hsupp) E
    fun t ht ↦ ?_
  rcases ht with ⟨ht_pos, ht_not⟩
  simp only [E, Finset.coe_union, mem_union, not_or] at ht_not
  have hτ_pos : 0 < rescaledTime σ t := (rescaledTime_pos_iff hσ).mpr ht_pos
  have hev_pos : ∀ᶠ s in 𝓝 t, 0 < s := Ioi_mem_nhds ht_pos
  have hh_ne := (dampingFactor_pos σ t).ne'
  have h1m : 1 + vMid ≠ 0 := by linarith
  have h1p : 1 + vPlus ≠ 0 := by linarith
  have hw_int := integrable_mul_psi_of_bound hw_bdd hψ hsupp
    (abs_case7SolWReg_le σ wMinus wMid wPlus hvPlus hv ε)
  have hg_int := integrable_slice_bulkTest hσ hv_bdd hv_nn hw_bdd hψ hsupp ht_pos.le
  let fW : ℝ → ℝ → ℝ := fun x s ↦ langmuirFluxW (dampingFactor σ s)
    (case7SolV σ vMid vPlus ε x s) (case7SolWReg σ wMinus vMid wMid vPlus wPlus ε x s)
  have hne1 := rescaledTime_ne_of_notMem_invRescaledFinset hσ ht_not.1
  rcases eventually_rescaledTime_lt_or_gt hσ hne1 with ⟨hlt1, hev1⟩ | ⟨hgt1, hev1⟩
  · let γ₀ : ℝ → ℝ := fun s ↦ contactCurve2 (-ε) vMid (rescaledTime σ s)
    let γ₁ : ℝ → ℝ := fun s ↦ charCurve1 ε vMid (rescaledTime σ s)
    let γ₂ : ℝ → ℝ := fun s ↦ charCurve1 ε vPlus (rescaledTime σ s)
    let γ₃ : ℝ → ℝ := fun s ↦ contactCurve2 ε vPlus (rescaledTime σ s)
    let W₁ := vPlus * wMid / vMid
    have hγδ_ev : case7DeltaCurve σ vMid vPlus ε =ᶠ[𝓝 t] γ₀ := by
      filter_upwards [hev_pos, hev1] with s hs hs1
      rw [case7DeltaCurve_def, ite_eq_left_iff.mpr fun h ↦ (h hε).elim,
        max_eq_left ((rescaledTime_pos_iff hσ).mpr hs).le, case7Curve0_preEntry hv hs1]
    have hd_γδ : HasDerivAt (case7DeltaCurve σ vMid vPlus ε)
        (charSpeed2 (dampingFactor σ t) vMid) t :=
      (hasDerivAt_contactCurve2_rescaledTime hσ (-ε) vMid t).congr_of_eventuallyEq hγδ_ev
    have hd_α : HasDerivAt (case7DeltaWeight σ wMinus vMid vPlus ε)
        (-σ t * case7DeltaWeight σ wMinus vMid vPlus ε t + wMinus * vMid / (1 + vMid)) t := by
      let c := wMinus * vMid / (1 + vMid)
      have heq : case7DeltaWeight σ wMinus vMid vPlus ε =ᶠ[𝓝 t]
          fun s ↦ dampingFactor σ s * c * rescaledTime σ s := by
        filter_upwards [hev_pos, hev1] with s hs hs1
        simp [case7DeltaWeight_def, hε, hs.le, max_eq_left ((rescaledTime_pos_iff hσ).mpr hs).le,
          hs1, c]
      rw [heq.self_of_nhds]
      refine (((((hasDerivAt_dampingFactor hσ t).mul_const c).mul
        (hasDerivAt_rescaledTime hσ t)).congr_of_eventuallyEq heq)).congr_deriv ?_
      dsimp only [c]; field_simp [hh_ne, h1m]
    have hγδ_t : case7DeltaCurve σ vMid vPlus ε t = γ₀ t := hγδ_ev.self_of_nhds
    have hv_on_δ : case7SolV σ vMid vPlus ε (case7DeltaCurve σ vMid vPlus ε t) t =
        dampingFactor σ t * vMid := by
      rw [hγδ_t, case7SolV_def, ite_eq_left_iff.mpr fun h ↦ (h hε).elim]
      dsimp only [γ₀]
      simp [max_eq_left hτ_pos.le, case7Curve0_preEntry hv hlt1,
        case7Curve1_preEntry hvMid hv hlt1, contactCurve2_neg_lt_charCurve1_preEntry hvMid hlt1]
    have hspeed_eq : charSpeed2 (dampingFactor σ t) vMid =
        1 / (dampingFactor σ t +
          case7SolV σ vMid vPlus ε (case7DeltaCurve σ vMid vPlus ε t) t) := by
      rw [hv_on_δ, charSpeed2_def]; field_simp [h1m, hh_ne]
    have hx₀_lt : ε < γ₁ t := by
      dsimp only [γ₁]; rw [charCurve1_def]
      linarith [div_pos hτ_pos (sq_pos_of_pos (by linarith : 0 < 1 + vMid))]
    have hord : ∀ᶠ s in 𝓝 t, γ₀ s ≤ γ₁ s ∧ γ₁ s ≤ γ₂ s ∧ γ₂ s ≤ γ₃ s := by
      filter_upwards [hev_pos, hev1] with s hs hs1
      have hτs := (rescaledTime_pos_iff hσ).mpr hs
      have hm := case7Curves_mono hvPlus hv hε hτs.le
      rwa [case7Curve0_preEntry hv hs1, case7Curve1_preEntry hvMid hv hs1,
        case7Curve2_preEntry hvPlus hv hε hτs.le hs1, case7Curve3_def] at hm
    have hu : ∀ᶠ s in 𝓝 t, ∀ x : ℝ, x ≠ γ₀ s → x ≠ γ₁ s → x ≠ γ₂ s → x ≠ γ₃ s →
        case7SolWReg σ wMinus vMid wMid vPlus wPlus ε x s =
          if x < γ₀ s then dampingFactor σ s * wMinus
          else if x < γ₁ s then dampingFactor σ s * wMid
          else if x < γ₂ s then
            dampingFactor σ s * ((wMid / vMid) * rarefactionStateV ε x (rescaledTime σ s))
          else if x < γ₃ s then dampingFactor σ s * W₁ else dampingFactor σ s * wPlus := by
      filter_upwards [hev_pos, hev1] with s hs hs1 x _ _ _ _
      have hτs := (rescaledTime_pos_iff hσ).mpr hs
      rw [case7SolWReg_def, ite_eq_left_iff.mpr fun h ↦ (h hε).elim]
      simp only [max_eq_left hτs.le, case7Curve0_preEntry hv hs1,
        case7Curve1_preEntry hvMid hv hs1,
        case7Curve2_preEntry hvPlus hv hε hτs.le hs1, case7Curve3_def, γ₀, γ₁, γ₂, γ₃, W₁]
    have hd_bulk := hasDerivAt_slab_rareMid hσ (f := fW) hψ hsupp (x₀ := ε)
      (r := wMid / vMid) ht_pos hx₀_lt hw_int hg_int
      (hasDerivAt_contactCurve2_rescaledTime hσ (-ε) vMid t)
      (hasDerivAt_charCurve1_rescaledTime hσ ε vMid t)
      (hasDerivAt_charCurve1_rescaledTime hσ ε vPlus t)
      (hasDerivAt_contactCurve2_rescaledTime hσ ε vPlus t) hord hu
      (Φ₀ := auxFluxW 0 wMinus) (Φ₁ := auxFluxW vMid wMid) (Φ₂ := auxFluxW vPlus W₁)
      (Φ₃ := auxFluxW vPlus wPlus) fun x hx0 hx1 hx2 hx3 ↦ by
        dsimp only [fW]; rw [(hu.self_of_nhds) x hx0 hx1 hx2 hx3]
        dsimp only [γ₀, γ₁, γ₂, γ₃, W₁]
        rw [case7SolV_def, ite_eq_left_iff.mpr fun h ↦ (h hε).elim]
        simp only [max_eq_left hτ_pos.le, case7Curve0_preEntry hv hlt1,
          case7Curve1_preEntry hvMid hv hlt1, case7Curve2_preEntry hvPlus hv hε hτ_pos.le hlt1]
        by_cases h0 : x < contactCurve2 (-ε) vMid (rescaledTime σ t)
        · simp only [h0, ↓reduceIte]
          simpa [mul_zero] using langmuirFluxW_mul_eq hh_ne 0 wMinus
        · by_cases h1 : x < charCurve1 ε vMid (rescaledTime σ t)
          · simp only [h0, h1, ↓reduceIte]; exact langmuirFluxW_mul_eq hh_ne vMid wMid
          · by_cases h2 : x < charCurve1 ε vPlus (rescaledTime σ t)
            · simp only [h0, h1, h2, ↓reduceIte, one_mul]
              rw [langmuirFluxW_mul_eq hh_ne, auxFluxW_def, auxFluxV_def]; ring
            · by_cases h3 : x < contactCurve2 ε vPlus (rescaledTime σ t) <;>
                simp only [h0, h1, h2, h3, ↓reduceIte] <;> exact langmuirFluxW_mul_eq hh_ne vPlus _
    refine (hd_bulk.add (hasDerivAt_curveDirac_pairing σ hψ hd_γδ hd_α)).congr_deriv ?_
    dsimp only [fW, γ₀, γ₁, γ₂, γ₃, W₁]
    rw [rarefactionStateV_charCurve1 ε hvMid.le hτ_pos,
      rarefactionStateV_charCurve1 ε hvPlus hτ_pos, ← hspeed_eq, hγδ_t,
      add_assoc, add_assoc, add_assoc, add_assoc]
    congrm (∫ x : ℝ, _) + ?_
    simp only [auxFluxW_def, auxFluxV_def, charSpeed2_def]
    field_simp [hvMid.ne', h1m, h1p, hh_ne]; ring
  · by_cases hv2_branch : 0 < vPlus ∧ contactExitTau vMid vPlus ε < rescaledTime σ t
    · have hvp := hv2_branch.1
      have hev2 : ∀ᶠ s in 𝓝 t, contactExitTau vMid vPlus ε < rescaledTime σ s :=
        (continuous_rescaledTime hσ).continuousAt.preimage_mem_nhds (Ioi_mem_nhds hv2_branch.2)
      have hγδ_ev : case7DeltaCurve σ vMid vPlus ε =ᶠ[𝓝 t]
          fun s ↦ contactAfterExitX vMid vPlus ε (rescaledTime σ s) :=
        hev2.mono fun _ hs2 ↦
          (case7Sol_postExit hσ wMinus wMid wPlus (x := 0) hvp hv hε hs2.le).2.2.1
      have hd_γδ : HasDerivAt (case7DeltaCurve σ vMid vPlus ε)
          (charSpeed2 (dampingFactor σ t) vPlus) t :=
        (hasDerivAt_contactAfterExitX_rescaledTime hσ vMid vPlus ε t).congr_of_eventuallyEq
          hγδ_ev
      have hd_α : HasDerivAt (case7DeltaWeight σ wMinus vMid vPlus ε)
          (-σ t * case7DeltaWeight σ wMinus vMid vPlus ε t + wMinus * vPlus / (1 + vPlus)) t := by
        let c := wMinus * vPlus / (1 + vPlus)
        let C := 2 * ε * wMinus * (2 * vMid * ((1 + vPlus) / vPlus) - (1 + vMid))
        have heq : case7DeltaWeight σ wMinus vMid vPlus ε =ᶠ[𝓝 t] fun s ↦
            C * dampingFactor σ s +
              dampingFactor σ s * c * (rescaledTime σ s - contactExitTau vMid vPlus ε) :=
          hev2.mono fun _ hs2 ↦
            (case7Sol_postExit hσ wMinus wMid wPlus (x := 0) hvp hv hε hs2.le).2.2.2
        have h1 := ((hasDerivAt_dampingFactor hσ t).const_mul C).add
          (((hasDerivAt_dampingFactor hσ t).mul_const c).mul
            ((hasDerivAt_rescaledTime hσ t).sub_const (contactExitTau vMid vPlus ε)))
        rw [heq.self_of_nhds]; refine (h1.congr_of_eventuallyEq heq).congr_deriv ?_
        dsimp only [C, c]; field_simp [hh_ne]; ring
      have hγδ_t : case7DeltaCurve σ vMid vPlus ε t =
          contactAfterExitX vMid vPlus ε (rescaledTime σ t) := hγδ_ev.self_of_nhds
      have hv_on_δ : case7SolV σ vMid vPlus ε (case7DeltaCurve σ vMid vPlus ε t) t =
          dampingFactor σ t * vPlus := by
        rw [hγδ_t, (case7Sol_postExit hσ wMinus wMid wPlus hvp hv hε hv2_branch.2.le).1,
          ite_eq_right_iff.mpr fun h ↦ (lt_irrefl _ h).elim]
      have hspeed_eq : charSpeed2 (dampingFactor σ t) vPlus =
          1 / (dampingFactor σ t +
            case7SolV σ vMid vPlus ε (case7DeltaCurve σ vMid vPlus ε t) t) := by
        rw [hv_on_δ, charSpeed2_def]; field_simp [h1p, hh_ne]
      let W₁ := vPlus * wMid / vMid
      have hord : ∀ᶠ s in 𝓝 t, contactAfterExitX vMid vPlus ε (rescaledTime σ s) ≤
          contactCurve2 ε vPlus (rescaledTime σ s) := Eventually.of_forall fun s ↦ by
        have hsep := contactCurve2_sub_contactAfterExitX (vMid := vMid) hvp ε (rescaledTime σ s)
        linarith [div_pos (by positivity : 0 < 2 * ε * vMid) hvp]
      have hu : ∀ᶠ s in 𝓝 t, ∀ x : ℝ,
          x ≠ contactAfterExitX vMid vPlus ε (rescaledTime σ s) →
          x ≠ contactCurve2 ε vPlus (rescaledTime σ s) →
          case7SolWReg σ wMinus vMid wMid vPlus wPlus ε x s =
            if x < contactAfterExitX vMid vPlus ε (rescaledTime σ s) then
              dampingFactor σ s * wMinus
            else if x < contactCurve2 ε vPlus (rescaledTime σ s) then dampingFactor σ s * W₁
            else dampingFactor σ s * wPlus :=
        hev2.mono fun _ hs2 x _ _ ↦
          (case7Sol_postExit hσ wMinus wMid wPlus hvp hv hε hs2.le).2.1
      have hd_bulk := hasDerivAt_slab_threeConst hσ (f := fW) hψ hsupp hw_int hg_int
        (hasDerivAt_contactAfterExitX_rescaledTime hσ vMid vPlus ε t)
        (hasDerivAt_contactCurve2_rescaledTime hσ ε vPlus t) hord hu
        (Φ₀ := auxFluxW 0 wMinus) (Φ₁ := auxFluxW vPlus W₁) (Φ₂ := auxFluxW vPlus wPlus)
        fun x hx1 hx2 ↦ by
          dsimp only [fW]; rw [(hu.self_of_nhds) x hx1 hx2,
            (case7Sol_postExit hσ wMinus wMid wPlus hvp hv hε hv2_branch.2.le).1]
          by_cases h1 : x < contactAfterExitX vMid vPlus ε (rescaledTime σ t)
          · simp only [h1, ↓reduceIte]
            simpa only [mul_zero] using langmuirFluxW_mul_eq hh_ne 0 wMinus
          · by_cases h2 : x < contactCurve2 ε vPlus (rescaledTime σ t) <;>
              simp only [h1, h2, ↓reduceIte] <;> exact langmuirFluxW_mul_eq hh_ne vPlus _
      refine (hd_bulk.add (hasDerivAt_curveDirac_pairing σ hψ hd_γδ hd_α)).congr_deriv ?_
      dsimp only [fW, W₁]; rw [← hspeed_eq, hγδ_t, add_assoc, add_assoc]
      congrm (∫ x : ℝ, _) + ?_
      simp only [auxFluxW_def, charSpeed2_def]; field_simp [h1p, hh_ne]; ring
    · have hev_pen := eventually_penetration_case7 hσ hvMid hε ht_not.2 hev1 hv2_branch
      let γ₀ : ℝ → ℝ := fun s ↦ contactPenetrationX vMid ε (rescaledTime σ s)
      let γ₁ : ℝ → ℝ := fun s ↦ charCurve1 ε vPlus (rescaledTime σ s)
      let γ₂ : ℝ → ℝ := fun s ↦ contactCurve2 ε vPlus (rescaledTime σ s)
      let W₁ := vPlus * wMid / vMid
      let Vr := rarefactionStateV ε (γ₀ t) (rescaledTime σ t)
      have hτ_rad : 2 * ε * vMid < rescaledTime σ t := (hev_pen.self_of_nhds).2
      have hVr_pos : 0 < Vr := rarefactionStateV_contactPenetrationX_pos hvMid hε hτ_rad
      have h1Vr : 1 + Vr ≠ 0 := by linarith
      have hγδ_ev : case7DeltaCurve σ vMid vPlus ε =ᶠ[𝓝 t] γ₀ := by
        filter_upwards [hev_pos, hev1, hev_pen] with s hs hs1 hp
        have hmax := max_eq_left ((rescaledTime_pos_iff hσ).mpr hs).le
        rw [case7DeltaCurve_def, ite_eq_left_iff.mpr fun h ↦ (h hε).elim, hmax,
          case7Curve0_penetration hv hs1.le hp.1]
      have hd_γδ : HasDerivAt (case7DeltaCurve σ vMid vPlus ε)
          (1 / ((1 + Vr) * dampingFactor σ t)) t :=
        (hasDerivAt_contactPenetrationX_rescaledTime hσ hvMid hε hτ_rad).congr_of_eventuallyEq
          hγδ_ev
      have hγδ_t : case7DeltaCurve σ vMid vPlus ε t = γ₀ t := hγδ_ev.self_of_nhds
      have hv_on_δ : case7SolV σ vMid vPlus ε (case7DeltaCurve σ vMid vPlus ε t) t =
          dampingFactor σ t * Vr := by
        have hlt01 : γ₀ t < γ₁ t := by
          rcases hvPlus.eq_or_lt with rfl | hvp
          · dsimp only [γ₀, γ₁]; rw [charCurve1_zero_state]
            exact contactPenetrationX_lt_contactCurve2_zero hvMid hε hτ_rad
          · exact contactPenetrationX_lt_charCurve1_front hvMid hvp hε hτ_rad
              (by by_contra hge; exact (hev_pen.self_of_nhds).1 ⟨hvp, not_lt.mp hge⟩)
        rw [hγδ_t, case7SolV_def, ite_eq_left_iff.mpr fun h ↦ (h hε).elim]
        simp only [max_eq_left hτ_pos.le,
          case7Curve0_penetration hv hgt1.le (hev_pen.self_of_nhds).1,
          case7Curve1_penetration hvPlus hv hε hgt1.le (hev_pen.self_of_nhds).1,
          case7Curve2_penetration hvPlus hv hε hgt1.le (hev_pen.self_of_nhds).1]
        change (if γ₀ t < γ₀ t then 0 else if γ₀ t < γ₀ t then _
          else if γ₀ t < γ₁ t then _ else _) = _
        simp [hlt01, Vr]
      have hspeed_eq : 1 / ((1 + Vr) * dampingFactor σ t) =
          1 / (dampingFactor σ t +
            case7SolV σ vMid vPlus ε (case7DeltaCurve σ vMid vPlus ε t) t) := by
        rw [hv_on_δ]; field_simp [h1Vr, hh_ne]
      have hd_α : HasDerivAt (case7DeltaWeight σ wMinus vMid vPlus ε)
          (-σ t * case7DeltaWeight σ wMinus vMid vPlus ε t +
            wMinus * Real.sqrt (2 * ε * vMid / rescaledTime σ t)) t := by
        let c₁ := 2 * wMinus * Real.sqrt (2 * ε * vMid)
        let c₂ := 2 * ε * wMinus * (1 + vMid)
        have heq : case7DeltaWeight σ wMinus vMid vPlus ε =ᶠ[𝓝 t] fun s ↦
            c₁ * dampingFactor σ s * Real.sqrt (rescaledTime σ s) - c₂ * dampingFactor σ s := by
          filter_upwards [hev_pos, hev1, hev_pen] with s hs hs1 hp
          have hmax := max_eq_left ((rescaledTime_pos_iff hσ).mpr hs).le
          simp [case7DeltaWeight_def, hε, hs.le, hmax, not_lt.mpr hs1.le, hp.1, c₁, c₂]
        have hd_sq : HasDerivAt (fun s ↦ Real.sqrt (rescaledTime σ s))
            ((1 / dampingFactor σ t) / (2 * Real.sqrt (rescaledTime σ t))) t :=
          ((Real.hasDerivAt_sqrt hτ_pos.ne').comp t (hasDerivAt_rescaledTime hσ t)).congr_deriv
            (by rw [inv_eq_one_div]; ring)
        rw [heq.self_of_nhds]
        refine (((((hasDerivAt_dampingFactor hσ t).const_mul c₁).mul hd_sq).sub
          ((hasDerivAt_dampingFactor hσ t).const_mul c₂)).congr_of_eventuallyEq heq).congr_deriv ?_
        rw [Real.sqrt_div (by positivity : 0 ≤ 2 * ε * vMid)]; dsimp only [c₁, c₂]
        field_simp [hh_ne, (Real.sqrt_pos.mpr hτ_pos).ne']; ring
      have hx₀_lt : ε < γ₀ t := eps_lt_contactPenetrationX hvMid hε hτ_rad
      have hord : ∀ᶠ s in 𝓝 t, γ₀ s ≤ γ₁ s ∧ γ₁ s ≤ γ₂ s := by
        filter_upwards [hev_pos, hev1, hev_pen] with s hs hs1 hp
        have hm := case7Curves_mono hvPlus hv hε ((rescaledTime_pos_iff hσ).mpr hs).le
        rw [case7Curve0_penetration hv hs1.le hp.1,
          case7Curve1_penetration hvPlus hv hε hs1.le hp.1,
          case7Curve2_penetration hvPlus hv hε hs1.le hp.1, case7Curve3_def] at hm
        exact ⟨hm.1.trans hm.2.1, hm.2.2⟩
      have hu : ∀ᶠ s in 𝓝 t, ∀ x : ℝ, x ≠ γ₀ s → x ≠ γ₁ s → x ≠ γ₂ s →
          case7SolWReg σ wMinus vMid wMid vPlus wPlus ε x s =
            if x < γ₀ s then dampingFactor σ s * wMinus
            else if x < γ₁ s then
              dampingFactor σ s * ((wMid / vMid) * rarefactionStateV ε x (rescaledTime σ s))
            else if x < γ₂ s then dampingFactor σ s * W₁ else dampingFactor σ s * wPlus := by
        filter_upwards [hev_pos, hev1, hev_pen] with s hs hs1 hp x _ _ _
        have hτs := (rescaledTime_pos_iff hσ).mpr hs
        rw [case7SolWReg_def, ite_eq_left_iff.mpr fun h ↦ (h hε).elim]
        simp only [max_eq_left hτs.le, case7Curve0_penetration hv hs1.le hp.1,
          case7Curve1_penetration hvPlus hv hε hs1.le hp.1,
          case7Curve2_penetration hvPlus hv hε hs1.le hp.1, case7Curve3_def, γ₀, γ₁, γ₂, W₁]
        by_cases h0 : x < contactPenetrationX vMid ε (rescaledTime σ s)
        · simp [h0]
        · by_cases h1 : x < charCurve1 ε vPlus (rescaledTime σ s) <;> simp [h0, h1]
      have hd_bulk := hasDerivAt_slab_rareLeft hσ (f := fW) hψ hsupp (x₀ := ε)
        (r := wMid / vMid) ht_pos hx₀_lt hw_int hg_int
        (hasDerivAt_contactPenetrationX_rescaledTime hσ hvMid hε hτ_rad)
        (hasDerivAt_charCurve1_rescaledTime hσ ε vPlus t)
        (hasDerivAt_contactCurve2_rescaledTime hσ ε vPlus t) hord hu
        (Φ₀ := auxFluxW 0 wMinus) (Φ₁ := auxFluxW vPlus W₁) (Φ₂ := auxFluxW vPlus wPlus)
        fun x hx0 hx1 hx2 ↦ by
          dsimp only [fW]; rw [(hu.self_of_nhds) x hx0 hx1 hx2]
          dsimp only [γ₀, γ₁, γ₂, W₁]
          rw [case7SolV_def, ite_eq_left_iff.mpr fun h ↦ (h hε).elim]
          simp only [max_eq_left hτ_pos.le,
            case7Curve0_penetration hv hgt1.le (hev_pen.self_of_nhds).1,
            case7Curve1_penetration hvPlus hv hε hgt1.le (hev_pen.self_of_nhds).1,
            case7Curve2_penetration hvPlus hv hε hgt1.le (hev_pen.self_of_nhds).1]
          by_cases h0 : x < contactPenetrationX vMid ε (rescaledTime σ t)
          · simp only [h0, ↓reduceIte]
            simpa [mul_zero] using langmuirFluxW_mul_eq hh_ne 0 wMinus
          · by_cases h1 : x < charCurve1 ε vPlus (rescaledTime σ t)
            · simp only [h0, h1, ↓reduceIte, one_mul]
              rw [langmuirFluxW_mul_eq hh_ne, auxFluxW_def, auxFluxV_def]; ring
            · by_cases h2 : x < contactCurve2 ε vPlus (rescaledTime σ t) <;>
                simp only [h0, h1, h2, ↓reduceIte] <;> exact langmuirFluxW_mul_eq hh_ne vPlus _
      refine (hd_bulk.add (hasDerivAt_curveDirac_pairing σ hψ hd_γδ hd_α)).congr_deriv ?_
      obtain ⟨_, hdiff⟩ := case7_rh_factor_eq hvMid hε hτ_rad
      dsimp only [γ₀, Vr] at h1Vr; dsimp only [fW, γ₀, γ₁, γ₂, W₁, Vr]
      rw [← hspeed_eq, hγδ_t, add_assoc, add_assoc, add_assoc]
      congrm (∫ x : ℝ, _) + ?_
      rw [rarefactionStateV_charCurve1 ε hvPlus hτ_pos, ← hdiff]
      simp only [auxFluxW_def, auxFluxV_def, charSpeed2_def]
      field_simp [hvMid.ne', h1p, h1Vr, hh_ne]; ring

/-- Global Cauchy weak-solution verification in Regime D2 (`vMinus = 0`, `0 ≤ vPlus < vMid`,
`0 < ε`). -/
theorem isCauchyWeakSolution_case7Sol {σ : ℝ → ℝ} (hσ : Continuous σ)
    (wMinus : ℝ) {vMid : ℝ} (wMid : ℝ) {vPlus : ℝ} (wPlus : ℝ) {ε : ℝ}
    (hvPlus : 0 ≤ vPlus) (hv : vPlus < vMid) (hε : 0 < ε) :
    IsCauchyWeakSolution σ (perturbedInitV 0 vMid vPlus ε)
      (perturbedInitW wMinus wMid wPlus ε) (case7SolV σ vMid vPlus ε)
      (case7SolWMeasure hσ wMinus wMid wPlus hvPlus hv ε) :=
  isCauchyWeakSolution_of_cauchyIdentities hσ _ _
    (isLocallyBoundedOnHalfPlane_case7SolV hσ hvPlus hv ε)
    (fun x t _ ↦ case7SolV_nonneg σ hvPlus hv ε x t)
    (case7SolWMeasure hσ wMinus wMid wPlus hvPlus hv ε)
    fun _ hψ hsupp ↦ ⟨case7_v_cauchy_eq hσ hvPlus hv hε hψ hsupp,
      case7_w_cauchy_eq hσ wMinus wMid wPlus hvPlus hv hε hψ hsupp⟩

/-- Global distributional weak-solution verification in Regime D2 (`vMinus = 0`, `0 ≤ vPlus < vMid`,
`0 < ε`). -/
theorem isDistributionalWeakSolution_case7Sol {σ : ℝ → ℝ} (hσ : Continuous σ)
    (wMinus : ℝ) {vMid : ℝ} (wMid : ℝ) {vPlus : ℝ} (wPlus : ℝ) {ε : ℝ}
    (hvPlus : 0 ≤ vPlus) (hv : vPlus < vMid) (hε : 0 < ε) :
    IsDistributionalWeakSolution σ (case7SolV σ vMid vPlus ε)
      (case7SolWMeasure hσ wMinus wMid wPlus hvPlus hv ε) :=
  (isCauchyWeakSolution_case7Sol hσ wMinus wMid wPlus hvPlus hv hε).isDistributionalWeakSolution

/-! ### 5. Asymptotic `L¹_loc` and `M_loc` Stability as `ε → 0⁺` in Regime D2 -/

private lemma tendsto_case7Sol_pointwise {σ : ℝ → ℝ} (hσ : Continuous σ) (wMinus : ℝ)
    {vMid : ℝ} (wMid : ℝ) {vPlus : ℝ} (wPlus : ℝ) (hvPlus : 0 ≤ vPlus) (hv : vPlus < vMid)
    {x t : ℝ} (ht : 0 < t) (hne : x ≠ contactCurve2 0 vPlus (rescaledTime σ t)) :
    Tendsto (fun ε ↦ case7SolV σ vMid vPlus ε x t) (𝓝[>] 0)
        (𝓝 (riemannSolV σ 0 vPlus x t)) ∧
      Tendsto (fun ε ↦ case7SolWReg σ wMinus vMid wMid vPlus wPlus ε x t) (𝓝[>] 0)
        (𝓝 (riemannSolWReg σ 0 wMinus vPlus wPlus x t)) := by
  have hτ_pos : 0 < rescaledTime σ t := (rescaledTime_pos_iff hσ).mpr ht
  have hev_ε : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  have hv_r : riemannSolV σ 0 vPlus x t =
      if x < contactCurve2 0 vPlus (rescaledTime σ t) then 0 else dampingFactor σ t * vPlus := by
    by_cases hx : x < contactCurve2 0 vPlus (rescaledTime σ t)
    · simp [hx, riemannSolV_of_deltaShock_left σ hvPlus hx]
    · simp [hx, riemannSolV_of_deltaShock_right σ hvPlus (not_lt.mp hx)]
  have hw_r : riemannSolWReg σ 0 wMinus vPlus wPlus x t =
      if x < contactCurve2 0 vPlus (rescaledTime σ t) then dampingFactor σ t * wMinus
      else dampingFactor σ t * wPlus := by
    by_cases hx : x < contactCurve2 0 vPlus (rescaledTime σ t)
    · simp [hx, riemannSolWReg_of_deltaShock_left σ wMinus wPlus hvPlus hx]
    · simp [hx, riemannSolWReg_of_deltaShock_right σ wMinus wPlus hvPlus (not_lt.mp hx)]
  rcases hvPlus.eq_or_lt with rfl | hvp
  · have hc_pen_lim := tendsto_leftContactCurve_eps_zero le_rfl hv.le hτ_pos
    have hc2_lim : Tendsto (fun ε ↦ contactCurve2 ε 0 (rescaledTime σ t)) (𝓝[>] 0)
        (𝓝 (contactCurve2 0 0 (rescaledTime σ t))) := by
      simpa using tendsto_contactCurve2_eps_zero 1 0 (rescaledTime σ t)
    rw [hv_r, hw_r]
    rcases hne.lt_or_gt with hlt | hgt
    · simp only [hlt, ↓reduceIte]
      have hev_x : ∀ᶠ ε in 𝓝[>] (0 : ℝ), x < leftContactCurve vMid 0 ε (rescaledTime σ t) :=
        hc_pen_lim.eventually (Ioi_mem_nhds hlt)
      refine ⟨tendsto_const_nhds.congr' (EventuallyEq.symm <| by
          filter_upwards [hev_ε, hev_x] with ε hε hx0
          simp [case7SolV_def, hε, max_eq_left hτ_pos.le, case7Curve0_def, hx0]),
        tendsto_const_nhds.congr' (EventuallyEq.symm <| by
          filter_upwards [hev_ε, hev_x] with ε hε hx0
          simp [case7SolWReg_def, hε, max_eq_left hτ_pos.le, case7Curve0_def, hx0])⟩
    · simp only [not_lt.mpr hgt.le, ↓reduceIte, mul_zero]
      have hev_x : ∀ᶠ ε in 𝓝[>] (0 : ℝ), contactCurve2 ε 0 (rescaledTime σ t) < x :=
        hc2_lim.eventually (Iio_mem_nhds hgt)
      have hnot_all : ∀ ε, 0 < ε → contactCurve2 ε 0 (rescaledTime σ t) < x →
          ¬ x < case7Curve3 0 ε (rescaledTime σ t) ∧
          ¬ x < case7Curve2 vMid 0 ε (rescaledTime σ t) ∧
          ¬ x < case7Curve1 vMid 0 ε (rescaledTime σ t) ∧
          ¬ x < case7Curve0 vMid 0 ε (rescaledTime σ t) := fun ε hε hx3 ↦ by
        have hm := case7Curves_mono le_rfl hv hε hτ_pos.le
        have hc3 : case7Curve3 0 ε (rescaledTime σ t) = contactCurve2 ε 0 (rescaledTime σ t) :=
          case7Curve3_def _ _ _
        exact ⟨not_lt.mpr (hc3 ▸ hx3.le), not_lt.mpr ((hm.2.2.trans_eq hc3).trans hx3.le),
          not_lt.mpr (((hm.2.1.trans hm.2.2).trans_eq hc3).trans hx3.le),
          not_lt.mpr (((hm.1.trans (hm.2.1.trans hm.2.2)).trans_eq hc3).trans hx3.le)⟩
      refine ⟨tendsto_const_nhds.congr' (EventuallyEq.symm <| by
          filter_upwards [hev_ε, hev_x] with ε hε hx3
          obtain ⟨_, h2, h1, h0⟩ := hnot_all ε hε hx3
          simp [case7SolV_def, hε, max_eq_left hτ_pos.le, h0, h1, h2]),
        tendsto_const_nhds.congr' (EventuallyEq.symm <| by
          filter_upwards [hev_ε, hev_x] with ε hε hx3
          obtain ⟨h3, h2, h1, h0⟩ := hnot_all ε hε hx3
          simp [case7SolWReg_def, hε, max_eq_left hτ_pos.le, h0, h1, h2, h3])⟩
  · have hev_τ2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), contactExitTau vMid vPlus ε ≤ rescaledTime σ t :=
      ((tendsto_contactExitTau_eps_zero vMid vPlus).eventually (Iio_mem_nhds hτ_pos)).mono
        fun _ h ↦ h.le
    have hpost_lim : Tendsto (fun ε ↦ contactAfterExitX vMid vPlus ε (rescaledTime σ t))
        (𝓝[>] 0) (𝓝 (contactCurve2 0 vPlus (rescaledTime σ t))) := by
      have heq : (fun ε ↦ contactAfterExitX vMid vPlus ε (rescaledTime σ t)) =
          fun ε ↦ contactCurve2 ((1 - 2 * vMid / vPlus) * ε) vPlus (rescaledTime σ t) :=
        funext fun ε ↦ by rw [contactAfterExitX_eq_contactCurve2 hvp]; congr 1; ring
      rw [heq]; exact tendsto_contactCurve2_eps_zero (1 - 2 * vMid / vPlus) vPlus _
    have hc2p_lim : Tendsto (fun ε ↦ contactCurve2 ε vPlus (rescaledTime σ t)) (𝓝[>] 0)
        (𝓝 (contactCurve2 0 vPlus (rescaledTime σ t))) := by
      simpa using tendsto_contactCurve2_eps_zero 1 vPlus (rescaledTime σ t)
    have hlim := tendsto_ite_lt_eps hpost_lim hne
      (fun _ ↦ tendsto_const_nhds (x := dampingFactor σ t * wMinus))
      (fun _ ↦ tendsto_ite_lt_eps hc2p_lim hne
        (fun _ ↦ tendsto_const_nhds (x := dampingFactor σ t * (vPlus * wMid / vMid)))
        (fun _ ↦ tendsto_const_nhds (x := dampingFactor σ t * wPlus)))
    have heq_ite : (if x < contactCurve2 0 vPlus (rescaledTime σ t) then dampingFactor σ t * wMinus
          else if x < contactCurve2 0 vPlus (rescaledTime σ t) then
            dampingFactor σ t * (vPlus * wMid / vMid)
          else dampingFactor σ t * wPlus) =
        if x < contactCurve2 0 vPlus (rescaledTime σ t) then dampingFactor σ t * wMinus
        else dampingFactor σ t * wPlus := by
      by_cases h1 : x < contactCurve2 0 vPlus (rescaledTime σ t) <;> simp [h1]
    rw [heq_ite] at hlim; rw [hv_r, hw_r]
    exact ⟨(tendsto_ite_lt_eps hpost_lim hne (fun _ ↦ tendsto_const_nhds)
        (fun _ ↦ tendsto_const_nhds)).congr' (EventuallyEq.symm <| by
          filter_upwards [hev_ε, hev_τ2] with ε hε hs2
          exact (case7Sol_postExit hσ wMinus wMid wPlus hvp hv hε hs2).1),
      hlim.congr' (EventuallyEq.symm <| by
          filter_upwards [hev_ε, hev_τ2] with ε hε hs2
          exact (case7Sol_postExit hσ wMinus wMid wPlus hvp hv hε hs2).2.1)⟩

private lemma case7DeltaWeight_unif_bound {σ : ℝ → ℝ} (hσ : Continuous σ) (wMinus : ℝ)
    {vMid vPlus : ℝ} (hvPlus : 0 ≤ vPlus) (hv : vPlus < vMid) (T : ℝ) (_hT : 0 ≤ T) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Ioi 0 ∩ Icc 0 T,
      |case7DeltaWeight σ wMinus vMid vPlus ε t| ≤ M := by
  have hvMid : 0 < vMid := hvPlus.trans_lt hv
  obtain ⟨Ch, hCh⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    (continuous_dampingFactor hσ).continuousOn
  let Mh := max Ch 0; let τT := max (rescaledTime σ T) 0
  have hMh0 : 0 ≤ Mh := le_max_right Ch 0; have hτT0 : 0 ≤ τT := le_max_right _ _
  let B₁ := Mh * |wMinus * vMid / (1 + vMid)| * τT
  let B₂ := 2 * |wMinus| * |2 * vMid * ((1 + vPlus) / vPlus) - (1 + vMid)| * Mh +
    Mh * |wMinus * vPlus / (1 + vPlus)| * τT
  let B₃ := 2 * |wMinus| * Real.sqrt (2 * vMid) * Mh * Real.sqrt τT +
    2 * |wMinus| * (1 + vMid) * Mh
  have hB₁ : 0 ≤ B₁ := mul_nonneg (mul_nonneg hMh0 (abs_nonneg _)) hτT0
  have hB₂ : 0 ≤ B₂ :=
    add_nonneg (by positivity [hMh0]) (mul_nonneg (mul_nonneg hMh0 (abs_nonneg _)) hτT0)
  have hB₃ : 0 ≤ B₃ := add_nonneg
    (mul_nonneg (mul_nonneg (by positivity) hMh0) (Real.sqrt_nonneg _))
    (by positivity [hMh0, hvMid.le])
  refine ⟨B₁ + B₂ + B₃, add_nonneg (add_nonneg hB₁ hB₂) hB₃, fun ε hε t ht ↦ ?_⟩
  have hh_nn := dampingFactor_nonneg σ t
  have hh_le : dampingFactor σ t ≤ Mh :=
    ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hCh t ht.2)).trans (le_max_left Ch 0)
  have hτ_nn : 0 ≤ rescaledTime σ t := (rescaledTime_nonneg_iff hσ).mpr ht.1.le
  have hτ_le : rescaledTime σ t ≤ τT :=
    ((strictMono_rescaledTime hσ).monotone ht.2.2).trans (le_max_left _ _)
  have h_eps : ∀ c : ℝ, |ε * c * dampingFactor σ t| ≤ |c| * Mh := fun c ↦ by
    rw [abs_mul, abs_mul, abs_of_pos hε.1, abs_of_nonneg hh_nn]
    exact mul_le_mul ((mul_le_mul_of_nonneg_right hε.2 (abs_nonneg c)).trans_eq (one_mul _))
      hh_le hh_nn (abs_nonneg c)
  have h_τmul : ∀ c d : ℝ, 0 ≤ d → d ≤ τT → |dampingFactor σ t * c * d| ≤ Mh * |c| * τT :=
    fun c d hd0 hdT ↦ by
      rw [abs_mul, abs_mul, abs_of_nonneg hh_nn, abs_of_nonneg hd0]
      exact mul_le_mul (mul_le_mul_of_nonneg_right hh_le (abs_nonneg c)) hdT hd0
        (mul_nonneg hMh0 (abs_nonneg c))
  simp only [case7DeltaWeight_def, hε.1, ht.1.le, and_self, max_eq_left hτ_nn, ↓reduceIte]
  split_ifs with h1 h2
  · linarith [h_τmul (wMinus * vMid / (1 + vMid)) (rescaledTime σ t) hτ_nn hτ_le]
  · have hexit_nn : 0 ≤ contactExitTau vMid vPlus ε := by
      rw [contactExitTau_def]
      exact mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hε.1.le) hvMid.le) (sq_nonneg _)
    have hsub_nn : 0 ≤ rescaledTime σ t - contactExitTau vMid vPlus ε := sub_nonneg.mpr h2.2
    have hle1 : |2 * ε * wMinus * (2 * vMid * ((1 + vPlus) / vPlus) - (1 + vMid)) *
          dampingFactor σ t| ≤
        2 * |wMinus| * |2 * vMid * ((1 + vPlus) / vPlus) - (1 + vMid)| * Mh := by
      rw [show 2 * ε * wMinus * (2 * vMid * ((1 + vPlus) / vPlus) - (1 + vMid)) *
          dampingFactor σ t =
        ε * (2 * wMinus * (2 * vMid * ((1 + vPlus) / vPlus) - (1 + vMid))) *
          dampingFactor σ t by ring]
      refine (h_eps _).trans_eq ?_
      rw [abs_mul, abs_mul, abs_of_pos two_pos]
    have hle2 := h_τmul (wMinus * vPlus / (1 + vPlus))
      (rescaledTime σ t - contactExitTau vMid vPlus ε) hsub_nn (by linarith)
    linarith [(abs_add_le _ _).trans (add_le_add hle1 hle2)]
  · have hsq_ε : Real.sqrt (2 * ε * vMid) ≤ Real.sqrt (2 * vMid) :=
      Real.sqrt_le_sqrt (by nlinarith [hε.2])
    have hle1 : |2 * wMinus * Real.sqrt (2 * ε * vMid) * dampingFactor σ t *
          Real.sqrt (rescaledTime σ t)| ≤
        2 * |wMinus| * Real.sqrt (2 * vMid) * Mh * Real.sqrt τT := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos two_pos,
        abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg hh_nn, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hsq_ε (by positivity)) hh_le hh_nn
        (by positivity)) (Real.sqrt_le_sqrt hτ_le) (Real.sqrt_nonneg _) (by positivity)
    have hle2 : |2 * ε * wMinus * (1 + vMid) * dampingFactor σ t| ≤
        2 * |wMinus| * (1 + vMid) * Mh := by
      rw [show 2 * ε * wMinus * (1 + vMid) * dampingFactor σ t =
          ε * (2 * wMinus * (1 + vMid)) * dampingFactor σ t by ring]
      refine (h_eps _).trans_eq ?_
      rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos (by linarith : 0 < 1 + vMid)]
    linarith [(abs_sub _ _).trans (add_le_add hle1 hle2)]

/-- Asymptotic stability of the Regime D2 (`vMinus = 0`, `0 ≤ vPlus < vMid`) perturbed Riemann
solution as `ε → 0⁺`:
1. `case7SolV` converges to `riemannSolV` in `L¹([-R, R] × [0, T])` for every `R, T ≥ 0`;
2. `case7SolVMeasure` converges to `riemannSolVMeasure` in `M_loc(ClosedUpperHalfPlane)`;
3. `case7SolWMeasure` converges to `riemannSolWMeasure` in `M_loc(ClosedUpperHalfPlane)`. -/
theorem tendsto_case7Sol_as_eps_zero {σ : ℝ → ℝ} (hσ : Continuous σ)
    (wMinus : ℝ) {vMid : ℝ} (wMid : ℝ) {vPlus : ℝ} (wPlus : ℝ)
    (hvPlus : 0 ≤ vPlus) (hv : vPlus < vMid) :
    (∀ R T : ℝ, 0 ≤ R → 0 ≤ T →
      Tendsto (fun ε ↦ ∫ t in Icc 0 T, ∫ x in Icc (-R) R,
        |case7SolV σ vMid vPlus ε x t - riemannSolV σ 0 vPlus x t|) (𝓝[>] 0) (𝓝 0)) ∧
    Tendsto (fun ε ↦ case7SolVMeasure hσ hvPlus hv ε) (𝓝[>] 0)
      (𝓝 (riemannSolVMeasure hσ le_rfl hvPlus)) ∧
    Tendsto (fun ε ↦ case7SolWMeasure hσ wMinus wMid wPlus hvPlus hv ε) (𝓝[>] 0)
      (𝓝 (riemannSolWMeasure hσ 0 wMinus wPlus hvPlus)) := by
  have hvMid : 0 < vMid := hvPlus.trans_lt hv
  have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  let γLim : Fin 1 → ℝ → ℝ := fun _ t ↦ contactCurve2 0 vPlus (rescaledTime σ t)
  have hγ0_meas : Measurable (fun t ↦ contactCurve2 0 vPlus (rescaledTime σ t)) :=
    ((continuous_contactCurve2_tau 0 vPlus).comp (continuous_rescaledTime hσ)).measurable
  have hunif_v : ∀ R T : ℝ, 0 ≤ R → 0 ≤ T → ∃ M : ℝ, 0 ≤ M ∧
      ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ x ∈ Icc (-R) R, ∀ t ∈ Icc 0 T,
        |case7SolV σ vMid vPlus ε x t| ≤ M := fun R T _ hT ↦
    let ⟨M, hM0, hM⟩ := exists_bound_dampingFactor_mul_compact hσ hvMid.le R hT
    ⟨M, hM0, fun ε _ x hx t ht ↦ (abs_case7SolV_le σ hvPlus hv ε x t).trans (hM x hx t ht)⟩
  have hunif_w : ∀ R T : ℝ, 0 ≤ R → 0 ≤ T → ∃ M : ℝ, 0 ≤ M ∧
      ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ x ∈ Icc (-R) R, ∀ t ∈ Icc 0 T,
        |case7SolWReg σ wMinus vMid wMid vPlus wPlus ε x t| ≤ M := fun R T _ hT ↦
    let ⟨M, hM0, hM⟩ := exists_bound_dampingFactor_mul_compact hσ
      ((abs_nonneg wMinus).trans (le_max_left |wMinus|
        (max |wMid| (max |wPlus| |vPlus * wMid / vMid|)))) R hT
    ⟨M, hM0, fun ε _ x hx t ht ↦
      (abs_case7SolWReg_le σ wMinus wMid wPlus hvPlus hv ε x t).trans (hM x hx t ht)⟩
  have hv_conv := tendsto_L1_compact_of_uniformBound_and_ae zero_lt_one
    (fun ε ↦ isLocallyBoundedOnHalfPlane_case7SolV hσ hvPlus hv ε)
    (isLocallyBoundedOnHalfPlane_riemannSolV hσ le_rfl hvPlus) hunif_v
    (ae_tendsto_of_pointwise_off_curves γLim (fun _ ↦ hγ0_meas) fun x t ht hne ↦
      (tendsto_case7Sol_pointwise hσ wMinus wMid wPlus hvPlus hv ht (hne 0)).1)
  have hw_reg_conv := tendsto_L1_compact_of_uniformBound_and_ae zero_lt_one
    (fun ε ↦ isLocallyBoundedOnHalfPlane_case7SolWReg hσ wMinus wMid wPlus hvPlus hv ε)
    (isLocallyBoundedOnHalfPlane_riemannSolWReg hσ 0 wMinus wPlus hvPlus) hunif_w
    (ae_tendsto_of_pointwise_off_curves γLim (fun _ ↦ hγ0_meas) fun x t ht hne ↦
      (tendsto_case7Sol_pointwise hσ wMinus wMid wPlus hvPlus hv ht (hne 0)).2)
  have hγ_pt : ∀ᵐ t : ℝ ∂volume, 0 < t →
      Tendsto (fun ε ↦ case7DeltaCurve σ vMid vPlus ε t) (𝓝[>] 0)
        (𝓝 (contactCurve2 0 vPlus (rescaledTime σ t))) :=
    Eventually.of_forall fun t ht ↦ by
      have hτ_pos : 0 < rescaledTime σ t := (rescaledTime_pos_iff hσ).mpr ht
      refine (tendsto_leftContactCurve_eps_zero hvPlus hv.le hτ_pos).congr' (EventuallyEq.symm <| by
        filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        rw [case7DeltaCurve_def, ite_eq_left_iff.mpr fun h ↦ (h hε).elim,
          max_eq_left hτ_pos.le, case7Curve0_def])
  have hunif_α := case7DeltaWeight_unif_bound hσ wMinus hvPlus hv
  refine ⟨hv_conv.1, ?_, ?_⟩
  · simp_rw [case7SolVMeasure_def, riemannSolVMeasure_def]; exact hv_conv.2
  · rcases hvPlus.eq_or_lt with rfl | hvp
    · have hcurve_conv : Tendsto (fun ε ↦ radonOfSpacetimeCurve (Set.Ici 0)
          (case7DeltaCurve σ vMid 0 ε) (case7DeltaWeight σ wMinus vMid 0 ε)
          (isLocallyBoundedCurveWeight_case7Delta hσ wMinus le_rfl hv ε)) (𝓝[>] 0) (𝓝 0) := by
        simp_rw [radonOfSpacetimeCurve_Ici_eq_Ioi]
        refine tendsto_radonOfSpacetimeCurve_zero_of_pointwise zero_lt_one _ hγ0_meas hunif_α
          hγ_pt (Eventually.of_forall fun t ht ↦ ?_)
        have hτ_pos : 0 < rescaledTime σ t := (rescaledTime_pos_iff hσ).mpr ht
        have hev_τ1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), contactEntryTau vMid ε ≤ rescaledTime σ t :=
          ((tendsto_contactEntryTau_eps_zero vMid).eventually (Iio_mem_nhds hτ_pos)).mono
            fun _ h ↦ h.le
        have hsq : Tendsto (fun ε ↦ Real.sqrt (2 * ε * vMid)) (𝓝[>] 0) (𝓝 0) := by
          simpa using ((tendsto_const_nhds.mul hid).mul tendsto_const_nhds).sqrt
        have hlim : Tendsto (fun ε ↦
            2 * wMinus * Real.sqrt (2 * ε * vMid) * dampingFactor σ t *
              Real.sqrt (rescaledTime σ t) -
            2 * ε * wMinus * (1 + vMid) * dampingFactor σ t) (𝓝[>] 0) (𝓝 0) := by
          simpa using (((tendsto_const_nhds.mul hsq).mul tendsto_const_nhds).mul
            tendsto_const_nhds).sub
            ((((tendsto_const_nhds.mul hid).mul tendsto_const_nhds).mul
              tendsto_const_nhds).mul tendsto_const_nhds)
        exact hlim.congr' (EventuallyEq.symm <| by
          filter_upwards [self_mem_nhdsWithin, hev_τ1] with ε (hε : 0 < ε) hs1
          simp [case7DeltaWeight_def, hε, ht.le, max_eq_left hτ_pos.le, not_lt.mpr hs1])
      simp_rw [case7SolWMeasure_def,
        riemannSolWMeasure_eq_fun_of_classical hσ wMinus wPlus le_rfl (Or.inr le_rfl)]
      simpa using hw_reg_conv.2.add hcurve_conv
    · have hcurve_conv : Tendsto (fun ε ↦ radonOfSpacetimeCurve (Set.Ici 0)
          (case7DeltaCurve σ vMid vPlus ε) (case7DeltaWeight σ wMinus vMid vPlus ε)
          (isLocallyBoundedCurveWeight_case7Delta hσ wMinus hvp.le hv ε)) (𝓝[>] 0)
          (𝓝 (radonOfSpacetimeCurve (Set.Ici 0)
            (fun t ↦ contactCurve2 0 vPlus (rescaledTime σ t))
            (riemannDeltaWeight σ 0 wMinus vPlus)
            (isLocallyBoundedCurveWeight_riemannDelta hσ 0 wMinus vPlus))) := by
        simp_rw [radonOfSpacetimeCurve_Ici_eq_Ioi]
        refine tendsto_radonOfSpacetimeCurve_of_pointwise zero_lt_one _ _ hunif_α hγ_pt
          (Eventually.of_forall fun t ht ↦ ?_)
        have hτ_pos : 0 < rescaledTime σ t := (rescaledTime_pos_iff hσ).mpr ht
        rw [riemannDeltaWeight_of_deltaShock σ wMinus rfl hvp ht.le]
        have hτ2_lim := tendsto_contactExitTau_eps_zero vMid vPlus
        have hev_τ2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
            contactExitTau vMid vPlus ε ≤ rescaledTime σ t :=
          (hτ2_lim.eventually (Iio_mem_nhds hτ_pos)).mono fun _ h ↦ h.le
        have hlim : Tendsto (fun ε ↦
            2 * ε * wMinus * (2 * vMid * ((1 + vPlus) / vPlus) - (1 + vMid)) *
                dampingFactor σ t +
              dampingFactor σ t * (wMinus * vPlus / (1 + vPlus)) *
                (rescaledTime σ t - contactExitTau vMid vPlus ε)) (𝓝[>] 0)
            (𝓝 (dampingFactor σ t * (wMinus * vPlus / (1 + vPlus)) * rescaledTime σ t)) := by
          simpa using (((((tendsto_const_nhds.mul hid).mul_const _).mul_const _).mul_const
            _).add (tendsto_const_nhds.mul (tendsto_const_nhds.sub hτ2_lim)))
        exact hlim.congr' (EventuallyEq.symm <| by
          filter_upwards [self_mem_nhdsWithin, hev_τ2] with ε (hε : 0 < ε) hs2
          exact (case7Sol_postExit hσ wMinus wMid wPlus (x := 0) hvp hv hε hs2).2.2.2)
      simp_rw [case7SolWMeasure_def, riemannSolWMeasure_def]
      exact hw_reg_conv.2.add hcurve_conv

end Papers.arxiv_2607_29029
