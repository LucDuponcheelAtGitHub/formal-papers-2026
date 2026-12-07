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

public import Papers.arxiv_2607_29029.Case6Kinematics

import Papers.arxiv_2607_29029.Case5Kinematics

/-!
# Case 6 Global Weak Solution Verification and `ε → 0⁺` Stability

This module proves that the unified Regime D1 (`vMinus = 0`, `0 < vMid ≤ vPlus`) solution
constructed in `Case6Kinematics` satisfies both the Cauchy and distributional weak formulations
(`isCauchyWeakSolution_case6Sol`, `isDistributionalWeakSolution_case6Sol`) and converges as
`ε → 0⁺` to the unperturbed delta-shock Riemann solution in `L¹_loc` and `M_loc`
(`tendsto_case6Sol_as_eps_zero`).

## Main declarations

* `Papers.arxiv_2607_29029.isCauchyWeakSolution_case6Sol`: global Cauchy weak solution in
  Regime D1 (`vMinus = 0`, `0 < vMid ≤ vPlus`, `0 < ε`).
* `Papers.arxiv_2607_29029.isDistributionalWeakSolution_case6Sol`: global distributional weak
  solution in Regime D1.
* `Papers.arxiv_2607_29029.tendsto_case6Sol_as_eps_zero`: `L¹_loc` and `M_loc` convergence to
  the unperturbed Riemann solution as `ε → 0⁺`.

## Source correspondence

* Case 6 global weak-solution verification and vanishing-perturbation
  stability for Regime D1 (`vMinus = 0`, `0 < vMid ≤ vPlus`): Section 3,
  Case 6 (Eq. (33)–Eq. (40), `main.tex`, lines 281–287, 892–978).

## Formalization Notes

None (Section 4 line 1484 numerical weight discrepancy for Table 8 is isolated to
`NumericalScheme.lean` and `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2607_29029

open Filter Function MeasureTheory Set TopologicalSpace
open scoped BoundedContinuousFunction CompactlySupported ContDiff Topology ENNReal NNReal

/-! ### 4. Global Cauchy and Distributional Weak Solution Verification in Regime D1 -/

private lemma case6SolV_on_deltaCurve {σ : ℝ → ℝ} {vMid vPlus ε : ℝ} (hvMid : 0 < vMid)
    (hv : vMid ≤ vPlus) (hε : 0 < ε) (t : ℝ) :
    case6SolV σ vMid vPlus ε (case6DeltaCurve σ vMid vPlus ε t) t =
      dampingFactor σ t *
        if vMid < vPlus ∧ case6Tau1 vMid vPlus ε ≤ max (rescaledTime σ t) 0 then vPlus
        else vMid := by
  have hvPlus : 0 < vPlus := hvMid.trans_le hv
  simp only [case6SolV_def, case6DeltaCurve_def, hε, ↓reduceIte]
  by_cases hbr : vMid < vPlus ∧ case6Tau1 vMid vPlus ε ≤ max (rescaledTime σ t) 0
  · have hnot : ¬ max (rescaledTime σ t) 0 < case6Tau1 vMid vPlus ε := not_lt.mpr hbr.2
    simp only [hbr, hnot, case6DeltaCurveTau_def, case6ShockCurveTau_def, and_self,
      and_false, ↓reduceIte, lt_irrefl]
  · simp only [hbr, ↓reduceIte]
    rcases hv.eq_or_lt with rfl | hv_lt
    · have hlt : contactCurve2 (-ε) vMid (max (rescaledTime σ t) 0) <
          contactCurve2 ε vMid (max (rescaledTime σ t) 0) := by
        rw [contactCurve2_def, contactCurve2_def]; linarith
      simp only [case6DeltaCurveTau_def, case6ShockCurveTau_def, lt_irrefl, false_and, ↓reduceIte,
        hlt]
    · have hτ1 : max (rescaledTime σ t) 0 < case6Tau1 vMid vPlus ε :=
        lt_of_not_ge fun hge ↦ hbr ⟨hv_lt, hge⟩
      have hnot2 : ¬ case6Tau1 vMid vPlus ε ≤ max (rescaledTime σ t) 0 := not_le.mpr hτ1
      have hlt := contactCurve2_lt_shockCurve1_of_lt_tau1 (ε := ε) hvMid hvPlus hτ1
      simp only [case6DeltaCurveTau_def, case6ShockCurveTau_def, hv_lt, hτ1, hnot2, and_self,
        and_false, ↓reduceIte, lt_irrefl, hlt]

private lemma continuousOn_slice_case6SolV {σ : ℝ → ℝ} (hσ : Continuous σ)
    {vMid vPlus ε : ℝ} (hvMid : 0 < vMid) (hv : vMid ≤ vPlus) (hε : 0 < ε)
    {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hsupp : HasCompactSupport ψ) :
    ContinuousOn (fun t : ℝ ↦ ∫ x : ℝ, case6SolV σ vMid vPlus ε x t * ψ (x, t)) (Set.Ici 0) := by
  have hvPlus : 0 < vPlus := hvMid.trans_le hv
  refine continuousOn_sliceIntegral_of_tendsto_off_finite
    (isLocallyBoundedOnHalfPlane_case6SolV hσ hvMid hv ε) hψ.continuous hsupp fun t₀ _ ↦ ?_
  let τ : ℝ → ℝ := fun t ↦ max (rescaledTime σ t) 0
  have hτ_cont : Continuous τ := (continuous_rescaledTime hσ).max continuous_const
  have hh : ContinuousAt (dampingFactor σ) t₀ := (continuous_dampingFactor hσ).continuousAt
  refine ⟨{case6DeltaCurveTau vMid vPlus ε (τ t₀),
    case6ShockCurveTau vMid vPlus ε (τ t₀)}, fun x hxF ↦ ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxF
  have hc0 : ContinuousAt (fun t ↦ case6DeltaCurveTau vMid vPlus ε (τ t)) t₀ :=
    ((continuous_case6DeltaCurveTau hvMid hvPlus).comp hτ_cont).continuousAt
  have hc1 : ContinuousAt (fun t ↦ case6ShockCurveTau vMid vPlus ε (τ t)) t₀ :=
    ((continuous_case6ShockCurveTau hvMid hvPlus).comp hτ_cont).continuousAt
  change Tendsto (fun t ↦ case6SolV σ vMid vPlus ε x t) _ _
  simp only [case6SolV_def, hε, ↓reduceIte]
  exact tendsto_ite_lt_nhdsWithin hc0 hxF.1 (fun _ ↦ tendsto_const_nhds)
    (fun _ ↦ tendsto_ite_lt_nhdsWithin hc1 hxF.2
      (fun _ ↦ (hh.mul continuousAt_const).continuousWithinAt)
      (fun _ ↦ (hh.mul continuousAt_const).continuousWithinAt))

private lemma continuousOn_slice_case6SolWReg {σ : ℝ → ℝ} (hσ : Continuous σ)
    (wMinus : ℝ) {vMid : ℝ} (wMid : ℝ) {vPlus : ℝ} (wPlus : ℝ)
    {ε : ℝ} (hvMid : 0 < vMid) (hv : vMid ≤ vPlus) (hε : 0 < ε)
    {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hsupp : HasCompactSupport ψ) :
    ContinuousOn
      (fun t : ℝ ↦ ∫ x : ℝ, case6SolWReg σ wMinus vMid wMid vPlus wPlus ε x t * ψ (x, t))
      (Set.Ici 0) := by
  have hvPlus : 0 < vPlus := hvMid.trans_le hv
  refine continuousOn_sliceIntegral_of_tendsto_off_finite
    (isLocallyBoundedOnHalfPlane_case6SolWReg hσ wMinus wMid wPlus hvMid hv ε)
    hψ.continuous hsupp fun t₀ _ ↦ ?_
  let τ : ℝ → ℝ := fun t ↦ max (rescaledTime σ t) 0
  have hτ_cont : Continuous τ := (continuous_rescaledTime hσ).max continuous_const
  have hh : ContinuousAt (dampingFactor σ) t₀ := (continuous_dampingFactor hσ).continuousAt
  refine ⟨{case6DeltaCurveTau vMid vPlus ε (τ t₀),
    case6ShockCurveTau vMid vPlus ε (τ t₀), contactCurve2 ε vPlus (τ t₀)}, fun x hxF ↦ ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxF
  have hc0 : ContinuousAt (fun t ↦ case6DeltaCurveTau vMid vPlus ε (τ t)) t₀ :=
    ((continuous_case6DeltaCurveTau hvMid hvPlus).comp hτ_cont).continuousAt
  have hc1 : ContinuousAt (fun t ↦ case6ShockCurveTau vMid vPlus ε (τ t)) t₀ :=
    ((continuous_case6ShockCurveTau hvMid hvPlus).comp hτ_cont).continuousAt
  have hc2 : ContinuousAt (fun t ↦ contactCurve2 ε vPlus (τ t)) t₀ :=
    ((continuous_contactCurve2_tau ε vPlus).comp hτ_cont).continuousAt
  change Tendsto (fun t ↦ case6SolWReg σ wMinus vMid wMid vPlus wPlus ε x t) _ _
  simp only [case6SolWReg_def, hε, ↓reduceIte]
  exact tendsto_ite_lt_nhdsWithin hc0 hxF.1
    (fun _ ↦ (hh.mul continuousAt_const).continuousWithinAt)
    (fun _ ↦ tendsto_ite_lt_nhdsWithin hc1 hxF.2.1
      (fun _ ↦ (hh.mul continuousAt_const).continuousWithinAt)
      (fun _ ↦ tendsto_ite_lt_nhdsWithin hc2 hxF.2.2
        (fun _ ↦ (hh.mul continuousAt_const).continuousWithinAt)
        (fun _ ↦ (hh.mul continuousAt_const).continuousWithinAt)))

private lemma case6_v_cauchy_eq {σ : ℝ → ℝ} (hσ : Continuous σ) {vMid vPlus ε : ℝ}
    (hvMid : 0 < vMid) (hv : vMid ≤ vPlus) (hε : 0 < ε)
    {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hsupp : HasCompactSupport ψ) :
    (∫ t in Set.Ioi (0 : ℝ), ∫ x : ℝ, (case6SolV σ vMid vPlus ε x t * partialT ψ x t +
        langmuirFluxV (dampingFactor σ t) (case6SolV σ vMid vPlus ε x t) * partialX ψ x t -
        σ t * case6SolV σ vMid vPlus ε x t * ψ (x, t))) +
      ∫ x : ℝ, perturbedInitV 0 vMid vPlus ε x * ψ (x, 0) = 0 := by
  have hvPlus : 0 < vPlus := hvMid.trans_le hv
  have hv_bdd := isLocallyBoundedOnHalfPlane_case6SolV hσ hvMid hv ε
  have hv_nn : ∀ x t : ℝ, 0 ≤ t → 0 ≤ case6SolV σ vMid vPlus ε x t :=
    fun x t _ ↦ case6SolV_nonneg σ hvMid hv ε x t
  let E : Finset ℝ := invRescaledFinset σ (case6Tau1 vMid vPlus ε)
  refine cauchy_v_identity_of_hasDerivAt_off_finset hσ hv_bdd hv_nn
    (case6SolV_zero σ hvMid hv hε) hψ hsupp
    (continuousOn_slice_case6SolV hσ hvMid hv hε hψ hsupp) E fun t ht ↦ ?_
  rcases ht with ⟨ht_pos, ht_not⟩
  have hev_pos : ∀ᶠ s in 𝓝 t, 0 < s := Ioi_mem_nhds ht_pos
  have hh_pos := dampingFactor_pos σ t; have hh_ne := hh_pos.ne'
  have h1m : 1 + vMid ≠ 0 := by linarith
  have h1p : 1 + vPlus ≠ 0 := by linarith
  have hv_int := integrable_mul_psi_of_bound hv_bdd hψ hsupp (abs_case6SolV_le σ hvMid hv ε)
  have hg_int : Integrable (fun x ↦ case6SolV σ vMid vPlus ε x t * partialT ψ x t +
      langmuirFluxV (dampingFactor σ t) (case6SolV σ vMid vPlus ε x t) * partialX ψ x t -
      σ t * case6SolV σ vMid vPlus ε x t * ψ (x, t)) := by
    simpa [langmuirFluxV_def, langmuirFluxW_def] using
      integrable_slice_bulkTest hσ hv_bdd hv_nn hv_bdd hψ hsupp ht_pos.le
  let fV : ℝ → ℝ → ℝ := fun x s ↦ langmuirFluxV (dampingFactor σ s) (case6SolV σ vMid vPlus ε x s)
  rcases hv.eq_or_lt with rfl | hv_lt
  · have hu : ∀ᶠ s in 𝓝 t, ∀ x : ℝ, x ≠ contactCurve2 (-ε) vMid (rescaledTime σ s) →
        case6SolV σ vMid vMid ε x s =
          if x < contactCurve2 (-ε) vMid (rescaledTime σ s) then dampingFactor σ s * 0
          else dampingFactor σ s * vMid := by
      filter_upwards [hev_pos] with s hs x _
      have hmax := max_eq_left ((rescaledTime_pos_iff hσ).mpr hs).le
      simp only [case6SolV_def, hε, ↓reduceIte, hmax, case6DeltaCurveTau_def,
        case6ShockCurveTau_def, lt_irrefl, false_and, mul_zero]
      by_cases h1 : x < contactCurve2 (-ε) vMid (rescaledTime σ s)
      · simp [h1]
      · simp [h1]
    refine (hasDerivAt_slab_twoConst hσ (f := fV) hψ hsupp hv_int hg_int
      (hasDerivAt_contactCurve2_rescaledTime hσ (-ε) vMid t) hu
      (Φ₀ := 0) (Φ₁ := auxFluxV vMid) fun x hx ↦ ?_).congr_deriv ?_
    · dsimp only [fV]; simp only [(hu.self_of_nhds) x hx, mul_zero]; split_ifs
      · exact langmuirFluxV_zero_right _
      · exact langmuirFluxV_mul_eq hh_ne vMid
    · dsimp only [fV]; nth_rw 2 [← add_zero (∫ x : ℝ, _)]; congrm (∫ x : ℝ, _) + ?_
      rw [auxFluxV_def, charSpeed2_def]; field_simp [h1m, hh_ne]; ring
  · have hne1 := rescaledTime_ne_of_notMem_invRescaledFinset hσ ht_not
    rcases eventually_rescaledTime_lt_or_gt hσ hne1 with ⟨hlt1, hev1⟩ | ⟨hgt1, hev1⟩
    · have hord : ∀ᶠ s in 𝓝 t, contactCurve2 (-ε) vMid (rescaledTime σ s) ≤
          shockCurve1 ε vMid vPlus (rescaledTime σ s) :=
        hev1.mono fun s hs1 ↦ (contactCurve2_lt_shockCurve1_of_lt_tau1 hvMid hvPlus hs1).le
      have hu : ∀ᶠ s in 𝓝 t, ∀ x : ℝ,
          x ≠ contactCurve2 (-ε) vMid (rescaledTime σ s) →
          x ≠ shockCurve1 ε vMid vPlus (rescaledTime σ s) →
          case6SolV σ vMid vPlus ε x s =
            if x < contactCurve2 (-ε) vMid (rescaledTime σ s) then dampingFactor σ s * 0
            else if x < shockCurve1 ε vMid vPlus (rescaledTime σ s) then
              dampingFactor σ s * vMid
            else dampingFactor σ s * vPlus := by
        filter_upwards [hev_pos, hev1] with s hs hs1 x _ _
        have hmax := max_eq_left ((rescaledTime_pos_iff hσ).mpr hs).le
        have hnot : ¬ case6Tau1 vMid vPlus ε ≤ rescaledTime σ s := not_le.mpr hs1
        simp [case6SolV_def, hε, hmax, case6DeltaCurveTau_def, case6ShockCurveTau_def, hv_lt,
          hs1, hnot]
      refine (hasDerivAt_slab_threeConst hσ (f := fV) hψ hsupp hv_int hg_int
        (hasDerivAt_contactCurve2_rescaledTime hσ (-ε) vMid t)
        (hasDerivAt_shockCurve1_rescaledTime hσ ε vMid vPlus t) hord hu
        (Φ₀ := 0) (Φ₁ := auxFluxV vMid) (Φ₂ := auxFluxV vPlus) fun x hx1 hx2 ↦ ?_).congr_deriv
        ?_
      · dsimp only [fV]; rw [(hu.self_of_nhds) x hx1 hx2]; split_ifs
        · simp
        · exact langmuirFluxV_mul_eq hh_ne vMid
        · exact langmuirFluxV_mul_eq hh_ne vPlus
      · dsimp only [fV]; rw [add_assoc]; nth_rw 2 [← add_zero (∫ x : ℝ, _)]
        congrm (∫ x : ℝ, _) + ?_
        rw [auxFluxV_def, auxFluxV_def, charSpeed2_def]; field_simp [h1m, h1p, hh_ne]; ring
    · have hu : ∀ᶠ s in 𝓝 t, ∀ x : ℝ,
          x ≠ case6PostDeltaX vMid vPlus ε (rescaledTime σ s) →
          case6SolV σ vMid vPlus ε x s =
            if x < case6PostDeltaX vMid vPlus ε (rescaledTime σ s) then dampingFactor σ s * 0
            else dampingFactor σ s * vPlus := by
        filter_upwards [hev1] with s hs1 x _
        simpa using (case6Sol_postInteraction hσ 0 0 0 hvMid hv_lt hε hs1.le).1
      refine (hasDerivAt_slab_twoConst hσ (f := fV) hψ hsupp hv_int hg_int
        (hasDerivAt_case6PostDeltaX_rescaledTime hσ vMid vPlus ε t) hu
        (Φ₀ := 0) (Φ₁ := auxFluxV vPlus) fun x hx ↦ ?_).congr_deriv ?_
      · dsimp only [fV]; simp only [(hu.self_of_nhds) x hx, mul_zero]; split_ifs
        · exact langmuirFluxV_zero_right _
        · exact langmuirFluxV_mul_eq hh_ne vPlus
      · dsimp only [fV]; nth_rw 2 [← add_zero (∫ x : ℝ, _)]; congrm (∫ x : ℝ, _) + ?_
        rw [auxFluxV_def, charSpeed2_def]; field_simp [h1p, hh_ne]; ring

private lemma hasDerivAt_slab_fourConst {σ : ℝ → ℝ} (hσ : Continuous σ)
    {u f : ℝ → ℝ → ℝ} {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hsupp : HasCompactSupport ψ)
    {γ₀ γ₁ γ₂ : ℝ → ℝ} {γ₀' γ₁' γ₂' t U₀ U₁ U₂ U₃ Φ₀ Φ₁ Φ₂ Φ₃ : ℝ}
    (hu_int : ∀ s : ℝ, Integrable (fun x ↦ u x s * ψ (x, s)))
    (hg_int : Integrable (fun x ↦ u x t * partialT ψ x t + f x t * partialX ψ x t -
      σ t * u x t * ψ (x, t)))
    (hγ₀ : HasDerivAt γ₀ γ₀' t) (hγ₁ : HasDerivAt γ₁ γ₁' t) (hγ₂ : HasDerivAt γ₂ γ₂' t)
    (hord : ∀ᶠ s in 𝓝 t, γ₀ s ≤ γ₁ s ∧ γ₁ s ≤ γ₂ s)
    (hu : ∀ᶠ s in 𝓝 t, ∀ x : ℝ, x ≠ γ₀ s → x ≠ γ₁ s → x ≠ γ₂ s →
      u x s = if x < γ₀ s then dampingFactor σ s * U₀
        else if x < γ₁ s then dampingFactor σ s * U₁
        else if x < γ₂ s then dampingFactor σ s * U₂ else dampingFactor σ s * U₃)
    (hf : ∀ x : ℝ, x ≠ γ₀ t → x ≠ γ₁ t → x ≠ γ₂ t →
      f x t = if x < γ₀ t then Φ₀ else if x < γ₁ t then Φ₁ else if x < γ₂ t then Φ₂ else Φ₃) :
    HasDerivAt (fun s ↦ ∫ x : ℝ, u x s * ψ (x, s))
      ((∫ x : ℝ, (u x t * partialT ψ x t + f x t * partialX ψ x t - σ t * u x t * ψ (x, t))) +
        ((Φ₁ - dampingFactor σ t * U₁ * γ₀') - (Φ₀ - dampingFactor σ t * U₀ * γ₀')) * ψ (γ₀ t, t) +
        ((Φ₂ - dampingFactor σ t * U₂ * γ₁') - (Φ₁ - dampingFactor σ t * U₁ * γ₁')) * ψ (γ₁ t, t) +
        ((Φ₃ - dampingFactor σ t * U₃ * γ₂') - (Φ₂ - dampingFactor σ t * U₂ * γ₂')) *
          ψ (γ₂ t, t)) t := by
  have hS : ∀ᶠ s in 𝓝 t, (∫ x : ℝ, u x s * ψ (x, s)) =
      (∫ x in Iic (γ₀ s), (dampingFactor σ s * U₀) * ψ (x, s)) +
      (∫ x in Ioc (γ₀ s) (γ₁ s), (dampingFactor σ s * U₁) * ψ (x, s)) +
      (∫ x in Ioc (γ₁ s) (γ₂ s), (dampingFactor σ s * U₂) * ψ (x, s)) +
      ∫ x in Ioi (γ₂ s), (dampingFactor σ s * U₃) * ψ (x, s) := by
    filter_upwards [hord, hu] with s hs hus
    rw [integral_split_three hs.1 hs.2 (hu_int s)]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_ <;>
      refine setIntegral_congr_off_finite (by measurability) {γ₀ s, γ₁ s, γ₂ s} fun x hx ↦ ?_ <;>
      simp only [Set.mem_sdiff, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
        mem_singleton_iff, not_or] at hx
    · simp only [hus x hx.2.1 hx.2.2.1 hx.2.2.2, lt_of_le_of_ne hx.1 hx.2.1, ↓reduceIte]
    · simp only [hus x hx.2.1 hx.2.2.1 hx.2.2.2, not_lt.mpr hx.1.1.le,
        lt_of_le_of_ne hx.1.2 hx.2.2.1, ↓reduceIte]
    · simp only [hus x hx.2.1 hx.2.2.1 hx.2.2.2, not_lt.mpr (hs.1.trans hx.1.1.le),
        not_lt.mpr hx.1.1.le, lt_of_le_of_ne hx.1.2 hx.2.2.2, ↓reduceIte]
    · simp only [hus x hx.2.1 hx.2.2.1 hx.2.2.2,
        not_lt.mpr ((hs.1.trans hs.2).trans hx.1.le),
        not_lt.mpr (hs.2.trans hx.1.le), not_lt.mpr hx.1.le, ↓reduceIte]
  have hut := hu.self_of_nhds; have ht_ord := hord.self_of_nhds
  have hg : (∫ x : ℝ, (u x t * partialT ψ x t + f x t * partialX ψ x t -
      σ t * u x t * ψ (x, t))) =
      (∫ x in Iic (γ₀ t), ((dampingFactor σ t * U₀) * partialT ψ x t + Φ₀ * partialX ψ x t -
        σ t * (dampingFactor σ t * U₀) * ψ (x, t))) +
      (∫ x in Ioc (γ₀ t) (γ₁ t), ((dampingFactor σ t * U₁) * partialT ψ x t +
        Φ₁ * partialX ψ x t - σ t * (dampingFactor σ t * U₁) * ψ (x, t))) +
      (∫ x in Ioc (γ₁ t) (γ₂ t), ((dampingFactor σ t * U₂) * partialT ψ x t +
        Φ₂ * partialX ψ x t - σ t * (dampingFactor σ t * U₂) * ψ (x, t))) +
      ∫ x in Ioi (γ₂ t), ((dampingFactor σ t * U₃) * partialT ψ x t + Φ₃ * partialX ψ x t -
        σ t * (dampingFactor σ t * U₃) * ψ (x, t)) := by
    rw [integral_split_three ht_ord.1 ht_ord.2 hg_int]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_ <;>
      refine setIntegral_congr_off_finite (by measurability) {γ₀ t, γ₁ t, γ₂ t} fun x hx ↦ ?_ <;>
      simp only [Set.mem_sdiff, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
        mem_singleton_iff, not_or] at hx
    · simp only [hut x hx.2.1 hx.2.2.1 hx.2.2.2, hf x hx.2.1 hx.2.2.1 hx.2.2.2,
        lt_of_le_of_ne hx.1 hx.2.1, ↓reduceIte]
    · simp only [hut x hx.2.1 hx.2.2.1 hx.2.2.2, hf x hx.2.1 hx.2.2.1 hx.2.2.2,
        not_lt.mpr hx.1.1.le, lt_of_le_of_ne hx.1.2 hx.2.2.1, ↓reduceIte]
    · simp only [hut x hx.2.1 hx.2.2.1 hx.2.2.2, hf x hx.2.1 hx.2.2.1 hx.2.2.2,
        not_lt.mpr (ht_ord.1.trans hx.1.1.le), not_lt.mpr hx.1.1.le,
        lt_of_le_of_ne hx.1.2 hx.2.2.2, ↓reduceIte]
    · simp only [hut x hx.2.1 hx.2.2.1 hx.2.2.2, hf x hx.2.1 hx.2.2.1 hx.2.2.2,
        not_lt.mpr ((ht_ord.1.trans ht_ord.2).trans hx.1.le),
        not_lt.mpr (ht_ord.2.trans hx.1.le), not_lt.mpr hx.1.le, ↓reduceIte]
  rw [hg]
  exact ((((hasDerivAt_leftRay_const hσ hψ hsupp hγ₀ (U₀ := U₀) (Φ₀ := Φ₀)).add
    (hasDerivAt_midSector_const hσ hψ hsupp hγ₀ hγ₁ (U₀ := U₁) (Φ₀ := Φ₁)
      (hord.mono fun _ h ↦ h.1))).add
    (hasDerivAt_midSector_const hσ hψ hsupp hγ₁ hγ₂ (U₀ := U₂) (Φ₀ := Φ₂)
      (hord.mono fun _ h ↦ h.2))).add
    (hasDerivAt_rightRay_const hσ hψ hsupp hγ₂ (U₀ := U₃) (Φ₀ := Φ₃))).congr_of_eventuallyEq hS
    |>.congr_deriv (by ring)

private lemma case6_w_cauchy_eq {σ : ℝ → ℝ} (hσ : Continuous σ) (wMinus : ℝ)
    {vMid : ℝ} (wMid : ℝ) {vPlus : ℝ} (wPlus : ℝ) {ε : ℝ}
    (hvMid : 0 < vMid) (hv : vMid ≤ vPlus) (hε : 0 < ε)
    {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hsupp : HasCompactSupport ψ) :
    ((case6SolWMeasure hσ wMinus wMid wPlus hvMid hv ε).borelIntegral (fun p ↦
        partialT ψ p.1.1 p.1.2 +
          (1 / (dampingFactor σ p.1.2 + case6SolV σ vMid vPlus ε p.1.1 p.1.2)) *
            partialX ψ p.1.1 p.1.2 - σ p.1.2 * ψ p.1)) +
      ∫ x : ℝ, perturbedInitW wMinus wMid wPlus ε x * ψ (x, 0) = 0 := by
  rw [case6SolWMeasure_def]
  have hvPlus : 0 < vPlus := hvMid.trans_le hv
  have hv_bdd := isLocallyBoundedOnHalfPlane_case6SolV hσ hvMid hv ε
  have hv_nn : ∀ x t : ℝ, 0 ≤ t → 0 ≤ case6SolV σ vMid vPlus ε x t :=
    fun x t _ ↦ case6SolV_nonneg σ hvMid hv ε x t
  have hw_bdd := isLocallyBoundedOnHalfPlane_case6SolWReg hσ wMinus wMid wPlus hvMid hv ε
  have hα_bdd := isLocallyBoundedCurveWeight_case6Delta hσ wMinus hvMid hv ε
  let E : Finset ℝ := invRescaledFinset σ (case6Tau1 vMid vPlus ε)
  refine cauchy_w_identity_of_hasDerivAt_off_finset hσ hv_bdd hv_nn hw_bdd hα_bdd
    (continuous_case6DeltaCurve hσ hvMid hv ε)
    (continuous_case6DeltaWeight hσ wMinus hvMid hv ε)
    (case6SolWReg_zero σ wMinus wMid wPlus hvMid hv hε)
    (case6DeltaWeight_zero σ wMinus hvMid hv ε) hψ hsupp
    (continuousOn_slice_case6SolWReg hσ wMinus wMid wPlus hvMid hv hε hψ hsupp) E
    fun t ht ↦ ?_
  rcases ht with ⟨ht_pos, ht_not⟩
  have hτ_pos : 0 < rescaledTime σ t := (rescaledTime_pos_iff hσ).mpr ht_pos
  have hev_pos : ∀ᶠ s in 𝓝 t, 0 < s := Ioi_mem_nhds ht_pos
  have hh_pos := dampingFactor_pos σ t; have hh_ne := hh_pos.ne'
  have h1m : 1 + vMid ≠ 0 := by linarith
  have h1p : 1 + vPlus ≠ 0 := by linarith
  have hw_int := integrable_mul_psi_of_bound hw_bdd hψ hsupp
    (abs_case6SolWReg_le σ wMinus wMid wPlus ε)
  have hg_int := integrable_slice_bulkTest hσ hv_bdd hv_nn hw_bdd hψ hsupp ht_pos.le
  let fW : ℝ → ℝ → ℝ := fun x s ↦ langmuirFluxW (dampingFactor σ s)
    (case6SolV σ vMid vPlus ε x s) (case6SolWReg σ wMinus vMid wMid vPlus wPlus ε x s)
  rcases hv.eq_or_lt with rfl | hv_lt
  · have hord : ∀ᶠ s in 𝓝 t, contactCurve2 (-ε) vMid (rescaledTime σ s) ≤
        contactCurve2 ε vMid (rescaledTime σ s) :=
      Eventually.of_forall fun s ↦ by rw [contactCurve2_def, contactCurve2_def]; linarith
    have hu : ∀ᶠ s in 𝓝 t, ∀ x : ℝ,
        x ≠ contactCurve2 (-ε) vMid (rescaledTime σ s) →
        x ≠ contactCurve2 ε vMid (rescaledTime σ s) →
        case6SolWReg σ wMinus vMid wMid vMid wPlus ε x s =
          if x < contactCurve2 (-ε) vMid (rescaledTime σ s) then dampingFactor σ s * wMinus
          else if x < contactCurve2 ε vMid (rescaledTime σ s) then dampingFactor σ s * wMid
          else dampingFactor σ s * wPlus := by
      filter_upwards [hev_pos] with s hs x _ _
      have hmax := max_eq_left ((rescaledTime_pos_iff hσ).mpr hs).le
      by_cases h1 : x < contactCurve2 (-ε) vMid (rescaledTime σ s)
      · simp [case6SolWReg_def, hε, hmax, case6DeltaCurveTau_def, h1]
      · by_cases h2 : x < contactCurve2 ε vMid (rescaledTime σ s) <;>
          simp [case6SolWReg_def, hε, hmax, case6DeltaCurveTau_def, case6ShockCurveTau_def, h1,
            h2]
    have hd_bulk := hasDerivAt_slab_threeConst hσ (f := fW) hψ hsupp hw_int hg_int
      (hasDerivAt_contactCurve2_rescaledTime hσ (-ε) vMid t)
      (hasDerivAt_contactCurve2_rescaledTime hσ ε vMid t) hord hu
      (Φ₀ := auxFluxW 0 wMinus) (Φ₁ := auxFluxW vMid wMid) (Φ₂ := auxFluxW vMid wPlus)
      fun x hx1 hx2 ↦ by
        dsimp only [fW]; rw [(hu.self_of_nhds) x hx1 hx2]
        have hmax := max_eq_left hτ_pos.le
        by_cases h1 : x < contactCurve2 (-ε) vMid (rescaledTime σ t)
        · simp only [h1, ↓reduceIte, case6SolV_def, hε, hmax, case6DeltaCurveTau_def, lt_irrefl,
            false_and]
          simpa only [mul_zero] using langmuirFluxW_mul_eq hh_ne 0 wMinus
        · by_cases h2 : x < contactCurve2 ε vMid (rescaledTime σ t) <;>
            simp only [h1, h2, ↓reduceIte, case6SolV_def, hε, hmax, case6DeltaCurveTau_def,
              case6ShockCurveTau_def, lt_irrefl, false_and]
          · exact langmuirFluxW_mul_eq hh_ne vMid wMid
          · exact langmuirFluxW_mul_eq hh_ne vMid wPlus
    have hγδ_ev : case6DeltaCurve σ vMid vMid ε =ᶠ[𝓝 t]
        fun s ↦ contactCurve2 (-ε) vMid (rescaledTime σ s) := by
      filter_upwards [hev_pos] with s hs
      simp [case6DeltaCurve_def, hε, max_eq_left ((rescaledTime_pos_iff hσ).mpr hs).le,
        case6DeltaCurveTau_def]
    have hd_γδ : HasDerivAt (case6DeltaCurve σ vMid vMid ε)
        (charSpeed2 (dampingFactor σ t) vMid) t :=
      (hasDerivAt_contactCurve2_rescaledTime hσ (-ε) vMid t).congr_of_eventuallyEq hγδ_ev
    have hd_α : HasDerivAt (case6DeltaWeight σ wMinus vMid vMid ε)
        (-σ t * case6DeltaWeight σ wMinus vMid vMid ε t + wMinus * vMid / (1 + vMid)) t := by
      let c := wMinus * vMid / (1 + vMid)
      have heq : case6DeltaWeight σ wMinus vMid vMid ε =ᶠ[𝓝 t]
          fun s ↦ dampingFactor σ s * c * rescaledTime σ s := by
        filter_upwards [hev_pos] with s hs
        have hmax := max_eq_left ((rescaledTime_pos_iff hσ).mpr hs).le
        simp [case6DeltaWeight_def, hε, hs.le, hmax, c]
      have hprod := (((hasDerivAt_dampingFactor hσ t).mul_const c).mul
        (hasDerivAt_rescaledTime hσ t)).congr_deriv
        (show (-σ t * dampingFactor σ t * c) * rescaledTime σ t +
            dampingFactor σ t * c * (dampingFactor σ t)⁻¹ =
            -σ t * (dampingFactor σ t * c * rescaledTime σ t) + c by field_simp [hh_ne])
      rw [heq.self_of_nhds]; exact hprod.congr_of_eventuallyEq heq
    have hv_on_δ : case6SolV σ vMid vMid ε (case6DeltaCurve σ vMid vMid ε t) t =
        dampingFactor σ t * vMid := by
      simpa using case6SolV_on_deltaCurve (σ := σ) hvMid le_rfl hε t
    have hγδ_t : case6DeltaCurve σ vMid vMid ε t =
        contactCurve2 (-ε) vMid (rescaledTime σ t) := hγδ_ev.self_of_nhds
    have hspeed_eq : charSpeed2 (dampingFactor σ t) vMid =
        1 / (dampingFactor σ t +
          case6SolV σ vMid vMid ε (case6DeltaCurve σ vMid vMid ε t) t) := by
      rw [hv_on_δ, charSpeed2_def]; field_simp [h1m, hh_ne]
    refine (hd_bulk.add (hasDerivAt_curveDirac_pairing σ hψ hd_γδ hd_α)).congr_deriv ?_
    dsimp only [fW]; rw [add_assoc, add_assoc]; congrm (∫ x : ℝ, _) + ?_
    rw [← hspeed_eq, hγδ_t, auxFluxW_def, auxFluxW_def, auxFluxW_def, charSpeed2_def]
    field_simp [h1m, hh_ne]; ring
  · have hne1 := rescaledTime_ne_of_notMem_invRescaledFinset hσ ht_not
    rcases eventually_rescaledTime_lt_or_gt hσ hne1 with ⟨hlt1, hev1⟩ | ⟨hgt1, hev1⟩
    · have hγδ_ev : case6DeltaCurve σ vMid vPlus ε =ᶠ[𝓝 t]
          fun s ↦ contactCurve2 (-ε) vMid (rescaledTime σ s) := by
        filter_upwards [hev_pos, hev1] with s hs hs1
        have hmax := max_eq_left ((rescaledTime_pos_iff hσ).mpr hs).le
        simp [case6DeltaCurve_def, hε, hmax, case6DeltaCurveTau_def, not_le.mpr hs1]
      have hd_γδ : HasDerivAt (case6DeltaCurve σ vMid vPlus ε)
          (charSpeed2 (dampingFactor σ t) vMid) t :=
        (hasDerivAt_contactCurve2_rescaledTime hσ (-ε) vMid t).congr_of_eventuallyEq hγδ_ev
      have hd_α : HasDerivAt (case6DeltaWeight σ wMinus vMid vPlus ε)
          (-σ t * case6DeltaWeight σ wMinus vMid vPlus ε t + wMinus * vMid / (1 + vMid)) t := by
        let c := wMinus * vMid / (1 + vMid)
        have heq : case6DeltaWeight σ wMinus vMid vPlus ε =ᶠ[𝓝 t]
            fun s ↦ dampingFactor σ s * c * rescaledTime σ s := by
          filter_upwards [hev_pos, hev1] with s hs hs1
          have hmax := max_eq_left ((rescaledTime_pos_iff hσ).mpr hs).le
          simp [case6DeltaWeight_def, hε, hs.le, hmax, not_le.mpr hs1, c]
        have hprod := (((hasDerivAt_dampingFactor hσ t).mul_const c).mul
          (hasDerivAt_rescaledTime hσ t)).congr_deriv
          (show (-σ t * dampingFactor σ t * c) * rescaledTime σ t +
              dampingFactor σ t * c * (dampingFactor σ t)⁻¹ =
              -σ t * (dampingFactor σ t * c * rescaledTime σ t) + c by field_simp [hh_ne])
        rw [heq.self_of_nhds]; exact hprod.congr_of_eventuallyEq heq
      have hv_on_δ : case6SolV σ vMid vPlus ε (case6DeltaCurve σ vMid vPlus ε t) t =
          dampingFactor σ t * vMid := by
        have hbr : ¬ (vMid < vPlus ∧ case6Tau1 vMid vPlus ε ≤ max (rescaledTime σ t) 0) := by
          rintro ⟨_, hle⟩; rw [max_eq_left hτ_pos.le] at hle; exact (not_le_of_gt hlt1) hle
        simp only [case6SolV_on_deltaCurve hvMid hv_lt.le hε t, hbr, ↓reduceIte]
      have hγδ_t : case6DeltaCurve σ vMid vPlus ε t =
          contactCurve2 (-ε) vMid (rescaledTime σ t) := hγδ_ev.self_of_nhds
      have hspeed_eq : charSpeed2 (dampingFactor σ t) vMid =
          1 / (dampingFactor σ t +
            case6SolV σ vMid vPlus ε (case6DeltaCurve σ vMid vPlus ε t) t) := by
        rw [hv_on_δ, charSpeed2_def]; field_simp [h1m, hh_ne]
      let γ₀ : ℝ → ℝ := fun s ↦ contactCurve2 (-ε) vMid (rescaledTime σ s)
      let γ₁ : ℝ → ℝ := fun s ↦ shockCurve1 ε vMid vPlus (rescaledTime σ s)
      let γ₂ : ℝ → ℝ := fun s ↦ contactCurve2 ε vPlus (rescaledTime σ s)
      let W₁ := vPlus * wMid / vMid
      have hord : ∀ᶠ s in 𝓝 t, γ₀ s ≤ γ₁ s ∧ γ₁ s ≤ γ₂ s := by
        filter_upwards [hev_pos, hev1] with s hs hs1
        have hτs : 0 < rescaledTime σ s := (rescaledTime_pos_iff hσ).mpr hs
        exact ⟨(contactCurve2_lt_shockCurve1_of_lt_tau1 hvMid hvPlus hs1).le,
          (shockCurve1_lt_contactCurve2_right hvMid (by linarith) hτs).le⟩
      have hu : ∀ᶠ s in 𝓝 t, ∀ x : ℝ, x ≠ γ₀ s → x ≠ γ₁ s → x ≠ γ₂ s →
          case6SolWReg σ wMinus vMid wMid vPlus wPlus ε x s =
            if x < γ₀ s then dampingFactor σ s * wMinus
            else if x < γ₁ s then dampingFactor σ s * wMid
            else if x < γ₂ s then dampingFactor σ s * W₁
            else dampingFactor σ s * wPlus := by
        filter_upwards [hev_pos, hev1] with s hs hs1 x _ _ _
        have hmax := max_eq_left ((rescaledTime_pos_iff hσ).mpr hs).le
        have hnot : ¬ case6Tau1 vMid vPlus ε ≤ rescaledTime σ s := not_le.mpr hs1
        simp [case6SolWReg_def, hε, hmax, case6DeltaCurveTau_def, case6ShockCurveTau_def, hv_lt,
          hs1, hnot, γ₀, γ₁, γ₂, W₁]
      have hd_bulk := hasDerivAt_slab_fourConst hσ (f := fW) hψ hsupp hw_int hg_int
        (hasDerivAt_contactCurve2_rescaledTime hσ (-ε) vMid t)
        (hasDerivAt_shockCurve1_rescaledTime hσ ε vMid vPlus t)
        (hasDerivAt_contactCurve2_rescaledTime hσ ε vPlus t) hord hu
        (Φ₀ := auxFluxW 0 wMinus) (Φ₁ := auxFluxW vMid wMid) (Φ₂ := auxFluxW vPlus W₁)
        (Φ₃ := auxFluxW vPlus wPlus) fun x hx0 hx1 hx2 ↦ by
          dsimp only [fW]; rw [(hu.self_of_nhds) x hx0 hx1 hx2]
          dsimp only [γ₀, γ₁, γ₂, W₁]
          have hmax := max_eq_left hτ_pos.le
          have hnot : ¬ case6Tau1 vMid vPlus ε ≤ rescaledTime σ t := not_le.mpr hlt1
          by_cases h0 : x < contactCurve2 (-ε) vMid (rescaledTime σ t)
          · simp [h0, case6SolV_def, hε, hmax, case6DeltaCurveTau_def, hv_lt, hnot]
            simpa only [mul_zero] using langmuirFluxW_mul_eq hh_ne 0 wMinus
          · by_cases h1 : x < shockCurve1 ε vMid vPlus (rescaledTime σ t)
            · simp only [case6SolV_def, hε, ↓reduceIte, hmax, case6DeltaCurveTau_def, hv_lt,
                hnot, and_false, h0, case6ShockCurveTau_def, hlt1, and_self, h1]
              exact langmuirFluxW_mul_eq hh_ne vMid wMid
            · by_cases h2 : x < contactCurve2 ε vPlus (rescaledTime σ t) <;>
                simp only [case6SolV_def, hε, ↓reduceIte, hmax, case6DeltaCurveTau_def, hv_lt,
                  hnot, and_false, h0, case6ShockCurveTau_def, hlt1, and_self, h1, h2] <;>
                exact langmuirFluxW_mul_eq hh_ne vPlus _
      refine (hd_bulk.add (hasDerivAt_curveDirac_pairing σ hψ hd_γδ hd_α)).congr_deriv ?_
      dsimp only [fW, γ₀, γ₁, γ₂, W₁]
      rw [← hspeed_eq, hγδ_t, add_assoc, add_assoc, add_assoc]; congrm (∫ x : ℝ, _) + ?_
      rw [auxFluxW_def, auxFluxW_def, auxFluxW_def, auxFluxW_def, charSpeed2_def, charSpeed2_def]
      field_simp [hvMid.ne', h1m, h1p, hh_ne]; ring
    · have hγδ_ev : case6DeltaCurve σ vMid vPlus ε =ᶠ[𝓝 t]
          fun s ↦ case6PostDeltaX vMid vPlus ε (rescaledTime σ s) := by
        filter_upwards [hev_pos, hev1] with s hs hs1
        have hmax := max_eq_left ((rescaledTime_pos_iff hσ).mpr hs).le
        simp [case6DeltaCurve_def, hε, hmax, case6DeltaCurveTau_def, hv_lt, hs1.le]
      have hd_γδ : HasDerivAt (case6DeltaCurve σ vMid vPlus ε)
          (charSpeed2 (dampingFactor σ t) vPlus) t :=
        (hasDerivAt_case6PostDeltaX_rescaledTime hσ vMid vPlus ε t).congr_of_eventuallyEq hγδ_ev
      have hd_α : HasDerivAt (case6DeltaWeight σ wMinus vMid vPlus ε)
          (-σ t * case6DeltaWeight σ wMinus vMid vPlus ε t + wMinus * vPlus / (1 + vPlus)) t := by
        let c := wMinus * vPlus / (1 + vPlus)
        let C := 2 * ε * wMinus * vMid * ((1 + vPlus) / vPlus)
        have heq : case6DeltaWeight σ wMinus vMid vPlus ε =ᶠ[𝓝 t] fun s ↦
            C * dampingFactor σ s +
              dampingFactor σ s * c * (rescaledTime σ s - case6Tau1 vMid vPlus ε) := by
          filter_upwards [hev_pos, hev1] with s hs hs1
          have hmax := max_eq_left ((rescaledTime_pos_iff hσ).mpr hs).le
          simp [case6DeltaWeight_def, hε, hs.le, hmax, hv_lt, hs1.le, C, c]
        have h1 := ((hasDerivAt_dampingFactor hσ t).const_mul C).add
          (((hasDerivAt_dampingFactor hσ t).mul_const c).mul
            ((hasDerivAt_rescaledTime hσ t).sub_const (case6Tau1 vMid vPlus ε)))
        rw [heq.self_of_nhds]; refine (h1.congr_of_eventuallyEq heq).congr_deriv ?_
        dsimp only [C, c]; field_simp [hh_ne]; ring
      have hv_on_δ : case6SolV σ vMid vPlus ε (case6DeltaCurve σ vMid vPlus ε t) t =
          dampingFactor σ t * vPlus := by
        have hbr : vMid < vPlus ∧ case6Tau1 vMid vPlus ε ≤ max (rescaledTime σ t) 0 :=
          ⟨hv_lt, (max_eq_left hτ_pos.le).symm ▸ hgt1.le⟩
        simp [case6SolV_on_deltaCurve hvMid hv_lt.le hε t, hbr]
      have hγδ_t : case6DeltaCurve σ vMid vPlus ε t =
          case6PostDeltaX vMid vPlus ε (rescaledTime σ t) := hγδ_ev.self_of_nhds
      have hspeed_eq : charSpeed2 (dampingFactor σ t) vPlus =
          1 / (dampingFactor σ t +
            case6SolV σ vMid vPlus ε (case6DeltaCurve σ vMid vPlus ε t) t) := by
        rw [hv_on_δ, charSpeed2_def]; field_simp [h1p, hh_ne]
      let W₁ := vPlus * wMid / vMid
      have hord : ∀ᶠ s in 𝓝 t, case6PostDeltaX vMid vPlus ε (rescaledTime σ s) ≤
          contactCurve2 ε vPlus (rescaledTime σ s) :=
        Eventually.of_forall fun s ↦ (case6PostDeltaX_lt_contactCurve2 hvMid hvPlus hε _).le
      have hu : ∀ᶠ s in 𝓝 t, ∀ x : ℝ,
          x ≠ case6PostDeltaX vMid vPlus ε (rescaledTime σ s) →
          x ≠ contactCurve2 ε vPlus (rescaledTime σ s) →
          case6SolWReg σ wMinus vMid wMid vPlus wPlus ε x s =
            if x < case6PostDeltaX vMid vPlus ε (rescaledTime σ s) then
              dampingFactor σ s * wMinus
            else if x < contactCurve2 ε vPlus (rescaledTime σ s) then dampingFactor σ s * W₁
            else dampingFactor σ s * wPlus := by
        filter_upwards [hev1] with s hs1 x _ _
        exact (case6Sol_postInteraction hσ wMinus wMid wPlus hvMid hv_lt hε hs1.le).2.1
      have hd_bulk := hasDerivAt_slab_threeConst hσ (f := fW) hψ hsupp hw_int hg_int
        (hasDerivAt_case6PostDeltaX_rescaledTime hσ vMid vPlus ε t)
        (hasDerivAt_contactCurve2_rescaledTime hσ ε vPlus t) hord hu
        (Φ₀ := auxFluxW 0 wMinus) (Φ₁ := auxFluxW vPlus W₁) (Φ₂ := auxFluxW vPlus wPlus)
        fun x hx1 hx2 ↦ by
          dsimp only [fW]; rw [(hu.self_of_nhds) x hx1 hx2,
            (case6Sol_postInteraction hσ wMinus wMid wPlus hvMid hv_lt hε hgt1.le).1]
          by_cases h1 : x < case6PostDeltaX vMid vPlus ε (rescaledTime σ t)
          · simp only [h1, ↓reduceIte]
            simpa only [mul_zero] using langmuirFluxW_mul_eq hh_ne 0 wMinus
          · by_cases h2 : x < contactCurve2 ε vPlus (rescaledTime σ t) <;>
              simp only [h1, h2, ↓reduceIte] <;> exact langmuirFluxW_mul_eq hh_ne vPlus _
      refine (hd_bulk.add (hasDerivAt_curveDirac_pairing σ hψ hd_γδ hd_α)).congr_deriv ?_
      dsimp only [fW, W₁]; rw [← hspeed_eq, hγδ_t, add_assoc, add_assoc]
      congrm (∫ x : ℝ, _) + ?_
      rw [auxFluxW_def, auxFluxW_def, auxFluxW_def, charSpeed2_def]
      field_simp [h1p, hh_ne]; ring

/-- Global Cauchy weak-solution verification in Regime D1 (`vMinus = 0`, `0 < vMid ≤ vPlus`,
`0 < ε`). -/
theorem isCauchyWeakSolution_case6Sol {σ : ℝ → ℝ} (hσ : Continuous σ)
    (wMinus : ℝ) {vMid : ℝ} (wMid : ℝ) {vPlus : ℝ} (wPlus : ℝ) {ε : ℝ}
    (hvMid : 0 < vMid) (hv : vMid ≤ vPlus) (hε : 0 < ε) :
    IsCauchyWeakSolution σ (perturbedInitV 0 vMid vPlus ε)
      (perturbedInitW wMinus wMid wPlus ε) (case6SolV σ vMid vPlus ε)
      (case6SolWMeasure hσ wMinus wMid wPlus hvMid hv ε) :=
  isCauchyWeakSolution_of_cauchyIdentities hσ _ _
    (isLocallyBoundedOnHalfPlane_case6SolV hσ hvMid hv ε)
    (fun x t _ ↦ case6SolV_nonneg σ hvMid hv ε x t)
    (case6SolWMeasure hσ wMinus wMid wPlus hvMid hv ε)
    fun _ hψ hsupp ↦ ⟨case6_v_cauchy_eq hσ hvMid hv hε hψ hsupp,
      case6_w_cauchy_eq hσ wMinus wMid wPlus hvMid hv hε hψ hsupp⟩

/-- Global distributional weak-solution verification in Regime D1 (`vMinus = 0`, `0 < vMid ≤ vPlus`,
`0 < ε`). -/
theorem isDistributionalWeakSolution_case6Sol {σ : ℝ → ℝ} (hσ : Continuous σ)
    (wMinus : ℝ) {vMid : ℝ} (wMid : ℝ) {vPlus : ℝ} (wPlus : ℝ) {ε : ℝ}
    (hvMid : 0 < vMid) (hv : vMid ≤ vPlus) (hε : 0 < ε) :
    IsDistributionalWeakSolution σ (case6SolV σ vMid vPlus ε)
      (case6SolWMeasure hσ wMinus wMid wPlus hvMid hv ε) :=
  (isCauchyWeakSolution_case6Sol hσ wMinus wMid wPlus hvMid hv hε).isDistributionalWeakSolution

/-! ### 5. Asymptotic `L¹_loc` and `M_loc` Stability as `ε → 0⁺` in Regime D1 -/

private lemma tendsto_case6_curves_eps_zero {vMid vPlus τ : ℝ} (_hvPlus : 0 < vPlus) :
    Tendsto (fun ε ↦ case6Tau1 vMid vPlus ε) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun ε ↦ contactCurve2 (-ε) vMid τ) (𝓝[>] 0) (𝓝 (contactCurve2 0 vMid τ)) ∧
    Tendsto (fun ε ↦ contactCurve2 ε vPlus τ) (𝓝[>] 0) (𝓝 (contactCurve2 0 vPlus τ)) ∧
    Tendsto (fun ε ↦ case6PostDeltaX vMid vPlus ε τ) (𝓝[>] 0)
      (𝓝 (contactCurve2 0 vPlus τ)) := by
  have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hτ1 : Tendsto (fun ε ↦ case6Tau1 vMid vPlus ε) (𝓝[>] 0) (𝓝 0) := by
    simp_rw [case6Tau1_def]
    simpa using ((((tendsto_const_nhds (x := (2 : ℝ)).mul hid).mul_const _).mul_const
      _).div_const vPlus)
  have hx1 : Tendsto (fun ε ↦ case6X1 vPlus ε) (𝓝[>] 0) (𝓝 0) := by
    simp_rw [case6X1_def]; simpa using ((hid.mul_const _).div_const vPlus)
  refine ⟨hτ1, ?_, ?_, ?_⟩
  · simp_rw [contactCurve2_def]; simpa using hid.neg.add tendsto_const_nhds
  · simp_rw [contactCurve2_def]; simpa using hid.add tendsto_const_nhds
  · simp_rw [case6PostDeltaX_def]
    have hlim := hx1.add (((tendsto_const_nhds (x := τ)).sub hτ1).div_const (1 + vPlus))
    have heq : (0 : ℝ) + (τ - 0) / (1 + vPlus) = contactCurve2 0 vPlus τ := by
      rw [contactCurve2_def]; ring
    rwa [heq] at hlim

/-- Asymptotic stability of the Regime D1 (`vMinus = 0`, `0 < vMid ≤ vPlus`) perturbed Riemann
solution as `ε → 0⁺`:
1. `case6SolV` converges to `riemannSolV` in `L¹([-R, R] × [0, T])` for every `R, T ≥ 0`;
2. `case6SolVMeasure` converges to `riemannSolVMeasure` in `M_loc(ClosedUpperHalfPlane)`;
3. `case6SolWMeasure` converges to `riemannSolWMeasure` in `M_loc(ClosedUpperHalfPlane)`. -/
theorem tendsto_case6Sol_as_eps_zero {σ : ℝ → ℝ} (hσ : Continuous σ)
    (wMinus : ℝ) {vMid : ℝ} (wMid : ℝ) {vPlus : ℝ} (wPlus : ℝ)
    (hvMid : 0 < vMid) (hv : vMid ≤ vPlus) :
    (∀ R T : ℝ, 0 ≤ R → 0 ≤ T →
      Tendsto (fun ε ↦ ∫ t in Icc 0 T, ∫ x in Icc (-R) R,
        |case6SolV σ vMid vPlus ε x t - riemannSolV σ 0 vPlus x t|) (𝓝[>] 0) (𝓝 0)) ∧
    Tendsto (fun ε ↦ case6SolVMeasure hσ hvMid hv ε) (𝓝[>] 0)
      (𝓝 (riemannSolVMeasure hσ le_rfl (hvMid.trans_le hv).le)) ∧
    Tendsto (fun ε ↦ case6SolWMeasure hσ wMinus wMid wPlus hvMid hv ε) (𝓝[>] 0)
      (𝓝 (riemannSolWMeasure hσ 0 wMinus wPlus (hvMid.trans_le hv).le)) := by
  have hvPlus : 0 < vPlus := hvMid.trans_le hv
  have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  let γLim : Fin 1 → ℝ → ℝ := fun _ t ↦ contactCurve2 0 vPlus (rescaledTime σ t)
  have hγ_meas : ∀ k : Fin 1, Measurable (γLim k) := fun _ ↦
    ((continuous_contactCurve2_tau 0 vPlus).comp (continuous_rescaledTime hσ)).measurable
  have hunif_v : ∀ R T : ℝ, 0 ≤ R → 0 ≤ T → ∃ M : ℝ, 0 ≤ M ∧
      ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ x ∈ Icc (-R) R, ∀ t ∈ Icc 0 T,
        |case6SolV σ vMid vPlus ε x t| ≤ M := fun R T _ hT ↦ by
    obtain ⟨M, hM0, hM⟩ := exists_bound_dampingFactor_mul_compact hσ hvPlus.le R hT
    exact ⟨M, hM0, fun ε _ x hx t ht ↦ (abs_case6SolV_le σ hvMid hv ε x t).trans (hM x hx t ht)⟩
  have hunif_w : ∀ R T : ℝ, 0 ≤ R → 0 ≤ T → ∃ M : ℝ, 0 ≤ M ∧
      ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ x ∈ Icc (-R) R, ∀ t ∈ Icc 0 T,
        |case6SolWReg σ wMinus vMid wMid vPlus wPlus ε x t| ≤ M := fun R T _ hT ↦ by
    obtain ⟨M, hM0, hM⟩ := exists_bound_dampingFactor_mul_compact hσ
      ((abs_nonneg wMinus).trans (le_max_left |wMinus|
        (max |wMid| (max |wPlus| |vPlus * wMid / vMid|)))) R hT
    exact ⟨M, hM0, fun ε _ x hx t ht ↦
      (abs_case6SolWReg_le σ wMinus wMid wPlus ε x t).trans (hM x hx t ht)⟩
  have hpt_vw : ∀ x t : ℝ, 0 < t → (∀ k : Fin 1, x ≠ γLim k t) →
      Tendsto (fun ε ↦ case6SolV σ vMid vPlus ε x t) (𝓝[>] 0)
        (𝓝 (riemannSolV σ 0 vPlus x t)) ∧
      Tendsto (fun ε ↦ case6SolWReg σ wMinus vMid wMid vPlus wPlus ε x t) (𝓝[>] 0)
        (𝓝 (riemannSolWReg σ 0 wMinus vPlus wPlus x t)) := fun x t ht hne ↦ by
    have hτ_pos : 0 < rescaledTime σ t := (rescaledTime_pos_iff hσ).mpr ht
    have hne0 : x ≠ contactCurve2 0 vPlus (rescaledTime σ t) := hne 0
    obtain ⟨hτ1_lim, hc2m_lim, hc2p_lim, hpost_lim⟩ :=
      tendsto_case6_curves_eps_zero (vMid := vMid) (τ := rescaledTime σ t) hvPlus
    have hev_ε : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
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
    rcases hv.eq_or_lt with rfl | hv_lt
    · have hv_eq : (fun ε ↦ case6SolV σ vMid vMid ε x t) =ᶠ[𝓝[>] 0] fun ε ↦
          if x < contactCurve2 (-ε) vMid (rescaledTime σ t) then 0
          else dampingFactor σ t * vMid := by
        filter_upwards [hev_ε] with ε (hε : 0 < ε)
        simp only [case6SolV_def, hε, ↓reduceIte, max_eq_left hτ_pos.le, case6DeltaCurveTau_def,
          case6ShockCurveTau_def, lt_irrefl, false_and]
        by_cases h1 : x < contactCurve2 (-ε) vMid (rescaledTime σ t)
        · simp [h1]
        · simp [h1]
      have hw_eq : (fun ε ↦ case6SolWReg σ wMinus vMid wMid vMid wPlus ε x t) =ᶠ[𝓝[>] 0] fun ε ↦
          if x < contactCurve2 (-ε) vMid (rescaledTime σ t) then dampingFactor σ t * wMinus
          else if x < contactCurve2 ε vMid (rescaledTime σ t) then dampingFactor σ t * wMid
          else dampingFactor σ t * wPlus := by
        filter_upwards [hev_ε] with ε (hε : 0 < ε)
        by_cases h1 : x < contactCurve2 (-ε) vMid (rescaledTime σ t)
        · simp [case6SolWReg_def, hε, max_eq_left hτ_pos.le, case6DeltaCurveTau_def, h1]
        · by_cases h2 : x < contactCurve2 ε vMid (rescaledTime σ t) <;>
            simp [case6SolWReg_def, hε, max_eq_left hτ_pos.le, case6DeltaCurveTau_def,
              case6ShockCurveTau_def, h1, h2]
      have heq_ite : (if x < contactCurve2 0 vMid (rescaledTime σ t) then
            dampingFactor σ t * wMinus
          else if x < contactCurve2 0 vMid (rescaledTime σ t) then dampingFactor σ t * wMid
          else dampingFactor σ t * wPlus) =
            if x < contactCurve2 0 vMid (rescaledTime σ t) then dampingFactor σ t * wMinus
            else dampingFactor σ t * wPlus := by
        by_cases h1 : x < contactCurve2 0 vMid (rescaledTime σ t) <;> simp [h1]
      have hlim := tendsto_ite_lt_eps hc2m_lim hne0
        (fun _ ↦ tendsto_const_nhds (x := dampingFactor σ t * wMinus))
        (fun _ ↦ tendsto_ite_lt_eps hc2p_lim hne0
          (fun _ ↦ tendsto_const_nhds (x := dampingFactor σ t * wMid))
          (fun _ ↦ tendsto_const_nhds (x := dampingFactor σ t * wPlus)))
      rw [heq_ite] at hlim
      rw [hv_r, hw_r]
      exact ⟨(tendsto_ite_lt_eps hc2m_lim hne0 (fun _ ↦ tendsto_const_nhds)
          (fun _ ↦ tendsto_const_nhds)).congr' hv_eq.symm, hlim.congr' hw_eq.symm⟩
    · have hev_τ1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), case6Tau1 vMid vPlus ε < rescaledTime σ t :=
        hτ1_lim.eventually (Iio_mem_nhds hτ_pos)
      have hv_eq : (fun ε ↦ case6SolV σ vMid vPlus ε x t) =ᶠ[𝓝[>] 0] fun ε ↦
          if x < case6PostDeltaX vMid vPlus ε (rescaledTime σ t) then 0
          else dampingFactor σ t * vPlus := by
        filter_upwards [hev_ε, hev_τ1] with ε hε hs1
        exact (case6Sol_postInteraction hσ wMinus wMid wPlus hvMid hv_lt hε hs1.le).1
      have hw_eq : (fun ε ↦ case6SolWReg σ wMinus vMid wMid vPlus wPlus ε x t) =ᶠ[𝓝[>] 0] fun ε ↦
          if x < case6PostDeltaX vMid vPlus ε (rescaledTime σ t) then dampingFactor σ t * wMinus
          else if x < contactCurve2 ε vPlus (rescaledTime σ t) then
            dampingFactor σ t * (vPlus * wMid / vMid)
          else dampingFactor σ t * wPlus := by
        filter_upwards [hev_ε, hev_τ1] with ε hε hs1
        exact (case6Sol_postInteraction hσ wMinus wMid wPlus hvMid hv_lt hε hs1.le).2.1
      have heq_ite : (if x < contactCurve2 0 vPlus (rescaledTime σ t) then
            dampingFactor σ t * wMinus
          else if x < contactCurve2 0 vPlus (rescaledTime σ t) then
            dampingFactor σ t * (vPlus * wMid / vMid)
          else dampingFactor σ t * wPlus) =
            if x < contactCurve2 0 vPlus (rescaledTime σ t) then dampingFactor σ t * wMinus
            else dampingFactor σ t * wPlus := by
        by_cases h1 : x < contactCurve2 0 vPlus (rescaledTime σ t) <;> simp [h1]
      have hlim := tendsto_ite_lt_eps hpost_lim hne0
        (fun _ ↦ tendsto_const_nhds (x := dampingFactor σ t * wMinus))
        (fun _ ↦ tendsto_ite_lt_eps hc2p_lim hne0
          (fun _ ↦ tendsto_const_nhds (x := dampingFactor σ t * (vPlus * wMid / vMid)))
          (fun _ ↦ tendsto_const_nhds (x := dampingFactor σ t * wPlus)))
      rw [heq_ite] at hlim
      rw [hv_r, hw_r]
      exact ⟨(tendsto_ite_lt_eps hpost_lim hne0 (fun _ ↦ tendsto_const_nhds)
          (fun _ ↦ tendsto_const_nhds)).congr' hv_eq.symm, hlim.congr' hw_eq.symm⟩
  have hv_ae := ae_tendsto_of_pointwise_off_curves γLim hγ_meas fun x t ht hne ↦
    (hpt_vw x t ht hne).1
  have hw_ae := ae_tendsto_of_pointwise_off_curves γLim hγ_meas fun x t ht hne ↦
    (hpt_vw x t ht hne).2
  have hv_conv := tendsto_L1_compact_of_uniformBound_and_ae zero_lt_one
    (fun ε ↦ isLocallyBoundedOnHalfPlane_case6SolV hσ hvMid hv ε)
    (isLocallyBoundedOnHalfPlane_riemannSolV hσ le_rfl hvPlus.le) hunif_v hv_ae
  have hw_reg_conv := tendsto_L1_compact_of_uniformBound_and_ae zero_lt_one
    (fun ε ↦ isLocallyBoundedOnHalfPlane_case6SolWReg hσ wMinus wMid wPlus hvMid hv ε)
    (isLocallyBoundedOnHalfPlane_riemannSolWReg hσ 0 wMinus wPlus hvPlus.le) hunif_w hw_ae
  have hcurve_conv : Tendsto (fun ε ↦ radonOfSpacetimeCurve (Set.Ici 0)
      (case6DeltaCurve σ vMid vPlus ε) (case6DeltaWeight σ wMinus vMid vPlus ε)
      (isLocallyBoundedCurveWeight_case6Delta hσ wMinus hvMid hv ε)) (𝓝[>] 0)
      (𝓝 (radonOfSpacetimeCurve (Set.Ici 0)
        (fun t ↦ contactCurve2 0 vPlus (rescaledTime σ t))
        (riemannDeltaWeight σ 0 wMinus vPlus)
        (isLocallyBoundedCurveWeight_riemannDelta hσ 0 wMinus vPlus))) := by
    simp_rw [radonOfSpacetimeCurve_Ici_eq_Ioi]
    have hγ_pt : ∀ᵐ t : ℝ ∂volume, 0 < t →
        Tendsto (fun ε ↦ case6DeltaCurve σ vMid vPlus ε t) (𝓝[>] 0)
          (𝓝 (contactCurve2 0 vPlus (rescaledTime σ t))) :=
      Eventually.of_forall fun t ht ↦ by
        have hτ_pos : 0 < rescaledTime σ t := (rescaledTime_pos_iff hσ).mpr ht
        obtain ⟨hτ1_lim, hc2m_lim, _, hpost_lim⟩ :=
          tendsto_case6_curves_eps_zero (vMid := vMid) (τ := rescaledTime σ t) hvPlus
        rcases hv.eq_or_lt with rfl | hv_lt
        · have heq : (fun ε ↦ case6DeltaCurve σ vMid vMid ε t) =ᶠ[𝓝[>] 0]
              fun ε ↦ contactCurve2 (-ε) vMid (rescaledTime σ t) := by
            filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
            simp [case6DeltaCurve_def, hε, max_eq_left hτ_pos.le, case6DeltaCurveTau_def]
          exact hc2m_lim.congr' heq.symm
        · have hev_τ1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), case6Tau1 vMid vPlus ε < rescaledTime σ t :=
            hτ1_lim.eventually (Iio_mem_nhds hτ_pos)
          have heq : (fun ε ↦ case6DeltaCurve σ vMid vPlus ε t) =ᶠ[𝓝[>] 0]
              fun ε ↦ case6PostDeltaX vMid vPlus ε (rescaledTime σ t) := by
            filter_upwards [self_mem_nhdsWithin, hev_τ1] with ε (hε : 0 < ε) hs1
            simp [case6DeltaCurve_def, hε, max_eq_left hτ_pos.le, case6DeltaCurveTau_def, hv_lt,
              hs1.le]
          exact hpost_lim.congr' heq.symm
    have hunif_α : ∀ T : ℝ, 0 ≤ T → ∃ M : ℝ, 0 ≤ M ∧
        ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Ioi 0 ∩ Icc 0 T,
          |case6DeltaWeight σ wMinus vMid vPlus ε t| ≤ M := fun T _ ↦ by
      obtain ⟨Ch, hCh⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
        (continuous_dampingFactor hσ).continuousOn
      let Mh := max Ch 0; let τT := max (rescaledTime σ T) 0
      let B₀ := 2 * |wMinus| * vMid * ((1 + vPlus) / vPlus)
      have hMh0 : 0 ≤ Mh := le_max_right Ch 0
      have hτT0 : 0 ≤ τT := le_max_right _ _
      have hB₀0 : 0 ≤ B₀ := by positivity
      have hτ1_1_nn : 0 ≤ case6Tau1 vMid vPlus 1 := (case6Tau1_pos hvMid hvPlus zero_lt_one).le
      have hextra_nn : 0 ≤ Mh * |wMinus * vPlus / (1 + vPlus)| * (τT + case6Tau1 vMid vPlus 1) :=
        mul_nonneg (mul_nonneg hMh0 (abs_nonneg _)) (add_nonneg hτT0 hτ1_1_nn)
      refine ⟨B₀ * Mh + Mh * |wMinus * vPlus / (1 + vPlus)| * (τT + case6Tau1 vMid vPlus 1),
        add_nonneg (mul_nonneg hB₀0 hMh0) hextra_nn, fun ε hε t ht ↦ ?_⟩
      have hh_nn := dampingFactor_nonneg σ t
      have hh_le : dampingFactor σ t ≤ Mh :=
        ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hCh t ht.2)).trans
          (le_max_left Ch 0)
      have hτ_nn : 0 ≤ rescaledTime σ t := (rescaledTime_nonneg_iff hσ).mpr ht.1.le
      have hτ_le : rescaledTime σ t ≤ τT :=
        ((strictMono_rescaledTime hσ).monotone ht.2.2).trans (le_max_left _ _)
      have hτ1_le : case6Tau1 vMid vPlus ε ≤ case6Tau1 vMid vPlus 1 := by
        rw [case6Tau1_def, case6Tau1_def]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (by linarith [hε.2]) (by linarith)) (by linarith)) hvPlus.le
      have hB₀_eq : |2 * wMinus * vMid * ((1 + vPlus) / vPlus)| = B₀ := by
        dsimp only [B₀]; rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos,
          abs_of_pos hvMid, abs_of_pos (by positivity : 0 < (1 + vPlus) / vPlus)]
      simp only [case6DeltaWeight_def, hε.1, ht.1.le, and_self, max_eq_left hτ_nn, ↓reduceIte]
      split_ifs with hbr
      · refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [show 2 * ε * wMinus * vMid * ((1 + vPlus) / vPlus) * dampingFactor σ t =
              (2 * wMinus * vMid * ((1 + vPlus) / vPlus)) * ε * dampingFactor σ t by ring,
            abs_mul, abs_mul, abs_of_pos hε.1, abs_of_nonneg hh_nn, hB₀_eq]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hε.2 hB₀0 |>.trans_eq (mul_one _))
            hh_le hh_nn hB₀0
        · rw [abs_mul, abs_mul, abs_of_nonneg hh_nn]
          have habs_sub : |rescaledTime σ t - case6Tau1 vMid vPlus ε| ≤
              τT + case6Tau1 vMid vPlus 1 := by
            have h01 : 0 ≤ case6Tau1 vMid vPlus ε := (case6Tau1_pos hvMid hvPlus hε.1).le
            exact (abs_sub _ _).trans (add_le_add (by rw [abs_of_nonneg hτ_nn]; exact hτ_le)
              (by rw [abs_of_nonneg h01]; exact hτ1_le))
          exact mul_le_mul (mul_le_mul_of_nonneg_right hh_le (abs_nonneg _)) habs_sub
            (abs_nonneg _) (mul_nonneg hMh0 (abs_nonneg _))
      · have hτ1_gt : rescaledTime σ t < case6Tau1 vMid vPlus ε ∨ vPlus ≤ vMid := by
          by_contra hnot; push Not at hnot; exact hbr ⟨hnot.2, hnot.1⟩
        rcases hτ1_gt with hlt | hle
        · have hrew : dampingFactor σ t * (wMinus * vMid / (1 + vMid)) * rescaledTime σ t =
              (2 * wMinus * vMid * ((1 + vPlus) / vPlus)) * ε * dampingFactor σ t *
                (rescaledTime σ t / case6Tau1 vMid vPlus ε) := by
            rw [case6Tau1_def]
            have h1m : 1 + vMid ≠ 0 := by linarith
            have h1p : 1 + vPlus ≠ 0 := by linarith
            field_simp [hvPlus.ne', h1m, h1p, hε.1.ne']
          have hrat : rescaledTime σ t / case6Tau1 vMid vPlus ε ≤ 1 :=
            (div_le_one (case6Tau1_pos hvMid hvPlus hε.1)).mpr hlt.le
          have hrat_nn := div_nonneg hτ_nn (case6Tau1_pos hvMid hvPlus hε.1).le
          rw [hrew, abs_mul, abs_mul, abs_mul, abs_of_pos hε.1, abs_of_nonneg hh_nn,
            abs_of_nonneg hrat_nn, hB₀_eq]
          have h2 : B₀ * ε * dampingFactor σ t * (rescaledTime σ t / case6Tau1 vMid vPlus ε) ≤
              B₀ * 1 * Mh * 1 :=
            mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hε.2 hB₀0) hh_le hh_nn
              (mul_nonneg hB₀0 zero_le_one)) hrat hrat_nn (by positivity)
          linarith
        · have hveq : vMid = vPlus := le_antisymm hv hle
          rw [← hveq, abs_mul, abs_mul, abs_of_nonneg hh_nn, abs_of_nonneg hτ_nn]
          have h1 : dampingFactor σ t * |wMinus * vMid / (1 + vMid)| * rescaledTime σ t ≤
              Mh * |wMinus * vMid / (1 + vMid)| * (τT + case6Tau1 vMid vMid 1) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hh_le (abs_nonneg _))
              (hτ_le.trans (le_add_of_nonneg_right (case6Tau1_pos hvMid hvMid zero_lt_one).le))
              hτ_nn (mul_nonneg hMh0 (abs_nonneg _))
          linarith [mul_nonneg hB₀0 hMh0]
    have hα_pt : ∀ᵐ t : ℝ ∂volume, 0 < t →
        Tendsto (fun ε ↦ case6DeltaWeight σ wMinus vMid vPlus ε t) (𝓝[>] 0)
          (𝓝 (riemannDeltaWeight σ 0 wMinus vPlus t)) :=
      Eventually.of_forall fun t ht ↦ by
        have hτ_pos : 0 < rescaledTime σ t := (rescaledTime_pos_iff hσ).mpr ht
        rw [riemannDeltaWeight_of_deltaShock σ wMinus rfl hvPlus ht.le]
        rcases hv.eq_or_lt with rfl | hv_lt
        · have heq : (fun ε ↦ case6DeltaWeight σ wMinus vMid vMid ε t) =ᶠ[𝓝[>] 0]
              fun _ ↦ dampingFactor σ t * (wMinus * vMid / (1 + vMid)) * rescaledTime σ t := by
            filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
            simp [case6DeltaWeight_def, hε, ht.le, max_eq_left hτ_pos.le]
          exact tendsto_const_nhds.congr' heq.symm
        · have hτ1_lim := (tendsto_case6_curves_eps_zero (vMid := vMid) (τ := rescaledTime σ t)
            hvPlus).1
          have hev_τ1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), case6Tau1 vMid vPlus ε < rescaledTime σ t :=
            hτ1_lim.eventually (Iio_mem_nhds hτ_pos)
          have heq : (fun ε ↦ case6DeltaWeight σ wMinus vMid vPlus ε t) =ᶠ[𝓝[>] 0]
              fun ε ↦ 2 * ε * wMinus * vMid * ((1 + vPlus) / vPlus) * dampingFactor σ t +
                dampingFactor σ t * (wMinus * vPlus / (1 + vPlus)) *
                  (rescaledTime σ t - case6Tau1 vMid vPlus ε) := by
            filter_upwards [self_mem_nhdsWithin, hev_τ1] with ε (hε : 0 < ε) hs1
            simp [case6DeltaWeight_def, hε, ht.le, max_eq_left hτ_pos.le, hv_lt, hs1.le]
          have hlim : Tendsto (fun ε ↦
              2 * ε * wMinus * vMid * ((1 + vPlus) / vPlus) * dampingFactor σ t +
                dampingFactor σ t * (wMinus * vPlus / (1 + vPlus)) *
                  (rescaledTime σ t - case6Tau1 vMid vPlus ε)) (𝓝[>] 0)
              (𝓝 (dampingFactor σ t * (wMinus * vPlus / (1 + vPlus)) * rescaledTime σ t)) := by
            simpa using (((((tendsto_const_nhds.mul hid).mul_const _).mul_const _).mul_const
              _).mul_const _).add ((tendsto_const_nhds.mul (tendsto_const_nhds.sub hτ1_lim)))
          exact hlim.congr' heq.symm
    exact tendsto_radonOfSpacetimeCurve_of_pointwise zero_lt_one _ _ hunif_α hγ_pt hα_pt
  refine ⟨hv_conv.1, ?_, ?_⟩
  · simp_rw [case6SolVMeasure_def, riemannSolVMeasure_def]; exact hv_conv.2
  · simp_rw [case6SolWMeasure_def, riemannSolWMeasure_def]; exact hw_reg_conv.2.add hcurve_conv

end Papers.arxiv_2607_29029
