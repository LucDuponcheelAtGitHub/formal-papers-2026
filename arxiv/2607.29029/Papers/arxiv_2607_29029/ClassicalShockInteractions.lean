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

public import Papers.arxiv_2607_29029.ClassicalShockSolution

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Global Weak Solutions and Stability for Classical Right-Shock Interactions

Verifies the global Cauchy and distributional weak formulations for the unified explicit spacetime
solution `(classicalShockSolV, classicalShockSolWMeasure)` of the perturbed Riemann problem across
the entire classical right-shock regime `0 < vMinus`, `0 < vMid`, `vMid < vPlus` (`0 < ε`), and
proves simultaneous $L^1_{\mathrm{loc}}$ and signed Radon measure
$\mathcal{M}_{\mathrm{loc}}(\overline{\mathbb{R}_+^2})$ convergence to the unperturbed Riemann
solution `(riemannSolV, riemannSolWMeasure)` as $\epsilon \to 0^+$ under standard Lean axioms.

The unified solution covers all subregimes without gaps:
- **Case 1** (`0 < vMinus < vMid < vPlus`) and the equality boundary `0 < vMinus = vMid < vPlus`.
- **Case 2, Subcase 2.1** (`0 < vMid < vMinus < vPlus`), with curved shock penetration of
  $R_1^{(-)}$ followed by full overtaking at $\tau_{\ast 3}$.
- **Case 2, Subcase 2.2** (`0 < vMid < vPlus ≤ vMinus`, including `vPlus = vMinus`), with
  all-time curved shock penetration approaching the characteristic ray of `vPlus`.

## Main declarations

* `Papers.arxiv_2607_29029.isCauchyWeakSolution_classicalShockSol`,
  `Papers.arxiv_2607_29029.isDistributionalWeakSolution_classicalShockSol`: global Cauchy and
  distributional weak-solution theorems.
* `Papers.arxiv_2607_29029.tendsto_classicalShockSolW_L1_and_radon`,
  `Papers.arxiv_2607_29029.tendsto_classicalShockSolV_L1_and_radon`: simultaneous
  $L^1_{\mathrm{loc}}$ and $\mathcal{M}_{\mathrm{loc}}$ stability as $\epsilon \to 0^+$.

## Source correspondence

* Section 3 (Case 1) and Case 1 post-interaction solution (`main.tex`, line 367) — Case 1 global
  weak-solution verification and asymptotic/perturbation limits.
* Case 2 pre-interaction solution (`main.tex`, line 438), Eq. (19) — Case 2 (Subcases 2.1 and 2.2)
  global weak-solution verification and perturbation limits.
* Theorem 3.1 — existence of global distributional weak solutions and Radon / $L^1$
  stability as $\epsilon \to 0^+$ in the `0 < vMinus`, `0 < vMid`, `vMid < vPlus` regime.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_29029

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ContDiff Topology ENNReal

/-! ### 2. Global Cauchy and Distributional Weak Solution (`0 < ε`) -/

private noncomputable def tauExceptionFinset (σ : ℝ → ℝ) (τ₀ : ℝ) : Finset ℝ :=
  by classical exact if h : ∃ t > 0, rescaledTime σ t = τ₀ then {Classical.choose h} else ∅

private lemma rescaledTime_ne_of_notMem_tauExceptionFinset {σ : ℝ → ℝ} (hσ : Continuous σ)
    (τ₀ : ℝ) {t : ℝ} (ht : 0 < t) (hnot : t ∉ tauExceptionFinset σ τ₀) :
    rescaledTime σ t ≠ τ₀ := by
  classical
  intro heq
  have hex : ∃ s > 0, rescaledTime σ s = τ₀ := ⟨t, ht, heq⟩
  simp only [tauExceptionFinset, hex, ↓reduceDIte, Finset.mem_singleton] at hnot
  exact hnot ((strictMono_rescaledTime hσ).injective (heq.trans (Classical.choose_spec hex).2.symm))

private lemma eventually_lt_of_continuousAt {f : ℝ → ℝ} {t₀ c : ℝ} {S : Set ℝ}
    (hf : ContinuousAt f t₀) (h : f t₀ < c) : ∀ᶠ t in nhdsWithin t₀ S, f t < c :=
  nhdsWithin_le_nhds (hf.preimage_mem_nhds (Iio_mem_nhds h))

private lemma eventually_gt_of_continuousAt {f : ℝ → ℝ} {t₀ c : ℝ} {S : Set ℝ}
    (hf : ContinuousAt f t₀) (h : c < f t₀) : ∀ᶠ t in nhdsWithin t₀ S, c < f t :=
  nhdsWithin_le_nhds (hf.preimage_mem_nhds (Ioi_mem_nhds h))

private lemma eventually_not_lt_of_continuousAt {f : ℝ → ℝ} {t₀ c : ℝ} {S : Set ℝ}
    (hf : ContinuousAt f t₀) (h : c < f t₀) : ∀ᶠ t in nhdsWithin t₀ S, ¬ f t < c :=
  Filter.Eventually.mono (eventually_gt_of_continuousAt hf h) fun _ ht ↦ not_lt.mpr ht.le

private lemma tendsto_ite_lt_nhdsWithin {γ f g : ℝ → ℝ} {t₀ x a b : ℝ} {S : Set ℝ}
    (hγ : ContinuousAt γ t₀) (hne : x ≠ γ t₀)
    (hf : x < γ t₀ → Tendsto f (nhdsWithin t₀ S) (𝓝 a))
    (hg : γ t₀ < x → Tendsto g (nhdsWithin t₀ S) (𝓝 b)) :
    Tendsto (fun t ↦ if x < γ t then f t else g t) (nhdsWithin t₀ S)
      (𝓝 (if x < γ t₀ then a else b)) := by
  rcases hne.lt_or_gt with hlt | hgt
  · simp only [hlt, ↓reduceIte]
    exact (hf hlt).congr' ((eventually_gt_of_continuousAt hγ hlt).mono fun _ ht ↦ by simp [ht])
  · simp only [not_lt.mpr hgt.le, ↓reduceIte]
    exact (hg hgt).congr'
      ((eventually_lt_of_continuousAt hγ hgt).mono fun _ ht ↦ by simp [not_lt.mpr ht.le])

private lemma continuous_case2Curves_comp {σ : ℝ → ℝ} (hσ : Continuous σ)
    {vMinus vMid vPlus ε : ℝ} (hvMid : 0 < vMid) (hv1 : vMid < vMinus) (hv : vMid < vPlus)
    (hε : 0 < ε) :
    ContinuousOn (fun t ↦ case2RightOfRareCurve vMinus vMid vPlus ε (rescaledTime σ t))
        (Set.Ici 0) ∧
      ContinuousOn (fun t ↦ case2LeftOfRareCurve vMinus vMid vPlus ε (rescaledTime σ t))
        (Set.Ici 0) := by
  have hR : ContinuousOn (fun t ↦ case2RightOfRareCurve vMinus vMid vPlus ε (rescaledTime σ t))
      (Set.Ici 0) :=
    (continuousOn_case2RightOfRareCurve hvMid hv1 hv hε).comp
      (continuous_rescaledTime hσ).continuousOn fun t (ht : 0 ≤ t) ↦
        (rescaledTime_nonneg_iff hσ).mpr ht
  have hc : Continuous (fun t ↦ charCurve1 (-ε) vMinus (rescaledTime σ t)) :=
    (funext fun t ↦ charCurve1_def (-ε) vMinus (rescaledTime σ t)) ▸
      continuous_const.add ((continuous_rescaledTime hσ).div_const _)
  exact ⟨hR, (funext fun t ↦ case2LeftOfRareCurve_def vMinus vMid vPlus ε (rescaledTime σ t)) ▸
    ContinuousOn.inf hc.continuousOn hR⟩

private lemma tendsto_ite_tau_lt {τf : ℝ → ℝ} {t₀ τc : ℝ} {S : Set ℝ} {A B : ℝ → ℝ} {L : ℝ}
    (hcτ : ContinuousAt τf t₀)
    (hlt : τf t₀ < τc → Tendsto A (nhdsWithin t₀ S) (𝓝 L))
    (hgt : τc < τf t₀ → Tendsto B (nhdsWithin t₀ S) (𝓝 L))
    (heq : τf t₀ = τc → Tendsto A (nhdsWithin t₀ S) (𝓝 L) ∧ Tendsto B (nhdsWithin t₀ S) (𝓝 L)) :
    Tendsto (fun t ↦ if τf t < τc then A t else B t) (nhdsWithin t₀ S) (𝓝 L) := by
  rcases lt_trichotomy (τf t₀) τc with h | h | h
  · exact (hlt h).congr' ((eventually_lt_of_continuousAt hcτ h).mono fun _ ht ↦ by simp [ht])
  · rw [tendsto_iff_eventually]
    intro p hp
    filter_upwards [(heq h).1.eventually hp, (heq h).2.eventually hp] with t htA htB
    split_ifs <;> assumption
  · exact (hgt h).congr' ((eventually_not_lt_of_continuousAt hcτ h).mono fun _ ht ↦ by simp [ht])

private lemma tendsto_ite_lt_const {γ : ℝ → ℝ} {t₀ x : ℝ} (a b : ℝ) {S : Set ℝ}
    (hγ : ContinuousAt γ t₀) (hne : x ≠ γ t₀) :
    Tendsto (fun t ↦ if x < γ t then a else b) (nhdsWithin t₀ S)
      (𝓝 (if x < γ t₀ then a else b)) :=
  tendsto_ite_lt_nhdsWithin hγ hne (fun _ ↦ tendsto_const_nhds) (fun _ ↦ tendsto_const_nhds)

private lemma continuousOn_slice_classicalShockSolW {σ : ℝ → ℝ} (hσ : Continuous σ)
    {vMinus : ℝ} (wMinus : ℝ) {vMid : ℝ} (wMid : ℝ) {vPlus : ℝ} (wPlus : ℝ) {ε : ℝ}
    (hvMinus : 0 < vMinus) (hvMid : 0 < vMid) (hvPlus : vMid < vPlus) (hε : 0 < ε)
    {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hsupp : HasCompactSupport ψ) :
    ContinuousOn
      (fun t : ℝ ↦ ∫ x : ℝ,
        classicalShockSolW σ vMinus wMinus vMid wMid vPlus wPlus ε x t * ψ (x, t))
      (Set.Ici 0) := by
  classical
  have hvp : 0 < vPlus := hvMid.trans hvPlus
  refine continuousOn_sliceIntegral_of_tendsto_off_finite
    (isLocallyBoundedOnHalfPlane_classicalShockSolW hσ wMinus wMid wPlus hvMinus hvMid hvPlus ε)
    hψ.continuous hsupp fun t₀ (ht₀ : 0 ≤ t₀) ↦ ?_
  have hτ₀ : 0 ≤ rescaledTime σ t₀ := (rescaledTime_nonneg_iff hσ).mpr ht₀
  refine ⟨{shockCurve1 (-ε) vMinus vMid (rescaledTime σ t₀),
      contactCurve2 (-ε) vMid (rescaledTime σ t₀),
      shockCurve1 ε vMid vPlus (rescaledTime σ t₀),
      j2Star3Curve vMid vPlus ε (rescaledTime σ t₀),
      contactCurve2 ε vPlus (rescaledTime σ t₀),
      case1Shock3X vMinus vMid vPlus ε (rescaledTime σ t₀),
      case2LeftOfRareCurve vMinus vMid vPlus ε (rescaledTime σ t₀),
      case2RightOfRareCurve vMinus vMid vPlus ε (rescaledTime σ t₀)}, fun x hxF ↦ ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or, ← ne_eq] at hxF
  rcases hxF with ⟨hne_s1, hne_c1, hne_sr, hne_j3, hne_c2, hne_s3, hne_L, hne_R⟩
  have hh := (continuous_dampingFactor hσ).continuousAt (x := t₀)
  have hcτ := (continuous_rescaledTime hσ).continuousAt (x := t₀)
  have hs1 := (hasDerivAt_shockCurve1_rescaledTime hσ (-ε) vMinus vMid t₀).continuousAt
  have hc1 := (hasDerivAt_contactCurve2_rescaledTime hσ (-ε) vMid t₀).continuousAt
  have hsr := (hasDerivAt_shockCurve1_rescaledTime hσ ε vMid vPlus t₀).continuousAt
  have hj3 := (hasDerivAt_j2Star3Curve_rescaledTime hσ vMid vPlus ε t₀).continuousAt
  have hc2 := (hasDerivAt_contactCurve2_rescaledTime hσ ε vPlus t₀).continuousAt
  have hs3 := (hasDerivAt_case1Shock3X_rescaledTime hσ vMinus vMid vPlus ε t₀).continuousAt
  have hsol_eq : ∀ᶠ t in nhdsWithin t₀ (Set.Ici 0),
      classicalShockSolW σ vMinus wMinus vMid wMid vPlus wPlus ε x t =
        dampingFactor σ t *
          classicalShockAuxW vMinus wMinus vMid wMid vPlus wPlus ε x (rescaledTime σ t) :=
    Filter.Eventually.mono self_mem_nhdsWithin fun t (ht : 0 ≤ t) ↦ by
      simp [classicalShockSolW_def, hε, ht]
  rw [show classicalShockSolW σ vMinus wMinus vMid wMid vPlus wPlus ε x t₀ =
      dampingFactor σ t₀ *
        classicalShockAuxW vMinus wMinus vMid wMid vPlus wPlus ε x (rescaledTime σ t₀) by
    simp [classicalShockSolW_def, hε, ht₀], tendsto_congr' hsol_eq]
  refine Tendsto.mul hh.continuousWithinAt ?_
  change Tendsto
    (fun t ↦ classicalShockAuxW vMinus wMinus vMid wMid vPlus wPlus ε x (rescaledTime σ t))
    (nhdsWithin t₀ (Set.Ici 0))
    (𝓝 (classicalShockAuxW vMinus wMinus vMid wMid vPlus wPlus ε x (rescaledTime σ t₀)))
  let F3 (wS3 τ : ℝ) : ℝ :=
    if x < j2Star3Curve vMid vPlus ε τ then wS3
    else if x < contactCurve2 ε vPlus τ then intermW2 vMid wMid vPlus else wPlus
  let Fpre1 (wL τ : ℝ) : ℝ :=
    if x < contactCurve2 (-ε) vMid τ then wL
    else if x < shockCurve1 ε vMid vPlus τ then wMid
    else if x < contactCurve2 ε vPlus τ then intermW2 vMid wMid vPlus else wPlus
  let Fmid (wL wS3 τ : ℝ) : ℝ :=
    if x < shockCurve1 ε vMid vPlus τ then wL else F3 wS3 τ
  have htail3 (wS3 : ℝ) : Tendsto (fun t ↦ F3 wS3 (rescaledTime σ t)) (nhdsWithin t₀ (Set.Ici 0))
      (𝓝 (F3 wS3 (rescaledTime σ t₀))) :=
    tendsto_ite_lt_nhdsWithin hj3 hne_j3 (fun _ ↦ tendsto_const_nhds)
      (fun _ ↦ tendsto_ite_lt_const _ _ hc2 hne_c2)
  have htail_pre1 (wL : ℝ) : Tendsto (fun t ↦ Fpre1 wL (rescaledTime σ t))
      (nhdsWithin t₀ (Set.Ici 0)) (𝓝 (Fpre1 wL (rescaledTime σ t₀))) :=
    tendsto_ite_lt_nhdsWithin hc1 hne_c1 (fun _ ↦ tendsto_const_nhds)
      (fun _ ↦ tendsto_ite_lt_nhdsWithin hsr hne_sr (fun _ ↦ tendsto_const_nhds)
        (fun _ ↦ tendsto_ite_lt_const _ _ hc2 hne_c2))
  have htail_mid (wL wS3 : ℝ) : Tendsto (fun t ↦ Fmid wL wS3 (rescaledTime σ t))
      (nhdsWithin t₀ (Set.Ici 0)) (𝓝 (Fmid wL wS3 (rescaledTime σ t₀))) :=
    tendsto_ite_lt_nhdsWithin hsr hne_sr (fun _ ↦ tendsto_const_nhds) (fun _ ↦ htail3 wS3)
  have heq_at_tau1 (wL wS3 : ℝ) (h1 : rescaledTime σ t₀ = shockRightTau1 vMid vPlus ε) :
      Fpre1 wL (rescaledTime σ t₀) = Fmid wL wS3 (rescaledTime σ t₀) := by
    dsimp only [Fpre1, Fmid, F3]
    rw [h1, contactCurve2_at_shockRightTau1 ε (by linarith) hvp,
      shockCurve1_at_shockRightTau1 ε (by linarith) hvp, j2Star3Curve_at_tau1]
    split_ifs <;> rfl
  simp_rw [classicalShockAuxW_def]
  rcases lt_trichotomy vMinus vMid with hlt | rfl | hgt
  · simp only [hlt, ↓reduceIte]
    have hτ12 := shockRightTau1_lt_case1Tau2 (vMid := vMid) hvMinus (by linarith)
      (hlt.trans hvPlus) hε
    let w1 := intermW1 vMinus wMinus vMid; let w3 := intermW3 vMinus wMinus vPlus
    let FC1 (τ : ℝ) : ℝ := if τ < case1Tau2 vMinus vMid vPlus ε then
        if x < shockCurve1 (-ε) vMinus vMid τ then wMinus else Fmid w1 w3 τ
      else if x < case1Shock3X vMinus vMid vPlus ε τ then wMinus else F3 w3 τ
    have hA := tendsto_ite_lt_nhdsWithin (f := fun _ ↦ wMinus) (a := wMinus) hs1 hne_s1
      (fun _ ↦ tendsto_const_nhds) (fun _ ↦ htail_pre1 w1)
    have hM := tendsto_ite_lt_nhdsWithin (f := fun _ ↦ wMinus) (a := wMinus) hs1 hne_s1
      (fun _ ↦ tendsto_const_nhds) (fun _ ↦ htail_mid w1 w3)
    have hP := tendsto_ite_lt_nhdsWithin (f := fun _ ↦ wMinus) (a := wMinus) hs3 hne_s3
      (fun _ ↦ tendsto_const_nhds) (fun _ ↦ htail3 w3)
    have hB : Tendsto (fun t ↦ FC1 (rescaledTime σ t)) (nhdsWithin t₀ (Set.Ici 0))
        (𝓝 (FC1 (rescaledTime σ t₀))) := by
      refine tendsto_ite_tau_lt hcτ (fun h ↦ by simpa [FC1, h] using hM)
        (fun h ↦ by simpa [FC1, not_lt.mpr h.le] using hP) fun h ↦ ?_
      have heq2 : (if x < shockCurve1 (-ε) vMinus vMid (rescaledTime σ t₀) then wMinus
          else Fmid w1 w3 (rescaledTime σ t₀)) =
        (if x < case1Shock3X vMinus vMid vPlus ε (rescaledTime σ t₀) then wMinus
          else F3 w3 (rescaledTime σ t₀)) := by
        dsimp only [Fmid, F3]
        rw [h, shockCurve1_minus_at_case1Tau2, shockCurve1_star1_at_case1Tau2 ε
          (by linarith) (by linarith) (hlt.trans hvPlus), case1Shock3X_at_tau2]
        split_ifs <;> rfl
      exact ⟨by rw [heq2] at hM; simpa [FC1, h] using hM, by simpa [FC1, h] using hP⟩
    refine tendsto_ite_tau_lt hcτ (fun h ↦ by simp only [h, ↓reduceIte]; exact hA)
      (fun h ↦ by simp only [not_lt.mpr h.le, ↓reduceIte]; exact hB) fun h ↦ ?_
    have hlt2 : rescaledTime σ t₀ < case1Tau2 vMinus vMid vPlus ε := h ▸ hτ12
    rw [heq_at_tau1 w1 w3 h] at hA
    exact ⟨by simp only [not_lt.mpr h.ge, hlt2, ↓reduceIte]; exact hA,
      by simp only [not_lt.mpr h.ge, ↓reduceIte]; exact hB⟩
  · simp only [lt_irrefl, ↓reduceIte]
    refine tendsto_ite_tau_lt hcτ (fun h ↦ by simp only [h, ↓reduceIte]; exact htail_pre1 wMinus)
      (fun h ↦ by
        simp only [not_lt.mpr h.le, ↓reduceIte]
        exact htail_mid wMinus (intermW3 vMinus wMinus vPlus))
      fun h ↦ ⟨?_, by
        simp only [not_lt.mpr h.ge, ↓reduceIte]
        exact htail_mid wMinus (intermW3 vMinus wMinus vPlus)⟩
    have hpre := htail_pre1 wMinus
    rw [heq_at_tau1 wMinus (intermW3 vMinus wMinus vPlus) h] at hpre
    simp only [not_lt.mpr h.ge, ↓reduceIte]; exact hpre
  · obtain ⟨hcR, hcL⟩ := continuous_case2Curves_comp hσ hvMid hgt hvPlus hε
    simp only [not_lt.mpr hgt.le, hgt.ne', ↓reduceIte]
    rcases hne_L.lt_or_gt with hx_ltL | hx_gtL
    · simp only [hx_ltL, ↓reduceIte]
      exact tendsto_const_nhds.congr' (Filter.Eventually.mono
        ((hcL t₀ ht₀).preimage_mem_nhdsWithin (Ioi_mem_nhds hx_ltL)) fun _ (ht : x < _) ↦ by
          simp [ht])
    · simp only [not_lt.mpr hx_gtL.le, ↓reduceIte]
      have hev_notL := Filter.Eventually.mono
        ((hcL t₀ ht₀).preimage_mem_nhdsWithin (Iio_mem_nhds hx_gtL))
        fun _ ht ↦ not_lt.mpr ht.le
      rcases hne_R.lt_or_gt with hx_ltR | hx_gtR
      · simp only [hx_ltR, ↓reduceIte]
        have hev_ltR : ∀ᶠ t in nhdsWithin t₀ (Set.Ici 0),
            x < case2RightOfRareCurve vMinus vMid vPlus ε (rescaledTime σ t) :=
          Filter.Eventually.mono ((hcR t₀ ht₀).preimage_mem_nhdsWithin (Ioi_mem_nhds hx_ltR))
            fun _ ht ↦ ht
        obtain ⟨_, hx_eps, _, _⟩ :=
          rarefactionStateV_bounds_in_case2Fan hvMid hgt hvPlus hε hτ₀ hx_gtL.le hx_ltR
        have hcont_r : ContinuousAt
            (fun t ↦ wMinus / vMinus * rarefactionStateV (-ε) x (rescaledTime σ t)) t₀ := by
          have hfn : (fun t ↦ rarefactionStateV (-ε) x (rescaledTime σ t)) =
              fun t ↦ Real.sqrt (rescaledTime σ t / (x - (-ε))) - 1 :=
            funext fun t ↦ rarefactionStateV_def (-ε) x (rescaledTime σ t)
          exact continuousAt_const.mul (hfn ▸
            (((hcτ.div continuousAt_const (sub_pos.mpr hx_eps).ne').sqrt).sub continuousAt_const))
        exact hcont_r.continuousWithinAt.congr'
          ((hev_notL.and hev_ltR).mono fun _ ⟨h1, h2⟩ ↦ by simp [h1, h2])
      · simp only [not_lt.mpr hx_gtR.le, ↓reduceIte]
        have hev_notR := Filter.Eventually.mono
          ((hcR t₀ ht₀).preimage_mem_nhdsWithin (Iio_mem_nhds hx_gtR))
          fun _ ht ↦ not_lt.mpr ht.le
        have hτ12 := shockRightTau1_lt_case2Tau2 hvMid hvPlus hε
        let w1 := intermW1 vMinus wMinus vMid; let w3 := intermW3 vMinus wMinus vPlus
        let FC2 (τ : ℝ) : ℝ := if τ < case2Tau2 vMid vPlus ε then Fmid w1 w3 τ else F3 w3 τ
        have hM2 := htail_mid w1 w3; have hP2 := htail3 w3; have hA2 := htail_pre1 w1
        have hB : Tendsto (fun t ↦ FC2 (rescaledTime σ t)) (nhdsWithin t₀ (Set.Ici 0))
            (𝓝 (FC2 (rescaledTime σ t₀))) := by
          refine tendsto_ite_tau_lt hcτ (fun h ↦ by simp only [FC2, h, ↓reduceIte]; exact hM2)
            (fun h ↦ by simp only [FC2, not_lt.mpr h.le, ↓reduceIte]; exact hP2) fun h ↦ ?_
          have hsr_gt : shockCurve1 ε vMid vPlus (rescaledTime σ t₀) < x := by
            have hR_at : case2RightOfRareCurve vMinus vMid vPlus ε (rescaledTime σ t₀) =
                case2X2 vMid vPlus ε := by
              rw [h, case2RightOfRareCurve_def]; simp only [lt_irrefl, ↓reduceIte]
              split_ifs with hv2
              · exact absurd hv2.2 (not_le.mpr (case2Tau2_lt_case2Tau3 hvMid hgt hv2.1 hε))
              · exact case2PenetrationX_at_tau2 (by linarith) hvPlus hε.le
            rwa [h, shockCurve1_at_case2Tau2 ε (by linarith) hvPlus, ← hR_at]
          have hnsr : ¬ x < shockCurve1 ε vMid vPlus (rescaledTime σ t₀) := not_lt.mpr hsr_gt.le
          exact ⟨by simp only [Fmid, hnsr, ↓reduceIte] at hM2
                    simp only [FC2, not_lt.mpr h.ge, ↓reduceIte]; exact hM2,
            by simp only [FC2, not_lt.mpr h.ge, ↓reduceIte]; exact hP2⟩
        refine (tendsto_ite_tau_lt (τc := shockRightTau1 vMid vPlus ε) hcτ
          (fun h ↦ by simp only [h, ↓reduceIte]; exact hA2)
          (fun h ↦ by simp only [not_lt.mpr h.le, ↓reduceIte]; exact hB)
          fun h ↦ ?_).congr' ((hev_notL.and hev_notR).mono fun _ ⟨h1, h2⟩ ↦ by
            simp only [h1, h2, ↓reduceIte]; rfl)
        have hlt2 : rescaledTime σ t₀ < case2Tau2 vMid vPlus ε := h ▸ hτ12
        rw [heq_at_tau1 w1 w3 h] at hA2
        exact ⟨by simp only [not_lt.mpr h.ge, hlt2, ↓reduceIte]; exact hA2,
          by simp only [not_lt.mpr h.ge, ↓reduceIte]; exact hB⟩

private lemma shockSupport_vanish {σ : ℝ → ℝ} (u f : ℝ → ℝ → ℝ) {ψ : ℝ × ℝ → ℝ}
    (hsupp : HasCompactSupport ψ) :
    ∃ T₀ > 0, ∀ t ≥ T₀, (∫ x : ℝ, u x t * ψ (x, t) = 0) ∧
      (∫ x : ℝ, (u x t * partialT ψ x t + f x t * partialX ψ x t -
        σ t * u x t * ψ (x, t)) = 0) := by
  obtain ⟨_, T, _, hT, hbox⟩ := exists_box_of_hasCompactSupport_prod hsupp
  refine ⟨T + 1, by linarith, fun t ht ↦ ?_⟩
  have hnot : t ∉ Icc (-T) T := fun h ↦ by linarith [h.2]
  have hz1 : ∀ x : ℝ, u x t * ψ (x, t) = 0 := fun x ↦ by rw [(hbox x t (Or.inr hnot)).1, mul_zero]
  have hz2 : ∀ x : ℝ, u x t * partialT ψ x t + f x t * partialX ψ x t -
      σ t * u x t * ψ (x, t) = 0 := fun x ↦ by
    obtain ⟨h1, h2, h3⟩ := hbox x t (Or.inr hnot); simp [h1, h2, h3]
  simp only [hz1, hz2, integral_zero, and_self]

private lemma integral_eq_sixSectors_of_ite {a b c d e : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hcd : c ≤ d) (hde : d ≤ e) {H H₀ H₁ H₂ H₃ H₄ H₅ : ℝ → ℝ} (hH : Integrable H)
    (heq : ∀ x, x ≠ a → x ≠ b → x ≠ c → x ≠ d → x ≠ e →
      H x = if x < a then H₀ x else if x < b then H₁ x else if x < c then H₂ x
        else if x < d then H₃ x else if x < e then H₄ x else H₅ x) :
    ∫ x : ℝ, H x = (∫ x in Set.Iic a, H₀ x) + (∫ x in Set.Ioc a b, H₁ x) +
      (∫ x in Set.Ioc b c, H₂ x) + (∫ x in Set.Ioc c d, H₃ x) +
      (∫ x in Set.Ioc d e, H₄ x) + ∫ x in Set.Ioi e, H₅ x := by
  let F : Finset ℝ := {a, b, c, d, e}
  have hnotF {x : ℝ} (hx : x ∉ (F : Set ℝ)) : x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d ∧ x ≠ e := by
    simpa [F, not_or] using hx
  have h01 := (intervalIntegral.integral_Iic_add_Ioi (b := a) hH.integrableOn hH.integrableOn).symm
  have h12 : ∫ x in Set.Ioi a, H x = (∫ x in Set.Ioc a b, H x) + ∫ x in Set.Ioi b, H x := by
    rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hH.integrableOn
      hH.integrableOn, Ioc_union_Ioi_eq_Ioi hab]
  have h23 : ∫ x in Set.Ioi b, H x = (∫ x in Set.Ioc b c, H x) + ∫ x in Set.Ioi c, H x := by
    rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hH.integrableOn
      hH.integrableOn, Ioc_union_Ioi_eq_Ioi hbc]
  have h34 : ∫ x in Set.Ioi c, H x = (∫ x in Set.Ioc c d, H x) + ∫ x in Set.Ioi d, H x := by
    rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hH.integrableOn
      hH.integrableOn, Ioc_union_Ioi_eq_Ioi hcd]
  have h45 : ∫ x in Set.Ioi d, H x = (∫ x in Set.Ioc d e, H x) + ∫ x in Set.Ioi e, H x := by
    rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hH.integrableOn
      hH.integrableOn, Ioc_union_Ioi_eq_Ioi hde]
  have s0 : ∫ x in Set.Iic a, H x = ∫ x in Set.Iic a, H₀ x :=
    setIntegral_congr_off_finite measurableSet_Iic F fun x ⟨hx, hxF⟩ ↦ by
      obtain ⟨n0, n1, n2, n3, n4⟩ := hnotF hxF
      rw [heq x n0 n1 n2 n3 n4]; simp [lt_of_le_of_ne hx n0]
  have s1 : ∫ x in Set.Ioc a b, H x = ∫ x in Set.Ioc a b, H₁ x :=
    setIntegral_congr_off_finite measurableSet_Ioc F fun x ⟨hx, hxF⟩ ↦ by
      obtain ⟨n0, n1, n2, n3, n4⟩ := hnotF hxF
      rw [heq x n0 n1 n2 n3 n4]; simp [not_lt.mpr hx.1.le, lt_of_le_of_ne hx.2 n1]
  have s2 : ∫ x in Set.Ioc b c, H x = ∫ x in Set.Ioc b c, H₂ x :=
    setIntegral_congr_off_finite measurableSet_Ioc F fun x ⟨hx, hxF⟩ ↦ by
      obtain ⟨n0, n1, n2, n3, n4⟩ := hnotF hxF
      rw [heq x n0 n1 n2 n3 n4]
      simp [not_lt.mpr (hab.trans hx.1.le), not_lt.mpr hx.1.le, lt_of_le_of_ne hx.2 n2]
  have s3 : ∫ x in Set.Ioc c d, H x = ∫ x in Set.Ioc c d, H₃ x :=
    setIntegral_congr_off_finite measurableSet_Ioc F fun x ⟨hx, hxF⟩ ↦ by
      obtain ⟨n0, n1, n2, n3, n4⟩ := hnotF hxF
      rw [heq x n0 n1 n2 n3 n4]
      simp [not_lt.mpr ((hab.trans hbc).trans hx.1.le), not_lt.mpr (hbc.trans hx.1.le),
        not_lt.mpr hx.1.le, lt_of_le_of_ne hx.2 n3]
  have s4 : ∫ x in Set.Ioc d e, H x = ∫ x in Set.Ioc d e, H₄ x :=
    setIntegral_congr_off_finite measurableSet_Ioc F fun x ⟨hx, hxF⟩ ↦ by
      obtain ⟨n0, n1, n2, n3, n4⟩ := hnotF hxF
      rw [heq x n0 n1 n2 n3 n4]
      simp [not_lt.mpr (((hab.trans hbc).trans hcd).trans hx.1.le),
        not_lt.mpr ((hbc.trans hcd).trans hx.1.le), not_lt.mpr (hcd.trans hx.1.le),
        not_lt.mpr hx.1.le, lt_of_le_of_ne hx.2 n4]
  have s5 : ∫ x in Set.Ioi e, H x = ∫ x in Set.Ioi e, H₅ x :=
    setIntegral_congr_off_finite measurableSet_Ioi F fun x ⟨hx, hxF⟩ ↦ by
      obtain ⟨n0, n1, n2, n3, n4⟩ := hnotF hxF
      rw [heq x n0 n1 n2 n3 n4]
      simp [not_lt.mpr ((((hab.trans hbc).trans hcd).trans hde).trans hx.le),
        not_lt.mpr (((hbc.trans hcd).trans hde).trans hx.le),
        not_lt.mpr ((hcd.trans hde).trans hx.le),
        not_lt.mpr (hde.trans hx.le), not_lt.mpr hx.le]
  rw [h01, h12, h23, h34, h45, s0, s1, s2, s3, s4, s5]; ring

private lemma hasDerivAt_fiveCurve_constSlab {σ : ℝ → ℝ} (hσ : Continuous σ)
    {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hsupp : HasCompactSupport ψ)
    {u f : ℝ → ℝ → ℝ} {t : ℝ}
    (hu_int : ∀ s, Integrable (fun x ↦ u x s * ψ (x, s)))
    (hg_int : Integrable (fun x ↦ u x t * partialT ψ x t + f x t * partialX ψ x t -
      σ t * u x t * ψ (x, t)))
    {γ₀ γ₁ γ₂ γ₃ γ₄ : ℝ → ℝ} {γ₀' γ₁' γ₂' γ₃' γ₄' U₀ U₁ U₂ U₃ U₄ U₅ Φ₀ Φ₁ Φ₂ Φ₃ Φ₄ Φ₅ : ℝ}
    (hd₀ : HasDerivAt γ₀ γ₀' t) (hd₁ : HasDerivAt γ₁ γ₁' t) (hd₂ : HasDerivAt γ₂ γ₂' t)
    (hd₃ : HasDerivAt γ₃ γ₃' t) (hd₄ : HasDerivAt γ₄ γ₄' t)
    (h01 : ∀ᶠ s in 𝓝 t, γ₀ s ≤ γ₁ s) (h12 : ∀ᶠ s in 𝓝 t, γ₁ s ≤ γ₂ s)
    (h23 : ∀ᶠ s in 𝓝 t, γ₂ s ≤ γ₃ s) (h34 : ∀ᶠ s in 𝓝 t, γ₃ s ≤ γ₄ s)
    (hu_eq : ∀ᶠ s in 𝓝 t, ∀ x, x ≠ γ₀ s → x ≠ γ₁ s → x ≠ γ₂ s → x ≠ γ₃ s → x ≠ γ₄ s →
      u x s = dampingFactor σ s *
        (if x < γ₀ s then U₀ else if x < γ₁ s then U₁ else if x < γ₂ s then U₂
         else if x < γ₃ s then U₃ else if x < γ₄ s then U₄ else U₅))
    (hf_eq : ∀ x, x ≠ γ₀ t → x ≠ γ₁ t → x ≠ γ₂ t → x ≠ γ₃ t → x ≠ γ₄ t →
      f x t = if x < γ₀ t then Φ₀ else if x < γ₁ t then Φ₁ else if x < γ₂ t then Φ₂
        else if x < γ₃ t then Φ₃ else if x < γ₄ t then Φ₄ else Φ₅)
    (hrh₀ : Φ₁ - Φ₀ = (dampingFactor σ t * U₁ - dampingFactor σ t * U₀) * γ₀')
    (hrh₁ : Φ₂ - Φ₁ = (dampingFactor σ t * U₂ - dampingFactor σ t * U₁) * γ₁')
    (hrh₂ : Φ₃ - Φ₂ = (dampingFactor σ t * U₃ - dampingFactor σ t * U₂) * γ₂')
    (hrh₃ : Φ₄ - Φ₃ = (dampingFactor σ t * U₄ - dampingFactor σ t * U₃) * γ₃')
    (hrh₄ : Φ₅ - Φ₄ = (dampingFactor σ t * U₅ - dampingFactor σ t * U₄) * γ₄') :
    HasDerivAt (fun s ↦ ∫ x : ℝ, u x s * ψ (x, s))
      (∫ x : ℝ, (u x t * partialT ψ x t + f x t * partialX ψ x t - σ t * u x t * ψ (x, t))) t := by
  have hS_split : ∀ᶠ s in 𝓝 t, (∫ x : ℝ, u x s * ψ (x, s)) =
      (∫ x in Set.Iic (γ₀ s), (dampingFactor σ s * U₀) * ψ (x, s)) +
      (∫ x in Set.Ioc (γ₀ s) (γ₁ s), (dampingFactor σ s * U₁) * ψ (x, s)) +
      (∫ x in Set.Ioc (γ₁ s) (γ₂ s), (dampingFactor σ s * U₂) * ψ (x, s)) +
      (∫ x in Set.Ioc (γ₂ s) (γ₃ s), (dampingFactor σ s * U₃) * ψ (x, s)) +
      (∫ x in Set.Ioc (γ₃ s) (γ₄ s), (dampingFactor σ s * U₄) * ψ (x, s)) +
      ∫ x in Set.Ioi (γ₄ s), (dampingFactor σ s * U₅) * ψ (x, s) := by
    filter_upwards [h01, h12, h23, h34, hu_eq] with s hs01 hs12 hs23 hs34 hsu
    exact integral_eq_sixSectors_of_ite hs01 hs12 hs23 hs34 (hu_int s) fun x n0 n1 n2 n3 n4 ↦ by
      rw [hsu x n0 n1 n2 n3 n4]; split_ifs <;> rfl
  have hg_split := integral_eq_sixSectors_of_ite h01.self_of_nhds h12.self_of_nhds
    h23.self_of_nhds h34.self_of_nhds hg_int
    (H₀ := fun x ↦ (dampingFactor σ t * U₀) * partialT ψ x t + Φ₀ * partialX ψ x t -
      σ t * (dampingFactor σ t * U₀) * ψ (x, t))
    (H₁ := fun x ↦ (dampingFactor σ t * U₁) * partialT ψ x t + Φ₁ * partialX ψ x t -
      σ t * (dampingFactor σ t * U₁) * ψ (x, t))
    (H₂ := fun x ↦ (dampingFactor σ t * U₂) * partialT ψ x t + Φ₂ * partialX ψ x t -
      σ t * (dampingFactor σ t * U₂) * ψ (x, t))
    (H₃ := fun x ↦ (dampingFactor σ t * U₃) * partialT ψ x t + Φ₃ * partialX ψ x t -
      σ t * (dampingFactor σ t * U₃) * ψ (x, t))
    (H₄ := fun x ↦ (dampingFactor σ t * U₄) * partialT ψ x t + Φ₄ * partialX ψ x t -
      σ t * (dampingFactor σ t * U₄) * ψ (x, t))
    (H₅ := fun x ↦ (dampingFactor σ t * U₅) * partialT ψ x t + Φ₅ * partialX ψ x t -
      σ t * (dampingFactor σ t * U₅) * ψ (x, t))
    fun x n0 n1 n2 n3 n4 ↦ by
      rw [hu_eq.self_of_nhds x n0 n1 n2 n3 n4, hf_eq x n0 n1 n2 n3 n4]; split_ifs <;> rfl
  have d0 := hasDerivAt_leftRay_const hσ hψ hsupp hd₀ (U₀ := U₀) (Φ₀ := Φ₀)
  have d1 := hasDerivAt_midSector_const hσ hψ hsupp hd₀ hd₁ (U₀ := U₁) (Φ₀ := Φ₁) h01
  have d2 := hasDerivAt_midSector_const hσ hψ hsupp hd₁ hd₂ (U₀ := U₂) (Φ₀ := Φ₂) h12
  have d3 := hasDerivAt_midSector_const hσ hψ hsupp hd₂ hd₃ (U₀ := U₃) (Φ₀ := Φ₃) h23
  have d4 := hasDerivAt_midSector_const hσ hψ hsupp hd₃ hd₄ (U₀ := U₄) (Φ₀ := Φ₄) h34
  have d5 := hasDerivAt_rightRay_const hσ hψ hsupp hd₄ (U₀ := U₅) (Φ₀ := Φ₅)
  rw [hg_split]
  refine (((((d0.add d1).add d2).add d3).add d4).add d5).congr_of_eventuallyEq hS_split
    |>.congr_deriv ?_
  linear_combination hrh₀ * ψ (γ₀ t, t) + hrh₁ * ψ (γ₁ t, t) + hrh₂ * ψ (γ₂ t, t) +
    hrh₃ * ψ (γ₃ t, t) + hrh₄ * ψ (γ₄ t, t)

private lemma hasDerivAt_rarePlusFour_slab {σ : ℝ → ℝ} (hσ : Continuous σ)
    {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hsupp : HasCompactSupport ψ)
    {u f : ℝ → ℝ → ℝ} {t ε vMinus r U₀ U₂ U₃ U₄ U₅ Φ₀ Φ₂ Φ₃ Φ₄ Φ₅ : ℝ} (ht : 0 < t)
    (hvMinus : 0 < vMinus)
    (hu_int : ∀ s, Integrable (fun x ↦ u x s * ψ (x, s)))
    (hg_int : Integrable (fun x ↦ u x t * partialT ψ x t + f x t * partialX ψ x t -
      σ t * u x t * ψ (x, t)))
    {γ₁ γ₂ γ₃ γ₄ : ℝ → ℝ} {γ₁' γ₂' γ₃' γ₄' : ℝ}
    (hd₁ : HasDerivAt γ₁ γ₁' t) (hd₂ : HasDerivAt γ₂ γ₂' t)
    (hd₃ : HasDerivAt γ₃ γ₃' t) (hd₄ : HasDerivAt γ₄ γ₄' t)
    (h01 : ∀ᶠ s in 𝓝 t, charCurve1 (-ε) vMinus (rescaledTime σ s) ≤ γ₁ s)
    (h12 : ∀ᶠ s in 𝓝 t, γ₁ s ≤ γ₂ s) (h23 : ∀ᶠ s in 𝓝 t, γ₂ s ≤ γ₃ s)
    (h34 : ∀ᶠ s in 𝓝 t, γ₃ s ≤ γ₄ s)
    (hu_eq : ∀ᶠ s in 𝓝 t, ∀ x, x ≠ charCurve1 (-ε) vMinus (rescaledTime σ s) →
      x ≠ γ₁ s → x ≠ γ₂ s → x ≠ γ₃ s → x ≠ γ₄ s →
      u x s = dampingFactor σ s *
        (if x < charCurve1 (-ε) vMinus (rescaledTime σ s) then U₀
         else if x < γ₁ s then r * rarefactionStateV (-ε) x (rescaledTime σ s)
         else if x < γ₂ s then U₂ else if x < γ₃ s then U₃
         else if x < γ₄ s then U₄ else U₅))
    (hf_eq : ∀ x, x ≠ charCurve1 (-ε) vMinus (rescaledTime σ t) →
      x ≠ γ₁ t → x ≠ γ₂ t → x ≠ γ₃ t → x ≠ γ₄ t →
      f x t = if x < charCurve1 (-ε) vMinus (rescaledTime σ t) then Φ₀
        else if x < γ₁ t then r * auxFluxV (rarefactionStateV (-ε) x (rescaledTime σ t))
        else if x < γ₂ t then Φ₂ else if x < γ₃ t then Φ₃
        else if x < γ₄ t then Φ₄ else Φ₅)
    (hrh₀ : r * vMinus = U₀ ∧ r * auxFluxV vMinus = Φ₀)
    (hrh₁ : Φ₂ - r * auxFluxV (rarefactionStateV (-ε) (γ₁ t) (rescaledTime σ t)) =
      (dampingFactor σ t * U₂ -
        dampingFactor σ t * (r * rarefactionStateV (-ε) (γ₁ t) (rescaledTime σ t))) * γ₁')
    (hrh₂ : Φ₃ - Φ₂ = (dampingFactor σ t * U₃ - dampingFactor σ t * U₂) * γ₂')
    (hrh₃ : Φ₄ - Φ₃ = (dampingFactor σ t * U₄ - dampingFactor σ t * U₃) * γ₃')
    (hrh₄ : Φ₅ - Φ₄ = (dampingFactor σ t * U₅ - dampingFactor σ t * U₄) * γ₄') :
    HasDerivAt (fun s ↦ ∫ x : ℝ, u x s * ψ (x, s))
      (∫ x : ℝ, (u x t * partialT ψ x t + f x t * partialX ψ x t - σ t * u x t * ψ (x, t))) t := by
  let γ₀ : ℝ → ℝ := fun s ↦ charCurve1 (-ε) vMinus (rescaledTime σ s)
  have hτ_pos : 0 < rescaledTime σ t := (rescaledTime_pos_iff hσ).mpr ht
  have hx₀ : -ε < γ₀ t := by
    dsimp only [γ₀]; rw [charCurve1_def]
    linarith [div_pos hτ_pos (sq_pos_of_pos (by linarith : 0 < 1 + vMinus))]
  have hd₀ := hasDerivAt_charCurve1_rescaledTime hσ (-ε) vMinus t
  have hS_split : ∀ᶠ s in 𝓝 t, (∫ x : ℝ, u x s * ψ (x, s)) =
      (∫ x in Set.Iic (γ₀ s), (dampingFactor σ s * U₀) * ψ (x, s)) +
      (∫ x in Set.Ioc (γ₀ s) (γ₁ s), (dampingFactor σ s *
        (r * rarefactionStateV (-ε) x (rescaledTime σ s))) * ψ (x, s)) +
      (∫ x in Set.Ioc (γ₁ s) (γ₂ s), (dampingFactor σ s * U₂) * ψ (x, s)) +
      (∫ x in Set.Ioc (γ₂ s) (γ₃ s), (dampingFactor σ s * U₃) * ψ (x, s)) +
      (∫ x in Set.Ioc (γ₃ s) (γ₄ s), (dampingFactor σ s * U₄) * ψ (x, s)) +
      ∫ x in Set.Ioi (γ₄ s), (dampingFactor σ s * U₅) * ψ (x, s) := by
    filter_upwards [h01, h12, h23, h34, hu_eq] with s hs01 hs12 hs23 hs34 hsu
    exact integral_eq_sixSectors_of_ite hs01 hs12 hs23 hs34 (hu_int s) fun x n0 n1 n2 n3 n4 ↦ by
      rw [hsu x n0 n1 n2 n3 n4]; split_ifs <;> rfl
  have hg_split := integral_eq_sixSectors_of_ite h01.self_of_nhds h12.self_of_nhds
    h23.self_of_nhds h34.self_of_nhds hg_int
    (H₀ := fun x ↦ (dampingFactor σ t * U₀) * partialT ψ x t + Φ₀ * partialX ψ x t -
      σ t * (dampingFactor σ t * U₀) * ψ (x, t))
    (H₁ := fun x ↦ (dampingFactor σ t * (r * rarefactionStateV (-ε) x (rescaledTime σ t))) *
        partialT ψ x t + (r * auxFluxV (rarefactionStateV (-ε) x (rescaledTime σ t))) *
        partialX ψ x t - σ t * (dampingFactor σ t *
        (r * rarefactionStateV (-ε) x (rescaledTime σ t))) * ψ (x, t))
    (H₂ := fun x ↦ (dampingFactor σ t * U₂) * partialT ψ x t + Φ₂ * partialX ψ x t -
      σ t * (dampingFactor σ t * U₂) * ψ (x, t))
    (H₃ := fun x ↦ (dampingFactor σ t * U₃) * partialT ψ x t + Φ₃ * partialX ψ x t -
      σ t * (dampingFactor σ t * U₃) * ψ (x, t))
    (H₄ := fun x ↦ (dampingFactor σ t * U₄) * partialT ψ x t + Φ₄ * partialX ψ x t -
      σ t * (dampingFactor σ t * U₄) * ψ (x, t))
    (H₅ := fun x ↦ (dampingFactor σ t * U₅) * partialT ψ x t + Φ₅ * partialX ψ x t -
      σ t * (dampingFactor σ t * U₅) * ψ (x, t))
    fun x n0 n1 n2 n3 n4 ↦ by
      rw [hu_eq.self_of_nhds x n0 n1 n2 n3 n4, hf_eq x n0 n1 n2 n3 n4]; split_ifs <;> rfl
  have d0 := hasDerivAt_leftRay_const hσ hψ hsupp hd₀ (U₀ := U₀) (Φ₀ := Φ₀)
  have d1 := hasDerivAt_midSector_rarefaction hσ hψ ht hx₀ hd₀ hd₁ (r := r) h01
  have d2 := hasDerivAt_midSector_const hσ hψ hsupp hd₁ hd₂ (U₀ := U₂) (Φ₀ := Φ₂) h12
  have d3 := hasDerivAt_midSector_const hσ hψ hsupp hd₂ hd₃ (U₀ := U₃) (Φ₀ := Φ₃) h23
  have d4 := hasDerivAt_midSector_const hσ hψ hsupp hd₃ hd₄ (U₀ := U₄) (Φ₀ := Φ₄) h34
  have d5 := hasDerivAt_rightRay_const hσ hψ hsupp hd₄ (U₀ := U₅) (Φ₀ := Φ₅)
  rw [hg_split]
  refine (((((d0.add d1).add d2).add d3).add d4).add d5).congr_of_eventuallyEq hS_split
    |>.congr_deriv ?_
  dsimp only [γ₀] at d1 ⊢
  rw [rarefactionStateV_charCurve1 (-ε) hvMinus.le hτ_pos, hrh₀.1, hrh₀.2]
  linear_combination hrh₁ * ψ (γ₁ t, t) + hrh₂ * ψ (γ₂ t, t) + hrh₃ * ψ (γ₃ t, t) +
    hrh₄ * ψ (γ₄ t, t)

private lemma rh_shock_w {h v₁ v₂ : ℝ} (w₁ : ℝ) (hh : 0 < h) (hv₁ : 0 < v₁) (hv₂ : -1 < v₂) :
    (auxFluxW v₂ (v₂ * w₁ / v₁) - auxFluxW v₁ w₁ =
      (h * (v₂ * w₁ / v₁) - h * w₁) * (1 / ((1 + v₁) * (1 + v₂) * h))) ∧
    (auxFluxW v₂ (v₂ * w₁ / v₁) - auxFluxW v₁ w₁ =
      (h * (v₂ * w₁ / v₁) - h * w₁) * (1 / ((1 + v₂) * (1 + v₁) * h))) := by
  have h2 := rankineHugoniot_langmuirFluxW_shock w₁ hh hv₁ hv₂
  rw [langmuirFluxW_mul_eq hh.ne', langmuirFluxW_mul_eq hh.ne'] at h2
  exact ⟨h2, by rw [mul_comm (1 + v₂) (1 + v₁)]; exact h2⟩

private lemma rh_contact_w {h : ℝ} (v w₁ w₂ : ℝ) (hh : 0 < h) :
    auxFluxW v w₂ - auxFluxW v w₁ = (h * w₂ - h * w₁) * charSpeed2 h v := by
  have h2 := rankineHugoniot_langmuirFluxW_contact v w₁ w₂ hh
  rw [langmuirFluxW_mul_eq hh.ne', langmuirFluxW_mul_eq hh.ne', ← charSpeed2_def] at h2
  exact h2

private lemma hasDerivAt_classicalShockW_slabs {σ : ℝ → ℝ} (hσ : Continuous σ)
    {vMinus : ℝ} (wMinus : ℝ) {vMid : ℝ} (wMid : ℝ) {vPlus : ℝ} (wPlus : ℝ) {ε t : ℝ}
    (hvMinus : 0 < vMinus) (hvMid : 0 < vMid) (hvPlus : vMid < vPlus) (hε : 0 < ε)
    {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hsupp : HasCompactSupport ψ) (ht : 0 < t)
    (hne1 : rescaledTime σ t ≠ shockRightTau1 vMid vPlus ε)
    (hne2_1 : rescaledTime σ t ≠ case1Tau2 vMinus vMid vPlus ε)
    (hne2_2 : rescaledTime σ t ≠ case2Tau2 vMid vPlus ε)
    (hne3 : rescaledTime σ t ≠ case2Tau3 vMinus vMid vPlus ε) :
    HasDerivAt
      (fun s ↦ ∫ x : ℝ,
        classicalShockSolW σ vMinus wMinus vMid wMid vPlus wPlus ε x s * ψ (x, s))
      (∫ x : ℝ,
        (classicalShockSolW σ vMinus wMinus vMid wMid vPlus wPlus ε x t * partialT ψ x t +
          langmuirFluxW (dampingFactor σ t) (classicalShockSolV σ vMinus vMid vPlus ε x t)
            (classicalShockSolW σ vMinus wMinus vMid wMid vPlus wPlus ε x t) * partialX ψ x t -
          σ t * classicalShockSolW σ vMinus wMinus vMid wMid vPlus wPlus ε x t * ψ (x, t))) t := by
  have hvp : 0 < vPlus := hvMid.trans hvPlus
  have hh_pos := dampingFactor_pos σ t
  have hh_ne := hh_pos.ne'
  have hτ_pos : 0 < rescaledTime σ t := (rescaledTime_pos_iff hσ).mpr ht
  have hv_bdd := isLocallyBoundedOnHalfPlane_classicalShockSolV hσ hvMinus hvMid hvPlus ε
  have hw_bdd :=
    isLocallyBoundedOnHalfPlane_classicalShockSolW hσ wMinus wMid wPlus hvMinus hvMid hvPlus ε
  have hv_nn : ∀ x s : ℝ, 0 ≤ s → 0 ≤ classicalShockSolV σ vMinus vMid vPlus ε x s := fun x s _ ↦
    (classicalShockSolV_bounds hσ hvMinus hvMid hvPlus ε x s).1
  have hgW_int := integrable_slice_bulkTest hσ hv_bdd hv_nn hw_bdd hψ hsupp ht.le
  have huW_int : ∀ s : ℝ, Integrable (fun x ↦
      classicalShockSolW σ vMinus wMinus vMid wMid vPlus wPlus ε x s * ψ (x, s)) := fun s ↦
    ((integrability_psi_and_partials_slices hψ hsupp s).1.norm.const_mul
      (dampingFactor σ s * classicalShockWBound vMinus wMinus vMid wMid vPlus wPlus)).mono'
      ((hw_bdd.1.comp (measurable_id.prodMk measurable_const)).mul
        (hψ.continuous.comp
          (continuous_id.prodMk continuous_const)).measurable).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right
          (abs_classicalShockSolW_le hσ wMinus wMid wPlus hvMinus hvMid hvPlus ε x s)
          (abs_nonneg _))
  let cτ := (continuous_rescaledTime hσ).continuousAt (x := t)
  have hev_tpos : ∀ᶠ s in 𝓝 t, 0 < s := Ioi_mem_nhds ht
  have hev_τpos : ∀ᶠ s in 𝓝 t, 0 < rescaledTime σ s := cτ.preimage_mem_nhds (Ioi_mem_nhds hτ_pos)
  let sL := fun s ↦ shockCurve1 (-ε) vMinus vMid (rescaledTime σ s)
  let cL := fun s ↦ contactCurve2 (-ε) vMid (rescaledTime σ s)
  let sR := fun s ↦ shockCurve1 ε vMid vPlus (rescaledTime σ s)
  let j3 := fun s ↦ j2Star3Curve vMid vPlus ε (rescaledTime σ s)
  let cR := fun s ↦ contactCurve2 ε vPlus (rescaledTime σ s)
  let s3 := fun s ↦ case1Shock3X vMinus vMid vPlus ε (rescaledTime σ s)
  have dsL := hasDerivAt_shockCurve1_rescaledTime hσ (-ε) vMinus vMid t
  have dcL := hasDerivAt_contactCurve2_rescaledTime hσ (-ε) vMid t
  have dsR := hasDerivAt_shockCurve1_rescaledTime hσ ε vMid vPlus t
  have dj3 := hasDerivAt_j2Star3Curve_rescaledTime hσ vMid vPlus ε t
  have dcR := hasDerivAt_contactCurve2_rescaledTime hσ ε vPlus t
  have ds3 := hasDerivAt_case1Shock3X_rescaledTime hσ vMinus vMid vPlus ε t
  let w1 := intermW1 vMinus wMinus vMid
  let w2 := intermW2 vMid wMid vPlus
  let w3 := intermW3 vMinus wMinus vPlus
  have hw3_mid : vPlus * w1 / vMid = w3 :=
    intermW3_eq_mul_intermW1_div hvMid.ne' vMinus wMinus vPlus
  have hj3_cR : ∀ᶠ s in 𝓝 t, j3 s ≤ cR s :=
    Eventually.of_forall fun s ↦ (j2Star3Curve_lt_contactCurve2 _ hvMid hvp hε).le
  have hsR_cR : ∀ᶠ s in 𝓝 t, sR s ≤ cR s := hev_τpos.mono fun s hs ↦
    shockCurve1_le_contactCurve2_right hvMid.le (by linarith) hs.le
  have hsL_cL : ∀ᶠ s in 𝓝 t, sL s ≤ cL s := hev_τpos.mono fun s hs ↦
    shockCurve1_le_contactCurve2_right hvMinus.le (by linarith) hs.le
  have hconst_slab {γ₀ γ₁ γ₂ γ₃ γ₄ : ℝ → ℝ} {γ₀' γ₁' γ₂' γ₃' γ₄' : ℝ}
      (V₀ V₁ V₂ V₃ V₄ V₅ W₀ W₁ W₂ W₃ W₄ W₅ : ℝ)
      (hd₀ : HasDerivAt γ₀ γ₀' t) (hd₁ : HasDerivAt γ₁ γ₁' t) (hd₂ : HasDerivAt γ₂ γ₂' t)
      (hd₃ : HasDerivAt γ₃ γ₃' t) (hd₄ : HasDerivAt γ₄ γ₄' t)
      (h01 : ∀ᶠ s in 𝓝 t, γ₀ s ≤ γ₁ s) (h12 : ∀ᶠ s in 𝓝 t, γ₁ s ≤ γ₂ s)
      (h23 : ∀ᶠ s in 𝓝 t, γ₂ s ≤ γ₃ s) (h34 : ∀ᶠ s in 𝓝 t, γ₃ s ≤ γ₄ s)
      (haux : ∀ᶠ s in 𝓝 t, ∀ x, x ≠ γ₀ s → x ≠ γ₁ s → x ≠ γ₂ s → x ≠ γ₃ s → x ≠ γ₄ s →
        classicalShockAuxV vMinus vMid vPlus ε x (rescaledTime σ s) =
          (if x < γ₀ s then V₀ else if x < γ₁ s then V₁ else if x < γ₂ s then V₂
           else if x < γ₃ s then V₃ else if x < γ₄ s then V₄ else V₅) ∧
        classicalShockAuxW vMinus wMinus vMid wMid vPlus wPlus ε x (rescaledTime σ s) =
          (if x < γ₀ s then W₀ else if x < γ₁ s then W₁ else if x < γ₂ s then W₂
           else if x < γ₃ s then W₃ else if x < γ₄ s then W₄ else W₅))
      (hr0 : auxFluxW V₁ W₁ - auxFluxW V₀ W₀ =
        (dampingFactor σ t * W₁ - dampingFactor σ t * W₀) * γ₀')
      (hr1 : auxFluxW V₂ W₂ - auxFluxW V₁ W₁ =
        (dampingFactor σ t * W₂ - dampingFactor σ t * W₁) * γ₁')
      (hr2 : auxFluxW V₃ W₃ - auxFluxW V₂ W₂ =
        (dampingFactor σ t * W₃ - dampingFactor σ t * W₂) * γ₂')
      (hr3 : auxFluxW V₄ W₄ - auxFluxW V₃ W₃ =
        (dampingFactor σ t * W₄ - dampingFactor σ t * W₃) * γ₃')
      (hr4 : auxFluxW V₅ W₅ - auxFluxW V₄ W₄ =
        (dampingFactor σ t * W₅ - dampingFactor σ t * W₄) * γ₄') :
      HasDerivAt
        (fun s ↦ ∫ x : ℝ,
          classicalShockSolW σ vMinus wMinus vMid wMid vPlus wPlus ε x s * ψ (x, s))
        (∫ x : ℝ,
          (classicalShockSolW σ vMinus wMinus vMid wMid vPlus wPlus ε x t * partialT ψ x t +
            langmuirFluxW (dampingFactor σ t) (classicalShockSolV σ vMinus vMid vPlus ε x t)
              (classicalShockSolW σ vMinus wMinus vMid wMid vPlus wPlus ε x t) * partialX ψ x t -
            σ t * classicalShockSolW σ vMinus wMinus vMid wMid vPlus wPlus ε x t *
              ψ (x, t))) t := by
    have huV_eq : ∀ᶠ s in 𝓝 t, ∀ x, x ≠ γ₀ s → x ≠ γ₁ s → x ≠ γ₂ s → x ≠ γ₃ s → x ≠ γ₄ s →
        classicalShockSolV σ vMinus vMid vPlus ε x s = dampingFactor σ s *
          (if x < γ₀ s then V₀ else if x < γ₁ s then V₁ else if x < γ₂ s then V₂
           else if x < γ₃ s then V₃ else if x < γ₄ s then V₄ else V₅) := by
      filter_upwards [hev_tpos, haux] with s hs hxs x n0 n1 n2 n3 n4
      rw [classicalShockSolV_def]
      simp only [hε, hs.le, and_self, ↓reduceIte, (hxs x n0 n1 n2 n3 n4).1]
    have huW_eq : ∀ᶠ s in 𝓝 t, ∀ x, x ≠ γ₀ s → x ≠ γ₁ s → x ≠ γ₂ s → x ≠ γ₃ s → x ≠ γ₄ s →
        classicalShockSolW σ vMinus wMinus vMid wMid vPlus wPlus ε x s = dampingFactor σ s *
          (if x < γ₀ s then W₀ else if x < γ₁ s then W₁ else if x < γ₂ s then W₂
           else if x < γ₃ s then W₃ else if x < γ₄ s then W₄ else W₅) := by
      filter_upwards [hev_tpos, haux] with s hs hxs x n0 n1 n2 n3 n4
      rw [classicalShockSolW_def]
      simp only [hε, hs.le, and_self, ↓reduceIte, (hxs x n0 n1 n2 n3 n4).2]
    exact hasDerivAt_fiveCurve_constSlab hσ hψ hsupp
      (f := fun x s ↦ langmuirFluxW (dampingFactor σ s)
        (classicalShockSolV σ vMinus vMid vPlus ε x s)
        (classicalShockSolW σ vMinus wMinus vMid wMid vPlus wPlus ε x s))
      huW_int hgW_int hd₀ hd₁ hd₂ hd₃ hd₄ h01 h12 h23 h34 huW_eq
      (fun x n0 n1 n2 n3 n4 ↦ by
        rw [huV_eq.self_of_nhds x n0 n1 n2 n3 n4, huW_eq.self_of_nhds x n0 n1 n2 n3 n4,
          langmuirFluxW_mul_eq hh_ne]
        split_ifs <;> rfl) hr0 hr1 hr2 hr3 hr4
  have hrare_slab {γ₁ γ₂ γ₃ γ₄ : ℝ → ℝ} {γ₁' γ₂' γ₃' γ₄' : ℝ}
      (V₂ V₃ V₄ V₅ W₂ W₃ W₄ W₅ : ℝ)
      (hd₁ : HasDerivAt γ₁ γ₁' t) (hd₂ : HasDerivAt γ₂ γ₂' t)
      (hd₃ : HasDerivAt γ₃ γ₃' t) (hd₄ : HasDerivAt γ₄ γ₄' t)
      (h01 : ∀ᶠ s in 𝓝 t, charCurve1 (-ε) vMinus (rescaledTime σ s) ≤ γ₁ s)
      (h12 : ∀ᶠ s in 𝓝 t, γ₁ s ≤ γ₂ s) (h23 : ∀ᶠ s in 𝓝 t, γ₂ s ≤ γ₃ s)
      (h34 : ∀ᶠ s in 𝓝 t, γ₃ s ≤ γ₄ s)
      (haux : ∀ᶠ s in 𝓝 t, ∀ x, x ≠ charCurve1 (-ε) vMinus (rescaledTime σ s) →
        x ≠ γ₁ s → x ≠ γ₂ s → x ≠ γ₃ s → x ≠ γ₄ s →
        classicalShockAuxV vMinus vMid vPlus ε x (rescaledTime σ s) =
          (if x < charCurve1 (-ε) vMinus (rescaledTime σ s) then vMinus
           else if x < γ₁ s then 1 * rarefactionStateV (-ε) x (rescaledTime σ s)
           else if x < γ₂ s then V₂ else if x < γ₃ s then V₃
           else if x < γ₄ s then V₄ else V₅) ∧
        classicalShockAuxW vMinus wMinus vMid wMid vPlus wPlus ε x (rescaledTime σ s) =
          (if x < charCurve1 (-ε) vMinus (rescaledTime σ s) then wMinus
           else if x < γ₁ s then
             (wMinus / vMinus) * rarefactionStateV (-ε) x (rescaledTime σ s)
           else if x < γ₂ s then W₂ else if x < γ₃ s then W₃
           else if x < γ₄ s then W₄ else W₅))
      (hr1 : auxFluxW V₂ W₂ - (wMinus / vMinus) *
          auxFluxV (rarefactionStateV (-ε) (γ₁ t) (rescaledTime σ t)) =
        (dampingFactor σ t * W₂ - dampingFactor σ t *
          ((wMinus / vMinus) * rarefactionStateV (-ε) (γ₁ t) (rescaledTime σ t))) * γ₁')
      (hr2 : auxFluxW V₃ W₃ - auxFluxW V₂ W₂ =
        (dampingFactor σ t * W₃ - dampingFactor σ t * W₂) * γ₂')
      (hr3 : auxFluxW V₄ W₄ - auxFluxW V₃ W₃ =
        (dampingFactor σ t * W₄ - dampingFactor σ t * W₃) * γ₃')
      (hr4 : auxFluxW V₅ W₅ - auxFluxW V₄ W₄ =
        (dampingFactor σ t * W₅ - dampingFactor σ t * W₄) * γ₄') :
      HasDerivAt
        (fun s ↦ ∫ x : ℝ,
          classicalShockSolW σ vMinus wMinus vMid wMid vPlus wPlus ε x s * ψ (x, s))
        (∫ x : ℝ,
          (classicalShockSolW σ vMinus wMinus vMid wMid vPlus wPlus ε x t * partialT ψ x t +
            langmuirFluxW (dampingFactor σ t) (classicalShockSolV σ vMinus vMid vPlus ε x t)
              (classicalShockSolW σ vMinus wMinus vMid wMid vPlus wPlus ε x t) * partialX ψ x t -
            σ t * classicalShockSolW σ vMinus wMinus vMid wMid vPlus wPlus ε x t *
              ψ (x, t))) t := by
    have huV_eq : ∀ᶠ s in 𝓝 t, ∀ x, x ≠ charCurve1 (-ε) vMinus (rescaledTime σ s) →
        x ≠ γ₁ s → x ≠ γ₂ s → x ≠ γ₃ s → x ≠ γ₄ s →
        classicalShockSolV σ vMinus vMid vPlus ε x s = dampingFactor σ s *
          (if x < charCurve1 (-ε) vMinus (rescaledTime σ s) then vMinus
           else if x < γ₁ s then 1 * rarefactionStateV (-ε) x (rescaledTime σ s)
           else if x < γ₂ s then V₂ else if x < γ₃ s then V₃
           else if x < γ₄ s then V₄ else V₅) := by
      filter_upwards [hev_tpos, haux] with s hs hxs x n0 n1 n2 n3 n4
      rw [classicalShockSolV_def]
      simp only [hε, hs.le, and_self, ↓reduceIte, (hxs x n0 n1 n2 n3 n4).1]
    have huW_eq : ∀ᶠ s in 𝓝 t, ∀ x, x ≠ charCurve1 (-ε) vMinus (rescaledTime σ s) →
        x ≠ γ₁ s → x ≠ γ₂ s → x ≠ γ₃ s → x ≠ γ₄ s →
        classicalShockSolW σ vMinus wMinus vMid wMid vPlus wPlus ε x s = dampingFactor σ s *
          (if x < charCurve1 (-ε) vMinus (rescaledTime σ s) then wMinus
           else if x < γ₁ s then
             (wMinus / vMinus) * rarefactionStateV (-ε) x (rescaledTime σ s)
           else if x < γ₂ s then W₂ else if x < γ₃ s then W₃
           else if x < γ₄ s then W₄ else W₅) := by
      filter_upwards [hev_tpos, haux] with s hs hxs x n0 n1 n2 n3 n4
      rw [classicalShockSolW_def]
      simp only [hε, hs.le, and_self, ↓reduceIte, (hxs x n0 n1 n2 n3 n4).2]
    have hrh0W : (wMinus / vMinus) * vMinus = wMinus ∧
        (wMinus / vMinus) * auxFluxV vMinus = auxFluxW vMinus wMinus :=
      ⟨div_mul_cancel₀ wMinus hvMinus.ne', by
        rw [auxFluxV_def, auxFluxW_def]; field_simp [hvMinus.ne']⟩
    exact hasDerivAt_rarePlusFour_slab hσ hψ hsupp
      (f := fun x s ↦ langmuirFluxW (dampingFactor σ s)
        (classicalShockSolV σ vMinus vMid vPlus ε x s)
        (classicalShockSolW σ vMinus wMinus vMid wMid vPlus wPlus ε x s))
      ht hvMinus huW_int hgW_int hd₁ hd₂ hd₃ hd₄ h01 h12 h23 h34 huW_eq
      (fun x n0 n1 n2 n3 n4 ↦ by
        rw [huV_eq.self_of_nhds x n0 n1 n2 n3 n4, huW_eq.self_of_nhds x n0 n1 n2 n3 n4,
          langmuirFluxW_mul_eq hh_ne]
        split_ifs <;> simp [auxFluxW_def, auxFluxV_def, mul_div_assoc])
      hrh0W hr1 hr2 hr3 hr4
  have rh_sL := rh_shock_w wMinus hh_pos hvMinus (by linarith : -1 < vMid)
  have rh_sR_mid := rh_shock_w wMid hh_pos hvMid (by linarith : -1 < vPlus)
  have rh_sR_w1 := rh_shock_w w1 hh_pos hvMid (by linarith : -1 < vPlus)
  have rh_s3 := rh_shock_w wMinus hh_pos hvMinus (by linarith : -1 < vPlus)
  have hrefl : ∀ (γ : ℝ → ℝ), ∀ᶠ s in 𝓝 t, γ s ≤ γ s := fun _ ↦ Eventually.of_forall fun _ ↦ le_rfl
  rcases lt_trichotomy vMinus vMid with hlt | rfl | hgt
  · rcases hne1.lt_or_gt with hτ1 | hτ1
    · have hτ2 : rescaledTime σ t < case1Tau2 vMinus vMid vPlus ε :=
        hτ1.trans (shockRightTau1_lt_case1Tau2 hvMinus (by linarith) (hlt.trans hvPlus) hε)
      have hev1 : ∀ᶠ s in 𝓝 t, rescaledTime σ s < shockRightTau1 vMid vPlus ε :=
        cτ.preimage_mem_nhds (Iio_mem_nhds hτ1)
      have hev2 : ∀ᶠ s in 𝓝 t, rescaledTime σ s < case1Tau2 vMinus vMid vPlus ε :=
        cτ.preimage_mem_nhds (Iio_mem_nhds hτ2)
      have hcL_sR : ∀ᶠ s in 𝓝 t, cL s ≤ sR s := hev1.mono fun s hs ↦
        ((contactCurve2_lt_shockCurve1_iff (by linarith) hvp).mpr hs).le
      refine hconst_slab vMinus vMinus vMid vMid vPlus vPlus wMinus wMinus w1 wMid w2 wPlus
        dsL dsL dcL dsR dcR (hrefl sL) hsL_cL hcL_sR hsR_cR ?_
        (by simp) (by dsimp only [w1]; rw [intermW1_def]; exact rh_sL.1)
        (rh_contact_w vMid w1 wMid hh_pos)
        (by dsimp only [w2]; rw [intermW2_def]; exact rh_sR_mid.1)
        (rh_contact_w vPlus w2 wPlus hh_pos)
      filter_upwards [hev1, hev2, hcL_sR] with s hs1 hs2 hcs x _ _ _ _ _
      rw [classicalShockAuxV_def, classicalShockAuxW_def]
      simp only [hlt, hs1, hs2, ↓reduceIte]
      refine ⟨?_, by split_ifs <;> rfl⟩
      split_ifs <;>
        first
        | rfl
        | exact False.elim
            (‹¬ x < shockCurve1 ε vMid vPlus (rescaledTime σ s)›
              (‹x < contactCurve2 (-ε) vMid (rescaledTime σ s)›.trans_le hcs))
    · rcases hne2_1.lt_or_gt with hτ2 | hτ2
      · have hev1 : ∀ᶠ s in 𝓝 t, shockRightTau1 vMid vPlus ε < rescaledTime σ s :=
          cτ.preimage_mem_nhds (Ioi_mem_nhds hτ1)
        have hev2 : ∀ᶠ s in 𝓝 t, rescaledTime σ s < case1Tau2 vMinus vMid vPlus ε :=
          cτ.preimage_mem_nhds (Iio_mem_nhds hτ2)
        have hsL_sR : ∀ᶠ s in 𝓝 t, sL s ≤ sR s := hev2.mono fun s hs ↦
          ((shockCurve1_minus_lt_star1_iff (by linarith) (by linarith)
            (hlt.trans hvPlus)).mpr hs).le
        have hsR_j3 : ∀ᶠ s in 𝓝 t, sR s ≤ j3 s := hev1.mono fun s hs ↦
          shockCurve1_le_j2Star3Curve hvMid hvp hs.le
        refine hconst_slab vMinus vMinus vMid vPlus vPlus vPlus wMinus wMinus w1 w3 w2 wPlus
          dsL dsL dsR dj3 dcR (hrefl sL) hsL_sR hsR_j3 hj3_cR ?_
          (by simp) (by dsimp only [w1]; rw [intermW1_def]; exact rh_sL.1)
          (by rw [← hw3_mid]; exact rh_sR_w1.1)
          (rh_contact_w vPlus w3 w2 hh_pos) (rh_contact_w vPlus w2 wPlus hh_pos)
        filter_upwards [hev1, hev2] with s hs1 hs2 x _ _ _ _ _
        rw [classicalShockAuxV_def, classicalShockAuxW_def]
        simp only [hlt, not_lt.mpr hs1.le, hs2, ↓reduceIte]
        exact ⟨by split_ifs <;> rfl, by split_ifs <;> rfl⟩
      · have hev1 : ∀ᶠ s in 𝓝 t, shockRightTau1 vMid vPlus ε < rescaledTime σ s :=
          cτ.preimage_mem_nhds (Ioi_mem_nhds hτ1)
        have hev2 : ∀ᶠ s in 𝓝 t, case1Tau2 vMinus vMid vPlus ε < rescaledTime σ s :=
          cτ.preimage_mem_nhds (Ioi_mem_nhds hτ2)
        have hs3_j3 : ∀ᶠ s in 𝓝 t, s3 s ≤ j3 s := hev2.mono fun s hs ↦
          (case1Shock3X_lt_j2Star3Curve hvMinus hvMid (hlt.trans hvPlus) hε hs.le).le
        refine hconst_slab vMinus vMinus vMinus vPlus vPlus vPlus wMinus wMinus wMinus w3 w2 wPlus
          ds3 ds3 ds3 dj3 dcR (hrefl s3) (hrefl s3) hs3_j3 hj3_cR ?_
          (by simp) (by simp) (by dsimp only [w3]; rw [intermW3_def]; exact rh_s3.2)
          (rh_contact_w vPlus w3 w2 hh_pos) (rh_contact_w vPlus w2 wPlus hh_pos)
        filter_upwards [hev1, hev2] with s hs1 hs2 x _ _ _ _ _
        rw [classicalShockAuxV_def, classicalShockAuxW_def]
        simp only [hlt, not_lt.mpr hs1.le, not_lt.mpr hs2.le, ↓reduceIte]
        exact ⟨by split_ifs <;> rfl, by split_ifs <;> rfl⟩
  · rcases hne1.lt_or_gt with hτ1 | hτ1
    · have hev1 : ∀ᶠ s in 𝓝 t, rescaledTime σ s < shockRightTau1 vMinus vPlus ε :=
        cτ.preimage_mem_nhds (Iio_mem_nhds hτ1)
      have hcL_sR : ∀ᶠ s in 𝓝 t, cL s ≤ sR s := hev1.mono fun s hs ↦
        ((contactCurve2_lt_shockCurve1_iff (by linarith) hvp).mpr hs).le
      refine hconst_slab vMinus vMinus vMinus vMinus vPlus vPlus wMinus wMinus wMinus wMid w2 wPlus
        dcL dcL dcL dsR dcR (hrefl cL) (hrefl cL) hcL_sR hsR_cR ?_
        (by simp) (by simp) (rh_contact_w vMinus wMinus wMid hh_pos)
        (by dsimp only [w2]; rw [intermW2_def]; exact rh_sR_mid.1)
        (rh_contact_w vPlus w2 wPlus hh_pos)
      filter_upwards [hev1, hcL_sR] with s hs1 hcs x _ _ _ _ _
      rw [classicalShockAuxV_def, classicalShockAuxW_def]
      simp only [lt_irrefl, hs1, ↓reduceIte]
      refine ⟨?_, by split_ifs <;> rfl⟩
      split_ifs <;>
        first
        | rfl
        | exact False.elim
            (‹¬ x < shockCurve1 ε vMinus vPlus (rescaledTime σ s)›
              (‹x < contactCurve2 (-ε) vMinus (rescaledTime σ s)›.trans_le hcs))
    · have hev1 : ∀ᶠ s in 𝓝 t, shockRightTau1 vMinus vPlus ε < rescaledTime σ s :=
        cτ.preimage_mem_nhds (Ioi_mem_nhds hτ1)
      have hsR_j3 : ∀ᶠ s in 𝓝 t, sR s ≤ j3 s := hev1.mono fun s hs ↦
        shockCurve1_le_j2Star3Curve hvMinus hvp hs.le
      refine hconst_slab vMinus vMinus vMinus vPlus vPlus vPlus wMinus wMinus wMinus w3 w2 wPlus
        dsR dsR dsR dj3 dcR (hrefl sR) (hrefl sR) hsR_j3 hj3_cR ?_
        (by simp) (by simp)
        (by dsimp only [w3]; rw [intermW3_def]; exact rh_s3.1)
        (rh_contact_w vPlus w3 w2 hh_pos) (rh_contact_w vPlus w2 wPlus hh_pos)
      filter_upwards [hev1] with s hs1 x _ _ _ _ _
      rw [classicalShockAuxV_def, classicalShockAuxW_def]
      simp only [lt_irrefl, not_lt.mpr hs1.le, ↓reduceIte]
      exact ⟨by split_ifs <;> rfl, by split_ifs <;> rfl⟩
  · let rMin := fun s ↦ charCurve1 (-ε) vMinus (rescaledTime σ s)
    let rMid := fun s ↦ charCurve1 (-ε) vMid (rescaledTime σ s)
    let pen := fun s ↦ case2PenetrationX vMid vPlus ε (rescaledTime σ s)
    let s3_2 := fun s ↦ case2Shock3X vMinus vMid vPlus ε (rescaledTime σ s)
    have drMid := hasDerivAt_charCurve1_rescaledTime hσ (-ε) vMid t
    have dpen := hasDerivAt_case2PenetrationX_rescaledTime hσ (by linarith) hvPlus hε ht
    have ds3_2 := hasDerivAt_case2Shock3X_rescaledTime hσ vMinus vMid vPlus ε t
    have hrMin_rMid : ∀ᶠ s in 𝓝 t, rMin s ≤ rMid s := hev_τpos.mono fun s hs ↦
      (charCurve1_lt_charCurve1 (by linarith) hgt hs).le
    have hrMid_cL : ∀ᶠ s in 𝓝 t, rMid s ≤ cL s := hev_τpos.mono fun s hs ↦
      (charCurve1_lt_contactCurve2 hvMid hs).le
    have hrh_head : auxFluxW vMid w1 - (wMinus / vMinus) *
          auxFluxV (rarefactionStateV (-ε) (rMid t) (rescaledTime σ t)) =
        (dampingFactor σ t * w1 - dampingFactor σ t *
          ((wMinus / vMinus) * rarefactionStateV (-ε) (rMid t) (rescaledTime σ t))) *
        charSpeed1 (dampingFactor σ t) vMid := by
      dsimp only [rMid, w1]
      rw [rarefactionStateV_charCurve1 (-ε) hvMid.le hτ_pos, intermW1_def]
      have heq : auxFluxW vMid (vMid * wMinus / vMinus) = wMinus / vMinus * auxFluxV vMid := by
        rw [auxFluxW_def, auxFluxV_def]; ring
      have hm : vMid * wMinus / vMinus = wMinus / vMinus * vMid := by ring
      rw [heq, hm]; simp
    rcases hne1.lt_or_gt with hτ1 | hτ1
    · have hτ2 : rescaledTime σ t < case2Tau2 vMid vPlus ε :=
        hτ1.trans (shockRightTau1_lt_case2Tau2 hvMid hvPlus hε)
      have hev1 : ∀ᶠ s in 𝓝 t, rescaledTime σ s < shockRightTau1 vMid vPlus ε :=
        cτ.preimage_mem_nhds (Iio_mem_nhds hτ1)
      have hev2 : ∀ᶠ s in 𝓝 t, rescaledTime σ s < case2Tau2 vMid vPlus ε :=
        cτ.preimage_mem_nhds (Iio_mem_nhds hτ2)
      have hcL_sR : ∀ᶠ s in 𝓝 t, cL s ≤ sR s := hev1.mono fun s hs ↦
        ((contactCurve2_lt_shockCurve1_iff (by linarith) hvp).mpr hs).le
      refine hrare_slab vMid vMid vPlus vPlus w1 wMid w2 wPlus
        drMid dcL dsR dcR hrMin_rMid hrMid_cL hcL_sR hsR_cR ?_
        hrh_head (rh_contact_w vMid w1 wMid hh_pos)
        (by dsimp only [w2]; rw [intermW2_def]; exact rh_sR_mid.1)
        (rh_contact_w vPlus w2 wPlus hh_pos)
      filter_upwards [hev_τpos, hev1, hev2, hcL_sR] with s hsτ hs1 hs2 hcs x _ _ _ _ _
      have hnot3 : ¬ (vMinus < vPlus ∧ case2Tau3 vMinus vMid vPlus ε ≤ rescaledTime σ s) :=
        fun h ↦ not_le.mpr (hs2.trans (case2Tau2_lt_case2Tau3 hvMid hgt h.1 hε)) h.2
      have hL := case2Left_eq_charCurve1_before hvMid hgt hvPlus hε hsτ.le hnot3
      have hR : case2RightOfRareCurve vMinus vMid vPlus ε (rescaledTime σ s) = rMid s := by
        simp [case2RightOfRareCurve_def, hs2, rMid]
      rw [classicalShockAuxV_def, classicalShockAuxW_def]
      simp only [not_lt.mpr hgt.le, hgt.ne', hL, hR, hs1, hs2, true_and, one_mul, ↓reduceIte]
      refine ⟨?_, by split_ifs <;> rfl⟩
      split_ifs <;>
        first
        | rfl
        | exact False.elim
            (‹¬ x < shockCurve1 ε vMid vPlus (rescaledTime σ s)›
              (‹x < contactCurve2 (-ε) vMid (rescaledTime σ s)›.trans_le hcs))
    · rcases hne2_2.lt_or_gt with hτ2 | hτ2
      · have hev1 : ∀ᶠ s in 𝓝 t, shockRightTau1 vMid vPlus ε < rescaledTime σ s :=
          cτ.preimage_mem_nhds (Ioi_mem_nhds hτ1)
        have hev2 : ∀ᶠ s in 𝓝 t, rescaledTime σ s < case2Tau2 vMid vPlus ε :=
          cτ.preimage_mem_nhds (Iio_mem_nhds hτ2)
        have hrMid_sR : ∀ᶠ s in 𝓝 t, rMid s ≤ sR s := hev2.mono fun s hs ↦
          ((charCurve1_lt_shockCurve1_star1_iff (by linarith) hvPlus).mpr hs).le
        have hsR_j3 : ∀ᶠ s in 𝓝 t, sR s ≤ j3 s := hev1.mono fun s hs ↦
          shockCurve1_le_j2Star3Curve hvMid hvp hs.le
        refine hrare_slab vMid vPlus vPlus vPlus w1 w3 w2 wPlus
          drMid dsR dj3 dcR hrMin_rMid hrMid_sR hsR_j3 hj3_cR ?_
          hrh_head (by rw [← hw3_mid]; exact rh_sR_w1.1)
          (rh_contact_w vPlus w3 w2 hh_pos) (rh_contact_w vPlus w2 wPlus hh_pos)
        filter_upwards [hev_τpos, hev1, hev2] with s hsτ hs1 hs2 x _ _ _ _ _
        have hnot3 : ¬ (vMinus < vPlus ∧ case2Tau3 vMinus vMid vPlus ε ≤ rescaledTime σ s) :=
          fun h ↦ not_le.mpr (hs2.trans (case2Tau2_lt_case2Tau3 hvMid hgt h.1 hε)) h.2
        have hL := case2Left_eq_charCurve1_before hvMid hgt hvPlus hε hsτ.le hnot3
        have hR : case2RightOfRareCurve vMinus vMid vPlus ε (rescaledTime σ s) = rMid s := by
          simp [case2RightOfRareCurve_def, hs2, rMid]
        rw [classicalShockAuxV_def, classicalShockAuxW_def]
        simp only [not_lt.mpr hgt.le, hgt.ne', hL, hR, not_lt.mpr hs1.le, hs2, true_and,
          one_mul, ↓reduceIte]
        exact ⟨by split_ifs <;> rfl, by split_ifs <;> rfl⟩
      · have hev1 : ∀ᶠ s in 𝓝 t, shockRightTau1 vMid vPlus ε < rescaledTime σ s :=
          cτ.preimage_mem_nhds (Ioi_mem_nhds hτ1)
        have hev2 : ∀ᶠ s in 𝓝 t, case2Tau2 vMid vPlus ε < rescaledTime σ s :=
          cτ.preimage_mem_nhds (Ioi_mem_nhds hτ2)
        by_cases h_post3 : vMinus < vPlus ∧ case2Tau3 vMinus vMid vPlus ε ≤ rescaledTime σ t
        · have hv2 := h_post3.1
          have hτ3 : case2Tau3 vMinus vMid vPlus ε < rescaledTime σ t :=
            lt_of_le_of_ne h_post3.2 hne3.symm
          have hev3 : ∀ᶠ s in 𝓝 t, case2Tau3 vMinus vMid vPlus ε < rescaledTime σ s :=
            cτ.preimage_mem_nhds (Ioi_mem_nhds hτ3)
          have hs32_j3 : ∀ᶠ s in 𝓝 t, s3_2 s ≤ j3 s := hev3.mono fun s hs ↦
            (case2Shock3X_lt_j2Star3Curve hvMid hgt hv2 hε hs.le).le
          refine hconst_slab vMinus vMinus vMinus vPlus vPlus vPlus
            wMinus wMinus wMinus w3 w2 wPlus
            ds3_2 ds3_2 ds3_2 dj3 dcR (hrefl s3_2) (hrefl s3_2) hs32_j3 hj3_cR ?_
            (by simp) (by simp) (by dsimp only [w3]; rw [intermW3_def]; exact rh_s3.2)
            (rh_contact_w vPlus w3 w2 hh_pos) (rh_contact_w vPlus w2 wPlus hh_pos)
          filter_upwards [hev1, hev2, hev3] with s hs1 hs2 hs3 x _ _ _ _ _
          obtain ⟨hL, hR⟩ := case2Left_eq_right_after_tau3 hvMid hgt hv2 hε hs3.le
          rw [classicalShockAuxV_def, classicalShockAuxW_def]
          simp only [not_lt.mpr hgt.le, hgt.ne', hL, hR, not_lt.mpr hs1.le, not_lt.mpr hs2.le,
            false_and, ↓reduceIte]
          dsimp only [s3_2, j3, cR, w3, w2]
          by_cases hA : x < case2Shock3X vMinus vMid vPlus ε (rescaledTime σ s)
          · simp only [hA, ↓reduceIte, and_self]
          · by_cases hB : x < j2Star3Curve vMid vPlus ε (rescaledTime σ s)
            · simp only [hA, hB, ↓reduceIte, and_self]
            · by_cases hC : x < contactCurve2 ε vPlus (rescaledTime σ s) <;>
                simp only [hA, hB, hC, ↓reduceIte, and_self]
        · have hev_not3 : ∀ᶠ s in 𝓝 t,
              ¬ (vMinus < vPlus ∧ case2Tau3 vMinus vMid vPlus ε ≤ rescaledTime σ s) := by
            by_cases hv2 : vMinus < vPlus
            · have hlt3 : rescaledTime σ t < case2Tau3 vMinus vMid vPlus ε :=
                lt_of_not_ge fun hge ↦ h_post3 ⟨hv2, hge⟩
              exact Filter.Eventually.mono (cτ.preimage_mem_nhds (Iio_mem_nhds hlt3))
                fun _ hs h ↦ not_lt.mpr h.2 hs
            · exact Eventually.of_forall fun _ h ↦ hv2 h.1
          have hneg1_mid : -1 < vMid := ((by norm_num : (-1 : ℝ) < 0)).trans hvMid
          have hneg1_vp : -1 < vPlus := ((by norm_num : (-1 : ℝ) < 0)).trans hvp
          have hrMin_pen : ∀ᶠ s in 𝓝 t, rMin s ≤ pen s := by
            filter_upwards [hev_τpos, hev_not3] with s hsτ hns3
            by_cases hv2 : vMinus < vPlus
            · have hlt3 : rescaledTime σ s < case2Tau3 vMinus vMid vPlus ε :=
                lt_of_not_ge fun hge ↦ hns3 ⟨hv2, hge⟩
              exact ((charCurve1_lt_case2PenetrationX_iff_lt_tau3 hneg1_mid hgt hv2 hε
                hsτ.le).mpr hlt3).le
            · exact (charCurve1_minus_lt_case2PenetrationX_of_vPlus_le hvMid hvPlus
                (not_lt.mp hv2) hε hsτ.le).le
          have hpen_j3 : ∀ᶠ s in 𝓝 t, pen s ≤ j3 s := hev2.mono fun s hs ↦
            (case2PenetrationX_lt_j2Star3Curve hvMid hvPlus hε hs.le).le
          let Vp := rarefactionStateV (-ε) (pen t) (rescaledTime σ t)
          have hVp_pos : 0 < Vp :=
            hvMid.trans_le (vMid_le_rarefactionStateV_case2PenetrationX hvMid hvPlus hε hτ2.le)
          have rh_pen := rh_shock_w (wMinus / vMinus * Vp) hh_pos hVp_pos hneg1_vp
          have hrh_pen : auxFluxW vPlus w3 - (wMinus / vMinus) * auxFluxV Vp =
              (dampingFactor σ t * w3 - dampingFactor σ t * ((wMinus / vMinus) * Vp)) *
              (1 / ((1 + vPlus) * (1 + Vp) * dampingFactor σ t)) := by
            have hw3_Vp : vPlus * (wMinus / vMinus * Vp) / Vp = w3 := by
              dsimp only [w3]; rw [intermW3_def]; field_simp [hvMinus.ne', hVp_pos.ne']
            have hfw_Vp : auxFluxW Vp (wMinus / vMinus * Vp) = wMinus / vMinus * auxFluxV Vp := by
              rw [auxFluxW_def, auxFluxV_def]; ring
            have h2 := rh_pen.2
            rwa [hw3_Vp, hfw_Vp] at h2
          refine hrare_slab vPlus vPlus vPlus vPlus w3 w3 w2 wPlus
            dpen dpen dj3 dcR hrMin_pen (hrefl pen) hpen_j3 hj3_cR ?_
            hrh_pen (by simp) (rh_contact_w vPlus w3 w2 hh_pos) (rh_contact_w vPlus w2 wPlus hh_pos)
          filter_upwards [hev_τpos, hev1, hev2, hev_not3] with s hsτ hs1 hs2 hns3 x _ _ _ _ _
          have hL := case2Left_eq_charCurve1_before hvMid hgt hvPlus hε hsτ.le hns3
          have hR : case2RightOfRareCurve vMinus vMid vPlus ε (rescaledTime σ s) = pen s := by
            simp [case2RightOfRareCurve_def, not_lt.mpr hs2.le, hns3, pen]
          rw [classicalShockAuxV_def, classicalShockAuxW_def]
          simp only [not_lt.mpr hgt.le, hgt.ne', hL, hR, not_lt.mpr hs1.le, not_lt.mpr hs2.le,
            false_and, one_mul, ↓reduceIte]
          dsimp only [pen, j3, cR, w3, w2]
          by_cases hA : x < case2PenetrationX vMid vPlus ε (rescaledTime σ s)
          · simp only [hA, ↓reduceIte, and_self]
          · by_cases hB : x < j2Star3Curve vMid vPlus ε (rescaledTime σ s)
            · simp only [hA, hB, ↓reduceIte, and_self]
            · by_cases hC : x < contactCurve2 ε vPlus (rescaledTime σ s) <;>
                simp only [hA, hB, hC, ↓reduceIte, and_self]

private lemma cauchyIdentity_classicalShockW {σ : ℝ → ℝ} (hσ : Continuous σ)
    {vMinus : ℝ} (wMinus : ℝ) {vMid : ℝ} (wMid : ℝ) {vPlus : ℝ} (wPlus : ℝ) {ε : ℝ}
    (hvMinus : 0 < vMinus) (hvMid : 0 < vMid) (hvPlus : vMid < vPlus) (hε : 0 < ε)
    {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hsupp : HasCompactSupport ψ) :
    (∫ t in Set.Ioi (0 : ℝ), ∫ x : ℝ,
      (classicalShockSolW σ vMinus wMinus vMid wMid vPlus wPlus ε x t * partialT ψ x t +
        langmuirFluxW (dampingFactor σ t) (classicalShockSolV σ vMinus vMid vPlus ε x t)
          (classicalShockSolW σ vMinus wMinus vMid wMid vPlus wPlus ε x t) * partialX ψ x t -
        σ t * classicalShockSolW σ vMinus wMinus vMid wMid vPlus wPlus ε x t * ψ (x, t))) +
      ∫ x : ℝ, perturbedInitW wMinus wMid wPlus ε x * ψ (x, 0) = 0 := by
  classical
  have hv_bdd := isLocallyBoundedOnHalfPlane_classicalShockSolV hσ hvMinus hvMid hvPlus ε
  have hw_bdd :=
    isLocallyBoundedOnHalfPlane_classicalShockSolW hσ wMinus wMid wPlus hvMinus hvMid hvPlus ε
  have hv_nn : ∀ x t : ℝ, 0 ≤ t → 0 ≤ classicalShockSolV σ vMinus vMid vPlus ε x t := fun x t _ ↦
    (classicalShockSolV_bounds hσ hvMinus hvMid hvPlus ε x t).1
  let E : Finset ℝ := tauExceptionFinset σ (shockRightTau1 vMid vPlus ε) ∪
    tauExceptionFinset σ (case1Tau2 vMinus vMid vPlus ε) ∪
    tauExceptionFinset σ (case2Tau2 vMid vPlus ε) ∪
    tauExceptionFinset σ (case2Tau3 vMinus vMid vPlus ε)
  have hSW0 : (∫ x : ℝ,
      classicalShockSolW σ vMinus wMinus vMid wMid vPlus wPlus ε x 0 * ψ (x, 0)) =
      ∫ x : ℝ, perturbedInitW wMinus wMid wPlus ε x * ψ (x, 0) := by
    congr 1 with x
    rw [(classicalShockSol_zero σ wMinus wMid wPlus hvMinus hvMid hvPlus hε x).2]
  rw [← hSW0]
  exact setIntegral_Ioi_eq_neg_zero_of_hasDerivAt_off_finset
    (continuousOn_slice_classicalShockSolW hσ wMinus wMid wPlus hvMinus hvMid hvPlus hε hψ hsupp)
    (shockSupport_vanish _ (fun x s ↦ langmuirFluxW (dampingFactor σ s)
      (classicalShockSolV σ vMinus vMid vPlus ε x s)
      (classicalShockSolW σ vMinus wMinus vMid wMid vPlus wPlus ε x s)) hsupp)
    (integrableOn_Ioi_slice_bulkTest hσ hv_bdd hv_nn hw_bdd hψ hsupp) E
    fun t ⟨ht, hnotE⟩ ↦ by
      simp only [E, Finset.coe_union, Set.mem_union, Finset.mem_coe, not_or] at hnotE
      exact hasDerivAt_classicalShockW_slabs hσ wMinus wMid wPlus hvMinus hvMid hvPlus hε hψ hsupp
        ht (rescaledTime_ne_of_notMem_tauExceptionFinset hσ _ ht hnotE.1.1.1)
        (rescaledTime_ne_of_notMem_tauExceptionFinset hσ _ ht hnotE.1.1.2)
        (rescaledTime_ne_of_notMem_tauExceptionFinset hσ _ ht hnotE.1.2)
        (rescaledTime_ne_of_notMem_tauExceptionFinset hσ _ ht hnotE.2)

/-- Global Cauchy weak-solution theorem for `(classicalShockSolV, classicalShockSolWMeasure)`
across the entire classical right-shock regime `0 < vMinus`, `0 < vMid`, `vMid < vPlus`,
`0 < ε`. -/
theorem isCauchyWeakSolution_classicalShockSol {σ : ℝ → ℝ} (hσ : Continuous σ)
    {vMinus : ℝ} (wMinus : ℝ) {vMid : ℝ} (wMid : ℝ) {vPlus : ℝ} (wPlus : ℝ) {ε : ℝ}
    (hvMinus : 0 < vMinus) (hvMid : 0 < vMid) (hvPlus : vMid < vPlus) (hε : 0 < ε) :
    IsCauchyWeakSolution σ (perturbedInitV vMinus vMid vPlus ε)
      (perturbedInitW wMinus wMid wPlus ε) (classicalShockSolV σ vMinus vMid vPlus ε)
      (classicalShockSolWMeasure hσ wMinus wMid wPlus hvMinus hvMid hvPlus ε) := by
  have hv_bdd := isLocallyBoundedOnHalfPlane_classicalShockSolV hσ hvMinus hvMid hvPlus ε
  have hw_bdd :=
    isLocallyBoundedOnHalfPlane_classicalShockSolW hσ wMinus wMid wPlus hvMinus hvMid hvPlus ε
  have hv_nn : ∀ x t : ℝ, 0 ≤ t → 0 ≤ classicalShockSolV σ vMinus vMid vPlus ε x t := fun x t _ ↦
    (classicalShockSolV_bounds hσ hvMinus hvMid hvPlus ε x t).1
  refine isCauchyWeakSolution_of_cauchyIdentities hσ _ _ hv_bdd hv_nn _ fun ψ hψ hsupp ↦ ?_
  rw [classicalShockSolWMeasure_def, borelIntegral_testOp_fun_eq hσ hv_bdd hv_nn hw_bdd hψ hsupp]
  refine ⟨?_, cauchyIdentity_classicalShockW hσ wMinus wMid wPlus hvMinus hvMid hvPlus hε hψ hsupp⟩
  have hdiag := cauchyIdentity_classicalShockW hσ vMinus vMid vPlus hvMinus hvMid hvPlus hε hψ hsupp
  have hV_eq : ∀ x t : ℝ,
      classicalShockSolV σ vMinus vMid vPlus ε x t =
        classicalShockSolW σ vMinus vMinus vMid vMid vPlus vPlus ε x t :=
    classicalShockSolV_eq_solW_self σ hvMinus hvMid hvPlus ε
  have hinit_eq : ∀ x : ℝ, perturbedInitV vMinus vMid vPlus ε x =
      perturbedInitW vMinus vMid vPlus ε x := fun x ↦ by
    rw [perturbedInitV_def, perturbedInitW_def]
  have hflux_eq : ∀ h v : ℝ, langmuirFluxV h v = langmuirFluxW h v v := fun h v ↦ by
    rw [langmuirFluxV_def, langmuirFluxW_def]
  simpa only [hV_eq, hinit_eq, hflux_eq] using hdiag

/-- Distributional weak-solution corollary on the open upper half-plane for
`(classicalShockSolV, classicalShockSolWMeasure)`. -/
theorem isDistributionalWeakSolution_classicalShockSol {σ : ℝ → ℝ} (hσ : Continuous σ)
    {vMinus : ℝ} (wMinus : ℝ) {vMid : ℝ} (wMid : ℝ) {vPlus : ℝ} (wPlus : ℝ) {ε : ℝ}
    (hvMinus : 0 < vMinus) (hvMid : 0 < vMid) (hvPlus : vMid < vPlus) (hε : 0 < ε) :
    IsDistributionalWeakSolution σ (classicalShockSolV σ vMinus vMid vPlus ε)
      (classicalShockSolWMeasure hσ wMinus wMid wPlus hvMinus hvMid hvPlus ε) :=
  (isCauchyWeakSolution_classicalShockSol hσ wMinus wMid wPlus hvMinus hvMid hvPlus
    hε).isDistributionalWeakSolution

/-! ### 3. $L^1_{\mathrm{loc}}$ and Signed Radon Measure Stability as $\epsilon \to 0^+$ -/

private lemma tendsto_classicalShockSolW_pointwise {σ : ℝ → ℝ} (hσ : Continuous σ)
    {vMinus : ℝ} (wMinus : ℝ) {vMid : ℝ} (wMid : ℝ) {vPlus : ℝ} (wPlus : ℝ) {x t : ℝ}
    (hvMinus : 0 < vMinus) (hvMid : 0 < vMid) (hvPlus : vMid < vPlus) (ht : 0 < t)
    (hne0 : x ≠ charCurve1 0 vMinus (rescaledTime σ t))
    (hne1 : x ≠ charCurve1 0 vPlus (rescaledTime σ t))
    (hne2 : x ≠ shockCurve1 0 vMinus vPlus (rescaledTime σ t))
    (hne3 : x ≠ contactCurve2 0 vPlus (rescaledTime σ t)) :
    Tendsto (fun ε ↦ classicalShockSolW σ vMinus wMinus vMid wMid vPlus wPlus ε x t)
      (𝓝[>] 0) (𝓝 (riemannSolWReg σ vMinus wMinus vPlus wPlus x t)) := by
  let τ := rescaledTime σ t
  have hτ : 0 < τ := (rescaledTime_pos_iff hσ).mpr ht
  have hvp : 0 < vPlus := hvMid.trans hvPlus
  have hε_pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  have hε0 : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hj3_lim : Tendsto (fun ε ↦ j2Star3Curve vMid vPlus ε τ) (𝓝[>] 0)
      (𝓝 (contactCurve2 0 vPlus τ)) := by
    simp_rw [j2Star3Curve_eq_contactCurve2_zero_add vMid _ τ hvp]
    simpa using tendsto_const_nhds.add ((hε0.mul_const _).div_const _)
  have hc2_lim : Tendsto (fun ε ↦ contactCurve2 ε vPlus τ) (𝓝[>] 0)
      (𝓝 (contactCurve2 0 vPlus τ)) := by
    simp_rw [contactCurve2_def]; simpa using hε0.add tendsto_const_nhds
  have hite_lim {γ : ℝ → ℝ} {L : ℝ} (hγ : Tendsto γ (𝓝[>] 0) (𝓝 L)) (hne : x ≠ L)
      {f g : ℝ → ℝ} {a b : ℝ} (hf : x < L → Tendsto f (𝓝[>] 0) (𝓝 a))
      (hg : L < x → Tendsto g (𝓝[>] 0) (𝓝 b)) :
      Tendsto (fun ε ↦ if x < γ ε then f ε else g ε) (𝓝[>] 0) (𝓝 (if x < L then a else b)) := by
    rcases hne.lt_or_gt with hlt | hgt
    · simp only [hlt, ↓reduceIte]
      exact (hf hlt).congr' ((hγ.eventually (Ioi_mem_nhds hlt)).mono fun _ h ↦ by simp [h])
    · simp only [not_lt.mpr hgt.le, ↓reduceIte]
      exact (hg hgt).congr'
        ((hγ.eventually (Iio_mem_nhds hgt)).mono fun _ h ↦ by simp [not_lt.mpr h.le])
  have htailW_lim : Tendsto (fun ε ↦
      if x < j2Star3Curve vMid vPlus ε τ then dampingFactor σ t * intermW3 vMinus wMinus vPlus
      else if x < contactCurve2 ε vPlus τ then dampingFactor σ t * intermW2 vMid wMid vPlus
      else dampingFactor σ t * wPlus) (𝓝[>] 0)
      (𝓝 (if x < contactCurve2 0 vPlus τ then dampingFactor σ t * (vPlus * wMinus / vMinus)
          else dampingFactor σ t * wPlus)) := by
    rw [← intermW3_def]
    refine hite_lim hj3_lim hne3 (fun _ ↦ tendsto_const_nhds) fun hgt ↦ ?_
    have hev_gt : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ¬ x < contactCurve2 ε vPlus τ :=
      (hc2_lim.eventually (Iio_mem_nhds hgt)).mono fun _ h ↦ not_lt.mpr h.le
    exact tendsto_const_nhds.congr' (hev_gt.mono fun _ h ↦ by simp [h])
  by_cases hv : vMinus < vPlus
  · have hs3_lim : Tendsto (fun ε ↦ case1Shock3X vMinus vMid vPlus ε τ) (𝓝[>] 0)
        (𝓝 (shockCurve1 0 vMinus vPlus τ)) := by
      have hfn : (fun ε ↦ case1Shock3X vMinus vMid vPlus ε τ) = fun ε ↦
          shockCurve1 0 vMinus vPlus τ + ε * (vPlus + vMinus - 2 * vMid) / (vPlus - vMinus) :=
        funext fun ε ↦
          case1Shock3X_eq_shockCurve1_zero_add (vMid := vMid) ε τ (by linarith) (by linarith) hv
      rw [hfn]
      simpa using tendsto_const_nhds.add ((hε0.mul_const _).div_const _)
    have hW_lim := hite_lim hs3_lim hne2 (fun _ ↦ tendsto_const_nhds) (fun _ ↦ htailW_lim)
      (f := fun _ ↦ dampingFactor σ t * wMinus)
    have hW_eq : riemannSolWReg σ vMinus wMinus vPlus wPlus x t =
        if x < shockCurve1 0 vMinus vPlus τ then dampingFactor σ t * wMinus
        else if x < contactCurve2 0 vPlus τ then dampingFactor σ t * (vPlus * wMinus / vMinus)
        else dampingFactor σ t * wPlus := by
      simp [riemannSolWReg_def, not_lt.mpr hv.le, hv.ne, hvMinus.ne', τ]
    rw [hW_eq]
    by_cases hle : vMinus ≤ vMid
    · have hτ2_lim : Tendsto (fun ε ↦ case1Tau2 vMinus vMid vPlus ε) (𝓝[>] 0) (𝓝 0) := by
        simp_rw [case1Tau2_def]
        simpa using ((((hε0.const_mul 2).mul_const _).mul_const _).mul_const _).div_const _
      have hev_post : ∀ᶠ ε in 𝓝[>] (0 : ℝ), case1Tau2 vMinus vMid vPlus ε ≤ τ :=
        (hτ2_lim.eventually (Iio_mem_nhds hτ)).mono fun _ h ↦ h.le
      exact hW_lim.congr' ((hε_pos.and hev_post).mono fun ε ⟨hε, hp⟩ ↦ by
        dsimp only [τ] at hp ⊢
        exact ((classicalShockSol_case1_post σ wMinus wMid wPlus hvMinus hvMid hle hvPlus
          hε ht.le hp).2).symm)
    · have hgt : vMid < vMinus := lt_of_not_ge hle
      have hτ3_lim : Tendsto (fun ε ↦ case2Tau3 vMinus vMid vPlus ε) (𝓝[>] 0) (𝓝 0) := by
        simp_rw [case2Tau3_def, case2Tau2_def]
        simpa using tendsto_const_nhds.mul
          ((((hε0.const_mul 2).mul_const _).mul_const _).div_const _)
      have hev_post : ∀ᶠ ε in 𝓝[>] (0 : ℝ), case2Tau3 vMinus vMid vPlus ε ≤ τ :=
        (hτ3_lim.eventually (Iio_mem_nhds hτ)).mono fun _ h ↦ h.le
      exact hW_lim.congr' ((hε_pos.and hev_post).mono fun ε ⟨hε, hp⟩ ↦ by
        dsimp only [τ] at hp ⊢
        rw [(classicalShockSol_case21_post σ wMinus wMid wPlus hvMid hgt hv hε ht.le hp).2,
          case2Shock3X_eq_case1Shock3X ε (rescaledTime σ t) (by linarith) hgt hv])
  · have hle : vPlus ≤ vMinus := not_lt.mp hv
    have hτ2_lim : Tendsto (fun ε ↦ case2Tau2 vMid vPlus ε) (𝓝[>] 0) (𝓝 0) := by
      simp_rw [case2Tau2_def]
      simpa using (((hε0.const_mul 2).mul_const _).mul_const _).div_const _
    have hev_post : ∀ᶠ ε in 𝓝[>] (0 : ℝ), case2Tau2 vMid vPlus ε ≤ τ :=
      (hτ2_lim.eventually (Iio_mem_nhds hτ)).mono fun _ h ↦ h.le
    have hc_min_lim : Tendsto (fun ε ↦ charCurve1 (-ε) vMinus τ) (𝓝[>] 0)
        (𝓝 (charCurve1 0 vMinus τ)) := by
      simp_rw [charCurve1_def]; simpa using hε0.neg.add tendsto_const_nhds
    have hpen_lim : Tendsto (fun ε ↦ case2PenetrationX vMid vPlus ε τ) (𝓝[>] 0)
        (𝓝 (charCurve1 0 vPlus τ)) := by
      simp_rw [case2PenetrationX_def]
      have hsq : Tendsto (fun ε ↦ -ε + 1 / (1 + vPlus) ^ 2 *
          (Real.sqrt τ + Real.sqrt (2 * ε * (1 + vPlus) * (vPlus - vMid))) ^ 2) (𝓝[>] 0)
          (𝓝 (-0 + 1 / (1 + vPlus) ^ 2 *
            (Real.sqrt τ + Real.sqrt (2 * 0 * (1 + vPlus) * (vPlus - vMid))) ^ 2)) :=
        hε0.neg.add (tendsto_const_nhds.mul ((tendsto_const_nhds.add
          (Real.continuous_sqrt.tendsto _ |>.comp
            (((hε0.const_mul 2).mul_const _).mul_const _))).pow 2))
      have heq_lim : -0 + 1 / (1 + vPlus) ^ 2 *
          (Real.sqrt τ + Real.sqrt (2 * 0 * (1 + vPlus) * (vPlus - vMid))) ^ 2 =
          charCurve1 0 vPlus τ := by
        rw [charCurve1_def, zero_add]
        simp only [mul_zero, zero_mul, Real.sqrt_zero, add_zero, neg_zero, Real.sq_sqrt hτ.le]
        ring
      rwa [heq_lim] at hsq
    have hrare_lim (hgt : charCurve1 0 vMinus τ < x) :
        Tendsto (fun ε ↦ rarefactionStateV (-ε) x τ) (𝓝[>] 0) (𝓝 (rarefactionStateV 0 x τ)) := by
      have hx_pos : 0 < x := by
        have hnn : 0 ≤ charCurve1 0 vMinus τ := by
          rw [charCurve1_def, zero_add]; exact div_nonneg hτ.le (sq_nonneg _)
        exact hnn.trans_lt hgt
      simp_rw [rarefactionStateV_def, sub_neg_eq_add, sub_zero]
      have hlim := ((tendsto_const_nhds (x := τ)).div
        ((tendsto_const_nhds (x := x)).add hε0) (by simpa using hx_pos.ne')).sqrt.sub
        (tendsto_const_nhds (x := (1 : ℝ)))
      simpa using hlim
    rcases eq_or_lt_of_le hle with rfl | hlt_p
    · have hW_lim : Tendsto (fun ε ↦
          if x < charCurve1 (-ε) vPlus τ then dampingFactor σ t * wMinus
          else if x < case2PenetrationX vMid vPlus ε τ then
            dampingFactor σ t * (wMinus / vPlus * rarefactionStateV (-ε) x τ)
          else if x < j2Star3Curve vMid vPlus ε τ then
            dampingFactor σ t * intermW3 vPlus wMinus vPlus
          else if x < contactCurve2 ε vPlus τ then
            dampingFactor σ t * intermW2 vMid wMid vPlus
          else dampingFactor σ t * wPlus) (𝓝[>] 0)
          (𝓝 (if x < contactCurve2 0 vPlus τ then dampingFactor σ t * wMinus
              else dampingFactor σ t * wPlus)) := by
        have h : Tendsto (fun ε ↦
            if x < charCurve1 (-ε) vPlus τ then dampingFactor σ t * wMinus
            else if x < case2PenetrationX vMid vPlus ε τ then
              dampingFactor σ t * (wMinus / vPlus * rarefactionStateV (-ε) x τ)
            else if x < j2Star3Curve vMid vPlus ε τ then
              dampingFactor σ t * intermW3 vPlus wMinus vPlus
            else if x < contactCurve2 ε vPlus τ then
              dampingFactor σ t * intermW2 vMid wMid vPlus
            else dampingFactor σ t * wPlus) (𝓝[>] 0)
            (𝓝 (if x < charCurve1 0 vPlus τ then dampingFactor σ t * wMinus
                else if x < charCurve1 0 vPlus τ then (0 : ℝ)
                else if x < contactCurve2 0 vPlus τ then
                  dampingFactor σ t * (vPlus * wMinus / vPlus)
                else dampingFactor σ t * wPlus)) :=
          hite_lim hc_min_lim hne0 (fun _ ↦ tendsto_const_nhds) fun hgt ↦
            hite_lim hpen_lim hne1
              (fun hlt_x ↦ absurd (hgt.trans hlt_x) (lt_irrefl _))
              (fun _ ↦ htailW_lim)
        have hmul_div : vPlus * wMinus / vPlus = wMinus := mul_div_cancel_left₀ wMinus hvp.ne'
        rw [hmul_div] at h
        have heq_val : (if x < charCurve1 0 vPlus τ then dampingFactor σ t * wMinus
            else if x < charCurve1 0 vPlus τ then (0 : ℝ)
            else if x < contactCurve2 0 vPlus τ then dampingFactor σ t * wMinus
            else dampingFactor σ t * wPlus) =
            (if x < contactCurve2 0 vPlus τ then dampingFactor σ t * wMinus
             else dampingFactor σ t * wPlus) := by
          have hcc := charCurve1_lt_contactCurve2 (x₀ := 0) hvp hτ
          split_ifs with h1 _ h2 <;> first | rfl | linarith
        rwa [heq_val] at h
      have hW_eq : riemannSolWReg σ vPlus wMinus vPlus wPlus x t =
          if x < contactCurve2 0 vPlus τ then dampingFactor σ t * wMinus
          else dampingFactor σ t * wPlus := by
        simp [riemannSolWReg_def, τ]
      rw [hW_eq]
      exact hW_lim.congr' ((hε_pos.and hev_post).mono fun ε ⟨hε, hp⟩ ↦ by
        dsimp only [τ] at hp ⊢
        exact ((classicalShockSol_case22_post hσ wMinus wMid wPlus hvMid hvPlus le_rfl
          hε ht.le hp).2).symm)
    · have hW_lim : Tendsto (fun ε ↦
          if x < charCurve1 (-ε) vMinus τ then dampingFactor σ t * wMinus
          else if x < case2PenetrationX vMid vPlus ε τ then
            dampingFactor σ t * (wMinus / vMinus * rarefactionStateV (-ε) x τ)
          else if x < j2Star3Curve vMid vPlus ε τ then
            dampingFactor σ t * intermW3 vMinus wMinus vPlus
          else if x < contactCurve2 ε vPlus τ then
            dampingFactor σ t * intermW2 vMid wMid vPlus
          else dampingFactor σ t * wPlus) (𝓝[>] 0)
          (𝓝 (if x < charCurve1 0 vMinus τ then dampingFactor σ t * wMinus
              else if x < charCurve1 0 vPlus τ then
                dampingFactor σ t * (wMinus / vMinus * rarefactionStateV 0 x τ)
              else if x < contactCurve2 0 vPlus τ then
                dampingFactor σ t * (vPlus * wMinus / vMinus)
              else dampingFactor σ t * wPlus)) :=
        hite_lim hc_min_lim hne0 (fun _ ↦ tendsto_const_nhds) fun hgt ↦
          hite_lim hpen_lim hne1
            (fun _ ↦ tendsto_const_nhds.mul (tendsto_const_nhds.mul (hrare_lim hgt)))
            (fun _ ↦ htailW_lim)
      have hW_eq : riemannSolWReg σ vMinus wMinus vPlus wPlus x t =
          if x < charCurve1 0 vMinus τ then dampingFactor σ t * wMinus
          else if x < charCurve1 0 vPlus τ then
            dampingFactor σ t * (wMinus / vMinus * rarefactionStateV 0 x τ)
          else if x < contactCurve2 0 vPlus τ then dampingFactor σ t * (vPlus * wMinus / vMinus)
          else dampingFactor σ t * wPlus := by
        simp [riemannSolWReg_def, hlt_p, τ]
      rw [hW_eq]
      exact hW_lim.congr' ((hε_pos.and hev_post).mono fun ε ⟨hε, hp⟩ ↦ by
        dsimp only [τ] at hp ⊢
        exact ((classicalShockSol_case22_post hσ wMinus wMid wPlus hvMid hvPlus hle
          hε ht.le hp).2).symm)

private lemma measurable_unperturbed_curves {σ : ℝ → ℝ} (hσ : Continuous σ)
    (vMinus vPlus : ℝ) :
    let γ : Fin 4 → ℝ → ℝ := ![fun t ↦ charCurve1 0 vMinus (rescaledTime σ t),
      fun t ↦ charCurve1 0 vPlus (rescaledTime σ t),
      fun t ↦ shockCurve1 0 vMinus vPlus (rescaledTime σ t),
      fun t ↦ contactCurve2 0 vPlus (rescaledTime σ t)]
    ∀ k : Fin 4, Measurable (γ k) := by
  intro γ k
  have mτ := (continuous_rescaledTime hσ).measurable
  fin_cases k <;> dsimp only [γ]
  · exact (funext fun t ↦ charCurve1_def 0 vMinus (rescaledTime σ t)) ▸
      measurable_const.add (mτ.div_const _)
  · exact (funext fun t ↦ charCurve1_def 0 vPlus (rescaledTime σ t)) ▸
      measurable_const.add (mτ.div_const _)
  · exact (funext fun t ↦ shockCurve1_def 0 vMinus vPlus (rescaledTime σ t)) ▸
      measurable_const.add (mτ.div_const _)
  · exact (funext fun t ↦ contactCurve2_def 0 vPlus (rescaledTime σ t)) ▸
      measurable_const.add (mτ.div_const _)

/-- Simultaneous $L^1_{\mathrm{loc}}(\overline{\mathbb{R}_+^2})$ and signed Radon measure
$\mathcal{M}_{\mathrm{loc}}(\overline{\mathbb{R}_+^2})$ convergence of `classicalShockSolW` to
`riemannSolWReg` / `riemannSolWMeasure` as `ε → 0⁺`. -/
theorem tendsto_classicalShockSolW_L1_and_radon {σ : ℝ → ℝ} (hσ : Continuous σ)
    {vMinus : ℝ} (wMinus : ℝ) {vMid : ℝ} (wMid : ℝ) {vPlus : ℝ} (wPlus : ℝ)
    (hvMinus : 0 < vMinus) (hvMid : 0 < vMid) (hvPlus : vMid < vPlus) :
    (∀ R T : ℝ, 0 ≤ R → 0 ≤ T →
      Tendsto (fun ε ↦ ∫ t in Icc 0 T, ∫ x in Icc (-R) R,
        |classicalShockSolW σ vMinus wMinus vMid wMid vPlus wPlus ε x t -
          riemannSolWReg σ vMinus wMinus vPlus wPlus x t|)
        (𝓝[>] 0) (𝓝 0)) ∧
    Tendsto (fun ε ↦ classicalShockSolWMeasure hσ wMinus wMid wPlus hvMinus hvMid hvPlus ε)
      (𝓝[>] 0) (𝓝 (riemannSolWMeasure hσ vMinus wMinus wPlus (hvMid.trans hvPlus).le)) := by
  rw [riemannSolWMeasure_eq_fun_of_classical hσ wMinus wPlus (hvMid.trans hvPlus).le
    (Or.inl hvMinus.ne')]
  simp_rw [classicalShockSolWMeasure_def]
  refine tendsto_L1_compact_of_uniformBound_and_ae zero_lt_one
    (fun ε ↦
      isLocallyBoundedOnHalfPlane_classicalShockSolW hσ wMinus wMid wPlus hvMinus hvMid hvPlus ε)
    (isLocallyBoundedOnHalfPlane_riemannSolWReg hσ vMinus wMinus wPlus (hvMid.trans hvPlus).le)
    (fun R T _ _ ↦ ?_) ?_
  · let B := classicalShockWBound vMinus wMinus vMid wMid vPlus wPlus
    have hB_nn : 0 ≤ B := classicalShockWBound_nonneg vMinus wMinus vMid wMid vPlus wPlus
    obtain ⟨Ch, hCh⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) T)
      (continuous_dampingFactor hσ).continuousOn
    refine ⟨max 0 Ch * B, by positivity, fun ε _ x _ t ht ↦ ?_⟩
    have hh_le : dampingFactor σ t ≤ max 0 Ch :=
      ((le_abs_self _).trans (Real.norm_eq_abs _ ▸ hCh t ht)).trans (le_max_right 0 Ch)
    exact (abs_classicalShockSolW_le hσ wMinus wMid wPlus hvMinus hvMid hvPlus ε x t).trans
      (mul_le_mul_of_nonneg_right hh_le hB_nn)
  · exact ae_tendsto_of_pointwise_off_curves _ (measurable_unperturbed_curves hσ vMinus vPlus)
      fun x t ht hne ↦ tendsto_classicalShockSolW_pointwise hσ wMinus wMid wPlus hvMinus hvMid
        hvPlus ht (hne 0) (hne 1) (hne 2) (hne 3)

/-- Simultaneous $L^1_{\mathrm{loc}}(\overline{\mathbb{R}_+^2})$ and signed Radon measure
$\mathcal{M}_{\mathrm{loc}}(\overline{\mathbb{R}_+^2})$ convergence of `classicalShockSolV` to
`riemannSolV` / `riemannSolVMeasure` as `ε → 0⁺`. -/
theorem tendsto_classicalShockSolV_L1_and_radon {σ : ℝ → ℝ} (hσ : Continuous σ)
    {vMinus vMid vPlus : ℝ} (hvMinus : 0 < vMinus) (hvMid : 0 < vMid) (hvPlus : vMid < vPlus) :
    (∀ R T : ℝ, 0 ≤ R → 0 ≤ T →
      Tendsto (fun ε ↦ ∫ t in Icc 0 T, ∫ x in Icc (-R) R,
        |classicalShockSolV σ vMinus vMid vPlus ε x t - riemannSolV σ vMinus vPlus x t|)
        (𝓝[>] 0) (𝓝 0)) ∧
    Tendsto (fun ε ↦ classicalShockSolVMeasure hσ hvMinus hvMid hvPlus ε)
      (𝓝[>] 0) (𝓝 (riemannSolVMeasure hσ hvMinus.le (hvMid.trans hvPlus).le)) := by
  have hvp : 0 < vPlus := hvMid.trans hvPlus
  obtain ⟨hL1, hM⟩ := tendsto_classicalShockSolW_L1_and_radon hσ vMinus vMid vPlus
    hvMinus hvMid hvPlus
  have hV_eq (ε x t : ℝ) : classicalShockSolV σ vMinus vMid vPlus ε x t =
      classicalShockSolW σ vMinus vMinus vMid vMid vPlus vPlus ε x t :=
    classicalShockSolV_eq_solW_self σ hvMinus hvMid hvPlus ε x t
  have hR_eq (x t : ℝ) : riemannSolV σ vMinus vPlus x t =
      riemannSolWReg σ vMinus vMinus vPlus vPlus x t := by
    rw [riemannSolV_def, riemannSolWReg_def, div_self hvMinus.ne', one_mul,
      mul_div_cancel_right₀ _ hvMinus.ne']
    by_cases hlt : vPlus < vMinus
    · simp only [hlt, ↓reduceIte]; split_ifs <;> rfl
    · simp only [hlt, hvMinus.ne', ↓reduceIte]
      by_cases heq : vMinus = vPlus
      · subst heq; simp only [↓reduceIte]; split_ifs <;> rfl
      · simp only [heq, ↓reduceIte]; split_ifs <;> rfl
  refine ⟨fun R T hR hT ↦ ?_, ?_⟩
  · have heq : (fun ε ↦ ∫ t in Icc 0 T, ∫ x in Icc (-R) R,
        |classicalShockSolV σ vMinus vMid vPlus ε x t - riemannSolV σ vMinus vPlus x t|) =
        fun ε ↦ ∫ t in Icc 0 T, ∫ x in Icc (-R) R,
          |classicalShockSolW σ vMinus vMinus vMid vMid vPlus vPlus ε x t -
            riemannSolWReg σ vMinus vMinus vPlus vPlus x t| := by
      funext ε
      refine setIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
      refine setIntegral_congr_fun measurableSet_Icc fun x _ ↦ ?_
      rw [hV_eq, hR_eq]
    rw [heq]; exact hL1 R T hR hT
  · have hmeas_eq (ε : ℝ) : classicalShockSolVMeasure hσ hvMinus hvMid hvPlus ε =
        classicalShockSolWMeasure hσ vMinus vMid vPlus hvMinus hvMid hvPlus ε := by
      ext f
      rw [classicalShockSolVMeasure_def, classicalShockSolWMeasure_def,
        radonOfSpacetimeFun_apply, radonOfSpacetimeFun_apply]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      congr 1 with x; rw [hV_eq]
    have hRmeas_eq : riemannSolVMeasure hσ hvMinus.le hvp.le =
        riemannSolWMeasure hσ vMinus vMinus vPlus hvp.le := by
      ext f
      rw [riemannSolVMeasure_def, riemannSolWMeasure_eq_fun_of_classical hσ vMinus vPlus hvp.le
          (Or.inl hvMinus.ne'), radonOfSpacetimeFun_apply, radonOfSpacetimeFun_apply]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      congr 1 with x; rw [hR_eq]
    simp_rw [hmeas_eq]; rwa [hRmeas_eq]

end Papers.arxiv_2607_29029
