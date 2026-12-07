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

public import Papers.arxiv_2607_29029.WeakSolution
public import Papers.arxiv_2607_29029.SectorCalculus

import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Explicit Riemann Weak Solutions of the Nonautonomous Langmuir System

Packages the explicit unperturbed Riemann solution `(riemannSolV, riemannSolWMeasure)` as a
locally bounded spacetime function paired with a signed Radon measure on `ClosedUpperHalfPlane`,
and verifies `IsCauchyWeakSolution` and `IsDistributionalWeakSolution` across all regimes
(`R₁ + J₂`, `J₂`, `S₁ + J₂`, and the singular delta-shock `δS`) under standard Lean axioms.
Re-exports `WeakSolution` and `SectorCalculus` for downstream interaction modules.

## Main declarations

* `Papers.arxiv_2607_29029.riemannSolVMeasure`, `Papers.arxiv_2607_29029.riemannSolWMeasure`:
  Radon-measure packaging of `(v, w)` including the singular curve mass in `δS`.
* `Papers.arxiv_2607_29029.riemannSolWMeasure_eq_fun_of_classical`: reduction of
  `riemannSolWMeasure` to an absolutely continuous Radon measure outside `vMinus = 0 < vPlus`.
* `Papers.arxiv_2607_29029.isCauchyWeakSolution_riemannSol`,
  `Papers.arxiv_2607_29029.isDistributionalWeakSolution_riemannSol`: global Cauchy and
  distributional weak solution verification for the explicit Riemann solution.

## Source correspondence

* Eq. (4), Theorem 3.1 — Riemann problem
  verification across all classical and delta-shock regimes.
* Eqs. (30a)–(30b) — weak solution identities.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_29029

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ContDiff Topology ENNReal

/-! ### 1. Radon Packaging of the Unperturbed Riemann Solution -/

theorem isLocallyBoundedOnHalfPlane_riemannSolV {σ : ℝ → ℝ} (hσ : Continuous σ)
    {vMinus vPlus : ℝ} (hvMinus : 0 ≤ vMinus) (hvPlus : 0 ≤ vPlus) :
    IsLocallyBoundedOnHalfPlane (riemannSolV σ vMinus vPlus) := by
  refine ⟨measurable_uncurry_riemannSolV hσ vMinus vPlus, fun R T _ _ ↦ ?_⟩
  obtain ⟨M, hM0, hM⟩ := exists_bound_riemannSolV_of_isCompact hσ hvMinus hvPlus
    (isCompact_Icc.prod (isCompact_Icc (a := 0) (b := T)))
  exact ⟨M, hM0, fun x hx t ht ↦ hM (x, t) ⟨hx, ht⟩⟩

theorem isLocallyBoundedOnHalfPlane_riemannSolWReg {σ : ℝ → ℝ} (hσ : Continuous σ)
    (vMinus wMinus : ℝ) {vPlus : ℝ} (wPlus : ℝ) (hvPlus : 0 ≤ vPlus) :
    IsLocallyBoundedOnHalfPlane (riemannSolWReg σ vMinus wMinus vPlus wPlus) := by
  refine ⟨measurable_uncurry_riemannSolWReg hσ vMinus wMinus vPlus wPlus, fun R T _ _ ↦ ?_⟩
  obtain ⟨M, hM0, hM⟩ := exists_bound_riemannSolWReg_of_isCompact hσ vMinus wMinus wPlus hvPlus
    (isCompact_Icc.prod (isCompact_Icc (a := 0) (b := T)))
  exact ⟨M, hM0, fun x hx t ht ↦ hM (x, t) ⟨hx, ht⟩⟩

theorem isLocallyBoundedCurveWeight_riemannDelta {σ : ℝ → ℝ} (hσ : Continuous σ)
    (vMinus wMinus vPlus : ℝ) :
    IsLocallyBoundedCurveWeight (Set.Ici 0)
      (fun t ↦ contactCurve2 0 vPlus (rescaledTime σ t))
      (riemannDeltaWeight σ vMinus wMinus vPlus) := by
  refine ⟨measurableSet_Ici, Subset.rfl, ?_, measurable_riemannDeltaWeight hσ _ _ _, fun T _ ↦ ?_⟩
  · have heq : (fun t ↦ contactCurve2 0 vPlus (rescaledTime σ t)) =
        fun t ↦ 0 + rescaledTime σ t / (1 + vPlus) := funext fun t ↦ contactCurve2_def _ _ _
    rw [heq]; exact (continuous_const.add ((continuous_rescaledTime hσ).div_const _)).measurable
  · obtain ⟨M, hM0, hM⟩ := exists_bound_riemannDeltaWeight_of_isCompact hσ vMinus wMinus vPlus
      (isCompact_Icc (a := 0) (b := T))
    exact ⟨M, hM0, fun t ht ↦ hM t ht.2⟩

/-- Locally finite signed Radon measure associated with the first Riemann component `v`. -/
@[expose] def riemannSolVMeasure {σ : ℝ → ℝ} (hσ : Continuous σ) {vMinus vPlus : ℝ}
    (hvMinus : 0 ≤ vMinus) (hvPlus : 0 ≤ vPlus) :
    LocallyFiniteRadonMeasure ClosedUpperHalfPlane :=
  radonOfSpacetimeFun (riemannSolV σ vMinus vPlus)
    (isLocallyBoundedOnHalfPlane_riemannSolV hσ hvMinus hvPlus)

theorem riemannSolVMeasure_def {σ : ℝ → ℝ} (hσ : Continuous σ) {vMinus vPlus : ℝ}
    (hvMinus : 0 ≤ vMinus) (hvPlus : 0 ≤ vPlus) :
    riemannSolVMeasure hσ hvMinus hvPlus =
      radonOfSpacetimeFun (riemannSolV σ vMinus vPlus)
        (isLocallyBoundedOnHalfPlane_riemannSolV hσ hvMinus hvPlus) := rfl

/-- Locally finite signed Radon measure associated with the second Riemann component `w`,
including the singular Dirac curve mass along `x = contactCurve2 0 vPlus (rescaledTime σ t)`
in the `δS` regime `vMinus = 0 < vPlus`. -/
@[expose] def riemannSolWMeasure {σ : ℝ → ℝ} (hσ : Continuous σ) (vMinus wMinus : ℝ) {vPlus : ℝ}
    (wPlus : ℝ) (hvPlus : 0 ≤ vPlus) :
    LocallyFiniteRadonMeasure ClosedUpperHalfPlane :=
  radonOfSpacetimeFun (riemannSolWReg σ vMinus wMinus vPlus wPlus)
      (isLocallyBoundedOnHalfPlane_riemannSolWReg hσ vMinus wMinus wPlus hvPlus) +
    radonOfSpacetimeCurve (Set.Ici 0) (fun t ↦ contactCurve2 0 vPlus (rescaledTime σ t))
      (riemannDeltaWeight σ vMinus wMinus vPlus)
      (isLocallyBoundedCurveWeight_riemannDelta hσ vMinus wMinus vPlus)

theorem riemannSolWMeasure_def {σ : ℝ → ℝ} (hσ : Continuous σ) (vMinus wMinus : ℝ) {vPlus : ℝ}
    (wPlus : ℝ) (hvPlus : 0 ≤ vPlus) :
    riemannSolWMeasure hσ vMinus wMinus wPlus hvPlus =
      radonOfSpacetimeFun (riemannSolWReg σ vMinus wMinus vPlus wPlus)
          (isLocallyBoundedOnHalfPlane_riemannSolWReg hσ vMinus wMinus wPlus hvPlus) +
        radonOfSpacetimeCurve (Set.Ici 0) (fun t ↦ contactCurve2 0 vPlus (rescaledTime σ t))
          (riemannDeltaWeight σ vMinus wMinus vPlus)
          (isLocallyBoundedCurveWeight_riemannDelta hσ vMinus wMinus vPlus) := rfl

/-- Outside the delta-shock regime `vMinus = 0 < vPlus`, `riemannSolWMeasure` reduces to the
absolutely continuous measure `radonOfSpacetimeFun (riemannSolWReg ...)`. -/
theorem riemannSolWMeasure_eq_fun_of_classical {σ : ℝ → ℝ} (hσ : Continuous σ)
    {vMinus : ℝ} (wMinus : ℝ) {vPlus : ℝ} (wPlus : ℝ) (hvPlus : 0 ≤ vPlus)
    (hclass : vMinus ≠ 0 ∨ vPlus ≤ 0) :
    riemannSolWMeasure hσ vMinus wMinus wPlus hvPlus =
      radonOfSpacetimeFun (riemannSolWReg σ vMinus wMinus vPlus wPlus)
        (isLocallyBoundedOnHalfPlane_riemannSolWReg hσ vMinus wMinus wPlus hvPlus) := by
  have hcurve0 : radonOfSpacetimeCurve (Set.Ici 0)
      (fun t ↦ contactCurve2 0 vPlus (rescaledTime σ t))
      (riemannDeltaWeight σ vMinus wMinus vPlus)
      (isLocallyBoundedCurveWeight_riemannDelta hσ vMinus wMinus vPlus) = 0 := by
    ext f
    simp only [radonOfSpacetimeCurve_apply, LocallyFiniteRadonMeasure.zero_apply]
    refine setIntegral_eq_zero_of_forall_eq_zero fun t _ ↦ ?_
    rw [riemannDeltaWeight_of_classical σ wMinus t hclass, zero_mul]
  rw [riemannSolWMeasure_def, hcurve0, add_zero]

/-! ### 2. Global Cauchy Weak-Solution Verification -/

private lemma tendsto_ite_lt {γ f g : ℝ → ℝ} {t₀ x a b : ℝ}
    (hγ : ContinuousAt γ t₀) (hne : x ≠ γ t₀)
    (hf : x < γ t₀ → Tendsto f (nhdsWithin t₀ (Set.Ici 0)) (𝓝 a))
    (hg : γ t₀ < x → Tendsto g (nhdsWithin t₀ (Set.Ici 0)) (𝓝 b)) :
    Tendsto (fun t ↦ if x < γ t then f t else g t) (nhdsWithin t₀ (Set.Ici 0))
      (𝓝 (if x < γ t₀ then a else b)) := by
  rcases hne.lt_or_gt with hlt | hgt
  · simp only [hlt, ↓reduceIte]
    have hev : ∀ᶠ t in nhdsWithin t₀ (Set.Ici 0), x < γ t :=
      nhdsWithin_le_nhds (hγ.preimage_mem_nhds (Ioi_mem_nhds hlt))
    exact (hf hlt).congr' (hev.mono fun t ht ↦ by simp [ht])
  · have hnot : ¬ x < γ t₀ := not_lt.mpr hgt.le
    simp only [hnot, ↓reduceIte]
    have hev : ∀ᶠ t in nhdsWithin t₀ (Set.Ici 0), ¬ x < γ t :=
      Filter.Eventually.mono (nhdsWithin_le_nhds (hγ.preimage_mem_nhds (Iio_mem_nhds hgt)))
        fun _ ht ↦ not_lt.mpr ht.le
    exact (hg hgt).congr' (hev.mono fun t ht ↦ by simp [ht])

private lemma tau_pos_of_charCurve1_lt {vMinus vPlus : ℝ} (τ : ℝ)
    (hvPlus : 0 ≤ vPlus) (hv : vPlus < vMinus)
    (hlt : charCurve1 0 vMinus τ < charCurve1 0 vPlus τ) : 0 < τ := by
  by_contra hle; push Not at hle
  have h1 : (1 + vPlus) ^ 2 < (1 + vMinus) ^ 2 := by nlinarith
  have h2 : τ / (1 + vPlus) ^ 2 ≤ τ / (1 + vMinus) ^ 2 := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonpos_left (inv_anti₀ (by positivity) h1.le) hle
  simp only [charCurve1_def, zero_add] at hlt; linarith

private lemma continuousOn_rareBranch {σ : ℝ → ℝ} (hσ : Continuous σ) {vMinus vPlus : ℝ}
    (r : ℝ) {x t₀ : ℝ} (hvPlus : 0 ≤ vPlus) (hv : vPlus < vMinus)
    (h1 : charCurve1 0 vMinus (rescaledTime σ t₀) < x)
    (h2 : x < charCurve1 0 vPlus (rescaledTime σ t₀)) :
    Tendsto (fun t ↦ dampingFactor σ t * (r * rarefactionStateV 0 x (rescaledTime σ t)))
      (nhdsWithin t₀ (Set.Ici 0))
      (𝓝 (dampingFactor σ t₀ * (r * rarefactionStateV 0 x (rescaledTime σ t₀)))) := by
  have hτ0 : 0 < rescaledTime σ t₀ :=
    tau_pos_of_charCurve1_lt (rescaledTime σ t₀) hvPlus hv (h1.trans h2)
  have hx0 : 0 < x := by
    have hnn : 0 ≤ charCurve1 0 vMinus (rescaledTime σ t₀) := by
      rw [charCurve1_def, zero_add]; exact div_nonneg hτ0.le (sq_nonneg _)
    exact hnn.trans_lt h1
  simp_rw [rarefactionStateV_def]
  have hcont : ContinuousAt
      (fun t ↦ dampingFactor σ t * (r * (Real.sqrt (rescaledTime σ t / (x - 0)) - 1))) t₀ :=
    (continuous_dampingFactor hσ).continuousAt.mul (continuousAt_const.mul
      ((((continuous_rescaledTime hσ).continuousAt.div continuousAt_const
        (sub_ne_zero.mpr hx0.ne')).sqrt).sub continuousAt_const))
  exact hcont.continuousWithinAt

private lemma continuousOn_slice_riemannSolV {σ : ℝ → ℝ} (hσ : Continuous σ)
    {vMinus vPlus : ℝ} (hvMinus : 0 ≤ vMinus) (hvPlus : 0 ≤ vPlus)
    {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hsupp : HasCompactSupport ψ) :
    ContinuousOn (fun t : ℝ ↦ ∫ x : ℝ, riemannSolV σ vMinus vPlus x t * ψ (x, t)) (Set.Ici 0) := by
  refine continuousOn_sliceIntegral_of_tendsto_off_finite
    (isLocallyBoundedOnHalfPlane_riemannSolV hσ hvMinus hvPlus) hψ.continuous hsupp
    fun t₀ _ ↦ ⟨{charCurve1 0 vMinus (rescaledTime σ t₀), charCurve1 0 vPlus (rescaledTime σ t₀),
      shockCurve1 0 vMinus vPlus (rescaledTime σ t₀)}, fun x hxF ↦ ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxF
  rcases hxF with ⟨hne1, hne2, hne3⟩
  have hh : ContinuousAt (dampingFactor σ) t₀ := (continuous_dampingFactor hσ).continuousAt
  have hc1 : ∀ v, ContinuousAt (fun t ↦ charCurve1 0 v (rescaledTime σ t)) t₀ := fun v ↦
    (hasDerivAt_charCurve1_rescaledTime hσ 0 v t₀).continuousAt
  have hs1 : ContinuousAt (fun t ↦ shockCurve1 0 vMinus vPlus (rescaledTime σ t)) t₀ :=
    (hasDerivAt_shockCurve1_rescaledTime hσ 0 vMinus vPlus t₀).continuousAt
  change Tendsto (fun t ↦ riemannSolV σ vMinus vPlus x t) _ _
  by_cases hv : vPlus < vMinus
  · have hfn (t : ℝ) : riemannSolV σ vMinus vPlus x t =
        if x < charCurve1 0 vMinus (rescaledTime σ t) then dampingFactor σ t * vMinus
        else if x < charCurve1 0 vPlus (rescaledTime σ t) then
          dampingFactor σ t * (1 * rarefactionStateV 0 x (rescaledTime σ t))
        else dampingFactor σ t * vPlus := by
      simp only [riemannSolV_def, hv, ↓reduceIte, one_mul]
    simp_rw [hfn]
    exact tendsto_ite_lt (hc1 vMinus) hne1 (fun _ ↦ (hh.mul continuousAt_const).continuousWithinAt)
      (fun hx1 ↦ tendsto_ite_lt (hc1 vPlus) hne2
        (fun hx2 ↦ continuousOn_rareBranch hσ 1 hvPlus hv hx1 hx2)
        (fun _ ↦ (hh.mul continuousAt_const).continuousWithinAt))
  · simp only [riemannSolV_def, hv, ↓reduceIte]
    exact tendsto_ite_lt hs1 hne3 (fun _ ↦ (hh.mul continuousAt_const).continuousWithinAt)
      (fun _ ↦ (hh.mul continuousAt_const).continuousWithinAt)

private lemma continuousOn_slice_riemannSolWReg {σ : ℝ → ℝ} (hσ : Continuous σ)
    (vMinus wMinus : ℝ) {vPlus : ℝ} (wPlus : ℝ) (hvPlus : 0 ≤ vPlus)
    {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hsupp : HasCompactSupport ψ) :
    ContinuousOn (fun t : ℝ ↦ ∫ x : ℝ, riemannSolWReg σ vMinus wMinus vPlus wPlus x t * ψ (x, t))
      (Set.Ici 0) := by
  refine continuousOn_sliceIntegral_of_tendsto_off_finite
    (isLocallyBoundedOnHalfPlane_riemannSolWReg hσ vMinus wMinus wPlus hvPlus)
    hψ.continuous hsupp fun t₀ _ ↦
      ⟨{charCurve1 0 vMinus (rescaledTime σ t₀), charCurve1 0 vPlus (rescaledTime σ t₀),
        shockCurve1 0 vMinus vPlus (rescaledTime σ t₀),
        contactCurve2 0 vPlus (rescaledTime σ t₀)}, fun x hxF ↦ ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxF
  rcases hxF with ⟨hne1, hne2, hne3, hne4⟩
  have hh : ContinuousAt (dampingFactor σ) t₀ := (continuous_dampingFactor hσ).continuousAt
  have hc1 : ∀ v, ContinuousAt (fun t ↦ charCurve1 0 v (rescaledTime σ t)) t₀ := fun v ↦
    (hasDerivAt_charCurve1_rescaledTime hσ 0 v t₀).continuousAt
  have hs1 : ContinuousAt (fun t ↦ shockCurve1 0 vMinus vPlus (rescaledTime σ t)) t₀ :=
    (hasDerivAt_shockCurve1_rescaledTime hσ 0 vMinus vPlus t₀).continuousAt
  have hc2 : ContinuousAt (fun t ↦ contactCurve2 0 vPlus (rescaledTime σ t)) t₀ :=
    (hasDerivAt_contactCurve2_rescaledTime hσ 0 vPlus t₀).continuousAt
  change Tendsto (fun t ↦ riemannSolWReg σ vMinus wMinus vPlus wPlus x t) _ _
  by_cases hv : vPlus < vMinus
  · have hfn (t : ℝ) : riemannSolWReg σ vMinus wMinus vPlus wPlus x t =
        if x < charCurve1 0 vMinus (rescaledTime σ t) then dampingFactor σ t * wMinus
        else if x < charCurve1 0 vPlus (rescaledTime σ t) then
          dampingFactor σ t * (wMinus / vMinus * rarefactionStateV 0 x (rescaledTime σ t))
        else if x < contactCurve2 0 vPlus (rescaledTime σ t) then
          dampingFactor σ t * (vPlus * wMinus / vMinus)
        else dampingFactor σ t * wPlus := by
      simp only [riemannSolWReg_def, hv, ↓reduceIte]
    simp_rw [hfn]
    exact tendsto_ite_lt (hc1 vMinus) hne1 (fun _ ↦ (hh.mul continuousAt_const).continuousWithinAt)
      (fun hx1 ↦ tendsto_ite_lt (hc1 vPlus) hne2
        (fun hx2 ↦ continuousOn_rareBranch hσ (wMinus / vMinus) hvPlus hv hx1 hx2)
        (fun _ ↦ tendsto_ite_lt hc2 hne4 (fun _ ↦ (hh.mul continuousAt_const).continuousWithinAt)
          (fun _ ↦ (hh.mul continuousAt_const).continuousWithinAt)))
  · by_cases heq : vMinus = vPlus
    · subst heq
      have hfn (t : ℝ) : riemannSolWReg σ vMinus wMinus vMinus wPlus x t =
          if x < contactCurve2 0 vMinus (rescaledTime σ t) then dampingFactor σ t * wMinus
          else dampingFactor σ t * wPlus := by
        by_cases hlt : x < contactCurve2 0 vMinus (rescaledTime σ t)
        · simp only [hlt, ↓reduceIte]
          exact riemannSolWReg_of_eq_left σ vMinus wMinus wPlus hlt
        · simp only [hlt, ↓reduceIte]
          exact riemannSolWReg_of_eq_right σ vMinus wMinus wPlus (not_lt.mp hlt)
      simp_rw [hfn]
      exact tendsto_ite_lt hc2 hne4 (fun _ ↦ (hh.mul continuousAt_const).continuousWithinAt)
        (fun _ ↦ (hh.mul continuousAt_const).continuousWithinAt)
    · by_cases hv0 : vMinus = 0
      · subst hv0
        have hfn (t : ℝ) : riemannSolWReg σ 0 wMinus vPlus wPlus x t =
            if x < contactCurve2 0 vPlus (rescaledTime σ t) then dampingFactor σ t * wMinus
            else dampingFactor σ t * wPlus := by
          by_cases hlt : x < contactCurve2 0 vPlus (rescaledTime σ t)
          · simp only [hlt, ↓reduceIte]
            exact riemannSolWReg_of_deltaShock_left σ wMinus wPlus hvPlus hlt
          · simp only [hlt, ↓reduceIte]
            exact riemannSolWReg_of_deltaShock_right σ wMinus wPlus hvPlus (not_lt.mp hlt)
        simp_rw [hfn]
        exact tendsto_ite_lt hc2 hne4 (fun _ ↦ (hh.mul continuousAt_const).continuousWithinAt)
          (fun _ ↦ (hh.mul continuousAt_const).continuousWithinAt)
      · have hfn (t : ℝ) : riemannSolWReg σ vMinus wMinus vPlus wPlus x t =
            if x < shockCurve1 0 vMinus vPlus (rescaledTime σ t) then dampingFactor σ t * wMinus
            else if x < contactCurve2 0 vPlus (rescaledTime σ t) then
              dampingFactor σ t * (vPlus * wMinus / vMinus)
            else dampingFactor σ t * wPlus := by
          simp only [riemannSolWReg_def, hv, heq, hv0, ↓reduceIte]
        simp_rw [hfn]
        exact tendsto_ite_lt hs1 hne3 (fun _ ↦ (hh.mul continuousAt_const).continuousWithinAt)
          (fun _ ↦ tendsto_ite_lt hc2 hne4 (fun _ ↦ (hh.mul continuousAt_const).continuousWithinAt)
            (fun _ ↦ (hh.mul continuousAt_const).continuousWithinAt))

private lemma riemann_support_vanish {σ : ℝ → ℝ} (u f : ℝ → ℝ → ℝ) {ψ : ℝ × ℝ → ℝ}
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

private lemma integral_split_one (a : ℝ) {H : ℝ → ℝ} (hH : Integrable H) :
    ∫ x : ℝ, H x = (∫ x in Set.Iic a, H x) + ∫ x in Set.Ioi a, H x :=
  (intervalIntegral.integral_Iic_add_Ioi hH.integrableOn hH.integrableOn).symm

private lemma integral_split_two {a b : ℝ} (hab : a ≤ b) {H : ℝ → ℝ} (hH : Integrable H) :
    ∫ x : ℝ, H x = (∫ x in Set.Iic a, H x) + (∫ x in Set.Ioc a b, H x) +
      ∫ x in Set.Ioi b, H x := by
  rw [integral_split_one a hH]
  nth_rw 1 [← Ioc_union_Ioi_eq_Ioi hab]
  rw [setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hH.integrableOn hH.integrableOn,
    add_assoc]

private lemma integral_split_three {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    {H : ℝ → ℝ} (hH : Integrable H) :
    ∫ x : ℝ, H x = (∫ x in Set.Iic a, H x) + (∫ x in Set.Ioc a b, H x) +
      (∫ x in Set.Ioc b c, H x) + ∫ x in Set.Ioi c, H x := by
  rw [integral_split_two hab hH]
  nth_rw 1 [← Ioc_union_Ioi_eq_Ioi hbc]
  rw [setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hH.integrableOn hH.integrableOn]
  ring

private lemma riemannSol_v_cauchy_eq {σ : ℝ → ℝ} (hσ : Continuous σ)
    {vMinus vPlus : ℝ} (hvMinus : 0 ≤ vMinus) (hvPlus : 0 ≤ vPlus)
    {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hsupp : HasCompactSupport ψ) :
    (∫ t in Set.Ioi (0 : ℝ), ∫ x : ℝ, (riemannSolV σ vMinus vPlus x t * partialT ψ x t +
        langmuirFluxV (dampingFactor σ t) (riemannSolV σ vMinus vPlus x t) * partialX ψ x t -
        σ t * riemannSolV σ vMinus vPlus x t * ψ (x, t))) +
      ∫ x : ℝ, riemannInitV vMinus vPlus x * ψ (x, 0) = 0 := by
  have hv_bdd := isLocallyBoundedOnHalfPlane_riemannSolV hσ hvMinus hvPlus
  have hv_nn : ∀ x t : ℝ, 0 ≤ t → 0 ≤ riemannSolV σ vMinus vPlus x t := fun x t _ ↦
    riemannSolV_nonneg σ hvMinus hvPlus x t
  let S : ℝ → ℝ := fun s ↦ ∫ x : ℝ, riemannSolV σ vMinus vPlus x s * ψ (x, s)
  let g : ℝ → ℝ := fun s ↦ ∫ x : ℝ, (riemannSolV σ vMinus vPlus x s * partialT ψ x s +
    langmuirFluxV (dampingFactor σ s) (riemannSolV σ vMinus vPlus x s) * partialX ψ x s -
    σ s * riemannSolV σ vMinus vPlus x s * ψ (x, s))
  have hS0 : S 0 = ∫ x : ℝ, riemannInitV vMinus vPlus x * ψ (x, 0) := by
    dsimp only [S]; congr 1 with x; rw [riemannSolV_zero]
  have hg_Ioi : IntegrableOn g (Set.Ioi 0) := by
    have hg_eq : g = fun s ↦ ∫ x : ℝ, (riemannSolV σ vMinus vPlus x s * partialT ψ x s +
        langmuirFluxW (dampingFactor σ s) (riemannSolV σ vMinus vPlus x s)
          (riemannSolV σ vMinus vPlus x s) * partialX ψ x s -
        σ s * riemannSolV σ vMinus vPlus x s * ψ (x, s)) := by
      dsimp only [g]; simp_rw [langmuirFluxV_def, langmuirFluxW_def]
    rw [hg_eq]; exact integrableOn_Ioi_slice_bulkTest hσ hv_bdd hv_nn hv_bdd hψ hsupp
  rw [← hS0]
  refine setIntegral_Ioi_eq_neg_zero_of_hasDerivAt_off_finset (g := g)
    (continuousOn_slice_riemannSolV hσ hvMinus hvPlus hψ hsupp)
    (riemann_support_vanish _ (fun x s ↦ langmuirFluxV (dampingFactor σ s)
      (riemannSolV σ vMinus vPlus x s)) hsupp) hg_Ioi ∅ ?_
  intro t ht; have ht_pos : 0 < t := ht.1
  have hτ_pos : 0 < rescaledTime σ t := (rescaledTime_pos_iff hσ).mpr ht_pos
  have hh_pos : 0 < dampingFactor σ t := dampingFactor_pos σ t
  have hh_ne := hh_pos.ne'
  have hg_int : Integrable (fun x ↦ riemannSolV σ vMinus vPlus x t * partialT ψ x t +
      langmuirFluxV (dampingFactor σ t) (riemannSolV σ vMinus vPlus x t) * partialX ψ x t -
      σ t * riemannSolV σ vMinus vPlus x t * ψ (x, t)) := by
    simpa [langmuirFluxV_def, langmuirFluxW_def] using
      integrable_slice_bulkTest hσ hv_bdd hv_nn hv_bdd hψ hsupp ht_pos.le
  have hv_int : ∀ s : ℝ, Integrable (fun x ↦ riemannSolV σ vMinus vPlus x s * ψ (x, s)) :=
    fun s ↦ ((integrability_psi_and_partials_slices hψ hsupp s).1.norm.const_mul
      (dampingFactor σ s * max vMinus vPlus)).mono'
      ((hv_bdd.1.comp (measurable_id.prodMk measurable_const)).mul
        (hψ.continuous.comp
          (continuous_id.prodMk continuous_const)).measurable).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (abs_riemannSolV_le σ hvMinus hvPlus x s)
          (abs_nonneg _))
  by_cases hv : vPlus < vMinus
  · let γ₀ : ℝ → ℝ := fun s ↦ charCurve1 0 vMinus (rescaledTime σ s)
    let γ₁ : ℝ → ℝ := fun s ↦ charCurve1 0 vPlus (rescaledTime σ s)
    have hev_pos : ∀ᶠ s in 𝓝 t, 0 < rescaledTime σ s :=
      (continuous_rescaledTime hσ).continuousAt.preimage_mem_nhds (Ioi_mem_nhds hτ_pos)
    have hev_le : ∀ᶠ s in 𝓝 t, γ₀ s ≤ γ₁ s := hev_pos.mono fun s hs ↦
      (charCurve1_lt_charCurve1 (by linarith) hv hs).le
    have hS_split : ∀ᶠ s in 𝓝 t, S s =
        (∫ x in Set.Iic (γ₀ s), (dampingFactor σ s * vMinus) * ψ (x, s)) +
          (∫ x in Set.Ioc (γ₀ s) (γ₁ s), (dampingFactor σ s *
            (1 * rarefactionStateV 0 x (rescaledTime σ s))) * ψ (x, s)) +
          ∫ x in Set.Ioi (γ₁ s), (dampingFactor σ s * vPlus) * ψ (x, s) := by
      filter_upwards [hev_pos, hev_le] with s hsτ hsle
      dsimp only [S]; rw [integral_split_two hsle (hv_int s)]
      congr 1
      · congr 1
        · refine setIntegral_congr_off_finite measurableSet_Iic {γ₀ s} fun x hx ↦ ?_
          rw [riemannSolV_of_rare_left σ hv (lt_of_le_of_ne hx.1 (by simpa using hx.2))]
        · refine setIntegral_congr_off_finite measurableSet_Ioc {γ₁ s} fun x hx ↦ ?_
          rw [riemannSolV_of_rare_fan σ hvPlus hv hsτ hx.1.1.le hx.1.2, one_mul]
      · refine setIntegral_congr_off_finite measurableSet_Ioi ∅ fun x hx ↦ ?_
        have hle1 : γ₁ s ≤ x := le_of_lt hx.1
        rw [riemannSolV_of_rare_right σ hv (hsle.trans hle1) hle1]
    have hdL := hasDerivAt_leftRay_const hσ hψ hsupp
      (hasDerivAt_charCurve1_rescaledTime hσ 0 vMinus t) (U₀ := vMinus)
      (Φ₀ := langmuirFluxV (dampingFactor σ t) (dampingFactor σ t * vMinus))
    have hdM := hasDerivAt_midSector_rarefaction hσ hψ ht_pos (x₀ := 0) (r := 1)
      (by rw [charCurve1_def, zero_add]; exact div_pos hτ_pos (by positivity))
      (hasDerivAt_charCurve1_rescaledTime hσ 0 vMinus t)
      (hasDerivAt_charCurve1_rescaledTime hσ 0 vPlus t) hev_le
    have hdR := hasDerivAt_rightRay_const hσ hψ hsupp
      (hasDerivAt_charCurve1_rescaledTime hσ 0 vPlus t) (U₀ := vPlus)
      (Φ₀ := langmuirFluxV (dampingFactor σ t) (dampingFactor σ t * vPlus))
    have hg_split : g t =
        (∫ x in Set.Iic (γ₀ t), ((dampingFactor σ t * vMinus) * partialT ψ x t +
          langmuirFluxV (dampingFactor σ t) (dampingFactor σ t * vMinus) * partialX ψ x t -
          σ t * (dampingFactor σ t * vMinus) * ψ (x, t))) +
        (∫ x in Set.Ioc (γ₀ t) (γ₁ t), ((dampingFactor σ t *
            (1 * rarefactionStateV 0 x (rescaledTime σ t))) * partialT ψ x t +
          (1 * auxFluxV (rarefactionStateV 0 x (rescaledTime σ t))) * partialX ψ x t -
          σ t * (dampingFactor σ t * (1 * rarefactionStateV 0 x (rescaledTime σ t))) *
            ψ (x, t))) +
        ∫ x in Set.Ioi (γ₁ t), ((dampingFactor σ t * vPlus) * partialT ψ x t +
          langmuirFluxV (dampingFactor σ t) (dampingFactor σ t * vPlus) * partialX ψ x t -
          σ t * (dampingFactor σ t * vPlus) * ψ (x, t)) := by
      dsimp only [g]; rw [integral_split_two hev_le.self_of_nhds hg_int]
      congr 1
      · congr 1
        · refine setIntegral_congr_off_finite measurableSet_Iic {γ₀ t} fun x hx ↦ ?_
          rw [riemannSolV_of_rare_left σ hv (lt_of_le_of_ne hx.1 (by simpa using hx.2))]
        · refine setIntegral_congr_off_finite measurableSet_Ioc {γ₁ t} fun x hx ↦ ?_
          rw [riemannSolV_of_rare_fan σ hvPlus hv hτ_pos hx.1.1.le hx.1.2,
            langmuirFluxV_mul_eq hh_ne]; ring
      · refine setIntegral_congr_off_finite measurableSet_Ioi ∅ fun x hx ↦ ?_
        have hle1 : γ₁ t ≤ x := le_of_lt hx.1
        rw [riemannSolV_of_rare_right σ hv (hev_le.self_of_nhds.trans hle1) hle1]
    rw [hg_split]
    refine ((hdL.add hdM).add hdR).congr_of_eventuallyEq hS_split |>.congr_deriv ?_
    dsimp only [γ₀, γ₁]
    have h0 : rarefactionStateV 0 (charCurve1 0 vMinus (rescaledTime σ t)) (rescaledTime σ t) =
        vMinus := rarefactionStateV_charCurve1 0 (hvPlus.trans hv.le) hτ_pos
    have h1 : rarefactionStateV 0 (charCurve1 0 vPlus (rescaledTime σ t)) (rescaledTime σ t) =
        vPlus := rarefactionStateV_charCurve1 0 hvPlus hτ_pos
    have hb0 : (1 * auxFluxV vMinus - dampingFactor σ t * (1 * vMinus) *
          charSpeed1 (dampingFactor σ t) vMinus) -
        (langmuirFluxV (dampingFactor σ t) (dampingFactor σ t * vMinus) -
          dampingFactor σ t * vMinus * charSpeed1 (dampingFactor σ t) vMinus) = 0 := by
      rw [langmuirFluxV_mul_eq hh_ne]; ring
    have hb1 : (langmuirFluxV (dampingFactor σ t) (dampingFactor σ t * vPlus) -
          dampingFactor σ t * vPlus * charSpeed1 (dampingFactor σ t) vPlus) -
        (1 * auxFluxV vPlus - dampingFactor σ t * (1 * vPlus) *
          charSpeed1 (dampingFactor σ t) vPlus) = 0 := by
      rw [langmuirFluxV_mul_eq hh_ne]; ring
    simp_rw [one_mul, h0, h1] at *
    linear_combination hb0 * ψ (charCurve1 0 vMinus (rescaledTime σ t), t) +
      hb1 * ψ (charCurve1 0 vPlus (rescaledTime σ t), t)
  · have hvle : vMinus ≤ vPlus := not_lt.mp hv
    let γ : ℝ → ℝ := fun s ↦ shockCurve1 0 vMinus vPlus (rescaledTime σ s)
    have hS_split : ∀ᶠ s in 𝓝 t, S s =
        (∫ x in Set.Iic (γ s), (dampingFactor σ s * vMinus) * ψ (x, s)) +
          ∫ x in Set.Ioi (γ s), (dampingFactor σ s * vPlus) * ψ (x, s) := by
      filter_upwards with s
      dsimp only [S]; rw [integral_split_one (γ s) (hv_int s)]
      congr 1
      · refine setIntegral_congr_off_finite measurableSet_Iic {γ s} fun x hx ↦ ?_
        rw [riemannSolV_of_shock_left σ hvle (lt_of_le_of_ne hx.1 (by simpa using hx.2))]
      · refine setIntegral_congr_off_finite measurableSet_Ioi ∅ fun x hx ↦ ?_
        rw [riemannSolV_of_shock_right σ hvle (le_of_lt hx.1)]
    have hdL := hasDerivAt_leftRay_const hσ hψ hsupp
      (hasDerivAt_shockCurve1_rescaledTime hσ 0 vMinus vPlus t) (U₀ := vMinus)
      (Φ₀ := langmuirFluxV (dampingFactor σ t) (dampingFactor σ t * vMinus))
    have hdR := hasDerivAt_rightRay_const hσ hψ hsupp
      (hasDerivAt_shockCurve1_rescaledTime hσ 0 vMinus vPlus t) (U₀ := vPlus)
      (Φ₀ := langmuirFluxV (dampingFactor σ t) (dampingFactor σ t * vPlus))
    have hg_split : g t =
        (∫ x in Set.Iic (γ t), ((dampingFactor σ t * vMinus) * partialT ψ x t +
          langmuirFluxV (dampingFactor σ t) (dampingFactor σ t * vMinus) * partialX ψ x t -
          σ t * (dampingFactor σ t * vMinus) * ψ (x, t))) +
        ∫ x in Set.Ioi (γ t), ((dampingFactor σ t * vPlus) * partialT ψ x t +
          langmuirFluxV (dampingFactor σ t) (dampingFactor σ t * vPlus) * partialX ψ x t -
          σ t * (dampingFactor σ t * vPlus) * ψ (x, t)) := by
      dsimp only [g]; rw [integral_split_one (γ t) hg_int]
      congr 1
      · refine setIntegral_congr_off_finite measurableSet_Iic {γ t} fun x hx ↦ ?_
        rw [riemannSolV_of_shock_left σ hvle (lt_of_le_of_ne hx.1 (by simpa using hx.2))]
      · refine setIntegral_congr_off_finite measurableSet_Ioi ∅ fun x hx ↦ ?_
        rw [riemannSolV_of_shock_right σ hvle (le_of_lt hx.1)]
    rw [hg_split]
    refine (hdL.add hdR).congr_of_eventuallyEq hS_split |>.congr_deriv ?_
    dsimp only [γ]
    have hb : (langmuirFluxV (dampingFactor σ t) (dampingFactor σ t * vPlus) -
          dampingFactor σ t * vPlus * (1 / ((1 + vMinus) * (1 + vPlus) * dampingFactor σ t))) -
        (langmuirFluxV (dampingFactor σ t) (dampingFactor σ t * vMinus) -
          dampingFactor σ t * vMinus * (1 / ((1 + vMinus) * (1 + vPlus) * dampingFactor σ t))) =
        0 := by
      rw [langmuirFluxV_mul_eq hh_ne, langmuirFluxV_mul_eq hh_ne, auxFluxV_def, auxFluxV_def]
      have h1m : 1 + vMinus ≠ 0 := by linarith
      have h1p : 1 + vPlus ≠ 0 := by linarith
      field_simp [h1m, h1p, hh_ne]; ring
    linear_combination hb * ψ (shockCurve1 0 vMinus vPlus (rescaledTime σ t), t)

private lemma riemannSol_w_cauchy_eq_classical {σ : ℝ → ℝ} (hσ : Continuous σ)
    {vMinus : ℝ} (wMinus : ℝ) {vPlus : ℝ} (wPlus : ℝ)
    (hvMinus : 0 ≤ vMinus) (hvPlus : 0 ≤ vPlus) (hclass : vMinus ≠ 0 ∨ vPlus ≤ 0)
    {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hsupp : HasCompactSupport ψ) :
    ((riemannSolWMeasure hσ vMinus wMinus wPlus hvPlus).borelIntegral (fun p ↦
        partialT ψ p.1.1 p.1.2 + (1 / (dampingFactor σ p.1.2 +
          riemannSolV σ vMinus vPlus p.1.1 p.1.2)) * partialX ψ p.1.1 p.1.2 -
        σ p.1.2 * ψ p.1)) + ∫ x : ℝ, riemannInitW wMinus wPlus x * ψ (x, 0) = 0 := by
  have hv_bdd := isLocallyBoundedOnHalfPlane_riemannSolV hσ hvMinus hvPlus
  have hw_bdd := isLocallyBoundedOnHalfPlane_riemannSolWReg hσ vMinus wMinus wPlus hvPlus
  have hv_nn : ∀ x t : ℝ, 0 ≤ t → 0 ≤ riemannSolV σ vMinus vPlus x t := fun x t _ ↦
    riemannSolV_nonneg σ hvMinus hvPlus x t
  rw [riemannSolWMeasure_eq_fun_of_classical hσ wMinus wPlus hvPlus hclass,
    borelIntegral_testOp_fun_eq hσ hv_bdd hv_nn hw_bdd hψ hsupp]
  let S : ℝ → ℝ := fun s ↦ ∫ x : ℝ, riemannSolWReg σ vMinus wMinus vPlus wPlus x s * ψ (x, s)
  let g : ℝ → ℝ := fun s ↦ ∫ x : ℝ,
    (riemannSolWReg σ vMinus wMinus vPlus wPlus x s * partialT ψ x s +
      langmuirFluxW (dampingFactor σ s) (riemannSolV σ vMinus vPlus x s)
        (riemannSolWReg σ vMinus wMinus vPlus wPlus x s) * partialX ψ x s -
      σ s * riemannSolWReg σ vMinus wMinus vPlus wPlus x s * ψ (x, s))
  have hS0 : S 0 = ∫ x : ℝ, riemannInitW wMinus wPlus x * ψ (x, 0) := by
    dsimp only [S]; congr 1 with x; rw [riemannSolWReg_zero]
  rw [← hS0]
  refine setIntegral_Ioi_eq_neg_zero_of_hasDerivAt_off_finset (g := g)
    (continuousOn_slice_riemannSolWReg hσ vMinus wMinus wPlus hvPlus hψ hsupp)
    (riemann_support_vanish _ (fun x s ↦ langmuirFluxW (dampingFactor σ s)
      (riemannSolV σ vMinus vPlus x s) (riemannSolWReg σ vMinus wMinus vPlus wPlus x s)) hsupp)
    (integrableOn_Ioi_slice_bulkTest hσ hv_bdd hv_nn hw_bdd hψ hsupp) ∅ ?_
  intro t ht; have ht_pos : 0 < t := ht.1
  have hτ_pos : 0 < rescaledTime σ t := (rescaledTime_pos_iff hσ).mpr ht_pos
  have hh_pos : 0 < dampingFactor σ t := dampingFactor_pos σ t
  have hh_ne := hh_pos.ne'
  have hg_int := integrable_slice_bulkTest hσ hv_bdd hv_nn hw_bdd hψ hsupp ht_pos.le
  have hw_int : ∀ s : ℝ,
      Integrable (fun x ↦ riemannSolWReg σ vMinus wMinus vPlus wPlus x s * ψ (x, s)) := fun s ↦
    ((integrability_psi_and_partials_slices hψ hsupp s).1.norm.const_mul
      (dampingFactor σ s * max |wMinus| (max |wPlus| |vPlus * wMinus / vMinus|))).mono'
      ((hw_bdd.1.comp (measurable_id.prodMk measurable_const)).mul
        (hψ.continuous.comp
          (continuous_id.prodMk continuous_const)).measurable).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (abs_riemannSolWReg_le σ vMinus wMinus wPlus hvPlus x s)
          (abs_nonneg _))
  by_cases hv : vPlus < vMinus
  · have hvMinus_pos : 0 < vMinus := hvPlus.trans_lt hv
    let γ₀ : ℝ → ℝ := fun s ↦ charCurve1 0 vMinus (rescaledTime σ s)
    let γ₁ : ℝ → ℝ := fun s ↦ charCurve1 0 vPlus (rescaledTime σ s)
    let γ₂ : ℝ → ℝ := fun s ↦ contactCurve2 0 vPlus (rescaledTime σ s)
    let r := wMinus / vMinus; let wMid := vPlus * wMinus / vMinus
    have hev_pos : ∀ᶠ s in 𝓝 t, 0 < rescaledTime σ s :=
      (continuous_rescaledTime hσ).continuousAt.preimage_mem_nhds (Ioi_mem_nhds hτ_pos)
    have hev_01 : ∀ᶠ s in 𝓝 t, γ₀ s ≤ γ₁ s := hev_pos.mono fun s hs ↦
      (charCurve1_lt_charCurve1 (by linarith) hv hs).le
    have hev_12 : ∀ᶠ s in 𝓝 t, γ₁ s ≤ γ₂ s := by
      rcases hvPlus.eq_or_lt with rfl | hvp
      · exact Eventually.of_forall fun s ↦ by
          dsimp only [γ₁, γ₂]; rw [charCurve1_def, contactCurve2_def]; simp
      · exact hev_pos.mono fun s hs ↦ (charCurve1_lt_contactCurve2 hvp hs).le
    have hS_split : ∀ᶠ s in 𝓝 t, S s =
        (∫ x in Set.Iic (γ₀ s), (dampingFactor σ s * wMinus) * ψ (x, s)) +
          (∫ x in Set.Ioc (γ₀ s) (γ₁ s), (dampingFactor σ s *
            (r * rarefactionStateV 0 x (rescaledTime σ s))) * ψ (x, s)) +
          (∫ x in Set.Ioc (γ₁ s) (γ₂ s), (dampingFactor σ s * wMid) * ψ (x, s)) +
          ∫ x in Set.Ioi (γ₂ s), (dampingFactor σ s * wPlus) * ψ (x, s) := by
      filter_upwards [hev_01, hev_12] with s h01 h12
      dsimp only [S]; rw [integral_split_three h01 h12 (hw_int s)]
      congr 1
      · congr 1
        · congr 1
          · refine setIntegral_congr_off_finite measurableSet_Iic {γ₀ s} fun x hx ↦ ?_
            rw [riemannSolWReg_of_rare_left σ wMinus wPlus hv
              (lt_of_le_of_ne hx.1 (by simpa using hx.2))]
          · refine setIntegral_congr_off_finite measurableSet_Ioc {γ₁ s} fun x hx ↦ ?_
            rw [riemannSolWReg_of_rare_fan σ wMinus wPlus hv hx.1.1.le
              (lt_of_le_of_ne hx.1.2 (by simpa using hx.2))]
        · refine setIntegral_congr_off_finite measurableSet_Ioc {γ₂ s} fun x hx ↦ ?_
          rw [riemannSolWReg_of_rare_mid σ wMinus wPlus hv (h01.trans hx.1.1.le) hx.1.1.le
            (lt_of_le_of_ne hx.1.2 (by simpa using hx.2))]
      · refine setIntegral_congr_off_finite measurableSet_Ioi ∅ fun x hx ↦ ?_
        have hle2 : γ₂ s ≤ x := le_of_lt hx.1
        rw [riemannSolWReg_of_rare_right σ wMinus wPlus hv ((h01.trans h12).trans hle2)
          (h12.trans hle2) hle2]
    have hd0 := hasDerivAt_leftRay_const hσ hψ hsupp
      (hasDerivAt_charCurve1_rescaledTime hσ 0 vMinus t) (U₀ := wMinus)
      (Φ₀ := langmuirFluxW (dampingFactor σ t) (dampingFactor σ t * vMinus)
        (dampingFactor σ t * wMinus))
    have hd1 := hasDerivAt_midSector_rarefaction hσ hψ ht_pos (x₀ := 0) (r := r)
      (by rw [charCurve1_def, zero_add]; exact div_pos hτ_pos (by positivity))
      (hasDerivAt_charCurve1_rescaledTime hσ 0 vMinus t)
      (hasDerivAt_charCurve1_rescaledTime hσ 0 vPlus t) hev_01
    have hd2 := hasDerivAt_midSector_const hσ hψ hsupp
      (hasDerivAt_charCurve1_rescaledTime hσ 0 vPlus t)
      (hasDerivAt_contactCurve2_rescaledTime hσ 0 vPlus t)
      (U₀ := wMid) (Φ₀ := langmuirFluxW (dampingFactor σ t) (dampingFactor σ t * vPlus)
        (dampingFactor σ t * wMid)) hev_12
    have hd3 := hasDerivAt_rightRay_const hσ hψ hsupp
      (hasDerivAt_contactCurve2_rescaledTime hσ 0 vPlus t) (U₀ := wPlus)
      (Φ₀ := langmuirFluxW (dampingFactor σ t) (dampingFactor σ t * vPlus)
        (dampingFactor σ t * wPlus))
    have hg_split : g t =
        (∫ x in Set.Iic (γ₀ t), ((dampingFactor σ t * wMinus) * partialT ψ x t +
          langmuirFluxW (dampingFactor σ t) (dampingFactor σ t * vMinus)
            (dampingFactor σ t * wMinus) * partialX ψ x t -
          σ t * (dampingFactor σ t * wMinus) * ψ (x, t))) +
        (∫ x in Set.Ioc (γ₀ t) (γ₁ t), ((dampingFactor σ t *
            (r * rarefactionStateV 0 x (rescaledTime σ t))) * partialT ψ x t +
          (r * auxFluxV (rarefactionStateV 0 x (rescaledTime σ t))) * partialX ψ x t -
          σ t * (dampingFactor σ t *
            (r * rarefactionStateV 0 x (rescaledTime σ t))) * ψ (x, t))) +
        (∫ x in Set.Ioc (γ₁ t) (γ₂ t), ((dampingFactor σ t * wMid) * partialT ψ x t +
          langmuirFluxW (dampingFactor σ t) (dampingFactor σ t * vPlus)
            (dampingFactor σ t * wMid) * partialX ψ x t -
          σ t * (dampingFactor σ t * wMid) * ψ (x, t))) +
        ∫ x in Set.Ioi (γ₂ t), ((dampingFactor σ t * wPlus) * partialT ψ x t +
          langmuirFluxW (dampingFactor σ t) (dampingFactor σ t * vPlus)
            (dampingFactor σ t * wPlus) * partialX ψ x t -
          σ t * (dampingFactor σ t * wPlus) * ψ (x, t)) := by
      have h01t := hev_01.self_of_nhds; have h12t := hev_12.self_of_nhds
      dsimp only [g]; rw [integral_split_three h01t h12t hg_int]
      congr 1
      · congr 1
        · congr 1
          · refine setIntegral_congr_off_finite measurableSet_Iic {γ₀ t} fun x hx ↦ ?_
            have hlt : x < γ₀ t := lt_of_le_of_ne hx.1 (by simpa using hx.2)
            rw [riemannSolWReg_of_rare_left σ wMinus wPlus hv hlt,
              riemannSolV_of_rare_left σ hv hlt]
          · refine setIntegral_congr_off_finite measurableSet_Ioc {γ₁ t} fun x hx ↦ ?_
            have hlt : x < γ₁ t := lt_of_le_of_ne hx.1.2 (by simpa using hx.2)
            rw [riemannSolWReg_of_rare_fan σ wMinus wPlus hv hx.1.1.le hlt,
              riemannSolV_of_rare_fan σ hvPlus hv hτ_pos hx.1.1.le hx.1.2,
              langmuirFluxW_mul_eq hh_ne, auxFluxW_def, auxFluxV_def]
            ring
        · refine setIntegral_congr_off_finite measurableSet_Ioc {γ₂ t} fun x hx ↦ ?_
          have hlt : x < γ₂ t := lt_of_le_of_ne hx.1.2 (by simpa using hx.2)
          rw [riemannSolWReg_of_rare_mid σ wMinus wPlus hv (h01t.trans hx.1.1.le) hx.1.1.le hlt,
            riemannSolV_of_rare_right σ hv (h01t.trans hx.1.1.le) hx.1.1.le]
      · refine setIntegral_congr_off_finite measurableSet_Ioi ∅ fun x hx ↦ ?_
        have hle2 : γ₂ t ≤ x := le_of_lt hx.1
        rw [riemannSolWReg_of_rare_right σ wMinus wPlus hv ((h01t.trans h12t).trans hle2)
          (h12t.trans hle2) hle2,
          riemannSolV_of_rare_right σ hv ((h01t.trans h12t).trans hle2) (h12t.trans hle2)]
    rw [hg_split]
    refine (((hd0.add hd1).add hd2).add hd3).congr_of_eventuallyEq hS_split |>.congr_deriv ?_
    dsimp only [γ₀, γ₁, γ₂]
    have hV0 := rarefactionStateV_charCurve1 0 (hvPlus.trans hv.le) hτ_pos
    have hV1 := rarefactionStateV_charCurve1 0 hvPlus hτ_pos
    have h1vm : 1 + vMinus ≠ 0 := by linarith
    have h1vp : 1 + vPlus ≠ 0 := by linarith
    have hb0 : (r * auxFluxV vMinus - dampingFactor σ t * (r * vMinus) *
          charSpeed1 (dampingFactor σ t) vMinus) -
        (langmuirFluxW (dampingFactor σ t) (dampingFactor σ t * vMinus)
            (dampingFactor σ t * wMinus) -
          dampingFactor σ t * wMinus * charSpeed1 (dampingFactor σ t) vMinus) = 0 := by
      rw [langmuirFluxW_mul_eq hh_ne, auxFluxW_def, auxFluxV_def]
      dsimp only [r]; field_simp [hvMinus_pos.ne']; ring
    have hb1 : (langmuirFluxW (dampingFactor σ t) (dampingFactor σ t * vPlus)
            (dampingFactor σ t * wMid) -
          dampingFactor σ t * wMid * charSpeed1 (dampingFactor σ t) vPlus) -
        (r * auxFluxV vPlus - dampingFactor σ t * (r * vPlus) *
          charSpeed1 (dampingFactor σ t) vPlus) = 0 := by
      rw [langmuirFluxW_mul_eq hh_ne, auxFluxW_def, auxFluxV_def]
      dsimp only [r, wMid]; field_simp [hvMinus_pos.ne']; ring
    have hb2 : (langmuirFluxW (dampingFactor σ t) (dampingFactor σ t * vPlus)
            (dampingFactor σ t * wPlus) -
          dampingFactor σ t * wPlus * charSpeed2 (dampingFactor σ t) vPlus) -
        (langmuirFluxW (dampingFactor σ t) (dampingFactor σ t * vPlus)
            (dampingFactor σ t * wMid) -
          dampingFactor σ t * wMid * charSpeed2 (dampingFactor σ t) vPlus) = 0 := by
      rw [charSpeed2_def, langmuirFluxW_mul_eq hh_ne, langmuirFluxW_mul_eq hh_ne,
        auxFluxW_def, auxFluxW_def]
      field_simp [h1vp, hh_ne]; ring
    rw [hV0, hV1]
    linear_combination hb0 * ψ (charCurve1 0 vMinus (rescaledTime σ t), t) +
      hb1 * ψ (charCurve1 0 vPlus (rescaledTime σ t), t) +
      hb2 * ψ (contactCurve2 0 vPlus (rescaledTime σ t), t)
  · have hvle : vMinus ≤ vPlus := not_lt.mp hv
    rcases hvle.eq_or_lt with rfl | hvlt
    · let γ : ℝ → ℝ := fun s ↦ contactCurve2 0 vMinus (rescaledTime σ s)
      have hS_split : ∀ᶠ s in 𝓝 t, S s =
          (∫ x in Set.Iic (γ s), (dampingFactor σ s * wMinus) * ψ (x, s)) +
            ∫ x in Set.Ioi (γ s), (dampingFactor σ s * wPlus) * ψ (x, s) := by
        filter_upwards with s
        dsimp only [S]; rw [integral_split_one (γ s) (hw_int s)]
        congr 1
        · refine setIntegral_congr_off_finite measurableSet_Iic {γ s} fun x hx ↦ ?_
          rw [riemannSolWReg_of_eq_left σ vMinus wMinus wPlus
            (lt_of_le_of_ne hx.1 (by simpa using hx.2))]
        · refine setIntegral_congr_off_finite measurableSet_Ioi ∅ fun x hx ↦ ?_
          rw [riemannSolWReg_of_eq_right σ vMinus wMinus wPlus (le_of_lt hx.1)]
      have hdL := hasDerivAt_leftRay_const hσ hψ hsupp
        (hasDerivAt_contactCurve2_rescaledTime hσ 0 vMinus t) (U₀ := wMinus)
        (Φ₀ := langmuirFluxW (dampingFactor σ t) (dampingFactor σ t * vMinus)
          (dampingFactor σ t * wMinus))
      have hdR := hasDerivAt_rightRay_const hσ hψ hsupp
        (hasDerivAt_contactCurve2_rescaledTime hσ 0 vMinus t) (U₀ := wPlus)
        (Φ₀ := langmuirFluxW (dampingFactor σ t) (dampingFactor σ t * vMinus)
          (dampingFactor σ t * wPlus))
      have hg_split : g t =
          (∫ x in Set.Iic (γ t), ((dampingFactor σ t * wMinus) * partialT ψ x t +
            langmuirFluxW (dampingFactor σ t) (dampingFactor σ t * vMinus)
              (dampingFactor σ t * wMinus) * partialX ψ x t -
            σ t * (dampingFactor σ t * wMinus) * ψ (x, t))) +
          ∫ x in Set.Ioi (γ t), ((dampingFactor σ t * wPlus) * partialT ψ x t +
            langmuirFluxW (dampingFactor σ t) (dampingFactor σ t * vMinus)
              (dampingFactor σ t * wPlus) * partialX ψ x t -
            σ t * (dampingFactor σ t * wPlus) * ψ (x, t)) := by
        dsimp only [g]; rw [integral_split_one (γ t) hg_int]
        congr 1
        · refine setIntegral_congr_off_finite measurableSet_Iic {γ t} fun x hx ↦ ?_
          rw [riemannSolWReg_of_eq_left σ vMinus wMinus wPlus
            (lt_of_le_of_ne hx.1 (by simpa using hx.2)), riemannSolV_of_eq σ vMinus]
        · refine setIntegral_congr_off_finite measurableSet_Ioi ∅ fun x hx ↦ ?_
          rw [riemannSolWReg_of_eq_right σ vMinus wMinus wPlus (le_of_lt hx.1),
            riemannSolV_of_eq σ vMinus]
      rw [hg_split]
      refine (hdL.add hdR).congr_of_eventuallyEq hS_split |>.congr_deriv ?_
      dsimp only [γ]
      have hb : (langmuirFluxW (dampingFactor σ t) (dampingFactor σ t * vMinus)
            (dampingFactor σ t * wPlus) -
          dampingFactor σ t * wPlus * charSpeed2 (dampingFactor σ t) vMinus) -
        (langmuirFluxW (dampingFactor σ t) (dampingFactor σ t * vMinus)
            (dampingFactor σ t * wMinus) -
          dampingFactor σ t * wMinus * charSpeed2 (dampingFactor σ t) vMinus) = 0 := by
        rw [charSpeed2_def, langmuirFluxW_mul_eq hh_ne, langmuirFluxW_mul_eq hh_ne,
          auxFluxW_def, auxFluxW_def]
        have h1v : 1 + vMinus ≠ 0 := by linarith
        field_simp [h1v, hh_ne]; ring
      linear_combination hb * ψ (contactCurve2 0 vMinus (rescaledTime σ t), t)
    · have hvMinus_pos : 0 < vMinus := by
        rcases hclass with hne | hle
        · exact lt_of_le_of_ne hvMinus hne.symm
        · exact False.elim (by linarith)
      let γ₁ : ℝ → ℝ := fun s ↦ shockCurve1 0 vMinus vPlus (rescaledTime σ s)
      let γ₂ : ℝ → ℝ := fun s ↦ contactCurve2 0 vPlus (rescaledTime σ s)
      let wMid := vPlus * wMinus / vMinus
      have hev_12 : ∀ᶠ s in 𝓝 t, γ₁ s ≤ γ₂ s :=
        Filter.Eventually.mono
          ((continuous_rescaledTime hσ).continuousAt.preimage_mem_nhds (Ioi_mem_nhds hτ_pos))
          fun s hs ↦ (shockCurve1_lt_contactCurve2_right hvMinus_pos (by linarith) hs).le
      have hS_split : ∀ᶠ s in 𝓝 t, S s =
          (∫ x in Set.Iic (γ₁ s), (dampingFactor σ s * wMinus) * ψ (x, s)) +
            (∫ x in Set.Ioc (γ₁ s) (γ₂ s), (dampingFactor σ s * wMid) * ψ (x, s)) +
            ∫ x in Set.Ioi (γ₂ s), (dampingFactor σ s * wPlus) * ψ (x, s) := by
        filter_upwards [hev_12] with s hs_le
        dsimp only [S]; rw [integral_split_two hs_le (hw_int s)]
        congr 1
        · congr 1
          · refine setIntegral_congr_off_finite measurableSet_Iic {γ₁ s} fun x hx ↦ ?_
            rw [riemannSolWReg_of_shock_left σ wMinus wPlus hvMinus_pos hvlt
              (lt_of_le_of_ne hx.1 (by simpa using hx.2))]
          · refine setIntegral_congr_off_finite measurableSet_Ioc {γ₂ s} fun x hx ↦ ?_
            rw [riemannSolWReg_of_shock_mid σ wMinus wPlus hvMinus_pos hvlt hx.1.1.le
              (lt_of_le_of_ne hx.1.2 (by simpa using hx.2))]
        · refine setIntegral_congr_off_finite measurableSet_Ioi ∅ fun x hx ↦ ?_
          have hle2 : γ₂ s ≤ x := le_of_lt hx.1
          rw [riemannSolWReg_of_shock_right σ wMinus wPlus hvMinus_pos hvlt (hs_le.trans hle2) hle2]
      have hdL := hasDerivAt_leftRay_const hσ hψ hsupp
        (hasDerivAt_shockCurve1_rescaledTime hσ 0 vMinus vPlus t) (U₀ := wMinus)
        (Φ₀ := langmuirFluxW (dampingFactor σ t) (dampingFactor σ t * vMinus)
          (dampingFactor σ t * wMinus))
      have hdM := hasDerivAt_midSector_const hσ hψ hsupp
        (hasDerivAt_shockCurve1_rescaledTime hσ 0 vMinus vPlus t)
        (hasDerivAt_contactCurve2_rescaledTime hσ 0 vPlus t) (U₀ := wMid)
        (Φ₀ := langmuirFluxW (dampingFactor σ t) (dampingFactor σ t * vPlus)
          (dampingFactor σ t * wMid)) hev_12
      have hdR := hasDerivAt_rightRay_const hσ hψ hsupp
        (hasDerivAt_contactCurve2_rescaledTime hσ 0 vPlus t) (U₀ := wPlus)
        (Φ₀ := langmuirFluxW (dampingFactor σ t) (dampingFactor σ t * vPlus)
          (dampingFactor σ t * wPlus))
      have hg_split : g t =
          (∫ x in Set.Iic (γ₁ t), ((dampingFactor σ t * wMinus) * partialT ψ x t +
            langmuirFluxW (dampingFactor σ t) (dampingFactor σ t * vMinus)
              (dampingFactor σ t * wMinus) * partialX ψ x t -
            σ t * (dampingFactor σ t * wMinus) * ψ (x, t))) +
          (∫ x in Set.Ioc (γ₁ t) (γ₂ t), ((dampingFactor σ t * wMid) * partialT ψ x t +
            langmuirFluxW (dampingFactor σ t) (dampingFactor σ t * vPlus)
              (dampingFactor σ t * wMid) * partialX ψ x t -
            σ t * (dampingFactor σ t * wMid) * ψ (x, t))) +
          ∫ x in Set.Ioi (γ₂ t), ((dampingFactor σ t * wPlus) * partialT ψ x t +
            langmuirFluxW (dampingFactor σ t) (dampingFactor σ t * vPlus)
              (dampingFactor σ t * wPlus) * partialX ψ x t -
            σ t * (dampingFactor σ t * wPlus) * ψ (x, t)) := by
        have h12t := hev_12.self_of_nhds
        dsimp only [g]; rw [integral_split_two h12t hg_int]
        congr 1
        · congr 1
          · refine setIntegral_congr_off_finite measurableSet_Iic {γ₁ t} fun x hx ↦ ?_
            have hlt : x < γ₁ t := lt_of_le_of_ne hx.1 (by simpa using hx.2)
            rw [riemannSolWReg_of_shock_left σ wMinus wPlus hvMinus_pos hvlt hlt,
              riemannSolV_of_shock_left σ hvlt.le hlt]
          · refine setIntegral_congr_off_finite measurableSet_Ioc {γ₂ t} fun x hx ↦ ?_
            have hlt : x < γ₂ t := lt_of_le_of_ne hx.1.2 (by simpa using hx.2)
            rw [riemannSolWReg_of_shock_mid σ wMinus wPlus hvMinus_pos hvlt hx.1.1.le hlt,
              riemannSolV_of_shock_right σ hvlt.le hx.1.1.le]
        · refine setIntegral_congr_off_finite measurableSet_Ioi ∅ fun x hx ↦ ?_
          have hle2 : γ₂ t ≤ x := le_of_lt hx.1
          rw [riemannSolWReg_of_shock_right σ wMinus wPlus hvMinus_pos hvlt (h12t.trans hle2) hle2,
            riemannSolV_of_shock_right σ hvlt.le (h12t.trans hle2)]
      rw [hg_split]
      refine ((hdL.add hdM).add hdR).congr_of_eventuallyEq hS_split |>.congr_deriv ?_
      dsimp only [γ₁, γ₂]
      have h1vm : 1 + vMinus ≠ 0 := by linarith
      have h1vp : 1 + vPlus ≠ 0 := by linarith
      have hb1 : (langmuirFluxW (dampingFactor σ t) (dampingFactor σ t * vPlus)
            (dampingFactor σ t * wMid) -
          dampingFactor σ t * wMid * (1 / ((1 + vMinus) * (1 + vPlus) * dampingFactor σ t))) -
        (langmuirFluxW (dampingFactor σ t) (dampingFactor σ t * vMinus)
            (dampingFactor σ t * wMinus) -
          dampingFactor σ t * wMinus * (1 / ((1 + vMinus) * (1 + vPlus) * dampingFactor σ t))) =
        0 := by
        rw [langmuirFluxW_mul_eq hh_ne, langmuirFluxW_mul_eq hh_ne, auxFluxW_def, auxFluxW_def]
        dsimp only [wMid]; field_simp [hvMinus_pos.ne', h1vm, h1vp, hh_ne]; ring
      have hb2 : (langmuirFluxW (dampingFactor σ t) (dampingFactor σ t * vPlus)
            (dampingFactor σ t * wPlus) -
          dampingFactor σ t * wPlus * charSpeed2 (dampingFactor σ t) vPlus) -
        (langmuirFluxW (dampingFactor σ t) (dampingFactor σ t * vPlus)
            (dampingFactor σ t * wMid) -
          dampingFactor σ t * wMid * charSpeed2 (dampingFactor σ t) vPlus) = 0 := by
        rw [charSpeed2_def, langmuirFluxW_mul_eq hh_ne, langmuirFluxW_mul_eq hh_ne,
          auxFluxW_def, auxFluxW_def]
        field_simp [h1vp, hh_ne]; ring
      linear_combination hb1 * ψ (shockCurve1 0 vMinus vPlus (rescaledTime σ t), t) +
        hb2 * ψ (contactCurve2 0 vPlus (rescaledTime σ t), t)

private lemma riemannSol_w_cauchy_eq_delta {σ : ℝ → ℝ} (hσ : Continuous σ)
    (wMinus : ℝ) {vPlus : ℝ} (wPlus : ℝ) (hvPlus : 0 < vPlus)
    {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hsupp : HasCompactSupport ψ) :
    ((riemannSolWMeasure hσ 0 wMinus wPlus hvPlus.le).borelIntegral (fun p ↦
        partialT ψ p.1.1 p.1.2 + (1 / (dampingFactor σ p.1.2 +
          riemannSolV σ 0 vPlus p.1.1 p.1.2)) * partialX ψ p.1.1 p.1.2 -
        σ p.1.2 * ψ p.1)) + ∫ x : ℝ, riemannInitW wMinus wPlus x * ψ (x, 0) = 0 := by
  let γ : ℝ → ℝ := fun s ↦ contactCurve2 0 vPlus (rescaledTime σ s)
  let α : ℝ → ℝ := riemannDeltaWeight σ 0 wMinus vPlus
  have hv_bdd := isLocallyBoundedOnHalfPlane_riemannSolV hσ le_rfl hvPlus.le
  have hw_bdd := isLocallyBoundedOnHalfPlane_riemannSolWReg hσ 0 wMinus wPlus hvPlus.le
  have hα_bdd := isLocallyBoundedCurveWeight_riemannDelta hσ 0 wMinus vPlus
  have hv_nn : ∀ x t : ℝ, 0 ≤ t → 0 ≤ riemannSolV σ 0 vPlus x t := fun x t _ ↦
    riemannSolV_nonneg σ le_rfl hvPlus.le x t
  rw [riemannSolWMeasure_def, borelIntegral_testOp_eq hσ hv_bdd hv_nn hw_bdd hα_bdd hψ hsupp]
  let gBulk : ℝ → ℝ := fun s ↦ ∫ x : ℝ,
    (riemannSolWReg σ 0 wMinus vPlus wPlus x s * partialT ψ x s +
      langmuirFluxW (dampingFactor σ s) (riemannSolV σ 0 vPlus x s)
        (riemannSolWReg σ 0 wMinus vPlus wPlus x s) * partialX ψ x s -
      σ s * riemannSolWReg σ 0 wMinus vPlus wPlus x s * ψ (x, s))
  let gCurve : ℝ → ℝ := fun s ↦ α s * (partialT ψ (γ s) s +
    (1 / (dampingFactor σ s + riemannSolV σ 0 vPlus (γ s) s)) * partialX ψ (γ s) s -
    σ s * ψ (γ s, s))
  let S : ℝ → ℝ := fun s ↦
    (∫ x : ℝ, riemannSolWReg σ 0 wMinus vPlus wPlus x s * ψ (x, s)) + α s * ψ (γ s, s)
  let gCurve' : ℝ → ℝ := fun s ↦ α s * (partialT ψ (γ s) s +
    (1 / ((1 + vPlus) * dampingFactor σ s)) * partialX ψ (γ s) s - σ s * ψ (γ s, s))
  have hγ_cont : Continuous γ := by
    have heq : γ = fun s ↦ 0 + rescaledTime σ s / (1 + vPlus) :=
      funext fun s ↦ contactCurve2_def _ _ _
    rw [heq]; exact continuous_const.add ((continuous_rescaledTime hσ).div_const _)
  have hα_cont : Continuous α := continuous_riemannDeltaWeight hσ 0 wMinus vPlus
  have hg'_cont : Continuous gCurve' :=
    hα_cont.mul ((((continuous_uncurry_partialT hψ).comp (hγ_cont.prodMk continuous_id)).add
      ((continuous_const.div (continuous_const.mul (continuous_dampingFactor hσ))
        fun s ↦ mul_ne_zero (by linarith) (dampingFactor_ne_zero σ s)).mul
          ((continuous_uncurry_partialX hψ).comp (hγ_cont.prodMk continuous_id)))).sub
        (hσ.mul (hψ.continuous.comp (hγ_cont.prodMk continuous_id))))
  have hg_eq : gCurve = gCurve' := funext fun s ↦ by
    dsimp only [gCurve, gCurve', γ]
    rw [riemannSolV_on_deltaShock σ hvPlus.le s]; ring_nf
  obtain ⟨_, T, _, hT, hbox⟩ := exists_box_of_hasCompactSupport_prod hsupp
  have hvan : ∃ T₀ > 0, ∀ t ≥ T₀, S t = 0 ∧ (gBulk t + gCurve t) = 0 := by
    refine ⟨T + 1, by linarith, fun t ht ↦ ?_⟩
    have hnot : t ∉ Icc (-T) T := fun h ↦ by linarith [h.2]
    obtain ⟨h1, h2, h3⟩ := hbox (γ t) t (Or.inr hnot)
    have hbulk1 : ∀ x : ℝ, riemannSolWReg σ 0 wMinus vPlus wPlus x t * ψ (x, t) = 0 := fun x ↦ by
      rw [(hbox x t (Or.inr hnot)).1, mul_zero]
    have hbulk2 : ∀ x : ℝ, riemannSolWReg σ 0 wMinus vPlus wPlus x t * partialT ψ x t +
        langmuirFluxW (dampingFactor σ t) (riemannSolV σ 0 vPlus x t)
          (riemannSolWReg σ 0 wMinus vPlus wPlus x t) * partialX ψ x t -
        σ t * riemannSolWReg σ 0 wMinus vPlus wPlus x t * ψ (x, t) = 0 := fun x ↦ by
      obtain ⟨hx1, hx2, hx3⟩ := hbox x t (Or.inr hnot); simp [hx1, hx2, hx3]
    simp only [S, gBulk, gCurve, hbulk1, hbulk2, integral_zero, h1, h2, h3,
      mul_zero, sub_zero, add_zero, and_self]
  have hgCurve_int : IntegrableOn gCurve (Set.Ioi 0) := by
    refine integrableOn_Ioi_of_continuousOn_off_finset ∅ (hg_eq ▸ hg'_cont.continuousOn)
      (fun T₁ hT₁ ↦ ?_) ⟨T + 1, by linarith, fun t ht ↦ ?_⟩
    · obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T₁)).exists_bound_of_continuousOn
        hg'_cont.continuousOn
      refine ⟨M, fun t ht ↦ ?_⟩
      rw [hg_eq]; simpa [Real.norm_eq_abs] using hM t ⟨ht.1.1.le, ht.1.2⟩
    · have hnot : t ∉ Icc (-T) T := fun h ↦ by linarith [h.2]
      obtain ⟨h1, h2, h3⟩ := hbox (γ t) t (Or.inr hnot)
      simp [gCurve, h1, h2, h3]
  have hgBulk_int : IntegrableOn gBulk (Set.Ioi 0) :=
    integrableOn_Ioi_slice_bulkTest hσ hv_bdd hv_nn hw_bdd hψ hsupp
  have hgSum_int : IntegrableOn (fun s ↦ gBulk s + gCurve s) (Set.Ioi 0) :=
    hgBulk_int.add hgCurve_int
  have hS_cont : ContinuousOn S (Set.Ici 0) :=
    (continuousOn_slice_riemannSolWReg hσ 0 wMinus wPlus hvPlus.le hψ hsupp).add
      (hα_cont.mul (hψ.continuous.comp (hγ_cont.prodMk continuous_id))).continuousOn
  have hS0 : S 0 = ∫ x : ℝ, riemannInitW wMinus wPlus x * ψ (x, 0) := by
    dsimp only [S, α]; simp only [riemannDeltaWeight_zero, zero_mul, add_zero]
    congr 1 with x; rw [riemannSolWReg_zero]
  have hcurve_set : ∫ t in Set.Ici (0 : ℝ), gCurve t = ∫ t in Set.Ioi (0 : ℝ), gCurve t := by
    rw [Measure.restrict_congr_set Ioi_ae_eq_Ici]
  have hderiv : ∀ t ∈ Set.Ioi 0 \ ((∅ : Finset ℝ) : Set ℝ),
      HasDerivAt S (gBulk t + gCurve t) t := by
    intro t ht; have ht_pos : 0 < t := ht.1
    have hh_pos := dampingFactor_pos σ t; have hh_ne := hh_pos.ne'
    have hg_int := integrable_slice_bulkTest hσ hv_bdd hv_nn hw_bdd hψ hsupp ht_pos.le
    have hw_int : ∀ s : ℝ,
        Integrable (fun x ↦ riemannSolWReg σ 0 wMinus vPlus wPlus x s * ψ (x, s)) := fun s ↦
      ((integrability_psi_and_partials_slices hψ hsupp s).1.norm.const_mul
        (dampingFactor σ s * max |wMinus| (max |wPlus| |vPlus * wMinus / (0 : ℝ)|))).mono'
        ((hw_bdd.1.comp (measurable_id.prodMk measurable_const)).mul
          (hψ.continuous.comp
            (continuous_id.prodMk continuous_const)).measurable).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right (abs_riemannSolWReg_le σ 0 wMinus wPlus hvPlus.le x s)
            (abs_nonneg _))
    have hS_split : ∀ᶠ s in 𝓝 t, S s =
        ((∫ x in Set.Iic (γ s), (dampingFactor σ s * wMinus) * ψ (x, s)) +
          ∫ x in Set.Ioi (γ s), (dampingFactor σ s * wPlus) * ψ (x, s)) + α s * ψ (γ s, s) := by
      filter_upwards with s
      dsimp only [S]; rw [integral_split_one (γ s) (hw_int s)]; congr 2
      · refine setIntegral_congr_off_finite measurableSet_Iic {γ s} fun x hx ↦ ?_
        rw [riemannSolWReg_of_deltaShock_left σ wMinus wPlus hvPlus.le
          (lt_of_le_of_ne hx.1 (by simpa using hx.2))]
      · refine setIntegral_congr_off_finite measurableSet_Ioi ∅ fun x hx ↦ ?_
        rw [riemannSolWReg_of_deltaShock_right σ wMinus wPlus hvPlus.le (le_of_lt hx.1)]
    have hdL := hasDerivAt_leftRay_const hσ hψ hsupp
      (hasDerivAt_contactCurve2_rescaledTime hσ 0 vPlus t) (U₀ := wMinus)
      (Φ₀ := langmuirFluxW (dampingFactor σ t) 0 (dampingFactor σ t * wMinus))
    have hdR := hasDerivAt_rightRay_const hσ hψ hsupp
      (hasDerivAt_contactCurve2_rescaledTime hσ 0 vPlus t) (U₀ := wPlus)
      (Φ₀ := langmuirFluxW (dampingFactor σ t) (dampingFactor σ t * vPlus)
        (dampingFactor σ t * wPlus))
    have hdC := hasDerivAt_curveDirac_pairing σ hψ
      (hasDerivAt_contactCurve2_rescaledTime hσ 0 vPlus t)
      (hasDerivAt_riemannDeltaWeight_pos hσ wMinus hvPlus ht_pos)
    have hg_split : gBulk t =
        (∫ x in Set.Iic (γ t), ((dampingFactor σ t * wMinus) * partialT ψ x t +
          langmuirFluxW (dampingFactor σ t) 0 (dampingFactor σ t * wMinus) * partialX ψ x t -
          σ t * (dampingFactor σ t * wMinus) * ψ (x, t))) +
        ∫ x in Set.Ioi (γ t), ((dampingFactor σ t * wPlus) * partialT ψ x t +
          langmuirFluxW (dampingFactor σ t) (dampingFactor σ t * vPlus)
            (dampingFactor σ t * wPlus) * partialX ψ x t -
          σ t * (dampingFactor σ t * wPlus) * ψ (x, t)) := by
      dsimp only [gBulk]; rw [integral_split_one (γ t) hg_int]
      congr 1
      · refine setIntegral_congr_off_finite measurableSet_Iic {γ t} fun x hx ↦ ?_
        have hlt : x < γ t := lt_of_le_of_ne hx.1 (by simpa using hx.2)
        rw [riemannSolWReg_of_deltaShock_left σ wMinus wPlus hvPlus.le hlt,
          riemannSolV_of_deltaShock_left σ hvPlus.le hlt]
      · refine setIntegral_congr_off_finite measurableSet_Ioi ∅ fun x hx ↦ ?_
        have hle : γ t ≤ x := le_of_lt hx.1
        rw [riemannSolWReg_of_deltaShock_right σ wMinus wPlus hvPlus.le hle,
          riemannSolV_of_deltaShock_right σ hvPlus.le hle]
    have h1v : 1 + vPlus ≠ 0 := by linarith
    have hc_eq : α t * (partialT ψ (γ t) t +
        (1 / ((1 + vPlus) * dampingFactor σ t)) * partialX ψ (γ t) t - σ t * ψ (γ t, t)) =
        gCurve t := by
      dsimp only [gCurve, γ]
      rw [riemannSolV_on_deltaShock σ hvPlus.le t]; ring_nf
    rw [hg_split, ← hc_eq]
    refine ((hdL.add hdR).add hdC).congr_of_eventuallyEq hS_split |>.congr_deriv ?_
    dsimp only [γ, α]
    have hleft : langmuirFluxW (dampingFactor σ t) 0 (dampingFactor σ t * wMinus) = wMinus := by
      rw [langmuirFluxW_def, add_zero, mul_div_cancel_left₀ _ hh_ne]
    have hrem : (langmuirFluxW (dampingFactor σ t) (dampingFactor σ t * vPlus)
          (dampingFactor σ t * wPlus) -
        dampingFactor σ t * wPlus * charSpeed2 (dampingFactor σ t) vPlus) -
      (langmuirFluxW (dampingFactor σ t) 0 (dampingFactor σ t * wMinus) -
        dampingFactor σ t * wMinus * charSpeed2 (dampingFactor σ t) vPlus) +
      (-σ t * riemannDeltaWeight σ 0 wMinus vPlus t + wMinus * vPlus / (1 + vPlus) +
        σ t * riemannDeltaWeight σ 0 wMinus vPlus t) = 0 := by
      rw [hleft, charSpeed2_def, langmuirFluxW_mul_eq hh_ne, auxFluxW_def]
      field_simp [h1v, hh_ne]; ring
    have hch : charSpeed2 (dampingFactor σ t) vPlus = 1 / ((1 + vPlus) * dampingFactor σ t) := by
      rw [charSpeed2_def]
    rw [← hch]
    linear_combination hrem * ψ (contactCurve2 0 vPlus (rescaledTime σ t), t)
  have hmain := setIntegral_Ioi_eq_neg_zero_of_hasDerivAt_off_finset
    (g := fun s ↦ gBulk s + gCurve s) hS_cont hvan hgSum_int ∅ hderiv
  change (∫ s in Set.Ioi (0 : ℝ), gBulk s + gCurve s) + S 0 = 0 at hmain
  rw [integral_add hgBulk_int hgCurve_int, hS0] at hmain
  change (∫ s in Set.Ioi (0 : ℝ), gBulk s) + (∫ s in Set.Ioi (0 : ℝ), gCurve s) + _ = 0 at hmain
  rw [← hcurve_set] at hmain
  exact hmain

/-- The explicit Riemann solution `(riemannSolV, riemannSolWMeasure)` satisfies the global
Cauchy weak formulation with initial data `(riemannInitV vMinus vPlus, riemannInitW wMinus wPlus)`
for every continuous damping rate `σ` and all physical data `0 ≤ vMinus`, `0 ≤ vPlus`, covering
all regimes (`R₁ + J₂`, `J₂`, `S₁ + J₂`, and `δS`). -/
theorem isCauchyWeakSolution_riemannSol {σ : ℝ → ℝ} (hσ : Continuous σ)
    {vMinus : ℝ} (wMinus : ℝ) {vPlus : ℝ} (wPlus : ℝ)
    (hvMinus : 0 ≤ vMinus) (hvPlus : 0 ≤ vPlus) :
    IsCauchyWeakSolution σ (riemannInitV vMinus vPlus) (riemannInitW wMinus wPlus)
      (riemannSolV σ vMinus vPlus) (riemannSolWMeasure hσ vMinus wMinus wPlus hvPlus) := by
  refine isCauchyWeakSolution_of_cauchyIdentities hσ _ _
    (isLocallyBoundedOnHalfPlane_riemannSolV hσ hvMinus hvPlus)
    (fun x t _ ↦ riemannSolV_nonneg σ hvMinus hvPlus x t) _ fun ψ hψ hsupp ↦ ?_
  refine ⟨riemannSol_v_cauchy_eq hσ hvMinus hvPlus hψ hsupp, ?_⟩
  by_cases hds : vMinus = 0 ∧ 0 < vPlus
  · obtain ⟨rfl, hvp⟩ := hds
    exact riemannSol_w_cauchy_eq_delta hσ wMinus wPlus hvp hψ hsupp
  · have hclass : vMinus ≠ 0 ∨ vPlus ≤ 0 := by
      by_contra hnot; push Not at hnot; exact hds hnot
    exact riemannSol_w_cauchy_eq_classical hσ wMinus wPlus hvMinus hvPlus hclass hψ hsupp

/-- Corollary: `(riemannSolV, riemannSolWMeasure)` is a distributional weak solution on the open
upper half-plane. -/
theorem isDistributionalWeakSolution_riemannSol {σ : ℝ → ℝ} (hσ : Continuous σ)
    {vMinus : ℝ} (wMinus : ℝ) {vPlus : ℝ} (wPlus : ℝ)
    (hvMinus : 0 ≤ vMinus) (hvPlus : 0 ≤ vPlus) :
    IsDistributionalWeakSolution σ (riemannSolV σ vMinus vPlus)
      (riemannSolWMeasure hσ vMinus wMinus wPlus hvPlus) :=
  (isCauchyWeakSolution_riemannSol hσ wMinus wPlus hvMinus hvPlus).isDistributionalWeakSolution

end Papers.arxiv_2607_29029
