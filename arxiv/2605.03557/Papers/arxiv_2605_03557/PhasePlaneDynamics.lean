module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Ashwin, Claire Postlethwaite, Jan
   Sieber, "Local interaction of two systems with saddle-node bifurcations: mutualistic and
   mixed cases", arXiv:2605.03557 (v1), https://arxiv.org/abs/2605.03557, DOI:
   https://doi.org/10.1088/1361-6544/ae788a. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.RiccatiBlowUp
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Papers.arxiv_2605_03557.Equilibria

import PaperLib.Analysis.ODE.Bendixson
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import TauCeti.Analysis.Normed.Module.FilledHull

/-!
# Phase Plane Dynamics, Bendixson Crossing, Exit-Angle Analysis, and Blow-Up

Formalization of global phase-plane properties, box-boundary flux, exit-angle monotonicity, local
trapping, and finite-time Riccati blow-up from Sections 3–5 of `arXiv:2605.03557v1`
(`main-new.tex` in `arXiv:2605.03557`):

1. **Bendixson–Dulac crossing line `x + y = 0`**: exclusion of simple closed `C¹` trajectories
   inside `{p | 0 < p.1 + p.2}` or `{p | p.1 + p.2 < 0}`, minimal-period extraction for
   nonconstant periodic solutions, and mandatory intersection with `{p | p.1 + p.2 = 0}`.
2. **`[-10, 10]^2` box boundary flux, exit characterization, and repaired departure angle**:
   inward/outward boundary flux signs under `|lam + gam| + 20 * |α| < 100` and
   `|lam - gam| + 20 * |β| < 100`, exit restriction to the top or right faces, and the repaired
   departure angle `1 - 4 * ψ / π ∈ [-1, 1]` with corner values and strict edge monotonicity.
3. **Hurwitz trapping vs. finite-time blow-up**: `box10` trapping ball for interior Hurwitz
   equilibria vs. finite-time Riccati blow-up in `x + y`.

## Main declarations

- `Papers.arxiv_2605_03557.not_simpleClosed_of_sum_pos`,
  `Papers.arxiv_2605_03557.not_simpleClosed_of_sum_neg`,
  `Papers.arxiv_2605_03557.exists_minimalPeriod_of_periodic_vectorField`,
  `Papers.arxiv_2605_03557.exists_add_eq_zero_of_periodic_vectorField`.
- `Papers.arxiv_2605_03557.box10`, `Papers.arxiv_2605_03557.box10_left_flux_pos`,
  `Papers.arxiv_2605_03557.box10_bottom_flux_pos`,
  `Papers.arxiv_2605_03557.box10_right_flux_pos`,
  `Papers.arxiv_2605_03557.box10_top_flux_pos`,
  `Papers.arxiv_2605_03557.exit_top_or_right_of_box10`.
- `Papers.arxiv_2605_03557.departurePsi`, `Papers.arxiv_2605_03557.departureAngle`,
  `Papers.arxiv_2605_03557.departureAngle_mem_exit_edges`,
  `Papers.arxiv_2605_03557.strictMonoOn_departureAngle_top_edge`,
  `Papers.arxiv_2605_03557.strictAntiOn_departureAngle_right_edge`.
- `Papers.arxiv_2605_03557.exists_ball_trapped_box10_of_hurwitz`,
  `Papers.arxiv_2605_03557.riccatiBlowUp_bound_of_sum_gt`,
  `Papers.arxiv_2605_03557.not_exists_globalForwardODESol_of_sum_gt`.

## Source correspondence

- Section 3 (`main-new.tex`, line 325): local sink trapping inside `box10`.
- Section 4 (`main-new.tex`, lines 439–445): periodic-orbit crossing of the
  zero-divergence line `x + y = 0`.
- Section 5 (`main-new.tex`, lines 523–671): `box10` boundary flux, top or
  right exit restriction, repaired departure angle `1 - 4 * ψ / π`, Hurwitz trapping, and
  finite-time Riccati escape.

## Formalization Notes

- Line 528: `4 * ψ / π - 1` assigns `+1` to `(-10, 10)` (`ψ = π / 2`) and `-1` to `(10, -10)`
  (`ψ = 0`), reversing the stated monotonicity; repaired here as `1 - 4 * ψ / π` via
  `Complex.arg ⟨x + 10, y + 10⟩` (avoiding division by zero at `(-10, 10)`).
-/

public section

open Filter Matrix Metric Set Topology

namespace Papers.arxiv_2605_03557

/-! ### 1. Bendixson–Dulac Crossing Line x + y = 0 -/

section BendixsonCrossing

private lemma complex_vectorField_reg_and_div (α β lam gam : ℝ) :
    let X : ℂ → ℝ := fun z ↦ z.re ^ 2 - lam - gam + 2 * α * z.im
    let Y : ℂ → ℝ := fun z ↦ z.im ^ 2 - lam + gam + 2 * β * z.re
    ContDiff ℝ ⊤ X ∧ ContDiff ℝ ⊤ Y ∧
      ∀ z : ℂ, fderiv ℝ X z 1 + fderiv ℝ Y z Complex.I = 2 * (z.re + z.im) := by
  intro X Y
  refine ⟨(((Complex.reCLM.contDiff.pow 2).sub contDiff_const).sub contDiff_const).add
      (contDiff_const.mul Complex.imCLM.contDiff),
    (((Complex.imCLM.contDiff.pow 2).sub contDiff_const).add contDiff_const).add
      (contDiff_const.mul Complex.reCLM.contDiff), fun z ↦ ?_⟩
  have hX_fd : HasFDerivAt X ((2 * z.re) • Complex.reCLM + (2 * α) • Complex.imCLM) z := by
    have hsq : HasFDerivAt (fun w : ℂ ↦ w.re ^ 2) ((2 * z.re) • Complex.reCLM) z :=
      (Complex.reCLM.hasFDerivAt (x := z)).pow 2 |>.congr_fderiv
        (ContinuousLinearMap.ext fun w ↦ by simp [mul_assoc])
    exact ((hsq.sub_const lam).sub_const gam).add (Complex.imCLM.hasFDerivAt.const_mul (2 * α))
  have hY_fd : HasFDerivAt Y ((2 * β) • Complex.reCLM + (2 * z.im) • Complex.imCLM) z := by
    have hsq : HasFDerivAt (fun w : ℂ ↦ w.im ^ 2) ((2 * z.im) • Complex.imCLM) z :=
      (Complex.imCLM.hasFDerivAt (x := z)).pow 2 |>.congr_fderiv
        (ContinuousLinearMap.ext fun w ↦ by simp [mul_assoc])
    exact (((hsq.sub_const lam).add_const gam).add
      (Complex.reCLM.hasFDerivAt.const_mul (2 * β))).congr_fderiv (add_comm _ _)
  rw [hX_fd.fderiv, hY_fd.fderiv]
  simp only [add_apply, smul_apply, Complex.reCLM_apply, Complex.imCLM_apply,
    Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, smul_eq_mul,
    mul_one, mul_zero, add_zero, zero_add]
  ring

private lemma simpleClosed_orbit_bendixson_setup {α β lam gam a b : ℝ} {p : ℝ → ℝ × ℝ}
    (hab : a < b) (hclosed : p a = p b) (hinj : InjOn p (Ico a b))
    (hsol : ∀ t ∈ Icc a b, HasDerivAt p (vectorField α β lam gam (p t)) t) :
    let γ : ℝ → ℂ := fun t ↦ ⟨(p t).1, (p t).2⟩
    let X : ℂ → ℝ := fun z ↦ z.re ^ 2 - lam - gam + 2 * α * z.im
    let Y : ℂ → ℝ := fun z ↦ z.im ^ 2 - lam + gam + 2 * β * z.re
    AbsolutelyContinuousOnInterval γ a b ∧ γ a = γ b ∧ InjOn γ (Ico a b) ∧
      (∀ᵐ t ∂MeasureTheory.volume.restrict (Ioo a b),
        X (γ t) * (deriv γ t).im - Y (γ t) * (deriv γ t).re = 0) := by
  intro γ X Y
  have hp1 : ∀ t ∈ Icc a b, HasDerivAt (fun s ↦ (p s).1) (X (γ t)) t := fun t ht ↦ by
    refine ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
      (hsol t ht)).congr_deriv ?_
    change (vectorField α β lam gam (p t)).1 = X (γ t); rw [vectorField_def]
  have hp2 : ∀ t ∈ Icc a b, HasDerivAt (fun s ↦ (p s).2) (Y (γ t)) t := fun t ht ↦ by
    refine ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
      (hsol t ht)).congr_deriv ?_
    change (vectorField α β lam gam (p t)).2 = Y (γ t); rw [vectorField_def]
  have hp_cont : ContinuousOn p (Icc a b) := fun t ht ↦ (hsol t ht).continuousAt.continuousWithinAt
  have hγ_cont : ContinuousOn γ (Icc a b) :=
    ((Complex.continuous_ofReal.comp_continuousOn (continuous_fst.comp_continuousOn hp_cont)).add
      ((Complex.continuous_ofReal.comp_continuousOn
        (continuous_snd.comp_continuousOn hp_cont)).mul
        (continuousOn_const (c := Complex.I)))).congr
      fun s _ ↦ by apply Complex.ext <;> simp [γ]
  have hγ_ac : AbsolutelyContinuousOnInterval γ a b :=
    ODE.absolutelyContinuousOnInterval_mk_complex_of_hasDerivAt hab.le
      (fun t ht ↦ ⟨hp1 t ht, hp2 t ht⟩)
      ((complex_vectorField_reg_and_div α β lam gam).1.continuous.comp_continuousOn hγ_cont)
      ((complex_vectorField_reg_and_div α β lam gam).2.1.continuous.comp_continuousOn hγ_cont)
  refine ⟨hγ_ac, Complex.ext (congrArg Prod.fst hclosed) (congrArg Prod.snd hclosed),
    fun s hs t ht heq ↦ hinj hs ht (Prod.ext (congrArg Complex.re heq) (congrArg Complex.im heq)),
    ?_⟩
  rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioo]
  refine Filter.Eventually.of_forall fun t ht ↦ ?_
  have hdt : HasDerivAt γ ⟨X (γ t), Y (γ t)⟩ t := by
    have hsum := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
      (hp1 t (Ioo_subset_Icc_self ht))).add
        ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
          (hp2 t (Ioo_subset_Icc_self ht))).mul_const Complex.I)
    refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
    · simp only [Pi.add_apply, Function.comp_apply, Complex.ofRealCLM_apply, γ]
      apply Complex.ext <;> simp
    · simp only [Complex.ofRealCLM_apply]; apply Complex.ext <;> simp
  rw [hdt.deriv]; ring

private lemma filledHull_subset_halfplane_pos {K : Set ℂ} (hKc : IsCompact K) (hKne : K.Nonempty)
    (hK : ∀ z ∈ K, 0 < z.re + z.im) :
    TauCeti.filledHull K ⊆ {z : ℂ | 0 < z.re + z.im} := by
  let L : ℂ →L[ℝ] ℝ := Complex.reCLM + Complex.imCLM
  obtain ⟨z₀, hz₀, hmin⟩ := hKc.exists_isMinOn hKne L.continuous.continuousOn
  exact (TauCeti.filledHull_subset_closedConvexHull hKne).trans <|
    (closedConvexHull_min (fun z hz ↦ hmin hz)
      ((convex_Ici (L z₀)).linear_preimage L.toLinearMap)
      (isClosed_Ici.preimage L.continuous)).trans fun z hz ↦ (hK z₀ hz₀).trans_le hz

private lemma filledHull_subset_halfplane_neg {K : Set ℂ} (hKc : IsCompact K) (hKne : K.Nonempty)
    (hK : ∀ z ∈ K, z.re + z.im < 0) :
    TauCeti.filledHull K ⊆ {z : ℂ | z.re + z.im < 0} := by
  let L : ℂ →L[ℝ] ℝ := Complex.reCLM + Complex.imCLM
  obtain ⟨z₀, hz₀, hmax⟩ := hKc.exists_isMaxOn hKne L.continuous.continuousOn
  exact (TauCeti.filledHull_subset_closedConvexHull hKne).trans <|
    (closedConvexHull_min (fun z hz ↦ hmax hz)
      ((convex_Iic (L z₀)).linear_preimage L.toLinearMap)
      (isClosed_Iic.preimage L.continuous)).trans fun z hz ↦ lt_of_le_of_lt hz (hK z₀ hz₀)

/-- **Bendixson exclusion on `x + y > 0`**: no simple closed `C¹` trajectory of
`vectorField α β lam gam` on `[a, b]` can lie entirely inside `{p | 0 < p.1 + p.2}`. -/
theorem not_simpleClosed_of_sum_pos {α β lam gam a b : ℝ} {p : ℝ → ℝ × ℝ}
    (hab : a < b) (hclosed : p a = p b) (hinj : InjOn p (Ico a b))
    (hsol : ∀ t ∈ Icc a b, HasDerivAt p (vectorField α β lam gam (p t)) t) :
    ¬ (∀ t ∈ Icc a b, 0 < (p t).1 + (p t).2) := by
  intro hpos
  let γ : ℝ → ℂ := fun t ↦ ⟨(p t).1, (p t).2⟩
  obtain ⟨hγ_ac, hγ_closed, hγ_inj, htang⟩ :=
    simpleClosed_orbit_bendixson_setup hab hclosed hinj hsol
  obtain ⟨hX_cd, hY_cd, hdiv⟩ := complex_vectorField_reg_and_div α β lam gam
  exact ODE.not_simpleClosed_tangent_of_div_pos
    (isOpen_lt continuous_const (Complex.continuous_re.add Complex.continuous_im))
    (hX_cd.of_le le_top).contDiffOn (hY_cd.of_le le_top).contDiffOn
    (fun z hz ↦ by change 0 < z.re + z.im at hz; rw [hdiv z]; exact mul_pos two_pos hz)
    hab hγ_ac hγ_closed hγ_inj
    (filledHull_subset_halfplane_pos (isCompact_uIcc.image_of_continuousOn hγ_ac.continuousOn)
      ⟨γ a, a, left_mem_uIcc, rfl⟩ fun _ ⟨t, ht, he⟩ ↦ by
        subst he; rw [uIcc_of_le hab.le] at ht; exact hpos t ht) htang

/-- **Bendixson exclusion on `x + y < 0`**: no simple closed `C¹` trajectory of
`vectorField α β lam gam` on `[a, b]` can lie entirely inside `{p | p.1 + p.2 < 0}`. -/
theorem not_simpleClosed_of_sum_neg {α β lam gam a b : ℝ} {p : ℝ → ℝ × ℝ}
    (hab : a < b) (hclosed : p a = p b) (hinj : InjOn p (Ico a b))
    (hsol : ∀ t ∈ Icc a b, HasDerivAt p (vectorField α β lam gam (p t)) t) :
    ¬ (∀ t ∈ Icc a b, (p t).1 + (p t).2 < 0) := by
  intro hneg
  let γ : ℝ → ℂ := fun t ↦ ⟨(p t).1, (p t).2⟩
  obtain ⟨hγ_ac, hγ_closed, hγ_inj, htang⟩ :=
    simpleClosed_orbit_bendixson_setup hab hclosed hinj hsol
  obtain ⟨hX_cd, hY_cd, hdiv⟩ := complex_vectorField_reg_and_div α β lam gam
  exact ODE.not_simpleClosed_tangent_of_div_neg
    (isOpen_lt (Complex.continuous_re.add Complex.continuous_im) continuous_const)
    (hX_cd.of_le le_top).contDiffOn (hY_cd.of_le le_top).contDiffOn
    (fun z hz ↦ by change z.re + z.im < 0 at hz; rw [hdiv z]; linarith)
    hab hγ_ac hγ_closed hγ_inj
    (filledHull_subset_halfplane_neg (isCompact_uIcc.image_of_continuousOn hγ_ac.continuousOn)
      ⟨γ a, a, left_mem_uIcc, rfl⟩ fun _ ⟨t, ht, he⟩ ↦ by
        subst he; rw [uIcc_of_le hab.le] at ht; exact hneg t ht) htang

/-- Every nonconstant `T`-periodic (`0 < T`) global solution of `vectorField α β lam gam`
possesses a minimal positive period `T₀ ∈ (0, T]` on which it is a simple closed curve. -/
theorem exists_minimalPeriod_of_periodic_vectorField {α β lam gam T : ℝ} {p : ℝ → ℝ × ℝ}
    (hT : 0 < T) (hper : Function.Periodic p T)
    (hsol : ∀ t : ℝ, HasDerivAt p (vectorField α β lam gam (p t)) t)
    (hnc : ∃ t₁ t₂ : ℝ, p t₁ ≠ p t₂) :
    ∃ T₀ ∈ Ioc 0 T, p 0 = p T₀ ∧ InjOn p (Ico 0 T₀) := by
  let S : Set ℝ := {τ : ℝ | 0 < τ ∧ p τ = p 0}
  have hTS : T ∈ S := ⟨hT, by simpa using hper 0⟩
  have hS_ne : S.Nonempty := ⟨T, hTS⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ h ↦ h.1.le⟩
  let T₀ : ℝ := sInf S
  have hT₀_nonneg : 0 ≤ T₀ := le_csInf hS_ne fun _ h ↦ h.1.le
  have hT₀_le : T₀ ≤ T := csInf_le hS_bdd hTS
  have hcont : Continuous p := continuous_iff_continuousAt.mpr fun t ↦ (hsol t).continuousAt
  have hshift_eq : ∀ s t : ℝ, p s = p t → ∀ w ≥ 0, p (w + s) = p (w + t) := fun s t hst w hw ↦ by
    have h1 : ODE.IsGlobalForwardODESol (vectorField α β lam gam) univ (p s)
        (fun u ↦ p (u + s)) :=
      ⟨by simp, fun _ _ ↦ mem_univ _,
        fun u _ ↦ (ODE.hasDerivAt_comp_add_const_autonomous (hsol (u + s))).hasDerivWithinAt⟩
    have h2 : ODE.IsGlobalForwardODESol (vectorField α β lam gam) univ (p s)
        (fun u ↦ p (u + t)) :=
      ⟨by simpa using hst.symm, fun _ _ ↦ mem_univ _,
        fun u _ ↦ (ODE.hasDerivAt_comp_add_const_autonomous (hsol (u + t))).hasDerivWithinAt⟩
    exact ODE.eqOn_Ici_of_locallyLipschitzOn (locallyLipschitzOn_vectorField α β lam gam univ)
      h1 h2 hw
  have hT₀_pos : 0 < T₀ := by
    refine lt_of_le_of_ne hT₀_nonneg fun h0 ↦ ?_
    obtain ⟨t₁, t₂, hne⟩ := hnc
    have hall : ∀ t : ℝ, p t = p 0 := fun t ↦ by
      obtain ⟨k, hk⟩ := exists_nat_gt (-t / T)
      have htk_nonneg : 0 ≤ t + (k : ℝ) * T := by
        have := mul_lt_mul_of_pos_right hk hT; rw [div_mul_cancel₀ _ hT.ne'] at this; linarith
      have hpt : p (t + (k : ℝ) * T) = p t := by simpa using hper.nat_mul k t
      rw [← hpt]
      refine eq_of_forall_dist_le fun ε hε ↦ ?_
      obtain ⟨δ, hδ_pos, hδ⟩ :=
        Metric.continuousAt_iff.mp (hcont.continuousAt (x := t + k * T)) ε hε
      have hex : ∃ τ ∈ S, τ < δ := by
        by_contra hnone; push Not at hnone
        linarith [le_csInf hS_ne hnone, h0]
      obtain ⟨τ, ⟨hτ_pos, hτ_eq⟩, hτ_lt⟩ := hex
      let n : ℕ := ⌊(t + (k : ℝ) * T) / τ⌋₊
      have hn_le : (n : ℝ) * τ ≤ t + (k : ℝ) * T := by
        have := mul_le_mul_of_nonneg_right (Nat.floor_le (div_nonneg htk_nonneg hτ_pos.le))
          hτ_pos.le
        rwa [div_mul_cancel₀ _ hτ_pos.ne'] at this
      have hlt_n : t + (k : ℝ) * T < ((n : ℝ) + 1) * τ := by
        have := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one ((t + (k : ℝ) * T) / τ)) hτ_pos
        rwa [div_mul_cancel₀ _ hτ_pos.ne'] at this
      have hpn : p ((n : ℝ) * τ) = p 0 := by
        induction n with
        | zero => simp
        | succ m ihm =>
          rw [Nat.cast_succ, add_mul, one_mul, add_comm]
          have hsh := hshift_eq τ 0 hτ_eq (m * τ) (mul_nonneg (Nat.cast_nonneg _) hτ_pos.le)
          simpa [add_comm, ihm] using hsh
      have hdist : dist ((n : ℝ) * τ) (t + (k : ℝ) * T) < δ := by
        rw [Real.dist_eq, abs_sub_lt_iff]; exact ⟨by linarith, by linarith⟩
      have hlt := hδ hdist
      rw [hpn, dist_comm] at hlt
      exact hlt.le
    exact hne ((hall t₁).trans (hall t₂).symm)
  have hpT₀ : p T₀ = p 0 := by
    by_contra hne0
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := T₀))
      (dist (p T₀) (p 0)) (dist_pos.mpr hne0)
    have hex : ∃ τ ∈ S, τ < T₀ + δ := by
      by_contra hnone; push Not at hnone
      linarith [le_csInf hS_ne hnone]
    obtain ⟨τ, hτS, hτ_lt⟩ := hex
    have hT₀_le_τ : T₀ ≤ τ := csInf_le hS_bdd hτS
    have hlt := hδ (by rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith : dist τ T₀ < δ)
    rw [hτS.2, dist_comm] at hlt
    exact lt_irrefl _ hlt
  refine ⟨T₀, ⟨hT₀_pos, hT₀_le⟩, hpT₀.symm, ?_⟩
  intro s hs t ht heq
  wlog hst : s ≤ t generalizing s t
  · exact (this ht hs heq.symm (le_of_not_ge hst)).symm
  rcases hst.eq_or_lt with rfl | hlt
  · rfl
  exfalso
  obtain ⟨k, hk⟩ := exists_nat_gt (s / T)
  have hks : 0 ≤ (k : ℝ) * T - s := by
    have := mul_lt_mul_of_pos_right hk hT; rw [div_mul_cancel₀ _ hT.ne'] at this; linarith
  have hsh := hshift_eq s t heq ((k : ℝ) * T - s) hks
  have h1 : p (((k : ℝ) * T - s) + s) = p 0 := by
    rw [show ((k : ℝ) * T - s) + s = 0 + (k : ℝ) * T by ring]; simpa using hper.nat_mul k 0
  have h2 : p (((k : ℝ) * T - s) + t) = p (t - s) := by
    rw [show ((k : ℝ) * T - s) + t = (t - s) + (k : ℝ) * T by ring]
    simpa using hper.nat_mul k (t - s)
  rw [h1, h2] at hsh
  have hle : T₀ ≤ t - s := csInf_le hS_bdd ⟨sub_pos.mpr hlt, hsh.symm⟩
  linarith [hs.1, ht.2]

/-- **Bendixson–Dulac crossing line `x + y = 0`**: every nonconstant `T`-periodic (`0 < T`)
solution of `vectorField α β lam gam` intersects `{p : ℝ × ℝ | p.1 + p.2 = 0}`. -/
theorem exists_add_eq_zero_of_periodic_vectorField {α β lam gam T : ℝ} {p : ℝ → ℝ × ℝ}
    (hT : 0 < T) (hper : Function.Periodic p T)
    (hsol : ∀ t : ℝ, HasDerivAt p (vectorField α β lam gam (p t)) t)
    (hnc : ∃ t₁ t₂ : ℝ, p t₁ ≠ p t₂) :
    ∃ t ∈ Ico 0 T, (p t).1 + (p t).2 = 0 := by
  obtain ⟨T₀, hT₀, hclosed, hinj⟩ := exists_minimalPeriod_of_periodic_vectorField hT hper hsol hnc
  have hnot_pos : ¬ (∀ t ∈ Icc 0 T₀, 0 < (p t).1 + (p t).2) :=
    not_simpleClosed_of_sum_pos hT₀.1 hclosed hinj fun t _ ↦ hsol t
  have hnot_neg : ¬ (∀ t ∈ Icc 0 T₀, (p t).1 + (p t).2 < 0) :=
    not_simpleClosed_of_sum_neg hT₀.1 hclosed hinj fun t _ ↦ hsol t
  push Not at hnot_pos hnot_neg
  obtain ⟨t₁, ht₁, hle1⟩ := hnot_pos
  obtain ⟨t₂, ht₂, hle2⟩ := hnot_neg
  have hcont : Continuous (fun t ↦ (p t).1 + (p t).2) :=
    (continuous_iff_continuousAt.mpr fun t ↦ (hsol t).continuousAt).fst.add
      (continuous_iff_continuousAt.mpr fun t ↦ (hsol t).continuousAt).snd
  obtain ⟨t, ht, hsum⟩ := intermediate_value_uIcc hcont.continuousOn
    (Icc_subset_uIcc ⟨hle1, hle2⟩)
  have ht_Icc : t ∈ Icc 0 T₀ := by
    rcases le_total t₁ t₂ with h12 | h21
    · rw [uIcc_of_le h12] at ht; exact ⟨ht₁.1.trans ht.1, ht.2.trans ht₂.2⟩
    · rw [uIcc_comm, uIcc_of_le h21] at ht; exact ⟨ht₂.1.trans ht.1, ht.2.trans ht₁.2⟩
  by_cases hTT : t < T
  · exact ⟨t, ⟨ht_Icc.1, hTT⟩, hsum⟩
  · have htT : t = T := le_antisymm (ht_Icc.2.trans hT₀.2) (not_lt.mp hTT)
    have hpT : p T = p 0 := by simpa using hper 0
    rw [← htT] at hpT
    exact ⟨0, ⟨le_rfl, hT⟩, by simpa [hpT] using hsum⟩

end BendixsonCrossing

/-! ### 2. [-10, 10]^2 Box Boundary Flux, Exit Characterization & Repaired Departure Angle -/

section BoxAndDepartureAngle

/-- The square phase-space box `[-10, 10] × [-10, 10]` analyzed in transient-dynamics runs. -/
def box10 : Set (ℝ × ℝ) := Icc (-10 : ℝ) 10 ×ˢ Icc (-10 : ℝ) 10

theorem box10_def : box10 = Icc (-10 : ℝ) 10 ×ˢ Icc (-10 : ℝ) 10 := by rfl

@[grind =] theorem mem_box10_iff {p : ℝ × ℝ} :
    p ∈ box10 ↔ -10 ≤ p.1 ∧ p.1 ≤ 10 ∧ -10 ≤ p.2 ∧ p.2 ≤ 10 := by
  rw [box10_def, mem_prod, mem_Icc, mem_Icc]; tauto

theorem isCompact_box10 : IsCompact box10 := by
  rw [box10_def]; exact isCompact_Icc.prod isCompact_Icc

theorem isClosed_box10 : IsClosed box10 := isCompact_box10.isClosed

theorem interior_box10 : interior box10 = Ioo (-10 : ℝ) 10 ×ˢ Ioo (-10 : ℝ) 10 := by
  rw [box10_def, interior_prod_eq, interior_Icc]

theorem frontier_box10 :
    frontier box10 = {p : ℝ × ℝ | p ∈ box10 ∧ (p.1 = -10 ∨ p.1 = 10 ∨ p.2 = -10 ∨ p.2 = 10)} := by
  rw [frontier_eq_closure_inter_closure, isClosed_box10.closure_eq]
  ext p
  simp only [mem_inter_iff, mem_closure_iff_nhds, mem_ofPred_eq, mem_box10_iff]
  constructor
  · rintro ⟨⟨h1, h2, h3, h4⟩, hc⟩
    refine ⟨⟨h1, h2, h3, h4⟩, ?_⟩
    by_contra hnot; push Not at hnot
    have hint : p ∈ interior box10 := by
      rw [interior_box10, mem_prod, mem_Ioo, mem_Ioo]
      exact ⟨⟨lt_of_le_of_ne h1 hnot.1.symm, lt_of_le_of_ne h2 hnot.2.1⟩,
        ⟨lt_of_le_of_ne h3 hnot.2.2.1.symm, lt_of_le_of_ne h4 hnot.2.2.2⟩⟩
    obtain ⟨q, hq1, hq2⟩ := hc (interior box10) (isOpen_interior.mem_nhds hint)
    exact hq2 (interior_subset hq1)
  · rintro ⟨⟨h1, h2, h3, h4⟩, hbd⟩
    refine ⟨⟨h1, h2, h3, h4⟩, fun t ht ↦ ?_⟩
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp ht
    have hmem_ball : ∀ q : ℝ × ℝ, |q.1 - p.1| < ε → |q.2 - p.2| < ε → q ∈ ball p ε :=
      fun q hx hy ↦ by rw [mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]; exact max_lt hx hy
    have hhalf : |-(ε / 2)| < ε := by rw [abs_neg, abs_of_pos (half_pos hε)]; linarith
    have hpos : |ε / 2| < ε := by rw [abs_of_pos (half_pos hε)]; linarith
    rcases hbd with hbd1 | hbd2 | hbd3 | hbd4
    · refine ⟨(-10 - ε / 2, p.2), hball (hmem_ball (-10 - ε / 2, p.2) (by
          rw [hbd1, show -10 - ε / 2 - -10 = -(ε / 2) by ring]; exact hhalf) (by simp [hε])),
        fun h ↦ by rw [mem_box10_iff] at h; linarith [h.1]⟩
    · refine ⟨(10 + ε / 2, p.2), hball (hmem_ball (10 + ε / 2, p.2) (by
          rw [hbd2, show 10 + ε / 2 - 10 = ε / 2 by ring]; exact hpos) (by simp [hε])),
        fun h ↦ by rw [mem_box10_iff] at h; linarith [h.2.1]⟩
    · refine ⟨(p.1, -10 - ε / 2), hball (hmem_ball (p.1, -10 - ε / 2) (by simp [hε]) (by
          rw [hbd3, show -10 - ε / 2 - -10 = -(ε / 2) by ring]; exact hhalf)),
        fun h ↦ by rw [mem_box10_iff] at h; linarith [h.2.2.1]⟩
    · refine ⟨(p.1, 10 + ε / 2), hball (hmem_ball (p.1, 10 + ε / 2) (by simp [hε]) (by
          rw [hbd4, show 10 + ε / 2 - 10 = ε / 2 by ring]; exact hpos)),
        fun h ↦ by rw [mem_box10_iff] at h; linarith [h.2.2.2]⟩

private lemma neg_two_mul_le_twenty_abs {a u : ℝ} (hu : |u| ≤ 10) : -(2 * a * u) ≤ 20 * |a| :=
  (neg_le_abs _).trans <| by
    calc |2 * a * u| = 2 * |a| * |u| := by rw [abs_mul, abs_mul, abs_two]
      _ ≤ 2 * |a| * 10 := by gcongr
      _ = 20 * |a| := by ring

private lemma box10_fst_pos_of_sq_eq {α β lam gam : ℝ} {p : ℝ × ℝ}
    (hα : |lam + gam| + 20 * |α| < 100) (hx : p.1 ^ 2 = 100) (hy : |p.2| ≤ 10) :
    0 < (vectorField α β lam gam p).1 := by
  rw [vectorField_def]; dsimp only
  linarith [le_abs_self (lam + gam), neg_two_mul_le_twenty_abs (a := α) hy]

private lemma box10_snd_pos_of_sq_eq {α β lam gam : ℝ} {p : ℝ × ℝ}
    (hβ : |lam - gam| + 20 * |β| < 100) (hy : p.2 ^ 2 = 100) (hx : |p.1| ≤ 10) :
    0 < (vectorField α β lam gam p).2 := by
  rw [vectorField_def]; dsimp only
  linarith [le_abs_self (lam - gam), neg_two_mul_le_twenty_abs (a := β) hx]

/-- Under `|lam + gam| + 20 * |α| < 100`, the horizontal velocity component is strictly inward
(`> 0`) on the left face `{-10} × [-10, 10]` of `box10`. -/
theorem box10_left_flux_pos {α β lam gam : ℝ} {p : ℝ × ℝ}
    (hα : |lam + gam| + 20 * |α| < 100) (hp : p ∈ box10) (hx : p.1 = -10) :
    0 < (vectorField α β lam gam p).1 :=
  box10_fst_pos_of_sq_eq hα (by rw [hx]; norm_num)
    (abs_le.mpr ⟨(mem_box10_iff.mp hp).2.2.1, (mem_box10_iff.mp hp).2.2.2⟩)

/-- Under `|lam - gam| + 20 * |β| < 100`, the vertical velocity component is strictly inward
(`> 0`) on the bottom face `[-10, 10] × {-10}` of `box10`. -/
theorem box10_bottom_flux_pos {α β lam gam : ℝ} {p : ℝ × ℝ}
    (hβ : |lam - gam| + 20 * |β| < 100) (hp : p ∈ box10) (hy : p.2 = -10) :
    0 < (vectorField α β lam gam p).2 :=
  box10_snd_pos_of_sq_eq hβ (by rw [hy]; norm_num)
    (abs_le.mpr ⟨(mem_box10_iff.mp hp).1, (mem_box10_iff.mp hp).2.1⟩)

/-- Under `|lam + gam| + 20 * |α| < 100`, the horizontal velocity component is strictly outward
(`> 0`) on the right face `{10} × [-10, 10]` of `box10`. -/
theorem box10_right_flux_pos {α β lam gam : ℝ} {p : ℝ × ℝ}
    (hα : |lam + gam| + 20 * |α| < 100) (hp : p ∈ box10) (hx : p.1 = 10) :
    0 < (vectorField α β lam gam p).1 :=
  box10_fst_pos_of_sq_eq hα (by rw [hx]; norm_num)
    (abs_le.mpr ⟨(mem_box10_iff.mp hp).2.2.1, (mem_box10_iff.mp hp).2.2.2⟩)

/-- Under `|lam - gam| + 20 * |β| < 100`, the vertical velocity component is strictly outward
(`> 0`) on the top face `[-10, 10] × {10}` of `box10`. -/
theorem box10_top_flux_pos {α β lam gam : ℝ} {p : ℝ × ℝ}
    (hβ : |lam - gam| + 20 * |β| < 100) (hp : p ∈ box10) (hy : p.2 = 10) :
    0 < (vectorField α β lam gam p).2 :=
  box10_snd_pos_of_sq_eq hβ (by rw [hy]; norm_num)
    (abs_le.mpr ⟨(mem_box10_iff.mp hp).1, (mem_box10_iff.mp hp).2.1⟩)

private lemma not_left_slope_nonpos {g : ℝ → ℝ} {d T : ℝ} (hT : 0 < T)
    (hd : HasDerivWithinAt g d (Icc 0 T) T) (hge : ∀ s ∈ Icc 0 T, g T ≤ g s) (hd_pos : 0 < d) :
    False := by
  have htend := hasDerivWithinAt_iff_tendsto_slope.mp hd
  have hle : ∀ᶠ s in 𝓝[Icc 0 T \ {T}] T, slope g T s ≤ 0 := by
    filter_upwards [inter_mem_nhdsWithin (Icc 0 T \ {T}) (Ioi_mem_nhds hT)] with
      s ⟨⟨hs_icc, hne⟩, _⟩
    have hs_lt : s < T := lt_of_le_of_ne hs_icc.2 hne
    rw [slope_def_field, div_le_iff_of_neg (sub_neg.mpr hs_lt), zero_mul]
    linarith [hge s hs_icc]
  have hne_Ioo : (𝓝[Ioo 0 T] T).NeBot := by rw [nhdsWithin_Ioo_eq_nhdsLT hT]; infer_instance
  have hne : (𝓝[Icc 0 T \ {T}] T).NeBot :=
    hne_Ioo.mono (nhdsWithin_mono T fun s hs ↦ ⟨Ioo_subset_Icc_self hs, hs.2.ne⟩)
  linarith [le_of_tendsto htend hle]

/-- **Top/right box exit characterization**: under `|lam + gam| + 20 * |α| < 100` and
`|lam - gam| + 20 * |β| < 100`, any trajectory solving `vectorField α β lam gam` inside `box10`
on `[0, T]` (`0 < T`) that meets `frontier box10` at `T` must meet the top or right edge
(`(x T).1 = 10 ∨ (x T).2 = 10`). -/
theorem exit_top_or_right_of_box10 {α β lam gam T : ℝ} {x₀ : ℝ × ℝ} {x : ℝ → ℝ × ℝ}
    (hα : |lam + gam| + 20 * |α| < 100) (hβ : |lam - gam| + 20 * |β| < 100)
    (hT : 0 < T) (hx : ODE.IsLocalForwardODESol (vectorField α β lam gam) box10 x₀ T x)
    (hfr : x T ∈ frontier box10) :
    (x T).1 = 10 ∨ (x T).2 = 10 := by
  rw [frontier_box10] at hfr
  rcases hfr.2 with hL | hR | hB | hT_edge
  · exfalso
    have hd1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt T
      (hx.hasDerivWithinAt ⟨hT.le, le_rfl⟩)
    exact not_left_slope_nonpos hT hd1
      (fun s hs ↦ by
        change (x T).1 ≤ (x s).1
        rw [hL]; exact (mem_box10_iff.mp (hx.mem_domain hs)).1)
      (box10_left_flux_pos (β := β) hα hfr.1 hL)
  · exact Or.inl hR
  · exfalso
    have hd2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt T
      (hx.hasDerivWithinAt ⟨hT.le, le_rfl⟩)
    exact not_left_slope_nonpos hT hd2
      (fun s hs ↦ by
        change (x T).2 ≤ (x s).2
        rw [hB]; exact (mem_box10_iff.mp (hx.mem_domain hs)).2.2.1)
      (box10_bottom_flux_pos (α := α) hβ hfr.1 hB)
  · exact Or.inr hT_edge

/-- Polar angle `ψ(x, y) = arg((x + 10) + i(y + 10))` measured from the bottom-left corner
`(-10, -10)` of `box10`. Using `Complex.arg` avoids division by zero at `(-10, 10)`. -/
noncomputable def departurePsi (p : ℝ × ℝ) : ℝ :=
  Complex.arg ⟨p.1 + 10, p.2 + 10⟩

theorem departurePsi_def (p : ℝ × ℝ) :
    departurePsi p = Complex.arg ⟨p.1 + 10, p.2 + 10⟩ := by rfl

/-- Repaired departure angle `1 - 4 * departurePsi p / π` mapping `(-10, 10) ↦ -1`,
`(10, 10) ↦ 0`, and `(10, -10) ↦ +1`. -/
noncomputable def departureAngle (p : ℝ × ℝ) : ℝ :=
  1 - 4 * departurePsi p / Real.pi

theorem departureAngle_def (p : ℝ × ℝ) :
    departureAngle p = 1 - 4 * departurePsi p / Real.pi := by rfl

private lemma norm_mk_complex_eq_sqrt (a b : ℝ) :
    ‖(⟨a, b⟩ : ℂ)‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
  rw [Complex.norm_def, Complex.normSq_apply]; ring_nf

@[simp, grind =] theorem departurePsi_top_left : departurePsi (-10, 10) = Real.pi / 2 := by
  rw [departurePsi_def]; exact Complex.arg_eq_pi_div_two_iff.mpr ⟨by norm_num, by norm_num⟩

@[simp, grind =] theorem departureAngle_top_left : departureAngle (-10, 10) = -1 := by
  rw [departureAngle_def, departurePsi_top_left]; field_simp [Real.pi_ne_zero]; ring

@[simp, grind =] theorem departurePsi_top_right : departurePsi (10, 10) = Real.pi / 4 := by
  rw [departurePsi_def, Complex.arg_of_re_nonneg (by norm_num), norm_mk_complex_eq_sqrt]
  have hratio : ((10 : ℝ) + 10) / Real.sqrt (((10 : ℝ) + 10) ^ 2 + ((10 : ℝ) + 10) ^ 2) =
      Real.sin (Real.pi / 4) := by
    rw [Real.sin_pi_div_four]
    have hsq : Real.sqrt (((10 : ℝ) + 10) ^ 2 + ((10 : ℝ) + 10) ^ 2) = 20 * Real.sqrt 2 := by
      rw [show ((10 : ℝ) + 10) ^ 2 + ((10 : ℝ) + 10) ^ 2 = 20 ^ 2 * 2 by ring,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    rw [hsq]; field_simp; rw [Real.sq_sqrt (by norm_num)]; ring
  rw [hratio, Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]

@[simp, grind =] theorem departureAngle_top_right : departureAngle (10, 10) = 0 := by
  rw [departureAngle_def, departurePsi_top_right]; field_simp [Real.pi_ne_zero]; ring

@[simp, grind =] theorem departurePsi_bottom_right : departurePsi (10, -10) = 0 := by
  rw [departurePsi_def]; exact Complex.arg_eq_zero_iff.mpr ⟨by norm_num, by norm_num⟩

@[simp, grind =] theorem departureAngle_bottom_right : departureAngle (10, -10) = 1 := by
  rw [departureAngle_def, departurePsi_bottom_right]; ring

private lemma ratio_strictMono_nonneg {c : ℝ} (hc : 0 < c) :
    StrictMonoOn (fun u : ℝ ↦ u / Real.sqrt (u ^ 2 + c)) (Ici 0) := by
  intro u₁ hu₁ u₂ hu₂ hlt
  have hd₁ : 0 < Real.sqrt (u₁ ^ 2 + c) := Real.sqrt_pos.mpr (by nlinarith)
  have hd₂ : 0 < Real.sqrt (u₂ ^ 2 + c) := Real.sqrt_pos.mpr (by nlinarith)
  rw [div_lt_div_iff₀ hd₁ hd₂]
  have hu_sq : u₁ ^ 2 < u₂ ^ 2 := by nlinarith [mem_Ici.mp hu₁, mem_Ici.mp hu₂]
  have hsq : (u₁ * Real.sqrt (u₂ ^ 2 + c)) ^ 2 < (u₂ * Real.sqrt (u₁ ^ 2 + c)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by nlinarith), Real.sq_sqrt (by nlinarith)]
    nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 (mul_nonneg hu₂ hd₁.le) hsq

private lemma div_sqrt_add_const_mem_Icc (u : ℝ) {c : ℝ} (hc : 0 < c) :
    u / Real.sqrt (u ^ 2 + c) ∈ Icc (-1 : ℝ) 1 := by
  have hd : 0 < Real.sqrt (u ^ 2 + c) := Real.sqrt_pos.mpr (by positivity)
  have habs : |u| ≤ Real.sqrt (u ^ 2 + c) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
  exact abs_le.mp (by rw [abs_div, abs_of_pos hd]; exact (div_le_one hd).mpr habs)

/-- Strict antitone monotonicity of `x ↦ departurePsi (x, 10)` and strict monotonicity of
`x ↦ departureAngle (x, 10)` along the top edge `[-10, 10] × {10}`. -/
theorem strictMonoOn_departureAngle_top_edge :
    StrictAntiOn (fun x : ℝ ↦ departurePsi (x, 10)) (Icc (-10 : ℝ) 10) ∧
      StrictMonoOn (fun x : ℝ ↦ departureAngle (x, 10)) (Icc (-10 : ℝ) 10) := by
  have hpsi : StrictAntiOn (fun x : ℝ ↦ departurePsi (x, 10)) (Icc (-10 : ℝ) 10) := by
    intro x₁ hx₁ x₂ hx₂ hlt
    have heq : ∀ x : ℝ, departurePsi (x, 10) =
        Real.arccos ((x + 10) / Real.sqrt ((x + 10) ^ 2 + 400)) := fun x ↦ by
      rw [departurePsi_def, Complex.arg_of_im_pos (by norm_num : (0 : ℝ) < 10 + 10),
        norm_mk_complex_eq_sqrt,
        show (x + 10) ^ 2 + (10 + 10 : ℝ) ^ 2 = (x + 10) ^ 2 + 400 by ring]
    dsimp only; rw [heq x₁, heq x₂]
    exact Real.strictAntiOn_arccos (div_sqrt_add_const_mem_Icc _ (by norm_num))
      (div_sqrt_add_const_mem_Icc _ (by norm_num))
      (ratio_strictMono_nonneg (by norm_num : (0 : ℝ) < 400)
        (show 0 ≤ x₁ + 10 by linarith [(mem_Icc.mp hx₁).1])
        (show 0 ≤ x₂ + 10 by linarith [(mem_Icc.mp hx₂).1]) (by linarith))
  refine ⟨hpsi, fun x₁ hx₁ x₂ hx₂ hlt ↦ ?_⟩
  dsimp only; rw [departureAngle_def, departureAngle_def]
  have hlt_psi := hpsi hx₁ hx₂ hlt
  linarith [div_lt_div_of_pos_right
    (by linarith : 4 * departurePsi (x₂, 10) < 4 * departurePsi (x₁, 10)) Real.pi_pos]

/-- Strict monotonicity of `y ↦ departurePsi (10, y)` and strict antitone monotonicity of
`y ↦ departureAngle (10, y)` along the right edge `{10} × [-10, 10]`. -/
theorem strictAntiOn_departureAngle_right_edge :
    StrictMonoOn (fun y : ℝ ↦ departurePsi (10, y)) (Icc (-10 : ℝ) 10) ∧
      StrictAntiOn (fun y : ℝ ↦ departureAngle (10, y)) (Icc (-10 : ℝ) 10) := by
  have hpsi : StrictMonoOn (fun y : ℝ ↦ departurePsi (10, y)) (Icc (-10 : ℝ) 10) := by
    intro y₁ hy₁ y₂ hy₂ hlt
    have heq : ∀ y : ℝ, departurePsi (10, y) =
        Real.arcsin ((y + 10) / Real.sqrt ((y + 10) ^ 2 + 400)) := fun y ↦ by
      rw [departurePsi_def, Complex.arg_of_re_nonneg (by norm_num : (0 : ℝ) ≤ 10 + 10),
        norm_mk_complex_eq_sqrt,
        show (10 + 10 : ℝ) ^ 2 + (y + 10) ^ 2 = (y + 10) ^ 2 + 400 by ring]
    dsimp only; rw [heq y₁, heq y₂]
    exact Real.strictMonoOn_arcsin (div_sqrt_add_const_mem_Icc _ (by norm_num))
      (div_sqrt_add_const_mem_Icc _ (by norm_num))
      (ratio_strictMono_nonneg (by norm_num : (0 : ℝ) < 400)
        (show 0 ≤ y₁ + 10 by linarith [(mem_Icc.mp hy₁).1])
        (show 0 ≤ y₂ + 10 by linarith [(mem_Icc.mp hy₂).1]) (by linarith))
  refine ⟨hpsi, fun y₁ hy₁ y₂ hy₂ hlt ↦ ?_⟩
  dsimp only; rw [departureAngle_def, departureAngle_def]
  have hlt_psi := hpsi hy₁ hy₂ hlt
  linarith [div_lt_div_of_pos_right
    (by linarith : 4 * departurePsi (10, y₁) < 4 * departurePsi (10, y₂)) Real.pi_pos]

/-- On the top edge `[-10, 10] × {10}`, `departurePsi p ∈ [π / 4, π / 2]` and
`departureAngle p ∈ [-1, 0]`. -/
theorem departureAngle_mem_top_edge {p : ℝ × ℝ} (hp : p ∈ Icc (-10 : ℝ) 10 ×ˢ {(10 : ℝ)}) :
    departurePsi p ∈ Icc (Real.pi / 4) (Real.pi / 2) ∧ departureAngle p ∈ Icc (-1 : ℝ) 0 := by
  rcases mem_prod.mp hp with ⟨⟨hx1, hx2⟩, hy⟩
  rw [show p = (p.1, 10) from Prod.ext rfl (mem_singleton_iff.mp hy)]
  have hanti := strictMonoOn_departureAngle_top_edge.1
  have hmono := strictMonoOn_departureAngle_top_edge.2
  exact ⟨⟨departurePsi_top_right ▸ hanti.antitoneOn ⟨hx1, hx2⟩ ⟨by norm_num, by norm_num⟩ hx2,
      departurePsi_top_left ▸ hanti.antitoneOn ⟨by norm_num, by norm_num⟩ ⟨hx1, hx2⟩ hx1⟩,
    ⟨departureAngle_top_left ▸ hmono.monotoneOn ⟨by norm_num, by norm_num⟩ ⟨hx1, hx2⟩ hx1,
      departureAngle_top_right ▸ hmono.monotoneOn ⟨hx1, hx2⟩ ⟨by norm_num, by norm_num⟩ hx2⟩⟩

/-- On the right edge `{10} × [-10, 10]`, `departurePsi p ∈ [0, π / 4]` and
`departureAngle p ∈ [0, 1]`. -/
theorem departureAngle_mem_right_edge {p : ℝ × ℝ} (hp : p ∈ {(10 : ℝ)} ×ˢ Icc (-10 : ℝ) 10) :
    departurePsi p ∈ Icc 0 (Real.pi / 4) ∧ departureAngle p ∈ Icc (0 : ℝ) 1 := by
  rcases mem_prod.mp hp with ⟨hx, ⟨hy1, hy2⟩⟩
  rw [show p = (10, p.2) from Prod.ext (mem_singleton_iff.mp hx) rfl]
  have hmono := strictAntiOn_departureAngle_right_edge.1
  have hanti := strictAntiOn_departureAngle_right_edge.2
  exact ⟨⟨departurePsi_bottom_right ▸ hmono.monotoneOn ⟨by norm_num, by norm_num⟩ ⟨hy1, hy2⟩ hy1,
      departurePsi_top_right ▸ hmono.monotoneOn ⟨hy1, hy2⟩ ⟨by norm_num, by norm_num⟩ hy2⟩,
    ⟨departureAngle_top_right ▸ hanti.antitoneOn ⟨hy1, hy2⟩ ⟨by norm_num, by norm_num⟩ hy2,
      departureAngle_bottom_right ▸ hanti.antitoneOn ⟨by norm_num, by norm_num⟩ ⟨hy1, hy2⟩ hy1⟩⟩

/-- Everywhere on the exit edges `(Icc (-10) 10 ×ˢ {10}) ∪ ({10} ×ˢ Icc (-10) 10)`,
`departurePsi p ∈ [0, π / 2]` and `departureAngle p ∈ [-1, 1]`. -/
theorem departureAngle_mem_exit_edges {p : ℝ × ℝ}
    (hp : p ∈ (Icc (-10 : ℝ) 10 ×ˢ {(10 : ℝ)}) ∪ ({(10 : ℝ)} ×ˢ Icc (-10 : ℝ) 10)) :
    departurePsi p ∈ Icc 0 (Real.pi / 2) ∧ departureAngle p ∈ Icc (-1 : ℝ) 1 := by
  rcases hp with ht | hr
  · obtain ⟨⟨_, h2⟩, ⟨h3, _⟩⟩ := departureAngle_mem_top_edge ht
    exact ⟨⟨by linarith [Real.pi_pos], h2⟩, ⟨h3, by linarith⟩⟩
  · obtain ⟨⟨h1, _⟩, ⟨_, h4⟩⟩ := departureAngle_mem_right_edge hr
    exact ⟨⟨h1, by linarith [Real.pi_pos]⟩, ⟨by linarith, h4⟩⟩

end BoxAndDepartureAngle

/-! ### 3. Hurwitz Trapping vs. Finite-Time Blow-Up -/

section HurwitzTrappingAndBlowUp

/-- **Hurwitz trapping inside `box10`**: if `p₀ ∈ interior box10` is a Hurwitz sink of
`vectorField α β lam gam`, then there exists `δ > 0` such that:
1. every initial state `y₀ ∈ Metric.ball p₀ δ` admits a unique global forward solution staying in
   `box10`, and
2. every global forward solution starting in `Metric.ball p₀ δ` stays in `box10` for all `t ≥ 0`
   and converges to `p₀` as `t → +∞`. -/
theorem exists_ball_trapped_box10_of_hurwitz {α β lam gam : ℝ} {p₀ : ℝ × ℝ}
    (heq : IsEquilibrium α β lam gam p₀) (hp₀ : p₀ ∈ interior box10)
    (htr : (jacobian α β p₀.1 p₀.2).trace < 0)
    (hdet : 0 < (jacobian α β p₀.1 p₀.2).det) :
    ∃ δ > 0,
      (∀ y₀ ∈ Metric.ball p₀ δ, ∃ x : ℝ → ℝ × ℝ,
        ODE.IsGlobalForwardODESol (vectorField α β lam gam) univ y₀ x ∧
        (∀ t ≥ 0, x t ∈ box10) ∧
        ∀ y : ℝ → ℝ × ℝ, ODE.IsGlobalForwardODESol (vectorField α β lam gam) univ y₀ y →
          EqOn y x (Ici 0)) ∧
      (∀ x : ℝ → ℝ × ℝ, ODE.IsGlobalForwardODESol (vectorField α β lam gam) univ (x 0) x →
        x 0 ∈ Metric.ball p₀ δ → (∀ t ≥ 0, x t ∈ box10) ∧ Tendsto x atTop (𝓝 p₀)) := by
  have hstab := isLocallyAsymptoticallyStable_of_hurwitz heq htr hdet
  obtain ⟨ε, hε, hball_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp₀)
  obtain ⟨δ₁, hδ₁, hlyap⟩ := hstab.isLyapunovStable.2 (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, hattr⟩ := hstab.2
  let δ : ℝ := min δ₁ δ₂
  have hK_sub : closedBall p₀ (ε / 2) ⊆ box10 :=
    (closedBall_subset_ball (half_lt_self hε)).trans hball_sub
  refine ⟨δ, lt_min hδ₁ hδ₂, fun y₀ hy₀ ↦ ?_, fun x hx hx0 ↦ ?_⟩
  · have hy₀_1 : ‖y₀ - p₀‖ < δ₁ := (mem_ball.mp hy₀).trans_le (min_le_left _ _)
    have hy₀_K : y₀ ∈ closedBall p₀ (ε / 2) := mem_closedBall_iff_norm.mpr
      (hlyap 0 le_rfl (fun _ ↦ y₀) (ODE.IsLocalForwardODESol.of_zero rfl (mem_univ _))
        hy₀_1 0 ⟨le_rfl, le_rfl⟩).le
    obtain ⟨x, hx, hxK, huniq⟩ := ODE.existsUnique_globalForwardODESol_of_compact_trap
      isOpen_univ (locallyLipschitzOn_vectorField α β lam gam univ)
      (isCompact_closedBall p₀ (ε / 2)) (subset_univ _) hy₀_K
      (fun T hT x hxs t ht ↦ mem_closedBall_iff_norm.mpr
        (hlyap T hT x (by rwa [hxs.apply_zero]) (by rwa [hxs.apply_zero]) t ht).le)
    exact ⟨x, hx, fun t ht ↦ hK_sub (hxK t ht), huniq⟩
  · have hx0_1 : ‖x 0 - p₀‖ < δ₁ := by
      rw [← dist_eq_norm]; exact (mem_ball.mp hx0).trans_le (min_le_left _ _)
    have hx0_2 : ‖x 0 - p₀‖ < δ₂ := by
      rw [← dist_eq_norm]; exact (mem_ball.mp hx0).trans_le (min_le_right _ _)
    exact ⟨fun t ht ↦ hK_sub (mem_closedBall_iff_norm.mpr
      (hlyap t ht x (hx.restrict_Icc ht) hx0_1 t ⟨ht, le_rfl⟩).le), hattr x hx hx0_2⟩

private lemma vectorField_sum_lower_bound (α β lam gam x y : ℝ) :
    (1 / 4 : ℝ) * (x + y) ^ 2 - max (2 * lam + (α + β) ^ 2 + (α - β) ^ 2 / 2) 1 ≤
      (vectorField α β lam gam (x, y)).1 + (vectorField α β lam gam (x, y)).2 := by
  rw [vectorField_apply]
  have hid : (x ^ 2 - lam - gam + 2 * α * y) + (y ^ 2 - lam + gam + 2 * β * x) =
      (1 / 4 : ℝ) * (x + y) ^ 2 + ((x + y) / 2 + (α + β)) ^ 2 +
        (1 / 2 : ℝ) * (x - y - (α - β)) ^ 2 - (2 * lam + (α + β) ^ 2 + (α - β) ^ 2 / 2) := by
    ring
  rw [hid]
  have hsq1 : 0 ≤ ((x + y) / 2 + (α + β)) ^ 2 := sq_nonneg _
  have hsq2 : 0 ≤ (1 / 2 : ℝ) * (x - y - (α - β)) ^ 2 := by positivity
  linarith [le_max_left (2 * lam + (α + β) ^ 2 + (α - β) ^ 2 / 2) 1]

/-- **Finite-time Riccati blow-up lifespan bound**: for arbitrary `(α, β, lam, gam)`, any forward
solution `x` of `vectorField α β lam gam` on `[0, T)` starting with
`(x 0).1 + (x 0).2 > Real.sqrt (4 * max (2 * lam + (α + β) ^ 2 + (α - β) ^ 2 / 2) 1)` satisfies
`T ≤ ODE.riccatiBlowUpTime (1 / 4) (max (2 * lam + (α + β) ^ 2 + (α - β) ^ 2 / 2) 1)
  (-((x 0).1 + (x 0).2))`. -/
theorem riccatiBlowUp_bound_of_sum_gt {α β lam gam T : ℝ} {x₀ : ℝ × ℝ} {x : ℝ → ℝ × ℝ}
    (hx : ODE.IsForwardODESolIco (vectorField α β lam gam) univ x₀ T x)
    (hinit : Real.sqrt (4 * max (2 * lam + (α + β) ^ 2 + (α - β) ^ 2 / 2) 1) <
      (x 0).1 + (x 0).2) :
    T ≤ ODE.riccatiBlowUpTime (1 / 4) (max (2 * lam + (α + β) ^ 2 + (α - β) ^ 2 / 2) 1)
      (-((x 0).1 + (x 0).2)) := by
  let K : ℝ := max (2 * lam + (α + β) ^ 2 + (α - β) ^ 2 / 2) 1
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hthresh : ODE.riccatiThreshold (1 / 4) K < (x 0).1 + (x 0).2 := by
    rw [ODE.riccatiThreshold_apply, show K / (1 / 4 : ℝ) = 4 * K by ring]; exact hinit
  exact ODE.positive_riccati_lifespan_le (c := 1 / 4) (K := K) (by norm_num) hK
    ((continuous_fst.comp_continuousOn hx.continuousOn).add
      (continuous_snd.comp_continuousOn hx.continuousOn))
    (fun t ht ↦ ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
      (hx.hasDerivAt ht)).add
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hx.hasDerivAt ht)))
    (fun t _ ↦ vectorField_sum_lower_bound α β lam gam (x t).1 (x t).2) hthresh

/-- **No global forward solution above the Riccati blow-up threshold**: any trajectory of
`vectorField α β lam gam` starting with
`x₀.1 + x₀.2 > Real.sqrt (4 * max (2 * lam + (α + β) ^ 2 + (α - β) ^ 2 / 2) 1)` blows up in
finite time and therefore cannot extend globally to `[0, ∞)`. -/
theorem not_exists_globalForwardODESol_of_sum_gt {α β lam gam : ℝ} {x₀ : ℝ × ℝ}
    (hinit : Real.sqrt (4 * max (2 * lam + (α + β) ^ 2 + (α - β) ^ 2 / 2) 1) < x₀.1 + x₀.2) :
    ¬ ∃ x : ℝ → ℝ × ℝ, ODE.IsGlobalForwardODESol (vectorField α β lam gam) univ x₀ x := by
  rintro ⟨x, hx⟩
  let K : ℝ := max (2 * lam + (α + β) ^ 2 + (α - β) ^ 2 / 2) 1
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hthresh : -((x 0).1 + (x 0).2) < -ODE.riccatiThreshold (1 / 4) K := by
    rw [ODE.riccatiThreshold_apply, show K / (1 / 4 : ℝ) = 4 * K by ring, hx.apply_zero]; linarith
  let tStar : ℝ := ODE.riccatiBlowUpTime (1 / 4) K (-((x 0).1 + (x 0).2))
  have htStar_pos : 0 < tStar := ODE.riccatiBlowUpTime_pos (by norm_num) hK hthresh
  have hle := riccatiBlowUp_bound_of_sum_gt (hx.restrict_Ico (show 0 < tStar + 1 by linarith))
    (by simpa [hx.apply_zero] using hinit)
  change tStar + 1 ≤ tStar at hle
  linarith

end HurwitzTrappingAndBlowUp

end Papers.arxiv_2605_03557

end
