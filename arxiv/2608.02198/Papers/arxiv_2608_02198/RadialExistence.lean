/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isabeau Birindelli, Giulio Galise, Hitoshi
   Ishii, "Balance between degenerate elliptic operators and coercive Hamiltonians",
   arXiv:2608.02198, https://arxiv.org/abs/2608.02198. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_02198.Defs

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Radial Necessary Conditions and Classical $C^2$ Existence (`arXiv:2608.02198`, Section 3)

Formalization of Section 3 of Birindelli, Galise, and Ishii
(`arXiv:2608.02198`): Propositions 3.1, 3.4,
3.7, and Remarks 3.2, 3.3, 3.5, 3.6, plus Dirichlet ball corollaries.

Source discrepancies: Proposition 3.4 states the strict bound on $(0, R)$ while asserting
$u \in C^2(\overline{B_R})$; we prove both the sharp $C^2(B_R) \cap C^1(\overline{B_R})$ theorem
on $(0, R)$ and the $C^2(\overline{B_R})$ theorem on $(0, R]$. Remark 3.6 `(b')` has a
typographical `a_1 = 0` for `a_1 > 0`; we state the corrected version.
-/

public section
noncomputable section
namespace Papers.arxiv_2608_02198

open Filter MeasureTheory Metric Set Topology
open Viscosity (IsSolutionOn IsSubsolutionOn IsSupersolutionOn orderedEig orderedEig_mono
  orderedEig_smul_id orderedEig_smul_nonneg orderedEig_rankOne orderedEig_rankOne_le_of_lt
  orderedEig_conj_linearIsometryEquiv continuous_orderedEig norm_gradient_radial
  hessianOperator_radial contDiffAt_radial contDiffOn_radial_ball
  contDiffOn_comp_abs_of_contDiffOn_Ico gradient_even_radial_zero hessianOperator_even_radial_zero
  isSolutionOn_iff_classical isSupersolutionOn_iff_classical isSubsolutionOn_sSup_of_usc)
open TauCeti (hessianOperator fderiv_gradient hasFDerivAt_norm_of_ne)
open TauCeti.PDE (IsDegenerateElliptic TouchesFromAboveOn isDegenerateElliptic_iff
  touchesFromAboveOn_iff)
open scoped Gradient InnerProductSpace NNReal

private abbrev E (N : ℕ) := EuclideanSpace ℝ (Fin N)

/-! ### Section 1: Rotational Symmetrization and 1D Upper-Semijet Density -/
section Symmetrization
variable {N : ℕ}
private lemma norm_Icc {x : E N} {R : ℝ} (h : x ∈ closedBall 0 R) : ‖x‖ ∈ Icc 0 R :=
  ⟨norm_nonneg x, mem_closedBall_zero_iff.mp h⟩
private lemma norm_Ico {x : E N} {R : ℝ} (h : x ∈ ball 0 R) : ‖x‖ ∈ Ico 0 R :=
  ⟨norm_nonneg x, mem_ball_zero_iff.mp h⟩
private lemma norm_Ioo {x : E N} {R : ℝ} (h : x ∈ ball 0 R \ {0}) : ‖x‖ ∈ Ioo 0 R :=
  ⟨norm_pos_iff.mpr h.2, mem_ball_zero_iff.mp h.1⟩
private lemma unit_smul_norm {x : E N} (hx : x ≠ 0) : ‖‖x‖⁻¹ • x‖ = 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
private lemma exists_lie_map_eq {x y : E N} (hxy : ‖x‖ = ‖y‖) : ∃ U : E N ≃ₗᵢ[ℝ] E N, U x = y :=
  ⟨Submodule.reflection (ℝ ∙ (x - y))ᗮ, Submodule.reflection_sub hxy⟩
private lemma Ico_mem_Ici0 {R : ℝ} (hR : 0 < R) : Ico (0 : ℝ) R ∈ 𝓝[Ici 0] 0 :=
  mem_nhdsWithin.mpr ⟨Iio R, isOpen_Iio, hR, fun _ ht ↦ ⟨ht.2, ht.1⟩⟩
private lemma hd_Ici_Icc {u : ℝ → ℝ} {d r ρ : ℝ} (hd : HasDerivWithinAt u d (Icc 0 ρ) r)
    (h0 : 0 ≤ r) (hr : r < ρ) : HasDerivWithinAt u d (Ici r) r := hd.mono_of_mem_nhdsWithin
  (mem_nhdsWithin.mpr ⟨Iio ρ, isOpen_Iio, hr, fun _ h ↦ ⟨h0.trans h.2, h.1.le⟩⟩)
private lemma hd_Ici_Ico {u : ℝ → ℝ} {d r ρ : ℝ} (hd : HasDerivWithinAt u d (Ico 0 ρ) r)
    (h0 : 0 ≤ r) (hr : r < ρ) : HasDerivWithinAt u d (Ici r) r := hd.mono_of_mem_nhdsWithin
  (mem_nhdsWithin.mpr ⟨Iio ρ, isOpen_Iio, hr, fun _ h ↦ ⟨h0.trans h.2, h.1⟩⟩)
private lemma monoOn_Ico_ex {R : ℝ} {h : ℝ → ℝ}
    (hd : ∀ t ∈ Ico 0 R, ∃ d : ℝ, HasDerivWithinAt h d (Ico 0 R) t ∧ (0 < t → 0 ≤ d)) :
    MonotoneOn h (Ico 0 R) :=
  monotoneOn_of_deriv_nonneg (convex_Ico 0 R) (fun t ht ↦
    (hd t ht).choose_spec.1.continuousWithinAt) (fun t ht ↦ by rw [interior_Ico] at ht; exact
      ((hd t ⟨ht.1.le, ht.2⟩).choose_spec.1.hasDerivAt
        (Ico_mem_nhds ht.1 ht.2)).differentiableAt.differentiableWithinAt) fun t ht ↦ by
    rw [interior_Ico] at ht; rw [((hd t ⟨ht.1.le, ht.2⟩).choose_spec.1.hasDerivAt
      (Ico_mem_nhds ht.1 ht.2)).deriv]; exact (hd t ⟨ht.1.le, ht.2⟩).choose_spec.2 ht.1
private lemma cd1_of_hd {S : Set ℝ} (hS : UniqueDiffOn ℝ S) {u u' : ℝ → ℝ}
    (hd : ∀ r ∈ S, HasDerivWithinAt u (u' r) S r) (hc : ContinuousOn u' S) : ContDiffOn ℝ 1 u S :=
  (contDiffOn_succ_iff_derivWithin hS).mpr ⟨fun r hr ↦ (hd r hr).differentiableWithinAt, by simp,
    contDiffOn_zero.mpr (hc.congr fun r hr ↦ (hd r hr).derivWithin (hS r hr))⟩
private lemma hd_integral_Icc {s : ℝ → ℝ} {R : ℝ} (hR : 0 < R) (hs : ContinuousOn s (Icc 0 R)) :
    ∀ r ∈ Icc 0 R, HasDerivWithinAt (fun x ↦ ∫ t in (0 : ℝ)..x, s t) (s r) (Icc 0 R) r := by
  let sE : ℝ → ℝ := fun t ↦ s (max 0 (min R t))
  have hsE : Continuous sE := hs.comp_continuous (continuous_const.max (continuous_const.min
    continuous_id)) fun _ ↦ ⟨le_max_left _ _, max_le hR.le (min_le_left _ _)⟩
  have heq : EqOn sE s (Icc 0 R) := fun _ ht ↦ by simp [sE, min_eq_right ht.2, max_eq_right ht.1]
  have hU : EqOn (fun x ↦ ∫ t in (0 : ℝ)..x, sE t) (fun x ↦ ∫ t in (0 : ℝ)..x, s t) (Icc 0 R) :=
    fun _ hx ↦ intervalIntegral.integral_congr fun _ ht ↦
      heq (uIcc_subset_Icc (left_mem_Icc.mpr hR.le) hx ht)
  intro r hr; have hd := intervalIntegral.integral_hasDerivAt_right (hsE.intervalIntegrable 0 r)
    (hsE.stronglyMeasurableAtFilter _ _) hsE.continuousAt
  rw [heq hr] at hd; exact hd.hasDerivWithinAt.congr hU.symm (hU hr).symm
private lemma hd_integral_Ico {s : ℝ → ℝ} {R : ℝ} (hs : ContinuousOn s (Ico 0 R)) :
    ∀ r ∈ Ico 0 R, HasDerivWithinAt (fun x ↦ ∫ t in (0 : ℝ)..x, s t) (s r) (Ico 0 R) r := by
  intro r hr; set ρ := (r + R) / 2; have hrρ : r < ρ := by dsimp [ρ]; linarith [hr.2]
  have hd := hd_integral_Icc (by dsimp [ρ]; linarith [hr.1, hr.2])
    (hs.mono (Icc_subset_Ico_right (by dsimp [ρ]; linarith [hr.2] : ρ < R))) r ⟨hr.1, hrρ.le⟩
  exact (hd.mono Ico_subset_Icc_self).mono_of_mem_nhdsWithin
    (mem_nhdsWithin.mpr ⟨Iio ρ, isOpen_Iio, hrρ, fun _ h ↦ ⟨h.2.1, h.1⟩⟩)
/-- Orthogonal invariance for viscosity subsolutions of `weightedSubTopOp`. -/
theorem isSubsolutionOn_weightedSubTopOp_comp_linearIsometryEquiv
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (a : Fin N → ℝ) (p : ℝ)
    {f u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hsub : Viscosity.IsSubsolutionOn Ω (weightedSubTopOp a p f) u)
    (U : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N)) :
    Viscosity.IsSubsolutionOn (U ⁻¹' Ω) (weightedSubTopOp a p (fun x ↦ f (U x)))
      (fun x ↦ u (U x)) := by
  refine ((Viscosity.isSubsolutionOn_comp_linearIsometryEquiv
    (F := weightedSubTopOp a p f) U).mpr hsub).congr (fun x _ r q X ↦ ?_) (fun _ _ ↦ rfl)
  simp only [weightedSubTopOp_apply, eigVal_def, LinearIsometryEquiv.norm_map]
  rw [show ((U.toContinuousLinearEquiv : _ →L[ℝ] _) ∘L X ∘L (U.symm.toContinuousLinearEquiv :
    _ →L[ℝ] _)) = U.toLinearIsometry.toContinuousLinearMap ∘L X ∘L
      U.symm.toLinearIsometry.toContinuousLinearMap from by ext v; rfl]; congr 3
  exact Finset.sum_congr rfl fun j _ ↦ by rw [orderedEig_conj_linearIsometryEquiv]
/-- Continuity of `weightedSubTopOp` on `Ω ×ˢ Set.univ` when `p > 0` and `f` is continuous. -/
theorem continuousOn_weightedSubTopOp {Ω : Set (EuclideanSpace ℝ (Fin N))} (a : Fin N → ℝ)
    {p : ℝ} (hp : 0 < p) {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf : ContinuousOn f Ω) :
    ContinuousOn
      (fun q : EuclideanSpace ℝ (Fin N) × ℝ × EuclideanSpace ℝ (Fin N) ×
          (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) ↦
        weightedSubTopOp a p f q.1 q.2.1 q.2.2.1 q.2.2.2) (Ω ×ˢ Set.univ) := by
  have hsum : Continuous fun X : E N →L[ℝ] E N ↦
      ∑ j : Fin N with j.1 + 1 < N, a j * eigVal j X := by
    classical
    refine Finset.induction_on (Finset.univ.filter fun j : Fin N ↦ j.1 + 1 < N)
      (by simpa using continuous_const) fun j s hjs ih ↦ ?_
    rw [show (fun X : E N →L[ℝ] E N ↦ ∑ k ∈ insert j s, a k * eigVal k X) = fun X ↦
        a j * eigVal j X + ∑ k ∈ s, a k * eigVal k X from funext fun _ ↦ Finset.sum_insert hjs]
    exact (continuous_const.mul (by
      rw [show eigVal j = orderedEig (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := N)) j
        from funext fun _ ↦ eigVal_def j _]; exact continuous_orderedEig _ j)).add ih
  have h1 : Continuous fun q : E N × ℝ × E N × (E N →L[ℝ] E N) ↦
      -(∑ j : Fin N with j.1 + 1 < N, a j * eigVal j q.2.2.2) + ‖q.2.2.1‖ ^ p :=
    (hsum.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))).neg.add
      ((Continuous.rpow_const continuous_norm fun _ ↦ Or.inr hp.le).comp
        (continuous_fst.comp (continuous_snd.comp continuous_snd)))
  exact (h1.continuousOn.sub (hf.comp continuous_fst.continuousOn (s := Ω ×ˢ Set.univ)
    fun _ h ↦ h.1)).congr fun _ _ ↦ by simp [weightedSubTopOp_apply]
/-- `weightedSubTopOp a p f` is degenerate elliptic when `a j ≥ 0` for `j.1 + 1 < N`. -/
theorem isDegenerateElliptic_weightedSubTopOp {a : Fin N → ℝ}
    (ha : ∀ j : Fin N, j.1 + 1 < N → 0 ≤ a j) (p : ℝ) (f : EuclideanSpace ℝ (Fin N) → ℝ) :
    TauCeti.PDE.IsDegenerateElliptic (weightedSubTopOp a p f) := by
  rw [isDegenerateElliptic_iff]; intro _ _ _ X Y _ _ hle; simp only [weightedSubTopOp_apply]
  have hsum : ∑ j : Fin N with j.1 + 1 < N, a j * eigVal j X ≤
      ∑ j : Fin N with j.1 + 1 < N, a j * eigVal j Y := Finset.sum_le_sum fun j hj ↦
    mul_le_mul_of_nonneg_left (by rw [eigVal_def, eigVal_def]; exact orderedEig_mono _ j hle)
      (ha j (Finset.mem_filter.mp hj).2)
  linarith
private lemma exists_radial_symm (hN : 0 < N) {Ω : Set (E N)} (hΩ_open : IsOpen Ω)
    (hΩ_rot : ∀ U : E N ≃ₗᵢ[ℝ] E N, U ⁻¹' Ω = Ω)
    {F : E N → ℝ → E N → (E N →L[ℝ] E N) → ℝ}
    (hF_cont : ContinuousOn (fun q : E N × ℝ × E N × (E N →L[ℝ] E N) ↦
      F q.1 q.2.1 q.2.2.1 q.2.2.2) (Ω ×ˢ Set.univ))
    {u : E N → ℝ} (hu_usc : UpperSemicontinuousOn u Ω)
    (hu_rot : ∀ U : E N ≃ₗᵢ[ℝ] E N, IsSubsolutionOn Ω F (fun x ↦ u (U x))) :
    ∃ W : ℝ → ℝ, UpperSemicontinuousOn (fun x : E N ↦ W ‖x‖) Ω ∧ (∀ x ∈ Ω, u x ≤ W ‖x‖) ∧
      IsSubsolutionOn Ω F (fun x ↦ W ‖x‖) ∧ ∀ r : ℝ,
      r • EuclideanSpace.single ⟨0, hN⟩ (1 : ℝ) ∈ Ω → UpperSemicontinuousWithinAt W
        {t : ℝ | t • EuclideanSpace.single ⟨0, hN⟩ (1 : ℝ) ∈ Ω} r := by
  let ℱ : Set (E N → ℝ) := {v | ∃ U : E N ≃ₗᵢ[ℝ] E N, v = fun x ↦ u (U x)}
  let w : E N → ℝ := fun x ↦ sSup ((fun v ↦ v x) '' ℱ)
  have h_eq : ∀ x, (fun v ↦ v x) '' ℱ = u '' sphere 0 ‖x‖ := fun x ↦ by
    ext t; constructor
    · rintro ⟨_, ⟨U, rfl⟩, rfl⟩; exact ⟨U x, by simp, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨U, hUx⟩ := exists_lie_map_eq (mem_sphere_zero_iff_norm.mp hy).symm
      exact ⟨fun z ↦ u (U z), ⟨U, rfl⟩, by simp [hUx]⟩
  have h_sub : ∀ x ∈ Ω, sphere (0 : E N) ‖x‖ ⊆ Ω := fun x hx y hy ↦ by
    obtain ⟨U, hUx⟩ := exists_lie_map_eq (mem_sphere_zero_iff_norm.mp hy).symm
    have hx' : x ∈ U ⁻¹' Ω := (hΩ_rot U).symm ▸ hx; rwa [mem_preimage, hUx] at hx'
  have h_att : ∀ x ∈ Ω, ∃ y ∈ sphere (0 : E N) ‖x‖, IsMaxOn u (sphere 0 ‖x‖) y ∧ w x = u y :=
    fun x hx ↦ by
      have hne : (sphere (0 : E N) ‖x‖).Nonempty := ⟨x, by simp⟩
      obtain ⟨y, hy, hmax⟩ := (hu_usc.mono (h_sub x hx)).exists_isMaxOn hne (isCompact_sphere _ _)
      refine ⟨y, hy, hmax, ?_⟩; change sSup ((fun v ↦ v x) '' ℱ) = u y; rw [h_eq x]
      exact le_antisymm (csSup_le (hne.image u) (by rintro _ ⟨_, hz, rfl⟩; exact hmax hz))
        (le_csSup ⟨u y, by rintro _ ⟨_, hz, rfl⟩; exact hmax hz⟩ ⟨y, hy, rfl⟩)
  have hu_le : ∀ x ∈ Ω, u x ≤ w x := fun x hx ↦ (h_att x hx).choose_spec.2.2 ▸
    (h_att x hx).choose_spec.2.1 (by simp)
  have hw_rad : ∀ x y, ‖x‖ = ‖y‖ → w x = w y := fun x y hxy ↦ by
    change sSup _ = sSup _; rw [h_eq x, h_eq y, hxy]
  have hw_usc : UpperSemicontinuousOn w Ω := fun x₀ hx₀ c hc ↦ by
    have hV : IsOpen {z ∈ Ω | u z < c} := isOpen_iff_forall_mem_open.mpr fun z ⟨hzΩ, hzu⟩ ↦ by
      have hev := (hu_usc z hzΩ c hzu).and (nhdsWithin_le_nhds (hΩ_open.mem_nhds hzΩ))
      rw [nhdsWithin_eq_nhds.mpr (hΩ_open.mem_nhds hzΩ), Metric.eventually_nhds_iff] at hev
      obtain ⟨δ, _, hb⟩ := hev
      exact ⟨ball z δ, fun _ hq ↦ ⟨(hb hq).2, (hb hq).1⟩, isOpen_ball, mem_ball_self ‹_›⟩
    obtain ⟨η, hη, hthick⟩ := (isCompact_sphere (0 : E N) ‖x₀‖).exists_thickening_subset_open hV
      fun y hy ↦ ⟨h_sub x₀ hx₀ hy, ((h_att x₀ hx₀).choose_spec.2.1 hy).trans_lt
        ((h_att x₀ hx₀).choose_spec.2.2 ▸ hc)⟩
    rw [nhdsWithin_eq_nhds.mpr (hΩ_open.mem_nhds hx₀)]
    filter_upwards [(hΩ_open.inter isOpen_ball).mem_nhds ⟨hx₀, mem_ball_self hη⟩] with x hx
    obtain ⟨y, hyS, _, hwy⟩ := h_att x hx.1; rw [hwy]
    refine (hthick (mem_thickening_iff.mpr ?_)).2; have hny := mem_sphere_zero_iff_norm.mp hyS
    by_cases hy0 : y = 0
    · exact ⟨x₀, by simp, by
        simpa [hy0, show x = 0 from norm_eq_zero.mp (by rw [← hny, hy0]; simp)] using hx.2⟩
    · have hny_pos := norm_pos_iff.mpr hy0
      refine ⟨(‖x₀‖ / ‖y‖) • y, by
        rw [mem_sphere_zero_iff_norm]; simp [norm_smul, div_mul_cancel₀ _ hny_pos.ne'], ?_⟩
      have hdiff : y - (‖x₀‖ / ‖y‖) • y = ((‖y‖ - ‖x₀‖) / ‖y‖) • y := by
        simp [sub_div, div_self hny_pos.ne', sub_smul]
      rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hny_pos,
        div_mul_cancel₀ _ hny_pos.ne', hny]
      exact (abs_norm_sub_norm_le x x₀).trans_lt (mem_ball_iff_norm.mp hx.2)
  have hℱ_bdd : ∀ x ∈ Ω, ∃ U ∈ 𝓝 x, ∃ M : ℝ, ∀ v ∈ ℱ, ∀ z ∈ U ∩ Ω, v z ≤ M := fun x hx ↦ by
    have hev := hw_usc x hx (w x + 1) (lt_add_one _)
    rw [nhdsWithin_eq_nhds.mpr (hΩ_open.mem_nhds hx)] at hev
    obtain ⟨U, hU_mem, hU_lt⟩ := eventually_iff_exists_mem.mp hev; refine ⟨U, hU_mem, w x + 1, ?_⟩
    rintro _ ⟨T, rfl⟩ z ⟨hzU, hzΩ⟩; exact ((hu_le (T z) (mem_preimage.mp ((hΩ_rot T).symm ▸
      hzΩ))).trans_eq (hw_rad (T z) z (T.norm_map z))).trans (hU_lt z hzU).le
  have hℱ_usc : ∀ v ∈ ℱ, UpperSemicontinuousOn v Ω := by
    rintro _ ⟨T, rfl⟩ x hx c hc; have hTx : T x ∈ Ω := mem_preimage.mp ((hΩ_rot T).symm ▸ hx)
    have h1 := hu_usc (T x) hTx c hc; rw [nhdsWithin_eq_nhds.mpr (hΩ_open.mem_nhds hTx)] at h1
    rw [nhdsWithin_eq_nhds.mpr (hΩ_open.mem_nhds hx)]
    exact T.continuous.continuousAt.tendsto.eventually h1
  have hw_sub := isSubsolutionOn_sSup_of_usc hΩ_open hF_cont
    (⟨u, LinearIsometryEquiv.refl ℝ _, rfl⟩ : ℱ.Nonempty) hℱ_usc
    (by rintro _ ⟨T, rfl⟩; exact hu_rot T) hℱ_bdd hw_usc
  set e₀ : E N := EuclideanSpace.single ⟨0, hN⟩ (1 : ℝ); set W : ℝ → ℝ := fun r ↦ w (r • e₀)
  have hw_eq : ∀ x : E N, w x = W ‖x‖ := fun x ↦ hw_rad x (‖x‖ • e₀) (by simp [e₀, norm_smul])
  refine ⟨W, fun x hx c hc ↦ by
      simpa only [← hw_eq] using hw_usc x hx c (by simpa only [hw_eq] using hc),
    fun x hx ↦ (hu_le x hx).trans_eq (hw_eq x),
    hw_sub.congr (fun _ _ _ _ _ ↦ rfl) (fun x _ ↦ hw_eq x), fun r hr c hc ↦ ?_⟩
  have h1 := hw_usc (r • e₀) hr c hc; rw [nhdsWithin_eq_nhds.mpr (hΩ_open.mem_nhds hr)] at h1
  exact (((continuous_id.smul continuous_const : Continuous fun t : ℝ ↦ t • e₀).continuousAt
    (x := r)).tendsto.mono_left nhdsWithin_le_nhds).eventually h1
private lemma symm_punctured_ray (hN : 0 < N) {R : ℝ} :
    Ioo 0 R ⊆ {t : ℝ | t • EuclideanSpace.single ⟨0, hN⟩ (1 : ℝ) ∈ ball (0 : E N) R \ {0}} :=
  fun r hr ↦ ⟨by simp [mem_ball, dist_eq_norm, norm_smul, abs_of_pos hr.1, hr.2], fun h0 ↦ by
    have := congrArg norm h0; simp [norm_smul, abs_of_pos hr.1] at this; linarith [hr.1]⟩
private lemma rot_punctured_ball (R : ℝ) :
    ∀ U : E N ≃ₗᵢ[ℝ] E N, U ⁻¹' (ball (0 : E N) R \ {0}) = ball 0 R \ {0} := fun U ↦ by
  ext x; simp [mem_ball, dist_eq_norm, map_eq_zero_iff U U.injective]
/-- Rotational symmetrization of a USC viscosity subsolution of `eigOp i p 0 (f ‖·‖)` on
`B_R(0) \ {0}` (Proposition 3.1, first half). -/
theorem exists_radial_subsolution_of_subsolution (hN : 0 < N) (i : Fin N) {p R : ℝ}
    (hp : 0 < p) {f : ℝ → ℝ} (hf : ContinuousOn f (Ioo 0 R))
    {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu_usc : UpperSemicontinuousOn u (ball 0 R \ {0}))
    (hu_sub : Viscosity.IsSubsolutionOn (ball 0 R \ {0})
      (eigOp i p 0 (fun x ↦ f ‖x‖)) u) :
    ∃ W : ℝ → ℝ,
      UpperSemicontinuousOn W (Ioo 0 R) ∧
      UpperSemicontinuousOn (fun x : EuclideanSpace ℝ (Fin N) ↦ W ‖x‖) (ball 0 R \ {0}) ∧
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin N)) R \ {0}, u x ≤ W ‖x‖) ∧
      Viscosity.IsSubsolutionOn (ball (0 : EuclideanSpace ℝ (Fin N)) R \ {0})
        (eigOp i p 0 (fun x ↦ f ‖x‖)) (fun x ↦ W ‖x‖) := by
  obtain ⟨W, hWb, hle, hsub, hWr⟩ := exists_radial_symm hN (isOpen_ball.sdiff isClosed_singleton)
    (rot_punctured_ball R) (continuousOn_eigOp i hp 0 (hf.comp continuous_norm.continuousOn
      fun _ hx ↦ norm_Ioo hx)) hu_usc fun U ↦ by
      have h := isSubsolutionOn_eigOp_comp_linearIsometryEquiv i p 0 hu_sub U
      rw [rot_punctured_ball R U] at h
      exact h.congr (fun _ _ _ _ _ ↦ by simp [U.norm_map]) (fun _ _ ↦ rfl)
  exact ⟨W, fun r hr ↦ (hWr r (symm_punctured_ray hN hr)).mono (symm_punctured_ray hN), hWb, hle,
    hsub⟩
/-- Rotational symmetrization of a USC viscosity subsolution of `eigOp i p 0 (f ‖· - y₀‖)` on
the full open ball `B_R(y₀)` (reused for Theorem 1.1 in `SubTopEigenvalue.lean`). -/
theorem exists_radial_subsolution_on_ball (hN : 0 < N) (i : Fin N) {p R : ℝ}
    (hp : 0 < p) (y₀ : EuclideanSpace ℝ (Fin N)) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Ico 0 R))
    {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu_usc : UpperSemicontinuousOn u (ball y₀ R))
    (hu_sub : Viscosity.IsSubsolutionOn (ball y₀ R)
      (eigOp i p 0 (fun x ↦ f ‖x - y₀‖)) u) :
    ∃ W : ℝ → ℝ,
      UpperSemicontinuousOn W (Ico 0 R) ∧
      UpperSemicontinuousOn (fun x : EuclideanSpace ℝ (Fin N) ↦ W ‖x - y₀‖) (ball y₀ R) ∧
      (∀ x ∈ ball y₀ R, u x ≤ W ‖x - y₀‖) ∧
      Viscosity.IsSubsolutionOn (ball y₀ R)
        (eigOp i p 0 (fun x ↦ f ‖x - y₀‖)) (fun x ↦ W ‖x - y₀‖) := by
  have husc_tr : ∀ {v : E N → ℝ} {a b : E N}, UpperSemicontinuousOn v (ball a R) →
      UpperSemicontinuousOn (fun z ↦ v (z + (a - b))) (ball b R) := fun {v a b} hv z hz c hc ↦ by
    have hza : z + (a - b) ∈ ball a R := by
      simpa [mem_ball, dist_eq_norm, show z + (a - b) - a = z - b by abel] using hz
    have h1 := hv (z + (a - b)) hza c hc; rw [nhdsWithin_eq_nhds.mpr (isOpen_ball.mem_nhds hza)]
      at h1; rw [nhdsWithin_eq_nhds.mpr (isOpen_ball.mem_nhds hz)]
    exact ((continuous_id.add continuous_const).continuousAt.tendsto).eventually h1
  have hu₀_sub : IsSubsolutionOn (ball (0 : E N) R) (eigOp i p 0 (fun z ↦ f ‖z‖))
      (fun z ↦ u (z + y₀)) := by
    have h := isSubsolutionOn_eigOp_comp_add i p 0 hu_sub y₀
    rw [show (· + y₀) ⁻¹' ball y₀ R = ball 0 R by ext z; simp [mem_ball, dist_eq_norm]] at h
    exact h.congr (fun _ _ _ _ _ ↦ by simp) (fun _ _ ↦ rfl)
  have hrot : ∀ U : E N ≃ₗᵢ[ℝ] E N, U ⁻¹' ball (0 : E N) R = ball 0 R := fun _ ↦ by
    ext z; simp [mem_ball, dist_eq_norm]
  obtain ⟨W, hWb, hle0, hsub0, hW_ray⟩ := exists_radial_symm hN isOpen_ball hrot
    (continuousOn_eigOp i hp 0 (hf.comp continuous_norm.continuousOn fun _ hz ↦ norm_Ico hz))
    (by simpa [sub_zero] using husc_tr (a := y₀) (b := 0) hu_usc) fun U ↦ by
      have h := isSubsolutionOn_eigOp_comp_linearIsometryEquiv i p 0 hu₀_sub U
      rw [hrot U] at h; exact h.congr (fun _ _ _ _ _ ↦ by simp [U.norm_map]) (fun _ _ ↦ rfl)
  have hray : Ico 0 R ⊆ {t : ℝ | t • EuclideanSpace.single ⟨0, hN⟩ (1 : ℝ) ∈ ball (0 : E N) R} :=
    fun r hr ↦ by simp [mem_ball, dist_eq_norm, norm_smul, abs_of_nonneg hr.1, hr.2]
  have hW_sub : IsSubsolutionOn (ball y₀ R) (eigOp i p 0 (fun x ↦ f ‖x - y₀‖))
      (fun x ↦ W ‖x - y₀‖) := by
    have h1 := isSubsolutionOn_eigOp_comp_add i p 0 hsub0 (-y₀)
    rw [show (· + -y₀) ⁻¹' ball (0 : E N) R = ball y₀ R by
      ext x; simp [mem_ball, dist_eq_norm, sub_eq_add_neg]] at h1
    exact h1.congr (fun _ _ _ _ _ ↦ by simp [sub_eq_add_neg]) (fun _ _ ↦ by simp [sub_eq_add_neg])
  exact ⟨W, fun r hr ↦ (hW_ray r (hray hr)).mono hray,
    by simpa [zero_sub, sub_eq_add_neg] using husc_tr (a := 0) (b := y₀) hWb, fun x hx ↦ by
      simpa [sub_add_cancel] using hle0 (x - y₀) (by simpa [mem_ball, dist_eq_norm] using hx),
    hW_sub⟩
/-- Density of smooth upper-touching points for 1D upper semicontinuous functions on `(0, R)`. -/
theorem exists_local_max_test_of_usc {R a b : ℝ} {W : ℝ → ℝ}
    (hW : UpperSemicontinuousOn W (Ioo 0 R)) (ha : 0 < a) (hab : a < b) (hb : b < R) :
    ∃ r₀ ∈ Ioo a b, ∃ Φ : ℝ → ℝ, ContDiff ℝ 2 Φ ∧
      Φ r₀ = W r₀ ∧ ∀ᶠ r in 𝓝 r₀, W r ≤ Φ r := by
  let m := (a + b) / 2; let d := (b - a) / 2
  have hm : m ∈ Icc a b := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  have hsub : Icc a b ⊆ Ioo 0 R := fun _ hr ↦ ⟨lt_of_lt_of_le ha hr.1, lt_of_le_of_lt hr.2 hb⟩
  obtain ⟨r₁, _, hr₁⟩ := (hW.mono hsub).exists_isMaxOn ⟨m, hm⟩ isCompact_Icc
  let C := (W r₁ - W m + 1) / d ^ 2; let g : ℝ → ℝ := fun r ↦ W r - C * (r - m) ^ 2
  have hg_usc : UpperSemicontinuousOn g (Icc a b) := fun r hr c hc ↦ by
    have h1 := hW r (hsub hr) (W r + (c - g r) / 2) (by dsimp [g] at hc ⊢; linarith)
    rw [nhdsWithin_eq_nhds.mpr (isOpen_Ioo.mem_nhds (hsub hr))] at h1
    have h2 := (by fun_prop : ContinuousAt (fun t : ℝ ↦ C * (t - m) ^ 2) r).tendsto.eventually
      (Ioi_mem_nhds (by dsimp [g] at hc ⊢; linarith : C * (r - m) ^ 2 - (c - g r) / 2 < _))
    filter_upwards [(h1.and h2).filter_mono nhdsWithin_le_nhds] with t ⟨ht1, ht2⟩
    change W t - C * (t - m) ^ 2 < c; dsimp [g] at ht1 ht2 ⊢; linarith
  obtain ⟨r₀, hr₀, hr₀_max⟩ := hg_usc.exists_isMaxOn ⟨m, hm⟩ isCompact_Icc
  have hr₀_ge : W m ≤ g r₀ := by simpa [g] using hr₀_max hm
  have hCd : C * d ^ 2 = W r₁ - W m + 1 :=
    div_mul_cancel₀ _ (sq_pos_of_pos (by dsimp [d]; linarith)).ne'
  have hr₀_Ioo : r₀ ∈ Ioo a b := ⟨lt_of_le_of_ne hr₀.1 fun h ↦ by
      have hWa : W a ≤ W r₁ := hr₁ ⟨le_rfl, hab.le⟩; dsimp [g] at hr₀_ge
      rw [← h, show (a - m) ^ 2 = d ^ 2 by dsimp [m, d]; ring] at hr₀_ge; linarith,
    lt_of_le_of_ne hr₀.2 fun h ↦ by
      have hWb : W b ≤ W r₁ := hr₁ ⟨hab.le, le_rfl⟩; dsimp [g] at hr₀_ge
      rw [h, show (b - m) ^ 2 = d ^ 2 by dsimp [m, d]; ring] at hr₀_ge; linarith⟩
  refine ⟨r₀, hr₀_Ioo, fun r ↦ g r₀ + C * (r - m) ^ 2, contDiff_const.add
    (contDiff_const.mul ((contDiff_id.sub contDiff_const).pow 2)), by simp [g], ?_⟩
  filter_upwards [isOpen_Ioo.mem_nhds hr₀_Ioo] with r hr
  have := hr₀_max (Ioo_subset_Icc_self hr); dsimp [g] at this ⊢; linarith
end Symmetrization
/-! ### Section 2: Proposition 3.1 and Remarks 3.2–3.3 (Necessary Conditions) -/
section NecessaryConditions
variable {N : ℕ}
/-- **Remark 3.3**: Necessary condition for viscosity
subsolutions of $-\sum_{j < N - 1} a_j \lambda_j(D^2 u) + |Du|^p = f(|x|)$ in
$B_R \setminus \{0\}$ with $a_j \ge 0$. -/
theorem necessary_cond_weightedSubTop_subsolution (hN : 0 < N) {a : Fin N → ℝ}
    (ha : ∀ j : Fin N, j.1 + 1 < N → 0 ≤ a j) {p R : ℝ} (hp : 1 < p) (_hR : 0 < R)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Ioo 0 R))
    {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu_usc : UpperSemicontinuousOn u (ball 0 R \ {0}))
    (hu_sub : Viscosity.IsSubsolutionOn (ball 0 R \ {0})
      (weightedSubTopOp a p (fun x ↦ f ‖x‖)) u) :
    ∀ r ∈ Ioo 0 R,
      -(p - 1) * ((∑ j : Fin N with j.1 + 1 < N, a j) / (p * r)) ^ (p / (p - 1)) ≤ f r := by
  have hp0 : 0 < p := zero_lt_one.trans hp; have hp1 : 0 < p - 1 := sub_pos.mpr hp
  set A := ∑ j : Fin N with j.1 + 1 < N, a j; let Ω : Set (E N) := ball 0 R \ {0}
  have hA_nn : 0 ≤ A := Finset.sum_nonneg fun j hj ↦ ha j (Finset.mem_filter.mp hj).2
  obtain ⟨W, _, _, hW_sub, hWr⟩ := exists_radial_symm hN (isOpen_ball.sdiff isClosed_singleton)
    (rot_punctured_ball R) (continuousOn_weightedSubTopOp a hp0 (hf.comp (f := fun x : E N ↦ ‖x‖)
      continuous_norm.continuousOn fun _ hx ↦ norm_Ioo hx)) hu_usc fun U ↦ by
      have h := isSubsolutionOn_weightedSubTopOp_comp_linearIsometryEquiv a p hu_sub U
      rw [rot_punctured_ball R U] at h
      exact h.congr (fun _ _ _ _ _ ↦ by simp [U.norm_map]) (fun _ _ ↦ rfl)
  set e₀ : E N := EuclideanSpace.single ⟨0, hN⟩ (1 : ℝ)
  have hW_usc : UpperSemicontinuousOn W (Ioo 0 R) :=
    fun r hr ↦ (hWr r (symm_punctured_ray hN hr)).mono (symm_punctured_ray hN)
  have hpoint : ∀ r₀ ∈ Ioo 0 R, ∀ Φ : ℝ → ℝ, ContDiff ℝ 2 Φ → Φ r₀ = W r₀ →
      (∀ᶠ r in 𝓝 r₀, W r ≤ Φ r) → -(p - 1) * (A / (p * r₀)) ^ (p / (p - 1)) ≤ f r₀ :=
    fun r₀ hr₀ Φ hΦ hΦ_eq hΦ_ev ↦ by
      set x₀ := r₀ • e₀
      have hx₀_norm : ‖x₀‖ = r₀ := by simp [x₀, e₀, norm_smul, abs_of_pos hr₀.1]
      have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hx₀_norm; linarith [hr₀.1]
      have hx₀_mem : x₀ ∈ Ω := ⟨by simp [mem_ball, dist_eq_norm, hx₀_norm, hr₀.2], hx₀_ne⟩
      have hφ_touch : TouchesFromAboveOn Ω (fun x ↦ W ‖x‖) (fun z ↦ Φ ‖z - 0‖) x₀ := by
        rw [touchesFromAboveOn_iff]; refine ⟨hx₀_mem, by simp [hx₀_norm, hΦ_eq], ?_⟩
        have hnt : Tendsto (fun z : E N ↦ ‖z‖) (𝓝 x₀) (𝓝 r₀) := by
          simpa [hx₀_norm] using continuous_norm.continuousAt.tendsto (x := x₀)
        filter_upwards [nhdsWithin_le_nhds (hnt.eventually hΦ_ev)] with z hz; simpa using hz
      have hineq := hW_sub x₀ hx₀_mem (fun z ↦ Φ ‖z - 0‖) (contDiffAt_radial hx₀_ne hΦ.contDiffAt)
        hφ_touch
      simp only [weightedSubTopOp_apply, sub_nonpos, Function.comp_apply] at hineq
      have hgrad : ‖∇ (fun z ↦ Φ ‖z - 0‖) x₀‖ = |deriv Φ r₀| := by
        simpa [hx₀_norm] using norm_gradient_radial (y₀ := (0 : E N)) hx₀_ne
          (hΦ.differentiable (by norm_num) _)
      have hsum_le : ∑ j : Fin N with j.1 + 1 < N,
          a j * eigVal j (hessianOperator (fun z ↦ Φ ‖z - 0‖) x₀) ≤ A * (deriv Φ r₀ / r₀) := by
        rw [Finset.sum_mul]; refine Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left ?_
          (ha j (Finset.mem_filter.mp hj).2)
        rw [eigVal_def, hessianOperator_radial (y₀ := (0 : E N)) hx₀_ne hΦ.contDiffAt]
        simpa [sub_zero, hx₀_norm] using orderedEig_rankOne_le_of_lt _
          (by rw [← hx₀_norm]; exact unit_smul_norm hx₀_ne)
          (deriv Φ ‖x₀ - 0‖ / ‖x₀ - 0‖) (deriv (deriv Φ) ‖x₀ - 0‖) (Finset.mem_filter.mp hj).2
      rw [hgrad, hx₀_norm] at hineq; rcases eq_or_lt_of_le hA_nn with hA0 | hA_pos
      · rw [← hA0] at hsum_le ⊢
        simp only [zero_div, Real.zero_rpow (by positivity : p / (p - 1) ≠ 0), mul_zero]
        linarith [Real.rpow_nonneg (abs_nonneg (deriv Φ r₀)) p]
      · have hgam := radialGammaMin_le_radialGamma hp (div_pos hr₀.1 hA_pos) (deriv Φ r₀)
        have he1 : -deriv Φ r₀ / (r₀ / A) = -(A * (deriv Φ r₀ / r₀)) := by
          field_simp [hr₀.1.ne', hA_pos.ne']
        have he2 : -(p - 1) / (p * (r₀ / A)) ^ (p / (p - 1)) =
            -(p - 1) * (A / (p * r₀)) ^ (p / (p - 1)) := by
          rw [show p * (r₀ / A) = (A / (p * r₀))⁻¹ by field_simp [hp0.ne', hr₀.1.ne', hA_pos.ne'],
            Real.inv_rpow (div_nonneg hA_pos.le (mul_pos hp0 hr₀.1).le), div_inv_eq_mul]
        rw [radialGamma_def, radialGammaMin_def, he1, he2] at hgam; linarith
  intro r hr; by_contra! hlt
  have hcont_g : ContinuousAt (fun t : ℝ ↦ f t - -(p - 1) * (A / (p * t)) ^ (p / (p - 1))) r :=
    (hf.continuousAt (isOpen_Ioo.mem_nhds hr)).sub (continuousAt_const.mul ((continuousAt_const.div
      (continuousAt_const.mul continuousAt_id) (mul_pos hp0 hr.1).ne').rpow_const
      (Or.inr (div_nonneg hp0.le hp1.le))))
  obtain ⟨δ, _, hball⟩ := Metric.eventually_nhds_iff.mp
    ((hcont_g.tendsto.eventually (Iio_mem_nhds (sub_neg.mpr hlt))).and (isOpen_Ioo.mem_nhds hr))
  have hab : max (r / 2) (r - δ / 2) < min ((r + R) / 2) (r + δ / 2) := max_lt_iff.mpr
    ⟨lt_min_iff.mpr ⟨by linarith [hr.1, hr.2], by linarith [hr.1]⟩,
      lt_min_iff.mpr ⟨by linarith [hr.2], by linarith⟩⟩
  obtain ⟨r₀, hr₀_ab, Φ, hΦ, hΦ_eq, hΦ_ev⟩ := exists_local_max_test_of_usc hW_usc
    (lt_max_of_lt_left (half_pos hr.1)) hab (min_lt_of_left_lt (by linarith [hr.2]))
  have ⟨_, hr₀_Ioo⟩ := hball (show dist r₀ r < δ by
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [le_max_right (r / 2) (r - δ / 2), hr₀_ab.1],
      by linarith [min_le_right ((r + R) / 2) (r + δ / 2), hr₀_ab.2]⟩)
  linarith [hpoint r₀ hr₀_Ioo Φ hΦ hΦ_eq hΦ_ev]
/-- **Proposition 3.1**: If $i < N$ (`i.1 + 1 < N`), $p > 1$, $R > 0$,
$f \in C((0, R))$, and $u \in \mathrm{USC}(B_R \setminus \{0\})$ is a viscosity subsolution of
$-\lambda_i(D^2 u) + |Du|^p = f(|x|)$ in $B_R \setminus \{0\}$, then
$-(p - 1)/(p r)^{p/(p-1)} \le f(r)$ for all $r \in (0, R)$. -/
theorem necessary_cond_radial_subsolution (hN : 0 < N) {i : Fin N} (hi : i.1 + 1 < N)
    {p R : ℝ} (hp : 1 < p) (hR : 0 < R) {f : ℝ → ℝ} (hf : ContinuousOn f (Ioo 0 R))
    {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu_usc : UpperSemicontinuousOn u (ball 0 R \ {0}))
    (hu_sub : Viscosity.IsSubsolutionOn (ball 0 R \ {0})
      (eigOp i p 0 (fun x ↦ f ‖x‖)) u) :
    ∀ r ∈ Ioo 0 R, radialGammaMin p r ≤ f r := by
  classical
  let a : Fin N → ℝ := fun j ↦ if j = i then 1 else 0
  have hmem : i ∈ Finset.univ.filter (fun j : Fin N ↦ j.1 + 1 < N) := by simp [hi]
  have hsum_eq : ∀ X, (∑ j : Fin N with j.1 + 1 < N, a j * eigVal j X) = eigVal i X := fun X ↦ by
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [a, hji]) (fun h ↦ (h hmem).elim)]; simp [a]
  have hsum_a : (∑ j : Fin N with j.1 + 1 < N, a j) = 1 := by
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [a, hji]) (fun h ↦ (h hmem).elim)]; simp [a]
  have hres := necessary_cond_weightedSubTop_subsolution hN
    (fun j _ ↦ by change (if j = i then (1 : ℝ) else 0) ≥ 0; split_ifs <;> norm_num)
    hp hR hf hu_usc (hu_sub.congr (fun _ _ _ _ X ↦ by
      simp only [eigOp_apply, weightedSubTopOp_apply, zero_mul, add_zero]
      rw [show (∑ j with j.1 + 1 < N, (if j = i then (1 : ℝ) else 0) * eigVal j X) =
        eigVal i X from hsum_eq X]) fun _ _ ↦ rfl)
  intro r hr; have hle := hres r hr
  rwa [hsum_a, one_div, Real.inv_rpow (mul_pos (by linarith) hr.1).le,
    show -(p - 1) * ((p * r) ^ (p / (p - 1)))⁻¹ = radialGammaMin p r by
      rw [radialGammaMin_def, ← div_eq_mul_inv]] at hle
private lemma threshold_lt_const {p C r : ℝ} (hp : 1 < p) (hC : 0 < C) (hr : 0 < r) :
    (r < (1 / p) * ((p - 1) / C) ^ ((p - 1) / p) → radialGammaMin p r < -C) ∧
    ((1 / p) * ((p - 1) / C) ^ ((p - 1) / p) < r → -C < radialGammaMin p r) := by
  have hp0 : 0 < p := zero_lt_one.trans hp; have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hexp : (p - 1) / p * (p / (p - 1)) = 1 := by field_simp [hp0.ne', hp1.ne']
  constructor <;> intro hcmp <;> rw [radialGammaMin_def, neg_div]
  · have hpr : p * r < ((p - 1) / C) ^ ((p - 1) / p) := by
      have h1 := mul_lt_mul_of_pos_left hcmp hp0; rwa [← mul_assoc, mul_one_div_cancel hp0.ne',
        one_mul] at h1
    have hpow := Real.rpow_lt_rpow (mul_pos hp0 hr).le hpr (by positivity : 0 < p / (p - 1))
    rw [← Real.rpow_mul (by positivity), hexp, Real.rpow_one] at hpow
    have hdiv : C < (p - 1) / (p * r) ^ (p / (p - 1)) := (lt_div_iff₀
      (Real.rpow_pos_of_pos (mul_pos hp0 hr) _)).mpr (by linarith [(lt_div_iff₀ hC).mp hpow])
    linarith
  · have hpr : ((p - 1) / C) ^ ((p - 1) / p) < p * r := by
      have h1 := mul_lt_mul_of_pos_left hcmp hp0; rwa [← mul_assoc, mul_one_div_cancel hp0.ne',
        one_mul] at h1
    have hpow := Real.rpow_lt_rpow (by positivity) hpr (by positivity : 0 < p / (p - 1))
    rw [← Real.rpow_mul (by positivity), hexp, Real.rpow_one] at hpow
    have hdiv : (p - 1) / (p * r) ^ (p / (p - 1)) < C := (div_lt_iff₀
      (Real.rpow_pos_of_pos (mul_pos hp0 hr) _)).mpr (by linarith [(div_lt_iff₀ hC).mp hpow])
    linarith
/-- **Remark 3.2**: For constant negative right-hand side `f ≡ -C` ($C > 0$), no USC viscosity
subsolution of $-\lambda_i(D^2 u) + |Du|^p = -C$ exists in $B_R \setminus \{0\}$ whenever
$i < N$ and $R > \frac{1}{p}\left(\frac{p-1}{C}\right)^{\frac{p-1}{p}}$. -/
theorem no_subsolution_const_neg_of_gt_threshold (hN : 0 < N) {i : Fin N} (hi : i.1 + 1 < N)
    {p C R : ℝ} (hp : 1 < p) (hC : 0 < C)
    (hR : (1 / p) * ((p - 1) / C) ^ ((p - 1) / p) < R) :
    ¬ ∃ u : EuclideanSpace ℝ (Fin N) → ℝ,
        UpperSemicontinuousOn u (ball 0 R \ {0}) ∧
        Viscosity.IsSubsolutionOn (ball 0 R \ {0}) (eigOp i p 0 (fun _ ↦ -C)) u := by
  rintro ⟨u, hu_usc, hu_sub⟩
  have hcond := necessary_cond_radial_subsolution hN hi hp (lt_trans (by positivity) hR)
    continuousOn_const hu_usc hu_sub
  set r₀ := ((1 / p) * ((p - 1) / C) ^ ((p - 1) / p) + R) / 2
  have hr₀_gt : (1 / p) * ((p - 1) / C) ^ ((p - 1) / p) < r₀ := by dsimp [r₀]; linarith
  have hr₀_pos : 0 < r₀ := lt_trans (by positivity) hr₀_gt
  linarith [hcond r₀ ⟨hr₀_pos, by dsimp [r₀]; linarith⟩,
    (threshold_lt_const hp hC hr₀_pos).2 hr₀_gt]
end NecessaryConditions

/-! ### Section 3: Proposition 3.4 and Remarks 3.5–3.6 (Sub-Top $C^2$ Radial Existence) -/
section SubTopExistence
variable {N : ℕ}
private def absRpowDeriv (p z : ℝ) : ℝ :=
  if 0 ≤ z then p * z ^ (p - 1) else -(p * (-z) ^ (p - 1))
private lemma hasDerivAt_abs_rpow {p : ℝ} (hp : 1 < p) (z : ℝ) :
    HasDerivAt (fun t : ℝ ↦ |t| ^ p) (absRpowDeriv p z) z := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp; rcases lt_trichotomy z 0 with hz | rfl | hz
  · exact ((Real.hasDerivAt_rpow_const (p := p) (x := -z) (Or.inr hp.le)).comp z
      (hasDerivAt_neg z) |>.congr_of_eventuallyEq (eventually_of_mem (Iio_mem_nhds hz) fun _ ht ↦
        by simp [abs_of_neg ht])).congr_deriv (by simp [absRpowDeriv, not_le.mpr hz])
  · simp only [absRpowDeriv, le_refl, ↓reduceIte, Real.zero_rpow hp1.ne', mul_zero]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    refine squeeze_zero_norm' ?_ (by simpa [Real.zero_rpow hp1.ne'] using
      ((continuous_abs.rpow_const fun _ ↦ Or.inr hp1.le).continuousAt
        (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0); have htn := abs_pos.mpr ht
    rw [Real.norm_eq_abs, smul_eq_mul, zero_add, abs_zero, Real.zero_rpow (by linarith : p ≠ 0),
      sub_zero, abs_mul, abs_inv, abs_of_nonneg (Real.rpow_nonneg htn.le p), ← Real.rpow_neg_one,
      ← Real.rpow_add htn, neg_add_eq_sub]
  · exact ((Real.hasDerivAt_rpow_const (p := p) (x := z) (Or.inr hp.le)).congr_of_eventuallyEq
      (eventually_of_mem (Ioi_mem_nhds hz) fun _ ht ↦ by simp [abs_of_pos ht])).congr_deriv
      (by simp [absRpowDeriv, hz.le])
private lemma continuous_absRpowDeriv {p : ℝ} (hp : 1 < p) : Continuous (absRpowDeriv p) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp; refine continuous_iff_continuousAt.mpr fun z ↦ ?_
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · exact ((continuous_const (y := p).mul
      (continuous_neg.rpow_const fun _ ↦ Or.inr hp1.le)).neg.continuousAt).congr
      (eventually_of_mem (Iio_mem_nhds hz) fun _ ht ↦ by simp [absRpowDeriv, not_le.mpr ht])
  · rw [Metric.continuousAt_iff]; intro ε hε
    obtain ⟨δ, hδ, hb⟩ := Metric.continuousAt_iff.mp ((continuous_const (y := p).mul
      (continuous_abs.rpow_const fun _ ↦ Or.inr hp1.le)).continuousAt (x := (0 : ℝ))) ε hε
    refine ⟨δ, hδ, fun t ht ↦ ?_⟩; have h1 : |p * |t| ^ (p - 1)| < ε := by
      simpa [Real.dist_eq, Real.zero_rpow hp1.ne'] using hb ht
    rw [Real.dist_eq, show absRpowDeriv p 0 = 0 by simp [absRpowDeriv, Real.zero_rpow hp1.ne'],
      sub_zero]
    by_cases htn : 0 ≤ t
    · simpa [absRpowDeriv, htn, abs_of_nonneg htn] using h1
    · simpa [absRpowDeriv, htn, abs_of_neg (lt_of_not_ge htn)] using h1
  · exact ((continuous_const (y := p).mul
      (continuous_id.rpow_const fun _ ↦ Or.inr hp1.le)).continuousAt).congr
      (eventually_of_mem (Ioi_mem_nhds hz) fun _ ht ↦ by simp [absRpowDeriv, ht.le])
private lemma absRpowDeriv_lt_inv {p r z : ℝ} (hp : 1 < p) (hr : 0 < r)
    (hz : z < radialGammaArgmin p r) : absRpowDeriv p z < 1 / r := by
  have hp0 : 0 < p := zero_lt_one.trans hp; have hp1 : 0 < p - 1 := sub_pos.mpr hp
  by_cases hzn : 0 ≤ z
  · simp only [absRpowDeriv, hzn, ↓reduceIte]; have hpow := Real.rpow_lt_rpow hzn hz hp1
    rw [radialGammaArgmin_def, ← Real.rpow_mul (by positivity), one_div_mul_cancel hp1.ne',
      Real.rpow_one] at hpow
    have hmul := mul_lt_mul_of_pos_left hpow hp0
    have heq : p * (1 / (p * r)) = 1 / r := by field_simp [hp0.ne', hr.ne']
    linarith
  · simp only [absRpowDeriv, hzn, ↓reduceIte]
    linarith [mul_nonneg hp0.le (Real.rpow_nonneg (by linarith : 0 ≤ -z) (p - 1)),
      one_div_pos.mpr hr]
private lemma hasDerivAt_radialGamma {p r : ℝ} (hp : 1 < p) (z : ℝ) :
    HasDerivAt (radialGamma p r) (-(1 / r) + absRpowDeriv p z) z := by
  rw [show radialGamma p r = fun t ↦ -t / r + |t| ^ p from funext fun t ↦ radialGamma_def p r t]
  exact (by simpa [neg_div, one_div] using (hasDerivAt_id z).neg.div_const r :
    HasDerivAt (fun t : ℝ ↦ -t / r) (-(1 / r)) z).add (hasDerivAt_abs_rpow hp z)
private lemma strictAntiOn_radialGamma {p r : ℝ} (hp : 1 < p) (hr : 0 < r) :
    StrictAntiOn (radialGamma p r) (Iic (radialGammaArgmin p r)) :=
  strictAntiOn_of_deriv_neg (convex_Iic _) (fun z _ ↦
    (hasDerivAt_radialGamma hp z).continuousAt.continuousWithinAt) fun z hz ↦ by
    rw [interior_Iic] at hz; rw [(hasDerivAt_radialGamma hp z).deriv]
    linarith [absRpowDeriv_lt_inv hp hr hz]
private lemma continuousAt_radialGammaMin {p r : ℝ} (hp : 1 < p) (hr : 0 < r) :
    ContinuousAt (radialGammaMin p) r := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  rw [show radialGammaMin p = fun t ↦ -(p - 1) / (p * t) ^ (p / (p - 1)) from
    funext fun t ↦ radialGammaMin_def p t]
  exact continuousAt_const.div ((continuousAt_const.mul continuousAt_id).rpow_const
    (Or.inl (mul_pos hp0 hr).ne')) (Real.rpow_pos_of_pos (mul_pos hp0 hr) _).ne'
private lemma existsUnique_radialSlope {p r y : ℝ} (hp : 1 < p) (hr : 0 < r)
    (hy : radialGammaMin p r ≤ y) :
    ∃! z : ℝ, z ≤ radialGammaArgmin p r ∧ radialGamma p r z = y := by
  set a := min (-r * y) (radialGammaArgmin p r)
  have hga : y ≤ radialGamma p r a := by
    have hneg : y ≤ -a / r :=
      (le_div_iff₀ hr).mpr (by linarith [min_le_left (-r * y) (radialGammaArgmin p r)])
    rw [radialGamma_def]; linarith [Real.rpow_nonneg (abs_nonneg a) p]
  obtain ⟨z, hz, hgz⟩ := intermediate_value_Icc' (min_le_right _ _)
    (fun t _ ↦ (hasDerivAt_radialGamma hp t).continuousAt.continuousWithinAt)
    ⟨by rwa [radialGamma_argmin hp hr], hga⟩
  exact ⟨z, ⟨hz.2, hgz⟩, fun _ ⟨hz', hgz'⟩ ↦
    (strictAntiOn_radialGamma hp hr).injOn hz' hz.2 (hgz'.trans hgz.symm)⟩
private def radialSlope (p : ℝ) (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  if h : 1 < p ∧ 0 < r ∧ radialGammaMin p r ≤ f r then
    Classical.choose (existsUnique_radialSlope h.1 h.2.1 h.2.2) else 0
private lemma radialSlope_spec {p r : ℝ} {f : ℝ → ℝ} (hp : 1 < p) (hr : 0 < r)
    (hmin : radialGammaMin p r ≤ f r) :
    radialSlope p f r ≤ radialGammaArgmin p r ∧ radialGamma p r (radialSlope p f r) = f r := by
  have h : 1 < p ∧ 0 < r ∧ radialGammaMin p r ≤ f r := ⟨hp, hr, hmin⟩
  simpa [radialSlope, h] using (Classical.choose_spec (existsUnique_radialSlope hp hr hmin)).1
private lemma radialSlope_lt_argmin {p r : ℝ} {f : ℝ → ℝ} (hp : 1 < p) (hr : 0 < r)
    (hmin : radialGammaMin p r < f r) : radialSlope p f r < radialGammaArgmin p r := by
  have ⟨hle, heq⟩ := radialSlope_spec hp hr hmin.le
  exact lt_of_le_of_ne hle fun h ↦ by rw [h, radialGamma_argmin hp hr] at heq; linarith
private lemma neg_mul_le_radialSlope {p r : ℝ} {f : ℝ → ℝ} (hp : 1 < p) (hr : 0 < r)
    (hmin : radialGammaMin p r ≤ f r) : -(r * f r) ≤ radialSlope p f r := by
  have heq := (radialSlope_spec hp hr hmin).2; rw [radialGamma_def] at heq
  have hdiv : -(radialSlope p f r) / r ≤ f r := by
    linarith [Real.rpow_nonneg (abs_nonneg (radialSlope p f r)) p]
  linarith [(div_le_iff₀ hr).mp hdiv]
private lemma continuousWithinAt_radialSlope {p : ℝ} {f : ℝ → ℝ} {S : Set ℝ} {r₀ : ℝ}
    (hp : 1 < p) (hr₀ : 0 < r₀) (hf_cont : ContinuousWithinAt f S r₀)
    (hS : ∀ r ∈ S, 0 < r ∧ radialGammaMin p r ≤ f r) (hr₀S : r₀ ∈ S) :
    ContinuousWithinAt (radialSlope p f) S r₀ := by
  set s₀ := radialSlope p f r₀; have ⟨hs₀_le, hs₀_eq⟩ := radialSlope_spec hp hr₀ (hS r₀ hr₀S).2
  have hanti := strictAntiOn_radialGamma hp hr₀
  have hcont_arg : ContinuousAt (radialGammaArgmin p) r₀ := by
    rw [show radialGammaArgmin p = fun r ↦ (1 / (p * r)) ^ (1 / (p - 1)) from
      funext fun r ↦ radialGammaArgmin_def p r]
    exact (continuousAt_const.div (continuousAt_const.mul continuousAt_id)
      (mul_pos (by linarith) hr₀).ne').rpow_const (Or.inr (div_nonneg zero_le_one (by linarith)))
  have hcont_gam : ∀ z : ℝ, ContinuousAt (fun r : ℝ ↦ radialGamma p r z) r₀ := fun z ↦ by
    rw [show (fun r ↦ radialGamma p r z) = fun r ↦ -z / r + |z| ^ p from
      funext fun r ↦ radialGamma_def p r z]
    exact (continuousAt_const.div continuousAt_id hr₀.ne').add continuousAt_const
  rw [ContinuousWithinAt, Metric.tendsto_nhds]; intro ε hε
  have h_upper : ∀ᶠ r in 𝓝[S] r₀, radialSlope p f r < s₀ + ε := by
    by_cases htop : s₀ + ε / 2 < radialGammaArgmin p r₀
    · have h1 : ∀ᶠ r in 𝓝[S] r₀, radialGamma p r (s₀ + ε / 2) < f r :=
        (((hcont_gam _).continuousWithinAt.sub hf_cont).tendsto.eventually
          (Iio_mem_nhds (sub_neg.mpr (hs₀_eq ▸ hanti hs₀_le htop.le (by linarith))))).mono
          fun _ hr ↦ sub_neg.mp hr
      have h2 : ∀ᶠ r in 𝓝[S] r₀, s₀ + ε / 2 < radialGammaArgmin p r :=
        (hcont_arg.tendsto.mono_left nhdsWithin_le_nhds).eventually (Ioi_mem_nhds htop)
      filter_upwards [self_mem_nhdsWithin, h1, h2] with r hrS hlt1 hlt2
      have ⟨hs_le, _⟩ := radialSlope_spec hp (hS r hrS).1 (hS r hrS).2; by_contra! hge
      linarith [(strictAntiOn_radialGamma hp (hS r hrS).1).antitoneOn hlt2.le hs_le (by linarith)]
    · push Not at htop; filter_upwards [self_mem_nhdsWithin, (hcont_arg.tendsto.mono_left
        nhdsWithin_le_nhds).eventually (Iio_mem_nhds (by linarith :
          radialGammaArgmin p r₀ < s₀ + ε))] with r hrS h
      exact (radialSlope_spec hp (hS r hrS).1 (hS r hrS).2).1.trans_lt h
  have h_lower : ∀ᶠ r in 𝓝[S] r₀, s₀ - ε < radialSlope p f r := by
    have hgam_lo : f r₀ < radialGamma p r₀ (s₀ - ε / 2) := by
      rw [← hs₀_eq]
      exact hanti (by change radialSlope p f r₀ - ε / 2 ≤ _; linarith) hs₀_le
        (by change radialSlope p f r₀ - ε / 2 < radialSlope p f r₀; linarith)
    have h1 : ∀ᶠ r in 𝓝[S] r₀, f r < radialGamma p r (s₀ - ε / 2) :=
      ((hf_cont.sub (hcont_gam _).continuousWithinAt).tendsto.eventually
        (Iio_mem_nhds (sub_neg.mpr hgam_lo))).mono fun _ hr ↦ sub_neg.mp hr
    have h2 : ∀ᶠ r in 𝓝[S] r₀, s₀ - ε / 2 < radialGammaArgmin p r :=
      (hcont_arg.tendsto.mono_left nhdsWithin_le_nhds).eventually
        (Ioi_mem_nhds (by change radialSlope p f r₀ - ε / 2 < _; linarith))
    filter_upwards [self_mem_nhdsWithin, h1, h2] with r hrS hlt1 hlt2
    have ⟨hs_le, _⟩ := radialSlope_spec hp (hS r hrS).1 (hS r hrS).2; by_contra! hle
    linarith [(strictAntiOn_radialGamma hp (hS r hrS).1).antitoneOn hs_le hlt2.le (by linarith)]
  filter_upwards [h_upper, h_lower] with r hu hl; rw [Real.dist_eq, abs_lt]; exact ⟨by linarith,
    by linarith⟩
private lemma hasDerivWithinAt_radialSlope {p : ℝ} {f : ℝ → ℝ} {S : Set ℝ} {r₀ f' : ℝ}
    (hp : 1 < p) (hr₀ : 0 < r₀) (hf' : HasDerivWithinAt f f' S r₀)
    (hS : ∀ r ∈ S, 0 < r ∧ radialGammaMin p r ≤ f r) (hr₀S : r₀ ∈ S)
    (hstrict : radialGammaMin p r₀ < f r₀) :
    HasDerivWithinAt (radialSlope p f)
      ((radialSlope p f r₀ / r₀ - r₀ * f') / (1 - r₀ * absRpowDeriv p (radialSlope p f r₀)))
      S r₀ := by
  set s := radialSlope p f; set s₀ := s r₀; have hs₀_lt := radialSlope_lt_argmin hp hr₀ hstrict
  have hs₀_eq : -s₀ / r₀ + |s₀| ^ p = f r₀ := by
    simpa [radialGamma_def] using (radialSlope_spec hp hr₀ hstrict.le).2
  have hden_pos : 0 < 1 - r₀ * absRpowDeriv p s₀ := by
    have := mul_lt_mul_of_pos_left (absRpowDeriv_lt_inv hp hr₀ hs₀_lt) hr₀
    rw [mul_one_div_cancel hr₀.ne'] at this; linarith
  have hs_cont := continuousWithinAt_radialSlope hp hr₀ hf'.continuousWithinAt hS hr₀S
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hdiv : Tendsto (fun r ↦ s r / (r * r₀)) (𝓝[S \ {r₀}] r₀) (𝓝 (s₀ / (r₀ * r₀))) :=
    (hs_cont.tendsto.mono_left (nhdsWithin_mono r₀ sdiff_subset)).div
      (((continuousAt_id.mul continuousAt_const).tendsto).mono_left nhdsWithin_le_nhds)
      (mul_pos hr₀ hr₀).ne'
  have hA_lim : Tendsto (fun r ↦ (f r - f r₀) / (r - r₀) - s r / (r * r₀)) (𝓝[S \ {r₀}] r₀)
      (𝓝 (f' - s₀ / r₀ ^ 2)) :=
    ((hasDerivWithinAt_iff_tendsto_slope.mp hf').congr fun _ ↦ by rw [slope_def_field]).sub
      (by simpa [sq] using hdiv)
  let Q : ℝ → ℝ := fun r ↦ if s r = s₀ then absRpowDeriv p s₀ else
    (|s r| ^ p - |s₀| ^ p) / (s r - s₀)
  have hQ_lim : Tendsto Q (𝓝[S \ {r₀}] r₀) (𝓝 (absRpowDeriv p s₀)) := by
    rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
    obtain ⟨δ₁, hδ₁, hDb⟩ := Metric.tendsto_nhdsWithin_nhds.mp
      (hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_abs_rpow hp s₀)) ε hε
    obtain ⟨δ₂, hδ₂, hsb⟩ := Metric.tendsto_nhdsWithin_nhds.mp
      (hs_cont.tendsto.mono_left (nhdsWithin_mono r₀ (sdiff_subset (t := {r₀})))) δ₁ hδ₁
    refine ⟨δ₂, hδ₂, fun r hrS hdist ↦ ?_⟩; by_cases hseq : s r = s₀
    · simp [Q, hseq, hε]
    · simpa [Q, hseq, slope_def_field] using hDb (mem_compl_singleton_iff.mpr hseq) (hsb hrS hdist)
  have hB_lim := hQ_lim.sub (tendsto_const_nhds (x := 1 / r₀))
  have hB_ne : absRpowDeriv p s₀ - 1 / r₀ ≠ 0 := by linarith [absRpowDeriv_lt_inv hp hr₀ hs₀_lt]
  have hquot_lim : Tendsto (fun r ↦ ((f r - f r₀) / (r - r₀) - s r / (r * r₀)) / (Q r - 1 / r₀))
      (𝓝[S \ {r₀}] r₀) (𝓝 ((s₀ / r₀ - r₀ * f') / (1 - r₀ * absRpowDeriv p s₀))) := by
    have htarget : (f' - s₀ / r₀ ^ 2) / (absRpowDeriv p s₀ - 1 / r₀) =
        (s₀ / r₀ - r₀ * f') / (1 - r₀ * absRpowDeriv p s₀) := by
      rw [show absRpowDeriv p s₀ - 1 / r₀ = -(1 - r₀ * absRpowDeriv p s₀) / r₀ by
        field_simp [hr₀.ne']; ring]; field_simp [hr₀.ne', hden_pos.ne']; ring
    rw [← htarget]; exact hA_lim.div hB_lim hB_ne
  refine hquot_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hB_lim.eventually (isOpen_ne.mem_nhds hB_ne)] with
    r ⟨hrS, hr_ne⟩ hBr
  have ⟨hr_pos, hr_min⟩ := hS r hrS
  have hs_eq : -s r / r + |s r| ^ p = f r := by
    simpa [radialGamma_def] using (radialSlope_spec hp hr_pos hr_min).2
  have hQ_mul : |s r| ^ p - |s₀| ^ p = Q r * (s r - s₀) := by
    by_cases hseq : s r = s₀
    · simp [Q, hseq]
    · simp only [Q, hseq, ↓reduceIte]; exact (div_mul_cancel₀ _ (sub_ne_zero.mpr hseq)).symm
  have halg : (Q r - 1 / r₀) * (s r - s₀) = (f r - f r₀) - s r * (r - r₀) / (r * r₀) := by
    rw [← hs_eq, ← hs₀_eq, sub_mul, ← hQ_mul]; field_simp [hr_pos.ne', hr₀.ne']; ring
  rw [slope_def_field, div_eq_iff hBr]
  calc (f r - f r₀) / (r - r₀) - s r / (r * r₀)
      = ((f r - f r₀) - s r * (r - r₀) / (r * r₀)) / (r - r₀) := by
        field_simp [sub_ne_zero.mpr hr_ne, hr_pos.ne', hr₀.ne']
    _ = ((Q r - 1 / r₀) * (s r - s₀)) / (r - r₀) := by rw [halg]
    _ = (s r - s₀) / (r - r₀) * (Q r - 1 / r₀) := by ring
private lemma tendsto_radialSlope_zero {p R : ℝ} {f : ℝ → ℝ} (hp : 1 < p) (hR : 0 < R)
    (hf_cont : ContinuousOn f (Icc 0 R)) (hmin : ∀ r ∈ Ioo 0 R, radialGammaMin p r ≤ f r) :
    Tendsto (radialSlope p f) (𝓝[>] 0) (𝓝 0) := by
  have hp0 : 0 < p := zero_lt_one.trans hp; have hp1 : 0 < p - 1 := sub_pos.mpr hp
  obtain ⟨r_min, _, hmin_f⟩ := isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.mpr hR.le⟩ hf_cont
  set m₀ := f r_min
  have h_upper : ∀ᶠ r in 𝓝[>] (0 : ℝ), radialSlope p f r < √r := by
    have hpow_at : ContinuousAt (fun r : ℝ ↦ p * r ^ ((p + 1) / 2)) 0 :=
      continuousAt_const.mul (continuousAt_id.rpow_const (Or.inr (by linarith)))
    have hpow_lim : Tendsto (fun r : ℝ ↦ p * r ^ ((p + 1) / 2)) (𝓝[>] 0) (𝓝 0) := by
      simpa [Real.zero_rpow (by linarith : (p + 1) / 2 ≠ 0)] using
        hpow_at.tendsto.mono_left nhdsWithin_le_nhds
    have hsqrt_lt : ∀ᶠ r in 𝓝[>] (0 : ℝ), √r < radialGammaArgmin p r := by
      filter_upwards [self_mem_nhdsWithin, hpow_lim.eventually (Iio_mem_nhds zero_lt_one)] with
        r (hr : 0 < r) hlt
      rw [radialGammaArgmin_def]
      have h1 : (√r) ^ (p - 1) < 1 / (p * r) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hr.le, lt_div_iff₀ (mul_pos hp0 hr)]
        calc r ^ (1 / 2 * (p - 1)) * (p * r)
            = p * (r ^ (1 / 2 * (p - 1)) * r ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
          _ = p * r ^ ((p + 1) / 2) := by rw [← Real.rpow_add hr]; congr 2; ring
          _ < 1 := hlt
      have h2 := Real.rpow_lt_rpow (Real.rpow_nonneg (Real.sqrt_nonneg r) _) h1
        (by positivity : 0 < 1 / (p - 1))
      rwa [← Real.rpow_mul (Real.sqrt_nonneg r), mul_one_div_cancel hp1.ne', Real.rpow_one] at h2
    have hgam_lt : ∀ᶠ r in 𝓝[>] (0 : ℝ), radialGamma p r (√r) < m₀ := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds
        (lt_min zero_lt_one (by positivity) : 0 < min 1 (1 / (|m₀| + 2) ^ 2)))] with
        r (hr : 0 < r) hrδ
      have hsq : √r < 1 / (|m₀| + 2) := by
        have := Real.sqrt_lt_sqrt hr.le (lt_of_lt_of_le hrδ (min_le_right _ _))
        rwa [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq (by positivity)] at this
      have hinv : |m₀| + 2 < 1 / √r := by
        rw [lt_div_iff₀ (Real.sqrt_pos.mpr hr)]
        linarith [(lt_div_iff₀ (by positivity : 0 < |m₀| + 2)).mp hsq]
      have hpow : |√r| ^ p ≤ 1 := by
        rw [abs_of_nonneg (Real.sqrt_nonneg r)]
        exact Real.rpow_le_one (Real.sqrt_nonneg r)
          (Real.sqrt_le_one.mpr (lt_of_lt_of_le hrδ (min_le_left _ _)).le) hp0.le
      have hdiv : -(√r) / r = -(1 / √r) := by
        rw [neg_div, neg_inj, div_eq_div_iff hr.ne' (Real.sqrt_pos.mpr hr).ne', one_mul,
          Real.mul_self_sqrt hr.le]
      rw [radialGamma_def, hdiv]; linarith [neg_abs_le m₀]
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hR),
      hsqrt_lt, hgam_lt] with r (hr : 0 < r) (hrR : r < R) h1 h2
    have ⟨hs_le, _⟩ := radialSlope_spec hp hr (hmin r ⟨hr, hrR⟩)
    have hfm : m₀ ≤ f r := hmin_f ⟨hr.le, hrR.le⟩
    by_contra! hge; linarith [(strictAntiOn_radialGamma hp hr).antitoneOn h1.le hs_le hge]
  have h_lower : ∀ᶠ r in 𝓝[>] (0 : ℝ), -(r * f r) ≤ radialSlope p f r := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hR)] with r hr hrR
    exact neg_mul_le_radialSlope hp hr (hmin r ⟨hr, hrR⟩)
  have hf0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := ((hf_cont 0 (left_mem_Icc.mpr
    hR.le)).mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr ⟨Iio R, isOpen_Iio, hR,
      fun _ ⟨h1, h2⟩ ↦ ⟨h2.le, h1.le⟩⟩)).tendsto
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using ((tendsto_id.mono_left nhdsWithin_le_nhds).mul hf0).neg)
    (by simpa using ((Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      nhdsWithin_le_nhds)) h_lower (h_upper.mono fun _ h ↦ h.le)
private lemma radialProfile_subtop_open {p R : ℝ} {f : ℝ → ℝ} (hp : 1 < p) (hR : 0 < R)
    (hf : ContDiffOn ℝ 1 f (Icc 0 R))
    (hmin : ∀ r ∈ Ioo 0 R, radialGammaMin p r < f r) (hminR : radialGammaMin p R ≤ f R) :
    let s : ℝ → ℝ := radialSlope p f
    let U : ℝ → ℝ := fun r ↦ ∫ t in (0 : ℝ)..r, s t
    ContinuousOn s (Icc 0 R) ∧ ContDiffOn ℝ 1 s (Ico 0 R) ∧ s 0 = 0 ∧
    HasDerivWithinAt s (-f 0) (Ici 0) 0 ∧
    (∀ r ∈ Ioo 0 R, HasDerivAt s
      ((s r / r - r * derivWithin f (Icc 0 R) r) / (1 - r * absRpowDeriv p (s r))) r ∧
      0 < 1 - r * absRpowDeriv p (s r) ∧ radialGamma p r (s r) = f r) ∧
    ContDiffOn ℝ 1 U (Icc 0 R) ∧ (∀ r ∈ Icc 0 R, HasDerivWithinAt U (s r) (Icc 0 R) r) := by
  intro s U; have hp0 : 0 < p := zero_lt_one.trans hp
  have hs_cont_Ioc : ContinuousOn s (Ioc 0 R) := fun r hr ↦ continuousWithinAt_radialSlope hp hr.1
    ((hf.continuousOn r ⟨hr.1.le, hr.2⟩).mono Ioc_subset_Icc_self) (fun t ht ↦ ⟨ht.1,
      (eq_or_lt_of_le ht.2).elim (· ▸ hminR) fun h ↦ (hmin t ⟨ht.1, h⟩).le⟩) hr
  have hs0_lim := tendsto_radialSlope_zero hp hR hf.continuousOn fun r hr ↦ (hmin r hr).le
  have hnhds : Icc 0 R ∈ 𝓝[>] (0 : ℝ) := mem_nhdsWithin.mpr ⟨Iio R, isOpen_Iio, hR,
    fun _ ⟨h1, h2⟩ ↦ ⟨h2.le, h1.le⟩⟩
  have hf0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := ((hf.continuousOn 0 (left_mem_Icc.mpr
    hR.le)).mono_of_mem_nhdsWithin hnhds).tendsto
  have hratio : Tendsto (fun r ↦ s r / r) (𝓝[>] 0) (𝓝 (-f 0)) := by
    have hpow : Tendsto (fun r ↦ |s r| ^ p) (𝓝[>] 0) (𝓝 0) :=
      (((continuous_abs.rpow_const fun _ ↦ Or.inr hp0.le).continuousAt (x := 0)).tendsto.comp
        hs0_lim).trans_eq (by simp [Real.zero_rpow hp0.ne'])
    refine (by simpa using hf0.neg.add hpow :
      Tendsto (fun r ↦ -f r + |s r| ^ p) (𝓝[>] 0) (𝓝 (-f 0))).congr' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hR)] with r hr hrR
    have heq := (radialSlope_spec hp hr (hmin r ⟨hr, hrR⟩).le).2
    rw [radialGamma_def, neg_div] at heq; linarith
  have hs_d0 : HasDerivWithinAt s (-f 0) (Ici 0) 0 := by
    rw [hasDerivWithinAt_iff_tendsto_slope,
      show Ici (0 : ℝ) \ {0} = Ioi 0 by ext x; simp [lt_iff_le_and_ne, ne_comm]]
    exact hratio.congr' (eventually_nhdsWithin_of_forall fun r _ ↦ by
      simp [s, slope_def_field, radialSlope])
  have hf'_cont : ContinuousOn (derivWithin f (Icc 0 R)) (Icc 0 R) :=
    (hf.derivWithin (uniqueDiffOn_Icc hR) (m := 0) (by norm_num)).continuousOn
  have hs'_lim0 : Tendsto (fun r ↦ (s r / r - r * derivWithin f (Icc 0 R) r) /
      (1 - r * absRpowDeriv p (s r))) (𝓝[>] 0) (𝓝 (-f 0)) := by
    have hf'_lim := ((hf'_cont 0 (left_mem_Icc.mpr hR.le)).mono_of_mem_nhdsWithin hnhds).tendsto
    have habs : Tendsto (fun r ↦ absRpowDeriv p (s r)) (𝓝[>] 0) (𝓝 0) :=
      (((continuous_absRpowDeriv hp).continuousAt (x := 0)).tendsto.comp hs0_lim).trans_eq
        (by simp [absRpowDeriv, Real.zero_rpow (by linarith : p - 1 ≠ 0)])
    exact ((by simpa using hratio.sub ((tendsto_id.mono_left nhdsWithin_le_nhds).mul hf'_lim) :
      Tendsto (fun r ↦ s r / r - r * derivWithin f (Icc 0 R) r) (𝓝[>] 0) (𝓝 (-f 0))).div
      (by simpa using tendsto_const_nhds.sub ((tendsto_id.mono_left nhdsWithin_le_nhds).mul habs) :
        Tendsto (fun r ↦ 1 - r * absRpowDeriv p (s r)) (𝓝[>] 0) (𝓝 1))
      one_ne_zero).trans_eq (by simp)
  have hs_cont_Icc : ContinuousOn s (Icc 0 R) := fun r hr ↦ by
    rcases eq_or_lt_of_le hr.1 with rfl | hpos
    · exact hs_d0.continuousWithinAt.mono Icc_subset_Ici_self
    · exact (hs_cont_Ioc r ⟨hpos, hr.2⟩).mono_of_mem_nhdsWithin
        (mem_nhdsWithin.mpr ⟨Ioi 0, isOpen_Ioi, hpos, fun _ ⟨h1, h2⟩ ↦ ⟨h1, h2.2⟩⟩)
  have hs_deriv_Ioo : ∀ r ∈ Ioo 0 R, HasDerivAt s ((s r / r - r * derivWithin f (Icc 0 R) r) /
      (1 - r * absRpowDeriv p (s r))) r ∧ 0 < 1 - r * absRpowDeriv p (s r) ∧
      radialGamma p r (s r) = f r := fun r hr ↦ by
    have hf_d := (hf.differentiableOn one_ne_zero r (Ioo_subset_Icc_self hr)).hasDerivWithinAt
      |>.hasDerivAt (Icc_mem_nhds hr.1 hr.2)
    have hd := hasDerivWithinAt_radialSlope (S := Ioo 0 R) hp hr.1 hf_d.hasDerivWithinAt
      (fun t ht ↦ ⟨ht.1, (hmin t ht).le⟩) hr (hmin r hr)
    have hmul := mul_lt_mul_of_pos_left
      (absRpowDeriv_lt_inv hp hr.1 (radialSlope_lt_argmin hp hr.1 (hmin r hr))) hr.1
    rw [mul_one_div_cancel hr.1.ne'] at hmul
    exact ⟨hd.hasDerivAt (Ioo_mem_nhds hr.1 hr.2), by linarith,
      (radialSlope_spec hp hr.1 (hmin r hr).le).2⟩
  have hs_d_Ico : ∀ r ∈ Ico 0 R, HasDerivWithinAt s
      (if r = 0 then -f 0 else (s r / r - r * derivWithin f (Icc 0 R) r) /
        (1 - r * absRpowDeriv p (s r))) (Ico 0 R) r := fun r hr ↦ by
    rcases eq_or_lt_of_le hr.1 with rfl | hpos
    · simpa using hs_d0.mono Ico_subset_Ici_self
    · simpa [hpos.ne'] using (hs_deriv_Ioo r ⟨hpos, hr.2⟩).1.hasDerivWithinAt
  have hs_cd1 : ContDiffOn ℝ 1 s (Ico 0 R) :=
    cd1_of_hd (uniqueDiffOn_Ico 0 R) hs_d_Ico fun r hr ↦ by
      rcases eq_or_lt_of_le hr.1 with rfl | hpos
      · rw [Metric.continuousWithinAt_iff]; intro ε hε
        obtain ⟨δ, hδ, hlim⟩ := Metric.tendsto_nhdsWithin_nhds.mp hs'_lim0 ε hε
        refine ⟨δ, hδ, fun t ht htd ↦ ?_⟩; rcases eq_or_lt_of_le ht.1 with rfl | hpos
        · simpa using hε
        · simpa [hpos.ne', s] using hlim hpos htd
      · have hc_s := (hs_cont_Icc r ⟨hpos.le, hr.2.le⟩).continuousAt (Icc_mem_nhds hpos hr.2)
        have hc_f' := (hf'_cont r ⟨hpos.le, hr.2.le⟩).continuousAt (Icc_mem_nhds hpos hr.2)
        have hc_expr : ContinuousAt (fun t ↦ (s t / t - t * derivWithin f (Icc 0 R) t) /
            (1 - t * absRpowDeriv p (s t))) r :=
          ((hc_s.div continuousAt_id hpos.ne').sub (continuousAt_id.mul hc_f')).div
            (continuousAt_const.sub (continuousAt_id.mul
              ((continuous_absRpowDeriv hp).continuousAt.comp hc_s)))
            (hs_deriv_Ioo r ⟨hpos, hr.2⟩).2.1.ne'
        exact (hc_expr.congr (eventually_of_mem (Ioi_mem_nhds hpos) fun t ht ↦ by
          simp [ht.ne'])).continuousWithinAt
  have hU_d_Icc := hd_integral_Icc hR hs_cont_Icc
  exact ⟨hs_cont_Icc, hs_cd1, by simp [s, radialSlope], hs_d0, hs_deriv_Ioo,
    cd1_of_hd (uniqueDiffOn_Icc hR) hU_d_Icc hs_cont_Icc, hU_d_Icc⟩
private lemma contDiff2_integral_Ico {s : ℝ → ℝ} {R s'0 : ℝ} (hR : 0 < R)
    (hs_cd1 : ContDiffOn ℝ 1 s (Ico 0 R)) (hs0 : s 0 = 0)
    (hs_d0 : HasDerivWithinAt s s'0 (Ici 0) 0) :
    let U : ℝ → ℝ := fun r ↦ ∫ t in (0 : ℝ)..r, s t
    let u : E N → ℝ := fun x ↦ U ‖x‖
    ContDiffOn ℝ 2 U (Ico 0 R) ∧ ContDiffOn ℝ 2 u (ball 0 R) ∧
    (∀ r ∈ Ico 0 R, HasDerivWithinAt U (s r) (Ico 0 R) r) ∧
    (∀ r ∈ Ioo 0 R, HasDerivAt U (s r) r) ∧
    derivWithin U (Ici 0) 0 = 0 ∧ derivWithin (derivWithin U (Ici 0)) (Ici 0) 0 = s'0 := by
  intro U u; have hU_d := hd_integral_Ico hs_cd1.continuousOn
  have hU_dIoo : ∀ r ∈ Ioo 0 R, HasDerivAt U (s r) r := fun r hr ↦
    (hU_d r ⟨hr.1.le, hr.2⟩).hasDerivAt (Ico_mem_nhds hr.1 hr.2)
  have hU_cd2 : ContDiffOn ℝ 2 U (Ico 0 R) := (contDiffOn_succ_iff_derivWithin
    (uniqueDiffOn_Ico 0 R)).mpr ⟨fun r hr ↦ (hU_d r hr).differentiableWithinAt, by simp,
      hs_cd1.congr fun r hr ↦ (hU_d r hr).derivWithin (uniqueDiffOn_Ico 0 R r hr)⟩
  have hmem := Ico_mem_Ici0 hR
  have hU0_Ici : derivWithin U (Ici 0) 0 = 0 := by
    have h1 := (hU_d 0 ⟨le_rfl, hR⟩).mono_of_mem_nhdsWithin hmem
    rw [hs0] at h1; exact h1.derivWithin (uniqueDiffWithinAt_Ici 0)
  have hU20 : derivWithin (derivWithin U (Ici 0)) (Ici 0) 0 = s'0 := by
    have hev : derivWithin U (Ici 0) =ᶠ[𝓝[Ici 0] 0] s := by
      filter_upwards [hmem] with t ht; rcases eq_or_lt_of_le ht.1 with rfl | hpos
      · exact hU0_Ici.trans hs0.symm
      · exact (hU_dIoo t ⟨hpos, ht.2⟩).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht.1)
    rw [hev.derivWithin_eq (hU0_Ici.trans hs0.symm)]
    exact hs_d0.derivWithin (uniqueDiffWithinAt_Ici 0)
  exact ⟨hU_cd2, by simpa [u] using contDiffOn_radial_ball (y₀ := (0 : E N)) hR hU_cd2 hU0_Ici,
    hU_d, hU_dIoo, hU0_Ici, hU20⟩
private lemma contDiffOn_one_radial_closedBall {U : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hU : ContDiffOn ℝ 1 U (Icc 0 R)) (hU0 : derivWithin U (Icc 0 R) 0 = 0) :
    ContDiffOn ℝ 1 (fun x : E N ↦ U ‖x‖) (closedBall 0 R) := by
  let s := derivWithin U (Icc 0 R)
  have hs_cont : ContinuousOn s (Icc 0 R) :=
    (hU.derivWithin (uniqueDiffOn_Icc hR) (m := 0) (by norm_num)).continuousOn
  have hU_d : ∀ r ∈ Icc 0 R, HasDerivWithinAt U (s r) (Icc 0 R) r := fun r hr ↦
    (hU.differentiableOn one_ne_zero r hr).hasDerivWithinAt
  have hmaps : MapsTo (fun z : E N ↦ ‖z‖) (closedBall 0 R) (Icc 0 R) := fun _ hz ↦ norm_Icc hz
  let g : E N → E N →L[ℝ] ℝ := fun x ↦ if x = 0 then 0 else (s ‖x‖ / ‖x‖) • innerSL ℝ x
  have hfd : ∀ x ∈ closedBall (0 : E N) R, HasFDerivWithinAt (fun z : E N ↦ U ‖z‖)
      (g x) (closedBall 0 R) x := fun x hx ↦ by
    by_cases hx0 : x = 0
    · subst hx0; simp only [g, ↓reduceIte]; rw [hasFDerivWithinAt_iff_isLittleO]
      have hU_o : (fun r : ℝ ↦ U r - U 0) =o[𝓝[Icc 0 R] 0] (fun r : ℝ ↦ r) := by
        simpa [s, hU0] using
          hasFDerivWithinAt_iff_isLittleO.mp (hU_d 0 ⟨le_rfl, hR.le⟩).hasFDerivWithinAt
      have htend : Tendsto (fun z : E N ↦ ‖z‖) (𝓝[closedBall 0 R] 0) (𝓝[Icc 0 R] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (((continuous_norm.continuousAt (x := (0 : E N))).tendsto.mono_left
            nhdsWithin_le_nhds).trans_eq (by simp)) (eventually_nhdsWithin_of_forall hmaps)
      rw [Asymptotics.isLittleO_iff] at hU_o ⊢
      intro c hc; filter_upwards [htend.eventually (hU_o hc)] with z hz; simpa using hz
    · simp only [g, hx0, ↓reduceIte]
      refine ((hU_d ‖x‖ (hmaps hx)).comp_hasFDerivWithinAt x
        (hasFDerivAt_norm_of_ne hx0).hasFDerivWithinAt hmaps).congr_fderiv ?_
      ext v; simp [div_eq_mul_inv, mul_comm, mul_left_comm]
  have hg_cont : ContinuousOn g (closedBall 0 R) := fun x hx ↦ by
    by_cases hx0 : x = 0
    · subst hx0; rw [Metric.continuousWithinAt_iff]; intro ε hε
      obtain ⟨δ, hδ, hsb⟩ :=
        Metric.continuousWithinAt_iff.mp (hs_cont 0 (left_mem_Icc.mpr hR.le)) ε hε
      refine ⟨δ, hδ, fun z hz hzd ↦ ?_⟩; simp only [g, ↓reduceIte, dist_zero_right] at hzd ⊢
      by_cases hz0 : z = 0
      · simpa [hz0] using hε
      · simp only [hz0, ↓reduceIte]; have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz0
        have hsz : |s ‖z‖| < ε := by
          simpa [Real.dist_eq, s, hU0] using hsb (hmaps hz) (by simpa [Real.dist_eq] using hzd)
        exact (ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun v ↦ by
          simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
            abs_div, abs_norm]
          calc |s ‖z‖| / ‖z‖ * |⟪z, v⟫_ℝ| ≤ |s ‖z‖| / ‖z‖ * (‖z‖ * ‖v‖) :=
                mul_le_mul_of_nonneg_left (abs_real_inner_le_norm z v) (by positivity)
            _ = |s ‖z‖| * ‖v‖ := by field_simp [hnz.ne']).trans_lt hsz
    · have hc_g' := (((hs_cont ‖x‖ (hmaps hx)).comp continuous_norm.continuousWithinAt hmaps).div
        continuous_norm.continuousWithinAt (norm_ne_zero_iff.mpr hx0)).smul
        (innerSL ℝ).continuous.continuousWithinAt
      refine hc_g'.congr_of_eventuallyEq ?_ (by simp [g, hx0])
      filter_upwards [nhdsWithin_le_nhds ((isOpen_ne (x := (0 : E N))).mem_nhds hx0)] with
        z hz; simp [g, hz]
  have hud : UniqueDiffOn ℝ (closedBall (0 : E N) R) := uniqueDiffOn_convex
    (convex_closedBall (0 : E N) R) ⟨0, interior_maximal ball_subset_closedBall isOpen_ball
      (mem_ball_self hR)⟩
  rw [show (1 : WithTop ℕ∞) = ((0 : ℕ) : WithTop ℕ∞) + 1 by norm_num,
    contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hud]
  exact ⟨by simp, g, contDiffOn_zero.mpr hg_cont, hfd⟩
private lemma lipschitzOnWith_radial_closedBall {U s : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hs_cont : ContinuousOn s (Icc 0 R))
    (hU_d : ∀ r ∈ Icc 0 R, HasDerivWithinAt U (s r) (Icc 0 R) r) :
    ∃ L : ℝ≥0, LipschitzOnWith L (fun x : E N ↦ U ‖x‖) (closedBall 0 R) := by
  obtain ⟨r₁, _, hr₁⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hR.le⟩
    (continuous_abs.comp_continuousOn hs_cont)
  set L : ℝ≥0 := ⟨|s r₁|, abs_nonneg _⟩
  refine ⟨L, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  have hlipU : LipschitzOnWith L U (Icc 0 R) := Convex.lipschitzOnWith_of_nnNorm_derivWithin_le
    (convex_Icc 0 R) (fun r hr ↦ (hU_d r hr).differentiableWithinAt)
    fun r hr ↦ by rw [(hU_d r hr).derivWithin (uniqueDiffOn_Icc hR r hr)]; exact hr₁ hr
  exact (hlipU.dist_le_mul ‖x‖ (norm_Icc hx) ‖y‖ (norm_Icc hy)).trans (mul_le_mul_of_nonneg_left
    (by simpa [Real.dist_eq, dist_eq_norm] using abs_norm_sub_norm_le x y) L.2)
private lemma convexOn_radial_of_convexOn_mono {U : ℝ → ℝ} {S : Set (E N)} {I : Set ℝ}
    (hS : Convex ℝ S) (hU : ConvexOn ℝ I U) (hmono : MonotoneOn U I)
    (hmap : ∀ x ∈ S, ‖x‖ ∈ I) : ConvexOn ℝ S (fun x ↦ U ‖x‖) :=
  ⟨hS, fun x hx y hy a b ha hb hab ↦ (hmono (hmap _ (hS hx hy ha hb hab))
    (hU.1 (hmap x hx) (hmap y hy) ha hb hab) (by
      calc ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
        _ = a * ‖x‖ + b * ‖y‖ := by simp [norm_smul, abs_of_nonneg ha, abs_of_nonneg hb])).trans
    (hU.2 (hmap x hx) (hmap y hy) ha hb hab)⟩
private lemma radial_dirichlet_shift {P : Fin N → Prop} {p R C : ℝ} (hR : 0 < R)
    {U : ℝ → ℝ} (hU_mono : MonotoneOn U (Icc 0 R))
    (hU_cd2 : ContDiffOn ℝ 2 (fun x : E N ↦ U ‖x‖) (ball 0 R))
    (hU_cont : ContinuousOn (fun x : E N ↦ U ‖x‖) (closedBall 0 R))
    (hlip : ∃ L : ℝ≥0, LipschitzOnWith L (fun x : E N ↦ U ‖x‖) (closedBall 0 R))
    (hcl : ∀ i, P i → ∀ x ∈ ball (0 : E N) R, eigOp i p 0 (fun _ ↦ -C) x (U ‖x‖)
      (∇ (fun z : E N ↦ U ‖z‖) x) (hessianOperator (fun z : E N ↦ U ‖z‖) x) = 0) :
    let u : E N → ℝ := fun x ↦ U ‖x‖ - U R
    IsRadialOn 0 (closedBall 0 R) u ∧ (∃ L : ℝ≥0, LipschitzOnWith L u (closedBall 0 R)) ∧
    (∀ x ∈ frontier (ball (0 : E N) R), u x = 0) ∧
    (∀ x ∈ closedBall (0 : E N) R, u x ≤ 0) ∧ ∀ i, P i →
    (∀ x ∈ ball (0 : E N) R, eigOp i p 0 (fun _ ↦ -C) x (u x) (∇ u x)
      (hessianOperator u x) = 0) ∧ IsDirichletSolution (ball 0 R) i p 0 (fun _ ↦ -C) u := by
  intro u; obtain ⟨L, hL⟩ := hlip
  have hfront : ∀ x ∈ frontier (ball (0 : E N) R), u x = 0 := fun x hx ↦ by
    simp [u, mem_sphere_zero_iff_norm.mp (frontier_ball_subset_sphere hx)]
  have hg : ∀ x, ∇ u x = ∇ (fun z : E N ↦ U ‖z‖) x := fun x ↦ by
    change ∇ (fun z ↦ U ‖z‖ + (-U R)) x = _; simp [gradient, fderiv_add_const]
  have hh : ∀ x, hessianOperator u x = hessianOperator (fun z ↦ U ‖z‖) x := fun x ↦ by
    rw [← fderiv_gradient, ← fderiv_gradient, show ∇ u = ∇ (fun z : E N ↦ U ‖z‖) from funext hg]
  refine ⟨isRadialOn_iff.mpr ⟨fun r ↦ U r - U R, fun x _ ↦ by simp [u]⟩,
    ⟨L, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
      simpa [u, Real.dist_eq] using hL.dist_le_mul x hx y hy⟩, hfront,
    fun x hx ↦ sub_nonpos.mpr (hU_mono (norm_Icc hx) (right_mem_Icc.mpr hR.le) (norm_Icc hx).2),
    fun i hi ↦ ?_⟩
  have hcl' : ∀ x ∈ ball (0 : E N) R, eigOp i p 0 (fun _ ↦ -C) x (u x) (∇ u x)
      (hessianOperator u x) = 0 := fun x hx ↦ by
    have h1 := hcl i hi x hx; simp only [eigOp_apply, zero_mul, add_zero] at h1 ⊢
    rwa [hg, hh]
  exact ⟨hcl', isDirichletSolution_iff.mpr ⟨(hU_cont.sub continuousOn_const).mono
    (by rw [closure_ball (0 : E N) hR.ne']), (isSolutionOn_iff_classical isOpen_ball
      (hU_cd2.sub contDiffOn_const) (isDegenerateElliptic_eigOp i p 0 _)).mpr hcl', hfront⟩⟩
private lemma radial_eigOp_at_zero {U : ℝ → ℝ} {i : Fin N} {p R : ℝ} {f : ℝ → ℝ}
    (hp0 : 0 < p) (hR : 0 < R) (hU_cd2 : ContDiffOn ℝ 2 U (Ico 0 R))
    (hU0 : derivWithin U (Ici 0) 0 = 0)
    (hU20 : derivWithin (derivWithin U (Ici 0)) (Ici 0) 0 = -f 0) :
    eigOp i p 0 (fun z ↦ f ‖z‖) 0 (U ‖(0 : E N)‖) (∇ (fun z : E N ↦ U ‖z‖) 0)
      (hessianOperator (fun z : E N ↦ U ‖z‖) 0) = 0 := by
  obtain ⟨hV_cd, hV0, hV20⟩ := contDiffOn_comp_abs_of_contDiffOn_Ico hR hU_cd2 hU0
  have hV_at := hV_cd.contDiffAt (isOpen_Ioo.mem_nhds ⟨by linarith, hR⟩)
  rw [eigOp_apply, show (fun z : E N ↦ U ‖z‖) = fun z ↦ U |‖z - 0‖| from
      funext fun z ↦ by simp [abs_norm], gradient_even_radial_zero hV_at hV0,
    hessianOperator_even_radial_zero hV_at hV0, hV20, hU20, eigVal_def,
    orderedEig_smul_id, norm_zero, Real.zero_rpow hp0.ne']; simp
private lemma radial_hess_norm_grad_ne {U s : ℝ → ℝ} {R : ℝ} {x : E N} (hx0 : x ≠ 0)
    (hnx : ‖x‖ < R) (hU_cd2 : ContDiffOn ℝ 2 U (Ico 0 R))
    (hU_d : ∀ r ∈ Ioo 0 R, HasDerivAt U (s r) r) :
    ‖∇ (fun z : E N ↦ U ‖z‖) x‖ = |s ‖x‖| ∧
    ∀ i : Fin N, eigVal i (hessianOperator (fun z : E N ↦ U ‖z‖) x) =
      if deriv s ‖x‖ ≤ s ‖x‖ / ‖x‖ then (if i.1 = 0 then deriv s ‖x‖ else s ‖x‖ / ‖x‖)
      else (if i.1 + 1 = N then deriv s ‖x‖ else s ‖x‖ / ‖x‖) := by
  have hr_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0; have hr_mem : ‖x‖ ∈ Ioo 0 R := ⟨hr_pos, hnx⟩
  have hEq0 : (fun z : E N ↦ U ‖z‖) = fun z ↦ U ‖z - 0‖ := funext fun z ↦ by simp
  have hdU : deriv U ‖x‖ = s ‖x‖ := (hU_d ‖x‖ hr_mem).deriv
  have hd2U : deriv (deriv U) ‖x‖ = deriv s ‖x‖ := EventuallyEq.deriv_eq
    (eventually_of_mem (isOpen_Ioo.mem_nhds hr_mem) fun t ht ↦ (hU_d t ht).deriv)
  refine ⟨by rw [hEq0, norm_gradient_radial (y₀ := (0 : E N)) hx0
    (by simpa using (hU_d ‖x‖ hr_mem).differentiableAt), sub_zero, hdU], fun i ↦ ?_⟩
  rw [hEq0, eigVal_def, hessianOperator_radial (y₀ := (0 : E N)) hx0
    (by simpa using hU_cd2.contDiffAt (Ico_mem_nhds hr_pos hnx))]
  simpa [hdU, hd2U] using orderedEig_rankOne _ (unit_smul_norm hx0)
    (s ‖x‖ / ‖x‖) (deriv s ‖x‖) i
private lemma radial_eigOp_eq_zero_of_profile {U s : ℝ → ℝ} {p R : ℝ} {f : ℝ → ℝ}
    (hp0 : 0 < p) (hR : 0 < R) (hU_cd2 : ContDiffOn ℝ 2 U (Ico 0 R))
    (hU_d : ∀ r ∈ Ioo 0 R, HasDerivAt U (s r) r) (hU0 : derivWithin U (Ici 0) 0 = 0)
    (hU20 : derivWithin (derivWithin U (Ici 0)) (Ici 0) 0 = -f 0)
    (hgam : ∀ r ∈ Ioo 0 R, radialGamma p r (s r) = f r) (i : Fin N) (hi : i.1 + 1 < N)
    (hord : 0 < i.1 ∨ ∀ r ∈ Ioo 0 R, s r / r ≤ deriv s r) :
    ∀ x ∈ ball (0 : E N) R, eigOp i p 0 (fun z ↦ f ‖z‖) x (U ‖x‖)
      (∇ (fun z : E N ↦ U ‖z‖) x) (hessianOperator (fun z : E N ↦ U ‖z‖) x) = 0 := by
  intro x hx; have hnx : ‖x‖ < R := mem_ball_zero_iff.mp hx; rcases eq_or_ne x 0 with rfl | hx0
  · exact radial_eigOp_at_zero hp0 hR hU_cd2 hU0 hU20
  · have ⟨hg, he⟩ := radial_hess_norm_grad_ne hx0 hnx hU_cd2 hU_d
    have hr_mem : ‖x‖ ∈ Ioo 0 R := ⟨norm_pos_iff.mpr hx0, hnx⟩
    have heig : eigVal i (hessianOperator (fun z ↦ U ‖z‖) x) = s ‖x‖ / ‖x‖ := by
      rw [he i]; rcases hord with hi0 | hle
      · split_ifs <;> first | rfl | omega
      · split_ifs <;> [exact le_antisymm (by assumption) (hle ‖x‖ hr_mem); rfl; omega; rfl]
    rw [eigOp_apply, heig, hg]; simp only [zero_mul, add_zero]
    have hg1 := hgam ‖x‖ hr_mem; rw [radialGamma_def, neg_div] at hg1; linarith
/-- **Proposition 3.4 (sharp open-ball form)**: Assume $0 < N$, $p > 1$,
$R > 0$, $f \in C^1([0, R])$, and $-(p - 1)/(p r)^{p/(p-1)} < f(r)$ for all $r \in (0, R)$.
Then there exists a radial profile $U$ with $u(x) = U(\|x\|)$ in
$C^2(B_R) \cap C^1(\overline{B_R})$, Lipschitz on $\overline{B_R}$, $U(0) = 0$, satisfying
cases (a), (b), and (c) of Proposition 3.4. -/
theorem exists_radial_C2_open_C1_closed_subtop (_hN : 0 < N) {p R : ℝ} (hp : 1 < p) (hR : 0 < R)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Icc 0 R))
    (hmin : ∀ r ∈ Ioo 0 R, radialGammaMin p r < f r) :
    ∃ U : ℝ → ℝ,
      let u : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ U ‖x‖
      U 0 = 0 ∧ ContDiffOn ℝ 2 u (ball 0 R) ∧ ContDiffOn ℝ 1 u (closedBall 0 R) ∧
      (∃ L : ℝ≥0, LipschitzOnWith L u (closedBall 0 R)) ∧
      (∀ i : Fin N, 0 < i.1 → i.1 + 1 < N →
        (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin N)) R,
          eigOp i p 0 (fun z ↦ f ‖z‖) x (u x) (∇ u x) (TauCeti.hessianOperator u x) = 0) ∧
        Viscosity.IsSolutionOn (ball 0 R) (eigOp i p 0 (fun z ↦ f ‖z‖)) u) ∧
      ((∀ r ∈ Icc 0 R, f r ≤ 0 ∧ derivWithin f (Icc 0 R) r ≤ 0) →
        MonotoneOn U (Icc 0 R) ∧ ConvexOn ℝ (closedBall (0 : EuclideanSpace ℝ (Fin N)) R) u ∧
        ∀ i : Fin N, i.1 + 1 < N →
          (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin N)) R,
            eigOp i p 0 (fun z ↦ f ‖z‖) x (u x) (∇ u x) (TauCeti.hessianOperator u x) = 0) ∧
          Viscosity.IsSolutionOn (ball 0 R) (eigOp i p 0 (fun z ↦ f ‖z‖)) u) ∧
      ((∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ Icc 0 R, f r = C) →
        AntitoneOn U (Icc 0 R) ∧
        ∀ i : Fin N, i.1 + 1 < N →
          (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin N)) R,
            eigOp i p 0 (fun z ↦ f ‖z‖) x (u x) (∇ u x) (TauCeti.hessianOperator u x) = 0) ∧
          Viscosity.IsSolutionOn (ball 0 R) (eigOp i p 0 (fun z ↦ f ‖z‖)) u) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hminR : radialGammaMin p R ≤ f R := by
    have hne : (𝓝[Ioo (0 : ℝ) R] R).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
      (by rw [closure_Ioo hR.ne]; exact right_mem_Icc.mpr hR.le)
    have hge := ge_of_tendsto (((hf.continuousOn R (right_mem_Icc.mpr hR.le)).mono
      Ioo_subset_Icc_self).sub (continuousAt_radialGammaMin hp hR).continuousWithinAt)
      (eventually_nhdsWithin_of_forall fun r hr ↦ sub_nonneg.mpr (hmin r hr).le)
    simp only [Pi.sub_apply] at hge; linarith
  obtain ⟨hs_cont, hs_cd1, hs0, hs_d0, hs_dIoo, hU_cd1, hU_dIcc⟩ :=
    radialProfile_subtop_open hp hR hf hmin hminR
  set s := radialSlope p f; set U : ℝ → ℝ := fun r ↦ ∫ t in (0 : ℝ)..r, s t
  obtain ⟨hU_cd2, hu_cd2, _, hU_dIoo, hU0_Ici, hU20⟩ :=
    contDiff2_integral_Ico (N := N) hR hs_cd1 hs0 hs_d0
  have hu_cd1 := contDiffOn_one_radial_closedBall (N := N) hR hU_cd1
    (((hU_dIcc 0 (left_mem_Icc.mpr hR.le)).derivWithin (uniqueDiffOn_Icc hR 0
      (left_mem_Icc.mpr hR.le))).trans hs0)
  have hsolve : ∀ (i : Fin N), i.1 + 1 < N → (0 < i.1 ∨ ∀ r ∈ Ioo 0 R, s r / r ≤ deriv s r) →
      (∀ x ∈ ball (0 : E N) R, eigOp i p 0 (fun z ↦ f ‖z‖) x (U ‖x‖)
        (∇ (fun z ↦ U ‖z‖) x) (hessianOperator (fun z ↦ U ‖z‖) x) = 0) ∧
      IsSolutionOn (ball 0 R) (eigOp i p 0 (fun z ↦ f ‖z‖)) (fun x ↦ U ‖x‖) := fun i hi ho ↦
    let hc := radial_eigOp_eq_zero_of_profile hp0 hR hU_cd2 hU_dIoo hU0_Ici hU20
      (fun r hr ↦ (hs_dIoo r hr).2.2) i hi ho
    ⟨hc, (isSolutionOn_iff_classical isOpen_ball hu_cd2
      (isDegenerateElliptic_eigOp i p 0 _)).mpr hc⟩
  have hU_diff : ∀ r ∈ interior (Icc 0 R), DifferentiableWithinAt ℝ U (interior (Icc 0 R)) r :=
    fun r hr ↦ by
      rw [interior_Icc] at hr; exact (hU_dIoo r hr).differentiableAt.differentiableWithinAt
  refine ⟨U, by simp [U], hu_cd2, hu_cd1, lipschitzOnWith_radial_closedBall hR hs_cont hU_dIcc,
    fun i hi0 hiN ↦ hsolve i hiN (Or.inl hi0), ?_, ?_⟩
  · intro hfb
    have hs_nn : ∀ r ∈ Icc 0 R, 0 ≤ s r := fun r hr ↦ by
      rcases eq_or_lt_of_le hr.1 with rfl | hpos
      · simp [s, hs0]
      · exact (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hr.1 (hfb r hr).1)).trans
          (neg_mul_le_radialSlope hp hpos ((eq_or_lt_of_le hr.2).elim (· ▸ hminR) fun h ↦
            (hmin r ⟨hpos, h⟩).le))
    have hs'_ge : ∀ r ∈ Ioo 0 R, s r / r ≤ deriv s r := fun r hr ↦ by
      have ⟨hd, hden, _⟩ := hs_dIoo r hr; rw [hd.deriv, le_div_iff₀ hden]
      have hsr := hs_nn r (Ioo_subset_Icc_self hr)
      have habs : 0 ≤ absRpowDeriv p (s r) := by
        simp only [absRpowDeriv, hsr, ↓reduceIte]; exact mul_nonneg hp0.le (Real.rpow_nonneg hsr _)
      linarith [mul_nonneg (div_nonneg hsr hr.1.le) (mul_nonneg hr.1.le habs),
        mul_nonpos_of_nonneg_of_nonpos hr.1.le (hfb r (Ioo_subset_Icc_self hr)).2]
    have hs_mono : MonotoneOn s (Ioo 0 R) := monotoneOn_of_deriv_nonneg (convex_Ioo 0 R)
      (hs_cont.mono Ioo_subset_Icc_self) (fun r hr ↦ by
        rw [interior_Ioo] at hr; exact (hs_dIoo r hr).1.differentiableAt.differentiableWithinAt)
      fun r hr ↦ by
        rw [interior_Ioo] at hr; exact (div_nonneg (hs_nn r (Ioo_subset_Icc_self hr))
          hr.1.le).trans (hs'_ge r hr)
    have hU_mono : MonotoneOn U (Icc 0 R) := monotoneOn_of_deriv_nonneg (convex_Icc 0 R)
      hU_cd1.continuousOn hU_diff fun r hr ↦ by
        rw [interior_Icc] at hr; rw [(hU_dIoo r hr).deriv]; exact hs_nn r (Ioo_subset_Icc_self hr)
    have hU_conv : ConvexOn ℝ (Icc 0 R) U := MonotoneOn.convexOn_of_deriv (convex_Icc 0 R)
      hU_cd1.continuousOn hU_diff
      (by rw [interior_Icc]; exact hs_mono.congr fun r hr ↦ (hU_dIoo r hr).deriv.symm)
    exact ⟨hU_mono, convexOn_radial_of_convexOn_mono (convex_closedBall 0 R) hU_conv hU_mono
      fun _ hx ↦ norm_Icc hx, fun i hi ↦ hsolve i hi (Or.inr hs'_ge)⟩
  · rintro ⟨C, hC, hfC⟩
    have hs_np : ∀ r ∈ Icc 0 R, s r ≤ 0 := fun r hr ↦ by
      rcases eq_or_lt_of_le hr.1 with rfl | hpos
      · simp [s, hs0]
      · have ⟨hs_le, hs_eq⟩ := radialSlope_spec hp hpos ((eq_or_lt_of_le hr.2).elim (· ▸ hminR)
          fun h ↦ (hmin r ⟨hpos, h⟩).le); by_contra! hpos_s
        have := (strictAntiOn_radialGamma hp hpos) (show (0 : ℝ) ≤ radialGammaArgmin p r by
          rw [radialGammaArgmin_def]; positivity) hs_le hpos_s
        rw [show radialGamma p r 0 = 0 by simp [radialGamma_def, Real.zero_rpow hp0.ne'],
          hs_eq, hfC r hr] at this; linarith
    have hs'_ge : ∀ r ∈ Ioo 0 R, s r / r ≤ deriv s r := fun r hr ↦ by
      have ⟨hd, hden, _⟩ := hs_dIoo r hr
      have hf'0 : derivWithin f (Icc 0 R) r = 0 := ((hasDerivWithinAt_const r (Icc 0 R) C).congr
        hfC (hfC r (Ioo_subset_Icc_self hr))).derivWithin
        (uniqueDiffOn_Icc hR r (Ioo_subset_Icc_self hr))
      rw [hd.deriv, hf'0, mul_zero, sub_zero, le_div_iff₀ hden]
      have hsr := hs_np r (Ioo_subset_Icc_self hr)
      have habs : absRpowDeriv p (s r) ≤ 0 := by
        rcases eq_or_lt_of_le hsr with h0 | hlt
        · simp [absRpowDeriv, h0, Real.zero_rpow (by linarith : p - 1 ≠ 0)]
        · simp only [absRpowDeriv, not_le.mpr hlt, ↓reduceIte, neg_nonpos]
          exact mul_nonneg hp0.le (Real.rpow_nonneg (by linarith) _)
      linarith [mul_nonneg_of_nonpos_of_nonpos (div_nonpos_of_nonpos_of_nonneg hsr hr.1.le)
        (mul_nonpos_of_nonneg_of_nonpos hr.1.le habs)]
    exact ⟨antitoneOn_of_deriv_nonpos (convex_Icc 0 R) hU_cd1.continuousOn hU_diff fun r hr ↦ by
        rw [interior_Icc] at hr; rw [(hU_dIoo r hr).deriv]; exact hs_np r (Ioo_subset_Icc_self hr),
      fun i hi ↦ hsolve i hi (Or.inr hs'_ge)⟩
/-- **Proposition 3.4 (closed-ball $C^2(\overline{B_R})$ form)**: Under the
strict lower bound on `(0, R]`, the radial solution belongs to $C^2(\overline{B_R})$. -/
theorem exists_radial_C2_closed_subtop (hN : 0 < N) {p R : ℝ} (hp : 1 < p) (hR : 0 < R)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Icc 0 R))
    (hmin : ∀ r ∈ Ioc 0 R, radialGammaMin p r < f r) :
    ∃ U : ℝ → ℝ,
      let u : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ U ‖x‖
      U 0 = 0 ∧ ContDiffOn ℝ 2 u (closedBall 0 R) ∧
      (∀ i : Fin N, 0 < i.1 → i.1 + 1 < N →
        (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin N)) R,
          eigOp i p 0 (fun z ↦ f ‖z‖) x (u x) (∇ u x) (TauCeti.hessianOperator u x) = 0) ∧
        Viscosity.IsSolutionOn (ball 0 R) (eigOp i p 0 (fun z ↦ f ‖z‖)) u) ∧
      ((∀ r ∈ Icc 0 R, f r ≤ 0 ∧ derivWithin f (Icc 0 R) r ≤ 0) →
        MonotoneOn U (Icc 0 R) ∧ ConvexOn ℝ (closedBall (0 : EuclideanSpace ℝ (Fin N)) R) u ∧
        ∀ i : Fin N, i.1 + 1 < N →
          (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin N)) R,
            eigOp i p 0 (fun z ↦ f ‖z‖) x (u x) (∇ u x) (TauCeti.hessianOperator u x) = 0) ∧
          Viscosity.IsSolutionOn (ball 0 R) (eigOp i p 0 (fun z ↦ f ‖z‖)) u) ∧
      ((∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ Icc 0 R, f r = C) →
        AntitoneOn U (Icc 0 R) ∧
        ∀ i : Fin N, i.1 + 1 < N →
          (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin N)) R,
            eigOp i p 0 (fun z ↦ f ‖z‖) x (u x) (∇ u x) (TauCeti.hessianOperator u x) = 0) ∧
          Viscosity.IsSolutionOn (ball 0 R) (eigOp i p 0 (fun z ↦ f ‖z‖)) u) := by
  let d : ℝ → ℝ := fun t ↦ derivWithin f (Icc 0 R) (max 0 (min R t))
  have hclamp : ∀ t : ℝ, max 0 (min R t) ∈ Icc 0 R := fun _ ↦
    ⟨le_max_left _ _, max_le hR.le (min_le_left _ _)⟩
  have hd_cont : Continuous d := (hf.derivWithin (uniqueDiffOn_Icc hR) (m := 0)
    (by norm_num)).continuousOn.comp_continuous (continuous_const.max (continuous_const.min
      continuous_id)) hclamp
  let g : ℝ → ℝ := fun r ↦ f 0 + ∫ t in (0 : ℝ)..r, d t
  have hg_d : ∀ r : ℝ, HasDerivAt g (d r) r := fun r ↦ by
    simpa [g] using (intervalIntegral.integral_hasDerivAt_right (hd_cont.intervalIntegrable 0 r)
      (hd_cont.stronglyMeasurableAtFilter _ _) hd_cont.continuousAt).const_add (f 0)
  have hg_eq : ∀ r ∈ Icc 0 R, g r = f r := fun r hr ↦ by
    have hd0 : ∀ t ∈ Icc 0 R, HasDerivWithinAt (g - f) 0 (Icc 0 R) t := fun t ht ↦ by
      simpa [d, min_eq_right ht.2, max_eq_right ht.1] using (hg_d t).hasDerivWithinAt.sub
        (hf.differentiableOn one_ne_zero t ht).hasDerivWithinAt
    have h0 := (convex_Icc 0 R).is_const_of_fderivWithin_eq_zero
      (fun t ht ↦ (hd0 t ht).differentiableWithinAt) (fun t ht ↦ by
        rw [(hd0 t ht).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc hR t ht)]; simp)
      hr (left_mem_Icc.mpr hR.le)
    simp only [Pi.sub_apply, g, intervalIntegral.integral_same, add_zero, sub_self] at h0; linarith
  obtain ⟨δ, _, hδ_pos⟩ := Metric.tendsto_nhds_nhds.mp
    (((hg_d R).continuousAt.sub (continuousAt_radialGammaMin hp hR)).tendsto)
    (g R - radialGammaMin p R) (by
      rw [hg_eq R (right_mem_Icc.mpr hR.le)]; exact sub_pos.mpr (hmin R ⟨hR, le_rfl⟩))
  set R₁ := R + δ / 2; have hR₁_gt : R < R₁ := by dsimp [R₁]; linarith
  have hR₁_pos : 0 < R₁ := lt_trans hR hR₁_gt
  have hg_cd1 : ContDiffOn ℝ 1 g (Icc 0 R₁) := cd1_of_hd (uniqueDiffOn_Icc hR₁_pos)
    (fun r _ ↦ (hg_d r).hasDerivWithinAt) hd_cont.continuousOn
  have hg_min : ∀ r ∈ Ioo 0 R₁, radialGammaMin p r < g r := fun r hr ↦ by
    by_cases hrR : r ≤ R
    · rw [hg_eq r ⟨hr.1.le, hrR⟩]; exact hmin r ⟨hr.1, hrR⟩
    · have hball := hδ_pos (show dist r R < δ by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr (lt_of_not_ge hrR))]
        have hr_lt : r < R₁ := hr.2; dsimp [R₁] at hr_lt; linarith)
      simp only [Real.dist_eq, Pi.sub_apply, abs_lt] at hball; linarith
  obtain ⟨U, hU0, hu_cd2, _, _, hA, hB, hCcase⟩ :=
    exists_radial_C2_open_C1_closed_subtop hN hp hR₁_pos hg_cd1 hg_min
  have hsubB : ball (0 : E N) R ⊆ ball 0 R₁ := ball_subset_ball hR₁_gt.le
  have hsubI : Icc (0 : ℝ) R ⊆ Icc 0 R₁ := Icc_subset_Icc_right hR₁_gt.le
  have hrest : ∀ i, ((∀ x ∈ ball (0 : E N) R₁, eigOp i p 0 (fun z ↦ g ‖z‖) x (U ‖x‖)
      (∇ (fun z ↦ U ‖z‖) x) (hessianOperator (fun z ↦ U ‖z‖) x) = 0) ∧
      IsSolutionOn (ball 0 R₁) (eigOp i p 0 (fun z ↦ g ‖z‖)) (fun x ↦ U ‖x‖)) →
      (∀ x ∈ ball (0 : E N) R, eigOp i p 0 (fun z ↦ f ‖z‖) x (U ‖x‖) (∇ (fun z ↦ U ‖z‖) x)
        (hessianOperator (fun z ↦ U ‖z‖) x) = 0) ∧
      IsSolutionOn (ball 0 R) (eigOp i p 0 (fun z ↦ f ‖z‖)) (fun x ↦ U ‖x‖) := fun i ⟨hcl, _⟩ ↦
    let hcl' : ∀ x ∈ ball (0 : E N) R, eigOp i p 0 (fun z ↦ f ‖z‖) x (U ‖x‖)
        (∇ (fun z ↦ U ‖z‖) x) (hessianOperator (fun z ↦ U ‖z‖) x) = 0 := fun x hx ↦ by
      have h1 := hcl x (hsubB hx); simp only [eigOp_apply] at h1 ⊢
      rwa [hg_eq ‖x‖ ⟨norm_nonneg x, (mem_ball_zero_iff.mp hx).le⟩] at h1
    ⟨hcl', (isSolutionOn_iff_classical isOpen_ball (hu_cd2.mono hsubB)
      (isDegenerateElliptic_eigOp i p 0 _)).mpr hcl'⟩
  refine ⟨U, hU0, hu_cd2.mono (closedBall_subset_ball hR₁_gt),
    fun i hi0 hiN ↦ hrest i (hA i hi0 hiN), ?_, ?_⟩
  · intro hfb
    have hgb : ∀ r ∈ Icc 0 R₁, g r ≤ 0 ∧ derivWithin g (Icc 0 R₁) r ≤ 0 := fun r hr ↦ by
      refine ⟨?_, (hg_d r).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hR₁_pos r hr) ▸
        (hfb _ (hclamp r)).2⟩
      by_cases hrR : r ≤ R
      · rw [hg_eq r ⟨hr.1, hrR⟩]; exact (hfb r ⟨hr.1, hrR⟩).1
      · have hanti := antitoneOn_of_deriv_nonpos (convex_Icc R R₁) (hg_cd1.continuousOn.mono
          (Icc_subset_Icc_left hR.le)) (fun t _ ↦ (hg_d t).differentiableAt.differentiableWithinAt)
          fun t _ ↦ by rw [(hg_d t).deriv]; exact (hfb _ (hclamp t)).2
        have hle := hanti ⟨le_rfl, hR₁_gt.le⟩ ⟨le_of_not_ge hrR, hr.2⟩ (le_of_not_ge hrR)
        rw [hg_eq R (right_mem_Icc.mpr hR.le)] at hle
        exact hle.trans (hfb R (right_mem_Icc.mpr hR.le)).1
    obtain ⟨hm, hc, hsol⟩ := hB hgb
    exact ⟨hm.mono hsubI,
      hc.subset (closedBall_subset_closedBall hR₁_gt.le) (convex_closedBall 0 R),
      fun i hi ↦ hrest i (hsol i hi)⟩
  · rintro ⟨C, hC, hfC⟩
    have hd0 : ∀ t, d t = 0 := fun t ↦ ((hasDerivWithinAt_const _ (Icc 0 R) C).congr hfC
      (hfC _ (hclamp t))).derivWithin (uniqueDiffOn_Icc hR _ (hclamp t))
    obtain ⟨ha, hsol⟩ := hCcase ⟨C, hC, fun r _ ↦ by simp [g, hd0, hfC 0
      (left_mem_Icc.mpr hR.le)]⟩
    exact ⟨ha.mono hsubI, fun i hi ↦ hrest i (hsol i hi)⟩
/-- **Dirichlet Ball Corollary of Proposition 3.4**: For constant negative RHS `f ≡ -C` ($C > 0$)
and $0 < R \le \frac{1}{p} \left(\frac{p - 1}{C}\right)^{\frac{p - 1}{p}}$ (including the critical
radius), there exists a radial nonpositive Lipschitz function
$u \in C^2(B_R(0)) \cap C^1(\overline{B_R(0)})$ vanishing on $\partial B_R(0)$ that solves
$-\lambda_i(D^2 u) + |Du|^p = -C$ classically and in the viscosity sense on $B_R(0)$ for every
sub-top index $i < N$. -/
theorem exists_radial_dirichlet_ball_const_neg (hN : 0 < N) {p C R : ℝ} (hp : 1 < p) (hC : 0 < C)
    (hR : 0 < R) (hRle : R ≤ (1 / p) * ((p - 1) / C) ^ ((p - 1) / p)) :
    ∃ u : EuclideanSpace ℝ (Fin N) → ℝ,
      IsRadialOn 0 (closedBall 0 R) u ∧ ContDiffOn ℝ 2 u (ball 0 R) ∧
      ContDiffOn ℝ 1 u (closedBall 0 R) ∧ (∃ L : ℝ≥0, LipschitzOnWith L u (closedBall 0 R)) ∧
      (∀ x ∈ frontier (ball (0 : EuclideanSpace ℝ (Fin N)) R), u x = 0) ∧
      (∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) R, u x ≤ 0) ∧
      ConvexOn ℝ (closedBall (0 : EuclideanSpace ℝ (Fin N)) R) u ∧
      ∀ i : Fin N, i.1 + 1 < N →
        (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin N)) R,
          eigOp i p 0 (fun _ ↦ -C) x (u x) (∇ u x) (TauCeti.hessianOperator u x) = 0) ∧
        IsDirichletSolution (ball 0 R) i p 0 (fun _ ↦ -C) u := by
  obtain ⟨U, _, hu_cd2, hu_cd1, ⟨L, hlip⟩, _, hB, _⟩ :=
    exists_radial_C2_open_C1_closed_subtop (N := N) hN hp hR (f := fun _ ↦ -C) contDiffOn_const
      fun r hr ↦ (threshold_lt_const hp hC hr.1).1 (lt_of_lt_of_le hr.2 hRle)
  obtain ⟨hU_mono, hu_conv, hsol⟩ := hB fun r hr ↦ by
    rw [(hasDerivWithinAt_const r (Icc 0 R) (-C)).derivWithin (uniqueDiffOn_Icc hR r hr)]
    exact ⟨by linarith, le_rfl⟩
  have hsh := radial_dirichlet_shift (P := fun i : Fin N ↦ i.1 + 1 < N) hR hU_mono hu_cd2
    hu_cd1.continuousOn ⟨L, hlip⟩ fun i hi ↦ (hsol i hi).1
  exact ⟨_, hsh.1, hu_cd2.sub contDiffOn_const, hu_cd1.sub contDiffOn_const, hsh.2.1, hsh.2.2.1,
    hsh.2.2.2.1, hu_conv.add_const (-U R), hsh.2.2.2.2⟩
/-- **Remark 3.5 (classical radial subsolution for continuous forcing)**: If $f \in C([0, R])$
satisfies $-\frac{p-1}{(p r)^{p/(p-1)}} < f(r)$ on $(0, R)$, there exists a radial
$C^2(B_R) \cap C^1(\overline{B_R})$ classical and viscosity subsolution of
$-\lambda_i(D^2 u) + |Du|^p = f(|x|)$ in $B_R$ for all $1 < i \le N$ ($0 < i.1$), and also for
$i = 1$ ($N \ge 2$) whenever a $C^1([0, R])$ minorant $g \le f$ above the threshold on $(0, R)$
satisfies Proposition 3.4(b) or (c). -/
theorem exists_classical_subsolution_continuous (hN : 0 < N) {p R : ℝ} (hp : 1 < p) (hR : 0 < R)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 R))
    (hmin : ∀ r ∈ Ioo 0 R, radialGammaMin p r < f r) :
    (∃ U : ℝ → ℝ, let u : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ U ‖x‖
      U 0 = 0 ∧ ContDiffOn ℝ 2 u (ball 0 R) ∧ ContDiffOn ℝ 1 u (closedBall 0 R) ∧
      ∀ i : Fin N, 0 < i.1 →
        (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin N)) R,
          eigOp i p 0 (fun z ↦ f ‖z‖) x (u x) (∇ u x) (TauCeti.hessianOperator u x) ≤ 0) ∧
        Viscosity.IsSubsolutionOn (ball 0 R) (eigOp i p 0 (fun z ↦ f ‖z‖)) u) ∧
    (∀ g : ℝ → ℝ, ContDiffOn ℝ 1 g (Icc 0 R) → (∀ r ∈ Ioo 0 R, radialGammaMin p r < g r) →
      (∀ r ∈ Icc 0 R, g r ≤ f r) →
      ((∀ r ∈ Icc 0 R, g r ≤ 0 ∧ derivWithin g (Icc 0 R) r ≤ 0) ∨
        (∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ Icc 0 R, g r = C)) → 2 ≤ N →
      ∃ U : ℝ → ℝ, let u : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ U ‖x‖
        U 0 = 0 ∧ ContDiffOn ℝ 2 u (ball 0 R) ∧ ContDiffOn ℝ 1 u (closedBall 0 R) ∧
        (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin N)) R,
          eigOp ⟨0, hN⟩ p 0 (fun z ↦ f ‖z‖) x (u x) (∇ u x) (TauCeti.hessianOperator u x) ≤ 0) ∧
        Viscosity.IsSubsolutionOn (ball 0 R) (eigOp ⟨0, hN⟩ p 0 (fun z ↦ f ‖z‖)) u) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  constructor
  · obtain ⟨g, hg_cd, hg_min, hg_le⟩ :=
      radialGammaMin_exists_contDiff1_minorant hp hR hf hmin
    have hg_minR : radialGammaMin p R ≤ g R := by
      have hne : (𝓝[Ioo (0 : ℝ) R] R).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
        (by rw [closure_Ioo hR.ne]; exact right_mem_Icc.mpr hR.le)
      have hge := ge_of_tendsto (((hg_cd.continuousOn R (right_mem_Icc.mpr hR.le)).mono
        Ioo_subset_Icc_self).sub (continuousAt_radialGammaMin hp hR).continuousWithinAt)
        (eventually_nhdsWithin_of_forall fun r hr ↦ sub_nonneg.mpr (hg_min r hr).le)
      simp only [Pi.sub_apply] at hge; linarith
    obtain ⟨hs_cont, hs_cd1, hs0, hs_d0, hs_dIoo, hU_cd1, hU_dIcc⟩ :=
      radialProfile_subtop_open hp hR hg_cd hg_min hg_minR
    set s := radialSlope p g; set U : ℝ → ℝ := fun r ↦ ∫ t in (0 : ℝ)..r, s t
    obtain ⟨hU_cd2, hu_cd2, _, hU_dIoo, hU0_Ici, hU20⟩ :=
      contDiff2_integral_Ico (N := N) hR hs_cd1 hs0 hs_d0
    have hu_cd1 := contDiffOn_one_radial_closedBall (N := N) hR hU_cd1
      (((hU_dIcc 0 (left_mem_Icc.mpr hR.le)).derivWithin (uniqueDiffOn_Icc hR 0
        (left_mem_Icc.mpr hR.le))).trans hs0)
    refine ⟨U, by simp [U], hu_cd2, hu_cd1, fun i hi0 ↦ ?_⟩
    have hcl : ∀ x ∈ ball (0 : E N) R, eigOp i p 0 (fun z ↦ f ‖z‖) x (U ‖x‖)
        (∇ (fun z ↦ U ‖z‖) x) (hessianOperator (fun z ↦ U ‖z‖) x) ≤ 0 := fun x hx ↦ by
      have hnx : ‖x‖ < R := mem_ball_zero_iff.mp hx
      have hfg : g ‖x‖ ≤ f ‖x‖ := hg_le ‖x‖ ⟨norm_nonneg x, hnx.le⟩
      rcases eq_or_ne x 0 with rfl | hx0
      · have h0 := radial_eigOp_at_zero (i := i) hp0 hR hU_cd2 hU0_Ici hU20
        simp only [eigOp_apply, zero_mul, add_zero] at h0 ⊢; linarith
      · have ⟨hgr, he⟩ := radial_hess_norm_grad_ne hx0 hnx hU_cd2 hU_dIoo
        have he_ge : s ‖x‖ / ‖x‖ ≤ eigVal i (hessianOperator (fun z ↦ U ‖z‖) x) := by
          rw [he i]
          split_ifs with h1 h2 h3 <;> first | omega | exact le_rfl | exact le_of_not_ge h1
        have hgam := (hs_dIoo ‖x‖ ⟨norm_pos_iff.mpr hx0, hnx⟩).2.2
        rw [radialGamma_def, show -s ‖x‖ / ‖x‖ = -(s ‖x‖ / ‖x‖) by ring] at hgam
        have hgr' : ‖∇ (fun z ↦ U ‖z‖) x‖ = |s ‖x‖| := hgr
        simp only [eigOp_apply, zero_mul, add_zero, hgr']; linarith
    exact ⟨hcl, (Viscosity.isSubsolutionOn_iff_classical isOpen_ball hu_cd2
      (isDegenerateElliptic_eigOp i p 0 _)).mpr hcl⟩
  · intro g hg_cd hg_min hg_le hg_bc hN2
    obtain ⟨U, hU0, hu_cd2, hu_cd1, _, _, hB, hC⟩ :=
      exists_radial_C2_open_C1_closed_subtop (N := N) hN hp hR hg_cd hg_min
    have hsol0 : ∀ x ∈ ball (0 : E N) R, eigOp ⟨0, hN⟩ p 0 (fun z ↦ g ‖z‖) x (U ‖x‖)
        (∇ (fun z ↦ U ‖z‖) x) (hessianOperator (fun z ↦ U ‖z‖) x) = 0 := by
      rcases hg_bc with hb | hc
      · exact ((hB hb).2.2 ⟨0, hN⟩ (by change 0 + 1 < N; omega)).1
      · exact ((hC hc).2 ⟨0, hN⟩ (by change 0 + 1 < N; omega)).1
    have hcl : ∀ x ∈ ball (0 : E N) R, eigOp ⟨0, hN⟩ p 0 (fun z ↦ f ‖z‖) x (U ‖x‖)
        (∇ (fun z ↦ U ‖z‖) x) (hessianOperator (fun z ↦ U ‖z‖) x) ≤ 0 := fun x hx ↦ by
      have h0 := hsol0 x hx
      have hfg := hg_le ‖x‖ ⟨norm_nonneg x, (mem_ball_zero_iff.mp hx).le⟩
      simp only [eigOp_apply, zero_mul, add_zero] at h0 ⊢; linarith
    exact ⟨U, hU0, hu_cd2, hu_cd1, hcl, (Viscosity.isSubsolutionOn_iff_classical isOpen_ball hu_cd2
      (isDegenerateElliptic_eigOp ⟨0, hN⟩ p 0 _)).mpr hcl⟩
/-- **Remark 3.5 (classical quadratic supersolution)**: If $f(x) \le M$ ($M \ge 0$) on $B_R(0)$,
then $u(x) = -\frac{M}{2}\|x\|^2$ is a smooth classical and viscosity supersolution of
$-\lambda_i(D^2 u) + |Du|^p = f(x)$ on $B_R(0)$ for every $i \in \mathrm{Fin}\,N$. -/
theorem exists_classical_supersolution_quad (i : Fin N) {p R M : ℝ} (_hp : 0 < p) (_hR : 0 < R)
    (_hM : 0 ≤ M) {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf : ∀ x ∈ ball 0 R, f x ≤ M) :
    let u : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ -(M / 2) * ‖x‖ ^ 2
    ContDiff ℝ 2 u ∧
    (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin N)) R,
      0 ≤ eigOp i p 0 f x (u x) (∇ u x) (TauCeti.hessianOperator u x)) ∧
    Viscosity.IsSupersolutionOn (ball 0 R) (eigOp i p 0 f) u := by
  intro u; have hu_cd : ContDiff ℝ 2 u := contDiff_const.mul ((contDiff_id.norm_sq ℝ).of_le le_top)
  have hu_grad : ∀ x : E N, ∇ u x = (-M) • x := fun x ↦
    (hasGradientAt_iff_hasFDerivAt.mpr ((((hasFDerivAt_id x).norm_sq).const_mul
      (-(M / 2))).congr_fderiv (by ext v; simp; ring))).gradient
  have hu_hess : ∀ x : E N, hessianOperator u x = (-M) • ContinuousLinearMap.id ℝ _ :=
    fun x ↦ by
      rw [← fderiv_gradient, show ∇ u = fun z ↦ (-M) • z from funext hu_grad]
      exact ((hasFDerivAt_id x).const_smul (-M)).fderiv
  have hcl : ∀ x ∈ ball (0 : E N) R, 0 ≤ eigOp i p 0 f x (u x) (∇ u x) (hessianOperator u x) :=
    fun x hx ↦ by
      rw [eigOp_apply, hu_hess, eigVal_def, orderedEig_smul_id]
      linarith [Real.rpow_nonneg (norm_nonneg (∇ u x)) p, hf x hx]
  exact ⟨hu_cd, hcl, (isSupersolutionOn_iff_classical isOpen_ball hu_cd.contDiffOn
    (isDegenerateElliptic_eigOp i p 0 f)).mpr hcl⟩
end SubTopExistence


end Papers.arxiv_2608_02198
