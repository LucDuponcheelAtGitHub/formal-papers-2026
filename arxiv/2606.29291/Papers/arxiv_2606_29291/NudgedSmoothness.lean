module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Jalil Ahmad, Animikh Biswas,
   Kathleen Hoffman, "A Data-Assimilation-Augmented Optimization Framework for Parameter
   Estimation in Dynamical Systems", arXiv:2606.29291, https://arxiv.org/abs/2606.29291. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Papers.arxiv_2606_29291.Defs

import PaperLib.Analysis.ODE.LyapunovComparison
import PaperLib.Analysis.ODE.NonautonomousFlow
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.ODE.Gronwall
import TauCeti.Analysis.Calculus.ContinuousMap.Basic

/-!
# Well-Posedness and `C¹` Parameter Sensitivity of the Nudged Lorenz System

Well-posedness, continuous dependence on initial data and trial parameters, `C¹` Fréchet
differentiability of the trajectory map, and parameter sensitivity variational equations for the
`x`-nudged Lorenz-63 system in `arXiv:2606.29291v1` (Muhammad Jalil Ahmad, Animikh Biswas, and
Kathleen Hoffman) under standard Lean axioms.

## Main declarations

- `eqOn_Icc_of_isLorenzTrajectory`, `lorenzTrajMap`, `contDiffOn_lorenzTrajMap`: compact-interval
  uniqueness and `C¹` joint parameter/state path dependence for the autonomous Lorenz-63 system.
- `nudgedAdmissibleOpen`, `isOpen_nudgedAdmissibleOpen`, `nudgedLorenz_lyapunov_bound_Icc`,
  `nudgedLorenzPath`, `nudgedLorenzFunc`, `existsUnique_nudgedLorenz_Icc`,
  `continuousOn_nudgedLorenzPath_init_param`, `contDiffOn_nudgedLorenzPath_admissibleOpen`,
  `contDiffOn_nudgedLorenzPath_param`: quadratic Lyapunov bound, existence, uniqueness, joint
  continuity, and `C¹` parameter dependence into `C(Set.Icc 0 (τ + T), ℝ³)`.
- `nudgedSensitivityPath`, `nudgedSensitivityFunc`, `nudgedDirectionalRHS`,
  `nudgedSensitivityRHS`, `hasDerivWithinAt_fderiv_nudgedLorenzPath`,
  `hasDerivWithinAt_nudgedSensitivityFunc`, `norm_sq_fderiv_nudgedLorenzPath_le`: linear
  variational equations with zero initial data for directional and coordinate parameter
  derivatives, together with a uniform Lyapunov bound.

## Source correspondence

- `arXiv:2606.29291v1`, Appendix A.1 Lemma 2 (`\label{lem:wp_c1_fulltheta}` (i)–(iii)) and
  Section 4.3 / Appendix A.1 Proposition 6 (`\label{prop:partial_derivative_equations}` (i)).

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2606_29291

open Bornology Filter Function Metric Set Topology
open scoped ContDiff NNReal RealInnerProductSpace
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Parameterized ODE Uniqueness, Smooth Radial Cutoff, and `contDiffOn_lorenzTrajMap` -/

private lemma vec3_eq_sum_single' (a b c : ℝ) : vec3 a b c = a • EuclideanSpace.single 0 1 +
    b • EuclideanSpace.single 1 1 + c • EuclideanSpace.single 2 1 := by
  refine ext_coords ?_ ?_ ?_ <;> simp

private lemma coord_abs_le_norm (u : ℝ³) (i : Fin 3) : |u i| ≤ ‖u‖ := by
  have hi := PiLp.norm_apply_le u i; rwa [Real.norm_eq_abs] at hi

private lemma le_affine_exp_Icc {V V' : ℝ → ℝ} {a t₁ α β : ℝ} (hat₁ : a ≤ t₁) (hα : 0 < α)
    (hV : ContinuousOn V (Icc a t₁)) (hVd : ∀ s ∈ Ico a t₁, HasDerivWithinAt V (V' s) (Ici s) s)
    (hle : ∀ s ∈ Ico a t₁, V' s ≤ -α * V s + β) :
    V t₁ ≤ V a * Real.exp (-α * (t₁ - a)) + (β / α) * (1 - Real.exp (-α * (t₁ - a))) := by
  have hbd := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (V := fun s ↦ V s - β / α)
    (lam := α) (hV.sub continuousOn_const) (fun s hs ↦ (hVd s hs).sub_const (β / α))
    (fun s hs ↦ by
      have : -α * (V s - β / α) = -α * V s + β := by field_simp [hα.ne']; ring
      linarith [hle s hs]) ⟨hat₁, le_rfl⟩
  rw [← neg_mul] at hbd; linarith

private lemma eqOn_Icc_of_paramODE {G : ℝ³ × ℝ³ → ℝ³} (hG : ContDiff ℝ (⊤ : ℕ∞) G) (θ : ℝ³)
    (w : ℝ → ℝ³) {a b : ℝ} {X₁ X₂ : ℝ → ℝ³}
    (h₁ : ∀ t ∈ Icc a b, HasDerivWithinAt X₁ (G (θ, X₁ t) + w t) (Icc a b) t)
    (h₂ : ∀ t ∈ Icc a b, HasDerivWithinAt X₂ (G (θ, X₂ t) + w t) (Icc a b) t)
    (ha : X₁ a = X₂ a) : EqOn X₁ X₂ (Icc a b) := fun t ht ↦ by
  have hc₁ : ContinuousOn X₁ (Icc a b) := fun s hs ↦ (h₁ s hs).continuousWithinAt
  have hc₂ : ContinuousOn X₂ (Icc a b) := fun s hs ↦ (h₂ s hs).continuousWithinAt
  obtain ⟨R₁, hR₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hc₁
  obtain ⟨R₂, hR₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hc₂
  let B : Set ℝ³ := closedBall 0 (max 0 (max R₁ R₂))
  obtain ⟨L, hLip⟩ := ((hG.comp (contDiff_const.prodMk contDiff_id)).contDiffOn
    (s := B)).exists_lipschitzOnWith (by simp) (convex_closedBall _ _) (isCompact_closedBall _ _)
  have hder {X : ℝ → ℝ³} (hX : ∀ s ∈ Icc a b, HasDerivWithinAt X (G (θ, X s) + w s) (Icc a b) s) :
      ∀ s ∈ Ico a b, HasDerivWithinAt X (G (θ, X s) + w s) (Ici s) s := fun s hs ↦
    (hX s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Icc_mem_nhdsGE hs.2) (Icc_subset_Icc_left hs.1))
  have hLip_add : ∀ s ∈ Ico a b, LipschitzOnWith L (fun u ↦ G (θ, u) + w s) B :=
    fun s _ ⦃u⦄ hu ⦃v⦄ hv ↦ by
      dsimp only at hLip ⊢; rw [edist_add_right]; exact hLip hu hv
  have hgr := dist_le_of_trajectories_ODE_of_mem (v := fun s u ↦ G (θ, u) + w s) (s := fun _ ↦ B)
    (K := L) (a := a) (b := b) (δ := 0) hLip_add hc₁ (hder h₁)
    (fun s hs ↦ mem_closedBall_zero_iff.mpr <|
      (hR₁ s (Ico_subset_Icc_self hs)).trans ((le_max_left _ _).trans (le_max_right _ _)))
    hc₂ (hder h₂) (fun s hs ↦ mem_closedBall_zero_iff.mpr <|
      (hR₂ s (Ico_subset_Icc_self hs)).trans ((le_max_right _ _).trans (le_max_right _ _)))
    (by simp [ha]) t ht
  exact dist_le_zero.mp (by simpa using hgr)

/-- Uniqueness of autonomous Lorenz-63 trajectories on `[a, b]` with identical initial state at
`a`. -/
theorem eqOn_Icc_of_isLorenzTrajectory (θ : ℝ³) {a b : ℝ} {X₁ X₂ : ℝ → ℝ³}
    (h₁ : IsLorenzTrajectory θ (Icc a b) X₁) (h₂ : IsLorenzTrajectory θ (Icc a b) X₂)
    (ha : X₁ a = X₂ a) : EqOn X₁ X₂ (Icc a b) :=
  eqOn_Icc_of_paramODE contDiff_lorenzField θ (fun _ ↦ 0)
    (fun t ht ↦ by simpa using h₁ t ht) (fun t ht ↦ by simpa using h₂ t ht) ha

private def nudgedAutPart (μ : ℝ) (p : ℝ³ × ℝ³) : ℝ³ :=
  lorenzField p.1 p.2 + vec3 (-μ * p.2 0) 0 0

private lemma contDiff_nudgedAutPart (μ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (nudgedAutPart μ) := by
  have hu0 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ³ × ℝ³ ↦ p.2 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp contDiff_snd
  have hlin : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ³ × ℝ³ ↦ vec3 (-μ * p.2 0) 0 0) := by
    simp_rw [vec3_eq_sum_single', zero_smul, add_zero]
    exact (contDiff_const.mul hu0).smul contDiff_const
  exact contDiff_lorenzField.add hlin

private lemma nudgedAutPart_add_forcing (θTilde : ℝ³) (μ : ℝ) (xObs : ℝ → ℝ) (t : ℝ) (u : ℝ³) :
    nudgedAutPart μ (θTilde, u) + vec3 (μ * xObs t) 0 0 =
      nudgedLorenzField θTilde μ xObs t u := by
  rw [nudgedAutPart, nudgedLorenzField_eq_lorenzField_add, add_assoc]
  exact congrArg (lorenzField θTilde u + ·) (ext_coords (by simp; ring) (by simp) (by simp))

private lemma eqOn_Icc_nudged (θTilde : ℝ³) (μ : ℝ) (xObs : ℝ → ℝ) {a b : ℝ}
    {X₁ X₂ : ℝ → ℝ³} (h₁ : IsNudgedLorenzTrajectory θTilde μ xObs (Icc a b) X₁)
    (h₂ : IsNudgedLorenzTrajectory θTilde μ xObs (Icc a b) X₂) (ha : X₁ a = X₂ a) :
    EqOn X₁ X₂ (Icc a b) :=
  eqOn_Icc_of_paramODE (contDiff_nudgedAutPart μ) θTilde (fun t ↦ vec3 (μ * xObs t) 0 0)
    (fun t ht ↦ by simpa only [nudgedAutPart_add_forcing] using h₁ t ht)
    (fun t ht ↦ by simpa only [nudgedAutPart_add_forcing] using h₂ t ht) ha

private lemma exists_contDiff_cutoffPath_of_apriori {G : ℝ³ × ℝ³ → ℝ³}
    (hG : ContDiff ℝ (⊤ : ℕ∞) G) {a b : ℝ} (hab : a ≤ b) {w : ℝ → ℝ³}
    (hw : ContinuousOn w (Icc a b)) {W : Set (ℝ³ × ℝ³)} {R_param R_state : ℝ}
    (hR_param : 0 ≤ R_param)
    (hW_param : ∀ p ∈ W, ‖p.1‖ ≤ R_param ∧ ‖p.2‖ ≤ R_state)
    (hapriori : ∀ p ∈ W, ∀ t₁ ∈ Icc a b, ∀ X : ℝ → ℝ³, X a = p.2 →
      (∀ s ∈ Icc a t₁, HasDerivWithinAt X (G (p.1, X s) + w s) (Icc a t₁) s) →
      ‖X t₁‖ ≤ R_state) :
    ∃ Ψ : ℝ³ × ℝ³ → C(Icc a b, ℝ³), ContDiff ℝ 1 Ψ ∧
      ∀ p ∈ W, Ψ p ⟨a, left_mem_Icc.mpr hab⟩ = p.2 ∧
        ∀ t : Icc a b, HasDerivWithinAt
          (fun s ↦ Ψ p (projIcc a b hab s)) (G (p.1, Ψ p t) + w t.1) (Icc a b) t.1 := by
  let R_big : ℝ := max R_param R_state + 1
  let bump : ContDiffBump (0 : ℝ³ × ℝ³) := ⟨R_big, R_big + 1, by positivity, lt_add_one R_big⟩
  let g : ℝ³ × ℝ³ → ℝ³ × ℝ³ := fun q ↦ (0, bump q • G q)
  let F_cut : ℝ → (ℝ³ × ℝ³) → (ℝ³ × ℝ³) := fun t q ↦ g q + (0, w t)
  have hg_smooth : ContDiff ℝ (⊤ : ℕ∞) g := contDiff_const.prodMk (bump.contDiff.smul hG)
  have hF_cont : ContinuousOn (uncurry F_cut) (Icc a b ×ˢ univ) :=
    (hg_smooth.continuous.comp continuous_snd).continuousOn.add
      (continuousOn_const.prodMk (hw.comp continuousOn_fst fun _ hp ↦ hp.1))
  have hF_iter : ∀ k : ℕ, (k : ℕ∞) ≤ (0 : ℕ∞) + 1 →
      ContinuousOn (fun p : ℝ × (ℝ³ × ℝ³) ↦ iteratedFDeriv ℝ k (F_cut p.1) p.2)
        (Icc a b ×ˢ univ) := fun k hk ↦ by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by exact_mod_cast hk) with rfl | rfl
    · have h0 : (fun p : ℝ × (ℝ³ × ℝ³) ↦ iteratedFDeriv ℝ 0 (F_cut p.1) p.2) =
          (continuousMultilinearCurryFin0 ℝ (ℝ³ × ℝ³) (ℝ³ × ℝ³)).symm ∘ uncurry F_cut := by
        funext p; apply ContinuousMultilinearMap.ext; intro m; rfl
      rw [h0]; exact (continuousMultilinearCurryFin0 ℝ (ℝ³ × ℝ³)
        (ℝ³ × ℝ³)).symm.continuous.comp_continuousOn hF_cont
    · have h1 : (fun p : ℝ × (ℝ³ × ℝ³) ↦ iteratedFDeriv ℝ 1 (F_cut p.1) p.2) =
          fun p ↦ (continuousMultilinearCurryFin1 ℝ (ℝ³ × ℝ³) (ℝ³ × ℝ³)).symm
            (fderiv ℝ g p.2) := by
        funext p; apply ContinuousMultilinearMap.ext; intro m
        rw [iteratedFDeriv_one_apply, continuousMultilinearCurryFin1_symm_apply]
        exact congrArg (fun L : (ℝ³ × ℝ³) →L[ℝ] (ℝ³ × ℝ³) ↦ L (m 0))
          ((hg_smooth.differentiable (by simp) p.2).hasFDerivAt.add_const ((0 : ℝ³), w p.1)).fderiv
      rw [h1]; exact ((continuousMultilinearCurryFin1 ℝ (ℝ³ × ℝ³)
        (ℝ³ × ℝ³)).symm.continuous.comp ((hg_smooth.continuous_fderiv
          (by simp)).comp continuous_snd)).continuousOn
  obtain ⟨L_g, hL_g⟩ := (isCompact_closedBall (0 : ℝ³ × ℝ³)
    (R_big + 1)).exists_bound_of_continuousOn (hg_smooth.continuous_fderiv (by simp)).continuousOn
  have hF_lip : ∀ t ∈ Icc a b, ∀ x y, ‖F_cut t x - F_cut t y‖ ≤ max L_g 0 * ‖x - y‖ :=
    fun t _ x y ↦ by
      rw [show F_cut t x - F_cut t y = g x - g y by simp [F_cut]]
      refine convex_univ.norm_image_sub_le_of_norm_fderiv_le
        (fun z _ ↦ hg_smooth.differentiable (by simp) z) (fun q _ ↦ ?_) (mem_univ y) (mem_univ x)
      by_cases hq : q ∈ closedBall (0 : ℝ³ × ℝ³) (R_big + 1)
      · exact (hL_g q hq).trans (le_max_left _ _)
      · have hev : g =ᶠ[𝓝 q] 0 := Filter.mem_of_superset
          (isClosed_closedBall.isOpen_compl.mem_nhds hq) fun z hz ↦ by
            simp [g, bump.zero_of_le_dist (le_of_not_ge (hz ∘ mem_closedBall.mpr))]
        rw [hev.fderiv_eq.trans (fderiv_const_apply 0), norm_zero]; exact le_max_right _ _
  have ht₀ : a ∈ Icc a b := left_mem_Icc.mpr hab
  have hflow_c1 := ODE.contDiff_nonautFlow_path (n := 0) ht₀ hF_cont
    (fun _ _ ↦ (hg_smooth.add contDiff_const).of_le (by simp)) hF_iter hF_lip
  let sndCLM : C(Icc a b, ℝ³ × ℝ³) →L[ℝ] C(Icc a b, ℝ³) :=
    ContinuousMap.applyContinuousLinearMap
      (ContinuousMap.const (Icc a b) (ContinuousLinearMap.snd ℝ ℝ³ ℝ³))
  let Ψ : ℝ³ × ℝ³ → C(Icc a b, ℝ³) := fun p ↦ sndCLM ⟨fun t : Icc a b ↦ ODE.nonautFlow F_cut
    a b a p t.1, (ODE.continuousOn_nonautFlow ht₀ hF_cont hF_lip p).comp_continuous
    continuous_subtype_val fun t ↦ t.2⟩
  refine ⟨Ψ, sndCLM.contDiff.comp (by simpa using hflow_c1), fun p hp ↦ ?_⟩
  let γ : ℝ → ℝ³ × ℝ³ := ODE.nonautFlow F_cut a b a p
  have hγ_cont : ContinuousOn γ (Icc a b) := ODE.continuousOn_nonautFlow ht₀ hF_cont hF_lip p
  have hfst_eq : ∀ s ∈ Icc a b, (γ s).1 = p.1 := fun s hs ↦ by
    have hcomp_cont : ContinuousOn (fun r ↦ F_cut r (γ r)) (Icc a b) :=
      (hg_smooth.continuous.comp_continuousOn hγ_cont).add (continuousOn_const.prodMk hw)
    have hcomm := (ContinuousLinearMap.fst ℝ ℝ³ ℝ³).intervalIntegral_comp_comm
      ((hcomp_cont.mono (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc
        (μ := MeasureTheory.volume) hs.1)
    have h1 := congrArg (ContinuousLinearMap.fst ℝ ℝ³ ℝ³)
      (ODE.nonautFlow_eq_integral ht₀ hF_cont hF_lip p hs)
    dsimp only [γ] at hcomm ⊢
    rw [map_add, ← hcomm] at h1
    simpa [F_cut, g] using h1
  let X : ℝ → ℝ³ := fun s ↦ (γ (projIcc a b hab s)).2
  have hX_eq : ∀ t : Icc a b, Ψ p t = X t.1 := fun t ↦ by
    simp [Ψ, sndCLM, X, γ, projIcc_of_mem hab t.2]
  have hXa : X a = p.2 := by simp [X, γ, ODE.nonautFlow_init F_cut ht₀ p]
  have hX_cont : Continuous X := ((ContinuousLinearMap.snd ℝ ℝ³ ℝ³).continuous.comp_continuousOn
    hγ_cont).comp_continuous (continuous_subtype_val.comp (continuous_projIcc (h := hab)))
    fun s ↦ (projIcc a b hab s).2
  have hX_ode : ∀ s ∈ Icc a b,
      HasDerivWithinAt X (bump (p.1, X s) • G (p.1, X s) + w s) (Icc a b) s := fun s hs ↦ by
    have hd := (ContinuousLinearMap.snd ℝ ℝ³ ℝ³).hasFDerivAt.comp_hasDerivWithinAt s
      (ODE.hasDerivWithinAt_nonautFlow ht₀ hF_cont hF_lip p hs)
    have hval : γ s = (p.1, X s) := Prod.ext (hfst_eq s hs) (by simp [X, projIcc_of_mem hab hs])
    refine (hd.congr_deriv ?_).congr (fun r hr ↦ by simp [X, γ, projIcc_of_mem hab hr])
      (by simp [X, γ, projIcc_of_mem hab hs])
    change ((ContinuousLinearMap.snd ℝ ℝ³ ℝ³) (F_cut s (γ s))) = _; simp [F_cut, g, hval]
  have hX_trapped : ∀ s ∈ Icc a b, ‖X s‖ ≤ R_state + 1 / 2 := fun s hs ↦ by
    by_contra hnot; push Not at hnot
    let S : Set ℝ := {r ∈ Icc a s | R_state + 1 / 2 ≤ ‖X r‖}
    let tStar : ℝ := sInf S
    have htStar : tStar ∈ S := (isClosed_Icc.inter (isClosed_le continuous_const
      hX_cont.norm)).csInf_mem ⟨s, ⟨ht₀.1.trans hs.1, le_rfl⟩, hnot.le⟩ ⟨a, fun _ hr ↦ hr.1.1⟩
    have ha_lt : a < tStar := lt_of_le_of_ne htStar.1.1 fun h_eq ↦ by
      have := h_eq ▸ htStar.2; rw [hXa] at this; linarith [(hW_param p hp).2]
    have hbefore : ∀ r ∈ Ico a tStar, ‖X r‖ < R_state + 1 / 2 := fun r hr ↦ by
      by_contra hge
      exact (not_le_of_gt hr.2) (csInf_le ⟨a, fun _ h ↦ h.1.1⟩
        ⟨⟨hr.1, hr.2.le.trans htStar.1.2⟩, not_lt.mp hge⟩)
    have hle_tStar : ‖X tStar‖ ≤ R_state + 1 / 2 := by
      have : (𝓝[Ico a tStar] tStar).NeBot := by
        rw [nhdsWithin_Ico_eq_nhdsLT ha_lt]; infer_instance
      exact le_of_tendsto hX_cont.norm.continuousAt.continuousWithinAt
        (eventually_nhdsWithin_of_forall fun r hr ↦ (hbefore r hr).le)
    have hsub_ab : Icc a tStar ⊆ Icc a b := Icc_subset_Icc_right (htStar.1.2.trans hs.2)
    have hbd := hapriori p hp tStar (hsub_ab ⟨ha_lt.le, le_rfl⟩) X hXa fun r hr ↦ by
      have hXr : ‖X r‖ ≤ R_state + 1 / 2 :=
        hr.2.eq_or_lt.elim (fun h ↦ h ▸ hle_tStar) fun hlt ↦ (hbefore r ⟨hr.1, hlt⟩).le
      have hb1 : bump (p.1, X r) = 1 := bump.one_of_mem_closedBall <| by
        rw [mem_closedBall_zero_iff, Prod.norm_def]
        exact max_le (by dsimp [R_big]; linarith [(hW_param p hp).1, le_max_left R_param R_state])
          (by dsimp [R_big]; linarith [le_max_right R_param R_state])
      have hd := (hX_ode r (hsub_ab hr)).mono hsub_ab
      rwa [hb1, one_smul] at hd
    linarith [htStar.2]
  refine ⟨(hX_eq ⟨a, ht₀⟩).trans hXa, fun t ↦ ?_⟩
  have hb_t : bump (p.1, X t.1) = 1 := bump.one_of_mem_closedBall <| by
    rw [mem_closedBall_zero_iff, Prod.norm_def]
    exact max_le (by dsimp [R_big]; linarith [(hW_param p hp).1, le_max_left R_param R_state])
      (by dsimp [R_big]; linarith [hX_trapped t.1 t.2, le_max_right R_param R_state])
  have hd := hX_ode t.1 t.2; rw [hb_t, one_smul] at hd
  have hcon : EqOn (fun r ↦ Ψ p (projIcc a b hab r)) X (Icc a b) := fun s hs ↦ by
    dsimp only; rw [projIcc_of_mem hab hs, hX_eq ⟨s, hs⟩]
  exact (hd.congr hcon (hcon t.2)).congr_deriv (by rw [hX_eq t])

/-- Canonical compact-interval Lorenz-63 trajectory map `(θ, x_a) ↦ (t ↦ X(t))` in
`C(Set.Icc a b, ℝ³)`, defaulting to the constant path `x_a` outside the existence domain. -/
noncomputable def lorenzTrajMap (a b : ℝ) (p : ℝ³ × ℝ³) : C(Icc a b, ℝ³) :=
  @dite _ (∃ X : ℝ → ℝ³, X a = p.2 ∧ IsLorenzTrajectory p.1 (Icc a b) X)
    (Classical.propDecidable _)
    (fun h ↦ ⟨fun t ↦ h.choose t.1,
      ContinuousOn.domRestrict (fun s hs ↦ (h.choose_spec.2 s hs).continuousWithinAt)⟩)
    (fun _ ↦ ContinuousMap.const _ p.2)

lemma lorenzTrajMap_def (a b : ℝ) (p : ℝ³ × ℝ³) :
    lorenzTrajMap a b p =
      @dite _ (∃ X : ℝ → ℝ³, X a = p.2 ∧ IsLorenzTrajectory p.1 (Icc a b) X)
        (Classical.propDecidable _)
        (fun h ↦ ⟨fun t ↦ h.choose t.1,
          ContinuousOn.domRestrict (fun s hs ↦ (h.choose_spec.2 s hs).continuousWithinAt)⟩)
        (fun _ ↦ ContinuousMap.const _ p.2) := by rfl

/-- Evaluating `lorenzTrajMap a b (θ, x_a)` reproduces any Lorenz trajectory `X` on `[a, b]` with
`X a = x_a`. -/
theorem lorenzTrajMap_apply_of_isLorenzTrajectory {a b : ℝ} {θ x_a : ℝ³} {X : ℝ → ℝ³}
    (hXa : X a = x_a) (hX : IsLorenzTrajectory θ (Icc a b) X) (t : Icc a b) :
    lorenzTrajMap a b (θ, x_a) t = X t.1 := by
  rw [lorenzTrajMap_def]; split_ifs with h
  · exact eqOn_Icc_of_isLorenzTrajectory θ h.choose_spec.2 hX
      (h.choose_spec.1.trans hXa.symm) t.2
  · exact (h ⟨X, hXa, hX⟩).elim

/-- For `0 < σ` and `0 < β`, `lorenzTrajMap a b (θ, x_a)` agrees with the shifted forward
semigroup `t ↦ lorenzSemigroup θ (t - a) x_a` on `[a, b]`. -/
theorem lorenzTrajMap_apply_eq_lorenzSemigroup {a b : ℝ} {θ : ℝ³} (hσ : 0 < θ 0) (hβ : 0 < θ 2)
    (x_a : ℝ³) (t : Icc a b) :
    lorenzTrajMap a b (θ, x_a) t = lorenzSemigroup θ (t.1 - a) x_a := by
  refine lorenzTrajMap_apply_of_isLorenzTrajectory (X := fun s ↦ lorenzSemigroup θ (s - a) x_a)
    (by simp) (fun s hs ↦ ?_) t
  have hm : MapsTo (fun r : ℝ ↦ r - a) (Icc a b) (Ici 0) := fun _ hr ↦ sub_nonneg.mpr hr.1
  simpa [Function.comp_def] using (hasDerivWithinAt_lorenzSemigroup hσ hβ x_a
    (sub_nonneg.mpr hs.1)).scomp s ((hasDerivAt_id s).sub_const a).hasDerivWithinAt hm

/-- Openness of `{p : ℝ³ × ℝ³ | 0 < p.1 0 ∧ 0 < p.1 2}`. -/
theorem isOpen_lorenzPosParamProd : IsOpen {p : ℝ³ × ℝ³ | 0 < p.1 0 ∧ 0 < p.1 2} :=
  (isOpen_lt continuous_const
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp continuous_fst)).inter
    (isOpen_lt continuous_const
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_fst))

/-- Joint `C¹` smooth dependence of `(θ, x_a) ↦ lorenzTrajMap a b (θ, x_a)` into
`C(Set.Icc a b, ℝ³)` on `{p : ℝ³ × ℝ³ | 0 < p.1 0 ∧ 0 < p.1 2}`. -/
theorem contDiffOn_lorenzTrajMap {a b : ℝ} (hab : a ≤ b) :
    ContDiffOn ℝ 1 (lorenzTrajMap a b) {p : ℝ³ × ℝ³ | 0 < p.1 0 ∧ 0 < p.1 2} := by
  refine isOpen_lorenzPosParamProd.contDiffOn_iff.mpr fun p₀ hp₀ ↦ ?_
  let r : ℝ := min (p₀.1 0 / 2) (p₀.1 2 / 2); let W : Set (ℝ³ × ℝ³) := ball p₀.1 r ×ˢ ball p₀.2 1
  let R_param : ℝ := ‖p₀.1‖ + r; let C_shift : ℝ := 2 * R_param
  let m₀ : ℝ := min (p₀.1 0 / 2) (min 1 (p₀.1 2 / 4))
  have hm₀ : 0 < m₀ := lt_min (half_pos hp₀.1) (lt_min zero_lt_one (by linarith [hp₀.2]))
  have hRp_nn : 0 ≤ R_param := by dsimp [R_param, r]; positivity [hp₀.1.le, hp₀.2.le]
  have hCs_nn : 0 ≤ C_shift := by dsimp [C_shift]; positivity
  let R_state : ℝ := C_shift + Real.sqrt ((‖p₀.2‖ + 1 + C_shift) ^ 2 +
    R_param * C_shift ^ 2 / (2 * m₀))
  have hW_param : ∀ p ∈ W, ‖p.1‖ ≤ R_param ∧ ‖p.2‖ ≤ R_state := fun p hp ↦ by
    have hp1 : ‖p.1‖ ≤ R_param := by
      linarith [norm_le_norm_sub_add p.1 p₀.1, mem_ball_iff_norm.mp hp.1]
    have hp2 : ‖p.2‖ ≤ ‖p₀.2‖ + 1 := by
      linarith [norm_le_norm_sub_add p.2 p₀.2, mem_ball_iff_norm.mp hp.2]
    have hsq : ‖p₀.2‖ + 1 + C_shift ≤ Real.sqrt ((‖p₀.2‖ + 1 + C_shift) ^ 2 +
        R_param * C_shift ^ 2 / (2 * m₀)) :=
      (Real.sqrt_sq (by positivity)).symm.trans_le
        (Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity)))
    exact ⟨hp1, by dsimp [R_state]; linarith⟩
  have hapriori : ∀ p ∈ W, ∀ t₁ ∈ Icc a b, ∀ X : ℝ → ℝ³, X a = p.2 →
      (∀ s ∈ Icc a t₁, HasDerivWithinAt X (lorenzField p.1 (X s) + 0) (Icc a t₁) s) →
      ‖X t₁‖ ≤ R_state := by
    intro p hp t₁ ht₁ X hXa hX
    have hcoord (i : Fin 3) : |p.1 i - p₀.1 i| < r :=
      (coord_abs_le_norm (p.1 - p₀.1) i).trans_lt (mem_ball_iff_norm.mp hp.1)
    have hσ_ge : p₀.1 0 / 2 ≤ p.1 0 := by
      linarith [(abs_lt.mp (hcoord 0)).1, min_le_left (p₀.1 0 / 2) (p₀.1 2 / 2)]
    have hβ_ge : p₀.1 2 / 2 ≤ p.1 2 := by
      linarith [(abs_lt.mp (hcoord 2)).1, min_le_right (p₀.1 0 / 2) (p₀.1 2 / 2)]
    have hβ_le : p.1 2 ≤ R_param :=
      (le_abs_self _).trans ((coord_abs_le_norm p.1 2).trans (hW_param p hp).1)
    have h01_le : |p.1 0 + p.1 1| ≤ C_shift := by
      have hc0 := (coord_abs_le_norm p.1 0).trans (hW_param p hp).1
      have hc1 := (coord_abs_le_norm p.1 1).trans (hW_param p hp).1
      dsimp [C_shift]; linarith [abs_add_le (p.1 0) (p.1 1)]
    let c := vec3 0 0 (p.1 0 + p.1 1)
    have hc_norm : ‖c‖ = |p.1 0 + p.1 1| := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg _), norm_sq_eq_sum_coords]; simp [c]
    let V : ℝ → ℝ := fun s ↦ ‖X s - c‖ ^ 2
    let V' : ℝ → ℝ := fun s ↦ 2 * ⟪X s - c, lorenzField p.1 (X s)⟫
    have hXc : ContinuousOn X (Icc a t₁) := fun s hs ↦ (hX s hs).continuousWithinAt
    have hVd : ∀ s ∈ Ico a t₁, HasDerivWithinAt V (V' s) (Ici s) s := fun s hs ↦ by
      have hd := ((hX s (Ico_subset_Icc_self hs)).sub_const c).mono_of_mem_nhdsWithin
        (Filter.mem_of_superset (Icc_mem_nhdsGE hs.2) (Icc_subset_Icc_left hs.1))
      simpa using ODE.hasDerivWithinAt_norm_sq hd
    have hVle : ∀ s ∈ Ico a t₁, V' s ≤ -(2 * m₀) * V s + p.1 2 * (p.1 0 + p.1 1) ^ 2 :=
      fun s _ ↦ by
        have hinner : ⟪X s - c, lorenzField p.1 (X s)⟫ =
            -p.1 0 * (X s 0) ^ 2 - (X s 1) ^ 2 - (p.1 2 / 2) * (X s 2 - (p.1 0 + p.1 1)) ^ 2 -
              (p.1 2 / 2) * (X s 2) ^ 2 + (p.1 2 / 2) * (p.1 0 + p.1 1) ^ 2 := by
          rw [inner_eq_sum_coords]
          simp only [c, PiLp.sub_apply, vec3_zero_idx, vec3_one_idx, vec3_two_idx,
            lorenzField_apply_zero, lorenzField_apply_one, lorenzField_apply_two]; ring
        have hV_eq : V s = (X s 0) ^ 2 + (X s 1) ^ 2 + (X s 2 - (p.1 0 + p.1 1)) ^ 2 := by
          dsimp [V]; rw [norm_sq_eq_sum_coords]; simp [c]
        have hm0 : m₀ ≤ p.1 0 := (min_le_left _ _).trans hσ_ge
        have hm1 : m₀ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
        have hm2 : m₀ ≤ p.1 2 / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans
          (by linarith))
        dsimp [V']; rw [hinner, hV_eq]
        nlinarith [sq_nonneg (X s 0), sq_nonneg (X s 1), sq_nonneg (X s 2 - (p.1 0 + p.1 1)),
          sq_nonneg (X s 2), hβ_ge, hp₀.2]
    have hbd := le_affine_exp_Icc (V := V) ht₁.1 (by positivity : 0 < 2 * m₀)
      ((hXc.sub continuousOn_const).norm.pow 2) hVd hVle
    have hexp_le : Real.exp (-(2 * m₀) * (t₁ - a)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [ht₁.1, hm₀])
    have hVa_le : V a ≤ (‖p₀.2‖ + 1 + C_shift) ^ 2 := by
      dsimp [V]; rw [hXa]
      exact pow_le_pow_left₀ (norm_nonneg _) (by
        linarith [norm_sub_le p.2 c, norm_le_norm_sub_add p.2 p₀.2, mem_ball_iff_norm.mp hp.2,
          hc_norm, h01_le]) 2
    have hconst_le : p.1 2 * (p.1 0 + p.1 1) ^ 2 / (2 * m₀) ≤
        R_param * C_shift ^ 2 / (2 * m₀) := by
      refine div_le_div_of_nonneg_right (mul_le_mul hβ_le ?_ (sq_nonneg _) (by positivity))
        (by positivity)
      exact sq_le_sq.mpr (h01_le.trans (le_abs_self _))
    have hp12_nn : 0 ≤ p.1 2 := by linarith [hβ_ge, hp₀.2]
    have hcc_nn : 0 ≤ p.1 2 * (p.1 0 + p.1 1) ^ 2 / (2 * m₀) := by positivity
    have hVt₁ : ‖X t₁ - c‖ ≤ Real.sqrt ((‖p₀.2‖ + 1 + C_shift) ^ 2 +
        R_param * C_shift ^ 2 / (2 * m₀)) := by
      rw [← Real.sqrt_sq (norm_nonneg _)]; refine Real.sqrt_le_sqrt ?_
      have hterm1 : V a * Real.exp (-(2 * m₀) * (t₁ - a)) ≤ (‖p₀.2‖ + 1 + C_shift) ^ 2 :=
        (mul_le_of_le_one_right (sq_nonneg _) hexp_le).trans hVa_le
      have hterm2 : p.1 2 * (p.1 0 + p.1 1) ^ 2 / (2 * m₀) *
          (1 - Real.exp (-(2 * m₀) * (t₁ - a))) ≤ R_param * C_shift ^ 2 / (2 * m₀) :=
        (mul_le_of_le_one_right hcc_nn (by linarith [Real.exp_pos (-(2 * m₀) * (t₁ - a))])).trans
          hconst_le
      exact hbd.trans (add_le_add hterm1 hterm2)
    dsimp [R_state]; linarith [norm_le_norm_sub_add (X t₁) c, hc_norm, h01_le]
  obtain ⟨Ψ, hΨ_c1, hΨ_sol⟩ := exists_contDiff_cutoffPath_of_apriori contDiff_lorenzField hab
    continuousOn_const hRp_nn hW_param hapriori
  refine hΨ_c1.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_ball.prod isOpen_ball).mem_nhds ⟨mem_ball_self (lt_min (half_pos hp₀.1)
    (half_pos hp₀.2)), mem_ball_self zero_lt_one⟩] with p hp
  ext1 t
  have h0 : Ψ p (projIcc a b hab a) = p.2 := by simpa using (hΨ_sol p hp).1
  have h1 : ∀ s ∈ Icc a b, HasDerivWithinAt (fun r ↦ Ψ p (projIcc a b hab r))
      (lorenzField p.1 (Ψ p (projIcc a b hab s))) (Icc a b) s := fun s hs ↦ by
    simpa only [projIcc_of_mem hab hs, add_zero] using (hΨ_sol p hp).2 ⟨s, hs⟩
  rw [← Prod.eta p, lorenzTrajMap_apply_of_isLorenzTrajectory h0 h1 t, projIcc_of_mem hab t.2]

/-! ### 2. Well-Posedness and `C¹` Parameter Dependence of the Nudged System -/

/-- Open set of admissible trial parameters `θ̃` satisfying `0 < σ̃`, `0 < β̃`, and
`lorenzMuThreshold K θ̃ < μ`. -/
def nudgedAdmissibleOpen (K μ : ℝ) : Set ℝ³ :=
  {θTilde : ℝ³ | 0 < θTilde 0 ∧ 0 < θTilde 2 ∧ lorenzMuThreshold K θTilde < μ}

lemma nudgedAdmissibleOpen_def (K μ : ℝ) :
    nudgedAdmissibleOpen K μ =
      {θTilde : ℝ³ | 0 < θTilde 0 ∧ 0 < θTilde 2 ∧ lorenzMuThreshold K θTilde < μ} := by rfl

@[simp, grind =] lemma mem_nudgedAdmissibleOpen_iff {K μ : ℝ} {θTilde : ℝ³} :
    θTilde ∈ nudgedAdmissibleOpen K μ ↔
      0 < θTilde 0 ∧ 0 < θTilde 2 ∧ lorenzMuThreshold K θTilde < μ := by rfl

/-- `nudgedAdmissibleOpen K μ` is an open subset of `ℝ³`. -/
theorem isOpen_nudgedAdmissibleOpen (K μ : ℝ) : IsOpen (nudgedAdmissibleOpen K μ) := by
  let U₀ : Set ℝ³ := {θ : ℝ³ | 0 < θ 0 ∧ 0 < θ 2}
  have hU₀ : IsOpen U₀ :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).inter
      (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)
  have hc (i : Fin 3) : ContinuousOn (fun θ : ℝ³ ↦ θ i) U₀ :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousOn
  have hmu : ContinuousOn (lorenzMuThreshold K) U₀ :=
    ((((((hc 0).add (hc 1)).abs.add continuousOn_const).pow 2).add
      (continuousOn_const.div (hc 2) fun θ hθ ↦ hθ.2.ne')).add continuousOn_const).sub (hc 0)
      |>.congr fun θ _ ↦ lorenzMuThreshold_def K θ
  rw [show nudgedAdmissibleOpen K μ = {θ ∈ U₀ | lorenzMuThreshold K θ < μ} by
    ext θ; simp [nudgedAdmissibleOpen_def, U₀, and_assoc]]
  exact hmu.isOpen_inter_preimage hU₀ (isOpen_Iio (a := μ))

private lemma young_beta_quad (a b β : ℝ) (hβ : 0 < β) : a * b ≤ a ^ 2 / β + β / 4 * b ^ 2 := by
  set s := Real.sqrt β
  have hs : s ≠ 0 := (Real.sqrt_pos.mpr hβ).ne'
  have hsq : s ^ 2 = β := Real.sq_sqrt hβ.le
  have hmul : (a / s) * (s * b) = a * b := by field_simp [hs]
  have h : 0 ≤ a ^ 2 / s ^ 2 - (a / s) * (s * b) + s ^ 2 / 4 * b ^ 2 := by
    linarith [sq_nonneg (a / s - s * b / 2),
      show (a / s - s * b / 2) ^ 2 = a ^ 2 / s ^ 2 - (a / s) * (s * b) + s ^ 2 / 4 * b ^ 2 by ring]
  rw [hsq, hmul] at h
  linarith

private lemma young_abs_quad {u v w : ℝ} (hu : |u| ≤ w) {β' : ℝ} (hβ' : 0 < β') :
    u * v ≤ w ^ 2 / β' + β' / 4 * v ^ 2 := by
  have h1 : u * v ≤ w * |v| := (le_abs_self _).trans <| by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hu (abs_nonneg v)
  have hy := young_beta_quad w |v| β' hβ'; rw [sq_abs] at hy; linarith

/-- Quadratic Lyapunov a priori bound along any `x`-nudged Lorenz trajectory on `[0, t₁]`. -/
theorem nudgedLorenz_lyapunov_bound_Icc {K μ t₁ : ℝ} {θTilde : ℝ³} {xObs : ℝ → ℝ}
    {X : ℝ → ℝ³} (ht₁ : 0 ≤ t₁) (hObs_bd : ∀ t ∈ Icc 0 t₁, |xObs t| ≤ K)
    (hβ : 0 < θTilde 2) (hμ : lorenzMuThreshold K θTilde < μ)
    (hX : IsNudgedLorenzTrajectory θTilde μ xObs (Icc 0 t₁) X) :
    let c := min (1 / 4) (θTilde 2); let C := μ ^ 2 * θTilde 2 / 4
    ‖X t₁‖ ^ 2 ≤ ‖X 0‖ ^ 2 * Real.exp (-2 * c * t₁) + (C / c) * (1 - Real.exp (-2 * c * t₁)) ∧
      ‖X t₁‖ ^ 2 ≤ ‖X 0‖ ^ 2 + C / c := by
  intro c C
  have hc_pos : 0 < c := lt_min (by norm_num) hβ
  let V : ℝ → ℝ := fun s ↦ (1 / 2) * ‖X s‖ ^ 2
  let V' : ℝ → ℝ := fun s ↦ ⟪X s, nudgedLorenzField θTilde μ xObs s (X s)⟫
  have hXc : ContinuousOn X (Icc 0 t₁) := fun s hs ↦ (hX s hs).continuousWithinAt
  have hVd : ∀ s ∈ Ico 0 t₁, HasDerivWithinAt V (V' s) (Ici s) s := fun s hs ↦ by
    have hd := (hX s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Icc_mem_nhdsGE hs.2) (Icc_subset_Icc_left hs.1))
    exact ((ODE.hasDerivWithinAt_norm_sq hd).const_mul (1 / 2)).congr_deriv (by dsimp [V']; ring)
  have hVle : ∀ s ∈ Ico 0 t₁, V' s ≤ -(2 * c) * V s + C := fun s hs ↦ by
    have hK : 0 ≤ K := (abs_nonneg (xObs 0)).trans (hObs_bd 0 ⟨le_rfl, ht₁⟩)
    have hinner : V' s = -(θTilde 0 + μ) * (X s 0) ^ 2 - (X s 1) ^ 2 - θTilde 2 * (X s 2) ^ 2 +
        (θTilde 0 + θTilde 1) * X s 0 * X s 1 + μ * xObs s * X s 0 := by
      dsimp [V']; rw [inner_eq_sum_coords]
      simp only [nudgedLorenzField_apply_zero, nudgedLorenzField_apply_one,
        nudgedLorenzField_apply_two]; ring
    have hy1 := young_abs_quad (u := (θTilde 0 + θTilde 1) * X s 0) (v := X s 1)
      (w := (|θTilde 0 + θTilde 1| + K) * |X s 0|) (β' := 1) (by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)) zero_lt_one
    rw [div_one, mul_pow, sq_abs] at hy1
    have hy2 := young_abs_quad (u := xObs s * X s 0) (v := μ) (w := K * |X s 0|)
      (β' := θTilde 2) (by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hObs_bd s (Ico_subset_Icc_self hs)) (abs_nonneg _)) hβ
    rw [mul_pow, sq_abs, mul_div_right_comm,
      show xObs s * X s 0 * μ = μ * xObs s * X s 0 by ring,
      show θTilde 2 / 4 * μ ^ 2 = C by dsimp [C]; ring] at hy2
    have hmu_gap : 1 / 4 ≤ θTilde 0 + μ - (|θTilde 0 + θTilde 1| + K) ^ 2 - K ^ 2 / θTilde 2 := by
      rw [lorenzMuThreshold_def] at hμ; linarith
    have hc1 : c ≤ 1 / 4 := min_le_left _ _; have hc2 : c ≤ θTilde 2 := min_le_right _ _
    have hX0_tot : (-(θTilde 0 + μ) + (|θTilde 0 + θTilde 1| + K) ^ 2 + K ^ 2 / θTilde 2 + c) *
        (X s 0) ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
    have hX1_tot : (c - 3 / 4) * (X s 1) ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
    have hX2_tot : (c - θTilde 2) * (X s 2) ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
    have hV_eq : 2 * V s = (X s 0) ^ 2 + (X s 1) ^ 2 + (X s 2) ^ 2 := by
      dsimp [V]; rw [norm_sq_eq_sum_coords]; ring
    have hsum : -(2 * c) * V s = -c * (X s 0) ^ 2 - c * (X s 1) ^ 2 - c * (X s 2) ^ 2 := by
      calc -(2 * c) * V s = -c * (2 * V s) := by ring
        _ = -c * (X s 0) ^ 2 - c * (X s 1) ^ 2 - c * (X s 2) ^ 2 := by rw [hV_eq]; ring
    rw [hinner, hsum]
    linarith [hy1, hy2, hX0_tot, hX1_tot, hX2_tot]
  have hbd := le_affine_exp_Icc (V := V) ht₁ (by positivity : 0 < 2 * c)
    (continuousOn_const.mul (hXc.norm.pow 2)) hVd hVle
  dsimp only [V] at hbd
  rw [sub_zero, show -(2 * c) * t₁ = -2 * c * t₁ by ring,
    show C / (2 * c) = (1 / 2) * (C / c) by ring] at hbd
  have hexp_le : Real.exp (-2 * c * t₁) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [ht₁, hc_pos])
  have h1 : ‖X t₁‖ ^ 2 ≤ ‖X 0‖ ^ 2 * Real.exp (-2 * c * t₁) +
      (C / c) * (1 - Real.exp (-2 * c * t₁)) := by linarith
  refine ⟨h1, ?_⟩
  have hterm1 : ‖X 0‖ ^ 2 * Real.exp (-2 * c * t₁) ≤ ‖X 0‖ ^ 2 :=
    mul_le_of_le_one_right (sq_nonneg _) hexp_le
  have hCc_nn : 0 ≤ C / c := div_nonneg (by dsimp [C]; positivity) hc_pos.le
  have hterm2 : (C / c) * (1 - Real.exp (-2 * c * t₁)) ≤ C / c :=
    mul_le_of_le_one_right hCc_nn (by linarith [Real.exp_pos (-2 * c * t₁)])
  linarith

/-- Canonical path-valued solution `t ↦ X̃(t; θ̃)` of the `x`-nudged Lorenz-63 system in
`C(Set.Icc 0 (τ + T), ℝ³)` starting at `xTilde₀`. -/
noncomputable def nudgedLorenzPath (xObs : ℝ → ℝ) (τ T μ : ℝ) (xTilde₀ θTilde : ℝ³) :
    C(Icc 0 (τ + T), ℝ³) :=
  @dite _ (∃ X : ℝ → ℝ³, X 0 = xTilde₀ ∧
      IsNudgedLorenzTrajectory θTilde μ xObs (Icc 0 (τ + T)) X)
    (Classical.propDecidable _)
    (fun h ↦ ⟨fun t ↦ h.choose t.1,
      ContinuousOn.domRestrict (fun s hs ↦ (h.choose_spec.2 s hs).continuousWithinAt)⟩)
    (fun _ ↦ ContinuousMap.const _ xTilde₀)

lemma nudgedLorenzPath_def (xObs : ℝ → ℝ) (τ T μ : ℝ) (xTilde₀ θTilde : ℝ³) :
    nudgedLorenzPath xObs τ T μ xTilde₀ θTilde =
      @dite _ (∃ X : ℝ → ℝ³, X 0 = xTilde₀ ∧
          IsNudgedLorenzTrajectory θTilde μ xObs (Icc 0 (τ + T)) X)
        (Classical.propDecidable _)
        (fun h ↦ ⟨fun t ↦ h.choose t.1,
          ContinuousOn.domRestrict (fun s hs ↦ (h.choose_spec.2 s hs).continuousWithinAt)⟩)
        (fun _ ↦ ContinuousMap.const _ xTilde₀) := by rfl

@[simp, grind =] theorem nudgedLorenzPath_zero (xObs : ℝ → ℝ) {τ T : ℝ}
    (h0 : (0 : ℝ) ∈ Icc 0 (τ + T)) (μ : ℝ) (xTilde₀ θTilde : ℝ³) :
    nudgedLorenzPath xObs τ T μ xTilde₀ θTilde ⟨0, h0⟩ = xTilde₀ := by
  rw [nudgedLorenzPath_def]; split_ifs with h
  · exact h.choose_spec.1
  · rfl

/-- Evaluating `nudgedLorenzPath` reproduces any `x`-nudged Lorenz trajectory `X` on
`[0, τ + T]` with `X 0 = xTilde₀`. -/
theorem nudgedLorenzPath_apply_of_isNudgedLorenzTrajectory {xObs : ℝ → ℝ} {τ T μ : ℝ}
    {xTilde₀ θTilde : ℝ³} {X : ℝ → ℝ³} (hX0 : X 0 = xTilde₀)
    (hX : IsNudgedLorenzTrajectory θTilde μ xObs (Icc 0 (τ + T)) X) (t : Icc 0 (τ + T)) :
    nudgedLorenzPath xObs τ T μ xTilde₀ θTilde t = X t.1 := by
  rw [nudgedLorenzPath_def]; split_ifs with h
  · exact eqOn_Icc_nudged θTilde μ xObs h.choose_spec.2 hX
      (h.choose_spec.1.trans hX0.symm) t.2
  · exact (h ⟨X, hX0, hX⟩).elim

/-- Total `ℝ → ℝ³` extension of `nudgedLorenzPath` via endpoint clamping outside `[0, τ + T]`. -/
noncomputable def nudgedLorenzFunc (xObs : ℝ → ℝ) (τ T μ : ℝ) (xTilde₀ θTilde : ℝ³) (t : ℝ) :
    ℝ³ :=
  @dite _ (0 ≤ τ + T) (Classical.propDecidable _)
    (fun h ↦ nudgedLorenzPath xObs τ T μ xTilde₀ θTilde (projIcc 0 (τ + T) h t))
    (fun _ ↦ xTilde₀)

lemma nudgedLorenzFunc_def (xObs : ℝ → ℝ) (τ T μ : ℝ) (xTilde₀ θTilde : ℝ³) (t : ℝ) :
    nudgedLorenzFunc xObs τ T μ xTilde₀ θTilde t =
      @dite _ (0 ≤ τ + T) (Classical.propDecidable _)
        (fun h ↦ nudgedLorenzPath xObs τ T μ xTilde₀ θTilde (projIcc 0 (τ + T) h t))
        (fun _ ↦ xTilde₀) := by rfl

@[simp, grind =] lemma nudgedLorenzFunc_coe (xObs : ℝ → ℝ) (τ T μ : ℝ) (xTilde₀ θTilde : ℝ³)
    (t : Icc 0 (τ + T)) :
    nudgedLorenzFunc xObs τ T μ xTilde₀ θTilde t.1 =
      nudgedLorenzPath xObs τ T μ xTilde₀ θTilde t := by
  rw [nudgedLorenzFunc_def]; split_ifs with h'
  · simp [projIcc_of_mem h' t.2]
  · exact (h' (t.2.1.trans t.2.2)).elim

lemma nudgedLorenzFunc_of_mem (xObs : ℝ → ℝ) {τ T : ℝ} (μ : ℝ) (xTilde₀ θTilde : ℝ³) {t : ℝ}
    (ht : t ∈ Icc 0 (τ + T)) :
    nudgedLorenzFunc xObs τ T μ xTilde₀ θTilde t =
      nudgedLorenzPath xObs τ T μ xTilde₀ θTilde ⟨t, ht⟩ :=
  nudgedLorenzFunc_coe xObs τ T μ xTilde₀ θTilde ⟨t, ht⟩

@[simp, grind =] theorem nudgedLorenzFunc_zero (xObs : ℝ → ℝ) (τ T μ : ℝ)
    (xTilde₀ θTilde : ℝ³) : nudgedLorenzFunc xObs τ T μ xTilde₀ θTilde 0 = xTilde₀ := by
  rw [nudgedLorenzFunc_def]; split_ifs with h
  · simp
  · rfl

theorem continuous_nudgedLorenzFunc (xObs : ℝ → ℝ) (τ T μ : ℝ) (xTilde₀ θTilde : ℝ³) :
    Continuous (nudgedLorenzFunc xObs τ T μ xTilde₀ θTilde) := by
  by_cases h : 0 ≤ τ + T
  · refine ((nudgedLorenzPath xObs τ T μ xTilde₀ θTilde).continuous.comp
      (continuous_projIcc (h := h))).congr fun t ↦ ?_
    simp [nudgedLorenzFunc_def, h]
  · refine (continuous_const (y := xTilde₀)).congr fun t ↦ ?_
    simp [nudgedLorenzFunc_def, h]

private lemma exists_sol_and_contDiffAt_nudgedLorenzPath {xObs : ℝ → ℝ} {τ T K μ : ℝ}
    (hab : 0 ≤ τ + T) (hxObs : ContinuousOn xObs (Icc 0 (τ + T)))
    (hObs_bd : ∀ t ∈ Icc 0 (τ + T), |xObs t| ≤ K) {x₀ θ₀ : ℝ³}
    (hθ₀ : θ₀ ∈ nudgedAdmissibleOpen K μ) :
    (IsNudgedLorenzTrajectory θ₀ μ xObs (Icc 0 (τ + T)) (nudgedLorenzFunc xObs τ T μ x₀ θ₀)) ∧
    ContDiffAt ℝ 1 (fun q : ℝ³ × ℝ³ ↦ nudgedLorenzPath xObs τ T μ q.1 q.2) (x₀, θ₀) := by
  let r : ℝ := min (θ₀ 0 / 2) (θ₀ 2 / 2)
  let V₀ : Set ℝ³ := ball θ₀ r ∩ nudgedAdmissibleOpen K μ
  let W : Set (ℝ³ × ℝ³) := V₀ ×ˢ ball x₀ 1
  let R_param : ℝ := ‖θ₀‖ + r; let c₀ : ℝ := min (1 / 4) (θ₀ 2 / 2)
  have hc₀ : 0 < c₀ := lt_min (by norm_num) (half_pos hθ₀.2.1)
  have hRp_nn : 0 ≤ R_param := by dsimp [R_param, r]; positivity [hθ₀.1.le, hθ₀.2.1.le]
  let C₀ : ℝ := μ ^ 2 * R_param / 4; let R_state : ℝ := Real.sqrt ((‖x₀‖ + 1) ^ 2 + C₀ / c₀)
  have hC₀_nn : 0 ≤ C₀ := by dsimp [C₀]; positivity
  have hW_param : ∀ p ∈ W, ‖p.1‖ ≤ R_param ∧ ‖p.2‖ ≤ R_state := fun p hp ↦ by
    have hp1 : ‖p.1‖ ≤ R_param := by
      linarith [norm_le_norm_sub_add p.1 θ₀, mem_ball_iff_norm.mp hp.1.1]
    have hp2 : ‖p.2‖ ≤ ‖x₀‖ + 1 := by
      linarith [norm_le_norm_sub_add p.2 x₀, mem_ball_iff_norm.mp hp.2]
    have hsq : ‖x₀‖ + 1 ≤ R_state := (Real.sqrt_sq (by positivity)).symm.trans_le
      (Real.sqrt_le_sqrt (le_add_of_nonneg_right (div_nonneg hC₀_nn hc₀.le)))
    exact ⟨hp1, hp2.trans hsq⟩
  have hw_cont : ContinuousOn (fun t ↦ vec3 (μ * xObs t) 0 0) (Icc 0 (τ + T)) := by
    simp_rw [vec3_eq_sum_single', zero_smul, add_zero]
    exact (continuousOn_const.mul hxObs).smul continuousOn_const
  have hapriori : ∀ p ∈ W, ∀ t₁ ∈ Icc 0 (τ + T), ∀ X : ℝ → ℝ³, X 0 = p.2 →
      (∀ s ∈ Icc 0 t₁, HasDerivWithinAt X
        (nudgedAutPart μ (p.1, X s) + vec3 (μ * xObs s) 0 0) (Icc 0 t₁) s) →
      ‖X t₁‖ ≤ R_state := by
    intro p hp t₁ ht₁ X hX0 hX
    have hlyap := (nudgedLorenz_lyapunov_bound_Icc ht₁.1
      (fun s hs ↦ hObs_bd s (Icc_subset_Icc_right ht₁.2 hs)) hp.1.2.2.1 hp.1.2.2.2
      (fun s hs ↦ by simpa only [nudgedAutPart_add_forcing] using hX s hs)).2
    have hθ2_ge : θ₀ 2 / 2 ≤ p.1 2 := by
      have hi := (coord_abs_le_norm (p.1 - θ₀) 2).trans_lt (mem_ball_iff_norm.mp hp.1.1)
      have hlt := (abs_lt.mp hi).1
      rw [PiLp.sub_apply] at hlt
      linarith [min_le_right (θ₀ 0 / 2) (θ₀ 2 / 2)]
    have hβ_le : p.1 2 ≤ R_param :=
      (le_abs_self _).trans ((coord_abs_le_norm p.1 2).trans (hW_param p hp).1)
    have hdiv_le := div_le_div₀ hC₀_nn (show μ ^ 2 * p.1 2 / 4 ≤ C₀ by
      dsimp [C₀]; nlinarith [sq_nonneg μ]) hc₀ (min_le_min le_rfl hθ2_ge)
    have hx_le : ‖X 0‖ ^ 2 ≤ (‖x₀‖ + 1) ^ 2 := by
      rw [hX0]; exact sq_le_sq' (by linarith [norm_nonneg p.2, norm_nonneg x₀])
        (by linarith [norm_le_norm_sub_add p.2 x₀, mem_ball_iff_norm.mp hp.2])
    rw [← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt (hlyap.trans (add_le_add hx_le hdiv_le))
  obtain ⟨Ψ, hΨ_c1, hΨ_sol⟩ := exists_contDiff_cutoffPath_of_apriori (contDiff_nudgedAutPart μ)
    hab hw_cont hRp_nn hW_param hapriori
  have hagree : ∀ p ∈ W, nudgedLorenzPath xObs τ T μ p.2 p.1 = Ψ p := fun p hp ↦ by
    ext1 t
    have h0 : Ψ p (projIcc 0 (τ + T) hab 0) = p.2 := by simpa using (hΨ_sol p hp).1
    have hderiv : IsNudgedLorenzTrajectory p.1 μ xObs (Icc 0 (τ + T))
        (fun s ↦ Ψ p (projIcc 0 (τ + T) hab s)) := fun s hs ↦ by
      simpa only [projIcc_of_mem hab hs, nudgedAutPart_add_forcing] using (hΨ_sol p hp).2 ⟨s, hs⟩
    rw [nudgedLorenzPath_apply_of_isNudgedLorenzTrajectory h0 hderiv t, projIcc_of_mem hab t.2]
  have hθ₀_V₀ : θ₀ ∈ V₀ := ⟨mem_ball_self (lt_min (half_pos hθ₀.1) (half_pos hθ₀.2.1)), hθ₀⟩
  have hp₀W : (θ₀, x₀) ∈ W := ⟨hθ₀_V₀, mem_ball_self zero_lt_one⟩
  have htraj₀ : IsNudgedLorenzTrajectory θ₀ μ xObs (Icc 0 (τ + T))
      (nudgedLorenzFunc xObs τ T μ x₀ θ₀) := fun s hs ↦ by
    have hd : HasDerivWithinAt (fun r ↦ Ψ (θ₀, x₀) (projIcc 0 (τ + T) hab r))
        (nudgedLorenzField θ₀ μ xObs s (Ψ (θ₀, x₀) ⟨s, hs⟩)) (Icc 0 (τ + T)) s := by
      simpa only [nudgedAutPart_add_forcing] using (hΨ_sol (θ₀, x₀) hp₀W).2 ⟨s, hs⟩
    have heq : EqOn (nudgedLorenzFunc xObs τ T μ x₀ θ₀)
        (fun r ↦ Ψ (θ₀, x₀) (projIcc 0 (τ + T) hab r)) (Icc 0 (τ + T)) := fun r hr ↦ by
      dsimp only
      rw [nudgedLorenzFunc_of_mem xObs μ x₀ θ₀ hr, hagree (θ₀, x₀) hp₀W, projIcc_of_mem hab hr]
    exact (hd.congr heq (heq hs)).congr_deriv (by
      have := heq hs; dsimp only at this; rw [projIcc_of_mem hab hs] at this; rw [this])
  refine ⟨htraj₀, (hΨ_c1.comp (contDiff_snd.prodMk contDiff_fst)).contDiffAt.congr_of_eventuallyEq
    ?_⟩
  filter_upwards [(isOpen_ball.prod (isOpen_ball.inter (isOpen_nudgedAdmissibleOpen K μ))).mem_nhds
    ⟨mem_ball_self zero_lt_one, hθ₀_V₀⟩] with q hq
  exact hagree (q.2, q.1) ⟨hq.2, hq.1⟩

/-- Joint `C¹` smooth dependence of `(x̃₀, θ̃) ↦ nudgedLorenzPath xObs τ T μ x̃₀ θ̃` on
`univ ×ˢ nudgedAdmissibleOpen K μ`. -/
theorem contDiffOn_nudgedLorenzPath_init_param_admissibleOpen {xObs : ℝ → ℝ} {τ T K μ : ℝ}
    (hab : 0 ≤ τ + T) (hxObs : ContinuousOn xObs (Icc 0 (τ + T)))
    (hObs_bd : ∀ t ∈ Icc 0 (τ + T), |xObs t| ≤ K) :
    ContDiffOn ℝ 1 (fun q : ℝ³ × ℝ³ ↦ nudgedLorenzPath xObs τ T μ q.1 q.2)
      (univ ×ˢ nudgedAdmissibleOpen K μ) :=
  (isOpen_univ.prod (isOpen_nudgedAdmissibleOpen K μ)).contDiffOn_iff.mpr fun _ hq ↦
    (exists_sol_and_contDiffAt_nudgedLorenzPath hab hxObs hObs_bd hq.2).2

/-- `C¹` smooth dependence of `θ̃ ↦ nudgedLorenzPath xObs τ T μ x̃₀ θ̃` on
`nudgedAdmissibleOpen K μ`. -/
theorem contDiffOn_nudgedLorenzPath_admissibleOpen {xObs : ℝ → ℝ} {τ T K μ : ℝ}
    (hab : 0 ≤ τ + T) (hxObs : ContinuousOn xObs (Icc 0 (τ + T)))
    (hObs_bd : ∀ t ∈ Icc 0 (τ + T), |xObs t| ≤ K) (xTilde₀ : ℝ³) :
    ContDiffOn ℝ 1 (nudgedLorenzPath xObs τ T μ xTilde₀) (nudgedAdmissibleOpen K μ) :=
  (contDiffOn_nudgedLorenzPath_init_param_admissibleOpen hab hxObs hObs_bd).comp
    (contDiffOn_const.prodMk contDiffOn_id) fun _ hθ ↦ ⟨mem_univ xTilde₀, hθ⟩

/-- On any admissible parameter `θ̃ ∈ nudgedAdmissibleOpen K μ`, `nudgedLorenzFunc` solves the
`x`-nudged Lorenz-63 system on `[0, τ + T]`. -/
theorem isNudgedLorenzTrajectory_nudgedLorenzFunc {xObs : ℝ → ℝ} {τ T K μ : ℝ}
    (hab : 0 ≤ τ + T) (hxObs : ContinuousOn xObs (Icc 0 (τ + T)))
    (hObs_bd : ∀ t ∈ Icc 0 (τ + T), |xObs t| ≤ K) (xTilde₀ : ℝ³) {θTilde : ℝ³}
    (hθ : θTilde ∈ nudgedAdmissibleOpen K μ) :
    IsNudgedLorenzTrajectory θTilde μ xObs (Icc 0 (τ + T))
      (nudgedLorenzFunc xObs τ T μ xTilde₀ θTilde) :=
  (exists_sol_and_contDiffAt_nudgedLorenzPath hab hxObs hObs_bd hθ).1

/-- Existence and uniqueness of the `x`-nudged Lorenz-63 trajectory on `[0, τ + T]` for every
trial parameter `θ̃ ∈ U`, represented on `[0, τ + T]` by `nudgedLorenzPath`. -/
theorem existsUnique_nudgedLorenz_Icc {xObs : ℝ → ℝ} {τ T K μ : ℝ} {U : Set ℝ³}
    (hτ : 0 ≤ τ) (hT : 0 < T) (hxObs : ContinuousOn xObs (Icc 0 (τ + T)))
    (hObs_bd : ∀ t ∈ Icc 0 (τ + T), |xObs t| ≤ K)
    (hU_pos : ∀ θTilde ∈ U, 0 < θTilde 0 ∧ 0 < θTilde 2)
    (hU_mu : ∀ θTilde ∈ U, lorenzMuThreshold K θTilde < μ)
    (xTilde₀ : ℝ³) {θTilde : ℝ³} (hθ : θTilde ∈ U) :
    (nudgedLorenzFunc xObs τ T μ xTilde₀ θTilde 0 = xTilde₀ ∧
      IsNudgedLorenzTrajectory θTilde μ xObs (Icc 0 (τ + T))
        (nudgedLorenzFunc xObs τ T μ xTilde₀ θTilde)) ∧
    ∀ X : ℝ → ℝ³, X 0 = xTilde₀ →
      IsNudgedLorenzTrajectory θTilde μ xObs (Icc 0 (τ + T)) X →
      EqOn X (nudgedLorenzFunc xObs τ T μ xTilde₀ θTilde) (Icc 0 (τ + T)) := by
  have htraj := isNudgedLorenzTrajectory_nudgedLorenzFunc (add_nonneg hτ hT.le) hxObs hObs_bd
    xTilde₀ ⟨(hU_pos θTilde hθ).1, (hU_pos θTilde hθ).2, hU_mu θTilde hθ⟩
  have hinit := nudgedLorenzFunc_zero xObs τ T μ xTilde₀ θTilde
  exact ⟨⟨hinit, htraj⟩, fun X hX0 hX ↦
    eqOn_Icc_nudged θTilde μ xObs hX htraj (hX0.trans hinit.symm)⟩

/-- Joint continuity of `(x̃₀, θ̃) ↦ nudgedLorenzPath xObs τ T μ x̃₀ θ̃` on `ℝ³ ×ˢ U` into
`C(Set.Icc 0 (τ + T), ℝ³)`. -/
theorem continuousOn_nudgedLorenzPath_init_param {xObs : ℝ → ℝ} {τ T K μ : ℝ} {U : Set ℝ³}
    (hτ : 0 ≤ τ) (hT : 0 < T) (hxObs : ContinuousOn xObs (Icc 0 (τ + T)))
    (hObs_bd : ∀ t ∈ Icc 0 (τ + T), |xObs t| ≤ K)
    (hU_pos : ∀ θTilde ∈ U, 0 < θTilde 0 ∧ 0 < θTilde 2)
    (hU_mu : ∀ θTilde ∈ U, lorenzMuThreshold K θTilde < μ) :
    ContinuousOn (fun q : ℝ³ × ℝ³ ↦ nudgedLorenzPath xObs τ T μ q.1 q.2) (univ ×ˢ U) := by
  exact ((contDiffOn_nudgedLorenzPath_init_param_admissibleOpen (add_nonneg hτ hT.le) hxObs
    hObs_bd).continuousOn).mono (prod_mono_right fun θ hθ ↦
      ⟨(hU_pos θ hθ).1, (hU_pos θ hθ).2, hU_mu θ hθ⟩)

/-- Coordinate partial-derivative path `∂_{θ̃_j} X̃(·; θ̃)` in `C(Set.Icc 0 (τ + T), ℝ³)`. -/
noncomputable def nudgedSensitivityPath (xObs : ℝ → ℝ) (τ T μ : ℝ) (xTilde₀ θTilde : ℝ³)
    (j : Fin 3) : C(Icc 0 (τ + T), ℝ³) :=
  fderiv ℝ (nudgedLorenzPath xObs τ T μ xTilde₀) θTilde (EuclideanSpace.single j 1)

lemma nudgedSensitivityPath_def (xObs : ℝ → ℝ) (τ T μ : ℝ) (xTilde₀ θTilde : ℝ³) (j : Fin 3) :
    nudgedSensitivityPath xObs τ T μ xTilde₀ θTilde j =
      fderiv ℝ (nudgedLorenzPath xObs τ T μ xTilde₀) θTilde
        (EuclideanSpace.single j 1) := by rfl

/-- Total `ℝ → ℝ³` extension of `nudgedSensitivityPath` via endpoint clamping outside
`[0, τ + T]`. -/
noncomputable def nudgedSensitivityFunc (xObs : ℝ → ℝ) (τ T μ : ℝ) (xTilde₀ θTilde : ℝ³)
    (j : Fin 3) (t : ℝ) : ℝ³ :=
  @dite _ (0 ≤ τ + T) (Classical.propDecidable _)
    (fun h ↦ nudgedSensitivityPath xObs τ T μ xTilde₀ θTilde j (projIcc 0 (τ + T) h t))
    (fun _ ↦ 0)

lemma nudgedSensitivityFunc_def (xObs : ℝ → ℝ) (τ T μ : ℝ) (xTilde₀ θTilde : ℝ³) (j : Fin 3)
    (t : ℝ) :
    nudgedSensitivityFunc xObs τ T μ xTilde₀ θTilde j t =
      @dite _ (0 ≤ τ + T) (Classical.propDecidable _)
        (fun h ↦ nudgedSensitivityPath xObs τ T μ xTilde₀ θTilde j (projIcc 0 (τ + T) h t))
        (fun _ ↦ 0) := by rfl

@[simp, grind =] lemma nudgedSensitivityFunc_coe (xObs : ℝ → ℝ) (τ T μ : ℝ)
    (xTilde₀ θTilde : ℝ³) (j : Fin 3) (t : Icc 0 (τ + T)) :
    nudgedSensitivityFunc xObs τ T μ xTilde₀ θTilde j t.1 =
      nudgedSensitivityPath xObs τ T μ xTilde₀ θTilde j t := by
  rw [nudgedSensitivityFunc_def]; split_ifs with h'
  · simp [projIcc_of_mem h' t.2]
  · exact (h' (t.2.1.trans t.2.2)).elim

lemma nudgedSensitivityFunc_of_mem (xObs : ℝ → ℝ) {τ T : ℝ} (μ : ℝ) (xTilde₀ θTilde : ℝ³)
    (j : Fin 3) {t : ℝ} (ht : t ∈ Icc 0 (τ + T)) :
    nudgedSensitivityFunc xObs τ T μ xTilde₀ θTilde j t =
      nudgedSensitivityPath xObs τ T μ xTilde₀ θTilde j ⟨t, ht⟩ :=
  nudgedSensitivityFunc_coe xObs τ T μ xTilde₀ θTilde j ⟨t, ht⟩

theorem continuous_nudgedSensitivityFunc (xObs : ℝ → ℝ) (τ T μ : ℝ) (xTilde₀ θTilde : ℝ³)
    (j : Fin 3) : Continuous (nudgedSensitivityFunc xObs τ T μ xTilde₀ θTilde j) := by
  by_cases h : 0 ≤ τ + T
  · refine ((nudgedSensitivityPath xObs τ T μ xTilde₀ θTilde j).continuous.comp
      (continuous_projIcc (h := h))).congr fun t ↦ ?_
    simp [nudgedSensitivityFunc_def, h]
  · refine (continuous_const (y := (0 : ℝ³))).congr fun t ↦ ?_
    simp [nudgedSensitivityFunc_def, h]

/-- `C¹` smooth parameter dependence of `θ̃ ↦ nudgedLorenzPath xObs τ T μ x̃₀ θ̃` on an open
neighborhood `V_open ⊇ U` into `C(Set.Icc 0 (τ + T), ℝ³)`, ensuring existence and continuity of
all three parameter partial derivative trajectories on `[0, τ + T]`. -/
theorem contDiffOn_nudgedLorenzPath_param {xObs : ℝ → ℝ} {τ T K μ : ℝ} {U : Set ℝ³}
    (hτ : 0 ≤ τ) (hT : 0 < T) (hxObs : ContinuousOn xObs (Icc 0 (τ + T)))
    (hObs_bd : ∀ t ∈ Icc 0 (τ + T), |xObs t| ≤ K)
    (hU_pos : ∀ θTilde ∈ U, 0 < θTilde 0 ∧ 0 < θTilde 2)
    (hU_mu : ∀ θTilde ∈ U, lorenzMuThreshold K θTilde < μ) (xTilde₀ : ℝ³) :
    ∃ V_open : Set ℝ³, IsOpen V_open ∧ U ⊆ V_open ∧
      ContDiffOn ℝ 1 (nudgedLorenzPath xObs τ T μ xTilde₀) V_open ∧
      ∀ θTilde ∈ V_open, DifferentiableAt ℝ (nudgedLorenzPath xObs τ T μ xTilde₀) θTilde ∧
        ∀ j : Fin 3, ContinuousOn (nudgedSensitivityFunc xObs τ T μ xTilde₀ θTilde j)
          (Icc 0 (τ + T)) := by
  have hc1 := contDiffOn_nudgedLorenzPath_admissibleOpen (μ := μ) (add_nonneg hτ hT.le) hxObs
    hObs_bd xTilde₀
  refine ⟨nudgedAdmissibleOpen K μ, isOpen_nudgedAdmissibleOpen K μ,
    fun θ hθ ↦ ⟨(hU_pos θ hθ).1, (hU_pos θ hθ).2, hU_mu θ hθ⟩, hc1, fun θ hθ ↦ ⟨?_, fun j ↦
      (continuous_nudgedSensitivityFunc xObs τ T μ xTilde₀ θ j).continuousOn⟩⟩
  exact (hc1.contDiffAt ((isOpen_nudgedAdmissibleOpen K μ).mem_nhds hθ)).differentiableAt
    one_ne_zero

/-! ### 3. Parameter Variational Equations & Directional Derivative Bound
(`\label{prop:partial_derivative_equations}` (i)) -/

/-- Vanishing initial condition `(fderiv ℝ (nudgedLorenzPath ...) θ̃ h) ⟨0, h0⟩ = 0`. -/
@[simp, grind =] theorem fderiv_nudgedLorenzPath_zero (xObs : ℝ → ℝ) {τ T : ℝ}
    (h0 : (0 : ℝ) ∈ Icc 0 (τ + T)) (μ : ℝ) (xTilde₀ θTilde h : ℝ³) :
    (fderiv ℝ (nudgedLorenzPath xObs τ T μ xTilde₀) θTilde h) ⟨0, h0⟩ = 0 := by
  by_cases hdiff : DifferentiableAt ℝ (nudgedLorenzPath xObs τ T μ xTilde₀) θTilde
  · have heval := ((ContinuousMap.evalCLM (R := ℝ) (⟨0, h0⟩ : Icc 0 (τ + T)) :
        C(Icc 0 (τ + T), ℝ³) →L[ℝ] ℝ³).hasFDerivAt).comp θTilde hdiff.hasFDerivAt
    have hconst : HasFDerivAt
        (fun θ : ℝ³ ↦ (nudgedLorenzPath xObs τ T μ xTilde₀ θ) ⟨0, h0⟩) (0 : ℝ³ →L[ℝ] ℝ³) θTilde :=
      (hasFDerivAt_const xTilde₀ θTilde).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun θ ↦ nudgedLorenzPath_zero xObs h0 μ xTilde₀ θ)
    exact DFunLike.congr_fun (heval.unique hconst) h
  · simp [fderiv_zero_of_not_differentiableAt hdiff]

@[simp, grind =] theorem nudgedSensitivityPath_zero (xObs : ℝ → ℝ) {τ T : ℝ}
    (h0 : (0 : ℝ) ∈ Icc 0 (τ + T)) (μ : ℝ) (xTilde₀ θTilde : ℝ³) (j : Fin 3) :
    nudgedSensitivityPath xObs τ T μ xTilde₀ θTilde j ⟨0, h0⟩ = 0 := by
  rw [nudgedSensitivityPath_def]
  exact fderiv_nudgedLorenzPath_zero xObs h0 μ xTilde₀ θTilde (EuclideanSpace.single j 1)

@[simp, grind =] theorem nudgedSensitivityFunc_zero (xObs : ℝ → ℝ) (τ T μ : ℝ)
    (xTilde₀ θTilde : ℝ³) (j : Fin 3) :
    nudgedSensitivityFunc xObs τ T μ xTilde₀ θTilde j 0 = 0 := by
  rw [nudgedSensitivityFunc_def]; split_ifs with h
  · simp
  · rfl

/-- Linear variational right-hand side for `D_η X̃ · h` along `xTraj` at `η` and direction `h`. -/
def nudgedDirectionalRHS (η : ℝ³) (μ : ℝ) (xTraj : ℝ → ℝ³) (h : ℝ³) (t : ℝ) (P : ℝ³) : ℝ³ :=
  vec3 (-(η 0 + μ) * P 0 + η 0 * P 1 + h 0 * (xTraj t 1 - xTraj t 0))
    ((η 1 - xTraj t 2) * P 0 - xTraj t 0 * P 2 - P 1 + h 1 * xTraj t 0)
    (xTraj t 1 * P 0 + xTraj t 0 * P 1 - η 2 * P 2 - h 2 * xTraj t 2)

lemma nudgedDirectionalRHS_def (η : ℝ³) (μ : ℝ) (xTraj : ℝ → ℝ³) (h : ℝ³) (t : ℝ) (P : ℝ³) :
    nudgedDirectionalRHS η μ xTraj h t P =
      vec3 (-(η 0 + μ) * P 0 + η 0 * P 1 + h 0 * (xTraj t 1 - xTraj t 0))
        ((η 1 - xTraj t 2) * P 0 - xTraj t 0 * P 2 - P 1 + h 1 * xTraj t 0)
        (xTraj t 1 * P 0 + xTraj t 0 * P 1 - η 2 * P 2 - h 2 * xTraj t 2) := by rfl

@[simp, grind =] lemma nudgedDirectionalRHS_apply_zero (η : ℝ³) (μ : ℝ) (xTraj : ℝ → ℝ³) (h : ℝ³)
    (t : ℝ) (P : ℝ³) : nudgedDirectionalRHS η μ xTraj h t P 0 =
      -(η 0 + μ) * P 0 + η 0 * P 1 + h 0 * (xTraj t 1 - xTraj t 0) := by rfl

@[simp, grind =] lemma nudgedDirectionalRHS_apply_one (η : ℝ³) (μ : ℝ) (xTraj : ℝ → ℝ³) (h : ℝ³)
    (t : ℝ) (P : ℝ³) : nudgedDirectionalRHS η μ xTraj h t P 1 =
      (η 1 - xTraj t 2) * P 0 - xTraj t 0 * P 2 - P 1 + h 1 * xTraj t 0 := by rfl

@[simp, grind =] lemma nudgedDirectionalRHS_apply_two (η : ℝ³) (μ : ℝ) (xTraj : ℝ → ℝ³) (h : ℝ³)
    (t : ℝ) (P : ℝ³) : nudgedDirectionalRHS η μ xTraj h t P 2 =
      xTraj t 1 * P 0 + xTraj t 0 * P 1 - η 2 * P 2 - h 2 * xTraj t 2 := by rfl

/-- Linear variational right-hand side for the `j`-th coordinate partial derivative
`(p_j, q_j, r_j) = ∂_{θ̃_j} X̃|_{θ̃ = θ*}` (`j = 0, 1, 2` corresponding to `σ̃, ρ̃, β̃`). -/
noncomputable def nudgedSensitivityRHS (θStar : ℝ³) (μ : ℝ) (xStar : ℝ → ℝ³) (j : Fin 3)
    (t : ℝ) (P : ℝ³) : ℝ³ :=
  nudgedDirectionalRHS θStar μ xStar (EuclideanSpace.single j 1) t P

lemma nudgedSensitivityRHS_def (θStar : ℝ³) (μ : ℝ) (xStar : ℝ → ℝ³) (j : Fin 3) (t : ℝ)
    (P : ℝ³) : nudgedSensitivityRHS θStar μ xStar j t P =
      nudgedDirectionalRHS θStar μ xStar (EuclideanSpace.single j 1) t P := by rfl

@[simp, grind =] lemma nudgedSensitivityRHS_sigma (θStar : ℝ³) (μ : ℝ) (xStar : ℝ → ℝ³) (t : ℝ)
    (P : ℝ³) : nudgedSensitivityRHS θStar μ xStar 0 t P =
      vec3 ((xStar t 1 - xStar t 0) - (θStar 0 + μ) * P 0 + θStar 0 * P 1)
        ((θStar 1 - xStar t 2) * P 0 - xStar t 0 * P 2 - P 1)
        (xStar t 1 * P 0 + xStar t 0 * P 1 - θStar 2 * P 2) := by
  refine ext_coords ?_ ?_ ?_ <;> simp [nudgedSensitivityRHS_def]; ring

@[simp, grind =] lemma nudgedSensitivityRHS_rho (θStar : ℝ³) (μ : ℝ) (xStar : ℝ → ℝ³) (t : ℝ)
    (P : ℝ³) : nudgedSensitivityRHS θStar μ xStar 1 t P =
      vec3 (-(θStar 0 + μ) * P 0 + θStar 0 * P 1)
        (xStar t 0 + (θStar 1 - xStar t 2) * P 0 - xStar t 0 * P 2 - P 1)
        (xStar t 1 * P 0 + xStar t 0 * P 1 - θStar 2 * P 2) := by
  refine ext_coords ?_ ?_ ?_ <;> simp [nudgedSensitivityRHS_def]; ring

@[simp, grind =] lemma nudgedSensitivityRHS_beta (θStar : ℝ³) (μ : ℝ) (xStar : ℝ → ℝ³) (t : ℝ)
    (P : ℝ³) : nudgedSensitivityRHS θStar μ xStar 2 t P =
      vec3 (-(θStar 0 + μ) * P 0 + θStar 0 * P 1)
        ((θStar 1 - xStar t 2) * P 0 - xStar t 0 * P 2 - P 1)
        (xStar t 1 * P 0 + xStar t 0 * P 1 - θStar 2 * P 2 - xStar t 2) := by
  refine ext_coords ?_ ?_ ?_ <;> simp [nudgedSensitivityRHS_def]

/-- General directional variational equation on `[0, τ + T]` at `η ∈ nudgedAdmissibleOpen K μ`. -/
theorem hasDerivWithinAt_fderiv_nudgedLorenzPath {xObs : ℝ → ℝ} {τ T K μ : ℝ}
    (hab : 0 ≤ τ + T) (hxObs : ContinuousOn xObs (Icc 0 (τ + T)))
    (hObs_bd : ∀ t ∈ Icc 0 (τ + T), |xObs t| ≤ K) (xTilde₀ : ℝ³) {η : ℝ³}
    (hη : η ∈ nudgedAdmissibleOpen K μ) (h : ℝ³) :
    let D : ℝ → ℝ³ := fun s ↦
      (fderiv ℝ (nudgedLorenzPath xObs τ T μ xTilde₀) η h) (projIcc 0 (τ + T) hab s)
    D 0 = 0 ∧ ∀ t ∈ Icc 0 (τ + T), HasDerivWithinAt D
      (nudgedDirectionalRHS η μ (nudgedLorenzFunc xObs τ T μ xTilde₀ η) h t (D t))
      (Icc 0 (τ + T)) t := by
  intro D
  have h0 : (0 : ℝ) ∈ Icc 0 (τ + T) := left_mem_Icc.mpr hab
  have hD0 : D 0 = 0 := by simp [D]
  let I := Icc 0 (τ + T); let Φ : ℝ³ → C(I, ℝ³) := nudgedLorenzPath xObs τ T μ xTilde₀
  have hΦ_c1 := contDiffOn_nudgedLorenzPath_admissibleOpen (μ := μ) hab hxObs hObs_bd xTilde₀
  have hΦ_diff : HasFDerivAt Φ (fderiv ℝ Φ η) η :=
    ((hΦ_c1.contDiffAt ((isOpen_nudgedAdmissibleOpen K μ).mem_nhds hη)).differentiableAt
      one_ne_zero).hasFDerivAt
  let projCLM (i : Fin 3) : C(I, ℝ³) →L[ℝ] C(I, ℝ) := ContinuousMap.applyContinuousLinearMap
    (ContinuousMap.const I (EuclideanSpace.proj (𝕜 := ℝ) i))
  let embCLM (i : Fin 3) : C(I, ℝ) →L[ℝ] C(I, ℝ³) := ContinuousMap.applyContinuousLinearMap
    (ContinuousMap.const I ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single i 1)))
  let constCLM : ℝ →L[ℝ] C(I, ℝ) := ContinuousLinearMap.const ℝ I
  let Φc (i : Fin 3) : ℝ³ → C(I, ℝ) := fun θ ↦ projCLM i (Φ θ)
  have hΦc (i : Fin 3) : HasFDerivAt (Φc i) ((projCLM i).comp (fderiv ℝ Φ η)) η :=
    (projCLM i).hasFDerivAt.comp η hΦ_diff
  have hp (i : Fin 3) : HasFDerivAt (fun θ : ℝ³ ↦ θ i) (EuclideanSpace.proj (𝕜 := ℝ) i) η :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  let N0 : ℝ³ → C(I, ℝ) := fun θ ↦ θ 0 • (Φc 1 θ - Φc 0 θ) - μ • Φc 0 θ
  let N1 : ℝ³ → C(I, ℝ) := fun θ ↦ Φc 0 θ * (constCLM (θ 1) - Φc 2 θ) - Φc 1 θ
  let N2 : ℝ³ → C(I, ℝ) := fun θ ↦ Φc 0 θ * Φc 1 θ - θ 2 • Φc 2 θ
  let L0 : ℝ³ →L[ℝ] C(I, ℝ) :=
    η 0 • (projCLM 1 ∘SL fderiv ℝ Φ η - projCLM 0 ∘SL fderiv ℝ Φ η) +
      ContinuousLinearMap.smulRight (EuclideanSpace.proj 0) ((Φc 1 - Φc 0) η) -
      μ • (projCLM 0 ∘SL fderiv ℝ Φ η)
  let L1 : ℝ³ →L[ℝ] C(I, ℝ) :=
    Φc 0 η • (constCLM ∘SL EuclideanSpace.proj 1 - projCLM 2 ∘SL fderiv ℝ Φ η) +
      ((constCLM (η 1) - Φc 2 η) • (projCLM 0 ∘SL fderiv ℝ Φ η)) - (projCLM 1 ∘SL fderiv ℝ Φ η)
  let L2 : ℝ³ →L[ℝ] C(I, ℝ) :=
    Φc 0 η • (projCLM 1 ∘SL fderiv ℝ Φ η) + Φc 1 η • (projCLM 0 ∘SL fderiv ℝ Φ η) -
      (η 2 • (projCLM 2 ∘SL fderiv ℝ Φ η) +
        ContinuousLinearMap.smulRight (EuclideanSpace.proj 2) (Φc 2 η))
  let fObs : C(I, ℝ³) := ⟨fun t ↦ vec3 (μ * xObs t.1) 0 0, by
    simp_rw [vec3_eq_sum_single', zero_smul, add_zero]
    exact ((continuous_const.mul (hxObs.comp_continuous continuous_subtype_val
      fun t ↦ t.2)).smul continuous_const)⟩
  let N : ℝ³ → C(I, ℝ³) := fun θ ↦ embCLM 0 (N0 θ) + embCLM 1 (N1 θ) + embCLM 2 (N2 θ) + fObs
  let L_N : ℝ³ →L[ℝ] C(I, ℝ³) := (embCLM 0).comp L0 + (embCLM 1).comp L1 + (embCLM 2).comp L2
  have hN : HasFDerivAt N L_N η :=
    ((((embCLM 0).hasFDerivAt.comp η (((hp 0).smul ((hΦc 1).sub (hΦc 0))).sub
      ((hΦc 0).const_smul μ))).add ((embCLM 1).hasFDerivAt.comp η
        (((hΦc 0).mul ((constCLM.hasFDerivAt.comp η (hp 1)).sub (hΦc 2))).sub (hΦc 1)))).add
      ((embCLM 2).hasFDerivAt.comp η (((hΦc 0).mul (hΦc 1)).sub ((hp 2).smul (hΦc 2))))).add_const
      fObs
  let IntOp : C(I, ℝ³) →L[ℝ] C(I, ℝ³) := ContinuousMap.intervalIntegralOperator 0 (τ + T) hab
  have hΦ_eq_int : Φ =ᶠ[𝓝 η] fun θ ↦ ContinuousMap.const I xTilde₀ + IntOp (N θ) := by
    filter_upwards [(isOpen_nudgedAdmissibleOpen K μ).mem_nhds hη] with θ hθ
    have htraj := isNudgedLorenzTrajectory_nudgedLorenzFunc hab hxObs hObs_bd xTilde₀ hθ
    ext1 t; simp only [ContinuousMap.add_apply, ContinuousMap.const_apply]
    dsimp only [IntOp]; rw [ContinuousMap.intervalIntegralOperator_apply]
    have hN_apply : ∀ r : I, N θ r =
        nudgedLorenzField θ μ xObs r.1 (nudgedLorenzFunc xObs τ T μ xTilde₀ θ r.1) := fun r ↦ by
      refine ext_coords ?_ ?_ ?_ <;>
        simp [N, N0, N1, N2, embCLM, projCLM, constCLM, Φc, Φ, fObs, nudgedLorenzFunc_coe];
      ring
    rw [intervalIntegral.integral_congr fun s hs ↦ by
      have hm : s ∈ I := subset_of_eq_of_subset (uIcc_of_le t.2.1) (Icc_subset_Icc_right t.2.2) hs
      simpa [projIcc_of_mem hab hm] using hN_apply ⟨s, hm⟩]
    have hcont_rhs : ContinuousOn (fun s ↦ nudgedLorenzField θ μ xObs s
        (nudgedLorenzFunc xObs τ T μ xTilde₀ θ s)) (Icc 0 t.1) :=
      (((N θ).continuous.comp (continuous_projIcc (h := hab))).continuousOn.mono
        (Icc_subset_Icc_right t.2.2)).congr fun s hs ↦ by
        have hm : s ∈ I := Icc_subset_Icc_right t.2.2 hs
        exact (hN_apply ⟨s, hm⟩).symm.trans (by simp [projIcc_of_mem hab hm])
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le t.2.1
      (continuous_nudgedLorenzFunc xObs τ T μ xTilde₀ θ).continuousOn
      (fun s hs ↦ (htraj s (Icc_subset_Icc_right t.2.2 (Ioo_subset_Icc_self hs))).hasDerivAt
        (Icc_mem_nhds hs.1 (hs.2.trans_le t.2.2))) (hcont_rhs.intervalIntegrable_of_Icc t.2.1)
    rw [hftc, nudgedLorenzFunc_zero, nudgedLorenzFunc_coe, add_sub_cancel]
  have hderiv_eq := hΦ_diff.unique (((IntOp.hasFDerivAt.comp η hN).const_add
    (ContinuousMap.const I xTilde₀)).congr_of_eventuallyEq hΦ_eq_int)
  have hrhs_eq : fderiv ℝ Φ η h = IntOp (L_N h) := by rw [hderiv_eq, ContinuousLinearMap.comp_apply]
  have hrhs_apply : ∀ r : I, (L_N h) r =
      nudgedDirectionalRHS η μ (nudgedLorenzFunc xObs τ T μ xTilde₀ η) h r.1 (D r.1) := fun r ↦ by
    have hc_eval (i : Fin 3) : (projCLM i (fderiv ℝ Φ η h)) r = D r.1 i := by
      simp [projCLM, D, Φ, projIcc_of_mem hab r.2]
    have hx_eval (i : Fin 3) : (Φc i η) r = nudgedLorenzFunc xObs τ T μ xTilde₀ η r.1 i := by
      simp [Φc, projCLM, Φ, nudgedLorenzFunc_coe]
    have hconst_eval (c : ℝ) : (constCLM c) r = c := rfl
    have hproj (i : Fin 3) : (EuclideanSpace.proj (𝕜 := ℝ) i) h = h i := rfl
    have h0_eval : (L0 h) r = -(η 0 + μ) * D r.1 0 + η 0 * D r.1 1 +
        h 0 * (nudgedLorenzFunc xObs τ T μ xTilde₀ η r.1 1 -
          nudgedLorenzFunc xObs τ T μ xTilde₀ η r.1 0) := by
      simp only [L0, sub_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.comp_apply, Pi.sub_apply, ContinuousMap.sub_apply,
        ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul,
        hproj, hc_eval, hx_eval]
      ring
    have h1_eval : (L1 h) r = (η 1 - nudgedLorenzFunc xObs τ T μ xTilde₀ η r.1 2) *
        D r.1 0 - nudgedLorenzFunc xObs τ T μ xTilde₀ η r.1 0 * D r.1 2 - D r.1 1 +
        h 1 * nudgedLorenzFunc xObs τ T μ xTilde₀ η r.1 0 := by
      simp only [L1, sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousMap.sub_apply, ContinuousMap.add_apply, ContinuousMap.mul_apply, smul_eq_mul,
        hproj, hconst_eval, hc_eval, hx_eval]
      ring
    have h2_eval : (L2 h) r = nudgedLorenzFunc xObs τ T μ xTilde₀ η r.1 1 * D r.1 0 +
        nudgedLorenzFunc xObs τ T μ xTilde₀ η r.1 0 * D r.1 1 - η 2 * D r.1 2 -
        h 2 * nudgedLorenzFunc xObs τ T μ xTilde₀ η r.1 2 := by
      simp only [L2, sub_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.comp_apply, ContinuousMap.sub_apply, ContinuousMap.add_apply,
        ContinuousMap.mul_apply, ContinuousMap.smul_apply, smul_eq_mul,
        hproj, hc_eval, hx_eval]
      ring
    refine ext_coords ?_ ?_ ?_ <;> simp [L_N, embCLM, h0_eval, h1_eval, h2_eval]
  refine ⟨hD0, fun t ht ↦ ?_⟩
  let g : ℝ → ℝ³ := fun s ↦ (L_N h) (projIcc 0 (τ + T) hab s)
  have hprim := (((L_N h).continuous.comp
    (continuous_projIcc (h := hab))).integral_hasStrictDerivAt 0 t).hasDerivAt.hasDerivWithinAt
    (s := I)
  have hEq : EqOn D (fun r ↦ ∫ s in (0 : ℝ)..r, g s) I := fun r hr ↦ by
    have hrhs_pt := congrArg (fun w : C(I, ℝ³) ↦ w ⟨r, hr⟩) hrhs_eq
    dsimp only [IntOp] at hrhs_pt; rw [ContinuousMap.intervalIntegralOperator_apply] at hrhs_pt
    simpa [D, Φ, projIcc_of_mem hab hr, g] using hrhs_pt
  exact (hprim.congr hEq (hEq ht)).congr_deriv
    (by simpa [g, projIcc_of_mem hab ht] using hrhs_apply ⟨t, ht⟩)

/-- Coordinate sensitivity variational equations: for `θ*` inside `nudgedAdmissibleOpen K μ`,
`P_j(t) := nudgedSensitivityFunc xObs τ T μ x̃₀ θ* j t` satisfies `P_j(0) = 0` and
`P_j'(t) = nudgedSensitivityRHS θ* μ X̃* j t (P_j t)` on `[0, τ + T]`. -/
theorem hasDerivWithinAt_nudgedSensitivityFunc {xObs : ℝ → ℝ} {τ T K μ : ℝ}
    (hab : 0 ≤ τ + T) (hxObs : ContinuousOn xObs (Icc 0 (τ + T)))
    (hObs_bd : ∀ t ∈ Icc 0 (τ + T), |xObs t| ≤ K) (xTilde₀ : ℝ³) {θStar : ℝ³}
    (hθ : θStar ∈ nudgedAdmissibleOpen K μ) (j : Fin 3) :
    nudgedSensitivityFunc xObs τ T μ xTilde₀ θStar j 0 = 0 ∧
      ∀ t ∈ Icc 0 (τ + T),
        HasDerivWithinAt (nudgedSensitivityFunc xObs τ T μ xTilde₀ θStar j)
          (nudgedSensitivityRHS θStar μ (nudgedLorenzFunc xObs τ T μ xTilde₀ θStar) j t
            (nudgedSensitivityFunc xObs τ T μ xTilde₀ θStar j t))
          (Icc 0 (τ + T)) t := by
  have hdir := hasDerivWithinAt_fderiv_nudgedLorenzPath hab hxObs hObs_bd xTilde₀ hθ
    (EuclideanSpace.single j 1)
  have hEq : (fun s ↦ (fderiv ℝ (nudgedLorenzPath xObs τ T μ xTilde₀) θStar
      (EuclideanSpace.single j 1)) (projIcc 0 (τ + T) hab s)) =
      nudgedSensitivityFunc xObs τ T μ xTilde₀ θStar j := by
    ext s; simp [nudgedSensitivityFunc_def, hab, nudgedSensitivityPath_def]
  rwa [hEq] at hdir

/-- Uniform Lyapunov bound on the directional sensitivity `D_η(t) = (DΦ(η) h)(t)` when `η` lies in
`nudgedAdmissibleOpen M μ` where `M` dominates both `|xObs t|` and `‖X̃_η t‖` on `[0, τ + T]`. -/
theorem norm_sq_fderiv_nudgedLorenzPath_le {xObs : ℝ → ℝ} {τ T K M μ : ℝ}
    (hab : 0 ≤ τ + T) (hxObs : ContinuousOn xObs (Icc 0 (τ + T)))
    (hObs_bd : ∀ t ∈ Icc 0 (τ + T), |xObs t| ≤ K) (xTilde₀ : ℝ³) {η : ℝ³}
    (hη : η ∈ nudgedAdmissibleOpen K μ)
    (hX_bd : ∀ t ∈ Icc 0 (τ + T), ‖nudgedLorenzFunc xObs τ T μ xTilde₀ η t‖ ≤ M)
    (hμ_M : lorenzMuThreshold M η < μ) (h : ℝ³) {t : ℝ} (ht : t ∈ Icc 0 (τ + T)) :
    let c := min (1 / 4) (η 2)
    let C_h := (16 * M ^ 2 + 2 * M ^ 2 / η 2) * ‖h‖ ^ 2
    ‖(fderiv ℝ (nudgedLorenzPath xObs τ T μ xTilde₀) η h) ⟨t, ht⟩‖ ^ 2 ≤ C_h / c := by
  intro c C_h
  have hβ : 0 < η 2 := hη.2.1; have hc_pos : 0 < c := lt_min (by norm_num) hβ
  have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hX_bd t ht)
  obtain ⟨hD0, hD_deriv⟩ :=
    hasDerivWithinAt_fderiv_nudgedLorenzPath hab hxObs hObs_bd xTilde₀ hη h
  let D : ℝ → ℝ³ := fun s ↦
    (fderiv ℝ (nudgedLorenzPath xObs τ T μ xTilde₀) η h) (projIcc 0 (τ + T) hab s)
  let X : ℝ → ℝ³ := nudgedLorenzFunc xObs τ T μ xTilde₀ η
  let V : ℝ → ℝ := fun s ↦ (1 / 2) * ‖D s‖ ^ 2
  let V' : ℝ → ℝ := fun s ↦ ⟪D s, nudgedDirectionalRHS η μ X h s (D s)⟫
  have hDc : ContinuousOn D (Icc 0 t) := fun s hs ↦
    ((hD_deriv s (Icc_subset_Icc_right ht.2 hs)).mono
      (Icc_subset_Icc_right ht.2)).continuousWithinAt
  have hVd : ∀ s ∈ Ico 0 t, HasDerivWithinAt V (V' s) (Ici s) s := fun s hs ↦ by
    have hd := ((hD_deriv s (Icc_subset_Icc_right ht.2 (Ico_subset_Icc_self hs))).mono
      (Icc_subset_Icc_right ht.2)).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Icc_mem_nhdsGE hs.2) (Icc_subset_Icc_left hs.1))
    exact ((ODE.hasDerivWithinAt_norm_sq hd).const_mul (1 / 2)).congr_deriv (by dsimp [V']; ring)
  have hVle : ∀ s ∈ Ico 0 t, V' s ≤ -c * V s + C_h / 2 := fun s hs ↦ by
    set d : ℝ³ := D s
    set x : ℝ³ := X s
    have hx_le (i : Fin 3) : |x i| ≤ M :=
      (coord_abs_le_norm x i).trans
        (hX_bd s (Icc_subset_Icc_right ht.2 (Ico_subset_Icc_self hs)))
    have hV_val : V s = (1 / 2) * ‖d‖ ^ 2 := rfl
    have hV'_val : V' s = ⟪d, nudgedDirectionalRHS η μ (fun _ ↦ x) h s d⟫ := rfl
    rw [hV'_val, hV_val]
    clear_value d x
    have hinner : ⟪d, nudgedDirectionalRHS η μ (fun _ ↦ x) h s d⟫ =
        -(η 0 + μ) * d 0 ^ 2 - d 1 ^ 2 - η 2 * d 2 ^ 2 +
          (η 0 + η 1 - x 2) * d 0 * d 1 + x 1 * d 0 * d 2 +
          h 0 * (x 1 - x 0) * d 0 + h 1 * x 0 * d 1 - h 2 * x 2 * d 2 := by
      rw [inner_eq_sum_coords]
      simp only [nudgedDirectionalRHS_apply_zero, nudgedDirectionalRHS_apply_one,
        nudgedDirectionalRHS_apply_two]; ring
    have hxy := young_abs_quad (u := (η 0 + η 1 - x 2) * d 0) (v := d 1)
      (w := (|η 0 + η 1| + M) * |d 0|) (β' := 1) (by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans
          (add_le_add le_rfl (hx_le 2))) (abs_nonneg _)) zero_lt_one
    rw [div_one, mul_pow, sq_abs] at hxy
    have hxz := young_abs_quad (u := x 1 * d 0) (v := d 2) (w := M * |d 0|) (β' := η 2)
      (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hx_le 1) (abs_nonneg _)) hβ
    rw [mul_pow, mul_div_right_comm, sq_abs] at hxz
    have hsub_le : |x 1 - x 0| ≤ 2 * M :=
      (abs_sub _ _).trans (by linarith only [hx_le 1, hx_le 0])
    have hf0 := young_abs_quad (u := (x 1 - x 0) * h 0) (v := d 0) (w := 2 * M * |h 0|)
      (β' := 1 / 2) (by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right hsub_le (abs_nonneg _)) (by norm_num)
    rw [show (2 * M * |h 0|) ^ 2 / (1 / 2 : ℝ) = 8 * M ^ 2 * h 0 ^ 2 by
        rw [mul_pow, mul_pow, sq_abs]; ring,
      show (1 / 2 : ℝ) / 4 = 1 / 8 by norm_num,
      show (x 1 - x 0) * h 0 * d 0 = h 0 * (x 1 - x 0) * d 0 by ring] at hf0
    have hf1 := young_abs_quad (u := x 0 * h 1) (v := d 1) (w := M * |h 1|) (β' := 1) (by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hx_le 0) (abs_nonneg _)) zero_lt_one
    rw [div_one, mul_pow, sq_abs, show x 0 * h 1 * d 1 = h 1 * x 0 * d 1 by ring] at hf1
    have hf2 := young_abs_quad (u := -(x 2 * h 2)) (v := d 2) (w := M * |h 2|) (β' := η 2) (by
        rw [abs_neg, abs_mul]
        exact mul_le_mul_of_nonneg_right (hx_le 2) (abs_nonneg _)) hβ
    rw [mul_pow, mul_div_right_comm, sq_abs, neg_mul,
      show x 2 * h 2 * d 2 = h 2 * x 2 * d 2 by ring] at hf2
    have hmu_gap : 1 / 4 ≤ η 0 + μ - (|η 0 + η 1| + M) ^ 2 - M ^ 2 / η 2 := by
      have hμ' := hμ_M; rw [lorenzMuThreshold_def] at hμ'; linarith only [hμ']
    have hc1 : c ≤ 1 / 4 := min_le_left _ _; have hc2 : c ≤ η 2 := min_le_right _ _
    have hD0_tot :
        (-(η 0 + μ) + (|η 0 + η 1| + M) ^ 2 + M ^ 2 / η 2 + 1 / 8 + c / 2) * d 0 ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith only [hmu_gap, hc1]) (sq_nonneg _)
    have hD1_tot : (c / 2 - 1 / 2) * d 1 ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith only [hc1]) (sq_nonneg _)
    have hD2_tot : (c / 2 - η 2 / 2) * d 2 ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith only [hc2]) (sq_nonneg _)
    have hforce_le : 8 * M ^ 2 * h 0 ^ 2 + M ^ 2 * h 1 ^ 2 + (M ^ 2 / η 2) * h 2 ^ 2 ≤
        C_h / 2 := by
      have hnorm : h 0 ^ 2 + h 1 ^ 2 + h 2 ^ 2 = ‖h‖ ^ 2 := (norm_sq_eq_sum_coords h).symm
      have h1 : 8 * M ^ 2 * h 0 ^ 2 + M ^ 2 * h 1 ^ 2 ≤
          8 * M ^ 2 * (h 0 ^ 2 + h 1 ^ 2 + h 2 ^ 2) := by
        have hM2 : 0 ≤ M ^ 2 := sq_nonneg M
        have hh1 : 0 ≤ h 1 ^ 2 := sq_nonneg (h 1)
        have hh2 : 0 ≤ h 2 ^ 2 := sq_nonneg (h 2)
        nlinarith only [hM2, hh1, hh2]
      have h2 : (M ^ 2 / η 2) * h 2 ^ 2 ≤ (M ^ 2 / η 2) * (h 0 ^ 2 + h 1 ^ 2 + h 2 ^ 2) := by
        have hMβ : 0 ≤ M ^ 2 / η 2 := div_nonneg (sq_nonneg M) hβ.le
        have hh0 : 0 ≤ h 0 ^ 2 := sq_nonneg (h 0)
        have hh1 : 0 ≤ h 1 ^ 2 := sq_nonneg (h 1)
        nlinarith only [hMβ, hh0, hh1]
      have hCh_eq : C_h / 2 =
          8 * M ^ 2 * (h 0 ^ 2 + h 1 ^ 2 + h 2 ^ 2) +
            (M ^ 2 / η 2) * (h 0 ^ 2 + h 1 ^ 2 + h 2 ^ 2) := by
        dsimp [C_h]; rw [← hnorm]; ring
      linarith only [h1, h2, hCh_eq]
    have hsum_le : -c * ((1 / 2) * ‖d‖ ^ 2) =
        -(c / 2) * d 0 ^ 2 - (c / 2) * d 1 ^ 2 - (c / 2) * d 2 ^ 2 := by
      rw [norm_sq_eq_sum_coords]; ring
    rw [hinner, hsum_le]
    linarith only [hD0_tot, hD1_tot, hD2_tot, hxy, hxz, hf0, hf1, hf2, hforce_le]
  have hbd := le_affine_exp_Icc (V := V) ht.1 hc_pos
    (continuousOn_const.mul (hDc.norm.pow 2)) hVd hVle
  dsimp only [V] at hbd
  have hD0' : D 0 = 0 := hD0
  have hV0 : (1 / 2 : ℝ) * ‖D 0‖ ^ 2 = 0 := by simp [hD0']
  have hVt : (1 / 2 : ℝ) * ‖D t‖ ^ 2 =
      (1 / 2 : ℝ) * ‖(fderiv ℝ (nudgedLorenzPath xObs τ T μ xTilde₀) η h) ⟨t, ht⟩‖ ^ 2 := by
    simp [D, projIcc_of_mem hab ht]
  rw [hVt, hV0, zero_mul, zero_add, sub_zero] at hbd
  have hC_nn : 0 ≤ C_h := by dsimp [C_h]; positivity
  have hexp_pos : 0 < Real.exp (-c * t) := Real.exp_pos (-c * t)
  have hbd2 : (C_h / 2 / c) * (1 - Real.exp (-c * t)) ≤ C_h / (2 * c) := by
    rw [show C_h / 2 / c = C_h / (2 * c) by ring]
    exact mul_le_of_le_one_right (by positivity) (by linarith only [hexp_pos])
  have hclear : 2 * (C_h / (2 * c)) = C_h / c := by field_simp [hc_pos.ne']
  linarith only [hbd, hbd2, hclear]

end Papers.arxiv_2606_29291
