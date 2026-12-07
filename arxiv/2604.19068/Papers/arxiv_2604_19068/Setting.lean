module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bingwei Zhang and Chee Yap,
   "Taylor Tube Method for Validated IVP", arXiv:2604.19068v1 (2026-04-21, pap3-arxiv.tex),
   https://arxiv.org/abs/2604.19068v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import PaperLib.Analysis.ODE.AutonomousJet
public import Papers.arxiv_2604_19068.Boxes

import TauCeti.Analysis.Normed.Module.Ball.Retraction
import TauCeti.Analysis.ODE.GlobalSolution

/-!
# Autonomous IVP Setting, Reachability Enclosures, and Analytic Bridges

Section 1 autonomous initial-value problem (IVP) reachability definitions and analytic
Taylor-remainder / local-trapping bridges for the Taylor Tube method:

1. **Autonomous IVP trajectories, well-posedness, and gluing** (`IsIVPSolution`,
   `IsIVPWellPosed`, `ivpSol`, `gluePath`): solutions of `x' = f (x t)` on `[0, h]`,
   unique-existence validity (Section 1), canonical trajectory selection, time restriction,
   shifting, and piecewise trajectory gluing.
2. **Reachable sets, enclosures, and $\varepsilon$-covers** (`endSet`, `imageSet`,
   `IsEndEnclosure`, `IsFullEnclosure`, `IsEpsCover`): reachable end and image sets
   (Section 1), enclosures, $\varepsilon$-covers (Section 1), and cover assembly
   under $2^n$-box subdivision.
3. **Closed-convex integral and Taylor remainder bridges** (`closedConvex_integral_mem`,
   `sub_autonomousTaylorStep_mem_of_isIVPSolution`,
   `norm_sub_autonomousTaylorStep_le_of_isIVPSolution`): closed-convex integral averages and
   autonomous Taylor remainder inclusions / norm bounds on closed intervals `[t₀, t₀ + dt]`
   including boundary endpoints.
4. **Local well-posedness and ball trapping** (`isIVPWellPosed_closedBall_of_lipschitzOnWith`,
   `isIVPWellPosed_closedBall_of_norm_le`): local unique existence and full enclosure via radial
   retraction and global Picard flows.

## Main declarations

* `Papers.«arxiv-2604.19068».gluePath`, `Papers.«arxiv-2604.19068».IsIVPSolution`,
  `Papers.«arxiv-2604.19068».IsIVPWellPosed`, `Papers.«arxiv-2604.19068».ivpSol`.
* `Papers.«arxiv-2604.19068».endSet`, `Papers.«arxiv-2604.19068».imageSet`,
  `Papers.«arxiv-2604.19068».IsEndEnclosure`, `Papers.«arxiv-2604.19068».IsFullEnclosure`,
  `Papers.«arxiv-2604.19068».IsEpsCover`, `Papers.«arxiv-2604.19068».isEpsCover_of_split`.
* `Papers.«arxiv-2604.19068».closedConvex_integral_mem`,
  `Papers.«arxiv-2604.19068».sub_autonomousTaylorStep_mem_of_isIVPSolution`,
  `Papers.«arxiv-2604.19068».norm_sub_autonomousTaylorStep_le_of_isIVPSolution`.
* `Papers.«arxiv-2604.19068».isIVPWellPosed_closedBall_of_lipschitzOnWith`,
  `Papers.«arxiv-2604.19068».isIVPWellPosed_closedBall_of_norm_le`.

## Source correspondence

* `inc/1-intro.tex` (`Section 1: Introduction`):
  * Autonomous IVP equation and validity -> `IsIVPSolution`, `IsIVPWellPosed`
  * Reachable end and image sets -> `endSet`, `imageSet`, `IsEndEnclosure`, `IsFullEnclosure`
  * Box $\varepsilon$-cover condition -> `IsEpsCover`
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff NNReal Pointwise

namespace Papers.arxiv_2604_19068

noncomputable section

/-! ### 1. Piecewise Trajectory Gluing -/

section Glue

variable {E : Type*}

/-- Piecewise gluing of two trajectories `x₁` on `[0, h₁]` and `x₂` on `[0, h₂]`. -/
@[expose] def gluePath (h₁ : ℝ) (x₁ x₂ : ℝ → E) (t : ℝ) : E := by
  classical exact if t ≤ h₁ then x₁ t else x₂ (t - h₁)

/-- Defining formula for `gluePath`. -/
theorem gluePath_def (h₁ : ℝ) (x₁ x₂ : ℝ → E) (t : ℝ) :
    gluePath h₁ x₁ x₂ t = by classical exact if t ≤ h₁ then x₁ t else x₂ (t - h₁) := rfl

/-- Evaluation of `gluePath` on `t ≤ h₁`. -/
theorem gluePath_of_le {h₁ t : ℝ} (x₁ x₂ : ℝ → E) (ht : t ≤ h₁) :
    gluePath h₁ x₁ x₂ t = x₁ t := by
  classical
  rw [gluePath_def]
  split_ifs
  rfl

/-- Evaluation of `gluePath` on `h₁ < t`. -/
theorem gluePath_of_gt {h₁ t : ℝ} (x₁ x₂ : ℝ → E) (ht : h₁ < t) :
    gluePath h₁ x₁ x₂ t = x₂ (t - h₁) := by
  classical
  rw [gluePath_def]
  split_ifs with h
  · exact absurd h (not_le.mpr ht)
  · rfl

/-- Evaluation of `gluePath` at `h₁ + s` for `0 ≤ s` when `x₁ h₁ = x₂ 0`. -/
theorem gluePath_add {h₁ s : ℝ} {x₁ x₂ : ℝ → E} (hs : 0 ≤ s) (hjoin : x₁ h₁ = x₂ 0) :
    gluePath h₁ x₁ x₂ (h₁ + s) = x₂ s := by
  rcases hs.eq_or_lt with rfl | hs_pos
  · rw [add_zero, gluePath_of_le _ _ le_rfl, hjoin]
  · rw [gluePath_of_gt _ _ (by linarith), add_sub_cancel_left]

end Glue

/-! ### 2. Section 1 IVP & Reachability Definitions -/

section IVP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `x : ℝ → E` is a solution of the autonomous IVP `x' = f(x)` on `[0, h]` starting in `B₀`. -/
@[expose] def IsIVPSolution (f : E → E) (B₀ : Set E) (h : ℝ) (x : ℝ → E) : Prop :=
  x 0 ∈ B₀ ∧ ∀ t ∈ Set.Icc 0 h, HasDerivWithinAt x (f (x t)) (Set.Icc 0 h) t

/-- Definitional expansion of `IsIVPSolution`. -/
theorem isIVPSolution_def (f : E → E) (B₀ : Set E) (h : ℝ) (x : ℝ → E) :
    IsIVPSolution f B₀ h x ↔
      x 0 ∈ B₀ ∧ ∀ t ∈ Set.Icc 0 h, HasDerivWithinAt x (f (x t)) (Set.Icc 0 h) t :=
  Iff.rfl

@[simp, grind =]
theorem isIVPSolution_iff (f : E → E) (B₀ : Set E) (h : ℝ) (x : ℝ → E) :
    IsIVPSolution f B₀ h x ↔
      x 0 ∈ B₀ ∧ ∀ t ∈ Set.Icc 0 h, HasDerivWithinAt x (f (x t)) (Set.Icc 0 h) t :=
  Iff.rfl

/-- Any IVP solution is continuous on `[0, h]`. -/
theorem IsIVPSolution.continuousOn {f : E → E} {B₀ : Set E} {h : ℝ} {x : ℝ → E}
    (hx : IsIVPSolution f B₀ h x) : ContinuousOn x (Set.Icc 0 h) :=
  fun t ht ↦ (hx.2 t ht).continuousWithinAt

/-- An IVP solution is genuinely differentiable at every interior time `t ∈ (0, h)`. -/
theorem IsIVPSolution.hasDerivAt_of_mem_Ioo {f : E → E} {B₀ : Set E} {h t : ℝ} {x : ℝ → E}
    (hx : IsIVPSolution f B₀ h x) (ht : t ∈ Set.Ioo 0 h) :
    HasDerivAt x (f (x t)) t :=
  (hx.2 t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

/-- An IVP solution has right derivative `f (x t)` at every `t ∈ [0, h)`. -/
theorem IsIVPSolution.hasDerivWithinAt_Ici_of_mem_Ico {f : E → E} {B₀ : Set E} {h t : ℝ}
    {x : ℝ → E} (hx : IsIVPSolution f B₀ h x) (ht : t ∈ Set.Ico 0 h) :
    HasDerivWithinAt x (f (x t)) (Set.Ici t) t :=
  (hx.2 t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)

/-- Monotonicity of `IsIVPSolution` in the initial set `B₀`. -/
theorem IsIVPSolution.mono_init {f : E → E} {B₀ B₁ : Set E} {h : ℝ} {x : ℝ → E}
    (hx : IsIVPSolution f B₀ h x) (hsub : B₀ ⊆ B₁) : IsIVPSolution f B₁ h x :=
  ⟨hsub hx.1, hx.2⟩

/-- Restricting an IVP solution on `[0, h]` to `[0, h']` for `h' ≤ h`. -/
theorem IsIVPSolution.restrict_Icc {f : E → E} {B₀ : Set E} {h h' : ℝ} {x : ℝ → E}
    (hx : IsIVPSolution f B₀ h x) (hh' : h' ≤ h) : IsIVPSolution f B₀ h' x :=
  ⟨hx.1, fun t ht ↦ (hx.2 t (Icc_subset_Icc_right hh' ht)).mono (Icc_subset_Icc_right hh')⟩

/-- Time-shifting an IVP solution `x` on `[0, h]` to `s ↦ x (t₀ + s)` on `[0, dt]`. -/
theorem IsIVPSolution.shift {f : E → E} {B₀ : Set E} {h t₀ dt : ℝ} {x : ℝ → E}
    (hx : IsIVPSolution f B₀ h x) (ht₀ : 0 ≤ t₀) (hdt : t₀ + dt ≤ h) :
    IsIVPSolution f {x t₀} dt (fun s ↦ x (t₀ + s)) := by
  refine ⟨by simp, fun s hs ↦ ?_⟩
  have hmaps : MapsTo (fun u : ℝ ↦ t₀ + u) (Set.Icc 0 dt) (Set.Icc 0 h) := fun u hu ↦
    ⟨by linarith [ht₀, hu.1], by linarith [hdt, hu.2]⟩
  have hdx : HasDerivWithinAt x (f (x (t₀ + s))) (Set.Icc 0 h) (t₀ + s) :=
    hx.2 (t₀ + s) (hmaps hs)
  have hadd : HasDerivWithinAt (fun u : ℝ ↦ t₀ + u) 1 (Set.Icc 0 dt) s := by
    simpa using ((hasDerivAt_id s).const_add t₀).hasDerivWithinAt
  simpa [Function.comp_def, one_smul] using hdx.scomp s hadd hmaps

/-- Combining two IVP solutions `x₁` on `[0, h₁]` and `x₂` on `[0, h₂]` with `x₁ h₁ = x₂ 0` into
an IVP solution on `[0, h₁ + h₂]`. -/
theorem IsIVPSolution.glue {f : E → E} {B₀ B₁ : Set E} {h₁ h₂ : ℝ} {x₁ x₂ : ℝ → E}
    (hh₁ : 0 ≤ h₁) (hh₂ : 0 ≤ h₂) (hx₁ : IsIVPSolution f B₀ h₁ x₁)
    (hx₂ : IsIVPSolution f B₁ h₂ x₂) (hjoin : x₁ h₁ = x₂ 0) :
    IsIVPSolution f B₀ (h₁ + h₂) (gluePath h₁ x₁ x₂) := by
  refine ⟨by rw [gluePath_of_le _ _ hh₁]; exact hx₁.1, fun t ht ↦ ?_⟩
  have heq_right : EqOn (gluePath h₁ x₁ x₂) (fun s ↦ x₂ (s - h₁)) (Set.Icc h₁ (h₁ + h₂)) := by
    intro s hs
    rcases hs.1.eq_or_lt with rfl | hlt
    · dsimp only
      rw [gluePath_of_le _ _ le_rfl, sub_self, hjoin]
    · exact gluePath_of_gt _ _ hlt
  have hderiv_right : ∀ s ∈ Set.Icc h₁ (h₁ + h₂),
      HasDerivWithinAt (fun u ↦ x₂ (u - h₁)) (f (x₂ (s - h₁))) (Set.Icc h₁ (h₁ + h₂)) s := by
    intro s hs
    have hmaps : MapsTo (fun u : ℝ ↦ u - h₁) (Set.Icc h₁ (h₁ + h₂)) (Set.Icc 0 h₂) :=
      fun u hu ↦ ⟨sub_nonneg.mpr hu.1, by linarith [hu.2]⟩
    have hd2 : HasDerivWithinAt x₂ (f (x₂ (s - h₁))) (Set.Icc 0 h₂) (s - h₁) :=
      hx₂.2 (s - h₁) (hmaps hs)
    have hsub : HasDerivWithinAt (fun u : ℝ ↦ u - h₁) 1 (Set.Icc h₁ (h₁ + h₂)) s :=
      ((hasDerivAt_id s).sub_const h₁).hasDerivWithinAt
    simpa [Function.comp_def, one_smul] using hd2.scomp s hsub hmaps
  rcases lt_trichotomy t h₁ with hlt | ht_eq | hgt
  · have hev : gluePath h₁ x₁ x₂ =ᶠ[𝓝[Set.Icc 0 (h₁ + h₂)] t] x₁ := by
      filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hlt)] with s hs
      exact gluePath_of_le _ _ (le_of_lt hs)
    have hmem : Set.Icc 0 h₁ ∈ 𝓝[Set.Icc 0 (h₁ + h₂)] t := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hlt)] with s hs1
        hs2
      exact ⟨hs1.1, le_of_lt hs2⟩
    have hd1 : HasDerivWithinAt x₁ (f (x₁ t)) (Set.Icc 0 h₁) t := hx₁.2 t ⟨ht.1, le_of_lt hlt⟩
    rw [gluePath_of_le _ _ (le_of_lt hlt)]
    exact (hd1.mono_of_mem_nhdsWithin hmem).congr_of_eventuallyEq hev (gluePath_of_le _ _ hlt.le)
  · subst ht_eq
    have hleft : HasDerivWithinAt (gluePath t x₁ x₂) (f (gluePath t x₁ x₂ t))
        (Set.Icc 0 t) t := by
      have heq1 : EqOn (gluePath t x₁ x₂) x₁ (Set.Icc 0 t) :=
        fun s hs ↦ gluePath_of_le _ _ hs.2
      rw [gluePath_of_le _ _ le_rfl]
      exact (hx₁.2 t ⟨hh₁, le_rfl⟩).congr heq1 (gluePath_of_le _ _ le_rfl)
    have hright : HasDerivWithinAt (gluePath t x₁ x₂) (f (gluePath t x₁ x₂ t))
        (Set.Icc t (t + h₂)) t := by
      have hdr := hderiv_right t ⟨le_rfl, by linarith⟩
      rw [sub_self, ← hjoin, ← gluePath_of_le x₁ x₂ le_rfl] at hdr
      exact hdr.congr heq_right (heq_right ⟨le_rfl, by linarith⟩)
    have hunion := hleft.union hright
    rwa [Set.Icc_union_Icc_eq_Icc hh₁ (by linarith)] at hunion
  · have hev : gluePath h₁ x₁ x₂ =ᶠ[𝓝[Set.Icc 0 (h₁ + h₂)] t] fun s ↦ x₂ (s - h₁) := by
      filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hgt)] with s hs
      exact gluePath_of_gt _ _ hs
    have hmem : Set.Icc h₁ (h₁ + h₂) ∈ 𝓝[Set.Icc 0 (h₁ + h₂)] t := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hgt)] with s hs1
        hs2
      exact ⟨le_of_lt hs2, hs1.2⟩
    have hdr := hderiv_right t ⟨le_of_lt hgt, ht.2⟩
    rw [gluePath_of_gt _ _ hgt]
    exact (hdr.mono_of_mem_nhdsWithin hmem).congr_of_eventuallyEq hev (gluePath_of_gt _ _ hgt)

/-- Uniqueness of IVP solutions on `[0, h]` for locally Lipschitz vector fields. -/
theorem eqOn_of_isIVPSolution {f : E → E} (hf : LocallyLipschitz f) {p₀ : E} {h : ℝ}
    {x y : ℝ → E} (hx : IsIVPSolution f {p₀} h x) (hy : IsIVPSolution f {p₀} h y) :
    Set.EqOn x y (Set.Icc 0 h) := by
  have hS_comp : IsCompact ((x '' Set.Icc 0 h) ∪ (y '' Set.Icc 0 h)) :=
    (isCompact_Icc.image_of_continuousOn hx.continuousOn).union
      (isCompact_Icc.image_of_continuousOn hy.continuousOn)
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hS_comp
    (fun z _ ↦ let ⟨L, t, ht, hL⟩ := hf z; ⟨L, t, nhdsWithin_le_nhds ht, hL⟩)
  refine ODE_solution_unique_of_mem_Icc_right (fun _ _ ↦ hK)
    hx.continuousOn (fun t ht ↦ hx.hasDerivWithinAt_Ici_of_mem_Ico ht)
    (fun t ht ↦ Or.inl ⟨t, Ico_subset_Icc_self ht, rfl⟩)
    hy.continuousOn (fun t ht ↦ hy.hasDerivWithinAt_Ici_of_mem_Ico ht)
    (fun t ht ↦ Or.inr ⟨t, Ico_subset_Icc_self ht, rfl⟩) ?_
  have hx0 : x 0 = p₀ := hx.1
  have hy0 : y 0 = p₀ := hy.1
  exact hx0.trans hy0.symm

/-- Well-posedness (existence and uniqueness of trajectories) for `(f, B₀, h)`. -/
@[expose] def IsIVPWellPosed (f : E → E) (B₀ : Set E) (h : ℝ) : Prop :=
  0 < h ∧ ∀ p₀ ∈ B₀,
    ∃ x, IsIVPSolution f {p₀} h x ∧ ∀ y, IsIVPSolution f {p₀} h y → Set.EqOn y x (Set.Icc 0 h)

/-- Definitional expansion of `IsIVPWellPosed`. -/
theorem isIVPWellPosed_def (f : E → E) (B₀ : Set E) (h : ℝ) :
    IsIVPWellPosed f B₀ h ↔
      0 < h ∧ ∀ p₀ ∈ B₀, ∃ x,
        IsIVPSolution f {p₀} h x ∧ ∀ y, IsIVPSolution f {p₀} h y → Set.EqOn y x (Set.Icc 0 h) :=
  Iff.rfl

@[simp, grind =]
theorem isIVPWellPosed_iff (f : E → E) (B₀ : Set E) (h : ℝ) :
    IsIVPWellPosed f B₀ h ↔
      0 < h ∧ ∀ p₀ ∈ B₀, ∃ x,
        IsIVPSolution f {p₀} h x ∧ ∀ y, IsIVPSolution f {p₀} h y → Set.EqOn y x (Set.Icc 0 h) :=
  Iff.rfl

/-- Canonical unique IVP trajectory starting from `p₀ ∈ B₀` under well-posedness `hw`. -/
def ivpSol {f : E → E} {B₀ : Set E} {h : ℝ}
    (hw : IsIVPWellPosed f B₀ h) {p₀ : E} (hp₀ : p₀ ∈ B₀) : ℝ → E :=
  Classical.choose (hw.2 p₀ hp₀)

/-- `ivpSol hw hp₀` is an IVP solution starting at `{p₀}` on `[0, h]`. -/
theorem ivpSol_isIVPSolution {f : E → E} {B₀ : Set E} {h : ℝ}
    (hw : IsIVPWellPosed f B₀ h) {p₀ : E} (hp₀ : p₀ ∈ B₀) :
    IsIVPSolution f {p₀} h (ivpSol hw hp₀) :=
  (Classical.choose_spec (hw.2 p₀ hp₀)).1

/-- Initial value of `ivpSol hw hp₀` at `t = 0`. -/
@[simp]
theorem ivpSol_zero {f : E → E} {B₀ : Set E} {h : ℝ}
    (hw : IsIVPWellPosed f B₀ h) {p₀ : E} (hp₀ : p₀ ∈ B₀) :
    ivpSol hw hp₀ 0 = p₀ :=
  (ivpSol_isIVPSolution hw hp₀).1

/-- Any IVP solution starting at `p₀` agrees with `ivpSol hw hp₀` on `[0, h]`. -/
theorem eqOn_ivpSol {f : E → E} {B₀ : Set E} {h : ℝ}
    (hw : IsIVPWellPosed f B₀ h) {p₀ : E} (hp₀ : p₀ ∈ B₀) {y : ℝ → E}
    (hy : IsIVPSolution f {p₀} h y) : Set.EqOn y (ivpSol hw hp₀) (Set.Icc 0 h) :=
  (Classical.choose_spec (hw.2 p₀ hp₀)).2 y hy

/-- Any IVP solution starting in `B₀` agrees with `ivpSol hw hx.1` on `[0, h]`. -/
theorem IsIVPSolution.eqOn_ivpSol {f : E → E} {B₀ : Set E} {h : ℝ}
    (hw : IsIVPWellPosed f B₀ h) {x : ℝ → E} (hx : IsIVPSolution f B₀ h x) :
    Set.EqOn x (ivpSol hw hx.1) (Set.Icc 0 h) :=
  Papers.arxiv_2604_19068.eqOn_ivpSol hw hx.1 ⟨rfl, hx.2⟩

/-- Monotonicity of `IsIVPWellPosed` with respect to shrinking the initial set. -/
theorem IsIVPWellPosed.mono_init {f : E → E} {B₀ B₁ : Set E} {h : ℝ}
    (hw : IsIVPWellPosed f B₁ h) (hsub : B₀ ⊆ B₁) : IsIVPWellPosed f B₀ h :=
  ⟨hw.1, fun p₀ hp₀ ↦ hw.2 p₀ (hsub hp₀)⟩

/-- Monotonicity of `IsIVPWellPosed` with respect to shrinking the time horizon for locally
Lipschitz vector fields. -/
theorem IsIVPWellPosed.mono_time {f : E → E} {B₀ : Set E} {h h' : ℝ}
    (hw : IsIVPWellPosed f B₀ h) (hf : LocallyLipschitz f) (hh' : 0 < h') (hle : h' ≤ h) :
    IsIVPWellPosed f B₀ h' :=
  ⟨hh', fun _ hp₀ ↦ ⟨ivpSol hw hp₀, (ivpSol_isIVPSolution hw hp₀).restrict_Icc hle,
    fun _ hy ↦ eqOn_of_isIVPSolution hf hy ((ivpSol_isIVPSolution hw hp₀).restrict_Icc hle)⟩⟩

/-- Monotonicity of `IsIVPWellPosed` with respect to shrinking the time horizon for `C^1` vector
fields. -/
theorem IsIVPWellPosed.mono_time_of_contDiff {f : E → E} {B₀ : Set E} {h h' : ℝ}
    (hw : IsIVPWellPosed f B₀ h) (hf : ContDiff ℝ 1 f) (hh' : 0 < h') (hle : h' ≤ h) :
    IsIVPWellPosed f B₀ h' :=
  hw.mono_time hf.locallyLipschitz hh' hle

/-- Reachable end set `End_f(B₀, h) = {x h | x ∈ IVP_f(B₀, h)}`. -/
@[expose] def endSet (f : E → E) (B₀ : Set E) (h : ℝ) : Set E :=
  {y | ∃ x, IsIVPSolution f B₀ h x ∧ x h = y}

/-- Reachable image set `Image_f(B₀, h) = {x t | x ∈ IVP_f(B₀, h), t ∈ [0, h]}`. -/
@[expose] def imageSet (f : E → E) (B₀ : Set E) (h : ℝ) : Set E :=
  {y | ∃ x, IsIVPSolution f B₀ h x ∧ ∃ t ∈ Set.Icc 0 h, x t = y}

/-- Definitional expansion of `endSet`. -/
theorem endSet_def (f : E → E) (B₀ : Set E) (h : ℝ) :
    endSet f B₀ h = {y | ∃ x, IsIVPSolution f B₀ h x ∧ x h = y} := rfl

/-- Definitional expansion of `imageSet`. -/
theorem imageSet_def (f : E → E) (B₀ : Set E) (h : ℝ) :
    imageSet f B₀ h = {y | ∃ x, IsIVPSolution f B₀ h x ∧ ∃ t ∈ Set.Icc 0 h, x t = y} := rfl

@[simp, grind =]
theorem mem_endSet_iff (f : E → E) (B₀ : Set E) (h : ℝ) (y : E) :
    y ∈ endSet f B₀ h ↔ ∃ x, IsIVPSolution f B₀ h x ∧ x h = y := Iff.rfl

@[simp, grind =]
theorem mem_imageSet_iff (f : E → E) (B₀ : Set E) (h : ℝ) (y : E) :
    y ∈ imageSet f B₀ h ↔ ∃ x, IsIVPSolution f B₀ h x ∧ ∃ t ∈ Set.Icc 0 h, x t = y := Iff.rfl

/-- `endSet f B₀ h ⊆ imageSet f B₀ h` whenever `0 ≤ h`. -/
theorem endSet_subset_imageSet {f : E → E} {B₀ : Set E} {h : ℝ} (hh : 0 ≤ h) :
    endSet f B₀ h ⊆ imageSet f B₀ h :=
  fun _ ⟨x, hx, hxy⟩ ↦ ⟨x, hx, h, ⟨hh, le_rfl⟩, hxy⟩

/-- Monotonicity of `endSet` in the initial set. -/
theorem endSet_mono_init (f : E → E) {B₀ B₁ : Set E} (hsub : B₀ ⊆ B₁) (h : ℝ) :
    endSet f B₀ h ⊆ endSet f B₁ h :=
  fun _ ⟨x, hx, hxy⟩ ↦ ⟨x, hx.mono_init hsub, hxy⟩

/-- Monotonicity of `imageSet` in the initial set. -/
theorem imageSet_mono_init (f : E → E) {B₀ B₁ : Set E} (hsub : B₀ ⊆ B₁) (h : ℝ) :
    imageSet f B₀ h ⊆ imageSet f B₁ h :=
  fun _ ⟨x, hx, t, ht, hxt⟩ ↦ ⟨x, hx.mono_init hsub, t, ht, hxt⟩

/-- Monotonicity of `imageSet` with respect to shrinking the time horizon under well-posedness and
local Lipschitzness. -/
theorem imageSet_mono_time {f : E → E} {B₀ : Set E} {h h' : ℝ}
    (hw : IsIVPWellPosed f B₀ h) (hf : LocallyLipschitz f) (hh' : h' ≤ h) :
    imageSet f B₀ h' ⊆ imageSet f B₀ h := by
  rintro y ⟨x, hx, t, ht, rfl⟩
  have heq : x t = ivpSol hw hx.1 t :=
    eqOn_of_isIVPSolution hf ⟨rfl, hx.2⟩ ((ivpSol_isIVPSolution hw hx.1).restrict_Icc hh') ht
  rw [heq]
  exact ⟨ivpSol hw hx.1, (ivpSol_isIVPSolution hw hx.1).mono_init (singleton_subset_iff.mpr hx.1),
    t, Icc_subset_Icc_right hh' ht, rfl⟩

/-- `endSet` distributes over unions of initial sets. -/
theorem endSet_union (f : E → E) (B₁ B₂ : Set E) (h : ℝ) :
    endSet f (B₁ ∪ B₂) h = endSet f B₁ h ∪ endSet f B₂ h := by
  ext y
  simp only [mem_endSet_iff, mem_union, isIVPSolution_iff]
  constructor
  · rintro ⟨x, ⟨hx1 | hx2, hderiv⟩, rfl⟩
    · exact Or.inl ⟨x, ⟨hx1, hderiv⟩, rfl⟩
    · exact Or.inr ⟨x, ⟨hx2, hderiv⟩, rfl⟩
  · rintro (⟨x, ⟨hx1, hderiv⟩, rfl⟩ | ⟨x, ⟨hx2, hderiv⟩, rfl⟩)
    · exact ⟨x, ⟨Or.inl hx1, hderiv⟩, rfl⟩
    · exact ⟨x, ⟨Or.inr hx2, hderiv⟩, rfl⟩

/-- `ivpSol hw hp₀ h` belongs to `endSet f B₀ h`. -/
theorem ivpSol_end_mem_endSet {f : E → E} {B₀ : Set E} {h : ℝ}
    (hw : IsIVPWellPosed f B₀ h) {p₀ : E} (hp₀ : p₀ ∈ B₀) :
    ivpSol hw hp₀ h ∈ endSet f B₀ h :=
  ⟨ivpSol hw hp₀, (ivpSol_isIVPSolution hw hp₀).mono_init (singleton_subset_iff.mpr hp₀), rfl⟩

/-- `ivpSol hw hp₀ t` belongs to `imageSet f B₀ h` for `t ∈ [0, h]`. -/
theorem ivpSol_mem_imageSet {f : E → E} {B₀ : Set E} {h t : ℝ}
    (hw : IsIVPWellPosed f B₀ h) {p₀ : E} (hp₀ : p₀ ∈ B₀) (ht : t ∈ Set.Icc 0 h) :
    ivpSol hw hp₀ t ∈ imageSet f B₀ h :=
  ⟨ivpSol hw hp₀, (ivpSol_isIVPSolution hw hp₀).mono_init (singleton_subset_iff.mpr hp₀),
    t, ht, rfl⟩

/-- Characterization of `endSet f B₀ h` in terms of `ivpSol` under well-posedness. -/
theorem mem_endSet_iff_of_isIVPWellPosed {f : E → E} {B₀ : Set E} {h : ℝ}
    (hw : IsIVPWellPosed f B₀ h) {y : E} :
    y ∈ endSet f B₀ h ↔ ∃ (p₀ : E) (hp₀ : p₀ ∈ B₀), ivpSol hw hp₀ h = y := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x 0, hx.1, ?_⟩
    exact (eqOn_ivpSol hw hx.1 ⟨rfl, hx.2⟩ ⟨hw.1.le, le_rfl⟩).symm
  · rintro ⟨p₀, hp₀, rfl⟩
    exact ivpSol_end_mem_endSet hw hp₀

/-- Characterization of `imageSet f B₀ h` in terms of `ivpSol` under well-posedness. -/
theorem mem_imageSet_iff_of_isIVPWellPosed {f : E → E} {B₀ : Set E} {h : ℝ}
    (hw : IsIVPWellPosed f B₀ h) {y : E} :
    y ∈ imageSet f B₀ h ↔
      ∃ (p₀ : E) (hp₀ : p₀ ∈ B₀) (t : ℝ), t ∈ Set.Icc 0 h ∧ ivpSol hw hp₀ t = y := by
  constructor
  · rintro ⟨x, hx, t, ht, rfl⟩
    refine ⟨x 0, hx.1, t, ht, ?_⟩
    exact (eqOn_ivpSol hw hx.1 ⟨rfl, hx.2⟩ ht).symm
  · rintro ⟨p₀, hp₀, t, ht, rfl⟩
    exact ivpSol_mem_imageSet hw hp₀ ht

/-- `S` is an end-enclosure for `(f, B₀, h)` if `endSet f B₀ h ⊆ S`. -/
@[expose] def IsEndEnclosure (f : E → E) (B₀ : Set E) (h : ℝ) (S : Set E) : Prop :=
  endSet f B₀ h ⊆ S

/-- `F` is a full-enclosure for `(f, B₀, h)` if `imageSet f B₀ h ⊆ F`. -/
@[expose] def IsFullEnclosure (f : E → E) (B₀ : Set E) (h : ℝ) (F : Set E) : Prop :=
  imageSet f B₀ h ⊆ F

/-- Definitional expansion of `IsEndEnclosure`. -/
theorem isEndEnclosure_def (f : E → E) (B₀ : Set E) (h : ℝ) (S : Set E) :
    IsEndEnclosure f B₀ h S ↔ endSet f B₀ h ⊆ S := Iff.rfl

/-- Definitional expansion of `IsFullEnclosure`. -/
theorem isFullEnclosure_def (f : E → E) (B₀ : Set E) (h : ℝ) (F : Set E) :
    IsFullEnclosure f B₀ h F ↔ imageSet f B₀ h ⊆ F := Iff.rfl

@[simp, grind =]
theorem isEndEnclosure_iff (f : E → E) (B₀ : Set E) (h : ℝ) (S : Set E) :
    IsEndEnclosure f B₀ h S ↔ endSet f B₀ h ⊆ S := Iff.rfl

@[simp, grind =]
theorem isFullEnclosure_iff (f : E → E) (B₀ : Set E) (h : ℝ) (F : Set E) :
    IsFullEnclosure f B₀ h F ↔ imageSet f B₀ h ⊆ F := Iff.rfl

/-- Monotonicity of `IsEndEnclosure` under enlarging the enclosing set. -/
theorem IsEndEnclosure.mono {f : E → E} {B₀ S₁ S₂ : Set E} {h : ℝ}
    (hE : IsEndEnclosure f B₀ h S₁) (hsub : S₁ ⊆ S₂) : IsEndEnclosure f B₀ h S₂ :=
  hE.trans hsub

/-- Monotonicity of `IsEndEnclosure` under shrinking the initial set. -/
theorem IsEndEnclosure.mono_init {f : E → E} {B₀ B₁ S : Set E} {h : ℝ}
    (hE : IsEndEnclosure f B₁ h S) (hsub : B₀ ⊆ B₁) : IsEndEnclosure f B₀ h S :=
  (endSet_mono_init f hsub h).trans hE

/-- Monotonicity of `IsFullEnclosure` under enlarging the enclosing set. -/
theorem IsFullEnclosure.mono {f : E → E} {B₀ F₁ F₂ : Set E} {h : ℝ}
    (hF : IsFullEnclosure f B₀ h F₁) (hsub : F₁ ⊆ F₂) : IsFullEnclosure f B₀ h F₂ :=
  hF.trans hsub

/-- Monotonicity of `IsFullEnclosure` under shrinking the initial set. -/
theorem IsFullEnclosure.mono_init {f : E → E} {B₀ B₁ F : Set E} {h : ℝ}
    (hF : IsFullEnclosure f B₁ h F) (hsub : B₀ ⊆ B₁) : IsFullEnclosure f B₀ h F :=
  (imageSet_mono_init f hsub h).trans hF

/-- Monotonicity of `IsFullEnclosure` under shrinking the time horizon under well-posedness and
local Lipschitzness. -/
theorem IsFullEnclosure.mono_time {f : E → E} {B₀ F : Set E} {h h' : ℝ}
    (hF : IsFullEnclosure f B₀ h F) (hw : IsIVPWellPosed f B₀ h) (hf : LocallyLipschitz f)
    (hh' : h' ≤ h) : IsFullEnclosure f B₀ h' F :=
  (imageSet_mono_time hw hf hh').trans hF

/-- Every full-enclosure for `(f, B₀, h)` with `0 ≤ h` is also an end-enclosure. -/
theorem IsFullEnclosure.isEndEnclosure {f : E → E} {B₀ F : Set E} {h : ℝ}
    (hF : IsFullEnclosure f B₀ h F) (hh : 0 ≤ h) : IsEndEnclosure f B₀ h F :=
  (endSet_subset_imageSet hh).trans hF

/-- Evaluation of `IsEndEnclosure` along an `IsIVPSolution`. -/
theorem IsEndEnclosure.mem_of_isIVPSolution {f : E → E} {B₀ S : Set E} {h : ℝ} {x : ℝ → E}
    (hE : IsEndEnclosure f B₀ h S) (hx : IsIVPSolution f B₀ h x) : x h ∈ S :=
  hE ⟨x, hx, rfl⟩

/-- Evaluation of `IsFullEnclosure` along an `IsIVPSolution` at any `t ∈ [0, h]`. -/
theorem IsFullEnclosure.mem_of_isIVPSolution {f : E → E} {B₀ F : Set E} {h t : ℝ} {x : ℝ → E}
    (hF : IsFullEnclosure f B₀ h F) (hx : IsIVPSolution f B₀ h x) (ht : t ∈ Set.Icc 0 h) :
    x t ∈ F :=
  hF ⟨x, hx, t, ht, rfl⟩

/-- `C` is an `ε`-cover of `endSet f B₀ h` if
`endSet f B₀ h ⊆ ⋃ B ∈ C, B ⊆ endSet f B₀ h + [-ε, ε]^n`. -/
@[expose] def IsEpsCover {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (B₀ : Set (EuclideanSpace ℝ (Fin n))) (h ε : ℝ)
    (C : Finset (IntervalBox n)) : Prop :=
  endSet f B₀ h ⊆ (⋃ B ∈ C, (B : Set (EuclideanSpace ℝ (Fin n)))) ∧
    (⋃ B ∈ C, (B : Set (EuclideanSpace ℝ (Fin n)))) ⊆
      endSet f B₀ h + ((IntervalBox.centered (0 : EuclideanSpace ℝ (Fin n)) ε : IntervalBox n) :
        Set (EuclideanSpace ℝ (Fin n)))

/-- Definitional expansion of `IsEpsCover`. -/
theorem isEpsCover_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (B₀ : Set (EuclideanSpace ℝ (Fin n))) (h ε : ℝ) (C : Finset (IntervalBox n)) :
    IsEpsCover f B₀ h ε C ↔
      endSet f B₀ h ⊆ (⋃ B ∈ C, (B : Set (EuclideanSpace ℝ (Fin n)))) ∧
        (⋃ B ∈ C, (B : Set (EuclideanSpace ℝ (Fin n)))) ⊆
          endSet f B₀ h + ((IntervalBox.centered (0 : EuclideanSpace ℝ (Fin n)) ε : IntervalBox n) :
            Set (EuclideanSpace ℝ (Fin n))) :=
  Iff.rfl

@[simp, grind =]
theorem isEpsCover_iff {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (B₀ : Set (EuclideanSpace ℝ (Fin n))) (h ε : ℝ) (C : Finset (IntervalBox n)) :
    IsEpsCover f B₀ h ε C ↔
      endSet f B₀ h ⊆ (⋃ B ∈ C, (B : Set (EuclideanSpace ℝ (Fin n)))) ∧
        (⋃ B ∈ C, (B : Set (EuclideanSpace ℝ (Fin n)))) ⊆
          endSet f B₀ h + ((IntervalBox.centered (0 : EuclideanSpace ℝ (Fin n)) ε : IntervalBox n) :
            Set (EuclideanSpace ℝ (Fin n))) :=
  Iff.rfl

/-- An `ε`-cover yields an end-enclosure given by the union of its boxes. -/
theorem IsEpsCover.isEndEnclosure {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {B₀ : Set (EuclideanSpace ℝ (Fin n))} {h ε : ℝ} {C : Finset (IntervalBox n)}
    (hC : IsEpsCover f B₀ h ε C) :
    IsEndEnclosure f B₀ h (⋃ B ∈ C, (B : Set (EuclideanSpace ℝ (Fin n)))) :=
  hC.1

/-- Monotonicity of `IsEpsCover` in the tolerance `ε`. -/
theorem IsEpsCover.mono {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {B₀ : Set (EuclideanSpace ℝ (Fin n))} {h ε₁ ε₂ : ℝ} {C : Finset (IntervalBox n)}
    (hC : IsEpsCover f B₀ h ε₁ C) (hε : ε₁ ≤ ε₂) : IsEpsCover f B₀ h ε₂ C :=
  ⟨hC.1, hC.2.trans (add_subset_add_left (IntervalBox.centered_mono 0 hε))⟩

/-- Union of `ε`-covers over a union of initial sets. -/
theorem IsEpsCover.union {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {B₁ B₂ : Set (EuclideanSpace ℝ (Fin n))} {h ε : ℝ} {C₁ C₂ : Finset (IntervalBox n)}
    (h₁ : IsEpsCover f B₁ h ε C₁) (h₂ : IsEpsCover f B₂ h ε C₂) :
    IsEpsCover f (B₁ ∪ B₂) h ε (C₁ ∪ C₂) := by
  have hU : (⋃ B ∈ C₁ ∪ C₂, (B : Set (EuclideanSpace ℝ (Fin n)))) =
      (⋃ B ∈ C₁, (B : Set _)) ∪ (⋃ B ∈ C₂, (B : Set _)) := by
    ext x; simp [or_and_right, exists_or]
  rw [isEpsCover_iff, endSet_union, hU]
  refine ⟨union_subset_union h₁.1 h₂.1, union_subset ?_ ?_⟩
  · exact h₁.2.trans (add_subset_add_right subset_union_left)
  · exact h₂.2.trans (add_subset_add_right subset_union_right)

/-- Assembling an `ε`-cover of `endSet f B₀ h` from `ε`-covers on each of the $2^n$ bisected
subboxes `S ∈ B₀.split`. -/
theorem isEpsCover_of_split {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (B₀ : IntervalBox n) {h ε : ℝ}
    (subCover : IntervalBox n → Finset (IntervalBox n))
    (hsub : ∀ S ∈ B₀.split, IsEpsCover f S h ε (subCover S)) :
    IsEpsCover f B₀ h ε (B₀.split.biUnion subCover) := by
  refine ⟨?_, ?_⟩
  · rintro y ⟨x, hx, rfl⟩
    have hx₀ : x 0 ∈ (B₀ : Set (EuclideanSpace ℝ (Fin n))) := hx.1
    rw [← IntervalBox.iUnion_split_eq B₀] at hx₀
    obtain ⟨S, hS, hxS⟩ := mem_iUnion₂.mp hx₀
    have hyS : x h ∈ endSet f S h := ⟨x, ⟨hxS, hx.2⟩, rfl⟩
    obtain ⟨B, hB, hyB⟩ := mem_iUnion₂.mp ((hsub S hS).1 hyS)
    exact mem_iUnion₂.mpr ⟨B, Finset.mem_biUnion.mpr ⟨S, hS, hB⟩, hyB⟩
  · refine iUnion₂_subset fun B hB ↦ ?_
    obtain ⟨S, hS, hBS⟩ := Finset.mem_biUnion.mp hB
    have h1 : (B : Set (EuclideanSpace ℝ (Fin n))) ⊆
        ⋃ B' ∈ subCover S, (B' : Set (EuclideanSpace ℝ (Fin n))) :=
      fun x hx ↦ mem_iUnion₂.mpr ⟨B, hBS, hx⟩
    have h2 := (hsub S hS).2
    have h3 : endSet f S h ⊆ endSet f B₀ h := endSet_mono_init f (by
      obtain ⟨σ, rfl⟩ := (IntervalBox.mem_split_iff B₀ S).mp hS
      exact IntervalBox.splitAt_subset B₀ σ) h
    exact (h1.trans h2).trans (add_subset_add_right h3)

end IVP

/-! ### 3. Analytical Bridges: Taylor Remainder and Local Trapping -/

section AnalyticBridges

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If `K : Set E` is closed and convex, `w : ℝ → ℝ` is continuous and nonnegative on `[0, 1]`
with `∫ t in 0..1, w t = 1`, and `g : ℝ → E` is continuous on `[0, 1]` with values in `K`, then
the weighted integral `∫ t in 0..1, w t • g t` lies in `K`. -/
theorem closedConvex_integral_mem [CompleteSpace E] {K : Set E} (hKc : Convex ℝ K)
    (hKcl : IsClosed K) {w : ℝ → ℝ} (hwc : ContinuousOn w (Set.Icc 0 1))
    (hw0 : ∀ t ∈ Set.Icc 0 1, 0 ≤ w t) (hw1 : ∫ t in (0 : ℝ)..1, w t = 1)
    {g : ℝ → E} (hgc : ContinuousOn g (Set.Icc 0 1)) (hgK : ∀ t ∈ Set.Icc 0 1, g t ∈ K) :
    (∫ t in (0 : ℝ)..1, w t • g t) ∈ K := by
  by_contra hmem
  obtain ⟨L, u, hLu, hKgt⟩ := geometric_hahn_banach_point_closed hKc hKcl hmem
  have hint_wg : IntervalIntegrable (fun t ↦ w t • g t) volume 0 1 :=
    (hwc.smul hgc).intervalIntegrable_of_Icc zero_le_one
  have hint_w : IntervalIntegrable w volume 0 1 :=
    hwc.intervalIntegrable_of_Icc zero_le_one
  have hint_Lwg : IntervalIntegrable (fun t ↦ L (w t • g t)) volume 0 1 :=
    (L.continuous.comp_continuousOn (hwc.smul hgc)).intervalIntegrable_of_Icc zero_le_one
  have hmono : ∫ t in (0 : ℝ)..1, w t * u ≤ ∫ t in (0 : ℝ)..1, L (w t • g t) := by
    refine intervalIntegral.integral_mono_on zero_le_one (hint_w.mul_const u) hint_Lwg ?_
    intro t ht
    rw [map_smul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hKgt (g t) (hgK t ht)).le (hw0 t ht)
  rw [intervalIntegral.integral_mul_const, hw1, one_mul,
    L.intervalIntegral_comp_comm hint_wg] at hmono
  exact absurd hmono (not_le_of_gt hLu)

private lemma tendsto_autonomousTaylorStep {f : E → E} {p : ℕ}
    (hf : ContDiff ℝ (p : ℕ∞ω) f) {u : ℕ → E} {v : ℕ → ℝ} {y : E} {s : ℝ}
    (hu : Tendsto u atTop (𝓝 y)) (hv : Tendsto v atTop (𝓝 s)) :
    Tendsto (fun k ↦ ODE.autonomousTaylorStep f p (u k) (v k)) atTop
      (𝓝 (ODE.autonomousTaylorStep f p y s)) := by
  simp_rw [ODE.autonomousTaylorStep_def]
  refine tendsto_finsetSum _ fun n hn ↦ ?_
  have hnp : n ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  have hr : (0 : ℕ∞ω) + (n : ℕ∞ω) ≤ (p : ℕ∞ω) + 1 := by
    rw [zero_add]
    exact le_trans (Nat.cast_le.mpr hnp) le_self_add
  have hcont : Continuous (ODE.autonomousJet f n) := (ODE.contDiff_autonomousJet hf hr).continuous
  exact ((hv.pow n).div_const _).smul ((hcont.tendsto y).comp hu)

private lemma integral_one_sub_pow_mul_succ (p : ℕ) :
    ∫ u in (0 : ℝ)..1, (p + 1 : ℝ) * (1 - u) ^ p = 1 := by
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_left (fun s : ℝ ↦ s ^ p) 1, sub_zero, sub_self]
  have hderiv : ∀ u ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ s ^ (p + 1) / (p + 1 : ℝ)) (u ^ p) u := fun u _ ↦ by
    have hne : (p + 1 : ℝ) ≠ 0 := by positivity
    convert (hasDerivAt_pow (p + 1) u).div_const (p + 1 : ℝ) using 1
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
    field_simp [hne]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_pow p).intervalIntegrable 0 1)]
  simp only [one_pow, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true,
    zero_pow, zero_div, sub_zero]
  have hne : (p + 1 : ℝ) ≠ 0 := by positivity
  field_simp [hne]

private lemma sub_autonomousTaylorStep_interior_mem [CompleteSpace E]
    {f : E → E} {B₀ : Set E} {h t₀ dt ε : ℝ} {x : ℝ → E} {p : ℕ} {K : Set E}
    (hx : IsIVPSolution f B₀ h x) (hf : ContDiff ℝ (p : ℕ∞ω) f)
    (hjet_cont : Continuous (ODE.autonomousJet f (p + 1)))
    (ht₀ : 0 ≤ t₀) (hle : t₀ + dt ≤ h) (hε_pos : 0 < ε) (hd_pos : 0 < dt - 2 * ε)
    (hKc : Convex ℝ K) (hKcl : IsClosed K)
    (hKsub : (ODE.autonomousJet f (p + 1)) '' (x '' Set.Icc t₀ (t₀ + dt)) ⊆ K) :
    ((dt - 2 * ε) ^ (p + 1) / ((p + 1).factorial : ℝ))⁻¹ •
      (x (t₀ + dt - ε) - ODE.autonomousTaylorStep f p (x (t₀ + ε)) (dt - 2 * ε)) ∈ K := by
  let a := t₀ + ε
  let d := dt - 2 * ε
  have had : a + d = t₀ + dt - ε := by dsimp [a, d]; ring
  have hsub_open : uIcc a (a + d) ⊆ Set.Ioo 0 h := by
    rw [uIcc_of_le (by linarith [hd_pos])]
    intro t ht
    exact ⟨by linarith [ht₀, hε_pos, ht.1], by linarith [hle, hε_pos, had, ht.2]⟩
  have hint_eq := ODE.sub_autonomousTaylorStep_eq_integral isOpen_Ioo hsub_open
    (fun t ht ↦ hx.hasDerivAt_of_mem_Ioo ht) hf (t₀ := a) (dt := d)
  have hscale :
      ∫ t in a..(a + d),
        (((a + d) - t) ^ p / (p.factorial : ℝ)) • ODE.autonomousJet f (p + 1) (x t) =
      d • ∫ u in (0 : ℝ)..1,
        ((d * (1 - u)) ^ p / (p.factorial : ℝ)) • ODE.autonomousJet f (p + 1) (x (a + d * u)) := by
    have h := intervalIntegral.smul_integral_comp_add_mul
      (fun t ↦ (((a + d) - t) ^ p / (p.factorial : ℝ)) • ODE.autonomousJet f (p + 1) (x t))
      d a (a := 0) (b := 1)
    simp only [mul_zero, add_zero, mul_one] at h
    rw [← h]
    refine congrArg (d • ·) (intervalIntegral.integral_congr fun u _ ↦ ?_)
    have harg : a + d - (a + d * u) = d * (1 - u) := by ring
    rw [harg]
  have hsc : ∀ u : ℝ,
      ((d * (1 - u)) ^ p / (p.factorial : ℝ)) =
        (d ^ p / ((p + 1).factorial : ℝ)) * ((p + 1 : ℝ) * (1 - u) ^ p) := fun u ↦ by
    rw [mul_pow, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hp_ne : (p.factorial : ℝ) ≠ 0 := by positivity
    have hp1_ne : (p + 1 : ℝ) ≠ 0 := by positivity
    field_simp [hp_ne, hp1_ne]
  have hpull :
      ∫ u in (0 : ℝ)..1,
        ((d * (1 - u)) ^ p / (p.factorial : ℝ)) • ODE.autonomousJet f (p + 1) (x (a + d * u)) =
      (d ^ p / ((p + 1).factorial : ℝ)) • ∫ u in (0 : ℝ)..1,
        ((p + 1 : ℝ) * (1 - u) ^ p) • ODE.autonomousJet f (p + 1) (x (a + d * u)) := by
    rw [← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [hsc u, smul_smul]
  let ck := d ^ (p + 1) / ((p + 1).factorial : ℝ)
  have hcoeff : ck⁻¹ * d * (d ^ p / ((p + 1).factorial : ℝ)) = 1 := by
    dsimp [ck]
    rw [pow_succ']
    have hd_ne : d ≠ 0 := hd_pos.ne'
    have hfac_ne : ((p + 1).factorial : ℝ) ≠ 0 := by positivity
    field_simp [hd_ne, hfac_ne]
  have hnorm_eq :
      ck⁻¹ • (x (t₀ + dt - ε) - ODE.autonomousTaylorStep f p (x a) d) =
        ∫ u in (0 : ℝ)..1, ((p + 1 : ℝ) * (1 - u) ^ p) •
          ODE.autonomousJet f (p + 1) (x (a + d * u)) := by
    rw [← had, hint_eq, hscale, hpull, smul_smul, smul_smul, hcoeff, one_smul]
  change ck⁻¹ • (x (t₀ + dt - ε) - ODE.autonomousTaylorStep f p (x a) d) ∈ K
  rw [hnorm_eq]
  have hw_cont : ContinuousOn (fun u : ℝ ↦ (p + 1 : ℝ) * (1 - u) ^ p) (Set.Icc 0 1) :=
    (continuous_const.mul ((continuous_const.sub continuous_id).pow p)).continuousOn
  have hw_nonneg : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ (p + 1 : ℝ) * (1 - u) ^ p := fun u hu ↦
    mul_nonneg (by positivity) (pow_nonneg (sub_nonneg.mpr hu.2) p)
  have hmaps_h : MapsTo (fun u : ℝ ↦ a + d * u) (Set.Icc 0 1) (Set.Icc 0 h) := fun u hu ↦
    ⟨by nlinarith [ht₀, hε_pos, hd_pos.le, hu.1], by
      have h1 : d * u ≤ d := mul_le_of_le_one_right hd_pos.le hu.2
      linarith [hle, hε_pos, had]⟩
  have hg_cont : ContinuousOn (fun u : ℝ ↦ ODE.autonomousJet f (p + 1) (x (a + d * u)))
      (Set.Icc 0 1) :=
    hjet_cont.comp_continuousOn
      (hx.continuousOn.comp (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
        hmaps_h)
  have hg_mem : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ODE.autonomousJet f (p + 1) (x (a + d * u)) ∈ K := fun u hu ↦ by
    refine hKsub ⟨x (a + d * u), ⟨a + d * u, ⟨?_, ?_⟩, rfl⟩, rfl⟩
    · nlinarith [hε_pos, hd_pos.le, hu.1]
    · have h1 : d * u ≤ d := mul_le_of_le_one_right hd_pos.le hu.2
      linarith [hε_pos, had]
  exact closedConvex_integral_mem hKc hKcl hw_cont hw_nonneg
    (integral_one_sub_pow_mul_succ p) hg_cont hg_mem

/-- **Autonomous Taylor remainder inclusion on closed solution intervals `[t₀, t₀ + dt]`**:
for any `IsIVPSolution f B₀ h x` of a `C^p` field `f` and any closed convex set `K` containing
`ODE.autonomousJet f (p + 1)` along `x '' [t₀, t₀ + dt]` (with `0 ≤ t₀`, `0 ≤ dt`,
`t₀ + dt ≤ h`), the remainder `x (t₀ + dt) - ODE.autonomousTaylorStep f p (x t₀) dt` lies in
`(dt ^ (p + 1) / (p + 1)!) • K`, including the boundary endpoints `t₀ = 0` and `t₀ + dt = h`. -/
theorem sub_autonomousTaylorStep_mem_of_isIVPSolution [CompleteSpace E]
    {f : E → E} {B₀ : Set E} {h t₀ dt : ℝ} {x : ℝ → E} {p : ℕ} {K : Set E}
    (hx : IsIVPSolution f B₀ h x) (hf : ContDiff ℝ (p : ℕ∞ω) f)
    (ht₀ : 0 ≤ t₀) (hdt : 0 ≤ dt) (hle : t₀ + dt ≤ h)
    (hKc : Convex ℝ K) (hKcl : IsClosed K)
    (hKsub : (ODE.autonomousJet f (p + 1)) '' (x '' Set.Icc t₀ (t₀ + dt)) ⊆ K) :
    x (t₀ + dt) - ODE.autonomousTaylorStep f p (x t₀) dt ∈
      (dt ^ (p + 1) / ((p + 1).factorial : ℝ)) • K := by
  rcases hdt.eq_or_lt with rfl | hdt_pos
  · have hmem0 : ODE.autonomousJet f (p + 1) (x t₀) ∈ K :=
      hKsub ⟨x t₀, ⟨t₀, ⟨le_rfl, by linarith⟩, rfl⟩, rfl⟩
    refine ⟨ODE.autonomousJet f (p + 1) (x t₀), hmem0, ?_⟩
    simp
  have hjet_cont : Continuous (ODE.autonomousJet f (p + 1)) := by
    have hr : (0 : ℕ∞ω) + ((p + 1 : ℕ) : ℕ∞ω) ≤ (p : ℕ∞ω) + 1 := by
      rw [zero_add]
      push_cast
      exact le_rfl
    exact (ODE.contDiff_autonomousJet hf hr).continuous
  have hε_tend : Tendsto (fun k : ℕ ↦ dt / ((k : ℝ) + 3)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hstep : ∀ k : ℕ,
      (((dt - 2 * (dt / ((k : ℝ) + 3))) ^ (p + 1) / ((p + 1).factorial : ℝ))⁻¹ •
        (x (t₀ + dt - dt / ((k : ℝ) + 3)) -
          ODE.autonomousTaylorStep f p (x (t₀ + dt / ((k : ℝ) + 3)))
            (dt - 2 * (dt / ((k : ℝ) + 3))))) ∈ K := by
    intro k
    have hε_pos : 0 < dt / ((k : ℝ) + 3) := by positivity
    have hk3 : (2 : ℝ) < (k : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hfrac : 2 / ((k : ℝ) + 3) < 1 := (div_lt_one (by positivity)).mpr hk3
    have hmul : 2 * (dt / ((k : ℝ) + 3)) = (2 / ((k : ℝ) + 3)) * dt := by ring
    have hd_pos : 0 < dt - 2 * (dt / ((k : ℝ) + 3)) := by
      rw [hmul]
      exact sub_pos.mpr (mul_lt_of_lt_one_left hdt_pos hfrac)
    exact sub_autonomousTaylorStep_interior_mem hx hf hjet_cont ht₀ hle hε_pos hd_pos hKc hKcl
      hKsub
  have hlim_pt1 : Tendsto (fun k : ℕ ↦ t₀ + dt - dt / ((k : ℝ) + 3))
      atTop (𝓝[Set.Icc 0 h] (t₀ + dt)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨by simpa only [sub_zero] using tendsto_const_nhds.sub hε_tend,
      Eventually.of_forall fun k ↦ ?_⟩
    have hε_pos : 0 < dt / ((k : ℝ) + 3) := by positivity
    have hε_le : dt / ((k : ℝ) + 3) ≤ dt :=
      div_le_self hdt_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) k])
    exact ⟨by linarith, by linarith⟩
  have hlim_pt0 : Tendsto (fun k : ℕ ↦ t₀ + dt / ((k : ℝ) + 3))
      atTop (𝓝[Set.Icc 0 h] t₀) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨by simpa only [add_zero] using tendsto_const_nhds.add hε_tend,
      Eventually.of_forall fun k ↦ ?_⟩
    have hε_pos : 0 < dt / ((k : ℝ) + 3) := by positivity
    have hε_le : dt / ((k : ℝ) + 3) ≤ dt :=
      div_le_self hdt_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) k])
    exact ⟨by linarith, by linarith⟩
  have hlim_x1 : Tendsto (fun k : ℕ ↦ x (t₀ + dt - dt / ((k : ℝ) + 3)))
      atTop (𝓝 (x (t₀ + dt))) :=
    (hx.continuousOn (t₀ + dt) ⟨by linarith, hle⟩).tendsto.comp hlim_pt1
  have hlim_x0 : Tendsto (fun k : ℕ ↦ x (t₀ + dt / ((k : ℝ) + 3))) atTop (𝓝 (x t₀)) :=
    (hx.continuousOn t₀ ⟨ht₀, by linarith⟩).tendsto.comp hlim_pt0
  have hlim_d : Tendsto (fun k : ℕ ↦ dt - 2 * (dt / ((k : ℝ) + 3))) atTop (𝓝 dt) := by
    simpa only [mul_zero, sub_zero] using tendsto_const_nhds.sub (tendsto_const_nhds.mul hε_tend)
  have hlim_tay : Tendsto (fun k : ℕ ↦
      ODE.autonomousTaylorStep f p (x (t₀ + dt / ((k : ℝ) + 3))) (dt - 2 * (dt / ((k : ℝ) + 3))))
      atTop (𝓝 (ODE.autonomousTaylorStep f p (x t₀) dt)) :=
    tendsto_autonomousTaylorStep hf hlim_x0 hlim_d
  have hlim_inv : Tendsto
      (fun k : ℕ ↦ ((dt - 2 * (dt / ((k : ℝ) + 3))) ^ (p + 1) / ((p + 1).factorial : ℝ))⁻¹)
      atTop (𝓝 (dt ^ (p + 1) / ((p + 1).factorial : ℝ))⁻¹) :=
    ((hlim_d.pow (p + 1)).div_const _).inv₀ (by positivity)
  have hlim_quot : Tendsto
      (fun k : ℕ ↦ (((dt - 2 * (dt / ((k : ℝ) + 3))) ^ (p + 1) / ((p + 1).factorial : ℝ))⁻¹ •
        (x (t₀ + dt - dt / ((k : ℝ) + 3)) -
          ODE.autonomousTaylorStep f p (x (t₀ + dt / ((k : ℝ) + 3)))
            (dt - 2 * (dt / ((k : ℝ) + 3))))))
      atTop (𝓝 ((dt ^ (p + 1) / ((p + 1).factorial : ℝ))⁻¹ •
        (x (t₀ + dt) - ODE.autonomousTaylorStep f p (x t₀) dt))) :=
    hlim_inv.smul (hlim_x1.sub hlim_tay)
  have hmem_lim :
      (dt ^ (p + 1) / ((p + 1).factorial : ℝ))⁻¹ •
        (x (t₀ + dt) - ODE.autonomousTaylorStep f p (x t₀) dt) ∈ K :=
    hKcl.mem_of_tendsto hlim_quot (Eventually.of_forall hstep)
  refine ⟨(dt ^ (p + 1) / ((p + 1).factorial : ℝ))⁻¹ •
    (x (t₀ + dt) - ODE.autonomousTaylorStep f p (x t₀) dt), hmem_lim, ?_⟩
  have hc₀_ne : dt ^ (p + 1) / ((p + 1).factorial : ℝ) ≠ 0 := by positivity
  dsimp only
  rw [smul_smul, mul_inv_cancel₀ hc₀_ne, one_smul]

/-- **Autonomous Taylor remainder norm bound on closed solution intervals `[t₀, t₀ + dt]`**:
if `‖ODE.autonomousJet f (p + 1) (x t)‖ ≤ M` for all `t ∈ [t₀, t₀ + dt]`, then
`‖x (t₀ + dt) - ODE.autonomousTaylorStep f p (x t₀) dt‖ ≤ M * dt ^ (p + 1) / (p + 1)!`. -/
theorem norm_sub_autonomousTaylorStep_le_of_isIVPSolution [CompleteSpace E]
    {f : E → E} {B₀ : Set E} {h t₀ dt M : ℝ} {x : ℝ → E} {p : ℕ}
    (hx : IsIVPSolution f B₀ h x) (hf : ContDiff ℝ (p : ℕ∞ω) f)
    (ht₀ : 0 ≤ t₀) (hdt : 0 ≤ dt) (hle : t₀ + dt ≤ h)
    (hM : ∀ t ∈ Set.Icc t₀ (t₀ + dt), ‖ODE.autonomousJet f (p + 1) (x t)‖ ≤ M) :
    ‖x (t₀ + dt) - ODE.autonomousTaylorStep f p (x t₀) dt‖ ≤
      M * dt ^ (p + 1) / ((p + 1).factorial : ℝ) := by
  have hmem : x (t₀ + dt) - ODE.autonomousTaylorStep f p (x t₀) dt ∈
      (dt ^ (p + 1) / ((p + 1).factorial : ℝ)) • Metric.closedBall (0 : E) M := by
    refine sub_autonomousTaylorStep_mem_of_isIVPSolution hx hf ht₀ hdt hle
      (convex_closedBall (0 : E) M) isClosed_closedBall ?_
    rintro y ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    simpa [Metric.mem_closedBall, dist_zero_right] using hM t ht
  rcases hmem with ⟨y, hy, heq⟩
  dsimp only at heq
  rw [Metric.mem_closedBall, dist_zero_right] at hy
  have hfac_nn : 0 ≤ dt ^ (p + 1) / ((p + 1).factorial : ℝ) := by positivity
  calc ‖x (t₀ + dt) - ODE.autonomousTaylorStep f p (x t₀) dt‖
      = ‖(dt ^ (p + 1) / ((p + 1).factorial : ℝ)) • y‖ := by rw [← heq]
    _ = (dt ^ (p + 1) / ((p + 1).factorial : ℝ)) * ‖y‖ := by
        rw [norm_smul, Real.norm_of_nonneg hfac_nn]
    _ ≤ (dt ^ (p + 1) / ((p + 1).factorial : ℝ)) * M :=
        mul_le_mul_of_nonneg_left hy hfac_nn
    _ = M * dt ^ (p + 1) / ((p + 1).factorial : ℝ) := by ring

/-- Local well-posedness and closed-ball full enclosure when `f` is Lipschitz on
`Metric.closedBall q₀ R` and bounded in norm by `L` with `r₀ + L * h < R`. -/
theorem isIVPWellPosed_closedBall_of_lipschitzOnWith [CompleteSpace E]
    {f : E → E} {q₀ : E} {r₀ h L R : ℝ} {K : ℝ≥0}
    (hf : LipschitzOnWith K f (Metric.closedBall q₀ R))
    (hr₀ : 0 ≤ r₀) (hh : 0 < h) (hL : 0 ≤ L) (hR : r₀ + L * h < R)
    (hbound : ∀ y ∈ Metric.closedBall q₀ R, ‖f y‖ ≤ L) :
    IsIVPWellPosed f (Metric.closedBall q₀ r₀) h ∧
      IsFullEnclosure f (Metric.closedBall q₀ r₀) h (Metric.closedBall q₀ R) := by
  have hR_pos : 0 < R := by linarith [mul_nonneg hL hh.le]
  let g : E → E := f ∘ TauCeti.centeredRadialRetraction q₀ R
  have hg : LipschitzWith (K * 2) g := hf.comp_centeredRadialRetraction hR_pos.le
  have hg_bound : ∀ y : E, ‖g y‖ ≤ L := fun y ↦
    hbound _ (TauCeti.centeredRadialRetraction_mem_closedBall hR_pos.le y)
  have hg_eq : ∀ y ∈ Metric.closedBall q₀ R, g y = f y := fun y hy ↦ by
    dsimp [g]
    rw [TauCeti.centeredRadialRetraction_of_mem_closedBall hy]
  have htrap : ∀ {p₀ : E} {y : ℝ → E}, p₀ ∈ Metric.closedBall q₀ r₀ →
      IsIVPSolution f {p₀} h y → ∀ t ∈ Set.Icc 0 h, y t ∈ Metric.closedBall q₀ R := by
    intro p₀ y hp₀ hy
    let S : Set ℝ := Set.Icc 0 h ∩ (fun t ↦ dist (y t) q₀) ⁻¹' Set.Ici R
    have hS_empty : S = ∅ := by
      by_contra hne
      obtain ⟨tne, htne⟩ := Set.nonempty_iff_ne_empty.mpr hne
      have hS_closed : IsClosed S :=
        ((continuous_dist.comp (continuous_id.prodMk continuous_const)).comp_continuousOn
          hy.continuousOn).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
      have hS_bdd : BddBelow S := ⟨0, fun t ht ↦ ht.1.1⟩
      let τ := sInf S
      have hτ_mem : τ ∈ S := hS_closed.csInf_mem ⟨tne, htne⟩ hS_bdd
      have hτ_pos : 0 < τ := by
        rcases hτ_mem.1.1.eq_or_lt with h0 | hpos
        · have hy0 : y 0 = p₀ := hy.1
          have hd0 : dist (y 0) q₀ < R := by
            rw [hy0]
            exact (Metric.mem_closedBall.mp hp₀).trans_lt (by linarith [mul_nonneg hL hh.le])
          exfalso
          exact absurd hτ_mem.2 (not_le.mpr (h0 ▸ hd0))
        · exact hpos
      have hmvt : ‖y τ - y 0‖ ≤ L * (τ - 0) := by
        have hy_τ := hy.restrict_Icc hτ_mem.1.2
        refine norm_image_sub_le_of_norm_deriv_le_segment' hy_τ.2 (fun t ht ↦ ?_) τ
          ⟨hτ_pos.le, le_rfl⟩
        have hlt_R : dist (y t) q₀ < R := by
          by_contra hnot
          have htS : t ∈ S := ⟨⟨ht.1, ht.2.le.trans hτ_mem.1.2⟩, not_lt.mp hnot⟩
          exact absurd (csInf_le hS_bdd htS) (not_le.mpr ht.2)
        exact hbound (y t) (Metric.mem_closedBall.mpr hlt_R.le)
      have hdist_τ : dist (y τ) q₀ < R := by
        calc dist (y τ) q₀
            ≤ dist (y τ) (y 0) + dist (y 0) q₀ := dist_triangle _ _ _
          _ = ‖y τ - y 0‖ + dist p₀ q₀ := by
              rw [dist_eq_norm, show y 0 = p₀ from hy.1]
          _ ≤ L * τ + r₀ := by
              have hle' : L * (τ - 0) ≤ L * τ := by simp
              exact add_le_add (hmvt.trans hle') (Metric.mem_closedBall.mp hp₀)
          _ ≤ L * h + r₀ := by
              have hmul : L * τ ≤ L * h := mul_le_mul_of_nonneg_left hτ_mem.1.2 hL
              linarith
          _ < R := by linarith
      exact absurd hτ_mem.2 (not_le.mpr hdist_τ)
    intro t ht
    by_contra hnot
    have htS : t ∈ S := ⟨ht, (not_le.mp (by simpa [Metric.mem_closedBall] using hnot)).le⟩
    rw [hS_empty] at htS
    exact htS
  have hwp : IsIVPWellPosed f (Metric.closedBall q₀ r₀) h := by
    refine ⟨hh, fun p₀ hp₀ ↦ ?_⟩
    let x := ODE.globalSolution g hg p₀
    have hx_ball : ∀ t ∈ Set.Icc 0 h, x t ∈ Metric.closedBall q₀ R := fun t ht ↦ by
      have hint : x t - p₀ = ∫ s in (0 : ℝ)..t, g (x s) := by
        dsimp [x]
        rw [ODE.globalSolution_eq_integral g hg p₀ t, add_sub_cancel_left]
      have hnorm : ‖x t - p₀‖ ≤ L * t := by
        rw [hint]
        refine (intervalIntegral.norm_integral_le_of_norm_le ht.1
          (Eventually.of_forall fun s _ ↦ hg_bound (x s))
          (continuousOn_const.intervalIntegrable_of_Icc ht.1)).trans_eq ?_
        simp [mul_comm]
      have hd : dist (x t) q₀ ≤ R := by
        calc dist (x t) q₀
            ≤ dist (x t) p₀ + dist p₀ q₀ := dist_triangle _ _ _
          _ = ‖x t - p₀‖ + dist p₀ q₀ := by rw [dist_eq_norm]
          _ ≤ L * t + r₀ := add_le_add hnorm (Metric.mem_closedBall.mp hp₀)
          _ ≤ R := by
              have hmul : L * t ≤ L * h := mul_le_mul_of_nonneg_left ht.2 hL
              linarith
      exact Metric.mem_closedBall.mpr hd
    have hx_sol : IsIVPSolution f {p₀} h x := by
      refine ⟨by simp [x], fun t ht ↦ ?_⟩
      have hdg : HasDerivWithinAt x (g (x t)) (Set.Icc 0 h) t :=
        (ODE.hasDerivAt_globalSolution g hg p₀ t).hasDerivWithinAt
      rwa [hg_eq (x t) (hx_ball t ht)] at hdg
    refine ⟨x, hx_sol, fun y hy ↦ ?_⟩
    have hy_ball := htrap hp₀ hy
    refine ODE_solution_unique_of_mem_Icc_right (fun _ _ ↦ hf)
      hy.continuousOn (fun t ht ↦ hy.hasDerivWithinAt_Ici_of_mem_Ico ht)
      (fun t ht ↦ hy_ball t (Ico_subset_Icc_self ht))
      hx_sol.continuousOn (fun t ht ↦ hx_sol.hasDerivWithinAt_Ici_of_mem_Ico ht)
      (fun t ht ↦ hx_ball t (Ico_subset_Icc_self ht)) ?_
    have hy0 : y 0 = p₀ := hy.1
    have hx0 : x 0 = p₀ := hx_sol.1
    exact hy0.trans hx0.symm
  refine ⟨hwp, fun y ⟨x, hx, t, ht, hxy⟩ ↦ ?_⟩
  rw [← hxy]
  exact htrap hx.1 ⟨rfl, hx.2⟩ t ht

/-- Local well-posedness and closed-ball full enclosure for a `C^1` vector field `f` bounded in
norm by `L` on `Metric.closedBall q₀ R` with `r₀ + L * h < R`. -/
theorem isIVPWellPosed_closedBall_of_norm_le [ProperSpace E]
    {f : E → E} {q₀ : E} {r₀ h L R : ℝ}
    (hf : ContDiff ℝ 1 f) (hr₀ : 0 ≤ r₀) (hh : 0 < h) (hL : 0 ≤ L) (hR : r₀ + L * h < R)
    (hbound : ∀ y ∈ Metric.closedBall q₀ R, ‖f y‖ ≤ L) :
    IsIVPWellPosed f (Metric.closedBall q₀ r₀) h ∧
      IsFullEnclosure f (Metric.closedBall q₀ r₀) h (Metric.closedBall q₀ R) := by
  obtain ⟨K, hK⟩ :=
    (hf.contDiffOn).exists_lipschitzOnWith one_ne_zero (convex_closedBall q₀ R)
      (isCompact_closedBall q₀ R)
  exact isIVPWellPosed_closedBall_of_lipschitzOnWith hK hr₀ hh hL hR hbound

end AnalyticBridges

end

end Papers.arxiv_2604_19068
