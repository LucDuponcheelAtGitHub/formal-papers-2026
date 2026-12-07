module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vaibhav Upadhyay, Siddhartha Ganguly,
   Debasish Chatterjee, "Exact Solutions to a Class of Constrained Optimal Control Problems via
   Lossless Convexification for Digital Control", arXiv:2607.12109v1,
   https://arxiv.org/abs/2607.12109, DOI: https://doi.org/10.1016/j.automatica.2026.113169.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.Controllability.ContinuousGramian
public import PaperLib.Optimization.Control.StronglyControllable
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Lipschitz
public import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Problem Setup for Lossless Convexification and Linear Optimal Control

Formalizes the continuous-time constrained linear optimal control problem, its convexified slack
relaxation, and Assumption 2.1 (strongly controllable subspace via feedback friends) from
`Problem_Setup.tex` (`arXiv:2607.12109v1`).

## Main declarations

- `Papers.arxiv_2607_12109.IsNearMonotone`, `Papers.arxiv_2607_12109.IsPiecewiseContinuousOn`:
  coercivity and piecewise continuity on compact intervals with interval integrability and
  indicator lemmas.
- `Papers.arxiv_2607_12109.AnnularLinearOCP`,
  `Papers.arxiv_2607_12109.AnnularLinearOCP.controlConstraintSet`,
  `Papers.arxiv_2607_12109.AnnularLinearOCP.IsRegular`: data carrier and standing regularity
  hypotheses `(4-a)`–`(4-c)`.
- `Papers.arxiv_2607_12109.AnnularLinearOCP.stateTrajectory`,
  `Papers.arxiv_2607_12109.AnnularLinearOCP.IsAdmissibleControl`,
  `Papers.arxiv_2607_12109.AnnularLinearOCP.IsFeasibleControl`,
  `Papers.arxiv_2607_12109.AnnularLinearOCP.ocpCost`,
  `Papers.arxiv_2607_12109.AnnularLinearOCP.IsOptimalControl`: LTI dynamics and original nonconvex
  OCP.
- `Papers.arxiv_2607_12109.AnnularLinearOCP.IsRelaxedFeasible`,
  `Papers.arxiv_2607_12109.AnnularLinearOCP.relaxedCost`,
  `Papers.arxiv_2607_12109.AnnularLinearOCP.IsRelaxedOptimal`,
  `Papers.arxiv_2607_12109.AnnularLinearOCP.HasFriendSubspace`: convexified slack OCP and
  Assumption 2.1.

## Source correspondence

Anchored to `arXiv:2607.12109v1`:
- `Problem_Setup.tex`: Section 2, Eq. (1)–Eq. (5), `(4-a)`–`(4-c)`, Section 2.1, Assumption 2.1.
-/

public section

open Filter MeasureTheory Set Topology
open scoped Matrix

namespace Papers.arxiv_2607_12109

/-! ### 1. Near-Monotonicity and Piecewise Continuity -/

section BasicPredicates

/-- A function `f : E → ℝ` is *near-monotone* if `f x → +∞` as `‖x‖ → +∞`. -/
@[expose]
def IsNearMonotone {E : Type*} [NormedAddCommGroup E] (f : E → ℝ) : Prop :=
  ∀ M : ℝ, ∃ R : ℝ, ∀ x : E, R ≤ ‖x‖ → M ≤ f x

theorem isNearMonotone_def {E : Type*} [NormedAddCommGroup E] (f : E → ℝ) :
    IsNearMonotone f = ∀ M : ℝ, ∃ R : ℝ, ∀ x : E, R ≤ ‖x‖ → M ≤ f x := rfl

@[simp, grind =]
theorem isNearMonotone_iff {E : Type*} [NormedAddCommGroup E] {f : E → ℝ} :
    IsNearMonotone f ↔ ∀ M : ℝ, ∃ R : ℝ, ∀ x : E, R ≤ ‖x‖ → M ≤ f x := Iff.rfl

/-- A map `u : ℝ → E` is *piecewise continuous* on `[a, b]` if its image on `Icc a b` is
bounded and `u` is continuous on `Icc a b \ F` outside a finite breakpoint set `F : Finset ℝ`. -/
@[expose]
def IsPiecewiseContinuousOn {E : Type*} [NormedAddCommGroup E] (u : ℝ → E) (a b : ℝ) : Prop :=
  Bornology.IsBounded (u '' Icc a b) ∧ ∃ F : Finset ℝ, ContinuousOn u (Icc a b \ (F : Set ℝ))

theorem isPiecewiseContinuousOn_def {E : Type*} [NormedAddCommGroup E]
    (u : ℝ → E) (a b : ℝ) :
    IsPiecewiseContinuousOn u a b = (Bornology.IsBounded (u '' Icc a b) ∧
      ∃ F : Finset ℝ, ContinuousOn u (Icc a b \ (F : Set ℝ))) := rfl

@[simp, grind =]
theorem isPiecewiseContinuousOn_iff {E : Type*} [NormedAddCommGroup E]
    {u : ℝ → E} {a b : ℝ} :
    IsPiecewiseContinuousOn u a b ↔ Bornology.IsBounded (u '' Icc a b) ∧
      ∃ F : Finset ℝ, ContinuousOn u (Icc a b \ (F : Set ℝ)) := Iff.rfl

/-- Continuous maps on `Icc a b` are piecewise continuous on `[a, b]`. -/
theorem IsPiecewiseContinuousOn.of_continuousOn {E : Type*} [NormedAddCommGroup E]
    {u : ℝ → E} {a b : ℝ} (hu : ContinuousOn u (Icc a b)) :
    IsPiecewiseContinuousOn u a b :=
  ⟨(isCompact_Icc.image_of_continuousOn hu).isBounded, ∅, by simpa using hu⟩

/-- Constant functions are piecewise continuous on every interval `[a, b]`. -/
theorem isPiecewiseContinuousOn_const {E : Type*} [NormedAddCommGroup E] (c : E) (a b : ℝ) :
    IsPiecewiseContinuousOn (fun _ ↦ c) a b :=
  .of_continuousOn continuousOn_const

/-- Addition preserves piecewise continuity on `[a, b]`. -/
theorem IsPiecewiseContinuousOn.add {E : Type*} [NormedAddCommGroup E]
    {u v : ℝ → E} {a b : ℝ} (hu : IsPiecewiseContinuousOn u a b)
    (hv : IsPiecewiseContinuousOn v a b) :
    IsPiecewiseContinuousOn (fun t ↦ u t + v t) a b := by
  classical
  rcases hu with ⟨hu_bdd, F₁, hu_cont⟩; rcases hv with ⟨hv_bdd, F₂, hv_cont⟩
  have hsub₁ : Icc a b \ ((F₁ ∪ F₂ : Finset ℝ) : Set ℝ) ⊆ Icc a b \ (F₁ : Set ℝ) :=
    fun _ ht ↦ ⟨ht.1, fun h ↦ ht.2 (Finset.mem_coe.mpr
      (Finset.mem_union_left F₂ (Finset.mem_coe.mp h)))⟩
  have hsub₂ : Icc a b \ ((F₁ ∪ F₂ : Finset ℝ) : Set ℝ) ⊆ Icc a b \ (F₂ : Set ℝ) :=
    fun _ ht ↦ ⟨ht.1, fun h ↦ ht.2 (Finset.mem_coe.mpr
      (Finset.mem_union_right F₁ (Finset.mem_coe.mp h)))⟩
  refine ⟨(hu_bdd.add hv_bdd).subset ?_, F₁ ∪ F₂, (hu_cont.mono hsub₁).add (hv_cont.mono hsub₂)⟩
  rintro _ ⟨t, ht, rfl⟩; exact ⟨u t, mem_image_of_mem u ht, v t, mem_image_of_mem v ht, rfl⟩

/-- Post-composition with a continuous map on a closed finite-dimensional target preserves
piecewise continuity. -/
theorem IsPiecewiseContinuousOn.comp_continuousOn {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁] [NormedAddCommGroup E₂]
    {u : ℝ → E₁} {a b : ℝ} {s : Set E₁} {f : E₁ → E₂}
    (hu : IsPiecewiseContinuousOn u a b) (hmaps : MapsTo u (Icc a b) s)
    (hs_closed : IsClosed s) (hf : ContinuousOn f s) :
    IsPiecewiseContinuousOn (f ∘ u) a b := by
  rcases hu with ⟨hu_bdd, F, hu_cont⟩
  have hcl_sub : closure (u '' Icc a b) ⊆ s := hs_closed.closure_subset_iff.mpr hmaps.image_subset
  refine ⟨(hu_bdd.isCompact_closure.image_of_continuousOn (hf.mono hcl_sub)).isBounded.subset ?_,
    F, hf.comp hu_cont fun _ ht ↦ hmaps ht.1⟩
  rw [image_comp]; exact image_mono subset_closure

/-- Every piecewise-continuous function on `[a, b]` (`a ≤ b`) is Bochner interval-integrable. -/
theorem IsPiecewiseContinuousOn.intervalIntegrable {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {u : ℝ → E} {a b : ℝ} (hab : a ≤ b) (hu : IsPiecewiseContinuousOn u a b) :
    IntervalIntegrable u volume a b := by
  rcases hu with ⟨hu_bdd, F, hu_cont⟩
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  obtain ⟨R, hR⟩ := hu_bdd.subset_closedBall 0
  have haesm_diff : AEStronglyMeasurable u (volume.restrict (Icc a b \ (F : Set ℝ))) :=
    hu_cont.aestronglyMeasurable (measurableSet_Icc.diff F.measurableSet)
  have hae_eq : volume.restrict (Ioc a b) = volume.restrict (Icc a b \ (F : Set ℝ)) :=
    Measure.restrict_congr_set (Ioc_ae_eq_Icc.trans (sdiff_ae_eq_self.mpr
      (measure_mono_null inter_subset_right ((Finset.countable_toSet F).measure_zero volume))).symm)
  refine (integrableOn_const (C := R) (hs := measure_Ioc_lt_top.ne)).mono'
    (hae_eq ▸ haesm_diff) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  simpa [mem_closedBall_zero_iff] using hR ⟨t, Ioc_subset_Icc_self ht, rfl⟩

/-- Adding an indicator of a continuous function on `[c, d]` preserves piecewise continuity on
`[a, b]`. -/
theorem IsPiecewiseContinuousOn.add_indicator {E : Type*} [NormedAddCommGroup E]
    {u w : ℝ → E} {a b c d : ℝ} (hu : IsPiecewiseContinuousOn u a b)
    (hw : ContinuousOn w (Icc c d)) :
    IsPiecewiseContinuousOn (fun t ↦ u t + (Icc c d).indicator w t) a b := by
  classical
  have hbdd_w : Bornology.IsBounded (w '' Icc c d) :=
    (isCompact_Icc.image_of_continuousOn hw).isBounded
  refine hu.add ⟨(hbdd_w.union (Bornology.isBounded_singleton (x := (0 : E)))).subset ?_,
      {c, d}, fun t ht ↦ ?_⟩
  · rintro _ ⟨t, _, rfl⟩
    by_cases hmem : t ∈ Icc c d
    · exact Or.inl ⟨t, hmem, (indicator_of_mem hmem w).symm⟩
    · exact Or.inr (by simp [indicator_of_notMem hmem])
  · by_cases hmem : t ∈ Ioo c d
    · have hev : (Icc c d).indicator w =ᶠ[𝓝 t] w := by
        filter_upwards [isOpen_Ioo.mem_nhds hmem] with s hs
        exact indicator_of_mem (Ioo_subset_Icc_self hs) w
      exact ((hw.continuousAt (Icc_mem_nhds hmem.1 hmem.2)).congr hev.symm).continuousWithinAt
    · have hnot : t ∉ Icc c d := fun hcd ↦
        hmem ⟨lt_of_le_of_ne hcd.1 (fun h ↦ ht.2 (Finset.mem_coe.mpr (by simp [h]))),
          lt_of_le_of_ne hcd.2 (fun h ↦ ht.2 (Finset.mem_coe.mpr (by simp [h])))⟩
      have hev : (Icc c d).indicator w =ᶠ[𝓝 t] 0 := by
        filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hnot] with s hs
        exact indicator_of_notMem hs w
      exact (continuousAt_const.congr hev.symm).continuousWithinAt

end BasicPredicates

/-! ### 2. Problem Carrier, Regularity, and LTI State Trajectories -/

section ProblemDefinition

/-- Core data of a continuous-time finite-horizon linear optimal control problem with annular
control magnitude constraints, linear-inequality control constraints, affine terminal map,
linear state subspace, running cost `c ∘ kappa`, and affine terminal cost `cF`. -/
@[ext]
structure AnnularLinearOCP (dx du dr m : ℕ) where
  /-- Time horizon `T > 0`. -/
  T : ℝ
  /-- State matrix `A ∈ ℝ^{dx × dx}`. -/
  A : Matrix (Fin dx) (Fin dx) ℝ
  /-- Actuation matrix `B ∈ ℝ^{dx × du}`. -/
  B : Matrix (Fin dx) (Fin du) ℝ
  /-- External constant vector field `v ∈ ℝ^{dx}`. -/
  v : EuclideanSpace ℝ (Fin dx)
  /-- Affine terminal equality constraint map `r_F : ℝ^{dx} →ᵃ ℝ^{dr}`. -/
  rF : EuclideanSpace ℝ (Fin dx) →ᵃ[ℝ] EuclideanSpace ℝ (Fin dr)
  /-- Linear admissible state subspace `𝕏 ≤ ℝ^{dx}`. -/
  stateSubspace : Submodule ℝ (EuclideanSpace ℝ (Fin dx))
  /-- Control magnitude functional `κ : ℝ^{du} → [0, +∞)`. -/
  kappa : EuclideanSpace ℝ (Fin du) → ℝ
  /-- Lower annular threshold `ρ₁ > 0`. -/
  rho1 : ℝ
  /-- Upper annular threshold `ρ₂ > ρ₁`. -/
  rho2 : ℝ
  /-- Polyhedral control constraint matrix `C ∈ ℝ^{m × du}`. -/
  C : Matrix (Fin m) (Fin du) ℝ
  /-- Polyhedral control constraint right-hand side `d ∈ ℝ^m`. -/
  d : Fin m → ℝ
  /-- Instantaneous running cost `c : [0, +∞) → [0, +∞)`. -/
  c : ℝ → ℝ
  /-- Affine terminal cost `c_F : ℝ^{dx} →ᵃ ℝ`. -/
  cF : EuclideanSpace ℝ (Fin dx) →ᵃ[ℝ] ℝ

namespace AnnularLinearOCP

variable {dx du dr m : ℕ}

/-- The annular-polyhedral admissible control value set
`𝕌 := {u | ρ₁ ≤ κ(u) ≤ ρ₂ ∧ ∀ j, (C *ᵥ u) j ≤ d j}`. -/
@[expose]
def controlConstraintSet (P : AnnularLinearOCP dx du dr m) : Set (EuclideanSpace ℝ (Fin du)) :=
  { u | P.rho1 ≤ P.kappa u ∧ P.kappa u ≤ P.rho2 ∧ ∀ j : Fin m, (P.C *ᵥ u.ofLp) j ≤ P.d j }

theorem controlConstraintSet_def (P : AnnularLinearOCP dx du dr m) :
    P.controlConstraintSet = { u | P.rho1 ≤ P.kappa u ∧ P.kappa u ≤ P.rho2 ∧
      ∀ j : Fin m, (P.C *ᵥ u.ofLp) j ≤ P.d j } := rfl

@[simp, grind =]
theorem mem_controlConstraintSet_iff {P : AnnularLinearOCP dx du dr m}
    {u : EuclideanSpace ℝ (Fin du)} :
    u ∈ P.controlConstraintSet ↔
      P.rho1 ≤ P.kappa u ∧ P.kappa u ≤ P.rho2 ∧ ∀ j : Fin m, (P.C *ᵥ u.ofLp) j ≤ P.d j :=
  Iff.rfl

/-- Standing problem data assumptions `(4-a)`–`(4-c)` on `P : AnnularLinearOCP dx du dr m`. -/
@[expose]
def IsRegular (P : AnnularLinearOCP dx du dr m) : Prop :=
  (0 < dx ∧ 0 < du ∧ 0 < dr ∧ 0 < m) ∧
  0 < P.T ∧ IsNearMonotone P.kappa ∧ (∃ L : NNReal, LipschitzWith L P.kappa) ∧
  ConvexOn ℝ Set.univ P.kappa ∧ (∀ u, 0 ≤ P.kappa u) ∧ (∀ u, u ≠ 0 → 0 < P.kappa u) ∧
  (0 < P.rho1 ∧ P.rho1 < P.rho2) ∧ P.controlConstraintSet.Nonempty ∧
  ConvexOn ℝ (Set.Ici 0) P.c ∧ (∀ s ≥ 0, 0 ≤ P.c s) ∧ (∀ s > 0, 0 < P.c s) ∧
  LocallyLipschitzOn (Set.Ici 0) P.c

theorem isRegular_def (P : AnnularLinearOCP dx du dr m) :
    P.IsRegular = ((0 < dx ∧ 0 < du ∧ 0 < dr ∧ 0 < m) ∧
      0 < P.T ∧ IsNearMonotone P.kappa ∧ (∃ L : NNReal, LipschitzWith L P.kappa) ∧
      ConvexOn ℝ Set.univ P.kappa ∧ (∀ u, 0 ≤ P.kappa u) ∧ (∀ u, u ≠ 0 → 0 < P.kappa u) ∧
      (0 < P.rho1 ∧ P.rho1 < P.rho2) ∧ P.controlConstraintSet.Nonempty ∧
      ConvexOn ℝ (Set.Ici 0) P.c ∧ (∀ s ≥ 0, 0 ≤ P.c s) ∧ (∀ s > 0, 0 < P.c s) ∧
      LocallyLipschitzOn (Set.Ici 0) P.c) := rfl

theorem isRegular_iff {P : AnnularLinearOCP dx du dr m} :
    P.IsRegular ↔ (0 < dx ∧ 0 < du ∧ 0 < dr ∧ 0 < m) ∧
      0 < P.T ∧ IsNearMonotone P.kappa ∧ (∃ L : NNReal, LipschitzWith L P.kappa) ∧
      ConvexOn ℝ Set.univ P.kappa ∧ (∀ u, 0 ≤ P.kappa u) ∧ (∀ u, u ≠ 0 → 0 < P.kappa u) ∧
      (0 < P.rho1 ∧ P.rho1 < P.rho2) ∧ P.controlConstraintSet.Nonempty ∧
      ConvexOn ℝ (Set.Ici 0) P.c ∧ (∀ s ≥ 0, 0 ≤ P.c s) ∧ (∀ s > 0, 0 < P.c s) ∧
      LocallyLipschitzOn (Set.Ici 0) P.c := Iff.rfl

/-- Positivity of problem dimensions under `P.IsRegular`. -/
theorem IsRegular.dims_pos {P : AnnularLinearOCP dx du dr m} (hP : P.IsRegular) :
    0 < dx ∧ 0 < du ∧ 0 < dr ∧ 0 < m := hP.1
/-- Positivity of horizon `P.T` under `P.IsRegular`. -/
theorem IsRegular.T_pos {P : AnnularLinearOCP dx du dr m} (hP : P.IsRegular) : 0 < P.T := hP.2.1
/-- Near-monotonicity of `P.kappa` under `P.IsRegular`. -/
theorem IsRegular.nearMonotone_kappa {P : AnnularLinearOCP dx du dr m} (hP : P.IsRegular) :
    IsNearMonotone P.kappa := hP.2.2.1
/-- Global convexity of `P.kappa` under `P.IsRegular`. -/
theorem IsRegular.convexOn_kappa {P : AnnularLinearOCP dx du dr m} (hP : P.IsRegular) :
    ConvexOn ℝ Set.univ P.kappa := hP.2.2.2.2.1
/-- Nonnegativity of `P.kappa` under `P.IsRegular`. -/
theorem IsRegular.kappa_nonneg {P : AnnularLinearOCP dx du dr m} (hP : P.IsRegular)
    (u : EuclideanSpace ℝ (Fin du)) : 0 ≤ P.kappa u := hP.2.2.2.2.2.1 u
/-- Positivity of `P.kappa` on nonzero controls under `P.IsRegular`. -/
theorem IsRegular.kappa_pos {P : AnnularLinearOCP dx du dr m} (hP : P.IsRegular)
    {u : EuclideanSpace ℝ (Fin du)} (hu : u ≠ 0) : 0 < P.kappa u := hP.2.2.2.2.2.2.1 u hu
/-- Positivity of lower bound `P.rho1` under `P.IsRegular`. -/
theorem IsRegular.rho1_pos {P : AnnularLinearOCP dx du dr m} (hP : P.IsRegular) : 0 < P.rho1 :=
  hP.2.2.2.2.2.2.2.1.1
/-- Strict separation `P.rho1 < P.rho2` under `P.IsRegular`. -/
theorem IsRegular.rho1_lt_rho2 {P : AnnularLinearOCP dx du dr m} (hP : P.IsRegular) :
    P.rho1 < P.rho2 := hP.2.2.2.2.2.2.2.1.2
/-- Nonemptiness of `P.controlConstraintSet` under `P.IsRegular`. -/
theorem IsRegular.nonempty_controlConstraintSet {P : AnnularLinearOCP dx du dr m}
    (hP : P.IsRegular) : P.controlConstraintSet.Nonempty := hP.2.2.2.2.2.2.2.2.1
/-- Convexity of running cost `P.c` on `[0, +∞)` under `P.IsRegular`. -/
theorem IsRegular.convexOn_c {P : AnnularLinearOCP dx du dr m} (hP : P.IsRegular) :
    ConvexOn ℝ (Set.Ici 0) P.c := hP.2.2.2.2.2.2.2.2.2.1
/-- Nonnegativity of `P.c` on `[0, +∞)` under `P.IsRegular`. -/
theorem IsRegular.c_nonneg {P : AnnularLinearOCP dx du dr m} (hP : P.IsRegular)
    {s : ℝ} (hs : 0 ≤ s) : 0 ≤ P.c s := hP.2.2.2.2.2.2.2.2.2.2.1 s hs
/-- Strict positivity of `P.c` on `(0, +∞)` under `P.IsRegular`. -/
theorem IsRegular.c_pos {P : AnnularLinearOCP dx du dr m} (hP : P.IsRegular)
    {s : ℝ} (hs : 0 < s) : 0 < P.c s := hP.2.2.2.2.2.2.2.2.2.2.2.1 s hs
/-- Local Lipschitz continuity of `P.c` on `[0, +∞)` under `P.IsRegular`. -/
theorem IsRegular.locallyLipschitzOn_c {P : AnnularLinearOCP dx du dr m} (hP : P.IsRegular) :
    LocallyLipschitzOn (Set.Ici 0) P.c := hP.2.2.2.2.2.2.2.2.2.2.2.2

/-- Continuity of `P.kappa` under `P.IsRegular`. -/
theorem IsRegular.continuous_kappa {P : AnnularLinearOCP dx du dr m} (hP : P.IsRegular) :
    Continuous P.kappa :=
  let ⟨_, hL⟩ := hP.2.2.2.1; hL.continuous

/-- Continuity of `P.c` on `[0, +∞)` under `P.IsRegular`. -/
theorem IsRegular.continuousOn_c {P : AnnularLinearOCP dx du dr m} (hP : P.IsRegular) :
    ContinuousOn P.c (Set.Ici 0) :=
  hP.locallyLipschitzOn_c.continuousOn

private lemma continuous_mulVec_ofLp {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) :
    Continuous fun u : EuclideanSpace ℝ (Fin q) ↦ M *ᵥ u.ofLp := by
  refine continuous_pi fun j ↦ ?_
  have hcoord : ∀ i : Fin q, Continuous fun u : EuclideanSpace ℝ (Fin q) ↦ u.ofLp i :=
    fun i ↦ PiLp.continuous_apply 2 (fun _ : Fin q ↦ ℝ) i
  change Continuous fun u : EuclideanSpace ℝ (Fin q) ↦ ∑ i : Fin q, M j i * WithLp.ofLp u i
  fun_prop

/-- Compactness of `P.controlConstraintSet` under `P.IsRegular`. -/
theorem IsRegular.isCompact_controlConstraintSet {P : AnnularLinearOCP dx du dr m}
    (hP : P.IsRegular) : IsCompact P.controlConstraintSet := by
  have hrow_cont (j : Fin m) : Continuous fun u : EuclideanSpace ℝ (Fin du) ↦ (P.C *ᵥ u.ofLp) j :=
    (continuous_apply j).comp (continuous_mulVec_ofLp P.C)
  have hclosed : IsClosed P.controlConstraintSet := by
    have heq : P.controlConstraintSet = (P.kappa ⁻¹' Icc P.rho1 P.rho2) ∩
        ⋂ j : Fin m, (fun u : EuclideanSpace ℝ (Fin du) ↦ (P.C *ᵥ u.ofLp) j) ⁻¹' Iic (P.d j) := by
      ext u; simp [controlConstraintSet_def, and_assoc]
    rw [heq]
    exact (isClosed_Icc.preimage hP.continuous_kappa).inter
      (isClosed_iInter fun j ↦ isClosed_Iic.preimage (hrow_cont j))
  obtain ⟨R, hR⟩ := hP.nearMonotone_kappa (P.rho2 + 1)
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin du)) (max R 0)).of_isClosed_subset
    hclosed fun u hu ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hgt; push Not at hgt
  have hge := hR u ((le_max_left R 0).trans hgt.le)
  linarith [hu.2.1]

/-- Continuous-time LTI state trajectory `x(t; x₀, u)` via variation of constants. -/
@[expose]
noncomputable def stateTrajectory (P : AnnularLinearOCP dx du dr m)
    (x0 : EuclideanSpace ℝ (Fin dx)) (u : ℝ → EuclideanSpace ℝ (Fin du)) (t : ℝ) :
    EuclideanSpace ℝ (Fin dx) :=
  WithLp.toLp 2 (Matrix.linearVariationOfConstants P.A
    (fun τ ↦ P.B *ᵥ (u τ).ofLp + P.v.ofLp) 0 x0.ofLp t)

theorem stateTrajectory_def (P : AnnularLinearOCP dx du dr m)
    (x0 : EuclideanSpace ℝ (Fin dx)) (u : ℝ → EuclideanSpace ℝ (Fin du)) (t : ℝ) :
    P.stateTrajectory x0 u t = WithLp.toLp 2 (Matrix.linearVariationOfConstants P.A
      (fun τ ↦ P.B *ᵥ (u τ).ofLp + P.v.ofLp) 0 x0.ofLp t) := rfl

@[simp, grind =]
theorem stateTrajectory_zero (P : AnnularLinearOCP dx du dr m)
    (x0 : EuclideanSpace ℝ (Fin dx)) (u : ℝ → EuclideanSpace ℝ (Fin du)) :
    P.stateTrajectory x0 u 0 = x0 := by
  simp [stateTrajectory_def]

theorem stateTrajectory_ofLp (P : AnnularLinearOCP dx du dr m)
    (x0 : EuclideanSpace ℝ (Fin dx)) (u : ℝ → EuclideanSpace ℝ (Fin du)) (t : ℝ) :
    (P.stateTrajectory x0 u t).ofLp = Matrix.linearVariationOfConstants P.A
      (fun τ ↦ P.B *ᵥ (u τ).ofLp + P.v.ofLp) 0 x0.ofLp t := rfl

private lemma intervalIntegrable_forcing (P : AnnularLinearOCP dx du dr m)
    {u : ℝ → EuclideanSpace ℝ (Fin du)} (hT : 0 ≤ P.T) (hu : IsPiecewiseContinuousOn u 0 P.T) :
    IntervalIntegrable (fun τ ↦ P.B *ᵥ (u τ).ofLp + P.v.ofLp) volume 0 P.T :=
  (hu.comp_continuousOn (mapsTo_univ _ _) isClosed_univ
    ((continuous_mulVec_ofLp P.B).add continuous_const).continuousOn).intervalIntegrable hT

open scoped Matrix.Norms.L2Operator in
private lemma intervalIntegrable_exp_mulVec (A : Matrix (Fin dx) (Fin dx) ℝ)
    {f : ℝ → Fin dx → ℝ} {T t : ℝ} (hT : 0 ≤ T) (ht : t ∈ Icc 0 T)
    (hf : IntervalIntegrable f volume 0 T) :
    IntervalIntegrable (fun s ↦ NormedSpace.exp ((t - s) • A) *ᵥ f s) volume 0 t := by
  have hf_sub := hf.mono_set (uIcc_subset_uIcc left_mem_uIcc (by rwa [uIcc_of_le hT]))
  have hM : ContinuousOn (fun s : ℝ ↦ NormedSpace.exp ((t - s) • A)) (uIcc 0 t) :=
    ((continuous_iff_continuousAt.mpr fun x ↦
      (NormedSpace.exp_analytic (𝕂 := ℝ) x).continuousAt).comp
      ((continuous_const.sub continuous_id).smul continuous_const)).continuousOn
  classical
  have heq : (fun s ↦ NormedSpace.exp ((t - s) • A) *ᵥ f s) = ∑ r : Fin dx, ∑ c : Fin dx,
      fun s ↦ NormedSpace.exp ((t - s) • A) r c • Pi.single r (f s c) := by
    ext s r; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [heq]
  refine IntervalIntegrable.sum Finset.univ fun r _ ↦ IntervalIntegrable.sum Finset.univ
    fun c _ ↦ ?_
  let L : (Fin dx → ℝ) →L[ℝ] (Fin dx → ℝ) :=
    (LinearMap.single ℝ (fun _ : Fin dx ↦ ℝ) r).toContinuousLinearMap.comp
      (ContinuousLinearMap.proj (R := ℝ) c)
  have hMrc : ContinuousOn (fun s ↦ NormedSpace.exp ((t - s) • A) r c) (uIcc 0 t) :=
    ((continuous_apply c).comp
      (continuous_apply r : Continuous fun N : Matrix (Fin dx) (Fin dx) ℝ ↦ N r)).comp_continuousOn
        hM
  have hLint : IntervalIntegrable (fun s ↦ Pi.single (M := fun _ : Fin dx ↦ ℝ) r (f s c))
      volume 0 t := ⟨L.integrable_comp hf_sub.1, L.integrable_comp hf_sub.2⟩
  exact hLint.continuousOn_smul hMrc

/-- Continuity of `P.stateTrajectory x0 u` on `[0, P.T]` for piecewise-continuous controls. -/
theorem continuousOn_stateTrajectory (P : AnnularLinearOCP dx du dr m)
    (x0 : EuclideanSpace ℝ (Fin dx)) {u : ℝ → EuclideanSpace ℝ (Fin du)}
    (hT : 0 ≤ P.T) (hu : IsPiecewiseContinuousOn u 0 P.T) :
    ContinuousOn (P.stateTrajectory x0 u) (Icc 0 P.T) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin dx ↦ ℝ)).comp_continuousOn
    (Matrix.continuousOn_linearVariationOfConstants P.A x0.ofLp hT
      (intervalIntegrable_forcing P hT hu))

/-- Integral equation `x(t) = x₀ + ∫₀ᵗ (A x(s) + B u(s) + v) ds` on `[0, P.T]`. -/
theorem integralEq_stateTrajectory (P : AnnularLinearOCP dx du dr m)
    (x0 : EuclideanSpace ℝ (Fin dx)) {u : ℝ → EuclideanSpace ℝ (Fin du)}
    (hT : 0 ≤ P.T) (hu : IsPiecewiseContinuousOn u 0 P.T) :
    ∀ t ∈ Icc 0 P.T, (P.stateTrajectory x0 u t).ofLp = x0.ofLp + ∫ s in (0 : ℝ)..t,
      (P.A *ᵥ (P.stateTrajectory x0 u s).ofLp + P.B *ᵥ (u s).ofLp + P.v.ofLp) := by
  intro t ht
  simpa [stateTrajectory_ofLp, add_assoc] using Matrix.integralEq_linearVariationOfConstants
    P.A x0.ofLp hT (intervalIntegrable_forcing P hT hu) t ht

/-- Absolute continuity of `P.stateTrajectory x0 u` on `[0, P.T]`. -/
theorem absolutelyContinuousOnInterval_stateTrajectory (P : AnnularLinearOCP dx du dr m)
    (x0 : EuclideanSpace ℝ (Fin dx)) {u : ℝ → EuclideanSpace ℝ (Fin du)}
    (hT : 0 ≤ P.T) (hu : IsPiecewiseContinuousOn u 0 P.T) :
    AbsolutelyContinuousOnInterval (P.stateTrajectory x0 u) 0 P.T := by
  have hfor := intervalIntegrable_forcing P hT hu
  have hx_cont := Matrix.continuousOn_linearVariationOfConstants P.A x0.ofLp hT hfor
  have hAx_int : IntervalIntegrable (fun s ↦ P.A *ᵥ (P.stateTrajectory x0 u s).ofLp)
      volume 0 P.T := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hT]
    exact P.A.mulVecLin.toContinuousLinearMap.continuous.comp_continuousOn hx_cont
  have htot_int : IntervalIntegrable
      (fun s ↦ P.A *ᵥ (P.stateTrajectory x0 u s).ofLp + P.B *ᵥ (u s).ofLp + P.v.ofLp)
      volume 0 P.T := by
    have heq : (fun s ↦ P.A *ᵥ (P.stateTrajectory x0 u s).ofLp + P.B *ᵥ (u s).ofLp + P.v.ofLp) =
        fun s ↦ P.A *ᵥ (P.stateTrajectory x0 u s).ofLp + (P.B *ᵥ (u s).ofLp + P.v.ofLp) := by
      funext s; exact add_assoc _ _ _
    rw [heq]; exact hAx_int.add hfor
  have hAC_ofLp : AbsolutelyContinuousOnInterval (fun s ↦ (P.stateTrajectory x0 u s).ofLp)
      0 P.T :=
    ((LipschitzWith.const x0.ofLp).lipschitzOnWith.absolutelyContinuousOnInterval.add
      (htot_int.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc)).congr
        fun t ht ↦ (integralEq_stateTrajectory P x0 hT hu t (uIcc_of_le hT ▸ ht)).symm
  let e : (Fin dx → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin dx) :=
    (WithLp.linearEquiv 2 ℝ (Fin dx → ℝ)).symm.toContinuousLinearEquiv
  exact e.lipschitzWith.comp_absolutelyContinuousOnInterval hAC_ofLp

/-- Pointwise ODE derivative `x'(t) = A x(t) + B u(t) + v` at interior continuity points of `u`. -/
theorem hasDerivAt_stateTrajectory_of_continuousAt (P : AnnularLinearOCP dx du dr m)
    (x0 : EuclideanSpace ℝ (Fin dx)) {u : ℝ → EuclideanSpace ℝ (Fin du)}
    (hT : 0 ≤ P.T) (hu : IsPiecewiseContinuousOn u 0 P.T)
    {t : ℝ} (ht : t ∈ Ioo 0 P.T) (hu_cont : ContinuousAt u t) :
    HasDerivAt (P.stateTrajectory x0 u) (WithLp.toLp 2 (P.A *ᵥ (P.stateTrajectory x0 u t).ofLp +
      P.B *ᵥ (u t).ofLp + P.v.ofLp)) t := by
  classical
  have hfor := intervalIntegrable_forcing P hT hu
  have hx_cont := continuousOn_stateTrajectory P x0 hT hu
  have hAx_cont : ContinuousOn (fun s ↦ P.A *ᵥ (P.stateTrajectory x0 u s).ofLp) (Icc 0 P.T) :=
    P.A.mulVecLin.toContinuousLinearMap.continuous.comp_continuousOn
      ((PiLp.continuous_ofLp 2 (fun _ : Fin dx ↦ ℝ)).comp_continuousOn hx_cont)
  let rhs : ℝ → (Fin dx → ℝ) :=
    fun s ↦ P.A *ᵥ (P.stateTrajectory x0 u s).ofLp + P.B *ᵥ (u s).ofLp + P.v.ofLp
  have hsum_contAt : ContinuousAt rhs t :=
    ((hAx_cont.continuousAt (Icc_mem_nhds ht.1 ht.2)).add
      ((continuous_mulVec_ofLp P.B).continuousAt.comp hu_cont)).add
      (continuousAt_const (y := P.v.ofLp))
  have hAx_int : IntervalIntegrable (fun s ↦ P.A *ᵥ (P.stateTrajectory x0 u s).ofLp)
      volume 0 P.T := by rw [← uIcc_of_le hT] at hAx_cont; exact hAx_cont.intervalIntegrable
  have htot_int : IntervalIntegrable rhs volume 0 P.T := by
    have heq : rhs = fun s ↦ P.A *ᵥ (P.stateTrajectory x0 u s).ofLp +
        (P.B *ᵥ (u s).ofLp + P.v.ofLp) := by
      funext s; exact add_assoc _ _ _
    rw [heq]; exact hAx_int.add hfor
  have htot_int_t : IntervalIntegrable rhs volume 0 t :=
    htot_int.mono_set (uIcc_subset_uIcc left_mem_uIcc
      (by rw [uIcc_of_le hT]; exact Ioo_subset_Icc_self ht))
  have hmeas_rhs : StronglyMeasurableAtFilter rhs (𝓝 t) volume := by
    rcases hu with ⟨_, F, hu_on⟩
    let s : Set ℝ := Ioo 0 P.T \ ((F.erase t : Finset ℝ) : Set ℝ)
    have hs_open : IsOpen s := isOpen_Ioo.sdiff (F.erase t).finite_toSet.isClosed
    have hts : t ∈ s := ⟨ht, fun h ↦ (Finset.mem_erase.mp (Finset.mem_coe.mp h)).1 rfl⟩
    refine ContinuousOn.stronglyMeasurableAtFilter hs_open ?_ t hts
    rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_iff_continuousAt.mpr fun ⟨r, hr⟩ ↦ ?_
    have hr_at : ContinuousAt rhs r := by
      have hr_u : ContinuousAt u r := by
        by_cases hrt : r = t
        · exact hrt ▸ hu_cont
        · have ho : IsOpen (Ioo 0 P.T \ (F : Set ℝ)) := isOpen_Ioo.sdiff F.finite_toSet.isClosed
          have hro : r ∈ Ioo 0 P.T \ (F : Set ℝ) := ⟨hr.1, fun hF ↦ hr.2
            (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hrt, Finset.mem_coe.mp hF⟩))⟩
          exact (hu_on.mono (Set.sdiff_subset_sdiff_left Ioo_subset_Icc_self)).continuousAt
            (ho.mem_nhds hro)
      exact ((hAx_cont.continuousAt (Icc_mem_nhds hr.1.1 hr.1.2)).add
        ((continuous_mulVec_ofLp P.B).continuousAt.comp hr_u)).add
        (continuousAt_const (y := P.v.ofLp))
    exact hr_at.comp continuous_subtype_val.continuousAt
  have hftc := intervalIntegral.integral_hasDerivAt_right htot_int_t hmeas_rhs hsum_contAt
  have hev : (fun s ↦ (P.stateTrajectory x0 u s).ofLp) =ᶠ[𝓝 t] fun s ↦ x0.ofLp +
      ∫ τ in (0 : ℝ)..s, rhs τ :=
    Filter.eventually_of_mem (Icc_mem_nhds ht.1 ht.2) (integralEq_stateTrajectory P x0 hT hu)
  have hder :=
    ((hasDerivAt_const t x0.ofLp).add hftc |>.congr_deriv (zero_add _)).congr_of_eventuallyEq hev
  let e : (Fin dx → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin dx) :=
    (WithLp.linearEquiv 2 ℝ (Fin dx → ℝ)).symm.toContinuousLinearEquiv
  exact e.hasFDerivAt.comp_hasDerivAt t hder

/-- Difference formula `stateTrajectory P x0 (u + δu) t - stateTrajectory P x0 u t`. -/
theorem stateTrajectory_add_sub_eq (P : AnnularLinearOCP dx du dr m)
    (x0 : EuclideanSpace ℝ (Fin dx)) {u δu : ℝ → EuclideanSpace ℝ (Fin du)}
    (hT : 0 ≤ P.T) (hu : IsPiecewiseContinuousOn u 0 P.T)
    (hδu : IsPiecewiseContinuousOn δu 0 P.T) (t : ℝ) (ht : t ∈ Icc 0 P.T) :
    (P.stateTrajectory x0 (fun s ↦ u s + δu s) t - P.stateTrajectory x0 u t).ofLp =
      ∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • P.A) *ᵥ (P.B *ᵥ (δu s).ofLp) := by
  have hint : ∀ w : ℝ → EuclideanSpace ℝ (Fin du), IsPiecewiseContinuousOn w 0 P.T →
      IntervalIntegrable (fun s ↦ NormedSpace.exp ((t - s) • P.A) *ᵥ
        (P.B *ᵥ (w s).ofLp + P.v.ofLp)) volume 0 t := fun w hw ↦
    intervalIntegrable_exp_mulVec P.A hT ht (intervalIntegrable_forcing P hT hw)
  rw [WithLp.ofLp_sub, stateTrajectory_ofLp, stateTrajectory_ofLp,
    Matrix.linearVariationOfConstants_def, Matrix.linearVariationOfConstants_def,
    add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub (hint _ (hu.add hδu)) (hint _ hu)]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  change NormedSpace.exp ((t - s) • P.A) *ᵥ (P.B *ᵥ (u s + δu s).ofLp + P.v.ofLp) -
      NormedSpace.exp ((t - s) • P.A) *ᵥ (P.B *ᵥ (u s).ofLp + P.v.ofLp) =
    NormedSpace.exp ((t - s) • P.A) *ᵥ (P.B *ᵥ (δu s).ofLp)
  rw [← Matrix.mulVec_sub, WithLp.ofLp_add, Matrix.mulVec_add]
  congr 1; abel

end AnnularLinearOCP

end ProblemDefinition

/-! ### 3. Original OCP, Convex Relaxation, and Assumption 1 -/

section OCPAndRelaxation

variable {dx du dr m : ℕ}

/-- Admissible control trajectory class `𝒰`: piecewise continuous on `[0, T]` with values in
`P.controlConstraintSet` everywhere on `[0, T]`. -/
@[expose]
def AnnularLinearOCP.IsAdmissibleControl (P : AnnularLinearOCP dx du dr m)
    (u : ℝ → EuclideanSpace ℝ (Fin du)) : Prop :=
  IsPiecewiseContinuousOn u 0 P.T ∧ ∀ t ∈ Icc 0 P.T, u t ∈ P.controlConstraintSet
theorem AnnularLinearOCP.isAdmissibleControl_def (P : AnnularLinearOCP dx du dr m)
    (u : ℝ → EuclideanSpace ℝ (Fin du)) :
    P.IsAdmissibleControl u =
      (IsPiecewiseContinuousOn u 0 P.T ∧ ∀ t ∈ Icc 0 P.T, u t ∈ P.controlConstraintSet) := rfl
@[simp, grind =]
theorem AnnularLinearOCP.isAdmissibleControl_iff {P : AnnularLinearOCP dx du dr m}
    {u : ℝ → EuclideanSpace ℝ (Fin du)} :
    P.IsAdmissibleControl u ↔
      IsPiecewiseContinuousOn u 0 P.T ∧ ∀ t ∈ Icc 0 P.T, u t ∈ P.controlConstraintSet := Iff.rfl

/-- Feasible control trajectory for the nonconvex OCP from `x₀`. -/
@[expose]
def AnnularLinearOCP.IsFeasibleControl (P : AnnularLinearOCP dx du dr m)
    (x0 : EuclideanSpace ℝ (Fin dx)) (u : ℝ → EuclideanSpace ℝ (Fin du)) : Prop :=
  P.IsAdmissibleControl u ∧ P.rF (P.stateTrajectory x0 u P.T) = 0 ∧
    ∀ t ∈ Icc 0 P.T, P.stateTrajectory x0 u t ∈ P.stateSubspace
theorem AnnularLinearOCP.isFeasibleControl_def (P : AnnularLinearOCP dx du dr m)
    (x0 : EuclideanSpace ℝ (Fin dx)) (u : ℝ → EuclideanSpace ℝ (Fin du)) :
    P.IsFeasibleControl x0 u = (P.IsAdmissibleControl u ∧
      P.rF (P.stateTrajectory x0 u P.T) = 0 ∧
      ∀ t ∈ Icc 0 P.T, P.stateTrajectory x0 u t ∈ P.stateSubspace) := rfl
@[simp, grind =]
theorem AnnularLinearOCP.isFeasibleControl_iff {P : AnnularLinearOCP dx du dr m}
    {x0 : EuclideanSpace ℝ (Fin dx)} {u : ℝ → EuclideanSpace ℝ (Fin du)} :
    P.IsFeasibleControl x0 u ↔ P.IsAdmissibleControl u ∧
      P.rF (P.stateTrajectory x0 u P.T) = 0 ∧
      ∀ t ∈ Icc 0 P.T, P.stateTrajectory x0 u t ∈ P.stateSubspace := Iff.rfl

/-- Objective functional `F_◦(x₀, u) = c_F(x(T)) + ∫₀ᵀ c(κ(u(t))) dt` of the nonconvex OCP. -/
@[expose]
noncomputable def AnnularLinearOCP.ocpCost (P : AnnularLinearOCP dx du dr m)
    (x0 : EuclideanSpace ℝ (Fin dx)) (u : ℝ → EuclideanSpace ℝ (Fin du)) : ℝ :=
  P.cF (P.stateTrajectory x0 u P.T) + ∫ t in (0 : ℝ)..P.T, P.c (P.kappa (u t))
theorem AnnularLinearOCP.ocpCost_def (P : AnnularLinearOCP dx du dr m)
    (x0 : EuclideanSpace ℝ (Fin dx)) (u : ℝ → EuclideanSpace ℝ (Fin du)) :
    P.ocpCost x0 u =
      P.cF (P.stateTrajectory x0 u P.T) + ∫ t in (0 : ℝ)..P.T, P.c (P.kappa (u t)) := rfl

/-- Optimal control trajectory for the nonconvex OCP from `x₀`. -/
@[expose]
def AnnularLinearOCP.IsOptimalControl (P : AnnularLinearOCP dx du dr m)
    (x0 : EuclideanSpace ℝ (Fin dx)) (u_star : ℝ → EuclideanSpace ℝ (Fin du)) : Prop :=
  P.IsFeasibleControl x0 u_star ∧
    ∀ u, P.IsFeasibleControl x0 u → P.ocpCost x0 u_star ≤ P.ocpCost x0 u
theorem AnnularLinearOCP.isOptimalControl_def (P : AnnularLinearOCP dx du dr m)
    (x0 : EuclideanSpace ℝ (Fin dx)) (u_star : ℝ → EuclideanSpace ℝ (Fin du)) :
    P.IsOptimalControl x0 u_star = (P.IsFeasibleControl x0 u_star ∧
      ∀ u, P.IsFeasibleControl x0 u → P.ocpCost x0 u_star ≤ P.ocpCost x0 u) := rfl
@[simp, grind =]
theorem AnnularLinearOCP.isOptimalControl_iff {P : AnnularLinearOCP dx du dr m}
    {x0 : EuclideanSpace ℝ (Fin dx)} {u_star : ℝ → EuclideanSpace ℝ (Fin du)} :
    P.IsOptimalControl x0 u_star ↔ P.IsFeasibleControl x0 u_star ∧
      ∀ u, P.IsFeasibleControl x0 u → P.ocpCost x0 u_star ≤ P.ocpCost x0 u := Iff.rfl

/-- Feasible control–slack pair `(u, s)` for the convexified slack OCP. -/
@[expose]
def AnnularLinearOCP.IsRelaxedFeasible (P : AnnularLinearOCP dx du dr m)
    (x0 : EuclideanSpace ℝ (Fin dx)) (u : ℝ → EuclideanSpace ℝ (Fin du)) (s : ℝ → ℝ) : Prop :=
  IsPiecewiseContinuousOn u 0 P.T ∧ IsPiecewiseContinuousOn s 0 P.T ∧
  P.rF (P.stateTrajectory x0 u P.T) = 0 ∧
  (∀ t ∈ Icc 0 P.T, P.stateTrajectory x0 u t ∈ P.stateSubspace) ∧
  (∀ t ∈ Icc 0 P.T, s t ∈ Icc P.rho1 P.rho2 ∧
    (∀ j : Fin m, (P.C *ᵥ (u t).ofLp) j ≤ P.d j) ∧ P.kappa (u t) ≤ s t)
theorem AnnularLinearOCP.isRelaxedFeasible_def (P : AnnularLinearOCP dx du dr m)
    (x0 : EuclideanSpace ℝ (Fin dx)) (u : ℝ → EuclideanSpace ℝ (Fin du)) (s : ℝ → ℝ) :
    P.IsRelaxedFeasible x0 u s = (IsPiecewiseContinuousOn u 0 P.T ∧
      IsPiecewiseContinuousOn s 0 P.T ∧ P.rF (P.stateTrajectory x0 u P.T) = 0 ∧
      (∀ t ∈ Icc 0 P.T, P.stateTrajectory x0 u t ∈ P.stateSubspace) ∧
      (∀ t ∈ Icc 0 P.T, s t ∈ Icc P.rho1 P.rho2 ∧
        (∀ j : Fin m, (P.C *ᵥ (u t).ofLp) j ≤ P.d j) ∧ P.kappa (u t) ≤ s t)) := rfl
@[simp, grind =]
theorem AnnularLinearOCP.isRelaxedFeasible_iff {P : AnnularLinearOCP dx du dr m}
    {x0 : EuclideanSpace ℝ (Fin dx)} {u : ℝ → EuclideanSpace ℝ (Fin du)} {s : ℝ → ℝ} :
    P.IsRelaxedFeasible x0 u s ↔ IsPiecewiseContinuousOn u 0 P.T ∧
      IsPiecewiseContinuousOn s 0 P.T ∧ P.rF (P.stateTrajectory x0 u P.T) = 0 ∧
      (∀ t ∈ Icc 0 P.T, P.stateTrajectory x0 u t ∈ P.stateSubspace) ∧
      (∀ t ∈ Icc 0 P.T, s t ∈ Icc P.rho1 P.rho2 ∧
        (∀ j : Fin m, (P.C *ᵥ (u t).ofLp) j ≤ P.d j) ∧ P.kappa (u t) ≤ s t) := Iff.rfl

/-- Objective functional `F̂_◦(x₀, u, s) = c_F(x(T)) + ∫₀ᵀ c(s(t)) dt` of the convexified OCP.
-/
@[expose]
noncomputable def AnnularLinearOCP.relaxedCost (P : AnnularLinearOCP dx du dr m)
    (x0 : EuclideanSpace ℝ (Fin dx)) (u : ℝ → EuclideanSpace ℝ (Fin du)) (s : ℝ → ℝ) : ℝ :=
  P.cF (P.stateTrajectory x0 u P.T) + ∫ t in (0 : ℝ)..P.T, P.c (s t)
theorem AnnularLinearOCP.relaxedCost_def (P : AnnularLinearOCP dx du dr m)
    (x0 : EuclideanSpace ℝ (Fin dx)) (u : ℝ → EuclideanSpace ℝ (Fin du)) (s : ℝ → ℝ) :
    P.relaxedCost x0 u s =
      P.cF (P.stateTrajectory x0 u P.T) + ∫ t in (0 : ℝ)..P.T, P.c (s t) := rfl

/-- Optimal control–slack pair `(u*, s*)` for the convexified slack OCP. -/
@[expose]
def AnnularLinearOCP.IsRelaxedOptimal (P : AnnularLinearOCP dx du dr m)
    (x0 : EuclideanSpace ℝ (Fin dx)) (u_star : ℝ → EuclideanSpace ℝ (Fin du))
    (s_star : ℝ → ℝ) : Prop :=
  P.IsRelaxedFeasible x0 u_star s_star ∧
    ∀ u s, P.IsRelaxedFeasible x0 u s → P.relaxedCost x0 u_star s_star ≤ P.relaxedCost x0 u s
theorem AnnularLinearOCP.isRelaxedOptimal_def (P : AnnularLinearOCP dx du dr m)
    (x0 : EuclideanSpace ℝ (Fin dx)) (u_star : ℝ → EuclideanSpace ℝ (Fin du))
    (s_star : ℝ → ℝ) :
    P.IsRelaxedOptimal x0 u_star s_star = (P.IsRelaxedFeasible x0 u_star s_star ∧
      ∀ u s, P.IsRelaxedFeasible x0 u s → P.relaxedCost x0 u_star s_star ≤ P.relaxedCost x0 u s) :=
  rfl
@[simp, grind =]
theorem AnnularLinearOCP.isRelaxedOptimal_iff {P : AnnularLinearOCP dx du dr m}
    {x0 : EuclideanSpace ℝ (Fin dx)} {u_star : ℝ → EuclideanSpace ℝ (Fin du)}
    {s_star : ℝ → ℝ} :
    P.IsRelaxedOptimal x0 u_star s_star ↔ P.IsRelaxedFeasible x0 u_star s_star ∧
      ∀ u s, P.IsRelaxedFeasible x0 u s → P.relaxedCost x0 u_star s_star ≤ P.relaxedCost x0 u s :=
  Iff.rfl

/-- Every feasible control `u` of the nonconvex OCP embeds into the convex relaxation via
`s = P.kappa ∘ u`. -/
theorem AnnularLinearOCP.isRelaxedFeasible_of_isFeasibleControl
    {P : AnnularLinearOCP dx du dr m} (hP : P.IsRegular)
    {x0 : EuclideanSpace ℝ (Fin dx)} {u : ℝ → EuclideanSpace ℝ (Fin du)}
    (hu : P.IsFeasibleControl x0 u) :
    P.IsRelaxedFeasible x0 u (P.kappa ∘ u) ∧
      P.relaxedCost x0 u (P.kappa ∘ u) = P.ocpCost x0 u := by
  refine ⟨⟨hu.1.1, hu.1.1.comp_continuousOn (mapsTo_univ _ _) isClosed_univ
    hP.continuous_kappa.continuousOn, hu.2.1, hu.2.2, fun t ht ↦ ?_⟩, rfl⟩
  exact ⟨⟨(hu.1.2 t ht).1, (hu.1.2 t ht).2.1⟩, (hu.1.2 t ht).2.2, le_rfl⟩

/-- Lossless bridge: if `(u*, s*)` is optimal for the convexified OCP, `ρ₁ ≤ κ(u* t)` on
`[0, P.T]`, and `κ(u* t) = s* t` almost everywhere on `Ioc 0 P.T`, then `u*` is optimal for the
nonconvex OCP. -/
theorem AnnularLinearOCP.isOptimalControl_of_isRelaxedOptimal_of_ae_eq
    {P : AnnularLinearOCP dx du dr m} (hP : P.IsRegular)
    {x0 : EuclideanSpace ℝ (Fin dx)} {u_star : ℝ → EuclideanSpace ℝ (Fin du)}
    {s_star : ℝ → ℝ} (hopt : P.IsRelaxedOptimal x0 u_star s_star)
    (hadm : ∀ t ∈ Icc 0 P.T, P.rho1 ≤ P.kappa (u_star t))
    (hae : ∀ᵐ t ∂volume.restrict (Ioc 0 P.T), P.kappa (u_star t) = s_star t) :
    P.IsOptimalControl x0 u_star := by
  have hfeas : P.IsFeasibleControl x0 u_star := ⟨⟨hopt.1.1, fun t ht ↦
    ⟨hadm t ht, (hopt.1.2.2.2.2 t ht).2.2.trans (hopt.1.2.2.2.2 t ht).1.2,
      (hopt.1.2.2.2.2 t ht).2.1⟩⟩, hopt.1.2.2.1, hopt.1.2.2.2.1⟩
  refine ⟨hfeas, fun u hu ↦ ?_⟩
  obtain ⟨hu_rel, hu_eq⟩ := P.isRelaxedFeasible_of_isFeasibleControl hP hu
  have hle := hopt.2 u (P.kappa ∘ u) hu_rel
  rw [hu_eq] at hle
  have hcost_eq : P.ocpCost x0 u_star = P.relaxedCost x0 u_star s_star := by
    rw [ocpCost_def, relaxedCost_def]; congr 1
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le hP.T_pos.le]
    have hae' : ∀ᵐ t ∂volume, t ∈ Ioc 0 P.T → P.kappa (u_star t) = s_star t :=
      (ae_restrict_iff' measurableSet_Ioc).mp hae
    filter_upwards [hae'] with t ht hmem; rw [ht hmem]
  rwa [hcost_eq]

/-- Feedback friend subspace criterion: there exist friend matrices `(F, G)` such that
`P.stateSubspace` equals
`Matrix.stronglyControllableSubspaceEuclidean (P.A + P.B * F) (P.B * G) (P.C * F) (P.C * G)`. -/
@[expose]
def AnnularLinearOCP.HasFriendSubspace (P : AnnularLinearOCP dx du dr m) : Prop :=
  ∃ (F : Matrix (Fin du) (Fin dx) ℝ) (G : Matrix (Fin du) (Fin du) ℝ),
    Matrix.stronglyControllableSubspaceEuclidean (P.A + P.B * F) (P.B * G) (P.C * F) (P.C * G) =
      P.stateSubspace
theorem AnnularLinearOCP.hasFriendSubspace_def (P : AnnularLinearOCP dx du dr m) :
    P.HasFriendSubspace = (∃ (F : Matrix (Fin du) (Fin dx) ℝ) (G : Matrix (Fin du) (Fin du) ℝ),
      Matrix.stronglyControllableSubspaceEuclidean (P.A + P.B * F) (P.B * G) (P.C * F) (P.C * G) =
        P.stateSubspace) := rfl
@[simp, grind =]
theorem AnnularLinearOCP.hasFriendSubspace_iff {P : AnnularLinearOCP dx du dr m} :
    P.HasFriendSubspace ↔ ∃ (F : Matrix (Fin du) (Fin dx) ℝ) (G : Matrix (Fin du) (Fin du) ℝ),
      Matrix.stronglyControllableSubspaceEuclidean (P.A + P.B * F) (P.B * G) (P.C * F) (P.C * G) =
        P.stateSubspace := Iff.rfl

end OCPAndRelaxation

end Papers.arxiv_2607_12109
