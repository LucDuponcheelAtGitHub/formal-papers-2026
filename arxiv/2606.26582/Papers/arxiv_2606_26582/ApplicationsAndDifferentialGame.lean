module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shravan Luckraz, "Time Structure in
   Infinite Extensive Games", arXiv:2606.26582 (v3), https://arxiv.org/abs/2606.26582v3. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Probability.Process.Filtration
public import Mathlib.Probability.Process.Stopping
public import PaperLib.Analysis.MetricGraph.ContourTree
public import Papers.arxiv_2606_26582.ZenoTimeExamples

/-!
# Section 11: Differential-Game Application

Formalization of Section 11 of Shravan Luckraz, "Time Structure in
Infinite Extensive Games" (`arXiv:2606.26582v3`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- Section 11.1 (`DiffGameSpec`, `IsAdmissibleControl`, `diffState`, `diffStateCont`,
  `hasDerivAt_diffState_of_continuousAt`, `diffObs`, `sampleDiffGameSpec_nonvacuous`): linear
  differential game $\dot{x}(t) = u(t) + v(t)$ with nonempty compact control sets and continuous
  noise observations.
- Section 11.2 (`rampDist`, `rampDist_eq_abs_sub`, `rampContourTree`, `rampContourProj`,
  `rampContourIso`, `halfBranchSinglePeak`, `evalPathAt`, `DiffCutInfo`, `infTimeClock`,
  `infTimeClock_strictMono_cutTimes`, `cutTime_transitiveReduction`,
  `DiffCutInfo.cutTimeContourPoints`): continuum tree $T_{\mathrm{id}}$ via
  `Metric.ContourTree (id : ℝ → ℝ) continuousOn_id` isometric to `[0, 1]`, Borel path cylinders,
  interval-finiteness, unique transitive reduction, and natural $\inf$-time clock.
- Section 11.3 (`zenoDiff_not_isIntervalFinite`, `coarsenZeno`,
  `coarsenZeno_intervalFinite_and_timeStructure`, `pathFiltration`, `branchStoppingTime`,
  `isStoppingTime_const_path`, `isStoppingTime_branchStoppingTime`): Zeno accumulation pathology
  and remedies via coarsening and canonical `MeasureTheory.Filtration.natural` /
  `MeasureTheory.IsStoppingTime`.

## Source correspondence

- `newtreeinfinite.tex`, lines 682–713.
-/

public section

namespace Papers.arxiv_2606_26582

open Filter MeasureTheory Metric Set Topology

/-! ## Section 11.1: Differential-game model -/

section DifferentialGameModel

/-- Differential-game specification on `[0, 1]` with nonempty compact control spaces
$U, V \subseteq \mathbb{R}$ and initial state $x_0 \in \mathbb{R}$. -/
structure DiffGameSpec where
  /-- Control constraint set $U \subseteq \mathbb{R}$ for Player 1. -/
  U : Set ℝ
  /-- Control constraint set $V \subseteq \mathbb{R}$ for Player 2. -/
  V : Set ℝ
  /-- Compactness of $U$. -/
  isCompact_U : IsCompact U
  /-- Compactness of $V$. -/
  isCompact_V : IsCompact V
  /-- Nonemptiness of $U$. -/
  nonempty_U : U.Nonempty
  /-- Nonemptiness of $V$. -/
  nonempty_V : V.Nonempty
  /-- Initial state $x(0) = x_0$. -/
  x₀ : ℝ

/-- Admissibility predicate for a control `u : ℝ → ℝ` valued in `U`. -/
def IsAdmissibleControl (U : Set ℝ) (u : ℝ → ℝ) : Prop := Measurable u ∧ ∀ t : ℝ, u t ∈ U

/-- Definitional expansion of `IsAdmissibleControl`. -/
theorem isAdmissibleControl_def (U : Set ℝ) (u : ℝ → ℝ) :
    IsAdmissibleControl U u = (Measurable u ∧ ∀ t : ℝ, u t ∈ U) := by
  unfold IsAdmissibleControl; rfl

/-- Characterization of `IsAdmissibleControl`. -/
@[simp, grind =] theorem isAdmissibleControl_iff {U : Set ℝ} {u : ℝ → ℝ} :
    IsAdmissibleControl U u ↔ Measurable u ∧ ∀ t : ℝ, u t ∈ U := by
  unfold IsAdmissibleControl; rfl

/-- State trajectory $x(t) = x_0 + \int_0^t (u(s) + v(s)) \, ds$. -/
noncomputable def diffState (x₀ : ℝ) (u v : ℝ → ℝ) (t : ℝ) : ℝ :=
  x₀ + ∫ s in (0 : ℝ)..t, (u s + v s)

/-- Definitional expansion of `diffState`. -/
theorem diffState_def (x₀ : ℝ) (u v : ℝ → ℝ) (t : ℝ) :
    diffState x₀ u v t = x₀ + ∫ s in (0 : ℝ)..t, (u s + v s) := by unfold diffState; rfl

/-- Evaluation of `diffState`. -/
@[simp, grind =] theorem diffState_apply (x₀ : ℝ) (u v : ℝ → ℝ) (t : ℝ) :
    diffState x₀ u v t = x₀ + ∫ s in (0 : ℝ)..t, (u s + v s) := by unfold diffState; rfl

/-- Initial value condition $x(0) = x_0$. -/
theorem diffState_zero (x₀ : ℝ) (u v : ℝ → ℝ) : diffState x₀ u v 0 = x₀ := by simp

/-- Admissible measurable controls into compact sets `G.U, G.V` have an interval-integrable sum.
-/
theorem intervalIntegrable_control_sum (G : DiffGameSpec) {u v : ℝ → ℝ}
    (hu : IsAdmissibleControl G.U u) (hv : IsAdmissibleControl G.V v) (a b : ℝ) :
    IntervalIntegrable (fun s ↦ u s + v s) volume a b := by
  rw [isAdmissibleControl_iff] at hu hv
  obtain ⟨CU, hCU⟩ := G.isCompact_U.isBounded.exists_norm_le
  obtain ⟨CV, hCV⟩ := G.isCompact_V.isBounded.exists_norm_le
  have hmeas : AEStronglyMeasurable (fun s ↦ u s + v s) volume :=
    (hu.1.add hv.1).aestronglyMeasurable
  have hbdd : ∀ s : ℝ, ‖u s + v s‖ ≤ CU + CV := fun s ↦
    (norm_add_le _ _).trans (add_le_add (hCU _ (hu.2 s)) (hCV _ (hv.2 s)))
  refine ⟨?_, ?_⟩ <;>
    exact Measure.integrableOn_of_bounded measure_Ioc_lt_top.ne hmeas (ae_of_all _ hbdd)

/-- Global continuity of the state trajectory `diffState G.x₀ u v`. -/
theorem continuous_diffState (G : DiffGameSpec) {u v : ℝ → ℝ}
    (hu : IsAdmissibleControl G.U u) (hv : IsAdmissibleControl G.V v) :
    Continuous (diffState G.x₀ u v) := by
  rw [show diffState G.x₀ u v = fun t ↦ G.x₀ + ∫ s in (0 : ℝ)..t, (u s + v s) from
    funext (diffState_def G.x₀ u v)]
  exact continuous_const.add
    (intervalIntegral.continuous_primitive (intervalIntegrable_control_sum G hu hv) 0)

/-- Continuity of `diffState G.x₀ u v` on `[0, 1]`. -/
theorem continuousOn_diffState (G : DiffGameSpec) {u v : ℝ → ℝ}
    (hu : IsAdmissibleControl G.U u) (hv : IsAdmissibleControl G.V v) :
    ContinuousOn (diffState G.x₀ u v) (Icc 0 1) :=
  (continuous_diffState G hu hv).continuousOn

/-- State trajectory restricted to `[0, 1]` as a continuous path `C(Set.Icc (0 : ℝ) 1, ℝ)`. -/
noncomputable def diffStateCont (G : DiffGameSpec) {u v : ℝ → ℝ}
    (hu : IsAdmissibleControl G.U u) (hv : IsAdmissibleControl G.V v) :
    C(Icc (0 : ℝ) 1, ℝ) where
  toFun t := diffState G.x₀ u v t.1
  continuous_toFun := (continuous_diffState G hu hv).comp continuous_subtype_val

/-- Evaluation of `diffStateCont`. -/
@[simp, grind =]
theorem diffStateCont_apply (G : DiffGameSpec) {u v : ℝ → ℝ}
    (hu : IsAdmissibleControl G.U u) (hv : IsAdmissibleControl G.V v) (t : Icc (0 : ℝ) 1) :
    diffStateCont G hu hv t = diffState G.x₀ u v t.1 := by unfold diffStateCont; rfl

/-- Fundamental theorem of calculus: at continuity points $t$ of $u, v$,
$\dot{x}(t) = u(t) + v(t)$. -/
theorem hasDerivAt_diffState_of_continuousAt (G : DiffGameSpec) {u v : ℝ → ℝ}
    (hu : IsAdmissibleControl G.U u) (hv : IsAdmissibleControl G.V v)
    {t : ℝ} (hcu : ContinuousAt u t) (hcv : ContinuousAt v t) :
    HasDerivAt (diffState G.x₀ u v) (u t + v t) t := by
  rw [show diffState G.x₀ u v = fun s ↦ G.x₀ + ∫ r in (0 : ℝ)..s, (u r + v r) from
    funext (diffState_def G.x₀ u v)]
  have hmeas : StronglyMeasurableAtFilter (fun r ↦ u r + v r) (𝓝 t) :=
    ((isAdmissibleControl_iff.mp hu).1.add
      (isAdmissibleControl_iff.mp hv).1).stronglyMeasurable.stronglyMeasurableAtFilter
  exact (intervalIntegral.integral_hasDerivAt_right
    (intervalIntegrable_control_sum G hu hv 0 t) hmeas (hcu.add hcv)).const_add G.x₀

/-- Within `[0, 1]`, `HasDerivWithinAt` also holds at continuity points of `u` and `v`. -/
theorem hasDerivWithinAt_diffState_of_continuousAt (G : DiffGameSpec) {u v : ℝ → ℝ}
    (hu : IsAdmissibleControl G.U u) (hv : IsAdmissibleControl G.V v)
    {t : ℝ} (hcu : ContinuousAt u t) (hcv : ContinuousAt v t) :
    HasDerivWithinAt (diffState G.x₀ u v) (u t + v t) (Icc 0 1) t :=
  (hasDerivAt_diffState_of_continuousAt G hu hv hcu hcv).hasDerivWithinAt

/-- Observation path $y = x + \eta \in C([0, 1], \mathbb{R})$ for continuous noise $\eta$. -/
noncomputable def diffObs (G : DiffGameSpec) {u v : ℝ → ℝ}
    (hu : IsAdmissibleControl G.U u) (hv : IsAdmissibleControl G.V v)
    (η : C(Icc (0 : ℝ) 1, ℝ)) : C(Icc (0 : ℝ) 1, ℝ) :=
  diffStateCont G hu hv + η

/-- Definitional expansion of `diffObs`. -/
theorem diffObs_def (G : DiffGameSpec) {u v : ℝ → ℝ}
    (hu : IsAdmissibleControl G.U u) (hv : IsAdmissibleControl G.V v)
    (η : C(Icc (0 : ℝ) 1, ℝ)) :
    diffObs G hu hv η = diffStateCont G hu hv + η := by unfold diffObs; rfl

/-- Pointwise evaluation $y(t) = x(t) + \eta(t)$ of `diffObs`. -/
@[simp, grind =]
theorem diffObs_apply (G : DiffGameSpec) {u v : ℝ → ℝ}
    (hu : IsAdmissibleControl G.U u) (hv : IsAdmissibleControl G.V v)
    (η : C(Icc (0 : ℝ) 1, ℝ)) (t : Icc (0 : ℝ) 1) :
    diffObs G hu hv η t = diffState G.x₀ u v t.1 + η t := by
  rw [diffObs_def, ContinuousMap.add_apply, diffStateCont_apply]

/-- Continuity and Borel measurability of the observation path map `η ↦ diffObs G hu hv η`. -/
theorem continuous_and_measurable_diffObs (G : DiffGameSpec) {u v : ℝ → ℝ}
    (hu : IsAdmissibleControl G.U u) (hv : IsAdmissibleControl G.V v) :
    Continuous (diffObs G hu hv) ∧ Measurable (diffObs G hu hv) := by
  have hcont : Continuous (diffObs G hu hv) := by
    rw [show diffObs G hu hv = fun η ↦ diffStateCont G hu hv + η by ext η t; simp]
    exact continuous_const.add continuous_id
  exact ⟨hcont, hcont.measurable⟩

/-- Concrete inhabited differential-game specification with nonconstant admissible controls. -/
noncomputable def sampleDiffGameSpec : DiffGameSpec where
  U := Icc (-1 : ℝ) 1
  V := Icc (-2 : ℝ) 2
  isCompact_U := isCompact_Icc
  isCompact_V := isCompact_Icc
  nonempty_U := ⟨0, by norm_num, by norm_num⟩
  nonempty_V := ⟨0, by norm_num, by norm_num⟩
  x₀ := 1

/-- Witness that `sampleDiffGameSpec` admits nonconstant admissible controls. -/
theorem sampleDiffGameSpec_nonvacuous :
    ∃ u v : ℝ → ℝ,
      IsAdmissibleControl sampleDiffGameSpec.U u ∧
      IsAdmissibleControl sampleDiffGameSpec.V v ∧ u 0 ≠ u 1 := by
  let u : ℝ → ℝ := fun t ↦ max (-1) (min 1 t)
  have hu_cont : Continuous u := continuous_const.max (continuous_const.min continuous_id)
  have hbdd : ∀ t : ℝ, (-1 : ℝ) ≤ u t ∧ u t ≤ 1 := fun t ↦
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  refine ⟨u, fun t ↦ -u t, ⟨hu_cont.measurable, hbdd⟩,
    ⟨hu_cont.neg.measurable, fun t ↦ ⟨by linarith [(hbdd t).2], by linarith [(hbdd t).1]⟩⟩,
    by dsimp [u]; norm_num⟩

end DifferentialGameModel

/-! ## Section 11.2: Continuum tree `g(s) = s` and cut-time information sets -/

section CutTimeInformationSets

/-- Tree pseudometric $d_{\mathrm{id}}(s, t) = s + t - 2 \min_{u \in [s \wedge t, s \vee t]} u$
for the identity height function $g(s) = s$ on `[0, 1]`, instantiated via `Metric.contourDist`. -/
noncomputable def rampDist (s t : Icc (0 : ℝ) 1) : ℝ :=
  Metric.contourDist id s.1 t.1

/-- Definitional expansion of `rampDist`. -/
theorem rampDist_def (s t : Icc (0 : ℝ) 1) :
    rampDist s t = Metric.contourDist id s.1 t.1 := by unfold rampDist; rfl

private lemma add_sub_two_min_eq_abs (x y : ℝ) : x + y - 2 * min x y = |x - y| := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring

/-- `rampDist s t` coincides with the standard Euclidean interval metric $|s - t|$. -/
theorem rampDist_eq_abs_sub (s t : Icc (0 : ℝ) 1) : rampDist s t = |s.1 - t.1| := by
  have hinf : Metric.contourInf id s.1 t.1 = min s.1 t.1 := by
    rw [Metric.contourInf_def, Set.image_id, csInf_Icc min_le_max]
  rw [rampDist_def, Metric.contourDist_def, hinf]
  exact add_sub_two_min_eq_abs s.1 t.1

/-- No `ExcursionFn` satisfies $g(t) = t$ identically since `ExcursionFn` requires $g(1) = 0$;
constructing $T_{\mathrm{id}}$ therefore uses the general `Metric.ContourTree` carrier. -/
theorem not_exists_excursionFn_id : ¬ ∃ g : ExcursionFn, ∀ t : Icc (0 : ℝ) 1, g t = t.1 := by
  rintro ⟨g, hg⟩; have h1 := hg 1; rw [g.apply_one] at h1; norm_num at h1

/-- The continuum real tree $T_{\mathrm{id}}$ for the identity ramp function $g(s) = s$ on
`[0, 1]`, constructed directly via `Metric.ContourTree (id : ℝ → ℝ) continuousOn_id`. -/
def rampContourTree : Type :=
  Metric.ContourTree (id : ℝ → ℝ) continuousOn_id

/-- Definitional expansion of `rampContourTree`. -/
theorem rampContourTree_def :
    rampContourTree = Metric.ContourTree (id : ℝ → ℝ) continuousOn_id := by
  unfold rampContourTree; rfl

/-- Canonical `MetricSpace` structure on `rampContourTree`. -/
noncomputable instance instMetricSpaceRampContourTree : MetricSpace rampContourTree :=
  inferInstanceAs <| MetricSpace (Metric.ContourTree (id : ℝ → ℝ) continuousOn_id)

/-- Every `rampContourTree` is a `Metric.IsRealTree`. -/
instance instIsRealTreeRampContourTree : Metric.IsRealTree rampContourTree :=
  Metric.instIsRealTreeContourTree (continuousOn_id (s := Set.Icc (0 : ℝ) 1))

/-- Every `rampContourTree` is compact. -/
instance instCompactSpaceRampContourTree : CompactSpace rampContourTree :=
  Metric.compactSpace_contourTree (continuousOn_id (s := Set.Icc (0 : ℝ) 1))

/-- Canonical projection `[0, 1] → rampContourTree`. -/
noncomputable def rampContourProj (t : Icc (0 : ℝ) 1) : rampContourTree :=
  Metric.contourTreeMk continuousOn_id t

/-- Surjectivity of `rampContourProj`. -/
theorem surjective_rampContourProj : Function.Surjective rampContourProj :=
  Metric.surjective_contourTreeMk continuousOn_id

/-- Exact distance formula in `rampContourTree`: `dist (rampContourProj s) (rampContourProj t)`
equals `|s - t|`. -/
@[simp, grind =]
theorem dist_rampContourProj (s t : Icc (0 : ℝ) 1) :
    dist (rampContourProj s) (rampContourProj t) = |s.1 - t.1| :=
  (Metric.dist_contourTreeMk continuousOn_id s t).trans (rampDist_eq_abs_sub s t)

/-- Canonical isometric equivalence `rampContourTree ≃ᵢ Set.Icc (0 : ℝ) 1` identifying the
continuum tree $T_{\mathrm{id}}$ with time coordinates `[0, 1]`. -/
noncomputable def rampContourIso : rampContourTree ≃ᵢ Icc (0 : ℝ) 1 := by
  refine
    { toEquiv :=
        { toFun := SeparationQuotient.lift
            (fun x : Metric.ContourDomain (id : ℝ → ℝ) continuousOn_id ↦ x.toIcc)
            fun x y h ↦ by
              have hd : dist x y = 0 := Metric.inseparable_iff.mp h
              have hst : |x.toIcc.1 - y.toIcc.1| = 0 :=
                (rampDist_eq_abs_sub x.toIcc y.toIcc).symm.trans hd
              exact Subtype.ext (sub_eq_zero.mp (abs_eq_zero.mp hst))
          invFun := rampContourProj
          left_inv := fun x ↦ by
            obtain ⟨t, rfl⟩ := surjective_rampContourProj x
            rfl
          right_inv := fun _ ↦ rfl }
      isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
        obtain ⟨s, rfl⟩ := surjective_rampContourProj x
        obtain ⟨t, rfl⟩ := surjective_rampContourProj y
        change dist s t = dist (rampContourProj s) (rampContourProj t)
        rw [dist_rampContourProj]
        exact Real.dist_eq s.1 t.1 }

/-- Evaluation of `rampContourIso` on `rampContourProj t`. -/
@[simp, grind =]
theorem rampContourIso_proj (t : Icc (0 : ℝ) 1) : rampContourIso (rampContourProj t) = t := by
  rfl

/-- Isometric embedding of `[0, 1]` (with metric `rampDist`) onto the ascending half-branch
`[0, 1/2]` of `ExcursionTree singlePeakExcursion`. -/
noncomputable def halfBranchSinglePeak (t : Icc (0 : ℝ) 1) : ExcursionTree singlePeakExcursion :=
  excursionProj singlePeakExcursion ⟨t.1 / 2, by linarith [t.2.1], by linarith [t.2.2]⟩

/-- Definitional expansion of `halfBranchSinglePeak`. -/
theorem halfBranchSinglePeak_def (t : Icc (0 : ℝ) 1) :
    halfBranchSinglePeak t =
      excursionProj singlePeakExcursion ⟨t.1 / 2, by linarith [t.2.1], by linarith [t.2.2]⟩ := by
  unfold halfBranchSinglePeak; rfl

/-- `halfBranchSinglePeak` is an isometry preserving `rampDist` and height `treeHeight`. -/
theorem isometry_halfBranchSinglePeak :
    Isometry halfBranchSinglePeak ∧
      (∀ s t : Icc (0 : ℝ) 1,
        dist (halfBranchSinglePeak s) (halfBranchSinglePeak t) = rampDist s t) ∧
      (∀ t : Icc (0 : ℝ) 1, treeHeight singlePeakExcursion (halfBranchSinglePeak t) = t.1) := by
  have hval : ∀ t : Icc (0 : ℝ) 1,
      singlePeakExcursion ⟨t.1 / 2, by linarith [t.2.1], by linarith [t.2.2]⟩ = t.1 := fun t ↦ by
    rw [singlePeakExcursion_eq_left (by linarith [t.2.2])]; ring
  have hmin : ∀ s t : Icc (0 : ℝ) 1,
      excursionMin singlePeakExcursion
        ⟨s.1 / 2, by linarith [s.2.1], by linarith [s.2.2]⟩
        ⟨t.1 / 2, by linarith [t.2.1], by linarith [t.2.2]⟩ = min s.1 t.1 := by
    intro s t
    let a : Icc (0 : ℝ) 1 := ⟨s.1 / 2, by linarith [s.2.1], by linarith [s.2.2]⟩
    let b : Icc (0 : ℝ) 1 := ⟨t.1 / 2, by linarith [t.2.1], by linarith [t.2.2]⟩
    refine le_antisymm ?_ (le_excursionMin _ fun u hu ↦ ?_)
    · rcases le_total s.1 t.1 with h | h
      · rw [min_eq_left h]
        have h1 := excursionMin_le_left singlePeakExcursion a b; rwa [hval s] at h1
      · rw [min_eq_right h]
        have h1 := excursionMin_le_right singlePeakExcursion a b; rwa [hval t] at h1
    · rcases le_total a b with hab | hba
      · rw [uIcc_of_le hab] at hu
        rw [singlePeakExcursion_eq_left
          ((show u.1 ≤ b.1 from hu.2).trans (by dsimp [b]; linarith [t.2.2]))]
        exact (min_le_left _ _).trans (by linarith [show s.1 / 2 ≤ u.1 from hu.1])
      · rw [uIcc_of_ge hba] at hu
        rw [singlePeakExcursion_eq_left
          ((show u.1 ≤ a.1 from hu.2).trans (by dsimp [a]; linarith [s.2.2]))]
        exact (min_le_right _ _).trans (by linarith [show t.1 / 2 ≤ u.1 from hu.1])
  have hdist : ∀ s t : Icc (0 : ℝ) 1,
      dist (halfBranchSinglePeak s) (halfBranchSinglePeak t) = rampDist s t := fun s t ↦ by
    rw [halfBranchSinglePeak_def, halfBranchSinglePeak_def, dist_excursionProj, excursionDist_def,
      hval s, hval t, hmin s t, rampDist_eq_abs_sub, add_sub_two_min_eq_abs]
  refine ⟨Isometry.of_dist_eq fun s t ↦ ?_, hdist, fun t ↦ ?_⟩
  · rw [hdist s t, rampDist_eq_abs_sub]; exact (Real.dist_eq s.1 t.1).symm
  · rw [halfBranchSinglePeak_def, treeHeight_excursionProj, hval t]

/-- Time-$s$ coordinate projection $\pi_s(\gamma) := \gamma(s)$ on the path space
$\mathcal{P} = C([0, 1], \mathbb{R})$. -/
def evalPathAt (s : Icc (0 : ℝ) 1) (γ : C(Icc (0 : ℝ) 1, ℝ)) : ℝ := γ s

/-- Definitional expansion of `evalPathAt`. -/
theorem evalPathAt_def (s : Icc (0 : ℝ) 1) (γ : C(Icc (0 : ℝ) 1, ℝ)) :
    evalPathAt s γ = γ s := by unfold evalPathAt; rfl

/-- Evaluation of `evalPathAt`. -/
@[simp, grind =] theorem evalPathAt_apply (s : Icc (0 : ℝ) 1) (γ : C(Icc (0 : ℝ) 1, ℝ)) :
    evalPathAt s γ = γ s := by unfold evalPathAt; rfl

/-- Continuity of the coordinate projection `evalPathAt s`. -/
theorem continuous_evalPathAt (s : Icc (0 : ℝ) 1) : Continuous (evalPathAt s) := by
  rw [show evalPathAt s = fun γ : C(Icc (0 : ℝ) 1, ℝ) ↦ γ s from funext (evalPathAt_apply s)]
  exact continuous_eval_const s

/-- Borel measurability of `evalPathAt s` on `C(Set.Icc (0 : ℝ) 1, ℝ)`. -/
theorem measurable_evalPathAt (s : Icc (0 : ℝ) 1) : Measurable (evalPathAt s) :=
  (continuous_evalPathAt s).measurable

/-- Surjectivity of `evalPathAt s`: $\pi_s(\mathcal{P}) = \mathbb{R}$. -/
theorem surjective_evalPathAt (s : Icc (0 : ℝ) 1) : Function.Surjective (evalPathAt s) :=
  fun y ↦ ⟨ContinuousMap.const _ y, rfl⟩

/-- Cut-time information sets at $0 < t_0 < \dots < t_{K-1} < 1$ with nonempty Borel observation
cells $B_k \subseteq \pi_{t_k}(\mathcal{P}) = \mathbb{R}$. -/
structure DiffCutInfo (K : ℕ) where
  /-- Strictly increasing cut times $t_k \in (0, 1)$. -/
  t : Fin K → Icc (0 : ℝ) 1
  /-- Strict monotonicity of the cut times. -/
  strictMono_t : StrictMono t
  /-- Every cut time lies in the open unit interval $(0, 1)$. -/
  mem_Ioo_t : ∀ k : Fin K, (t k).1 ∈ Ioo (0 : ℝ) 1
  /-- Borel observation cell $B_k \subseteq \mathbb{R}$ at cut time $t_k$. -/
  cell : Fin K → Set ℝ
  /-- Borel measurability of $B_k$. -/
  measurableSet_cell : ∀ k : Fin K, MeasurableSet (cell k)
  /-- Nonemptiness of $B_k$. -/
  nonempty_cell : ∀ k : Fin K, (cell k).Nonempty

namespace DiffCutInfo

/-- Path cylinder $\pi_{t_k}^{-1}(B_k) \subseteq C([0, 1], \mathbb{R})$ at cut index `k`. -/
def pathCylinder {K : ℕ} (I : DiffCutInfo K) (k : Fin K) : Set C(Icc (0 : ℝ) 1, ℝ) :=
  evalPathAt (I.t k) ⁻¹' I.cell k

/-- Each `pathCylinder` is a Borel measurable subset of $C([0, 1], \mathbb{R})$. -/
theorem measurableSet_pathCylinder {K : ℕ} (I : DiffCutInfo K) (k : Fin K) :
    MeasurableSet (I.pathCylinder k) :=
  (I.measurableSet_cell k).preimage (measurable_evalPathAt (I.t k))

/-- Each `pathCylinder` is nonempty. -/
theorem nonempty_pathCylinder {K : ℕ} (I : DiffCutInfo K) (k : Fin K) :
    (I.pathCylinder k).Nonempty := by
  obtain ⟨y, hy⟩ := I.nonempty_cell k; exact ⟨ContinuousMap.const _ y, hy⟩

/-- Point in the continuum tree `rampContourTree` representing cut index `k`. -/
noncomputable def cutTimeContourPoints {K : ℕ} (I : DiffCutInfo K) (k : Fin K) :
    rampContourTree :=
  rampContourProj (I.t k)

/-- Cut points in `rampContourTree` recover the exact time coordinates under `rampContourIso`. -/
@[simp, grind =]
theorem rampContourIso_cutTimeContourPoints {K : ℕ} (I : DiffCutInfo K) (k : Fin K) :
    rampContourIso (I.cutTimeContourPoints k) = I.t k := by
  rfl

/-- Strict monotonicity of the cut points identified inside `[0, 1]` via `rampContourIso`. -/
theorem strictMono_cutTimeContourPoints {K : ℕ} (I : DiffCutInfo K) :
    StrictMono (fun k : Fin K ↦ rampContourIso (I.cutTimeContourPoints k)) := by
  intro k₁ k₂ hk
  simpa using I.strictMono_t hk

/-- Distance between cut points in `rampContourTree` equals `|(I.t k₁).1 - (I.t k₂).1|`. -/
theorem dist_cutTimeContourPoints {K : ℕ} (I : DiffCutInfo K) (k₁ k₂ : Fin K) :
    dist (I.cutTimeContourPoints k₁) (I.cutTimeContourPoints k₂) = |(I.t k₁).1 - (I.t k₂).1| :=
  dist_rampContourProj (I.t k₁) (I.t k₂)

/-- Time-coordinate support $\{t_k\} \subseteq [0, 1]$ representing the cut-time set in $T_g$. -/
def timeSet {K : ℕ} (I : DiffCutInfo K) (k : Fin K) : Set (Icc (0 : ℝ) 1) := {I.t k}

/-- Informational digraph on cut indices `Fin K` induced by temporal prefix order. -/
def infoDigraph {K : ℕ} (I : DiffCutInfo K) : Digraph (Fin K) where
  Adj k₁ k₂ := ∃ h₁ ∈ I.timeSet k₁, ∃ h₂ ∈ I.timeSet k₂, h₁ < h₂

/-- Characterization of adjacency in `DiffCutInfo.infoDigraph`. -/
@[simp, grind =] theorem infoDigraph_adj {K : ℕ} (I : DiffCutInfo K) (k₁ k₂ : Fin K) :
    I.infoDigraph.Adj k₁ k₂ ↔ k₁ < k₂ := by
  change (∃ h₁ ∈ ({I.t k₁} : Set _), ∃ h₂ ∈ ({I.t k₂} : Set _), h₁ < h₂) ↔ k₁ < k₂
  simp only [Set.mem_singleton_iff, exists_eq_left]; exact I.strictMono_t.lt_iff_lt

end DiffCutInfo

/-- Natural infimum clock $f(I) = \inf_{h \in I} h$ on subsets of $[0, 1]$. -/
noncomputable def infTimeClock (I : Set (Icc (0 : ℝ) 1)) : ℝ := sInf (Subtype.val '' I)

/-- Definitional expansion of `infTimeClock`. -/
theorem infTimeClock_def (I : Set (Icc (0 : ℝ) 1)) :
    infTimeClock I = sInf (Subtype.val '' I) := by unfold infTimeClock; rfl

/-- Evaluation of `infTimeClock` on a singleton `{s}`. -/
@[simp, grind =] theorem infTimeClock_singleton (s : Icc (0 : ℝ) 1) :
    infTimeClock ({s} : Set (Icc (0 : ℝ) 1)) = s.1 := by
  rw [infTimeClock_def, Set.image_singleton, csInf_singleton]

/-- Strict monotonicity of `infTimeClock` across cut times $k_1 < k_2$. -/
theorem infTimeClock_strictMono_cutTimes {K : ℕ} {t : Fin K → Icc (0 : ℝ) 1} (ht : StrictMono t) :
    StrictMono (fun k : Fin K ↦ infTimeClock ({t k} : Set (Icc (0 : ℝ) 1))) := by
  intro k₁ k₂ hk; dsimp only; rw [infTimeClock_singleton, infTimeClock_singleton]; exact ht hk

/-- General separation lemma: if `A` contains a point strictly below a lower bound `c` of `B`,
then `infTimeClock A < infTimeClock B`. -/
theorem infTimeClock_lt_of_sep {A B : Set (Icc (0 : ℝ) 1)} (hB : B.Nonempty) {c : ℝ}
    (hA_lt : ∃ a ∈ A, a.1 < c) (hB_ge : ∀ b ∈ B, c ≤ b.1) :
    infTimeClock A < infTimeClock B := by
  obtain ⟨a, ha, hac⟩ := hA_lt
  have hbddA : BddBelow (Subtype.val '' A) := ⟨0, fun _ ⟨x, _, hx⟩ ↦ hx ▸ x.2.1⟩
  have hleA : infTimeClock A ≤ a.1 := csInf_le hbddA ⟨a, ha, rfl⟩
  have hleB : c ≤ infTimeClock B :=
    le_csInf (hB.image Subtype.val) fun _ ⟨b, hb, h⟩ ↦ h ▸ hB_ge b hb
  linarith

/-- Interval-finiteness `(H)` holds on the finite cut-time poset `Fin K`. -/
theorem cutTime_isIntervalFinite (K : ℕ) : IsIntervalFinite (Fin K) :=
  isIntervalFinite_of_finite (Fin K)

/-- `CovBy` on `Fin K` is the unique transitive reduction of `(· < · : Fin K → Fin K → Prop)`. -/
theorem cutTime_transitiveReduction (K : ℕ) :
    IsTransitiveReduction (· < · : Fin K → Fin K → Prop) (· ⋖ ·) ∧
      ∀ F : Fin K → Fin K → Prop,
        IsTransitiveReduction (· < · : Fin K → Fin K → Prop) F → F = (· ⋖ ·) :=
  ⟨covBy_isTransitiveReduction_of_isIntervalFinite (cutTime_isIntervalFinite K),
    fun _ hF ↦ eq_covBy_of_isTransitiveReduction hF⟩

/-- For any `I : DiffCutInfo K`, the natural infimum clock lies in `(0, 1)`, agrees with
`rampContourIso (I.cutTimeContourPoints k)`, and gives a strong time structure on
`I.infoDigraph`. -/
theorem DiffCutInfo.infTimeClock_isStrongTimeStructure {K : ℕ} (I : DiffCutInfo K) :
    (∀ k : Fin K, infTimeClock (I.timeSet k) ∈ Ioo (0 : ℝ) 1) ∧
      (∀ k : Fin K, infTimeClock (I.timeSet k) = (rampContourIso (I.cutTimeContourPoints k)).1) ∧
      StrictMono (fun k : Fin K ↦ infTimeClock (I.timeSet k)) ∧
      IsStrongTimeStructure I.infoDigraph (fun k : Fin K ↦ infTimeClock (I.timeSet k)) := by
  have hmono : StrictMono (fun k : Fin K ↦ infTimeClock (I.timeSet k)) :=
    infTimeClock_strictMono_cutTimes I.strictMono_t
  refine ⟨fun k ↦ ?_, fun k ↦ ?_, hmono, isStrongTimeStructure_iff.mpr fun k₁ k₂ hk ↦ ?_⟩
  · change infTimeClock {I.t k} ∈ Ioo 0 1; rw [infTimeClock_singleton]; exact I.mem_Ioo_t k
  · change infTimeClock {I.t k} = (I.t k).1; exact infTimeClock_singleton (I.t k)
  · rw [I.infoDigraph_adj] at hk; exact hmono hk

/-- Nontrivial two-cut witness for `DiffCutInfo 2`. -/
noncomputable def sampleDiffCutInfo : DiffCutInfo 2 where
  t := ![⟨1 / 3, by norm_num, by norm_num⟩, ⟨2 / 3, by norm_num, by norm_num⟩]
  strictMono_t := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;>
      first | exact absurd hij (by decide) | exact show (1 / 3 : ℝ) < 2 / 3 by norm_num
  mem_Ioo_t := fun k ↦ by fin_cases k <;> exact ⟨by dsimp; norm_num, by dsimp; norm_num⟩
  cell := ![Icc (-1 : ℝ) 1, Icc 0 2]
  measurableSet_cell := fun k ↦ by fin_cases k <;> exact measurableSet_Icc
  nonempty_cell := fun k ↦ by fin_cases k <;> [exact ⟨0, by norm_num, by norm_num⟩;
    exact ⟨1, by norm_num, by norm_num⟩]

end CutTimeInformationSets

/-! ## Section 11.3: Accumulation example, coarsening, and filtration remedies -/

section AccumulationAndCoarsening

/-- Informational digraph on the accumulating Zeno decision times
$\mathcal{T} = \{1 - 2^{-n} \mid n \in \mathbb{N}\} \cup \{1\}$. -/
def zenoDiffDigraph : Digraph ZenoTimeOrder where Adj x y := x < y

/-- Adjacency characterization for `zenoDiffDigraph`. -/
@[simp, grind =]
theorem zenoDiffDigraph_adj (x y : ZenoTimeOrder) : zenoDiffDigraph.Adj x y ↔ x < y := by
  unfold zenoDiffDigraph; rfl

/-- `zenoDiffDigraph` is acyclic and its quotient violates `IsIntervalFinite` (as does
`ZenoTimeOrder`). -/
theorem zenoDiff_not_isIntervalFinite :
    ¬ IsIntervalFinite ZenoTimeOrder ∧
      (SymQuot.IsAcyclic zenoDiffDigraph ∧
        ∀ h : SymQuot.IsAcyclic zenoDiffDigraph,
          ¬ @IsIntervalFinite (SymQuot zenoDiffDigraph)
            (SymQuot.partialOrderOfIsAcyclic zenoDiffDigraph h)) := by
  have hle_of_reach : ∀ {a b : ZenoTimeOrder}, Reachable zenoDiffDigraph a b → a ≤ b :=
    fun hab ↦ by
      rw [reachable_iff] at hab
      induction hab with
      | refl => exact le_rfl
      | tail _ hbc ih => rw [zenoDiffDigraph_adj] at hbc; exact ih.trans hbc.le
  have hsym : ∀ u v : ZenoTimeOrder,
      Reachable zenoDiffDigraph u v → Reachable zenoDiffDigraph v u → u = v :=
    fun _ _ huv hvu ↦ le_antisymm (hle_of_reach huv) (hle_of_reach hvu)
  have hacyc : SymQuot.IsAcyclic zenoDiffDigraph := by
    rw [SymQuot.isAcyclic_iff_antisymm]; intro x y hxy hyx
    obtain ⟨u, rfl⟩ := SymQuot.exists_rep x; obtain ⟨v, rfl⟩ := SymQuot.exists_rep y
    rw [SymQuot.le_mk_iff] at hxy hyx; rw [hsym u v hxy hyx]
  refine ⟨zenoTimeOrder_not_isIntervalFinite, hacyc, fun h hfin ↦ ?_⟩
  let _ := SymQuot.partialOrderOfIsAcyclic zenoDiffDigraph h
  rw [isIntervalFinite_iff] at hfin
  have hlt : SymQuot.mk zenoDiffDigraph (ZenoTimeOrder.step 0) <
      SymQuot.mk zenoDiffDigraph ZenoTimeOrder.top := by
    rw [SymQuot.partialOrderOfIsAcyclic_lt, SymQuot.strictRel_mk_iff]
    exact ⟨Reachable.single ((zenoDiffDigraph_adj _ _).mpr (ZenoTimeOrder.step_lt_top 0)),
      fun hs ↦ ZenoTimeOrder.step_ne_top 0
        (hsym _ _ (symRel_reachable hs).1 (symRel_reachable hs).2)⟩
  let f : ℕ → SymQuot zenoDiffDigraph := fun n ↦ SymQuot.mk zenoDiffDigraph (ZenoTimeOrder.step n)
  have hmem : ∀ n : ℕ, f n ∈ Icc (SymQuot.mk zenoDiffDigraph (ZenoTimeOrder.step 0))
      (SymQuot.mk zenoDiffDigraph ZenoTimeOrder.top) := fun n ↦ by
    refine ⟨?_, ?_⟩ <;> rw [SymQuot.partialOrderOfIsAcyclic_le, SymQuot.le_mk_iff]
    · rcases eq_or_lt_of_le (Nat.zero_le n) with h0 | h0
      · rw [← h0]
      · exact Reachable.single
          ((zenoDiffDigraph_adj _ _).mpr (ZenoTimeOrder.step_lt_step_iff.mpr h0))
    · exact Reachable.single ((zenoDiffDigraph_adj _ _).mpr (ZenoTimeOrder.step_lt_top n))
  have hinj : Function.Injective f := fun _ _ hmn ↦ by
    rw [SymQuot.mk_eq_mk_iff] at hmn
    exact ZenoTimeOrder.step_injective
      (hsym _ _ (symRel_reachable hmn).1 (symRel_reachable hmn).2)
  exact Set.infinite_of_injective_forall_mem hinj hmem (hfin _ _ hlt)

/-- Tail-coarsening map merging all Zeno steps $n \ge N$ together with $t_\infty$ into the single
terminal class `Fin.last N` in `Fin (N + 1)`. -/
def coarsenZeno (N : ℕ) (x : ZenoTimeOrder) : Fin (N + 1) :=
  match x.toOption with
  | some n => if _h : n < N then ⟨n, Nat.lt_succ_of_lt _h⟩ else Fin.last N
  | none => Fin.last N

/-- Evaluation of `coarsenZeno` at `step n` for `n < N`. -/
@[simp, grind =]
theorem coarsenZeno_step_lt (N : ℕ) {n : ℕ} (hn : n < N) :
    coarsenZeno N (ZenoTimeOrder.step n) = ⟨n, Nat.lt_succ_of_lt hn⟩ := by
  unfold coarsenZeno; rw [ZenoTimeOrder.toOption_step]; dsimp only; split_ifs; rfl

/-- Evaluation of `coarsenZeno` at `step n` for `N ≤ n`. -/
@[simp, grind =]
theorem coarsenZeno_step_ge (N : ℕ) {n : ℕ} (hn : N ≤ n) :
    coarsenZeno N (ZenoTimeOrder.step n) = Fin.last N := by
  unfold coarsenZeno; rw [ZenoTimeOrder.toOption_step]; dsimp only
  split_ifs with h
  · exact absurd h (not_lt_of_ge hn)
  · rfl

/-- Evaluation of `coarsenZeno` at `top`. -/
@[simp, grind =]
theorem coarsenZeno_top (N : ℕ) : coarsenZeno N ZenoTimeOrder.top = Fin.last N := by
  unfold coarsenZeno; rw [ZenoTimeOrder.toOption_top]

/-- `coarsenZeno N : ZenoTimeOrder → Fin (N + 1)` is monotone. -/
theorem coarsenZeno_mono (N : ℕ) : Monotone (coarsenZeno N) := fun x y hxy ↦ by
  rcases ZenoTimeOrder.eq_step_or_top y with ⟨n, rfl⟩ | rfl
  · rcases ZenoTimeOrder.eq_step_or_top x with ⟨m, rfl⟩ | rfl
    · rw [ZenoTimeOrder.step_le_step_iff] at hxy
      by_cases hn : n < N
      · rw [coarsenZeno_step_lt N (lt_of_le_of_lt hxy hn), coarsenZeno_step_lt N hn]; exact hxy
      · rw [coarsenZeno_step_ge N (not_lt.mp hn)]; exact Fin.le_last _
    · exact absurd hxy (ZenoTimeOrder.not_top_le_step n)
  · rw [coarsenZeno_top]
    exact Fin.le_last _

/-- `coarsenZeno N : ZenoTimeOrder → Fin (N + 1)` is surjective. -/
theorem coarsenZeno_surjective (N : ℕ) : Function.Surjective (coarsenZeno N) := fun k ↦ by
  by_cases hk : k.1 < N
  · exact ⟨ZenoTimeOrder.step k.1, Fin.ext (by simp [coarsenZeno_step_lt N hk])⟩
  · refine ⟨ZenoTimeOrder.top, Fin.ext ?_⟩; rw [coarsenZeno_top, Fin.val_last]; omega

/-- The infimum time clock on the preimage fiber `coarsenZeno N ⁻¹' {k}` equals `zenoTime k.1`. -/
theorem coarsenZeno_fiber_infTimeClock (N : ℕ) (k : Fin (N + 1)) :
    infTimeClock (zenoTimeOf '' (coarsenZeno N ⁻¹' {k})) = zenoTime k.1 := by
  have hk_mem : zenoTime k.1 ∈ Subtype.val '' (zenoTimeOf '' (coarsenZeno N ⁻¹' {k})) := by
    refine ⟨zenoTimeOf (ZenoTimeOrder.step k.1), ⟨ZenoTimeOrder.step k.1, ?_, rfl⟩,
      zenoTimeOf_step k.1⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    by_cases hk : k.1 < N
    · rw [coarsenZeno_step_lt N hk]
    · rw [coarsenZeno_step_ge N (not_lt.mp hk)]; exact Fin.ext (by rw [Fin.val_last]; omega)
  have hbdd : BddBelow (Subtype.val '' (zenoTimeOf '' (coarsenZeno N ⁻¹' {k}))) :=
    ⟨0, fun _ ⟨z, _, hz⟩ ↦ hz ▸ z.2.1⟩
  refine le_antisymm (csInf_le hbdd hk_mem) (le_csInf ⟨zenoTime k.1, hk_mem⟩ ?_)
  rintro _ ⟨z, ⟨x, hx, rfl⟩, rfl⟩
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx
  rcases ZenoTimeOrder.eq_step_or_top x with ⟨n, rfl⟩ | rfl
  · rw [zenoTimeOf_step]
    by_cases hn : n < N
    · rw [coarsenZeno_step_lt N hn] at hx
      rw [show k.1 = n from congrArg Fin.val hx.symm]
    · rw [coarsenZeno_step_ge N (not_lt.mp hn)] at hx
      rw [show k.1 = N from (congrArg Fin.val hx.symm).trans (Fin.val_last N)]
      exact zenoTime_strictMono.monotone (not_lt.mp hn)
  · rw [zenoTimeOf_top]; exact (zenoTime_lt_one k.1).le

/-- Tail-coarsening restores interval-finiteness, unique transitive reduction `(· ⋖ ·)`, and a
strict time labeling via `infTimeClock`. -/
theorem coarsenZeno_intervalFinite_and_timeStructure (N : ℕ) :
    IsIntervalFinite (Fin (N + 1)) ∧
      (IsTransitiveReduction (· < · : Fin (N + 1) → Fin (N + 1) → Prop) (· ⋖ ·) ∧
        ∀ F : Fin (N + 1) → Fin (N + 1) → Prop,
          IsTransitiveReduction (· < · : Fin (N + 1) → Fin (N + 1) → Prop) F → F = (· ⋖ ·)) ∧
      (StrictMono (fun k : Fin (N + 1) ↦
          infTimeClock (zenoTimeOf '' (coarsenZeno N ⁻¹' {k}))) ∧
        IsStrongTimeStructure ⟨(· < · : Fin (N + 1) → Fin (N + 1) → Prop)⟩
          (fun k : Fin (N + 1) ↦ infTimeClock (zenoTimeOf '' (coarsenZeno N ⁻¹' {k})))) := by
  have hmono : StrictMono (fun k : Fin (N + 1) ↦
      infTimeClock (zenoTimeOf '' (coarsenZeno N ⁻¹' {k}))) := fun k₁ k₂ hk ↦ by
    dsimp only; rw [coarsenZeno_fiber_infTimeClock, coarsenZeno_fiber_infTimeClock]
    exact zenoTime_strictMono hk
  exact ⟨cutTime_isIntervalFinite (N + 1), cutTime_transitiveReduction (N + 1),
    hmono, isStrongTimeStructure_iff.mpr fun _ _ hk ↦ hmono hk⟩

/-- The merged terminal observation set over $\{t_n \mid n \ge N\} \cup \{t_\infty\}$ is Borel
measurable in $C([0, 1], \mathbb{R})$. -/
theorem measurableSet_coarsenZeno_terminal_cylinder (N : ℕ)
    {B : ℕ → Set ℝ} {B_top : Set ℝ}
    (hB : ∀ n, MeasurableSet (B n)) (hB_top : MeasurableSet B_top) :
    MeasurableSet
      ((⋃ n ≥ N, evalPathAt (zenoTimeOf (ZenoTimeOrder.step n)) ⁻¹' B n) ∪
        evalPathAt (zenoTimeOf ZenoTimeOrder.top) ⁻¹' B_top) :=
  (MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun _ ↦
    (hB n).preimage (measurable_evalPathAt _)).union (hB_top.preimage (measurable_evalPathAt _))

/-- Canonical coordinate filtration on `C(Set.Icc (0 : ℝ) 1, ℝ)`, constructed via Mathlib's
`MeasureTheory.Filtration.natural` on the coordinate projections `evalPathAt`. -/
noncomputable def pathFiltration :
    MeasureTheory.Filtration (Icc (0 : ℝ) 1)
      (inferInstance : MeasurableSpace C(Icc (0 : ℝ) 1, ℝ)) :=
  MeasureTheory.Filtration.natural (fun s γ ↦ evalPathAt s γ)
    fun s ↦ (measurable_evalPathAt s).stronglyMeasurable

/-- Definitional expansion of `pathFiltration`. -/
theorem pathFiltration_def :
    pathFiltration =
      MeasureTheory.Filtration.natural (fun s γ ↦ evalPathAt s γ)
        (fun s ↦ (measurable_evalPathAt s).stronglyMeasurable) := by
  unfold pathFiltration; rfl

/-- Constant decision times are stopping times (`MeasureTheory.IsStoppingTime`) for
`pathFiltration`. -/
theorem isStoppingTime_const_path (t₀ : Icc (0 : ℝ) 1) :
    MeasureTheory.IsStoppingTime pathFiltration
      (fun _ : C(Icc (0 : ℝ) 1, ℝ) ↦ (t₀ : WithTop (Icc (0 : ℝ) 1))) :=
  MeasureTheory.isStoppingTime_const pathFiltration t₀

/-- Two-stage adaptive decision time valued in `WithTop (Set.Icc (0 : ℝ) 1)`, returning `t₀` on
`{γ | γ t₀ ∈ B}` and `t₁` otherwise. -/
noncomputable def branchStoppingTime (t₀ t₁ : Icc (0 : ℝ) 1) (B : Set ℝ)
    (γ : C(Icc (0 : ℝ) 1, ℝ)) : WithTop (Icc (0 : ℝ) 1) := by
  classical exact if evalPathAt t₀ γ ∈ B then (t₀ : WithTop (Icc (0 : ℝ) 1)) else t₁

private lemma branchStoppingTime_of_mem {t₀ t₁ : Icc (0 : ℝ) 1} {B : Set ℝ}
    {γ : C(Icc (0 : ℝ) 1, ℝ)} (h : evalPathAt t₀ γ ∈ B) :
    branchStoppingTime t₀ t₁ B γ = (t₀ : WithTop (Icc (0 : ℝ) 1)) := by
  classical unfold branchStoppingTime; split_ifs; rfl

private lemma branchStoppingTime_of_notMem {t₀ t₁ : Icc (0 : ℝ) 1} {B : Set ℝ}
    {γ : C(Icc (0 : ℝ) 1, ℝ)} (h : evalPathAt t₀ γ ∉ B) :
    branchStoppingTime t₀ t₁ B γ = (t₁ : WithTop (Icc (0 : ℝ) 1)) := by
  classical unfold branchStoppingTime; split_ifs; rfl

/-- A two-stage adaptive decision rule `branchStoppingTime t₀ t₁ B` with `t₀ ≤ t₁` and Borel
event `B` is a stopping time (`MeasureTheory.IsStoppingTime`) for `pathFiltration`. -/
theorem isStoppingTime_branchStoppingTime {t₀ t₁ : Icc (0 : ℝ) 1} (ht : t₀ ≤ t₁) {B : Set ℝ}
    (hB : MeasurableSet B) :
    MeasureTheory.IsStoppingTime pathFiltration (branchStoppingTime t₀ t₁ B) := fun t ↦ by
  by_cases ht₀ : t₀ ≤ t
  · by_cases ht₁ : t₁ ≤ t
    · rw [show {γ : C(Icc (0 : ℝ) 1, ℝ) | branchStoppingTime t₀ t₁ B γ ≤ t} = univ by
        ext γ; simp only [mem_ofPred_eq, mem_univ, iff_true]
        by_cases h : evalPathAt t₀ γ ∈ B
        · rw [branchStoppingTime_of_mem h, WithTop.coe_le_coe]; exact ht₀
        · rw [branchStoppingTime_of_notMem h, WithTop.coe_le_coe]; exact ht₁]
      exact @MeasurableSet.univ _ (pathFiltration t)
    · rw [show {γ : C(Icc (0 : ℝ) 1, ℝ) | branchStoppingTime t₀ t₁ B γ ≤ t} = evalPathAt t₀ ⁻¹' B
        by ext γ; simp only [mem_ofPred_eq, mem_preimage]; by_cases h : evalPathAt t₀ γ ∈ B
           · rw [branchStoppingTime_of_mem h, WithTop.coe_le_coe]
             exact ⟨fun _ ↦ h, fun _ ↦ ht₀⟩
           · rw [branchStoppingTime_of_notMem h, WithTop.coe_le_coe]
             exact ⟨fun h' ↦ absurd h' ht₁, fun h' ↦ absurd h' h⟩]
      have hle : MeasurableSpace.comap (evalPathAt t₀) inferInstance ≤ pathFiltration t := by
        rw [pathFiltration_def]
        exact le_iSup₂ (f := fun j (_ : j ≤ t) ↦ MeasurableSpace.comap (evalPathAt j) inferInstance)
          t₀ ht₀
      exact hle _ (MeasurableSpace.measurableSet_comap.mpr ⟨B, hB, rfl⟩)
  · rw [show {γ : C(Icc (0 : ℝ) 1, ℝ) | branchStoppingTime t₀ t₁ B γ ≤ t} = ∅ by
      ext γ; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      by_cases h : evalPathAt t₀ γ ∈ B
      · rw [branchStoppingTime_of_mem h, WithTop.coe_le_coe]; exact ht₀
      · rw [branchStoppingTime_of_notMem h, WithTop.coe_le_coe]
        exact fun h1 ↦ ht₀ (ht.trans h1)]
    exact @MeasurableSet.empty _ (pathFiltration t)

end AccumulationAndCoarsening

end Papers.arxiv_2606_26582
