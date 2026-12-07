module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillaume Van Caelenberg, Akylas
   Stratigakos, Elina Spyrou, "Constructing Deployment Scenarios for Reserve Deliverability via
   Adaptive Robust Optimization", arXiv:2603.16752, https://arxiv.org/abs/2603.16752. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.IntegerProgramming.Basic
public import PaperLib.Statistics.Nonparametric.EmpiricalCdf
public import TauCeti.Probability.Quantile

/-!
# Operating Framework, Empirical Quantiles, and Day-Ahead / Real-Time Scheduling

Two-stage power system reserve scheduling framework, empirical quantile reserve requirements,
day-ahead (DA) scheduling problem, real-time (RT) recourse problem, and compact matrix formulation
of the second-stage recourse constraints, formalized under standard Lean axioms.

## Main declarations

- `PowerGrid`, `DemandForecast`, `DayAheadSchedule`, `RealTimeRecourse`: core power network,
  probabilistic net-demand forecast, first-stage schedule, and second-stage recourse structures.
- `daScheduleEquiv`, `rtRecourseEquiv`: linear equivalences to product coordinate spaces.
- `aggError`, `scenarioAggError`, `empiricalQuantile`, `reqResUp`, `reqResDown`,
  `empiricalQuantile_mono`, `exists_le_empiricalQuantile`, `exists_empiricalQuantile_le`,
  `empiricalQuantile_eq_of_cdf_bounds`, `reqResDown_le_reqResUp`: aggregate forecast errors and
  empirical quantile reserve requirements via `TauCeti.Probability.empiricalMeasureOfFintype`.
- `daFlow`, `daCost`, `IsDaFeasible`, `IsDaOptimal`, `daFeasibleVecSet`,
  `daFeasibleVecSet_eq_halfspacePolyhedron`, `convex_daFeasibleVecSet`, `isClosed_daFeasibleVecSet`,
  `isCompact_daFeasibleVecSet`, `exists_isDaOptimal_of_nonempty`: DA polyhedral compactness and
  existence of optimal schedules.
- `rtPenalty`, `IsRtFeasible`, `IsRtOptimal`, `rtPenalty_nonneg`, `complete_recourse_nonempty`,
  `RtRow`, `rtMatrixH`, `rtMatrixD`, `rtMatrixE`, `rtVecH`, `rtSlackSelection`,
  `isRtFeasible_iff_compactMatrix`: RT recourse, complete recourse, and compact matrix equivalence.

## Source correspondence

From `main.tex` (`arXiv:2603.16752v3`):
- Section II-A: operating framework, empirical quantile reserve
  requirements, DA problem, and RT recourse.
- Section II-B: compact matrix form.

## Formalization Notes

Eq. (3a) (`main.tex:319`) writes
$(\mathbf{c}^{\mathrm{viol}})^\top(\mathbf{g}^++\mathbf{g}^-+\boldsymbol{\ell}^++
\boldsymbol{\ell}^-)$
even though $\mathbf{g}^\pm \in \mathbb{R}^{|\mathcal{G}|}$ and
$\boldsymbol{\ell}^\pm \in \mathbb{R}^{|\mathcal{L}|}$, whereas the compact second-stage form
(`main.tex:352`) and Eq. (10c) (`main.tex:473`) pair $\mathbf{c}^{\mathrm{viol}}$ componentwise
with $\mathbf{s} = (\mathbf{0}, \mathbf{g}^+, \mathbf{g}^-, \boldsymbol{\ell}^+,
\boldsymbol{\ell}^-)$. We model $\mathbf{c}^{\mathrm{viol}}$ via the four componentwise penalty
vectors `violPenaltyGenUp`, `violPenaltyGenDown`, `violPenaltyLineUp`, and
`violPenaltyLineDown` on `PowerGrid`.
-/

public section
noncomputable section
open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Matrix
namespace Papers.arxiv_2603_16752
/-! ### Core Structures and Coordinate Equivalences -/

/-- Power transmission grid and linear cost parameters for day-ahead and real-time scheduling. -/
@[ext]
structure PowerGrid (N L G : Type*) [Fintype N] [Fintype L] [Fintype G] where
  /-- PTDF matrix mapping nodal net injections to transmission line flows. -/
  ptdf : Matrix L N ℝ
  /-- Generator-to-bus incidence matrix mapping generator injections to network nodes. -/
  genBus : Matrix N G ℝ
  /-- Symmetric thermal transmission capacity limit on each line. -/
  lineMax : L → ℝ
  /-- Minimum active power output of each generator. -/
  genMin : G → ℝ
  /-- Maximum active power output of each generator. -/
  genMax : G → ℝ
  /-- Linear day-ahead energy production cost per generator. -/
  costEnergy : G → ℝ
  /-- Linear day-ahead upward reserve capacity cost per generator. -/
  costResUp : G → ℝ
  /-- Linear day-ahead downward reserve capacity cost per generator. -/
  costResDown : G → ℝ
  /-- Unit penalty cost vector applied to upward generation reserve violation slacks. -/
  violPenaltyGenUp : G → ℝ
  /-- Unit penalty cost vector applied to downward generation reserve violation slacks. -/
  violPenaltyGenDown : G → ℝ
  /-- Unit penalty cost vector applied to upward transmission line flow violation slacks. -/
  violPenaltyLineUp : L → ℝ
  /-- Unit penalty cost vector applied to downward transmission line flow violation slacks. -/
  violPenaltyLineDown : L → ℝ

/-- Net demand forecast consisting of a nodal point forecast, finite scenario realizations of
spatial forecast errors, and a system reliability target. -/
@[ext]
structure DemandForecast (N K : Type*) where
  /-- Nodal point forecast of net demand (load minus variable renewable generation). -/
  nominal : N → ℝ
  /-- Finite sample of spatial net demand forecast error vectors (actual minus forecast). -/
  scenarios : K → N → ℝ
  /-- Prescribed system-wide reliability level in $(0, 1)$. -/
  reliability : ℝ

/-- First-stage day-ahead energy and reserve schedule across generators. -/
@[ext]
structure DayAheadSchedule (G : Type*) where
  /-- Day-ahead scheduled active power output per generator. -/
  gen : G → ℝ
  /-- Day-ahead upward reserve capacity per generator. -/
  resUp : G → ℝ
  /-- Day-ahead downward reserve capacity per generator. -/
  resDown : G → ℝ

instance (G : Type*) : Zero (DayAheadSchedule G) := ⟨⟨0, 0, 0⟩⟩
instance (G : Type*) : Add (DayAheadSchedule G) :=
  ⟨fun x y ↦ ⟨x.gen + y.gen, x.resUp + y.resUp, x.resDown + y.resDown⟩⟩
instance (G : Type*) : Neg (DayAheadSchedule G) := ⟨fun x ↦ ⟨-x.gen, -x.resUp, -x.resDown⟩⟩
instance (G : Type*) : Sub (DayAheadSchedule G) :=
  ⟨fun x y ↦ ⟨x.gen - y.gen, x.resUp - y.resUp, x.resDown - y.resDown⟩⟩
instance (G : Type*) : AddCommGroup (DayAheadSchedule G) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc _ _ _ := by ext g <;> exact add_assoc _ _ _
  zero_add _ := by ext g <;> exact zero_add _
  add_zero _ := by ext g <;> exact add_zero _
  neg_add_cancel _ := by ext g <;> exact neg_add_cancel _
  add_comm _ _ := by ext g <;> exact add_comm _ _
  sub_eq_add_neg _ _ := by ext g <;> exact sub_eq_add_neg _ _
instance (G : Type*) : Module ℝ (DayAheadSchedule G) where
  smul c x := ⟨c • x.gen, c • x.resUp, c • x.resDown⟩
  one_smul _ := by ext g <;> exact one_smul ℝ _
  mul_smul a b _ := by ext g <;> exact mul_smul a b _
  smul_zero a := by ext g <;> exact smul_zero a
  smul_add a _ _ := by ext g <;> exact smul_add a _ _
  add_smul a b _ := by ext g <;> exact add_smul a b _
  zero_smul _ := by ext g <;> exact zero_smul ℝ _

/-- Linear equivalence identifying `DayAheadSchedule G` with coordinate vectors in
`G ⊕ G ⊕ G → ℝ`. -/
@[expose] def daScheduleEquiv (G : Type*) : DayAheadSchedule G ≃ₗ[ℝ] (G ⊕ G ⊕ G → ℝ) where
  toFun x := Sum.elim x.gen (Sum.elim x.resUp x.resDown)
  invFun v := ⟨v ∘ Sum.inl, v ∘ Sum.inr ∘ Sum.inl, v ∘ Sum.inr ∘ Sum.inr⟩
  left_inv _ := by ext <;> rfl
  right_inv v := by ext (g | g | g) <;> rfl
  map_add' _ _ := by ext (g | g | g) <;> rfl
  map_smul' _ _ := by ext (g | g | g) <;> rfl

@[simp] private lemma daScheduleEquiv_inl {G : Type*} (x : DayAheadSchedule G) (g : G) :
    daScheduleEquiv G x (Sum.inl g) = x.gen g := rfl
@[simp] private lemma daScheduleEquiv_inr_inl {G : Type*} (x : DayAheadSchedule G) (g : G) :
    daScheduleEquiv G x (Sum.inr (Sum.inl g)) = x.resUp g := rfl
@[simp] private lemma daScheduleEquiv_inr_inr {G : Type*} (x : DayAheadSchedule G) (g : G) :
    daScheduleEquiv G x (Sum.inr (Sum.inr g)) = x.resDown g := rfl
@[simp] private lemma daScheduleEquiv_symm_gen {G : Type*} (v : G ⊕ G ⊕ G → ℝ) (g : G) :
    ((daScheduleEquiv G).symm v).gen g = v (Sum.inl g) := rfl
@[simp] private lemma daScheduleEquiv_symm_resUp {G : Type*} (v : G ⊕ G ⊕ G → ℝ) (g : G) :
    ((daScheduleEquiv G).symm v).resUp g = v (Sum.inr (Sum.inl g)) := rfl
@[simp] private lemma daScheduleEquiv_symm_resDown {G : Type*} (v : G ⊕ G ⊕ G → ℝ) (g : G) :
    ((daScheduleEquiv G).symm v).resDown g = v (Sum.inr (Sum.inr g)) := rfl

/-- Second-stage real-time generator redispatch and constraint-violation slack variables. -/
@[ext]
structure RealTimeRecourse (L G : Type*) where
  /-- Real-time corrective active power redispatch per generator. -/
  recGen : G → ℝ
  /-- Upward generation reserve violation slack per generator. -/
  slackGenUp : G → ℝ
  /-- Downward generation reserve violation slack per generator. -/
  slackGenDown : G → ℝ
  /-- Upward transmission line flow violation slack per line. -/
  slackLineUp : L → ℝ
  /-- Downward transmission line flow violation slack per line. -/
  slackLineDown : L → ℝ

instance (L G : Type*) : Zero (RealTimeRecourse L G) := ⟨⟨0, 0, 0, 0, 0⟩⟩
instance (L G : Type*) : Add (RealTimeRecourse L G) := ⟨fun x y ↦ ⟨x.recGen + y.recGen,
  x.slackGenUp + y.slackGenUp, x.slackGenDown + y.slackGenDown,
  x.slackLineUp + y.slackLineUp, x.slackLineDown + y.slackLineDown⟩⟩
instance (L G : Type*) : Neg (RealTimeRecourse L G) :=
  ⟨fun x ↦ ⟨-x.recGen, -x.slackGenUp, -x.slackGenDown, -x.slackLineUp, -x.slackLineDown⟩⟩
instance (L G : Type*) : Sub (RealTimeRecourse L G) := ⟨fun x y ↦ ⟨x.recGen - y.recGen,
  x.slackGenUp - y.slackGenUp, x.slackGenDown - y.slackGenDown,
  x.slackLineUp - y.slackLineUp, x.slackLineDown - y.slackLineDown⟩⟩
instance (L G : Type*) : AddCommGroup (RealTimeRecourse L G) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc _ _ _ := by ext <;> exact add_assoc _ _ _
  zero_add _ := by ext <;> exact zero_add _
  add_zero _ := by ext <;> exact add_zero _
  neg_add_cancel _ := by ext <;> exact neg_add_cancel _
  add_comm _ _ := by ext <;> exact add_comm _ _
  sub_eq_add_neg _ _ := by ext <;> exact sub_eq_add_neg _ _
instance (L G : Type*) : Module ℝ (RealTimeRecourse L G) where
  smul c x :=
    ⟨c • x.recGen, c • x.slackGenUp, c • x.slackGenDown, c • x.slackLineUp, c • x.slackLineDown⟩
  one_smul _ := by ext <;> exact one_smul ℝ _
  mul_smul a b _ := by ext <;> exact mul_smul a b _
  smul_zero a := by ext <;> exact smul_zero a
  smul_add a _ _ := by ext <;> exact smul_add a _ _
  add_smul a b _ := by ext <;> exact add_smul a b _
  zero_smul _ := by ext <;> exact zero_smul ℝ _

/-- Linear equivalence identifying `RealTimeRecourse L G` with coordinate vectors in
`(G ⊕ G ⊕ G) ⊕ (L ⊕ L) → ℝ`. -/
@[expose] def rtRecourseEquiv (L G : Type*) :
    RealTimeRecourse L G ≃ₗ[ℝ] ((G ⊕ G ⊕ G) ⊕ (L ⊕ L) → ℝ) where
  toFun y :=
    Sum.elim (Sum.elim y.recGen (Sum.elim y.slackGenUp y.slackGenDown))
      (Sum.elim y.slackLineUp y.slackLineDown)
  invFun v :=
    ⟨v ∘ Sum.inl ∘ Sum.inl, v ∘ Sum.inl ∘ Sum.inr ∘ Sum.inl,
      v ∘ Sum.inl ∘ Sum.inr ∘ Sum.inr, v ∘ Sum.inr ∘ Sum.inl, v ∘ Sum.inr ∘ Sum.inr⟩
  left_inv _ := by ext <;> rfl
  right_inv v := by ext ((g | g | g) | (l | l)) <;> rfl
  map_add' _ _ := by ext ((g | g | g) | (l | l)) <;> rfl
  map_smul' _ _ := by ext ((g | g | g) | (l | l)) <;> rfl

@[simp] private lemma rtRecourseEquiv_inl_inr_inl {L G : Type*}
    (y : RealTimeRecourse L G) (g : G) :
    rtRecourseEquiv L G y (Sum.inl (Sum.inr (Sum.inl g))) = y.slackGenUp g := rfl
@[simp] private lemma rtRecourseEquiv_inl_inr_inr {L G : Type*}
    (y : RealTimeRecourse L G) (g : G) :
    rtRecourseEquiv L G y (Sum.inl (Sum.inr (Sum.inr g))) = y.slackGenDown g := rfl
@[simp] private lemma rtRecourseEquiv_inr_inl {L G : Type*} (y : RealTimeRecourse L G) (l : L) :
    rtRecourseEquiv L G y (Sum.inr (Sum.inl l)) = y.slackLineUp l := rfl
@[simp] private lemma rtRecourseEquiv_inr_inr {L G : Type*} (y : RealTimeRecourse L G) (l : L) :
    rtRecourseEquiv L G y (Sum.inr (Sum.inr l)) = y.slackLineDown l := rfl

/-! ### Empirical Quantiles and System-Wide Reserve Requirements -/

/-- System-wide aggregate net demand forecast error $\mathbf{1}^\top \boldsymbol{\xi}$. -/
@[expose] def aggError {N : Type*} [Fintype N] (ξ : N → ℝ) : ℝ := ∑ n, ξ n
lemma aggError_def {N : Type*} [Fintype N] (ξ : N → ℝ) : aggError ξ = ∑ n, ξ n := rfl
@[simp, grind =]
lemma aggError_apply {N : Type*} [Fintype N] (ξ : N → ℝ) : aggError ξ = ∑ n, ξ n := rfl

/-- Scenario-specific aggregate net demand forecast error
$\hat{\xi}^{\mathrm{agg}}_k = \mathbf{1}^\top \hat{\boldsymbol{\xi}}_k$. -/
@[expose] def scenarioAggError {N K : Type*} [Fintype N] (fc : DemandForecast N K) (k : K) : ℝ :=
  aggError (fc.scenarios k)
lemma scenarioAggError_def {N K : Type*} [Fintype N] (fc : DemandForecast N K) (k : K) :
    scenarioAggError fc k = aggError (fc.scenarios k) := rfl
@[simp, grind =]
lemma scenarioAggError_apply {N K : Type*} [Fintype N] (fc : DemandForecast N K) (k : K) :
    scenarioAggError fc k = ∑ n, fc.scenarios k n := rfl

/-- Empirical quantile $q_u(\{x_k\}_{k \in K})$ of a nonempty finite real sample via
`TauCeti.Probability.empiricalMeasureOfFintype`. -/
@[expose] def empiricalQuantile {K : Type*} [Fintype K] [Nonempty K] (sample : K → ℝ) (u : ℝ) : ℝ :=
  (TauCeti.Probability.empiricalMeasureOfFintype sample : Measure ℝ).quantile u
lemma empiricalQuantile_def {K : Type*} [Fintype K] [Nonempty K] (sample : K → ℝ) (u : ℝ) :
    empiricalQuantile sample u =
      (TauCeti.Probability.empiricalMeasureOfFintype sample : Measure ℝ).quantile u := rfl
@[simp, grind =]
lemma empiricalQuantile_apply {K : Type*} [Fintype K] [Nonempty K] (sample : K → ℝ) (u : ℝ) :
    empiricalQuantile sample u =
      (TauCeti.Probability.empiricalMeasureOfFintype sample : Measure ℝ).quantile u := rfl

/-- System-wide upward reserve requirement $\hat{\rho}^+ = q_{(1 + \alpha)/2}$. -/
@[expose] def reqResUp {N K : Type*} [Fintype N] [Fintype K] [Nonempty K]
    (fc : DemandForecast N K) : ℝ :=
  empiricalQuantile (scenarioAggError fc) ((1 + fc.reliability) / 2)
lemma reqResUp_def {N K : Type*} [Fintype N] [Fintype K] [Nonempty K]
    (fc : DemandForecast N K) :
    reqResUp fc = empiricalQuantile (scenarioAggError fc) ((1 + fc.reliability) / 2) := rfl
@[simp, grind =]
lemma reqResUp_apply {N K : Type*} [Fintype N] [Fintype K] [Nonempty K]
    (fc : DemandForecast N K) :
    reqResUp fc = empiricalQuantile (scenarioAggError fc) ((1 + fc.reliability) / 2) := rfl

/-- System-wide downward reserve requirement $\hat{\rho}^- = q_{(1 - \alpha)/2}$. -/
@[expose] def reqResDown {N K : Type*} [Fintype N] [Fintype K] [Nonempty K]
    (fc : DemandForecast N K) : ℝ :=
  empiricalQuantile (scenarioAggError fc) ((1 - fc.reliability) / 2)
lemma reqResDown_def {N K : Type*} [Fintype N] [Fintype K] [Nonempty K]
    (fc : DemandForecast N K) :
    reqResDown fc = empiricalQuantile (scenarioAggError fc) ((1 - fc.reliability) / 2) := rfl
@[simp, grind =]
lemma reqResDown_apply {N K : Type*} [Fintype N] [Fintype K] [Nonempty K]
    (fc : DemandForecast N K) :
    reqResDown fc = empiricalQuantile (scenarioAggError fc) ((1 - fc.reliability) / 2) := rfl

/-- Monotonicity of `empiricalQuantile` on interior probability levels in $(0, 1)$. -/
theorem empiricalQuantile_mono {K : Type*} [Fintype K] [Nonempty K] (sample : K → ℝ)
    {u₁ u₂ : ℝ} (hu₁ : 0 < u₁) (hu₁₂ : u₁ ≤ u₂) (hu₂ : u₂ < 1) :
    empiricalQuantile sample u₁ ≤ empiricalQuantile sample u₂ :=
  (TauCeti.Probability.empiricalMeasureOfFintype sample : Measure ℝ).monotoneOn_quantile
    ⟨hu₁, hu₁₂.trans_lt hu₂⟩ ⟨hu₁.trans_le hu₁₂, hu₂⟩ hu₁₂

/-- For any interior level $u \in (0, 1)$, at least one sample point lies at or below the
$u$-th empirical quantile. -/
theorem exists_le_empiricalQuantile {K : Type*} [Fintype K] [Nonempty K] (sample : K → ℝ)
    {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    ∃ k : K, sample k ≤ empiricalQuantile sample u := by
  by_contra h
  push Not at h
  set μ : Measure ℝ := (TauCeti.Probability.empiricalMeasureOfFintype sample : Measure ℝ)
  have hle : u ≤ empiricalCdfOfFintype sample (μ.quantile u) := by
    rw [empiricalCdfOfFintype_def]; exact Measure.le_cdf_quantile μ hu1
  have hcdf0 : empiricalCdfOfFintype sample (μ.quantile u) = 0 := by
    rw [empiricalCdfOfFintype_apply]
    have hsum : ∑ k : K, (Set.Iic (μ.quantile u)).indicator (1 : ℝ → ℝ) (sample k) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ Set.indicator_of_notMem (not_le_of_gt (h k)) _
    rw [hsum, mul_zero]
  linarith

/-- For any interior level $u \in (0, 1)$, at least one sample point lies at or above the
$u$-th empirical quantile. -/
theorem exists_empiricalQuantile_le {K : Type*} [Fintype K] [Nonempty K] (sample : K → ℝ)
    {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    ∃ k : K, empiricalQuantile sample u ≤ sample k := by
  by_contra h
  push Not at h
  set μ : Measure ℝ := (TauCeti.Probability.empiricalMeasureOfFintype sample : Measure ℝ)
  obtain ⟨k₀, _, hk₀⟩ := Finset.exists_max_image Finset.univ sample Finset.univ_nonempty
  have hlt_cdf : cdf μ (sample k₀) < u := (Measure.lt_quantile_iff μ hu0 hu1).1 (h k₀)
  have hcdf1 : cdf μ (sample k₀) = 1 := by
    rw [← empiricalCdfOfFintype_def, empiricalCdfOfFintype_apply]
    have hsum : ∑ k : K, (Set.Iic (sample k₀)).indicator (1 : ℝ → ℝ) (sample k) =
        (Fintype.card K : ℝ) := by
      have hind : ∀ k : K, (Set.Iic (sample k₀)).indicator (1 : ℝ → ℝ) (sample k) = 1 :=
        fun k ↦ Set.indicator_of_mem (hk₀ k (Finset.mem_univ k)) _
      simp [hind]
    rw [hsum, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  linarith

/-- Characterization of the $u$-th empirical quantile by strict left-tail bounds and right-tail
attainment on `empiricalCdfOfFintype`. -/
theorem empiricalQuantile_eq_of_cdf_bounds {K : Type*} [Fintype K] [Nonempty K]
    (sample : K → ℝ) {u q : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (hlt : ∀ y < q, empiricalCdfOfFintype sample y < u)
    (hle : u ≤ empiricalCdfOfFintype sample q) :
    empiricalQuantile sample u = q := by
  set μ : Measure ℝ := (TauCeti.Probability.empiricalMeasureOfFintype sample : Measure ℝ)
  refine le_antisymm ?_ ?_
  · rw [empiricalQuantile_apply, Measure.quantile_le_iff μ hu0 hu1, ← empiricalCdfOfFintype_def]
    exact hle
  · refine not_lt.1 fun hq ↦ ?_
    have h1 : empiricalCdfOfFintype sample (μ.quantile u) < u := hlt _ hq
    have h2 : u ≤ empiricalCdfOfFintype sample (μ.quantile u) := by
      rw [empiricalCdfOfFintype_def]; exact Measure.le_cdf_quantile μ hu1
    exact h1.not_ge h2

/-- For any reliability target $\alpha \in (0, 1)$, the downward reserve requirement quantile
$\hat{\rho}^-$ never exceeds the upward reserve requirement quantile $\hat{\rho}^+$. -/
theorem reqResDown_le_reqResUp {N K : Type*} [Fintype N] [Fintype K] [Nonempty K]
    (fc : DemandForecast N K) (h0 : 0 < fc.reliability) (h1 : fc.reliability < 1) :
    reqResDown fc ≤ reqResUp fc :=
  empiricalQuantile_mono (scenarioAggError fc) (by linarith) (by linarith) (by linarith)

/-! ### Day-Ahead Scheduling Problem and Polyhedral Compactness -/

/-- Day-ahead scheduled power flow $\dot{\mathbf{f}}^e = \mathbf{M}(\mathbf{A}\mathbf{p} -
\hat{\mathbf{d}})$ across transmission lines. -/
@[expose] def daFlow {N L G K : Type*} [Fintype N] [Fintype L] [Fintype G]
    (grid : PowerGrid N L G) (fc : DemandForecast N K) (x : DayAheadSchedule G) : L → ℝ :=
  grid.ptdf *ᵥ (grid.genBus *ᵥ x.gen - fc.nominal)
lemma daFlow_def {N L G K : Type*} [Fintype N] [Fintype L] [Fintype G]
    (grid : PowerGrid N L G) (fc : DemandForecast N K) (x : DayAheadSchedule G) :
    daFlow grid fc x = grid.ptdf *ᵥ (grid.genBus *ᵥ x.gen - fc.nominal) := rfl
@[simp, grind =]
lemma daFlow_apply {N L G K : Type*} [Fintype N] [Fintype L] [Fintype G]
    (grid : PowerGrid N L G) (fc : DemandForecast N K) (x : DayAheadSchedule G) (l : L) :
    daFlow grid fc x l = (grid.ptdf *ᵥ (grid.genBus *ᵥ x.gen - fc.nominal)) l := rfl

/-- Day-ahead linear objective cost $(\mathbf{c}^{\mathrm{e}})^\top \mathbf{p} +
(\mathbf{c}^+)^\top \mathbf{r}^+ + (\mathbf{c}^-)^\top \mathbf{r}^-$. -/
@[expose] def daCost {N L G : Type*} [Fintype N] [Fintype L] [Fintype G]
    (grid : PowerGrid N L G) (x : DayAheadSchedule G) : ℝ :=
  dotProduct grid.costEnergy x.gen + dotProduct grid.costResUp x.resUp +
    dotProduct grid.costResDown x.resDown
lemma daCost_def {N L G : Type*} [Fintype N] [Fintype L] [Fintype G]
    (grid : PowerGrid N L G) (x : DayAheadSchedule G) :
    daCost grid x = dotProduct grid.costEnergy x.gen + dotProduct grid.costResUp x.resUp +
      dotProduct grid.costResDown x.resDown := rfl
@[simp, grind =]
lemma daCost_apply {N L G : Type*} [Fintype N] [Fintype L] [Fintype G]
    (grid : PowerGrid N L G) (x : DayAheadSchedule G) :
    daCost grid x = (∑ g, grid.costEnergy g * x.gen g) + (∑ g, grid.costResUp g * x.resUp g) +
      (∑ g, grid.costResDown g * x.resDown g) := rfl

/-- Feasibility predicate for the day-ahead scheduling problem. -/
structure IsDaFeasible {N L G K : Type*} [Fintype N] [Fintype L] [Fintype G]
    [Fintype K] [Nonempty K]
    (grid : PowerGrid N L G) (fc : DemandForecast N K) (x : DayAheadSchedule G) : Prop where
  /-- Active power balance $\mathbf{1}^\top \mathbf{p} = \mathbf{1}^\top \hat{\mathbf{d}}$. -/
  powerBalance : (∑ g, x.gen g) = ∑ n, fc.nominal n
  /-- Upward reserve requirement $\mathbf{1}^\top \mathbf{r}^+ \ge \hat{\rho}^+$. -/
  resUpReq : reqResUp fc ≤ ∑ g, x.resUp g
  /-- Downward reserve requirement $\mathbf{1}^\top \mathbf{r}^- \ge -\hat{\rho}^-$. -/
  resDownReq : -reqResDown fc ≤ ∑ g, x.resDown g
  /-- Positive line flow limits $\dot{f}^e_\ell \le f^{\max}_\ell$. -/
  lineFlowUpper : ∀ l, daFlow grid fc x l ≤ grid.lineMax l
  /-- Negative line flow limits $-\dot{f}^e_\ell \le f^{\max}_\ell$. -/
  lineFlowLower : ∀ l, -daFlow grid fc x l ≤ grid.lineMax l
  /-- Generator upper capacity limits $\mathbf{p} + \mathbf{r}^+ \le \mathbf{p}^{\max}$. -/
  genUpper : ∀ g, x.gen g + x.resUp g ≤ grid.genMax g
  /-- Generator lower capacity limits $\mathbf{p} - \mathbf{r}^- \ge \mathbf{p}^{\min}$. -/
  genLower : ∀ g, grid.genMin g ≤ x.gen g - x.resDown g
  /-- Nonnegativity of scheduled generation $\mathbf{p} \ge \mathbf{0}$. -/
  genNonneg : ∀ g, 0 ≤ x.gen g
  /-- Nonnegativity of upward reserves $\mathbf{r}^+ \ge \mathbf{0}$. -/
  resUpNonneg : ∀ g, 0 ≤ x.resUp g
  /-- Nonnegativity of downward reserves $\mathbf{r}^- \ge \mathbf{0}$. -/
  resDownNonneg : ∀ g, 0 ≤ x.resDown g

@[grind =]
lemma isDaFeasible_iff {N L G K : Type*} [Fintype N] [Fintype L] [Fintype G]
    [Fintype K] [Nonempty K]
    (grid : PowerGrid N L G) (fc : DemandForecast N K) (x : DayAheadSchedule G) :
    IsDaFeasible grid fc x ↔
      (∑ g, x.gen g) = ∑ n, fc.nominal n ∧ reqResUp fc ≤ ∑ g, x.resUp g ∧
      -reqResDown fc ≤ ∑ g, x.resDown g ∧ (∀ l, daFlow grid fc x l ≤ grid.lineMax l) ∧
      (∀ l, -daFlow grid fc x l ≤ grid.lineMax l) ∧ (∀ g, x.gen g + x.resUp g ≤ grid.genMax g) ∧
      (∀ g, grid.genMin g ≤ x.gen g - x.resDown g) ∧ (∀ g, 0 ≤ x.gen g) ∧
      (∀ g, 0 ≤ x.resUp g) ∧ (∀ g, 0 ≤ x.resDown g) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9, h.10⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ ↦
      ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩⟩

/-- Optimality predicate for a day-ahead schedule `x`. -/
@[expose] def IsDaOptimal {N L G K : Type*} [Fintype N] [Fintype L] [Fintype G]
    [Fintype K] [Nonempty K]
    (grid : PowerGrid N L G) (fc : DemandForecast N K) (x : DayAheadSchedule G) : Prop :=
  IsDaFeasible grid fc x ∧ ∀ x', IsDaFeasible grid fc x' → daCost grid x ≤ daCost grid x'
lemma isDaOptimal_def {N L G K : Type*} [Fintype N] [Fintype L] [Fintype G]
    [Fintype K] [Nonempty K]
    (grid : PowerGrid N L G) (fc : DemandForecast N K) (x : DayAheadSchedule G) :
    IsDaOptimal grid fc x =
      (IsDaFeasible grid fc x ∧ ∀ x', IsDaFeasible grid fc x' → daCost grid x ≤ daCost grid x') :=
  rfl
@[grind =]
lemma isDaOptimal_iff {N L G K : Type*} [Fintype N] [Fintype L] [Fintype G]
    [Fintype K] [Nonempty K]
    (grid : PowerGrid N L G) (fc : DemandForecast N K) (x : DayAheadSchedule G) :
    IsDaOptimal grid fc x ↔
      IsDaFeasible grid fc x ∧ ∀ x', IsDaFeasible grid fc x' → daCost grid x ≤ daCost grid x' :=
  by rfl

/-- The set of feasible day-ahead schedules embedded in `G ⊕ G ⊕ G → ℝ` via `daScheduleEquiv`. -/
@[expose] def daFeasibleVecSet {N L G K : Type*} [Fintype N] [Fintype L] [Fintype G]
    [Fintype K] [Nonempty K]
    (grid : PowerGrid N L G) (fc : DemandForecast N K) : Set (G ⊕ G ⊕ G → ℝ) :=
  {v | IsDaFeasible grid fc ((daScheduleEquiv G).symm v)}
lemma daFeasibleVecSet_def {N L G K : Type*} [Fintype N] [Fintype L] [Fintype G]
    [Fintype K] [Nonempty K]
    (grid : PowerGrid N L G) (fc : DemandForecast N K) :
    daFeasibleVecSet grid fc = {v | IsDaFeasible grid fc ((daScheduleEquiv G).symm v)} := rfl
@[simp, grind =]
lemma mem_daFeasibleVecSet_iff {N L G K : Type*} [Fintype N] [Fintype L] [Fintype G]
    [Fintype K] [Nonempty K]
    {grid : PowerGrid N L G} {fc : DemandForecast N K} {v : G ⊕ G ⊕ G → ℝ} :
    v ∈ daFeasibleVecSet grid fc ↔ IsDaFeasible grid fc ((daScheduleEquiv G).symm v) := Iff.rfl

private abbrev DaRow (L G : Type*) : Type _ :=
  Bool ⊕ Bool ⊕ (Bool × L) ⊕ (Bool × G) ⊕ (Bool × G) ⊕ G

private def daRawMatrix {N L G : Type*} [Fintype N] [Fintype L] [Fintype G]
    (grid : PowerGrid N L G) : Matrix (DaRow L G) (G ⊕ G ⊕ G) ℝ := by
  classical
  let ma : Matrix L G ℝ := grid.ptdf * grid.genBus
  exact Matrix.of fun r c ↦ match r with
    | Sum.inl b => match c with | Sum.inl _ => if b then 1 else -1 | Sum.inr _ => 0
    | Sum.inr (Sum.inl b) => match c with
      | Sum.inr (Sum.inl _) => if b then -1 else 0
      | Sum.inr (Sum.inr _) => if b then 0 else -1 | Sum.inl _ => 0
    | Sum.inr (Sum.inr (Sum.inl (b, l))) => match c with
      | Sum.inl g => if b then ma l g else -ma l g | Sum.inr _ => 0
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (true, g)))) => match c with
      | Sum.inl g' => if g = g' then 1 else 0
      | Sum.inr (Sum.inl g') => if g = g' then 1 else 0 | Sum.inr (Sum.inr _) => 0
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (false, g)))) => match c with
      | Sum.inl g' => if g = g' then -1 else 0
      | Sum.inr (Sum.inl _) => 0 | Sum.inr (Sum.inr g') => if g = g' then 1 else 0
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (true, g))))) => match c with
      | Sum.inl g' => if g = g' then -1 else 0 | Sum.inr _ => 0
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (false, g))))) => match c with
      | Sum.inr (Sum.inl g') => if g = g' then -1 else 0 | _ => 0
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr g)))) => match c with
      | Sum.inr (Sum.inr g') => if g = g' then -1 else 0 | _ => 0

private def daRawRhs {N L G K : Type*} [Fintype N] [Fintype L] [Fintype G]
    [Fintype K] [Nonempty K]
    (grid : PowerGrid N L G) (fc : DemandForecast N K) : DaRow L G → ℝ :=
  let md : L → ℝ := grid.ptdf *ᵥ fc.nominal
  fun r ↦ match r with
    | Sum.inl true => ∑ n, fc.nominal n
    | Sum.inl false => -∑ n, fc.nominal n
    | Sum.inr (Sum.inl true) => -reqResUp fc
    | Sum.inr (Sum.inl false) => reqResDown fc
    | Sum.inr (Sum.inr (Sum.inl (true, l))) => grid.lineMax l + md l
    | Sum.inr (Sum.inr (Sum.inl (false, l))) => grid.lineMax l - md l
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (true, g)))) => grid.genMax g
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (false, g)))) => -grid.genMin g
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr _))) => 0

private lemma mulVec_daRawMatrix_apply {N L G : Type*} [Fintype N] [Fintype L] [Fintype G]
    (grid : PowerGrid N L G) (v : G ⊕ G ⊕ G → ℝ) (r : DaRow L G) :
    (daRawMatrix grid *ᵥ v) r = match r with
      | Sum.inl true => ∑ g, v (Sum.inl g)
      | Sum.inl false => -∑ g, v (Sum.inl g)
      | Sum.inr (Sum.inl true) => -∑ g, v (Sum.inr (Sum.inl g))
      | Sum.inr (Sum.inl false) => -∑ g, v (Sum.inr (Sum.inr g))
      | Sum.inr (Sum.inr (Sum.inl (true, l))) =>
          ((grid.ptdf * grid.genBus) *ᵥ (fun g ↦ v (Sum.inl g))) l
      | Sum.inr (Sum.inr (Sum.inl (false, l))) =>
          -((grid.ptdf * grid.genBus) *ᵥ (fun g ↦ v (Sum.inl g))) l
      | Sum.inr (Sum.inr (Sum.inr (Sum.inl (true, g)))) => v (Sum.inl g) + v (Sum.inr (Sum.inl g))
      | Sum.inr (Sum.inr (Sum.inr (Sum.inl (false, g)))) =>
          -v (Sum.inl g) + v (Sum.inr (Sum.inr g))
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (true, g))))) => -v (Sum.inl g)
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (false, g))))) => -v (Sum.inr (Sum.inl g))
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr g)))) => -v (Sum.inr (Sum.inr g)) := by
  classical
  rcases r with (false | true) | (false | true) | ⟨false | true, l⟩ |
      ⟨false | true, g⟩ | ⟨false | true, g⟩ | g <;>
    simp [daRawMatrix, Matrix.mulVec, dotProduct, Finset.sum_neg_distrib]

private lemma mulVec_daRawMatrix_le_iff {N L G K : Type*} [Fintype N] [Fintype L] [Fintype G]
    [Fintype K] [Nonempty K]
    (grid : PowerGrid N L G) (fc : DemandForecast N K) (v : G ⊕ G ⊕ G → ℝ) :
    daRawMatrix grid *ᵥ v ≤ daRawRhs grid fc ↔
      IsDaFeasible grid fc ((daScheduleEquiv G).symm v) := by
  have hflow (l : L) :
      ((grid.ptdf * grid.genBus) *ᵥ (fun g ↦ v (Sum.inl g))) l =
        daFlow grid fc ((daScheduleEquiv G).symm v) l + (grid.ptdf *ᵥ fc.nominal) l := by
    rw [daFlow_apply, Matrix.mulVec_sub, Pi.sub_apply, sub_add_cancel, Matrix.mulVec_mulVec]; rfl
  rw [Pi.le_def, isDaFeasible_iff]
  simp only [mulVec_daRawMatrix_apply, daScheduleEquiv_symm_gen, daScheduleEquiv_symm_resUp,
    daScheduleEquiv_symm_resDown]
  constructor
  · intro h
    dsimp [daRawRhs, reqResUp, reqResDown, empiricalQuantile] at h ⊢
    refine ⟨?_, ?_, ?_, fun l ↦ ?_, fun l ↦ ?_,
      fun g ↦ h (Sum.inr (Sum.inr (Sum.inr (Sum.inl (true, g))))),
      fun g ↦ ?_, fun g ↦ ?_, fun g ↦ ?_, fun g ↦ ?_⟩
    · linarith [h (Sum.inl true), h (Sum.inl false)]
    · linarith [h (Sum.inr (Sum.inl true))]
    · linarith [h (Sum.inr (Sum.inl false))]
    · have hl := h (Sum.inr (Sum.inr (Sum.inl (true, l)))); dsimp only at hl
      rw [hflow l, daFlow_apply] at hl; linarith
    · have hl := h (Sum.inr (Sum.inr (Sum.inl (false, l)))); dsimp only at hl
      rw [hflow l, daFlow_apply] at hl; linarith
    · linarith [h (Sum.inr (Sum.inr (Sum.inr (Sum.inl (false, g)))))]
    · linarith [h (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (true, g))))))]
    · linarith [h (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (false, g))))))]
    · linarith [h (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr g)))))]
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ r
    rcases r with (false | true) | (false | true) | ⟨false | true, l⟩ |
        ⟨false | true, g⟩ | ⟨false | true, g⟩ | g <;>
      dsimp [daRawRhs, reqResUp, reqResDown, empiricalQuantile] at * <;>
      first | exact h6 g | linarith | linarith [hflow l, h4 l] | linarith [hflow l, h5 l] |
        linarith [h7 g] | linarith [h8 g] | linarith [h9 g] | linarith [h10 g]

/-- The day-ahead feasible set `daFeasibleVecSet grid fc` is a finite-dimensional matrix
half-space polyhedron `A.halfspacePolyhedron b`. -/
theorem daFeasibleVecSet_eq_halfspacePolyhedron {N L G K : Type*}
    [Fintype N] [Fintype L] [Fintype G] [Fintype K] [Nonempty K]
    (grid : PowerGrid N L G) (fc : DemandForecast N K) :
    ∃ (k : ℕ) (A : Matrix (Fin k) (G ⊕ G ⊕ G) ℝ) (b : Fin k → ℝ),
      daFeasibleVecSet grid fc = A.halfspacePolyhedron b := by
  classical
  let e := Fintype.equivFin (DaRow L G)
  refine ⟨Fintype.card (DaRow L G), Matrix.of (fun i j ↦ daRawMatrix grid (e.symm i) j),
    fun i ↦ daRawRhs grid fc (e.symm i), ?_⟩
  ext v
  rw [mem_daFeasibleVecSet_iff, ← mulVec_daRawMatrix_le_iff grid fc v,
    Matrix.mem_halfspacePolyhedron_iff, Pi.le_def, Pi.le_def]
  exact e.forall_congr_left

/-- The day-ahead feasible set `daFeasibleVecSet grid fc` is convex. -/
theorem convex_daFeasibleVecSet {N L G K : Type*}
    [Fintype N] [Fintype L] [Fintype G] [Fintype K] [Nonempty K]
    (grid : PowerGrid N L G) (fc : DemandForecast N K) :
    Convex ℝ (daFeasibleVecSet grid fc) := by
  obtain ⟨k, A, b, h⟩ := daFeasibleVecSet_eq_halfspacePolyhedron grid fc
  exact h ▸ A.convex_halfspacePolyhedron b

/-- The day-ahead feasible set `daFeasibleVecSet grid fc` is closed in `G ⊕ G ⊕ G → ℝ`. -/
theorem isClosed_daFeasibleVecSet {N L G K : Type*}
    [Fintype N] [Fintype L] [Fintype G] [Fintype K] [Nonempty K]
    (grid : PowerGrid N L G) (fc : DemandForecast N K) :
    IsClosed (daFeasibleVecSet grid fc) := by
  obtain ⟨k, A, b, h⟩ := daFeasibleVecSet_eq_halfspacePolyhedron grid fc
  exact h ▸ A.isClosed_halfspacePolyhedron b

/-- The day-ahead feasible set `daFeasibleVecSet grid fc` is compact in `G ⊕ G ⊕ G → ℝ`. -/
theorem isCompact_daFeasibleVecSet {N L G K : Type*}
    [Fintype N] [Fintype L] [Fintype G] [Fintype K] [Nonempty K]
    (grid : PowerGrid N L G) (fc : DemandForecast N K) :
    IsCompact (daFeasibleVecSet grid fc) := by
  let u : G ⊕ G ⊕ G → ℝ := fun s ↦ match s with
    | Sum.inl g => max (grid.genMax g) 0
    | Sum.inr (Sum.inl g) => max (grid.genMax g) 0
    | Sum.inr (Sum.inr g) => max (grid.genMax g - grid.genMin g) 0
  have hsub : daFeasibleVecSet grid fc ⊆ Set.pi Set.univ (fun s ↦ Set.Icc 0 (u s)) := by
    intro v hv; rw [mem_daFeasibleVecSet_iff] at hv; intro s _
    rcases s with g | g | g
    · have h1 := hv.genNonneg g; have h2 := hv.resUpNonneg g; have h3 := hv.genUpper g
      simp only [daScheduleEquiv_symm_gen, daScheduleEquiv_symm_resUp] at h1 h2 h3
      exact ⟨h1, le_trans (by linarith) (le_max_left _ _)⟩
    · have h1 := hv.genNonneg g; have h2 := hv.resUpNonneg g; have h3 := hv.genUpper g
      simp only [daScheduleEquiv_symm_gen, daScheduleEquiv_symm_resUp] at h1 h2 h3
      exact ⟨h2, le_trans (by linarith) (le_max_left _ _)⟩
    · have h1 := hv.resDownNonneg g; have h2 := hv.resUpNonneg g
      have h3 := hv.genUpper g; have h4 := hv.genLower g
      simp only [daScheduleEquiv_symm_gen, daScheduleEquiv_symm_resUp,
        daScheduleEquiv_symm_resDown] at h1 h2 h3 h4
      exact ⟨h1, le_trans (by linarith) (le_max_left _ _)⟩
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset
    (isClosed_daFeasibleVecSet grid fc) hsub

/-- Whenever the day-ahead feasible set is nonempty, there exists an optimal day-ahead
schedule. -/
theorem exists_isDaOptimal_of_nonempty {N L G K : Type*}
    [Fintype N] [Fintype L] [Fintype G] [Fintype K] [Nonempty K]
    (grid : PowerGrid N L G) (fc : DemandForecast N K)
    (hne : (daFeasibleVecSet grid fc).Nonempty) :
    ∃ x : DayAheadSchedule G, IsDaOptimal grid fc x := by
  let obj : (G ⊕ G ⊕ G → ℝ) → ℝ := fun v ↦
    (∑ g, grid.costEnergy g * v (Sum.inl g)) +
      (∑ g, grid.costResUp g * v (Sum.inr (Sum.inl g))) +
      (∑ g, grid.costResDown g * v (Sum.inr (Sum.inr g)))
  have hcont : Continuous obj := by fun_prop
  obtain ⟨v, hv_mem, hv_min⟩ :=
    (isCompact_daFeasibleVecSet grid fc).exists_isMinOn hne hcont.continuousOn
  refine ⟨(daScheduleEquiv G).symm v, hv_mem, fun x' hx' ↦ ?_⟩
  have hle : obj v ≤ obj (daScheduleEquiv G x') :=
    hv_min (by simpa [mem_daFeasibleVecSet_iff] using hx')
  simpa [obj, daCost_apply] using hle

/-! ### Real-Time Recourse Problem and Compact Matrix Form -/

/-- Total real-time slack violation penalty. -/
@[expose] def rtPenalty {N L G : Type*} [Fintype N] [Fintype L] [Fintype G]
    (grid : PowerGrid N L G) (y : RealTimeRecourse L G) : ℝ :=
  (∑ g, grid.violPenaltyGenUp g * y.slackGenUp g) +
    (∑ g, grid.violPenaltyGenDown g * y.slackGenDown g) +
    (∑ l, grid.violPenaltyLineUp l * y.slackLineUp l) +
    (∑ l, grid.violPenaltyLineDown l * y.slackLineDown l)
lemma rtPenalty_def {N L G : Type*} [Fintype N] [Fintype L] [Fintype G]
    (grid : PowerGrid N L G) (y : RealTimeRecourse L G) :
    rtPenalty grid y =
      (∑ g, grid.violPenaltyGenUp g * y.slackGenUp g) +
        (∑ g, grid.violPenaltyGenDown g * y.slackGenDown g) +
        (∑ l, grid.violPenaltyLineUp l * y.slackLineUp l) +
        (∑ l, grid.violPenaltyLineDown l * y.slackLineDown l) := rfl
@[simp, grind =]
lemma rtPenalty_apply {N L G : Type*} [Fintype N] [Fintype L] [Fintype G]
    (grid : PowerGrid N L G) (y : RealTimeRecourse L G) :
    rtPenalty grid y =
      (∑ g, grid.violPenaltyGenUp g * y.slackGenUp g) +
        (∑ g, grid.violPenaltyGenDown g * y.slackGenDown g) +
        (∑ l, grid.violPenaltyLineUp l * y.slackLineUp l) +
        (∑ l, grid.violPenaltyLineDown l * y.slackLineDown l) := rfl

/-- Feasibility predicate for the second-stage real-time recourse problem given day-ahead schedule
`x` and realized net demand forecast error `ξ`. -/
structure IsRtFeasible {N L G K : Type*} [Fintype N] [Fintype L] [Fintype G]
    (grid : PowerGrid N L G) (fc : DemandForecast N K)
    (x : DayAheadSchedule G) (ξ : N → ℝ) (y : RealTimeRecourse L G) : Prop where
  /-- Real-time active power balance $\mathbf{1}^\top \mathbf{p}^{\mathrm{rec}} =
  \mathbf{1}^\top \boldsymbol{\xi}_0$. -/
  powerBalance : (∑ g, y.recGen g) = aggError ξ
  /-- Positive real-time transmission line flow constraint with slack $\boldsymbol{\ell}^+$. -/
  lineFlowUpper : ∀ l, (grid.ptdf *ᵥ (grid.genBus *ᵥ y.recGen - ξ)) l ≤
    grid.lineMax l - daFlow grid fc x l + y.slackLineUp l
  /-- Negative real-time transmission line flow constraint with slack $\boldsymbol{\ell}^-$. -/
  lineFlowLower : ∀ l, -(grid.ptdf *ᵥ (grid.genBus *ᵥ y.recGen - ξ)) l ≤
    grid.lineMax l + daFlow grid fc x l + y.slackLineDown l
  /-- Upward reserve deployment capacity $p^{\mathrm{rec}}_g \le \dot{r}^+_g + g^+_g$. -/
  genUpper : ∀ g, y.recGen g ≤ x.resUp g + y.slackGenUp g
  /-- Downward reserve deployment capacity $-p^{\mathrm{rec}}_g \le \dot{r}^-_g + g^-_g$. -/
  genLower : ∀ g, -y.recGen g ≤ x.resDown g + y.slackGenDown g
  /-- Nonnegativity of upward generation reserve slacks $\mathbf{g}^+ \ge \mathbf{0}$. -/
  slackGenUpNonneg : ∀ g, 0 ≤ y.slackGenUp g
  /-- Nonnegativity of downward generation reserve slacks $\mathbf{g}^- \ge \mathbf{0}$. -/
  slackGenDownNonneg : ∀ g, 0 ≤ y.slackGenDown g
  /-- Nonnegativity of upward transmission line slacks $\boldsymbol{\ell}^+ \ge \mathbf{0}$. -/
  slackLineUpNonneg : ∀ l, 0 ≤ y.slackLineUp l
  /-- Nonnegativity of downward transmission line slacks $\boldsymbol{\ell}^- \ge \mathbf{0}$. -/
  slackLineDownNonneg : ∀ l, 0 ≤ y.slackLineDown l

@[grind =]
lemma isRtFeasible_iff {N L G K : Type*} [Fintype N] [Fintype L] [Fintype G]
    (grid : PowerGrid N L G) (fc : DemandForecast N K)
    (x : DayAheadSchedule G) (ξ : N → ℝ) (y : RealTimeRecourse L G) :
    IsRtFeasible grid fc x ξ y ↔
      (∑ g, y.recGen g) = aggError ξ ∧
      (∀ l, (grid.ptdf *ᵥ (grid.genBus *ᵥ y.recGen - ξ)) l ≤
        grid.lineMax l - daFlow grid fc x l + y.slackLineUp l) ∧
      (∀ l, -(grid.ptdf *ᵥ (grid.genBus *ᵥ y.recGen - ξ)) l ≤
        grid.lineMax l + daFlow grid fc x l + y.slackLineDown l) ∧
      (∀ g, y.recGen g ≤ x.resUp g + y.slackGenUp g) ∧
      (∀ g, -y.recGen g ≤ x.resDown g + y.slackGenDown g) ∧
      (∀ g, 0 ≤ y.slackGenUp g) ∧ (∀ g, 0 ≤ y.slackGenDown g) ∧
      (∀ l, 0 ≤ y.slackLineUp l) ∧ (∀ l, 0 ≤ y.slackLineDown l) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩⟩

/-- Optimality predicate for a second-stage real-time recourse vector `y`. -/
@[expose] def IsRtOptimal {N L G K : Type*} [Fintype N] [Fintype L] [Fintype G]
    (grid : PowerGrid N L G) (fc : DemandForecast N K)
    (x : DayAheadSchedule G) (ξ : N → ℝ) (y : RealTimeRecourse L G) : Prop :=
  IsRtFeasible grid fc x ξ y ∧
    ∀ y', IsRtFeasible grid fc x ξ y' → rtPenalty grid y ≤ rtPenalty grid y'
lemma isRtOptimal_def {N L G K : Type*} [Fintype N] [Fintype L] [Fintype G]
    (grid : PowerGrid N L G) (fc : DemandForecast N K)
    (x : DayAheadSchedule G) (ξ : N → ℝ) (y : RealTimeRecourse L G) :
    IsRtOptimal grid fc x ξ y =
      (IsRtFeasible grid fc x ξ y ∧
        ∀ y', IsRtFeasible grid fc x ξ y' → rtPenalty grid y ≤ rtPenalty grid y') := rfl
@[grind =]
lemma isRtOptimal_iff {N L G K : Type*} [Fintype N] [Fintype L] [Fintype G]
    (grid : PowerGrid N L G) (fc : DemandForecast N K)
    (x : DayAheadSchedule G) (ξ : N → ℝ) (y : RealTimeRecourse L G) :
    IsRtOptimal grid fc x ξ y ↔
      IsRtFeasible grid fc x ξ y ∧
        ∀ y', IsRtFeasible grid fc x ξ y' → rtPenalty grid y ≤ rtPenalty grid y' := by rfl

/-- When the violation penalty vectors are nonnegative, any real-time feasible recourse incurs a
nonnegative total penalty. -/
theorem rtPenalty_nonneg {N L G K : Type*} [Fintype N] [Fintype L] [Fintype G]
    {grid : PowerGrid N L G} {fc : DemandForecast N K}
    {x : DayAheadSchedule G} {ξ : N → ℝ} {y : RealTimeRecourse L G}
    (hviol : (∀ g, 0 ≤ grid.violPenaltyGenUp g) ∧ (∀ g, 0 ≤ grid.violPenaltyGenDown g) ∧
      (∀ l, 0 ≤ grid.violPenaltyLineUp l) ∧ (∀ l, 0 ≤ grid.violPenaltyLineDown l))
    (hy : IsRtFeasible grid fc x ξ y) :
    0 ≤ rtPenalty grid y := by
  rcases hviol with ⟨hGu, hGd, hLu, hLd⟩
  rw [rtPenalty_apply]
  exact add_nonneg (add_nonneg
    (add_nonneg (Finset.sum_nonneg fun g _ ↦ mul_nonneg (hGu g) (hy.slackGenUpNonneg g))
      (Finset.sum_nonneg fun g _ ↦ mul_nonneg (hGd g) (hy.slackGenDownNonneg g)))
    (Finset.sum_nonneg fun l _ ↦ mul_nonneg (hLu l) (hy.slackLineUpNonneg l)))
    (Finset.sum_nonneg fun l _ ↦ mul_nonneg (hLd l) (hy.slackLineDownNonneg l))

/-- Unconditional complete recourse: whenever the set of generators is nonempty, the real-time
recourse problem is feasible for every grid, forecast, day-ahead schedule, and forecast error
realization. -/
theorem complete_recourse_nonempty {N L G K : Type*} [Fintype N] [Fintype L] [Fintype G]
    [Nonempty G] (grid : PowerGrid N L G) (fc : DemandForecast N K)
    (x : DayAheadSchedule G) (ξ : N → ℝ) :
    ∃ y : RealTimeRecourse L G, IsRtFeasible grid fc x ξ y := by
  classical
  let g₀ : G := Classical.arbitrary G
  let recGen : G → ℝ := fun g ↦ if g = g₀ then aggError ξ else 0
  let flow : L → ℝ := grid.ptdf *ᵥ (grid.genBus *ᵥ recGen - ξ)
  refine ⟨⟨recGen, fun g ↦ max (recGen g - x.resUp g) 0,
    fun g ↦ max (-recGen g - x.resDown g) 0,
    fun l ↦ max (flow l - (grid.lineMax l - daFlow grid fc x l)) 0,
    fun l ↦ max (-flow l - (grid.lineMax l + daFlow grid fc x l)) 0⟩, ?_⟩
  refine ⟨by simp [recGen], ?_, ?_, ?_, ?_, fun _ ↦ le_max_right _ 0,
    fun _ ↦ le_max_right _ 0, fun _ ↦ le_max_right _ 0, fun _ ↦ le_max_right _ 0⟩
  · intro l; linarith [le_max_left (flow l - (grid.lineMax l - daFlow grid fc x l)) 0]
  · intro l; linarith [le_max_left (-flow l - (grid.lineMax l + daFlow grid fc x l)) 0]
  · intro g; linarith [le_max_left (recGen g - x.resUp g) 0]
  · intro g; linarith [le_max_left (-recGen g - x.resDown g) 0]

/-- Row index type for the compact matrix formulation
$\mathbf{H}\dot{\mathbf{x}} + \mathbf{D}\mathbf{p}^{\mathrm{rec}} - \mathbf{s} \le
\mathbf{E}\boldsymbol{\xi}_0 + \mathbf{h}$ of the real-time recourse constraints. -/
abbrev RtRow (L G : Type*) : Type _ := Bool ⊕ (Bool × G) ⊕ (Bool × L)

/-- First-stage coefficient matrix $\mathbf{H}$ in the compact real-time recourse inequality. -/
@[expose] def rtMatrixH {N L G : Type*} [Fintype N] [Fintype L] [Fintype G]
    (grid : PowerGrid N L G) : Matrix (RtRow L G) (G ⊕ G ⊕ G) ℝ := by
  classical
  let ma : Matrix L G ℝ := grid.ptdf * grid.genBus
  exact Matrix.of fun r c ↦ match r, c with
    | Sum.inr (Sum.inl (true, g)), Sum.inr (Sum.inl g') => if g = g' then -1 else 0
    | Sum.inr (Sum.inl (false, g)), Sum.inr (Sum.inr g') => if g = g' then -1 else 0
    | Sum.inr (Sum.inr (b, l)), Sum.inl g => if b then ma l g else -ma l g
    | _, _ => 0

/-- Recourse generation coefficient matrix $\mathbf{D}$ in the compact real-time inequality. -/
@[expose] def rtMatrixD {N L G : Type*} [Fintype N] [Fintype L] [Fintype G]
    (grid : PowerGrid N L G) : Matrix (RtRow L G) G ℝ := by
  classical
  let ma : Matrix L G ℝ := grid.ptdf * grid.genBus
  exact Matrix.of fun r g' ↦ match r with
    | Sum.inl b => if b then 1 else -1
    | Sum.inr (Sum.inl (b, g)) => if g = g' then (if b then 1 else -1) else 0
    | Sum.inr (Sum.inr (b, l)) => if b then ma l g' else -ma l g'

/-- Forecast error coefficient matrix $\mathbf{E}$ in the compact real-time inequality. -/
@[expose] def rtMatrixE {N L G : Type*} [Fintype N] [Fintype L] [Fintype G]
    (grid : PowerGrid N L G) : Matrix (RtRow L G) N ℝ :=
  Matrix.of fun r n ↦ match r with
    | Sum.inl b => if b then 1 else -1
    | Sum.inr (Sum.inl _) => 0
    | Sum.inr (Sum.inr (b, l)) => if b then grid.ptdf l n else -grid.ptdf l n

/-- Right-hand side vector $\mathbf{h}$ in the compact real-time recourse inequality. -/
@[expose] def rtVecH {N L G K : Type*} [Fintype N] [Fintype L] [Fintype G]
    (grid : PowerGrid N L G) (fc : DemandForecast N K) : RtRow L G → ℝ :=
  let md : L → ℝ := grid.ptdf *ᵥ fc.nominal
  fun r ↦ match r with
    | Sum.inl _ => 0
    | Sum.inr (Sum.inl _) => 0
    | Sum.inr (Sum.inr (b, l)) => if b then grid.lineMax l + md l else grid.lineMax l - md l

/-- Selection matrix extracting the padded slack vector
$\mathbf{s} = (\mathbf{0}, \mathbf{g}^+, \mathbf{g}^-, \boldsymbol{\ell}^+, \boldsymbol{\ell}^-)$
from `rtRecourseEquiv L G y`. -/
@[expose] def rtSlackSelection (L G : Type*) :
    Matrix (RtRow L G) ((G ⊕ G ⊕ G) ⊕ (L ⊕ L)) ℝ := by
  classical
  exact Matrix.of fun r c ↦ match r, c with
    | Sum.inr (Sum.inl (true, g)), Sum.inl (Sum.inr (Sum.inl g')) => if g = g' then 1 else 0
    | Sum.inr (Sum.inl (false, g)), Sum.inl (Sum.inr (Sum.inr g')) => if g = g' then 1 else 0
    | Sum.inr (Sum.inr (true, l)), Sum.inr (Sum.inl l') => if l = l' then 1 else 0
    | Sum.inr (Sum.inr (false, l)), Sum.inr (Sum.inr l') => if l = l' then 1 else 0
    | _, _ => 0

private lemma mulVec_rtMatrixH_apply {N L G : Type*} [Fintype N] [Fintype L] [Fintype G]
    (grid : PowerGrid N L G) (x : DayAheadSchedule G) (r : RtRow L G) :
    (rtMatrixH grid *ᵥ daScheduleEquiv G x) r = match r with
      | Sum.inl _ => 0
      | Sum.inr (Sum.inl (true, g)) => -x.resUp g
      | Sum.inr (Sum.inl (false, g)) => -x.resDown g
      | Sum.inr (Sum.inr (true, l)) => ((grid.ptdf * grid.genBus) *ᵥ x.gen) l
      | Sum.inr (Sum.inr (false, l)) => -((grid.ptdf * grid.genBus) *ᵥ x.gen) l := by
  classical
  rcases r with (false | true) | ⟨false | true, g⟩ | ⟨false | true, l⟩ <;>
    simp [rtMatrixH, Matrix.mulVec, dotProduct, Finset.sum_neg_distrib]

private lemma mulVec_rtMatrixD_apply {N L G : Type*} [Fintype N] [Fintype L] [Fintype G]
    (grid : PowerGrid N L G) (p : G → ℝ) (r : RtRow L G) :
    (rtMatrixD grid *ᵥ p) r = match r with
      | Sum.inl true => ∑ g, p g
      | Sum.inl false => -∑ g, p g
      | Sum.inr (Sum.inl (true, g)) => p g
      | Sum.inr (Sum.inl (false, g)) => -p g
      | Sum.inr (Sum.inr (true, l)) => ((grid.ptdf * grid.genBus) *ᵥ p) l
      | Sum.inr (Sum.inr (false, l)) => -((grid.ptdf * grid.genBus) *ᵥ p) l := by
  classical
  rcases r with (false | true) | ⟨false | true, g⟩ | ⟨false | true, l⟩ <;>
    simp [rtMatrixD, Matrix.mulVec, dotProduct, Finset.sum_neg_distrib]

private lemma mulVec_rtMatrixE_apply {N L G : Type*} [Fintype N] [Fintype L] [Fintype G]
    (grid : PowerGrid N L G) (ξ : N → ℝ) (r : RtRow L G) :
    (rtMatrixE grid *ᵥ ξ) r = match r with
      | Sum.inl true => aggError ξ
      | Sum.inl false => -aggError ξ
      | Sum.inr (Sum.inl _) => 0
      | Sum.inr (Sum.inr (true, l)) => (grid.ptdf *ᵥ ξ) l
      | Sum.inr (Sum.inr (false, l)) => -(grid.ptdf *ᵥ ξ) l := by
  rcases r with (false | true) | ⟨false | true, g⟩ | ⟨false | true, l⟩ <;>
    simp [rtMatrixE, aggError_apply, Matrix.mulVec, dotProduct, Finset.sum_neg_distrib]

private lemma mulVec_rtSlackSelection_apply {L G : Type*} [Fintype L] [Fintype G]
    (y : RealTimeRecourse L G) (r : RtRow L G) :
    (rtSlackSelection L G *ᵥ rtRecourseEquiv L G y) r = match r with
      | Sum.inl _ => 0
      | Sum.inr (Sum.inl (true, g)) => y.slackGenUp g
      | Sum.inr (Sum.inl (false, g)) => y.slackGenDown g
      | Sum.inr (Sum.inr (true, l)) => y.slackLineUp l
      | Sum.inr (Sum.inr (false, l)) => y.slackLineDown l := by
  classical
  rcases r with (false | true) | ⟨false | true, g⟩ | ⟨false | true, l⟩ <;>
    simp [rtSlackSelection, Matrix.mulVec, dotProduct]

/-- Exact equivalence between second-stage real-time feasibility `IsRtFeasible grid fc x ξ y` and
the compact matrix inequality system
$\mathbf{H}\dot{\mathbf{x}} + \mathbf{D}\mathbf{p}^{\mathrm{rec}} - \mathbf{s} \le
\mathbf{E}\boldsymbol{\xi}_0 + \mathbf{h}$ with $\mathbf{s} \ge \mathbf{0}$. -/
theorem isRtFeasible_iff_compactMatrix {N L G K : Type*}
    [Fintype N] [Fintype L] [Fintype G]
    (grid : PowerGrid N L G) (fc : DemandForecast N K)
    (x : DayAheadSchedule G) (ξ : N → ℝ) (y : RealTimeRecourse L G) :
    IsRtFeasible grid fc x ξ y ↔
      rtMatrixH grid *ᵥ daScheduleEquiv G x + rtMatrixD grid *ᵥ y.recGen -
          rtSlackSelection L G *ᵥ rtRecourseEquiv L G y ≤
        rtMatrixE grid *ᵥ ξ + rtVecH grid fc ∧
      0 ≤ rtSlackSelection L G *ᵥ rtRecourseEquiv L G y := by
  have hflow_x (l : L) :
      ((grid.ptdf * grid.genBus) *ᵥ x.gen) l =
        daFlow grid fc x l + (grid.ptdf *ᵥ fc.nominal) l := by
    rw [daFlow_apply, Matrix.mulVec_sub, Pi.sub_apply, sub_add_cancel, Matrix.mulVec_mulVec]
  have hflow_rec (l : L) :
      ((grid.ptdf * grid.genBus) *ᵥ y.recGen) l - (grid.ptdf *ᵥ ξ) l =
        (grid.ptdf *ᵥ (grid.genBus *ᵥ y.recGen - ξ)) l := by
    rw [Matrix.mulVec_sub, Pi.sub_apply, Matrix.mulVec_mulVec]
  rw [isRtFeasible_iff, Pi.le_def, Pi.le_def]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply, aggError_apply,
    mulVec_rtMatrixH_apply, mulVec_rtMatrixD_apply, mulVec_rtMatrixE_apply,
    mulVec_rtSlackSelection_apply]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    refine ⟨fun r ↦ ?_, fun r ↦ ?_⟩
    · rcases r with (false | true) | ⟨false | true, g⟩ | ⟨false | true, l⟩ <;>
        dsimp [rtVecH] <;>
        first | linarith | linarith [h4 g] | linarith [h5 g] |
          linarith [h2 l, hflow_x l, hflow_rec l] | linarith [h3 l, hflow_x l, hflow_rec l]
    · rcases r with (false | true) | ⟨false | true, g⟩ | ⟨false | true, l⟩ <;>
        first | exact le_rfl | exact h6 _ | exact h7 _ | exact h8 _ | exact h9 _
  · rintro ⟨hineq, hnonneg⟩
    dsimp [rtVecH] at hineq
    refine ⟨?_, fun l ↦ ?_, fun l ↦ ?_, fun g ↦ ?_, fun g ↦ ?_,
      fun g ↦ hnonneg (Sum.inr (Sum.inl (true, g))),
      fun g ↦ hnonneg (Sum.inr (Sum.inl (false, g))),
      fun l ↦ hnonneg (Sum.inr (Sum.inr (true, l))),
      fun l ↦ hnonneg (Sum.inr (Sum.inr (false, l)))⟩
    · linarith [hineq (Sum.inl true), hineq (Sum.inl false)]
    · have hl := hineq (Sum.inr (Sum.inr (true, l)))
      simp only [↓reduceIte] at hl; rw [hflow_x l] at hl; linarith [hflow_rec l]
    · have hl := hineq (Sum.inr (Sum.inr (false, l)))
      simp only [Bool.false_eq_true, ↓reduceIte] at hl
      rw [hflow_x l] at hl; linarith [hflow_rec l]
    · linarith [hineq (Sum.inr (Sum.inl (true, g)))]
    · linarith [hineq (Sum.inr (Sum.inl (false, g)))]
end Papers.arxiv_2603_16752
