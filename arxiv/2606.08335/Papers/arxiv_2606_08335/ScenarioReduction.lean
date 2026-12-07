module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl Zhu, Yassine Bohafid, Omar Kadir,
   Dimitris Bertsimas, "Robust Optimization for Green Ammonia Production", arXiv:2606.08335,
   https://arxiv.org/abs/2606.08335. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.IsLUB
public import Papers.arxiv_2606_08335.StrategicModel

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scenario Reduction via Clustering and Robust Optimization

This module formalizes Section 3 ("Scenario Reduction via Clustering and Robust Optimization") of
*Robust Optimization for Green Ammonia Production*, establishing:

1. **Clustering and Wasserstein-1 representative year selection**: `RenewableSource`,
   `ClusterAssignment`, `dailyProfile`, `clusterDays`, `clusterCentroid`, `clusterStd`,
   `clusterDiffStd`, `WassersteinYearSelectionFeasible`, `wassersteinSelectionObj`,
   `exists_wassersteinYearSelectionFeasible`, and `IndependentYearsLOFeasible`.
2. **CLT and one-sided budget uncertainty sets**: `ClusterPerturbIdx`, `cltUncertaintySet`,
   `budgetUncertaintySet`, zero membership, `budgetUncertaintySet_sum_abs_eq`, convexity, and
   compactness.
3. **Constraint aggregation and exactness**: `FullRobustFeasible`, `NominalHourlyFeasible`,
   `AggregatedWorstCaseFeasible`, `AggregatedRCFeasible`, `ConservativeAggFeasible`,
   `aggregatedWorstCase_iff_aggregatedRC`, `aggregatedRC_of_conservativeAgg`, and exactness
   `conservativeAgg_exact_of_clt_tight` proved via day-averaging and nonpositive clamping.
4. **Robustness hierarchy**: `OneWorstCaseFeasible`, `robustness_hierarchy_budget`, and explicit
   two-sided CLT counterexample `exists_clt_hierarchy_violation`.
5. **Diversifying adversarial trajectories**: `UncertaintySetKind`, `diversifyLowerBound`,
   `diversifyUpperBound`, `IsDiversifiedTrajectory`, and `existsUnique_isDiversifiedTrajectory`.
-/

namespace Papers.arxiv_2606_08335

public section

/-! ### Clustering and Wasserstein-1 representative year selection -/

/-- Renewable generation source (`solar` or `wind`). -/
inductive RenewableSource | solar | wind deriving DecidableEq, Repr

instance instFintypeRenewableSource : Fintype RenewableSource :=
  ⟨{.solar, .wind}, fun s ↦ by cases s <;> simp⟩

/-- Default number of clusters (`20`) and daily `2H`-dimensional capacity-factor profile. -/
def paperClusters : ℕ := 20
lemma paperClusters_def : paperClusters = 20 := (rfl)
/-- Assignment of historical days `(d, y)` to cluster indices in `Fin k`. -/
abbrev ClusterAssignment (D Y k : ℕ) := Fin D × Fin Y → Fin k

/-- Concatenated `2H`-dimensional daily solar and wind capacity-factor profile on day `(d, y)`. -/
def dailyProfile {H D Y : ℕ} (vSolar vWind : Fin (H * D * Y) → ℝ)
    (dy : Fin D × Fin Y) (i : Fin (H + H)) : ℝ :=
  if h : i.val < H then vSolar (globalTime (intraYearTime ⟨i.val, h⟩ dy.1) dy.2)
  else vWind (globalTime (intraYearTime ⟨i.val - H, by omega⟩ dy.1) dy.2)

/-- Set `\mathcal{D}_c` of historical days `(d, y)` assigned to cluster `c`. -/
def clusterDays {D Y k : ℕ} (assign : ClusterAssignment D Y k) (c : Fin k) :
    Finset (Fin D × Fin Y) := Finset.univ.filter fun dy ↦ assign dy = c

lemma clusterDays_def {D Y k : ℕ} (assign : ClusterAssignment D Y k) (c : Fin k) :
    clusterDays assign c = Finset.univ.filter fun dy ↦ assign dy = c := (rfl)

@[simp, grind =]
lemma mem_clusterDays_iff {D Y k : ℕ} (assign : ClusterAssignment D Y k) (c : Fin k)
    (dy : Fin D × Fin Y) : dy ∈ clusterDays assign c ↔ assign dy = c := by simp [clusterDays_def]

/-- Cluster centroid `\overline{v}^{h,c}_{\mathrm{source}}` at hour `h` in cluster `c`. -/
noncomputable def clusterCentroid {H D Y k : ℕ} (assign : ClusterAssignment D Y k)
    (v : Fin (H * D * Y) → ℝ) (c : Fin k) (h : Fin H) : ℝ :=
  (∑ dy ∈ clusterDays assign c, v (globalTime (intraYearTime h dy.1) dy.2)) /
    ((clusterDays assign c).card : ℝ)

lemma clusterCentroid_def {H D Y k : ℕ} (assign : ClusterAssignment D Y k)
    (v : Fin (H * D * Y) → ℝ) (c : Fin k) (h : Fin H) :
    clusterCentroid assign v c h =
      (∑ dy ∈ clusterDays assign c, v (globalTime (intraYearTime h dy.1) dy.2)) /
        ((clusterDays assign c).card : ℝ) := (rfl)

/-- If hourly capacity factors lie in `[0, 1]`, then every cluster centroid lies in `[0, 1]`. -/
theorem clusterCentroid_mem_Icc {H D Y k : ℕ} (assign : ClusterAssignment D Y k)
    (v : Fin (H * D * Y) → ℝ) (hv0 : ∀ τ, 0 ≤ v τ) (hv1 : ∀ τ, v τ ≤ 1) (c : Fin k) (h : Fin H) :
    clusterCentroid assign v c h ∈ Set.Icc 0 1 := by
  rw [clusterCentroid_def, Set.mem_Icc]
  refine ⟨div_nonneg (Finset.sum_nonneg fun dy _ ↦ hv0 _) (Nat.cast_nonneg _), ?_⟩
  by_cases hc : (clusterDays assign c).card = 0
  · simp [hc]
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc))]
    exact (Finset.sum_le_sum fun dy _ ↦ hv1 _).trans_eq (by simp)

/-- Empirical standard deviation `\sigma^{h,c}` at hour `h` in cluster `c`. -/
noncomputable def clusterStd {H D Y k : ℕ} (assign : ClusterAssignment D Y k)
    (v : Fin (H * D * Y) → ℝ) (c : Fin k) (h : Fin H) : ℝ :=
  Real.sqrt ((∑ dy ∈ clusterDays assign c,
    (v (globalTime (intraYearTime h dy.1) dy.2) - clusterCentroid assign v c h) ^ 2) /
      ((clusterDays assign c).card : ℝ))

lemma clusterStd_def {H D Y k : ℕ} (assign : ClusterAssignment D Y k)
    (v : Fin (H * D * Y) → ℝ) (c : Fin k) (h : Fin H) :
    clusterStd assign v c h = Real.sqrt ((∑ dy ∈ clusterDays assign c,
      (v (globalTime (intraYearTime h dy.1) dy.2) - clusterCentroid assign v c h) ^ 2) /
        ((clusterDays assign c).card : ℝ)) := (rfl)

lemma clusterStd_nonneg {H D Y k : ℕ} (assign : ClusterAssignment D Y k)
    (v : Fin (H * D * Y) → ℝ) (c : Fin k) (h : Fin H) : 0 ≤ clusterStd assign v c h :=
  Real.sqrt_nonneg _

/-- Mean first-difference `\overline{\Delta v}^{h,c}` between hours `h - 1` and `h`. -/
noncomputable def clusterDiffCentroid {H D Y k : ℕ} (assign : ClusterAssignment D Y k)
    (v : Fin (H * D * Y) → ℝ) (c : Fin k) (h : Fin H) (hh : 0 < h.val) : ℝ :=
  (∑ dy ∈ clusterDays assign c, (v (globalTime (intraYearTime h dy.1) dy.2) -
    v (globalTime (intraYearTime ⟨h.val - 1, by omega⟩ dy.1) dy.2))) /
      ((clusterDays assign c).card : ℝ)

/-- Empirical standard deviation `\sigma^{h,c}_\Delta` of hourly ramps between `h - 1` and `h`. -/
noncomputable def clusterDiffStd {H D Y k : ℕ} (assign : ClusterAssignment D Y k)
    (v : Fin (H * D * Y) → ℝ) (c : Fin k) (h : Fin H) (hh : 0 < h.val) : ℝ :=
  Real.sqrt ((∑ dy ∈ clusterDays assign c,
    ((v (globalTime (intraYearTime h dy.1) dy.2) -
      v (globalTime (intraYearTime ⟨h.val - 1, by omega⟩ dy.1) dy.2)) -
      clusterDiffCentroid assign v c h hh) ^ 2) / ((clusterDays assign c).card : ℝ))

lemma clusterDiffStd_nonneg {H D Y k : ℕ} (assign : ClusterAssignment D Y k)
    (v : Fin (H * D * Y) → ℝ) (c : Fin k) (h : Fin H) (hh : 0 < h.val) :
    0 ≤ clusterDiffStd assign v c h hh := Real.sqrt_nonneg _

/-- Transportation objective `\sum_{i,j} D_{i,j} \Gamma_{i,j}` of the Wasserstein-1 MILO. -/
def wassersteinSelectionObj {k : ℕ} (D Γ : Fin k → Fin k → ℝ) : ℝ :=
  ∑ i : Fin k, ∑ j : Fin k, D i j * Γ i j

lemma wassersteinSelectionObj_def {k : ℕ} (D Γ : Fin k → Fin k → ℝ) :
    wassersteinSelectionObj D Γ = ∑ i : Fin k, ∑ j : Fin k, D i j * Γ i j := (rfl)

/-- Feasibility predicate `(5b)–(5f)` for the Wasserstein-1 representative year selection MILO. -/
def WassersteinYearSelectionFeasible (k N n : ℕ) (P : Fin k → ℝ) (C : Fin k → Fin N → ℝ)
    (Γ : Fin k → Fin k → ℝ) (z : Fin N → ℝ) : Prop :=
  (∀ i : Fin k, ∑ j : Fin k, Γ i j = P i) ∧
  (∀ j : Fin k, ∑ i : Fin k, Γ i j = (1 / (n : ℝ)) * ∑ y : Fin N, C j y * z y) ∧
  (∑ y : Fin N, z y = (n : ℝ)) ∧ (∀ i j : Fin k, 0 ≤ Γ i j) ∧ (∀ y : Fin N, z y = 0 ∨ z y = 1)

lemma WassersteinYearSelectionFeasible_def (k N n : ℕ) (P : Fin k → ℝ) (C : Fin k → Fin N → ℝ)
    (Γ : Fin k → Fin k → ℝ) (z : Fin N → ℝ) :
    WassersteinYearSelectionFeasible k N n P C Γ z ↔
      (∀ i : Fin k, ∑ j : Fin k, Γ i j = P i) ∧
      (∀ j : Fin k, ∑ i : Fin k, Γ i j = (1 / (n : ℝ)) * ∑ y : Fin N, C j y * z y) ∧
      (∑ y : Fin N, z y = (n : ℝ)) ∧ (∀ i j : Fin k, 0 ≤ Γ i j) ∧
      (∀ y : Fin N, z y = 0 ∨ z y = 1) := (Iff.rfl)

/-- Whenever `1 ≤ n ≤ N` and `P`, `C · y` are probability vectors on `Fin k`, the Wasserstein-1
year-selection MILO is feasible via the product coupling of `P` and the average cluster
distribution of the first `n` years. -/
theorem exists_wassersteinYearSelectionFeasible {k N n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N)
    {P : Fin k → ℝ} (hP0 : ∀ i, 0 ≤ P i) (hP1 : ∑ i : Fin k, P i = 1)
    {C : Fin k → Fin N → ℝ} (hC0 : ∀ j y, 0 ≤ C j y) (hC1 : ∀ y, ∑ j : Fin k, C j y = 1) :
    ∃ (Γ : Fin k → Fin k → ℝ) (z : Fin N → ℝ),
      WassersteinYearSelectionFeasible k N n P C Γ z := by
  let z : Fin N → ℝ := fun y ↦ if y.val < n then 1 else 0
  let q : Fin k → ℝ := fun j ↦ (1 / (n : ℝ)) * ∑ y : Fin N, C j y * z y
  let Γ : Fin k → Fin k → ℝ := fun i j ↦ P i * q j
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn1).ne'
  have hz_bin : ∀ y : Fin N, z y = 0 ∨ z y = 1 := fun y ↦ by
    by_cases hy : y.val < n <;> simp [z, hy]
  have hz_sum : ∑ y : Fin N, z y = (n : ℝ) := by
    have hcard : (Finset.univ.filter fun y : Fin N ↦ y.val < n).card =
        (Finset.univ : Finset (Fin n)).card :=
      Finset.card_bij
        (fun (y : Fin N) (hy : y ∈ Finset.univ.filter fun y : Fin N ↦ y.val < n) ↦
          (⟨y.val, (Finset.mem_filter.mp hy).2⟩ : Fin n))
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ hab ↦ Fin.ext (Fin.mk.inj hab))
        (fun m _ ↦ ⟨⟨m.val, lt_of_lt_of_le m.isLt hnN⟩, by simp [m.isLt], Fin.ext rfl⟩)
    simp only [Finset.card_univ, Fintype.card_fin] at hcard
    calc ∑ y : Fin N, z y = ((Finset.univ.filter fun y : Fin N ↦ y.val < n).card : ℝ) := by
          simp [z]
      _ = (n : ℝ) := by exact_mod_cast hcard
  have hq_nn : ∀ j, 0 ≤ q j := fun j ↦
    mul_nonneg (by positivity) (Finset.sum_nonneg fun y _ ↦
      mul_nonneg (hC0 j y) (by rcases hz_bin y with h | h <;> linarith))
  have hq_sum : ∑ j : Fin k, q j = 1 := by
    calc ∑ j : Fin k, q j = (1 / (n : ℝ)) * ∑ j : Fin k, ∑ y : Fin N, C j y * z y := by
          simp only [q, Finset.mul_sum]
      _ = (1 / (n : ℝ)) * ∑ y : Fin N, (∑ j : Fin k, C j y) * z y := by
          rw [Finset.sum_comm]; congr 1
          exact Finset.sum_congr rfl fun y _ ↦ by rw [Finset.sum_mul]
      _ = (1 / (n : ℝ)) * (n : ℝ) := by simp [hC1, hz_sum]
      _ = 1 := one_div_mul_cancel hn_ne
  refine ⟨Γ, z, fun i ↦ ?_, fun j ↦ ?_, hz_sum, fun i j ↦ mul_nonneg (hP0 i) (hq_nn j), hz_bin⟩
  · calc ∑ j : Fin k, Γ i j = P i * ∑ j : Fin k, q j := by simp only [Γ, Finset.mul_sum]
      _ = P i := by rw [hq_sum, mul_one]
  · calc ∑ i : Fin k, Γ i j = (∑ i : Fin k, P i) * q j := by simp only [Γ, Finset.sum_mul]
      _ = q j := by rw [hP1, one_mul]

/-- Intra-year predecessor index for `t : Fin (H * D)` with `0 < t.val`. -/
def intraYearPred {H D : ℕ} (t : Fin (H * D)) (_ht : 0 < t.val) : Fin (H * D) :=
  ⟨t.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩

/-- Strategic LO feasibility restricted to a selected subset `\mathcal{Y}` of representative
years: storage initialization holds at hour `0` of every `y ∈ \mathcal{Y}`, storage transitions
are unlinked across year boundaries, and degradation `\delta_k^y` uses the original index `y`. -/
def IndependentYearsLOFeasible {H D Y : ℕ}
    (P : StrategicParams H D Y) (selectedYears : Finset (Fin Y)) (V : StrategicVars H D Y) : Prop :=
  (∀ y ∈ selectedYears, ∀ t : Fin (H * D),
    ∑ i ∈ outflowSet, V.x i (globalTime t y) ≤
      P.vDotSolar (globalTime t y) * V.K .solar + P.vDotWind (globalTime t y) * V.K .wind) ∧
  (∀ y ∈ selectedYears, ∀ t : Fin (H * D), t.val = 0 →
    V.x .bStore (globalTime t y) = P.sBInit * V.K .battery ∧
    V.w .h2Store (globalTime t y) = P.sH2Init * V.K .h2) ∧
  (∀ y ∈ selectedYears, ∀ (t : Fin (H * D)) (ht : 0 < t.val),
    V.x .bStore (globalTime t y) ≤ V.x .bStore (globalTime (intraYearPred t ht) y) +
      Real.sqrt P.etaRTE * V.x .bIn (globalTime t y) -
      (1 / Real.sqrt P.etaRTE) * V.x .bOut (globalTime t y) ∧
    V.w .h2Store (globalTime t y) ≤ V.w .h2Store (globalTime (intraYearPred t ht) y) +
      V.w .h2In (globalTime t y) - V.w .h2Out (globalTime t y)) ∧
  (∀ y ∈ selectedYears, ∀ t : Fin (H * D),
    let τ := globalTime t y
    V.x .bOutE τ + V.x .bOutHB τ + V.x .bOutD τ + V.x .bOutA τ + V.x .bOutH2Comp τ ≤
      P.etaHeat * V.x .bOut τ ∧
    V.x .bStore τ ≤ P.deltaB ^ y.val * P.sBMax * V.K .battery ∧
    V.w .h2Store τ ≤ P.sH2Max * V.K .h2 ∧
    V.x .bOut τ ≤ P.deltaB ^ y.val * P.lambdaB * V.K .battery ∧
    V.w .h2In τ ≤ P.lambdaH2 ∧ V.w .h2Out τ ≤ P.lambdaH2 ∧
    V.w .hbH2 τ ≤ V.w .h2 τ + V.w .h2Out τ - V.w .h2In τ ∧
    V.w .h2Out τ ≤ P.phiEH2Comp * (V.x .h2Comp τ + V.x .bOutH2Comp τ) ∧
    V.w .h2 τ ≤ P.phiEH2 * (V.x .e τ + V.x .bOutE τ) ∧
    V.w .h2 τ ≤ P.phiMH2H2O * V.w .h2o τ ∧
    V.w .n2 τ ≤ P.phiEN2 * (V.x .a τ + V.x .bOutA τ) ∧
    V.w .h2o τ ≤ P.phiEH2O * (V.x .d τ + V.x .bOutD τ) ∧
    V.w .nh3 τ ≤ P.phiENH3 * (V.x .hb τ + V.x .bOutHB τ) ∧
    V.w .nh3 τ ≤ P.phiMNH3N2 * V.w .n2 τ ∧
    V.w .nh3 τ ≤ P.phiMNH3H2 * V.w .hbH2 τ ∧
    V.x .e τ + V.x .bOutE τ ≤ P.deltaE ^ y.val * V.K .electrolyzer ∧
    V.w .h2o τ ≤ V.K .desalination / hoursPerYear H D ∧
    V.w .nh3 τ ≤ V.K .hb / hoursPerYear H D ∧
    P.lambdaHBMin * V.K .hb / hoursPerYear H D ≤ V.w .nh3 τ ∧
    P.lambdaHBMin * V.K .hb / (hoursPerYear H D * P.phiENH3) + P.lambdaHBE * V.K .hb ≤
      V.x .hb τ + V.x .bOutHB τ) ∧
  (∀ y ∈ selectedYears, P.kappa y ≤ ∑ t : Fin (H * D), V.w .nh3 (globalTime t y)) ∧
  ((∀ k, 0 ≤ V.K k) ∧ (∀ i y t, y ∈ selectedYears → 0 ≤ V.x i (globalTime t y)) ∧
    (∀ j y t, y ∈ selectedYears → 0 ≤ V.w j (globalTime t y)))

lemma IndependentYearsLOFeasible_def {H D Y : ℕ}
    (P : StrategicParams H D Y) (selectedYears : Finset (Fin Y)) (V : StrategicVars H D Y) :
    IndependentYearsLOFeasible P selectedYears V ↔
      (∀ y ∈ selectedYears, ∀ t : Fin (H * D),
        ∑ i ∈ outflowSet, V.x i (globalTime t y) ≤
          P.vDotSolar (globalTime t y) * V.K .solar + P.vDotWind (globalTime t y) * V.K .wind) ∧
      (∀ y ∈ selectedYears, ∀ t : Fin (H * D), t.val = 0 →
        V.x .bStore (globalTime t y) = P.sBInit * V.K .battery ∧
        V.w .h2Store (globalTime t y) = P.sH2Init * V.K .h2) ∧
      (∀ y ∈ selectedYears, ∀ (t : Fin (H * D)) (ht : 0 < t.val),
        V.x .bStore (globalTime t y) ≤ V.x .bStore (globalTime (intraYearPred t ht) y) +
          Real.sqrt P.etaRTE * V.x .bIn (globalTime t y) -
          (1 / Real.sqrt P.etaRTE) * V.x .bOut (globalTime t y) ∧
        V.w .h2Store (globalTime t y) ≤ V.w .h2Store (globalTime (intraYearPred t ht) y) +
          V.w .h2In (globalTime t y) - V.w .h2Out (globalTime t y)) ∧
      (∀ y ∈ selectedYears, ∀ t : Fin (H * D),
        let τ := globalTime t y
        V.x .bOutE τ + V.x .bOutHB τ + V.x .bOutD τ + V.x .bOutA τ + V.x .bOutH2Comp τ ≤
          P.etaHeat * V.x .bOut τ ∧
        V.x .bStore τ ≤ P.deltaB ^ y.val * P.sBMax * V.K .battery ∧
        V.w .h2Store τ ≤ P.sH2Max * V.K .h2 ∧
        V.x .bOut τ ≤ P.deltaB ^ y.val * P.lambdaB * V.K .battery ∧
        V.w .h2In τ ≤ P.lambdaH2 ∧ V.w .h2Out τ ≤ P.lambdaH2 ∧
        V.w .hbH2 τ ≤ V.w .h2 τ + V.w .h2Out τ - V.w .h2In τ ∧
        V.w .h2Out τ ≤ P.phiEH2Comp * (V.x .h2Comp τ + V.x .bOutH2Comp τ) ∧
        V.w .h2 τ ≤ P.phiEH2 * (V.x .e τ + V.x .bOutE τ) ∧
        V.w .h2 τ ≤ P.phiMH2H2O * V.w .h2o τ ∧
        V.w .n2 τ ≤ P.phiEN2 * (V.x .a τ + V.x .bOutA τ) ∧
        V.w .h2o τ ≤ P.phiEH2O * (V.x .d τ + V.x .bOutD τ) ∧
        V.w .nh3 τ ≤ P.phiENH3 * (V.x .hb τ + V.x .bOutHB τ) ∧
        V.w .nh3 τ ≤ P.phiMNH3N2 * V.w .n2 τ ∧
        V.w .nh3 τ ≤ P.phiMNH3H2 * V.w .hbH2 τ ∧
        V.x .e τ + V.x .bOutE τ ≤ P.deltaE ^ y.val * V.K .electrolyzer ∧
        V.w .h2o τ ≤ V.K .desalination / hoursPerYear H D ∧
        V.w .nh3 τ ≤ V.K .hb / hoursPerYear H D ∧
        P.lambdaHBMin * V.K .hb / hoursPerYear H D ≤ V.w .nh3 τ ∧
        P.lambdaHBMin * V.K .hb / (hoursPerYear H D * P.phiENH3) + P.lambdaHBE * V.K .hb ≤
          V.x .hb τ + V.x .bOutHB τ) ∧
      (∀ y ∈ selectedYears, P.kappa y ≤ ∑ t : Fin (H * D), V.w .nh3 (globalTime t y)) ∧
      ((∀ k, 0 ≤ V.K k) ∧ (∀ i y t, y ∈ selectedYears → 0 ≤ V.x i (globalTime t y)) ∧
        (∀ j y t, y ∈ selectedYears → 0 ≤ V.w j (globalTime t y))) :=
  (Iff.rfl : IndependentYearsLOFeasible P selectedYears V ↔ _)

/-! ### CLT and one-sided budget uncertainty sets -/

/-- Index set `Fin H × \mathcal{D}_c` for perturbations within cluster `c`. -/
abbrev ClusterPerturbIdx (H D Y k : ℕ) (assign : ClusterAssignment D Y k) (c : Fin k) :=
  Fin H × {dy : Fin D × Fin Y // dy ∈ clusterDays assign c}

/-- Two-sided CLT-inspired polyhedral uncertainty set `\mathcal{U}^c_{\mathrm{source}}`. -/
def cltUncertaintySet {H D Y k : ℕ} (assign : ClusterAssignment D Y k) (c : Fin k)
    (vBar σ σDelta : Fin H → ℝ) (ρ Γ Δ : ℝ) : Set (ClusterPerturbIdx H D Y k assign c → ℝ) :=
  {u | (∀ h dy, 0 ≤ vBar h + u (h, dy) ∧ vBar h + u (h, dy) ≤ 1) ∧
       (∀ h dy, |u (h, dy)| ≤ ρ * σ h) ∧
       (∀ h, |∑ dy : {dy : Fin D × Fin Y // dy ∈ clusterDays assign c}, u (h, dy)| ≤
         Γ * σ h * Real.sqrt ((clusterDays assign c).card : ℝ)) ∧
       (∀ (h : Fin H) (hh : 0 < h.val) dy,
         |u (h, dy) - u (⟨h.val - 1, by omega⟩, dy)| ≤ Δ * σDelta h)}

lemma cltUncertaintySet_def {H D Y k : ℕ} (assign : ClusterAssignment D Y k) (c : Fin k)
    (vBar σ σDelta : Fin H → ℝ) (ρ Γ Δ : ℝ) :
    cltUncertaintySet assign c vBar σ σDelta ρ Γ Δ =
      {u | (∀ h dy, 0 ≤ vBar h + u (h, dy) ∧ vBar h + u (h, dy) ≤ 1) ∧
           (∀ h dy, |u (h, dy)| ≤ ρ * σ h) ∧
           (∀ h, |∑ dy : {dy : Fin D × Fin Y // dy ∈ clusterDays assign c}, u (h, dy)| ≤
             Γ * σ h * Real.sqrt ((clusterDays assign c).card : ℝ)) ∧
           (∀ (h : Fin H) (hh : 0 < h.val) dy,
             |u (h, dy) - u (⟨h.val - 1, by omega⟩, dy)| ≤ Δ * σDelta h)} := (rfl)

@[grind =]
lemma mem_cltUncertaintySet_iff {H D Y k : ℕ} (assign : ClusterAssignment D Y k) (c : Fin k)
    (vBar σ σDelta : Fin H → ℝ) (ρ Γ Δ : ℝ) (u : ClusterPerturbIdx H D Y k assign c → ℝ) :
    u ∈ cltUncertaintySet assign c vBar σ σDelta ρ Γ Δ ↔
      (∀ h dy, 0 ≤ vBar h + u (h, dy) ∧ vBar h + u (h, dy) ≤ 1) ∧
      (∀ h dy, |u (h, dy)| ≤ ρ * σ h) ∧
      (∀ h, |∑ dy : {dy : Fin D × Fin Y // dy ∈ clusterDays assign c}, u (h, dy)| ≤
        Γ * σ h * Real.sqrt ((clusterDays assign c).card : ℝ)) ∧
      (∀ (h : Fin H) (hh : 0 < h.val) dy,
        |u (h, dy) - u (⟨h.val - 1, by omega⟩, dy)| ≤ Δ * σDelta h) := Iff.rfl

/-- One-sided budget uncertainty set `\mathcal{U}^c_{\mathrm{source}} \cap \{\boldsymbol{u} \le
\boldsymbol{0}\}`. -/
def budgetUncertaintySet {H D Y k : ℕ} (assign : ClusterAssignment D Y k) (c : Fin k)
    (vBar σ σDelta : Fin H → ℝ) (ρ Γ Δ : ℝ) : Set (ClusterPerturbIdx H D Y k assign c → ℝ) :=
  cltUncertaintySet assign c vBar σ σDelta ρ Γ Δ ∩ {u | ∀ idx, u idx ≤ 0}

lemma budgetUncertaintySet_def {H D Y k : ℕ} (assign : ClusterAssignment D Y k) (c : Fin k)
    (vBar σ σDelta : Fin H → ℝ) (ρ Γ Δ : ℝ) :
    budgetUncertaintySet assign c vBar σ σDelta ρ Γ Δ =
      cltUncertaintySet assign c vBar σ σDelta ρ Γ Δ ∩ {u | ∀ idx, u idx ≤ 0} := (rfl)

@[grind =]
lemma mem_budgetUncertaintySet_iff {H D Y k : ℕ} (assign : ClusterAssignment D Y k) (c : Fin k)
    (vBar σ σDelta : Fin H → ℝ) (ρ Γ Δ : ℝ) (u : ClusterPerturbIdx H D Y k assign c → ℝ) :
    u ∈ budgetUncertaintySet assign c vBar σ σDelta ρ Γ Δ ↔
      u ∈ cltUncertaintySet assign c vBar σ σDelta ρ Γ Δ ∧ ∀ idx, u idx ≤ 0 := Iff.rfl

/-- Zero perturbation belongs to `cltUncertaintySet` whenever centroids lie in `[0, 1]` and
radius bounds are nonnegative. -/
theorem zero_mem_cltUncertaintySet {H D Y k : ℕ} (assign : ClusterAssignment D Y k) (c : Fin k)
    {vBar : Fin H → ℝ} (hv0 : ∀ h, 0 ≤ vBar h) (hv1 : ∀ h, vBar h ≤ 1)
    {σ σDelta : Fin H → ℝ} {ρ Γ Δ : ℝ} (hρ : ∀ h, 0 ≤ ρ * σ h) (hΓ : ∀ h, 0 ≤ Γ * σ h)
    (hΔ : ∀ (h : Fin H), 0 < h.val → 0 ≤ Δ * σDelta h) :
    (0 : ClusterPerturbIdx H D Y k assign c → ℝ) ∈
      cltUncertaintySet assign c vBar σ σDelta ρ Γ Δ := by
  rw [mem_cltUncertaintySet_iff]
  refine ⟨fun h _ ↦ ⟨by simp [hv0 h], by simp [hv1 h]⟩, fun h _ ↦ by simpa using hρ h,
    fun h ↦ by simpa using mul_nonneg (hΓ h) (Real.sqrt_nonneg _),
    fun h hh _ ↦ by simpa using hΔ h hh⟩

/-- Zero perturbation belongs to `budgetUncertaintySet` under the same standing bounds. -/
theorem zero_mem_budgetUncertaintySet {H D Y k : ℕ} (assign : ClusterAssignment D Y k) (c : Fin k)
    {vBar : Fin H → ℝ} (hv0 : ∀ h, 0 ≤ vBar h) (hv1 : ∀ h, vBar h ≤ 1)
    {σ σDelta : Fin H → ℝ} {ρ Γ Δ : ℝ} (hρ : ∀ h, 0 ≤ ρ * σ h) (hΓ : ∀ h, 0 ≤ Γ * σ h)
    (hΔ : ∀ (h : Fin H), 0 < h.val → 0 ≤ Δ * σDelta h) :
    (0 : ClusterPerturbIdx H D Y k assign c → ℝ) ∈
      budgetUncertaintySet assign c vBar σ σDelta ρ Γ Δ :=
  ⟨zero_mem_cltUncertaintySet assign c hv0 hv1 hρ hΓ hΔ, fun _ ↦ le_rfl⟩

/-- Under `\boldsymbol{u}^c \le \boldsymbol{0}`, the aggregate CLT bound reduces to `\ell_1`. -/
theorem budgetUncertaintySet_sum_abs_eq {H D Y k : ℕ} (assign : ClusterAssignment D Y k) (c : Fin k)
    {vBar σ σDelta : Fin H → ℝ} {ρ Γ Δ : ℝ} {u : ClusterPerturbIdx H D Y k assign c → ℝ}
    (hu : u ∈ budgetUncertaintySet assign c vBar σ σDelta ρ Γ Δ) (h : Fin H) :
    |∑ dy : {dy : Fin D × Fin Y // dy ∈ clusterDays assign c}, u (h, dy)| =
      ∑ dy : {dy : Fin D × Fin Y // dy ∈ clusterDays assign c}, |u (h, dy)| := by
  have hle : ∀ dy : {dy : Fin D × Fin Y // dy ∈ clusterDays assign c}, u (h, dy) ≤ 0 :=
    fun dy ↦ hu.2 (h, dy)
  rw [abs_of_nonpos (Finset.sum_nonpos fun dy _ ↦ hle dy), ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun dy _ ↦ (abs_of_nonpos (hle dy)).symm

private lemma abs_convex_combo_le {a b x y M : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx : |x| ≤ M) (hy : |y| ≤ M) : |a * x + b * y| ≤ M := by
  calc |a * x + b * y| ≤ |a * x| + |b * y| := abs_add_le _ _
    _ = a * |x| + b * |y| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * M + b * M := add_le_add (mul_le_mul_of_nonneg_left hx ha)
        (mul_le_mul_of_nonneg_left hy hb)
    _ = M := by linear_combination M * hab

private lemma continuous_sum_real {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- `cltUncertaintySet` is convex. -/
theorem convex_cltUncertaintySet {H D Y k : ℕ} (assign : ClusterAssignment D Y k) (c : Fin k)
    (vBar σ σDelta : Fin H → ℝ) (ρ Γ Δ : ℝ) :
    Convex ℝ (cltUncertaintySet assign c vBar σ σDelta ρ Γ Δ) := by
  rw [convex_iff_forall_pos]; intro u₁ hu₁ u₂ hu₂ a b ha hb hab
  rw [mem_cltUncertaintySet_iff] at hu₁ hu₂ ⊢
  refine ⟨fun h dy ↦ ?_, fun h dy ↦ ?_, fun h ↦ ?_, fun h hh dy ↦ ?_⟩
  · have hlin : vBar h + (a • u₁ + b • u₂) (h, dy) =
        a * (vBar h + u₁ (h, dy)) + b * (vBar h + u₂ (h, dy)) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linear_combination -(vBar h * hab)
    rw [hlin]
    refine ⟨add_nonneg (mul_nonneg ha.le (hu₁.1 h dy).1) (mul_nonneg hb.le (hu₂.1 h dy).1), ?_⟩
    exact (add_le_add (mul_le_mul_of_nonneg_left (hu₁.1 h dy).2 ha.le)
      (mul_le_mul_of_nonneg_left (hu₂.1 h dy).2 hb.le)).trans_eq (by linear_combination hab)
  · exact abs_convex_combo_le ha.le hb.le hab (hu₁.2.1 h dy) (hu₂.2.1 h dy)
  · have hsum : (∑ dy : {dy : Fin D × Fin Y // dy ∈ clusterDays assign c},
        (a • u₁ + b • u₂) (h, dy)) = a * (∑ dy, u₁ (h, dy)) + b * (∑ dy, u₂ (h, dy)) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, Finset.mul_sum]
    rw [hsum]; exact abs_convex_combo_le ha.le hb.le hab (hu₁.2.2.1 h) (hu₂.2.2.1 h)
  · have hdiff : (a • u₁ + b • u₂) (h, dy) - (a • u₁ + b • u₂) (⟨h.val - 1, by omega⟩, dy) =
        a * (u₁ (h, dy) - u₁ (⟨h.val - 1, by omega⟩, dy)) +
          b * (u₂ (h, dy) - u₂ (⟨h.val - 1, by omega⟩, dy)) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hdiff]; exact abs_convex_combo_le ha.le hb.le hab (hu₁.2.2.2 h hh dy) (hu₂.2.2.2 h hh dy)

/-- `budgetUncertaintySet` is convex. -/
theorem convex_budgetUncertaintySet {H D Y k : ℕ} (assign : ClusterAssignment D Y k) (c : Fin k)
    (vBar σ σDelta : Fin H → ℝ) (ρ Γ Δ : ℝ) :
    Convex ℝ (budgetUncertaintySet assign c vBar σ σDelta ρ Γ Δ) := by
  refine (convex_cltUncertaintySet assign c vBar σ σDelta ρ Γ Δ).inter ?_
  rw [convex_iff_forall_pos]; intro u₁ hu₁ u₂ hu₂ a b ha hb _ idx
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha.le (hu₁ idx))
    (mul_nonpos_of_nonneg_of_nonpos hb.le (hu₂ idx))

private lemma isClosed_cltUncertaintySet {H D Y k : ℕ} (assign : ClusterAssignment D Y k)
    (c : Fin k) (vBar σ σDelta : Fin H → ℝ) (ρ Γ Δ : ℝ) :
    IsClosed (cltUncertaintySet assign c vBar σ σDelta ρ Γ Δ) := by
  let S₁ : Set (ClusterPerturbIdx H D Y k assign c → ℝ) :=
    ⋂ h : Fin H, ⋂ dy, {u | 0 ≤ vBar h + u (h, dy)} ∩ {u | vBar h + u (h, dy) ≤ 1}
  let S₂ : Set (ClusterPerturbIdx H D Y k assign c → ℝ) :=
    ⋂ h : Fin H, ⋂ dy, {u | |u (h, dy)| ≤ ρ * σ h}
  let S₃ : Set (ClusterPerturbIdx H D Y k assign c → ℝ) :=
    ⋂ h : Fin H, {u | |∑ dy, u (h, dy)| ≤ Γ * σ h * Real.sqrt ((clusterDays assign c).card : ℝ)}
  let S₄ : Set (ClusterPerturbIdx H D Y k assign c → ℝ) :=
    ⋂ h : Fin H, ⋂ hh : 0 < h.val, ⋂ dy,
      {u | |u (h, dy) - u (⟨h.val - 1, by omega⟩, dy)| ≤ Δ * σDelta h}
  have heq : cltUncertaintySet assign c vBar σ σDelta ρ Γ Δ = (S₁ ∩ S₂) ∩ (S₃ ∩ S₄) := by
    ext u; simp only [mem_cltUncertaintySet_iff, S₁, S₂, S₃, S₄, Set.mem_inter_iff, Set.mem_iInter]
    exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩,
      fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨h1, h2, h3, h4⟩⟩
  rw [heq]
  exact ((isClosed_iInter fun h ↦ isClosed_iInter fun dy ↦
      (isClosed_le continuous_const (continuous_const.add (continuous_apply (h, dy)))).inter
        (isClosed_le (continuous_const.add (continuous_apply (h, dy))) continuous_const)).inter
    (isClosed_iInter fun h ↦ isClosed_iInter fun dy ↦
      isClosed_le (continuous_abs.comp (continuous_apply (h, dy))) continuous_const)).inter
    ((isClosed_iInter fun h ↦ isClosed_le (continuous_abs.comp
      (continuous_sum_real _ fun dy _ ↦ continuous_apply (h, dy))) continuous_const).inter
    (isClosed_iInter fun h ↦ isClosed_iInter fun hh ↦ isClosed_iInter fun dy ↦
      isClosed_le (continuous_abs.comp ((continuous_apply (h, dy)).sub
        (continuous_apply ((⟨h.val - 1, by omega⟩ : Fin H), dy)))) continuous_const))

/-- `cltUncertaintySet` is compact. -/
theorem isCompact_cltUncertaintySet {H D Y k : ℕ} (assign : ClusterAssignment D Y k) (c : Fin k)
    (vBar σ σDelta : Fin H → ℝ) (ρ Γ Δ : ℝ) :
    IsCompact (cltUncertaintySet assign c vBar σ σDelta ρ Γ Δ) := by
  have hsub : cltUncertaintySet assign c vBar σ σDelta ρ Γ Δ ⊆
      Set.univ.pi fun idx : ClusterPerturbIdx H D Y k assign c ↦
        Set.Icc (-vBar idx.1) (1 - vBar idx.1) := fun u hu ⟨h, dy⟩ _ ↦ by
    have hb := ((mem_cltUncertaintySet_iff assign c vBar σ σDelta ρ Γ Δ u).mp hu).1 h dy
    exact ⟨by linarith, by linarith⟩
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset
    (isClosed_cltUncertaintySet assign c vBar σ σDelta ρ Γ Δ) hsub

/-- `budgetUncertaintySet` is compact. -/
theorem isCompact_budgetUncertaintySet {H D Y k : ℕ} (assign : ClusterAssignment D Y k) (c : Fin k)
    (vBar σ σDelta : Fin H → ℝ) (ρ Γ Δ : ℝ) :
    IsCompact (budgetUncertaintySet assign c vBar σ σDelta ρ Γ Δ) := by
  have heq : {u : ClusterPerturbIdx H D Y k assign c → ℝ | ∀ idx, u idx ≤ 0} =
      ⋂ idx : ClusterPerturbIdx H D Y k assign c, {u | u idx ≤ 0} := by ext u; simp
  refine (isCompact_cltUncertaintySet assign c vBar σ σDelta ρ Γ Δ).inter_right ?_
  rw [heq]; exact isClosed_iInter fun idx ↦ isClosed_le (continuous_apply idx) continuous_const

/-! ### Constraint aggregation and exactness -/

/-- Full constraint-wise robust energy balance. -/
def FullRobustFeasible {H D Y k : ℕ} (assign : ClusterAssignment D Y k)
    (vBarSolar vBarWind : Fin k → Fin H → ℝ)
    (uSetSolar uSetWind : ∀ c : Fin k, Set (ClusterPerturbIdx H D Y k assign c → ℝ))
    (V : StrategicVars H D Y) : Prop :=
  ∀ (h : Fin H) (d : Fin D) (y : Fin Y),
    let dy : {p : Fin D × Fin Y // p ∈ clusterDays assign (assign (d, y))} :=
      ⟨(d, y), (mem_clusterDays_iff assign (assign (d, y)) (d, y)).mpr rfl⟩
    ∀ uS ∈ uSetSolar (assign (d, y)), ∀ uW ∈ uSetWind (assign (d, y)),
      (vBarSolar (assign (d, y)) h + uS (h, dy)) * V.K .solar +
        (vBarWind (assign (d, y)) h + uW (h, dy)) * V.K .wind ≥
      ∑ i ∈ outflowSet, V.x i (globalTime (intraYearTime h d) y)

/-- Nominal hourly energy balance. -/
def NominalHourlyFeasible {H D Y k : ℕ} (assign : ClusterAssignment D Y k)
    (vBarSolar vBarWind : Fin k → Fin H → ℝ) (V : StrategicVars H D Y) : Prop :=
  ∀ (h : Fin H) (d : Fin D) (y : Fin Y),
    vBarSolar (assign (d, y)) h * V.K .solar + vBarWind (assign (d, y)) h * V.K .wind ≥
      ∑ i ∈ outflowSet, V.x i (globalTime (intraYearTime h d) y)

/-- Worst-case aggregated energy balance paired with nominal hourly feasibility. -/
def AggregatedWorstCaseFeasible {H D Y k : ℕ} (assign : ClusterAssignment D Y k)
    (vBarSolar vBarWind : Fin k → Fin H → ℝ)
    (uSetSolar uSetWind : ∀ c : Fin k, Set (ClusterPerturbIdx H D Y k assign c → ℝ))
    (V : StrategicVars H D Y) : Prop :=
  NominalHourlyFeasible assign vBarSolar vBarWind V ∧
  ∀ c : Fin k,
    ((clusterDays assign c).card : ℝ) *
      ∑ h : Fin H, (vBarSolar c h * V.K .solar + vBarWind c h * V.K .wind) +
    (⨅ uS : uSetSolar c, ∑ h : Fin H, ∑ dy, uS.1 (h, dy) * V.K .solar) +
    (⨅ uW : uSetWind c, ∑ h : Fin H, ∑ dy, uW.1 (h, dy) * V.K .wind) ≥
    ∑ h : Fin H, ∑ dy : {dy : Fin D × Fin Y // dy ∈ clusterDays assign c},
      ∑ i ∈ outflowSet, V.x i (globalTime (intraYearTime h dy.1.1) dy.1.2)

/-- Minimizer predicate for the total cluster perturbation `\sum_{h,(d,y)} u^{h,d,y}`. -/
def IsClusterPerturbMinimizer {H D Y k : ℕ} (assign : ClusterAssignment D Y k) (c : Fin k)
    (U : Set (ClusterPerturbIdx H D Y k assign c → ℝ))
    (uHat : ClusterPerturbIdx H D Y k assign c → ℝ) : Prop :=
  uHat ∈ U ∧ IsMinOn (fun u ↦ ∑ h : Fin H, ∑ dy, u (h, dy)) U uHat

/-- Robust counterpart of the aggregated formulation using cluster minimizers `\hat{u}^c`. -/
def AggregatedRCFeasible {H D Y k : ℕ} (assign : ClusterAssignment D Y k)
    (vBarSolar vBarWind : Fin k → Fin H → ℝ)
    (uHatSolar uHatWind : ∀ c : Fin k, ClusterPerturbIdx H D Y k assign c → ℝ)
    (V : StrategicVars H D Y) : Prop :=
  NominalHourlyFeasible assign vBarSolar vBarWind V ∧
  ∀ c : Fin k,
    ((clusterDays assign c).card : ℝ) *
      ∑ h : Fin H, (vBarSolar c h * V.K .solar + vBarWind c h * V.K .wind) +
    ∑ h : Fin H, ∑ dy, (uHatSolar c (h, dy) * V.K .solar + uHatWind c (h, dy) * V.K .wind) ≥
    ∑ h : Fin H, ∑ dy : {dy : Fin D × Fin Y // dy ∈ clusterDays assign c},
      ∑ i ∈ outflowSet, V.x i (globalTime (intraYearTime h dy.1.1) dy.1.2)

/-- Conservative closed-form approximation of the aggregated robust counterpart. -/
def ConservativeAggFeasible {H D Y k : ℕ} (assign : ClusterAssignment D Y k)
    (vBarSolar vBarWind σSolar σWind : Fin k → Fin H → ℝ) (Γ : ℝ)
    (V : StrategicVars H D Y) : Prop :=
  NominalHourlyFeasible assign vBarSolar vBarWind V ∧
  ∀ c : Fin k,
    ((clusterDays assign c).card : ℝ) *
      ∑ h : Fin H, (vBarSolar c h * V.K .solar + vBarWind c h * V.K .wind) -
    Γ * Real.sqrt ((clusterDays assign c).card : ℝ) *
      ∑ h : Fin H, (σSolar c h * V.K .solar + σWind c h * V.K .wind) ≥
    ∑ h : Fin H, ∑ dy : {dy : Fin D × Fin Y // dy ∈ clusterDays assign c},
      ∑ i ∈ outflowSet, V.x i (globalTime (intraYearTime h dy.1.1) dy.1.2)

lemma FullRobustFeasible_def {H D Y k : ℕ} (assign : ClusterAssignment D Y k)
    (vBarSolar vBarWind : Fin k → Fin H → ℝ)
    (uSetSolar uSetWind : ∀ c : Fin k, Set (ClusterPerturbIdx H D Y k assign c → ℝ))
    (V : StrategicVars H D Y) :
    FullRobustFeasible assign vBarSolar vBarWind uSetSolar uSetWind V ↔
      ∀ (h : Fin H) (d : Fin D) (y : Fin Y),
        let dy : {p : Fin D × Fin Y // p ∈ clusterDays assign (assign (d, y))} :=
          ⟨(d, y), (mem_clusterDays_iff assign (assign (d, y)) (d, y)).mpr rfl⟩
        ∀ uS ∈ uSetSolar (assign (d, y)), ∀ uW ∈ uSetWind (assign (d, y)),
          (vBarSolar (assign (d, y)) h + uS (h, dy)) * V.K .solar +
            (vBarWind (assign (d, y)) h + uW (h, dy)) * V.K .wind ≥
          ∑ i ∈ outflowSet, V.x i (globalTime (intraYearTime h d) y) :=
  (Iff.rfl : FullRobustFeasible assign vBarSolar vBarWind uSetSolar uSetWind V ↔ _)

lemma NominalHourlyFeasible_def {H D Y k : ℕ} (assign : ClusterAssignment D Y k)
    (vBarSolar vBarWind : Fin k → Fin H → ℝ) (V : StrategicVars H D Y) :
    NominalHourlyFeasible assign vBarSolar vBarWind V ↔
      ∀ (h : Fin H) (d : Fin D) (y : Fin Y),
        vBarSolar (assign (d, y)) h * V.K .solar + vBarWind (assign (d, y)) h * V.K .wind ≥
          ∑ i ∈ outflowSet, V.x i (globalTime (intraYearTime h d) y) :=
  (Iff.rfl : NominalHourlyFeasible assign vBarSolar vBarWind V ↔ _)

lemma AggregatedWorstCaseFeasible_def {H D Y k : ℕ} (assign : ClusterAssignment D Y k)
    (vBarSolar vBarWind : Fin k → Fin H → ℝ)
    (uSetSolar uSetWind : ∀ c : Fin k, Set (ClusterPerturbIdx H D Y k assign c → ℝ))
    (V : StrategicVars H D Y) :
    AggregatedWorstCaseFeasible assign vBarSolar vBarWind uSetSolar uSetWind V ↔
      NominalHourlyFeasible assign vBarSolar vBarWind V ∧
      ∀ c : Fin k,
        ((clusterDays assign c).card : ℝ) *
          ∑ h : Fin H, (vBarSolar c h * V.K .solar + vBarWind c h * V.K .wind) +
        (⨅ uS : uSetSolar c, ∑ h : Fin H, ∑ dy, uS.1 (h, dy) * V.K .solar) +
        (⨅ uW : uSetWind c, ∑ h : Fin H, ∑ dy, uW.1 (h, dy) * V.K .wind) ≥
        ∑ h : Fin H, ∑ dy : {dy : Fin D × Fin Y // dy ∈ clusterDays assign c},
          ∑ i ∈ outflowSet, V.x i (globalTime (intraYearTime h dy.1.1) dy.1.2) :=
  (Iff.rfl : AggregatedWorstCaseFeasible assign vBarSolar vBarWind uSetSolar uSetWind V ↔ _)

lemma IsClusterPerturbMinimizer_def {H D Y k : ℕ} (assign : ClusterAssignment D Y k) (c : Fin k)
    (U : Set (ClusterPerturbIdx H D Y k assign c → ℝ))
    (uHat : ClusterPerturbIdx H D Y k assign c → ℝ) :
    IsClusterPerturbMinimizer assign c U uHat ↔
      uHat ∈ U ∧ IsMinOn (fun u ↦ ∑ h : Fin H, ∑ dy, u (h, dy)) U uHat :=
  (Iff.rfl : IsClusterPerturbMinimizer assign c U uHat ↔ _)

lemma AggregatedRCFeasible_def {H D Y k : ℕ} (assign : ClusterAssignment D Y k)
    (vBarSolar vBarWind : Fin k → Fin H → ℝ)
    (uHatSolar uHatWind : ∀ c : Fin k, ClusterPerturbIdx H D Y k assign c → ℝ)
    (V : StrategicVars H D Y) :
    AggregatedRCFeasible assign vBarSolar vBarWind uHatSolar uHatWind V ↔
      NominalHourlyFeasible assign vBarSolar vBarWind V ∧
      ∀ c : Fin k,
        ((clusterDays assign c).card : ℝ) *
          ∑ h : Fin H, (vBarSolar c h * V.K .solar + vBarWind c h * V.K .wind) +
        ∑ h : Fin H, ∑ dy, (uHatSolar c (h, dy) * V.K .solar + uHatWind c (h, dy) * V.K .wind) ≥
        ∑ h : Fin H, ∑ dy : {dy : Fin D × Fin Y // dy ∈ clusterDays assign c},
          ∑ i ∈ outflowSet, V.x i (globalTime (intraYearTime h dy.1.1) dy.1.2) :=
  (Iff.rfl : AggregatedRCFeasible assign vBarSolar vBarWind uHatSolar uHatWind V ↔ _)

lemma ConservativeAggFeasible_def {H D Y k : ℕ} (assign : ClusterAssignment D Y k)
    (vBarSolar vBarWind σSolar σWind : Fin k → Fin H → ℝ) (Γ : ℝ)
    (V : StrategicVars H D Y) :
    ConservativeAggFeasible assign vBarSolar vBarWind σSolar σWind Γ V ↔
      NominalHourlyFeasible assign vBarSolar vBarWind V ∧
      ∀ c : Fin k,
        ((clusterDays assign c).card : ℝ) *
          ∑ h : Fin H, (vBarSolar c h * V.K .solar + vBarWind c h * V.K .wind) -
        Γ * Real.sqrt ((clusterDays assign c).card : ℝ) *
          ∑ h : Fin H, (σSolar c h * V.K .solar + σWind c h * V.K .wind) ≥
        ∑ h : Fin H, ∑ dy : {dy : Fin D × Fin Y // dy ∈ clusterDays assign c},
          ∑ i ∈ outflowSet, V.x i (globalTime (intraYearTime h dy.1.1) dy.1.2) :=
  (Iff.rfl : ConservativeAggFeasible assign vBarSolar vBarWind σSolar σWind Γ V ↔ _)

/-- Whenever a compact uncertainty set `U` is nonempty, an adversarial perturbation minimizer
`\hat{\boldsymbol{u}}^c` exists. -/
theorem exists_isClusterPerturbMinimizer {H D Y k : ℕ} (assign : ClusterAssignment D Y k)
    (c : Fin k) {U : Set (ClusterPerturbIdx H D Y k assign c → ℝ)}
    (hcomp : IsCompact U) (hne : U.Nonempty) :
    ∃ uHat, IsClusterPerturbMinimizer assign c U uHat :=
  hcomp.exists_isMinOn hne
    (continuous_sum_real _ fun h _ ↦ continuous_sum_real _ fun dy _ ↦
      continuous_apply (h, dy)).continuousOn

private lemma ciInf_clusterPerturb_mul_eq {H D Y k : ℕ} (assign : ClusterAssignment D Y k)
    (c : Fin k) {U : Set (ClusterPerturbIdx H D Y k assign c → ℝ)}
    {uHat : ClusterPerturbIdx H D Y k assign c → ℝ}
    (hmin : IsClusterPerturbMinimizer assign c U uHat) {K : ℝ} (hK : 0 ≤ K) :
    (⨅ u : U, ∑ h : Fin H, ∑ dy, u.1 (h, dy) * K) = (∑ h : Fin H, ∑ dy, uHat (h, dy)) * K := by
  have : Nonempty U := ⟨⟨uHat, hmin.1⟩⟩
  have hlb : ∀ u : U, (∑ h : Fin H, ∑ dy, uHat (h, dy)) * K ≤
      ∑ h : Fin H, ∑ dy, u.1 (h, dy) * K := fun u ↦ by
    simp only [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (hmin.2 u.2) hK
  refine le_antisymm ?_ (le_ciInf hlb)
  exact (ciInf_le ⟨_, Set.forall_mem_range.mpr hlb⟩ ⟨uHat, hmin.1⟩).trans_eq
    (by simp only [Finset.sum_mul])

/-- For `K_s, K_w \ge 0`, the worst-case aggregated formulation is equivalent to the robust
counterpart evaluated at the minimizers `\hat{\boldsymbol{u}}^c_s, \hat{\boldsymbol{u}}^c_w`. -/
theorem aggregatedWorstCase_iff_aggregatedRC {H D Y k : ℕ} (assign : ClusterAssignment D Y k)
    (vBarSolar vBarWind : Fin k → Fin H → ℝ)
    (uSetSolar uSetWind : ∀ c : Fin k, Set (ClusterPerturbIdx H D Y k assign c → ℝ))
    (uHatSolar uHatWind : ∀ c : Fin k, ClusterPerturbIdx H D Y k assign c → ℝ)
    (hMinS : ∀ c, IsClusterPerturbMinimizer assign c (uSetSolar c) (uHatSolar c))
    (hMinW : ∀ c, IsClusterPerturbMinimizer assign c (uSetWind c) (uHatWind c))
    {V : StrategicVars H D Y} (hKs : 0 ≤ V.K .solar) (hKw : 0 ≤ V.K .wind) :
    AggregatedWorstCaseFeasible assign vBarSolar vBarWind uSetSolar uSetWind V ↔
      AggregatedRCFeasible assign vBarSolar vBarWind uHatSolar uHatWind V := by
  refine and_congr_right fun _ ↦ forall_congr' fun c ↦ ?_
  rw [ciInf_clusterPerturb_mul_eq assign c (hMinS c) hKs,
    ciInf_clusterPerturb_mul_eq assign c (hMinW c) hKw]
  have hsum : ∑ h : Fin H, ∑ dy, (uHatSolar c (h, dy) * V.K .solar +
        uHatWind c (h, dy) * V.K .wind) =
      (∑ h : Fin H, ∑ dy, uHatSolar c (h, dy)) * V.K .solar +
      (∑ h : Fin H, ∑ dy, uHatWind c (h, dy)) * V.K .wind := by
    simp only [Finset.sum_add_distrib, Finset.sum_mul]
  rw [hsum, add_assoc]

/-- When `\hat{\boldsymbol{u}}^c_s, \hat{\boldsymbol{u}}^c_w` lie in the CLT uncertainty sets and
`K_s, K_w \ge 0`, the closed-form approximation is a conservative inner approximation of the
aggregated robust counterpart. -/
theorem aggregatedRC_of_conservativeAgg {H D Y k : ℕ} (assign : ClusterAssignment D Y k)
    (vBarSolar vBarWind σSolar σWind σDeltaSolar σDeltaWind : Fin k → Fin H → ℝ) (ρ Γ Δ : ℝ)
    (uHatSolar uHatWind : ∀ c : Fin k, ClusterPerturbIdx H D Y k assign c → ℝ)
    (huS : ∀ c, uHatSolar c ∈
      cltUncertaintySet assign c (vBarSolar c) (σSolar c) (σDeltaSolar c) ρ Γ Δ)
    (huW : ∀ c, uHatWind c ∈
      cltUncertaintySet assign c (vBarWind c) (σWind c) (σDeltaWind c) ρ Γ Δ)
    {V : StrategicVars H D Y} (hKs : 0 ≤ V.K .solar) (hKw : 0 ≤ V.K .wind)
    (hcons : ConservativeAggFeasible assign vBarSolar vBarWind σSolar σWind Γ V) :
    AggregatedRCFeasible assign vBarSolar vBarWind uHatSolar uHatWind V := by
  refine ⟨hcons.1, fun c ↦ ?_⟩
  have hdiff : -((Γ * Real.sqrt ((clusterDays assign c).card : ℝ)) *
        ∑ h : Fin H, (σSolar c h * V.K .solar + σWind c h * V.K .wind)) ≤
      ∑ h : Fin H, ∑ dy, (uHatSolar c (h, dy) * V.K .solar + uHatWind c (h, dy) * V.K .wind) := by
    calc -((Γ * Real.sqrt ((clusterDays assign c).card : ℝ)) *
            ∑ h : Fin H, (σSolar c h * V.K .solar + σWind c h * V.K .wind))
        = ∑ h : Fin H,
            (-(Γ * σSolar c h * Real.sqrt ((clusterDays assign c).card : ℝ)) * V.K .solar +
             -(Γ * σWind c h * Real.sqrt ((clusterDays assign c).card : ℝ)) * V.K .wind) := by
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ ∑ h : Fin H, ((∑ dy, uHatSolar c (h, dy)) * V.K .solar +
            (∑ dy, uHatWind c (h, dy)) * V.K .wind) :=
          Finset.sum_le_sum fun h _ ↦ add_le_add
            (mul_le_mul_of_nonneg_right (neg_le_of_abs_le ((huS c).2.2.1 h)) hKs)
            (mul_le_mul_of_nonneg_right (neg_le_of_abs_le ((huW c).2.2.1 h)) hKw)
      _ = ∑ h : Fin H, ∑ dy, (uHatSolar c (h, dy) * V.K .solar +
            uHatWind c (h, dy) * V.K .wind) := by
          simp only [Finset.sum_add_distrib, Finset.sum_mul]
  linarith [hcons.2 c]

private lemma abs_min_zero_le (a : ℝ) : |min a 0| ≤ |a| := by
  rcases le_total a 0 with ha | ha <;> [rw [min_eq_left ha];
    (rw [min_eq_right ha, abs_zero]; exact abs_nonneg a)]

private lemma abs_min_zero_sub_le (a b : ℝ) : |min a 0 - min b 0| ≤ |a - b| := by
  rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
  · rw [min_eq_left ha, min_eq_left hb]
  · rw [min_eq_left ha, min_eq_right hb, sub_zero, abs_of_nonpos ha, abs_of_nonpos (by linarith)]
    linarith
  · rw [min_eq_right ha, min_eq_left hb, zero_sub, abs_neg, abs_of_nonpos hb,
      abs_of_nonneg (by linarith)]; linarith
  · rw [min_eq_right ha, min_eq_right hb, sub_self, abs_zero]; exact abs_nonneg _

/-- Any minimizer `\hat{\boldsymbol{u}}^c` of `\sum_{h,(d,y)} u^{h,d,y}` over
`cltUncertaintySet` has nonpositive hourly cluster sum at every hour `h`, proved by
day-averaging and nonpositive clamping `ũ^{h,d,y} = \min(\bar{u}^h, 0)`. -/
theorem hourly_sum_nonpos_of_clt_minimizer {H D Y k : ℕ} (assign : ClusterAssignment D Y k)
    (c : Fin k) {vBar : Fin H → ℝ} (hv0 : ∀ h, 0 ≤ vBar h) (hv1 : ∀ h, vBar h ≤ 1)
    {σ σDelta : Fin H → ℝ} {ρ Γ Δ : ℝ} {uHat : ClusterPerturbIdx H D Y k assign c → ℝ}
    (hmin : IsClusterPerturbMinimizer assign c
      (cltUncertaintySet assign c vBar σ σDelta ρ Γ Δ) uHat) (h : Fin H) :
    ∑ dy : {dy : Fin D × Fin Y // dy ∈ clusterDays assign c}, uHat (h, dy) ≤ 0 := by
  by_cases hne : Nonempty {dy : Fin D × Fin Y // dy ∈ clusterDays assign c}
  · set Nc : ℝ := ((clusterDays assign c).card : ℝ)
    have hNc_pos : 0 < Nc := Nat.cast_pos.mpr (by rw [← Fintype.card_coe]; exact Fintype.card_pos)
    have hNc_ne : Nc ≠ 0 := hNc_pos.ne'
    have hsum_const : ∀ (x : ℝ),
        (∑ _dy : {dy : Fin D × Fin Y // dy ∈ clusterDays assign c}, x) = Nc * x :=
      fun x ↦ by simp [Nc]
    let uBar : Fin H → ℝ := fun t ↦ (∑ dy, uHat (t, dy)) / Nc
    let uTil : ClusterPerturbIdx H D Y k assign c → ℝ := fun idx ↦ min (uBar idx.1) 0
    have huBar_box : ∀ t, 0 ≤ vBar t + uBar t ∧ vBar t + uBar t ≤ 1 := fun t ↦ by
      have hrew : vBar t + uBar t = (∑ dy, (vBar t + uHat (t, dy))) / Nc := by
        rw [Finset.sum_add_distrib, hsum_const, add_div, mul_div_cancel_left₀ _ hNc_ne]
      rw [hrew]
      refine ⟨div_nonneg (Finset.sum_nonneg fun dy _ ↦ (hmin.1.1 t dy).1) hNc_pos.le,
        (div_le_one hNc_pos).mpr ?_⟩
      exact (Finset.sum_le_sum fun dy _ ↦ (hmin.1.1 t dy).2).trans_eq (by simp [Nc])
    have huBar_abs : ∀ t, |uBar t| ≤ ρ * σ t := fun t ↦ by
      rw [abs_div, abs_of_pos hNc_pos, div_le_iff₀ hNc_pos]
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun dy _ ↦ hmin.1.2.1 t dy).trans_eq (by rw [hsum_const, mul_comm]))
    have huBar_diff : ∀ (t : Fin H) (ht : 0 < t.val),
        |uBar t - uBar ⟨t.val - 1, by omega⟩| ≤ Δ * σDelta t := fun t ht ↦ by
      have hrew : uBar t - uBar ⟨t.val - 1, by omega⟩ =
          (∑ dy, (uHat (t, dy) - uHat (⟨t.val - 1, by omega⟩, dy))) / Nc := by
        simp only [uBar, ← sub_div, Finset.sum_sub_distrib]
      rw [hrew, abs_div, abs_of_pos hNc_pos, div_le_iff₀ hNc_pos]
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun dy _ ↦ hmin.1.2.2.2 t ht dy).trans_eq
          (by rw [hsum_const, mul_comm]))
    have huTil_mem : uTil ∈ cltUncertaintySet assign c vBar σ σDelta ρ Γ Δ := by
      rw [mem_cltUncertaintySet_iff]
      refine ⟨fun t _ ↦ ?_, fun t _ ↦ (abs_min_zero_le _).trans (huBar_abs t), fun t ↦ ?_,
        fun t ht _ ↦ (abs_min_zero_sub_le _ _).trans (huBar_diff t ht)⟩
      · dsimp only [uTil]; rcases le_total (uBar t) 0 with hle | hgt
        · rw [min_eq_left hle]; exact huBar_box t
        · rw [min_eq_right hgt, add_zero]; exact ⟨hv0 t, hv1 t⟩
      · dsimp only [uTil]; rw [hsum_const, abs_mul, abs_of_pos hNc_pos]
        calc Nc * |min (uBar t) 0|
            ≤ Nc * |uBar t| := mul_le_mul_of_nonneg_left (abs_min_zero_le _) hNc_pos.le
          _ = |∑ dy, uHat (t, dy)| := by
              simp only [uBar, abs_div, abs_of_pos hNc_pos, mul_div_cancel₀ _ hNc_ne]
          _ ≤ Γ * σ t * Real.sqrt ((clusterDays assign c).card : ℝ) := hmin.1.2.2.1 t
    by_contra hpos; push Not at hpos
    have hle_all : ∀ t : Fin H, (∑ dy, uTil (t, dy)) ≤ ∑ dy, uHat (t, dy) := fun t ↦ by
      dsimp only [uTil]; rw [hsum_const]
      exact (mul_le_mul_of_nonneg_left (min_le_left _ _) hNc_pos.le).trans_eq
        (mul_div_cancel₀ _ hNc_ne)
    have hlt_h : (∑ dy, uTil (h, dy)) < ∑ dy, uHat (h, dy) := by
      dsimp only [uTil]; rw [hsum_const, min_eq_right (div_pos hpos hNc_pos).le, mul_zero]
      exact hpos
    exact not_le_of_gt (Finset.sum_lt_sum (fun t _ ↦ hle_all t) ⟨h, Finset.mem_univ h, hlt_h⟩)
      (hmin.2 huTil_mem)
  · rw [not_nonempty_iff] at hne; simp

/-- Exactness of conservative constraint aggregation: whenever centroids lie in `[0, 1]`,
`K_s, K_w \ge 0`, and the CLT minimizers attain the hourly aggregate bound at every hour `h`,
the conservative approximation is exact (`AggregatedRCFeasible ↔ ConservativeAggFeasible`). -/
theorem conservativeAgg_exact_of_clt_tight {H D Y k : ℕ} (assign : ClusterAssignment D Y k)
    {vBarSolar vBarWind σSolar σWind σDeltaSolar σDeltaWind : Fin k → Fin H → ℝ}
    (hvS0 : ∀ c h, 0 ≤ vBarSolar c h) (hvS1 : ∀ c h, vBarSolar c h ≤ 1)
    (hvW0 : ∀ c h, 0 ≤ vBarWind c h) (hvW1 : ∀ c h, vBarWind c h ≤ 1) {ρ Γ Δ : ℝ}
    {uHatSolar uHatWind : ∀ c : Fin k, ClusterPerturbIdx H D Y k assign c → ℝ}
    (hMinS : ∀ c, IsClusterPerturbMinimizer assign c
      (cltUncertaintySet assign c (vBarSolar c) (σSolar c) (σDeltaSolar c) ρ Γ Δ) (uHatSolar c))
    (hMinW : ∀ c, IsClusterPerturbMinimizer assign c
      (cltUncertaintySet assign c (vBarWind c) (σWind c) (σDeltaWind c) ρ Γ Δ) (uHatWind c))
    (hTightS : ∀ c (h : Fin H), |∑ dy, uHatSolar c (h, dy)| =
      Γ * σSolar c h * Real.sqrt ((clusterDays assign c).card : ℝ))
    (hTightW : ∀ c (h : Fin H), |∑ dy, uHatWind c (h, dy)| =
      Γ * σWind c h * Real.sqrt ((clusterDays assign c).card : ℝ))
    {V : StrategicVars H D Y} (hKs : 0 ≤ V.K .solar) (hKw : 0 ≤ V.K .wind) :
    AggregatedRCFeasible assign vBarSolar vBarWind uHatSolar uHatWind V ↔
      ConservativeAggFeasible assign vBarSolar vBarWind σSolar σWind Γ V := by
  refine ⟨fun hrc ↦ ⟨hrc.1, fun c ↦ ?_⟩,
    aggregatedRC_of_conservativeAgg assign vBarSolar vBarWind σSolar σWind σDeltaSolar σDeltaWind
      ρ Γ Δ uHatSolar uHatWind (fun c ↦ (hMinS c).1) (fun c ↦ (hMinW c).1) hKs hKw⟩
  have hS_eq : ∀ h : Fin H, ∑ dy, uHatSolar c (h, dy) =
      -(Γ * σSolar c h * Real.sqrt ((clusterDays assign c).card : ℝ)) := fun h ↦ by
    have hnp := hourly_sum_nonpos_of_clt_minimizer assign c (hvS0 c) (hvS1 c) (hMinS c) h
    linarith [abs_of_nonpos hnp, hTightS c h]
  have hW_eq : ∀ h : Fin H, ∑ dy, uHatWind c (h, dy) =
      -(Γ * σWind c h * Real.sqrt ((clusterDays assign c).card : ℝ)) := fun h ↦ by
    have hnp := hourly_sum_nonpos_of_clt_minimizer assign c (hvW0 c) (hvW1 c) (hMinW c) h
    linarith [abs_of_nonpos hnp, hTightW c h]
  have hlhs : ∑ h : Fin H, ∑ dy, (uHatSolar c (h, dy) * V.K .solar +
        uHatWind c (h, dy) * V.K .wind) =
      -((Γ * Real.sqrt ((clusterDays assign c).card : ℝ)) *
        ∑ h : Fin H, (σSolar c h * V.K .solar + σWind c h * V.K .wind)) := by
    calc ∑ h : Fin H, ∑ dy, (uHatSolar c (h, dy) * V.K .solar + uHatWind c (h, dy) * V.K .wind)
        = ∑ h : Fin H, ((∑ dy, uHatSolar c (h, dy)) * V.K .solar +
            (∑ dy, uHatWind c (h, dy)) * V.K .wind) := by
          simp only [Finset.sum_add_distrib, Finset.sum_mul]
      _ = -((Γ * Real.sqrt ((clusterDays assign c).card : ℝ)) *
            ∑ h : Fin H, (σSolar c h * V.K .solar + σWind c h * V.K .wind)) := by
          simp only [hS_eq, hW_eq, Finset.mul_sum, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith [hrc.2 c]

/-! ### Robustness hierarchy -/

/-- Single worst-case adversarial scenario energy balance. -/
def OneWorstCaseFeasible {H D Y k : ℕ} (assign : ClusterAssignment D Y k)
    (vBarSolar vBarWind : Fin k → Fin H → ℝ)
    (uHatSolar uHatWind : ∀ c : Fin k, ClusterPerturbIdx H D Y k assign c → ℝ)
    (V : StrategicVars H D Y) : Prop :=
  ∀ (h : Fin H) (d : Fin D) (y : Fin Y),
    let dy : {p : Fin D × Fin Y // p ∈ clusterDays assign (assign (d, y))} :=
      ⟨(d, y), (mem_clusterDays_iff assign (assign (d, y)) (d, y)).mpr rfl⟩
    (vBarSolar (assign (d, y)) h + uHatSolar (assign (d, y)) (h, dy)) * V.K .solar +
      (vBarWind (assign (d, y)) h + uHatWind (assign (d, y)) (h, dy)) * V.K .wind ≥
    ∑ i ∈ outflowSet, V.x i (globalTime (intraYearTime h d) y)

lemma OneWorstCaseFeasible_def {H D Y k : ℕ} (assign : ClusterAssignment D Y k)
    (vBarSolar vBarWind : Fin k → Fin H → ℝ)
    (uHatSolar uHatWind : ∀ c : Fin k, ClusterPerturbIdx H D Y k assign c → ℝ)
    (V : StrategicVars H D Y) :
    OneWorstCaseFeasible assign vBarSolar vBarWind uHatSolar uHatWind V ↔
      ∀ (h : Fin H) (d : Fin D) (y : Fin Y),
        let dy : {p : Fin D × Fin Y // p ∈ clusterDays assign (assign (d, y))} :=
          ⟨(d, y), (mem_clusterDays_iff assign (assign (d, y)) (d, y)).mpr rfl⟩
        (vBarSolar (assign (d, y)) h + uHatSolar (assign (d, y)) (h, dy)) * V.K .solar +
          (vBarWind (assign (d, y)) h + uHatWind (assign (d, y)) (h, dy)) * V.K .wind ≥
        ∑ i ∈ outflowSet, V.x i (globalTime (intraYearTime h d) y) :=
  (Iff.rfl : OneWorstCaseFeasible assign vBarSolar vBarWind uHatSolar uHatWind V ↔ _)

/-- Robustness hierarchy: under the one-sided budget uncertainty set,
`\mathcal{F}_{\mathrm{full}} \subseteq \mathcal{F}_{\mathrm{one}} \subseteq
\mathcal{F}_{\mathrm{agg}}` for any `K_s, K_w \ge 0`. -/
theorem robustness_hierarchy_budget {H D Y k : ℕ} (assign : ClusterAssignment D Y k)
    (vBarSolar vBarWind σSolar σWind σDeltaSolar σDeltaWind : Fin k → Fin H → ℝ) (ρ Γ Δ : ℝ)
    (uHatSolar uHatWind : ∀ c : Fin k, ClusterPerturbIdx H D Y k assign c → ℝ)
    (hMinS : ∀ c, IsClusterPerturbMinimizer assign c
      (budgetUncertaintySet assign c (vBarSolar c) (σSolar c) (σDeltaSolar c) ρ Γ Δ)
      (uHatSolar c))
    (hMinW : ∀ c, IsClusterPerturbMinimizer assign c
      (budgetUncertaintySet assign c (vBarWind c) (σWind c) (σDeltaWind c) ρ Γ Δ)
      (uHatWind c))
    {V : StrategicVars H D Y} (hKs : 0 ≤ V.K .solar) (hKw : 0 ≤ V.K .wind) :
    (FullRobustFeasible assign vBarSolar vBarWind
      (fun c ↦ budgetUncertaintySet assign c (vBarSolar c) (σSolar c) (σDeltaSolar c) ρ Γ Δ)
      (fun c ↦ budgetUncertaintySet assign c (vBarWind c) (σWind c) (σDeltaWind c) ρ Γ Δ) V →
      OneWorstCaseFeasible assign vBarSolar vBarWind uHatSolar uHatWind V) ∧
    (OneWorstCaseFeasible assign vBarSolar vBarWind uHatSolar uHatWind V →
      AggregatedRCFeasible assign vBarSolar vBarWind uHatSolar uHatWind V ∧
      AggregatedWorstCaseFeasible assign vBarSolar vBarWind
        (fun c ↦ budgetUncertaintySet assign c (vBarSolar c) (σSolar c) (σDeltaSolar c) ρ Γ Δ)
        (fun c ↦ budgetUncertaintySet assign c (vBarWind c) (σWind c) (σDeltaWind c) ρ Γ Δ) V) := by
  refine ⟨fun hfull h d y ↦ hfull h d y _ (hMinS _).1 _ (hMinW _).1, fun hone ↦ ?_⟩
  have hnom : NominalHourlyFeasible assign vBarSolar vBarWind V := fun h d y ↦ by
    let dy : {p : Fin D × Fin Y // p ∈ clusterDays assign (assign (d, y))} :=
      ⟨(d, y), (mem_clusterDays_iff assign (assign (d, y)) (d, y)).mpr rfl⟩
    have h1 := hone h d y; dsimp only at h1
    nlinarith [(hMinS (assign (d, y))).1.2 (h, dy), (hMinW (assign (d, y))).1.2 (h, dy)]
  have hrc : AggregatedRCFeasible assign vBarSolar vBarWind uHatSolar uHatWind V := by
    refine ⟨hnom, fun c ↦ ?_⟩
    have hpt : ∀ (h : Fin H) (c' : Fin k) (d : Fin D) (y : Fin Y) (hc : assign (d, y) = c')
        (hmem : (d, y) ∈ clusterDays assign c'),
        ∑ i ∈ outflowSet, V.x i (globalTime (intraYearTime h d) y) ≤
          (vBarSolar c' h + uHatSolar c' (h, ⟨(d, y), hmem⟩)) * V.K .solar +
            (vBarWind c' h + uHatWind c' (h, ⟨(d, y), hmem⟩)) * V.K .wind :=
      fun h _ d y hc _ ↦ by subst hc; exact hone h d y
    have hsum : ∑ h : Fin H, ∑ dy : {dy : Fin D × Fin Y // dy ∈ clusterDays assign c},
          ∑ i ∈ outflowSet, V.x i (globalTime (intraYearTime h dy.1.1) dy.1.2) ≤
        ∑ h : Fin H, ∑ dy, ((vBarSolar c h + uHatSolar c (h, dy)) * V.K .solar +
          (vBarWind c h + uHatWind c (h, dy)) * V.K .wind) :=
      Finset.sum_le_sum fun h _ ↦ Finset.sum_le_sum fun ⟨⟨d, y⟩, hmem⟩ _ ↦
        hpt h c d y ((mem_clusterDays_iff assign c (d, y)).mp hmem) hmem
    have hrew : (∑ h : Fin H, ∑ dy, ((vBarSolar c h + uHatSolar c (h, dy)) * V.K .solar +
          (vBarWind c h + uHatWind c (h, dy)) * V.K .wind)) =
        ((clusterDays assign c).card : ℝ) *
          ∑ h : Fin H, (vBarSolar c h * V.K .solar + vBarWind c h * V.K .wind) +
        ∑ h : Fin H, ∑ dy, (uHatSolar c (h, dy) * V.K .solar + uHatWind c (h, dy) * V.K .wind) := by
      calc ∑ h : Fin H, ∑ dy, ((vBarSolar c h + uHatSolar c (h, dy)) * V.K .solar +
             (vBarWind c h + uHatWind c (h, dy)) * V.K .wind)
          = (∑ h : Fin H, ∑ _dy : {dy : Fin D × Fin Y // dy ∈ clusterDays assign c},
              (vBarSolar c h * V.K .solar + vBarWind c h * V.K .wind)) +
            ∑ h : Fin H, ∑ dy, (uHatSolar c (h, dy) * V.K .solar +
              uHatWind c (h, dy) * V.K .wind) := by
            simp only [add_mul, Finset.sum_add_distrib]; ring
        _ = _ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
              Finset.mul_sum]
    linarith
  exact ⟨hrc, (aggregatedWorstCase_iff_aggregatedRC assign vBarSolar vBarWind _ _
    uHatSolar uHatWind hMinS hMinW hKs hKw).mpr hrc⟩

/-- Under the two-sided CLT uncertainty set without `u \le 0`, `OneWorstCaseFeasible` at cluster
minimizers `\hat{\boldsymbol{u}}^c` need not imply `AggregatedRCFeasible`, because on a two-day
cluster an optimal perturbation can take a positive entry on one day while attaining the negative
CLT aggregate bound across the cluster. -/
theorem exists_clt_hierarchy_violation :
    ∃ (assign : ClusterAssignment 2 1 1)
      (vBarSolar vBarWind σSolar σWind σDeltaSolar σDeltaWind : Fin 1 → Fin 1 → ℝ) (Γ : ℝ)
      (uHatSolar uHatWind : ∀ c : Fin 1, ClusterPerturbIdx 1 2 1 1 assign c → ℝ)
      (V : StrategicVars 1 2 1),
      (∀ c h, 0 ≤ vBarSolar c h ∧ vBarSolar c h ≤ 1) ∧
      (∀ c h, 0 ≤ vBarWind c h ∧ vBarWind c h ≤ 1) ∧ 0 < Γ ∧ 0 ≤ V.K .solar ∧ 0 ≤ V.K .wind ∧
      (∀ c, IsClusterPerturbMinimizer assign c
        (cltUncertaintySet assign c (vBarSolar c) (σSolar c) (σDeltaSolar c) 1 Γ 1)
        (uHatSolar c)) ∧
      (∀ c, IsClusterPerturbMinimizer assign c
        (cltUncertaintySet assign c (vBarWind c) (σWind c) (σDeltaWind c) 1 Γ 1)
        (uHatWind c)) ∧
      OneWorstCaseFeasible assign vBarSolar vBarWind uHatSolar uHatWind V ∧
      ¬ AggregatedRCFeasible assign vBarSolar vBarWind uHatSolar uHatWind V := by
  let assign : ClusterAssignment 2 1 1 := fun _ ↦ 0
  let vBarSolar : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 3 / 4
  let vBarWind : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 0
  let σSolar : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 3 / 4
  let σWind : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 0
  let Γ : ℝ := (2 / 3) / Real.sqrt 2
  let uHatSolar : ∀ c : Fin 1, ClusterPerturbIdx 1 2 1 1 assign c → ℝ :=
    fun _ idx ↦ if idx.2.1.1 = 0 then 1 / 4 else -(3 / 4)
  let uHatWind : ∀ c : Fin 1, ClusterPerturbIdx 1 2 1 1 assign c → ℝ := fun _ _ ↦ 0
  let V : StrategicVars 1 2 1 :=
    { K := fun | .solar => 1 | _ => 0
      x := fun
        | .hb, τ => if τ = globalTime (intraYearTime (0 : Fin 1) (0 : Fin 2)) (0 : Fin 1)
            then 1 else 0
        | _, _ => 0
      w := fun _ _ ↦ 0 }
  have hsqrt2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hdays : clusterDays assign 0 = {(0, 0), (1, 0)} := by
    ext ⟨d, y⟩; fin_cases d <;> fin_cases y <;> simp [clusterDays_def, assign]
  have hcard : (clusterDays assign 0).card = 2 := by rw [hdays]; decide
  have hΓ_calc : Γ * (3 / 4 : ℝ) * Real.sqrt ((clusterDays assign 0).card : ℝ) = 1 / 2 := by
    rw [hcard]; dsimp only [Γ]; rw [show ((2 : ℕ) : ℝ) = 2 by norm_num]
    calc (2 / 3 : ℝ) / Real.sqrt 2 * (3 / 4) * Real.sqrt 2
        = (2 / 3 : ℝ) * (3 / 4) * (Real.sqrt 2 / Real.sqrt 2) := by ring
      _ = 1 / 2 := by rw [div_self hsqrt2_pos.ne']; norm_num
  have hsum_uHatS :
      (∑ dy : {dy : Fin 2 × Fin 1 // dy ∈ clusterDays assign 0}, uHatSolar 0 (0, dy)) =
        -(1 / 2 : ℝ) := by
    let dy0 : {dy : Fin 2 × Fin 1 // dy ∈ clusterDays assign 0} :=
      ⟨(0, 0), by simp [clusterDays_def, assign]⟩
    let dy1 : {dy : Fin 2 × Fin 1 // dy ∈ clusterDays assign 0} :=
      ⟨(1, 0), by simp [clusterDays_def, assign]⟩
    have huniv : (Finset.univ : Finset {dy : Fin 2 × Fin 1 // dy ∈ clusterDays assign 0}) =
        {dy0, dy1} := by ext ⟨⟨d, y⟩, _⟩; fin_cases d <;> fin_cases y <;> simp [dy0, dy1]
    have hne01 : dy0 ≠ dy1 := fun h ↦ absurd (congrArg (fun x ↦ x.1.1) h) (by decide)
    rw [huniv, Finset.sum_pair hne01]; norm_num [uHatSolar, dy0, dy1]
  refine ⟨assign, vBarSolar, vBarWind, σSolar, σWind, σSolar, σWind, Γ, uHatSolar, uHatWind, V,
    fun _ _ ↦ by norm_num [vBarSolar], fun _ _ ↦ by norm_num [vBarWind],
    div_pos (by norm_num) hsqrt2_pos, by norm_num [V], by norm_num [V],
    fun c ↦ ?_, fun c ↦ ?_, ?_, ?_⟩
  · have hc0 : c = 0 := Subsingleton.elim c 0; subst hc0
    refine ⟨?_, fun u hu ↦ ?_⟩
    · rw [mem_cltUncertaintySet_iff]
      refine ⟨fun h dy ↦ ?_, fun h dy ↦ ?_, fun h ↦ ?_, fun _ hh _ ↦ by omega⟩
      · have hh0 : h = 0 := Subsingleton.elim h 0; subst hh0
        by_cases hd : dy.1.1 = 0 <;> simp [vBarSolar, uHatSolar, hd]; norm_num
      · have hh0 : h = 0 := Subsingleton.elim h 0; subst hh0
        by_cases hd : dy.1.1 = 0 <;> simp [σSolar, uHatSolar, hd] <;> norm_num
      · have hh0 : h = 0 := Subsingleton.elim h 0; subst hh0; rw [hsum_uHatS]
        change |-(1 / 2 : ℝ)| ≤ Γ * (3 / 4) * Real.sqrt ((clusterDays assign 0).card : ℝ)
        rw [hΓ_calc]; norm_num
    · have hclt := ((mem_cltUncertaintySet_iff _ _ _ _ _ _ _ _ u).mp hu).2.2.1 0
      change |∑ dy, u (0, dy)| ≤ Γ * (3 / 4) * Real.sqrt ((clusterDays assign 0).card : ℝ) at hclt
      rw [hΓ_calc] at hclt
      change (∑ h : Fin 1, ∑ dy, uHatSolar 0 (h, dy)) ≤ ∑ h : Fin 1, ∑ dy, u (h, dy)
      rw [Fin.sum_univ_one, Fin.sum_univ_one, hsum_uHatS]
      exact neg_le_of_abs_le hclt
  · have hc0 : c = 0 := Subsingleton.elim c 0; subst hc0
    refine ⟨?_, fun u hu ↦ ?_⟩
    · rw [mem_cltUncertaintySet_iff]
      refine ⟨fun _ _ ↦ by norm_num [vBarWind, uHatWind],
        fun _ _ ↦ by norm_num [σWind, uHatWind],
        fun h ↦ by have hh0 : h = 0 := Subsingleton.elim h 0; subst hh0; simp [σWind, uHatWind],
        fun _ hh _ ↦ by omega⟩
    · change (∑ h : Fin 1, ∑ dy, uHatWind 0 (h, dy)) ≤ ∑ h : Fin 1, ∑ dy, u (h, dy)
      rw [Fin.sum_univ_one, Fin.sum_univ_one]; refine Finset.sum_le_sum fun dy _ ↦ ?_
      have habs := ((mem_cltUncertaintySet_iff _ _ _ _ _ _ _ _ u).mp hu).2.1 0 dy
      simp only [σWind, mul_zero, abs_nonpos_iff] at habs; simp [uHatWind, habs]
  · intro h d y
    have hh0 : h = 0 := Subsingleton.elim h 0; subst hh0
    have hy0 : y = 0 := Subsingleton.elim y 0; subst hy0
    fin_cases d
    · simp [V, assign, vBarSolar, vBarWind, uHatSolar, uHatWind]; norm_num
    · have hne_gt : globalTime (intraYearTime (0 : Fin 1) (1 : Fin 2)) (0 : Fin 1) ≠
          globalTime (intraYearTime (0 : Fin 1) (0 : Fin 2)) (0 : Fin 1) := fun heq ↦ by
        have hval := congrArg Fin.val heq; simp [globalTime_val, intraYearTime_val] at hval
      simp [V, assign, vBarSolar, vBarWind, uHatSolar, uHatWind, hne_gt]
  · intro hagg; have hnom := hagg.1 0 0 0
    simp [V, assign, vBarSolar, vBarWind] at hnom; norm_num at hnom

/-! ### Diversifying adversarial trajectories -/

/-- Uncertainty set type selector for trajectory diversification (`clt` or `budget`). -/
inductive UncertaintySetKind | clt | budget deriving DecidableEq, Repr

/-- Lower sampling bound `L^{h,d,y}_{\mathrm{source}}` for trajectory diversification. -/
def diversifyLowerBound (vBar σ ρ : ℝ) : ℝ := max (-(ρ * σ)) (-vBar)

/-- Upper sampling bound `U^{h,d,y}_{\mathrm{source}}` for trajectory diversification. -/
def diversifyUpperBound (kind : UncertaintySetKind) (vBar σ ρ : ℝ) : ℝ :=
  match kind with
  | .clt => min (1 - vBar) (ρ * σ)
  | .budget => 0

lemma diversifyLowerBound_def (vBar σ ρ : ℝ) :
    diversifyLowerBound vBar σ ρ = max (-(ρ * σ)) (-vBar) := (rfl)
lemma diversifyUpperBound_clt_def (vBar σ ρ : ℝ) :
    diversifyUpperBound .clt vBar σ ρ = min (1 - vBar) (ρ * σ) := (rfl)
lemma diversifyUpperBound_budget_def (vBar σ ρ : ℝ) :
    diversifyUpperBound .budget vBar σ ρ = 0 := (rfl)

/-- Whenever `\overline{v} \in [0, 1]` and `\rho \sigma \ge 0`, `[L, U]` is nonempty (`L \le U`). -/
theorem diversifyLowerBound_le_diversifyUpperBound (kind : UncertaintySetKind)
    {vBar σ ρ : ℝ} (hv0 : 0 ≤ vBar) (hv1 : vBar ≤ 1) (hρσ : 0 ≤ ρ * σ) :
    diversifyLowerBound vBar σ ρ ≤ diversifyUpperBound kind vBar σ ρ := by
  cases kind
  · rw [diversifyLowerBound_def, diversifyUpperBound_clt_def, max_le_iff]
    exact ⟨le_min (by linarith) (by linarith), le_min (by linarith) (by linarith)⟩
  · rw [diversifyLowerBound_def, diversifyUpperBound_budget_def, max_le_iff]
    exact ⟨by linarith, by linarith⟩

/-- For `\overline{v} \in [0, 1]` and `\rho \sigma \ge 0`, membership in `[L, U]` characterizes
the capacity and hourly box bounds (plus `u \le 0` in the budget case). -/
theorem mem_diversifyBounds_iff (kind : UncertaintySetKind) {vBar σ ρ : ℝ}
    (hv1 : vBar ≤ 1) (hρσ : 0 ≤ ρ * σ) (u : ℝ) :
    u ∈ Set.Icc (diversifyLowerBound vBar σ ρ) (diversifyUpperBound kind vBar σ ρ) ↔
      (0 ≤ vBar + u ∧ vBar + u ≤ 1) ∧ |u| ≤ ρ * σ ∧ (kind = .budget → u ≤ 0) := by
  cases kind
  · rw [Set.mem_Icc, diversifyLowerBound_def, diversifyUpperBound_clt_def,
      max_le_iff, le_min_iff, abs_le]
    exact ⟨fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨⟨by linarith, by linarith⟩, ⟨h1, h4⟩, fun h ↦ by cases h⟩,
      fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩, _⟩ ↦ ⟨⟨h3, by linarith⟩, ⟨by linarith, h4⟩⟩⟩
  · rw [Set.mem_Icc, diversifyLowerBound_def, diversifyUpperBound_budget_def, max_le_iff, abs_le]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨by linarith, by linarith⟩, ⟨h1, by linarith⟩, fun _ ↦ h3⟩,
      fun ⟨⟨h1, _⟩, ⟨h3, _⟩, h5⟩ ↦ ⟨⟨h3, by linarith⟩, h5 rfl⟩⟩

/-- Optimal-value slice `{u \in \mathcal{U} : \sum u = \zeta^*}` for trajectory diversification. -/
def optimalTrajectorySlice {H D Y k : ℕ} (assign : ClusterAssignment D Y k) (c : Fin k)
    (U : Set (ClusterPerturbIdx H D Y k assign c → ℝ)) (zetaStar : ℝ) :
    Set (ClusterPerturbIdx H D Y k assign c → ℝ) :=
  U ∩ {u | ∑ h : Fin H, ∑ dy, u (h, dy) = zetaStar}

lemma optimalTrajectorySlice_def {H D Y k : ℕ} (assign : ClusterAssignment D Y k) (c : Fin k)
    (U : Set (ClusterPerturbIdx H D Y k assign c → ℝ)) (zetaStar : ℝ) :
    optimalTrajectorySlice assign c U zetaStar =
      U ∩ {u | ∑ h : Fin H, ∑ dy, u (h, dy) = zetaStar} := (rfl)

lemma mem_optimalTrajectorySlice_iff {H D Y k : ℕ} (assign : ClusterAssignment D Y k) (c : Fin k)
    (U : Set (ClusterPerturbIdx H D Y k assign c → ℝ)) (zetaStar : ℝ)
    (u : ClusterPerturbIdx H D Y k assign c → ℝ) :
    u ∈ optimalTrajectorySlice assign c U zetaStar ↔
      u ∈ U ∧ ∑ h : Fin H, ∑ dy, u (h, dy) = zetaStar := Iff.rfl

/-- Squared Euclidean distance `\lVert u - \mu \rVert_2^2` between cluster perturbations. -/
def perturbSqDist {H D Y k : ℕ} (assign : ClusterAssignment D Y k) (c : Fin k)
    (μ u : ClusterPerturbIdx H D Y k assign c → ℝ) : ℝ :=
  ∑ h : Fin H, ∑ dy, (u (h, dy) - μ (h, dy)) ^ 2

lemma perturbSqDist_def {H D Y k : ℕ} (assign : ClusterAssignment D Y k) (c : Fin k)
    (μ u : ClusterPerturbIdx H D Y k assign c → ℝ) :
    perturbSqDist assign c μ u = ∑ h : Fin H, ∑ dy, (u (h, dy) - μ (h, dy)) ^ 2 := by
  exact (by rw [perturbSqDist] : perturbSqDist assign c μ u = _)

/-- Predicate stating that `uStar` is a quadratic-projection diversified trajectory for `μ`. -/
def IsDiversifiedTrajectory {H D Y k : ℕ} (assign : ClusterAssignment D Y k) (c : Fin k)
    (U : Set (ClusterPerturbIdx H D Y k assign c → ℝ)) (zetaStar : ℝ)
    (μ uStar : ClusterPerturbIdx H D Y k assign c → ℝ) : Prop :=
  uStar ∈ optimalTrajectorySlice assign c U zetaStar ∧
    IsMinOn (perturbSqDist assign c μ) (optimalTrajectorySlice assign c U zetaStar) uStar

lemma IsDiversifiedTrajectory_def {H D Y k : ℕ} (assign : ClusterAssignment D Y k) (c : Fin k)
    (U : Set (ClusterPerturbIdx H D Y k assign c → ℝ)) (zetaStar : ℝ)
    (μ uStar : ClusterPerturbIdx H D Y k assign c → ℝ) :
    IsDiversifiedTrajectory assign c U zetaStar μ uStar ↔
      uStar ∈ optimalTrajectorySlice assign c U zetaStar ∧
        IsMinOn (perturbSqDist assign c μ) (optimalTrajectorySlice assign c U zetaStar) uStar :=
  (Iff.rfl : IsDiversifiedTrajectory assign c U zetaStar μ uStar ↔ _)

private lemma perturbSqDist_parallelogram {H D Y k : ℕ} (assign : ClusterAssignment D Y k)
    (c : Fin k) (μ u₁ u₂ : ClusterPerturbIdx H D Y k assign c → ℝ) :
    perturbSqDist assign c μ u₁ + perturbSqDist assign c μ u₂ -
      2 * perturbSqDist assign c μ ((1 / 2 : ℝ) • u₁ + (1 / 2 : ℝ) • u₂) =
    (1 / 2 : ℝ) * ∑ h : Fin H, ∑ dy, (u₁ (h, dy) - u₂ (h, dy)) ^ 2 := by
  simp only [perturbSqDist, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Existence and uniqueness of the quadratic trajectory projection: for any compact convex
uncertainty set `U`, achievable optimal sum `\zeta^*`, and reference sample `\boldsymbol{\mu}`,
there exists a unique diversified adversarial trajectory `\boldsymbol{u}^*`. -/
theorem existsUnique_isDiversifiedTrajectory {H D Y k : ℕ} (assign : ClusterAssignment D Y k)
    (c : Fin k) {U : Set (ClusterPerturbIdx H D Y k assign c → ℝ)}
    (hcomp : IsCompact U) (hconv : Convex ℝ U) {zetaStar : ℝ}
    (hne : (optimalTrajectorySlice assign c U zetaStar).Nonempty)
    (μ : ClusterPerturbIdx H D Y k assign c → ℝ) :
    ∃! uStar, IsDiversifiedTrajectory assign c U zetaStar μ uStar := by
  have hsum_cont : Continuous (fun u : ClusterPerturbIdx H D Y k assign c → ℝ ↦
      ∑ h : Fin H, ∑ dy, u (h, dy)) :=
    continuous_sum_real _ fun h _ ↦ continuous_sum_real _ fun dy _ ↦ continuous_apply (h, dy)
  have hslice_comp : IsCompact (optimalTrajectorySlice assign c U zetaStar) :=
    hcomp.inter_right (isClosed_eq hsum_cont continuous_const)
  have hslice_conv : Convex ℝ (optimalTrajectorySlice assign c U zetaStar) := by
    refine hconv.inter ?_
    rw [convex_iff_forall_pos]; intro u₁ hu₁ u₂ hu₂ a b _ _ hab
    have h1 : (∑ h : Fin H, ∑ dy, u₁ (h, dy)) = zetaStar := hu₁
    have h2 : (∑ h : Fin H, ∑ dy, u₂ (h, dy)) = zetaStar := hu₂
    change (∑ h : Fin H, ∑ dy, (a • u₁ + b • u₂) (h, dy)) = zetaStar
    calc (∑ h : Fin H, ∑ dy, (a • u₁ + b • u₂) (h, dy))
        = a * (∑ h : Fin H, ∑ dy, u₁ (h, dy)) + b * (∑ h : Fin H, ∑ dy, u₂ (h, dy)) := by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
            ← Finset.mul_sum]
      _ = a * zetaStar + b * zetaStar := by rw [h1, h2]
      _ = zetaStar := by linear_combination zetaStar * hab
  have hdist_cont : Continuous (perturbSqDist assign c μ) :=
    continuous_sum_real _ fun h _ ↦ continuous_sum_real _ fun dy _ ↦
      ((continuous_apply (h, dy)).sub continuous_const).pow 2
  rcases hslice_comp.exists_isMinOn hne hdist_cont.continuousOn with ⟨uStar, huMem, huMin⟩
  refine ⟨uStar, ⟨huMem, huMin⟩, fun u' ⟨hu'Mem, hu'Min⟩ ↦ ?_⟩
  have hmid : (1 / 2 : ℝ) • u' + (1 / 2 : ℝ) • uStar ∈
      optimalTrajectorySlice assign c U zetaStar :=
    hslice_conv hu'Mem huMem (by norm_num) (by norm_num) (by norm_num)
  have hle1 : perturbSqDist assign c μ u' ≤
      perturbSqDist assign c μ ((1 / 2 : ℝ) • u' + (1 / 2 : ℝ) • uStar) := hu'Min hmid
  have hle2 : perturbSqDist assign c μ uStar ≤
      perturbSqDist assign c μ ((1 / 2 : ℝ) • u' + (1 / 2 : ℝ) • uStar) := huMin hmid
  have hpar := perturbSqDist_parallelogram assign c μ u' uStar
  have hsum_zero : ∑ h : Fin H, ∑ dy, (u' (h, dy) - uStar (h, dy)) ^ 2 = 0 :=
    le_antisymm (by linarith)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rw [Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hsum_zero
  ext ⟨h, dy⟩
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
      (hsum_zero h (Finset.mem_univ h)) dy (Finset.mem_univ dy)))

end

end Papers.arxiv_2606_08335
