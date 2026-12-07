module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahbod Abtahi, Hamed Rahimian, Amin
   Khademi, "A Two-Stage Stochastic Facility Location Problem with Endogenous Demand Learning",
   arXiv:2609.37489v1, https://arxiv.org/abs/2609.37489. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_37489.PWLConsistency
public import Papers.arxiv_2609_37489.SAALemmas

import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Sequences

/-!
# Sample Average Approximation Stationary and Local-Min Consistency

Formalization of Theorem 5 (`thm:saa_stationary_consistency`) from Section 5.1 and Appendix EC.2.3
of Abtahi, Rahimian, and Khademi, *A Two-Stage Stochastic Facility Location Problem with Endogenous
Demand Learning* (`arXiv:2609.37489v1`):

1. **SAA stationary nonemptiness & local-min equivalence**:
   `nonempty_blockStationarySet_saaObj`, `isBlockwiseLocalMin_subset_blockStationarySet`,
   `blockStationarySet_abstractObj_eq_isBlockwiseLocalMin`, and
   `blockStationarySet_saaObj_eq_isBlockwiseLocalMin`.
2. **Subsequential & one-sided consistency (`saa_stationary_subseq_and_supDist_ae`)**:
   on a single probability-one event under `Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1`,
   every sequence `(x_M, n_M) ∈ S_M` (including extracted subsequences) admits a subsequence
   converging to some `(x*, n*) ∈ S`, and `sup_{p ∈ S_M} dist(p, S) → 0` as `M → ∞`.
3. **Full Hausdorff & local-min consistency (`thm_saa_stationary_consistency`)**:
   combining strict convexity of `F(x*, ·)` on `N` (`strictConvexOn_abstractObj_n`), uniform
   strict `x`-minimizer gaps over `X`, and a finite `ε/4`-net covering of compact `S`, establishes
   `d_H(S_M, S) → 0` almost surely (without requiring `C²` smoothness or quadratic growth on `F`),
   together with local-minimizer identification on `S` and `S_M` (`IsBlockwiseLocalMin` and joint
   strict local minima) and a joint benchmark witness `saa_consistency_benchmark_witness`.

## Main declarations

- `Papers.arxiv_2609_37489.nonempty_blockStationarySet_saaObj`
- `Papers.arxiv_2609_37489.isBlockwiseLocalMin_subset_blockStationarySet`
- `Papers.arxiv_2609_37489.blockStationarySet_abstractObj_eq_isBlockwiseLocalMin`
- `Papers.arxiv_2609_37489.blockStationarySet_saaObj_eq_isBlockwiseLocalMin`
- `Papers.arxiv_2609_37489.saa_stationary_subseq_and_supDist_ae`
- `Papers.arxiv_2609_37489.thm_saa_stationary_consistency`
- `Papers.arxiv_2609_37489.saa_consistency_benchmark_witness`

## Source correspondence

- `thm:saa_stationary_consistency`: `nonempty_blockStationarySet_saaObj`,
  `isBlockwiseLocalMin_subset_blockStationarySet`,
  `blockStationarySet_abstractObj_eq_isBlockwiseLocalMin`,
  `blockStationarySet_saaObj_eq_isBlockwiseLocalMin`,
  `saa_stationary_subseq_and_supDist_ae`, `thm_saa_stationary_consistency`.

## Formalization Notes

None in the statement of `thm:saa_stationary_consistency`. (Notice the proof of
`thm_saa_stationary_consistency` establishes `d_H(S_M, S) → 0` directly from strict convexity
`strictConvexOn_abstractObj_n` and compactness of `N \ ball(n*, η)`, without needing `C²`
smoothness or local quadratic growth of `F`.)
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology NNReal

namespace Papers.arxiv_2609_37489

/-! ### SAA Stationary Nonemptiness and Local-Minimizer Equivalence -/

/-- Existence of a blockwise stationary point `(xStarM, nStarM) ∈ blockStationarySet (F_M) X N`
whenever `X` is nonempty and finite and `0 ≤ b`. -/
theorem nonempty_blockStationarySet_saaObj {m k : ℕ} (e b : ℝ) (hb : 0 ≤ b)
    (d : Fin k → ℝ) (r : EuclideanSpace ℝ (Fin m)) {h : Fin k → ℝ → ℝ → ℝ}
    (q : Fin k → Fin m → ℝ) (g : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ)
    {σ : Fin k → ℝ} (ζ : ℕ → ℝ) (M : ℕ) {X : Set (EuclideanSpace ℝ (Fin m))}
    (hX_ne : X.Nonempty) (hX_fin : X.Finite) (hh : ∀ j, IsLearningStdDev (h j))
    (hσ : ∀ j, 0 < σ j) :
    (blockStationarySet (saaObj e d r h q g σ ζ M) X (learningBox k b)).Nonempty := by
  let FM := saaObj e d r h q g σ ζ M
  let N := learningBox k b
  choose nMin hnMin_mem hnMin_min using fun x ↦ (isCompact_learningBox k b).exists_isMinOn
    (nonempty_learningBox hb) (continuousOn_saaObj_n e b d r q g hh hσ ζ M x)
  obtain ⟨xStar, hxStar_fin, hxStar_min⟩ := Finset.exists_min_image hX_fin.toFinset
    (fun x ↦ FM x (nMin x)) (let ⟨x₀, hx₀⟩ := hX_ne; ⟨x₀, hX_fin.mem_toFinset.2 hx₀⟩)
  have hnStar : nMin xStar ∈ N := hnMin_mem xStar
  have hcrit : (0 : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ) ∈ VariationalAnalysis.limitingSubdiff
      (fun n ↦ (FM xStar n : EReal) + VariationalAnalysis.charIndicator N n) (nMin xStar) := by
    refine VariationalAnalysis.zero_mem_limitingSubdiff_of_isLocalMin
      (by simp [VariationalAnalysis.charIndicator_of_mem hnStar])
      (by simp [VariationalAnalysis.charIndicator_of_mem hnStar])
      (Filter.Eventually.of_forall fun n ↦ ?_)
    by_cases hn : n ∈ N
    · simp only [VariationalAnalysis.charIndicator_of_mem hnStar,
        VariationalAnalysis.charIndicator_of_mem hn, add_zero, EReal.coe_le_coe_iff]
      exact hnMin_min xStar hn
    · simp [VariationalAnalysis.charIndicator_of_notMem hn]
  exact ⟨(xStar, nMin xStar), mem_blockStationarySet_iff.2 ⟨hX_fin.mem_toFinset.1 hxStar_fin,
    hnStar, hcrit, fun z hz ↦ (hxStar_min z (hX_fin.mem_toFinset.2 hz)).trans
      (hnMin_min z hnStar)⟩⟩

private lemma exists_ball_inter_singleton_of_finite {m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin m))} (hX_fin : X.Finite) (x₀ : EuclideanSpace ℝ (Fin m)) :
    ∃ r₀ > (0 : ℝ), ∀ z ∈ X, z ∈ Metric.ball x₀ r₀ → z = x₀ := by
  classical
  let S : Finset (EuclideanSpace ℝ (Fin m)) := hX_fin.toFinset.erase x₀
  by_cases hS : S.Nonempty
  · refine ⟨S.inf' hS (dist · x₀), (Finset.lt_inf'_iff hS).2 fun z hz ↦
      dist_pos.2 (Finset.ne_of_mem_erase hz), fun z hzX hzr ↦ by_contra fun hne ↦ ?_⟩
    exact (Metric.mem_ball.1 hzr).not_ge (Finset.inf'_le (f := fun z ↦ dist z x₀)
      (Finset.mem_erase.2 ⟨hne, hX_fin.mem_toFinset.2 hzX⟩))
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    refine ⟨1, zero_lt_one, fun z hzX _ ↦ by_contra fun hne ↦ ?_⟩
    have hzS : z ∈ S := Finset.mem_erase.2 ⟨hne, hX_fin.mem_toFinset.2 hzX⟩
    simp [hS] at hzS

/-- Every blockwise local minimum of `F` on `X × N` belongs to `blockStationarySet F X N`. -/
theorem isBlockwiseLocalMin_subset_blockStationarySet {m k : ℕ}
    {F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin m))} {N : Set (EuclideanSpace ℝ (Fin k))}
    {p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)}
    (hmin : IsBlockwiseLocalMin F X N p.1 p.2) :
    p ∈ blockStationarySet F X N := by
  rcases (isBlockwiseLocalMin_def F X N p.1 p.2).1 hmin with ⟨hx, hn, hx_min, ε, hε, hloc⟩
  have hcrit : (0 : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ) ∈ VariationalAnalysis.limitingSubdiff
      (fun n ↦ (F p.1 n : EReal) + VariationalAnalysis.charIndicator N n) p.2 := by
    refine VariationalAnalysis.zero_mem_limitingSubdiff_of_isLocalMin
      (by simp [VariationalAnalysis.charIndicator_of_mem hn])
      (by simp [VariationalAnalysis.charIndicator_of_mem hn]) ?_
    filter_upwards [Metric.ball_mem_nhds p.2 hε] with n hball
    by_cases hn' : n ∈ N
    · simp only [VariationalAnalysis.charIndicator_of_mem hn,
        VariationalAnalysis.charIndicator_of_mem hn', add_zero, EReal.coe_le_coe_iff]
      exact hloc n ⟨hn', hball⟩
    · simp [VariationalAnalysis.charIndicator_of_notMem hn']
  exact mem_blockStationarySet_iff.2 ⟨hx, hn, hcrit, hx_min⟩

/-- Under `IsLearningStdDev`, `0 < σ`, and `0 < q`, `blockStationarySet` of `abstractObj` coincides
with the set of blockwise local minima `IsBlockwiseLocalMin` on `X × learningBox k b`, and every
point of `blockStationarySet` is a joint strict local minimum when `X` is finite. -/
theorem blockStationarySet_abstractObj_eq_isBlockwiseLocalMin {m k : ℕ} [Nonempty (Fin m)]
    (e b : ℝ) (d : Fin k → ℝ) (r : EuclideanSpace ℝ (Fin m)) {h : Fin k → ℝ → ℝ → ℝ}
    (hh : ∀ j, IsLearningStdDev (h j)) {q : Fin k → Fin m → ℝ} (hq : ∀ j i, 0 < q j i)
    (g : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ) {σ : Fin k → ℝ} (hσ : ∀ j, 0 < σ j)
    {X : Set (EuclideanSpace ℝ (Fin m))} (hX_fin : X.Finite) :
    let F := abstractObj e d r h q g σ
    let N := learningBox k b
    blockStationarySet F X N = {p | IsBlockwiseLocalMin F X N p.1 p.2} ∧
      ∀ p ∈ blockStationarySet F X N, ∃ r₀ > (0 : ℝ),
        ∀ x' ∈ X ∩ Metric.ball p.1 r₀, ∀ n' ∈ N,
          F p.1 p.2 ≤ F x' n' ∧ ((x', n') ≠ p → F p.1 p.2 < F x' n') := by
  intro F N
  have hjoint : ∀ p ∈ blockStationarySet F X N, ∃ r₀ > (0 : ℝ),
      ∀ x' ∈ X ∩ Metric.ball p.1 r₀, ∀ n' ∈ N,
        F p.1 p.2 ≤ F x' n' ∧ ((x', n') ≠ p → F p.1 p.2 < F x' n') := by
    intro p hp
    rcases mem_blockStationarySet_iff.1 hp with ⟨_, hn_mem, hcrit, hx_min⟩
    have hstrict_raw := strictConvexOn_abstractObj_n e d r h q g σ p.1 hh hσ hq
    have hstrict_N : StrictConvexOn ℝ N (F p.1) :=
      ⟨convex_learningBox k b, fun a ha b' hb' hne u v hu hv huv ↦
        hstrict_raw.2 (fun j ↦ (ha j).1) (fun j ↦ (hb' j).1) hne hu hv huv⟩
    have hn_min : ∀ n' ∈ N, F p.1 p.2 ≤ F p.1 n' :=
      isMinOn_of_zero_mem_limitingSubdiff_convexOn (convex_learningBox k b) hstrict_N.convexOn
        hn_mem hcrit
    have hn_strict : ∀ n' ∈ N, n' ≠ p.2 → F p.1 p.2 < F p.1 n' := fun n' hn' hne ↦
      strictMin_of_zero_mem_limitingSubdiff_strictConvexOn (convex_learningBox k b) hstrict_N
        hn_mem hcrit hn' hne
    obtain ⟨r₀, hr₀, hball⟩ := exists_ball_inter_singleton_of_finite hX_fin p.1
    refine ⟨r₀, hr₀, fun x' hx' n' hn' ↦ ?_⟩
    have hx_eq : x' = p.1 := hball x' hx'.1 hx'.2
    rw [hx_eq]
    exact ⟨hn_min n' hn', fun hne ↦ hn_strict n' hn' fun hn_eq ↦
      hne (Prod.ext rfl hn_eq)⟩
  refine ⟨Set.Subset.antisymm (fun p hp ↦ ?_) (fun p hp ↦
    isBlockwiseLocalMin_subset_blockStationarySet hp), hjoint⟩
  rcases mem_blockStationarySet_iff.1 hp with ⟨hx_mem, hn_mem, _, hx_min⟩
  obtain ⟨r₀, hr₀, hpt⟩ := hjoint p hp
  exact (isBlockwiseLocalMin_def F X N p.1 p.2).2
    ⟨hx_mem, hn_mem, hx_min, 1, zero_lt_one, fun n' hn' ↦
      (hpt p.1 ⟨hx_mem, Metric.mem_ball_self hr₀⟩ n' hn'.1).1⟩

/-- Under local quadratic growth at every stationary point `(x_M, n_M) ∈ S_M`, the SAA
stationary set `blockStationarySet (F_M) X N` coincides with the set of blockwise local minima
`IsBlockwiseLocalMin`, and every element of `S_M` is a joint strict local minimum when `X` is
finite. -/
theorem blockStationarySet_saaObj_eq_isBlockwiseLocalMin {m k : ℕ} (e b : ℝ) (d : Fin k → ℝ)
    (r : EuclideanSpace ℝ (Fin m)) (h : Fin k → ℝ → ℝ → ℝ) (q : Fin k → Fin m → ℝ)
    (g : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ) (σ : Fin k → ℝ)
    (ζ : ℕ → ℝ) (M : ℕ) {X : Set (EuclideanSpace ℝ (Fin m))} (hX_fin : X.Finite)
    (hqg : ∀ p ∈ blockStationarySet (saaObj e d r h q g σ ζ M) X (learningBox k b),
      HasQuadraticGrowthAt
        (fun z ↦ (saaObj e d r h q g σ ζ M p.1 z : EReal) +
          VariationalAnalysis.charIndicator (learningBox k b) z) (learningBox k b) p.2) :
    let FM := saaObj e d r h q g σ ζ M
    let N := learningBox k b
    blockStationarySet FM X N = {p | IsBlockwiseLocalMin FM X N p.1 p.2} ∧
      ∀ p ∈ blockStationarySet FM X N, ∃ ε > (0 : ℝ), ∃ r₀ > (0 : ℝ),
        ∀ x' ∈ X ∩ Metric.ball p.1 r₀, ∀ n' ∈ N ∩ Metric.ball p.2 ε,
          FM p.1 p.2 ≤ FM x' n' ∧ ((x', n') ≠ p → FM p.1 p.2 < FM x' n') := by
  intro FM N
  have hjoint : ∀ p ∈ blockStationarySet FM X N, ∃ ε > (0 : ℝ), ∃ r₀ > (0 : ℝ),
      ∀ x' ∈ X ∩ Metric.ball p.1 r₀, ∀ n' ∈ N ∩ Metric.ball p.2 ε,
        FM p.1 p.2 ≤ FM x' n' ∧ ((x', n') ≠ p → FM p.1 p.2 < FM x' n') := by
    intro p hp
    obtain ⟨hn_mem, _, _, ε, hε, c, hc, hquad⟩ := hqg p hp
    obtain ⟨r₀, hr₀, hball⟩ := exists_ball_inter_singleton_of_finite hX_fin p.1
    refine ⟨ε, hε, r₀, hr₀, fun x' hx' n' hn' ↦ ?_⟩
    have hx_eq : x' = p.1 := hball x' hx'.1 hx'.2
    rw [hx_eq]
    have hq := hquad n' hn'
    have hn_mem' : n' ∈ learningBox k b := hn'.1
    simp only [VariationalAnalysis.charIndicator_of_mem hn_mem,
      VariationalAnalysis.charIndicator_of_mem hn_mem', add_zero, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hq
    change FM p.1 p.2 + c / 2 * ‖n' - p.2‖ ^ 2 ≤ FM p.1 n' at hq
    refine ⟨?_, fun hne ↦ ?_⟩
    · have hnn : 0 ≤ c / 2 * ‖n' - p.2‖ ^ 2 := mul_nonneg (half_pos hc).le (sq_nonneg _)
      linarith
    · have hn_ne : n' ≠ p.2 := fun hn_eq ↦ hne (Prod.ext rfl hn_eq)
      have hpos : 0 < c / 2 * ‖n' - p.2‖ ^ 2 :=
        mul_pos (half_pos hc) (sq_pos_iff.2 (norm_ne_zero_iff.2 (sub_ne_zero.2 hn_ne)))
      linarith
  refine ⟨Set.Subset.antisymm (fun p hp ↦ ?_) (fun p hp ↦
    isBlockwiseLocalMin_subset_blockStationarySet hp), hjoint⟩
  rcases mem_blockStationarySet_iff.1 hp with ⟨hx_mem, hn_mem, _, hx_min⟩
  obtain ⟨ε, hε, r₀, hr₀, hpt⟩ := hjoint p hp
  exact (isBlockwiseLocalMin_def FM X N p.1 p.2).2
    ⟨hx_mem, hn_mem, hx_min, ε, hε, fun n' hn' ↦
      (hpt p.1 ⟨hx_mem, Metric.mem_ball_self hr₀⟩ n' hn').1⟩

/-! ### Pathwise Subsequential & One-Sided SAA Stationary Consistency -/

private lemma eventually_eq_of_finite_tendsto_saa {E : Type*} [MetricSpace E]
    {X : Set E} (hX_fin : X.Finite) {x : ℕ → E} {xBar : E}
    (hx_mem : ∀ t, x t ∈ X) (hlim : Tendsto x atTop (𝓝 xBar)) :
    ∀ᶠ t in atTop, x t = xBar := by
  classical
  let S' := hX_fin.toFinset.erase xBar
  by_cases hS' : S'.Nonempty
  · obtain ⟨T, hT⟩ := Metric.tendsto_atTop.1 hlim (S'.inf' hS' (dist · xBar))
      ((Finset.lt_inf'_iff hS').2 fun z hz ↦ dist_pos.2 (Finset.ne_of_mem_erase hz))
    exact eventually_atTop.2 ⟨T, fun t ht ↦ by_contra fun hne ↦ (hT t ht).not_ge
      (Finset.inf'_le (f := fun z ↦ dist z xBar)
        (Finset.mem_erase.2 ⟨hne, hX_fin.mem_toFinset.2 (hx_mem t)⟩))⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hS'
    exact Filter.Eventually.of_forall fun t ↦ by_contra fun hne ↦ by
      have hzS : x t ∈ S' := Finset.mem_erase.2 ⟨hne, hX_fin.mem_toFinset.2 (hx_mem t)⟩
      simp [hS'] at hzS

private lemma tendsto_abstractObj_along_saa {m k : ℕ} (e b : ℝ) (d : Fin k → ℝ)
    (r : EuclideanSpace ℝ (Fin m)) {h : Fin k → ℝ → ℝ → ℝ} (q : Fin k → Fin m → ℝ)
    (g : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ) {σ : Fin k → ℝ}
    (hh : ∀ j, IsLearningStdDev (h j)) (hσ : ∀ j, 0 < σ j) (w : EuclideanSpace ℝ (Fin m))
    {nBar : EuclideanSpace ℝ (Fin k)} {u : ℕ → EuclideanSpace ℝ (Fin k)}
    (hu_mem : ∀ t, u t ∈ learningBox k b) (hnBar : nBar ∈ learningBox k b)
    (hlim : Tendsto u atTop (𝓝 nBar)) :
    Tendsto (fun t ↦ abstractObj e d r h q g σ w (u t)) atTop
      (𝓝 (abstractObj e d r h q g σ w nBar)) :=
  (continuousOn_abstractObj_n e b d r q g hh hσ w nBar hnBar).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim
      (Filter.Eventually.of_forall hu_mem))

private lemma saa_stationary_subseq_given_zeta {m k : ℕ} (e b : ℝ) (d : Fin k → ℝ)
    (r : EuclideanSpace ℝ (Fin m)) {h : Fin k → ℝ → ℝ → ℝ} (q : Fin k → Fin m → ℝ)
    (g : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ) {σ : Fin k → ℝ} (ζ : ℕ → ℝ)
    {X : Set (EuclideanSpace ℝ (Fin m))} (hX_fin : X.Finite)
    (hh : ∀ j, IsLearningStdDev (h j)) (hσ : ∀ j, 0 < σ j)
    (hunif : ∀ ε > (0 : ℝ), ∀ᶠ M in atTop, ∀ x ∈ X, ∀ n ∈ learningBox k b,
      |saaObj e d r h q g σ ζ M x n - abstractObj e d r h q g σ x n| < ε)
    (hsubdiff : ∀ x ∈ X, ∀ (φ : ℕ → ℕ), Tendsto φ atTop atTop →
      ∀ (nSeq : ℕ → EuclideanSpace ℝ (Fin k)) (vSeq : ℕ → EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ)
        (nBar : EuclideanSpace ℝ (Fin k)) (vBar : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ),
        (∀ᶠ t in atTop, vSeq t ∈ VariationalAnalysis.limitingSubdiff
          (fun n ↦ (saaObj e d r h q g σ ζ (φ t) x n : EReal) +
            VariationalAnalysis.charIndicator (learningBox k b) n) (nSeq t)) →
        Tendsto nSeq atTop (𝓝 nBar) → Tendsto vSeq atTop (𝓝 vBar) →
        vBar ∈ VariationalAnalysis.limitingSubdiff
          (fun n ↦ (abstractObj e d r h q g σ x n : EReal) +
            VariationalAnalysis.charIndicator (learningBox k b) n) nBar)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {p : ℕ → EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)} {N₁ : ℕ}
    (hp : ∀ t ≥ N₁, p t ∈ blockStationarySet (saaObj e d r h q g σ ζ (φ t)) X (learningBox k b)) :
    ∃ pBar ∈ blockStationarySet (abstractObj e d r h q g σ) X (learningBox k b),
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (fun t ↦ p (ψ t)) atTop (𝓝 pBar) := by
  let F := abstractObj e d r h q g σ
  let N := learningBox k b
  let S_M := fun M ↦ blockStationarySet (saaObj e d r h q g σ ζ M) X N
  obtain ⟨pBar, hpBar_box, ψ₀, hψ₀, hlim⟩ :=
    (hX_fin.isCompact.prod (isCompact_learningBox k b)).tendsto_subseq fun t ↦
      ⟨(mem_blockStationarySet_iff.1 (hp (t + N₁) (Nat.le_add_left N₁ t))).1,
        (mem_blockStationarySet_iff.1 (hp (t + N₁) (Nat.le_add_left N₁ t))).2.1⟩
  let ψ : ℕ → ℕ := fun t ↦ ψ₀ t + N₁
  have hψ : StrictMono ψ := fun _ _ hab ↦ Nat.add_lt_add_right (hψ₀ hab) N₁
  have hmem_ψ : ∀ t, p (ψ t) ∈ S_M (φ (ψ t)) := fun t ↦ hp (ψ t) (Nat.le_add_left N₁ (ψ₀ t))
  have hx_lim : Tendsto (fun t ↦ (p (ψ t)).1) atTop (𝓝 pBar.1) :=
    continuous_fst.continuousAt.tendsto.comp hlim
  have hn_lim : Tendsto (fun t ↦ (p (ψ t)).2) atTop (𝓝 pBar.2) :=
    continuous_snd.continuousAt.tendsto.comp hlim
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 (eventually_eq_of_finite_tendsto_saa hX_fin
    (fun t ↦ (mem_blockStationarySet_iff.1 (hmem_ψ t)).1) hx_lim)
  have hpBar_x : pBar.1 ∈ X := hX_fin.isClosed.mem_of_tendsto hx_lim
    (Filter.Eventually.of_forall fun t ↦ (mem_blockStationarySet_iff.1 (hmem_ψ t)).1)
  have hcrit : (0 : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ) ∈ VariationalAnalysis.limitingSubdiff
      (fun n ↦ (F pBar.1 n : EReal) + VariationalAnalysis.charIndicator N n) pBar.2 := by
    refine hsubdiff pBar.1 hpBar_x (fun t ↦ φ (ψ t)) (hφ.comp hψ.tendsto_atTop)
      (fun t ↦ (p (ψ t)).2) (fun _ ↦ 0) pBar.2 0 ?_ hn_lim tendsto_const_nhds
    refine eventually_atTop.2 ⟨T₀, fun t ht ↦ ?_⟩
    have hc := (mem_blockStationarySet_iff.1 (hmem_ψ t)).2.2.1
    rwa [hT₀ t ht] at hc
  have hmin : ∀ z ∈ X, F pBar.1 pBar.2 ≤ F z pBar.2 := fun z hz ↦ by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨T₁, hT₁⟩ := eventually_atTop.1
      ((hφ.comp hψ.tendsto_atTop).eventually (hunif (ε / 2) (half_pos hε)))
    have hineq : ∀ t ≥ max T₀ T₁, F pBar.1 (p (ψ t)).2 ≤ F z (p (ψ t)).2 + ε := fun t ht ↦ by
      have hn_mem : (p (ψ t)).2 ∈ N := (mem_blockStationarySet_iff.1 (hmem_ψ t)).2.1
      have hS_min := (mem_blockStationarySet_iff.1 (hmem_ψ t)).2.2.2 z hz
      rw [hT₀ t ((le_max_left _ _).trans ht)] at hS_min
      have h1 := (abs_lt.1 (hT₁ t ((le_max_right _ _).trans ht)
        pBar.1 hpBar_x (p (ψ t)).2 hn_mem)).1
      have h2 := (abs_lt.1 (hT₁ t ((le_max_right _ _).trans ht) z hz (p (ψ t)).2 hn_mem)).2
      dsimp only [Function.comp_apply] at h1 h2; linarith
    exact le_of_tendsto_of_tendsto
      (tendsto_abstractObj_along_saa e b d r q g hh hσ pBar.1
        (fun t ↦ (mem_blockStationarySet_iff.1 (hmem_ψ t)).2.1) hpBar_box.2 hn_lim)
      ((tendsto_abstractObj_along_saa e b d r q g hh hσ z
        (fun t ↦ (mem_blockStationarySet_iff.1 (hmem_ψ t)).2.1) hpBar_box.2 hn_lim).add
        (tendsto_const_nhds (x := ε))) (eventually_atTop.2 ⟨max T₀ T₁, hineq⟩)
  exact ⟨pBar, mem_blockStationarySet_iff.2 ⟨hpBar_x, hpBar_box.2, hcrit, hmin⟩, ψ, hψ, hlim⟩

private lemma saa_subseq_and_supDist_given_zeta {m k : ℕ} (e b : ℝ) (d : Fin k → ℝ)
    (r : EuclideanSpace ℝ (Fin m)) {h : Fin k → ℝ → ℝ → ℝ} (q : Fin k → Fin m → ℝ)
    (g : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ) {σ : Fin k → ℝ} (ζ : ℕ → ℝ)
    {X : Set (EuclideanSpace ℝ (Fin m))} (hX_fin : X.Finite)
    (hh : ∀ j, IsLearningStdDev (h j)) (hσ : ∀ j, 0 < σ j)
    (hunif : ∀ ε > (0 : ℝ), ∀ᶠ M in atTop, ∀ x ∈ X, ∀ n ∈ learningBox k b,
      |saaObj e d r h q g σ ζ M x n - abstractObj e d r h q g σ x n| < ε)
    (hsubdiff : ∀ x ∈ X, ∀ (φ : ℕ → ℕ), Tendsto φ atTop atTop →
      ∀ (nSeq : ℕ → EuclideanSpace ℝ (Fin k)) (vSeq : ℕ → EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ)
        (nBar : EuclideanSpace ℝ (Fin k)) (vBar : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ),
        (∀ᶠ t in atTop, vSeq t ∈ VariationalAnalysis.limitingSubdiff
          (fun n ↦ (saaObj e d r h q g σ ζ (φ t) x n : EReal) +
            VariationalAnalysis.charIndicator (learningBox k b) n) (nSeq t)) →
        Tendsto nSeq atTop (𝓝 nBar) → Tendsto vSeq atTop (𝓝 vBar) →
        vBar ∈ VariationalAnalysis.limitingSubdiff
          (fun n ↦ (abstractObj e d r h q g σ x n : EReal) +
            VariationalAnalysis.charIndicator (learningBox k b) n) nBar) :
    let S := blockStationarySet (abstractObj e d r h q g σ) X (learningBox k b)
    let S_M := fun M ↦ blockStationarySet (saaObj e d r h q g σ ζ M) X (learningBox k b)
    (∀ (p : ℕ → EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) (M₁ : ℕ),
      (∀ M ≥ M₁, p M ∈ S_M M) →
      ∃ pBar ∈ S, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (fun t ↦ p (ψ t)) atTop (𝓝 pBar)) ∧
    (∀ (φ : ℕ → ℕ) (p : ℕ → EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) (N₁ : ℕ),
      StrictMono φ → (∀ t ≥ N₁, p t ∈ S_M (φ t)) →
      ∃ pBar ∈ S, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (fun t ↦ p (ψ t)) atTop (𝓝 pBar)) ∧
    (∀ ε > (0 : ℝ), ∀ᶠ M in atTop, ∀ p ∈ S_M M, Metric.infDist p S < ε) ∧
    Tendsto (fun M ↦ sSup ((fun p ↦ Metric.infDist p S) '' S_M M)) atTop (𝓝 0) := by
  intro S S_M
  have hsub_φ : ∀ (φ : ℕ → ℕ) (p : ℕ → EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k))
      (N₁ : ℕ), StrictMono φ → (∀ t ≥ N₁, p t ∈ S_M (φ t)) →
      ∃ pBar ∈ S, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (fun t ↦ p (ψ t)) atTop (𝓝 pBar) :=
    fun φ p N₁ hφ hp ↦ saa_stationary_subseq_given_zeta e b d r q g ζ hX_fin hh hσ
      hunif hsubdiff hφ.tendsto_atTop hp
  have hinf_ev : ∀ ε > (0 : ℝ), ∀ᶠ M in atTop, ∀ p ∈ S_M M, Metric.infDist p S < ε := by
    intro ε hε; by_contra hnot; rw [Filter.not_eventually] at hnot
    obtain ⟨φ, hφ, hφ_mem⟩ := Filter.extraction_of_frequently_atTop (hnot.mono fun M hM ↦ by
      push Not at hM; exact hM)
    choose p hp_mem hp_dist using hφ_mem
    obtain ⟨pBar, hpBar, ψ, _, hlim⟩ := hsub_φ φ p 0 hφ (fun t _ ↦ hp_mem t)
    obtain ⟨t, ht⟩ := eventually_atTop.1
      ((tendsto_iff_dist_tendsto_zero.1 hlim).eventually (Iio_mem_nhds hε))
    linarith [hp_dist (ψ t), ht t le_rfl, Metric.infDist_le_dist_of_mem (x := p (ψ t)) hpBar]
  refine ⟨fun p M₁ hp ↦ saa_stationary_subseq_given_zeta e b d r q g ζ hX_fin hh hσ
      hunif hsubdiff tendsto_id hp, hsub_φ, hinf_ev, ?_⟩
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.1 (hinf_ev (ε / 2) (half_pos hε))
  refine ⟨M₁, fun M hM ↦ ?_⟩
  have hnn : 0 ≤ sSup ((fun p ↦ Metric.infDist p S) '' S_M M) :=
    Real.sSup_nonneg fun _ ⟨_, _, hy⟩ ↦ hy ▸ Metric.infDist_nonneg
  have hle : sSup ((fun p ↦ Metric.infDist p S) '' S_M M) ≤ ε / 2 :=
    Real.sSup_le (fun _ ⟨p, hp, hy⟩ ↦ hy ▸ (hM₁ M hM p hp).le) (half_pos hε).le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]; linarith

private lemma saa_subdiff_consistency_finite_ae {m k : ℕ} (e b : ℝ) (d : Fin k → ℝ)
    (r : EuclideanSpace ℝ (Fin m)) {h : Fin k → ℝ → ℝ → ℝ} (hh : ∀ j, IsLearningStdDev (h j))
    (q : Fin k → Fin m → ℝ) (g : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ)
    {σ : Fin k → ℝ} (hσ : ∀ j, 0 < σ j) {X : Set (EuclideanSpace ℝ (Fin m))} (hX_fin : X.Finite) :
    ∀ᵐ ζ ∂(Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1),
      ∀ x ∈ X, ∀ (φ : ℕ → ℕ), Tendsto φ atTop atTop →
        ∀ (nSeq : ℕ → EuclideanSpace ℝ (Fin k)) (vSeq : ℕ → EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ)
          (nBar : EuclideanSpace ℝ (Fin k)) (vBar : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ),
          (∀ᶠ t in atTop, vSeq t ∈ VariationalAnalysis.limitingSubdiff
            (fun n ↦ (saaObj e d r h q g σ ζ (φ t) x n : EReal) +
              VariationalAnalysis.charIndicator (learningBox k b) n) (nSeq t)) →
          Tendsto nSeq atTop (𝓝 nBar) → Tendsto vSeq atTop (𝓝 vBar) →
          vBar ∈ VariationalAnalysis.limitingSubdiff
            (fun n ↦ (abstractObj e d r h q g σ x n : EReal) +
              VariationalAnalysis.charIndicator (learningBox k b) n) nBar := by
  have hall : ∀ x : hX_fin.toFinset,
      ∀ᵐ ζ ∂(Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1),
        ∀ (φ : ℕ → ℕ), Tendsto φ atTop atTop →
          ∀ (nSeq : ℕ → EuclideanSpace ℝ (Fin k)) (vSeq : ℕ → EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ)
            (nBar : EuclideanSpace ℝ (Fin k)) (vBar : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ),
            (∀ᶠ t in atTop, vSeq t ∈ VariationalAnalysis.limitingSubdiff
              (fun n ↦ (saaObj e d r h q g σ ζ (φ t) x.1 n : EReal) +
                VariationalAnalysis.charIndicator (learningBox k b) n) (nSeq t)) →
            Tendsto nSeq atTop (𝓝 nBar) → Tendsto vSeq atTop (𝓝 vBar) →
            vBar ∈ VariationalAnalysis.limitingSubdiff
              (fun n ↦ (abstractObj e d r h q g σ x.1 n : EReal) +
                VariationalAnalysis.charIndicator (learningBox k b) n) nBar :=
    fun x ↦ saaObj_subdiff_consistency_subseq_ae e b d r hh q g hσ x.1
  rw [← ae_all_iff] at hall
  exact hall.mono fun ζ hζ x hx ↦ hζ ⟨x, hX_fin.mem_toFinset.2 hx⟩

/-- **Theorem 5 (`thm:saa_stationary_consistency`, first half)**: on a single probability-one
event under `Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1`, every sequence `(x_M, n_M) ∈ S_M`
(and any strictly increasing subsequence) admits a subsequence converging to a point of `S`, and
`sup_{p ∈ S_M} dist(p, S) → 0` as `M → ∞`. -/
theorem saa_stationary_subseq_and_supDist_ae {m k : ℕ} (e b : ℝ) (hb : 0 ≤ b) (d : Fin k → ℝ)
    (r : EuclideanSpace ℝ (Fin m)) {h : Fin k → ℝ → ℝ → ℝ} (q : Fin k → Fin m → ℝ)
    (g : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ) {σ : Fin k → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin m))} (hX_fin : X.Finite)
    (hh : ∀ j, IsLearningStdDev (h j)) (hσ : ∀ j, 0 < σ j) :
    let S := blockStationarySet (abstractObj e d r h q g σ) X (learningBox k b)
    ∀ᵐ ζ ∂(Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1),
      let S_M := fun M ↦ blockStationarySet (saaObj e d r h q g σ ζ M) X (learningBox k b)
      (∀ (p : ℕ → EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) (M₁ : ℕ),
        (∀ M ≥ M₁, p M ∈ S_M M) →
        ∃ pBar ∈ S, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (fun t ↦ p (ψ t)) atTop (𝓝 pBar)) ∧
      (∀ (φ : ℕ → ℕ) (p : ℕ → EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) (N₁ : ℕ),
        StrictMono φ → (∀ t ≥ N₁, p t ∈ S_M (φ t)) →
        ∃ pBar ∈ S, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (fun t ↦ p (ψ t)) atTop (𝓝 pBar)) ∧
      (∀ ε > (0 : ℝ), ∀ᶠ M in atTop, ∀ p ∈ S_M M, Metric.infDist p S < ε) ∧
      Tendsto (fun M ↦ sSup ((fun p ↦ Metric.infDist p S) '' S_M M)) atTop (𝓝 0) := by
  filter_upwards [saaObj_uniform_convergence_finite_ae e b hb d r hh q g hσ hX_fin,
    saa_subdiff_consistency_finite_ae e b d r hh q g hσ hX_fin] with ζ hunif hsubdiff
  exact saa_subseq_and_supDist_given_zeta e b d r q g ζ hX_fin hh hσ hunif hsubdiff

/-! ### Reverse Inclusion via Strict Convexity and Full Hausdorff Consistency -/

private lemma eventually_exists_near_saaStationary {m k : ℕ} [Nonempty (Fin m)] (e b : ℝ)
    (hb : 0 ≤ b) (d : Fin k → ℝ) (r : EuclideanSpace ℝ (Fin m)) {h : Fin k → ℝ → ℝ → ℝ}
    {q : Fin k → Fin m → ℝ} (g : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ)
    {σ : Fin k → ℝ} (ζ : ℕ → ℝ) {X : Set (EuclideanSpace ℝ (Fin m))} (hX_fin : X.Finite)
    (hh : ∀ j, IsLearningStdDev (h j)) (hq : ∀ j i, 0 < q j i) (hσ : ∀ j, 0 < σ j)
    (hunif : ∀ ε > (0 : ℝ), ∀ᶠ M in atTop, ∀ x ∈ X, ∀ n ∈ learningBox k b,
      |saaObj e d r h q g σ ζ M x n - abstractObj e d r h q g σ x n| < ε)
    {p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)}
    (hp : p ∈ blockStationarySet (abstractObj e d r h q g σ) X (learningBox k b))
    (huniq_p : ∀ z ∈ X, z ≠ p.1 →
      abstractObj e d r h q g σ p.1 p.2 < abstractObj e d r h q g σ z p.2)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ M in atTop, ∃ q' ∈ blockStationarySet (saaObj e d r h q g σ ζ M) X (learningBox k b),
      dist q' p < η := by
  classical
  let F := abstractObj e d r h q g σ
  let N := learningBox k b
  rcases mem_blockStationarySet_iff.1 hp with ⟨hx_mem, hn_mem, hcrit, _⟩
  let X' : Finset (EuclideanSpace ℝ (Fin m)) := hX_fin.toFinset.erase p.1
  obtain ⟨γ, hγ_pos, hγ_gap⟩ : ∃ γ > (0 : ℝ), ∀ z ∈ X, z ≠ p.1 → F p.1 p.2 + γ ≤ F z p.2 := by
    by_cases hX' : X'.Nonempty
    · refine ⟨X'.inf' hX' (fun z ↦ F z p.2 - F p.1 p.2), (Finset.lt_inf'_iff hX').2
        fun z hz ↦ sub_pos.2 (huniq_p z (hX_fin.mem_toFinset.1 (Finset.mem_of_mem_erase hz))
          (Finset.ne_of_mem_erase hz)), fun z hz hne ↦ ?_⟩
      have hle : X'.inf' hX' (fun z ↦ F z p.2 - F p.1 p.2) ≤ F z p.2 - F p.1 p.2 :=
        Finset.inf'_le (f := fun z ↦ F z p.2 - F p.1 p.2)
          (Finset.mem_erase.2 ⟨hne, hX_fin.mem_toFinset.2 hz⟩)
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hX'
      refine ⟨1, zero_lt_one, fun z hz hne ↦ False.elim ?_⟩
      have hz' : z ∈ X' := Finset.mem_erase.2 ⟨hne, hX_fin.mem_toFinset.2 hz⟩
      simp [hX'] at hz'
  have hcont_diff : ∀ z ∈ X', ∃ δz > (0 : ℝ), ∀ n ∈ N ∩ Metric.ball p.2 δz,
      F p.1 n + γ / 2 ≤ F z n := by
    intro z hz
    have hcont : ContinuousOn (fun n ↦ F z n - F p.1 n) N :=
      (continuousOn_abstractObj_n e b d r q g hh hσ z).sub
        (continuousOn_abstractObj_n e b d r q g hh hσ p.1)
    have hlt : γ / 2 < F z p.2 - F p.1 p.2 := by
      have hzX : z ∈ X := hX_fin.mem_toFinset.1 (Finset.mem_of_mem_erase hz)
      have hne : z ≠ p.1 := Finset.ne_of_mem_erase hz
      linarith [hγ_gap z hzX hne]
    obtain ⟨δz, hδz, hball⟩ := Metric.continuousOn_iff.1 hcont p.2 hn_mem
      ((F z p.2 - F p.1 p.2) - γ / 2) (sub_pos.2 hlt)
    refine ⟨δz, hδz, fun n hn ↦ ?_⟩
    have h1 := (abs_lt.1 (by simpa [Real.dist_eq] using hball n hn.1 hn.2)).1
    linarith
  choose δz hδz_pos hδz_le using fun z : X' ↦ hcont_diff z.1 z.2
  let η₁ : ℝ := min η (Finset.univ.inf' Finset.univ_nonempty
    (fun s : Option X' ↦ s.elim η δz))
  have hη₁_pos : 0 < η₁ := lt_min hη ((Finset.lt_inf'_iff Finset.univ_nonempty).2
    fun s _ ↦ match s with | none => hη | some z => hδz_pos z)
  have hη₁_le : η₁ ≤ η := min_le_left _ _
  have hη₁_gap : ∀ n ∈ N ∩ Metric.ball p.2 η₁, ∀ z ∈ X, z ≠ p.1 → F p.1 n + γ / 2 ≤ F z n := by
    intro n hn z hz hne
    let z' : X' := ⟨z, Finset.mem_erase.2 ⟨hne, hX_fin.mem_toFinset.2 hz⟩⟩
    have hle_δ : η₁ ≤ δz z' := (min_le_right _ _).trans
      (Finset.inf'_le (f := fun s : Option X' ↦ s.elim η δz) (Finset.mem_univ (some z')))
    exact hδz_le z' n ⟨hn.1, lt_of_lt_of_le hn.2 hle_δ⟩
  let D₁ : Set (EuclideanSpace ℝ (Fin k)) := N \ Metric.ball p.2 η₁
  have hD₁_comp : IsCompact D₁ :=
    (isCompact_learningBox k b).diff Metric.isOpen_ball
  have hstrict_raw := strictConvexOn_abstractObj_n e d r h q g σ p.1 hh hσ hq
  have hstrict_N : StrictConvexOn ℝ N (F p.1) :=
    ⟨convex_learningBox k b, fun a ha b' hb' hne u v hu hv huv ↦
      hstrict_raw.2 (fun j ↦ (ha j).1) (fun j ↦ (hb' j).1) hne hu hv huv⟩
  obtain ⟨α, hα_pos, hα_le⟩ : ∃ α > (0 : ℝ), ∀ n ∈ D₁, F p.1 p.2 + α ≤ F p.1 n := by
    by_cases hD₁ : D₁.Nonempty
    · obtain ⟨n₀, hn₀, hn₀_min⟩ := hD₁_comp.exists_isMinOn hD₁
        ((continuousOn_abstractObj_n e b d r q g hh hσ p.1).mono Set.sdiff_subset)
      have hn₀_ne : n₀ ≠ p.2 := fun heq ↦ hn₀.2 (heq ▸ Metric.mem_ball_self hη₁_pos)
      have hlt : F p.1 p.2 < F p.1 n₀ :=
        strictMin_of_zero_mem_limitingSubdiff_strictConvexOn (convex_learningBox k b) hstrict_N
          hn_mem hcrit hn₀.1 hn₀_ne
      refine ⟨F p.1 n₀ - F p.1 p.2, sub_pos.2 hlt, fun n hn ↦ ?_⟩
      linarith [show F p.1 n₀ ≤ F p.1 n from hn₀_min hn]
    · rw [Set.not_nonempty_iff_eq_empty] at hD₁
      exact ⟨1, zero_lt_one, fun n hn ↦ False.elim (by simp [hD₁] at hn)⟩
  let δ : ℝ := min (α / 3) (γ / 6)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  filter_upwards [hunif δ hδ_pos] with M hM
  obtain ⟨nM, hnM_mem, hnM_min⟩ := (isCompact_learningBox k b).exists_isMinOn
    (nonempty_learningBox hb) (continuousOn_saaObj_n e b d r q g hh hσ ζ M p.1)
  have hdist_lt : dist nM p.2 < η₁ := by
    by_contra hge
    have hnM_D : nM ∈ D₁ := ⟨hnM_mem, hge⟩
    have hα_nM := hα_le nM hnM_D
    have h1 := (abs_lt.1 (hM p.1 hx_mem nM hnM_mem)).1
    have h2 := (abs_lt.1 (hM p.1 hx_mem p.2 hn_mem)).2
    have hle_M : saaObj e d r h q g σ ζ M p.1 nM ≤ saaObj e d r h q g σ ζ M p.1 p.2 :=
      hnM_min hn_mem
    have hδα : δ ≤ α / 3 := min_le_left _ _
    linarith
  have hcrit_M : (0 : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ) ∈ VariationalAnalysis.limitingSubdiff
      (fun n ↦ (saaObj e d r h q g σ ζ M p.1 n : EReal) + VariationalAnalysis.charIndicator N n)
      nM := by
    change (0 : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ) ∈ VariationalAnalysis.limitingSubdiff
      (fun n ↦ (saaObj e d r h q g σ ζ M p.1 n : EReal) +
        VariationalAnalysis.charIndicator (learningBox k b) n) nM
    refine VariationalAnalysis.zero_mem_limitingSubdiff_of_isLocalMin
      (by simp [VariationalAnalysis.charIndicator_of_mem hnM_mem])
      (by simp [VariationalAnalysis.charIndicator_of_mem hnM_mem])
      (Filter.Eventually.of_forall fun n ↦ ?_)
    by_cases hn : n ∈ learningBox k b
    · simp only [VariationalAnalysis.charIndicator_of_mem hnM_mem,
        VariationalAnalysis.charIndicator_of_mem hn, add_zero, EReal.coe_le_coe_iff]
      exact hnM_min hn
    · simp [VariationalAnalysis.charIndicator_of_notMem hn]
  have hx_M : ∀ z ∈ X, saaObj e d r h q g σ ζ M p.1 nM ≤ saaObj e d r h q g σ ζ M z nM := by
    intro z hz
    by_cases hzx : z = p.1
    · subst hzx; exact le_rfl
    · have hgap := hη₁_gap nM ⟨hnM_mem, hdist_lt⟩ z hz hzx
      have h1 := (abs_lt.1 (hM p.1 hx_mem nM hnM_mem)).2
      have h2 := (abs_lt.1 (hM z hz nM hnM_mem)).1
      have hδγ : δ ≤ γ / 6 := min_le_right _ _
      linarith
  refine ⟨(p.1, nM), mem_blockStationarySet_iff.2 ⟨hx_mem, hnM_mem, hcrit_M, hx_M⟩, ?_⟩
  have heq : dist (p.1, nM) p = dist nM p.2 := by
    change max (dist p.1 p.1) (dist nM p.2) = dist nM p.2
    rw [dist_self, max_eq_right dist_nonneg]
  rw [heq]
  exact hdist_lt.trans_le hη₁_le

private lemma saa_hausdorff_given_zeta {m k : ℕ} [Nonempty (Fin m)] (e b : ℝ) (hb : 0 ≤ b)
    (d : Fin k → ℝ) (r : EuclideanSpace ℝ (Fin m)) {h : Fin k → ℝ → ℝ → ℝ}
    {q : Fin k → Fin m → ℝ} (g : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ)
    {σ : Fin k → ℝ} (ζ : ℕ → ℝ) {X : Set (EuclideanSpace ℝ (Fin m))}
    (hX_fin : X.Finite) (hh : ∀ j, IsLearningStdDev (h j)) (hq : ∀ j i, 0 < q j i)
    (hσ : ∀ j, 0 < σ j)
    (hunif : ∀ ε > (0 : ℝ), ∀ᶠ M in atTop, ∀ x ∈ X, ∀ n ∈ learningBox k b,
      |saaObj e d r h q g σ ζ M x n - abstractObj e d r h q g σ x n| < ε)
    (hinf_ev : ∀ ε > (0 : ℝ), ∀ᶠ M in atTop,
      ∀ p ∈ blockStationarySet (saaObj e d r h q g σ ζ M) X (learningBox k b),
        Metric.infDist p (blockStationarySet (abstractObj e d r h q g σ) X (learningBox k b)) < ε)
    (huniq : ∀ p ∈ blockStationarySet (abstractObj e d r h q g σ) X (learningBox k b),
      ∀ z ∈ X, z ≠ p.1 → abstractObj e d r h q g σ p.1 p.2 < abstractObj e d r h q g σ z p.2) :
    Tendsto (fun M ↦ Metric.hausdorffDist
      (blockStationarySet (saaObj e d r h q g σ ζ M) X (learningBox k b))
      (blockStationarySet (abstractObj e d r h q g σ) X (learningBox k b))) atTop (𝓝 0) := by
  let S := blockStationarySet (abstractObj e d r h q g σ) X (learningBox k b)
  let S_M := fun M ↦ blockStationarySet (saaObj e d r h q g σ ζ M) X (learningBox k b)
  have hS_comp : IsCompact S := isCompact_blockStationarySet_abstractObj e b d r q g hX_fin hh hσ
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T, hT_sub, hT_fin, hT_cov⟩ :=
    Metric.finite_approx_of_totallyBounded hS_comp.totallyBounded (ε / 4) (by positivity)
  have hrev_T : ∀ᶠ M in atTop, ∀ p ∈ hT_fin.toFinset, ∃ q' ∈ S_M M, dist q' p < ε / 4 := by
    rw [Finset.eventually_all]
    intro p hp
    have hpS : p ∈ S := hT_sub (hT_fin.mem_toFinset.1 hp)
    exact eventually_exists_near_saaStationary e b hb d r g ζ hX_fin hh hq hσ hunif hpS
      (huniq p hpS) (by positivity)
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.1 (hinf_ev (ε / 2) (half_pos hε))
  obtain ⟨M₂, hM₂⟩ := eventually_atTop.1 hrev_T
  refine ⟨max M₁ M₂, fun M hM ↦ ?_⟩
  have hrev : ∀ s ∈ S, Metric.infDist s (S_M M) ≤ ε / 2 := fun s hs ↦ by
    obtain ⟨p, hpT, hsp⟩ := Set.mem_iUnion₂.1 (hT_cov hs)
    obtain ⟨q', hq'M, hqp⟩ := hM₂ M ((le_max_right _ _).trans hM) p (hT_fin.mem_toFinset.2 hpT)
    have hsp' : dist s p < ε / 4 := Metric.mem_ball.1 hsp
    have hsq' : dist s q' < ε / 2 := by
      calc dist s q' ≤ dist s p + dist p q' := dist_triangle s p q'
        _ = dist s p + dist q' p := by rw [dist_comm p q']
        _ < ε / 4 + ε / 4 := add_lt_add hsp' hqp
        _ = ε / 2 := by ring
    exact (Metric.infDist_le_dist_of_mem hq'M).trans hsq'.le
  have hhd_le : Metric.hausdorffDist (S_M M) S ≤ ε / 2 :=
    Metric.hausdorffDist_le_of_infDist (half_pos hε).le
      (fun p hp ↦ (hM₁ M ((le_max_left _ _).trans hM) p hp).le) hrev
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.hausdorffDist_nonneg]
  linarith

/-- **Theorem 5 (`thm:saa_stationary_consistency`)**: under `IsLearningStdDev`, `0 < σ`, `0 < q`,
nonempty finite `X`, `0 ≤ b`, and strict `x`-minimizer uniqueness on `S`, `S` is nonempty and
equals the blockwise/joint local-minimizer set of `F`, and on a single probability-one event under
`Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1`:
1. `S_M` is nonempty for all `M`;
2. every sequence `(x_M, n_M) ∈ S_M` admits a subsequence converging to a point in `S`;
3. `sup_{p ∈ S_M} dist(p, S) → 0` and `d_H(S_M, S) → 0` as `M → ∞`;
4. whenever `F_M(x_M, ·)` satisfies `HasQuadraticGrowthAt` at every `(x_M, n_M) ∈ S_M`, `S_M`
   equals the local-minimizer set of `F_M`. -/
theorem thm_saa_stationary_consistency {m k : ℕ} [Nonempty (Fin m)] (e b : ℝ) (hb : 0 ≤ b)
    (d : Fin k → ℝ) (r : EuclideanSpace ℝ (Fin m)) {h : Fin k → ℝ → ℝ → ℝ}
    {q : Fin k → Fin m → ℝ} (g : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ)
    {σ : Fin k → ℝ} {X : Set (EuclideanSpace ℝ (Fin m))} (hX_ne : X.Nonempty)
    (hX_fin : X.Finite) (hh : ∀ j, IsLearningStdDev (h j)) (hq : ∀ j i, 0 < q j i)
    (hσ : ∀ j, 0 < σ j)
    (huniq : ∀ p ∈ blockStationarySet (abstractObj e d r h q g σ) X (learningBox k b),
      ∀ z ∈ X, z ≠ p.1 → abstractObj e d r h q g σ p.1 p.2 < abstractObj e d r h q g σ z p.2) :
    let F := abstractObj e d r h q g σ
    let N := learningBox k b
    let S := blockStationarySet F X N
    S.Nonempty ∧
    S = {p | IsBlockwiseLocalMin F X N p.1 p.2} ∧
    (∀ p ∈ S, ∃ r₀ > (0 : ℝ), ∀ x' ∈ X ∩ Metric.ball p.1 r₀, ∀ n' ∈ N,
      F p.1 p.2 ≤ F x' n' ∧ ((x', n') ≠ p → F p.1 p.2 < F x' n')) ∧
    ∀ᵐ ζ ∂(Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1),
      let S_M := fun M ↦ blockStationarySet (saaObj e d r h q g σ ζ M) X N
      (∀ M, (S_M M).Nonempty) ∧
      (∀ (p : ℕ → EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) (M₁ : ℕ),
        (∀ M ≥ M₁, p M ∈ S_M M) →
        ∃ pBar ∈ S, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (fun t ↦ p (ψ t)) atTop (𝓝 pBar)) ∧
      Tendsto (fun M ↦ sSup ((fun p ↦ Metric.infDist p S) '' S_M M)) atTop (𝓝 0) ∧
      Tendsto (fun M ↦ Metric.hausdorffDist (S_M M) S) atTop (𝓝 0) ∧
      (∀ M, (∀ p ∈ S_M M, HasQuadraticGrowthAt
        (fun z ↦ (saaObj e d r h q g σ ζ M p.1 z : EReal) +
          VariationalAnalysis.charIndicator N z) N p.2) →
        S_M M = {p | IsBlockwiseLocalMin (saaObj e d r h q g σ ζ M) X N p.1 p.2} ∧
        ∀ p ∈ S_M M, ∃ ε > (0 : ℝ), ∃ r₀ > (0 : ℝ),
          ∀ x' ∈ X ∩ Metric.ball p.1 r₀, ∀ n' ∈ N ∩ Metric.ball p.2 ε,
            saaObj e d r h q g σ ζ M p.1 p.2 ≤ saaObj e d r h q g σ ζ M x' n' ∧
            ((x', n') ≠ p →
              saaObj e d r h q g σ ζ M p.1 p.2 < saaObj e d r h q g σ ζ M x' n')) := by
  intro F N S
  have hS_ne := nonempty_blockStationarySet_abstractObj e b hb d r q g hX_ne hX_fin hh hσ
  obtain ⟨hS_loc, hS_joint⟩ :=
    blockStationarySet_abstractObj_eq_isBlockwiseLocalMin e b d r hh hq g hσ hX_fin
  refine ⟨hS_ne, hS_loc, hS_joint, ?_⟩
  filter_upwards [saaObj_uniform_convergence_finite_ae e b hb d r hh q g hσ hX_fin,
    saa_subdiff_consistency_finite_ae e b d r hh q g hσ hX_fin] with ζ hunif hsubdiff
  obtain ⟨hsub, _, hinf_ev, hsup⟩ :=
    saa_subseq_and_supDist_given_zeta e b d r q g ζ hX_fin hh hσ hunif hsubdiff
  have hhaus :=
    saa_hausdorff_given_zeta e b hb d r g ζ hX_fin hh hq hσ hunif hinf_ev huniq
  refine ⟨fun M ↦ nonempty_blockStationarySet_saaObj e b hb d r q g ζ M hX_ne hX_fin hh hσ,
    hsub, hsup, hhaus, fun M hqg ↦
      blockStationarySet_saaObj_eq_isBlockwiseLocalMin e b d r h q g σ ζ M hX_fin hqg⟩

/-! ### Joint Intended-Domain Non-Vacuity Witness -/

/-- Joint intended-domain non-vacuity witness for `thm_saa_stationary_consistency` on
`benchmarkStdDev 1` and the non-singleton feasible set `X = facilitySet 1 1` with `g _ _ x = x 0`,
verifying `IsLearningStdDev`, `0 < q`, `0 < σ`, strict `x`-argmin uniqueness on `S`,
nonemptiness of `S` and `S_M`, and almost-sure Hausdorff convergence `d_H(S_M, S) → 0`. -/
theorem saa_consistency_benchmark_witness :
    let X : Set (EuclideanSpace ℝ (Fin 1)) := facilitySet 1 1
    let N : Set (EuclideanSpace ℝ (Fin 1)) := learningBox 1 1
    let d : Fin 1 → ℝ := fun _ ↦ 1
    let r : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    let h : Fin 1 → ℝ → ℝ → ℝ := fun _ ↦ benchmarkStdDev 1
    let q : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
    let g : Fin 1 → Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ x ↦ x 0
    let σ₀ : Fin 1 → ℝ := fun _ ↦ 1
    let S := blockStationarySet (abstractObj 0 d r h q g σ₀) X N
    X.Nonempty ∧ X.Finite ∧ (∃ x₀ ∈ X, ∃ x₁ ∈ X, x₀ ≠ x₁) ∧ S.Nonempty ∧
      S = {p | IsBlockwiseLocalMin (abstractObj 0 d r h q g σ₀) X N p.1 p.2} ∧
      ∀ᵐ ζ ∂(Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1),
        let S_M := fun M ↦ blockStationarySet (saaObj 0 d r h q g σ₀ ζ M) X N
        (∀ M, (S_M M).Nonempty) ∧ Tendsto (fun M ↦ Metric.hausdorffDist (S_M M) S) atTop (𝓝 0) := by
  let X : Set (EuclideanSpace ℝ (Fin 1)) := facilitySet 1 1
  let N : Set (EuclideanSpace ℝ (Fin 1)) := learningBox 1 1
  let d : Fin 1 → ℝ := fun _ ↦ 1
  let r : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  let h : Fin 1 → ℝ → ℝ → ℝ := fun _ ↦ benchmarkStdDev 1
  let q : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
  let g : Fin 1 → Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ x ↦ x 0
  let σ₀ : Fin 1 → ℝ := fun _ ↦ 1
  have hh : ∀ j, IsLearningStdDev (h j) := fun _ ↦ isLearningStdDev_benchmarkStdDev one_pos
  have hF_gap : ∀ z n : EuclideanSpace ℝ (Fin 1), z ∈ X → n ∈ N → z ≠ 0 →
      abstractObj 0 d r h q g σ₀ 0 n < abstractObj 0 d r h q g σ₀ z n := by
    intro z n hzX hn hzne
    have hz1 : z 0 = 1 := (mem_facilitySet_iff.1 hzX).1 0 |>.resolve_left fun h0 ↦
      hzne (by ext j; rw [Subsingleton.elim j 0]; exact h0)
    have hh_pos : 0 < h 0 (n 0) (σ₀ 0) :=
      (hh 0).1 (σ₀ 0) one_pos (n 0) (mem_learningBox_iff.1 hn 0).1
    have hloss := strictMono_normalLoss (div_lt_div_of_pos_right zero_lt_one hh_pos)
    have hr0 : r 0 = 1 := rfl
    simp_rw [abstractObj_def, abstractNonlinearObj_def, abstractNonlinearTerm_def]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, q, g, σ₀, one_mul,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.zero_apply, hz1, mul_one, hr0]
    nlinarith [hh_pos, hloss]
  have huniq : ∀ p ∈ blockStationarySet (abstractObj 0 d r h q g σ₀) X N, ∀ z ∈ X, z ≠ p.1 →
      abstractObj 0 d r h q g σ₀ p.1 p.2 < abstractObj 0 d r h q g σ₀ z p.2 := by
    intro p hp z hz hzne
    have hp_mem := mem_blockStationarySet_iff.1 hp
    have hp0 : p.1 = 0 := by_contra fun hne ↦ by
      linarith [hF_gap p.1 p.2 hp_mem.1 hp_mem.2.1 hne, hp_mem.2.2.2 0 (zero_mem_facilitySet 1 1)]
    rw [hp0] at hzne ⊢; exact hF_gap z p.2 hz hp_mem.2.1 hzne
  obtain ⟨hS_ne, hS_loc, _, hae⟩ := thm_saa_stationary_consistency 0 1 zero_le_one d r g
    (nonempty_facilitySet 1 1) (finite_facilitySet 1 1) hh (fun _ _ ↦ one_pos) (fun _ ↦ one_pos)
    huniq
  have hr_mem : r ∈ X := mem_facilitySet_iff.2 ⟨fun _ ↦ Or.inr rfl, by simp [r]⟩
  have hne0 : (0 : EuclideanSpace ℝ (Fin 1)) ≠ r := fun heq ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq; simp [r] at h0
  exact ⟨nonempty_facilitySet 1 1, finite_facilitySet 1 1,
    ⟨0, zero_mem_facilitySet 1 1, r, hr_mem, hne0⟩, hS_ne, hS_loc,
    hae.mono fun _ hζ ↦ ⟨hζ.1, hζ.2.2.2.1⟩⟩

end Papers.arxiv_2609_37489
