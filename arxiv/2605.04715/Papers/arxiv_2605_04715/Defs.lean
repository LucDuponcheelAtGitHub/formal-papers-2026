module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael T. M. Emmerich, Ksenia
   Pereverdieva, André Deutz, "On the Complexity of Minimum Riesz s-Energy Subset Selection in
   Euclidean and Ultrametric Spaces", arXiv:2605.04715, https://arxiv.org/abs/2605.04715.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Metric.DiscreteRieszEnergy

/-!
# Preliminaries, Large-Exponent MPD Limit, and Ordered One-Dimensional Comparison

Formalizes Section 2 (Preliminaries), Section 6 (The large-`s` limit and minimum pairwise
distance), and the mathematical recurrences and greedy feasibility criterion
of Section 7 (one-dimensional ordered Euclidean inputs) of Emmerich, Pereverdieva, and Deutz,
*On the Complexity of Minimum Riesz s-Energy Subset Selection in Euclidean and Ultrametric
Spaces* (`arXiv:2605.04715`).

## Main definitions

* `Papers.arxiv_2605_04715.rieszEnergy`: Definition 1 (`E_s(S)`), unordered-pair discrete
  Riesz `s`-energy of a finite subset `S` (`Emmerich2026RieszEuclideanAndUltrametric.tex:236-242`).
* `Papers.arxiv_2605_04715.IsMinRieszEnergySubset`: minimum Riesz `s`-energy `k`-subset
  optimality predicate (`Emmerich2026RieszEuclideanAndUltrametric.tex:241`).
* `Papers.arxiv_2605_04715.RSSPDecision`: the decision predicate `∃ S ⊆ X, |S| = k ∧ E_s(S) ≤ T`
  (`Emmerich2026RieszEuclideanAndUltrametric.tex:248`).
* `Papers.arxiv_2605_04715.minPairwiseDist`: minimum pairwise distance `MPD(S)` with convention
  `+∞` (`⊤`) when `|S| ≤ 1` (`Emmerich2026RieszEuclideanAndUltrametric.tex:251-255`).
* `Papers.arxiv_2605_04715.IsMaxMPDSubset`: `k`-subset maximizing `MPD(S)`.
* `Papers.arxiv_2605_04715.IsUltrametric`: Definition 2, the canonical `IsUltrametricDist`
  typeclass (`Emmerich2026RieszEuclideanAndUltrametric.tex:257-264`).
* `Papers.arxiv_2605_04715.lineMPDEndingAt` and `Papers.arxiv_2605_04715.greedyLineSelect`:
  the Section 7 Bellman value `M(i, t)` and left-to-right greedy `τ`-separated scan on sorted
  points `x₀ < x₁ < … < x_{n-1}` (`Emmerich2026RieszEuclideanAndUltrametric.tex:671-699`).

## Main results

* `Papers.arxiv_2605_04715.isUltrametric_iff_two_largest_eq`: equivalence of the ultrametric
  inequality with equality of the two largest distances in every triple (Definition 2).
* `Papers.arxiv_2605_04715.eventual_mpd_equivalence` (`\label{thm:limit}`, Proposition 1):
  on any finite metric space `(X, d)` and target cardinality `k`, there exists `s₀ > 0` such that
  for all `s ≥ s₀`, every `k`-subset minimizing `E_s` also maximizes `MPD`.
* `Papers.arxiv_2605_04715.lineMPDEndingAt_recurrence`: the Section 7 Bellman recurrence
  `M(i, t) = max_{j < i} min(M(j, t - 1), x_i - x_j)` for `t ≥ 2`.
* `Papers.arxiv_2605_04715.line_rieszEnergy_insert_cost`: the Section 7 additive Riesz insertion
  cost `E_s(S ∪ {x_i}) - E_s(S) = ∑ x ∈ S, |x_i - x| ^ (-s)`.
* `Papers.arxiv_2605_04715.exists_line_subset_mpd_ge_iff_greedy`: exactness of the Section 7
  left-to-right greedy feasibility test for one-dimensional MPD.
-/

public section

open PaperLib
open scoped ENNReal

namespace Papers.arxiv_2605_04715

/-! ### Section 2: Preliminaries -/

/-- **Definition 1 (Unordered-pair Riesz `s`-energy)**
(`Emmerich2026RieszEuclideanAndUltrametric.tex:236-242`): for a finite subset `S` of a metric
space `(X, d)` and exponent `s`, `E_s(S) = ∑_{\{u, v\} ⊆ S} d(u, v) ^ (-s)`, with `E_s(S) = 0`
when `|S| ≤ 1`. -/
public noncomputable abbrev rieszEnergy {X : Type*} [Dist X] (s : ℝ) (S : Finset X) : ℝ :=
  PaperLib.Metric.rieszEnergy s S

/-- **Definition 1 (Minimum Riesz `s`-energy subset selection)**
(`Emmerich2026RieszEuclideanAndUltrametric.tex:241`): a subset `S` of a finite metric space `X`
is an optimal `k`-subset for Riesz `s`-energy if `|S| = k` and `E_s(S) ≤ E_s(S')` for every
`k`-subset `S'` of `X`. -/
@[expose]
def IsMinRieszEnergySubset {X : Type*} [Dist X] (s : ℝ) (k : ℕ) (S : Finset X) : Prop :=
  S.card = k ∧ ∀ S' : Finset X, S'.card = k → rieszEnergy s S ≤ rieszEnergy s S'

/-- **Definition 1 (Relative minimum Riesz `s`-energy subset selection)**: a subset `S ⊆ U` is an
optimal `k`-subset of a finite candidate set `U` if `|S| = k` and `E_s(S) ≤ E_s(S')` for every
`S' ⊆ U` of size `k`. -/
@[expose]
def IsMinRieszEnergySubsetIn {X : Type*} [Dist X] (U : Finset X) (s : ℝ) (k : ℕ)
    (S : Finset X) : Prop :=
  S ⊆ U ∧ S.card = k ∧ ∀ S' : Finset X, S' ⊆ U → S'.card = k → rieszEnergy s S ≤ rieszEnergy s S'

/-- **RSSP-Decision predicate** (`Emmerich2026RieszEuclideanAndUltrametric.tex:248`): given a
finite metric space `(X, d)`, target size `k`, exponent `s > 0`, and threshold `T`, there exists
a subset `S ⊆ X` with `|S| = k` and `E_s(S) ≤ T`. -/
@[expose]
def RSSPDecision (X : Type*) [Dist X] (k : ℕ) (s T : ℝ) : Prop :=
  ∃ S : Finset X, S.card = k ∧ rieszEnergy s S ≤ T

/-- **RSSP-Decision predicate on a finite candidate subset `U ⊆ X`**
(`Emmerich2026RieszEuclideanAndUltrametric.tex:248`): there exists `S ⊆ U` with `|S| = k` and
`E_s(S) ≤ T`. -/
@[expose]
def RSSPDecisionIn {X : Type*} [Dist X] (U : Finset X) (k : ℕ) (s T : ℝ) : Prop :=
  ∃ S : Finset X, S ⊆ U ∧ S.card = k ∧ rieszEnergy s S ≤ T

/-- **Minimum pairwise distance `MPD(S)`**
(`Emmerich2026RieszEuclideanAndUltrametric.tex:251-255`): `min_{\{u, v\} ⊆ S} d(u, v)` valued in
`ℝ≥0∞`, with the convention `MPD(S) = ⊤` (`+∞`) whenever `|S| ≤ 1`. -/
public noncomputable abbrev minPairwiseDist {X : Type*} [EDist X] (S : Finset X) : ℝ≥0∞ :=
  PaperLib.Metric.minPairwiseDist S

/-- A subset `S` of a metric space `X` maximizes `MPD` among all `k`-subsets of `X`. -/
@[expose]
def IsMaxMPDSubset {X : Type*} [EDist X] (k : ℕ) (S : Finset X) : Prop :=
  S.card = k ∧ ∀ S' : Finset X, S'.card = k → minPairwiseDist S' ≤ minPairwiseDist S

/-- **Definition 2 (Ultrametric)** (`Emmerich2026RieszEuclideanAndUltrametric.tex:257-264`):
recalls Mathlib's canonical `IsUltrametricDist X` predicate
`∀ x y z : X, dist x z ≤ max (dist x y) (dist y z)`. -/
public abbrev IsUltrametric (X : Type*) [Dist X] : Prop :=
  IsUltrametricDist X

/-- **Definition 2 equivalence** (`Emmerich2026RieszEuclideanAndUltrametric.tex:263`): a metric
`d` on `X` is an ultrametric if and only if for every triple of points the two largest pairwise
distances are equal. -/
public theorem isUltrametric_iff_two_largest_eq {X : Type*} [MetricSpace X] :
    IsUltrametric X ↔
      ∀ x y z : X,
        (dist x y = dist y z ∧ dist x z ≤ dist x y) ∨
        (dist x z = dist y z ∧ dist x y ≤ dist x z) ∨
        (dist x y = dist x z ∧ dist y z ≤ dist x y) :=
  PaperLib.Metric.isUltrametricDist_iff_two_largest_eq

/-- Unordered-pair formula and `|S| ≤ 1` convention for Definition 1. -/
theorem rieszEnergy_unordered_pairs_and_small {X : Type*} [MetricSpace X] (s : ℝ)
    (S : Finset X) :
    rieszEnergy s S = ∑ t ∈ S.powersetCard 2, (minPairwiseDist t).toReal ^ (-s) ∧
      (S.card ≤ 1 → rieszEnergy s S = 0) :=
  ⟨PaperLib.Metric.rieszEnergy_eq_sum_powersetCard_two s S,
    PaperLib.Metric.rieszEnergy_of_card_le_one s⟩

/-! ### Section 6: The large-`s` limit and minimum pairwise distance (MPD) -/

/-- **Proposition 1 (Eventual minimum pairwise distance equivalence)**
(`\label{thm:limit}`, `Emmerich2026RieszEuclideanAndUltrametric.tex:629-631`): for every finite
metric space `(X, d)` and target cardinality `k`, there exists `s₀ > 0` such that for every
`s ≥ s₀`, every minimizer of `E_s` over all `k`-subsets of `X` is also a maximizer of `MPD`. -/
theorem eventual_mpd_equivalence (X : Type*) [MetricSpace X] [Finite X] (k : ℕ) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, s₀ ≤ s →
      ∀ S : Finset X, IsMinRieszEnergySubset s k S → IsMaxMPDSubset k S := by
  cases nonempty_fintype X
  obtain ⟨s₀, hs₀, hlim⟩ :=
    PaperLib.Metric.exists_forall_ge_minPairwiseDist_max_of_rieszEnergy_min
      (Finset.univ : Finset X) k
  refine ⟨s₀, hs₀, fun s hs S ⟨hcard, hmin⟩ ↦ ⟨hcard, fun T hT ↦ ?_⟩⟩
  refine hlim s hs S (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hcard⟩)
    (fun T' hT' ↦ hmin T' (Finset.mem_powersetCard.mp hT').2)
    T (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hT⟩)

/-- Non-vacuity witness for Proposition 1 (`eventual_mpd_equivalence`): on the 4-point finite
metric space `{0, 1, 3, 6} ⊂ ℝ` with `k = 3`, a Riesz-energy minimizer exists for every `s`,
and for all `s ≥ s₀` maximizes `MPD` with optimal minimum pairwise distance `3` (attained by
`{0, 3, 6}`, strictly dominating `{0, 1, 6}` which has `MPD = 1`). -/
theorem eventual_mpd_equivalence_nonvacuity :
    let U : Finset ℝ := {0, 1, 3, 6}
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, s₀ ≤ s →
      (∃ S : Finset ℝ, IsMinRieszEnergySubsetIn U s 3 S) ∧
      (∀ S : Finset ℝ, IsMinRieszEnergySubsetIn U s 3 S → minPairwiseDist S = 3) := by
  intro U
  obtain ⟨s₀, hs₀, hlim⟩ :=
    PaperLib.Metric.exists_forall_ge_minPairwiseDist_max_of_rieszEnergy_min U 3
  have hSstar_sub : ({0, 3, 6} : Finset ℝ) ⊆ U := by
    intro x hx
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl <;> simp
  have hSstar_card : ({0, 3, 6} : Finset ℝ).card = 3 := by norm_num
  have hSstar_mem : ({0, 3, 6} : Finset ℝ) ∈ U.powersetCard 3 :=
    Finset.mem_powersetCard.mpr ⟨hSstar_sub, hSstar_card⟩
  have hSstar_mpd : minPairwiseDist ({0, 3, 6} : Finset ℝ) = 3 := by
    refine le_antisymm ?_ (PaperLib.Metric.le_minPairwiseDist_iff.mpr ?_)
    · have hed : edist (0 : ℝ) 3 = 3 := by
        rw [edist_dist, Real.dist_eq]
        norm_num
      exact hed ▸ PaperLib.Metric.minPairwiseDist_le_edist (by simp) (by simp) (by norm_num)
    · intro u hu v hv huv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rw [edist_dist, Real.dist_eq]
      have h3 : (3 : ℝ≥0∞) = ENNReal.ofReal 3 := by norm_num
      rw [h3, ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)]
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
        first | exact (huv rfl).elim | norm_num
  have hmpd_ub : ∀ T ∈ U.powersetCard 3, minPairwiseDist T ≤ 3 := by
    intro T hT
    obtain ⟨hTU, hTc⟩ := Finset.mem_powersetCard.mp hT
    by_cases h1 : (1 : ℝ) ∈ T
    · by_cases h0 : (0 : ℝ) ∈ T
      · have hed : edist (0 : ℝ) 1 = 1 := by
          rw [edist_dist, Real.dist_eq]
          norm_num
        exact (PaperLib.Metric.minPairwiseDist_le_edist h0 h1 (by norm_num)).trans
          (hed ▸ by norm_num)
      · have h3 : (3 : ℝ) ∈ T := by
          by_contra h3
          have hsub : T ⊆ ({1, 6} : Finset ℝ) := by
            intro z hz
            have hzU := hTU hz
            simp only [U, Finset.mem_insert, Finset.mem_singleton] at hzU ⊢
            rcases hzU with rfl | rfl | rfl | rfl
            · exact (h0 hz).elim
            · exact Or.inl rfl
            · exact (h3 hz).elim
            · exact Or.inr rfl
          have := (Finset.card_le_card hsub).trans (by norm_num : ({1, 6} : Finset ℝ).card ≤ 2)
          omega
        have hed : edist (1 : ℝ) 3 = 2 := by
          rw [edist_dist, Real.dist_eq]
          norm_num
        exact (PaperLib.Metric.minPairwiseDist_le_edist h1 h3 (by norm_num)).trans
          (hed ▸ by norm_num)
    · have hsub : T ⊆ ({0, 3, 6} : Finset ℝ) := by
        intro z hz
        have hzU := hTU hz
        simp only [U, Finset.mem_insert, Finset.mem_singleton] at hzU ⊢
        rcases hzU with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact (h1 hz).elim
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      have heq : T = {0, 3, 6} :=
        Finset.eq_of_subset_of_card_le hsub (by rw [hTc, hSstar_card])
      rw [heq, hSstar_mpd]
  refine ⟨s₀, hs₀, fun s hs ↦ ⟨?_, fun S ⟨hSU, hSc, hSmin⟩ ↦ ?_⟩⟩
  · obtain ⟨Smin, hSmin_mem, hSmin_le⟩ :=
      Finset.exists_min_image (U.powersetCard 3) (rieszEnergy s) ⟨{0, 3, 6}, hSstar_mem⟩
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hSmin_mem
    exact ⟨Smin, hsub, hcard, fun S' hS'U hS'c ↦
      hSmin_le S' (Finset.mem_powersetCard.mpr ⟨hS'U, hS'c⟩)⟩
  · have hSmem : S ∈ U.powersetCard 3 := Finset.mem_powersetCard.mpr ⟨hSU, hSc⟩
    refine le_antisymm (hmpd_ub S hSmem) ?_
    rw [← hSstar_mpd]
    exact hlim s hs S hSmem
      (fun T hT ↦ hSmin T (Finset.mem_powersetCard.mp hT).1 (Finset.mem_powersetCard.mp hT).2)
      {0, 3, 6} hSstar_mem

/-! ### Section 7: Ordered one-dimensional MPD recurrence and greedy feasibility -/

/-- Additive insertion cost on the line (`Emmerich2026RieszEuclideanAndUltrametric.tex:676-678`):
adding a new point `x_i ∉ S` increases the discrete Riesz `s`-energy by
`∑ y ∈ S, |x_i - y| ^ (-s)`. -/
theorem line_rieszEnergy_insert_cost (s : ℝ) {S : Finset ℝ} {xi : ℝ} (hxi : xi ∉ S) :
    rieszEnergy s (insert xi S) - rieszEnergy s S = ∑ y ∈ S, |xi - y| ^ (-s) := by
  change PaperLib.Metric.rieszEnergy s (insert xi S) - PaperLib.Metric.rieszEnergy s S = _
  rw [PaperLib.Metric.rieszEnergy_insert s hxi, add_sub_cancel_left]
  exact Finset.sum_congr rfl fun y _ ↦ by rw [Real.dist_eq]

/-- Section 7 Bellman value `M(i, t)` (`Emmerich2026RieszEuclideanAndUltrametric.tex:672-675`):
maximum `minPairwiseDist` among all `t`-subsets of `{x_0, …, x_i}` ending at `x_i` (equal to `0`
when no such `t`-subset exists, and `⊤` when `t = 1`). -/
noncomputable def lineMPDEndingAt {n : ℕ} (x : Fin n → ℝ) (i : Fin n) (t : ℕ) : ℝ≥0∞ :=
  (({S ∈ (Finset.univ.filter (· ≤ i)).powersetCard t | i ∈ S} :
    Finset (Finset (Fin n)))).sup fun S ↦ minPairwiseDist (S.image x)

/-- **Section 7 Bellman recurrence for one-dimensional MPD**
(`Emmerich2026RieszEuclideanAndUltrametric.tex:673`): for strictly increasing points
`x : Fin n → ℝ`, index `i : Fin n`, and target size `t ≥ 2`,
`M(i, t) = sup_{j < i} min(M(j, t - 1), ENNReal.ofReal (x i - x j))`. -/
theorem lineMPDEndingAt_recurrence {n : ℕ} {x : Fin n → ℝ} (hx : StrictMono x) (i : Fin n)
    {t : ℕ} (ht : 2 ≤ t) :
    lineMPDEndingAt x i t =
      (Finset.univ.filter (· < i)).sup fun j ↦
        min (lineMPDEndingAt x j (t - 1)) (ENNReal.ofReal (x i - x j)) := by
  have hmpd_insert : ∀ (j : Fin n) (R : Finset (Fin n)), j ∈ R → (∀ a ∈ R, a ≤ j) → j < i →
      minPairwiseDist ((insert i R).image x) =
        min (minPairwiseDist (R.image x)) (ENNReal.ofReal (x i - x j)) := by
    intro j R hjR hRle hji
    refine le_antisymm ?_ (PaperLib.Metric.le_minPairwiseDist_iff.mpr ?_)
    · refine le_min ?_ ?_
      · exact PaperLib.Metric.minPairwiseDist_anti
          (Finset.image_subset_image (Finset.subset_insert i R))
      · have hi_mem : x i ∈ (insert i R).image x :=
          Finset.mem_image_of_mem x (Finset.mem_insert_self i R)
        have hj_mem : x j ∈ (insert i R).image x :=
          Finset.mem_image_of_mem x (Finset.mem_insert_of_mem hjR)
        have hed : edist (x i) (x j) = ENNReal.ofReal (x i - x j) := by
          rw [edist_dist, Real.dist_eq, abs_of_pos (sub_pos.mpr (hx hji))]
        exact hed ▸ PaperLib.Metric.minPairwiseDist_le_edist hi_mem hj_mem (hx hji).ne'
    · intro u hu v hv huv
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
      have hab : a ≠ b := fun h ↦ huv (by rw [h])
      rcases Finset.mem_insert.mp ha with rfl | haR <;>
        rcases Finset.mem_insert.mp hb with rfl | hbR
      · exact (hab rfl).elim
      · refine (min_le_right _ _).trans ?_
        rw [edist_dist, Real.dist_eq, abs_of_pos (sub_pos.mpr (hx ((hRle b hbR).trans_lt hji)))]
        exact ENNReal.ofReal_le_ofReal (by linarith [hx.monotone (hRle b hbR)])
      · refine (min_le_right _ _).trans ?_
        rw [edist_comm, edist_dist, Real.dist_eq,
          abs_of_pos (sub_pos.mpr (hx ((hRle a haR).trans_lt hji)))]
        exact ENNReal.ofReal_le_ofReal (by linarith [hx.monotone (hRle a haR)])
      · exact (min_le_left _ _).trans (PaperLib.Metric.minPairwiseDist_le_edist
          (Finset.mem_image_of_mem x haR) (Finset.mem_image_of_mem x hbR) huv)
  refine le_antisymm (Finset.sup_le fun S hS ↦ ?_) (Finset.sup_le fun j hj ↦ ?_)
  · obtain ⟨hSpow, hiS⟩ := Finset.mem_filter.mp hS
    obtain ⟨hSle, hScard⟩ := Finset.mem_powersetCard.mp hSpow
    set R := S.erase i
    have hRcard : R.card = t - 1 := by rw [Finset.card_erase_of_mem hiS, hScard]
    have hRne : R.Nonempty := Finset.card_pos.mp (by omega)
    set j := R.max' hRne
    have hjR : j ∈ R := Finset.max'_mem R hRne
    have hRle : ∀ a ∈ R, a ≤ j := fun a ha ↦ Finset.le_max' R a ha
    have hji : j < i := by
      obtain ⟨hj_ne, hjS⟩ := Finset.mem_erase.mp hjR
      exact lt_of_le_of_ne (Finset.mem_filter.mp (hSle hjS)).2 hj_ne
    have hRmem : R ∈ ({T ∈ (Finset.univ.filter (· ≤ j)).powersetCard (t - 1) | j ∈ T} :
        Finset (Finset (Fin n))) :=
      Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr
          ⟨fun a ha ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ a, hRle a ha⟩, hRcard⟩, hjR⟩
    have hSins : S = insert i R := (Finset.insert_erase hiS).symm
    rw [hSins, hmpd_insert j R hjR hRle hji]
    refine le_trans (min_le_min_right _ (Finset.le_sup
      (f := fun T : Finset (Fin n) ↦ minPairwiseDist (T.image x)) hRmem)) ?_
    exact Finset.le_sup (f := fun j ↦
      min (lineMPDEndingAt x j (t - 1)) (ENNReal.ofReal (x i - x j)))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hji⟩)
  · have hji : j < i := (Finset.mem_filter.mp hj).2
    set famJ := ({T ∈ (Finset.univ.filter (· ≤ j)).powersetCard (t - 1) | j ∈ T} :
      Finset (Finset (Fin n)))
    rcases famJ.eq_empty_or_nonempty with hemp | hne
    · have h0 : lineMPDEndingAt x j (t - 1) = 0 := by
        simp only [lineMPDEndingAt, famJ, hemp, Finset.sup_empty, bot_eq_zero']
      simp only [h0, zero_le, min_eq_left]
    · obtain ⟨R, hRmem, hReq⟩ :=
        Finset.exists_mem_eq_sup famJ hne fun T ↦ minPairwiseDist (T.image x)
      obtain ⟨hRpow, hjR⟩ := Finset.mem_filter.mp hRmem
      obtain ⟨hRle', hRcard⟩ := Finset.mem_powersetCard.mp hRpow
      have hRle : ∀ a ∈ R, a ≤ j := fun a ha ↦ (Finset.mem_filter.mp (hRle' ha)).2
      have hi_notMem : i ∉ R := fun hiR ↦ (hji.not_ge (hRle i hiR))
      have hSmem : insert i R ∈
          ({S ∈ (Finset.univ.filter (· ≤ i)).powersetCard t | i ∈ S} :
            Finset (Finset (Fin n))) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨fun a ha ↦ ?_, ?_⟩,
          Finset.mem_insert_self i R⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ a, ?_⟩
          rcases Finset.mem_insert.mp ha with rfl | haR
          · exact le_rfl
          · exact (hRle a haR).trans hji.le
        · rw [Finset.card_insert_of_notMem hi_notMem, hRcard]
          omega
      change min (famJ.sup fun T ↦ minPairwiseDist (T.image x)) _ ≤ _
      rw [hReq, ← hmpd_insert j R hjR hRle hji]
      exact Finset.le_sup (f := fun S : Finset (Fin n) ↦ minPairwiseDist (S.image x)) hSmem

/-- Left-to-right greedy `τ`-separated scan on a sorted list of real points
(`Emmerich2026RieszEuclideanAndUltrametric.tex:692-698`). -/
noncomputable def greedyLineAux (τ last : ℝ) : List ℝ → List ℝ
  | [] => []
  | y :: ys =>
      if last + τ ≤ y then y :: greedyLineAux τ y ys
      else greedyLineAux τ last ys

/-- Full left-to-right greedy `τ`-separated point selection: start with the leftmost point and
greedily append each subsequent point at distance at least `τ` from the last selected point. -/
noncomputable def greedyLineSelect (τ : ℝ) : List ℝ → List ℝ
  | [] => []
  | y :: ys => y :: greedyLineAux τ y ys

private theorem greedyLineAux_pairwise_and_sublist {τ : ℝ} (hτ : 0 < τ) :
    ∀ (ys : List ℝ) (last : ℝ), ys.Pairwise (· < ·) →
      (greedyLineAux τ last ys).Sublist ys ∧
        (last :: greedyLineAux τ last ys).Pairwise fun a b ↦ a + τ ≤ b
  | [], last, _ => ⟨List.Sublist.slnil, List.pairwise_singleton _ _⟩
  | y :: ys, last, hp => by
      have htail : ys.Pairwise (· < ·) := hp.tail
      unfold greedyLineAux
      split_ifs with hly
      · obtain ⟨hsub, hpw⟩ := greedyLineAux_pairwise_and_sublist hτ ys y htail
        refine ⟨hsub.cons_cons y, List.pairwise_cons.mpr ⟨fun z hz ↦ ?_, hpw⟩⟩
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact hly
        · have hyz : y + τ ≤ z := (List.pairwise_cons.mp hpw).1 z hz'
          linarith
      · obtain ⟨hsub, hpw⟩ := greedyLineAux_pairwise_and_sublist hτ ys last htail
        exact ⟨List.Sublist.cons y hsub, hpw⟩

private theorem length_le_greedyLineAux_sorted {τ : ℝ} :
    ∀ (ys sub : List ℝ) (last prev : ℝ),
      ys.Pairwise (· < ·) →
      sub.Sublist ys → last ≤ prev →
      (prev :: sub).Pairwise (fun a b ↦ a + τ ≤ b) →
      sub.length ≤ (greedyLineAux τ last ys).length
  | [], sub, _, _, _, hsub, _, _ => by
      cases List.sublist_nil.mp hsub
      exact Nat.zero_le _
  | y :: ys, sub, last, prev, hsort, hsub, hlp, hpw => by
      unfold greedyLineAux
      cases hsub with
      | cons _ hsub' =>
          split_ifs with hly
          · cases sub with
            | nil => exact Nat.zero_le _
            | cons z zs =>
                have hz_mem : z ∈ ys := hsub'.subset List.mem_cons_self
                have hyz : y ≤ z := (List.rel_of_pairwise_cons hsort hz_mem).le
                have hzs_tail : zs.Sublist ys := List.sublist_of_cons_sublist hsub'
                exact Nat.succ_le_succ
                  (length_le_greedyLineAux_sorted ys zs y z hsort.tail hzs_tail hyz hpw.tail)
          · exact length_le_greedyLineAux_sorted ys sub last prev hsort.tail hsub' hlp hpw
      | cons_cons _ hsub' =>
          have hpy : prev + τ ≤ y := (List.pairwise_cons.mp hpw).1 y List.mem_cons_self
          have hly : last + τ ≤ y := by linarith
          simp only [hly, ↓reduceIte]
          exact Nat.succ_le_succ
            (length_le_greedyLineAux_sorted ys _ y y hsort.tail hsub' le_rfl hpw.tail)

/-- **Section 7 greedy feasibility test on the line**
(`Emmerich2026RieszEuclideanAndUltrametric.tex:692-698`): for any strictly sorted list `xs` of
real points, any threshold `τ > 0`, and any target size `k`, there exists a `k`-subset
`S ⊆ xs.toFinset` with `MPD(S) ≥ τ` if and only if the left-to-right greedy selection picks at
least `k` points. -/
theorem exists_line_subset_mpd_ge_iff_greedy {xs : List ℝ} (hxs : xs.Pairwise (· < ·))
    {τ : ℝ} (hτ : 0 < τ) (k : ℕ) :
    (∃ S : Finset ℝ, S ⊆ xs.toFinset ∧ S.card = k ∧
      ENNReal.ofReal τ ≤ minPairwiseDist S) ↔
      k ≤ (greedyLineSelect τ xs).length := by
  constructor
  · rintro ⟨S, hSxs, rfl, hmpd⟩
    set sub := xs.filter (· ∈ S)
    have hsub_sl : sub.Sublist xs := List.filter_sublist
    have hsub_sort : sub.Pairwise (· < ·) := hxs.sublist hsub_sl
    have hsub_nd : sub.Nodup := hsub_sort.imp ne_of_lt
    have hsub_mem : ∀ z, z ∈ sub ↔ z ∈ S := fun z ↦ by
      rw [List.mem_filter, decide_eq_true_eq]
      exact ⟨fun h ↦ h.2, fun hz ↦ ⟨List.mem_toFinset.mp (hSxs hz), hz⟩⟩
    have hlen_eq : S.card = sub.length := by
      have htf : sub.toFinset = S := by
        ext z
        rw [List.mem_toFinset, hsub_mem]
      rw [← htf, List.toFinset_card_of_nodup hsub_nd]
    rw [hlen_eq]
    have hsub_sep : sub.Pairwise fun a b ↦ a + τ ≤ b := by
      refine List.pairwise_iff_forall_sublist.mpr fun {a b} hab ↦ ?_
      have haS : a ∈ S := (hsub_mem a).mp (hab.subset List.mem_cons_self)
      have hbS : b ∈ S := (hsub_mem b).mp (hab.subset (List.mem_cons_of_mem a List.mem_cons_self))
      have hlt : a < b := List.pairwise_iff_forall_sublist.mp hsub_sort hab
      have hed := hmpd.trans (PaperLib.Metric.minPairwiseDist_le_edist haS hbS hlt.ne)
      rw [edist_dist, Real.dist_eq, abs_of_neg (sub_neg.mpr hlt), neg_sub] at hed
      have hle : τ ≤ b - a := (ENNReal.ofReal_le_ofReal_iff (sub_pos.mpr hlt).le).mp hed
      linarith
    rcases xs with _ | ⟨x₀, rest⟩
    · cases List.sublist_nil.mp hsub_sl
      exact Nat.zero_le _
    · rcases sub with _ | ⟨s₀, srest⟩
      · exact Nat.zero_le _
      · unfold greedyLineSelect
        refine Nat.succ_le_succ ?_
        cases hsub_sl with
        | cons _ hsl' =>
            have hs₀_mem : s₀ ∈ rest := hsl'.subset List.mem_cons_self
            have hx₀_le : x₀ ≤ s₀ := (List.rel_of_pairwise_cons hxs hs₀_mem).le
            exact length_le_greedyLineAux_sorted rest srest x₀ s₀ hxs.tail
              (List.sublist_of_cons_sublist hsl') hx₀_le hsub_sep
        | cons_cons _ hsl' =>
            exact length_le_greedyLineAux_sorted rest srest x₀ x₀ hxs.tail hsl' le_rfl hsub_sep
  · intro hlen
    rcases xs with _ | ⟨x₀, rest⟩
    · have hk0 : k = 0 := Nat.eq_zero_of_le_zero hlen
      subst hk0
      exact ⟨∅, Finset.empty_subset _, Finset.card_empty, by simp⟩
    · obtain ⟨hsl, hpw⟩ := greedyLineAux_pairwise_and_sublist hτ rest x₀ hxs.tail
      set g := x₀ :: greedyLineAux τ x₀ rest
      have hg_sl : g.Sublist (x₀ :: rest) := hsl.cons_cons x₀
      have hg_sort : g.Pairwise (· < ·) := hpw.imp fun h ↦ by linarith
      have hg_nd : g.Nodup := hg_sort.imp ne_of_lt
      have hcard_g : g.toFinset.card = g.length := List.toFinset_card_of_nodup hg_nd
      obtain ⟨S, hSg, hScard⟩ := Finset.exists_subset_card_eq (hcard_g.symm ▸ hlen)
      refine ⟨S, fun z hz ↦ List.mem_toFinset.mpr (hg_sl.subset (List.mem_toFinset.mp (hSg hz))),
        hScard, (PaperLib.Metric.minPairwiseDist_anti hSg).trans' ?_⟩
      refine PaperLib.Metric.le_minPairwiseDist_iff.mpr fun u hu v hv huv ↦ ?_
      rw [List.mem_toFinset] at hu hv
      rw [edist_dist, Real.dist_eq]
      refine ENNReal.ofReal_le_ofReal ?_
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
      have hij_ne : i ≠ j := fun h ↦ huv (by simp only [h])
      rcases lt_or_gt_of_ne hij_ne with hij | hij
      · have hsep : g[i] + τ ≤ g[j] := List.pairwise_iff_getElem.mp hpw i j hi hj hij
        rw [abs_of_nonpos (by linarith)]
        linarith
      · have hsep : g[j] + τ ≤ g[i] := List.pairwise_iff_getElem.mp hpw j i hj hi hij
        rw [abs_of_nonneg (by linarith)]
        linarith

end Papers.arxiv_2605_04715
