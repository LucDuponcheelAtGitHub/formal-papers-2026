module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgios Leventidis, Evangelos Melas, "A
   Differential-Geometric Framework for Risk-Optimal Asset Reallocation", arXiv:2609.22459v1,
   https://arxiv.org/abs/2609.22459v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2609_22459.MarkowitzAndFlow
public import Papers.arxiv_2609_22459.SimplexManifold

/-!
# Herfindahl Concentration Index, Bilinear Co-Holding, and Excess Chord Crowding

This module formalizes the convex-versus-bilinear structural mechanism from Sections 4.3 and 6.6 of
`paper.tex` (`arXiv:2609.22459`), proved under standard Lean
axioms.

Specifically, the Herfindahl concentration index $\mathcal{H}(w) = \sum_i w_i^2$ is strictly
convex, attains a strict chord depression $-t(1-t)\|A - B\|^2$ along direct rebalancing
$p_0(t) = (1-t)A + tB$, and has unique global minimum $1/n$ at the simplex centroid. By contrast,
pairwise co-holding $w_i w_j$ ($i \neq j$) is bilinear and non-convex on the open simplex
$\Delta^{n-1}$, peaking along transitions that swap exposure between assets $i$ and $j$. This
drives the excess chord crowding diagnostic
$\max_{t \in [0, 1]} \sum_{(i,j) \in \mathcal{C}} p_0(t)_i p_0(t)_j - \max(\dots)$, for which we
establish an exact closed-form characterization as well as conditions for vanishing excess crowding
and monotone concentration decrease along centroid-directed corridors.

## Main declarations

* `Papers.«arxiv-2609.22459».herfindahl`,
  `Papers.«arxiv-2609.22459».herfindahl_directPath_eq`,
  `Papers.«arxiv-2609.22459».herfindahl_convex`,
  `Papers.«arxiv-2609.22459».herfindahl_strictConvex`,
  `Papers.«arxiv-2609.22459».herfindahl_midpoint_lt_max`:
  the Herfindahl index $\mathcal{H}(w) = \|w\|^2$, its exact chord-convexity defect identity,
  strict convexity on $\mathbb{R}^n$, and strict midpoint concentration reduction.
* `Papers.«arxiv-2609.22459».herfindahl_centroid`,
  `Papers.«arxiv-2609.22459».herfindahl_eq_inv_add_norm_sub_centroid`,
  `Papers.«arxiv-2609.22459».herfindahl_ge_inv_of_sum_eq_one`,
  `Papers.«arxiv-2609.22459».herfindahl_eq_inv_iff_eq_centroid`,
  `Papers.«arxiv-2609.22459».herfindahl_lt_one_of_mem_openSimplexWeights`:
  exact quadratic expansion around the simplex centroid, unique global minimum $1/n$ on the unit
  budget hyperplane, and upper bounds on $\Delta^{n-1}$.
* `Papers.«arxiv-2609.22459».coholdingPair`,
  `Papers.«arxiv-2609.22459».coholdingPair_directPath_eq`,
  `Papers.«arxiv-2609.22459».coholdingPair_midpoint_gt_max`,
  `Papers.«arxiv-2609.22459».coholdingPair_concentrated_transition`,
  `Papers.«arxiv-2609.22459».not_convexOn_coholdingPair`:
  bilinear pairwise co-holding $w_i w_j$, its exact quadratic chord identity, midpoint spikes
  for concentrated asset-swap transitions, and non-convexity on $\Delta^{n-1}$ for $i \neq j$.
* `Papers.«arxiv-2609.22459».crowdingExposure`,
  `Papers.«arxiv-2609.22459».excessChordCrowding`,
  `Papers.«arxiv-2609.22459».excessChordCrowding_eq`,
  `Papers.«arxiv-2609.22459».excessChordCrowding_singleton_eq`,
  `Papers.«arxiv-2609.22459».excessChordCrowding_eq_zero_of_monotone_coords`,
  `Papers.«arxiv-2609.22459».antitoneOn_herfindahl_directPath_centroid`,
  `Papers.«arxiv-2609.22459».sInf_herfindahl_directPath_eq_inv_of_centroid_mem`:
  total crowding exposure over $\mathcal{C}$, excess chord crowding, its closed-form quadratic
  evaluation, vanishing on coordinate-monotone transitions, and monotonicity/global-minimum
  attainment on centroid corridors.

## Source correspondence

* `paper.tex`, §4.3 (`Where large savings come from: endogenous,
  crowding-driven risk`, lines 395–416):
  `herfindahl`, `herfindahl_directPath_eq`, `herfindahl_convex`, `herfindahl_strictConvex`,
  `herfindahl_directPath_le`, `herfindahl_directPath_lt`, `herfindahl_midpoint_lt_max`,
  `coholdingPair`, `coholdingPair_directPath_eq`, `coholdingPair_midpoint_gt_max`,
  `coholdingPair_concentrated_transition`, `not_convexOn_coholdingPair`.
* `paper.tex`, §6.6 (`What predicts the saving?` and `The centroid
  as a "fixed point"`, lines 601–647):
  `crowdingExposure`, `excessChordCrowding`, `bddAbove_crowdingExposure_directPath_image`,
  `excessChordCrowding_nonneg`, `excessChordCrowding_symm`, `excessChordCrowding_zero_of_empty`,
  `excessChordCrowding_eq`, `excessChordCrowding_singleton_eq`, `excessChordCrowding_singleton_pos`,
  `sInf_herfindahl_directPath_eq_inv_of_centroid_mem`, `herfindahl_directPath_centroid_eq`,
  `antitoneOn_herfindahl_directPath_centroid`, `excessChordCrowding_eq_zero_of_monotone_coords`.
-/

@[expose] public section
noncomputable section

open Set
open scoped Topology

namespace Papers.arxiv_2609_22459

/-! ### 1. Herfindahl Concentration Index & Strict Convexity -/

section Herfindahl

/-- The Herfindahl portfolio concentration index $\mathcal{H}(w) = \sum_{i=1}^n w_i^2$. -/
def herfindahl {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, w i ^ 2

/-- Definitional unfolding of `herfindahl`. -/
theorem herfindahl_def {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) :
    herfindahl w = ∑ i : Fin n, w i ^ 2 :=
  rfl

/-- The Herfindahl index equals the squared Euclidean norm $\|w\|^2$. -/
theorem herfindahl_eq_norm_sq {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) :
    herfindahl w = ‖w‖ ^ 2 := by
  rw [herfindahl_def, ← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [sq]

/-- The Herfindahl index is always nonnegative. -/
theorem herfindahl_nonneg {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) :
    0 ≤ herfindahl w := by
  rw [herfindahl_def]
  exact Finset.sum_nonneg fun i _ ↦ sq_nonneg (w i)

/-- Exact strict-convexity chord identity for `herfindahl` along `directPath A B`:
$\mathcal{H}(p_0(t)) = (1 - t)\mathcal{H}(A) + t\mathcal{H}(B) - t(1 - t)\|A - B\|^2$. -/
theorem herfindahl_directPath_eq {n : ℕ} (A B : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    herfindahl (directPath A B t) =
      (1 - t) * herfindahl A + t * herfindahl B - t * (1 - t) * ‖A - B‖ ^ 2 := by
  have hnorm : ‖A - B‖ ^ 2 = ∑ i : Fin n, (A i - B i) ^ 2 := by
    rw [← herfindahl_eq_norm_sq (A - B), herfindahl_def]
    simp [PiLp.sub_apply]
  rw [herfindahl_def, herfindahl_def, herfindahl_def, hnorm]
  simp only [directPath_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hcoord : ∀ i : Fin n,
      ((1 - t) * A i + t * B i) ^ 2 =
        (1 - t) * A i ^ 2 + t * B i ^ 2 - t * (1 - t) * (A i - B i) ^ 2 := by
    intro i
    ring
  simp_rw [hcoord, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- `herfindahl` is strictly convex on `EuclideanSpace ℝ (Fin n)`. -/
theorem herfindahl_strictConvex (n : ℕ) :
    StrictConvexOn ℝ Set.univ (herfindahl (n := n)) := by
  refine ⟨convex_univ, fun A _ B _ hAB a b ha hb hab ↦ ?_⟩
  have ha_eq : a = 1 - b := by linarith
  subst ha_eq
  have hcombo : (1 - b) • A + b • B = directPath A B b := (directPath_def A B b).symm
  rw [smul_eq_mul, smul_eq_mul, hcombo, herfindahl_directPath_eq]
  have hnorm_pos : 0 < ‖A - B‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hAB))
  have hquad_pos : 0 < b * (1 - b) * ‖A - B‖ ^ 2 := mul_pos (mul_pos hb ha) hnorm_pos
  linarith

/-- `herfindahl` is convex on `EuclideanSpace ℝ (Fin n)`. -/
theorem herfindahl_convex (n : ℕ) : ConvexOn ℝ Set.univ (herfindahl (n := n)) :=
  (herfindahl_strictConvex n).convexOn

/-- `herfindahl` is strictly convex on the open probability simplex `openSimplexWeights n`. -/
theorem strictConvexOn_herfindahl_openSimplexWeights (n : ℕ) :
    StrictConvexOn ℝ (openSimplexWeights n) (herfindahl (n := n)) :=
  (herfindahl_strictConvex n).subset (Set.subset_univ _) (convex_openSimplexWeights n)

/-- Chord convexity inequality for `herfindahl`: for $t \in [0, 1]$,
$\mathcal{H}(p_0(t)) \le (1 - t)\mathcal{H}(A) + t\mathcal{H}(B)$. -/
theorem herfindahl_directPath_le {n : ℕ} (A B : EuclideanSpace ℝ (Fin n))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    herfindahl (directPath A B t) ≤ (1 - t) * herfindahl A + t * herfindahl B := by
  rw [herfindahl_directPath_eq]
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have hquad : 0 ≤ t * (1 - t) * ‖A - B‖ ^ 2 :=
    mul_nonneg (mul_nonneg ht.1 h1t) (sq_nonneg _)
  linarith

/-- Strict chord convexity inequality for `herfindahl`: for distinct $A \neq B$ and
$t \in (0, 1)$, $\mathcal{H}(p_0(t)) < (1 - t)\mathcal{H}(A) + t\mathcal{H}(B)$. -/
theorem herfindahl_directPath_lt {n : ℕ} {A B : EuclideanSpace ℝ (Fin n)} (hAB : A ≠ B)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    herfindahl (directPath A B t) < (1 - t) * herfindahl A + t * herfindahl B := by
  rw [herfindahl_directPath_eq]
  have h1t : 0 < 1 - t := sub_pos.mpr ht.2
  have hnorm_pos : 0 < ‖A - B‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hAB))
  have hquad : 0 < t * (1 - t) * ‖A - B‖ ^ 2 := mul_pos (mul_pos ht.1 h1t) hnorm_pos
  linarith

/-- Any interior point of the direct chord between distinct portfolios is strictly less
concentrated than the worse endpoint: $\mathcal{H}(p_0(t)) < \max(\mathcal{H}(A), \mathcal{H}(B))$
for $t \in (0, 1)$ and $A \neq B$. -/
theorem herfindahl_directPath_lt_max {n : ℕ} {A B : EuclideanSpace ℝ (Fin n)} (hAB : A ≠ B)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    herfindahl (directPath A B t) < max (herfindahl A) (herfindahl B) := by
  have hlt := herfindahl_directPath_lt hAB ht
  have h1t : 0 ≤ 1 - t := (sub_pos.mpr ht.2).le
  have hleA : (1 - t) * herfindahl A ≤ (1 - t) * max (herfindahl A) (herfindahl B) :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) h1t
  have hleB : t * herfindahl B ≤ t * max (herfindahl A) (herfindahl B) :=
    mul_le_mul_of_nonneg_left (le_max_right _ _) ht.1.le
  linarith

/-- Midpoint diversification along the direct chord: for $A \neq B$,
$\mathcal{H}(p_0(1/2)) < \max(\mathcal{H}(A), \mathcal{H}(B))$. -/
theorem herfindahl_midpoint_lt_max {n : ℕ} {A B : EuclideanSpace ℝ (Fin n)} (hAB : A ≠ B) :
    herfindahl (directPath A B (1 / 2)) < max (herfindahl A) (herfindahl B) :=
  herfindahl_directPath_lt_max hAB ⟨by norm_num, by norm_num⟩

/-- For $n \neq 0$, the Herfindahl concentration of the simplex centroid is $1/n$. -/
@[simp, grind =]
theorem herfindahl_centroid (n : ℕ) [NeZero n] :
    herfindahl (centroid n) = (n : ℝ)⁻¹ := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [herfindahl_def]
  simp only [centroid_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hn]

/-- Exact quadratic decomposition around the centroid on the unit-budget hyperplane:
$\mathcal{H}(w) = \frac{1}{n} + \|w - c\|^2$ whenever $\sum_i w_i = 1$. -/
theorem herfindahl_eq_inv_add_norm_sub_centroid {n : ℕ} [NeZero n]
    {w : EuclideanSpace ℝ (Fin n)} (hw : ∑ i : Fin n, w i = 1) :
    herfindahl w = (n : ℝ)⁻¹ + ‖w - centroid n‖ ^ 2 := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hnorm : ‖w - centroid n‖ ^ 2 = ∑ i : Fin n, (w i - (n : ℝ)⁻¹) ^ 2 := by
    rw [← herfindahl_eq_norm_sq (w - centroid n), herfindahl_def]
    simp [PiLp.sub_apply, centroid_apply]
  rw [hnorm]
  have hcoord : ∀ i : Fin n,
      (w i - (n : ℝ)⁻¹) ^ 2 = w i ^ 2 - 2 * (n : ℝ)⁻¹ * w i + ((n : ℝ)⁻¹) ^ 2 := by
    intro i
    ring
  simp_rw [hcoord, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hw,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← herfindahl_def]
  field_simp [hn]
  ring

/-- Global lower bound on the budget hyperplane: $\frac{1}{n} \le \mathcal{H}(w)$ whenever
$\sum_i w_i = 1$. -/
theorem herfindahl_ge_inv_of_sum_eq_one {n : ℕ} [NeZero n]
    {w : EuclideanSpace ℝ (Fin n)} (hw : ∑ i : Fin n, w i = 1) :
    (n : ℝ)⁻¹ ≤ herfindahl w := by
  rw [herfindahl_eq_inv_add_norm_sub_centroid hw]
  linarith [sq_nonneg ‖w - centroid n‖]

/-- Uniqueness of the global minimum of $\mathcal{H}$ on the unit-budget hyperplane:
for $\sum_i w_i = 1$, $\mathcal{H}(w) = \frac{1}{n}$ if and only if $w$ is `centroid n`. -/
theorem herfindahl_eq_inv_iff_eq_centroid {n : ℕ} [NeZero n]
    {w : EuclideanSpace ℝ (Fin n)} (hw : ∑ i : Fin n, w i = 1) :
    herfindahl w = (n : ℝ)⁻¹ ↔ w = centroid n := by
  rw [herfindahl_eq_inv_add_norm_sub_centroid hw]
  constructor
  · intro h
    have hsq : ‖w - centroid n‖ ^ 2 = 0 := by linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  · rintro rfl
    simp

/-- On the open probability simplex `openSimplexWeights n`, $\mathcal{H}(w) \le 1$. -/
theorem herfindahl_le_one_of_mem_openSimplexWeights {n : ℕ}
    {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ openSimplexWeights n) :
    herfindahl w ≤ 1 := by
  rw [mem_openSimplexWeights_iff] at hw
  have hle_one : ∀ i : Fin n, w i ≤ 1 := fun i ↦ by
    rw [← hw.2]
    exact Finset.single_le_sum (fun j _ ↦ (hw.1 j).le) (Finset.mem_univ i)
  rw [herfindahl_def]
  calc ∑ i : Fin n, w i ^ 2
      ≤ ∑ i : Fin n, w i := Finset.sum_le_sum fun i _ ↦ by
        have hpos := hw.1 i
        have h1 := hle_one i
        nlinarith
    _ = 1 := hw.2

/-- For $n \ge 2$ assets, every portfolio in the open probability simplex satisfies
$\mathcal{H}(w) < 1$. -/
theorem herfindahl_lt_one_of_mem_openSimplexWeights {n : ℕ} (hn : 2 ≤ n)
    {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ openSimplexWeights n) :
    herfindahl w < 1 := by
  rw [mem_openSimplexWeights_iff] at hw
  have hlt_one : ∀ i : Fin n, w i < 1 := fun i ↦ by
    let j : Fin n := ⟨if (i : ℕ) = 0 then 1 else 0, by split_ifs <;> omega⟩
    have hij : j ≠ i := by
      intro h
      have hval := congrArg Fin.val h
      dsimp [j] at hval
      split_ifs at hval <;> omega
    have hadd : w i + w j ≤ ∑ k : Fin n, w k := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      exact add_le_add le_rfl
        (Finset.single_le_sum (fun k _ ↦ (hw.1 k).le)
          (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ j⟩))
    linarith [hw.1 j, hw.2]
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  rw [herfindahl_def, ← hw.2]
  refine Finset.sum_lt_sum_of_nonempty hne fun i _ ↦ ?_
  have hpos := hw.1 i
  have h1 := hlt_one i
  nlinarith

end Herfindahl

/-! ### 2. Bilinear Co-Holding & Non-Convexity -/

section CoholdingPair

/-- Pairwise bilinear co-holding exposure $w_i w_j$ of two assets $i, j$. -/
def coholdingPair {n : ℕ} (i j : Fin n) (w : EuclideanSpace ℝ (Fin n)) : ℝ :=
  w i * w j

/-- Definitional unfolding of `coholdingPair`. -/
theorem coholdingPair_def {n : ℕ} (i j : Fin n) (w : EuclideanSpace ℝ (Fin n)) :
    coholdingPair i j w = w i * w j :=
  rfl

/-- Symmetry of pairwise co-holding in the asset indices. -/
theorem coholdingPair_symm {n : ℕ} (i j : Fin n) (w : EuclideanSpace ℝ (Fin n)) :
    coholdingPair i j w = coholdingPair j i w :=
  mul_comm (w i) (w j)

/-- Nonnegativity of `coholdingPair` on nonnegative weight vectors. -/
theorem coholdingPair_nonneg {n : ℕ} (i j : Fin n) {w : EuclideanSpace ℝ (Fin n)}
    (hw : ∀ k : Fin n, 0 ≤ w k) :
    0 ≤ coholdingPair i j w :=
  mul_nonneg (hw i) (hw j)

/-- Exact quadratic chord identity for `coholdingPair i j` along `directPath A B`:
$(p_0(t))_i (p_0(t))_j = (1 - t) A_i A_j + t B_i B_j + t(1 - t)(A_i - B_i)(B_j - A_j)$. -/
theorem coholdingPair_directPath_eq {n : ℕ} (i j : Fin n)
    (A B : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    coholdingPair i j (directPath A B t) =
      (1 - t) * coholdingPair i j A + t * coholdingPair i j B +
        t * (1 - t) * (A i - B i) * (B j - A j) := by
  simp only [coholdingPair_def, directPath_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Midpoint formula for `coholdingPair i j`:
$p_0(1/2)_i p_0(1/2)_j = \frac{1}{2}(A_i A_j + B_i B_j) + \frac{1}{4}(A_i - B_i)(B_j - A_j)$. -/
theorem coholdingPair_midpoint_eq {n : ℕ} (i j : Fin n)
    (A B : EuclideanSpace ℝ (Fin n)) :
    coholdingPair i j (directPath A B (1 / 2)) =
      (coholdingPair i j A + coholdingPair i j B) / 2 +
        (1 / 4) * (A i - B i) * (B j - A j) := by
  rw [coholdingPair_directPath_eq]
  ring

/-- Exact necessary and sufficient condition for the chord midpoint co-holding to strictly exceed
both endpoints: `2 * |coholdingPair i j A - coholdingPair i j B| < (A i - B i) * (B j - A j)`. -/
theorem coholdingPair_midpoint_gt_max_iff {n : ℕ} (i j : Fin n)
    (A B : EuclideanSpace ℝ (Fin n)) :
    max (coholdingPair i j A) (coholdingPair i j B) <
        coholdingPair i j (directPath A B (1 / 2)) ↔
      2 * |coholdingPair i j A - coholdingPair i j B| < (A i - B i) * (B j - A j) := by
  rw [coholdingPair_midpoint_eq, max_def]
  split_ifs with h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    constructor <;> intro hk <;> linarith
  · rw [abs_of_pos (sub_pos.mpr (not_le.mp h))]
    constructor <;> intro hk <;> linarith

/-- Whenever the opposing cross-variation `(A i - B i) * (B j - A j)` strictly dominates twice the
endpoint spread, the chord midpoint co-holding strictly exceeds both endpoints. -/
theorem coholdingPair_midpoint_gt_max {n : ℕ} (i j : Fin n)
    {A B : EuclideanSpace ℝ (Fin n)}
    (h : 2 * |coholdingPair i j A - coholdingPair i j B| < (A i - B i) * (B j - A j)) :
    max (coholdingPair i j A) (coholdingPair i j B) <
      coholdingPair i j (directPath A B (1 / 2)) :=
  (coholdingPair_midpoint_gt_max_iff i j A B).mpr h

/-- Concentrated asset-swap transition (§4.3): if `A` is concentrated in asset `i` (`A i ≥ 1 - ε`,
`A j ≤ ε`) and `B` is concentrated in asset `j` (`B j ≥ 1 - ε`, `B i ≤ ε`) on the simplex, then
both endpoints satisfy $w_i w_j \le \varepsilon$, whereas the chord midpoint satisfies
$w_i w_j > (1 - \varepsilon)^2 / 4$ (strictly larger than both endpoints whenever
$\varepsilon \le 1/6$). -/
theorem coholdingPair_concentrated_transition {n : ℕ} {i j : Fin n}
    {A B : EuclideanSpace ℝ (Fin n)} {ε : ℝ}
    (hA : A ∈ openSimplexWeights n) (hB : B ∈ openSimplexWeights n)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hAi : 1 - ε ≤ A i) (hAj : A j ≤ ε) (hBj : 1 - ε ≤ B j) (hBi : B i ≤ ε) :
    coholdingPair i j A ≤ ε ∧
      coholdingPair i j B ≤ ε ∧
      (1 - ε) ^ 2 / 4 < coholdingPair i j (directPath A B (1 / 2)) := by
  rw [mem_openSimplexWeights_iff] at hA hB
  have hAi_le : A i ≤ 1 := by
    rw [← hA.2]
    exact Finset.single_le_sum (fun k _ ↦ (hA.1 k).le) (Finset.mem_univ i)
  have hBj_le : B j ≤ 1 := by
    rw [← hB.2]
    exact Finset.single_le_sum (fun k _ ↦ (hB.1 k).le) (Finset.mem_univ j)
  have hcA : coholdingPair i j A ≤ ε := by
    rw [coholdingPair_def]
    calc A i * A j ≤ 1 * ε := mul_le_mul hAi_le hAj (hA.1 j).le zero_le_one
      _ = ε := one_mul ε
  have hcB : coholdingPair i j B ≤ ε := by
    rw [coholdingPair_def]
    calc B i * B j ≤ ε * 1 := mul_le_mul hBi hBj_le (hB.1 j).le hε0
      _ = ε := mul_one ε
  have hmid_i : (1 - ε) / 2 < directPath A B (1 / 2) i := by
    simp only [directPath_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linarith [hB.1 i]
  have hmid_j : (1 - ε) / 2 < directPath A B (1 / 2) j := by
    simp only [directPath_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linarith [hA.1 j]
  have hnn : 0 ≤ (1 - ε) / 2 := by linarith
  have hmid : (1 - ε) ^ 2 / 4 < coholdingPair i j (directPath A B (1 / 2)) := by
    rw [coholdingPair_def]
    calc (1 - ε) ^ 2 / 4 = ((1 - ε) / 2) * ((1 - ε) / 2) := by ring
      _ < directPath A B (1 / 2) i * directPath A B (1 / 2) j :=
        mul_lt_mul' hmid_i.le hmid_j hnn (by linarith)
  exact ⟨hcA, hcB, hmid⟩

/-- For $\varepsilon \in [0, 1/6]$, a concentrated asset-swap transition from asset $i$ to asset $j$
strictly spikes above both endpoints at the chord midpoint:
$\max(A_i A_j, B_i B_j) < p_0(1/2)_i p_0(1/2)_j$. -/
theorem coholdingPair_concentrated_transition_gt_max {n : ℕ} {i j : Fin n}
    {A B : EuclideanSpace ℝ (Fin n)} {ε : ℝ}
    (hA : A ∈ openSimplexWeights n) (hB : B ∈ openSimplexWeights n)
    (hε0 : 0 ≤ ε) (hε6 : ε ≤ 1 / 6)
    (hAi : 1 - ε ≤ A i) (hAj : A j ≤ ε) (hBj : 1 - ε ≤ B j) (hBi : B i ≤ ε) :
    max (coholdingPair i j A) (coholdingPair i j B) <
      coholdingPair i j (directPath A B (1 / 2)) := by
  have hε1 : ε ≤ 1 := by linarith
  obtain ⟨hcA, hcB, hmid⟩ :=
    coholdingPair_concentrated_transition hA hB hε0 hε1 hAi hAj hBj hBi
  have hgap : ε < (1 - ε) ^ 2 / 4 := by
    have hdiff : (1 - ε) ^ 2 / 4 - ε = (1 - 6 * ε + ε ^ 2) / 4 := by ring
    have h16 : 0 ≤ 1 - 6 * ε := by linarith
    rcases eq_or_lt_of_le hε0 with rfl | hε_pos
    · norm_num
    · have hpos : 0 < ε ^ 2 := sq_pos_of_pos hε_pos
      linarith
  exact (max_le hcA hcB).trans_lt (hgap.trans hmid)

/-- If in a concentrated transition both midpoint averages are at least $1/2$
(i.e. $A_i + B_i \ge 1$ and $A_j + B_j \ge 1$), then the chord midpoint co-holding is at least
$1/4$. -/
theorem coholdingPair_midpoint_ge_quarter {n : ℕ} {i j : Fin n}
    {A B : EuclideanSpace ℝ (Fin n)} (hi : 1 ≤ A i + B i) (hj : 1 ≤ A j + B j) :
    (1 / 4 : ℝ) ≤ coholdingPair i j (directPath A B (1 / 2)) := by
  rw [coholdingPair_def]
  simp only [directPath_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have h1 : (1 / 2 : ℝ) ≤ (1 - 1 / 2) * A i + 1 / 2 * B i := by linarith
  have h2 : (1 / 2 : ℝ) ≤ (1 - 1 / 2) * A j + 1 / 2 * B j := by linarith
  nlinarith

/-- On a single diagonal coordinate $i = j$, `coholdingPair i i` is convex on $\mathbb{R}^n$. -/
theorem convexOn_coholdingPair_self {n : ℕ} (i : Fin n) :
    ConvexOn ℝ Set.univ (coholdingPair i i) := by
  refine ⟨convex_univ, fun A _ B _ a b ha hb hab ↦ ?_⟩
  have ha_eq : a = 1 - b := by linarith
  subst ha_eq
  have hcombo : (1 - b) • A + b • B = directPath A B b := (directPath_def A B b).symm
  rw [smul_eq_mul, smul_eq_mul, hcombo, coholdingPair_directPath_eq]
  have hsq : b * (1 - b) * (A i - B i) * (B i - A i) = -(b * (1 - b) * (A i - B i) ^ 2) := by
    ring
  have hnn : 0 ≤ b * (1 - b) * (A i - B i) ^ 2 := mul_nonneg (mul_nonneg hb ha) (sq_nonneg _)
  linarith

/-- Non-convexity of bilinear co-holding on the open probability simplex (§4.3): for any two
distinct assets $i \neq j$, `coholdingPair i j` is not convex on `openSimplexWeights n`. -/
theorem not_convexOn_coholdingPair {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    ¬ ConvexOn ℝ (openSimplexWeights n) (coholdingPair i j) := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr i.pos
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  let δ : ℝ := (2 * (n : ℝ))⁻¹
  have hδ_pos : 0 < δ := inv_pos.mpr (by positivity)
  let dvec : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 (fun k : Fin n ↦ (if k = i then (1 : ℝ) else 0) - if k = j then 1 else 0)
  let A : EuclideanSpace ℝ (Fin n) := centroid n + δ • dvec
  let B : EuclideanSpace ℝ (Fin n) := centroid n - δ • dvec
  have hA_coord : ∀ k : Fin n, 0 < A k := fun k ↦ by
    have hd : -1 ≤ dvec k := by
      dsimp [dvec]
      split_ifs <;> norm_num
    have hmul : -δ ≤ δ * dvec k := by nlinarith
    have hsub : (n : ℝ)⁻¹ - δ = δ := by dsimp [δ]; field_simp [hn_ne]; ring
    simp only [A, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, centroid_apply]
    linarith
  have hB_coord : ∀ k : Fin n, 0 < B k := fun k ↦ by
    have hd : dvec k ≤ 1 := by
      dsimp [dvec]
      split_ifs <;> norm_num
    have hmul : δ * dvec k ≤ δ := by nlinarith
    have hsub : (n : ℝ)⁻¹ - δ = δ := by dsimp [δ]; field_simp [hn_ne]; ring
    simp only [B, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, centroid_apply]
    linarith
  have hsum_dvec : ∑ k : Fin n, dvec k = 0 := by
    simp [dvec, Finset.sum_sub_distrib]
  have hsum_c : ∑ k : Fin n, centroid n k = 1 := by
    have : NeZero n := ⟨Nat.ne_of_gt i.pos⟩
    exact sum_centroid_eq_one n
  have hA_mem : A ∈ openSimplexWeights n := by
    refine (mem_openSimplexWeights_iff).mpr ⟨hA_coord, ?_⟩
    simp only [A, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hsum_c, hsum_dvec, mul_zero, add_zero]
  have hB_mem : B ∈ openSimplexWeights n := by
    refine (mem_openSimplexWeights_iff).mpr ⟨hB_coord, ?_⟩
    simp only [B, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hsum_c, hsum_dvec, mul_zero, sub_zero]
  intro hconv
  have hle := hconv.2 hA_mem hB_mem (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hcombo : (1 / 2 : ℝ) • A + (1 / 2 : ℝ) • B = directPath A B (1 / 2) := by
    rw [directPath_def]
    norm_num
  rw [hcombo, smul_eq_mul, smul_eq_mul, coholdingPair_directPath_eq] at hle
  have hdi : dvec i = 1 := by simp [dvec, hij]
  have hdj : dvec j = -1 := by simp [dvec, hij.symm]
  have hAi_sub : A i - B i = 2 * δ := by
    simp only [A, B, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hdi, mul_one]
    ring
  have hBj_sub : B j - A j = 2 * δ := by
    simp only [A, B, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hdj]
    ring
  have hquad_pos : 0 < (1 / 2 : ℝ) * (1 - 1 / 2) * (A i - B i) * (B j - A j) := by
    rw [hAi_sub, hBj_sub]
    positivity
  linarith

end CoholdingPair

/-! ### 3. Excess Chord Crowding & Centroid Collinearity -/

section ExcessCrowdingAndCentroid

/-- Total pairwise crowding exposure $\sum_{(i, j) \in \mathcal{C}} w_i w_j$ over a finset
$\mathcal{C}$ of asset pairs. -/
def crowdingExposure {n : ℕ} (C : Finset (Fin n × Fin n))
    (w : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ p ∈ C, w p.1 * w p.2

/-- Definitional unfolding of `crowdingExposure`. -/
theorem crowdingExposure_def {n : ℕ} (C : Finset (Fin n × Fin n))
    (w : EuclideanSpace ℝ (Fin n)) :
    crowdingExposure C w = ∑ p ∈ C, w p.1 * w p.2 :=
  rfl

/-- Expansion of `crowdingExposure` in terms of `coholdingPair`. -/
theorem crowdingExposure_eq_sum_coholdingPair {n : ℕ} (C : Finset (Fin n × Fin n))
    (w : EuclideanSpace ℝ (Fin n)) :
    crowdingExposure C w = ∑ p ∈ C, coholdingPair p.1 p.2 w :=
  rfl

/-- Total crowding exposure over the empty pair set vanishes. -/
@[simp, grind =]
theorem crowdingExposure_empty {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) :
    crowdingExposure (∅ : Finset (Fin n × Fin n)) w = 0 := by
  simp [crowdingExposure_def]

/-- Total crowding exposure over a singleton pair `{(i, j)}` equals `coholdingPair i j w`. -/
@[simp, grind =]
theorem crowdingExposure_singleton {n : ℕ} (i j : Fin n) (w : EuclideanSpace ℝ (Fin n)) :
    crowdingExposure ({(i, j)} : Finset (Fin n × Fin n)) w = coholdingPair i j w := by
  simp [crowdingExposure_def, coholdingPair_def]

/-- Nonnegativity of `crowdingExposure` on nonnegative weight vectors. -/
theorem crowdingExposure_nonneg {n : ℕ} (C : Finset (Fin n × Fin n))
    {w : EuclideanSpace ℝ (Fin n)} (hw : ∀ k : Fin n, 0 ≤ w k) :
    0 ≤ crowdingExposure C w := by
  rw [crowdingExposure_def]
  exact Finset.sum_nonneg fun p _ ↦ mul_nonneg (hw p.1) (hw p.2)

/-- Continuity of `crowdingExposure C` on `EuclideanSpace ℝ (Fin n)`. -/
theorem continuous_crowdingExposure {n : ℕ} (C : Finset (Fin n × Fin n)) :
    Continuous (crowdingExposure C) := by
  induction C using Finset.induction_on with
  | empty =>
    have hconst : crowdingExposure (∅ : Finset (Fin n × Fin n)) = fun _ ↦ 0 := by
      ext w; exact crowdingExposure_empty w
    rw [hconst]
    exact continuous_const
  | @insert a s ha ih =>
    have hins : crowdingExposure (insert a s) =
        fun w ↦ w a.1 * w a.2 + crowdingExposure s w := by
      ext w
      simp only [crowdingExposure_def, Finset.sum_insert ha]
    rw [hins]
    exact (((EuclideanSpace.proj a.1).continuous).mul
      ((EuclideanSpace.proj a.2).continuous)).add ih

/-- Exact quadratic chord identity for `crowdingExposure C` along `directPath A B`:
$\sum_{(i,j) \in \mathcal{C}} p_0(t)_i p_0(t)_j = (1 - t)\,\mathrm{exp}(A) + t\,\mathrm{exp}(B) +
t(1 - t)\sum_{(i,j)\in\mathcal{C}} (A_i - B_i)(B_j - A_j)$. -/
theorem crowdingExposure_directPath_eq {n : ℕ} (C : Finset (Fin n × Fin n))
    (A B : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    crowdingExposure C (directPath A B t) =
      (1 - t) * crowdingExposure C A + t * crowdingExposure C B +
        t * (1 - t) * ∑ p ∈ C, (A p.1 - B p.1) * (B p.2 - A p.2) := by
  simp only [crowdingExposure_eq_sum_coholdingPair, coholdingPair_directPath_eq,
    Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc]

/-- Excess chord crowding (§6.6): the peak crowding exposure along the straight line
$p_0(t)$ ($t \in [0, 1]$) minus the larger of the two endpoint exposures. -/
def excessChordCrowding {n : ℕ} (C : Finset (Fin n × Fin n))
    (A B : EuclideanSpace ℝ (Fin n)) : ℝ :=
  sSup ((fun t : ℝ ↦ crowdingExposure C (directPath A B t)) '' Set.Icc 0 1) -
    max (crowdingExposure C A) (crowdingExposure C B)

/-- Definitional unfolding of `excessChordCrowding`. -/
theorem excessChordCrowding_def {n : ℕ} (C : Finset (Fin n × Fin n))
    (A B : EuclideanSpace ℝ (Fin n)) :
    excessChordCrowding C A B =
      sSup ((fun t : ℝ ↦ crowdingExposure C (directPath A B t)) '' Set.Icc 0 1) -
        max (crowdingExposure C A) (crowdingExposure C B) :=
  rfl

/-- Boundedness above of the crowding exposure image along the closed direct chord `[0, 1]`. -/
theorem bddAbove_crowdingExposure_directPath_image {n : ℕ} (C : Finset (Fin n × Fin n))
    (A B : EuclideanSpace ℝ (Fin n)) :
    BddAbove ((fun t : ℝ ↦ crowdingExposure C (directPath A B t)) '' Set.Icc 0 1) :=
  (isCompact_Icc.image
    ((continuous_crowdingExposure C).comp (contDiff_directPath (m := 0) A B).continuous)).bddAbove

/-- Excess chord crowding is always nonnegative because both endpoints belong to `[0, 1]`. -/
theorem excessChordCrowding_nonneg {n : ℕ} (C : Finset (Fin n × Fin n))
    (A B : EuclideanSpace ℝ (Fin n)) :
    0 ≤ excessChordCrowding C A B := by
  have hbdd := bddAbove_crowdingExposure_directPath_image C A B
  have hA : crowdingExposure C A ≤
      sSup ((fun t : ℝ ↦ crowdingExposure C (directPath A B t)) '' Set.Icc 0 1) :=
    le_csSup hbdd ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
  have hB : crowdingExposure C B ≤
      sSup ((fun t : ℝ ↦ crowdingExposure C (directPath A B t)) '' Set.Icc 0 1) :=
    le_csSup hbdd ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩
  rw [excessChordCrowding_def]
  exact sub_nonneg.mpr (max_le hA hB)

/-- Along the chord $t \in [0, 1]$, crowding exposure never exceeds the worst endpoint plus
`excessChordCrowding`. -/
theorem crowdingExposure_directPath_le_max_add_excessChordCrowding {n : ℕ}
    (C : Finset (Fin n × Fin n)) (A B : EuclideanSpace ℝ (Fin n))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    crowdingExposure C (directPath A B t) ≤
      max (crowdingExposure C A) (crowdingExposure C B) + excessChordCrowding C A B := by
  have hle : crowdingExposure C (directPath A B t) ≤
      sSup ((fun s : ℝ ↦ crowdingExposure C (directPath A B s)) '' Set.Icc 0 1) :=
    le_csSup (bddAbove_crowdingExposure_directPath_image C A B) ⟨t, ht, rfl⟩
  rw [excessChordCrowding_def]
  linarith

private lemma directPath_symm {n : ℕ} (A B : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    directPath A B t = directPath B A (1 - t) := by
  ext i
  simp only [directPath_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Symmetry of excess chord crowding under reversing endpoints $A \leftrightarrow B$. -/
theorem excessChordCrowding_symm {n : ℕ} (C : Finset (Fin n × Fin n))
    (A B : EuclideanSpace ℝ (Fin n)) :
    excessChordCrowding C A B = excessChordCrowding C B A := by
  have himg :
      (fun t : ℝ ↦ crowdingExposure C (directPath A B t)) '' Set.Icc 0 1 =
        (fun t : ℝ ↦ crowdingExposure C (directPath B A t)) '' Set.Icc 0 1 := by
    ext y
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨1 - t, ⟨sub_nonneg.mpr ht.2, by linarith [ht.1]⟩, ?_⟩
      dsimp only
      rw [← directPath_symm]
    · rintro ⟨t, ht, rfl⟩
      refine ⟨1 - t, ⟨sub_nonneg.mpr ht.2, by linarith [ht.1]⟩, ?_⟩
      dsimp only
      rw [directPath_symm B A t]
  rw [excessChordCrowding_def, excessChordCrowding_def, himg, max_comm]

/-- Excess chord crowding vanishes when the crowded pair set is empty. -/
@[simp, grind =]
theorem excessChordCrowding_zero_of_empty {n : ℕ} (A B : EuclideanSpace ℝ (Fin n)) :
    excessChordCrowding (∅ : Finset (Fin n × Fin n)) A B = 0 := by
  have himg :
      (fun t : ℝ ↦ crowdingExposure (∅ : Finset (Fin n × Fin n)) (directPath A B t)) ''
          Set.Icc 0 1 =
        {0} := by
    ext y
    simp only [crowdingExposure_empty, mem_image, mem_Icc, mem_singleton_iff]
    constructor
    · rintro ⟨_, _, rfl⟩; rfl
    · rintro rfl; exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  rw [excessChordCrowding_def, himg, csSup_singleton]
  simp only [crowdingExposure_empty, max_self, sub_self]

/-- Excess chord crowding vanishes on a constant transition $A \to A$. -/
@[simp, grind =]
theorem excessChordCrowding_self {n : ℕ} (C : Finset (Fin n × Fin n))
    (A : EuclideanSpace ℝ (Fin n)) :
    excessChordCrowding C A A = 0 := by
  have hconst : ∀ t : ℝ, directPath A A t = A := fun t ↦ by
    ext i
    simp only [directPath_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have himg :
      (fun t : ℝ ↦ crowdingExposure C (directPath A A t)) '' Set.Icc 0 1 =
        {crowdingExposure C A} := by
    ext y
    simp only [hconst, mem_image, mem_Icc, mem_singleton_iff]
    constructor
    · rintro ⟨_, _, rfl⟩; rfl
    · rintro rfl; exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  rw [excessChordCrowding_def, himg, csSup_singleton, max_self, sub_self]

/-- Closed-form evaluation of `excessChordCrowding C A B` in the interior-peak regime:
when the endpoint jump satisfies $|E(B) - E(A)| < q$ where
$q = \sum_{(i, j) \in \mathcal{C}} (A_i - B_i)(B_j - A_j)$, the chord peaks at the interior
parameter $t^\star = \frac{1}{2} + \frac{E(B) - E(A)}{2 q} \in (0, 1)$ with excess crowding
$\frac{(q - |E(B) - E(A)|)^2}{4 q} > 0$. -/
theorem excessChordCrowding_eq_of_lt {n : ℕ} (C : Finset (Fin n × Fin n))
    {A B : EuclideanSpace ℝ (Fin n)}
    (h : |crowdingExposure C B - crowdingExposure C A| <
      ∑ p ∈ C, (A p.1 - B p.1) * (B p.2 - A p.2)) :
    excessChordCrowding C A B =
      ((∑ p ∈ C, (A p.1 - B p.1) * (B p.2 - A p.2)) -
          |crowdingExposure C B - crowdingExposure C A|) ^ 2 /
        (4 * ∑ p ∈ C, (A p.1 - B p.1) * (B p.2 - A p.2)) := by
  set g0 := crowdingExposure C A
  set g1 := crowdingExposure C B
  set d := g1 - g0
  set q := ∑ p ∈ C, (A p.1 - B p.1) * (B p.2 - A p.2)
  have hq : 0 < q := (abs_nonneg d).trans_lt h
  obtain ⟨hd_neg, hd_pos⟩ := abs_lt.mp h
  let tStar : ℝ := (q + d) / (2 * q)
  have htStar_mem : tStar ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (by linarith) (by positivity), ?_⟩
    rw [div_le_one (by positivity)]
    linarith
  have hquad : ∀ t : ℝ,
      crowdingExposure C (directPath A B tStar) - crowdingExposure C (directPath A B t) =
        q * (t - tStar) ^ 2 := fun t ↦ by
    rw [crowdingExposure_directPath_eq, crowdingExposure_directPath_eq]
    change (1 - tStar) * g0 + tStar * g1 + tStar * (1 - tStar) * q -
        ((1 - t) * g0 + t * g1 + t * (1 - t) * q) =
      q * (t - tStar) ^ 2
    have hd_eq : g1 = g0 + d := by dsimp [d]; ring
    rw [hd_eq]
    dsimp [tStar]
    field_simp [hq.ne']
    ring
  have hmax : ∀ t : ℝ,
      crowdingExposure C (directPath A B t) ≤ crowdingExposure C (directPath A B tStar) := by
    intro t
    have hnn : 0 ≤ q * (t - tStar) ^ 2 := mul_nonneg hq.le (sq_nonneg _)
    linarith [hquad t]
  have hsSup :
      sSup ((fun t : ℝ ↦ crowdingExposure C (directPath A B t)) '' Set.Icc 0 1) =
        crowdingExposure C (directPath A B tStar) := by
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨crowdingExposure C (directPath A B tStar), tStar, htStar_mem, rfl⟩ ?_
      rintro _ ⟨t, _, rfl⟩
      exact hmax t
    · exact le_csSup (bddAbove_crowdingExposure_directPath_image C A B) ⟨tStar, htStar_mem, rfl⟩
  rw [excessChordCrowding_def, hsSup, crowdingExposure_directPath_eq]
  change (1 - tStar) * g0 + tStar * g1 + tStar * (1 - tStar) * q - max g0 g1 =
    (q - |d|) ^ 2 / (4 * q)
  rcases le_total g0 g1 with h01 | h10
  · have hd_nn : 0 ≤ d := sub_nonneg.mpr h01
    rw [max_eq_right h01, abs_of_nonneg hd_nn]
    have hd_eq : g1 = g0 + d := by dsimp [d]; ring
    rw [hd_eq]
    dsimp [tStar]
    field_simp [hq.ne']
    ring
  · have hd_np : d ≤ 0 := sub_nonpos.mpr h10
    rw [max_eq_left h10, abs_of_nonpos hd_np]
    have hd_eq : g1 = g0 + d := by dsimp [d]; ring
    rw [hd_eq]
    dsimp [tStar]
    field_simp [hq.ne']
    ring

/-- Boundary-peak regime: whenever
$\sum_{(i,j)\in\mathcal{C}} (A_i - B_i)(B_j - A_j) \le |E(B) - E(A)|$, the chord never
exceeds the larger endpoint exposure and `excessChordCrowding C A B = 0`. -/
theorem excessChordCrowding_eq_zero_of_le {n : ℕ} (C : Finset (Fin n × Fin n))
    {A B : EuclideanSpace ℝ (Fin n)}
    (h : ∑ p ∈ C, (A p.1 - B p.1) * (B p.2 - A p.2) ≤
      |crowdingExposure C B - crowdingExposure C A|) :
    excessChordCrowding C A B = 0 := by
  set g0 := crowdingExposure C A
  set g1 := crowdingExposure C B
  set d := g1 - g0
  set q := ∑ p ∈ C, (A p.1 - B p.1) * (B p.2 - A p.2)
  have hle : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      crowdingExposure C (directPath A B t) ≤ max g0 g1 := by
    intro t ht
    rw [crowdingExposure_directPath_eq]
    change (1 - t) * g0 + t * g1 + t * (1 - t) * q ≤ max g0 g1
    rcases le_or_gt q 0 with hq_np | hq_pos
    · have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
      have hterm : t * (1 - t) * q ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ht.1 h1t) hq_np
      have hlin : (1 - t) * g0 + t * g1 ≤ (1 - t) * max g0 g1 + t * max g0 g1 :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) h1t)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) ht.1)
      linarith
    · rcases le_total 0 d with hd_nn | hd_np
      · have hqd : q ≤ d := by rwa [abs_of_nonneg hd_nn] at h
        have hdiff : g1 - ((1 - t) * g0 + t * g1 + t * (1 - t) * q) =
            (1 - t) * (d - t * q) := by
          dsimp [d]
          ring
        have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
        have htq : t * q ≤ d := (mul_le_of_le_one_left hq_pos.le ht.2).trans hqd
        have hnn : 0 ≤ (1 - t) * (d - t * q) := mul_nonneg h1t (sub_nonneg.mpr htq)
        have hle1 : (1 - t) * g0 + t * g1 + t * (1 - t) * q ≤ g1 := by linarith
        exact hle1.trans (le_max_right g0 g1)
      · have hqnd : q ≤ -d := by rwa [abs_of_nonpos hd_np] at h
        have hdiff : g0 - ((1 - t) * g0 + t * g1 + t * (1 - t) * q) =
            t * (-d - (1 - t) * q) := by
          dsimp [d]
          ring
        have h1t : 1 - t ≤ 1 := by linarith [ht.1]
        have htq : (1 - t) * q ≤ -d := (mul_le_of_le_one_left hq_pos.le h1t).trans hqnd
        have hnn : 0 ≤ t * (-d - (1 - t) * q) := mul_nonneg ht.1 (sub_nonneg.mpr htq)
        have hle0 : (1 - t) * g0 + t * g1 + t * (1 - t) * q ≤ g0 := by linarith
        exact hle0.trans (le_max_left g0 g1)
  have hsSup_le :
      sSup ((fun t : ℝ ↦ crowdingExposure C (directPath A B t)) '' Set.Icc 0 1) ≤ max g0 g1 := by
    refine csSup_le ⟨g0, 0, ⟨le_rfl, zero_le_one⟩, by simp [g0]⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    exact hle t ht
  exact le_antisymm (by rw [excessChordCrowding_def]; linarith) (excessChordCrowding_nonneg C A B)

/-- Complete closed-form evaluation of `excessChordCrowding C A B` for any pair finset `C`. -/
theorem excessChordCrowding_eq {n : ℕ} (C : Finset (Fin n × Fin n))
    (A B : EuclideanSpace ℝ (Fin n)) :
    excessChordCrowding C A B =
      if |crowdingExposure C B - crowdingExposure C A| <
          ∑ p ∈ C, (A p.1 - B p.1) * (B p.2 - A p.2) then
        ((∑ p ∈ C, (A p.1 - B p.1) * (B p.2 - A p.2)) -
            |crowdingExposure C B - crowdingExposure C A|) ^ 2 /
          (4 * ∑ p ∈ C, (A p.1 - B p.1) * (B p.2 - A p.2))
      else 0 := by
  split_ifs with h
  · exact excessChordCrowding_eq_of_lt C h
  · exact excessChordCrowding_eq_zero_of_le C (not_lt.mp h)

/-- Characterization of strictly positive excess chord crowding:
`0 < excessChordCrowding C A B` if and only if
`|crowdingExposure C B - crowdingExposure C A| < ∑ p ∈ C, (A p.1 - B p.1) * (B p.2 - A p.2)`. -/
theorem excessChordCrowding_pos_iff {n : ℕ} (C : Finset (Fin n × Fin n))
    (A B : EuclideanSpace ℝ (Fin n)) :
    0 < excessChordCrowding C A B ↔
      |crowdingExposure C B - crowdingExposure C A| <
        ∑ p ∈ C, (A p.1 - B p.1) * (B p.2 - A p.2) := by
  rw [excessChordCrowding_eq]
  split_ifs with h
  · have hq : 0 < ∑ p ∈ C, (A p.1 - B p.1) * (B p.2 - A p.2) := (abs_nonneg _).trans_lt h
    have hnum : 0 < ((∑ p ∈ C, (A p.1 - B p.1) * (B p.2 - A p.2)) -
        |crowdingExposure C B - crowdingExposure C A|) ^ 2 := sq_pos_of_pos (sub_pos.mpr h)
    exact iff_of_true (div_pos hnum (by positivity)) h
  · exact iff_of_false (lt_irrefl 0) h

/-- Characterization of zero excess chord crowding. -/
theorem excessChordCrowding_eq_zero_iff {n : ℕ} (C : Finset (Fin n × Fin n))
    (A B : EuclideanSpace ℝ (Fin n)) :
    excessChordCrowding C A B = 0 ↔
      ∑ p ∈ C, (A p.1 - B p.1) * (B p.2 - A p.2) ≤
        |crowdingExposure C B - crowdingExposure C A| := by
  rw [← not_iff_not, not_le, ← excessChordCrowding_pos_iff]
  exact ⟨fun hne ↦ lt_of_le_of_ne (excessChordCrowding_nonneg C A B) (Ne.symm hne),
    fun hpos ↦ hpos.ne'⟩

/-- If some chord parameter $t \in [0, 1]$ strictly exceeds both endpoint exposures, then
`0 < excessChordCrowding C A B`. -/
theorem excessChordCrowding_pos_of_chord_gt_max {n : ℕ} (C : Finset (Fin n × Fin n))
    {A B : EuclideanSpace ℝ (Fin n)} {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hgt : max (crowdingExposure C A) (crowdingExposure C B) <
      crowdingExposure C (directPath A B t)) :
    0 < excessChordCrowding C A B := by
  have hle := crowdingExposure_directPath_le_max_add_excessChordCrowding C A B ht
  linarith

/-- Explicit closed-form evaluation of `excessChordCrowding` for a single pair `C = {(i, j)}`. -/
theorem excessChordCrowding_singleton_eq {n : ℕ} (i j : Fin n)
    (A B : EuclideanSpace ℝ (Fin n)) :
    excessChordCrowding ({(i, j)} : Finset (Fin n × Fin n)) A B =
      if |coholdingPair i j B - coholdingPair i j A| < (A i - B i) * (B j - A j) then
        ((A i - B i) * (B j - A j) - |coholdingPair i j B - coholdingPair i j A|) ^ 2 /
          (4 * ((A i - B i) * (B j - A j)))
      else 0 := by
  simpa only [crowdingExposure_singleton, Finset.sum_singleton] using
    excessChordCrowding_eq ({(i, j)} : Finset (Fin n × Fin n)) A B

/-- Positivity criterion for single-pair excess chord crowding: whenever
`0 < (A i - B i) * (B j - A j)` and the quadratic peak vertex
$t^\star = \frac{1}{2} + \frac{B_i B_j - A_i A_j}{2 (A_i - B_i)(B_j - A_j)}$ lies in $(0, 1)$,
`0 < excessChordCrowding {(i, j)} A B`. -/
theorem excessChordCrowding_singleton_pos_of_vertex {n : ℕ} (i j : Fin n)
    {A B : EuclideanSpace ℝ (Fin n)}
    (hq : 0 < (A i - B i) * (B j - A j))
    (hvertex : 1 / 2 + (coholdingPair i j B - coholdingPair i j A) /
        (2 * ((A i - B i) * (B j - A j))) ∈ Set.Ioo (0 : ℝ) 1) :
    0 < excessChordCrowding ({(i, j)} : Finset (Fin n × Fin n)) A B := by
  set q := (A i - B i) * (B j - A j)
  set d := coholdingPair i j B - coholdingPair i j A
  have h1 : 0 < 1 / 2 + d / (2 * q) := hvertex.1
  have h2 : 1 / 2 + d / (2 * q) < 1 := hvertex.2
  have hlt1 : -q < d := by
    have hmul : 0 < (1 / 2 + d / (2 * q)) * (2 * q) := mul_pos h1 (by positivity)
    have heq : (1 / 2 + d / (2 * q)) * (2 * q) = q + d := by field_simp [hq.ne']
    linarith
  have hlt2 : d < q := by
    have hmul : (1 / 2 + d / (2 * q)) * (2 * q) < 1 * (2 * q) :=
      mul_lt_mul_of_pos_right h2 (by positivity)
    have heq : (1 / 2 + d / (2 * q)) * (2 * q) = q + d := by field_simp [hq.ne']
    linarith
  rw [excessChordCrowding_pos_iff, crowdingExposure_singleton, crowdingExposure_singleton,
    Finset.sum_singleton]
  exact abs_lt.mpr ⟨hlt1, hlt2⟩

/-- Symmetric/midpoint form of single-pair positive excess chord crowding: whenever
`|coholdingPair i j B - coholdingPair i j A| < (A i - B i) * (B j - A j)`,
`0 < excessChordCrowding {(i, j)} A B`. -/
theorem excessChordCrowding_singleton_pos {n : ℕ} (i j : Fin n)
    {A B : EuclideanSpace ℝ (Fin n)}
    (h : |coholdingPair i j B - coholdingPair i j A| < (A i - B i) * (B j - A j)) :
    0 < excessChordCrowding ({(i, j)} : Finset (Fin n × Fin n)) A B := by
  rw [excessChordCrowding_pos_iff]
  simpa [crowdingExposure_singleton, Finset.sum_singleton] using h

private lemma directPath_combo {n : ℕ} (A B : EuclideanSpace ℝ (Fin n))
    (t₁ t₂ a b : ℝ) (hab : a + b = 1) :
    directPath A B (a * t₁ + b * t₂) = directPath (directPath A B t₁) (directPath A B t₂) b := by
  have ha : a = 1 - b := by linarith
  subst ha
  ext i
  simp only [directPath_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

private lemma crowdingExposure_directPath_combo {n : ℕ} (C : Finset (Fin n × Fin n))
    (A B : EuclideanSpace ℝ (Fin n)) (t₁ t₂ a b : ℝ) (hab : a + b = 1) :
    crowdingExposure C (directPath A B (a * t₁ + b * t₂)) =
      a * crowdingExposure C (directPath A B t₁) +
        b * crowdingExposure C (directPath A B t₂) +
        b * a * (t₂ - t₁) ^ 2 * ∑ p ∈ C, (A p.1 - B p.1) * (B p.2 - A p.2) := by
  have ha : a = 1 - b := by linarith
  subst ha
  rw [directPath_combo A B t₁ t₂ (1 - b) b hab, crowdingExposure_directPath_eq]
  have hsum_eq :
      ∑ p ∈ C, (directPath A B t₁ p.1 - directPath A B t₂ p.1) *
          (directPath A B t₂ p.2 - directPath A B t₁ p.2) =
        (t₂ - t₁) ^ 2 * ∑ p ∈ C, (A p.1 - B p.1) * (B p.2 - A p.2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [directPath_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [hsum_eq]
  ring

/-- When all crowded asset pairs move monotonically in the same direction along $A \to B$
(i.e. $(A_i - B_i)(A_j - B_j) \ge 0$ for all $(i, j) \in \mathcal{C}$), the crowding exposure
along the direct chord is convex on $\mathbb{R}$. -/
theorem convexOn_crowdingExposure_directPath_of_monotone_coords {n : ℕ}
    (C : Finset (Fin n × Fin n)) {A B : EuclideanSpace ℝ (Fin n)}
    (hmono : ∀ p ∈ C, 0 ≤ (A p.1 - B p.1) * (A p.2 - B p.2)) :
    ConvexOn ℝ Set.univ (fun t : ℝ ↦ crowdingExposure C (directPath A B t)) := by
  refine ⟨convex_univ, fun t₁ _ t₂ _ a b ha hb hab ↦ ?_⟩
  dsimp only
  simp only [smul_eq_mul]
  rw [crowdingExposure_directPath_combo C A B t₁ t₂ a b hab]
  have hq_nonpos : ∑ p ∈ C, (A p.1 - B p.1) * (B p.2 - A p.2) ≤ 0 := by
    have hterm : ∀ p ∈ C, (A p.1 - B p.1) * (B p.2 - A p.2) ≤ 0 := fun p hp ↦ by
      have hmul := hmono p hp
      nlinarith
    exact Finset.sum_nonpos hterm
  have hcorr : b * a * (t₂ - t₁) ^ 2 * ∑ p ∈ C, (A p.1 - B p.1) * (B p.2 - A p.2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (mul_nonneg hb ha) (sq_nonneg _)) hq_nonpos
  linarith

/-- When all crowded asset pairs move monotonically in the same direction along $A \to B$
(i.e. $(A_i - B_i)(A_j - B_j) \ge 0$ for all $(i, j) \in \mathcal{C}$), excess chord crowding
vanishes: `excessChordCrowding C A B = 0`. -/
theorem excessChordCrowding_eq_zero_of_monotone_coords {n : ℕ}
    (C : Finset (Fin n × Fin n)) {A B : EuclideanSpace ℝ (Fin n)}
    (hmono : ∀ p ∈ C, 0 ≤ (A p.1 - B p.1) * (A p.2 - B p.2)) :
    excessChordCrowding C A B = 0 := by
  refine excessChordCrowding_eq_zero_of_le C ?_
  have hq_nonpos : ∑ p ∈ C, (A p.1 - B p.1) * (B p.2 - A p.2) ≤ 0 :=
    Finset.sum_nonpos fun p hp ↦ by nlinarith [hmono p hp]
  exact hq_nonpos.trans (abs_nonneg _)

/-- Conversely, whenever the aggregate opposing cross-variation
$\sum_{(i, j) \in \mathcal{C}} (A_i - B_i)(B_j - A_j)$ is strictly positive, the crowding
exposure along the direct chord is strictly concave on $\mathbb{R}$. -/
theorem strictConcaveOn_crowdingExposure_directPath {n : ℕ}
    (C : Finset (Fin n × Fin n)) {A B : EuclideanSpace ℝ (Fin n)}
    (hpos : 0 < ∑ p ∈ C, (A p.1 - B p.1) * (B p.2 - A p.2)) :
    StrictConcaveOn ℝ Set.univ (fun t : ℝ ↦ crowdingExposure C (directPath A B t)) := by
  refine ⟨convex_univ, fun t₁ _ t₂ _ ht a b ha hb hab ↦ ?_⟩
  dsimp only
  simp only [smul_eq_mul]
  rw [crowdingExposure_directPath_combo C A B t₁ t₂ a b hab]
  have hsq_pos : 0 < (t₂ - t₁) ^ 2 := sq_pos_iff.mpr (sub_ne_zero.mpr ht.symm)
  have hcorr : 0 < b * a * (t₂ - t₁) ^ 2 * ∑ p ∈ C, (A p.1 - B p.1) * (B p.2 - A p.2) :=
    mul_pos (mul_pos (mul_pos hb ha) hsq_pos) hpos
  linarith

/-- If the simplex centroid lies on the closed direct chord between two unit-budget portfolios
$A$ and $B$, then `directPath A B` attains the global minimum Herfindahl concentration $1/n$ on
$[0, 1]$, and $\inf_{t \in [0, 1]} \mathcal{H}(p_0(t)) = 1/n$. -/
theorem sInf_herfindahl_directPath_eq_inv_of_centroid_mem {n : ℕ} [NeZero n]
    {A B : EuclideanSpace ℝ (Fin n)}
    (hA : ∑ i : Fin n, A i = 1) (hB : ∑ i : Fin n, B i = 1)
    (hseg : ∃ t ∈ Set.Icc (0 : ℝ) 1, directPath A B t = centroid n) :
    sInf ((herfindahl ∘ directPath A B) '' Set.Icc (0 : ℝ) 1) = (n : ℝ)⁻¹ ∧
      ∃ t ∈ Set.Icc (0 : ℝ) 1, herfindahl (directPath A B t) = (n : ℝ)⁻¹ := by
  obtain ⟨t₀, ht₀, hct⟩ := hseg
  have hatt : herfindahl (directPath A B t₀) = (n : ℝ)⁻¹ := by
    rw [hct, herfindahl_centroid]
  have hne : ((herfindahl ∘ directPath A B) '' Set.Icc (0 : ℝ) 1).Nonempty :=
    ⟨(n : ℝ)⁻¹, t₀, ht₀, hatt⟩
  have hlb : ∀ y ∈ (herfindahl ∘ directPath A B) '' Set.Icc (0 : ℝ) 1, (n : ℝ)⁻¹ ≤ y := by
    rintro y ⟨t, _, rfl⟩
    exact herfindahl_ge_inv_of_sum_eq_one (sum_directPath_eq_one hA hB t)
  have hsInf : sInf ((herfindahl ∘ directPath A B) '' Set.Icc (0 : ℝ) 1) = (n : ℝ)⁻¹ :=
    le_antisymm (csInf_le ⟨(n : ℝ)⁻¹, hlb⟩ ⟨t₀, ht₀, hatt⟩) (le_csInf hne hlb)
  exact ⟨hsInf, t₀, ht₀, hatt⟩

/-- Exact Herfindahl profile along the centroid ray `directPath A (centroid n) t`:
$\mathcal{H}(p_0(t)) = \frac{1}{n} + (1 - t)^2 \left(\mathcal{H}(A) - \frac{1}{n}\right)$. -/
theorem herfindahl_directPath_centroid_eq {n : ℕ} [NeZero n]
    {A : EuclideanSpace ℝ (Fin n)} (hA : ∑ i : Fin n, A i = 1) (t : ℝ) :
    herfindahl (directPath A (centroid n) t) =
      (n : ℝ)⁻¹ + (1 - t) ^ 2 * (herfindahl A - (n : ℝ)⁻¹) := by
  have hsum : ∑ i : Fin n, directPath A (centroid n) t i = 1 :=
    sum_directPath_eq_one hA (sum_centroid_eq_one n) t
  rw [herfindahl_eq_inv_add_norm_sub_centroid hsum]
  have hdiff : directPath A (centroid n) t - centroid n = (1 - t) • (A - centroid n) := by
    ext i
    simp only [directPath_def, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hA_eq := herfindahl_eq_inv_add_norm_sub_centroid hA
  rw [hdiff, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hA_eq]
  ring

/-- Concentration decreases monotonically along the direct chord from any unit-budget portfolio $A$
toward the simplex centroid (`AntitoneOn` on $[0, 1]$). -/
theorem antitoneOn_herfindahl_directPath_centroid {n : ℕ} [NeZero n]
    {A : EuclideanSpace ℝ (Fin n)} (hA : ∑ i : Fin n, A i = 1) :
    AntitoneOn (fun t : ℝ ↦ herfindahl (directPath A (centroid n) t)) (Set.Icc (0 : ℝ) 1) := by
  intro t₁ ht₁ t₂ ht₂ ht
  dsimp only
  rw [herfindahl_directPath_centroid_eq hA t₁, herfindahl_directPath_centroid_eq hA t₂]
  have hdiff_nn : 0 ≤ herfindahl A - (n : ℝ)⁻¹ :=
    sub_nonneg.mpr (herfindahl_ge_inv_of_sum_eq_one hA)
  have h1t₂ : 0 ≤ 1 - t₂ := sub_nonneg.mpr ht₂.2
  have h1t_le : 1 - t₂ ≤ 1 - t₁ := by linarith
  have hsq_le : (1 - t₂) ^ 2 ≤ (1 - t₁) ^ 2 := by nlinarith
  exact add_le_add_right (mul_le_mul_of_nonneg_right hsq_le hdiff_nn) _

/-- Concentration strictly decreases along the direct chord from any non-centroid unit-budget
portfolio $A \neq \mathrm{centroid}(n)$ toward the simplex centroid (`StrictAntiOn` on
$[0, 1]$). -/
theorem strictAntiOn_herfindahl_directPath_centroid {n : ℕ} [NeZero n]
    {A : EuclideanSpace ℝ (Fin n)} (hA : ∑ i : Fin n, A i = 1) (hAne : A ≠ centroid n) :
    StrictAntiOn (fun t : ℝ ↦ herfindahl (directPath A (centroid n) t)) (Set.Icc (0 : ℝ) 1) := by
  intro t₁ ht₁ t₂ ht₂ ht
  dsimp only
  rw [herfindahl_directPath_centroid_eq hA t₁, herfindahl_directPath_centroid_eq hA t₂]
  have hdiff_pos : 0 < herfindahl A - (n : ℝ)⁻¹ := by
    have hge := herfindahl_ge_inv_of_sum_eq_one hA
    have hne : herfindahl A ≠ (n : ℝ)⁻¹ :=
      fun heq ↦ hAne ((herfindahl_eq_inv_iff_eq_centroid hA).mp heq)
    exact sub_pos.mpr (lt_of_le_of_ne hge hne.symm)
  have h1t₂ : 0 ≤ 1 - t₂ := sub_nonneg.mpr ht₂.2
  have h1t_lt : 1 - t₂ < 1 - t₁ := by linarith
  have hsq_lt : (1 - t₂) ^ 2 < (1 - t₁) ^ 2 := by nlinarith
  exact add_lt_add_right (mul_lt_mul_of_pos_right hsq_lt hdiff_pos) _

/-- For a transition directed to `centroid n`, if every crowded pair $(i, j) \in \mathcal{C}$ has
both weights on the same side of $1/n$ (i.e. $(A_i - 1/n)(A_j - 1/n) \ge 0$), then excess chord
crowding vanishes. -/
theorem excessChordCrowding_centroid_eq_zero_of_same_side {n : ℕ}
    (C : Finset (Fin n × Fin n)) {A : EuclideanSpace ℝ (Fin n)}
    (hsame : ∀ p ∈ C, 0 ≤ (A p.1 - (n : ℝ)⁻¹) * (A p.2 - (n : ℝ)⁻¹)) :
    excessChordCrowding C A (centroid n) = 0 := by
  refine excessChordCrowding_eq_zero_of_monotone_coords C fun p hp ↦ ?_
  simpa only [centroid_apply] using hsame p hp

/-- In particular, when a portfolio $A$ is equally weighted across every crowded pair
$(i, j) \in \mathcal{C}$ ($A_i = A_j$), moving directly to the centroid has zero excess chord
crowding. -/
theorem excessChordCrowding_centroid_eq_zero_of_eq_coords {n : ℕ}
    (C : Finset (Fin n × Fin n)) {A : EuclideanSpace ℝ (Fin n)}
    (heq : ∀ p ∈ C, A p.1 = A p.2) :
    excessChordCrowding C A (centroid n) = 0 := by
  refine excessChordCrowding_centroid_eq_zero_of_same_side C fun p hp ↦ ?_
  rw [heq p hp, ← sq]
  exact sq_nonneg _

end ExcessCrowdingAndCentroid

end Papers.arxiv_2609_22459

end
end
