module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhidan Li, Kuan Yang, "Rapid Mixing for
   Sampling Colorings of Random Graphs up to Tree Uniqueness Threshold", arXiv:2610.25391,
   https://arxiv.org/abs/2610.25391v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.NumberTheory.Harmonic.Defs

/-!
# Graph Balls, Spheres, Closed Neighborhoods, and Harmonic Numbers

Finite graph metric finsets (`closedBall`, `sphere`, `closedBallSet`, `closedNeighborFinset`),
degree-growth cardinality upper bounds, and real-valued harmonic numbers `harmonicReal` for
`arXiv:2610.25391v2` (`section/notation.tex`).

All declarations reside in `namespace Papers.arxiv_2610_25391`.

## Main declarations

- `Papers.arxiv_2610_25391.closedBall`, `Papers.arxiv_2610_25391.sphere`,
  `Papers.arxiv_2610_25391.closedBallSet`, `Papers.arxiv_2610_25391.closedNeighborFinset`,
  `Papers.arxiv_2610_25391.card_sphere_le_pow`,
  `Papers.arxiv_2610_25391.card_closedBall_le_sum_pow`.
- `Papers.arxiv_2610_25391.harmonicReal`, `Papers.arxiv_2610_25391.harmonicReal_mono`,
  `Papers.arxiv_2610_25391.harmonicReal_le_one_add_log`.

## Source correspondence

`section/notation.tex`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_25391

open SimpleGraph

/-! ### Graph Balls, Spheres, and Neighborhoods -/

section MetricFinsets

variable {V : Type*}

/-- The closed ball of radius `r` centered at `v` in `G`, guarded by `G.Reachable v u` to avoid
the Mathlib convention `G.dist v u = 0` on unreachable pairs. -/
noncomputable def closedBall [Fintype V] (G : SimpleGraph V) (v : V) (r : ℕ) : Finset V :=
  @Finset.filter V (fun u ↦ G.Reachable v u ∧ G.dist v u ≤ r) (Classical.decPred _) Finset.univ

lemma closedBall_def [Fintype V] (G : SimpleGraph V) (v : V) (r : ℕ) :
    closedBall G v r =
      @Finset.filter V (fun u ↦ G.Reachable v u ∧ G.dist v u ≤ r)
        (Classical.decPred _) Finset.univ := rfl

/-- The sphere of radius `r` centered at `v` in `G`, guarded by `G.Reachable v u`. -/
noncomputable def sphere [Fintype V] (G : SimpleGraph V) (v : V) (r : ℕ) : Finset V :=
  @Finset.filter V (fun u ↦ G.Reachable v u ∧ G.dist v u = r) (Classical.decPred _) Finset.univ

lemma sphere_def [Fintype V] (G : SimpleGraph V) (v : V) (r : ℕ) :
    sphere G v r =
      @Finset.filter V (fun u ↦ G.Reachable v u ∧ G.dist v u = r)
        (Classical.decPred _) Finset.univ := rfl

/-- The `r`-radius closed ball around a vertex subset `S`. -/
noncomputable def closedBallSet [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) (r : ℕ) : Finset V :=
  S.biUnion (fun v ↦ closedBall G v r)

lemma closedBallSet_def [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) (r : ℕ) :
    closedBallSet G S r = S.biUnion (fun v ↦ closedBall G v r) := rfl

/-- The closed neighborhood `N_G[S] = S ∪ N_G(S)` of a vertex subset `S`. -/
def closedNeighborFinset [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Finset V :=
  S ∪ S.biUnion (fun v ↦ G.neighborFinset v)

lemma closedNeighborFinset_def [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    closedNeighborFinset G S = S ∪ S.biUnion (fun v ↦ G.neighborFinset v) := rfl

@[simp]
theorem mem_closedBall [Fintype V] {G : SimpleGraph V} {v u : V} {r : ℕ} :
    u ∈ closedBall G v r ↔ G.Reachable v u ∧ G.dist v u ≤ r := by simp [closedBall]

@[simp]
theorem mem_sphere [Fintype V] {G : SimpleGraph V} {v u : V} {r : ℕ} :
    u ∈ sphere G v r ↔ G.Reachable v u ∧ G.dist v u = r := by simp [sphere]

@[simp]
theorem mem_closedBallSet [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {S : Finset V} {r : ℕ} {u : V} :
    u ∈ closedBallSet G S r ↔ ∃ v ∈ S, u ∈ closedBall G v r := by simp [closedBallSet]

@[simp]
theorem mem_closedNeighborFinset [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Finset V} {u : V} :
    u ∈ closedNeighborFinset G S ↔ u ∈ S ∨ ∃ v ∈ S, G.Adj v u := by
  simp [closedNeighborFinset]

/-- Every vertex belongs to its own closed ball of any radius. -/
theorem mem_closedBall_self [Fintype V] (G : SimpleGraph V) (v : V) (r : ℕ) :
    v ∈ closedBall G v r := by simp

/-- Closed-ball membership is symmetric in the center and target vertex. -/
theorem mem_closedBall_comm [Fintype V] {G : SimpleGraph V} {u v : V} {r : ℕ} :
    u ∈ closedBall G v r ↔ v ∈ closedBall G u r := by
  simp only [mem_closedBall, dist_comm]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2⟩⟩

/-- Sphere membership is symmetric in the center and target vertex. -/
theorem mem_sphere_comm [Fintype V] {G : SimpleGraph V} {u v : V} {r : ℕ} :
    u ∈ sphere G v r ↔ v ∈ sphere G u r := by
  simp only [mem_sphere, dist_comm]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2⟩⟩

/-- Closed balls are monotone with respect to the radius. -/
theorem closedBall_mono [Fintype V] (G : SimpleGraph V) (v : V) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    closedBall G v r₁ ⊆ closedBall G v r₂ := fun _ hu ↦
  mem_closedBall.mpr ⟨(mem_closedBall.mp hu).1, (mem_closedBall.mp hu).2.trans h⟩

/-- The sphere of radius `r` is contained in the closed ball of radius `r`. -/
theorem sphere_subset_closedBall [Fintype V] (G : SimpleGraph V) (v : V) (r : ℕ) :
    sphere G v r ⊆ closedBall G v r := fun _ hu ↦
  mem_closedBall.mpr ⟨(mem_sphere.mp hu).1, (mem_sphere.mp hu).2.le⟩

@[simp]
theorem closedBall_zero [Fintype V] (G : SimpleGraph V) (v : V) : closedBall G v 0 = {v} := by
  ext u; simp only [mem_closedBall, Nat.le_zero, Finset.mem_singleton]
  exact ⟨fun ⟨hr, hd⟩ ↦ (hr.dist_eq_zero_iff.mp hd).symm, fun h ↦ by subst h; simp⟩

@[simp]
theorem sphere_zero [Fintype V] (G : SimpleGraph V) (v : V) : sphere G v 0 = {v} := by
  ext u; simp only [mem_sphere, Finset.mem_singleton]
  exact ⟨fun ⟨hr, hd⟩ ↦ (hr.dist_eq_zero_iff.mp hd).symm, fun h ↦ by subst h; simp⟩

/-- The unit sphere around `v` is the neighbor finset of `v`. -/
theorem sphere_one [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    sphere G v 1 = G.neighborFinset v := by
  ext u; simp only [mem_sphere, dist_eq_one_iff_adj, mem_neighborFinset]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.reachable, h⟩⟩

/-- The closed unit ball around `v` consists of `v` and its neighbors. -/
theorem closedBall_one [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) : closedBall G v 1 = insert v (G.neighborFinset v) := by
  ext u; simp only [mem_closedBall, Finset.mem_insert, mem_neighborFinset]
  refine ⟨fun ⟨hr, hd⟩ ↦ ?_, fun h ↦ h.elim (fun h ↦ by subst h; simp)
    (fun ha ↦ ⟨ha.reachable, (dist_eq_one_iff_adj.mpr ha).le⟩)⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd with h0 | h1
  · exact Or.inl (hr.dist_eq_zero_iff.mp h0).symm
  · exact Or.inr (dist_eq_one_iff_adj.mp h1)

/-- Spheres of distinct radii centered at the same vertex are disjoint. -/
theorem sphere_disjoint_of_ne [Fintype V] (G : SimpleGraph V) (v : V) {r₁ r₂ : ℕ} (h : r₁ ≠ r₂) :
    Disjoint (sphere G v r₁) (sphere G v r₂) :=
  Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ h ((mem_sphere.mp h₁).2.symm.trans (mem_sphere.mp h₂).2)

/-- The closed ball of radius `r` is the union of spheres of radii `0, ..., r`. -/
theorem closedBall_eq_biUnion_sphere [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (v : V) (r : ℕ) :
    closedBall G v r = (Finset.range (r + 1)).biUnion (fun j ↦ sphere G v j) := by
  ext u; simp only [mem_closedBall, Finset.mem_biUnion, Finset.mem_range, mem_sphere]
  exact ⟨fun ⟨hr, hd⟩ ↦ ⟨G.dist v u, Nat.lt_succ_of_le hd, hr, rfl⟩,
    fun ⟨_, hj, hr, rfl⟩ ↦ ⟨hr, Nat.lt_succ_iff.mp hj⟩⟩

/-- Every vertex at distance `r + 1` from `v` is adjacent to a vertex at distance `r` from `v`. -/
theorem sphere_succ_subset_biUnion_neighborFinset [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (r : ℕ) :
    sphere G v (r + 1) ⊆ (sphere G v r).biUnion (fun w ↦ G.neighborFinset w) := by
  intro u hu
  obtain ⟨hreach, hdist⟩ := mem_sphere.mp hu
  obtain ⟨p, hp⟩ := hreach.symm.exists_walk_length_eq_dist
  rw [dist_comm, hdist] at hp
  cases p with
  | nil => simp at hp
  | @cons _ w _ hadj q =>
    simp only [Walk.length_cons, Nat.add_right_cancel_iff] at hp
    refine Finset.mem_biUnion.mpr ⟨w, mem_sphere.mpr ⟨q.reverse.reachable, le_antisymm
      ((dist_le q.reverse).trans (by rw [Walk.length_reverse, hp])) ?_⟩,
      (G.mem_neighborFinset w u).mpr hadj.symm⟩
    have htri := hadj.symm.reachable.dist_triangle_right v
    rw [hdist, dist_eq_one_iff_adj.mpr hadj.symm] at htri; omega

/-- In a graph of maximum degree at most `D`, the sphere of radius `r` has size at most `D ^ r`. -/
theorem card_sphere_le_pow [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D : ℕ} (hD : ∀ x : V, G.degree x ≤ D) (v : V) (r : ℕ) :
    (sphere G v r).card ≤ D ^ r := by
  classical
  induction r with
  | zero => simp
  | succ r ih =>
    calc (sphere G v (r + 1)).card
        ≤ ((sphere G v r).biUnion (fun w ↦ G.neighborFinset w)).card :=
          Finset.card_le_card (sphere_succ_subset_biUnion_neighborFinset G v r)
      _ ≤ ∑ w ∈ sphere G v r, (G.neighborFinset w).card := Finset.card_biUnion_le
      _ ≤ ∑ _w ∈ sphere G v r, D := Finset.sum_le_sum fun w _ ↦ hD w
      _ = (sphere G v r).card * D := by simp
      _ ≤ D ^ (r + 1) := by rw [pow_succ]; exact Nat.mul_le_mul_right D ih

/-- In a graph of maximum degree at most `D`, the closed ball of radius `r` has size at most
`∑ j ∈ range (r + 1), D ^ j`. -/
theorem card_closedBall_le_sum_pow [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D : ℕ} (hD : ∀ x : V, G.degree x ≤ D) (v : V) (r : ℕ) :
    (closedBall G v r).card ≤ ∑ j ∈ Finset.range (r + 1), D ^ j := by
  classical
  rw [closedBall_eq_biUnion_sphere G v r]
  exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j _ ↦ card_sphere_le_pow hD v j)

/-- Every vertex set `S` is contained in its `r`-radius closed ball `closedBallSet G S r`. -/
theorem subset_closedBallSet [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (S : Finset V) (r : ℕ) : S ⊆ closedBallSet G S r :=
  fun v hv ↦ mem_closedBallSet.mpr ⟨v, hv, mem_closedBall_self G v r⟩

/-- Set-centered closed balls are monotone in both the center set and the radius. -/
theorem closedBallSet_mono [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {S₁ S₂ : Finset V} (hS : S₁ ⊆ S₂) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    closedBallSet G S₁ r₁ ⊆ closedBallSet G S₂ r₂ := fun _ hu ↦
  let ⟨v, hv, huv⟩ := mem_closedBallSet.mp hu
  mem_closedBallSet.mpr ⟨v, hS hv, closedBall_mono G v hr huv⟩

/-- Every vertex set `S` is contained in its closed neighborhood `closedNeighborFinset G S`. -/
theorem subset_closedNeighborFinset [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) : S ⊆ closedNeighborFinset G S :=
  Finset.subset_union_left

/-- The closed neighborhood of `S` coincides with its radius-`1` closed ball. -/
theorem closedNeighborFinset_eq_closedBallSet_one [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    closedNeighborFinset G S = closedBallSet G S 1 := by
  ext u
  simp only [mem_closedNeighborFinset, mem_closedBallSet, closedBall_one, Finset.mem_insert,
    mem_neighborFinset]
  exact ⟨fun h ↦ h.elim (fun hu ↦ ⟨u, hu, Or.inl rfl⟩) (fun ⟨v, hv, ha⟩ ↦ ⟨v, hv, Or.inr ha⟩),
    fun ⟨v, hv, h⟩ ↦ h.elim (fun heq ↦ Or.inl (heq ▸ hv)) (fun ha ↦ Or.inr ⟨v, hv, ha⟩)⟩

end MetricFinsets

/-! ### Harmonic Numbers as Real Numbers -/

section HarmonicNumbers

/-- The `n`-th harmonic number `H_n = ∑_{j=1}^n 1/j` viewed as a real number, bridging to
Mathlib's rational `harmonic`. -/
def harmonicReal (n : ℕ) : ℝ := (_root_.harmonic n : ℝ)

lemma harmonicReal_def (n : ℕ) : harmonicReal n = (_root_.harmonic n : ℝ) := rfl

@[simp]
theorem harmonicReal_zero : harmonicReal 0 = 0 := by simp [harmonicReal]

@[simp]
theorem harmonicReal_succ (n : ℕ) :
    harmonicReal (n + 1) = harmonicReal n + ((n : ℝ) + 1)⁻¹ := by
  simp [harmonicReal, _root_.harmonic_succ]

/-- Representation of `harmonicReal n` as a sum over `Finset.Icc 1 n`. -/
theorem harmonicReal_eq_sum_Icc (n : ℕ) :
    harmonicReal n = ∑ j ∈ Finset.Icc 1 n, (j : ℝ)⁻¹ := by
  rw [harmonicReal, _root_.harmonic_eq_sum_Icc]; simp

/-- Harmonic numbers are nonnegative. -/
theorem harmonicReal_nonneg (n : ℕ) : 0 ≤ harmonicReal n := by
  rw [harmonicReal_eq_sum_Icc]
  exact Finset.sum_nonneg fun j _ ↦ inv_nonneg.mpr (Nat.cast_nonneg j)

/-- The real harmonic numbers `n ↦ H_n` are monotone nondecreasing. -/
theorem harmonicReal_mono : Monotone harmonicReal :=
  monotone_nat_of_le_succ fun n ↦ by
    rw [harmonicReal_succ]
    linarith [inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]

/-- Upper bound `H_n ≤ 1 + log n` on the `n`-th harmonic number. -/
theorem harmonicReal_le_one_add_log (n : ℕ) : harmonicReal n ≤ 1 + Real.log n :=
  _root_.harmonic_le_one_add_log n

/-- Lower bound `log (n + 1) ≤ H_n` on the `n`-th harmonic number. -/
theorem log_add_one_le_harmonicReal (n : ℕ) : Real.log ((n + 1 : ℕ) : ℝ) ≤ harmonicReal n :=
  _root_.log_add_one_le_harmonic n

end HarmonicNumbers

end Papers.arxiv_2610_25391
