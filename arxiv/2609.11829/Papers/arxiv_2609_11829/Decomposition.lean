module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Romain Puech, Joseph Ye, Danique de Moor,
   Ana Trišović, and Dimitris Bertsimas, "WFDroneBench: A Benchmark for Sensor Placement and
   Drone Routing for Wildfire Detection", arXiv:2609.11829 (v3),
   https://arxiv.org/abs/2609.11829v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Grid.IntLattice
public import Mathlib.Analysis.Normed.Lp.PiLp

import Mathlib.Tactic.Positivity

/-!
# Greedy Operational-Zone Decomposition of Charging Stations

This module formalizes the greedy spatial decomposition of charging-station locations in
$\mathbb{Z}^2$ into operational zones for multi-drone wildfire surveillance (`arXiv:2609.11829v3`,
Appendix C). Given an ordered list of charging-station grid coordinates in `Fin 2 → ℤ` and a
Euclidean clustering radius $\lambda \in \mathbb{R}$, the algorithm repeatedly selects the next
remaining station $i$ as a zone anchor, forms the operational zone consisting of $i$ together with
all remaining stations within Euclidean distance $\lambda$ of $i$, removes those assigned stations,
and continues until all stations are partitioned.

We establish the metric properties of the planar integer-coordinate Euclidean distance
`Papers.arxiv_2609_11829.euclDistZ2` (including its comparison with the $\ell_\infty$ grid metric
`Combinatorics.Grid.intLInfDist`), prove the exact set-partition, anchor-ball, and strict
$\lambda$-packing properties of the greedy decomposition, prove the sharp repaired intra-zone
reachability guarantees (diameter at most $2\lambda$ with two-hop mutual reachability via the zone
anchor, direct single-hop reachability when $2\lambda \le B_{\mathrm{range}}$, and direct
single-hop reachability $\le \lambda$ whenever $|\mathcal{C}| \le 2$), and construct concrete
grid-coordinate witnesses illustrating the statement discrepancies in Appendix C.

## Main declarations

- `Papers.arxiv_2609_11829.euclDistZ2`, `Papers.arxiv_2609_11829.euclDistZ2_eq_sqrt`,
  `Papers.arxiv_2609_11829.euclDistZ2_sq`, `Papers.arxiv_2609_11829.intLInfDist_le_euclDistZ2`:
  Euclidean distance on `Fin 2 → ℤ` via `PiLp 2`, closed-form square-root and squared-distance
  identities, and lower bound by `Combinatorics.Grid.intLInfDist`.
- `Papers.arxiv_2609_11829.operationalZoneAnchors`, `Papers.arxiv_2609_11829.operationalZones`:
  well-founded greedy anchored decomposition of charging stations and the induced list of
  operational zones.
- `Papers.arxiv_2609_11829.length_operationalZones_le`,
  `Papers.arxiv_2609_11829.operationalZones_eq_nil_iff`,
  `Papers.arxiv_2609_11829.nonempty_of_mem_operationalZones`,
  `Papers.arxiv_2609_11829.subset_toFinset_of_mem_operationalZones`,
  `Papers.arxiv_2609_11829.pairwise_disjoint_operationalZones`,
  `Papers.arxiv_2609_11829.pairwise_disjoint_operationalZones_of_nodup`,
  `Papers.arxiv_2609_11829.biUnion_operationalZones_eq`: cardinality bound, nonemptiness, subset
  bound, pairwise disjointness, and exact union coverage of the input station set.
- `Papers.arxiv_2609_11829.iInter_operationalZones_eq_empty_of_two_le`,
  `Papers.arxiv_2609_11829.exists_mem_all_operationalZones_of_length_eq_one`: global intersection
  over output zones is empty when $m \ge 2$ and nonempty when $m = 1$.
- `Papers.arxiv_2609_11829.anchor_mem_and_ball_of_mem_operationalZoneAnchors`,
  `Papers.arxiv_2609_11829.pairwise_anchor_dist_gt`: each zone lies inside the closed
  $\lambda$-ball around its anchor, while distinct anchors form a strict $\lambda$-packing
  ($d(a_1, a_2) > \lambda$).
- `Papers.arxiv_2609_11829.euclDistZ2_le_two_mul_of_mem_operationalZones`,
  `Papers.arxiv_2609_11829.euclDistZ2_le_range_of_two_mul_le`,
  `Papers.arxiv_2609_11829.euclDistZ2_le_of_card_le_two`: sharp intra-zone diameter $\le 2\lambda$
  with two-hop anchor reachability, single-hop reachability under $2\lambda \le B_{\mathrm{range}}$,
  and exact single-hop reachability $\le \lambda$ when $|\mathcal{C}| \le 2$.
- `Papers.arxiv_2609_11829.decompWitnessStations`,
  `Papers.arxiv_2609_11829.decompWitnessStations_nodup_and_spaced`,
  `Papers.arxiv_2609_11829.operationalZones_decompWitnessStations_counterexample`,
  `Papers.arxiv_2609_11829.decompChainStations`,
  `Papers.arxiv_2609_11829.operationalZones_chain_adjacent_zones_within_lambda`: concrete witnesses
  in $\{0, \dots, 29\}^2$ with pairwise $\ell_\infty$ spacing at least $\rho_c = 10$.

## Source correspondence

- `arXiv:2609.11829v3`, Appendix A (`\label{appendix:sets}`, Table 4 `\label{tab:overview}`):
  charging-station coordinates $\bm p^c \in \mathbb{Z}^2$ and minimum charging-station spacing
  parameter $\rho_c$.
- `arXiv:2609.11829v3`, Appendix C (`\label{appendix:decomposition alg}`, Algorithm 1
  `\label{alg:clustering_model}`): `Papers.arxiv_2609_11829.euclDistZ2`,
  `Papers.arxiv_2609_11829.operationalZoneAnchors`, `Papers.arxiv_2609_11829.operationalZones`,
  `Papers.arxiv_2609_11829.pairwise_disjoint_operationalZones`,
  `Papers.arxiv_2609_11829.biUnion_operationalZones_eq`,
  `Papers.arxiv_2609_11829.iInter_operationalZones_eq_empty_of_two_le`,
  `Papers.arxiv_2609_11829.anchor_mem_and_ball_of_mem_operationalZoneAnchors`,
  `Papers.arxiv_2609_11829.pairwise_anchor_dist_gt`,
  `Papers.arxiv_2609_11829.euclDistZ2_le_two_mul_of_mem_operationalZones`,
  `Papers.arxiv_2609_11829.euclDistZ2_le_range_of_two_mul_le`.
- `arXiv:2609.11829v3`, Appendix D (`\label{appendix:par values}`, Table 6
  `\label{tab:parameter_values}`): experimental regime $n_c = 2$ and $\rho_c = 10$ connected to
  `Papers.arxiv_2609_11829.euclDistZ2_le_of_card_le_two` and
  `Papers.arxiv_2609_11829.decompWitnessStations_nodup_and_spaced`.

## Formalization notes

Two statement discrepancies in `arXiv:2609.11829v3`, Appendix C
(`\label{appendix:decomposition alg}`, Algorithm 1 `\label{alg:clustering_model}`) are recorded and
resolved here:

1. **Global intersection vs. pairwise disjointness when $m = 1$**: Algorithm 1's output header
   writes $\bigcap_{k \in [m]} \mathcal{K}_k = \emptyset$. The algorithm always produces nonempty,
   pairwise disjoint zones (`nonempty_of_mem_operationalZones`,
   `pairwise_disjoint_operationalZones`), so the intersection over all $k \in [m]$ is indeed empty
   whenever $m \ge 2$ (`iInter_operationalZones_eq_empty_of_two_le`). When $m = 1$ on a nonempty
   input $\mathcal{C}$, however, the intersection over $k \in \{1\}$ equals $\mathcal{K}_1 =
   \mathcal{C} \neq \emptyset$ (`exists_mem_all_operationalZones_of_length_eq_one`,
   `operationalZones_decompWitnessStations_counterexample`).
2. **Intra-zone single-hop Euclidean distance and anchor-order sensitivity**: The prose preceding
   Algorithm 1 states that each operational zone contains stations mutually reachable within the
   battery range $\lambda$ and that two stations are placed in the same zone if their Euclidean
   distance is at most $\lambda$. Because Algorithm 1 forms $\lambda$-balls around greedily chosen
   anchors, for $|\mathcal{C}| \ge 3$ (even on $\{0, \dots, 29\}^2$ with minimum $\ell_\infty$
   spacing $\rho_c = 10$), two non-anchor stations in the same zone can lie at Euclidean distance
   $2\lambda > \lambda$ (`operationalZones_decompWitnessStations_counterexample`), while two
   stations at Euclidean distance $\lambda$ can be assigned to distinct zones under a different
   anchor selection order (`operationalZones_chain_adjacent_zones_within_lambda`). The sharp
   guarantees satisfied by Algorithm 1 are intra-zone Euclidean diameter $\le 2\lambda$ with
   two-hop reachability via the zone anchor (`euclDistZ2_le_two_mul_of_mem_operationalZones`),
   single-hop reachability under $2\lambda \le B_{\mathrm{range}}$
   (`euclDistZ2_le_range_of_two_mul_le`), and single-hop reachability $\le \lambda$ whenever
   $|\mathcal{C}| \le 2$ as in Table 6's $n_c = 2$ configuration (`euclDistZ2_le_of_card_le_two`).
-/

@[expose] public section

namespace Papers.arxiv_2609_11829

/-! ### Planar Integer-Coordinate Euclidean Distance -/

/-- Euclidean ($\ell_2$) distance between two planar integer grid points $p, q \in \mathbb{Z}^2$
(`Fin 2 → ℤ`), defined via the canonical $\ell_2$ metric on `PiLp 2 (fun _ : Fin 2 ↦ ℝ)`. -/
noncomputable def euclDistZ2 (p q : Fin 2 → ℤ) : ℝ :=
  dist (WithLp.toLp 2 (fun k : Fin 2 ↦ (p k : ℝ)))
    (WithLp.toLp 2 (fun k : Fin 2 ↦ (q k : ℝ)))

/-- Definitional unfolding of `Papers.arxiv_2609_11829.euclDistZ2`. -/
lemma euclDistZ2_def (p q : Fin 2 → ℤ) :
    euclDistZ2 p q =
      dist (WithLp.toLp 2 (fun k : Fin 2 ↦ (p k : ℝ)))
        (WithLp.toLp 2 (fun k : Fin 2 ↦ (q k : ℝ))) := rfl

/-- The Euclidean distance from a grid point $p \in \mathbb{Z}^2$ to itself is $0$. -/
@[simp, grind =]
lemma euclDistZ2_self (p : Fin 2 → ℤ) : euclDistZ2 p p = 0 :=
  dist_self _

/-- Symmetry of `Papers.arxiv_2609_11829.euclDistZ2`. -/
lemma euclDistZ2_comm (p q : Fin 2 → ℤ) : euclDistZ2 p q = euclDistZ2 q p :=
  dist_comm _ _

/-- Nonnegativity of `Papers.arxiv_2609_11829.euclDistZ2`. -/
lemma euclDistZ2_nonneg (p q : Fin 2 → ℤ) : 0 ≤ euclDistZ2 p q :=
  dist_nonneg

/-- Triangle inequality for `Papers.arxiv_2609_11829.euclDistZ2`. -/
lemma euclDistZ2_triangle (p q r : Fin 2 → ℤ) :
    euclDistZ2 p r ≤ euclDistZ2 p q + euclDistZ2 q r :=
  dist_triangle _ _ _

/-- `Papers.arxiv_2609_11829.euclDistZ2` vanishes if and only if the two grid points coincide. -/
lemma euclDistZ2_eq_zero_iff {p q : Fin 2 → ℤ} :
    euclDistZ2 p q = 0 ↔ p = q := by
  rw [euclDistZ2_def, dist_eq_zero]
  constructor
  · intro h
    funext k
    have hk : (p k : ℝ) = (q k : ℝ) :=
      congr_arg (fun v : PiLp 2 (fun _ : Fin 2 ↦ ℝ) ↦ v k) h
    exact Int.cast_inj.mp hk
  · rintro rfl
    rfl

/-- Closed-form coordinate expression
$\mathrm{euclDistZ2}(p, q) = \sqrt{(p_0 - q_0)^2 + (p_1 - q_1)^2}$ on $\mathbb{Z}^2$. -/
theorem euclDistZ2_eq_sqrt (p q : Fin 2 → ℤ) :
    euclDistZ2 p q = Real.sqrt (((p 0 : ℝ) - q 0) ^ 2 + ((p 1 : ℝ) - q 1) ^ 2) := by
  rw [euclDistZ2_def, PiLp.dist_eq_of_L2, Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

/-- Squared Euclidean distance identity
$\mathrm{euclDistZ2}(p, q)^2 = (p_0 - q_0)^2 + (p_1 - q_1)^2$ on $\mathbb{Z}^2$. -/
theorem euclDistZ2_sq (p q : Fin 2 → ℤ) :
    euclDistZ2 p q ^ 2 = ((p 0 : ℝ) - q 0) ^ 2 + ((p 1 : ℝ) - q 1) ^ 2 := by
  rw [euclDistZ2_eq_sqrt, Real.sq_sqrt (by positivity)]

private lemma natAbs_sub_coord_le_euclDistZ2 (p q : Fin 2 → ℤ) (k : Fin 2) :
    ((p k - q k).natAbs : ℝ) ≤ euclDistZ2 p q := by
  have hcast : ((p k - q k).natAbs : ℝ) = |(p k : ℝ) - q k| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, Int.cast_sub]
  rw [hcast, ← Real.sqrt_sq_eq_abs, euclDistZ2_eq_sqrt]
  apply Real.sqrt_le_sqrt
  rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl
  · linarith [sq_nonneg ((p 1 : ℝ) - q 1)]
  · linarith [sq_nonneg ((p 0 : ℝ) - q 0)]

/-- Norm comparison $\|p - q\|_\infty \le \|p - q\|_2$ between `Combinatorics.Grid.intLInfDist` and
`Papers.arxiv_2609_11829.euclDistZ2` on $\mathbb{Z}^2$. -/
theorem intLInfDist_le_euclDistZ2 (p q : Fin 2 → ℤ) :
    (Combinatorics.Grid.intLInfDist p q : ℝ) ≤ euclDistZ2 p q := by
  have hle : Combinatorics.Grid.intLInfDist p q ≤
      max (p 0 - q 0).natAbs (p 1 - q 1).natAbs := by
    rw [Combinatorics.Grid.intLInfDist_le_iff]
    intro i
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hreal : (Combinatorics.Grid.intLInfDist p q : ℝ) ≤
      max ((p 0 - q 0).natAbs : ℝ) ((p 1 - q 1).natAbs : ℝ) := by
    exact_mod_cast hle
  exact hreal.trans (max_le (natAbs_sub_coord_le_euclDistZ2 p q 0)
    (natAbs_sub_coord_le_euclDistZ2 p q 1))

/-! ### Greedy Operational-Zone Decomposition -/

/-- Greedy anchored spatial decomposition of charging-station locations in $\mathbb{Z}^2$:
given radius `rad` and an ordered list of stations, repeatedly selects the head station `i` as
anchor, pairs it with the operational zone consisting of `i` and all remaining stations within
Euclidean distance `rad` of `i`, and recurses on the sublist of remaining stations strictly
beyond distance `rad` from `i`. -/
noncomputable def operationalZoneAnchors (rad : ℝ) :
    List (Fin 2 → ℤ) → List ((Fin 2 → ℤ) × Finset (Fin 2 → ℤ))
  | [] => []
  | i :: rest =>
    (i, insert i (rest.toFinset.filter (fun j ↦ euclDistZ2 i j ≤ rad))) ::
      operationalZoneAnchors rad (rest.filter (fun j ↦ !decide (euclDistZ2 i j ≤ rad)))
termination_by stations => stations.length
decreasing_by
  simpa using Nat.lt_succ_of_le ((List.length_filter_le _ rest.attach).trans (by simp))

/-- Unfolding equation for `Papers.arxiv_2609_11829.operationalZoneAnchors`. -/
lemma operationalZoneAnchors_def (rad : ℝ) (stations : List (Fin 2 → ℤ)) :
    operationalZoneAnchors rad stations =
      match stations with
      | [] => []
      | i :: rest =>
        (i, insert i (rest.toFinset.filter (fun j ↦ euclDistZ2 i j ≤ rad))) ::
          operationalZoneAnchors rad
            (rest.filter (fun j ↦ !decide (euclDistZ2 i j ≤ rad))) := by
  cases stations <;> simp [operationalZoneAnchors]

/-- `Papers.arxiv_2609_11829.operationalZoneAnchors` on the empty station list is empty. -/
@[simp, grind =]
lemma operationalZoneAnchors_nil (rad : ℝ) :
    operationalZoneAnchors rad [] = [] := by
  simp [operationalZoneAnchors]

/-- Cons unfolding rule for `Papers.arxiv_2609_11829.operationalZoneAnchors`. -/
@[simp, grind =]
lemma operationalZoneAnchors_cons (rad : ℝ) (i : Fin 2 → ℤ) (rest : List (Fin 2 → ℤ)) :
    operationalZoneAnchors rad (i :: rest) =
      (i, insert i (rest.toFinset.filter (fun j ↦ euclDistZ2 i j ≤ rad))) ::
        operationalZoneAnchors rad
          (rest.filter (fun j ↦ !decide (euclDistZ2 i j ≤ rad))) := by
  rw [operationalZoneAnchors]

/-- Operational zones produced by the greedy clustering decomposition of `stations` at Euclidean
radius `rad`, obtained by projecting `Papers.arxiv_2609_11829.operationalZoneAnchors` onto its
second component. -/
noncomputable def operationalZones (rad : ℝ) (stations : List (Fin 2 → ℤ)) :
    List (Finset (Fin 2 → ℤ)) :=
  (operationalZoneAnchors rad stations).map Prod.snd

/-- Definitional unfolding of `Papers.arxiv_2609_11829.operationalZones`. -/
lemma operationalZones_def (rad : ℝ) (stations : List (Fin 2 → ℤ)) :
    operationalZones rad stations =
      (operationalZoneAnchors rad stations).map Prod.snd := rfl

/-- `Papers.arxiv_2609_11829.operationalZones` on the empty station list is empty. -/
@[simp, grind =]
lemma operationalZones_nil (rad : ℝ) :
    operationalZones rad [] = [] := by
  simp [operationalZones]

/-- Cons unfolding rule for `Papers.arxiv_2609_11829.operationalZones`. -/
@[simp, grind =]
lemma operationalZones_cons (rad : ℝ) (i : Fin 2 → ℤ) (rest : List (Fin 2 → ℤ)) :
    operationalZones rad (i :: rest) =
      insert i (rest.toFinset.filter (fun j ↦ euclDistZ2 i j ≤ rad)) ::
        operationalZones rad (rest.filter (fun j ↦ !decide (euclDistZ2 i j ≤ rad))) := by
  simp [operationalZones]

/-! ### Partition, Packing, and Repaired Mutual-Reachability Theorems -/

private lemma length_operationalZoneAnchors_le (rad : ℝ) :
    ∀ stations : List (Fin 2 → ℤ),
      (operationalZoneAnchors rad stations).length ≤ stations.length
  | [] => by simp
  | i :: rest => by
    rw [operationalZoneAnchors_cons, List.length_cons, List.length_cons]
    exact Nat.succ_le_succ ((length_operationalZoneAnchors_le rad _).trans
      (List.length_filter_le _ rest))
termination_by stations => stations.length
decreasing_by
  exact Nat.lt_succ_of_le (List.length_filter_le _ rest)

/-- The number of operational zones produced by `Papers.arxiv_2609_11829.operationalZones` never
exceeds the length of the input station list. -/
theorem length_operationalZones_le (rad : ℝ) (stations : List (Fin 2 → ℤ)) :
    (operationalZones rad stations).length ≤ stations.length := by
  rw [operationalZones_def, List.length_map]
  exact length_operationalZoneAnchors_le rad stations

/-- `Papers.arxiv_2609_11829.operationalZones` produces the empty list if and only if the input
station list is empty. -/
theorem operationalZones_eq_nil_iff {rad : ℝ} {stations : List (Fin 2 → ℤ)} :
    operationalZones rad stations = [] ↔ stations = [] := by
  cases stations <;> simp

/-- Every operational zone in `Papers.arxiv_2609_11829.operationalZones` is nonempty. -/
theorem nonempty_of_mem_operationalZones {rad : ℝ} :
    ∀ {stations : List (Fin 2 → ℤ)} (K : Finset (Fin 2 → ℤ)),
      K ∈ operationalZones rad stations → K.Nonempty
  | [], _, hK => by simp at hK
  | i :: rest, K, hK => by
    rw [operationalZones_cons, List.mem_cons] at hK
    rcases hK with rfl | hK
    · exact Finset.insert_nonempty i _
    · exact nonempty_of_mem_operationalZones K hK
termination_by stations => stations.length
decreasing_by
  exact Nat.lt_succ_of_le (List.length_filter_le _ rest)

/-- Every operational zone in `Papers.arxiv_2609_11829.operationalZones` is a subset of
`stations.toFinset`. -/
theorem subset_toFinset_of_mem_operationalZones {rad : ℝ} :
    ∀ {stations : List (Fin 2 → ℤ)} (K : Finset (Fin 2 → ℤ)),
      K ∈ operationalZones rad stations → K ⊆ stations.toFinset
  | [], _, hK => by simp at hK
  | i :: rest, K, hK => by
    rw [operationalZones_cons, List.mem_cons] at hK
    rcases hK with rfl | hK
    · intro x hx
      rw [List.toFinset_cons]
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_of_mem_filter x hx')
    · intro x hx
      have hx' := subset_toFinset_of_mem_operationalZones K hK hx
      rw [List.mem_toFinset, List.mem_filter] at hx'
      rw [List.toFinset_cons]
      exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr hx'.1)
termination_by stations => stations.length
decreasing_by
  exact Nat.lt_succ_of_le (List.length_filter_le _ rest)

private lemma not_decide_eq_true_iff {P : Prop} [Decidable P] :
    (!decide P) = true ↔ ¬ P := by
  cases h : decide P <;> simp_all

/-- The union of all zones in `Papers.arxiv_2609_11829.operationalZones` equals
`stations.toFinset`. -/
theorem biUnion_operationalZones_eq (rad : ℝ) :
    ∀ stations : List (Fin 2 → ℤ),
      (operationalZones rad stations).foldr (· ∪ ·) ∅ = stations.toFinset
  | [] => by simp
  | i :: rest => by
    rw [operationalZones_cons, List.foldr_cons, biUnion_operationalZones_eq rad]
    ext x
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_filter, List.mem_toFinset,
      List.mem_filter, List.mem_cons, not_decide_eq_true_iff]
    tauto
termination_by stations => stations.length
decreasing_by
  exact Nat.lt_succ_of_le (List.length_filter_le _ rest)

/-- For any nonnegative clustering radius `0 ≤ rad`, the operational zones produced by
`Papers.arxiv_2609_11829.operationalZones` are pairwise disjoint. -/
theorem pairwise_disjoint_operationalZones {rad : ℝ} (hrad : 0 ≤ rad) :
    ∀ stations : List (Fin 2 → ℤ),
      (operationalZones rad stations).Pairwise Disjoint
  | [] => by simp
  | i :: rest => by
    rw [operationalZones_cons, List.pairwise_cons]
    refine ⟨?_, pairwise_disjoint_operationalZones hrad _⟩
    intro K hK
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    have hx_rem : x ∈ (rest.filter (fun j ↦ !decide (euclDistZ2 i j ≤ rad))).toFinset :=
      subset_toFinset_of_mem_operationalZones K hK hx₂
    rw [List.mem_toFinset, List.mem_filter, not_decide_eq_true_iff] at hx_rem
    rcases Finset.mem_insert.mp hx₁ with rfl | hx_ball
    · exact hx_rem.2 (by simpa using hrad)
    · exact hx_rem.2 (Finset.mem_filter.mp hx_ball).2
termination_by stations => stations.length
decreasing_by
  exact Nat.lt_succ_of_le (List.length_filter_le _ rest)

/-- When `stations` has no duplicate entries, the operational zones produced by
`Papers.arxiv_2609_11829.operationalZones` are pairwise disjoint for every real threshold `rad`. -/
theorem pairwise_disjoint_operationalZones_of_nodup (rad : ℝ) :
    ∀ {stations : List (Fin 2 → ℤ)}, stations.Nodup →
      (operationalZones rad stations).Pairwise Disjoint
  | [], _ => by simp
  | i :: rest, hnd => by
    obtain ⟨hi_not_mem, hrest_nd⟩ := List.nodup_cons.mp hnd
    rw [operationalZones_cons, List.pairwise_cons]
    refine ⟨?_, pairwise_disjoint_operationalZones_of_nodup rad (hrest_nd.filter _)⟩
    intro K hK
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    have hx_rem : x ∈ (rest.filter (fun j ↦ !decide (euclDistZ2 i j ≤ rad))).toFinset :=
      subset_toFinset_of_mem_operationalZones K hK hx₂
    rw [List.mem_toFinset, List.mem_filter, not_decide_eq_true_iff] at hx_rem
    rcases Finset.mem_insert.mp hx₁ with rfl | hx_ball
    · exact hi_not_mem hx_rem.1
    · exact hx_rem.2 (Finset.mem_filter.mp hx_ball).2
termination_by stations => stations.length
decreasing_by
  exact Nat.lt_succ_of_le (List.length_filter_le _ rest)

/-- When `0 ≤ rad` and `Papers.arxiv_2609_11829.operationalZones` outputs at least two zones, no
grid point belongs to every output zone (the global intersection across all output zones is
empty). -/
theorem iInter_operationalZones_eq_empty_of_two_le {rad : ℝ} (hrad : 0 ≤ rad)
    {stations : List (Fin 2 → ℤ)} (hm : 2 ≤ (operationalZones rad stations).length) :
    ∀ p : Fin 2 → ℤ, ¬ ∀ K ∈ operationalZones rad stations, p ∈ K := by
  intro p hp
  have hpw := pairwise_disjoint_operationalZones hrad stations
  match hzs : operationalZones rad stations with
  | [] => simp [hzs] at hm
  | [_] => simp [hzs] at hm
  | K₁ :: K₂ :: rest =>
    rw [hzs] at hpw
    have hdisj : Disjoint K₁ K₂ := (List.pairwise_cons.mp hpw).1 K₂ (by simp)
    have hp₁ : p ∈ K₁ := hp K₁ (by simp [hzs])
    have hp₂ : p ∈ K₂ := hp K₂ (by simp [hzs])
    exact Finset.disjoint_left.mp hdisj hp₁ hp₂

/-- When `Papers.arxiv_2609_11829.operationalZones` outputs exactly one zone ($m = 1$), there
exists a station in `stations.toFinset` belonging to every output zone (the global intersection over
all output zones is nonempty). -/
theorem exists_mem_all_operationalZones_of_length_eq_one {rad : ℝ}
    {stations : List (Fin 2 → ℤ)}
    (hlen : (operationalZones rad stations).length = 1) :
    ∃ p ∈ stations.toFinset, ∀ K ∈ operationalZones rad stations, p ∈ K := by
  obtain ⟨K, hK⟩ := List.length_eq_one_iff.mp hlen
  have hmem : K ∈ operationalZones rad stations := by simp [hK]
  obtain ⟨p, hpK⟩ := nonempty_of_mem_operationalZones K hmem
  refine ⟨p, subset_toFinset_of_mem_operationalZones K hmem hpK, ?_⟩
  intro K' hK'
  rw [hK, List.mem_singleton] at hK'
  exact hK' ▸ hpK

/-- For `0 ≤ rad`, every `(anchor, K)` entry in `Papers.arxiv_2609_11829.operationalZoneAnchors`
satisfies `anchor ∈ K` and confines all members of `K` to the closed Euclidean ball of radius
`rad` centered at `anchor`. -/
theorem anchor_mem_and_ball_of_mem_operationalZoneAnchors {rad : ℝ} (hrad : 0 ≤ rad) :
    ∀ (stations : List (Fin 2 → ℤ)) (p : (Fin 2 → ℤ) × Finset (Fin 2 → ℤ)),
      p ∈ operationalZoneAnchors rad stations →
        p.1 ∈ p.2 ∧ ∀ j ∈ p.2, euclDistZ2 p.1 j ≤ rad
  | [], _, hp => by simp at hp
  | i :: rest, p, hp => by
    rw [operationalZoneAnchors_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    · refine ⟨Finset.mem_insert_self i _, ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj'
      · simpa using hrad
      · exact (Finset.mem_filter.mp hj').2
    · exact anchor_mem_and_ball_of_mem_operationalZoneAnchors hrad _ p hp
termination_by stations => stations.length
decreasing_by
  exact Nat.lt_succ_of_le (List.length_filter_le _ rest)

private lemma anchor_mem_stations_of_mem_map_fst {rad : ℝ} :
    ∀ {stations : List (Fin 2 → ℤ)} {a : Fin 2 → ℤ},
      a ∈ (operationalZoneAnchors rad stations).map Prod.fst → a ∈ stations
  | [], _, ha => by simp at ha
  | i :: rest, a, ha => by
    rw [operationalZoneAnchors_cons, List.map_cons, List.mem_cons] at ha
    rcases ha with rfl | ha
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem i
        (List.mem_of_mem_filter (anchor_mem_stations_of_mem_map_fst ha))
termination_by stations => stations.length
decreasing_by
  exact Nat.lt_succ_of_le (List.length_filter_le _ rest)

/-- Distinct zone anchors selected by `Papers.arxiv_2609_11829.operationalZoneAnchors` form a strict
$\lambda$-packing: every pair of anchors in output order satisfies
`rad < euclDistZ2 a₁ a₂`. -/
theorem pairwise_anchor_dist_gt (rad : ℝ) :
    ∀ stations : List (Fin 2 → ℤ),
      ((operationalZoneAnchors rad stations).map Prod.fst).Pairwise
        (fun a₁ a₂ ↦ rad < euclDistZ2 a₁ a₂)
  | [] => by simp
  | i :: rest => by
    rw [operationalZoneAnchors_cons, List.map_cons, List.pairwise_cons]
    refine ⟨?_, pairwise_anchor_dist_gt rad _⟩
    intro a₂ ha₂
    have hmem := anchor_mem_stations_of_mem_map_fst ha₂
    rw [List.mem_filter, not_decide_eq_true_iff] at hmem
    exact lt_of_not_ge hmem.2
termination_by stations => stations.length
decreasing_by
  exact Nat.lt_succ_of_le (List.length_filter_le _ rest)

/-- Repaired intra-zone reachability for `Papers.arxiv_2609_11829.operationalZones`: when
`0 ≤ rad`, any two stations `j₁, j₂` in the same operational zone `K` lie at Euclidean distance at
most `2 * rad` and are mutually reachable in at most two hops of Euclidean length `≤ rad` via the
zone's anchor station in `K`. -/
theorem euclDistZ2_le_two_mul_of_mem_operationalZones {rad : ℝ} (hrad : 0 ≤ rad)
    {stations : List (Fin 2 → ℤ)} {K : Finset (Fin 2 → ℤ)}
    (hK : K ∈ operationalZones rad stations)
    {j₁ j₂ : Fin 2 → ℤ} (hj₁ : j₁ ∈ K) (hj₂ : j₂ ∈ K) :
    euclDistZ2 j₁ j₂ ≤ 2 * rad ∧
      ∃ anchor ∈ K, euclDistZ2 j₁ anchor ≤ rad ∧ euclDistZ2 anchor j₂ ≤ rad := by
  rw [operationalZones_def, List.mem_map] at hK
  obtain ⟨⟨anchor, zone⟩, hp_mem, rfl⟩ := hK
  obtain ⟨hanc_mem, hball⟩ :=
    anchor_mem_and_ball_of_mem_operationalZoneAnchors hrad stations (anchor, zone) hp_mem
  have h₁ : euclDistZ2 j₁ anchor ≤ rad := by
    rw [euclDistZ2_comm]
    exact hball j₁ hj₁
  have h₂ : euclDistZ2 anchor j₂ ≤ rad := hball j₂ hj₂
  refine ⟨?_, anchor, hanc_mem, h₁, h₂⟩
  calc
    euclDistZ2 j₁ j₂ ≤ euclDistZ2 j₁ anchor + euclDistZ2 anchor j₂ :=
      euclDistZ2_triangle j₁ anchor j₂
    _ ≤ 2 * rad := by linarith

/-- Half-range single-hop criterion: if `0 ≤ rad` and `2 * rad ≤ bRange`, then every
operational zone `K ∈ operationalZones rad stations` satisfies direct single-hop reachability
`euclDistZ2 j₁ j₂ ≤ bRange` between all pairs of stations in `K`. -/
theorem euclDistZ2_le_range_of_two_mul_le {rad bRange : ℝ} (hrad : 0 ≤ rad)
    (hB : 2 * rad ≤ bRange) {stations : List (Fin 2 → ℤ)} {K : Finset (Fin 2 → ℤ)}
    (hK : K ∈ operationalZones rad stations) :
    ∀ j₁ ∈ K, ∀ j₂ ∈ K, euclDistZ2 j₁ j₂ ≤ bRange := by
  intro j₁ hj₁ j₂ hj₂
  exact (euclDistZ2_le_two_mul_of_mem_operationalZones hrad hK hj₁ hj₂).1.trans hB

/-- Two-station single-hop theorem: when `0 ≤ rad` and at most two distinct charging stations are
deployed (`stations.toFinset.card ≤ 2`), every operational zone in
`Papers.arxiv_2609_11829.operationalZones` satisfies direct single-hop reachability
`euclDistZ2 j₁ j₂ ≤ rad` between all pairs of stations in the zone. -/
theorem euclDistZ2_le_of_card_le_two {rad : ℝ} (hrad : 0 ≤ rad)
    {stations : List (Fin 2 → ℤ)} (hcard : stations.toFinset.card ≤ 2)
    {K : Finset (Fin 2 → ℤ)} (hK : K ∈ operationalZones rad stations) :
    ∀ j₁ ∈ K, ∀ j₂ ∈ K, euclDistZ2 j₁ j₂ ≤ rad := by
  intro j₁ hj₁ j₂ hj₂
  have hKcard : K.card ≤ 2 :=
    (Finset.card_le_card (subset_toFinset_of_mem_operationalZones K hK)).trans hcard
  obtain ⟨_, anchor, hanc, h₁, h₂⟩ :=
    euclDistZ2_le_two_mul_of_mem_operationalZones hrad hK hj₁ hj₂
  by_cases heq : j₁ = j₂
  · subst heq
    simpa using hrad
  · by_cases h₁a : j₁ = anchor
    · exact h₁a ▸ h₂
    · by_cases h₂a : j₂ = anchor
      · exact h₂a ▸ h₁
      · exfalso
        have hsub : ({anchor, j₁, j₂} : Finset (Fin 2 → ℤ)) ⊆ K := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        have h3 : ({anchor, j₁, j₂} : Finset (Fin 2 → ℤ)).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simpa using heq
          · simp [Ne.symm h₁a, Ne.symm h₂a]
        have hle := Finset.card_le_card hsub
        omega

/-! ### Grid-Coordinate Discrepancy Witnesses -/

/-- Three collinear charging-station grid points `[ ![10, 0], ![0, 0], ![20, 0] ]` inside the
$30 \times 30$ grid $\{0, \dots, 29\}^2$ with center anchor `![10, 0]` listed first. -/
def decompWitnessStations : List (Fin 2 → ℤ) :=
  [ ![10, 0], ![0, 0], ![20, 0] ]

/-- Definitional unfolding of `Papers.arxiv_2609_11829.decompWitnessStations`. -/
lemma decompWitnessStations_def :
    decompWitnessStations = [ ![10, 0], ![0, 0], ![20, 0] ] := rfl

private lemma euclDistZ2_horiz (a b : ℤ) :
    euclDistZ2 ![a, 0] ![b, 0] = |(a : ℝ) - b| := by
  rw [euclDistZ2_eq_sqrt]
  simp [Real.sqrt_sq_eq_abs]

private lemma horiz_ne_of_ne {a b : ℤ} (h : a ≠ b) : (![a, 0] : Fin 2 → ℤ) ≠ ![b, 0] := by
  intro heq
  exact h (by simpa using congr_fun heq 0)

private lemma ten_le_intLInfDist_horiz {a b : ℤ} (h : 10 ≤ (a - b).natAbs) :
    10 ≤ Combinatorics.Grid.intLInfDist (![a, 0] : Fin 2 → ℤ) ![b, 0] := by
  have h0 := (Combinatorics.Grid.intLInfDist_le_iff.mp
    (le_refl (Combinatorics.Grid.intLInfDist (![a, 0] : Fin 2 → ℤ) ![b, 0]))) 0
  simpa using h.trans h0

/-- `Papers.arxiv_2609_11829.decompWitnessStations` consists of three distinct grid points inside
$\{0, \dots, 29\}^2$ whose pairwise $\ell_\infty$ and Euclidean distances are all at least $10$. -/
theorem decompWitnessStations_nodup_and_spaced :
    decompWitnessStations.Nodup ∧
      (∀ p ∈ decompWitnessStations, ∀ k : Fin 2, 0 ≤ p k ∧ p k ≤ 29) ∧
      (∀ p ∈ decompWitnessStations, ∀ q ∈ decompWitnessStations, p ≠ q →
        10 ≤ Combinatorics.Grid.intLInfDist p q ∧ 10 ≤ euclDistZ2 p q) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [decompWitnessStations_def]
    simp
  · intro p hp k
    rw [decompWitnessStations_def] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> fin_cases k <;> norm_num
  · intro p hp q hq hpq
    have hlinf : 10 ≤ Combinatorics.Grid.intLInfDist p q := by
      rw [decompWitnessStations_def] at hp hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hq
      rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
      · exact (hpq rfl).elim
      · exact ten_le_intLInfDist_horiz (by decide)
      · exact ten_le_intLInfDist_horiz (by decide)
      · exact ten_le_intLInfDist_horiz (by decide)
      · exact (hpq rfl).elim
      · exact ten_le_intLInfDist_horiz (by decide)
      · exact ten_le_intLInfDist_horiz (by decide)
      · exact ten_le_intLInfDist_horiz (by decide)
      · exact (hpq rfl).elim
    refine ⟨hlinf, ?_⟩
    have hcast : (10 : ℝ) ≤ (Combinatorics.Grid.intLInfDist p q : ℝ) := by exact_mod_cast hlinf
    exact hcast.trans (intLInfDist_le_euclDistZ2 p q)

/-- At clustering radius $\lambda = 10$, `Papers.arxiv_2609_11829.operationalZones` maps
`Papers.arxiv_2609_11829.decompWitnessStations` to the single three-station zone
`[{![10, 0], ![0, 0], ![20, 0]}]`, witnessing simultaneously that the intersection across all
output zones is nonempty when $m = 1$ and that two stations (`![0, 0]` and `![20, 0]`) assigned to
the same zone have Euclidean distance $20 > 10$. -/
theorem operationalZones_decompWitnessStations_counterexample :
    operationalZones 10 decompWitnessStations =
      [({![10, 0], ![0, 0], ![20, 0]} : Finset (Fin 2 → ℤ))] ∧
      (∃ p ∈ decompWitnessStations.toFinset,
        ∀ K ∈ operationalZones 10 decompWitnessStations, p ∈ K) ∧
      (∃ K ∈ operationalZones 10 decompWitnessStations,
        (![0, 0] : Fin 2 → ℤ) ∈ K ∧ (![20, 0] : Fin 2 → ℤ) ∈ K) ∧
      euclDistZ2 ![0, 0] ![20, 0] = 20 ∧
      (10 : ℝ) < euclDistZ2 ![0, 0] ![20, 0] := by
  have hd10_0 : euclDistZ2 ![10, 0] ![0, 0] ≤ 10 := by
    rw [euclDistZ2_horiz]
    norm_num
  have hd10_20 : euclDistZ2 ![10, 0] ![20, 0] ≤ 10 := by
    rw [euclDistZ2_horiz]
    norm_num
  have hzones : operationalZones 10 decompWitnessStations =
      [({![10, 0], ![0, 0], ![20, 0]} : Finset (Fin 2 → ℤ))] := by
    rw [decompWitnessStations_def, operationalZones_cons]
    have hfilt_list : ([ ![0, 0], ![20, 0] ] : List (Fin 2 → ℤ)).filter
        (fun j ↦ !decide (euclDistZ2 ![10, 0] j ≤ 10)) = [] := by
      simp [hd10_0, hd10_20]
    rw [hfilt_list, operationalZones_nil, List.cons.injEq]
    refine ⟨?_, rfl⟩
    ext x
    simp only [Finset.mem_insert, Finset.mem_filter, List.mem_toFinset, List.mem_cons,
      List.not_mem_nil, or_false, Finset.mem_singleton]
    rcases eq_or_ne x ![10, 0] with rfl | hx10
    · simp
    · simp only [hx10, false_or]
      constructor
      · rintro ⟨rfl | rfl, _⟩ <;> simp
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, hd10_0⟩
        · exact ⟨Or.inr rfl, hd10_20⟩
  have hlen : (operationalZones 10 decompWitnessStations).length = 1 := by
    simp [hzones]
  have hd0_20 : euclDistZ2 ![0, 0] ![20, 0] = 20 := by
    rw [euclDistZ2_horiz]
    norm_num
  refine ⟨hzones, exists_mem_all_operationalZones_of_length_eq_one hlen, ?_, hd0_20, ?_⟩
  · refine ⟨{![10, 0], ![0, 0], ![20, 0]}, by simp [hzones], by simp, by simp⟩
  · linarith

/-- Left-to-right ordering `[ ![0, 0], ![10, 0], ![20, 0] ]` of the same three charging stations
in $\{0, \dots, 29\}^2$. -/
def decompChainStations : List (Fin 2 → ℤ) :=
  [ ![0, 0], ![10, 0], ![20, 0] ]

/-- Definitional unfolding of `Papers.arxiv_2609_11829.decompChainStations`. -/
lemma decompChainStations_def :
    decompChainStations = [ ![0, 0], ![10, 0], ![20, 0] ] := rfl

/-- Anchor-order sensitivity witness: `Papers.arxiv_2609_11829.decompChainStations` represents the
exact same station set as `Papers.arxiv_2609_11829.decompWitnessStations`, yet at radius
$\lambda = 10$ `Papers.arxiv_2609_11829.operationalZones` partitions it into two zones
`[{![0, 0], ![10, 0]}, {![20, 0]}]`, separating `![10, 0]` and `![20, 0]` into distinct zones
despite their Euclidean distance being $10 \le 10$. -/
theorem operationalZones_chain_adjacent_zones_within_lambda :
    decompChainStations.toFinset = decompWitnessStations.toFinset ∧
      operationalZones 10 decompChainStations =
        [({![0, 0], ![10, 0]} : Finset (Fin 2 → ℤ)), {![20, 0]}] ∧
      euclDistZ2 ![10, 0] ![20, 0] = 10 ∧
      euclDistZ2 ![10, 0] ![20, 0] ≤ 10 ∧
      ¬ ∃ K ∈ operationalZones 10 decompChainStations,
        (![10, 0] : Fin 2 → ℤ) ∈ K ∧ (![20, 0] : Fin 2 → ℤ) ∈ K := by
  have hd0_10 : euclDistZ2 ![0, 0] ![10, 0] ≤ 10 := by
    rw [euclDistZ2_horiz]
    norm_num
  have hd0_20 : 10 < euclDistZ2 ![0, 0] ![20, 0] := by
    rw [euclDistZ2_horiz]
    norm_num
  have hd10_20 : euclDistZ2 ![10, 0] ![20, 0] = 10 := by
    rw [euclDistZ2_horiz]
    norm_num
  have hset : decompChainStations.toFinset = decompWitnessStations.toFinset := by
    ext x
    simp only [decompChainStations_def, decompWitnessStations_def, List.mem_toFinset,
      List.mem_cons, List.not_mem_nil, or_false]
    tauto
  have hzones : operationalZones 10 decompChainStations =
      [({![0, 0], ![10, 0]} : Finset (Fin 2 → ℤ)), {![20, 0]}] := by
    rw [decompChainStations_def, operationalZones_cons]
    have hfilt_list : ([ ![10, 0], ![20, 0] ] : List (Fin 2 → ℤ)).filter
        (fun j ↦ !decide (euclDistZ2 ![0, 0] j ≤ 10)) = [ ![20, 0] ] := by
      simp [hd0_10, hd0_20]
    rw [hfilt_list, operationalZones_cons]
    simp only [List.toFinset_nil, Finset.filter_empty, Finset.insert_empty, List.filter_nil,
      operationalZones_nil, List.cons.injEq, and_true]
    ext x
    simp only [Finset.mem_insert, Finset.mem_filter, List.mem_toFinset, List.mem_cons,
      List.not_mem_nil, or_false, Finset.mem_singleton]
    rcases eq_or_ne x ![0, 0] with rfl | hx0
    · simp
    · simp only [hx0, false_or]
      constructor
      · rintro ⟨rfl | rfl, hle⟩
        · rfl
        · linarith
      · rintro rfl
        exact ⟨Or.inl rfl, hd0_10⟩
  refine ⟨hset, hzones, hd10_20, by linarith, ?_⟩
  rintro ⟨K, hK, h10, h20⟩
  rw [hzones] at hK
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hK
  rcases hK with rfl | rfl
  · simp only [Finset.mem_insert, Finset.mem_singleton] at h20
    rcases h20 with h20 | h20
    · exact horiz_ne_of_ne (by decide) h20
    · exact horiz_ne_of_ne (by decide) h20
  · simp only [Finset.mem_singleton] at h10
    exact horiz_ne_of_ne (by decide) h10

end Papers.arxiv_2609_11829
