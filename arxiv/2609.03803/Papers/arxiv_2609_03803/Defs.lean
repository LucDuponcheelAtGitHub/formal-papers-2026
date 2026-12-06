module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fei-Huang Chang, Ma-Lian Chia, David Kuo,
   Guan-Ting Lai, "List-distance consistent vertices in trees are confined to a path",
   arXiv:2609.03803, https://arxiv.org/abs/2609.03803. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Fintype.EquivFin
public import PaperLib.Combinatorics.SimpleGraph.GraphBurning

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Int.NatAbs
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.IntervalCases
import PaperLib.Combinatorics.SimpleGraph.RootedTree

/-!
# List-Distance Consistency: Definitions and Preliminaries

Core definitions and Section 2 preliminaries for list-distance consistent vertices in finite
simple graphs, formalizing Definition 1.1 and Section 2 of Chang–Chia–Kuo–Lai (`arXiv:2609.03803`).

## Main declarations

* `Papers.arxiv_2609_03803.oneBasedLabel`: bijection from vertices to `{1, ..., n}` induced by a
  vertex labeling `V ≃ Fin (Fintype.card V)`.
* `Papers.arxiv_2609_03803.labelDist`: absolute label difference `|c(u) - c(v)|`.
* `Papers.arxiv_2609_03803.IsListDistanceConsistent`: predicate asserting that `u` is
  list-distance consistent under `c` (`d(u, v) < d(u, w) → c(u, v) ≤ c(u, w)`).
* `Papers.arxiv_2609_03803.consistentSet`: the finset `S_c(G)` of consistent vertices.
* `Papers.arxiv_2609_03803.listDistanceConsistency`: the invariant `ldc(G)`.
* `Papers.arxiv_2609_03803.proposition_equiv`: equivalence with the Casselgren–Henricsson
  consecutive-label-distance condition.
* `Papers.arxiv_2609_03803.lemma_ball`: characterization of consistency via closed balls.
* `Papers.arxiv_2609_03803.corollary_interval`: consecutive-integer image of closed balls.
* `Papers.arxiv_2609_03803.proposition_path`: `ldc(P_n) = n`.
* `Papers.arxiv_2609_03803.example_not_sufficient`: four-vertex path counterexample showing the
  converse of `corollary_interval` fails.
* `Papers.arxiv_2609_03803.proposition_basic_tree` and
  `Papers.arxiv_2609_03803.proposition_basic_reverse`: `ldc(T) ≥ 2` for trees on `≥ 2`
  vertices, and invariance of `S_c(G)` under label reversal `c'(x) = n + 1 - c(x)`.

## Source correspondence

* `def:ldc` (`introduction.tex:26-40`), `eq:ldc` (`introduction.tex:30-34`)
* `prop:equiv` (`preliminaries.tex:25-30`), `eq:ch` (`preliminaries.tex:15-19`)
* `lem:ball` (`preliminaries.tex:58-69`), `eq:ballcond` (`preliminaries.tex:62-67`)
* `cor:interval` (`preliminaries.tex:85-89`)
* `prop:path` (`preliminaries.tex:101-104`)
* `ex:notsufficient` (`preliminaries.tex:114-124`)
* `prop:basic` (`preliminaries.tex:132-139`)

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_03803

open SimpleGraph

section CoreDefs

/-- A vertex labeling of a finite graph on `V` is an equivalence `V ≃ Fin (Fintype.card V)`. -/
abbrev VertexLabeling (V : Type*) [Fintype V] := V ≃ Fin (Fintype.card V)

variable {V : Type*} [Fintype V]

/-- The `1`-based integer label `c(x) ∈ {1, ..., |V|}` associated to `c : V ≃ Fin |V|`. -/
def oneBasedLabel (c : VertexLabeling V) (x : V) : ℕ := (c x).val + 1

/-- Definitional unfolding of `oneBasedLabel`. -/
theorem oneBasedLabel_def (c : VertexLabeling V) (x : V) :
    oneBasedLabel c x = (c x).val + 1 := rfl

/-- `oneBasedLabel` is injective. -/
theorem oneBasedLabel_injective (c : VertexLabeling V) : Function.Injective (oneBasedLabel c) :=
  fun _ _ h ↦ c.injective (Fin.ext (Nat.succ.inj h))

/-- Every `oneBasedLabel` lies between `1` and `Fintype.card V`. -/
theorem oneBasedLabel_bounds (c : VertexLabeling V) (x : V) :
    1 ≤ oneBasedLabel c x ∧ oneBasedLabel c x ≤ Fintype.card V :=
  ⟨Nat.succ_pos _, (c x).isLt⟩

/-- Every integer in `Finset.Icc 1 (Fintype.card V)` is realized by `oneBasedLabel c`. -/
theorem exists_oneBasedLabel_eq (c : VertexLabeling V) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ Fintype.card V) :
    ∃ x : V, oneBasedLabel c x = k := by
  refine ⟨c.symm ⟨k - 1, by omega⟩, ?_⟩
  simp only [oneBasedLabel, Equiv.apply_symm_apply]
  omega

/-- The image of `Finset.univ` under `oneBasedLabel c` is `Finset.Icc 1 (Fintype.card V)`. -/
@[simp]
theorem image_univ_oneBasedLabel (c : VertexLabeling V) :
    Finset.univ.image (oneBasedLabel c) = Finset.Icc 1 (Fintype.card V) := by
  ext k
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_Icc]
  refine ⟨?_, fun ⟨h1, h2⟩ ↦ exists_oneBasedLabel_eq c h1 h2⟩
  rintro ⟨x, rfl⟩
  exact oneBasedLabel_bounds c x

/-- The label distance `c(u, v) = |c(u) - c(v)|`. -/
def labelDist (c : VertexLabeling V) (u v : V) : ℕ :=
  Int.natAbs ((oneBasedLabel c u : ℤ) - (oneBasedLabel c v : ℤ))

/-- Definitional unfolding of `labelDist`. -/
theorem labelDist_def (c : VertexLabeling V) (u v : V) :
    labelDist c u v = Int.natAbs ((oneBasedLabel c u : ℤ) - (oneBasedLabel c v : ℤ)) := rfl

/-- `labelDist` in terms of `0`-based `Fin` coordinates. -/
theorem labelDist_eq_fin_natAbs (c : VertexLabeling V) (u v : V) :
    labelDist c u v = Int.natAbs (((c u).val : ℤ) - ((c v).val : ℤ)) := by
  simp only [labelDist, oneBasedLabel, Nat.cast_add, Nat.cast_one]
  ring_nf

/-- `labelDist c u u = 0`. -/
@[simp]
theorem labelDist_self (c : VertexLabeling V) (u : V) : labelDist c u u = 0 := by
  simp [labelDist]

/-- `labelDist` is symmetric. -/
theorem labelDist_comm (c : VertexLabeling V) (u v : V) : labelDist c u v = labelDist c v u := by
  simpa only [labelDist, neg_sub] using Int.natAbs_neg ((oneBasedLabel c v : ℤ) - oneBasedLabel c u)

/-- `labelDist c u v = 0` iff `u = v`. -/
@[simp]
theorem labelDist_eq_zero_iff (c : VertexLabeling V) {u v : V} :
    labelDist c u v = 0 ↔ u = v := by
  rw [labelDist, Int.natAbs_eq_zero, sub_eq_zero, Nat.cast_inj]
  exact (oneBasedLabel_injective c).eq_iff

/-- Exact value of `labelDist c u v` when `oneBasedLabel c u ≤ oneBasedLabel c v`. -/
theorem labelDist_of_le (c : VertexLabeling V) {u v : V}
    (h : oneBasedLabel c u ≤ oneBasedLabel c v) :
    labelDist c u v = oneBasedLabel c v - oneBasedLabel c u := by
  rw [labelDist]
  omega

/-- Exact value of `labelDist c u v` when `oneBasedLabel c v ≤ oneBasedLabel c u`. -/
theorem labelDist_of_ge (c : VertexLabeling V) {u v : V}
    (h : oneBasedLabel c v ≤ oneBasedLabel c u) :
    labelDist c u v = oneBasedLabel c u - oneBasedLabel c v := by
  rw [labelDist]
  omega

/-- Maximum possible label distance from `u`: `max(c(u) - 1, n - c(u))`. -/
def maxLabelDistFrom (c : VertexLabeling V) (u : V) : ℕ :=
  max (oneBasedLabel c u - 1) (Fintype.card V - oneBasedLabel c u)

/-- Every `x ≠ u` satisfies `1 ≤ labelDist c u x ≤ maxLabelDistFrom c u`. -/
theorem labelDist_mem_Icc_of_ne (c : VertexLabeling V) {u x : V} (hxu : x ≠ u) :
    1 ≤ labelDist c u x ∧ labelDist c u x ≤ maxLabelDistFrom c u := by
  have hne : oneBasedLabel c x ≠ oneBasedLabel c u := (oneBasedLabel_injective c).ne hxu
  have hbx := oneBasedLabel_bounds c x
  have hbu := oneBasedLabel_bounds c u
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · rw [labelDist_of_ge c (Nat.le_of_lt hlt)]
    simp only [maxLabelDistFrom, le_max_iff]
    omega
  · rw [labelDist_of_le c (Nat.le_of_lt hgt)]
    simp only [maxLabelDistFrom, le_max_iff]
    omega

/-- Every `j ∈ [1, maxLabelDistFrom c u]` is achieved as `labelDist c u x` for some `x ≠ u`. -/
theorem exists_labelDist_eq (c : VertexLabeling V) (u : V) {j : ℕ}
    (hj1 : 1 ≤ j) (hj2 : j ≤ maxLabelDistFrom c u) :
    ∃ x : V, labelDist c u x = j := by
  have hbu := oneBasedLabel_bounds c u
  simp only [maxLabelDistFrom, le_max_iff] at hj2
  rcases hj2 with hle1 | hle2
  · obtain ⟨x, hx⟩ := exists_oneBasedLabel_eq c (k := oneBasedLabel c u - j)
      (by omega) (by omega)
    refine ⟨x, ?_⟩
    rw [labelDist_of_ge c (by omega), hx]
    omega
  · obtain ⟨x, hx⟩ := exists_oneBasedLabel_eq c (k := oneBasedLabel c u + j)
      (by omega) (by omega)
    refine ⟨x, ?_⟩
    rw [labelDist_of_le c (by omega), hx]
    omega

/-- Reversed labeling `c'(x) = n + 1 - c(x)`. -/
def reverseLabeling (c : VertexLabeling V) : VertexLabeling V :=
  c.trans Fin.revPerm

/-- Reversed `1`-based label formula `c'(x) = n + 1 - c(x)`. -/
theorem oneBasedLabel_reverseLabeling (c : VertexLabeling V) (x : V) :
    oneBasedLabel (reverseLabeling c) x = Fintype.card V + 1 - oneBasedLabel c x := by
  simp only [reverseLabeling, oneBasedLabel, Equiv.trans_apply, Fin.revPerm_apply, Fin.val_rev]
  have hlt := (c x).isLt
  omega

/-- Reversing the labeling preserves all pairwise label distances `c'(u, v) = c(u, v)`. -/
@[simp]
theorem labelDist_reverseLabeling (c : VertexLabeling V) (u v : V) :
    labelDist (reverseLabeling c) u v = labelDist c u v := by
  have hu := oneBasedLabel_bounds c u
  have hv := oneBasedLabel_bounds c v
  rw [labelDist, oneBasedLabel_reverseLabeling, oneBasedLabel_reverseLabeling, labelDist_comm,
    labelDist]
  congr 1
  omega

/-- A vertex `u` is **list-distance consistent** under `c` if `d(u, v) < d(u, w)` implies
`c(u, v) ≤ c(u, w)` for all `v, w ∈ V`. -/
def IsListDistanceConsistent (G : SimpleGraph V) (c : VertexLabeling V) (u : V) : Prop :=
  ∀ v w : V, G.dist u v < G.dist u w → labelDist c u v ≤ labelDist c u w

/-- Definitional unfolding of `IsListDistanceConsistent`. -/
theorem isListDistanceConsistent_def (G : SimpleGraph V) (c : VertexLabeling V) (u : V) :
    IsListDistanceConsistent G c u =
      (∀ v w : V, G.dist u v < G.dist u w → labelDist c u v ≤ labelDist c u w) := rfl

/-- The set `S_c(G)` of list-distance consistent vertices under `c`. -/
noncomputable def consistentSet (G : SimpleGraph V) (c : VertexLabeling V) : Finset V := by
  classical exact Finset.univ.filter (IsListDistanceConsistent G c)

/-- Membership in `consistentSet G c`. -/
@[simp]
theorem mem_consistentSet {G : SimpleGraph V} {c : VertexLabeling V} {u : V} :
    u ∈ consistentSet G c ↔ IsListDistanceConsistent G c u := by
  classical simp [consistentSet]

/-- Reversing a labeling preserves `consistentSet G c` (`Proposition 2.6(ii)`). -/
@[simp]
theorem consistentSet_reverseLabeling (G : SimpleGraph V) (c : VertexLabeling V) :
    consistentSet G (reverseLabeling c) = consistentSet G c := by
  ext u
  simp [IsListDistanceConsistent]

/-- The **list-distance consistency** `ldc(G)` is the maximum of `|S_c(G)|` over all labelings
`c : V ≃ Fin |V|`. -/
noncomputable def listDistanceConsistency (G : SimpleGraph V) : ℕ :=
  sSup (Set.range fun c : VertexLabeling V ↦ (consistentSet G c).card)

private theorem bddAbove_consistentSet_card (G : SimpleGraph V) :
    BddAbove (Set.range fun c : VertexLabeling V ↦ (consistentSet G c).card) :=
  ⟨Fintype.card V, by rintro _ ⟨c, rfl⟩; exact Finset.card_le_univ _⟩

/-- Any labeling with at least `k` consistent vertices witnesses `k ≤ listDistanceConsistency G`. -/
theorem le_listDistanceConsistency_of_card {G : SimpleGraph V} (c : VertexLabeling V) {k : ℕ}
    (hk : k ≤ (consistentSet G c).card) :
    k ≤ listDistanceConsistency G :=
  hk.trans (le_csSup (bddAbove_consistentSet_card G) ⟨c, rfl⟩)

/-- If every labeling has at most `k` consistent vertices, then `listDistanceConsistency G ≤ k`. -/
theorem listDistanceConsistency_le_of_forall {G : SimpleGraph V} {k : ℕ}
    (hk : ∀ c : VertexLabeling V, (consistentSet G c).card ≤ k) :
    listDistanceConsistency G ≤ k :=
  csSup_le ⟨_, Fintype.equivFin V, rfl⟩ (by rintro _ ⟨c, rfl⟩; exact hk c)

/-- A labeling `c` is **optimal** if `|S_c(G)| = ldc(G)`. -/
def IsOptimalLabeling (G : SimpleGraph V) (c : VertexLabeling V) : Prop :=
  (consistentSet G c).card = listDistanceConsistency G

/-- Every finite graph admits an optimal labeling. -/
theorem exists_optimalLabeling (G : SimpleGraph V) :
    ∃ c : VertexLabeling V, IsOptimalLabeling G c := by
  classical
  have hne : (Finset.univ : Finset (V ≃ Fin (Fintype.card V))).Nonempty :=
    ⟨Fintype.equivFin V, Finset.mem_univ _⟩
  obtain ⟨c, _, hcmax⟩ :=
    Finset.exists_max_image Finset.univ
      (fun c : V ≃ Fin (Fintype.card V) ↦ (consistentSet G c).card) hne
  exact ⟨c, le_antisymm (le_csSup (bddAbove_consistentSet_card G) ⟨c, rfl⟩)
    (listDistanceConsistency_le_of_forall fun c' ↦ hcmax c' (Finset.mem_univ c'))⟩

end CoreDefs

section Preliminaries

variable {V : Type*} [Fintype V]

/-- **Proposition 2.1 (`prop:equiv`)**: On a graph `G`, `u` is list-distance consistent under `c`
if and only if `c(u, w) = c(u, v) + 1` implies `d(u, v) ≤ d(u, w)` for all `v, w`. -/
theorem proposition_equiv (G : SimpleGraph V) (c : VertexLabeling V) (u : V) :
    IsListDistanceConsistent G c u ↔
      ∀ v w : V, labelDist c u w = labelDist c u v + 1 → G.dist u v ≤ G.dist u w := by
  refine ⟨fun hcons v w heq ↦ ?_, fun hstep v w hlt ↦ ?_⟩
  · by_contra hnot
    push Not at hnot
    have hle := hcons w v hnot
    omega
  · by_contra hnot
    push Not at hnot
    have hv_ne : v ≠ u := by
      intro h
      have hzero : labelDist c u v = 0 := by rw [h]; exact labelDist_self c u
      rw [hzero] at hnot
      exact absurd hnot (Nat.not_lt_zero _)
    have hv_bounds := labelDist_mem_Icc_of_ne c hv_ne
    set t := labelDist c u w
    set t' := labelDist c u v
    have hchain : ∀ k : ℕ, t + k < t' →
        ∃ x : V, labelDist c u x = t + k ∧ G.dist u w ≤ G.dist u x := by
      intro k
      induction k with
      | zero =>
        intro _
        exact ⟨w, by simp [t], le_rfl⟩
      | succ k ih =>
        intro hk
        obtain ⟨xk, hxk_dist, hxk_gdist⟩ := ih (by omega)
        obtain ⟨xk1, hxk1_dist⟩ := exists_labelDist_eq c u (j := t + k + 1)
          (by omega) (by omega)
        exact ⟨xk1, hxk1_dist, hxk_gdist.trans (hstep xk xk1 (by omega))⟩
    obtain ⟨x_prev, hx_prev_dist, hx_prev_gdist⟩ := hchain (t' - t - 1) (by omega)
    have hlast : G.dist u x_prev ≤ G.dist u v := hstep x_prev v (by omega)
    omega

/-- **Lemma 2.2 (`lem:ball`, elementwise form)**: On a connected graph `G`, `u` is list-distance
consistent under `c` if and only if for every `k ≥ 0`, every `x ∈ N^k[u]`, and every
`y ∉ N^k[u]`, we have `c(u, x) ≤ c(u, y)`. -/
theorem lemma_ball {G : SimpleGraph V} (hG : G.Connected) (c : VertexLabeling V) (u : V) :
    IsListDistanceConsistent G c u ↔
      ∀ (k : ℕ) (x y : V), x ∈ G.closedBallFinset u k → y ∉ G.closedBallFinset u k →
        labelDist c u x ≤ labelDist c u y := by
  simp only [IsListDistanceConsistent, hG.mem_closedBallFinset_iff, not_le]
  refine ⟨fun h k x y hxk hyk ↦ h x y (lt_of_le_of_lt hxk hyk), fun h v w hvw ↦ ?_⟩
  exact h (G.dist u v) v w le_rfl hvw

/-- **Lemma 2.2 (`lem:ball`, `max ≤ min` form in `WithTop ℕ`)**: `u` is list-distance consistent
under `c` if and only if for every `k ≥ 0`,
`max {c(u, x) : x ∈ N^k[u]} ≤ min {c(u, y) : y ∈ V \ N^k[u]}` with `min ∅ = ⊤`. -/
theorem lemma_ball_sup_le_inf [DecidableEq V] {G : SimpleGraph V} (hG : G.Connected)
    (c : VertexLabeling V) (u : V) :
    IsListDistanceConsistent G c u ↔
      ∀ k : ℕ,
        (((G.closedBallFinset u k).sup fun x ↦ labelDist c u x : ℕ) : WithTop ℕ) ≤
          (Finset.univ \ G.closedBallFinset u k).inf
            fun y ↦ (labelDist c u y : WithTop ℕ) := by
  rw [lemma_ball hG c u]
  refine ⟨fun h k ↦ ?_, fun h k x y hx hy ↦ ?_⟩
  · refine Finset.le_inf fun y hy ↦ ?_
    rw [Finset.mem_sdiff] at hy
    have hsup : ((G.closedBallFinset u k).sup fun x ↦ labelDist c u x) ≤ labelDist c u y :=
      Finset.sup_le fun x hx ↦ h k x y hx hy.2
    exact WithTop.coe_le_coe.mpr hsup
  · have hk := h k
    have hsup : labelDist c u x ≤ (G.closedBallFinset u k).sup fun z ↦ labelDist c u z :=
      Finset.le_sup hx
    have h1 : ((labelDist c u x : ℕ) : WithTop ℕ) ≤
        ((G.closedBallFinset u k).sup fun z ↦ labelDist c u z : ℕ) :=
      WithTop.coe_le_coe.mpr hsup
    have h2 : ((Finset.univ \ G.closedBallFinset u k).inf
        fun z ↦ (labelDist c u z : WithTop ℕ)) ≤ (labelDist c u y : WithTop ℕ) :=
      Finset.inf_le (Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩)
    exact WithTop.coe_le_coe.mp (h1.trans (hk.trans h2))

/-- **Corollary 2.3 (`cor:interval`)**: If `u` is consistent under `c` on a connected graph `G`,
then for every `k ≥ 0`, `c(N^k[u])` is an interval of consecutive integers. -/
theorem corollary_interval {G : SimpleGraph V} (hG : G.Connected) (c : VertexLabeling V) {u : V}
    (hu : IsListDistanceConsistent G c u) (k : ℕ) :
    ∃ a b : ℕ, (G.closedBallFinset u k).image (oneBasedLabel c) = Finset.Icc a b := by
  classical
  have hu_ball : u ∈ G.closedBallFinset u k := by
    rw [hG.mem_closedBallFinset_iff, SimpleGraph.dist_self]
    exact Nat.zero_le k
  have hu_mem : oneBasedLabel c u ∈ (G.closedBallFinset u k).image (oneBasedLabel c) :=
    Finset.mem_image.mpr ⟨u, hu_ball, rfl⟩
  have hne : ((G.closedBallFinset u k).image (oneBasedLabel c)).Nonempty := ⟨_, hu_mem⟩
  set A := (G.closedBallFinset u k).image (oneBasedLabel c)
  have hmin_u : A.min' hne ≤ oneBasedLabel c u := Finset.min'_le A _ hu_mem
  have hu_max : oneBasedLabel c u ≤ A.max' hne := Finset.le_max' A _ hu_mem
  refine ⟨A.min' hne, A.max' hne, ?_⟩
  ext j
  simp only [Finset.mem_Icc]
  refine ⟨fun hj ↦ ⟨Finset.min'_le A j hj, Finset.le_max' A j hj⟩, fun ⟨hmin, hmax⟩ ↦ ?_⟩
  by_contra hj_not_mem
  obtain ⟨xmin, hxmin_ball, hxmin_eq⟩ := Finset.mem_image.mp (Finset.min'_mem A hne)
  obtain ⟨xmax, hxmax_ball, hxmax_eq⟩ := Finset.mem_image.mp (Finset.max'_mem A hne)
  have hxmin_b := oneBasedLabel_bounds c xmin
  have hxmax_b := oneBasedLabel_bounds c xmax
  have h1_le_u : 1 ≤ oneBasedLabel c u := (oneBasedLabel_bounds c u).1
  have hu_le_n : oneBasedLabel c u ≤ Fintype.card V := (oneBasedLabel_bounds c u).2
  have hxmin_le_u : oneBasedLabel c xmin ≤ oneBasedLabel c u := hxmin_eq.trans_le hmin_u
  have hu_le_xmax : oneBasedLabel c u ≤ oneBasedLabel c xmax := hu_max.trans_eq hxmax_eq.symm
  have hxmin_le_j : oneBasedLabel c xmin ≤ j := hxmin_eq.trans_le hmin
  have hj_le_xmax : j ≤ oneBasedLabel c xmax := hmax.trans_eq hxmax_eq.symm
  obtain ⟨y, hy_eq⟩ := exists_oneBasedLabel_eq c (k := j) (by omega) (by omega)
  have hy_not_ball : y ∉ G.closedBallFinset u k := fun hy_ball ↦
    hj_not_mem (Finset.mem_image.mpr ⟨y, hy_ball, hy_eq⟩)
  have hball := (lemma_ball hG c u).mp hu k
  by_cases hja : oneBasedLabel c u < j
  · have h1 := hball xmax y hxmax_ball hy_not_ball
    rw [labelDist_of_le c hu_le_xmax, labelDist_of_le c (by omega), hy_eq] at h1
    have hle := (Nat.sub_le_sub_iff_right (by omega : oneBasedLabel c u ≤ j)).mp h1
    have heq_y : y = xmax :=
      oneBasedLabel_injective c (hy_eq.trans (Nat.le_antisymm hj_le_xmax hle))
    exact hy_not_ball (heq_y ▸ hxmax_ball)
  · have h1 := hball xmin y hxmin_ball hy_not_ball
    rw [labelDist_of_ge c hxmin_le_u, labelDist_of_ge c (by omega), hy_eq] at h1
    have hle := (Nat.sub_le_sub_iff_left (by omega : j ≤ oneBasedLabel c u)).mp h1
    have heq_y : y = xmin :=
      oneBasedLabel_injective c (hy_eq.trans (Nat.le_antisymm hle hxmin_le_j))
    exact hy_not_ball (heq_y ▸ hxmin_ball)

/-- Standard path labeling `v_i ↦ i` on `pathGraph n`. -/
def pathIdentityLabeling (n : ℕ) : VertexLabeling (Fin n) :=
  (finCongr (Fintype.card_fin n)).symm

/-- Distance in `pathGraph n` between `i` and `j` equals `|i - j|`. -/
theorem dist_pathGraph {n : ℕ} (i j : Fin n) :
    (pathGraph n).dist i j = Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) := by
  have h_le : ∀ a b : Fin n, a.val ≤ b.val → (pathGraph n).dist a b = b.val - a.val := by
    intro a b hab
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
    induction d generalizing a b with
    | zero =>
      have : a = b := Fin.ext (by omega)
      subst this
      simp [SimpleGraph.dist_self]
    | succ d ih =>
      have hb_pos : 0 < b.val := by omega
      let b' : Fin n := ⟨b.val - 1, by omega⟩
      have hadj : (pathGraph n).Adj b' b := by
        rw [pathGraph_adj]
        left
        dsimp [b']
        omega
      have h1 : (pathGraph n).dist a b ≤ (pathGraph n).dist a b' + 1 := by
        have hconn : (pathGraph n).Connected := connected_pathGraph.mpr (by omega)
        calc (pathGraph n).dist a b ≤ (pathGraph n).dist a b' + (pathGraph n).dist b' b :=
              hconn.dist_triangle
          _ = (pathGraph n).dist a b' + 1 := by rw [dist_eq_one_iff_adj.mpr hadj]
      have h2 : (pathGraph n).dist a b' = d := by
        rw [ih a b' (by dsimp [b']; omega) (by dsimp [b']; omega)]
        dsimp [b']
        omega
      have h3 : b.val - a.val ≤ (pathGraph n).dist a b := by
        have hwalk : ∀ (u v : Fin n) (p : (pathGraph n).Walk u v),
            Int.natAbs ((u.val : ℤ) - (v.val : ℤ)) ≤ p.length := by
          intro u v p
          induction p with
          | nil => simp
          | @cons x y z hxy q ihq =>
            rw [pathGraph_adj] at hxy
            simp only [Walk.length_cons]
            omega
        have hconn : (pathGraph n).Connected := connected_pathGraph.mpr (by omega)
        obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist a b
        have := hwalk a b p
        omega
      omega
  rcases le_total i.val j.val with hij | hji
  · rw [h_le i j hij]
    omega
  · rw [SimpleGraph.dist_comm, h_le j i hji]
    omega

/-- **Proposition 2.4 (`prop:path`)**: For every `n`, `ldc(P_n) = n`. -/
theorem proposition_path (n : ℕ) :
    listDistanceConsistency (pathGraph n) = n := by
  refine le_antisymm ?_ ?_
  · refine listDistanceConsistency_le_of_forall fun c ↦ ?_
    simpa [Fintype.card_fin] using Finset.card_le_univ (consistentSet (pathGraph n) c)
  · refine le_listDistanceConsistency_of_card (pathIdentityLabeling n) ?_
    have hall : consistentSet (pathGraph n) (pathIdentityLabeling n) = Finset.univ := by
      ext u
      simp only [mem_consistentSet, Finset.mem_univ, iff_true, IsListDistanceConsistent]
      intro v w hlt
      have hld : ∀ x y : Fin n, labelDist (pathIdentityLabeling n) x y =
          (pathGraph n).dist x y := by
        intro x y
        rw [labelDist_eq_fin_natAbs, dist_pathGraph]
        simp [pathIdentityLabeling]
      rw [hld u v, hld u w]
      exact Nat.le_of_lt hlt
    rw [hall, Finset.card_univ, Fintype.card_fin]

/-- Counterexample labeling on `pathGraph 4` (`0 - 1 - 2 - 3` corresponding to `x₂ - u - x₁ - y`):
`c(x₂) = 2`, `c(u) = 3`, `c(x₁) = 1`, `c(y) = 4`. -/
def counterexamplePath4Labeling : VertexLabeling (Fin 4) :=
  (finCongr (Fintype.card_fin 4)).symm.trans
    { toFun := ![1, 2, 0, 3]
      invFun := ![2, 0, 1, 3]
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl }

/-- **Example 2.5 (`ex:notsufficient`)**: On `P_4` (`x₂ - u - x₁ - y`), under `c(x₁) = 1`,
`c(x₂) = 2`, `c(u) = 3`, `c(y) = 4`, every closed ball image `c(N^k[u])` is an interval of
consecutive integers, yet `u` is not list-distance consistent. -/
theorem example_not_sufficient :
    (∀ k : ℕ, ∃ a b : ℕ,
      ((pathGraph 4).closedBallFinset (1 : Fin 4) k).image
        (oneBasedLabel counterexamplePath4Labeling) = Finset.Icc a b) ∧
      ¬ IsListDistanceConsistent (pathGraph 4) counterexamplePath4Labeling (1 : Fin 4) := by
  refine ⟨fun k ↦ ?_, fun hcons ↦ ?_⟩
  · have hconn : (pathGraph 4).Connected := connected_pathGraph.mpr (by decide)
    rcases lt_trichotomy k 1 with hk0 | rfl | hk2
    · interval_cases k
      have hb0 : (pathGraph 4).closedBallFinset (1 : Fin 4) 0 = {1} := by
        ext x
        rw [hconn.mem_closedBallFinset_iff, dist_pathGraph]
        fin_cases x <;> decide
      refine ⟨3, 3, ?_⟩
      rw [hb0]
      decide
    · have hb1 : (pathGraph 4).closedBallFinset (1 : Fin 4) 1 = {0, 1, 2} := by
        ext x
        rw [hconn.mem_closedBallFinset_iff, dist_pathGraph]
        fin_cases x <;> decide
      refine ⟨1, 3, ?_⟩
      rw [hb1]
      decide
    · have hb2 : (pathGraph 4).closedBallFinset (1 : Fin 4) k = Finset.univ := by
        ext x
        rw [hconn.mem_closedBallFinset_iff, dist_pathGraph]
        fin_cases x <;> simp <;> omega
      refine ⟨1, 4, ?_⟩
      rw [hb2]
      decide
  · have hlt : (pathGraph 4).dist (1 : Fin 4) 2 < (pathGraph 4).dist (1 : Fin 4) 3 := by
      rw [dist_pathGraph, dist_pathGraph]
      decide
    have hle := hcons 2 3 hlt
    have hv1 : labelDist counterexamplePath4Labeling 1 2 = 2 := by decide
    have hv2 : labelDist counterexamplePath4Labeling 1 3 = 1 := by decide
    omega

/-- **Proposition 2.6(ii) (`prop:basic`)**: Reversing `c` via `c'(x) = n + 1 - c(x)` leaves the
set of consistent vertices unchanged: `S_{c'}(G) = S_c(G)`. -/
theorem proposition_basic_reverse (G : SimpleGraph V) (c : VertexLabeling V) :
    consistentSet G (reverseLabeling c) = consistentSet G c :=
  consistentSet_reverseLabeling G c

/-- **Proposition 2.6(i) (`prop:basic`)**: Every tree `T` on at least `2` vertices satisfies
`ldc(T) ≥ 2`. -/
theorem proposition_basic_tree {T : SimpleGraph V} (hT : T.IsTree) (hcard : 2 ≤ Fintype.card V) :
    2 ≤ listDistanceConsistency T := by
  classical
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨v, _, _, hv_deg, _⟩ := hT.exists_ne_and_degree_eq_one
  obtain ⟨w, hvw, hw_uniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hv_deg
  let key : V → ℕ ×ₗ ℕ := fun x ↦ toLex (T.dist v x, (Fintype.equivFin V x).val)
  have hkey_inj : Function.Injective key := by
    intro x y hxy
    have hpair := Prod.mk.inj (ofLex.injective hxy)
    exact (Fintype.equivFin V).injective (Fin.ext hpair.2)
  let s : Finset (ℕ ×ₗ ℕ) := Finset.univ.image key
  have hs_card : s.card = Fintype.card V := by
    rw [Finset.card_image_of_injective _ hkey_inj, Finset.card_univ]
  have hrange_eq : Set.range key = (s : Set (ℕ ×ₗ ℕ)) := by
    ext z
    simp [s]
  let e : V ≃ Fin (Fintype.card V) :=
    (Equiv.ofInjective key hkey_inj).trans
      ((Equiv.subtypeEquivRight fun z ↦ by rw [hrange_eq]; rfl).trans
        (s.orderIsoOfFin hs_card).toEquiv.symm)
  have he_lt_iff : ∀ x y : V, e x < e y ↔ key x < key y := by
    intro x y
    change (s.orderIsoOfFin hs_card).symm ⟨key x, Finset.mem_image_of_mem key (Finset.mem_univ x)⟩ <
      (s.orderIsoOfFin hs_card).symm ⟨key y, Finset.mem_image_of_mem key (Finset.mem_univ y)⟩ ↔ _
    rw [OrderIso.lt_iff_lt, Subtype.mk_lt_mk]
  have hdist_v_lt : ∀ x y : V, T.dist v x < T.dist v y → e x < e y := by
    intro x y hlt
    rw [he_lt_iff]
    exact Prod.Lex.lt_iff.mpr (Or.inl hlt)
  have hv_zero : e v = ⟨0, by omega⟩ := by
    apply Fin.ext
    by_contra hne
    have hpos : (⟨0, by omega⟩ : Fin (Fintype.card V)) < e v :=
      Fin.lt_def.mpr (Nat.pos_of_ne_zero hne)
    obtain ⟨x, hx⟩ := e.surjective ⟨0, by omega⟩
    rw [← hx, he_lt_iff] at hpos
    have hdx : T.dist v x ≤ T.dist v v := (Prod.Lex.le_iff.mp (le_of_lt hpos)).elim
      (fun h ↦ le_of_lt h) (fun h ↦ le_of_eq h.1)
    rw [SimpleGraph.dist_self, SimpleGraph.dist_comm] at hdx
    have hxv : x = v := (hT.connected.dist_eq_zero_iff).mp (Nat.le_zero.mp hdx)
    rw [hxv] at hpos
    exact lt_irrefl _ hpos
  have hw_one : e w = ⟨1, by omega⟩ := by
    apply Fin.ext
    have hne0 : (e w).val ≠ 0 := by
      intro h0
      have : e w = e v := Fin.ext (h0.trans (congrArg Fin.val hv_zero).symm)
      exact (T.ne_of_adj hvw).symm (e.injective this)
    have hpos_w : 0 < (e w).val := Nat.pos_of_ne_zero hne0
    by_contra hne1
    change (e w).val ≠ 1 at hne1
    have hgt1 : 1 < (e w).val := by omega
    have hgt : (⟨1, by omega⟩ : Fin (Fintype.card V)) < e w := hgt1
    obtain ⟨x, hx⟩ := e.surjective ⟨1, by omega⟩
    have hxv : x ≠ v := by
      intro h
      rw [h, hv_zero] at hx
      have := congrArg Fin.val hx
      dsimp only at this
      omega
    have hxw : x ≠ w := by
      intro h
      rw [h] at hx
      have := congrArg Fin.val hx
      dsimp only at this
      omega
    rw [← hx, he_lt_iff] at hgt
    have hdx_le : T.dist v x ≤ T.dist v w := (Prod.Lex.le_iff.mp (le_of_lt hgt)).elim
      (fun h ↦ le_of_lt h) (fun h ↦ le_of_eq h.1)
    rw [dist_eq_one_iff_adj.mpr hvw] at hdx_le
    have hdx_pos : 0 < T.dist v x := hT.connected.pos_dist_of_ne hxv.symm
    have hdx_eq1 : T.dist v x = 1 := by omega
    exact hxw (hw_uniq x (dist_eq_one_iff_adj.mp hdx_eq1))
  have hv_cons : IsListDistanceConsistent T e v := by
    intro x y hxy
    have hex_lt : e x < e y := hdist_v_lt x y hxy
    rw [labelDist_of_le e (by simp [oneBasedLabel, hv_zero]),
      labelDist_of_le e (by simp [oneBasedLabel, hv_zero])]
    simp only [oneBasedLabel, hv_zero]
    have : (e x).val < (e y).val := hex_lt
    omega
  have hdist_vw_add : ∀ x : V, x ≠ v → T.dist v x = 1 + T.dist w x := by
    intro x hxv
    have hp_path : (hT.uniquePath v x).IsPath := hT.uniquePath_isPath v x
    have hp_len : (hT.uniquePath v x).length = T.dist v x := hT.uniquePath_length_eq_dist v x
    generalize hp_eq : hT.uniquePath v x = hp at hp_path hp_len
    cases hp with
    | nil => exact absurd rfl hxv
    | @cons _ u _ hvu q =>
      have huw : u = w := hw_uniq u hvu
      have hq_path : q.IsPath := hp_path.of_cons
      calc T.dist v x = (Walk.cons hvu q).length := hp_len.symm
        _ = 1 + q.length := by simp [Nat.add_comm]
        _ = 1 + T.dist u x := by rw [hT.uniquePath_eq_of_isPath hq_path,
              hT.uniquePath_length_eq_dist u x]
        _ = 1 + T.dist w x := by rw [huw]
  have hw_cons : IsListDistanceConsistent T e w := by
    intro x y hxy
    by_cases hxw : x = w
    · rw [hxw]; simp
    by_cases hyw : y = w
    · rw [hyw, SimpleGraph.dist_self] at hxy; omega
    by_cases hxv : x = v
    · have hyv : y ≠ v := by
        intro h
        rw [hxv, h] at hxy
        exact lt_irrefl _ hxy
      rw [hxv, SimpleGraph.dist_comm, dist_eq_one_iff_adj.mpr hvw] at hxy
      have hdy3 : 3 ≤ T.dist v y := by
        have := hdist_vw_add y hyv
        omega
      have hey2 : 2 ≤ (e y).val := by
        by_contra hlt2
        have hle1 : (e y).val ≤ 1 := by omega
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
        · exact hyv (e.injective (Fin.ext (h0.trans (congrArg Fin.val hv_zero).symm)))
        · exact hyw (e.injective (Fin.ext (h1.trans (congrArg Fin.val hw_one).symm)))
      rw [hxv, labelDist_of_ge e (by simp [oneBasedLabel, hv_zero, hw_one]),
        labelDist_of_le e (by simp [oneBasedLabel, hw_one]; omega)]
      simp only [oneBasedLabel, hv_zero, hw_one]
      omega
    by_cases hyv : y = v
    · rw [hyv, dist_eq_one_iff_adj.mpr hvw.symm] at hxy
      have := hT.connected.pos_dist_of_ne (Ne.symm hxw)
      omega
    have hdx_lt : T.dist v x < T.dist v y := by
      have hx_eq := hdist_vw_add x hxv
      have hy_eq := hdist_vw_add y hyv
      omega
    have hex_lt : e x < e y := hdist_v_lt x y hdx_lt
    have hex2 : 2 ≤ (e x).val := by
      by_contra hlt2
      have hle1 : (e x).val ≤ 1 := by omega
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
      · exact hxv (e.injective (Fin.ext (h0.trans (congrArg Fin.val hv_zero).symm)))
      · exact hxw (e.injective (Fin.ext (h1.trans (congrArg Fin.val hw_one).symm)))
    rw [labelDist_of_le e (by simp [oneBasedLabel, hw_one]; omega),
      labelDist_of_le e (by simp [oneBasedLabel, hw_one]; omega)]
    simp only [oneBasedLabel, hw_one]
    have : (e x).val < (e y).val := hex_lt
    omega
  refine le_listDistanceConsistency_of_card e ?_
  have hsub : ({v, w} : Finset V) ⊆ consistentSet T e := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [mem_consistentSet]
    rcases hx with rfl | rfl
    · exact hv_cons
    · exact hw_cons
  calc 2 = ({v, w} : Finset V).card := (Finset.card_pair (T.ne_of_adj hvw)).symm
    _ ≤ (consistentSet T e).card := Finset.card_le_card hsub

end Preliminaries

end Papers.arxiv_2609_03803
