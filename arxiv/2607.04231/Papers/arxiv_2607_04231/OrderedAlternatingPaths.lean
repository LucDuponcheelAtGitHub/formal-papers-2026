module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Thu Hang, Nguyen Thi Thanh Tam,
   Thanh Vu, "Ordered alternating paths and the depth of symbolic powers of cover ideals of
   graphs", arXiv:2607.04231v1, https://arxiv.org/abs/2607.04231v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.InducedMatching
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
public import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
public import Mathlib.Data.ENat.Lattice
public import Papers.arxiv_2607_04231.AlternatingWalks

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FinCases
import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Admissible Walks, Admissible Subgraphs, and Ordered-Matching Bounds

This module builds on `Papers.arxiv_2607_04231.AlternatingWalks` to formalize $M$-admissible
walks, the invariants $\ell_0(M)$ and $\ell_1(M)$, $t$-admissible subgraphs, the main structural
lemmas linking induced matchings of admissible subgraphs to ordered matchings and $\ell(M)$ bounds,
and the forest-matching ordering theorem from
`Depth_Powers_Cover_Tree.tex` (`arXiv:2607.04231v1`), in Lean with
standard Lean axioms.

## Main declarations

- **Admissible walks and length decomposition (Definitions 2.3–2.4, Lemma 2.5)**:
  `IsBetweenUV`, `IsAdmissibleWalk`, `admissibleLengthAt`, `orderedL0`, `orderedL1`, and
  `alternatingLength_eq_max_orderedL0_orderedL1`.
- **Admissible subgraphs and structural lemmas (Definition 2.6, Lemmas 2.8–2.11)**:
  `admissibleGraph`, `IsAdmissibleSubgraph`,
  `IsInducedMatching.isOrderedMatching_of_isAdmissibleSubgraph`,
  `IsInducedMatching.isOrderedMatching_of_isAdmissibleSubgraph_set`,
  `IsInducedMatching.alternatingLength_le_of_isAdmissibleSubgraph`,
  `IsInducedMatching.alternatingLength_le_of_isAdmissibleSubgraph_set`,
  `isAdmissibleSubgraph_of_isOrderedMatching_alternatingLength_le`,
  `IsAcyclic.isOrderedMatching_of_isMatchingSet_finset`,
  `IsAcyclic.isOrderedMatching_of_isMatchingSet`.
- **Counterexample and witnesses**: `exists_literalAlternatingWalk_length_two_pathGraph_three`,
  ordered matching witnesses on `pathGraph 4`, and separation values for
  `orderedAlternatingNumber` on `pathGraph 4`.

## Source correspondence

Corresponds to `Depth_Powers_Cover_Tree.tex`
(`arXiv:2607.04231v1`):

- **Definitions 2.3–2.4**: `IsAdmissibleWalk`, `admissibleLengthAt`, `orderedL0`, `orderedL1`.
- **Lemma 2.5**: `alternatingLength_eq_max_orderedL0_orderedL1`.
- **Definition 2.6**: `admissibleGraph`, `IsAdmissibleSubgraph`.
- **Lemma 2.8**:
  `IsInducedMatching.isOrderedMatching_of_isAdmissibleSubgraph`,
  `IsInducedMatching.isOrderedMatching_of_isAdmissibleSubgraph_set`.
- **Lemma 2.9**:
  `IsInducedMatching.alternatingLength_le_of_isAdmissibleSubgraph`,
  `IsInducedMatching.alternatingLength_le_of_isAdmissibleSubgraph_set`.
- **Lemma 2.10**:
  `isAdmissibleSubgraph_of_isOrderedMatching_alternatingLength_le`.
- **Lemma 2.11**:
  `IsAcyclic.isOrderedMatching_of_isMatchingSet_finset`,
  `IsAcyclic.isOrderedMatching_of_isMatchingSet`.

## Formalization Notes

In `Depth_Powers_Cover_Tree.tex` (`arXiv:2607.04231v1`), Definition 1.2 describes an $M$-alternating
path as a path whose edges alternately belong to $M$ and $E(G) \setminus M$, omitting the
standard convention from `[BHHT, Lemma 1.11]` that the first and last edges must belong to $M$.
Under the literal wording (`IsLiteralAlternatingWalk`), for $G = P_3$ (`pathGraph 3`) and the
ordered matching $M = \{\{0, 1\}\}$, the path $0 - 1 - 2$ has length $2$, contradicting
Lemma 2.5 (`Depth_Powers_Cover_Tree.tex:251–253`, where $\max(\ell_0(M), \ell_1(M)) = 1$) and giving
$\alpha_1(P_3) = 0$ instead of $\alpha_1(P_3) = 1$ (see
`exists_literalAlternatingWalk_length_two_pathGraph_three`). Requiring both end-edges to belong
to $M$ (`IsAlternatingWalk`) restores Lemma 2.5 and all subsequent results.
-/

public section

namespace Papers.arxiv_2607_04231

open SimpleGraph

/-! ### 1. Admissible Walks, `orderedL0`, `orderedL1`, and Lemma `lem_length` -/

section AdmissibleWalks

variable {V : Type*} {G : SimpleGraph V} {r : ℕ}

/-- An edge `e : Sym2 V` is **between `A` and `B`** (for an ordered matching presentation `P`)
if it has one endpoint in `Set.range P.u` and one endpoint in `Set.range P.v`. -/
@[expose] def IsBetweenUV (P : OrderedMatchingPresentation G r) (e : Sym2 V) : Prop :=
  (∃ a ∈ Set.range P.u, a ∈ e) ∧ (∃ b ∈ Set.range P.v, b ∈ e)

lemma isBetweenUV_def (P : OrderedMatchingPresentation G r) (e : Sym2 V) :
    IsBetweenUV P e = ((∃ a ∈ Set.range P.u, a ∈ e) ∧ (∃ b ∈ Set.range P.v, b ∈ e)) := rfl

@[simp, grind =]
lemma isBetweenUV_iff (P : OrderedMatchingPresentation G r) (e : Sym2 V) :
    IsBetweenUV P e ↔ ∃ i j : Fin r, e = s(P.u i, P.v j) := by
  constructor
  · rintro ⟨⟨a, ⟨i, rfl⟩, ha⟩, ⟨b, ⟨j, rfl⟩, hb⟩⟩
    refine ⟨i, j, ?_⟩
    induction e using Sym2.ind with
    | _ x y =>
      rcases Sym2.mem_iff.mp ha with hax | hay <;>
        rcases Sym2.mem_iff.mp hb with hbx | hby
      · exact absurd (hax.trans hbx.symm) (P.disjoint_uv i j)
      · rw [← hax, ← hby]
      · rw [← hay, ← hbx, Sym2.eq_swap]
      · exact absurd (hay.trans hby.symm) (P.disjoint_uv i j)
  · rintro ⟨i, j, rfl⟩
    exact ⟨⟨P.u i, ⟨i, rfl⟩, Sym2.mem_mk_left _ _⟩, ⟨P.v j, ⟨j, rfl⟩, Sym2.mem_mk_right _ _⟩⟩

lemma isBetweenUV_of_mem_edgeSet {P : OrderedMatchingPresentation G r} {e : Sym2 V}
    (he : e ∈ P.edgeSet) : IsBetweenUV P e := by
  obtain ⟨i, rfl⟩ := he
  exact (isBetweenUV_iff P _).mpr ⟨i, i, rfl⟩

/-- An **$M$-admissible walk** for `v` (with respect to an ordered matching presentation `P`) is
an alternating walk starting at `v` every edge of which has one endpoint in `Set.range P.u` and
one endpoint in `Set.range P.v`. -/
@[expose]
def IsAdmissibleWalk (P : OrderedMatchingPresentation G r) {v y : V} (p : G.Walk v y) : Prop :=
  IsAlternatingWalk G P.edgeSet p ∧ ∀ e ∈ p.edges, IsBetweenUV P e

lemma isAdmissibleWalk_def (P : OrderedMatchingPresentation G r) {v y : V} (p : G.Walk v y) :
    IsAdmissibleWalk P p = (IsAlternatingWalk G P.edgeSet p ∧ ∀ e ∈ p.edges, IsBetweenUV P e) := rfl

@[grind =]
lemma isAdmissibleWalk_iff (P : OrderedMatchingPresentation G r) {v y : V} (p : G.Walk v y) :
    IsAdmissibleWalk P p ↔ IsAlternatingWalk G P.edgeSet p ∧ ∀ e ∈ p.edges, IsBetweenUV P e :=
  Iff.rfl

@[simp]
lemma isAdmissibleWalk_copy (P : OrderedMatchingPresentation G r) {v y v' y' : V}
    (p : G.Walk v y) (hv : v = v') (hy : y = y') :
    IsAdmissibleWalk P (p.copy hv hy) ↔ IsAdmissibleWalk P p := by
  subst hv hy; rfl

/-- The single matching edge `P.v i — P.u i` is an admissible walk for `P.v i`. -/
lemma IsAdmissibleWalk.of_idx (P : OrderedMatchingPresentation G r) (i : Fin r) :
    IsAdmissibleWalk P (P.adj i).symm.toWalk := by
  refine ⟨IsAlternatingWalk.toWalk (P.adj i).symm
      (by rw [Sym2.eq_swap]; exact P.edge_mem_edgeSet i), fun e he ↦ ?_⟩
  simp only [Adj.edges_toWalk, List.mem_singleton] at he
  subst he
  exact isBetweenUV_of_mem_edgeSet (by rw [Sym2.eq_swap]; exact P.edge_mem_edgeSet i)

/-- Prepending `P.v i — P.u i — P.v j` across a non-matching edge `G.Adj (P.u i) (P.v j)` to an
admissible walk starting at `P.v j` yields an admissible walk starting at `P.v i`. -/
lemma IsAdmissibleWalk.cons_cons {P : OrderedMatchingPresentation G r} {i j : Fin r}
    (hadj : G.Adj (P.u i) (P.v j)) (hnot : s(P.u i, P.v j) ∉ P.edgeSet) {y : V}
    {q : G.Walk (P.v j) y} (hq : IsAdmissibleWalk P q) :
    IsAdmissibleWalk P (Walk.cons (P.adj i).symm (Walk.cons hadj q)) := by
  refine ⟨IsAlternatingWalk.cons_cons (P.adj i).symm hadj
    (by rw [Sym2.eq_swap]; exact P.edge_mem_edgeSet i) hnot hq.1, fun e he ↦ ?_⟩
  simp only [Walk.edges_cons, List.mem_cons] at he
  rcases he with rfl | rfl | heq
  · exact (isBetweenUV_iff P _).mpr ⟨i, i, Sym2.eq_swap⟩
  · exact (isBetweenUV_iff P _).mpr ⟨i, j, rfl⟩
  · exact hq.2 e heq

lemma IsAdmissibleWalk.drop_even {P : OrderedMatchingPresentation G r} {v y : V}
    {p : G.Walk v y} (hp : IsAdmissibleWalk P p) {m : ℕ} (hmev : Even m) (hlt : m < p.length) :
    IsAdmissibleWalk P (p.drop m) :=
  ⟨hp.1.drop_even hmev hlt, fun e he ↦ hp.2 e (by
    rw [Walk.edges_drop] at he; exact List.mem_of_mem_drop he)⟩

private lemma alternatingWalk_v_step0 (P : OrderedMatchingPresentation G r) {i : Fin r} {y : V}
    {p : G.Walk (P.v i) y} (hp : IsAlternatingWalk G P.edgeSet p) :
    0 < p.length ∧ p.getVert 1 = P.u i := by
  have hodd := (isAlternatingWalk_iff_odd_length p).mp hp
  have hpos : 0 < p.length := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hodd
  have hlen_e : p.edges.length = p.length := p.length_edges
  have he0 : p.edges[0]'(by omega) ∈ P.edgeSet := (hodd.2 0 (by omega)).mpr Even.zero
  have h0' : s(P.v i, p.getVert 1) ∈ P.edgeSet := by
    have h0eq : s(P.v i, p.getVert 1) = p.edges[0]'(by omega) := by
      simpa [Walk.getVert_zero] using (p.getElem_edges (i := 0) (by omega)).symm
    rw [h0eq]; exact he0
  rcases Sym2.eq_iff.mp (P.v_mem_edgeSet_eq h0' (Sym2.mem_mk_left _ _)) with ⟨hvu, _⟩ | ⟨_, hvu⟩
  · exact absurd hvu.symm (P.disjoint_uv i i)
  · exact ⟨hpos, hvu⟩

private lemma admissibleWalk_v_step1 (P : OrderedMatchingPresentation G r) {i : Fin r} {y : V}
    {p : G.Walk (P.v i) y} (hp : IsAdmissibleWalk P p) (hge : 2 ≤ p.length) :
    3 ≤ p.length ∧ p.getVert 1 = P.u i ∧
      ∃ (j : Fin r) (h2 : p.getVert 2 = P.v j),
        G.Adj (P.u i) (P.v j) ∧ s(P.u i, P.v j) ∉ P.edgeSet ∧ i < j ∧
          IsAdmissibleWalk P ((p.drop 2).copy h2 rfl) := by
  have hodd := (isAlternatingWalk_iff_odd_length p).mp hp.1
  have h3 : 3 ≤ p.length := by obtain ⟨k, hk⟩ := hodd.1; omega
  have hv1 := (alternatingWalk_v_step0 P hp.1).2
  have hlen_e : p.edges.length = p.length := p.length_edges
  have he1_not : p.edges[1]'(by omega) ∉ P.edgeSet :=
    (hodd.2 1 (by omega)).not.mpr (by decide : ¬ Even 1)
  have he1_bet : IsBetweenUV P (p.edges[1]'(by omega)) :=
    hp.2 _ (List.getElem_mem (by omega))
  rw [p.getElem_edges (i := 1) (by omega), hv1] at he1_not he1_bet
  obtain ⟨_, ⟨b, ⟨j, hj⟩, hb⟩⟩ := he1_bet
  have hv2 : p.getVert 2 = P.v j := by
    rcases Sym2.mem_iff.mp hb with h | h
    · exact absurd (hj.trans h) (P.disjoint_uv i j).symm
    · exact h.symm.trans hj.symm
  have hadj12 : G.Adj (P.u i) (P.v j) := hv1 ▸ hv2 ▸ p.adj_getVert_succ (by omega)
  have hnot_ij : s(P.u i, P.v j) ∉ P.edgeSet := by rwa [← hv2]
  refine ⟨h3, hv1, j, hv2, hadj12, hnot_ij, P.lt_of_adj_u_v_notMem hadj12 hnot_ij, ?_⟩
  rw [isAdmissibleWalk_copy]
  exact hp.drop_even (by decide : Even 2) (by omega)

/-- Every $M$-alternating walk starting in the partner set `Set.range P.v` is automatically
admissible. -/
lemma isAdmissibleWalk_of_isAlternatingWalk_v {P : OrderedMatchingPresentation G r} :
    ∀ (n : ℕ) {i : Fin r} {y : V} (p : G.Walk (P.v i) y),
      p.length = n → IsAlternatingWalk G P.edgeSet p → IsAdmissibleWalk P p := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro i y p hlen hp
    have hodd := (isAlternatingWalk_iff_odd_length p).mp hp
    obtain ⟨hpos, hv1⟩ := alternatingWalk_v_step0 P hp
    have hlen_e : p.edges.length = p.length := p.length_edges
    have he0_bet : IsBetweenUV P (p.edges[0]'(by omega)) :=
      isBetweenUV_of_mem_edgeSet ((hodd.2 0 (by omega)).mpr Even.zero)
    rcases Nat.lt_or_ge p.length 2 with hlt2 | hge2
    · have hlen1 : p.length = 1 := by omega
      refine ⟨hp, fun e he ↦ ?_⟩
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp he
      have hk0 : k = 0 := by omega
      subst hk0; exact he0_bet
    · have hlen3 : 3 ≤ p.length := by obtain ⟨k, hk⟩ := hodd.1; omega
      have h2' : s(p.getVert 2, p.getVert 3) ∈ P.edgeSet := by
        rw [← p.getElem_edges (i := 2) (by omega)]
        exact (hodd.2 2 (by omega)).mpr (by decide : Even 2)
      rw [P.mem_edgeSet_iff] at h2'
      obtain ⟨k₂, hk₂⟩ := h2'
      have hv2_mem : p.getVert 2 ∈ Set.range P.u ∪ Set.range P.v := by
        have hmem : p.getVert 2 ∈ s(P.u k₂, P.v k₂) := by
          rw [← hk₂]; exact Sym2.mem_mk_left _ _
        rcases Sym2.mem_iff.mp hmem with h | h
        · exact Or.inl ⟨k₂, h.symm⟩
        · exact Or.inr ⟨k₂, h.symm⟩
      have hadj12 : G.Adj (P.u i) (p.getVert 2) := hv1 ▸ p.adj_getVert_succ (by omega)
      have hv2_v : p.getVert 2 ∈ Set.range P.v := by
        rcases hv2_mem with ⟨j, hj⟩ | hv2_v
        · exact absurd (hj ▸ hadj12) (P.not_adj_u_u i j)
        · exact hv2_v
      obtain ⟨j, hj⟩ := hv2_v
      have hp_drop : IsAlternatingWalk G P.edgeSet ((p.drop 2).copy hj.symm rfl) := by
        rw [isAlternatingWalk_copy]; exact hp.drop_even (by decide : Even 2) (by omega)
      have hadm_drop := ih (p.length - 2) (by omega) ((p.drop 2).copy hj.symm rfl) (by simp) hp_drop
      have he1_bet : IsBetweenUV P (p.edges[1]'(by omega)) := by
        rw [p.getElem_edges (i := 1) (by omega), hv1, ← hj]
        exact (isBetweenUV_iff P _).mpr ⟨i, j, rfl⟩
      refine ⟨hp, fun e he ↦ ?_⟩
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp he
      cases idx with
      | zero => exact he0_bet
      | succ idx' =>
        cases idx' with
        | zero => exact he1_bet
        | succ m =>
          have hm_drop : m < ((p.drop 2).copy hj.symm rfl).edges.length := by
            rw [Walk.edges_copy, Walk.edges_drop, List.length_drop]; omega
          have hedge_eq : p.edges[m + 2] = ((p.drop 2).copy hj.symm rfl).edges[m] := by
            simp [Walk.edges_drop, List.getElem_drop, add_comm]
          rw [hedge_eq]
          exact hadm_drop.2 _ (List.getElem_mem hm_drop)

/-- Any admissible walk starting at `P.v i` has length at most `2 * (r - i.val) - 1`. -/
lemma IsAdmissibleWalk.length_le_of_v {P : OrderedMatchingPresentation G r} :
    ∀ (n : ℕ) {i : Fin r} {y : V} (p : G.Walk (P.v i) y),
      p.length = n → IsAdmissibleWalk P p → p.length ≤ 2 * (r - i.val) - 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro i y p hlen hp
    rcases Nat.lt_or_ge p.length 2 with hlt2 | hge2
    · have hodd := (isAlternatingWalk_iff_odd_length p).mp hp.1
      have hlen1 : p.length = 1 := by obtain ⟨k, hk⟩ := hodd.1; omega
      have hi : 1 ≤ r - i.val := by omega
      omega
    · obtain ⟨h3, _, j, h2, _, _, hij, hp_drop⟩ := admissibleWalk_v_step1 P hp hge2
      have hsub := ih (p.length - 2) (by omega) ((p.drop 2).copy h2 rfl) (by simp) hp_drop
      rw [Walk.length_copy, Walk.drop_length] at hsub
      have hij_val : i.val < j.val := hij
      have hjr : j.val < r := j.isLt
      omega

/-- Any admissible walk starting at `P.u i` has length at most `2 * i.val + 1`. -/
lemma IsAdmissibleWalk.length_le_of_u {P : OrderedMatchingPresentation G r} :
    ∀ (n : ℕ) {i : Fin r} {y : V} (p : G.Walk (P.u i) y),
      p.length = n → IsAdmissibleWalk P p → p.length ≤ 2 * i.val + 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro i y p hlen hp
    have hodd := (isAlternatingWalk_iff_odd_length p).mp hp.1
    rcases Nat.lt_or_ge p.length 2 with hlt2 | hge2
    · have hlen1 : p.length = 1 := by obtain ⟨k, hk⟩ := hodd.1; omega
      omega
    · have hlen3 : 3 ≤ p.length := by obtain ⟨k, hk⟩ := hodd.1; omega
      have hlen_e : p.edges.length = p.length := p.length_edges
      have he0 : p.edges[0]'(by omega) ∈ P.edgeSet := (hodd.2 0 (by omega)).mpr Even.zero
      have h0' : s(P.u i, p.getVert 1) ∈ P.edgeSet := by
        have h0eq : s(P.u i, p.getVert 1) = p.edges[0]'(by omega) := by
          simpa [Walk.getVert_zero] using (p.getElem_edges (i := 0) (by omega)).symm
        rw [h0eq]; exact he0
      have hv1 : p.getVert 1 = P.v i := by
        rcases Sym2.eq_iff.mp (P.u_mem_edgeSet_eq h0' (Sym2.mem_mk_left _ _)) with
          ⟨_, huv⟩ | ⟨huv, _⟩
        · exact huv
        · exact absurd huv (P.disjoint_uv i i)
      have he1_not : p.edges[1]'(by omega) ∉ P.edgeSet :=
        (hodd.2 1 (by omega)).not.mpr (by decide : ¬ Even 1)
      have he1_bet : IsBetweenUV P (p.edges[1]'(by omega)) :=
        hp.2 _ (List.getElem_mem (by omega))
      rw [p.getElem_edges (i := 1) (by omega), hv1] at he1_not he1_bet
      obtain ⟨⟨a, ⟨j, hj⟩, ha⟩, _⟩ := he1_bet
      have hav2 : p.getVert 2 = P.u j := by
        rcases Sym2.mem_iff.mp ha with h | h
        · exact absurd (hj.trans h) (P.disjoint_uv j i)
        · exact h.symm.trans hj.symm
      have hadj21 : G.Adj (P.u j) (P.v i) :=
        (hav2 ▸ hv1 ▸ p.adj_getVert_succ (by omega)).symm
      have hnot_ji : s(P.u j, P.v i) ∉ P.edgeSet := by
        rw [Sym2.eq_swap, ← hav2]; exact he1_not
      have hji : j < i := P.lt_of_adj_u_v_notMem hadj21 hnot_ji
      have hp_drop : IsAdmissibleWalk P ((p.drop 2).copy hav2 rfl) := by
        rw [isAdmissibleWalk_copy]; exact hp.drop_even (by decide : Even 2) (by omega)
      have hsub := ih (p.length - 2) (by omega) ((p.drop 2).copy hav2 rfl) (by simp) hp_drop
      rw [Walk.length_copy, Walk.drop_length] at hsub
      have hji_val : j.val < i.val := hji
      omega

/-- Every admissible walk with respect to `P : OrderedMatchingPresentation G r` has length at most
`2 * r`. -/
lemma IsAdmissibleWalk.length_le {P : OrderedMatchingPresentation G r} {v y : V}
    {p : G.Walk v y} (hp : IsAdmissibleWalk P p) : p.length ≤ 2 * r := by
  have hodd := (isAlternatingWalk_iff_odd_length p).mp hp.1
  have hpos : 0 < p.length := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hodd
  have hlen_e : p.edges.length = p.length := p.length_edges
  have he0 : p.edges[0]'(by omega) ∈ P.edgeSet := (hodd.2 0 (by omega)).mpr Even.zero
  have h0' : s(v, p.getVert 1) ∈ P.edgeSet := by
    have h0eq : s(v, p.getVert 1) = p.edges[0]'(by omega) := by
      simpa [Walk.getVert_zero] using (p.getElem_edges (i := 0) (by omega)).symm
    rw [h0eq]; exact he0
  rw [P.mem_edgeSet_iff] at h0'
  obtain ⟨i, hi⟩ := h0'
  have hv_mem : v ∈ s(P.u i, P.v i) := by rw [← hi]; exact Sym2.mem_mk_left _ _
  rcases Sym2.mem_iff.mp hv_mem with hvu | hvv
  · have hle := IsAdmissibleWalk.length_le_of_u p.length (p.copy hvu rfl) (by simp) (by simpa)
    rw [Walk.length_copy] at hle; have := i.isLt; omega
  · have hle := IsAdmissibleWalk.length_le_of_v p.length (p.copy hvv rfl) (by simp) (by simpa)
    rw [Walk.length_copy] at hle; have := i.isLt; omega

/-- The maximum length $\ell(v)$ of an $M$-admissible walk starting at `v` (`0` if none exists). -/
@[expose] noncomputable def admissibleLengthAt (P : OrderedMatchingPresentation G r) (v : V) : ℕ :=
  sSup {n : ℕ | ∃ (y : V) (p : G.Walk v y), IsAdmissibleWalk P p ∧ p.length = n}

lemma admissibleLengthAt_def (P : OrderedMatchingPresentation G r) (v : V) :
    admissibleLengthAt P v =
      sSup {n : ℕ | ∃ (y : V) (p : G.Walk v y), IsAdmissibleWalk P p ∧ p.length = n} := rfl

lemma admissibleLengthAt_bddAbove (P : OrderedMatchingPresentation G r) (v : V) :
    BddAbove {n : ℕ | ∃ (y : V) (p : G.Walk v y), IsAdmissibleWalk P p ∧ p.length = n} :=
  ⟨2 * r, fun _ ⟨_, _, hp, hn⟩ ↦ hn ▸ hp.length_le⟩

lemma length_le_admissibleLengthAt {P : OrderedMatchingPresentation G r} {v y : V}
    {p : G.Walk v y} (hp : IsAdmissibleWalk P p) : p.length ≤ admissibleLengthAt P v :=
  le_csSup (admissibleLengthAt_bddAbove P v) ⟨y, p, hp, rfl⟩

lemma admissibleLengthAt_le_iff {P : OrderedMatchingPresentation G r} {v : V} {m : ℕ} :
    admissibleLengthAt P v ≤ m ↔
      ∀ ⦃y : V⦄ (p : G.Walk v y), IsAdmissibleWalk P p → p.length ≤ m := by
  constructor
  · intro h y p hp; exact (length_le_admissibleLengthAt hp).trans h
  · intro h
    by_cases hne :
        {n : ℕ | ∃ (y : V) (p : G.Walk v y), IsAdmissibleWalk P p ∧ p.length = n}.Nonempty
    · exact csSup_le hne fun n ⟨y, p, hp, hn⟩ ↦ hn ▸ h p hp
    · rw [Set.not_nonempty_iff_eq_empty] at hne; simp [admissibleLengthAt, hne]

lemma one_le_admissibleLengthAt_v (P : OrderedMatchingPresentation G r) (i : Fin r) :
    1 ≤ admissibleLengthAt P (P.v i) := by
  simpa using length_le_admissibleLengthAt (IsAdmissibleWalk.of_idx P i)

lemma exists_isAdmissibleWalk_length_eq_v (P : OrderedMatchingPresentation G r) (i : Fin r) :
    ∃ (y : V) (p : G.Walk (P.v i) y),
      IsAdmissibleWalk P p ∧ p.length = admissibleLengthAt P (P.v i) := by
  have hmem := Nat.sSup_mem
    (s := {n : ℕ | ∃ (y : V) (p : G.Walk (P.v i) y), IsAdmissibleWalk P p ∧ p.length = n})
    ⟨1, P.u i, (P.adj i).symm.toWalk, IsAdmissibleWalk.of_idx P i, by simp⟩
    (admissibleLengthAt_bddAbove P (P.v i))
  simpa [admissibleLengthAt] using hmem

lemma odd_admissibleLengthAt_v (P : OrderedMatchingPresentation G r) (i : Fin r) :
    Odd (admissibleLengthAt P (P.v i)) := by
  obtain ⟨y, p, hp, hlen⟩ := exists_isAdmissibleWalk_length_eq_v P i
  rw [← hlen]; exact ((isAlternatingWalk_iff_odd_length p).mp hp.1).1

/-- The invariant $\ell_0(M) = \max\{\ell(v) \mid v \in B\}$. -/
@[expose] noncomputable def orderedL0 (P : OrderedMatchingPresentation G r) : ℕ :=
  Finset.univ.sup fun i : Fin r ↦ admissibleLengthAt P (P.v i)

lemma orderedL0_def (P : OrderedMatchingPresentation G r) :
    orderedL0 P = Finset.univ.sup fun i : Fin r ↦ admissibleLengthAt P (P.v i) := rfl

lemma admissibleLengthAt_le_orderedL0 (P : OrderedMatchingPresentation G r) (i : Fin r) :
    admissibleLengthAt P (P.v i) ≤ orderedL0 P :=
  Finset.le_sup (f := fun i : Fin r ↦ admissibleLengthAt P (P.v i)) (Finset.mem_univ i)

lemma orderedL0_le_iff {P : OrderedMatchingPresentation G r} {m : ℕ} :
    orderedL0 P ≤ m ↔ ∀ i : Fin r, admissibleLengthAt P (P.v i) ≤ m := by
  simp [orderedL0]

/-- The invariant $\ell_1(M) = \max\{\ell(u) + \ell(v) + 1 \mid \{u, v\} \in E(G[B])\}$
(`0` when `B = Set.range P.v` is independent in `G`). -/
@[expose] noncomputable def orderedL1 (P : OrderedMatchingPresentation G r) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Fin r × Fin r)).filter
    fun ij ↦ G.Adj (P.v ij.1) (P.v ij.2)).sup
      fun ij ↦ admissibleLengthAt P (P.v ij.1) + admissibleLengthAt P (P.v ij.2) + 1

lemma orderedL1_def (P : OrderedMatchingPresentation G r) :
    orderedL1 P =
      by
        classical
        exact ((Finset.univ : Finset (Fin r × Fin r)).filter
          fun ij ↦ G.Adj (P.v ij.1) (P.v ij.2)).sup
            fun ij ↦ admissibleLengthAt P (P.v ij.1) + admissibleLengthAt P (P.v ij.2) + 1 := rfl

lemma add_le_orderedL1 {P : OrderedMatchingPresentation G r} {i j : Fin r}
    (hadj : G.Adj (P.v i) (P.v j)) :
    admissibleLengthAt P (P.v i) + admissibleLengthAt P (P.v j) + 1 ≤ orderedL1 P := by
  classical
  rw [orderedL1_def]
  exact Finset.le_sup
    (f := fun ij : Fin r × Fin r ↦
      admissibleLengthAt P (P.v ij.1) + admissibleLengthAt P (P.v ij.2) + 1)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hadj⟩)

lemma orderedL1_le_iff {P : OrderedMatchingPresentation G r} {m : ℕ} :
    orderedL1 P ≤ m ↔
      ∀ i j : Fin r, G.Adj (P.v i) (P.v j) →
        admissibleLengthAt P (P.v i) + admissibleLengthAt P (P.v j) + 1 ≤ m := by
  classical
  simp [orderedL1]

@[simp]
lemma orderedL1_eq_zero_of_isIndepSet {P : OrderedMatchingPresentation G r}
    (hind : G.IsIndepSet (Set.range P.v)) : orderedL1 P = 0 := by
  rw [← Nat.le_zero, orderedL1_le_iff]
  intro i j hadj
  exact absurd hadj (hind ⟨i, rfl⟩ ⟨j, rfl⟩ hadj.ne)

private lemma notMem_edgeSet_v_v (P : OrderedMatchingPresentation G r) (i j : Fin r) :
    s(P.v i, P.v j) ∉ P.edgeSet := by
  intro hmem
  rw [P.mem_edgeSet_iff] at hmem
  obtain ⟨k, hk⟩ := hmem
  have hm1 : P.v i ∈ s(P.u k, P.v k) := by rw [← hk]; exact Sym2.mem_mk_left _ _
  have hm2 : P.v j ∈ s(P.u k, P.v k) := by rw [← hk]; exact Sym2.mem_mk_right _ _
  rcases Sym2.mem_iff.mp hm1 with h1 | h1
  · exact P.disjoint_uv k i h1.symm
  · rcases Sym2.mem_iff.mp hm2 with h2 | h2
    · exact P.disjoint_uv k j h2.symm
    · have hij : i = j := P.v_inj (h1.trans h2.symm)
      subst hij
      rcases Sym2.eq_iff.mp hk with ⟨huv, _⟩ | ⟨_, huv⟩
      · exact P.disjoint_uv k i huv.symm
      · exact P.disjoint_uv k i huv.symm

/-- For an ordered matching presentation `P`, $\ell(M) = \max(\ell_0(M), \ell_1(M))$. -/
theorem alternatingLength_eq_max_orderedL0_orderedL1 (P : OrderedMatchingPresentation G r) :
    alternatingLength G P.edgeSet = ((max (orderedL0 P) (orderedL1 P) : ℕ) : ℕ∞) := by
  refine le_antisymm ?_ ?_
  · rw [alternatingLength_le_iff]
    intro x y p hp
    norm_cast
    have hodd := (isAlternatingWalk_iff_odd_length p).mp hp
    have hpos : 0 < p.length := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hodd
    have hlen_e : p.edges.length = p.length := p.length_edges
    by_cases hbb : ∃ k < p.length,
        Odd k ∧ p.getVert k ∈ Set.range P.v ∧ p.getVert (k + 1) ∈ Set.range P.v
    · obtain ⟨k, hk, hkodd, ⟨i, hi⟩, ⟨j, hj⟩⟩ := hbb
      let p1 := (p.take k).reverse.copy hi.symm rfl
      let p2 := (p.drop (k + 1)).copy hj.symm rfl
      have hkp1 : k + 1 < p.length := by
        obtain ⟨kp, hkp⟩ := hodd.1; obtain ⟨m, hm⟩ := hkodd; omega
      have hp1 : IsAdmissibleWalk P p1 := by
        apply isAdmissibleWalk_of_isAlternatingWalk_v p1.length p1 rfl
        rw [isAlternatingWalk_copy, isAlternatingWalk_reverse_iff]
        exact hp.take_odd hkodd (le_of_lt hk)
      have hp2 : IsAdmissibleWalk P p2 := by
        apply isAdmissibleWalk_of_isAlternatingWalk_v p2.length p2 rfl
        rw [isAlternatingWalk_copy]
        obtain ⟨m, hm⟩ := hkodd
        exact hp.drop_even ⟨m + 1, by omega⟩ hkp1
      have hadj_ij : G.Adj (P.v i) (P.v j) := hi ▸ hj ▸ p.adj_getVert_succ hk
      have hlen1 : k ≤ admissibleLengthAt P (P.v i) := by
        simpa [p1, Walk.take_length, Nat.min_eq_left (le_of_lt hk)] using
          length_le_admissibleLengthAt hp1
      have hlen2 : p.length - (k + 1) ≤ admissibleLengthAt P (P.v j) := by
        simpa [p2] using length_le_admissibleLengthAt hp2
      have hle_L1 := add_le_orderedL1 hadj_ij
      exact le_trans (by omega) (le_trans hle_L1 (le_max_right _ _))
    · push Not at hbb
      by_cases hx_v : x ∈ Set.range P.v
      · obtain ⟨i, rfl⟩ := hx_v
        have hadm := isAdmissibleWalk_of_isAlternatingWalk_v p.length p rfl hp
        exact le_trans (length_le_admissibleLengthAt hadm)
          (le_trans (admissibleLengthAt_le_orderedL0 P i) (le_max_left _ _))
      · have he0 : p.edges[0]'(by omega) ∈ P.edgeSet := (hodd.2 0 (by omega)).mpr Even.zero
        have h0' : s(x, p.getVert 1) ∈ P.edgeSet := by
          have h0eq : s(x, p.getVert 1) = p.edges[0]'(by omega) := by
            simpa [Walk.getVert_zero] using (p.getElem_edges (i := 0) (by omega)).symm
          rw [h0eq]; exact he0
        rw [P.mem_edgeSet_iff] at h0'
        have hx_u : x ∈ Set.range P.u := by
          obtain ⟨i, hi⟩ := h0'
          have hmem : x ∈ s(P.u i, P.v i) := by rw [← hi]; exact Sym2.mem_mk_left _ _
          rcases Sym2.mem_iff.mp hmem with hxu | hxv
          · exact ⟨i, hxu.symm⟩
          · exact absurd ⟨i, hxv.symm⟩ hx_v
        have hparity : ∀ k ≤ p.length,
            (Even k → p.getVert k ∈ Set.range P.u) ∧
              (¬ Even k → p.getVert k ∈ Set.range P.v) := by
          intro k hk
          induction k with
          | zero => exact ⟨fun _ ↦ by simpa using hx_u, fun h ↦ absurd Even.zero h⟩
          | succ m ih =>
            have ihm := ih (Nat.le_of_succ_le hk)
            constructor
            · intro hm1_ev
              have hmev : ¬ Even m := by simpa [Nat.even_add_one] using hm1_ev
              have hmodd : Odd m := Nat.not_even_iff_odd.mp hmev
              have hnot_v := hbb m (by omega) hmodd (ihm.2 hmev)
              have hsucc_lt : m + 1 < p.length := by
                have hne : m + 1 ≠ p.length := fun heq ↦
                  Nat.not_even_iff_odd.mpr (heq ▸ hodd.1) hm1_ev
                omega
              have hed : p.edges[m + 1]'(by omega) ∈ P.edgeSet :=
                (hodd.2 (m + 1) (by omega)).mpr hm1_ev
              have hm' : s(p.getVert (m + 1), p.getVert (m + 2)) ∈ P.edgeSet := by
                rw [← p.getElem_edges (i := m + 1) (by omega)]; exact hed
              rw [P.mem_edgeSet_iff] at hm'
              obtain ⟨i, hi⟩ := hm'
              have hmem : p.getVert (m + 1) ∈ s(P.u i, P.v i) := by
                rw [← hi]; exact Sym2.mem_mk_left _ _
              rcases Sym2.mem_iff.mp hmem with hu | hv
              · exact ⟨i, hu.symm⟩
              · exact absurd ⟨i, hv.symm⟩ hnot_v
            · intro hm1_odd
              have hmev : Even m := by simpa [Nat.even_add_one] using hm1_odd
              obtain ⟨i, hi⟩ := ihm.1 hmev
              have hed : p.edges[m]'(by omega) ∈ P.edgeSet := (hodd.2 m (by omega)).mpr hmev
              have hm' : s(P.u i, p.getVert (m + 1)) ∈ P.edgeSet := by
                have hmeq : s(P.u i, p.getVert (m + 1)) = p.edges[m]'(by omega) := by
                  simpa [hi] using (p.getElem_edges (i := m) (by omega)).symm
                rw [hmeq]; exact hed
              rcases Sym2.eq_iff.mp (P.u_mem_edgeSet_eq hm' (Sym2.mem_mk_left _ _)) with
                ⟨_, hv⟩ | ⟨huv, _⟩
              · exact ⟨i, hv.symm⟩
              · exact absurd huv (P.disjoint_uv i i)
        have hy_v : y ∈ Set.range P.v := by
          have hn_ev : ¬ Even p.length := Nat.not_even_iff_odd.mpr hodd.1
          simpa [p.getVert_length] using (hparity p.length le_rfl).2 hn_ev
        obtain ⟨j, rfl⟩ := hy_v
        have hadm :=
          isAdmissibleWalk_of_isAlternatingWalk_v p.reverse.length p.reverse rfl hp.reverse
        have hle := length_le_admissibleLengthAt hadm
        rw [Walk.length_reverse] at hle
        exact le_trans hle (le_trans (admissibleLengthAt_le_orderedL0 P j) (le_max_left _ _))
  · have hL0 : (orderedL0 P : ℕ∞) ≤ alternatingLength G P.edgeSet := by
      rw [orderedL0_def]
      suffices ∀ s : Finset (Fin r),
          ((s.sup fun i ↦ admissibleLengthAt P (P.v i) : ℕ) : ℕ∞) ≤ alternatingLength G P.edgeSet
        from this Finset.univ
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s _ ih =>
        rw [Finset.sup_insert]
        rcases le_total (admissibleLengthAt P (P.v i))
            (s.sup fun j ↦ admissibleLengthAt P (P.v j)) with hle | hle
        · rwa [sup_eq_right.mpr hle]
        · rw [sup_eq_left.mpr hle]
          obtain ⟨y, p, hp, hlen⟩ := exists_isAdmissibleWalk_length_eq_v P i
          rw [← hlen]; exact length_le_alternatingLength hp.1
    have hL1 : (orderedL1 P : ℕ∞) ≤ alternatingLength G P.edgeSet := by
      rw [orderedL1_def]
      classical
      suffices ∀ s : Finset (Fin r × Fin r),
          (∀ ij ∈ s, G.Adj (P.v ij.1) (P.v ij.2)) →
          ((s.sup fun ij ↦ admissibleLengthAt P (P.v ij.1) + admissibleLengthAt P (P.v ij.2) + 1 :
            ℕ) : ℕ∞) ≤ alternatingLength G P.edgeSet from
        this _ fun _ hij ↦ (Finset.mem_filter.mp hij).2
      intro s hs
      induction s using Finset.induction_on with
      | empty => simp
      | insert ij s _ ih =>
        rw [Finset.sup_insert]
        rcases le_total
            (admissibleLengthAt P (P.v ij.1) + admissibleLengthAt P (P.v ij.2) + 1)
            (s.sup fun p ↦ admissibleLengthAt P (P.v p.1) + admissibleLengthAt P (P.v p.2) + 1)
          with hle | hle
        · rw [sup_eq_right.mpr hle]
          exact ih fun p hp ↦ hs p (Finset.mem_insert_of_mem hp)
        · rw [sup_eq_left.mpr hle]
          have hadj : G.Adj (P.v ij.1) (P.v ij.2) := hs ij (Finset.mem_insert_self _ _)
          obtain ⟨y₁, p₁, hp₁, hlen₁⟩ := exists_isAdmissibleWalk_length_eq_v P ij.1
          obtain ⟨y₂, p₂, hp₂, hlen₂⟩ := exists_isAdmissibleWalk_length_eq_v P ij.2
          have hconcat := hp₁.1.reverse.append_cons hadj (notMem_edgeSet_v_v P ij.1 ij.2) hp₂.1
          simpa [hlen₁, hlen₂, Walk.length_append, Walk.length_reverse, add_assoc] using
            length_le_alternatingLength hconcat
    rcases le_total (orderedL0 P) (orderedL1 P) with hle | hle
    · rwa [max_eq_right hle]
    · rwa [max_eq_left hle]

end AdmissibleWalks

/-! ### 2. Admissible Subgraphs and Structural Lemmas -/

section AdmissibleSubgraphs

variable {V : Type*}

/-- The $t$-admissible subgraph of `G` certified by `a : V → ℕ`: edges `{x, y} ∈ E(G)` with
`a x + a y < t`. -/
@[expose] def admissibleGraph (G : SimpleGraph V) (t : ℕ) (a : V → ℕ) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ a x + a y < t
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, Nat.add_comm _ _ ▸ h.2⟩⟩
  loopless := ⟨fun _ h ↦ G.ne_of_adj h.1 rfl⟩

lemma admissibleGraph_def (G : SimpleGraph V) (t : ℕ) (a : V → ℕ) :
    admissibleGraph G t a =
      { Adj := fun x y ↦ G.Adj x y ∧ a x + a y < t
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, Nat.add_comm _ _ ▸ h.2⟩⟩
        loopless := ⟨fun _ h ↦ G.ne_of_adj h.1 rfl⟩ } := rfl

@[simp, grind =]
lemma admissibleGraph_adj (G : SimpleGraph V) (t : ℕ) (a : V → ℕ) (x y : V) :
    (admissibleGraph G t a).Adj x y ↔ G.Adj x y ∧ a x + a y < t := Iff.rfl

lemma admissibleGraph_le (G : SimpleGraph V) (t : ℕ) (a : V → ℕ) :
    admissibleGraph G t a ≤ G := fun _ _ h ↦ h.1

/-- A spanning subgraph `H` of `G` is **$t$-admissible** if `H = admissibleGraph G t a` for some
certificate `a : V → ℕ`. -/
@[expose] def IsAdmissibleSubgraph (G : SimpleGraph V) (t : ℕ) (H : SimpleGraph V) : Prop :=
  ∃ a : V → ℕ, H = admissibleGraph G t a

lemma isAdmissibleSubgraph_def (G : SimpleGraph V) (t : ℕ) (H : SimpleGraph V) :
    IsAdmissibleSubgraph G t H = ∃ a : V → ℕ, H = admissibleGraph G t a := rfl

@[grind =]
lemma isAdmissibleSubgraph_iff (G : SimpleGraph V) (t : ℕ) (H : SimpleGraph V) :
    IsAdmissibleSubgraph G t H ↔ ∃ a : V → ℕ, H = admissibleGraph G t a := Iff.rfl

lemma IsAdmissibleSubgraph.le {G H : SimpleGraph V} {t : ℕ} (hH : IsAdmissibleSubgraph G t H) :
    H ≤ G := by
  obtain ⟨a, rfl⟩ := hH; exact admissibleGraph_le G t a

private lemma exists_ordered_pair {V : Type*} (a : V → ℕ) (e : Sym2 V) :
    ∃ p : V × V, s(p.1, p.2) = e ∧ a p.1 ≤ a p.2 := by
  induction e using Sym2.ind with
  | _ x y =>
    rcases le_total (a x) (a y) with h | h
    · exact ⟨(x, y), rfl, h⟩
    · exact ⟨(y, x), Sym2.eq_swap, h⟩

private noncomputable def orderedMatchingPresentationOfAdmissible {G : SimpleGraph V} {t : ℕ}
    {a : V → ℕ} {M : Finset (Sym2 V)}
    (hM : (admissibleGraph G t a).IsInducedMatching (M : Set (Sym2 V))) :
    {P : OrderedMatchingPresentation G M.card //
      P.edgeSet = (M : Set (Sym2 V)) ∧
        (∀ i, a (P.u i) ≤ a (P.v i)) ∧
          (∀ i, a (P.u i) + a (P.v i) < t) ∧
            Monotone fun i ↦ a (P.v i)} := by
  classical
  let rep : Sym2 V → V × V := fun e ↦ Classical.choose (exists_ordered_pair a e)
  have hrep_eq : ∀ e, s((rep e).1, (rep e).2) = e := fun e ↦
    (Classical.choose_spec (exists_ordered_pair a e)).1
  have hrep_le : ∀ e, a (rep e).1 ≤ a (rep e).2 := fun e ↦
    (Classical.choose_spec (exists_ordered_pair a e)).2
  let e₀ : Fin M.card ≃ M := M.equivFin.symm
  let g : Fin M.card → ℕ := fun i ↦ a (rep (e₀ i).1).2
  let σ : Equiv.Perm (Fin M.card) := Tuple.sort g
  let e : Fin M.card ≃ M := σ.trans e₀
  let u : Fin M.card → V := fun i ↦ (rep (e i).1).1
  let v : Fin M.card → V := fun i ↦ (rep (e i).1).2
  have hedge_eq : ∀ i, s(u i, v i) = (e i).1 := fun i ↦ hrep_eq (e i).1
  have hadj_H : ∀ i, (admissibleGraph G t a).Adj (u i) (v i) := fun i ↦ by
    have hmem : s(u i, v i) ∈ (admissibleGraph G t a).edgeSet := by
      rw [hedge_eq i]; exact hM.subset_edgeSet (Finset.mem_coe.mpr (e i).2)
    exact hmem
  have hadj_G : ∀ i, G.Adj (u i) (v i) := fun i ↦ (hadj_H i).1
  have hu_mem : ∀ i, u i ∈ (e i).1 := fun i ↦ (hedge_eq i) ▸ Sym2.mem_mk_left _ _
  have hv_mem : ∀ i, v i ∈ (e i).1 := fun i ↦ (hedge_eq i) ▸ Sym2.mem_mk_right _ _
  have hne_e : ∀ {i j : Fin M.card}, i ≠ j → (e i).1 ≠ (e j).1 := fun hij heq ↦
    hij (e.injective (Subtype.ext heq))
  have hdisj : ∀ i j, u i ≠ v j := fun i j heq ↦ by
    rcases eq_or_ne i j with rfl | hij
    · exact (hadj_G i).ne heq
    · exact hM.not_mem_of_ne (Finset.mem_coe.mpr (e i).2) (Finset.mem_coe.mpr (e j).2)
        (hne_e hij) (hu_mem i) (heq ▸ hv_mem j)
  have hu_inj : Function.Injective u := fun i j heq ↦ by
    by_contra hij
    exact hM.not_mem_of_ne (Finset.mem_coe.mpr (e i).2) (Finset.mem_coe.mpr (e j).2)
      (hne_e hij) (hu_mem i) (heq ▸ hu_mem j)
  have hv_inj : Function.Injective v := fun i j heq ↦ by
    by_contra hij
    exact hM.not_mem_of_ne (Finset.mem_coe.mpr (e i).2) (Finset.mem_coe.mpr (e j).2)
      (hne_e hij) (hv_mem i) (heq ▸ hv_mem j)
  have hu_indep : G.IsIndepSet (Set.range u) := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne hadj
    have hij : i ≠ j := fun h ↦ hne (congrArg u h)
    have hnotH : ¬ (admissibleGraph G t a).Adj (u i) (u j) := hM.not_adj
      (Finset.mem_coe.mpr (e i).2) (Finset.mem_coe.mpr (e j).2) (hne_e hij)
      (hu_mem i) (hu_mem j)
    have hge : t ≤ a (u i) + a (u j) := by by_contra hlt; exact hnotH ⟨hadj, by omega⟩
    have hi_le : a (u i) ≤ a (v i) := hrep_le (e i).1
    have hj_le : a (u j) ≤ a (v j) := hrep_le (e j).1
    have hi_lt : a (u i) + a (v i) < t := (hadj_H i).2
    have hj_lt : a (u j) + a (v j) < t := (hadj_H j).2
    omega
  have hmono : Monotone fun i ↦ a (v i) := by
    change Monotone (g ∘ σ); exact Tuple.monotone_sort g
  have hord : ∀ i j, G.Adj (u i) (v j) → i ≤ j := by
    intro i j hadj
    rcases eq_or_ne i j with rfl | hij
    · exact le_rfl
    · have hnotH : ¬ (admissibleGraph G t a).Adj (u i) (v j) := hM.not_adj
        (Finset.mem_coe.mpr (e i).2) (Finset.mem_coe.mpr (e j).2) (hne_e hij)
        (hu_mem i) (hv_mem j)
      have hge : t ≤ a (u i) + a (v j) := by by_contra hlt; exact hnotH ⟨hadj, by omega⟩
      have hi_lt : a (u i) + a (v i) < t := (hadj_H i).2
      have hlt_v : a (v i) < a (v j) := by omega
      by_contra hji
      exact absurd (hmono (lt_of_not_ge hji).le) (not_le_of_gt hlt_v)
  let P : OrderedMatchingPresentation G M.card :=
    ⟨(u, v), hadj_G, hdisj, hu_inj, hv_inj, hu_indep, hord⟩
  refine ⟨P, ?_, fun i ↦ hrep_le (e i).1, fun i ↦ (hadj_H i).2, hmono⟩
  ext x
  simp only [OrderedMatchingPresentation.mem_edgeSet_iff, Finset.mem_coe]
  constructor
  · rintro ⟨i, rfl⟩
    change s(u i, v i) ∈ (M : Set (Sym2 V))
    rw [hedge_eq i]; exact (e i).2
  · intro hx
    refine ⟨e.symm ⟨x, hx⟩, ?_⟩
    change x = s(u (e.symm ⟨x, hx⟩), v (e.symm ⟨x, hx⟩))
    rw [hedge_eq]
    exact (congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)).symm

/-- Any finite induced matching of a $t$-admissible subgraph `H` of `G` is an ordered matching of
`G`. -/
theorem IsInducedMatching.isOrderedMatching_of_isAdmissibleSubgraph
    {G H : SimpleGraph V} {t : ℕ} (hH : IsAdmissibleSubgraph G t H)
    {M : Finset (Sym2 V)} (hM : H.IsInducedMatching (M : Set (Sym2 V))) :
    IsOrderedMatching G (M : Set (Sym2 V)) := by
  obtain ⟨a, rfl⟩ := hH
  obtain ⟨P, hP, _⟩ := orderedMatchingPresentationOfAdmissible hM
  exact ⟨M.card, P, hP⟩

/-- Any induced matching of a $t$-admissible subgraph `H` of a finite graph `G` is an ordered
matching of `G`. -/
theorem IsInducedMatching.isOrderedMatching_of_isAdmissibleSubgraph_set [Finite V]
    {G H : SimpleGraph V} {t : ℕ} (hH : IsAdmissibleSubgraph G t H)
    {M : Set (Sym2 V)} (hM : H.IsInducedMatching M) :
    IsOrderedMatching G M := by
  classical
  have hfin : M.Finite := Set.toFinite M
  simpa using IsInducedMatching.isOrderedMatching_of_isAdmissibleSubgraph hH
    (M := hfin.toFinset) (by simpa using hM)

private lemma admissibleWalk_length_bound_of_inducedMatching {G : SimpleGraph V} {t : ℕ}
    {a : V → ℕ} {M : Finset (Sym2 V)}
    (hM : (admissibleGraph G t a).IsInducedMatching (M : Set (Sym2 V)))
    (P : OrderedMatchingPresentation G M.card) (hP : P.edgeSet = (M : Set (Sym2 V)))
    (huv_lt : ∀ i, a (P.u i) + a (P.v i) < t) :
    ∀ (n : ℕ) {i : Fin M.card} {y : V} (p : G.Walk (P.v i) y),
      p.length = n → IsAdmissibleWalk P p → p.length ≤ 2 * a (P.u i) + 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro i y p hlen hp
    rcases Nat.lt_or_ge p.length 2 with hlt2 | hge2
    · have hodd := (isAlternatingWalk_iff_odd_length p).mp hp.1
      have hlen1 : p.length = 1 := by obtain ⟨k, hk⟩ := hodd.1; omega
      omega
    · obtain ⟨h3, _, j, h2, hadj12, _, hij, hp_drop⟩ := admissibleWalk_v_step1 P hp hge2
      have hne_e : s(P.u i, P.v i) ≠ s(P.u j, P.v j) := fun heq ↦ hij.ne (P.edge_inj heq)
      have hnotH : ¬ (admissibleGraph G t a).Adj (P.u i) (P.v j) := hM.not_adj
        (hP ▸ P.edge_mem_edgeSet i) (hP ▸ P.edge_mem_edgeSet j)
        hne_e (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _)
      have hge : t ≤ a (P.u i) + a (P.v j) := by by_contra hlt; exact hnotH ⟨hadj12, by omega⟩
      have hj_lt : a (P.u j) + a (P.v j) < t := huv_lt j
      have hsub := ih (p.length - 2) (by omega) ((p.drop 2).copy h2 rfl) (by simp) hp_drop
      rw [Walk.length_copy, Walk.drop_length] at hsub
      omega

/-- If `M` is a finite induced matching of a $t$-admissible subgraph `H` of `G`, then
$\ell(M) \le 2t - 1$. -/
theorem IsInducedMatching.alternatingLength_le_of_isAdmissibleSubgraph
    {G H : SimpleGraph V} {t : ℕ} (hH : IsAdmissibleSubgraph G t H)
    {M : Finset (Sym2 V)} (hM : H.IsInducedMatching (M : Set (Sym2 V))) :
    alternatingLength G (M : Set (Sym2 V)) ≤ ((2 * t - 1 : ℕ) : ℕ∞) := by
  by_cases ht : t = 0
  · subst ht
    obtain ⟨a, rfl⟩ := hH
    have hMe : M = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦ by
      have he' := hM.subset_edgeSet (Finset.mem_coe.mpr he)
      induction e using Sym2.ind with
      | _ x y => exact absurd he'.2 (Nat.not_lt_zero _)
    subst hMe; simp
  · obtain ⟨a, rfl⟩ := hH
    obtain ⟨P, hP, huv_le, huv_lt, _⟩ := orderedMatchingPresentationOfAdmissible hM
    rw [← hP, alternatingLength_eq_max_orderedL0_orderedL1]
    norm_cast
    rw [max_le_iff]
    have hbound : ∀ i : Fin M.card, admissibleLengthAt P (P.v i) ≤ 2 * a (P.u i) + 1 := fun i ↦ by
      rw [admissibleLengthAt_le_iff]
      intro y p hp
      exact admissibleWalk_length_bound_of_inducedMatching hM P hP huv_lt p.length p rfl hp
    refine ⟨?_, ?_⟩
    · rw [orderedL0_le_iff]
      intro i
      have hi1 := hbound i; have hi2 := huv_le i; have hi3 := huv_lt i; omega
    · rw [orderedL1_le_iff]
      intro i j hadj
      have hij : i ≠ j := fun heq ↦ by subst heq; exact hadj.ne rfl
      have hne_e : s(P.u i, P.v i) ≠ s(P.u j, P.v j) := fun heq ↦ hij (P.edge_inj heq)
      have hnotH : ¬ (admissibleGraph G t a).Adj (P.v i) (P.v j) := hM.not_adj
        (hP ▸ P.edge_mem_edgeSet i) (hP ▸ P.edge_mem_edgeSet j)
        hne_e (Sym2.mem_mk_right _ _) (Sym2.mem_mk_right _ _)
      have hge : t ≤ a (P.v i) + a (P.v j) := by by_contra hlt; exact hnotH ⟨hadj, by omega⟩
      have hi_lt := huv_lt i; have hj_lt := huv_lt j
      have hbi := hbound i; have hbj := hbound j
      omega

/-- If `M` is an induced matching of a $t$-admissible subgraph `H` of a finite graph `G`, then
$\ell(M) \le 2t - 1$. -/
theorem IsInducedMatching.alternatingLength_le_of_isAdmissibleSubgraph_set [Finite V]
    {G H : SimpleGraph V} {t : ℕ} (hH : IsAdmissibleSubgraph G t H)
    {M : Set (Sym2 V)} (hM : H.IsInducedMatching M) :
    alternatingLength G M ≤ ((2 * t - 1 : ℕ) : ℕ∞) := by
  classical
  have hfin : M.Finite := Set.toFinite M
  simpa using IsInducedMatching.alternatingLength_le_of_isAdmissibleSubgraph hH
    (M := hfin.toFinset) (by simpa using hM)

/-- If `M` is an ordered matching of `G` with $\ell(M) \le 2t - 1$ for `1 ≤ t`, then the
spanning subgraph `(V, M)` (`SimpleGraph.fromEdgeSet M`) is $t$-admissible in `G`. -/
theorem isAdmissibleSubgraph_of_isOrderedMatching_alternatingLength_le
    {G : SimpleGraph V} {M : Set (Sym2 V)} {t : ℕ} (ht : 1 ≤ t)
    (hM : IsOrderedMatching G M) (hlen : alternatingLength G M ≤ ((2 * t - 1 : ℕ) : ℕ∞)) :
    IsAdmissibleSubgraph G t (SimpleGraph.fromEdgeSet M) := by
  classical
  obtain ⟨r, P, rfl⟩ := hM
  rw [alternatingLength_eq_max_orderedL0_orderedL1] at hlen
  have hlen_nat : max (orderedL0 P) (orderedL1 P) ≤ 2 * t - 1 := by exact_mod_cast hlen
  have hL0 : orderedL0 P ≤ 2 * t - 1 := le_trans (le_max_left _ _) hlen_nat
  have hL1 : orderedL1 P ≤ 2 * t - 1 := le_trans (le_max_right _ _) hlen_nat
  let L : Fin r → ℕ := fun i ↦ admissibleLengthAt P (P.v i)
  let d : Fin r → ℕ := fun i ↦ (L i + 1) / 2
  have hd_spec : ∀ i, L i = 2 * d i - 1 ∧ 1 ≤ d i ∧ d i ≤ t := by
    intro i
    have h1 : 1 ≤ L i := one_le_admissibleLengthAt_v P i
    obtain ⟨k, hk⟩ := odd_admissibleLengthAt_v P i
    have hle : L i ≤ 2 * t - 1 := le_trans (admissibleLengthAt_le_orderedL0 P i) hL0
    have hLi : L i = 2 * k + 1 := hk
    have hd_eq : d i = k + 1 := by dsimp [d]; rw [hLi]; omega
    omega
  let a : V → ℕ := fun x ↦
    if hx : ∃ i, x = P.u i then d hx.choose - 1
    else if hy : ∃ i, x = P.v i then t - d hy.choose
    else t
  have ha_u : ∀ i, a (P.u i) = d i - 1 := fun i ↦ by
    have hx : ∃ j, P.u i = P.u j := ⟨i, rfl⟩
    have hch : hx.choose = i := P.u_inj hx.choose_spec.symm
    dsimp [a]
    rw [dite_eq_left_of_eq_true (eq_true hx), hch]
  have ha_v : ∀ i, a (P.v i) = t - d i := fun i ↦ by
    have hnx : ¬ ∃ j, P.v i = P.u j := by
      rintro ⟨j, hj⟩; exact P.disjoint_uv j i hj.symm
    have hy : ∃ j, P.v i = P.v j := ⟨i, rfl⟩
    have hch : hy.choose = i := P.v_inj hy.choose_spec.symm
    dsimp [a]
    rw [dite_eq_right_of_eq_false (eq_false hnx), dite_eq_left_of_eq_true (eq_true hy), hch]
  have ha_other : ∀ x, x ∉ Set.range P.u → x ∉ Set.range P.v → a x = t := fun x hnu hnv ↦ by
    dsimp [a]; split_ifs with h1 h2
    · obtain ⟨i, hi⟩ := h1; exact absurd ⟨i, hi.symm⟩ hnu
    · obtain ⟨i, hi⟩ := h2; exact absurd ⟨i, hi.symm⟩ hnv
    · rfl
  refine ⟨a, ?_⟩
  ext x y
  rw [admissibleGraph_adj, SimpleGraph.fromEdgeSet_adj]
  constructor
  · rintro ⟨hmem, _⟩
    rw [P.mem_edgeSet_iff] at hmem
    obtain ⟨i, hi⟩ := hmem
    refine ⟨?_, ?_⟩
    · have hadj : G.Adj (P.u i) (P.v i) := P.adj i
      rcases Sym2.eq_iff.mp hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hadj
      · exact hadj.symm
    · rcases Sym2.eq_iff.mp hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [ha_u i, ha_v i]; have := hd_spec i; omega
      · rw [ha_v i, ha_u i]; have := hd_spec i; omega
  · rintro ⟨hadj, hsum⟩
    refine ⟨?_, hadj.ne⟩
    by_contra hnot
    have hx_cov : x ∈ Set.range P.u ∨ x ∈ Set.range P.v := by
      by_contra hnone; rw [not_or] at hnone
      have := ha_other x hnone.1 hnone.2; omega
    have hy_cov : y ∈ Set.range P.u ∨ y ∈ Set.range P.v := by
      by_contra hnone; rw [not_or] at hnone
      have := ha_other y hnone.1 hnone.2; omega
    have uv_case : ∀ {i j : Fin r}, G.Adj (P.u i) (P.v j) → s(P.u i, P.v j) ∉ P.edgeSet →
        a (P.u i) + a (P.v j) < t → False := by
      intro i j hadj_ij hnot_ij hsum_ij
      obtain ⟨z, q, hq, hlen_q⟩ := exists_isAdmissibleWalk_length_eq_v P j
      have hle_i := length_le_admissibleLengthAt (IsAdmissibleWalk.cons_cons hadj_ij hnot_ij hq)
      simp only [Walk.length_cons, hlen_q] at hle_i
      have hspec_i := hd_spec i; have hspec_j := hd_spec j
      have hdi : d j + 1 ≤ d i := by change L j + 2 ≤ L i at hle_i; omega
      rw [ha_u i, ha_v j] at hsum_ij; omega
    rcases hx_cov with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> rcases hy_cov with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact absurd hadj (P.not_adj_u_u i j)
    · exact uv_case hadj hnot hsum
    · exact uv_case hadj.symm (by rwa [Sym2.eq_swap]) (by rw [add_comm]; exact hsum)
    · have hle_L1 : L i + L j + 1 ≤ 2 * t - 1 := le_trans (add_le_orderedL1 hadj) hL1
      have hspec_i := hd_spec i; have hspec_j := hd_spec j
      rw [ha_v i, ha_v j] at hsum; omega

private lemma exists_other_of_mem_sym2 {u : V} {e : Sym2 V} (hu : u ∈ e) :
    ∃ v : V, s(u, v) = e := by
  induction e using Sym2.ind with
  | _ x y =>
    rcases Sym2.mem_iff.mp hu with rfl | rfl
    · exact ⟨y, rfl⟩
    · exact ⟨x, Sym2.eq_swap⟩

private lemma finite_coe_sym2 (e : Sym2 V) : (e : Set V).Finite := by
  induction e using Sym2.ind with
  | _ x y => exact (Set.finite_singleton y |>.insert x).subset fun z hz ↦ by simpa using hz

/-- Every finite matching in a forest `G` is an ordered matching of `G`. -/
theorem IsAcyclic.isOrderedMatching_of_isMatchingSet_finset
    {G : SimpleGraph V} (hG : G.IsAcyclic) {M : Finset (Sym2 V)}
    (hM : G.IsMatchingSet (M : Set (Sym2 V))) :
    IsOrderedMatching G (M : Set (Sym2 V)) := by
  classical
  suffices h : ∀ (n : ℕ) (M : Finset (Sym2 V)), M.card = n →
      G.IsMatchingSet (M : Set (Sym2 V)) → IsOrderedMatching G (M : Set (Sym2 V)) from
    h M.card M rfl hM
  intro n
  induction n with
  | zero => intro M hcard _; rw [Finset.card_eq_zero.mp hcard]; simp
  | succ k ih =>
    intro M hcard hM'
    have hMne : M.Nonempty := Finset.card_pos.mp (by omega)
    let U : Set V := ⋃ e ∈ (M : Set (Sym2 V)), (e : Set V)
    have hU_fin : U.Finite := M.finite_toSet.biUnion fun e _ ↦ finite_coe_sym2 e
    have hU_ne : U.Nonempty := by
      obtain ⟨e₀, he₀⟩ := hMne
      induction e₀ using Sym2.ind with
      | _ a b => exact ⟨a, Set.mem_biUnion (Finset.mem_coe.mpr he₀) (Sym2.mem_mk_left a b)⟩
    have : Fintype U := hU_fin.fintype
    have : Nonempty U := ⟨⟨hU_ne.some, hU_ne.some_mem⟩⟩
    obtain ⟨⟨u, hu⟩, hdeg⟩ := (hG.induce U).exists_degree_le_one
    obtain ⟨e, heM, hue⟩ := Set.mem_iUnion₂.mp hu
    obtain ⟨v, hve⟩ := exists_other_of_mem_sym2 hue
    have huv_adj : G.Adj u v := by have hadj : s(u, v) ∈ G.edgeSet := hve ▸ hM'.1 heM; exact hadj
    have hv : v ∈ U := Set.mem_biUnion (Finset.mem_coe.mpr heM) (hve ▸ Sym2.mem_mk_right u v)
    have hdeg_one : (G.induce U).degree ⟨u, hu⟩ = 1 := le_antisymm hdeg
      (Adj.degree_pos_left (G := G.induce U) (v := ⟨u, hu⟩) (w := ⟨v, hv⟩) huv_adj)
    obtain ⟨w₀, _, hw₀_uniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hdeg_one
    have hvw₀ : ⟨v, hv⟩ = w₀ := hw₀_uniq ⟨v, hv⟩ huv_adj
    have hu_uniq : ∀ w ∈ U, G.Adj u w → w = v := fun w hw hadj ↦
      congrArg Subtype.val ((hw₀_uniq ⟨w, hw⟩ hadj).trans hvw₀.symm)
    let M' := M.erase e
    have hM'_card : M'.card = k := by rw [Finset.card_erase_of_mem heM, hcard]; simp
    have hM'_match : G.IsMatchingSet (M' : Set (Sym2 V)) :=
      hM'.mono (Finset.coe_subset.mpr (Finset.erase_subset e M))
    obtain ⟨r', P', hP'⟩ := ih M' hM'_card hM'_match
    have hnotMem : ∀ e' ∈ M', u ∉ e' ∧ v ∉ e' := fun e' he' ↦ by
      have hdisj := hM'.2 heM (Finset.mem_coe.mpr (Finset.erase_subset e M he'))
        (Finset.ne_of_mem_erase he').symm
      dsimp only at hdisj
      rw [Set.disjoint_left] at hdisj
      exact ⟨fun hu' ↦ hdisj hue hu', fun hv' ↦ hdisj (hve ▸ Sym2.mem_mk_right u v) hv'⟩
    have hU_P' : ∀ j : Fin r', P'.u j ∈ U ∧ P'.v j ∈ U := fun j ↦ by
      have hed : s(P'.u j, P'.v j) ∈ M :=
        Finset.erase_subset e M (Finset.mem_coe.mp (hP' ▸ P'.edge_mem_edgeSet j))
      exact ⟨Set.mem_biUnion (Finset.mem_coe.mpr hed) (Sym2.mem_mk_left _ _),
        Set.mem_biUnion (Finset.mem_coe.mpr hed) (Sym2.mem_mk_right _ _)⟩
    have hne_uv_P' : ∀ j : Fin r',
        u ≠ P'.u j ∧ u ≠ P'.v j ∧ v ≠ P'.u j ∧ v ≠ P'.v j := fun j ↦ by
      have hed : s(P'.u j, P'.v j) ∈ M' := Finset.mem_coe.mp (hP' ▸ P'.edge_mem_edgeSet j)
      have hn := hnotMem _ hed
      exact ⟨fun h ↦ hn.1 (h ▸ Sym2.mem_mk_left _ _), fun h ↦ hn.1 (h ▸ Sym2.mem_mk_right _ _),
        fun h ↦ hn.2 (h ▸ Sym2.mem_mk_left _ _), fun h ↦ hn.2 (h ▸ Sym2.mem_mk_right _ _)⟩
    let uFun : Fin (r' + 1) → V := fun i ↦ if h : i.val < r' then P'.u ⟨i.val, h⟩ else u
    let vFun : Fin (r' + 1) → V := fun i ↦ if h : i.val < r' then P'.v ⟨i.val, h⟩ else v
    refine ⟨r' + 1, ⟨(uFun, vFun), ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro i; dsimp [uFun, vFun]; split_ifs with h
      · exact P'.adj ⟨i.val, h⟩
      · exact huv_adj
    · intro i j heq; dsimp [uFun, vFun] at heq; split_ifs at heq with hi hj hj
      · exact P'.disjoint_uv ⟨i.val, hi⟩ ⟨j.val, hj⟩ heq
      · exact (hne_uv_P' ⟨i.val, hi⟩).2.2.1 heq.symm
      · exact (hne_uv_P' ⟨j.val, hj⟩).2.1 heq
      · exact huv_adj.ne heq
    · intro i j heq; dsimp [uFun] at heq; split_ifs at heq with hi hj hj
      · exact Fin.ext (congrArg (Fin.val (n := r')) (P'.u_inj heq))
      · exact absurd heq.symm (hne_uv_P' ⟨i.val, hi⟩).1
      · exact absurd heq (hne_uv_P' ⟨j.val, hj⟩).1
      · exact Fin.ext (by omega)
    · intro i j heq; dsimp [vFun] at heq; split_ifs at heq with hi hj hj
      · exact Fin.ext (congrArg (Fin.val (n := r')) (P'.v_inj heq))
      · exact absurd heq.symm (hne_uv_P' ⟨i.val, hi⟩).2.2.2
      · exact absurd heq (hne_uv_P' ⟨j.val, hj⟩).2.2.2
      · exact Fin.ext (by omega)
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne hadj
      dsimp [uFun] at hne hadj; split_ifs at hne hadj with hi hj hj
      · exact P'.u_indep ⟨⟨i.val, hi⟩, rfl⟩ ⟨⟨j.val, hj⟩, rfl⟩ hne hadj
      · exact (hne_uv_P' ⟨i.val, hi⟩).2.2.1
          (hu_uniq _ (hU_P' ⟨i.val, hi⟩).1 hadj.symm).symm
      · exact (hne_uv_P' ⟨j.val, hj⟩).2.2.1
          (hu_uniq _ (hU_P' ⟨j.val, hj⟩).1 hadj).symm
      · exact absurd rfl hne
    · intro i j hadj; dsimp [uFun, vFun] at hadj; split_ifs at hadj with hi hj hj
      · exact Fin.le_def.mpr (P'.ordered_adj ⟨i.val, hi⟩ ⟨j.val, hj⟩ hadj)
      · exact Fin.le_def.mpr (by omega)
      · exact absurd (hu_uniq _ (hU_P' ⟨j.val, hj⟩).2 hadj)
          (hne_uv_P' ⟨j.val, hj⟩).2.2.2.symm
      · exact Fin.le_def.mpr (by omega)
    · ext x
      simp only [OrderedMatchingPresentation.mem_edgeSet_iff, Finset.mem_coe]
      constructor
      · rintro ⟨i, rfl⟩
        change s(uFun i, vFun i) ∈ (M : Set (Sym2 V))
        dsimp [uFun, vFun]; split_ifs with hi
        · exact Finset.erase_subset e M
            (Finset.mem_coe.mp (hP' ▸ P'.edge_mem_edgeSet ⟨i.val, hi⟩))
        · rwa [hve]
      · intro hx
        by_cases hxe : x = e
        · refine ⟨Fin.last r', ?_⟩
          change x = s(uFun (Fin.last r'), vFun (Fin.last r'))
          dsimp [uFun, vFun]; simp [hxe, hve]
        · have hxM' : x ∈ (M' : Set (Sym2 V)) := Finset.mem_erase.mpr ⟨hxe, hx⟩
          rw [← hP'] at hxM'
          obtain ⟨j, rfl⟩ := hxM'
          refine ⟨j.castSucc, ?_⟩
          change s(P'.u j, P'.v j) = s(uFun j.castSucc, vFun j.castSucc)
          dsimp [uFun, vFun]; simp [j.isLt]

/-- Every matching in a finite forest `G` is an ordered matching of `G`. -/
theorem IsAcyclic.isOrderedMatching_of_isMatchingSet [Finite V]
    {G : SimpleGraph V} (hG : G.IsAcyclic) {M : Set (Sym2 V)} (hM : G.IsMatchingSet M) :
    IsOrderedMatching G M := by
  classical
  have hfin : M.Finite := Set.toFinite M
  simpa using IsAcyclic.isOrderedMatching_of_isMatchingSet_finset hG
    (M := hfin.toFinset) (by simpa using hM)

end AdmissibleSubgraphs

/-! ### 3. Erratum Counterexample and Non-Degenerate Witnesses -/

section Witnesses

/-- An ordered matching presentation of `{s(0, 1)}` in `pathGraph 3` with free vertex `0` and
partner vertex `1`. -/
@[expose] def pathGraphThreeOrderedMatching : OrderedMatchingPresentation (pathGraph 3) 1 :=
  ⟨(fun _ : Fin 1 ↦ (0 : Fin 3), fun _ : Fin 1 ↦ (1 : Fin 3)),
    fun _ ↦ (by decide : (pathGraph 3).Adj 0 1),
    fun _ _ ↦ (by decide : (0 : Fin 3) ≠ 1),
    fun _ _ _ ↦ Subsingleton.elim _ _, fun _ _ _ ↦ Subsingleton.elim _ _,
    by rintro _ ⟨_, rfl⟩ _ ⟨_, rfl⟩ hne; exact absurd rfl hne,
    fun i j _ ↦ Fin.le_def.mpr (by omega)⟩

lemma pathGraphThreeOrderedMatching_edgeSet :
    pathGraphThreeOrderedMatching.edgeSet = {s((0 : Fin 3), 1)} := by
  ext e
  simp [OrderedMatchingPresentation.mem_edgeSet_iff, OrderedMatchingPresentation.u_def,
    OrderedMatchingPresentation.v_def, pathGraphThreeOrderedMatching]

lemma orderedL0_pathGraphThreeOrderedMatching :
    orderedL0 pathGraphThreeOrderedMatching = 1 := by
  refine le_antisymm ?_ ?_
  · rw [orderedL0_le_iff]; intro i; rw [admissibleLengthAt_le_iff]; intro y p hp
    have hle := IsAdmissibleWalk.length_le_of_v p.length p rfl hp
    fin_cases i; exact hle
  · simpa using (one_le_admissibleLengthAt_v pathGraphThreeOrderedMatching 0).trans
      (admissibleLengthAt_le_orderedL0 pathGraphThreeOrderedMatching 0)

lemma orderedL1_pathGraphThreeOrderedMatching :
    orderedL1 pathGraphThreeOrderedMatching = 0 := by
  refine orderedL1_eq_zero_of_isIndepSet ?_
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
  exact absurd (congrArg pathGraphThreeOrderedMatching.v (Subsingleton.elim i j)) hne

lemma alternatingLength_pathGraphThreeOrderedMatching :
    alternatingLength (pathGraph 3) pathGraphThreeOrderedMatching.edgeSet = 1 := by
  rw [alternatingLength_eq_max_orderedL0_orderedL1, orderedL0_pathGraphThreeOrderedMatching,
    orderedL1_pathGraphThreeOrderedMatching]
  simp

/-- Under `IsLiteralAlternatingWalk` (without requiring both end-edges to belong to `M`),
`pathGraph 3` with the ordered matching `{s(0, 1)}` admits the length-`2` walk `0 - 1 - 2`,
strictly exceeding `max (orderedL0 M) (orderedL1 M) = 1`. -/
theorem exists_literalAlternatingWalk_length_two_pathGraph_three :
    ∃ p : (pathGraph 3).Walk 0 2,
      IsLiteralAlternatingWalk (pathGraph 3) pathGraphThreeOrderedMatching.edgeSet p ∧
        p.length = 2 ∧
        max (orderedL0 pathGraphThreeOrderedMatching)
          (orderedL1 pathGraphThreeOrderedMatching) = 1 := by
  let p : (pathGraph 3).Walk 0 2 :=
    Walk.cons (by decide : (pathGraph 3).Adj 0 1)
      (Walk.cons (by decide : (pathGraph 3).Adj 1 2) Walk.nil)
  refine ⟨p, ⟨by simp [p], ?_⟩, rfl, ?_⟩
  · rw [pathGraphThreeOrderedMatching_edgeSet]
    simp only [p, Walk.edges_cons, Walk.edges_nil]
    rw [List.isChain_cons]
    refine ⟨fun x hx ↦ ?_, List.IsChain.singleton _⟩
    simp only [List.head?_cons, Option.mem_some_iff] at hx
    subst hx; simp
  · rw [orderedL0_pathGraphThreeOrderedMatching, orderedL1_pathGraphThreeOrderedMatching]; simp

/-- An ordered matching presentation of `{s(0, 1), s(2, 3)}` in `pathGraph 4` with
`u = ![0, 3]` and `v = ![1, 2]`. -/
@[expose] def pathGraphFourOrderedMatching : OrderedMatchingPresentation (pathGraph 4) 2 :=
  ⟨(fun i : Fin 2 ↦ if i = 0 then (0 : Fin 4) else 3,
    fun i : Fin 2 ↦ if i = 0 then (1 : Fin 4) else 2),
    fun i ↦ by fin_cases i <;> decide,
    fun i j ↦ by fin_cases i <;> fin_cases j <;> decide,
    fun i j heq ↦ by fin_cases i <;> fin_cases j <;> simp_all,
    fun i j heq ↦ by fin_cases i <;> fin_cases j <;> simp_all,
    by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne; fin_cases i <;> fin_cases j <;> simp_all [pathGraph_adj],
    fun i j hadj ↦ by fin_cases i <;> fin_cases j <;> simp_all [pathGraph_adj]⟩

lemma pathGraphFourOrderedMatching_edgeSet :
    pathGraphFourOrderedMatching.edgeSet = {s((0 : Fin 4), 1), s(2, 3)} := by
  ext e
  simp only [OrderedMatchingPresentation.mem_edgeSet_iff, OrderedMatchingPresentation.u_def,
    OrderedMatchingPresentation.v_def, pathGraphFourOrderedMatching,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩; fin_cases i <;> simp [Sym2.eq_swap]
  · rintro (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, by simp [Sym2.eq_swap]⟩

lemma alternatingLength_pathGraphFourOrderedMatching :
    alternatingLength (pathGraph 4) {s((0 : Fin 4), 1), s(2, 3)} = 3 := by
  rw [← pathGraphFourOrderedMatching_edgeSet]
  refine le_antisymm ?_ ?_
  · rw [alternatingLength_le_iff]
    intro x y p hp
    have hbound : ∀ k : Fin 2, admissibleLengthAt pathGraphFourOrderedMatching
        (pathGraphFourOrderedMatching.v k) ≤ 1 := by
      intro k
      rw [admissibleLengthAt_le_iff]
      intro z q hq
      by_contra! hgt
      obtain ⟨_, _, j', _, hadj12, _, hlt, _⟩ :=
        admissibleWalk_v_step1 pathGraphFourOrderedMatching hq hgt
      fin_cases k <;> fin_cases j' <;>
        simp_all [OrderedMatchingPresentation.u_def, OrderedMatchingPresentation.v_def,
          pathGraphFourOrderedMatching, pathGraph_adj]
    have hL0 : orderedL0 pathGraphFourOrderedMatching ≤ 3 := by
      rw [orderedL0_le_iff]; intro i; exact (hbound i).trans (by omega)
    have hL1 : orderedL1 pathGraphFourOrderedMatching ≤ 3 := by
      rw [orderedL1_le_iff]; intro i j _; have := hbound i; have := hbound j; omega
    have hmax := length_le_alternatingLength hp
    rw [alternatingLength_eq_max_orderedL0_orderedL1] at hmax
    exact le_trans hmax (by exact_mod_cast max_le hL0 hL1)
  · let p : (pathGraph 4).Walk 0 3 :=
      Walk.cons (by decide : (pathGraph 4).Adj 0 1)
        (Walk.cons (by decide : (pathGraph 4).Adj 1 2)
          (Walk.cons (by decide : (pathGraph 4).Adj 2 3) Walk.nil))
    have hp : IsAlternatingWalk (pathGraph 4) pathGraphFourOrderedMatching.edgeSet p := by
      rw [isAlternatingWalk_iff_odd_length]
      refine ⟨⟨1, by simp [p]⟩, fun m hm ↦ ?_⟩
      match m with
      | 0 => simp [p, pathGraphFourOrderedMatching_edgeSet]
      | 1 => simp [p, pathGraphFourOrderedMatching_edgeSet]
      | 2 => simp [p, pathGraphFourOrderedMatching_edgeSet]
      | m + 3 => simp [p] at hm
    simpa [p] using length_le_alternatingLength hp

private lemma pathGraph_four_edge_cases {e : Sym2 (Fin 4)} (he : e ∈ (pathGraph 4).edgeSet) :
    e = s((0 : Fin 4), 1) ∨ e = s(1, 2) ∨ e = s(2, 3) := by
  induction e using Sym2.ind with
  | _ a b =>
    have hadj : (pathGraph 4).Adj a b := he
    fin_cases a <;> fin_cases b <;> simp_all [pathGraph_adj, Sym2.eq_swap]

private lemma pathGraph_four_matching_subset_singleton {M : Finset (Sym2 (Fin 4))}
    (hM : (pathGraph 4).IsMatchingSet (M : Set (Sym2 (Fin 4))))
    (h12 : s((1 : Fin 4), 2) ∈ M) : M ⊆ {s((1 : Fin 4), 2)} := by
  intro e he
  by_cases heq : e = s(1, 2)
  · simpa using heq
  · have hdisj := hM.2 (Finset.mem_coe.mpr h12) (Finset.mem_coe.mpr he) (Ne.symm heq)
    dsimp only at hdisj; rw [Set.disjoint_left] at hdisj
    rcases pathGraph_four_edge_cases (hM.1 (Finset.mem_coe.mpr he)) with rfl | rfl | rfl
    · exact absurd (Sym2.mem_mk_right 0 1) (hdisj (Sym2.mem_mk_left 1 2))
    · exact absurd rfl heq
    · exact absurd (Sym2.mem_mk_left 2 3) (hdisj (Sym2.mem_mk_right 1 2))

private lemma pathGraph_four_matching_card_le_two {M : Finset (Sym2 (Fin 4))}
    (hM : (pathGraph 4).IsMatchingSet (M : Set (Sym2 (Fin 4)))) : M.card ≤ 2 := by
  by_cases h12 : s((1 : Fin 4), 2) ∈ M
  · exact ((Finset.card_le_card (pathGraph_four_matching_subset_singleton hM h12)).trans
      (Finset.card_singleton _).le).trans (by omega)
  · have hsub : M ⊆ {s((0 : Fin 4), 1), s(2, 3)} := fun e he ↦ by
      rcases pathGraph_four_edge_cases (hM.1 (Finset.mem_coe.mpr he)) with rfl | rfl | rfl
      · simp
      · exact absurd he h12
      · simp
    exact (Finset.card_le_card hsub).trans Finset.card_le_two

/-- Non-degenerate witness on `pathGraph 4`: $\nu_o(P_4) = 2$. -/
theorem orderedMatchingNumber_pathGraph_four_eq_two :
    orderedMatchingNumber (pathGraph 4) = 2 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨M, hM, hcard⟩ := exists_isOrderedMatching_card_eq_orderedMatchingNumber (pathGraph 4)
    rw [← hcard]; exact pathGraph_four_matching_card_le_two hM.isMatchingSet
  · have hM : IsOrderedMatching (pathGraph 4)
        (({s((0 : Fin 4), 1), s(2, 3)} : Finset (Sym2 (Fin 4))) : Set (Sym2 (Fin 4))) := by
      refine ⟨2, pathGraphFourOrderedMatching, ?_⟩
      simpa using pathGraphFourOrderedMatching_edgeSet
    have hcard : ({s((0 : Fin 4), 1), s(2, 3)} : Finset (Sym2 (Fin 4))).card = 2 :=
      Finset.card_pair (by decide)
    rw [← hcard]; exact le_orderedMatchingNumber hM

/-- Separation witness at `t = 1` on `pathGraph 4`: $\alpha_1(P_4) = 1$. -/
theorem orderedAlternatingNumber_pathGraph_four_one_eq_one :
    orderedAlternatingNumber (pathGraph 4) 1 = 1 := by
  refine le_antisymm ?_
    (one_le_orderedAlternatingNumber_of_edgeSet_nonempty le_rfl ⟨s(0, 1), by decide⟩)
  obtain ⟨M, hM, hlen, hcard⟩ :=
    exists_isOrderedMatching_card_eq_orderedAlternatingNumber (pathGraph 4) 1
  rw [← hcard]
  by_contra! hgt
  have hle2 := pathGraph_four_matching_card_le_two hM.isMatchingSet
  have h12 : s((1 : Fin 4), 2) ∉ M := fun hmem ↦ by
    have hle1 := (Finset.card_le_card
      (pathGraph_four_matching_subset_singleton hM.isMatchingSet hmem)).trans
      (Finset.card_singleton _).le
    omega
  have hsub : M ⊆ {s((0 : Fin 4), 1), s(2, 3)} := fun e he ↦ by
    rcases pathGraph_four_edge_cases (hM.isMatchingSet.1 (Finset.mem_coe.mpr he)) with
      rfl | rfl | rfl
    · simp
    · exact absurd he h12
    · simp
  have hMeq : M = {s((0 : Fin 4), 1), s(2, 3)} :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair (by decide)]; omega)
  rw [hMeq] at hlen
  simp only [Finset.coe_insert, Finset.coe_singleton,
    alternatingLength_pathGraphFourOrderedMatching] at hlen
  norm_num at hlen

/-- Separation witness at `t = 2` on `pathGraph 4`: $\alpha_2(P_4) = 2$. -/
theorem orderedAlternatingNumber_pathGraph_four_two_eq_two :
    orderedAlternatingNumber (pathGraph 4) 2 = 2 := by
  refine le_antisymm ?_ ?_
  · exact (orderedAlternatingNumber_le_orderedMatchingNumber (pathGraph 4) 2).trans_eq
      orderedMatchingNumber_pathGraph_four_eq_two
  · have hM : IsOrderedMatching (pathGraph 4)
        (({s((0 : Fin 4), 1), s(2, 3)} : Finset (Sym2 (Fin 4))) : Set (Sym2 (Fin 4))) := by
      refine ⟨2, pathGraphFourOrderedMatching, ?_⟩
      simpa using pathGraphFourOrderedMatching_edgeSet
    have hcard : ({s((0 : Fin 4), 1), s(2, 3)} : Finset (Sym2 (Fin 4))).card = 2 :=
      Finset.card_pair (by decide)
    rw [← hcard]
    refine le_orderedAlternatingNumber hM ?_
    simp only [Finset.coe_insert, Finset.coe_singleton,
      alternatingLength_pathGraphFourOrderedMatching]
    norm_num

end Witnesses

end Papers.arxiv_2607_04231
