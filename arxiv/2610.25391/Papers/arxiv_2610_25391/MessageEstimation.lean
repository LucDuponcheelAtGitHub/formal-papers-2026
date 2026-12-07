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

public import Papers.arxiv_2610_25391.LocalTIDScales
public import Papers.arxiv_2610_25391.TreeBallMessageTail

import PaperLib.Combinatorics.GraphCurvature.SimpleCycle
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Estimation of Local Tree Messages on Sparse Binomial Random Graphs

Formalizes `lem:message-estimation` and the unicyclic-core exponential tail
(`eq:unicyclic-message-joint-tail`) on `G(Fin n, d / n)` from Section 3.3 of
`arXiv:2610.25391v2` (`section/coupling-independence.tex`, lines 650–874), building on the
local tree message definitions and tree-ball tail in
`Papers.arxiv_2610_25391.TreeBallMessageTail`, using standard Lean axioms only.

All declarations reside in `namespace Papers.arxiv_2610_25391`.

## Main declarations

- `Papers.arxiv_2610_25391.coreEdges`, `Papers.arxiv_2610_25391.coreGraph`,
  `Papers.arxiv_2610_25391.unicyclicCoreEvent`: rooted unicyclic core graph and event.
- `Papers.arxiv_2610_25391.prob_unicyclicCoreEvent_localTreeMsgY_gt_le`
  (`eq:unicyclic-message-joint-tail`).
- `Papers.arxiv_2610_25391.message_estimation` (`lem:message-estimation`).

## Source correspondence

`section/coupling-independence.tex` (`arXiv:2610.25391v2`),
Section 3.3.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_25391

open Filter Finset MeasureTheory ProbabilityTheory Real SimpleGraph unitInterval
open scoped ENNReal NNReal ProbabilityTheory Topology

attribute [local instance] fintypeContractedNode decidableEqContractedNode

/-! ### 4. Unicyclic Core, Core Existence, and Exponential Tail -/

section UnicyclicCoreTail

/-- Edge set of the unicyclic core: path `seq 0 — ... — seq (k - 1)` plus
`s(seq (k - 1), seq pos)`. -/
def coreEdges {n k : ℕ} (seq : Fin k → Fin n) (pos : Fin k) : Finset (Sym2 (Fin n)) :=
  ((Finset.range (k - 1)).attach.image fun i ↦
    s(seq ⟨i.1, by have := Finset.mem_range.mp i.2; omega⟩,
      seq ⟨i.1 + 1, by have := Finset.mem_range.mp i.2; omega⟩)) ∪
  {s(seq ⟨k - 1, by have := pos.2; omega⟩, seq pos)}

/-- The unicyclic core graph `H` on `Fin n` with edge set `coreEdges seq pos`. -/
def coreGraph {n k : ℕ} (seq : Fin k → Fin n) (pos : Fin k) : SimpleGraph (Fin n) :=
  SimpleGraph.fromEdgeSet (coreEdges seq pos : Set (Sym2 (Fin n)))

private lemma coreGraph_adj_step {n k : ℕ} {seq : Fin k → Fin n} (hinj : Function.Injective seq)
    (pos : Fin k) {i : ℕ} (hi : i + 1 < k) :
    (coreGraph seq pos).Adj (seq ⟨i, by omega⟩) (seq ⟨i + 1, hi⟩) := by
  rw [coreGraph, fromEdgeSet_adj]; refine ⟨?_, fun h ↦ by have := hinj h; simp at this⟩
  exact Finset.mem_union_left _ <| Finset.mem_image.mpr
    ⟨⟨i, Finset.mem_range.mpr (by omega)⟩, Finset.mem_attach _ _, rfl⟩

private lemma coreGraph_adj_close {n k : ℕ} {seq : Fin k → Fin n} (hinj : Function.Injective seq)
    {pos : Fin k} (hpos : pos.1 + 3 ≤ k) :
    (coreGraph seq pos).Adj (seq ⟨k - 1, by omega⟩) (seq pos) := by
  rw [coreGraph, fromEdgeSet_adj]
  refine ⟨Finset.mem_union_right _ (Finset.mem_singleton_self _), fun h ↦ ?_⟩
  have := congrArg Fin.val (hinj h); dsimp only at this; omega

private lemma coreGraph_adj_verts {n k : ℕ} (seq : Fin k → Fin n) (pos : Fin k) {u v : Fin n}
    (hadj : (coreGraph seq pos).Adj u v) :
    u ∈ Finset.univ.image seq ∧ v ∈ Finset.univ.image seq := by
  rw [coreGraph, fromEdgeSet_adj] at hadj
  rcases Finset.mem_union.mp hadj.1 with hp | hc
  · obtain ⟨_, _, hi⟩ := Finset.mem_image.mp hp
    rcases Sym2.eq_iff.mp hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨by simp, by simp⟩
  · rcases Sym2.eq_iff.mp (Finset.mem_singleton.mp hc) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      exact ⟨by simp, by simp⟩

lemma coreGraph_card_edgeFinset {n k : ℕ} {seq : Fin k → Fin n} (hinj : Function.Injective seq)
    {pos : Fin k} (hpos : pos.1 + 3 ≤ k) [DecidableRel (coreGraph seq pos).Adj] :
    (coreGraph seq pos).edgeFinset.card = k := by
  have hedge : (coreGraph seq pos).edgeFinset = coreEdges seq pos := by
    ext e; rw [mem_edgeFinset, coreGraph, edgeSet_fromEdgeSet, Set.mem_sdiff, Finset.mem_coe,
      Set.mem_ofPred_eq]; refine ⟨(·.1), fun he ↦ ⟨he, fun hdiag ↦ ?_⟩⟩
    rcases Finset.mem_union.mp he with hp | hc
    · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp
      have := hinj (Sym2.mk_isDiag_iff.mp hdiag); simp at this
    · rw [Finset.mem_singleton.mp hc] at hdiag
      have := congrArg Fin.val (hinj (Sym2.mk_isDiag_iff.mp hdiag)); dsimp at this; omega
  rw [hedge, coreEdges]
  let f (i : {i // i ∈ Finset.range (k - 1)}) : Sym2 (Fin n) :=
    s(seq ⟨i.1, by have := Finset.mem_range.mp i.2; omega⟩,
      seq ⟨i.1 + 1, by have := Finset.mem_range.mp i.2; omega⟩)
  have hf_inj : Function.Injective f := fun _ _ hab ↦ Subtype.ext <| by
    rcases Sym2.eq_iff.mp hab with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact congrArg Fin.val (hinj h1)
    · have := congrArg Fin.val (hinj h1); have := congrArg Fin.val (hinj h2); dsimp at *; omega
  have hnot : s(seq ⟨k - 1, by omega⟩, seq pos) ∉
      (Finset.range (k - 1)).attach.image f := fun h ↦ by
    obtain ⟨_, _, hi⟩ := Finset.mem_image.mp h
    rcases Sym2.eq_iff.mp hi with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      (have := congrArg Fin.val (hinj h1); have := congrArg Fin.val (hinj h2); dsimp at *; omega)
  rw [Finset.union_comm, Finset.singleton_union, Finset.card_insert_of_notMem hnot,
    Finset.card_image_of_injective _ hf_inj, Finset.card_attach, Finset.card_range]; omega

/-- Event `\mathcal{A}_{v, H}` that `G[closedBall G v L₀]` is unicyclic and contains the core
`coreGraph seq pos` rooted at `v = seq ⟨0, ...⟩` (`eq:unicyclic-message-joint-tail`). -/
def unicyclicCoreEvent {n k : ℕ} (seq : Fin k → Fin n) (pos : Fin k) (L₀ : ℕ) :
    Set (SimpleGraph (Fin n)) := by
  classical
  exact {G : SimpleGraph (Fin n) |
    let v := seq ⟨0, Nat.zero_lt_of_lt pos.2⟩
    (G.induce (closedBall G v L₀ : Set (Fin n))).IsUnicyclic ∧
    coreGraph seq pos ≤ G ∧ ∀ j : Fin k, seq j ∈ closedBall G v L₀}

private lemma exists_seqPath {V : Type*} {G : SimpleGraph V} {k : ℕ} {f : Fin k → V}
    (hinj : Function.Injective f)
    (hstep : ∀ i : ℕ, (hi : i + 1 < k) → G.Adj (f ⟨i, by omega⟩) (f ⟨i + 1, hi⟩)) :
    ∀ {a b : ℕ} (ha : a < k) (hb : b < k), a ≤ b →
      ∃ w : G.Walk (f ⟨a, ha⟩) (f ⟨b, hb⟩), w.IsPath ∧ w.length = b - a ∧
        (∀ z ∈ w.support, ∃ i : Fin k, a ≤ i.1 ∧ i.1 ≤ b ∧ f i = z) ∧
        (∀ e ∈ w.edges, ∃ (i : ℕ) (hi : i + 1 < k),
          a ≤ i ∧ i + 1 ≤ b ∧ s(f ⟨i, by omega⟩, f ⟨i + 1, hi⟩) = e)
  | a, b, ha, hb, hab => by
    by_cases h : a = b
    · subst h
      exact ⟨.nil, .nil, by simp,
        fun z hz ↦ ⟨⟨a, ha⟩, le_rfl, le_rfl, by simpa [eq_comm] using hz⟩,
        fun _ he ↦ by simp at he⟩
    · obtain ⟨w, hwp, hwl, hws, hwe⟩ :=
        exists_seqPath hinj hstep (a := a + 1) (by omega) hb (by omega)
      refine ⟨.cons (hstep a (by omega)) w, hwp.cons fun hm ↦ ?_, by simp [hwl]; omega,
        fun z hz ↦ (List.mem_cons.mp hz).elim (fun h1 ↦ ⟨⟨a, ha⟩, le_rfl, hab, h1.symm⟩)
          (fun hz' ↦ let ⟨i, h1, h2, hi⟩ := hws z hz'; ⟨i, by omega, h2, hi⟩),
        fun e he ↦ (List.mem_cons.mp he).elim (fun h1 ↦ ⟨a, by omega, le_rfl, by omega, h1.symm⟩)
          (fun he' ↦ let ⟨i, hi, h1, h2, h3⟩ := hwe e he'; ⟨i, hi, by omega, h2, h3⟩)⟩
      obtain ⟨i, h1, _, hi⟩ := hws _ hm; have := congrArg Fin.val (hinj hi); dsimp at this; omega
termination_by a b _ _ _ => b - a

private lemma walk_split_at_core {V : Type*} {G : SimpleGraph V} {S : Finset V} {e₀ : Sym2 V}
    (he₀ : ∀ z ∈ e₀, z ∈ S) {x u : V} (q : G.Walk x u) (hu : u ∈ S) :
    ∃ s ∈ S, ∃ q₁ : (G.deleteEdges {e₀}).Walk x s, ∃ q₂ : G.Walk s u,
      (∀ z ∈ q₁.support, z ∈ S → z = s) ∧ q₁.length + q₂.length ≤ q.length := by
  induction q with
  | nil => exact ⟨_, hu, .nil, .nil, fun _ hz _ ↦ by simpa using hz, le_rfl⟩
  | @cons x y u hadj q' ih =>
    by_cases hx : x ∈ S
    · exact ⟨x, hx, .nil, .cons hadj q', fun _ hz _ ↦ by simpa using hz, by simp⟩
    · obtain ⟨s, hsS, q₁', q₂, hsupp, hlen⟩ := ih hu
      exact ⟨s, hsS, .cons (deleteEdges_adj.mpr ⟨hadj, fun h ↦
          hx (he₀ x ((Set.mem_singleton_iff.mp h) ▸ Sym2.mem_mk_left x y))⟩) q₁', q₂,
        fun z hz hzS ↦ (List.mem_cons.mp hz).elim (fun h ↦ absurd (h ▸ hzS) hx) (hsupp z · hzS),
        by simp only [Walk.length_cons]; omega⟩

private lemma trail_split_at_edge {V : Type*} {G : SimpleGraph V} {e₀ : Sym2 V} :
    ∀ {x y : V} (p : G.Walk x y), p.IsTrail → e₀ ∈ p.edges →
      ∃ a b : V, s(a, b) = e₀ ∧ G.Adj a b ∧
        ∃ (p₁ : (G.deleteEdges {e₀}).Walk x a) (p₂ : (G.deleteEdges {e₀}).Walk b y),
          p₁.length + 1 + p₂.length = p.length
  | _, _, .nil, _, h => by simp at h
  | x, _, .cons hadj q, htr, he => by
    have hnd := htr.edges_nodup; rw [Walk.edges_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp he with rfl | hmem
    · have hq : ∀ e ∈ q.edges, e ∈ (G.deleteEdges {s(x, _)}).edgeSet := fun e heq ↦ by
        rw [edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]
        exact ⟨q.edges_subset_edgeSet heq, fun h ↦ hnd.1 (h ▸ heq)⟩
      exact ⟨x, _, rfl, hadj, .nil, q.transfer _ hq, by simp [Walk.length_transfer]; omega⟩
    · obtain ⟨a, b, hab, hadj_ab, p₁, p₂, hlen⟩ := trail_split_at_edge q htr.of_cons hmem
      exact ⟨a, b, hab, hadj_ab,
        .cons (deleteEdges_adj.mpr ⟨hadj, fun h ↦ hnd.1 (h ▸ hmem)⟩) p₁, p₂, by simp; omega⟩

/-- Deleting `e₀` from `G[B]` on `unicyclicCoreEvent` yields a tree `T'`, and `cycleVerts ⊆ S`. -/
private lemma unicyclicCore_isTree_delete {n k : ℕ} {seq : Fin k → Fin n}
    (hinj : Function.Injective seq) {pos : Fin k} (hpos : pos.1 + 3 ≤ k) {L₀ : ℕ}
    {G : SimpleGraph (Fin n)} (hG : G ∈ unicyclicCoreEvent seq pos L₀) :
    let v := seq ⟨0, Nat.zero_lt_of_lt pos.2⟩
    let B := closedBall G v L₀
    let sB : Fin k → (B : Set (Fin n)) := fun j ↦ ⟨seq j, hG.2.2 j⟩
    let e₀ : Sym2 (B : Set (Fin n)) := s(sB ⟨k - 1, by omega⟩, sB pos)
    ((G.induce (B : Set (Fin n))).deleteEdges {e₀}).IsTree ∧
      ∀ c ∈ cycleVerts G B, c.1 ∈ Finset.univ.image seq := by
  classical
  intro v B sB e₀
  have hsB_inj : Function.Injective sB := fun _ _ h ↦ hinj (congrArg Subtype.val h)
  obtain ⟨q, hqp, -, -, hqe⟩ := exists_seqPath (G := G.induce (B : Set (Fin n))) hsB_inj
    (fun i hi ↦ hG.2.1 (coreGraph_adj_step hinj pos hi))
    pos.2 (by omega : k - 1 < k) (by omega)
  have hadj_c : (G.induce (B : Set (Fin n))).Adj (sB ⟨k - 1, by omega⟩) (sB ⟨pos.1, pos.2⟩) :=
    hG.2.1 (coreGraph_adj_close hinj hpos)
  let c_core : (G.induce (B : Set (Fin n))).Walk (sB ⟨k - 1, by omega⟩) (sB ⟨k - 1, by omega⟩) :=
    Walk.cons hadj_c q
  have hc_cyc : c_core.IsCycle := by
    rw [Walk.isCycle_def]
    refine ⟨Walk.IsTrail.mk (by
      rw [Walk.edges_cons, List.nodup_cons]; refine ⟨fun hm ↦ ?_, hqp.isTrail.edges_nodup⟩
      obtain ⟨_, _, _, _, he⟩ := hqe e₀ hm
      rcases Sym2.eq_iff.mp he with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
        (have := congrArg Fin.val (hsB_inj ha); have := congrArg Fin.val (hsB_inj hb)
         dsimp at *; omega)),
      by simp [c_core], by simpa [c_core] using hqp.support_nodup⟩
  refine ⟨hG.1.deleteEdge_isTree_of_mem (γ := SimpleCycle.ofWalk c_core hc_cyc) (by
    rw [SimpleCycle.mem_edges_ofWalk_iff, Walk.edges_cons]; exact List.mem_cons_self),
    fun c hc ↦ ?_⟩
  obtain ⟨e, heγ, hce⟩ :=
    (mem_cycleVerts_iff_of_isUnicyclic G B hG.1 (SimpleCycle.ofWalk c_core hc_cyc) c).mp hc
  rw [SimpleCycle.mem_edges_ofWalk_iff] at heγ
  rcases List.mem_cons.mp heγ with rfl | heq
  · rcases Sym2.mem_iff.mp hce with rfl | rfl <;>
      exact Finset.mem_image_of_mem seq (Finset.mem_univ _)
  · obtain ⟨_, _, _, _, rfl⟩ := hqe e heq
    rcases Sym2.mem_iff.mp hce with rfl | rfl <;>
      exact Finset.mem_image_of_mem seq (Finset.mem_univ _)

/-- Core-distance equality and unique `T'`-anchor decomposition on `unicyclicCoreEvent`. -/
private lemma unicyclicCore_anchor {n k : ℕ} {seq : Fin k → Fin n} (hinj : Function.Injective seq)
    {pos : Fin k} (hpos : pos.1 + 3 ≤ k) {L₀ : ℕ} {G : SimpleGraph (Fin n)}
    (hG : G ∈ unicyclicCoreEvent seq pos L₀) :
    let v := seq ⟨0, Nat.zero_lt_of_lt pos.2⟩
    let B := closedBall G v L₀
    let sB : Fin k → (B : Set (Fin n)) := fun j ↦ ⟨seq j, hG.2.2 j⟩
    let e₀ : Sym2 (B : Set (Fin n)) := s(sB ⟨k - 1, by omega⟩, sB pos)
    let T' := (G.induce (B : Set (Fin n))).deleteEdges {e₀}
    let hT' : T'.IsTree := (unicyclicCore_isTree_delete hinj hpos hG).1
    let S := Finset.univ.image seq
    (∀ j : Fin k, (coreGraph seq pos).dist v (seq j) = G.dist v (seq j)) ∧
    (∀ x : (B : Set (Fin n)), ∃ s : (B : Set (Fin n)), s.1 ∈ S ∧
      (∀ z ∈ (treePath hT' s x).support, z.1 ∈ S → z = s) ∧
      (∀ (s' : (B : Set (Fin n))) (q : T'.Walk s' x),
        s'.1 ∈ S → (∀ z ∈ q.support, z.1 ∈ S → z = s') → s' = s) ∧
      G.dist v x.1 = G.dist v s.1 + T'.dist s x) := by
  classical
  intro v B sB e₀ T' hT' S
  let GB := G.induce (B : Set (Fin n))
  let vB : (B : Set (Fin n)) := ⟨v, mem_closedBall_self G v L₀⟩
  let SB : Finset (B : Set (Fin n)) := Finset.univ.image sB
  have hvB_SB : vB ∈ SB :=
    Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, Subtype.ext rfl⟩
  have hmemSB (x : (B : Set (Fin n))) : x ∈ SB ↔ x.1 ∈ S := by
    simp only [SB, S, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨j, congrArg Subtype.val hj⟩, fun ⟨j, hj⟩ ↦ ⟨j, Subtype.ext hj⟩⟩
  have hsB_inj : Function.Injective sB := fun _ _ h ↦ hinj (congrArg Subtype.val h)
  have hstepT (i : ℕ) (hi : i + 1 < k) : T'.Adj (sB ⟨i, by omega⟩) (sB ⟨i + 1, hi⟩) :=
    deleteEdges_adj.mpr ⟨hG.2.1 (coreGraph_adj_step hinj pos hi), fun h ↦ by
      rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp h) with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
        (have := congrArg Fin.val (hsB_inj ha); have := congrArg Fin.val (hsB_inj hb)
         dsimp at *; omega)⟩
  have hSB_tree : (T'.induce (SB : Set (B : Set (Fin n)))).IsTree := by
    refine ⟨?_, hT'.isAcyclic.induce _⟩
    have : Nonempty (SB : Set (B : Set (Fin n))) := ⟨⟨vB, hvB_SB⟩⟩
    have hreach (x : (SB : Set (B : Set (Fin n)))) :
        (T'.induce (SB : Set (B : Set (Fin n)))).Reachable
          ⟨sB ⟨0, by omega⟩, by simp [SB]⟩ x := by
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp x.2
      obtain ⟨w, -, -, hws, -⟩ :=
        exists_seqPath hsB_inj hstepT (by omega : 0 < k) j.2 (Nat.zero_le _)
      exact ⟨(show (⟨sB j, _⟩ : (SB : Set (B : Set (Fin n)))) = x from Subtype.ext hj) ▸
        w.induce (SB : Set _) fun z hz ↦ by obtain ⟨_, _, _, rfl⟩ := hws z hz; simp [SB]⟩
    exact ⟨fun a b ↦ (hreach a).symm.trans (hreach b)⟩
  have hT_edge_core {a b : (B : Set (Fin n))} (ha : a ∈ SB) (hb : b ∈ SB) (hadj : T'.Adj a b) :
      (coreGraph seq pos).Adj a.1 b.1 := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
    have h1 (x y : Fin k) (hxy : x.1 ≤ y.1) (h : T'.Adj (sB x) (sB y)) :
        (coreGraph seq pos).Adj (seq x) (seq y) := by
      obtain ⟨w, hwp, hwl, -, -⟩ := exists_seqPath hsB_inj hstepT x.2 y.2 hxy
      have h1p : (Walk.cons h Walk.nil : T'.Walk (sB x) (sB y)).IsPath :=
        Walk.IsPath.cons Walk.IsPath.nil (by simp [h.ne])
      have hlen : w.length = (Walk.cons h Walk.nil).length :=
        congrArg Walk.length <| (treePath_unique hT' hwp).trans (treePath_unique hT' h1p).symm
      rw [hwl, Walk.length_cons, Walk.length_nil] at hlen
      rw [show y = ⟨x.1 + 1, by omega⟩ from Fin.ext (by dsimp; omega)]
      exact coreGraph_adj_step hinj pos (by omega)
    exact (le_total i.1 j.1).elim (h1 i j · hadj) fun h ↦ (h1 j i h hadj.symm).symm
  have hT_walk_core {a b : (B : Set (Fin n))} (q : T'.Walk a b) (ha : a ∈ SB) (hb : b ∈ SB) :
      ∃ q' : (coreGraph seq pos).Walk a.1 b.1, q'.length ≤ q.length := by
    have hlift : ∀ {x y : (B : Set (Fin n))} (r : T'.Walk x y), (∀ z ∈ r.support, z ∈ SB) →
        ∃ r' : (coreGraph seq pos).Walk x.1 y.1, r'.length = r.length := by
      intro x y r hr
      induction r with
      | nil => exact ⟨.nil, rfl⟩
      | cons hadj r' ih =>
        obtain ⟨r'', hr''⟩ := ih fun z hz ↦ hr z (List.mem_cons_of_mem _ hz)
        exact ⟨.cons (hT_edge_core (hr _ List.mem_cons_self)
          (hr _ (List.mem_cons_of_mem _ r'.start_mem_support)) hadj) r'', by simp [hr'']⟩
    obtain ⟨r', hr'⟩ := hlift q.toPath.1 fun z hz ↦ mem_of_mem_treePath_of_isTree_induce hT'
      hSB_tree ha hb ((treePath_unique hT' q.toPath.2) ▸ hz)
    exact ⟨r', hr'.le.trans (Walk.length_bypass_le_length q)⟩
  have hcore_dist (j : Fin k) : (coreGraph seq pos).dist v (seq j) = G.dist v (seq j) := by
    apply le_antisymm
    · obtain ⟨p, hp⟩ := (hG.1.1 vB (sB j)).exists_walk_length_eq_dist
      have hdist_eq : p.length = G.dist v (seq j) :=
        hp.trans (induce_closedBall_dist_eq G v L₀ (sB j))
      have hp_path : p.toPath.1.length ≤ p.length := Walk.length_bypass_le_length p
      by_cases he : e₀ ∈ p.toPath.1.edges
      · obtain ⟨a, b, hab, _, p₁, p₂, hlen⟩ :=
          trail_split_at_edge p.toPath.1 p.toPath.2.isTrail he
        have haS : a ∈ SB := by
          rcases Sym2.eq_iff.mp hab with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp [SB]
        have hbS : b ∈ SB := by
          rcases Sym2.eq_iff.mp hab with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp [SB]
        have hab_c : (coreGraph seq pos).Adj a.1 b.1 := by
          rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact coreGraph_adj_close hinj hpos
          · exact (coreGraph_adj_close hinj hpos).symm
        obtain ⟨q₁, hq₁⟩ := hT_walk_core p₁ hvB_SB haS
        obtain ⟨q₂, hq₂⟩ := hT_walk_core p₂ hbS (Finset.mem_image_of_mem sB (Finset.mem_univ j))
        exact (SimpleGraph.dist_le (q₁.append (.cons hab_c q₂))).trans (by simp; omega)
      · let qT : T'.Walk vB (sB j) := p.toPath.1.transfer T' fun e he' ↦ by
          rw [edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]
          exact ⟨p.toPath.1.edges_subset_edgeSet he', fun h ↦ he (h ▸ he')⟩
        obtain ⟨q', hq'⟩ :=
          hT_walk_core qT hvB_SB (Finset.mem_image_of_mem sB (Finset.mem_univ j))
        exact (SimpleGraph.dist_le q').trans
          (hq'.trans ((Walk.length_transfer _ _ ▸ hp_path).trans hdist_eq.le))
    · obtain ⟨w, -, -, -, -⟩ := exists_seqPath hinj (fun i hi ↦ coreGraph_adj_step hinj pos hi)
        (by omega : 0 < k) j.2 (Nat.zero_le _)
      obtain ⟨q, hq⟩ := SimpleGraph.Reachable.exists_walk_length_eq_dist
        (⟨w⟩ : (coreGraph seq pos).Reachable v (seq j))
      exact (SimpleGraph.dist_le (q.map (Hom.ofLE hG.2.1))).trans (by simp [hq])
  refine ⟨hcore_dist, fun x ↦ ?_⟩
  let hits := Finset.univ.filter fun s : (B : Set (Fin n)) ↦
    s ∈ SB ∧ s ∈ (treePath hT' vB x).support
  obtain ⟨s, hs_hit, hs_max⟩ := Finset.exists_max_image hits (T'.dist vB)
    ⟨vB, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvB_SB, (treePath hT' vB x).start_mem_support⟩⟩
  obtain ⟨_, hsSB, hs_supp⟩ := Finset.mem_filter.mp hs_hit
  have hs_avoid : ∀ z ∈ (treePath hT' s x).support, z.1 ∈ S → z = s := fun z hz hzS ↦ by
    have := (mem_treePath_iff_dist hT' vB s x).mp hs_supp
    have := (mem_treePath_iff_dist hT' s z x).mp hz
    have := hT'.1.dist_triangle (u := vB) (v := s) (w := z)
    have := hT'.1.dist_triangle (u := vB) (v := z) (w := x)
    have := hs_max z (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (hmemSB z).mpr hzS, (mem_treePath_iff_dist hT' vB z x).mpr (by omega)⟩)
    exact (hT'.1.dist_eq_zero_iff.mp (by omega : T'.dist s z = 0)).symm
  have hs_uniq (s' : (B : Set (Fin n))) (q : T'.Walk s' x) (hs'S : s'.1 ∈ S)
      (hq_av : ∀ z ∈ q.support, z.1 ∈ S → z = s') : s' = s := by
    let p₁ := treePath hT' vB s'; let p₂ := q.toPath.1
    have hp₁_S (z : (B : Set (Fin n))) (hz : z ∈ p₁.support) : z ∈ SB :=
      mem_of_mem_treePath_of_isTree_induce hT' hSB_tree hvB_SB ((hmemSB s').mpr hs'S) hz
    have hp₂_av (z : (B : Set (Fin n))) (hz : z ∈ p₂.support) (hzSB : z ∈ SB) : z = s' :=
      hq_av z (Walk.support_toPath_subset_support q hz) ((hmemSB z).mp hzSB)
    have happ_path : (p₁.append p₂).IsPath := by
      rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
      refine ⟨(treePath_isPath hT' vB s').support_nodup,
        q.toPath.2.support_nodup.sublist (List.tail_sublist _), fun a ha b hb hab ↦ ?_⟩
      subst hab; have hnd := q.toPath.2.support_nodup
      rw [show p₂.support = s' :: p₂.support.tail by cases p₂ <;> rfl, List.nodup_cons] at hnd
      exact hnd.1 ((hp₂_av a (List.mem_of_mem_tail hb) (hp₁_S a ha)) ▸ hb)
    have happ_eq : p₁.append p₂ = treePath hT' vB x := treePath_unique hT' happ_path
    rcases (Walk.mem_support_append_iff p₁ p₂).mp (happ_eq ▸ hs_supp) with h1 | h2
    · have := (mem_treePath_iff_dist hT' vB s s').mp h1
      have := hs_max s' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmemSB s').mpr hs'S, by
        rw [← happ_eq, Walk.mem_support_append_iff]; exact Or.inl p₁.end_mem_support⟩)
      exact (hT'.1.dist_eq_zero_iff.mp (by omega : T'.dist s s' = 0)).symm
    · exact (hp₂_av s h2 hsSB).symm
  refine ⟨s, (hmemSB s).mp hsSB, hs_avoid, hs_uniq, le_antisymm ?_ ?_⟩
  · have h1 : GB.dist vB x ≤ GB.dist vB s + GB.dist s x := hG.1.1.dist_triangle
    obtain ⟨q, hq⟩ := (hT'.1 s x).exists_walk_length_eq_dist
    have h2 : GB.dist s x ≤ T'.dist s x :=
      (SimpleGraph.dist_le (q.map (Hom.ofLE (deleteEdges_le _)))).trans (by simp [hq])
    have := induce_closedBall_dist_eq G v L₀ x; have := induce_closedBall_dist_eq G v L₀ s
    dsimp only [GB, vB, B] at h1 h2; omega
  · obtain ⟨p, hp⟩ := (hG.1.1 vB x).exists_walk_length_eq_dist
    obtain ⟨s', hs'SB, q₁, q₂, hq₁, hlen⟩ := walk_split_at_core (S := SB) (e₀ := e₀)
      (fun z hz ↦ by rcases Sym2.mem_iff.mp hz with rfl | rfl <;> simp [SB]) p.reverse hvB_SB
    have hs'_eq : s' = s := hs_uniq s' q₁.reverse ((hmemSB s').mp hs'SB) fun z hz hzS ↦
      hq₁ z (by rwa [Walk.support_reverse, List.mem_reverse] at hz) ((hmemSB z).mpr hzS)
    subst hs'_eq
    have hd1 : T'.dist s' x ≤ q₁.length := by simpa [T'] using SimpleGraph.dist_le q₁.reverse
    have hd2 : G.dist v s'.1 ≤ q₂.length := by
      rw [← induce_closedBall_dist_eq G v L₀ s']; simpa using SimpleGraph.dist_le q₂.reverse
    have hp_len : p.length = G.dist v x.1 := hp.trans (induce_closedBall_dist_eq G v L₀ x)
    rw [Walk.length_reverse] at hlen; omega

/-- On `unicyclicCoreEvent seq pos L₀`, layered BFS initialized at `seq` with labels
`(coreGraph seq pos).dist v (seq j)` satisfies `BFSGood`. -/
lemma bfsGood_of_unicyclicCoreEvent {n k : ℕ} {seq : Fin k → Fin n} (hinj : Function.Injective seq)
    {pos : Fin k} (hpos : pos.1 + 3 ≤ k) {L₀ : ℕ} {G : SimpleGraph (Fin n)}
    (hG : G ∈ unicyclicCoreEvent seq pos L₀) :
    let v := seq ⟨0, Nat.zero_lt_of_lt pos.2⟩
    BFSGood G v L₀ seq (fun j ↦ (coreGraph seq pos).dist v (seq j)) := by
  classical
  intro v; let B := closedBall G v L₀
  let sB (j : Fin k) : (B : Set (Fin n)) := ⟨seq j, hG.2.2 j⟩
  let e₀ : Sym2 (B : Set (Fin n)) := s(sB ⟨k - 1, by omega⟩, sB pos)
  let T' := (G.induce (B : Set (Fin n))).deleteEdges {e₀}
  let hT' : T'.IsTree := (unicyclicCore_isTree_delete hinj hpos hG).1
  obtain ⟨hcore_dist, hanchor⟩ := unicyclicCore_anchor hinj hpos hG
  have he₀_S : ∀ z ∈ e₀, z.1 ∈ Finset.univ.image seq := fun z hz ↦ by
    rcases Sym2.mem_iff.mp hz with rfl | rfl <;>
      exact Finset.mem_image_of_mem seq (Finset.mem_univ _)
  have hadj_del {x y : (B : Set (Fin n))} (hxS : x.1 ∉ Finset.univ.image seq)
      (hadj : G.Adj x.1 y.1) : T'.Adj x y := deleteEdges_adj.mpr
    ⟨hadj, fun h ↦ hxS (he₀_S x ((Set.mem_singleton_iff.mp h) ▸ Sym2.mem_mk_left x y))⟩
  have hsingle_av {x y : (B : Set (Fin n))} (hxS : x.1 ∉ Finset.univ.image seq) (h : T'.Adj y x) :
      ∀ z ∈ (Walk.cons h Walk.nil).support, z.1 ∈ Finset.univ.image seq → z = y :=
    fun z hz hzS ↦ by
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hz
      exact hz.elim id fun h ↦ absurd (h ▸ hzS) hxS
  refine ⟨hinj, by simp [v],
    fun x hx ↦ by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx; exact hG.2.2 j, hcore_dist,
    fun x hx y₁ hy₁ y₂ hy₂ hadj₁ hle₁ hadj₂ hle₂ ↦ ?_, fun x hx y hyS hadj ↦ ?_⟩
  · obtain ⟨hxB, hxS⟩ := Finset.mem_sdiff.mp hx; let xB : (B : Set (Fin n)) := ⟨x, hxB⟩
    obtain ⟨s, _, _, hs_uniq, hdx⟩ := hanchor xB
    have hpred (y : Fin n) (hyB : y ∈ B) (hadj : G.Adj x y) (hle : G.dist v y ≤ G.dist v x) :
        (⟨y, hyB⟩ : (B : Set (Fin n))) = (treePath hT' s xB).getVert (T'.dist s xB - 1) := by
      let yB : (B : Set (Fin n)) := ⟨y, hyB⟩; have hadjT := hadj_del (x := xB) (y := yB) hxS hadj
      by_cases hyS : y ∈ Finset.univ.image seq
      · have hsy : yB = s := hs_uniq yB (.cons hadjT.symm .nil) hyS (hsingle_av hxS hadjT.symm)
        exact (tree_pred_eq_of_adj_dist_le hT' (r := s) hadjT (by rw [hsy]; simp)).1
      · obtain ⟨sy, hsyS, hsy_av, _, hdy⟩ := hanchor yB
        have hsy_eq : sy = s := hs_uniq sy ((treePath hT' sy yB).append (.cons hadjT.symm .nil))
          hsyS fun z hz hzS ↦ by
            rcases (Walk.mem_support_append_iff _ _).mp hz with h1 | h2
            · exact hsy_av z h1 hzS
            · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
                List.not_mem_nil, or_false] at h2
              rcases h2 with rfl | rfl
              · exact absurd hzS hyS
              · exact absurd hzS hxS
        subst hsy_eq
        exact (tree_pred_eq_of_adj_dist_le hT' (r := sy) hadjT
          (by dsimp only [T', B, sB, e₀, xB, yB, v] at hdx hdy hle ⊢; omega)).1
    exact congrArg Subtype.val ((hpred y₁ hy₁ hadj₁ hle₁).trans (hpred y₂ hy₂ hadj₂ hle₂).symm)
  · obtain ⟨hxB, hxS⟩ := Finset.mem_sdiff.mp hx; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hyS
    let xB : (B : Set (Fin n)) := ⟨x, hxB⟩; obtain ⟨s, _, _, hs_uniq, hdx⟩ := hanchor xB
    have hadjT := hadj_del (x := xB) (y := sB j) hxS hadj
    have hsy : sB j = s := hs_uniq (sB j) (.cons hadjT.symm .nil)
      (Finset.mem_image_of_mem seq (Finset.mem_univ j)) (hsingle_av hxS hadjT.symm)
    have hd1 : T'.dist s xB = 1 := by
      rw [← hsy]; exact SimpleGraph.dist_eq_one_iff_adj.mpr hadjT.symm
    have hdx' : G.dist v x = G.dist v (seq j) + T'.dist s xB := by
      simpa only [show s.1 = seq j from congrArg Subtype.val hsy.symm, xB] using hdx
    omega

/-- Deterministic domination of `localTreeMsgY` on `unicyclicCoreEvent seq pos L₀` by the core
cost plus the sum of shifted GW messages `gwTreeMsgCutY` attached to the `k` core seeds. -/
private lemma localTreeMsgY_le_core_sum_gwTreeMsgCutY {n k L D R r L₀ : ℕ}
    {seq : Fin k → Fin n} (hinj : Function.Injective seq) {pos : Fin k} (hpos : pos.1 + 3 ≤ k)
    {G : SimpleGraph (Fin n)} {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hD : 1 ≤ D)
    (hL₀ : 4 * L < L₀) (hG : G ∈ unicyclicCoreEvent seq pos L₀) :
    let v := seq ⟨0, Nat.zero_lt_of_lt pos.2⟩
    let initLabel : Fin k → ℕ := fun j ↦ (coreGraph seq pos).dist v (seq j)
    let forest := exploreForest L₀ seq initLabel G
    localTreeMsgY G v L D R r α ≤
      (k : ℝ) * (2 * ((D : ℝ) ^ R + 1)) +
        ∑ j : Fin k, ∑ i ∈ Finset.range (forest j []),
          gwTreeMsgCutY α D R r (L₀ + 1) (ulamHarrisShift [i] (forest j)) := by
  classical
  intro v initLabel forest
  let B := closedBall G v L₀; let J := localJ G v L; let S := Finset.univ.image seq
  let a₀ : ℝ := 2 * ((D : ℝ) ^ R + 1); have ha₀ : 0 ≤ a₀ := by positivity
  have hJ_subB : J ⊆ B := (localJ_subset_closedBall G v L).trans (closedBall_mono G v hL₀.le)
  have hTU_J : IsTreeOrUnicyclic (G.induce (J : Set (Fin n))) :=
    isTreeOrUnicyclic_induce_subset hJ_subB (connected_induce_localJ G v L) ⟨hG.1.1, hG.1.2.le⟩
  have hcyc_S : ∀ c ∈ cycleVerts G J, c.1 ∈ S := fun c hc ↦ by
    by_cases hJT : (G.induce (J : Set (Fin n))).IsTree
    · exact absurd (cycleVerts_eq_empty_of_isTree G J hJT ▸ hc) (Finset.notMem_empty _)
    · have hJU := isUnicyclic_of_isTreeOrUnicyclic_not_isTree hTU_J hJT
      obtain ⟨γJ, -, -⟩ := hJU.existsUnique_simpleCycle
      obtain ⟨_, wJ, hwJ, rfl⟩ := γJ.exists_ofWalk_eq
      obtain ⟨eJ, heJ, hce⟩ :=
        (mem_cycleVerts_iff_of_isUnicyclic G J hJU (SimpleCycle.ofWalk wJ hwJ) c).mp hc
      rw [SimpleCycle.mem_edges_ofWalk_iff] at heJ
      let ι : G.induce (J : Set (Fin n)) ↪g G.induce (B : Set (Fin n)) :=
        ⟨⟨fun x ↦ ⟨x.1, hJ_subB x.2⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩, Iff.rfl⟩
      refine (unicyclicCore_isTree_delete hinj hpos hG).2 (ι c) ?_
      rw [mem_cycleVerts_iff_of_isUnicyclic G B hG.1
        (SimpleCycle.ofWalk (wJ.map ι.toHom) (hwJ.map ι.injective))]
      exact ⟨Sym2.map ι eJ, by
          rw [SimpleCycle.mem_edges_ofWalk_iff, Walk.edges_map]; exact List.mem_map_of_mem heJ,
        Sym2.mem_map.mpr ⟨c, hce, rfl⟩⟩
  let T_J := contractedTree G J; have hT_J := isTree_contractedTree G J hTU_J
  let ρ := contractNode G J ⟨v, mem_localJ_self G v L⟩
  let CoreNodes : Finset (ContractedNode G J) :=
    Finset.univ.filter fun ω ↦ ∃ x : J, contractNode G J x = ω ∧ x.1 ∈ S
  have hmem_core_iff (x : J) : contractNode G J x ∈ CoreNodes ↔ x.1 ∈ S := by
    refine ⟨fun h ↦ ?_, fun hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, rfl, hx⟩⟩
    obtain ⟨_, y, hyx, hyS⟩ := Finset.mem_filter.mp h
    cases hc : isCycleNode G J (contractNode G J x)
    · exact ((existsUnique_contractNode_of_isCycleNode_false hc).unique rfl hyx) ▸ hyS
    · exact hcyc_S x ((isCycleNode_contractNode G J x).mp hc)
  have hnot_cyc_of_not_core {ω : ContractedNode G J} (h : ω ∉ CoreNodes) :
      isCycleNode G J ω = false := by
    obtain ⟨x, rfl⟩ := contractNode_surjective G J ω; by_contra hc
    simp only [Bool.not_eq_false] at hc
    exact h ((hmem_core_iff x).mpr (hcyc_S x ((isCycleNode_contractNode G J x).mp hc)))
  have hvS : v ∈ S := Finset.mem_image.mpr ⟨⟨0, Nat.zero_lt_of_lt pos.2⟩, Finset.mem_univ _, rfl⟩
  have hρ_core : ρ ∈ CoreNodes := (hmem_core_iff ⟨v, mem_localJ_self G v L⟩).mpr hvS
  obtain ⟨hcore_dist, hanchor⟩ := unicyclicCore_anchor hinj hpos hG
  have hcore_conn : (T_J.induce (CoreNodes : Set _)).Connected := by
    have : Nonempty (CoreNodes : Set (ContractedNode G J)) := ⟨⟨ρ, hρ_core⟩⟩
    have hwalkS : ∀ {x y : Fin n} (r : (coreGraph seq pos).Walk x y),
        x ∈ S → ∀ z ∈ r.support, z ∈ S := by
      intro x y r
      induction r with
      | nil => intro hx z hz; exact (List.mem_singleton.mp hz) ▸ hx
      | cons h _ ih =>
        intro hx z hz
        exact (List.mem_cons.mp hz).elim (· ▸ hx) (ih (coreGraph_adj_verts seq pos h).2 z)
    have hlift : ∀ {a b : Fin n} (r : (coreGraph seq pos).Walk a b)
        (hrS : ∀ z ∈ r.support, z ∈ S) (hrJ : ∀ z ∈ r.support, z ∈ J),
        (T_J.induce (CoreNodes : Set _)).Reachable
          ⟨contractNode G J ⟨a, hrJ a r.start_mem_support⟩,
            (hmem_core_iff _).mpr (hrS a r.start_mem_support)⟩
          ⟨contractNode G J ⟨b, hrJ b r.end_mem_support⟩,
            (hmem_core_iff _).mpr (hrS b r.end_mem_support)⟩ := by
      intro a b r
      induction r with
      | nil => intro _ _; exact Reachable.refl _
      | @cons a c b hadj r' ih =>
        intro hrS hrJ
        have haJ := hrJ a List.mem_cons_self
        have hcJ := hrJ c (List.mem_cons_of_mem _ r'.start_mem_support)
        have hstep : (T_J.induce (CoreNodes : Set _)).Reachable
            ⟨contractNode G J ⟨a, haJ⟩, (hmem_core_iff _).mpr (hrS a List.mem_cons_self)⟩
            ⟨contractNode G J ⟨c, hcJ⟩, (hmem_core_iff _).mpr
              (hrS c (List.mem_cons_of_mem _ r'.start_mem_support))⟩ := by
          by_cases heq : contractNode G J ⟨a, haJ⟩ = contractNode G J ⟨c, hcJ⟩
          · exact (Subtype.ext heq : (⟨_, _⟩ : (CoreNodes : Set _)) = ⟨_, _⟩) ▸ Reachable.refl _
          · exact Adj.reachable <| (contractedTree_adj_iff G J _ _).mpr
              ⟨heq, ⟨a, haJ⟩, ⟨c, hcJ⟩, rfl, rfl, hG.2.1 hadj⟩
        exact hstep.trans (ih (fun z hz ↦ hrS z (List.mem_cons_of_mem _ hz))
          (fun z hz ↦ hrJ z (List.mem_cons_of_mem _ hz)))
    have hreach (ω : (CoreNodes : Set (ContractedNode G J))) :
        (T_J.induce (CoreNodes : Set _)).Reachable ⟨ρ, hρ_core⟩ ω := by
      obtain ⟨_, x, hxω, hxS⟩ := Finset.mem_filter.mp ω.2
      obtain ⟨j, _, hjx⟩ := Finset.mem_image.mp hxS
      obtain ⟨w, -, -, -, -⟩ := exists_seqPath hinj (fun i hi ↦ coreGraph_adj_step hinj pos hi)
        (by omega : 0 < k) j.2 (Nat.zero_le _)
      obtain ⟨q, hq⟩ := SimpleGraph.Reachable.exists_walk_length_eq_dist
        (⟨w⟩ : (coreGraph seq pos).Reachable v (seq j))
      have hq_J : ∀ z ∈ q.support, z ∈ J := fun z hz ↦ by
        have h1 : G.dist v z ≤ ((q.takeUntil z hz).map (Hom.ofLE hG.2.1)).length :=
          SimpleGraph.dist_le _
        have h2 := Walk.length_takeUntil_le_length q hz
        rw [Walk.length_map] at h1; rw [hq, hcore_dist j] at h2
        have hdist_le : G.dist v z ≤ G.dist (seq ⟨0, Nat.zero_lt_of_lt pos.2⟩) x.1 := by
          have hle := h1.trans h2
          rwa [hjx] at hle
        have hrz : G.Reachable v z := ⟨(q.takeUntil z hz).map (Hom.ofLE hG.2.1)⟩
        by_cases h2T : (G.induce (closedBall G v (2 * L) : Set (Fin n))).IsTree
        · have hJeq : J = closedBall G v (2 * L) := localJ_eq_closedBall_two_of_isTree G v L h2T
          rw [hJeq, mem_closedBall]
          exact ⟨hrz, hdist_le.trans (mem_closedBall.mp (hJeq ▸ x.2)).2⟩
        · have hJeq : J = closedBall G v (4 * L) :=
            localJ_eq_closedBall_four_of_not_isTree G v L h2T
          rw [hJeq, mem_closedBall]
          exact ⟨hrz, hdist_le.trans (mem_closedBall.mp (hJeq ▸ x.2)).2⟩
      have hend_mem : contractNode G J ⟨seq j, hq_J (seq j) q.end_mem_support⟩ ∈ CoreNodes :=
        (hmem_core_iff _).mpr (hwalkS q hvS _ q.end_mem_support)
      have hstart_mem : contractNode G J ⟨v, hq_J v q.start_mem_support⟩ ∈ CoreNodes :=
        (hmem_core_iff _).mpr hvS
      have hend_eq : (⟨contractNode G J ⟨seq j, hq_J (seq j) q.end_mem_support⟩, hend_mem⟩ :
          (CoreNodes : Set (ContractedNode G J))) = ω :=
        Subtype.ext ((congrArg (contractNode G J) (Subtype.ext hjx)).trans hxω)
      exact (Subtype.ext rfl : (⟨contractNode G J ⟨v, hq_J v q.start_mem_support⟩, hstart_mem⟩ :
        (CoreNodes : Set _)) = ⟨ρ, hρ_core⟩) ▸ hend_eq ▸ hlift q (hwalkS q hvS) hq_J
    exact ⟨fun a b ↦ (hreach a).symm.trans (hreach b)⟩
  have hcore_cost : ∑ ω ∈ CoreNodes, contractCostY G J a₀ ω ≤ (k : ℝ) * a₀ := by
    let fib (ω : ContractedNode G J) := Finset.univ.filter fun x : J ↦ contractNode G J x = ω
    have hcost_fib (ω : ContractedNode G J) :
        contractCostY G J a₀ ω = ((fib ω).card : ℝ) * a₀ := by
      cases hc : isCycleNode G J ω
      · obtain ⟨x, hx, -⟩ := existsUnique_contractNode_of_isCycleNode_false hc
        rw [contractCostY_of_not_isCycleNode hc,
          show fib ω = {x} by
            simpa [fib] using fiber_contractNode_eq_singleton_of_isCycleNode_false hc hx]; simp
      · rw [contractCostY_of_isCycleNode hc,
          show fib ω = cycleVerts G J by
            simpa [fib] using fiber_contractNode_eq_cycleVerts_of_isCycleNode hc, mul_comm]
    have hdisj : (CoreNodes : Set (ContractedNode G J)).PairwiseDisjoint fib :=
      fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h1 h2 ↦
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hcard_le : (CoreNodes.biUnion fib).card ≤ k := by
      rw [← Finset.card_image_of_injective _ Subtype.val_injective]
      refine (Finset.card_le_card (t := Finset.univ.image seq) fun z hz ↦ ?_).trans
        (Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_fin]))
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨ω, hω, hxω⟩ := Finset.mem_biUnion.mp hx
      exact (hmem_core_iff x).mp ((Finset.mem_filter.mp hxω).2.symm ▸ hω)
    calc ∑ ω ∈ CoreNodes, contractCostY G J a₀ ω
        = ((∑ ω ∈ CoreNodes, (fib ω).card : ℕ) : ℝ) * a₀ := by
          rw [Nat.cast_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun ω _ ↦ hcost_fib ω
      _ = ((CoreNodes.biUnion fib).card : ℝ) * a₀ := by rw [Finset.card_biUnion hdisj]
      _ ≤ (k : ℝ) * a₀ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_le) ha₀
  let isGood := contractIsGood G J (highDegVerts G D) r
  let isGood' (ω : ContractedNode G J) : Bool := if ω ∈ CoreNodes then false else isGood ω
  let cost := contractCostY G J a₀
  have hmsg_le : localTreeMsgY G v L D R r α ≤ (k : ℝ) * a₀ +
      ∑ w ∈ treeBoundaryChildren hT_J ρ CoreNodes, treeMessageSub hT_J isGood' cost α ρ w := by
    rw [localTreeMsgY_eq_of_isTreeOrUnicyclic G v L D R r α hTU_J]
    have h1 := treeMessage_mono_bad hT_J (isGood₁ := isGood) (isGood₂ := isGood') cost
      hα0.le hα1.le (contractCostY_nonneg ha₀)
      (fun ω (h : isGood' ω = true) ↦ by
        dsimp only [isGood'] at h
        by_cases hm : ω ∈ CoreNodes
        · simp only [hm, ↓reduceIte] at h; exact Bool.noConfusion h
        · simp only [hm, ↓reduceIte] at h; exact h) ρ
    rw [treeMessage_bad_component_eq hT_J isGood' cost α hρ_core hcore_conn
      (fun _ hx ↦ by simp [isGood', hx])] at h1
    exact h1.trans (add_le_add hcore_cost le_rfl)
  have hBgood := bfsGood_of_unicyclicCoreEvent hinj hpos hG
  obtain ⟨_, huniq, hvprops, hch⟩ := exploreRun_reproduces_ball hBgood
  obtain ⟨hseed_root, _⟩ := seed_at_root_of_bfsGood hBgood
  let st := exploreRun L₀ seq initLabel G
  have hst_f (j : Fin k) (u : List ℕ) : st.forest j u = forest j u :=
    congrFun (congrFun (exploreForest_def L₀ seq initLabel G).symm j) u
  let sB (j : Fin k) : (B : Set (Fin n)) := ⟨seq j, hG.2.2 j⟩
  let e₀ : Sym2 (B : Set (Fin n)) := s(sB ⟨k - 1, by omega⟩, sB pos)
  let T' := (G.induce (B : Set (Fin n))).deleteEdges {e₀}
  have hT' : T'.IsTree := (unicyclicCore_isTree_delete hinj hpos hG).1
  have he₀_S : ∀ z ∈ e₀, z.1 ∈ S := fun z hz ↦ by
    rcases Sym2.mem_iff.mp hz with rfl | rfl <;>
      exact Finset.mem_image_of_mem seq (Finset.mem_univ _)
  have hCore_tree : (T_J.induce (CoreNodes : Set _)).IsTree := ⟨hcore_conn, hT_J.2.induce _⟩
  have hbound_child (w : ContractedNode G J) (hw : w ∈ treeBoundaryChildren hT_J ρ CoreNodes) :
      ∃ p : Fin k × ℕ, p.2 < forest p.1 [] ∧
        (∃ x_w : J, contractNode G J x_w = w ∧ st.vertOf p.1 [p.2] = some x_w.1) ∧
        treeMessageSub hT_J isGood' cost α ρ w ≤
          gwTreeMsgCutY α D R r (L₀ + 1) (ulamHarrisShift [p.2] (forest p.1)) := by
    obtain ⟨p, hpC, hwp, hwNotC⟩ := (mem_treeBoundaryChildren hT_J ρ CoreNodes w).mp hw
    let Dw := treeDescendants hT_J ρ w
    have hdesc_notC (ω' : ContractedNode G J) (hω' : ω' ∈ Dw) : ω' ∉ CoreNodes := fun hω'C ↦
      hwNotC (mem_of_mem_treePath_of_isTree_induce hT_J hCore_tree hρ_core hω'C
        ((mem_treeDescendants_iff_mem_path hT_J ρ w ω').mp hω'))
    have hpre_ex (ω' : ContractedNode G J) (hω' : ω' ∉ CoreNodes) :=
      existsUnique_contractNode_of_isCycleNode_false (hnot_cyc_of_not_core hω')
    let pre (ω' : ContractedNode G J) (hω' : ω' ∉ CoreNodes) : J := (hpre_ex ω' hω').choose
    have hpre_eq (ω' hω') : contractNode G J (pre ω' hω') = ω' := (hpre_ex ω' hω').choose_spec.1
    have hpre_notS (ω' hω') : (pre ω' hω').1 ∉ S :=
      fun hS ↦ hω' ((hpre_eq ω' hω') ▸ (hmem_core_iff _).mpr hS)
    have hpre_uniq (ω' hω') (x : J) (hx : contractNode G J x = ω') : x = pre ω' hω' :=
      (hpre_ex ω' hω').choose_spec.2 x hx
    have hsub_adjG {a b : ContractedNode G J} (ha : a ∉ CoreNodes) (hb : b ∉ CoreNodes)
        (hadj : T_J.Adj a b) : G.Adj (pre a ha).1 (pre b hb).1 := by
      have h1 := hpre_eq a ha; have h2 := hpre_eq b hb
      exact (contractedTree_adj_of_not_isCycleNode (h1.symm ▸ hnot_cyc_of_not_core ha)
        (h2.symm ▸ hnot_cyc_of_not_core hb)).mp (by rwa [h1, h2])
    obtain ⟨_, x_p, y_w, hxp, hyw, hadj_py⟩ :=
      (contractedTree_adj_iff G J p w).mp ((mem_treeChildren hT_J ρ p w).mp hwp).1
    obtain rfl := hpre_uniq w hwNotC y_w hyw
    have hxpS : x_p.1 ∈ S := (hmem_core_iff x_p).mp (hxp.symm ▸ hpC)
    let xpB : (B : Set (Fin n)) := ⟨x_p.1, hJ_subB x_p.2⟩
    let xwB : (B : Set (Fin n)) := ⟨(pre w hwNotC).1, hJ_subB (pre w hwNotC).2⟩
    have hadj_pwT : T'.Adj xpB xwB := deleteEdges_adj.mpr
      ⟨hadj_py, fun h ↦ hpre_notS w hwNotC
        (he₀_S xwB ((Set.mem_singleton_iff.mp h) ▸ Sym2.mem_mk_right xpB xwB))⟩
    obtain ⟨j_w, hj_w⟩ := hseed_root x_p.1 hxpS
    have hj_label : initLabel j_w = G.dist v x_p.1 := by
      have := (hvprops j_w [] x_p.1 hj_w).2.1; simpa [initLabel] using this.symm
    let ι : T_J.induce (Dw : Set (ContractedNode G J)) →g T' :=
      { toFun := fun z ↦ ⟨(pre z.1 (hdesc_notC z.1 z.2)).1,
          hJ_subB (pre z.1 (hdesc_notC z.1 z.2)).2⟩
        map_rel' := fun {a b} hab ↦ deleteEdges_adj.mpr
          ⟨hsub_adjG (hdesc_notC a.1 a.2) (hdesc_notC b.1 b.2) hab, fun h ↦
            hpre_notS a.1 (hdesc_notC a.1 a.2)
              (he₀_S ⟨(pre a.1 (hdesc_notC a.1 a.2)).1,
                hJ_subB (pre a.1 (hdesc_notC a.1 a.2)).2⟩
                ((Set.mem_singleton_iff.mp h) ▸ Sym2.mem_mk_left _ _))⟩ }
    have hι_inj : Function.Injective ι := fun a b hab ↦ Subtype.ext <| by
      have hpe : pre a.1 (hdesc_notC a.1 a.2) = pre b.1 (hdesc_notC b.1 b.2) :=
        Subtype.ext (Subtype.mk.inj hab)
      rw [← hpre_eq a.1 (hdesc_notC a.1 a.2), hpe, hpre_eq b.1 (hdesc_notC b.1 b.2)]
    have hdesc_dist (ω' : ContractedNode G J) (hω' : ω' ∈ Dw) :
        G.dist v (pre ω' (hdesc_notC ω' hω')).1 = G.dist v x_p.1 + 1 + T_J.dist w ω' := by
      let qD := (treePath hT_J w ω').induce (Dw : Set (ContractedNode G J)) fun z hz ↦
        mem_of_mem_treePath_of_isTree_induce hT_J (isTree_induce_treeDescendants hT_J ρ w)
          (self_mem_treeDescendants hT_J ρ w) hω' hz
      have hqD_len : qD.length = T_J.dist w ω' := by
        have hm := Walk.length_map (Embedding.induce (Dw : Set (ContractedNode G J))).toHom qD
        rw [Walk.map_induce] at hm; exact hm.symm.trans (length_treePath hT_J w ω')
      have hqD_P : qD.IsPath := by
        rw [Walk.isPath_def]
        have hm := Walk.support_map (Embedding.induce (Dw : Set (ContractedNode G J))).toHom qD
        rw [Walk.map_induce] at hm
        exact List.Nodup.of_map _ (hm ▸ (treePath_isPath hT_J w ω').support_nodup)
      let xωB : (B : Set (Fin n)) :=
        ⟨(pre ω' (hdesc_notC ω' hω')).1, hJ_subB (pre ω' (hdesc_notC ω' hω')).2⟩
      let qT : T'.Walk xwB xωB := qD.map ι
      have hqT_notS : ∀ z ∈ qT.support, z.1 ∉ S := fun z hz ↦ by
        rw [Walk.support_map, List.mem_map] at hz; obtain ⟨y, _, rfl⟩ := hz
        exact hpre_notS y.1 (hdesc_notC y.1 y.2)
      obtain ⟨s', _, _, hs'_uniq, hdxω⟩ := hanchor xωB
      have hs'_eq : xpB = s' := hs'_uniq xpB (Walk.cons hadj_pwT qT) hxpS fun z hz hzS ↦
        (List.mem_cons.mp hz).elim id fun hz' ↦ absurd hzS (hqT_notS z hz')
      have hdistT : T'.dist s' xωB = 1 + T_J.dist w ω' := by
        have hP' : (Walk.cons hadj_pwT qT).IsPath :=
          (hqD_P.map hι_inj).cons fun hm ↦ hqT_notS xpB hm hxpS
        rw [← hs'_eq, ← length_treePath hT' xpB xωB, ← treePath_unique hT' hP', Walk.length_cons,
          Walk.length_map, hqD_len]; omega
      rw [show s'.1 = x_p.1 from congrArg Subtype.val hs'_eq.symm] at hdxω
      dsimp only [xpB, xωB, T', B, sB, e₀, v] at hdxω hdistT ⊢; omega
    have hdxp_lt : G.dist v x_p.1 < L₀ :=
      lt_of_le_of_lt (mem_closedBall.mp (localJ_subset_closedBall G v L x_p.2)).2 hL₀
    obtain ⟨i_w, hi_w, hiw_v⟩ := (hch j_w [] x_p.1 hj_w hdxp_lt).2 (pre w hwNotC).1
      (Finset.mem_sdiff.mpr ⟨hJ_subB (pre w hwNotC).2, hpre_notS w hwNotC⟩) hadj_py
      (by simpa using hdesc_dist w (self_mem_treeDescendants hT_J ρ w))
    let ω_sub : List ℕ → ℕ := ulamHarrisShift [i_w] (forest j_w)
    have hsub_ex_aux : ∀ d : ℕ, ∀ ω' : ContractedNode G J, (hω' : ω' ∈ Dw) → T_J.dist w ω' = d →
        ∃ u : List ℕ, st.vertOf j_w (i_w :: u) = some (pre ω' (hdesc_notC ω' hω')).1 := fun d ↦ by
      induction d with
      | zero => intro ω' _ hd0; obtain rfl := hT_J.1.dist_eq_zero_iff.mp hd0; exact ⟨[], hiw_v⟩
      | succ d ih =>
        intro ω' hω' hd; let p' := (treePath hT_J w ω').getVert d
        have hd_lt : d < (treePath hT_J w ω').length := by
          dsimp only [T_J] at hd; rw [length_treePath hT_J w ω']; omega
        have hp'D : p' ∈ Dw := mem_of_mem_treePath_of_isTree_induce hT_J
          (isTree_induce_treeDescendants hT_J ρ w) (self_mem_treeDescendants hT_J ρ w) hω'
          (Walk.getVert_mem_support _ _)
        have hp'_dist : T_J.dist w p' = d :=
          dist_treePath_getVert hT_J w ω' (by rw [length_treePath hT_J w ω'] at hd_lt; omega)
        have hadj_p' : T_J.Adj p' ω' := by
          have := (treePath hT_J w ω').adj_getVert_succ hd_lt
          rwa [show (treePath hT_J w ω').getVert (d + 1) = ω' by
            rw [← hd, ← length_treePath hT_J w ω', Walk.getVert_length]] at this
        obtain ⟨u', hu'⟩ := ih p' hp'D hp'_dist
        have hdp'_lt : G.dist v (pre p' (hdesc_notC p' hp'D)).1 < L₀ :=
          lt_of_le_of_lt
            (mem_closedBall.mp (localJ_subset_closedBall G v L (pre p' (hdesc_notC p' hp'D)).2)).2
            hL₀
        obtain ⟨c, _, hc_v⟩ := (hch j_w (i_w :: u') (pre p' (hdesc_notC p' hp'D)).1 hu' hdp'_lt).2
          (pre ω' (hdesc_notC ω' hω')).1
          (Finset.mem_sdiff.mpr
            ⟨hJ_subB (pre ω' (hdesc_notC ω' hω')).2, hpre_notS ω' (hdesc_notC ω' hω')⟩)
          (hsub_adjG (hdesc_notC p' hp'D) (hdesc_notC ω' hω') hadj_p')
          (by rw [hdesc_dist ω' hω', hdesc_dist p' hp'D, hd, hp'_dist]; omega)
        exact ⟨u' ++ [c], hc_v⟩
    let subCode (ω' : ContractedNode G J) : List ℕ :=
      if hω' : ω' ∈ Dw then (hsub_ex_aux (T_J.dist w ω') ω' hω' rfl).choose else []
    have hsubCode_eq (ω' hω') :
        st.vertOf j_w (i_w :: subCode ω') = some (pre ω' (hdesc_notC ω' hω')).1 := by
      dsimp only [subCode]; split_ifs; exact (hsub_ex_aux (T_J.dist w ω') ω' hω' rfl).choose_spec
    have hsubCode_uniq (ω' hω') {u : List ℕ}
        (hu : st.vertOf j_w (i_w :: u) = some (pre ω' (hdesc_notC ω' hω')).1) : u = subCode ω' :=
      (List.cons.inj (congrArg Prod.snd <|
        (huniq _ (hJ_subB (pre ω' (hdesc_notC ω' hω')).2)).unique
        (y₁ := (j_w, i_w :: u)) (y₂ := (j_w, i_w :: subCode ω')) hu (hsubCode_eq ω' hω'))).2
    have hsubCode_len (ω') (hω' : ω' ∈ Dw) : (subCode ω').length = T_J.dist w ω' := by
      have h1 := (hvprops j_w (i_w :: subCode ω') _ (hsubCode_eq ω' hω')).2.1
      have h2 := hdesc_dist ω' hω'; dsimp only [initLabel, v] at hj_label h2
      rw [List.length_cons, hj_label] at h1; omega
    have hsubCode_alive (ω') (hω' : ω' ∈ Dw) : ulamHarrisAlive ω_sub (subCode ω') = true := by
      have hal := (hvprops j_w (i_w :: subCode ω') _ (hsubCode_eq ω' hω')).2.2
      rw [ulamHarrisAlive_cons, Bool.and_eq_true] at hal
      exact (show ulamHarrisShift [i_w] (st.forest j_w) = ω_sub from
        funext fun _ ↦ by simp [ω_sub, ulamHarrisShift_def, hst_f]) ▸ hal.2
    have hchild_map (ω') (hω' : ω' ∈ Dw) (u : ContractedNode G J)
        (hu : u ∈ treeChildren hT_J ρ ω') :
        ∃ c < ω_sub (subCode ω'), subCode u = subCode ω' ++ [c] := by
      have huD : u ∈ Dw :=
        treeDescendants_trans hT_J (mem_treeDescendants_of_mem_children hT_J hu) hω'
      obtain ⟨hadj_u, hstep_u⟩ := (mem_treeChildren hT_J ρ ω' u).mp hu
      have h1 := (mem_treeDescendants hT_J ρ w ω').mp hω'
      have h2 := (mem_treeDescendants hT_J ρ w u).mp huD
      have hd_lt : G.dist v (pre ω' (hdesc_notC ω' hω')).1 < L₀ :=
        lt_of_le_of_lt
          (mem_closedBall.mp (localJ_subset_closedBall G v L (pre ω' (hdesc_notC ω' hω')).2)).2 hL₀
      obtain ⟨c, hc, hcv⟩ := (hch j_w (i_w :: subCode ω') _ (hsubCode_eq ω' hω') hd_lt).2 _
        (Finset.mem_sdiff.mpr
          ⟨hJ_subB (pre u (hdesc_notC u huD)).2, hpre_notS u (hdesc_notC u huD)⟩)
        (hsub_adjG (hdesc_notC ω' hω') (hdesc_notC u huD) hadj_u)
        (by rw [hdesc_dist u huD, hdesc_dist ω' hω']; dsimp only [T_J] at h1 h2 hstep_u ⊢; omega)
      have hc' : c < ω_sub (subCode ω') := by
        change c < st.forest j_w (i_w :: subCode ω') at hc
        rw [hst_f] at hc
        exact hc
      exact ⟨c, hc', (hsubCode_uniq u huD hcv).symm⟩
    have hsub_dist_le (ω₁ ω₂) (h₁ : ω₁ ∈ Dw) (h₂ : ω₂ ∈ Dw) :
        ulamHarrisTreeDist (subCode ω₁) (subCode ω₂) ≤ T_J.dist ω₁ ω₂ :=
      ulamHarrisTreeDist_le_dist_of_child_map hT_J ρ (· ∈ Dw)
        (fun _ _ ha hb _ hz ↦
          mem_of_mem_treePath_of_isTree_induce hT_J
            (isTree_induce_treeDescendants hT_J ρ w) ha hb hz)
        subCode (fun a ha b _ hab hstep ↦
          let ⟨c, _, hc⟩ := hchild_map a ha b ((mem_treeChildren hT_J ρ a b).mpr ⟨hab, hstep⟩)
          ⟨c, hc⟩) h₁ h₂
    have hsub_msg := treeMessageSub_le_gwTreeMsgCut_of_embed hT_J ρ isGood' cost hα0.le hα1.le D R
      (L₀ + 1) ω_sub (gwNodeIsBadPlus D r (blockLen α r) ω_sub) (· ∈ Dw)
      (fun _ hx _ hu ↦ treeDescendants_trans hT_J (mem_treeDescendants_of_mem_children hT_J hu) hx)
      subCode (fun x hx ↦ by
        rw [hsubCode_len x hx]; have := hdesc_dist x hx
        have := (mem_closedBall.mp (localJ_subset_closedBall G v L (pre x (hdesc_notC x hx)).2)).2
        dsimp only [T_J] at *; omega)
      (fun x hx ↦ contractCostY_of_not_isCycleNode (hnot_cyc_of_not_core (hdesc_notC x hx)))
      (fun x hx hbad ↦ by
        have hxNotC := hdesc_notC x hx
        have hbad' : isGood x = false := by
          dsimp only [isGood'] at hbad
          rwa [ite_eq_right_iff.mpr fun h ↦ absurd h hxNotC] at hbad
        obtain ⟨ω'', hinit, hdist⟩ := (contractIsGood_eq_false_iff _ _ _ _ _).mp hbad'
        rw [gwNodeIsBadPlus_eq_true_iff]
        by_cases hω''D : ω'' ∈ Dw
        · left; rw [gwNodeIsBad_eq_true_iff]
          have hω''NotC := hdesc_notC ω'' hω''D
          rcases (contractIsBadInit_eq_true_iff _ _ _ _).mp hinit with hc | ⟨y, hyω, hydeg⟩
          · exact absurd hc (by simp [hnot_cyc_of_not_core hω''NotC])
          · obtain rfl := hpre_uniq ω'' hω''NotC y hyω
            have := mem_highDegVerts_degree.mp hydeg
            have hdy_lt : G.dist v (pre ω'' hω''NotC).1 < L₀ :=
              lt_of_le_of_lt
                (mem_closedBall.mp (localJ_subset_closedBall G v L (pre ω'' hω''NotC).2)).2 hL₀
            have hdeg := degree_eq_forest_add_one_of_bfsGood hBgood
              (hsubCode_eq ω'' hω''D) (hpre_notS ω'' hω''NotC) hdy_lt
            have hωs : exploreForest L₀ seq
                (fun j ↦ (coreGraph seq pos).dist (seq ⟨0, by omega⟩) (seq j))
                G j_w (i_w :: subCode ω'') = ω_sub (subCode ω'') := rfl
            rw [hωs] at hdeg
            exact ⟨subCode ω'', hsubCode_alive ω'' hω''D, by omega,
              (hsub_dist_le x ω'' hx hω''D).trans hdist⟩
        · right
          have hw_on : w ∈ (treePath hT_J ω'' x).support := by
            let q := (treePath hT_J ρ ω'').append (treePath hT_J ω'' x)
            have hsub_q : w ∈ q.support := q.support_toPath_subset_support
              ((treePath_unique hT_J q.toPath.2) ▸
                (mem_treeDescendants_iff_mem_path hT_J ρ w x).mp hx)
            exact ((Walk.mem_support_append_iff _ _).mp hsub_q).resolve_left fun h1 ↦
              hω''D ((mem_treeDescendants_iff_mem_path hT_J ρ w ω'').mpr h1)
          have := (mem_treePath_iff_dist hT_J ω'' w x).mp hw_on
          have : T_J.dist x ω'' = T_J.dist ω'' x := SimpleGraph.dist_comm
          have := hsubCode_len x hx; have := three_mul_le_blockLen α r
          have := blockLen_pos hα0 hα1 r; dsimp only [T_J] at *; omega)
      hchild_map (fun _ hx w₁ hw₁ w₂ hw₂ hce ↦ by
        have hw₁D := treeDescendants_trans hT_J (mem_treeDescendants_of_mem_children hT_J hw₁) hx
        have hw₂D := treeDescendants_trans hT_J (mem_treeDescendants_of_mem_children hT_J hw₂) hx
        have hpe : pre w₁ (hdesc_notC w₁ hw₁D) = pre w₂ (hdesc_notC w₂ hw₂D) := Subtype.ext <|
          Option.some.inj ((hsubCode_eq w₁ hw₁D).symm.trans (hce ▸ hsubCode_eq w₂ hw₂D))
        rw [← hpre_eq w₁ (hdesc_notC w₁ hw₁D), hpe, hpre_eq w₂ (hdesc_notC w₂ hw₂D)])
      w (self_mem_treeDescendants hT_J ρ w)
    have hsw : subCode w = [] :=
      List.eq_nil_of_length_eq_zero
        (by rw [hsubCode_len w (self_mem_treeDescendants hT_J ρ w)]; simp)
    rw [hsw, List.length_nil, Nat.sub_zero, ← gwTreeMsgCutY_def] at hsub_msg
    exact ⟨(j_w, i_w), (hst_f j_w []) ▸ hi_w, ⟨pre w hwNotC, hpre_eq w hwNotC, hiw_v⟩, hsub_msg⟩
  let idx (w : {w // w ∈ treeBoundaryChildren hT_J ρ CoreNodes}) := (hbound_child w.1 w.2).choose
  let allPairs : Finset (Fin k × ℕ) :=
    Finset.univ.biUnion fun j : Fin k ↦ (Finset.range (forest j [])).image fun i ↦ (j, i)
  have hidx_inj : Function.Injective idx := fun w₁ w₂ heq ↦ Subtype.ext <| by
    obtain ⟨x₁, hx₁w, hx₁v⟩ := (hbound_child w₁.1 w₁.2).choose_spec.2.1
    obtain ⟨x₂, hx₂w, hx₂v⟩ := (hbound_child w₂.1 w₂.2).choose_spec.2.1
    have h2 : st.vertOf (idx w₂).1 [(idx w₂).2] = some x₂.1 := hx₂v
    rw [← heq] at h2
    rw [← hx₁w, ← hx₂w, Subtype.ext (Option.some.inj (hx₁v.symm.trans h2))]
  let g : Fin k × ℕ → ℝ := fun p ↦
    gwTreeMsgCutY α D R r (L₀ + 1) (ulamHarrisShift [p.2] (forest p.1))
  have hsum_all : ∑ p ∈ allPairs, g p = ∑ j : Fin k, ∑ i ∈ Finset.range (forest j []),
      gwTreeMsgCutY α D R r (L₀ + 1) (ulamHarrisShift [i] (forest j)) := by
    rw [Finset.sum_biUnion fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨_, _, h2'⟩ := Finset.mem_image.mp h2
      exact hne (congrArg Prod.fst h2').symm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_image fun _ _ _ _ h ↦ congrArg Prod.snd h
  refine hmsg_le.trans (add_le_add le_rfl ?_); rw [← hsum_all]
  calc ∑ w ∈ treeBoundaryChildren hT_J ρ CoreNodes, treeMessageSub hT_J isGood' cost α ρ w
      = ∑ w ∈ (treeBoundaryChildren hT_J ρ CoreNodes).attach,
          treeMessageSub hT_J isGood' cost α ρ w.1 := (Finset.sum_attach _ _).symm
    _ ≤ ∑ w ∈ (treeBoundaryChildren hT_J ρ CoreNodes).attach, g (idx w) :=
        Finset.sum_le_sum fun w _ ↦ (hbound_child w.1 w.2).choose_spec.2.2
    _ = ∑ p ∈ (treeBoundaryChildren hT_J ρ CoreNodes).attach.image idx, g p :=
        (Finset.sum_image fun _ _ _ _ h ↦ hidx_inj h).symm
    _ ≤ ∑ p ∈ allPairs, g p := Finset.sum_le_sum_of_subset_of_nonneg (fun _ hp ↦ by
          obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hp
          exact Finset.mem_biUnion.mpr ⟨(idx w).1, Finset.mem_univ _, Finset.mem_image.mpr
            ⟨(idx w).2, Finset.mem_range.mpr (hbound_child w.1 w.2).choose_spec.1, rfl⟩⟩)
        (fun _ _ _ ↦ gwTreeMsgCut_nonneg hα0.le _ _ _ _ _ _)

private lemma measurable_forest_sum {k : ℕ} {φ : (List ℕ → ℕ) → ℝ} (hφ : Measurable φ) :
    Measurable (fun ωs : Fin k → List ℕ → ℕ ↦
      ∑ j : Fin k, ∑ i ∈ Finset.range (ωs j []), φ (ulamHarrisShift [i] (ωs j))) :=
  Finset.measurable_sum Finset.univ fun j _ ↦
    (measurable_root_shift_sum hφ).comp (measurable_pi_apply j)

/-- Unicyclic-core joint exponential tail (`eq:unicyclic-message-joint-tail`). -/
theorem prob_unicyclicCoreEvent_localTreeMsgY_gt_le {n k L D R r L₀ : ℕ}
    {seq : Fin k → Fin n} (hinj : Function.Injective seq) {pos : Fin k} (hpos : pos.1 + 3 ≤ k)
    {d α t x : ℝ} (hd : 0 ≤ d) (hdn : d < (n : ℝ)) (hd2 : d * (d + 1) ≤ (n : ℝ))
    (hα0 : 0 < α) (hα1 : α < 1) (hD : 1 ≤ D) (hL₀ : 4 * L < L₀) (ht : 0 < t)
    (hY_fin : ∀ᵐ ω ∂gwTreeMeasure (poissonMeasure (Real.toNNReal (d + 1))),
      gwTreeMsgY α D R r ω ≠ ⊤)
    (hY_int : Integrable
      (fun ω : List ℕ → ℕ ↦ Real.exp (t * (gwTreeMsgY α D R r ω).toReal))
      (gwTreeMeasure (poissonMeasure (Real.toNNReal (d + 1)))))
    (hcomb : t * (2 * ((D : ℝ) ^ R + 1)) + ((Real.toNNReal (d + 1) : ℝ≥0) : ℝ) *
      ((∫ ω, Real.exp (t * (gwTreeMsgY α D R r ω).toReal)
        ∂gwTreeMeasure (poissonMeasure (Real.toNNReal (d + 1)))) - 1) ≤ 1) :
    let v := seq ⟨0, Nat.zero_lt_of_lt pos.2⟩
    (G(Fin n, erEdgeProb d n)).real
      (unicyclicCoreEvent seq pos L₀ ∩
        {G : SimpleGraph (Fin n) | x < localTreeMsgY G v L D R r α}) ≤
      (d / (n : ℝ)) ^ k * Real.exp ((k : ℝ) - t * x) := by
  classical
  intro v
  let lam := Real.toNNReal (d + 1); let μ_G := G(Fin n, erEdgeProb d n)
  let μ_T := gwTreeMeasure (poissonMeasure lam); let a₀ : ℝ := 2 * ((D : ℝ) ^ R + 1)
  let A : Set (SimpleGraph (Fin n)) :=
    unicyclicCoreEvent seq pos L₀ ∩ {G : SimpleGraph (Fin n) | x < localTreeMsgY G v L D R r α}
  let initLabel (j : Fin k) : ℕ := (coreGraph seq pos).dist v (seq j)
  let φ (ω : List ℕ → ℕ) := gwTreeMsgCutY α D R r (L₀ + 1) ω
  let F (ωs : Fin k → List ℕ → ℕ) := ENNReal.ofReal (Real.exp (t * ((k : ℝ) * a₀ +
    ∑ j : Fin k, ∑ i ∈ Finset.range (ωs j []), φ (ulamHarrisShift [i] (ωs j)))))
  have hφ_meas : Measurable φ := measurable_gwTreeMsgCutY α D R r (L₀ + 1)
  have hF_meas : Measurable F := ENNReal.measurable_ofReal.comp <| Real.measurable_exp.comp <|
    measurable_const.mul <| measurable_const.add (measurable_forest_sum hφ_meas)
  have hF_mono : Monotone F := fun _ _ hω ↦ ENNReal.ofReal_le_ofReal <| Real.exp_le_exp.mpr <|
    mul_le_mul_of_nonneg_left (add_le_add le_rfl (Finset.sum_le_sum fun j _ ↦
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (hω j []))
        fun _ _ _ ↦ gwTreeMsgCut_nonneg hα0.le _ _ _ _ _ _).trans
        (Finset.sum_le_sum fun i _ ↦
          monotone_gwTreeMsgCutY hα0.le hα1.le D R r (L₀ + 1) (fun u ↦ hω j ([i] ++ u))))) ht.le
  have hdn0 : 0 ≤ (d / (n : ℝ)) ^ k := pow_nonneg (div_nonneg hd (Nat.cast_nonneg n)) k
  have hres := measureReal_le_of_exp_bound (A := A)
      (mul_nonneg hdn0 (Real.exp_pos (k : ℝ)).le) <| by
    rw [ENNReal.ofReal_mul hdn0]
    calc ENNReal.ofReal (Real.exp (t * x)) * μ_G A
        ≤ ∫⁻ G in {G : SimpleGraph (Fin n) | coreGraph seq pos ≤ G},
            F (exploreForest L₀ seq initLabel G) ∂μ_G := by
          rw [← setLIntegral_const]
          refine (setLIntegral_mono' (s := A) MeasurableSet.of_discrete fun G hG ↦ ?_).trans
            (lintegral_mono_set fun _ hG ↦ by dsimp only [A] at hG; exact hG.1.2.1)
          dsimp only [A] at hG
          exact ENNReal.ofReal_le_ofReal <| Real.exp_le_exp.mpr <| mul_le_mul_of_nonneg_left
            (hG.2.le.trans (localTreeMsgY_le_core_sum_gwTreeMsgCutY hinj hpos hα0 hα1 hD hL₀
              hG.1)) ht.le
      _ ≤ ENNReal.ofReal ((d / (n : ℝ)) ^ k) *
            ∫⁻ ωs, F ωs ∂forestMeasure k (poissonMeasure lam) := by
          have h1 := lintegral_exploreForest_restrict_le
            (fun _ hm ↦ binomial_erEdgeProb_stochDom_poissonMeasure hd hdn hd2 hm) L₀ hinj
            initLabel (coreGraph seq pos) (fun _ _ hadj ↦ coreGraph_adj_verts seq pos hadj)
            hF_mono hF_meas
          rwa [coreGraph_card_edgeFinset hinj hpos, erEdgeProb_coe_eq_div hd hdn.le] at h1
      _ ≤ ENNReal.ofReal ((d / (n : ℝ)) ^ k) * ENNReal.ofReal (Real.exp (k : ℝ)) :=
          mul_le_mul_of_nonneg_left (lintegral_forest_compound_poisson_le
            (integral_nonneg fun _ ↦ (Real.exp_pos _).le) hcomb hφ_meas
            (lintegral_exp_le_ofReal_integral ht.le hY_fin hY_int fun ω ↦ by
              rw [gwTreeMsgY_def]
              exact le_iSup (fun ℓ ↦ ENNReal.ofReal (gwTreeMsgCutY α D R r ℓ ω)) _) k) bot_le
  exact hres.trans_eq (by rw [mul_assoc, ← Real.exp_add, sub_eq_add_neg, neg_mul])

/-- Every unicyclic closed ball `closedBall G v L₀` belongs to `unicyclicCoreEvent seq pos L₀` for
some injective `seq : Fin k → Fin n` rooted at `v` with `3 ≤ k ≤ 5 * L₀ + 1`, `pos.1 + 3 ≤ k`. -/
private lemma exists_unicyclicCoreEvent_of_isUnicyclic {n L₀ : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {v : Fin n}
    (hU : (G.induce (closedBall G v L₀ : Set (Fin n))).IsUnicyclic) :
    ∃ (k : ℕ) (seq : Fin k → Fin n) (pos : Fin k),
      3 ≤ k ∧ k ≤ 5 * L₀ + 1 ∧ pos.1 + 3 ≤ k ∧ Function.Injective seq ∧
      seq ⟨0, Nat.zero_lt_of_lt pos.2⟩ = v ∧ G ∈ unicyclicCoreEvent seq pos L₀ := by
  classical
  let B := closedBall G v L₀; let GB := G.induce (B : Set (Fin n))
  let vB : (B : Set (Fin n)) := ⟨v, mem_closedBall_self G v L₀⟩
  obtain ⟨γ, -, -⟩ := hU.existsUnique_simpleCycle; obtain ⟨_, c₀, hc₀, rfl⟩ := γ.exists_ofWalk_eq
  obtain ⟨c_min, hc_min_mem, hc_min_le⟩ := Finset.exists_min_image (cycleVerts G B)
    (fun x ↦ G.dist v x.1)
    (Finset.card_pos.mp (by have := three_le_card_cycleVerts G B hU; omega))
  have hc_min_supp : c_min ∈ c₀.support := by
    obtain ⟨e, he, hce⟩ :=
      (mem_cycleVerts_iff_of_isUnicyclic G B hU (SimpleCycle.ofWalk c₀ hc₀) c_min).mp hc_min_mem
    rw [SimpleCycle.mem_edges_ofWalk_iff] at he; rcases e with ⟨a, b⟩
    exact (Sym2.mem_iff.mp hce).elim (· ▸ Walk.fst_mem_support_of_mem_edges c₀ he)
      (· ▸ Walk.snd_mem_support_of_mem_edges c₀ he)
  let c := c₀.rotate c_min hc_min_supp; have hc_cyc : c.IsCycle := hc₀.rotate hc_min_supp
  have hc_ge3 : 3 ≤ c.length := hc_cyc.three_le_length
  have hc_inj : ∀ i j : ℕ, i < c.length → j < c.length → c.getVert i = c.getVert j → i = j := by
    intro i j hi hj heq
    have htl : c.support.tail.length = c.length := by
      rw [List.length_tail, Walk.length_support]; omega
    let idx (m : ℕ) := if m = 0 then c.length - 1 else m - 1
    have hgt (m : ℕ) (hm : m < c.length) :
        c.support.tail[idx m]'(by dsimp only [idx]; rw [htl]; split_ifs <;> omega) =
          c.getVert m := by
      dsimp only [idx]; split_ifs with h0
      · subst h0
        rw [List.getElem_tail, ← Walk.getVert_eq_support_getElem c (by omega),
          show c.length - 1 + 1 = c.length by omega, Walk.getVert_length, Walk.getVert_zero]
      · rw [List.getElem_tail, ← Walk.getVert_eq_support_getElem c (by omega),
          show m - 1 + 1 = m by omega]
    have := (List.Nodup.getElem_inj_iff hc_cyc.support_nodup).mp
      ((hgt i hi).trans (heq.trans (hgt j hj).symm))
    dsimp only [idx] at this; split_ifs at this <;> omega
  have hedge_mem : ∀ {a b : (B : Set (Fin n))} (r : GB.Walk a b) (i : ℕ), i < r.length →
      s(r.getVert i, r.getVert (i + 1)) ∈ r.edges := by
    intro a b r
    induction r with
    | nil => intro _ h; simp at h
    | cons _ _ ih =>
      intro i hi; cases i with
      | zero => simp [Walk.edges_cons]
      | succ i => exact List.mem_cons_of_mem _ (ih i (by simpa using hi))
  have hc_len_le : c.length ≤ 4 * L₀ + 1 := by
    let f (i : Fin c.length) := c.getVert i.1
    have hf_inj : Function.Injective f := fun a b h ↦ Fin.ext (hc_inj a.1 b.1 a.2 b.2 h)
    let e_last : Sym2 (B : Set (Fin n)) := s(f ⟨c.length - 1, by omega⟩, f ⟨0, by omega⟩)
    have hel_c : e_last ∈ (SimpleCycle.ofWalk c hc_cyc).edges := by
      rw [SimpleCycle.mem_edges_ofWalk_iff]
      have h := hedge_mem c (c.length - 1) (by omega)
      rw [show c.length - 1 + 1 = c.length by omega, Walk.getVert_length] at h
      simpa only [e_last, f, Walk.getVert_zero] using h
    let T₁ := GB.deleteEdges {e_last}; have hT₁ : T₁.IsTree := hU.deleteEdge_isTree_of_mem hel_c
    have hstep1 (i : ℕ) (hi : i + 1 < c.length) : T₁.Adj (f ⟨i, by omega⟩) (f ⟨i + 1, hi⟩) :=
      deleteEdges_adj.mpr ⟨c.adj_getVert_succ (i := i) (by omega), fun h ↦ by
        rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp h) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          (have := congrArg Fin.val (hf_inj h1); have := congrArg Fin.val (hf_inj h2)
           dsimp at *; omega)⟩
    let mid : Fin c.length := ⟨c.length / 2, by omega⟩
    have hdistT (a b : Fin c.length) (hab : a.1 ≤ b.1) : T₁.dist (f a) (f b) = b.1 - a.1 := by
      obtain ⟨w, hwp, hwl, -, -⟩ := exists_seqPath hf_inj hstep1 a.2 b.2 hab
      rw [← length_treePath hT₁, ← treePath_unique hT₁ hwp, hwl]
    obtain ⟨q, hq⟩ := (hU.1 (f ⟨0, by omega⟩) (f mid)).exists_walk_length_eq_dist
    have hp_le : q.toPath.1.length ≤ 2 * L₀ := (Walk.length_bypass_le_length q).trans <| by
      rw [hq]; have htri := hU.1.dist_triangle (u := f ⟨0, by omega⟩) (v := vB) (w := f mid)
      have h1 : GB.dist vB (f ⟨0, by omega⟩) ≤ L₀ := by
        rw [induce_closedBall_dist_eq]; exact (mem_closedBall.mp (f _).2).2
      have h2 : GB.dist vB (f mid) ≤ L₀ := by
        rw [induce_closedBall_dist_eq]; exact (mem_closedBall.mp (f mid).2).2
      have : GB.dist (f ⟨0, by omega⟩) vB = GB.dist vB (f ⟨0, by omega⟩) := SimpleGraph.dist_comm
      dsimp only [GB, B] at *; omega
    by_cases he : e_last ∈ q.toPath.1.edges
    · obtain ⟨_, _, hab, _, _, p₂, hlen⟩ := trail_split_at_edge q.toPath.1 q.toPath.2.isTrail he
      rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have h2 := SimpleGraph.dist_le p₂
        rw [hdistT ⟨0, by omega⟩ mid (Nat.zero_le _)] at h2
        dsimp only [mid] at h2; omega
      · have h2 := SimpleGraph.dist_le p₂
        rw [SimpleGraph.dist_comm,
          hdistT mid ⟨c.length - 1, by omega⟩ (by dsimp [mid]; omega)] at h2
        dsimp only [mid] at h2; omega
    · let qT : T₁.Walk (f ⟨0, by omega⟩) (f mid) := q.toPath.1.transfer T₁ fun e he' ↦ by
        rw [edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]
        exact ⟨q.toPath.1.edges_subset_edgeSet he', fun h ↦ he (h ▸ he')⟩
      have h2 := SimpleGraph.dist_le qT
      rw [Walk.length_transfer, hdistT ⟨0, by omega⟩ mid (Nat.zero_le _)] at h2
      dsimp only [mid] at h2; omega
  have hc_in_C (i : ℕ) (hi : i < c.length) : c.getVert i ∈ cycleVerts G B := by
    rw [mem_cycleVerts_iff_of_isUnicyclic G B hU (SimpleCycle.ofWalk c hc_cyc)]
    exact ⟨s(c.getVert i, c.getVert (i + 1)), by
      rw [SimpleCycle.mem_edges_ofWalk_iff]; exact hedge_mem c i hi, Sym2.mem_mk_left _ _⟩
  obtain ⟨q0, hq0⟩ := (hU.1 vB c_min).exists_walk_length_eq_dist
  let p := q0.toPath.1
  have hp_len : p.length = G.dist v c_min.1 := by
    have h1 : GB.dist vB c_min ≤ p.length := SimpleGraph.dist_le p
    have h2 : p.length ≤ q0.length := Walk.length_bypass_le_length q0
    rw [induce_closedBall_dist_eq] at h1 hq0; omega
  have hp_len_le : p.length ≤ L₀ := hp_len ▸ (mem_closedBall.mp c_min.2).2
  have hp_not_C (i : ℕ) (hi : i < p.length) : p.getVert i ∉ cycleVerts G B := fun hmem ↦ by
    have hsub : ∀ {a b : (B : Set (Fin n))} (r : GB.Walk a b) (j : ℕ),
        j ≤ r.length → GB.dist a (r.getVert j) ≤ j := by
      intro a b r
      induction r with
      | nil => intro j hj; simp [Nat.le_zero.mp hj]
      | @cons u' v' _ h p' ih =>
        intro j hj; cases j with
        | zero => simp
        | succ j =>
          have hih := ih j (by simpa using hj)
          have htri := hU.1.dist_triangle (u := u') (v := v') (w := p'.getVert j)
          have hadj1 : GB.dist u' v' = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr h
          change GB.dist u' (Walk.getVert (Walk.cons h p') (j + 1)) ≤ j + 1
          rw [Walk.getVert_cons_succ]
          dsimp only [GB, B] at *; omega
    have hdi : G.dist v (p.getVert i).1 ≤ i := by
      rw [← induce_closedBall_dist_eq G v L₀ (p.getVert i)]; exact hsub p i hi.le
    have := hc_min_le (p.getVert i) hmem; omega
  let k := p.length + c.length; let pos : Fin k := ⟨p.length, by omega⟩
  let seq (i : Fin k) : Fin n :=
    if h : i.1 < p.length then (p.getVert i.1).1 else (c.getVert (i.1 - p.length)).1
  have hinj : Function.Injective seq := fun a b hab ↦ Fin.ext <| by
    dsimp only [seq] at hab; split_ifs at hab with ha hb hb
    · exact (List.Nodup.getElem_inj_iff q0.toPath.2.support_nodup).mp
        (show p.support[a.1]'(by rw [Walk.length_support]; omega) =
          p.support[b.1]'(by rw [Walk.length_support]; omega) by
            rw [← Walk.getVert_eq_support_getElem p ha.le,
              ← Walk.getVert_eq_support_getElem p hb.le]
            exact Subtype.ext hab)
    · exact absurd ((Subtype.ext hab) ▸ hc_in_C (b.1 - p.length) (by omega)) (hp_not_C a.1 ha)
    · exact absurd ((Subtype.ext hab.symm) ▸ hc_in_C (a.1 - p.length) (by omega)) (hp_not_C b.1 hb)
    · have := hc_inj (a.1 - p.length) (b.1 - p.length) (by omega) (by omega) (Subtype.ext hab)
      omega
  have hseq0 : seq ⟨0, Nat.zero_lt_of_lt pos.2⟩ = v := by
    dsimp only [seq]; split_ifs with h0
    · simp [vB]
    · have hp0 : p.length = 0 := by omega
      have hv_eq : vB = c_min :=
        (Walk.getVert_zero p).symm.trans (by rw [← hp0, Walk.getVert_length p])
      simp only [Nat.zero_sub, Walk.getVert_zero]; exact congrArg Subtype.val hv_eq.symm
  have hcore_le : coreGraph seq pos ≤ G := fun _ _ hadj ↦ by
    rw [coreGraph, fromEdgeSet_adj] at hadj
    rcases Finset.mem_union.mp hadj.1 with hp_e | hc_e
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hp_e
      have hi_lt : i.1 + 1 < k := by have := Finset.mem_range.mp i.2; omega
      have hstep : G.Adj (seq ⟨i.1, by omega⟩) (seq ⟨i.1 + 1, hi_lt⟩) := by
        dsimp only [seq]; split_ifs with h1 h2 h2
        · exact p.adj_getVert_succ (by omega)
        · rw [show i.1 + 1 - p.length = 0 by omega, Walk.getVert_zero]
          have := p.adj_getVert_succ h1
          rwa [show i.1 + 1 = p.length by omega, Walk.getVert_length] at this
        · omega
        · rw [show i.1 + 1 - p.length = (i.1 - p.length) + 1 by omega]
          exact c.adj_getVert_succ (by omega)
      rcases Sym2.eq_iff.mp hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hstep; exact hstep.symm]
    · have hclose : G.Adj (seq ⟨k - 1, by omega⟩) (seq pos) := by
        dsimp only [seq, pos]
        rw [dite_eq_right_iff.mpr (by omega), dite_eq_right_iff.mpr (by omega),
          show p.length - p.length = 0 by omega, show k - 1 - p.length = c.length - 1 by omega,
          Walk.getVert_zero]
        have := c.adj_getVert_succ (i := c.length - 1) (by omega)
        rwa [show c.length - 1 + 1 = c.length by omega, Walk.getVert_length] at this
      rcases Sym2.eq_iff.mp (Finset.mem_singleton.mp hc_e) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        [exact hclose; exact hclose.symm]
  refine ⟨k, seq, pos, by omega, by omega, by dsimp [pos]; omega, hinj, hseq0, ?_, hcore_le,
    fun j ↦ ?_⟩
  · convert (hseq0.symm ▸ hU) using 1
  · rw [hseq0]; dsimp only [seq]; split_ifs <;> exact Subtype.coe_prop _

end UnicyclicCoreTail

/-! ### 5. Main Message Estimation Theorem (`lem:message-estimation`) -/

section MessageEstimationMain

/-- Uniform `O(log n)` upper bound on all local marked tree messages `localTreeMsgY` on
`G(n, d/n)` (`lem:message-estimation`). -/
theorem message_estimation {η α : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ d₀ : ℝ, 1 < d₀ ∧ ∀ d : ℝ, d₀ ≤ d →
      ∃ C : ℝ, 0 < C ∧
        Tendsto (fun n : ℕ ↦
          (G(Fin n, erEdgeProb d n)).real
            (EventLocalTreeOrUnicyclic n (5 * erL d n) ∩
              {G : SimpleGraph (Fin n) | ∀ v : Fin n,
                localTreeMsgY G v (erL d n) (erCutoffD η d) (localScaleR η d)
                  (localScaler η d) α ≤ C * Real.log n}))
          atTop (𝓝 1) := by
  classical
  obtain ⟨_, C_r, _, hCr, hscales⟩ := localScales_log_bounds hη0 hη1
  obtain ⟨d₁, hd₁, hgw⟩ := gwTree_message_well_definedness_finiteness hη0 hη1 hα0 hα1 hCr.le
  refine ⟨max (localThresholdD η) (max d₁ 2), lt_of_lt_of_le (by norm_num)
    ((le_max_right _ _).trans (le_max_right _ _)), fun d hd ↦ ?_⟩
  have hd_thr : localThresholdD η ≤ d := (le_max_left _ _).trans hd
  have hd_d₁ : d₁ ≤ d := ((le_max_left _ _).trans (le_max_right _ _)).trans hd
  have hd2 : (2 : ℝ) ≤ d := ((le_max_right _ _).trans (le_max_right _ _)).trans hd
  have hd1 : (1 : ℝ) < d := by linarith only [hd2]
  let D : ℕ := erCutoffD η d; let R : ℕ := localScaleR η d; let r : ℕ := localScaler η d
  have hD : 1 ≤ D := by
    change 1 ≤ erCutoffD η d; rw [erCutoffD_def]; exact Nat.le_floor (by nlinarith)
  have hr_bd : (r : ℝ) ≤ C_r * (Real.log (d + 2)) ^ 2 :=
    (hscales d hd_thr).2.trans <| mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Real.log_nonneg (by linarith))
        (Real.log_le_log (by linarith) (by linarith)) 2) hCr.le
  obtain ⟨hXY_fin, t₀, ht₀, hX_int₀, hY_int₀⟩ := hgw d hd_d₁ R r hr_bd
  let lam : ℝ≥0 := Real.toNNReal (d + 1); let μ_T := gwTreeMeasure (poissonMeasure lam)
  obtain ⟨t, ht, _, hX_int, hY_int, hcomb⟩ := exists_mgf_param_le_one μ_T
    (measurable_gwTreeMsgX α D R r) (measurable_gwTreeMsgY α D R r) ht₀ hX_int₀ hY_int₀
    (2 * ((D : ℝ) ^ R + 1)) lam
  let M_X : ℝ := ∫ ω, Real.exp (t * (gwTreeMsgX α D R r ω).toReal) ∂μ_T
  have hMX0 : 0 ≤ M_X := integral_nonneg fun _ ↦ (Real.exp_pos _).le
  refine ⟨4 / t, by positivity, ?_⟩
  let C : ℝ := 4 / t; let E (n : ℕ) := EventLocalTreeOrUnicyclic n (5 * erL d n)
  let Good (n : ℕ) :=
    E n ∩ {G | ∀ v : Fin n, localTreeMsgY G v (erL d n) D R r α ≤ C * Real.log n}
  let Bad (n : ℕ) :=
    E n ∩ {G | ∃ v : Fin n, C * Real.log n < localTreeMsgY G v (erL d n) D R r α}
  have hlog_gt1 : 1 < Real.log (2 * Real.exp 1 * d) := by
    have := Real.log_lt_log (Real.exp_pos 1)
      (show Real.exp 1 < 2 * Real.exp 1 * d by nlinarith only [hd2, Real.exp_pos (1 : ℝ)])
    rwa [Real.log_exp] at this
  have hdenom_pos : 0 < 1000 * Real.log (2 * Real.exp 1 * d) := by linarith only [hlog_gt1]
  have hBad_bound : ∀ᶠ n : ℕ in atTop,
      (G(Fin n, erEdgeProb d n)).real (Bad n) ≤
        (M_X + 676 * (Real.exp 1 * d) ^ 6) * (n : ℝ)⁻¹ := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop d,
      tendsto_natCast_atTop_atTop.eventually_ge_atTop (d * (d + 1)), eventually_ge_atTop 1,
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
        (1000 * Real.log (2 * Real.exp 1 * d))] with n hdn hdd1 hn1 hlogn
    let μ_G := G(Fin n, erEdgeProb d n)
    let L := erL d n; let L₀ := 4 * L + 1; let K := 5 * L₀ + 1; let x := C * Real.log n
    have hL1 : 1 ≤ L := by
      change 1 ≤ erL d n; rw [erL_def]
      exact Nat.le_floor (by simpa using (one_le_div hdenom_pos).mpr hlogn)
    let TEv (v : Fin n) := treeBallEvent v L₀ ∩ {G | x < localTreeMsgY G v L D R r α}
    let UIdx (k : ℕ) : Finset ((Fin k → Fin n) × Fin k) :=
      Finset.univ.filter fun p ↦ Function.Injective p.1 ∧ p.2.1 + 3 ≤ k
    let UEv (k : ℕ) (p : (Fin k → Fin n) × Fin k) :=
      unicyclicCoreEvent p.1 p.2 L₀ ∩
        {G | x < localTreeMsgY G (p.1 ⟨0, Nat.zero_lt_of_lt p.2.2⟩) L D R r α}
    have hBad_sub : Bad n ⊆ (⋃ v ∈ (Finset.univ : Finset (Fin n)), TEv v) ∪
        (⋃ k ∈ Finset.Icc 3 K, ⋃ p ∈ UIdx k, UEv k p) := by
      intro G ⟨hGE, v, hvx⟩
      have hTU := isTreeOrUnicyclic_closedBall_of_mem_eventLocalTreeOrUnicyclic hGE
        (show L₀ ≤ 5 * erL d n by dsimp only [L₀, L]; omega) v
      by_cases hT : (G.induce (closedBall G v L₀ : Set (Fin n))).IsTree
      · exact Or.inl (Set.mem_iUnion₂.mpr ⟨v, Finset.mem_univ _, mem_treeBallEvent.mpr hT, hvx⟩)
      · obtain ⟨k, seq, pos, hk3, hkK, hpos, hinj, hseq0, hGU⟩ :=
          exists_unicyclicCoreEvent_of_isUnicyclic
            (isUnicyclic_of_isTreeOrUnicyclic_not_isTree hTU hT)
        refine Or.inr (Set.mem_iUnion₂.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk3, hkK⟩,
          Set.mem_iUnion₂.mpr ⟨(seq, pos), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinj, hpos⟩,
            hGU, ?_⟩⟩)
        change x < localTreeMsgY G (seq ⟨0, Nat.zero_lt_of_lt pos.2⟩) L D R r α; rwa [hseq0]
    have htree_sum : μ_G.real (⋃ v ∈ (Finset.univ : Finset (Fin n)), TEv v) ≤
        (n : ℝ) * M_X * Real.exp (-t * x) :=
      (measureReal_biUnion_finset_le _ _).trans <|
        (Finset.sum_le_sum fun _ _ ↦ prob_treeBallEvent_localTreeMsgY_gt_le (by linarith only [hd1])
          hdn hdd1 hα0.le hα1.le hD (by omega) ht (hXY_fin.mono fun _ h ↦ h.1) hX_int).trans_eq
        (by simp [M_X, μ_T, lam, mul_assoc])
    have hunic_sum : μ_G.real (⋃ k ∈ Finset.Icc 3 K, ⋃ p ∈ UIdx k, UEv k p) ≤
        ((K : ℝ) ^ 2 * (Real.exp 1 * d) ^ K) * Real.exp (-t * x) := by
      refine (measureReal_biUnion_finset_le _ _).trans ?_
      have hk_bd (k : ℕ) (hk : k ∈ Finset.Icc 3 K) : μ_G.real (⋃ p ∈ UIdx k, UEv k p) ≤
          ((K : ℝ) * (Real.exp 1 * d) ^ K) * Real.exp (-t * x) := by
        refine (measureReal_biUnion_finset_le _ _).trans ?_
        have hcard : ((UIdx k).card : ℝ) ≤ (n : ℝ) ^ k * (k : ℝ) := by
          have h1 : (UIdx k).card ≤ Fintype.card ((Fin k → Fin n) × Fin k) := Finset.card_le_univ _
          rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h1
          exact_mod_cast h1
        have hn0 : (n : ℝ) ≠ 0 := by positivity
        calc ∑ p ∈ UIdx k, μ_G.real (UEv k p)
            ≤ ∑ _p ∈ UIdx k, (d / (n : ℝ)) ^ k * Real.exp ((k : ℝ) - t * x) :=
              Finset.sum_le_sum fun p hp ↦ prob_unicyclicCoreEvent_localTreeMsgY_gt_le
                (Finset.mem_filter.mp hp).2.1 (Finset.mem_filter.mp hp).2.2
                (by linarith only [hd1]) hdn hdd1 hα0 hα1 hD (by omega) ht
                (hXY_fin.mono fun _ h ↦ h.2) hY_int hcomb
          _ ≤ ((n : ℝ) ^ k * (k : ℝ)) * ((d / (n : ℝ)) ^ k * Real.exp ((k : ℝ) - t * x)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
              exact mul_le_mul_of_nonneg_right hcard (by positivity)
          _ = (k : ℝ) * (Real.exp 1 * d) ^ k * Real.exp (-t * x) := by
              rw [div_pow, show Real.exp ((k : ℝ) - t * x) = Real.exp 1 ^ k * Real.exp (-t * x) by
                rw [← Real.exp_nat_mul, mul_one, ← Real.exp_add, sub_eq_add_neg, neg_mul]]
              field_simp [hn0]; ring
          _ ≤ ((K : ℝ) * (Real.exp 1 * d) ^ K) * Real.exp (-t * x) :=
              mul_le_mul_of_nonneg_right (mul_le_mul (Nat.cast_le.mpr (Finset.mem_Icc.mp hk).2)
                (pow_le_pow_right₀
                  (by nlinarith only [hd2, Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)])
                  (Finset.mem_Icc.mp hk).2) (by positivity) (Nat.cast_nonneg K)) (Real.exp_pos _).le
      calc ∑ k ∈ Finset.Icc 3 K, μ_G.real (⋃ p ∈ UIdx k, UEv k p)
          ≤ ((Finset.Icc 3 K).card : ℝ) *
              (((K : ℝ) * (Real.exp 1 * d) ^ K) * Real.exp (-t * x)) := by
            rw [← nsmul_eq_mul, ← Finset.sum_const]; exact Finset.sum_le_sum hk_bd
        _ ≤ (K : ℝ) * (((K : ℝ) * (Real.exp 1 * d) ^ K) * Real.exp (-t * x)) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by rw [Nat.card_Icc]; omega))
              (by positivity)
        _ = ((K : ℝ) ^ 2 * (Real.exp 1 * d) ^ K) * Real.exp (-t * x) := by ring
    have hBad_le : μ_G.real (Bad n) ≤
        ((n : ℝ) * M_X + (K : ℝ) ^ 2 * (Real.exp 1 * d) ^ K) * Real.exp (-t * x) := by
      have h1 := measureReal_mono (μ := μ_G) hBad_sub
      have h2 := measureReal_union_le (μ := μ_G) (⋃ v ∈ (Finset.univ : Finset (Fin n)), TEv v)
        (⋃ k ∈ Finset.Icc 3 K, ⋃ p ∈ UIdx k, UEv k p)
      have h3 := add_le_add htree_sum hunic_sum; linarith only [h1, h2, h3]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1_le_n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg h1_le_n
    have hexp_tx : Real.exp (-t * x) = ((n : ℝ) ^ 4)⁻¹ := by
      rw [show -t * x = -(4 * Real.log (n : ℝ)) by dsimp only [x, C]; field_simp [ht.ne'],
        Real.exp_neg, show (4 : ℝ) * Real.log (n : ℝ) = ((4 : ℕ) : ℝ) * Real.log (n : ℝ) by
          norm_num, Real.exp_nat_mul, Real.exp_log hn_pos]
    have hL_le : (L : ℝ) ≤ Real.log (n : ℝ) / (1000 * Real.log (2 * Real.exp 1 * d)) := by
      change (erL d n : ℝ) ≤ _; rw [erL_def]
      exact Nat.floor_le (div_nonneg hlogn_nn hdenom_pos.le)
    have hpow_20L : (Real.exp 1 * d) ^ (20 * L) ≤ (n : ℝ) := by
      calc (Real.exp 1 * d) ^ (20 * L)
          ≤ (2 * Real.exp 1 * d) ^ (20 * L) := pow_le_pow_left₀ (by positivity)
            (by nlinarith only [hd2, Real.exp_pos (1 : ℝ)]) _
        _ = Real.exp (((20 * L : ℕ) : ℝ) * Real.log (2 * Real.exp 1 * d)) := by
            rw [Real.exp_nat_mul, Real.exp_log (by positivity)]
        _ ≤ Real.exp (Real.log (n : ℝ)) := Real.exp_le_exp.mpr <| by
            have hmul := mul_le_mul_of_nonneg_right hL_le hdenom_pos.le
            rw [div_mul_cancel₀ _ hdenom_pos.ne'] at hmul; push_cast
            nlinarith only [hmul, hlogn_nn, hlog_gt1]
        _ = (n : ℝ) := Real.exp_log hn_pos
    have hK_le : (K : ℝ) ≤ 26 * (n : ℝ) := by
      have h1 := hL_le.trans (div_le_self hlogn_nn (by linarith only [hlog_gt1]))
      have h2 := Real.log_le_sub_one_of_pos hn_pos
      have hK_eq : (K : ℝ) = 20 * (L : ℝ) + 6 := by dsimp only [K, L₀]; push_cast; ring
      linarith only [h1, h2, hK_eq, h1_le_n]
    have hK_pow : (K : ℝ) ^ 2 * (Real.exp 1 * d) ^ K ≤
        676 * (Real.exp 1 * d) ^ 6 * (n : ℝ) ^ 3 := by
      have hK_eq : K = 20 * L + 6 := by omega
      rw [hK_eq, pow_add]
      have hprod := mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) (hK_eq ▸ hK_le) 2) hpow_20L
        (by positivity) (by positivity)
      calc ((20 * L + 6 : ℕ) : ℝ) ^ 2 * ((Real.exp 1 * d) ^ (20 * L) * (Real.exp 1 * d) ^ 6)
          = (((20 * L + 6 : ℕ) : ℝ) ^ 2 * (Real.exp 1 * d) ^ (20 * L)) *
              (Real.exp 1 * d) ^ 6 := by ring
        _ ≤ ((26 * (n : ℝ)) ^ 2 * (n : ℝ)) * (Real.exp 1 * d) ^ 6 :=
            mul_le_mul_of_nonneg_right hprod (by positivity)
        _ = 676 * (Real.exp 1 * d) ^ 6 * (n : ℝ) ^ 3 := by ring
    have hnum : (n : ℝ) * M_X + (K : ℝ) ^ 2 * (Real.exp 1 * d) ^ K ≤
        (M_X + 676 * (Real.exp 1 * d) ^ 6) * (n : ℝ) ^ 3 := by
      have hn2 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [h1_le_n]
      have h1 := mul_le_mul_of_nonneg_right
        (show (n : ℝ) ≤ (n : ℝ) ^ 3 by nlinarith only [h1_le_n, hn2]) hMX0
      linarith only [h1, hK_pow]
    calc μ_G.real (Bad n)
        ≤ ((M_X + 676 * (Real.exp 1 * d) ^ 6) * (n : ℝ) ^ 3) * ((n : ℝ) ^ 4)⁻¹ := by
          rw [hexp_tx] at hBad_le
          exact hBad_le.trans (mul_le_mul_of_nonneg_right hnum (by positivity))
      _ = (M_X + 676 * (Real.exp 1 * d) ^ 6) * (n : ℝ)⁻¹ := by field_simp [hn_pos.ne']
  have hBad_tendsto :
      Tendsto (fun n : ℕ ↦ (G(Fin n, erEdgeProb d n)).real (Bad n)) atTop (𝓝 0) :=
    squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) hBad_bound <| by
      have hlim := (tendsto_const_nhds (x := M_X + 676 * (Real.exp 1 * d) ^ 6)).mul
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
      simpa only [Function.comp_def, mul_zero] using hlim
  have hlow : Tendsto (fun n : ℕ ↦ (G(Fin n, erEdgeProb d n)).real (E n) -
      (G(Fin n, erEdgeProb d n)).real (Bad n)) atTop (𝓝 1) := by
    simpa only [sub_zero] using (locally_tree_or_unicyclic_tendsto hd1).sub hBad_tendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds (.of_forall fun n ↦ ?_)
    (.of_forall fun _ ↦ by simp)
  have hle := (measureReal_mono (μ := G(Fin n, erEdgeProb d n)) (show E n ⊆ Good n ∪ Bad n from
    fun G hGE ↦ by
      by_cases h : ∀ v : Fin n, localTreeMsgY G v (erL d n) D R r α ≤ C * Real.log n
      · exact Or.inl ⟨hGE, h⟩
      · push Not at h; exact Or.inr ⟨hGE, h⟩)).trans
    (measureReal_union_le (μ := G(Fin n, erEdgeProb d n)) (Good n) (Bad n))
  linarith only [hle]

end MessageEstimationMain

end Papers.arxiv_2610_25391
