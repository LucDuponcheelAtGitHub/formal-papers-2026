module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanming Luo, Hao Hu, "Reconstruction and
   Symmetry of Two-Token Graphs", arXiv:2610.14135, https://arxiv.org/abs/2610.14135v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.FaultTolerantMetric
public import PaperLib.Combinatorics.SimpleGraph.TokenGraph
public import Mathlib.Algebra.Order.Group.End
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Sym.NatCard

/-!
# Token Graphs and Two-Token Graphs

Reusable theory of `k`-token graphs `G.kTokenGraph k` and two-token graphs `G.twoTokenGraph`:
functorial symmetries, local neighborhood and codegree identities, marked edges and twins,
connectivity and distance to edge stars, and the four-cycle codegree-two dichotomy.

## Main declarations

- **Token graphs**: `SimpleGraph.kTokenGraph`, `SimpleGraph.kTokenGraph_def`,
  `SimpleGraph.kTokenGraph_adj`, `SimpleGraph.kTokenGraph_eq_tokenGraph`,
  `SimpleGraph.tokenGraph_adj_iff_exists_sdiff`,
  `SimpleGraph.tokenGraph_adj_iff_exists_insert_sdiff`, `SimpleGraph.Iso.tokenGraph`,
  `SimpleGraph.tokenGraphAutHom`, `SimpleGraph.kTokenGraphOneIso`,
  `SimpleGraph.tokenGraphComplIsoNatCard`.
- **Two-token graphs & pairs**: `SimpleGraph.twoTokenGraph`, `SimpleGraph.tokenPair`,
  `SimpleGraph.tokenPair_def`, `SimpleGraph.tokenPair_comm`, `SimpleGraph.mem_tokenPair_iff`,
  `SimpleGraph.coe_tokenPair`, `SimpleGraph.val_tokenPair`, `SimpleGraph.tokenPair_eq_iff`,
  `SimpleGraph.exists_tokenPair_eq`, `SimpleGraph.offDiagSym2EquivTokenTwo`,
  `SimpleGraph.tokenGraph_two_adj_tokenPair_left`,
  `SimpleGraph.tokenGraph_two_adj_tokenPair_right`,
  `SimpleGraph.not_twoTokenGraph_adj_of_disjoint`, `SimpleGraph.not_adj_tokenPair_of_disjoint`,
  `SimpleGraph.not_adj_tokenPair_of_ne`, `SimpleGraph.twoTokenGraph_adj_iff`,
  `SimpleGraph.Iso.twoToken`, `SimpleGraph.twoTokenAutHom`,
  `SimpleGraph.tokenGraph_two_apply_tokenPair`, `SimpleGraph.coe_twoToken_inter_eq_singleton`,
  `SimpleGraph.twoToken_injective_of_exists_ne`, `SimpleGraph.twoToken_injective`,
  `SimpleGraph.tokenEdgeSet`, `SimpleGraph.tokenEdgeEquiv`, `SimpleGraph.tokenEdgeStar`,
  `SimpleGraph.isTwin_iff_neighborSet_sdiff_eq`.
- **Identities, connectivity & four-cycles**: `SimpleGraph.neighborSet_twoTokenGraph_tokenPair`,
  `SimpleGraph.ncard_neighborSet_twoTokenGraph_of_adj`,
  `SimpleGraph.ncard_neighborSet_twoTokenGraph_of_not_adj`,
  `SimpleGraph.degree_twoTokenGraph_tokenPair`,
  `SimpleGraph.ncard_commonNeighbors_twoTokenGraph_tokenPair_shared`,
  `SimpleGraph.ncard_commonNeighbors_twoTokenGraph_tokenPair_disjoint`,
  `SimpleGraph.natCard_tokenTwo_eq_choose_two`, `SimpleGraph.natCard_edgeSet_twoTokenGraph`,
  `SimpleGraph.neighborSet_inter_tokenEdgeSet_tokenPair`,
  `SimpleGraph.isTwin_iff_neighborSet_subset_tokenEdgeSet`,
  `SimpleGraph.isTwin_iff_ne_and_neighborSet_subset_tokenEdgeSet`,
  `SimpleGraph.Connected.iInf_edist_tokenPair_tokenEdgeStar`,
  `SimpleGraph.Connected.twoTokenGraph`, `SimpleGraph.Connected.sInf_dist_tokenPair_tokenEdgeStar`,
  `SimpleGraph.twoTokenGraph_connected_iff`, `SimpleGraph.twoTokenGraph_fourCycle_dichotomy`,
  `SimpleGraph.nonempty_iso_twoTokenGraph_top_fin_three`,
  `SimpleGraph.natCard_edgeSet_twoTokenGraph_pathGraph_four`.
-/

public section

open Finset Function

namespace SimpleGraph

/-! ### 1. General `k`-Token Graphs, Two-Token Graphs, and Marked Subsets -/

section GeneralTokenGraph

variable {V W U : Type*}

/-- The **`k`-token graph** of `G` on `k`-element subsets of `V`: `P` and `Q` are adjacent iff
`symmDiff (P.1 : Set V) (Q.1 : Set V) = {u, v}` for an edge `G.Adj u v`. -/
@[expose]
def kTokenGraph (G : SimpleGraph V) (k : ℕ) : SimpleGraph {s : Finset V // s.card = k} where
  Adj P Q := ∃ u v : V, G.Adj u v ∧ symmDiff (P.1 : Set V) (Q.1 : Set V) = ({u, v} : Set V)
  symm := ⟨fun _ _ ⟨u, v, huv, h⟩ ↦ ⟨u, v, huv, by rwa [symmDiff_comm]⟩⟩
  loopless := ⟨fun _ ⟨u, _, _, h⟩ ↦ by
    rw [symmDiff_self, Set.bot_eq_empty] at h; exact h.symm.subset (Set.mem_insert u _)⟩

/-- Definitional unfolding of `SimpleGraph.kTokenGraph` adjacency. -/
theorem kTokenGraph_def (G : SimpleGraph V) (k : ℕ) :
    (G.kTokenGraph k).Adj = fun P Q ↦
      ∃ u v : V, G.Adj u v ∧ symmDiff (P.1 : Set V) (Q.1 : Set V) = ({u, v} : Set V) := rfl

/-- Two `k`-subsets are adjacent in `G.kTokenGraph k` iff their set-theoretic symmetric difference
is `{u, v}` for an edge `G.Adj u v`. -/
@[grind =]
theorem kTokenGraph_adj (G : SimpleGraph V) (k : ℕ) (P Q : {s : Finset V // s.card = k}) :
    (G.kTokenGraph k).Adj P Q ↔
      ∃ u v : V, G.Adj u v ∧ symmDiff (P.1 : Set V) (Q.1 : Set V) = ({u, v} : Set V) := Iff.rfl

private lemma finset_symmDiff_eq_pair [DecidableEq V] {P Q : Finset V} {u v : V}
    (h : symmDiff (P : Set V) (Q : Set V) = ({u, v} : Set V)) : symmDiff P Q = {u, v} :=
  Finset.coe_injective (by rw [Finset.coe_symmDiff, h, Finset.coe_insert, Finset.coe_singleton])

/-- When `[DecidableEq V]` is available, `G.kTokenGraph k` equals `SimpleGraph.tokenGraph G k`. -/
theorem kTokenGraph_eq_tokenGraph [DecidableEq V] (G : SimpleGraph V) (k : ℕ) :
    G.kTokenGraph k = G.tokenGraph k := by
  ext P Q
  rw [kTokenGraph_adj, tokenGraph_adj]
  refine exists_congr fun u ↦ exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
  exact ⟨finset_symmDiff_eq_pair, fun h ↦ by
    rw [← Finset.coe_symmDiff, h, Finset.coe_insert, Finset.coe_singleton]⟩

private lemma card_sdiff_eq_of_symmDiff [DecidableEq V] {P Q : Finset V} {u v : V}
    (hcard : P.card = Q.card) (hne : u ≠ v)
    (heq : symmDiff (P : Set V) (Q : Set V) = ({u, v} : Set V)) :
    (P \ Q).card = 1 ∧ (Q \ P).card = 1 ∧ (P ∩ Q).card + 1 = P.card := by
  have hfin := finset_symmDiff_eq_pair heq
  have hdisj : Disjoint (P \ Q) (Q \ P) := Finset.disjoint_left.mpr fun x h1 h2 ↦
    (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1
  have hsd : (P \ Q).card + (Q \ P).card = 2 := by
    have hu : symmDiff P Q = (P \ Q) ∪ (Q \ P) := rfl
    rw [← Finset.card_union_of_disjoint hdisj, ← hu, hfin, Finset.card_pair hne]
  have h1 := Finset.card_sdiff_add_card_inter P Q
  have h2 := Finset.card_sdiff_add_card_inter Q P
  rw [Finset.inter_comm Q P] at h2; omega

/-- Single-move difference characterization of adjacency in `G.kTokenGraph k`. -/
theorem tokenGraph_adj_iff_exists_sdiff (G : SimpleGraph V) (k : ℕ)
    {P Q : {s : Finset V // s.card = k}} :
    (G.kTokenGraph k).Adj P Q ↔
      ∃ u v : V, G.Adj u v ∧ (P.1 : Set V) \ Q.1 = {u} ∧ (Q.1 : Set V) \ P.1 = {v} := by
  classical
  constructor
  · rintro ⟨u, v, huv, heq⟩
    obtain ⟨hcP, hcQ, _⟩ := card_sdiff_eq_of_symmDiff (P.2.trans Q.2.symm) huv.ne heq
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcP; obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hcQ
    have hab : a ≠ b := fun h ↦ (Finset.mem_sdiff.mp (h ▸ hb ▸ Finset.mem_singleton_self b)).2
      (Finset.mem_sdiff.mp (ha ▸ Finset.mem_singleton_self a)).1
    have hpair : ({a, b} : Finset V) = {u, v} := by
      change ({a} ∪ {b} : Finset V) = {u, v} at *
      calc ({a} ∪ {b} : Finset V) = (P.1 \ Q.1) ∪ (Q.1 \ P.1) := by rw [ha, hb]
        _ = symmDiff P.1 Q.1 := rfl
        _ = {u, v} := finset_symmDiff_eq_pair heq
    have ha_m : a ∈ ({u, v} : Finset V) := hpair ▸ Finset.mem_insert_self a {b}
    have hb_m : b ∈ ({u, v} : Finset V) :=
      hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha_m hb_m
    have hadj : G.Adj a b := by
      rcases ha_m with rfl | rfl <;> rcases hb_m with rfl | rfl
      exacts [(hab rfl).elim, huv, huv.symm, (hab rfl).elim]
    exact ⟨a, b, hadj, by rw [← Finset.coe_sdiff, ha, Finset.coe_singleton],
      by rw [← Finset.coe_sdiff, hb, Finset.coe_singleton]⟩
  · rintro ⟨u, v, huv, hPQ, hQP⟩
    exact ⟨u, v, huv, by rw [Set.symmDiff_def, hPQ, hQP, Set.singleton_union]⟩

/-- Single-move insertion-deletion characterization of adjacency in `G.kTokenGraph k`. -/
theorem tokenGraph_adj_iff_exists_insert_sdiff (G : SimpleGraph V) (k : ℕ)
    {P Q : {s : Finset V // s.card = k}} :
    (G.kTokenGraph k).Adj P Q ↔
      ∃ u ∈ P.1, ∃ v ∉ P.1, G.Adj u v ∧ (Q.1 : Set V) = insert v ((P.1 : Set V) \ {u}) := by
  rw [tokenGraph_adj_iff_exists_sdiff]
  constructor
  · rintro ⟨u, v, huv, hPQ, hQP⟩
    refine ⟨u, ((Set.ext_iff.mp hPQ u).mpr rfl).1, v, ((Set.ext_iff.mp hQP v).mpr rfl).2,
      huv, Set.ext fun z ↦ ?_⟩
    have hz1 := Set.ext_iff.mp hPQ z; have hz2 := Set.ext_iff.mp hQP z
    simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_insert_iff, Finset.mem_coe]
      at hz1 hz2 ⊢; tauto
  · rintro ⟨u, huP, v, hvP, huv, hQ⟩
    refine ⟨u, v, huv, Set.ext fun z ↦ ?_, Set.ext fun z ↦ ?_⟩ <;>
    · have hzQ := Set.ext_iff.mp hQ z
      simp only [Set.mem_sdiff, Finset.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff]
        at hzQ ⊢; grind

/-- Functorial graph isomorphism `G.kTokenGraph k ≃g H.kTokenGraph k` induced by `σ : G ≃g H`. -/
@[expose] def Iso.tokenGraph {G : SimpleGraph V} {H : SimpleGraph W} (σ : G ≃g H) (k : ℕ) :
    G.kTokenGraph k ≃g H.kTokenGraph k where
  toFun P := ⟨P.1.map σ.toEquiv.toEmbedding, by simp [P.2]⟩
  invFun Q := ⟨Q.1.map σ.symm.toEquiv.toEmbedding, by simp [Q.2]⟩
  left_inv P := Subtype.ext <| Finset.ext fun x ↦ by
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv]
    exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, h⟩ ↦ by rw [σ.symm_apply_apply] at h; exact h ▸ ha,
      fun hx ↦ ⟨σ x, ⟨x, hx, rfl⟩, σ.symm_apply_apply x⟩⟩
  right_inv Q := Subtype.ext <| Finset.ext fun y ↦ by
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv]
    exact ⟨fun ⟨_, ⟨b, hb, rfl⟩, h⟩ ↦ by rw [σ.apply_symm_apply] at h; exact h ▸ hb,
      fun hy ↦ ⟨σ.symm y, ⟨y, hy, rfl⟩, σ.apply_symm_apply y⟩⟩
  map_rel_iff' {P Q} := by
    change (∃ a b : W, H.Adj a b ∧
        symmDiff ((P.1.map σ.toEquiv.toEmbedding : Finset W) : Set W)
          ((Q.1.map σ.toEquiv.toEmbedding : Finset W) : Set W) = ({a, b} : Set W)) ↔
      (∃ u v : V, G.Adj u v ∧ symmDiff (P.1 : Set V) (Q.1 : Set V) = ({u, v} : Set V))
    constructor
    · rintro ⟨a, b, hab, heq⟩
      refine ⟨σ.symm a, σ.symm b, σ.symm.map_adj_iff.mpr hab, ?_⟩
      have h1 := congrArg (Set.image σ.symm) heq
      rw [Set.image_symmDiff σ.symm.injective] at h1
      simpa [Finset.coe_map, Set.image_image, RelIso.symm_apply_apply] using h1
    · rintro ⟨u, v, huv, heq⟩; refine ⟨σ u, σ v, σ.map_adj_iff.mpr huv, ?_⟩
      simp only [Finset.coe_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv]
      rw [← Set.image_symmDiff σ.injective, heq]; simp [Set.image_insert_eq]

@[simp, grind =]
theorem Iso.tokenGraph_apply_val {G : SimpleGraph V} {H : SimpleGraph W} (σ : G ≃g H)
    (k : ℕ) (P : {s : Finset V // s.card = k}) :
    (σ.tokenGraph k P).1 = P.1.map σ.toEquiv.toEmbedding := rfl

@[simp, grind =]
theorem Iso.tokenGraph_symm_apply_val {G : SimpleGraph V} {H : SimpleGraph W} (σ : G ≃g H)
    (k : ℕ) (Q : {s : Finset W // s.card = k}) :
    ((σ.tokenGraph k).symm Q).1 = Q.1.map σ.symm.toEquiv.toEmbedding := rfl

/-- The functorial token-graph map sends the identity isomorphism to the identity. -/
theorem Iso.tokenGraph_refl (G : SimpleGraph V) (k : ℕ) :
    (Iso.refl : G ≃g G).tokenGraph k = Iso.refl := by
  ext P x; simp only [Iso.tokenGraph_apply_val, Finset.mem_map, Equiv.coe_toEmbedding,
    RelIso.coe_fn_toEquiv, RelIso.refl_apply]
  exact ⟨fun ⟨_, ha, h⟩ ↦ h ▸ ha, fun hx ↦ ⟨x, hx, rfl⟩⟩

/-- The functorial token-graph map commutes with inverse isomorphisms. -/
theorem Iso.tokenGraph_symm {G : SimpleGraph V} {H : SimpleGraph W} (σ : G ≃g H) (k : ℕ) :
    σ.symm.tokenGraph k = (σ.tokenGraph k).symm := by ext Q y; simp

/-- The functorial token-graph map respects composition of graph isomorphisms. -/
theorem Iso.tokenGraph_trans {G : SimpleGraph V} {H : SimpleGraph W} {K : SimpleGraph U}
    (σ : G ≃g H) (τ : H ≃g K) (k : ℕ) :
    Iso.tokenGraph (σ.trans τ) k = (σ.tokenGraph k).trans (τ.tokenGraph k) := by
  ext P z; simp only [Iso.tokenGraph_apply_val, RelIso.trans_apply, Finset.mem_map,
    Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv]
  exact ⟨fun ⟨a, ha, h⟩ ↦ ⟨σ a, ⟨a, ha, rfl⟩, h⟩, fun ⟨_, ⟨a, ha, rfl⟩, h⟩ ↦ ⟨a, ha, h⟩⟩

/-- Canonical group homomorphism `(G ≃g G) →* (G.kTokenGraph k ≃g G.kTokenGraph k)`. -/
@[expose] def tokenGraphAutHom (G : SimpleGraph V) (k : ℕ) :
    (G ≃g G) →* (G.kTokenGraph k ≃g G.kTokenGraph k) where
  toFun σ := σ.tokenGraph k
  map_one' := Iso.tokenGraph_refl G k
  map_mul' _ _ := by rw [RelIso.mul_def, RelIso.mul_def, Iso.tokenGraph_trans]

@[simp]
theorem tokenGraphAutHom_apply (G : SimpleGraph V) (k : ℕ) (σ : G ≃g G) :
    G.tokenGraphAutHom k σ = σ.tokenGraph k := rfl

/-- Canonical isomorphism `G.kTokenGraph 1 ≃g G`. -/
@[expose] noncomputable def kTokenGraphOneIso (G : SimpleGraph V) : G.kTokenGraph 1 ≃g G where
  toFun s := (Finset.card_eq_one.mp s.2).choose
  invFun v := ⟨{v}, Finset.card_singleton v⟩
  left_inv s := Subtype.ext (Finset.card_eq_one.mp s.2).choose_spec.symm
  right_inv v := Finset.singleton_injective
    (Finset.card_eq_one.mp (Finset.card_singleton v)).choose_spec.symm
  map_rel_iff' {s t} := by
    have hs := (Finset.card_eq_one.mp s.2).choose_spec
    have ht := (Finset.card_eq_one.mp t.2).choose_spec
    let a := (Finset.card_eq_one.mp s.2).choose; let b := (Finset.card_eq_one.mp t.2).choose
    change G.Adj a b ↔
      ∃ u v : V, G.Adj u v ∧ symmDiff (s.1 : Set V) (t.1 : Set V) = ({u, v} : Set V)
    rw [hs, ht, Finset.coe_singleton, Finset.coe_singleton]; constructor
    · intro hab; exact ⟨a, b, hab, Set.ext fun z ↦ by grind⟩
    · rintro ⟨u, v, huv, heq⟩
      have hne : a ≠ b := fun h ↦ by
        have hst : ({a} : Set V) = {b} := by rw [h]
        rw [hst, symmDiff_self, Set.bot_eq_empty] at heq
        exact heq.symm.subset (Set.mem_insert u {v})
      have ha : a ∈ ({u, v} : Set V) := heq ▸ Or.inl ⟨rfl, hne⟩
      have hb : b ∈ ({u, v} : Set V) := heq ▸ Or.inr ⟨rfl, hne.symm⟩
      rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb] at hne ⊢
      exacts [(hne rfl).elim, huv, huv.symm, (hne rfl).elim]

@[simp] theorem kTokenGraphOneIso_symm_apply (G : SimpleGraph V) (v : V) :
    (G.kTokenGraphOneIso).symm v = ⟨{v}, Finset.card_singleton v⟩ := rfl

@[simp] theorem kTokenGraphOneIso_apply_singleton (G : SimpleGraph V) (v : V) :
    G.kTokenGraphOneIso ⟨{v}, Finset.card_singleton v⟩ = v :=
  G.kTokenGraphOneIso.apply_symm_apply v

/-- `Nat.card`-based complementation isomorphism requiring only `[Finite V]`. -/
@[expose] noncomputable def tokenGraphComplIsoNatCard [Finite V] (G : SimpleGraph V) (k : ℕ)
    (hk : k ≤ Nat.card V) : G.kTokenGraph k ≃g G.kTokenGraph (Nat.card V - k) :=
  let _ : Fintype V := Fintype.ofFinite V
  let _ : DecidableEq V := Classical.decEq V
  { toFun := fun P ↦ ⟨P.1ᶜ, by rw [Finset.card_compl, Nat.card_eq_fintype_card, P.2]⟩
    invFun := fun Q ↦ ⟨Q.1ᶜ, by rw [Finset.card_compl, ← Nat.card_eq_fintype_card, Q.2]; omega⟩
    left_inv := fun P ↦ Subtype.ext (compl_compl P.1)
    right_inv := fun Q ↦ Subtype.ext (compl_compl Q.1)
    map_rel_iff' := fun {P Q} ↦ by
      change (∃ u v : V, G.Adj u v ∧
          symmDiff ((P.1ᶜ : Finset V) : Set V) ((Q.1ᶜ : Finset V) : Set V) =
            ({u, v} : Set V)) ↔
        (∃ u v : V, G.Adj u v ∧ symmDiff (P.1 : Set V) (Q.1 : Set V) = ({u, v} : Set V))
      simp only [Finset.coe_compl, compl_symmDiff_compl] }

@[simp]
theorem coe_tokenGraphComplIsoNatCard_apply_val [Finite V] (G : SimpleGraph V) (k : ℕ)
    (hk : k ≤ Nat.card V) (P : {s : Finset V // s.card = k}) :
    ((G.tokenGraphComplIsoNatCard k hk P).1 : Set V) = (P.1 : Set V)ᶜ := by
  let _ : Fintype V := Fintype.ofFinite V; let _ : DecidableEq V := Classical.decEq V
  change ((P.1ᶜ : Finset V) : Set V) = (P.1 : Set V)ᶜ; exact Finset.coe_compl P.1

/-- Membership characterization for `SimpleGraph.tokenGraphComplIsoNatCard`. -/
theorem mem_tokenGraphComplIsoNatCard_iff [Finite V] (G : SimpleGraph V) (k : ℕ)
    (hk : k ≤ Nat.card V) (P : {s : Finset V // s.card = k}) (x : V) :
    x ∈ (G.tokenGraphComplIsoNatCard k hk P).1 ↔ x ∉ P.1 := by
  rw [← Finset.mem_coe, coe_tokenGraphComplIsoNatCard_apply_val, Set.mem_compl_iff, Finset.mem_coe]

end GeneralTokenGraph

section TwoTokenBasics

variable {V W : Type*}

/-- The **two-token graph** `F₂(G)` of `G` on `2`-element subsets of `V`. -/
abbrev twoTokenGraph (G : SimpleGraph V) : SimpleGraph {s : Finset V // s.card = 2} :=
  G.kTokenGraph 2

/-- Construct a `2`-element subset of `V` from `x ≠ y` via `(s(x, y) : Sym2 V).toMultiset`. -/
@[expose] def tokenPair {x y : V} (hxy : x ≠ y) : {s : Finset V // s.card = 2} :=
  ⟨⟨(s(x, y) : Sym2 V).toMultiset, by
    have h1 : (s(x, y) : Sym2 V).toMultiset = Multiset.ofList [x, y] := by simp [Sym2.toMultiset]
    rw [h1, Multiset.coe_nodup]; simp [hxy]⟩, Sym2.card_toMultiset s(x, y)⟩

/-- Definitional characterization of the underlying multiset of `SimpleGraph.tokenPair`. -/
theorem tokenPair_def {x y : V} (hxy : x ≠ y) :
    (tokenPair hxy).1.val = (s(x, y) : Sym2 V).toMultiset := rfl

/-- Order symmetry of `SimpleGraph.tokenPair`. -/
theorem tokenPair_comm {x y : V} (hxy : x ≠ y) : tokenPair hxy = tokenPair hxy.symm :=
  Subtype.ext <| Finset.eq_of_veq <| congrArg Sym2.toMultiset Sym2.eq_swap

@[simp, grind =] theorem mem_tokenPair_iff {x y z : V} (hxy : x ≠ y) :
    z ∈ (tokenPair hxy).1 ↔ z = x ∨ z = y := by
  change z ∈ (s(x, y) : Sym2 V).toMultiset ↔ z = x ∨ z = y; simp [Sym2.mem_toMultiset]

/-- Set coercion of `SimpleGraph.tokenPair hxy`. -/
theorem coe_tokenPair {x y : V} (hxy : x ≠ y) : ((tokenPair hxy).1 : Set V) = {x, y} := by
  ext z; simp [mem_tokenPair_iff]

/-- Finset identity `(tokenPair hxy).1 = {x, y}` when `[DecidableEq V]`. -/
theorem val_tokenPair [DecidableEq V] {x y : V} (hxy : x ≠ y) :
    (tokenPair hxy).1 = {x, y} := by ext z; simp [mem_tokenPair_iff]

/-- Equality criterion for unordered pairs constructed with `SimpleGraph.tokenPair`. -/
theorem tokenPair_eq_iff {x y z w : V} (hxy : x ≠ y) (hzw : z ≠ w) :
    tokenPair hxy = tokenPair hzw ↔ (x = z ∧ y = w) ∨ (x = w ∧ y = z) := by
  constructor
  · intro heq
    have hx := (Finset.ext_iff.mp (congrArg Subtype.val heq) x).mp
      ((mem_tokenPair_iff hxy).mpr (Or.inl rfl))
    have hy := (Finset.ext_iff.mp (congrArg Subtype.val heq) y).mp
      ((mem_tokenPair_iff hxy).mpr (Or.inr rfl))
    rw [mem_tokenPair_iff hzw] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    exacts [(hxy rfl).elim, Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩, (hxy rfl).elim]
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩); exacts [rfl, tokenPair_comm hxy]

private lemma tokenPair_ne_of_notMem {a b c d : V} (hab : a ≠ b) (hcd : c ≠ d)
    (hac : a ≠ c) (had : a ≠ d) : tokenPair hab ≠ tokenPair hcd := by
  intro h; rw [tokenPair_eq_iff hab hcd] at h
  rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> contradiction

private lemma tokenPair_ne_of_notMem_right {a b c d : V} (hab : a ≠ b) (hcd : c ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) : tokenPair hab ≠ tokenPair hcd := by
  rw [tokenPair_comm hab]; exact tokenPair_ne_of_notMem hab.symm hcd hbc hbd

private lemma sym2_equivMultiset_mk (x y : V) :
    (Sym2.equivMultiset V s(x, y)).1 = Multiset.ofList [x, y] := by
  have h : s(x, y) = (Sym2.equivMultiset V).symm ⟨Multiset.ofList [x, y], rfl⟩ := rfl
  exact congrArg Subtype.val ((Sym2.equivMultiset V).eq_symm_apply.mp h)

/-- Every `2`-element subset `P` has the form `tokenPair hxy` for some `x ≠ y`. -/
theorem exists_tokenPair_eq (P : {s : Finset V // s.card = 2}) :
    ∃ (x y : V) (hxy : x ≠ y), P = tokenPair hxy := by
  classical
  obtain ⟨x, y, hxy, hP⟩ := Finset.card_eq_two.mp P.2
  exact ⟨x, y, hxy, Subtype.ext (by rw [hP, val_tokenPair hxy])⟩

/-- Canonical equivalence `{z : Sym2 V // ¬ z.IsDiag} ≃ {s : Finset V // s.card = 2}`. -/
@[expose] def offDiagSym2EquivTokenTwo (V : Type*) :
    {z : Sym2 V // ¬ z.IsDiag} ≃ {s : Finset V // s.card = 2} where
  toFun z := ⟨⟨z.1.toMultiset, by
    rcases z with ⟨zval, hz⟩; induction zval using Sym2.ind with | _ x y =>
    have h1 : (s(x, y) : Sym2 V).toMultiset = Multiset.ofList [x, y] := by simp [Sym2.toMultiset]
    rw [h1, Multiset.coe_nodup]; simpa [Sym2.mk_isDiag_iff] using hz⟩, Sym2.card_toMultiset z.1⟩
  invFun s := ⟨(Sym2.equivMultiset V).symm ⟨s.1.val, s.2⟩, by
    intro hdiag
    obtain ⟨x, y, hxy⟩ := Sym2.exists.mp ⟨(Sym2.equivMultiset V).symm ⟨s.1.val, s.2⟩, rfl⟩
    have hss : Sym2.equivMultiset V s(x, y) = ⟨s.1.val, s.2⟩ := by
      rw [← hxy, (Sym2.equivMultiset V).apply_symm_apply]
    rw [hxy, Sym2.mk_isDiag_iff] at hdiag; subst hdiag
    have h0 : s(x, x) = (Sym2.equivMultiset V).symm ⟨Multiset.ofList [x, x], rfl⟩ := rfl
    have h1 : (Sym2.equivMultiset V s(x, x)).1 = Multiset.ofList [x, x] :=
      congrArg Subtype.val ((Sym2.equivMultiset V).eq_symm_apply.mp h0)
    have hs_eq : s.1.val = Multiset.ofList [x, x] := (congrArg Subtype.val hss).symm.trans h1
    have hnd := s.1.nodup; rw [hs_eq, Multiset.coe_nodup] at hnd; simp at hnd⟩
  left_inv z := by
    obtain ⟨zval, _⟩ := z; refine Subtype.ext ?_
    induction zval using Sym2.ind with | _ x y =>
    apply (Sym2.equivMultiset V).injective; apply Subtype.ext
    have h1 : (s(x, y) : Sym2 V).toMultiset = Multiset.ofList [x, y] := by simp [Sym2.toMultiset]
    change (Sym2.equivMultiset V ((Sym2.equivMultiset V).symm ⟨_, _⟩)).1 = _
    rw [(Sym2.equivMultiset V).apply_symm_apply]; exact h1.trans (sym2_equivMultiset_mk x y).symm
  right_inv s := by
    refine Subtype.ext (Finset.eq_of_veq ?_)
    obtain ⟨x, y, hxy⟩ := Sym2.exists.mp ⟨(Sym2.equivMultiset V).symm ⟨s.1.val, s.2⟩, rfl⟩
    have hss : Sym2.equivMultiset V s(x, y) = ⟨s.1.val, s.2⟩ := by
      rw [← hxy, (Sym2.equivMultiset V).apply_symm_apply]
    have h1 : (s(x, y) : Sym2 V).toMultiset = Multiset.ofList [x, y] := by simp [Sym2.toMultiset]
    change ((Sym2.equivMultiset V).symm ⟨s.1.val, s.2⟩).toMultiset = s.1.val
    rw [hxy]; exact (h1.trans (sym2_equivMultiset_mk x y).symm).trans (congrArg Subtype.val hss)

@[simp] theorem offDiagSym2EquivTokenTwo_apply_mk {x y : V} (hxy : x ≠ y) :
    offDiagSym2EquivTokenTwo V ⟨s(x, y), Sym2.mk_isDiag_iff.not.mpr hxy⟩ = tokenPair hxy :=
  Subtype.ext (Finset.eq_of_veq rfl)

@[simp] theorem offDiagSym2EquivTokenTwo_symm_apply_tokenPair {x y : V} (hxy : x ≠ y) :
    (offDiagSym2EquivTokenTwo V).symm (tokenPair hxy) =
      ⟨s(x, y), Sym2.mk_isDiag_iff.not.mpr hxy⟩ :=
  (offDiagSym2EquivTokenTwo V).symm_apply_eq.mpr (offDiagSym2EquivTokenTwo_apply_mk hxy).symm

@[simp, grind =]
theorem tokenGraph_two_adj_tokenPair_left (G : SimpleGraph V) {x y z : V}
    (hxy : x ≠ y) (hxz : x ≠ z) :
    (G.kTokenGraph 2).Adj (tokenPair hxy) (tokenPair hxz) ↔ G.Adj y z := by
  rw [kTokenGraph_adj]; constructor
  · rintro ⟨u, v, huv, heq⟩
    have hyz : y ≠ z := fun h ↦ by
      subst h; rw [symmDiff_self, Set.bot_eq_empty] at heq
      exact heq.symm.subset (Set.mem_insert u {v})
    have hsd : symmDiff ((tokenPair hxy).1 : Set V) ((tokenPair hxz).1 : Set V) = {y, z} := by
      ext w; simp only [Set.mem_symmDiff, Finset.mem_coe, mem_tokenPair_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]; grind
    rw [hsd] at heq
    have hy : y ∈ ({u, v} : Set V) := heq ▸ Set.mem_insert y {z}
    have hz : z ∈ ({u, v} : Set V) := heq ▸ Set.mem_insert_of_mem y (Set.mem_singleton z)
    rcases hy with rfl | rfl <;> rcases hz with rfl | rfl
    exacts [(hyz rfl).elim, huv, huv.symm, (hyz rfl).elim]
  · intro hyz; refine ⟨y, z, hyz, Set.ext fun w ↦ ?_⟩
    simp only [Set.mem_symmDiff, Finset.mem_coe, mem_tokenPair_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff]; grind

@[simp, grind =]
theorem tokenGraph_two_adj_tokenPair_right (G : SimpleGraph V) {x y z : V}
    (hxz : x ≠ z) (hyz : y ≠ z) :
    (G.kTokenGraph 2).Adj (tokenPair hxz) (tokenPair hyz) ↔ G.Adj x y := by
  rw [tokenPair_comm hxz, tokenPair_comm hyz, tokenGraph_two_adj_tokenPair_left]

/-- Disjoint `2`-subsets cannot be adjacent in `G.twoTokenGraph`. -/
theorem not_twoTokenGraph_adj_of_disjoint (G : SimpleGraph V)
    {P Q : {s : Finset V // s.card = 2}} (hdisj : Disjoint P.1 Q.1) :
    ¬ (G.kTokenGraph 2).Adj P Q := by
  classical
  rintro ⟨u, v, _, heq⟩
  have hfin := finset_symmDiff_eq_pair heq
  have hcard : (symmDiff P.1 Q.1).card = 4 := by
    rw [Finset.symmDiff_eq_union hdisj, Finset.card_union_of_disjoint hdisj, P.2, Q.2]
  rw [hfin] at hcard; have hle : ({u, v} : Finset V).card ≤ 2 := Finset.card_le_two; omega

/-- Disjoint `tokenPair` configurations cannot be adjacent in `G.twoTokenGraph`. -/
theorem not_adj_tokenPair_of_disjoint (G : SimpleGraph V) {a b c d : V}
    (hab : a ≠ b) (hcd : c ≠ d) (hdisj : Disjoint (tokenPair hab).1 (tokenPair hcd).1) :
    ¬ (G.kTokenGraph 2).Adj (tokenPair hab) (tokenPair hcd) :=
  not_twoTokenGraph_adj_of_disjoint G hdisj

/-- Pairwise distinctness of `{a, b}` and `{c, d}` implies non-adjacency in `G.twoTokenGraph`. -/
theorem not_adj_tokenPair_of_ne (G : SimpleGraph V) {a b c d : V}
    (hab : a ≠ b) (hcd : c ≠ d) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    ¬ (G.kTokenGraph 2).Adj (tokenPair hab) (tokenPair hcd) := by
  apply not_adj_tokenPair_of_disjoint; rw [Finset.disjoint_left]; intro z hz1 hz2
  rw [mem_tokenPair_iff] at hz1 hz2
  rcases hz1 with rfl | rfl <;> rcases hz2 with rfl | rfl <;> contradiction

/-- Characterization of adjacency in `G.twoTokenGraph` via a shared vertex and an edge. -/
theorem twoTokenGraph_adj_iff (G : SimpleGraph V) {P Q : {s : Finset V // s.card = 2}} :
    (G.kTokenGraph 2).Adj P Q ↔
      ∃ (x y z : V) (hxy : x ≠ y) (hxz : x ≠ z),
        G.Adj y z ∧ P = tokenPair hxy ∧ Q = tokenPair hxz := by
  constructor
  · intro hadj
    classical
    obtain ⟨y, z, hyz, hPQ, hQP⟩ := (tokenGraph_adj_iff_exists_sdiff G 2).mp hadj
    have hyP : y ∈ P.1 := ((Set.ext_iff.mp hPQ y).mpr rfl).1
    have hzP : z ∉ P.1 := ((Set.ext_iff.mp hQP z).mpr rfl).2
    have hzQ : z ∈ Q.1 := ((Set.ext_iff.mp hQP z).mpr rfl).1
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hyP, P.2])
    have hx_er : x ∈ P.1.erase y := hx ▸ Finset.mem_singleton_self x
    have hxy : x ≠ y := (Finset.mem_erase.mp hx_er).1
    have hxP : x ∈ P.1 := (Finset.mem_erase.mp hx_er).2
    have hxz : x ≠ z := fun h ↦ hzP (h ▸ hxP)
    have hxQ : x ∈ Q.1 := by_contra fun hn ↦ hxy ((Set.ext_iff.mp hPQ x).mp ⟨hxP, hn⟩)
    refine ⟨x, y, z, hxy, hxz, hyz, Subtype.ext ?_, Subtype.ext ?_⟩
    · rw [val_tokenPair hxy, ← Finset.insert_erase hyP, hx, Finset.pair_comm]
    · rw [val_tokenPair hxz]
      exact (Finset.eq_of_subset_of_card_le (fun w hw ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl <;> assumption) (by rw [Finset.card_pair hxz, Q.2])).symm
  · rintro ⟨x, y, z, hxy, hxz, hyz, rfl, rfl⟩
    exact (tokenGraph_two_adj_tokenPair_left G hxy hxz).mpr hyz

/-- The induced isomorphism `G.twoTokenGraph ≃g H.twoTokenGraph` from `σ : G ≃g H`. -/
abbrev Iso.twoToken {G : SimpleGraph V} {H : SimpleGraph W} (σ : G ≃g H) :
    G.twoTokenGraph ≃g H.twoTokenGraph := σ.tokenGraph 2

/-- The induced group homomorphism `(G ≃g G) →* (G.kTokenGraph 2 ≃g G.kTokenGraph 2)`. -/
abbrev twoTokenAutHom (G : SimpleGraph V) :
    (G ≃g G) →* (G.kTokenGraph 2 ≃g G.kTokenGraph 2) := G.tokenGraphAutHom 2

@[simp]
theorem tokenGraph_two_apply_tokenPair {G : SimpleGraph V} {H : SimpleGraph W} (σ : G ≃g H)
    {x y : V} (hxy : x ≠ y) :
    σ.tokenGraph 2 (tokenPair hxy) = tokenPair (σ.injective.ne hxy) := by
  apply Subtype.ext; ext w; simp only [Iso.tokenGraph_apply_val, Finset.mem_map,
    Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv, mem_tokenPair_iff]
  exact ⟨fun ⟨u, hu, huw⟩ ↦ by rcases hu with rfl | rfl <;> simp [← huw],
    fun h ↦ by rcases h with rfl | rfl; exacts [⟨x, Or.inl rfl, rfl⟩, ⟨y, Or.inr rfl, rfl⟩]⟩

/-- Intersection of images of two incident pairs under `σ.twoToken` isolates `σ v`. -/
theorem coe_twoToken_inter_eq_singleton {G : SimpleGraph V} {H : SimpleGraph W} (σ : G ≃g H)
    {v x y : V} (hvx : v ≠ x) (hvy : v ≠ y) (hxy : x ≠ y) :
    (((σ.twoToken (tokenPair hvx)).1 : Set W) ∩ ((σ.twoToken (tokenPair hvy)).1 : Set W)) =
      {σ v} := by
  rw [Iso.twoToken, tokenGraph_two_apply_tokenPair, tokenGraph_two_apply_tokenPair,
    coe_tokenPair, coe_tokenPair]
  ext w; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨?_, fun h ↦ h ▸ ⟨Or.inl rfl, Or.inl rfl⟩⟩
  rintro ⟨rfl | rfl, h | h⟩; exacts [rfl, rfl, h, (hxy (σ.injective h)).elim]

/-- Faithfulness of `Iso.twoToken` whenever `V` contains three distinct vertices. -/
theorem twoToken_injective_of_exists_ne {G : SimpleGraph V} {H : SimpleGraph W}
    (h3 : ∃ a b c : V, a ≠ b ∧ b ≠ c ∧ a ≠ c) :
    Function.Injective (Iso.twoToken (G := G) (H := H)) := by
  obtain ⟨a, b, c, hab, hbc, hac⟩ := h3; intro σ₁ σ₂ hσ; ext v
  have hpick : ∃ x y : V, v ≠ x ∧ v ≠ y ∧ x ≠ y := by
    by_cases hva : v = a
    · subst hva; exact ⟨b, c, hab, hac, hbc⟩
    · by_cases hvb : v = b
      · subst hvb; exact ⟨a, c, hab.symm, hbc, hac⟩
      · exact ⟨a, b, hva, hvb, hab⟩
  obtain ⟨x, y, hvx, hvy, hxy⟩ := hpick
  exact Set.singleton_eq_singleton_iff.mp (by
    rw [← coe_twoToken_inter_eq_singleton σ₁ hvx hvy hxy,
      ← coe_twoToken_inter_eq_singleton σ₂ hvx hvy hxy, hσ])

private lemma exists_three_ne_of_three_le_natCard {V : Type*} (hcard : 3 ≤ Nat.card V) :
    ∃ a b c : V, a ≠ b ∧ b ≠ c ∧ a ≠ c := by
  have hfin : Finite V := Nat.finite_of_card_ne_zero (by omega)
  have hft : Fintype V := Fintype.ofFinite V
  have hlt : 2 < (Finset.univ : Finset V).card := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card]; omega
  obtain ⟨a, b, c, -, -, -, hab, hac, hbc⟩ := Finset.two_lt_card_iff.mp hlt
  exact ⟨a, b, c, hab, hbc, hac⟩

/-- Faithfulness of `Iso.twoToken` when `3 ≤ Nat.card V`. -/
theorem twoToken_injective {G : SimpleGraph V} {H : SimpleGraph W} (hcard : 3 ≤ Nat.card V) :
    Function.Injective (Iso.twoToken (G := G) (H := H)) :=
  twoToken_injective_of_exists_ne (exists_three_ne_of_three_le_natCard hcard)

/-- The marked edge set of `G` inside `{s : Finset V // s.card = 2}`. -/
@[expose] def tokenEdgeSet (G : SimpleGraph V) : Set {s : Finset V // s.card = 2} :=
  {P | ∃ (x y : V) (h : G.Adj x y), P = tokenPair h.ne}

/-- Definitional unfolding of `SimpleGraph.tokenEdgeSet`. -/
theorem tokenEdgeSet_def (G : SimpleGraph V) :
    G.tokenEdgeSet = {P | ∃ (x y : V) (h : G.Adj x y), P = tokenPair h.ne} := rfl

@[simp, grind =] theorem tokenPair_mem_tokenEdgeSet_iff (G : SimpleGraph V) {x y : V}
    (hxy : x ≠ y) : tokenPair hxy ∈ G.tokenEdgeSet ↔ G.Adj x y := by
  refine ⟨fun ⟨u, v, huv, heq⟩ ↦ ?_, fun hadj ↦ ⟨x, y, hadj, rfl⟩⟩
  rw [tokenPair_eq_iff hxy huv.ne] at heq
  rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [huv, huv.symm]

/-- Canonical equivalence `G.edgeSet ≃ G.tokenEdgeSet`, requiring no `[DecidableEq V]`. -/
@[expose] def tokenEdgeEquiv (G : SimpleGraph V) : G.edgeSet ≃ G.tokenEdgeSet where
  toFun e := ⟨offDiagSym2EquivTokenTwo V ⟨e.1, G.not_isDiag_of_mem_edgeSet e.2⟩, by
    rcases e with ⟨e_val, he⟩; induction e_val using Sym2.ind with | _ x y =>
    exact ⟨x, y, he, (offDiagSym2EquivTokenTwo_apply_mk (G.adj_symm he).ne.symm).symm⟩⟩
  invFun P := ⟨((offDiagSym2EquivTokenTwo V).symm P.1).1, by
    obtain ⟨_, ⟨x, y, hadj, rfl⟩⟩ := P; simpa [mem_edgeSet] using hadj⟩
  left_inv e := by
    have h := (offDiagSym2EquivTokenTwo V).symm_apply_apply ⟨e.1, G.not_isDiag_of_mem_edgeSet e.2⟩
    exact Subtype.ext (congrArg (fun x : {z : Sym2 V // ¬ z.IsDiag} ↦ x.1) h)
  right_inv P := by
    dsimp only
    exact Subtype.ext <| (offDiagSym2EquivTokenTwo V).apply_symm_apply P.1

/-- The **edge star** `δ_G(v)` of vertex `v` inside `{s : Finset V // s.card = 2}`. -/
@[expose] def tokenEdgeStar (G : SimpleGraph V) (v : V) : Set {s : Finset V // s.card = 2} :=
  {P | ∃ (x : V) (h : G.Adj v x), P = tokenPair h.ne}

/-- Definitional unfolding of `SimpleGraph.tokenEdgeStar`. -/
theorem tokenEdgeStar_def (G : SimpleGraph V) (v : V) :
    G.tokenEdgeStar v = {P | ∃ (x : V) (h : G.Adj v x), P = tokenPair h.ne} := rfl

/-- Membership characterization for `SimpleGraph.tokenEdgeStar`. -/
theorem mem_tokenEdgeStar_iff (G : SimpleGraph V) (v : V) (P : {s : Finset V // s.card = 2}) :
    P ∈ G.tokenEdgeStar v ↔ v ∈ P.1 ∧ P ∈ G.tokenEdgeSet := by
  constructor
  · rintro ⟨x, h, rfl⟩
    exact ⟨(mem_tokenPair_iff h.ne).mpr (Or.inl rfl), x, v, h.symm, tokenPair_comm h.ne⟩
  · rintro ⟨hv, x, y, hxy, rfl⟩; rw [mem_tokenPair_iff] at hv
    rcases hv with rfl | rfl; exacts [⟨y, hxy, rfl⟩, ⟨x, hxy.symm, tokenPair_comm hxy.ne⟩]

@[simp, grind =] theorem tokenPair_mem_tokenEdgeStar_left (G : SimpleGraph V) {v x : V}
    (hvx : v ≠ x) : tokenPair hvx ∈ G.tokenEdgeStar v ↔ G.Adj v x := by
  rw [mem_tokenEdgeStar_iff, mem_tokenPair_iff, tokenPair_mem_tokenEdgeSet_iff]; simp

@[simp, grind =] theorem tokenPair_mem_tokenEdgeStar_right (G : SimpleGraph V) {x v : V}
    (hxv : x ≠ v) : tokenPair hxv ∈ G.tokenEdgeStar v ↔ G.Adj v x := by
  rw [tokenPair_comm hxv, tokenPair_mem_tokenEdgeStar_left]

/-- Every edge star `G.tokenEdgeStar v` is contained in `G.tokenEdgeSet`. -/
theorem tokenEdgeStar_subset_tokenEdgeSet (G : SimpleGraph V) (v : V) :
    G.tokenEdgeStar v ⊆ G.tokenEdgeSet := fun _ hP ↦ ((mem_tokenEdgeStar_iff G v _).mp hP).2

/-- Characterization of canonical `SimpleGraph.IsTwin` via equality of external neighbor sets. -/
theorem isTwin_iff_neighborSet_sdiff_eq (G : SimpleGraph V) (a b : V) :
    G.IsTwin a b ↔ a ≠ b ∧ G.neighborSet a \ {b} = G.neighborSet b \ {a} := by
  rw [isTwin_iff_forall_adj_of_ne]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ Set.ext fun w ↦ ?_, fun h w hwa hwb ↦ ?_⟩
  · simp only [Set.mem_sdiff, mem_neighborSet, Set.mem_singleton_iff]
    refine ⟨fun ⟨haw, hwb⟩ ↦ ?_, fun ⟨hbw, hwa⟩ ↦ ?_⟩
    · have hwa : w ≠ a := fun heq ↦ G.loopless.irrefl a (heq ▸ haw)
      exact ⟨(h w hwa hwb).mp haw, hwa⟩
    · have hwb : w ≠ b := fun heq ↦ G.loopless.irrefl b (heq ▸ hbw)
      exact ⟨(h w hwa hwb).mpr hbw, hwb⟩
  · have hw := Set.ext_iff.mp h w
    simp only [Set.mem_sdiff, mem_neighborSet, Set.mem_singleton_iff, hwa, hwb, not_false_eq_true,
      and_true] at hw
    exact hw

end TwoTokenBasics

/-! ### 2. Two-Token Neighborhood, Degree, Codegree, Counting, and Marked Neighborhood -/

section TwoTokenIdentities

variable {V : Type*}

/-- Disjointness of the two single-token-move branches of `G.twoTokenGraph.neighborSet`. -/
theorem disjoint_neighborSet_twoTokenGraph_branches (G : SimpleGraph V) {x y : V} (hxy : x ≠ y) :
    Disjoint
      {P | ∃ z ∈ G.neighborSet y \ {x}, ∃ (hxz : x ≠ z), P = tokenPair hxz}
      {P | ∃ z ∈ G.neighborSet x \ {y}, ∃ (hyz : y ≠ z), P = tokenPair hyz} := by
  rw [Set.disjoint_left]; rintro P ⟨z₁, hz₁, hxz₁, rfl⟩ ⟨z₂, _, hyz₂, heq⟩
  rw [tokenPair_eq_iff hxz₁ hyz₂] at heq
  rcases heq with ⟨rfl, _⟩ | ⟨_, rfl⟩; exacts [hxy rfl, G.loopless.irrefl z₁ hz₁.1]

/-- Decomposition of `G.twoTokenGraph.neighborSet (tokenPair hxy)` into two disjoint branches. -/
theorem neighborSet_twoTokenGraph_tokenPair (G : SimpleGraph V) {x y : V} (hxy : x ≠ y) :
    G.twoTokenGraph.neighborSet (tokenPair hxy) =
      {P | ∃ z ∈ G.neighborSet y \ {x}, ∃ (hxz : x ≠ z), P = tokenPair hxz} ∪
        {P | ∃ z ∈ G.neighborSet x \ {y}, ∃ (hyz : y ≠ z), P = tokenPair hyz} := by
  ext P; simp only [mem_neighborSet, Set.mem_union, Set.mem_ofPred_eq, Set.mem_sdiff,
    Set.mem_singleton_iff]
  constructor
  · intro hadj; obtain ⟨u, v, w, huv, huw, hvw, heqP, rfl⟩ := (twoTokenGraph_adj_iff G).mp hadj
    rw [tokenPair_eq_iff hxy huv] at heqP
    rcases heqP with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [Or.inl ⟨w, ⟨hvw, fun h ↦ huw h.symm⟩, huw, rfl⟩,
      Or.inr ⟨w, ⟨hvw, fun h ↦ huw h.symm⟩, huw, rfl⟩]
  · rintro (⟨z, ⟨hyz, _⟩, hxz, rfl⟩ | ⟨z, ⟨hxz, _⟩, hyz, rfl⟩)
    · exact (tokenGraph_two_adj_tokenPair_left G hxy hxz).mpr hyz
    · rw [tokenPair_comm hxy]; exact (tokenGraph_two_adj_tokenPair_left G hxy.symm hyz).mpr hxz

/-- Adjacent vertices `x` and `y` have neighborhood cardinalities summing to at least `2`. -/
theorem two_le_ncard_neighborSet_add_of_adj [Finite V] (G : SimpleGraph V) {x y : V}
    (hadj : G.Adj x y) : 2 ≤ (G.neighborSet x).ncard + (G.neighborSet y).ncard := by
  have hx := Nat.succ_le_of_lt ((Set.ncard_pos (G.neighborSet x).toFinite).mpr ⟨y, hadj⟩)
  have hy := Nat.succ_le_of_lt ((Set.ncard_pos (G.neighborSet y).toFinite).mpr ⟨x, hadj.symm⟩)
  omega

private lemma ncard_tokenBranch_eq (G : SimpleGraph V) (a b : V) :
    ({P | ∃ z ∈ G.neighborSet b \ {a}, ∃ (haz : a ≠ z), P = tokenPair haz} :
        Set {s : Finset V // s.card = 2}).ncard = (G.neighborSet b \ {a}).ncard := by
  symm
  refine Set.ncard_congr (fun z hz ↦ tokenPair (fun h ↦ hz.2 h.symm))
    (fun z hz ↦ ⟨z, hz, fun h ↦ hz.2 h.symm, rfl⟩) (fun z₁ z₂ hz₁ hz₂ heq ↦ ?_)
    (fun P ⟨z, hz, haz, hP⟩ ↦ ⟨z, hz, by simpa using hP.symm⟩)
  rw [tokenPair_eq_iff] at heq; rcases heq with ⟨_, rfl⟩ | ⟨h1, _⟩
  exacts [rfl, (hz₂.2 (Set.mem_singleton_iff.mpr h1.symm)).elim]

private lemma ncard_neighborSet_twoTokenGraph_tokenPair_eq [Finite V] (G : SimpleGraph V)
    {x y : V} (hxy : x ≠ y) :
    (G.twoTokenGraph.neighborSet (tokenPair hxy)).ncard =
      (G.neighborSet y \ {x}).ncard + (G.neighborSet x \ {y}).ncard := by
  have : Fintype V := Fintype.ofFinite V
  rw [neighborSet_twoTokenGraph_tokenPair G hxy,
    Set.ncard_union_eq (disjoint_neighborSet_twoTokenGraph_branches G hxy)
      (Set.toFinite _) (Set.toFinite _),
    ncard_tokenBranch_eq G x y, ncard_tokenBranch_eq G y x]

/-- Neighborhood cardinality of an adjacent pair `tokenPair hxy` in `G.twoTokenGraph`. -/
theorem ncard_neighborSet_twoTokenGraph_of_adj [Finite V] (G : SimpleGraph V) {x y : V}
    (hxy : x ≠ y) (hadj : G.Adj x y) :
    (G.twoTokenGraph.neighborSet (tokenPair hxy)).ncard =
      (G.neighborSet x).ncard + (G.neighborSet y).ncard - 2 := by
  rw [ncard_neighborSet_twoTokenGraph_tokenPair_eq G hxy]
  have hx := Set.ncard_sdiff_singleton_add_one hadj (G.neighborSet x).toFinite
  have hy := Set.ncard_sdiff_singleton_add_one hadj.symm (G.neighborSet y).toFinite; omega

/-- Neighborhood cardinality of a non-adjacent pair `tokenPair hxy` in `G.twoTokenGraph`. -/
theorem ncard_neighborSet_twoTokenGraph_of_not_adj [Finite V] (G : SimpleGraph V) {x y : V}
    (hxy : x ≠ y) (hnadj : ¬ G.Adj x y) :
    (G.twoTokenGraph.neighborSet (tokenPair hxy)).ncard =
      (G.neighborSet x).ncard + (G.neighborSet y).ncard := by
  rw [ncard_neighborSet_twoTokenGraph_tokenPair_eq G hxy,
    Set.sdiff_singleton_eq_self (fun h ↦ hnadj (G.adj_symm h)),
    Set.sdiff_singleton_eq_self hnadj, add_comm]

/-- Degree identity in `G.twoTokenGraph`: `d(xy) = d(x) + d(y) - 2 A(x, y)`. -/
theorem degree_twoTokenGraph_tokenPair [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel G.twoTokenGraph.Adj] {x y : V} (hxy : x ≠ y) :
    G.twoTokenGraph.degree (tokenPair hxy) =
      G.degree x + G.degree y - if G.Adj x y then 2 else 0 := by
  rw [← G.twoTokenGraph.ncard_neighborSet (tokenPair hxy), ← G.ncard_neighborSet x,
    ← G.ncard_neighborSet y]
  by_cases hadj : G.Adj x y
  · simp [hadj, ncard_neighborSet_twoTokenGraph_of_adj G hxy hadj]
  · simp [hadj, ncard_neighborSet_twoTokenGraph_of_not_adj G hxy hadj]

/-- Explicit characterization of the common neighbors of two overlapping configurations `rx` and
`ry` in `G.twoTokenGraph`. -/
theorem mem_commonNeighbors_twoTokenGraph_tokenPair_shared (G : SimpleGraph V)
    {r x y : V} (hrx : r ≠ x) (hry : r ≠ y) (hxy : x ≠ y) {P : {s : Finset V // s.card = 2}} :
    P ∈ G.twoTokenGraph.commonNeighbors (tokenPair hrx) (tokenPair hry) ↔
      (∃ (z : V) (hrz : r ≠ z), z ∈ G.commonNeighbors x y ∧ P = tokenPair hrz) ∨
        (r ∈ G.commonNeighbors x y ∧ P = tokenPair hxy) := by
  rw [mem_commonNeighbors]; constructor
  · rintro ⟨hP1, hP2⟩
    have hmem1 : P ∈ G.twoTokenGraph.neighborSet (tokenPair hrx) := hP1
    rw [neighborSet_twoTokenGraph_tokenPair G hrx] at hmem1
    rcases hmem1 with ⟨z, ⟨hxz, _⟩, hrz, rfl⟩ | ⟨z, ⟨hrz', _⟩, hxz, rfl⟩
    · refine Or.inl ⟨z, hrz, ⟨hxz, (tokenGraph_two_adj_tokenPair_left G hry hrz).mp hP2⟩, rfl⟩
    · by_cases hzy : z = y
      · subst hzy; rw [tokenPair_comm hry, tokenPair_comm hxz] at hP2
        exact Or.inr ⟨⟨((tokenGraph_two_adj_tokenPair_left G hry.symm hxz.symm).mp hP2).symm,
          hrz'.symm⟩, rfl⟩
      · exact (not_adj_tokenPair_of_ne G hry hxz hrx hrz'.ne hxy.symm (fun h ↦ hzy h.symm) hP2).elim
  · rintro (⟨z, hrz, ⟨hxz, hyz⟩, rfl⟩ | ⟨⟨hxr, hyr⟩, rfl⟩)
    · exact ⟨(tokenGraph_two_adj_tokenPair_left G hrx hrz).mpr hxz,
        (tokenGraph_two_adj_tokenPair_left G hry hrz).mpr hyz⟩
    · refine ⟨?_, (tokenGraph_two_adj_tokenPair_right G hry hxy).mpr hxr.symm⟩
      rw [tokenPair_comm hrx]; exact (tokenGraph_two_adj_tokenPair_left G hrx.symm hxy).mpr hyr.symm

/-- Shared-vertex codegree identity: `codeg_{F₂(G)}(xs, ys) = codeg_G(x, y)`. -/
theorem ncard_commonNeighbors_twoTokenGraph_tokenPair_shared (G : SimpleGraph V)
    {x y s : V} (hxy : x ≠ y) (hxs : x ≠ s) (hys : y ≠ s) :
    (G.twoTokenGraph.commonNeighbors (tokenPair hxs) (tokenPair hys)).ncard =
      (G.commonNeighbors x y).ncard := by
  classical
  symm
  refine Set.ncard_congr
    (fun z _ ↦ if hzs : z = s then tokenPair hxy else tokenPair (Ne.symm hzs))
    (fun z hz ↦ ?_) (fun z₁ z₂ _ _ heq ↦ ?_) (fun P hP ↦ ?_)
  · rw [tokenPair_comm hxs, tokenPair_comm hys,
      mem_commonNeighbors_twoTokenGraph_tokenPair_shared G hxs.symm hys.symm hxy]
    split_ifs with hzs
    exacts [Or.inr ⟨hzs ▸ hz, rfl⟩, Or.inl ⟨z, Ne.symm hzs, hz, rfl⟩]
  · split_ifs at heq with hz₁s hz₂s hz₂s'
    · exact hz₁s.trans hz₂s.symm
    · exact (tokenPair_ne_of_notMem (Ne.symm hz₂s) hxy hxs.symm hys.symm heq.symm).elim
    · exact (tokenPair_ne_of_notMem (Ne.symm hz₁s) hxy hxs.symm hys.symm heq).elim
    · rw [tokenPair_eq_iff (Ne.symm hz₁s) (Ne.symm hz₂s')] at heq
      rcases heq with ⟨_, rfl⟩ | ⟨h1, _⟩; exacts [rfl, (hz₂s' h1.symm).elim]
  · rw [tokenPair_comm hxs, tokenPair_comm hys,
      mem_commonNeighbors_twoTokenGraph_tokenPair_shared G hxs.symm hys.symm hxy] at hP
    rcases hP with ⟨z, hsz, hz, rfl⟩ | ⟨hs, rfl⟩
    exacts [⟨z, hz, by simp [Ne.symm hsz]⟩, ⟨s, hs, by simp⟩]

private lemma mem_neighborSet_tokenPair_disjoint_branch {G : SimpleGraph V}
    {a b c d z : V} (hcd : c ≠ d) (hac : a ≠ c) (had : a ≠ d) (haz : a ≠ z)
    (hbz : G.Adj b z) (hmem : tokenPair haz ∈ G.twoTokenGraph.neighborSet (tokenPair hcd)) :
    (G.Adj a c ∧ G.Adj b d ∧ tokenPair haz = tokenPair had) ∨
      (G.Adj a d ∧ G.Adj b c ∧ tokenPair haz = tokenPair hac) := by
  rw [neighborSet_twoTokenGraph_tokenPair G hcd] at hmem
  rcases hmem with ⟨w, ⟨hdw, _⟩, hcw, heq⟩ | ⟨w, ⟨hcw, _⟩, hdw, heq⟩
  · rw [tokenPair_eq_iff haz hcw] at heq
    rcases heq with ⟨rfl, _⟩ | ⟨rfl, rfl⟩
    exacts [(hac rfl).elim, Or.inr ⟨hdw.symm, hbz, rfl⟩]
  · rw [tokenPair_eq_iff haz hdw] at heq
    rcases heq with ⟨rfl, _⟩ | ⟨rfl, rfl⟩
    exacts [(had rfl).elim, Or.inl ⟨hcw.symm, hbz, rfl⟩]

/-- Explicit characterization of the common neighbors of two disjoint configurations `ab` and
`cd` in `G.twoTokenGraph`. -/
theorem mem_commonNeighbors_twoTokenGraph_tokenPair_disjoint (G : SimpleGraph V)
    {a b c d : V} (hab : a ≠ b) (hcd : c ≠ d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) {P : {s : Finset V // s.card = 2}} :
    P ∈ G.twoTokenGraph.commonNeighbors (tokenPair hab) (tokenPair hcd) ↔
      (G.Adj a c ∧ G.Adj b d ∧ (P = tokenPair had ∨ P = tokenPair hbc)) ∨
        (G.Adj a d ∧ G.Adj b c ∧ (P = tokenPair hac ∨ P = tokenPair hbd)) := by
  rw [mem_commonNeighbors]; constructor
  · rintro ⟨hP1, hP2⟩
    have hm1 : P ∈ G.twoTokenGraph.neighborSet (tokenPair hab) := hP1
    rw [neighborSet_twoTokenGraph_tokenPair G hab] at hm1
    rcases hm1 with ⟨z, ⟨hbz, _⟩, haz, rfl⟩ | ⟨z, ⟨haz, _⟩, hbz, rfl⟩
    · rcases mem_neighborSet_tokenPair_disjoint_branch hcd hac had haz hbz hP2 with
        ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      exacts [Or.inl ⟨h1, h2, Or.inl h3⟩, Or.inr ⟨h1, h2, Or.inl h3⟩]
    · rcases mem_neighborSet_tokenPair_disjoint_branch hcd hbc hbd hbz haz hP2 with
        ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      exacts [Or.inr ⟨h2, h1, Or.inr h3⟩, Or.inl ⟨h2, h1, Or.inr h3⟩]
  · rintro (⟨hac_a, hbd_a, rfl | rfl⟩ | ⟨had_a, hbc_a, rfl | rfl⟩)
    · exact ⟨(tokenGraph_two_adj_tokenPair_left G hab had).mpr hbd_a, by
        rw [tokenPair_comm hcd, tokenPair_comm had]
        exact (tokenGraph_two_adj_tokenPair_left G hcd.symm had.symm).mpr hac_a.symm⟩
    · refine ⟨?_, ?_⟩
      · rw [tokenPair_comm hab]; exact (tokenGraph_two_adj_tokenPair_left G hab.symm hbc).mpr hac_a
      · rw [tokenPair_comm hbc]
        exact (tokenGraph_two_adj_tokenPair_left G hcd hbc.symm).mpr hbd_a.symm
    · refine ⟨(tokenGraph_two_adj_tokenPair_left G hab hac).mpr hbc_a, ?_⟩
      rw [tokenPair_comm hac]
      exact (tokenGraph_two_adj_tokenPair_left G hcd hac.symm).mpr had_a.symm
    · refine ⟨?_, ?_⟩
      · rw [tokenPair_comm hab]; exact (tokenGraph_two_adj_tokenPair_left G hab.symm hbd).mpr had_a
      · rw [tokenPair_comm hcd, tokenPair_comm hbd]
        exact (tokenGraph_two_adj_tokenPair_left G hcd.symm hbd.symm).mpr hbc_a.symm

/-- Disjoint-pair codegree identity in `G.twoTokenGraph`. -/
theorem ncard_commonNeighbors_twoTokenGraph_tokenPair_disjoint (G : SimpleGraph V)
    [DecidableRel G.Adj] {a b c d : V} (hab : a ≠ b) (hcd : c ≠ d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    (G.twoTokenGraph.commonNeighbors (tokenPair hab) (tokenPair hcd)).ncard =
      2 * ((if G.Adj a c ∧ G.Adj b d then 1 else 0) +
        (if G.Adj a d ∧ G.Adj b c then 1 else 0)) := by
  classical
  let S₁ : Set {s : Finset V // s.card = 2} := {tokenPair had, tokenPair hbc}
  let S₂ : Set {s : Finset V // s.card = 2} := {tokenPair hac, tokenPair hbd}
  have hS₁_card : S₁.ncard = 2 := Set.ncard_pair (tokenPair_ne_of_notMem had hbc hab hac)
  have hS₂_card : S₂.ncard = 2 := Set.ncard_pair (tokenPair_ne_of_notMem hac hbd hab had)
  have hdisj : Disjoint S₁ S₂ := by
    rw [Set.disjoint_left]; rintro P (rfl | rfl) (h | h)
    · exact tokenPair_ne_of_notMem_right had hac had.symm hcd.symm h
    · exact tokenPair_ne_of_notMem had hbd hab had h
    · exact tokenPair_ne_of_notMem hbc hac hab.symm hbc h
    · exact tokenPair_ne_of_notMem_right hbc hbd hbc.symm hcd h
  have hset : G.twoTokenGraph.commonNeighbors (tokenPair hab) (tokenPair hcd) =
      {P | ((G.Adj a c ∧ G.Adj b d) ∧ P ∈ S₁) ∨ ((G.Adj a d ∧ G.Adj b c) ∧ P ∈ S₂)} := by
    ext P; simp [mem_commonNeighbors_twoTokenGraph_tokenPair_disjoint G hab hcd hac had hbc hbd,
      S₁, S₂, and_assoc]
  rw [hset]
  by_cases h1 : G.Adj a c ∧ G.Adj b d <;> by_cases h2 : G.Adj a d ∧ G.Adj b c
  · rw [show {P | ((G.Adj a c ∧ G.Adj b d) ∧ P ∈ S₁) ∨ ((G.Adj a d ∧ G.Adj b c) ∧ P ∈ S₂)} =
        S₁ ∪ S₂ by ext P; simp [h1, h2],
      Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hS₁_card, hS₂_card]
    simp [h1, h2]
  · rw [show {P | ((G.Adj a c ∧ G.Adj b d) ∧ P ∈ S₁) ∨ ((G.Adj a d ∧ G.Adj b c) ∧ P ∈ S₂)} =
        S₁ by ext P; simp [h1, h2], hS₁_card]
    simp [h1, h2]
  · rw [show {P | ((G.Adj a c ∧ G.Adj b d) ∧ P ∈ S₁) ∨ ((G.Adj a d ∧ G.Adj b c) ∧ P ∈ S₂)} =
        S₂ by ext P; simp [h1, h2], hS₂_card]
    simp [h1, h2]
  · rw [show {P | ((G.Adj a c ∧ G.Adj b d) ∧ P ∈ S₁) ∨ ((G.Adj a d ∧ G.Adj b c) ∧ P ∈ S₂)} =
        ∅ by ext P; simp [h1, h2], Set.ncard_empty]
    simp [h1, h2]

/-- The codegree of two disjoint pairs in `G.twoTokenGraph` is always even. -/
theorem even_ncard_commonNeighbors_twoTokenGraph_disjoint (G : SimpleGraph V)
    {a b c d : V} (hab : a ≠ b) (hcd : c ≠ d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    Even (G.twoTokenGraph.commonNeighbors (tokenPair hab) (tokenPair hcd)).ncard := by
  classical
  rw [ncard_commonNeighbors_twoTokenGraph_tokenPair_disjoint G hab hcd hac had hbc hbd]
  exact even_two_mul _

/-- Disjoint pairs in `G.twoTokenGraph` have codegree `0` iff neither cross matching is present. -/
theorem ncard_commonNeighbors_twoTokenGraph_disjoint_eq_zero_iff (G : SimpleGraph V)
    {a b c d : V} (hab : a ≠ b) (hcd : c ≠ d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    (G.twoTokenGraph.commonNeighbors (tokenPair hab) (tokenPair hcd)).ncard = 0 ↔
      ¬ (G.Adj a c ∧ G.Adj b d) ∧ ¬ (G.Adj a d ∧ G.Adj b c) := by
  classical
  rw [ncard_commonNeighbors_twoTokenGraph_tokenPair_disjoint G hab hcd hac had hbc hbd]
  by_cases h1 : G.Adj a c ∧ G.Adj b d <;> by_cases h2 : G.Adj a d ∧ G.Adj b c <;> simp [h1, h2]

/-- Disjoint pairs in `G.twoTokenGraph` have codegree `2` iff exactly one cross matching holds. -/
theorem ncard_commonNeighbors_twoTokenGraph_disjoint_eq_two_iff (G : SimpleGraph V)
    {a b c d : V} (hab : a ≠ b) (hcd : c ≠ d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    (G.twoTokenGraph.commonNeighbors (tokenPair hab) (tokenPair hcd)).ncard = 2 ↔
      (G.Adj a c ∧ G.Adj b d ∧ ¬ (G.Adj a d ∧ G.Adj b c)) ∨
        (G.Adj a d ∧ G.Adj b c ∧ ¬ (G.Adj a c ∧ G.Adj b d)) := by
  classical
  rw [ncard_commonNeighbors_twoTokenGraph_tokenPair_disjoint G hab hcd hac had hbc hbd]
  by_cases h1 : G.Adj a c ∧ G.Adj b d <;> by_cases h2 : G.Adj a d ∧ G.Adj b c <;> simp [h1, h2]

/-- Disjoint pairs in `G.twoTokenGraph` have codegree `4` iff both cross matchings hold. -/
theorem ncard_commonNeighbors_twoTokenGraph_disjoint_eq_four_iff (G : SimpleGraph V)
    {a b c d : V} (hab : a ≠ b) (hcd : c ≠ d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    (G.twoTokenGraph.commonNeighbors (tokenPair hab) (tokenPair hcd)).ncard = 4 ↔
      G.Adj a c ∧ G.Adj b d ∧ G.Adj a d ∧ G.Adj b c := by
  classical
  rw [ncard_commonNeighbors_twoTokenGraph_tokenPair_disjoint G hab hcd hac had hbc hbd]
  by_cases h1 : G.Adj a c ∧ G.Adj b d <;> by_cases h2 : G.Adj a d ∧ G.Adj b c <;> simp [h1, h2]

/-- The vertex count of any two-token graph on `V` is `(Nat.card V).choose 2`. -/
theorem natCard_tokenTwo_eq_choose_two (V : Type*) :
    Nat.card {s : Finset V // s.card = 2} = (Nat.card V).choose 2 :=
  (Nat.card_congr (offDiagSym2EquivTokenTwo V).symm).trans (Sym2.natCard_subtype_not_diag V)

private lemma sym2_tokenPair_congr {x u v u' v' : V}
    (hxu : x ≠ u) (hxv : x ≠ v) (hxu' : x ≠ u') (hxv' : x ≠ v')
    (h : (u' = u ∧ v' = v) ∨ (u' = v ∧ v' = u)) :
    (s(tokenPair hxu', tokenPair hxv') : Sym2 {s : Finset V // s.card = 2}) =
      s(tokenPair hxu, tokenPair hxv) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [rfl, Sym2.eq_swap]

private lemma tokenPair_eq_pair_imp {x₁ x₂ u₁ v₁ u₂ v₂ : V}
    (hne1 : u₁ ≠ v₁) (hx₂u : x₂ ≠ u₂) (hx₂v : x₂ ≠ v₂)
    (hxu₁ : x₁ ≠ u₁) (hxv₁ : x₁ ≠ v₁) (hxu₂ : x₂ ≠ u₂) (hxv₂ : x₂ ≠ v₂)
    (hL : tokenPair hxu₁ = tokenPair hxu₂) (hR : tokenPair hxv₁ = tokenPair hxv₂) :
    x₁ = x₂ ∧ u₁ = u₂ ∧ v₁ = v₂ := by
  rw [tokenPair_eq_iff] at hL hR
  rcases hL with ⟨hx, h1⟩ | ⟨h1, h2⟩
  · rcases hR with ⟨_, h2⟩ | ⟨h3, _⟩
    exacts [⟨hx, h1, h2⟩, (hx₂v (hx.symm.trans h3)).elim]
  · rcases hR with ⟨hx, _⟩ | ⟨_, h4⟩
    exacts [(hx₂u (hx.symm.trans h1)).elim, (hne1 (h2.trans h4.symm)).elim]

/-- Edge count of the two-token graph: `|E(F₂(G))| = (|V(G)| - 2) * |E(G)|`. -/
theorem natCard_edgeSet_twoTokenGraph [Finite V] (G : SimpleGraph V) :
    Nat.card G.twoTokenGraph.edgeSet = (Nat.card V - 2) * Nat.card G.edgeSet := by
  classical
  have hfV : Fintype V := Fintype.ofFinite V
  have hfE : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  have hout_adj : ∀ e : G.edgeSet, G.Adj e.1.out.1 e.1.out.2 := fun e ↦ by
    have h : s(e.1.out.1, e.1.out.2) = e.1 := e.1.out_eq; exact (G.mem_edgeSet).mp (h.symm ▸ e.2)
  let f : (Σ e : G.edgeSet, {x : V // x ∉ e.1}) → G.twoTokenGraph.edgeSet := fun ⟨e, x⟩ ↦
    have hxu : x.1 ≠ e.1.out.1 := fun h ↦ x.2 (h ▸ Sym2.out_fst_mem e.1)
    have hxv : x.1 ≠ e.1.out.2 := fun h ↦ x.2 (h ▸ Sym2.out_snd_mem e.1)
    ⟨s(tokenPair hxu, tokenPair hxv),
      (tokenGraph_two_adj_tokenPair_left G hxu hxv).mpr (hout_adj e)⟩
  have hbij : Function.Bijective f := by
    constructor
    · rintro ⟨⟨e₁, he₁⟩, ⟨x₁, hx₁⟩⟩ ⟨⟨e₂, he₂⟩, ⟨x₂, hx₂⟩⟩ heq
      have hsym := congrArg Subtype.val heq; dsimp only [f] at hsym
      have hne1 : e₁.out.1 ≠ e₁.out.2 := (hout_adj ⟨e₁, he₁⟩).ne
      have hx₂u : x₂ ≠ e₂.out.1 := fun h ↦ hx₂ (h ▸ Sym2.out_fst_mem e₂)
      have hx₂v : x₂ ≠ e₂.out.2 := fun h ↦ hx₂ (h ▸ Sym2.out_snd_mem e₂)
      rw [Sym2.eq_iff] at hsym
      have hsame : x₁ = x₂ ∧ ((e₁.out.1 = e₂.out.1 ∧ e₁.out.2 = e₂.out.2) ∨
          (e₁.out.1 = e₂.out.2 ∧ e₁.out.2 = e₂.out.1)) := by
        rcases hsym with ⟨hL, hR⟩ | ⟨hL, hR⟩
        · obtain ⟨hx, h1, h2⟩ := tokenPair_eq_pair_imp hne1 hx₂u hx₂v _ _ _ _ hL hR
          exact ⟨hx, Or.inl ⟨h1, h2⟩⟩
        · obtain ⟨hx, h1, h2⟩ := tokenPair_eq_pair_imp hne1 hx₂v hx₂u _ _ _ _ hL hR
          exact ⟨hx, Or.inr ⟨h1, h2⟩⟩
      rcases hsame with ⟨rfl, h⟩
      have he : e₁ = e₂ := by rw [← e₁.out_eq, ← e₂.out_eq, Sym2.eq_iff]; exact h
      subst he; rfl
    · rintro ⟨E, hE⟩; induction E using Sym2.ind with | _ P Q =>
      obtain ⟨x, u, v, hxu, hxv, hadj, rfl, rfl⟩ := (twoTokenGraph_adj_iff G).mp hE
      refine ⟨⟨⟨s(u, v), hadj⟩, ⟨x, by simp [Sym2.mem_iff, hxu, hxv]⟩⟩, Subtype.ext ?_⟩
      exact sym2_tokenPair_congr hxu hxv _ _ (Sym2.eq_iff.mp (s(u, v) : Sym2 V).out_eq)
  have hfib (e : G.edgeSet) : Nat.card {x : V // x ∉ e.1} = Nat.card V - 2 := by
    obtain ⟨e_val, he⟩ := e; induction e_val using Sym2.ind with | _ u v =>
    have huv : u ≠ v := (he : G.Adj u v).ne
    have heq : {x : V // x ∉ s(u, v)} ≃ ({u, v}ᶜ : Finset V) :=
      { toFun := fun ⟨x, hx⟩ ↦ ⟨x, by simp [Sym2.mem_iff] at hx; simp [hx]⟩
        invFun := fun ⟨x, hx⟩ ↦ ⟨x, by simp at hx; simp [Sym2.mem_iff, hx]⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_compl,
      Finset.card_pair huv, Nat.card_eq_fintype_card]
  have hf_sub : ∀ e : G.edgeSet, Fintype {x : V // x ∉ e.1} := fun _ ↦ Fintype.ofFinite _
  rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp_rw [← Nat.card_eq_fintype_card, hfib, Finset.sum_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card, smul_eq_mul, mul_comm]

/-- Marked neighborhood identity: neighbors of `uv` in `G.twoTokenGraph` inside `G.tokenEdgeSet`
are `ux` and `vx` for common neighbors `x` of `u` and `v`. -/
theorem neighborSet_inter_tokenEdgeSet_tokenPair (G : SimpleGraph V) {u v : V} (huv : u ≠ v) :
    G.twoTokenGraph.neighborSet (tokenPair huv) ∩ G.tokenEdgeSet =
      {P | ∃ x ∈ G.commonNeighbors u v,
        ∃ (hux : u ≠ x) (hvx : v ≠ x), P = tokenPair hux ∨ P = tokenPair hvx} := by
  ext P; simp only [Set.mem_inter_iff, mem_neighborSet, Set.mem_ofPred_eq]; constructor
  · rintro ⟨hP_adj, hP_edge⟩
    have hmem : P ∈ G.twoTokenGraph.neighborSet (tokenPair huv) := hP_adj
    rw [neighborSet_twoTokenGraph_tokenPair G huv] at hmem
    rcases hmem with ⟨x, ⟨hvx, _⟩, hux, rfl⟩ | ⟨x, ⟨hux, _⟩, hvx, rfl⟩ <;>
      rw [tokenPair_mem_tokenEdgeSet_iff] at hP_edge
    exacts [⟨x, ⟨hP_edge, hvx⟩, hux, hvx.ne, Or.inl rfl⟩,
      ⟨x, ⟨hux, hP_edge⟩, hux.ne, hvx, Or.inr rfl⟩]
  · rintro ⟨x, ⟨hux_adj, hvx_adj⟩, hux, hvx, rfl | rfl⟩
    · exact ⟨(tokenGraph_two_adj_tokenPair_left G huv hux).mpr hvx_adj,
        (tokenPair_mem_tokenEdgeSet_iff G hux).mpr hux_adj⟩
    · rw [tokenPair_comm huv]
      exact ⟨(tokenGraph_two_adj_tokenPair_left G huv.symm hvx).mpr hux_adj,
        (tokenPair_mem_tokenEdgeSet_iff G hvx).mpr hvx_adj⟩

/-- Twinness of distinct vertices `u ≠ v` is equivalent to `N_{F₂(G)}(uv) ⊆ E(G)`. -/
theorem isTwin_iff_neighborSet_subset_tokenEdgeSet (G : SimpleGraph V) {u v : V}
    (huv : u ≠ v) :
    G.IsTwin u v ↔ G.twoTokenGraph.neighborSet (tokenPair huv) ⊆ G.tokenEdgeSet := by
  rw [isTwin_iff_neighborSet_sdiff_eq, neighborSet_twoTokenGraph_tokenPair G huv,
    Set.union_subset_iff]
  refine ⟨fun ⟨_, hne⟩ ↦ ⟨?_, ?_⟩, fun ⟨hsub1, hsub2⟩ ↦ ⟨huv, Set.ext fun z ↦ ?_⟩⟩
  · rintro P ⟨z, ⟨hvz, hzu⟩, huz, rfl⟩; rw [tokenPair_mem_tokenEdgeSet_iff]
    exact ((hne.symm.subset ⟨hvz, hzu⟩) : z ∈ G.neighborSet u \ {v}).1
  · rintro P ⟨z, ⟨huz, hzv⟩, hvz, rfl⟩; rw [tokenPair_mem_tokenEdgeSet_iff]
    exact ((hne.subset ⟨huz, hzv⟩) : z ∈ G.neighborSet v \ {u}).1
  · simp only [Set.mem_sdiff, mem_neighborSet, Set.mem_singleton_iff]
    refine ⟨fun ⟨huz, hzv⟩ ↦ ?_, fun ⟨hvz, hzu⟩ ↦ ?_⟩
    · exact ⟨(tokenPair_mem_tokenEdgeSet_iff G _).mp
        (hsub2 ⟨z, ⟨huz, hzv⟩, fun h ↦ hzv h.symm, rfl⟩), fun h ↦ G.loopless.irrefl z (h ▸ huz)⟩
    · exact ⟨(tokenPair_mem_tokenEdgeSet_iff G _).mp
        (hsub1 ⟨z, ⟨hvz, hzu⟩, fun h ↦ hzu h.symm, rfl⟩), fun h ↦ G.loopless.irrefl z (h ▸ hvz)⟩

/-- General twin characterization for arbitrary `u, v : V`. -/
theorem isTwin_iff_ne_and_neighborSet_subset_tokenEdgeSet (G : SimpleGraph V) (u v : V) :
    G.IsTwin u v ↔
      u ≠ v ∧ ∀ (huv : u ≠ v), G.twoTokenGraph.neighborSet (tokenPair huv) ⊆ G.tokenEdgeSet :=
  ⟨fun h ↦ ⟨h.ne, fun huv ↦ (isTwin_iff_neighborSet_subset_tokenEdgeSet G huv).mp h⟩,
   fun ⟨huv, hsub⟩ ↦ (isTwin_iff_neighborSet_subset_tokenEdgeSet G huv).mpr (hsub huv)⟩

end TwoTokenIdentities

/-! ### 3. Connectivity and Distance to the Edge Star -/

section Connectivity

variable {V : Type*}

/-- Every vertex `t` in a nontrivial connected graph has a nonempty edge star `G.tokenEdgeStar t`.
-/
theorem Connected.nonempty_tokenEdgeStar {G : SimpleGraph V} (hG : G.Connected) [Nontrivial V]
    (t : V) : (G.tokenEdgeStar t).Nonempty := by
  obtain ⟨z, hz⟩ := exists_ne t
  let p : G.Walk t z := (hG t z).some
  cases p with
  | nil => exact (hz rfl).elim
  | cons hts _ => exact ⟨tokenPair hts.ne, _, hts, rfl⟩

/-- For distinct `x ≠ y` in a connected graph `G`, `1 ≤ G.dist x t + G.dist y t`. -/
theorem Connected.one_le_dist_add_dist {G : SimpleGraph V} (hG : G.Connected) {x y : V}
    (hxy : x ≠ y) (t : V) : 1 ≤ G.dist x t + G.dist y t := by
  by_cases hxt : x = t
  · subst hxt; have := hG.pos_dist_of_ne hxy.symm; omega
  · have := hG.pos_dist_of_ne hxt; omega

private lemma sum_dist_tokenPair {G : SimpleGraph V} {x y : V} (hxy : x ≠ y) (t : V) :
    (∑ v ∈ (tokenPair hxy).1, G.dist v t) = G.dist x t + G.dist y t := by
  classical
  rw [val_tokenPair hxy, Finset.sum_pair hxy]

private lemma sum_dist_le_add_length {G : SimpleGraph V} (hG : G.Connected) (t : V)
    {P Q : {s : Finset V // s.card = 2}} (p : G.twoTokenGraph.Walk P Q) :
    (∑ v ∈ P.1, G.dist v t) ≤ (∑ v ∈ Q.1, G.dist v t) + p.length := by
  induction p with
  | nil => omega
  | @cons A B C hadj _ ih =>
    obtain ⟨z, u, v, hzu, hzv, huv, rfl, rfl⟩ := (twoTokenGraph_adj_iff G).mp hadj
    have htri := hG.dist_triangle (u := u) (v := v) (w := t)
    rw [dist_eq_one_iff_adj.mpr huv] at htri
    have hA := sum_dist_tokenPair (G := G) hzu t; have hB := sum_dist_tokenPair (G := G) hzv t
    simp only [Walk.length_cons]; omega

private def liftWalkLeft {G : SimpleGraph V} (t : V) :
    ∀ {u v : V} (r : G.Walk u v), (∀ z ∈ r.support, z ≠ t) →
      ∀ (htu : t ≠ u) (htv : t ≠ v), G.twoTokenGraph.Walk (tokenPair htu) (tokenPair htv)
  | _, _, .nil, _, _, _ => .nil
  | _, _, .cons (v := w) huv r, hr, htu, htv =>
    have htw : t ≠ w := (hr w (by simp)).symm
    .cons ((tokenGraph_two_adj_tokenPair_left G htu htw).mpr huv)
      (liftWalkLeft t r (fun z hz ↦ hr z (by simp [hz])) htw htv)

private lemma length_liftWalkLeft {G : SimpleGraph V} (t : V) :
    ∀ {u v : V} (r : G.Walk u v) (hr : ∀ z ∈ r.support, z ≠ t)
      (htu : t ≠ u) (htv : t ≠ v), (liftWalkLeft t r hr htu htv).length = r.length
  | _, _, .nil, _, _, _ => rfl
  | _, _, .cons _ r, hr, htu, htv => by simp [liftWalkLeft, length_liftWalkLeft t r]

private lemma exists_walk_tokenPair_to_tokenEdgeStar_of_eq {G : SimpleGraph V} (hG : G.Connected)
    {t y : V} (hty : t ≠ y) :
    ∃ w ∈ G.tokenEdgeStar t,
      ∃ p : G.twoTokenGraph.Walk (tokenPair hty) w, p.length = G.dist y t - 1 := by
  obtain ⟨q, hqp, hql⟩ := hG.exists_path_of_dist y t
  have hrev_p : q.reverse.IsPath := hqp.reverse
  have hrev_l : q.reverse.length = G.dist y t := by simp [hql]
  cases hqr : q.reverse with
  | nil => exact (hty rfl).elim
  | @cons _ s _ hts r =>
    have hnd : (t :: r.support).Nodup := by
      have hs := hrev_p.support_nodup; rw [hqr] at hs; simpa using hs
    have ht_not : ∀ z ∈ r.reverse.support, z ≠ t := by
      rintro z hz rfl; exact (List.nodup_cons.mp hnd).1 (by simpa using hz)
    have hrlen : r.reverse.length = G.dist y t - 1 := by
      have hl : (Walk.cons hts r).length = G.dist y t := hqr ▸ hrev_l
      rw [Walk.length_cons] at hl; rw [Walk.length_reverse]; omega
    exact ⟨tokenPair hts.ne, ⟨_, hts, rfl⟩, liftWalkLeft t r.reverse ht_not hty hts.ne,
      (length_liftWalkLeft t r.reverse ht_not hty hts.ne).trans hrlen⟩

private lemma exists_walk_tokenPair_to_tokenEdgeStar {G : SimpleGraph V} (hG : G.Connected)
    (t : V) {x y : V} (hxy : x ≠ y) :
    ∃ w ∈ G.tokenEdgeStar t,
      ∃ p : G.twoTokenGraph.Walk (tokenPair hxy) w, p.length = G.dist x t + G.dist y t - 1 := by
  suffices h : ∀ (a b : V) (hab : a ≠ b), G.dist a t ≤ G.dist b t →
      ∃ w ∈ G.tokenEdgeStar t,
        ∃ p : G.twoTokenGraph.Walk (tokenPair hab) w, p.length = G.dist a t + G.dist b t - 1 by
    by_cases hle : G.dist x t ≤ G.dist y t
    · exact h x y hxy hle
    · rw [tokenPair_comm hxy, add_comm (G.dist x t)]
      exact h y x hxy.symm (le_of_not_ge hle)
  intro a b hab hle
  by_cases hat : a = t
  · subst hat; obtain ⟨w, hw, p, hp⟩ := exists_walk_tokenPair_to_tokenEdgeStar_of_eq hG hab
    exact ⟨w, hw, p, by simpa using hp⟩
  · have hpos_b : 0 < G.dist b t := lt_of_lt_of_le (hG.pos_dist_of_ne hat) hle
    have hbt : b ≠ t := fun h ↦ by simp [h] at hpos_b
    classical
    obtain ⟨q, _, hql⟩ := hG.exists_path_of_dist a t
    have hby_not : b ∉ q.support := fun hy ↦ by
      have hsum : (q.takeUntil b hy).length + (q.dropUntil b hy).length = q.length := by
        rw [← Walk.length_append, q.take_spec hy]
      have htake_pos : 0 < (q.takeUntil b hy).length :=
        Nat.pos_of_ne_zero fun h0 ↦ hab (Walk.eq_of_length_eq_zero h0)
      have hdrop_le : G.dist b t ≤ (q.dropUntil b hy).length := dist_le _
      omega
    let w₁ := liftWalkLeft b q (fun z hz hzb ↦ hby_not (hzb ▸ hz)) hab.symm hbt
    obtain ⟨w, hw, w₂, hw₂_len⟩ := exists_walk_tokenPair_to_tokenEdgeStar_of_eq hG hbt.symm
    let p := (w₁.copy (tokenPair_comm hab.symm) (tokenPair_comm hbt)).append w₂
    refine ⟨w, hw, p, ?_⟩
    rw [Walk.length_append, Walk.length_copy, length_liftWalkLeft, hql, hw₂_len]; omega

/-- Extended distance from `tokenPair hxy` to `G.tokenEdgeStar t` in `G.twoTokenGraph`. -/
theorem Connected.iInf_edist_tokenPair_tokenEdgeStar {G : SimpleGraph V} (hG : G.Connected)
    {x y : V} (hxy : x ≠ y) (t : V) :
    (⨅ w ∈ G.tokenEdgeStar t, G.twoTokenGraph.edist (tokenPair hxy) w) =
      ((G.dist x t + G.dist y t - 1 : ℕ) : ℕ∞) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨w, hw, p, hp⟩ := exists_walk_tokenPair_to_tokenEdgeStar hG t hxy
    exact iInf_le_of_le w (iInf_le_of_le hw ((edist_le p).trans_eq (by simp [hp])))
  · refine le_iInf fun w ↦ le_iInf fun hw ↦ le_iInf fun p ↦ ?_
    obtain ⟨s, hts, rfl⟩ := hw; have hle := sum_dist_le_add_length hG t p
    rw [sum_dist_tokenPair hxy, sum_dist_tokenPair hts.ne, dist_self,
      dist_comm (u := s) (v := t), dist_eq_one_iff_adj.mpr hts, zero_add] at hle
    exact Nat.cast_le.mpr (by omega)

/-- The two-token graph `G.twoTokenGraph` of a connected graph on at least two vertices is
connected. -/
theorem Connected.twoTokenGraph {G : SimpleGraph V} (hG : G.Connected) [Nontrivial V] :
    G.twoTokenGraph.Connected := by
  obtain ⟨t⟩ := hG.nonempty; obtain ⟨w₀, hw₀⟩ := hG.nonempty_tokenEdgeStar t
  have hstar : ∀ w ∈ G.tokenEdgeStar t, G.twoTokenGraph.Reachable w₀ w := by
    obtain ⟨s₀, hts₀, rfl⟩ := hw₀; rintro w ⟨s, hts, rfl⟩
    by_cases hss : s₀ = s
    · subst hss; exact Reachable.rfl
    · have h1 : G.twoTokenGraph.Adj (tokenPair hts₀.ne) (tokenPair hss) := by
        rw [tokenPair_comm hts₀.ne]
        exact (tokenGraph_two_adj_tokenPair_left G hts₀.ne.symm hss).mpr hts
      have h2 : G.twoTokenGraph.Adj (tokenPair hss) (tokenPair hts.ne) := by
        rw [tokenPair_comm hss, tokenPair_comm hts.ne]
        exact (tokenGraph_two_adj_tokenPair_left G (Ne.symm hss) hts.ne.symm).mpr hts₀.symm
      exact h1.reachable.trans h2.reachable
  have hreach_w₀ : ∀ P : {s : Finset V // s.card = 2}, G.twoTokenGraph.Reachable w₀ P := by
    intro P; obtain ⟨x, y, hxy, rfl⟩ := exists_tokenPair_eq P
    obtain ⟨w, hw, p, -⟩ := exists_walk_tokenPair_to_tokenEdgeStar hG t hxy
    exact (hstar w hw).trans p.reachable.symm
  exact { preconnected := fun P Q ↦ (hreach_w₀ P).symm.trans (hreach_w₀ Q), nonempty := ⟨w₀⟩ }

/-- Shortest-path distance in `ℕ` from `tokenPair hxy` to `G.tokenEdgeStar t`. -/
theorem Connected.sInf_dist_tokenPair_tokenEdgeStar {G : SimpleGraph V} (hG : G.Connected)
    {x y : V} (hxy : x ≠ y) (t : V) :
    sInf (G.twoTokenGraph.dist (tokenPair hxy) '' G.tokenEdgeStar t) =
      G.dist x t + G.dist y t - 1 := by
  have : Nontrivial V := ⟨x, y, hxy⟩; have hconn := hG.twoTokenGraph
  obtain ⟨w₀, hw₀, p₀, hp₀⟩ := exists_walk_tokenPair_to_tokenEdgeStar hG t hxy
  refine le_antisymm
    ((csInf_le (OrderBot.bddBelow _) (Set.mem_image_of_mem _ hw₀)).trans
      ((dist_le p₀).trans_eq hp₀))
    (le_csInf ⟨_, Set.mem_image_of_mem _ hw₀⟩ ?_)
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨q, hql⟩ := hconn.exists_walk_length_eq_dist (tokenPair hxy) w
  obtain ⟨s, hts, rfl⟩ := hw; have hle := sum_dist_le_add_length hG t q
  rw [sum_dist_tokenPair hxy, sum_dist_tokenPair hts.ne, dist_self,
    dist_comm (u := s) (v := t), dist_eq_one_iff_adj.mpr hts, zero_add, hql] at hle; omega

private lemma tokenPair_multiset_val {x y : V} (hxy : x ≠ y) :
    (tokenPair hxy).1.val = Multiset.ofList [x, y] := by
  simp [tokenPair_def, Sym2.toMultiset]

/-- On any vertex type with at least three distinct vertices, `G.twoTokenGraph` is connected iff
`G` is connected. -/
theorem twoTokenGraph_connected_iff_of_exists_ne (G : SimpleGraph V)
    (h3 : ∃ a b c : V, a ≠ b ∧ b ≠ c ∧ a ≠ c) :
    G.twoTokenGraph.Connected ↔ G.Connected := by
  obtain ⟨a, b, c, hab, hbc, hac⟩ := h3; have : Nontrivial V := ⟨a, b, hab⟩
  refine ⟨fun hconn ↦ ⟨fun u v ↦ ?_⟩, fun hG ↦ hG.twoTokenGraph⟩
  by_cases huv : u = v
  · subst huv; exact Reachable.rfl
  · have hw : ∃ w : V, w ≠ u ∧ w ≠ v := by
      by_cases hau : a = u ∨ a = v
      · by_cases hbu : b = u ∨ b = v
        · exact ⟨c, by rintro rfl; grind, by rintro rfl; grind⟩
        · push Not at hbu; exact ⟨b, hbu⟩
      · push Not at hau; exact ⟨a, hau⟩
    obtain ⟨w, hwu, hwv⟩ := hw; obtain ⟨p⟩ := hconn (tokenPair hwu.symm) (tokenPair hwv.symm)
    have hinv : ∀ {P Q : {s : Finset V // s.card = 2}}, G.twoTokenGraph.Walk P Q →
        P.1.val.map G.connectedComponentMk = Q.1.val.map G.connectedComponentMk := by
      intro P Q q; induction q with
      | nil => rfl
      | @cons _ _ _ hadj _ ih =>
        obtain ⟨z, x, y, hzx, hzy, hxy, rfl, rfl⟩ := (twoTokenGraph_adj_iff G).mp hadj
        have hmap : (tokenPair hzx).1.val.map G.connectedComponentMk =
            (tokenPair hzy).1.val.map G.connectedComponentMk := by
          rw [tokenPair_multiset_val hzx, tokenPair_multiset_val hzy]
          simp [ConnectedComponent.connectedComponentMk_eq_of_adj hxy]
        exact hmap.trans ih
    have hm := hinv p
    rw [tokenPair_multiset_val hwu.symm, tokenPair_multiset_val hwv.symm] at hm
    simp only [Multiset.coe_eq_coe, Multiset.map_coe, List.map_cons, List.map_nil] at hm
    have hm' : G.connectedComponentMk w ::ₘ {G.connectedComponentMk u} =
        G.connectedComponentMk w ::ₘ {G.connectedComponentMk v} := by
      change G.connectedComponentMk w ::ₘ G.connectedComponentMk u ::ₘ 0 =
        G.connectedComponentMk w ::ₘ G.connectedComponentMk v ::ₘ 0
      rw [Multiset.cons_swap, Multiset.cons_swap (G.connectedComponentMk w)]
      exact Quotient.sound hm
    exact ConnectedComponent.eq.mp (Multiset.singleton_inj.mp ((Multiset.cons_inj_right _).mp hm'))

/-- For any finite graph of order at least `3`, `G.twoTokenGraph` is connected iff `G` is
connected. -/
theorem twoTokenGraph_connected_iff (G : SimpleGraph V) (hcard : 3 ≤ Nat.card V) :
    G.twoTokenGraph.Connected ↔ G.Connected :=
  twoTokenGraph_connected_iff_of_exists_ne G (exists_three_ne_of_three_le_natCard hcard)

end Connectivity

/-! ### 4. Four-Cycle Codegree-Two Dichotomy -/

section FourCycleDichotomy

variable {V : Type*}

private lemma fourCycle_shared_contra {G : SimpleGraph V} {r x y : V}
    (hrx : r ≠ x) (hry : r ≠ y) (hxy : x ≠ y) {A B : {s : Finset V // s.card = 2}}
    (hA : A ∈ G.twoTokenGraph.commonNeighbors (tokenPair hrx) (tokenPair hry))
    (hB : B ∈ G.twoTokenGraph.commonNeighbors (tokenPair hrx) (tokenPair hry))
    (hAB : A ≠ B) (hnc : (G.twoTokenGraph.commonNeighbors A B).ncard = 2)
    (hAeq : A = tokenPair hxy) : False := by
  rw [mem_commonNeighbors_twoTokenGraph_tokenPair_shared G hrx hry hxy] at hA hB
  have hr_c : r ∈ G.commonNeighbors x y := by
    rcases hA with ⟨w, hrw, _, hw⟩ | ⟨hr_c, _⟩
    · exfalso; rw [hAeq, tokenPair_eq_iff hxy hrw] at hw
      rcases hw with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> contradiction
    · exact hr_c
  rcases hB with ⟨z, hrz, ⟨hxz, hyz⟩, rfl⟩ | ⟨_, rfl⟩
  · have h4 : (G.twoTokenGraph.commonNeighbors (tokenPair hxy) (tokenPair hrz)).ncard = 4 :=
      (ncard_commonNeighbors_twoTokenGraph_disjoint_eq_four_iff G hxy hrz
        hrx.symm hxz.ne hry.symm hyz.ne).mpr ⟨hr_c.1, hyz, hxz, hr_c.2⟩
    rw [← hAeq, hnc] at h4; omega
  · exact hAB hAeq

private lemma fourCycle_disjoint_branch {G : SimpleGraph V}
    {P₁ P₃ : {s : Finset V // s.card = 2}} {a b c d : V}
    (hab : a ≠ b) (hcd : c ≠ d) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (h₁₃ : P₁ ≠ P₃) (hac_adj : G.Adj a c) (hbd_adj : G.Adj b d)
    (h1 : P₁ = tokenPair had ∨ P₁ = tokenPair hbc)
    (h3 : P₃ = tokenPair had ∨ P₃ = tokenPair hbc) :
    ∃ (x y r s : V) (hxr : x ≠ r) (hxs : x ≠ s) (hyr : y ≠ r) (hys : y ≠ s),
      x ≠ y ∧ r ≠ s ∧ G.Adj x y ∧ G.Adj r s ∧
        tokenPair hab = tokenPair hxr ∧ P₁ = tokenPair hxs ∧
        tokenPair hcd = tokenPair hys ∧ P₃ = tokenPair hyr := by
  rcases h1 with rfl | rfl <;> rcases h3 with h3eq | h3eq
  · exact (h₁₃ h3eq.symm).elim
  · exact ⟨a, c, b, d, hab, had, hbc.symm, hcd, hac, hbd, hac_adj, hbd_adj,
      rfl, rfl, rfl, by rw [h3eq, tokenPair_comm hbc]⟩
  · exact ⟨b, d, a, c, hab.symm, hbc, had.symm, hcd.symm, hbd, hac, hbd_adj, hac_adj,
      tokenPair_comm hab, rfl, tokenPair_comm hcd, by rw [h3eq, tokenPair_comm had]⟩
  · exact (h₁₃ h3eq.symm).elim

/-- If both opposite pairs of a `4`-cycle `(P₀, P₁, P₂, P₃)` in `G.twoTokenGraph` have codegree
two, then either all four configurations share a common vertex of `G`, or the cycle has the form
`(xr, xs, ys, yr)` for distinct `x, y, r, s` with `G.Adj x y` and `G.Adj r s`. -/
theorem twoTokenGraph_fourCycle_dichotomy (G : SimpleGraph V)
    {P₀ P₁ P₂ P₃ : {s : Finset V // s.card = 2}}
    (h₀₂ : P₀ ≠ P₂) (h₁₃ : P₁ ≠ P₃)
    (h₀₁ : G.twoTokenGraph.Adj P₀ P₁) (h₁₂ : G.twoTokenGraph.Adj P₁ P₂)
    (h₂₃ : G.twoTokenGraph.Adj P₂ P₃) (h₃₀ : G.twoTokenGraph.Adj P₃ P₀)
    (hc₀₂ : (G.twoTokenGraph.commonNeighbors P₀ P₂).ncard = 2)
    (hc₁₃ : (G.twoTokenGraph.commonNeighbors P₁ P₃).ncard = 2) :
    (∃ r : V, r ∈ P₀.1 ∧ r ∈ P₁.1 ∧ r ∈ P₂.1 ∧ r ∈ P₃.1) ∨
      (∃ (x y r s : V) (hxr : x ≠ r) (hxs : x ≠ s) (hyr : y ≠ r) (hys : y ≠ s),
        x ≠ y ∧ r ≠ s ∧ G.Adj x y ∧ G.Adj r s ∧
          P₀ = tokenPair hxr ∧ P₁ = tokenPair hxs ∧
          P₂ = tokenPair hys ∧ P₃ = tokenPair hyr) := by
  classical
  have hmem₁ : P₁ ∈ G.twoTokenGraph.commonNeighbors P₀ P₂ := ⟨h₀₁, h₁₂.symm⟩
  have hmem₃ : P₃ ∈ G.twoTokenGraph.commonNeighbors P₀ P₂ := ⟨h₃₀.symm, h₂₃⟩
  have hcard_inter_le : (P₀.1 ∩ P₂.1).card ≤ 2 :=
    (Finset.card_le_card Finset.inter_subset_left).trans_eq P₀.2
  have hcard_inter_ne_two : (P₀.1 ∩ P₂.1).card ≠ 2 := fun h2 ↦
    h₀₂ (Subtype.ext ((Finset.eq_of_subset_of_card_le
      (Finset.inter_subset_left (s₁ := P₀.1) (s₂ := P₂.1)) (by rw [h2, P₀.2])).symm.trans
      (Finset.eq_of_subset_of_card_le
        (Finset.inter_subset_right (s₁ := P₀.1) (s₂ := P₂.1)) (by rw [h2, P₂.2]))))
  rcases Nat.eq_zero_or_pos (P₀.1 ∩ P₂.1).card with hzero | hpos
  · obtain ⟨a, b, hab, rfl⟩ := exists_tokenPair_eq P₀
    obtain ⟨c, d, hcd, rfl⟩ := exists_tokenPair_eq P₂
    have hdisj : Disjoint (tokenPair hab).1 (tokenPair hcd).1 :=
      Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hzero)
    have hne_of : ∀ {u v : V}, u ∈ (tokenPair hab).1 → v ∈ (tokenPair hcd).1 → u ≠ v :=
      fun hu hv heq ↦ Finset.disjoint_left.mp hdisj hu (heq ▸ hv)
    have hac := hne_of ((mem_tokenPair_iff hab).mpr (Or.inl rfl))
      ((mem_tokenPair_iff hcd).mpr (Or.inl rfl))
    have had := hne_of ((mem_tokenPair_iff hab).mpr (Or.inl rfl))
      ((mem_tokenPair_iff hcd).mpr (Or.inr rfl))
    have hbc := hne_of ((mem_tokenPair_iff hab).mpr (Or.inr rfl))
      ((mem_tokenPair_iff hcd).mpr (Or.inl rfl))
    have hbd := hne_of ((mem_tokenPair_iff hab).mpr (Or.inr rfl))
      ((mem_tokenPair_iff hcd).mpr (Or.inr rfl))
    rw [ncard_commonNeighbors_twoTokenGraph_disjoint_eq_two_iff G hab hcd hac had hbc hbd] at hc₀₂
    rw [mem_commonNeighbors_twoTokenGraph_tokenPair_disjoint G hab hcd hac had hbc hbd]
      at hmem₁ hmem₃
    rcases hc₀₂ with ⟨hac_adj, hbd_adj, hn⟩ | ⟨had_adj, hbc_adj, hn⟩
    · exact Or.inr (fourCycle_disjoint_branch hab hcd hac had hbc hbd h₁₃ hac_adj hbd_adj
        (hmem₁.elim (fun h ↦ h.2.2) (fun h ↦ (hn ⟨h.1, h.2.1⟩).elim))
        (hmem₃.elim (fun h ↦ h.2.2) (fun h ↦ (hn ⟨h.1, h.2.1⟩).elim)))
    · rw [tokenPair_comm hcd]
      exact Or.inr (fourCycle_disjoint_branch hab hcd.symm had hac hbd hbc h₁₃ had_adj hbc_adj
        (hmem₁.elim (fun h ↦ (hn ⟨h.1, h.2.1⟩).elim) (fun h ↦ h.2.2))
        (hmem₃.elim (fun h ↦ (hn ⟨h.1, h.2.1⟩).elim) (fun h ↦ h.2.2)))
  · obtain ⟨r, hr⟩ := Finset.card_eq_one.mp (by omega : (P₀.1 ∩ P₂.1).card = 1)
    have hr0 : r ∈ P₀.1 := (Finset.mem_inter.mp (hr ▸ Finset.mem_singleton_self r)).1
    have hr2 : r ∈ P₂.1 := (Finset.mem_inter.mp (hr ▸ Finset.mem_singleton_self r)).2
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hr0, P₀.2])
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hr2, P₂.2])
    have hrx : r ≠ x := (Finset.mem_erase.mp (hx ▸ Finset.mem_singleton_self x)).1.symm
    have hry : r ≠ y := (Finset.mem_erase.mp (hy ▸ Finset.mem_singleton_self y)).1.symm
    obtain rfl : P₀ = tokenPair hrx :=
      Subtype.ext (by rw [val_tokenPair hrx, ← Finset.insert_erase hr0, hx])
    obtain rfl : P₂ = tokenPair hry :=
      Subtype.ext (by rw [val_tokenPair hry, ← Finset.insert_erase hr2, hy])
    have hxy : x ≠ y := fun h ↦ h₀₂ (by subst h; rfl)
    by_cases h13r : r ∈ P₁.1 ∧ r ∈ P₃.1
    · exact Or.inl ⟨r, (mem_tokenPair_iff hrx).mpr (Or.inl rfl), h13r.1,
        (mem_tokenPair_iff hry).mpr (Or.inl rfl), h13r.2⟩
    · exfalso
      rw [mem_commonNeighbors_twoTokenGraph_tokenPair_shared G hrx hry hxy] at hmem₁ hmem₃
      rcases hmem₁ with ⟨z₁, hrz₁, _, rfl⟩ | ⟨_, hP₁⟩
      · rcases hmem₃ with ⟨z₃, hrz₃, _, rfl⟩ | ⟨_, hP₃⟩
        · exact h13r ⟨(mem_tokenPair_iff hrz₁).mpr (Or.inl rfl),
            (mem_tokenPair_iff hrz₃).mpr (Or.inl rfl)⟩
        · exact fourCycle_shared_contra hrx hry hxy ⟨h₃₀.symm, h₂₃⟩ ⟨h₀₁, h₁₂.symm⟩ h₁₃.symm
            (by rw [commonNeighbors_symm]; exact hc₁₃) hP₃
      · exact fourCycle_shared_contra hrx hry hxy ⟨h₀₁, h₁₂.symm⟩ ⟨h₃₀.symm, h₂₃⟩ h₁₃ hc₁₃ hP₁

end FourCycleDichotomy

/-! ### 5. Concrete Benchmark Witnesses -/

section Witnesses

/-- Concrete witness: `K₃`'s two-token graph is isomorphic to `K₃` itself. -/
theorem nonempty_iso_twoTokenGraph_top_fin_three :
    Nonempty ((⊤ : SimpleGraph (Fin 3)).twoTokenGraph ≃g (⊤ : SimpleGraph (Fin 3))) := by
  rw [twoTokenGraph, kTokenGraph_eq_tokenGraph]
  exact ⟨((⊤ : SimpleGraph (Fin 3)).tokenGraphComplIso (k := 2) (by decide)).trans
    (⊤ : SimpleGraph (Fin 3)).tokenGraphOneIso⟩

/-- Concrete witness: the two-token graph of the path graph `P₄` has exactly `6` edges. -/
theorem natCard_edgeSet_twoTokenGraph_pathGraph_four :
    Nat.card (pathGraph 4).twoTokenGraph.edgeSet = 6 := by
  rw [natCard_edgeSet_twoTokenGraph, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hedge : Nat.card (pathGraph 4).edgeSet = 3 := by
    have hsum : 2 * #(pathGraph 4).edgeFinset = ∑ v : Fin 4, (pathGraph 4).degree v :=
      (pathGraph 4).sum_degrees_eq_twice_card_edges.symm
    have hdeg : ∑ v : Fin 4, (pathGraph 4).degree v = 6 := by decide
    rw [hdeg] at hsum; rw [Nat.card_eq_fintype_card, card_edgeSet]; omega
  rw [hedge]

end Witnesses

end SimpleGraph
