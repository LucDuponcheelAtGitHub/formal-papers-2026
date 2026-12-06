module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Lauerbach, Konstanty
   Junosza-Szaniawski, Marie Diana Sieper, Alexander Wolff, "The Parameterized Complexity of
   Coloring Mixed Graphs", arXiv:2604.15274, https://arxiv.org/abs/2604.15274. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Parameterized.WHierarchy.Clique
public import Papers.arxiv_2604_15274.ComplexityDefs

import CslibFrontier.Computability.Complexity.NatCodec
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# `W[1]`-Hardness of List Coloring Parameterized by Vertex Cover (`arXiv:2604.15274`)

This module formalizes **Multicolored Clique** and **Lemma 17** (`\label{thm:list-coloring-w1-vc}`,
`paper.tex:779–782`, Appendix `paper.tex:1328–1364`) under standard Lean axioms.

## Main definitions

* `Papers.«arxiv-2604.15274».MulticoloredCliqueInstance`,
  `Papers.«arxiv-2604.15274».MulticoloredClique`: **Multicolored Clique** (`paper.tex:1331–1334`).
* `Papers.«arxiv-2604.15274».cliqueToMulticoloredClique`: polynomial-time fpt-reduction from
  `Clique` to `MulticoloredClique`.
* `Papers.«arxiv-2604.15274».multicoloredCliqueToListColoring`: Fellows et al. reduction from
  `MulticoloredClique` to `ListColoring` with `vc ≤ ℓ` (`paper.tex:1336–1364`).

## Main results

* `Papers.«arxiv-2604.15274».MulticoloredClique_wHard`: `MulticoloredClique` parameterized by
  `numColors` is `W[1]`-hard.
* `Papers.«arxiv-2604.15274».thm_list_coloring_w1_vc`: **Lemma 17**
  (`\label{thm:list-coloring-w1-vc}`, `paper.tex:779–782, 1328–1364`) — `ListColoring`
  parameterized by vertex cover number is `W[1]`-hard.
-/

public section

namespace Papers.arxiv_2604_15274

open Cslib.Complexity PaperLib Turing.MultiTapeTM ComputableInPolyTime

/-! ### 1. Multicolored Clique and `W[1]`-Hardness from `Clique` -/

/-- An instance `(G, c, ℓ)` of **Multicolored Clique** (`paper.tex:1331–1334`). -/
@[ext]
structure MulticoloredCliqueInstance where
  /-- Underlying simple graph `G`. -/
  graph : Graph
  /-- Association list `(v, c(v))` assigning vertices to color classes `0, ..., numColors - 1`. -/
  coloring : List (ℕ × ℕ)
  /-- Target number of color classes `ℓ`. -/
  numColors : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Canonical binary encoding of `MulticoloredCliqueInstance`. -/
enc_structure encMulticoloredCliqueInstance : MulticoloredCliqueInstance where
  graph : encGraph,
  coloring : (encList (encPair encNat encNat)),
  numColors : encNat

attribute [scoped fun_prop] encMulticoloredCliqueInstance_graph_polyTime
  encMulticoloredCliqueInstance_coloring_polyTime
  encMulticoloredCliqueInstance_numColors_polyTime
  encMulticoloredCliqueInstance_mk_polyTime

/-- Color class assigned to vertex `v` by `x.coloring`, or `none` if uncolored. -/
def MulticoloredCliqueInstance.colorOf (x : MulticoloredCliqueInstance) (v : ℕ) : Option ℕ :=
  (x.coloring.find? fun p ↦ p.1 == v).map Prod.snd

/-- **Multicolored Clique** (`paper.tex:1331–1334`): existence of a clique containing one vertex
from each color class `0, ..., x.numColors - 1`. -/
def MulticoloredClique : Set MulticoloredCliqueInstance :=
  {x | ∃ f : Fin x.numColors → ℕ,
    (∀ i, f i ∈ x.graph.vertices) ∧
    (∀ i, x.colorOf (f i) = some i.1) ∧
    (∀ i j, i ≠ j → x.graph.toSimpleGraph.Adj (f i) (f j))}

private def capBinaryToUnary (cap val : ℕ) : ℕ :=
  Cslib.BitString.boundedBinaryValue cap (encNat val).reverse

private theorem capBinaryToUnary_eq (cap val : ℕ) :
    capBinaryToUnary cap val = min cap val := by
  simp [capBinaryToUnary, Cslib.BitString.boundedBinaryValue_eq,
    Cslib.BitString.binaryValue_reverse_bits, encNat_apply]

private theorem computableInPolyTime_capBinaryToUnary {γ : Type} {enc : γ ↪ List Bool}
    {cap val : γ → ℕ}
    (hcap : ComputableInPolyTime cap enc encUnary)
    (hval : ComputableInPolyTime val enc encNat) :
    ComputableInPolyTime (fun x ↦ capBinaryToUnary (cap x) (val x)) enc encUnary := by
  have hbits : ComputableInPolyTime (fun x ↦ (encNat (val x)).reverse) enc encBits :=
    ComputableInPolyTime.bitsReverse.comp
      ((ComputableInPolyTime.of_eq (f := encNat) (encOut := encBits) fun _ ↦ rfl).comp hval)
  exact ComputableInPolyTime.bitsBoundedBinaryValueWithInput hcap hbits

private def cliqueLayerCodec : NatCodec (ℕ × ℕ) :=
  NatCodec.nat.pair NatCodec.nat

private theorem find?_append_left_of_forall_ne {α β : Type*} [DecidableEq α]
    (l₁ l₂ : List (α × β)) (k : α) (h : ∀ p ∈ l₁, p.1 ≠ k) :
    (l₁ ++ l₂).find? (fun p ↦ p.1 == k) = l₂.find? (fun p ↦ p.1 == k) := by
  induction l₁ with
  | nil => rfl
  | cons hd tl ih =>
    have hne : hd.1 ≠ k := h hd (List.mem_cons_self ..)
    simp [beq_eq_false_iff_ne.mpr hne, ih fun p hp ↦ h p (List.mem_cons_of_mem _ hp)]

private theorem find?_append_left_some {α β : Type*} [DecidableEq α]
    (l₁ l₂ : List (α × β)) (k : α) (b : β) (h : l₁.find? (fun p ↦ p.1 == k) = some (k, b)) :
    (l₁ ++ l₂).find? (fun p ↦ p.1 == k) = some (k, b) := by
  rw [List.find?_append, h]; rfl

private theorem find?_of_nodup_fst {α β : Type*} [DecidableEq α] {l : List (α × β)}
    (hnd : (l.map Prod.fst).Nodup) {a : α} {b : β} (hmem : (a, b) ∈ l) :
    l.find? (fun p ↦ p.1 == a) = some (a, b) := by
  induction l with
  | nil => cases hmem
  | cons hd tl ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hmem with rfl | htl
    · simp
    · have hne : hd.1 ≠ a := fun heq ↦ hnd.1 (heq ▸ List.mem_map_of_mem htl)
      simp [beq_eq_false_iff_ne.mpr hne, ih hnd.2 htl]

/-- Polynomial-time reduction from `Clique` to `MulticoloredClique`: duplicate the vertex set into
`m` color-class layers `i ∈ {0, ..., m - 1}` and join `(i, u)` to `(j, v)` whenever `i ≠ j` and
`{u, v} ∈ E(G)` (mapping `m > |V|` to a fixed 1-color no-instance). -/
def cliqueToMulticoloredClique (x : CliqueInstance) : MulticoloredCliqueInstance :=
  let vs := x.graph.distinctVertices
  let mCap := capBinaryToUnary (vs.length + 1) x.m
  if vs.length < mCap then
    ⟨⟨[], []⟩, [], 1⟩
  else
    let verts := (List.range mCap).flatMap fun i ↦ vs.map fun v ↦ Nat.pair i v
    let edges := (List.range mCap).flatMap fun i ↦
      (List.range mCap).flatMap fun j ↦
        if i == j then []
        else
          vs.flatMap fun u ↦
            (vs.filter fun v ↦ x.graph.adjBool u v).map fun v ↦
              (Nat.pair i u, Nat.pair j v)
    let coloring := (List.range mCap).flatMap fun i ↦ vs.map fun v ↦ (Nat.pair i v, i)
    ⟨⟨verts, edges⟩, coloring, mCap⟩

private theorem cliqueToMulticoloredClique_param_le (x : CliqueInstance) :
    (cliqueToMulticoloredClique x).numColors ≤ x.m := by
  dsimp only [cliqueToMulticoloredClique]
  rw [capBinaryToUnary_eq]
  split_ifs with hlt <;> dsimp only <;> omega

private theorem cliqueToMulticoloredClique_mem_iff (x : CliqueInstance) :
    x ∈ Clique ↔ cliqueToMulticoloredClique x ∈ MulticoloredClique := by
  classical
  dsimp only [cliqueToMulticoloredClique]
  set vs := x.graph.distinctVertices
  have hmCap : capBinaryToUnary (vs.length + 1) x.m = min (vs.length + 1) x.m :=
    capBinaryToUnary_eq _ _
  rw [hmCap]
  by_cases hbig : vs.length < min (vs.length + 1) x.m
  · simp only [hbig, ↓reduceIte]
    have hgt : vs.length < x.m := by omega
    constructor
    · intro hx
      obtain ⟨S, hSV, _, hcard⟩ := mem_Clique_iff.mp hx
      have hsub : S ⊆ x.graph.vertices.toFinset := fun v hv ↦ List.mem_toFinset.mpr (hSV v hv)
      have hle := Finset.card_le_card hsub
      rw [← x.graph.length_distinctVertices] at hle
      dsimp only [vs] at hgt
      omega
    · rintro ⟨f, hfV, _, _⟩
      exact (List.not_mem_nil (hfV ⟨0, Nat.zero_lt_one⟩)).elim
  · simp only [hbig, ↓reduceIte]
    have hle_m : x.m ≤ vs.length := by omega
    have hmin_eq : min (vs.length + 1) x.m = x.m := Nat.min_eq_right (by omega)
    rw [hmin_eq]
    set verts := (List.range x.m).flatMap fun i ↦ vs.map fun v ↦ Nat.pair i v
    set edges := (List.range x.m).flatMap fun i ↦
      (List.range x.m).flatMap fun j ↦
        if i == j then []
        else
          vs.flatMap fun u ↦
            (vs.filter fun v ↦ x.graph.adjBool u v).map fun v ↦
              (Nat.pair i u, Nat.pair j v)
    set coloring := (List.range x.m).flatMap fun i ↦ vs.map fun v ↦ (Nat.pair i v, i)
    have hmem_verts : ∀ w, w ∈ verts ↔ ∃ i < x.m, ∃ v ∈ vs, w = Nat.pair i v := by
      intro w
      simp only [verts, List.mem_flatMap, List.mem_range, List.mem_map]
      constructor
      · rintro ⟨i, hi, v, hv, rfl⟩; exact ⟨i, hi, v, hv, rfl⟩
      · rintro ⟨i, hi, v, hv, rfl⟩; exact ⟨i, hi, v, hv, rfl⟩
    have hcolor_pair : ∀ i < x.m, ∀ v ∈ vs,
        (⟨⟨verts, edges⟩, coloring, x.m⟩ : MulticoloredCliqueInstance).colorOf (Nat.pair i v) =
          some i := by
      intro i hi v hv
      unfold MulticoloredCliqueInstance.colorOf
      have hkeys_nodup : (coloring.map Prod.fst).Nodup := by
        have hmap_eq : coloring.map Prod.fst = verts := by
          simp [coloring, verts, List.map_flatMap, List.map_map, Function.comp_def]
        rw [hmap_eq]
        refine List.nodup_flatMap.mpr ⟨fun a _ ↦
          x.graph.nodup_distinctVertices.map (fun u₁ u₂ h ↦ (Nat.pair_eq_pair.mp h).2), ?_⟩
        refine List.nodup_range.imp fun {a b} hab ↦ List.disjoint_left.mpr fun w hw1 hw2 ↦ ?_
        obtain ⟨u₁, _, rfl⟩ := List.mem_map.mp hw1
        obtain ⟨u₂, _, heq⟩ := List.mem_map.mp hw2
        exact hab (Nat.pair_eq_pair.mp heq).1.symm
      have hmem_c : (Nat.pair i v, i) ∈ coloring := by
        simp only [coloring, List.mem_flatMap, List.mem_range, List.mem_map]
        exact ⟨i, hi, v, hv, rfl⟩
      simp [find?_of_nodup_fst hkeys_nodup hmem_c]
    have hedge_iff : ∀ a b, (a, b) ∈ edges ↔
        ∃ i < x.m, ∃ j < x.m, i ≠ j ∧ ∃ u ∈ vs, ∃ v ∈ vs,
          x.graph.toSimpleGraph.Adj u v ∧ a = Nat.pair i u ∧ b = Nat.pair j v := by
      intro a b
      simp only [edges, List.mem_flatMap, List.mem_range]
      constructor
      · rintro ⟨i, hi, j, hj, hmem⟩
        by_cases hij : i = j
        · simp [hij] at hmem
        · simp only [beq_eq_false_iff_ne.mpr hij, Bool.false_eq_true, ↓reduceIte,
            List.mem_flatMap, List.mem_map, List.mem_filter, Graph.adjBool_eq_true_iff,
            Prod.mk.injEq] at hmem
          obtain ⟨u, hu, v, ⟨hv, hadj⟩, rfl, rfl⟩ := hmem
          exact ⟨i, hi, j, hj, hij, u, hu, v, hv, hadj, rfl, rfl⟩
      · rintro ⟨i, hi, j, hj, hij, u, hu, v, hv, hadj, rfl, rfl⟩
        refine ⟨i, hi, j, hj, ?_⟩
        simp only [beq_eq_false_iff_ne.mpr hij, Bool.false_eq_true, ↓reduceIte,
          List.mem_flatMap, List.mem_map, List.mem_filter, Graph.adjBool_eq_true_iff, Prod.mk.injEq]
        exact ⟨u, hu, v, ⟨hv, hadj⟩, rfl, rfl⟩
    constructor
    · intro hx
      obtain ⟨S, hSV, hScl, hScard⟩ := mem_Clique_iff.mp hx
      let eqS : Fin x.m ≃ S := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hScard])).symm
      refine ⟨fun i ↦ Nat.pair i.1 (eqS i).1, fun i ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_⟩
      · exact (hmem_verts _).mpr ⟨i.1, i.2, (eqS i).1,
          Graph.mem_distinctVertices.mpr (hSV _ (eqS i).2), rfl⟩
      · exact hcolor_pair i.1 i.2 (eqS i).1 (Graph.mem_distinctVertices.mpr (hSV _ (eqS i).2))
      · rw [Graph.toSimpleGraph_adj]
        refine ⟨fun heq ↦ hij (Fin.ext (Nat.pair_eq_pair.mp heq).1), Or.inl ?_⟩
        exact (hedge_iff _ _).mpr ⟨i.1, i.2, j.1, j.2, Fin.val_ne_of_ne hij,
          (eqS i).1, Graph.mem_distinctVertices.mpr (hSV _ (eqS i).2),
          (eqS j).1, Graph.mem_distinctVertices.mpr (hSV _ (eqS j).2),
          hScl (eqS i).2 (eqS j).2 (fun h ↦ hij (eqS.injective (Subtype.ext h))), rfl, rfl⟩
    · rintro ⟨f, hfV, hfC, hfAdj⟩
      have hdecomp : ∀ i : Fin x.m, ∃ v ∈ vs, f i = Nat.pair i.1 v := by
        intro i
        obtain ⟨k, hk, v, hv, hfi⟩ := (hmem_verts (f i)).mp (hfV i)
        have hc := hfC i
        rw [hfi, hcolor_pair k hk v hv, Option.some.injEq] at hc
        exact ⟨v, hv, by rw [hfi, hc]⟩
      choose g hg_mem hg_eq using hdecomp
      have hg_adj : ∀ i j : Fin x.m, i ≠ j → x.graph.toSimpleGraph.Adj (g i) (g j) := by
        intro i j hij
        have h := hfAdj i j hij
        rw [Graph.toSimpleGraph_adj] at h
        rcases h.2 with h1 | h2
        · obtain ⟨_, _, _, _, _, u, _, v, _, hadj, h1a, h1b⟩ := (hedge_iff _ _).mp h1
          rw [hg_eq i] at h1a; rw [hg_eq j] at h1b
          have hu : g i = u := (Nat.pair_eq_pair.mp h1a).2
          have hv : g j = v := (Nat.pair_eq_pair.mp h1b).2
          rwa [hu, hv]
        · obtain ⟨_, _, _, _, _, u, _, v, _, hadj, h1a, h1b⟩ := (hedge_iff _ _).mp h2
          rw [hg_eq j] at h1a; rw [hg_eq i] at h1b
          have hu : g j = u := (Nat.pair_eq_pair.mp h1a).2
          have hv : g i = v := (Nat.pair_eq_pair.mp h1b).2
          rw [hu, hv]
          exact hadj.symm
      have hg_inj : Function.Injective g := fun i j heq ↦ by
        by_contra hne
        exact (hg_adj i j hne).ne heq
      refine mem_Clique_iff.mpr ⟨Finset.univ.image g, fun v hv ↦ ?_, fun u hu v hv huv ↦ ?_, ?_⟩
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
        exact Graph.mem_distinctVertices.mp (hg_mem i)
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
        exact hg_adj i j fun hij ↦ huv (congrArg g hij)
      · rw [Finset.card_image_of_injective _ hg_inj, Finset.card_fin]

private theorem computableInPolyTime_pair_unary_nat {γ : Type} {enc : γ ↪ List Bool}
    {a b : γ → ℕ} (ha : ComputableInPolyTime a enc encUnary)
    (hb : ComputableInPolyTime b enc encNat) :
    ComputableInPolyTime (fun x ↦ Nat.pair (a x) (b x)) enc encNat := by
  have hc : ComputableInPolyTime (fun p : ℕ × ℕ ↦ cliqueLayerCodec p)
      (encPair encUnary encNat) encNat := by
    unfold cliqueLayerCodec; fun_prop
  exact hc.comp (ha.prod hb)

private theorem computableInPolyTime_cliqueToMulticoloredClique :
    ComputableInPolyTime cliqueToMulticoloredClique
      encCliqueInstance encMulticoloredCliqueInstance := by
  have hvs : ComputableInPolyTime (fun x : CliqueInstance ↦ x.graph.distinctVertices)
      encCliqueInstance (encList encNat) := by fun_prop
  have hmCap : ComputableInPolyTime
      (fun x : CliqueInstance ↦ capBinaryToUnary (x.graph.distinctVertices.length + 1) x.m)
      encCliqueInstance encUnary :=
    computableInPolyTime_capBinaryToUnary
      (ComputableInPolyTime.unary_add' (by fun_prop) (ComputableInPolyTime.const 1))
      (by fun_prop)
  have hcond : ComputableInPolyTime
      (fun x : CliqueInstance ↦
        decide (x.graph.distinctVertices.length <
          capBinaryToUnary (x.graph.distinctVertices.length + 1) x.m))
      encCliqueInstance encBool :=
    ComputableInPolyTime.unary_lt' (by fun_prop) hmCap
  have hrange : ComputableInPolyTime
      (fun x : CliqueInstance ↦
        List.range (capBinaryToUnary (x.graph.distinctVertices.length + 1) x.m))
      encCliqueInstance (encList encUnary) :=
    ComputableInPolyTime.range.comp hmCap
  have hverts : ComputableInPolyTime
      (fun x : CliqueInstance ↦
        (List.range (capBinaryToUnary (x.graph.distinctVertices.length + 1) x.m)).flatMap fun i ↦
          x.graph.distinctVertices.map fun v ↦ Nat.pair i v)
      encCliqueInstance (encList encNat) := by
    refine ComputableInPolyTime.flatMapWithInput hrange ?_
    refine ComputableInPolyTime.mapWithInput (hvs.comp (ComputableInPolyTime.fst _ _)) ?_
    exact computableInPolyTime_pair_unary_nat
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
      (ComputableInPolyTime.snd _ _)
  have hcol : ComputableInPolyTime
      (fun x : CliqueInstance ↦
        (List.range (capBinaryToUnary (x.graph.distinctVertices.length + 1) x.m)).flatMap fun i ↦
          x.graph.distinctVertices.map fun v ↦ (Nat.pair i v, i))
      encCliqueInstance (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput hrange ?_
    refine ComputableInPolyTime.mapWithInput (hvs.comp (ComputableInPolyTime.fst _ _)) ?_
    exact (computableInPolyTime_pair_unary_nat
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
      (ComputableInPolyTime.snd _ _)).prod
      (ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)))
  have hedges : ComputableInPolyTime
      (fun x : CliqueInstance ↦
        (List.range (capBinaryToUnary (x.graph.distinctVertices.length + 1) x.m)).flatMap fun i ↦
          (List.range (capBinaryToUnary (x.graph.distinctVertices.length + 1) x.m)).flatMap fun j ↦
            if i == j then []
            else
              x.graph.distinctVertices.flatMap fun u ↦
                (x.graph.distinctVertices.filter fun v ↦ x.graph.adjBool u v).map fun v ↦
                  (Nat.pair i u, Nat.pair j v))
      encCliqueInstance (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput hrange ?_
    refine ComputableInPolyTime.flatMapWithInput (hrange.comp (ComputableInPolyTime.fst _ _)) ?_
    have hbeq : ComputableInPolyTime
        (fun p : (CliqueInstance × ℕ) × ℕ ↦ p.1.2 == p.2)
        (encPair (encPair encCliqueInstance encUnary) encUnary) encBool :=
      ComputableInPolyTime.unary_beq
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
        (ComputableInPolyTime.snd _ _)
    refine ComputableInPolyTime.ite' hbeq (ComputableInPolyTime.const []) ?_
    refine ComputableInPolyTime.flatMapWithInput
      (hvs.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))) ?_
    have hfilt : ComputableInPolyTime
        (fun q : ((CliqueInstance × ℕ) × ℕ) × ℕ ↦
          q.1.1.1.graph.distinctVertices.filter fun v ↦ q.1.1.1.graph.adjBool q.2 v)
        (encPair (encPair (encPair encCliqueInstance encUnary) encUnary) encNat)
        (encList encNat) := by
      refine ComputableInPolyTime.filterWithInput
        (hvs.comp ((ComputableInPolyTime.fst _ _).comp
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))) ?_
      exact Graph.computableInPolyTime_adjBool_comp
        (encCliqueInstance_graph_polyTime
          ((ComputableInPolyTime.fst _ _).comp
            ((ComputableInPolyTime.fst _ _).comp
              ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))))
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
        (ComputableInPolyTime.snd _ _)
    refine ComputableInPolyTime.mapWithInput hfilt ?_
    exact (computableInPolyTime_pair_unary_nat
        ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))))
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))).prod
      (computableInPolyTime_pair_unary_nat
        ((ComputableInPolyTime.snd _ _).comp
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
        (ComputableInPolyTime.snd _ _))
  have hg := encGraph_mk_polyTime hverts hedges
  have hmain := encMulticoloredCliqueInstance_mk_polyTime hg hcol
    (ComputableInPolyTime.unary_to_binary.comp hmCap)
  have hite := ComputableInPolyTime.ite' hcond
    (ComputableInPolyTime.const (⟨⟨[], []⟩, [], 1⟩ : MulticoloredCliqueInstance)) hmain
  have heq : (fun x : CliqueInstance ↦
      if decide (x.graph.distinctVertices.length <
          capBinaryToUnary (x.graph.distinctVertices.length + 1) x.m) = true then
        (⟨⟨[], []⟩, [], 1⟩ : MulticoloredCliqueInstance)
      else
        ⟨⟨(List.range (capBinaryToUnary (x.graph.distinctVertices.length + 1) x.m)).flatMap
            fun i ↦ x.graph.distinctVertices.map fun v ↦ Nat.pair i v,
          (List.range (capBinaryToUnary (x.graph.distinctVertices.length + 1) x.m)).flatMap
            fun i ↦
            (List.range (capBinaryToUnary (x.graph.distinctVertices.length + 1) x.m)).flatMap
              fun j ↦
              if i == j then []
              else
                x.graph.distinctVertices.flatMap fun u ↦
                  (x.graph.distinctVertices.filter fun v ↦ x.graph.adjBool u v).map fun v ↦
                    (Nat.pair i u, Nat.pair j v)⟩,
          (List.range (capBinaryToUnary (x.graph.distinctVertices.length + 1) x.m)).flatMap
            fun i ↦ x.graph.distinctVertices.map fun v ↦ (Nat.pair i v, i),
          capBinaryToUnary (x.graph.distinctVertices.length + 1) x.m⟩) =
      cliqueToMulticoloredClique := by
    funext x
    dsimp only [cliqueToMulticoloredClique]
    simp only [decide_eq_true_eq]
  rw [← heq]
  exact hite

/-- **Multicolored Clique** parameterized by the number of color classes `ℓ` is `W[1]`-hard
(`paper.tex:1331–1336`). -/
theorem MulticoloredClique_wHard :
    WHard 1 encMulticoloredCliqueInstance (·.numColors) MulticoloredClique :=
  Clique_wHard.trans <|
    FPTReducible.of_computableInPolyTime computableInPolyTime_cliqueToMulticoloredClique
      (h := id) cliqueToMulticoloredClique_param_le cliqueToMulticoloredClique_mem_iff

/-! ### 2. Lemma 17 (`thm:list-coloring-w1-vc`, `paper.tex:779–782, 1328–1364`) -/

private def mcClassVert (i : ℕ) : ℕ := 2 * i

private def mcEdgeVert (x y : ℕ) : ℕ := 2 * Nat.pair x y + 1

private theorem mcClassVert_ne_mcEdgeVert (i x y : ℕ) :
    mcClassVert i ≠ mcEdgeVert x y := by
  unfold mcClassVert mcEdgeVert; omega

private theorem mcClassVert_injective : Function.Injective mcClassVert := by
  intro a b h; unfold mcClassVert at h; omega

private theorem mcEdgeVert_injective {x₁ y₁ x₂ y₂ : ℕ}
    (h : mcEdgeVert x₁ y₁ = mcEdgeVert x₂ y₂) : x₁ = x₂ ∧ y₁ = y₂ := by
  unfold mcEdgeVert at h
  exact Nat.pair_eq_pair.mp (by omega)

/-- Fellows et al. polynomial-time reduction from `MulticoloredClique` to `ListColoring` with
vertex cover number at most `numColors` (`paper.tex:1336–1364`). -/
def multicoloredCliqueToListColoring (x : MulticoloredCliqueInstance) : ListColoringInstance :=
  let vs := x.graph.distinctVertices
  let mCap := capBinaryToUnary (vs.length + 1) x.numColors
  if vs.length < mCap then
    ⟨⟨[0], []⟩, []⟩
  else
    let classVerts := (List.range mCap).map mcClassVert
    let classLists := (List.range mCap).map fun i ↦
      (mcClassVert i, vs.filter fun v ↦ x.colorOf v == some i)
    let nonAdjPairs : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
      (List.range mCap).flatMap fun i ↦
        (List.range mCap).flatMap fun j ↦
          if decide (i < j) then
            (vs.filter fun u ↦ x.colorOf u == some i).flatMap fun u ↦
              ((vs.filter fun v ↦ x.colorOf v == some j).filter fun v ↦
                !(x.graph.adjBool u v)).map fun v ↦ ((i, j), (u, v))
          else []
    let edgeVerts := nonAdjPairs.map fun p ↦ mcEdgeVert p.2.1 p.2.2
    let edges := nonAdjPairs.flatMap fun p ↦
      [(mcEdgeVert p.2.1 p.2.2, mcClassVert p.1.1), (mcEdgeVert p.2.1 p.2.2, mcClassVert p.1.2)]
    let edgeLists := nonAdjPairs.map fun p ↦ (mcEdgeVert p.2.1 p.2.2, [p.2.1, p.2.2])
    ⟨⟨classVerts ++ edgeVerts, edges⟩, classLists ++ edgeLists⟩

private theorem multicoloredCliqueToListColoring_mem_iff (x : MulticoloredCliqueInstance) :
    x ∈ MulticoloredClique ↔ multicoloredCliqueToListColoring x ∈ ListColoring := by
  classical
  set vs := x.graph.distinctVertices
  have hmCap : capBinaryToUnary (vs.length + 1) x.numColors = min (vs.length + 1) x.numColors :=
    capBinaryToUnary_eq _ _
  by_cases hbig : vs.length < min (vs.length + 1) x.numColors
  · have hout : multicoloredCliqueToListColoring x = ⟨⟨[0], []⟩, []⟩ := by
      unfold multicoloredCliqueToListColoring
      dsimp only
      change (if vs.length < capBinaryToUnary (vs.length + 1) x.numColors then _ else _) = _
      rw [hmCap]
      simp only [hbig, ↓reduceIte]
    rw [hout, mem_ListColoring_iff]
    have hgt : vs.length < x.numColors := by omega
    constructor
    · rintro ⟨f, hfV, hfC, _⟩
      have hfinj : Function.Injective f := fun i j h ↦ by
        have h1 := hfC i; rw [h, hfC j] at h1
        exact Fin.ext (Option.some.inj h1).symm
      have hle : x.numColors ≤ x.graph.vertices.toFinset.card := by
        simpa [Finset.card_image_of_injective _ hfinj, Finset.card_fin] using
          Finset.card_le_card (show Finset.univ.image f ⊆ x.graph.vertices.toFinset from
            fun v hv ↦ by
              obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
              exact List.mem_toFinset.mpr (hfV i))
      rw [← x.graph.length_distinctVertices] at hle
      dsimp only [vs] at hgt
      omega
    · rintro ⟨c, hcL, _⟩
      have h0 := hcL ⟨0, by simp⟩
      simp [ListColoringInstance.colorListOf_eq] at h0
  · have hle_m : x.numColors ≤ vs.length := by omega
    have hmin_eq : min (vs.length + 1) x.numColors = x.numColors := Nat.min_eq_right (by omega)
    set ℓ := x.numColors
    set classVerts := (List.range ℓ).map mcClassVert
    set classLists := (List.range ℓ).map fun i ↦
      (mcClassVert i, vs.filter fun v ↦ x.colorOf v == some i)
    set nonAdjPairs : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
      (List.range ℓ).flatMap fun i ↦
        (List.range ℓ).flatMap fun j ↦
          if decide (i < j) then
            (vs.filter fun u ↦ x.colorOf u == some i).flatMap fun u ↦
              ((vs.filter fun v ↦ x.colorOf v == some j).filter fun v ↦
                !(x.graph.adjBool u v)).map fun v ↦ ((i, j), (u, v))
          else []
    set edgeVerts := nonAdjPairs.map fun p ↦ mcEdgeVert p.2.1 p.2.2
    set edges := nonAdjPairs.flatMap fun p ↦
      [(mcEdgeVert p.2.1 p.2.2, mcClassVert p.1.1), (mcEdgeVert p.2.1 p.2.2, mcClassVert p.1.2)]
    set edgeLists := nonAdjPairs.map fun p ↦ (mcEdgeVert p.2.1 p.2.2, [p.2.1, p.2.2])
    set out : ListColoringInstance := ⟨⟨classVerts ++ edgeVerts, edges⟩, classLists ++ edgeLists⟩
    have hout : multicoloredCliqueToListColoring x = out := by
      unfold multicoloredCliqueToListColoring
      dsimp only
      change (if vs.length < capBinaryToUnary (vs.length + 1) x.numColors then _ else _) = _
      rw [hmCap]
      simp only [hbig, ↓reduceIte]
      rw [hmin_eq]
    rw [hout, mem_ListColoring_iff]
    have hmem_pairs : ∀ i j u v, ((i, j), (u, v)) ∈ nonAdjPairs ↔
        i < ℓ ∧ j < ℓ ∧ i < j ∧ u ∈ vs ∧ x.colorOf u = some i ∧
        v ∈ vs ∧ x.colorOf v = some j ∧ ¬ x.graph.toSimpleGraph.Adj u v := by
      intro i j u v
      simp only [nonAdjPairs, List.mem_flatMap, List.mem_range]
      constructor
      · rintro ⟨a, ha, b, hb, hmem⟩
        by_cases hab : a < b
        · simp only [decide_eq_true hab, ↓reduceIte, List.mem_flatMap, List.mem_filter,
            List.mem_map, beq_iff_eq, Bool.not_eq_true', Graph.adjBool_eq_false_iff,
            Prod.mk.injEq] at hmem
          obtain ⟨u', ⟨hu', hcu'⟩, v', ⟨⟨hv', hcv'⟩, hna⟩, ⟨rfl, rfl⟩, rfl, rfl⟩ := hmem
          exact ⟨ha, hb, hab, hu', hcu', hv', hcv', hna⟩
        · simp [hab] at hmem
      · rintro ⟨hi, hj, hij, hu, hcu, hv, hcv, hna⟩
        refine ⟨i, hi, j, hj, ?_⟩
        simp only [decide_eq_true hij, ↓reduceIte, List.mem_flatMap, List.mem_filter,
          List.mem_map, beq_iff_eq, Bool.not_eq_true', Graph.adjBool_eq_false_iff]
        exact ⟨u, ⟨hu, hcu⟩, v, ⟨⟨hv, hcv⟩, hna⟩, rfl⟩
    have hclass_list : ∀ i < ℓ,
        out.colorListOf (mcClassVert i) = vs.filter fun v ↦ x.colorOf v == some i := by
      intro i hi
      rw [ListColoringInstance.colorListOf_eq]
      have hnd : (classLists.map Prod.fst).Nodup := by
        simpa [classLists, List.map_map, Function.comp_def] using
          List.nodup_range.map mcClassVert_injective
      have hfind := find?_of_nodup_fst hnd (show (mcClassVert i,
          vs.filter fun v ↦ x.colorOf v == some i) ∈ classLists from
        List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
      rw [show out.lists = classLists ++ edgeLists from rfl,
        find?_append_left_some _ _ _ _ hfind]
      rfl
    have hedge_list : ∀ i j u v, ((i, j), (u, v)) ∈ nonAdjPairs →
        out.colorListOf (mcEdgeVert u v) = [u, v] := by
      intro i j u v hmem
      rw [ListColoringInstance.colorListOf_eq]
      have hno_class : ∀ p ∈ classLists, p.1 ≠ mcEdgeVert u v := by
        intro p hp
        obtain ⟨k, _, rfl⟩ := List.mem_map.mp hp
        exact mcClassVert_ne_mcEdgeVert k u v
      rw [show out.lists = classLists ++ edgeLists from rfl,
        find?_append_left_of_forall_ne _ _ _ hno_class]
      have hkey_unique : ∀ p ∈ edgeLists, p.1 = mcEdgeVert u v → p.2 = [u, v] := by
        intro p hp heq
        obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
        obtain ⟨rfl, rfl⟩ := mcEdgeVert_injective heq
        rfl
      have hmem_e : (mcEdgeVert u v, [u, v]) ∈ edgeLists :=
        List.mem_map.mpr ⟨((i, j), (u, v)), hmem, rfl⟩
      have hfind : ∃ b, edgeLists.find? (fun p ↦ p.1 == mcEdgeVert u v) =
          some (mcEdgeVert u v, b) ∧ b = [u, v] := by
        cases hres : edgeLists.find? (fun p ↦ p.1 == mcEdgeVert u v) with
        | none =>
          exfalso
          have hfalse := (List.find?_eq_none.mp hres) _ hmem_e
          simp at hfalse
        | some p =>
          have hp_mem := List.mem_of_find?_eq_some hres
          have hp_eq : p.1 = mcEdgeVert u v :=
            beq_iff_eq.mp (by simpa using List.find?_some hres)
          have hp_snd := hkey_unique p hp_mem hp_eq
          refine ⟨p.2, ?_, hp_snd⟩
          rw [← hp_eq]
      obtain ⟨b, hfb, rfl⟩ := hfind
      simp [hfb]
    have hedge_adj : ∀ a b, out.graph.toSimpleGraph.Adj a b →
        ∃ p ∈ nonAdjPairs,
          (a = mcEdgeVert p.2.1 p.2.2 ∧ (b = mcClassVert p.1.1 ∨ b = mcClassVert p.1.2)) ∨
          (b = mcEdgeVert p.2.1 p.2.2 ∧ (a = mcClassVert p.1.1 ∨ a = mcClassVert p.1.2)) := by
      intro a b hab
      rw [Graph.toSimpleGraph_adj] at hab
      rcases hab.2 with h1 | h2
      · obtain ⟨p, hp, hmem⟩ := List.mem_flatMap.mp h1
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
        rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨p, hp, Or.inl ⟨rfl, Or.inl rfl⟩⟩
        · exact ⟨p, hp, Or.inl ⟨rfl, Or.inr rfl⟩⟩
      · obtain ⟨p, hp, hmem⟩ := List.mem_flatMap.mp h2
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
        rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨p, hp, Or.inr ⟨rfl, Or.inl rfl⟩⟩
        · exact ⟨p, hp, Or.inr ⟨rfl, Or.inr rfl⟩⟩
    constructor
    · rintro ⟨f, hfV, hfC, hfAdj⟩
      let col : {w // w ∈ out.graph.vertices} → ℕ := fun w ↦
        if w.1 % 2 = 0 then
          if hlt : w.1 / 2 < ℓ then f ⟨w.1 / 2, hlt⟩ else 0
        else
          let uv := Nat.unpair (w.1 / 2)
          match x.colorOf uv.1 with
          | some i =>
            if hi : i < ℓ then
              if f ⟨i, hi⟩ = uv.1 then uv.2 else uv.1
            else uv.1
          | none => uv.1
      have hcol_class : ∀ (i : Fin ℓ) (hi : mcClassVert i.1 ∈ out.graph.vertices),
          col ⟨mcClassVert i.1, hi⟩ = f i := by
        intro i hi
        have hmod : mcClassVert i.1 % 2 = 0 := by unfold mcClassVert; omega
        have hdiv : mcClassVert i.1 / 2 = i.1 := by unfold mcClassVert; omega
        simp [col, hmod, hdiv, i.2]
      have hcol_edge : ∀ (i j u v : ℕ) (hp : ((i, j), (u, v)) ∈ nonAdjPairs)
          (hm : mcEdgeVert u v ∈ out.graph.vertices),
          col ⟨mcEdgeVert u v, hm⟩ =
            if f ⟨i, ((hmem_pairs i j u v).mp hp).1⟩ = u then v else u := by
        intro i j u v hp hm
        obtain ⟨hi, _, _, _, hcu, _, _, _⟩ := (hmem_pairs i j u v).mp hp
        have hmod : mcEdgeVert u v % 2 ≠ 0 := by unfold mcEdgeVert; omega
        have hdiv : mcEdgeVert u v / 2 = Nat.pair u v := by unfold mcEdgeVert; omega
        simp [col, hmod, hdiv, Nat.unpair_pair, hcu, hi]
      refine ⟨col, fun w ↦ ?_, fun a b hab ↦ ?_⟩
      · rcases List.mem_append.mp w.2 with hcls | hedg
        · obtain ⟨i, hi, hw⟩ := List.mem_map.mp hcls
          have hi' : i < ℓ := List.mem_range.mp hi
          have hw_eq : w = ⟨mcClassVert i, hw ▸ w.2⟩ := Subtype.ext hw.symm
          rw [hw_eq, hcol_class ⟨i, hi'⟩ _, hclass_list i hi']
          simp only [List.mem_filter, beq_iff_eq]
          exact ⟨Graph.mem_distinctVertices.mpr (hfV ⟨i, hi'⟩), hfC ⟨i, hi'⟩⟩
        · obtain ⟨⟨⟨i, j⟩, ⟨u, v⟩⟩, hp, hw⟩ := List.mem_map.mp hedg
          have hw_eq : w = ⟨mcEdgeVert u v, hw ▸ w.2⟩ := Subtype.ext hw.symm
          rw [hw_eq, hcol_edge i j u v hp _, hedge_list i j u v hp]
          split_ifs <;> simp
      · obtain ⟨⟨⟨i, j⟩, ⟨u, v⟩⟩, hp, hcase⟩ := hedge_adj a.1 b.1 hab
        obtain ⟨hi, hj, hij, _, hcu, _, hcv, hna⟩ := (hmem_pairs i j u v).mp hp
        have hnot_both : ¬ (f ⟨i, hi⟩ = u ∧ f ⟨j, hj⟩ = v) := by
          rintro ⟨h1, h2⟩
          have hadj := hfAdj ⟨i, hi⟩ ⟨j, hj⟩ (fun h ↦ Nat.ne_of_lt hij (congrArg Fin.val h))
          rw [h1, h2] at hadj
          exact hna hadj
        have hf_ne_other1 : f ⟨i, hi⟩ ≠ v := fun h ↦ by
          have := (hfC ⟨i, hi⟩).symm.trans (h ▸ hcv)
          exact Nat.ne_of_lt hij (Option.some.inj this)
        have hf_ne_other2 : f ⟨j, hj⟩ ≠ u := fun h ↦ by
          have := (hfC ⟨j, hj⟩).symm.trans (h ▸ hcu)
          exact Nat.ne_of_lt hij (Option.some.inj this).symm
        rcases hcase with ⟨ha, hb | hb⟩ | ⟨hb, ha | ha⟩
        · have ha' : a = ⟨mcEdgeVert u v, ha ▸ a.2⟩ := Subtype.ext ha
          have hb' : b = ⟨mcClassVert i, hb ▸ b.2⟩ := Subtype.ext hb
          rw [ha', hb', hcol_edge i j u v hp _, hcol_class ⟨i, hi⟩ _]
          split_ifs with h1
          · exact hf_ne_other1.symm
          · exact Ne.symm h1
        · have ha' : a = ⟨mcEdgeVert u v, ha ▸ a.2⟩ := Subtype.ext ha
          have hb' : b = ⟨mcClassVert j, hb ▸ b.2⟩ := Subtype.ext hb
          rw [ha', hb', hcol_edge i j u v hp _, hcol_class ⟨j, hj⟩ _]
          split_ifs with h1
          · exact fun h2 ↦ hnot_both ⟨h1, h2.symm⟩
          · exact hf_ne_other2.symm
        · have hb' : b = ⟨mcEdgeVert u v, hb ▸ b.2⟩ := Subtype.ext hb
          have ha' : a = ⟨mcClassVert i, ha ▸ a.2⟩ := Subtype.ext ha
          rw [ha', hb', hcol_edge i j u v hp _, hcol_class ⟨i, hi⟩ _]
          split_ifs with h1
          · exact hf_ne_other1
          · exact h1
        · have hb' : b = ⟨mcEdgeVert u v, hb ▸ b.2⟩ := Subtype.ext hb
          have ha' : a = ⟨mcClassVert j, ha ▸ a.2⟩ := Subtype.ext ha
          rw [ha', hb', hcol_edge i j u v hp _, hcol_class ⟨j, hj⟩ _]
          split_ifs with h1
          · exact fun h2 ↦ hnot_both ⟨h1, h2⟩
          · exact hf_ne_other2
    · rintro ⟨c, hcL, hcAdj⟩
      have hmem_cls : ∀ i : Fin ℓ, mcClassVert i.1 ∈ out.graph.vertices := fun i ↦
        List.mem_append_left _ (List.mem_map.mpr ⟨i.1, List.mem_range.mpr i.2, rfl⟩)
      let f : Fin ℓ → ℕ := fun i ↦ c ⟨mcClassVert i.1, hmem_cls i⟩
      have hf_in : ∀ i : Fin ℓ, f i ∈ vs ∧ x.colorOf (f i) = some i.1 := fun i ↦ by
        have h := hcL ⟨mcClassVert i.1, hmem_cls i⟩
        rw [hclass_list i.1 i.2] at h
        simpa only [List.mem_filter, beq_iff_eq] using h
      refine ⟨f, fun i ↦ Graph.mem_distinctVertices.mp (hf_in i).1,
        fun i ↦ (hf_in i).2, fun i j hij ↦ ?_⟩
      wlog hlt : i.1 < j.1 generalizing i j
      · exact (this j i hij.symm (by
          have : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
          omega)).symm
      by_contra hna
      have hp : ((i.1, j.1), (f i, f j)) ∈ nonAdjPairs :=
        (hmem_pairs i.1 j.1 (f i) (f j)).mpr
          ⟨i.2, j.2, hlt, (hf_in i).1, (hf_in i).2, (hf_in j).1, (hf_in j).2, hna⟩
      have hmem_e : mcEdgeVert (f i) (f j) ∈ out.graph.vertices :=
        List.mem_append_right _ (List.mem_map.mpr ⟨_, hp, rfl⟩)
      have he_list := hcL ⟨mcEdgeVert (f i) (f j), hmem_e⟩
      rw [hedge_list i.1 j.1 (f i) (f j) hp] at he_list
      have hadj_i : out.graph.induced.Adj ⟨mcEdgeVert (f i) (f j), hmem_e⟩
          ⟨mcClassVert i.1, hmem_cls i⟩ := by
        rw [Graph.induced_adj, Graph.toSimpleGraph_adj]
        exact ⟨(mcClassVert_ne_mcEdgeVert i.1 (f i) (f j)).symm,
          Or.inl (List.mem_flatMap.mpr ⟨_, hp, by simp⟩)⟩
      have hadj_j : out.graph.induced.Adj ⟨mcEdgeVert (f i) (f j), hmem_e⟩
          ⟨mcClassVert j.1, hmem_cls j⟩ := by
        rw [Graph.induced_adj, Graph.toSimpleGraph_adj]
        exact ⟨(mcClassVert_ne_mcEdgeVert j.1 (f i) (f j)).symm,
          Or.inl (List.mem_flatMap.mpr ⟨_, hp, by simp⟩)⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he_list
      rcases he_list with h1 | h2
      · exact hcAdj _ _ hadj_i h1
      · exact hcAdj _ _ hadj_j h2

private theorem vcListParam_multicoloredCliqueToListColoring_le (x : MulticoloredCliqueInstance) :
    vcListParam (multicoloredCliqueToListColoring x) ≤ x.numColors := by
  classical
  set vs := x.graph.distinctVertices
  have hmCap : capBinaryToUnary (vs.length + 1) x.numColors = min (vs.length + 1) x.numColors :=
    capBinaryToUnary_eq _ _
  by_cases hbig : vs.length < min (vs.length + 1) x.numColors
  · have hout : multicoloredCliqueToListColoring x = ⟨⟨[0], []⟩, []⟩ := by
      unfold multicoloredCliqueToListColoring
      dsimp only
      change (if vs.length < capBinaryToUnary (vs.length + 1) x.numColors then _ else _) = _
      rw [hmCap]
      simp only [hbig, ↓reduceIte]
    rw [hout, vcListParam_eq]
    have hcov : (⟨[0], []⟩ : Graph).induced.IsVertexCover ∅ := fun u v huv ↦ by
      rw [Graph.induced_adj, Graph.toSimpleGraph_adj] at huv
      simp at huv
    have hle := hcov.vertexCoverNum_le
    rw [Set.encard_empty] at hle
    exact (ENat.toNat_le_of_le_natCast hle).trans (Nat.zero_le _)
  · have hle_m : x.numColors ≤ vs.length := by omega
    have hmin_eq : min (vs.length + 1) x.numColors = x.numColors := Nat.min_eq_right (by omega)
    set nonAdjPairs : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
      (List.range x.numColors).flatMap fun i ↦
        (List.range x.numColors).flatMap fun j ↦
          if decide (i < j) then
            (vs.filter fun u ↦ x.colorOf u == some i).flatMap fun u ↦
              ((vs.filter fun v ↦ x.colorOf v == some j).filter fun v ↦
                !(x.graph.adjBool u v)).map fun v ↦ ((i, j), (u, v))
          else []
    set outG : Graph :=
      ⟨(List.range x.numColors).map mcClassVert ++
          nonAdjPairs.map (fun p ↦ mcEdgeVert p.2.1 p.2.2),
       nonAdjPairs.flatMap fun p ↦
          [(mcEdgeVert p.2.1 p.2.2, mcClassVert p.1.1),
           (mcEdgeVert p.2.1 p.2.2, mcClassVert p.1.2)]⟩
    have houtG : (multicoloredCliqueToListColoring x).graph = outG := by
      have hout : multicoloredCliqueToListColoring x =
          ⟨outG, (List.range x.numColors).map (fun i ↦
              (mcClassVert i, vs.filter fun v ↦ x.colorOf v == some i)) ++
            nonAdjPairs.map (fun p ↦ (mcEdgeVert p.2.1 p.2.2, [p.2.1, p.2.2]))⟩ := by
        unfold multicoloredCliqueToListColoring
        dsimp only
        change (if vs.length < capBinaryToUnary (vs.length + 1) x.numColors then _ else _) = _
        rw [hmCap]
        simp only [hbig, ↓reduceIte]
        rw [hmin_eq]
      exact congrArg ListColoringInstance.graph hout
    rw [vcListParam_eq, houtG]
    let S : Set {w // w ∈ outG.vertices} :=
      {w | ∃ i : Fin x.numColors, w.1 = mcClassVert i.1}
    have hp_lt_of_mem : ∀ p ∈ nonAdjPairs, p.1.1 < x.numColors ∧ p.1.2 < x.numColors := by
      intro p hp
      obtain ⟨i, hi, h1'⟩ := List.mem_flatMap.mp hp
      obtain ⟨j, hj, h'⟩ := List.mem_flatMap.mp h1'
      split_ifs at h' with hij
      · obtain ⟨u', _, h2'⟩ := List.mem_flatMap.mp h'
        obtain ⟨v', _, heq⟩ := List.mem_map.mp h2'
        rw [← heq]
        exact ⟨List.mem_range.mp hi, List.mem_range.mp hj⟩
      · simp at h'
    have hcov : outG.induced.IsVertexCover S := by
      intro u v huv
      rw [Graph.induced_adj, Graph.toSimpleGraph_adj] at huv
      rcases huv.2 with h1 | h2
      · obtain ⟨p, hp, hmem⟩ := List.mem_flatMap.mp h1
        have hp_lt := hp_lt_of_mem p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
        rcases hmem with ⟨_, hb⟩ | ⟨_, hb⟩
        · exact Or.inr ⟨⟨p.1.1, hp_lt.1⟩, hb⟩
        · exact Or.inr ⟨⟨p.1.2, hp_lt.2⟩, hb⟩
      · obtain ⟨p, hp, hmem⟩ := List.mem_flatMap.mp h2
        have hp_lt := hp_lt_of_mem p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
        rcases hmem with ⟨_, ha⟩ | ⟨_, ha⟩
        · exact Or.inl ⟨⟨p.1.1, hp_lt.1⟩, ha⟩
        · exact Or.inl ⟨⟨p.1.2, hp_lt.2⟩, ha⟩
    have hcard : S.encard ≤ x.numColors := by
      let f : Fin x.numColors → {w // w ∈ outG.vertices} := fun i ↦
        ⟨mcClassVert i.1, List.mem_append_left _ (List.mem_map.mpr ⟨i.1, List.mem_range.mpr i.2,
          rfl⟩)⟩
      have hsub : S ⊆ f '' Set.univ := fun w ⟨i, hw⟩ ↦ ⟨i, trivial, Subtype.ext hw.symm⟩
      calc S.encard ≤ (f '' Set.univ).encard := Set.encard_le_encard hsub
        _ ≤ (Set.univ : Set (Fin x.numColors)).encard := Set.encard_image_le f Set.univ
        _ = x.numColors := by simp
    exact ENat.toNat_le_of_le_natCast (hcov.vertexCoverNum_le.trans hcard)

private theorem computableInPolyTime_mcClassVert_unary :
    ComputableInPolyTime mcClassVert encUnary encNat := by
  unfold mcClassVert
  exact ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2)
    ComputableInPolyTime.unary_to_binary

private theorem computableInPolyTime_mcEdgeVert :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ mcEdgeVert p.1 p.2) (encPair encNat encNat) encNat := by
  unfold mcEdgeVert
  have hpair : ComputableInPolyTime (fun p : ℕ × ℕ ↦ cliqueLayerCodec p)
      (encPair encNat encNat) encNat := by
    unfold cliqueLayerCodec; fun_prop
  exact ComputableInPolyTime.binary_add'
    (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) hpair)
    (ComputableInPolyTime.const 1)

private theorem computableInPolyTime_colorOf_eq_unary {γ : Type} {enc : γ ↪ List Bool}
    {x : γ → MulticoloredCliqueInstance} {v i : γ → ℕ}
    (hx : ComputableInPolyTime x enc encMulticoloredCliqueInstance)
    (hv : ComputableInPolyTime v enc encNat)
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun a ↦ (x a).colorOf (v a) == some (i a)) enc encBool := by
  have hfind : ComputableInPolyTime
      (fun a ↦ (x a).coloring.find? fun p ↦ p.1 == v a)
      enc (encOption (encPair encNat encNat)) := by
    refine ComputableInPolyTime.findWithInput (by fun_prop) ?_
    exact ComputableInPolyTime.beq
      ((ComputableInPolyTime.fst encNat encNat).comp (ComputableInPolyTime.snd _ _))
      (hv.comp (ComputableInPolyTime.fst _ _))
  have hmap : ComputableInPolyTime (fun a ↦ (x a).colorOf (v a)) enc (encOption encNat) := by
    unfold MulticoloredCliqueInstance.colorOf
    exact ComputableInPolyTime.optionMapWithInput hfind
      ((ComputableInPolyTime.snd encNat encNat).comp (ComputableInPolyTime.snd _ _))
  exact ComputableInPolyTime.beq hmap
    ((ComputableInPolyTime.optionSome encNat).comp
      (ComputableInPolyTime.unary_to_binary.comp hi))

private theorem computableInPolyTime_multicoloredCliqueToListColoring :
    ComputableInPolyTime multicoloredCliqueToListColoring
      encMulticoloredCliqueInstance encListColoringInstance := by
  have hvs : ComputableInPolyTime (fun x : MulticoloredCliqueInstance ↦ x.graph.distinctVertices)
      encMulticoloredCliqueInstance (encList encNat) := by fun_prop
  have hmCap : ComputableInPolyTime
      (fun x : MulticoloredCliqueInstance ↦
        capBinaryToUnary (x.graph.distinctVertices.length + 1) x.numColors)
      encMulticoloredCliqueInstance encUnary :=
    computableInPolyTime_capBinaryToUnary
      (ComputableInPolyTime.unary_add' (by fun_prop) (ComputableInPolyTime.const 1))
      (by fun_prop)
  have hcond : ComputableInPolyTime
      (fun x : MulticoloredCliqueInstance ↦
        decide (x.graph.distinctVertices.length <
          capBinaryToUnary (x.graph.distinctVertices.length + 1) x.numColors))
      encMulticoloredCliqueInstance encBool :=
    ComputableInPolyTime.unary_lt' (by fun_prop) hmCap
  have hrange : ComputableInPolyTime
      (fun x : MulticoloredCliqueInstance ↦
        List.range (capBinaryToUnary (x.graph.distinctVertices.length + 1) x.numColors))
      encMulticoloredCliqueInstance (encList encUnary) :=
    ComputableInPolyTime.range.comp hmCap
  have hclassVerts : ComputableInPolyTime
      (fun x : MulticoloredCliqueInstance ↦
        (List.range (capBinaryToUnary (x.graph.distinctVertices.length + 1) x.numColors)).map
          mcClassVert)
      encMulticoloredCliqueInstance (encList encNat) :=
    (ComputableInPolyTime.map computableInPolyTime_mcClassVert_unary).comp hrange
  have hclassLists : ComputableInPolyTime
      (fun x : MulticoloredCliqueInstance ↦
        (List.range (capBinaryToUnary (x.graph.distinctVertices.length + 1) x.numColors)).map
          fun i ↦ (mcClassVert i, x.graph.distinctVertices.filter fun v ↦ x.colorOf v == some i))
      encMulticoloredCliqueInstance (encList (encPair encNat (encList encNat))) := by
    refine ComputableInPolyTime.mapWithInput hrange ?_
    refine (computableInPolyTime_mcClassVert_unary.comp (ComputableInPolyTime.snd _ _)).prod ?_
    refine ComputableInPolyTime.filterWithInput (hvs.comp (ComputableInPolyTime.fst _ _)) ?_
    exact computableInPolyTime_colorOf_eq_unary
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
      (ComputableInPolyTime.snd _ _)
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
  let encP : ((ℕ × ℕ) × (ℕ × ℕ)) ↪ List Bool :=
    encPair (encPair encUnary encUnary) (encPair encNat encNat)
  have hpairs : ComputableInPolyTime
      (fun x : MulticoloredCliqueInstance ↦
        (List.range (capBinaryToUnary (x.graph.distinctVertices.length + 1) x.numColors)).flatMap
          fun i ↦
          (List.range (capBinaryToUnary (x.graph.distinctVertices.length + 1) x.numColors)).flatMap
            fun j ↦
            if decide (i < j) then
              (x.graph.distinctVertices.filter fun u ↦ x.colorOf u == some i).flatMap fun u ↦
                ((x.graph.distinctVertices.filter fun v ↦ x.colorOf v == some j).filter fun v ↦
                  !(x.graph.adjBool u v)).map fun v ↦ ((i, j), (u, v))
            else [])
      encMulticoloredCliqueInstance (encList encP) := by
    refine ComputableInPolyTime.flatMapWithInput hrange ?_
    refine ComputableInPolyTime.flatMapWithInput (hrange.comp (ComputableInPolyTime.fst _ _)) ?_
    have hlt : ComputableInPolyTime
        (fun p : (MulticoloredCliqueInstance × ℕ) × ℕ ↦ decide (p.1.2 < p.2))
        (encPair (encPair encMulticoloredCliqueInstance encUnary) encUnary) encBool :=
      ComputableInPolyTime.unary_lt'
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
        (ComputableInPolyTime.snd _ _)
    refine ComputableInPolyTime.ite' hlt ?_ (ComputableInPolyTime.const [])
    have hVi : ComputableInPolyTime
        (fun p : (MulticoloredCliqueInstance × ℕ) × ℕ ↦
          p.1.1.graph.distinctVertices.filter fun u ↦ p.1.1.colorOf u == some p.1.2)
        (encPair (encPair encMulticoloredCliqueInstance encUnary) encUnary) (encList encNat) := by
      refine ComputableInPolyTime.filterWithInput
        (hvs.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))) ?_
      exact computableInPolyTime_colorOf_eq_unary
        ((ComputableInPolyTime.fst _ _).comp
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
        (ComputableInPolyTime.snd _ _)
        ((ComputableInPolyTime.snd _ _).comp
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
    refine ComputableInPolyTime.flatMapWithInput hVi ?_
    have hVj : ComputableInPolyTime
        (fun q : ((MulticoloredCliqueInstance × ℕ) × ℕ) × ℕ ↦
          q.1.1.1.graph.distinctVertices.filter fun v ↦ q.1.1.1.colorOf v == some q.1.2)
        (encPair (encPair (encPair encMulticoloredCliqueInstance encUnary) encUnary) encNat)
        (encList encNat) := by
      refine ComputableInPolyTime.filterWithInput
        (hvs.comp ((ComputableInPolyTime.fst _ _).comp
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))) ?_
      exact computableInPolyTime_colorOf_eq_unary
        ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))))
        (ComputableInPolyTime.snd _ _)
        ((ComputableInPolyTime.snd _ _).comp
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
    have hVj_na : ComputableInPolyTime
        (fun q : ((MulticoloredCliqueInstance × ℕ) × ℕ) × ℕ ↦
          (q.1.1.1.graph.distinctVertices.filter fun v ↦ q.1.1.1.colorOf v == some q.1.2).filter
            fun v ↦ !(q.1.1.1.graph.adjBool q.2 v))
        (encPair (encPair (encPair encMulticoloredCliqueInstance encUnary) encUnary) encNat)
        (encList encNat) := by
      refine ComputableInPolyTime.filterWithInput hVj ?_
      exact ComputableInPolyTime.bool_not.comp
        (Graph.computableInPolyTime_adjBool_comp
          (encMulticoloredCliqueInstance_graph_polyTime
            ((ComputableInPolyTime.fst _ _).comp
              ((ComputableInPolyTime.fst _ _).comp
                ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))))
          ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
          (ComputableInPolyTime.snd _ _))
    refine ComputableInPolyTime.mapWithInput hVj_na ?_
    exact ((((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))).prod
      ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))).prod
      (((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)).prod
        (ComputableInPolyTime.snd _ _)))
  have hedgeVerts : ComputableInPolyTime
      (fun ps : List ((ℕ × ℕ) × (ℕ × ℕ)) ↦ ps.map fun p ↦ mcEdgeVert p.2.1 p.2.2)
      (encList encP) (encList encNat) :=
    ComputableInPolyTime.map (computableInPolyTime_mcEdgeVert.comp (ComputableInPolyTime.snd _ _))
  have hedges : ComputableInPolyTime
      (fun ps : List ((ℕ × ℕ) × (ℕ × ℕ)) ↦ ps.flatMap fun p ↦
        [(mcEdgeVert p.2.1 p.2.2, mcClassVert p.1.1),
         (mcEdgeVert p.2.1 p.2.2, mcClassVert p.1.2)])
      (encList encP) (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput ComputableInPolyTime.id' ?_
    have he1 : ComputableInPolyTime
        (fun q : List ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ)) ↦
          (mcEdgeVert q.2.2.1 q.2.2.2, mcClassVert q.2.1.1))
        (encPair (encList encP) encP) (encPair encNat encNat) :=
      (computableInPolyTime_mcEdgeVert.comp
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))).prod
        (computableInPolyTime_mcClassVert_unary.comp
          ((ComputableInPolyTime.fst _ _).comp
            ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))))
    have he2 : ComputableInPolyTime
        (fun q : List ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ)) ↦
          (mcEdgeVert q.2.2.1 q.2.2.2, mcClassVert q.2.1.2))
        (encPair (encList encP) encP) (encPair encNat encNat) :=
      (computableInPolyTime_mcEdgeVert.comp
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))).prod
        (computableInPolyTime_mcClassVert_unary.comp
          ((ComputableInPolyTime.snd _ _).comp
            ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))))
    exact he1.cons' (he2.cons' (ComputableInPolyTime.const []))
  have hedgeLists : ComputableInPolyTime
      (fun ps : List ((ℕ × ℕ) × (ℕ × ℕ)) ↦ ps.map fun p ↦ (mcEdgeVert p.2.1 p.2.2, [p.2.1, p.2.2]))
      (encList encP) (encList (encPair encNat (encList encNat))) := by
    refine ComputableInPolyTime.map ?_
    refine (computableInPolyTime_mcEdgeVert.comp (ComputableInPolyTime.snd _ _)).prod ?_
    exact ((ComputableInPolyTime.fst encNat encNat).comp (ComputableInPolyTime.snd _ _)).cons'
      (((ComputableInPolyTime.snd encNat encNat).comp (ComputableInPolyTime.snd _ _)).cons'
        (ComputableInPolyTime.const []))
  have hV_all := (ComputableInPolyTime.listAppend encNat).comp
    (hclassVerts.prod (hedgeVerts.comp hpairs))
  have hE_all := hedges.comp hpairs
  have hL_all := (ComputableInPolyTime.listAppend (encPair encNat (encList encNat))).comp
    (hclassLists.prod (hedgeLists.comp hpairs))
  have hmain := encListColoringInstance_mk_polyTime (encGraph_mk_polyTime hV_all hE_all) hL_all
  have hite := ComputableInPolyTime.ite' hcond
    (ComputableInPolyTime.const (⟨⟨[0], []⟩, []⟩ : ListColoringInstance)) hmain
  have heq : (fun x : MulticoloredCliqueInstance ↦
      if decide (x.graph.distinctVertices.length <
          capBinaryToUnary (x.graph.distinctVertices.length + 1) x.numColors) = true then
        (⟨⟨[0], []⟩, []⟩ : ListColoringInstance)
      else
        let vs := x.graph.distinctVertices
        let mCap := capBinaryToUnary (vs.length + 1) x.numColors
        let classVerts := (List.range mCap).map mcClassVert
        let classLists := (List.range mCap).map fun i ↦
          (mcClassVert i, vs.filter fun v ↦ x.colorOf v == some i)
        let nonAdjPairs :=
          (List.range mCap).flatMap fun i ↦
            (List.range mCap).flatMap fun j ↦
              if decide (i < j) then
                (vs.filter fun u ↦ x.colorOf u == some i).flatMap fun u ↦
                  ((vs.filter fun v ↦ x.colorOf v == some j).filter fun v ↦
                    !(x.graph.adjBool u v)).map fun v ↦ ((i, j), (u, v))
              else []
        ⟨⟨classVerts ++ nonAdjPairs.map fun p ↦ mcEdgeVert p.2.1 p.2.2,
          nonAdjPairs.flatMap fun p ↦
            [(mcEdgeVert p.2.1 p.2.2, mcClassVert p.1.1),
             (mcEdgeVert p.2.1 p.2.2, mcClassVert p.1.2)]⟩,
         classLists ++ nonAdjPairs.map fun p ↦ (mcEdgeVert p.2.1 p.2.2, [p.2.1, p.2.2])⟩) =
      multicoloredCliqueToListColoring := by
    funext x
    dsimp only [multicoloredCliqueToListColoring]
    simp only [decide_eq_true_eq]
  rw [← heq]
  exact hite

/-- **Lemma 17 (`\label{thm:list-coloring-w1-vc}`, `paper.tex:779–782, 1328–1364`)**:
`ListColoring` parameterized by vertex cover number is `W[1]`-hard. -/
theorem thm_list_coloring_w1_vc :
    WHard 1 encListColoringInstance vcListParam ListColoring :=
  MulticoloredClique_wHard.trans <|
    FPTReducible.of_computableInPolyTime computableInPolyTime_multicoloredCliqueToListColoring
      (h := id) vcListParam_multicoloredCliqueToListColoring_le
      multicoloredCliqueToListColoring_mem_iff

end Papers.arxiv_2604_15274
