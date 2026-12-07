module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Rosenke, Mark Scheibner,
   "Fanciful Figurines flip Free Flood-It -- Polynomial-Time Miniature Painting on Co-gem-free
   Graphs", arXiv:2602.00690 (v1), https://arxiv.org/abs/2602.00690. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_00690.PolyTimeHelpers

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Tactic.PolyTime

/-!
# Polynomial-Time Canonical Plan Generators (`arXiv:2602.00690v1`, Section 5)

This module defines and certifies polynomial-time computability of the fixed-depth tuple
enumerators and canonical head/tail/plan generators used in Lemmas 10, 12, and 13 and Algorithm 1
of Rosenke and Scheibner (`arXiv:2602.00690v1`).

## Main definitions

* `listPow`, `listPowBounded12`: fixed-depth Cartesian tuple enumerators.
* `dominatingP4s`: polynomial-time enumeration of all dominating induced `P₄`s.
* `buildHeadStroke`, `generateHeadsSupWithOrder`, `generateHeadsSup`: canonical head candidate
  generators (parameterized by an arbitrary color ordering `ord` or canonical `<`).
* `buildTailStep`, `buildTailRec`, `generateTails`: maximal canonical tail superset generator `T_s`.
* `generateHeadsAndTailsWithOrder`, `generateHeadsAndTails`, `generateHeadsWithOrder`,
  `generateHeads`: generators for `P_s` and `H_s` (for any color ordering `ord` or `<`).

## Main results

* `computableInPolyTime_dominatingP4s`, `computableInPolyTime_generateHeadsSupWithOrder`,
  `computableInPolyTime_generateHeadsSup`, `computableInPolyTime_generateTails`,
  `computableInPolyTime_generateHeadsAndTailsWithOrder`,
  `computableInPolyTime_generateHeadsAndTails`, `computableInPolyTime_generateHeadsWithOrder`,
  `computableInPolyTime_generateHeads`: uniform polynomial-time computability certificates.
* `length_buildTailRec`, `buildTailRec_getElem`, `mem_generateTails_iff`,
  `mem_generateHeadsSupWithOrder_iff`, `mem_generateHeadsSup_iff`,
  `mem_generateHeadsAndTailsWithOrder_iff`, `mem_generateHeadsAndTails_iff`,
  `mem_generateHeadsWithOrder_iff`, `mem_generateHeads_iff`:
  semantic characterizations for Section 5 correctness proofs.
-/

public section

namespace Papers.arxiv_2602_00690

open SimpleGraph Cslib.Complexity Turing.MultiTapeTM

/-! ### Fixed-depth tuple enumeration and dominating `P₄`s -/

section FixedTupleEnum

/-- All `k`-tuples of elements drawn from `l`. -/
def listPow : ℕ → List ℕ → List (List ℕ)
  | 0, _ => [[]]
  | k + 1, l => l.flatMap fun x ↦ (listPow k l).map fun xs ↦ x :: xs

/-- Membership characterization of `listPow`. -/
theorem mem_listPow_iff {k : ℕ} {l xs : List ℕ} :
    xs ∈ listPow k l ↔ xs.length = k ∧ ∀ x ∈ xs, x ∈ l := by
  induction k generalizing xs with
  | zero =>
    simp only [listPow, List.mem_singleton]
    constructor
    · rintro rfl; simp
    · rintro ⟨hlen, _⟩; exact List.eq_nil_of_length_eq_zero hlen
  | succ k ih =>
    simp only [listPow, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨x, hxl, ys, hys, rfl⟩
      obtain ⟨hylen, hysub⟩ := ih.mp hys
      refine ⟨by simp [hylen], fun z hz ↦ ?_⟩
      rcases List.mem_cons.mp hz with rfl | hzy
      · exact hxl
      · exact hysub z hzy
    · rintro ⟨hlen, hsub⟩
      cases xs with
      | nil => simp at hlen
      | cons x ys =>
        refine ⟨x, hsub x List.mem_cons_self, ys, ih.mpr ⟨by simpa using hlen,
          fun z hz ↦ hsub z (List.mem_cons_of_mem x hz)⟩, rfl⟩

/-- For every fixed constant `k`, `listPow k` is polynomial-time. -/
theorem computableInPolyTime_listPow (k : ℕ) :
    ComputableInPolyTime (listPow k) (encList encNat) (encList (encList encNat)) := by
  induction k with
  | zero =>
    exact ComputableInPolyTime.const [[]]
  | succ k ih =>
    change ComputableInPolyTime
      (fun l : List ℕ ↦ l.flatMap fun x ↦ (listPow k l).map fun xs ↦ x :: xs)
      (encList encNat) (encList (encList encNat))
    refine ComputableInPolyTime.flatMapWithInput ComputableInPolyTime.id' ?_
    let encP := encPair (encList encNat) encNat
    have hrec : ComputableInPolyTime (fun p : List ℕ × ℕ ↦ listPow k p.1)
        encP (encList (encList encNat)) :=
      ih.comp (ComputableInPolyTime.fst (encList encNat) encNat)
    refine ComputableInPolyTime.mapWithInput hrec ?_
    exact ComputableInPolyTime.cons'
      ((ComputableInPolyTime.snd (encList encNat) encNat).comp
        (ComputableInPolyTime.fst encP (encList encNat)))
      (ComputableInPolyTime.snd encP (encList encNat))

/-- Bounded-depth tuple enumerator returning `listPow (min m 12) l` via a 13-way branch. -/
def listPowBounded12 (l : List ℕ) (m : ℕ) : List (List ℕ) :=
  if decide (m = 0) then listPow 0 l
  else if decide (m = 1) then listPow 1 l
  else if decide (m = 2) then listPow 2 l
  else if decide (m = 3) then listPow 3 l
  else if decide (m = 4) then listPow 4 l
  else if decide (m = 5) then listPow 5 l
  else if decide (m = 6) then listPow 6 l
  else if decide (m = 7) then listPow 7 l
  else if decide (m = 8) then listPow 8 l
  else if decide (m = 9) then listPow 9 l
  else if decide (m = 10) then listPow 10 l
  else if decide (m = 11) then listPow 11 l
  else listPow 12 l

/-- For any `m ≤ 12`, `listPowBounded12 l m = listPow m l`. -/
theorem listPowBounded12_eq (l : List ℕ) {m : ℕ} (hm : m ≤ 12) :
    listPowBounded12 l m = listPow m l := by
  unfold listPowBounded12
  interval_cases m <;> rfl

/-- `listPowBounded12` is uniformly polynomial-time with binary `m`. -/
theorem computableInPolyTime_listPowBounded12 :
    ComputableInPolyTime (fun p : List ℕ × ℕ ↦ listPowBounded12 p.1 p.2)
      (encPair (encList encNat) encNat) (encList (encList encNat)) := by
  unfold listPowBounded12
  let encP := encPair (encList encNat) encNat
  have hf : ∀ k : ℕ, ComputableInPolyTime (fun p : List ℕ × ℕ ↦ listPow k p.1)
      encP (encList (encList encNat)) :=
    fun k ↦ (computableInPolyTime_listPow k).comp (ComputableInPolyTime.fst (encList encNat) encNat)
  have heq : ∀ k : ℕ, ComputableInPolyTime (fun p : List ℕ × ℕ ↦ decide (p.2 = k)) encP encBool :=
    fun k ↦ ComputableInPolyTime.decide_eq'
      (ComputableInPolyTime.snd (encList encNat) encNat) (ComputableInPolyTime.const k)
  exact ComputableInPolyTime.ite' (heq 0) (hf 0)
    (ComputableInPolyTime.ite' (heq 1) (hf 1)
      (ComputableInPolyTime.ite' (heq 2) (hf 2)
        (ComputableInPolyTime.ite' (heq 3) (hf 3)
          (ComputableInPolyTime.ite' (heq 4) (hf 4)
            (ComputableInPolyTime.ite' (heq 5) (hf 5)
              (ComputableInPolyTime.ite' (heq 6) (hf 6)
                (ComputableInPolyTime.ite' (heq 7) (hf 7)
                  (ComputableInPolyTime.ite' (heq 8) (hf 8)
                    (ComputableInPolyTime.ite' (heq 9) (hf 9)
                      (ComputableInPolyTime.ite' (heq 10) (hf 10)
                        (ComputableInPolyTime.ite' (heq 11) (hf 11) (hf 12))))))))))))

/-- Compositional polynomial-time rule for `listPowBounded12`. -/
theorem computableInPolyTime_listPowBounded12_comp {γ : Type} {enc : γ ↪ List Bool}
    {l : γ → List ℕ} {m : γ → ℕ}
    (hl : ComputableInPolyTime l enc (encList encNat))
    (hm : ComputableInPolyTime m enc encNat) :
    ComputableInPolyTime (fun x ↦ listPowBounded12 (l x) (m x)) enc (encList (encList encNat)) := by
  have hp := ComputableInPolyTime.pair (enc := encPair (encList encNat) encNat) hl hm
  have hc := computableInPolyTime_listPowBounded12.comp' hp
  exact hc

/-- Polynomial-time list of all 4-vertex sequences `[a, b, c, d]` inducing a dominating `P₄`
in `G`. -/
def dominatingP4s (G : Cslib.Complexity.Graph) : List (List ℕ) :=
  (listPow 4 G.distinctVertices).filter fun L ↦
    isInducedP4TupleBool G (L.getD 0 0) (L.getD 1 0) (L.getD 2 0) (L.getD 3 0) &&
      isDominatingListBool G L

/-- Every list `L ∈ dominatingP4s G` represents a dominating induced `P₄` of `G.induced`. -/
theorem isInducedP4_and_dominating_of_mem_dominatingP4s {G : Cslib.Complexity.Graph}
    {L : List ℕ} (hL : L ∈ dominatingP4s G) :
    (∀ v ∈ L, v ∈ G.vertices) ∧
      IsInducedP4 G.induced {v | v.1 ∈ L} ∧
      G.induced.IsDominatingSet {v | v.1 ∈ L} := by
  unfold dominatingP4s at hL
  obtain ⟨hpow, hpred⟩ := List.mem_filter.mp hL
  obtain ⟨hlen, hsub⟩ := mem_listPow_iff.mp hpow
  rw [Bool.and_eq_true] at hpred
  have hsubG : ∀ v ∈ L, v ∈ G.vertices :=
    fun v hv ↦ G.mem_distinctVertices.mp (hsub v hv)
  have hL4 : ∃ a b c d, L = [a, b, c, d] := by
    rcases L with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩
    · simp at hlen
    · simp at hlen
    · simp at hlen
    · simp at hlen
    · exact ⟨a, b, c, d, rfl⟩
    · simp at hlen
  obtain ⟨a, b, c, d, rfl⟩ := hL4
  have ha : a ∈ G.vertices := hsubG a (by simp)
  have hb : b ∈ G.vertices := hsubG b (by simp)
  have hc : c ∈ G.vertices := hsubG c (by simp)
  have hd : d ∈ G.vertices := hsubG d (by simp)
  have hp4_bool : isInducedP4TupleBool G a b c d = true := by simpa using hpred.1
  have hp4 := isInducedP4_of_isInducedP4TupleBool (a := ⟨a, ha⟩) (b := ⟨b, hb⟩)
    (c := ⟨c, hc⟩) (d := ⟨d, hd⟩) hp4_bool
  have hdom := (isDominatingListBool_eq_true_iff hsubG).mp hpred.2
  exact ⟨hsubG, hp4, hdom⟩

/-- Every dominating induced `P₄` `D` of `G.induced` is represented by some `L ∈ dominatingP4s G`.
-/
theorem exists_mem_dominatingP4s_of_isInducedP4 {G : Cslib.Complexity.Graph}
    {D : Set {x // x ∈ G.vertices}} (hP4 : IsInducedP4 G.induced D)
    (hdom : G.induced.IsDominatingSet D) :
    ∃ L ∈ dominatingP4s G, {v | v.1 ∈ L} = D := by
  obtain ⟨e⟩ := isInducedP4_iff.mp hP4
  let a : {x // x ∈ G.vertices} := (e 0).1
  let b : {x // x ∈ G.vertices} := (e 1).1
  let c : {x // x ∈ G.vertices} := (e 2).1
  let d : {x // x ∈ G.vertices} := (e 3).1
  let L : List ℕ := [a.1, b.1, c.1, d.1]
  have hset : ({v : {x // x ∈ G.vertices} | v.1 ∈ L} : Set {x // x ∈ G.vertices}) = D := by
    ext v
    simp only [Set.mem_ofPred_eq, L, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (h | h | h | h)
      · exact Subtype.ext h ▸ (e 0).2
      · exact Subtype.ext h ▸ (e 1).2
      · exact Subtype.ext h ▸ (e 2).2
      · exact Subtype.ext h ▸ (e 3).2
    · intro hv
      obtain ⟨i, hi⟩ := e.surjective ⟨v, hv⟩
      have hval : (e i).1.1 = v.1 := congrArg (fun z : D ↦ z.1.1) hi
      fin_cases i
      · exact Or.inl hval.symm
      · exact Or.inr (Or.inl hval.symm)
      · exact Or.inr (Or.inr (Or.inl hval.symm))
      · exact Or.inr (Or.inr (Or.inr hval.symm))
  have hadj : ∀ i j : Fin 4, G.induced.Adj (e i).1 (e j).1 ↔ (pathGraph 4).Adj i j := by
    intro i j
    exact e.map_rel_iff' (a := i) (b := j)
  have hp4_bool : isInducedP4TupleBool G a.1 b.1 c.1 d.1 = true := by
    rw [isInducedP4TupleBool_eq_true_iff]
    refine ⟨(hadj 0 1).mpr (by simp [pathGraph_adj]),
      (hadj 1 2).mpr (by simp [pathGraph_adj]),
      (hadj 2 3).mpr (by simp [pathGraph_adj]),
      fun h ↦ by have := (hadj 0 2).mp h; simp [pathGraph_adj] at this,
      fun h ↦ by have := (hadj 0 3).mp h; simp [pathGraph_adj] at this,
      fun h ↦ by have := (hadj 1 3).mp h; simp [pathGraph_adj] at this⟩
  have hLsub : ∀ v ∈ L, v ∈ G.vertices := by
    intro v hv
    simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact a.2
    · exact b.2
    · exact c.2
    · exact d.2
  have hdom_bool : isDominatingListBool G L = true :=
    (isDominatingListBool_eq_true_iff hLsub).mpr (hset.symm ▸ hdom)
  refine ⟨L, List.mem_filter.mpr ⟨mem_listPow_iff.mpr ⟨rfl,
    fun v hv ↦ G.mem_distinctVertices.mpr (hLsub v hv)⟩, ?_⟩, hset⟩
  simp [L, hp4_bool, hdom_bool]

/-- `dominatingP4s` is polynomial-time. -/
theorem computableInPolyTime_dominatingP4s :
    ComputableInPolyTime dominatingP4s encGraph (encList (encList encNat)) := by
  unfold dominatingP4s
  have hpow : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph ↦ listPow 4 G.distinctVertices)
      encGraph (encList (encList encNat)) :=
    (computableInPolyTime_listPow 4).comp Graph.computableInPolyTime_distinctVertices
  refine ComputableInPolyTime.filterWithInput hpow ?_
  let encP := encPair encGraph (encList encNat)
  have hG : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × List ℕ ↦ p.1) encP encGraph :=
    ComputableInPolyTime.fst encGraph (encList encNat)
  have hL : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × List ℕ ↦ p.2)
      encP (encList encNat) :=
    ComputableInPolyTime.snd encGraph (encList encNat)
  have hget : ∀ k : ℕ, ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × List ℕ ↦ p.2.getD k 0) encP encNat :=
    fun k ↦ ComputableInPolyTime.listGetDWithInput hL (ComputableInPolyTime.const k) 0
  have hp4 : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × List ℕ ↦
        isInducedP4TupleBool p.1 (p.2.getD 0 0) (p.2.getD 1 0) (p.2.getD 2 0) (p.2.getD 3 0))
      encP encBool :=
    computableInPolyTime_isInducedP4TupleBool_comp hG (hget 0) (hget 1) (hget 2) (hget 3)
  exact ComputableInPolyTime.bool_and' hp4 computableInPolyTime_isDominatingListBool

end FixedTupleEnum

/-! ### Canonical heads, maximal tails, and combined plan generators (Lemmas 10, 12, 13) -/

section CanonicalGenerators

/-- One canonical head stroke `(t⁻¹(col) ∪ D, col)` for hub `D`. -/
def buildHeadStroke (inst : PaintingInstance) (D : List ℕ) (col : ℕ) : EncodedStroke :=
  (inst.graph.distinctVertices.filter fun v ↦
    D.contains v || decide (templateColor inst v = col), col)

/-- Superset generator for `(12, ≺)`-canonical heads of length-`s` plans for any color ordering
`ord` of the template colors. -/
def generateHeadsSupWithOrder (inst : PaintingInstance) (ord : List ℕ) (s : ℕ) :
    List EncodedPlan :=
  let c := ord.length
  let p4s := dominatingP4s inst.graph
  if decide (s < c) || decide (c + 12 < s) then
    []
  else if decide (s ≤ 12) then
    if p4s.isEmpty then [] else [[]]
  else
    let r := c + 12 - s
    let hlen := s - 12
    p4s.flatMap fun D ↦
      (((listPowBounded12 ord r).map fun R ↦
          ord.filter fun col ↦ !(R.contains col)).filter fun F ↦
            decide (F.length = hlen)).map fun F ↦
              F.map (buildHeadStroke inst D)

/-- Superset generator for `(12, <)`-canonical heads of length-`s` plans (using template colors). -/
def generateHeadsSup (inst : PaintingInstance) (s : ℕ) : List EncodedPlan :=
  generateHeadsSupWithOrder inst (usedColorsSorted inst) s

/-- One backward BFS expansion step constructing a maximal tail stroke for `(color, seed)`. -/
def buildTailStep (inst : PaintingInstance) (p : ℕ × ℕ) (acc : EncodedPlan) : EncodedPlan :=
  let allowed := inst.graph.distinctVertices.filter fun u ↦
    decide (templateColor inst u = p.1) || acc.any fun σ ↦ σ.1.contains u
  (bfsVerts inst.graph allowed p.2, p.1) :: acc

/-- Fixed-depth (`≤ k`) backward tail builder from seed pairs `(color, vertex)`. -/
def buildTailRec (inst : PaintingInstance) : ℕ → List (ℕ × ℕ) → EncodedPlan
  | 0, _ => []
  | k + 1, pairs =>
    pairs.head?.elim [] fun p ↦ buildTailStep inst p (buildTailRec inst k (pairs.drop 1))

/-- Superset generator `T_s` of maximal `(12, ≺)`-canonical tails for length-`s` plans
(Lemma 12, `lem:tails`). -/
def generateTails (inst : PaintingInstance) (s : ℕ) : List EncodedPlan :=
  let m := if decide (s ≤ 12) then s else 12
  let cols := usedColorsSorted inst
  let V := inst.graph.distinctVertices
  (listPowBounded12 cols m).flatMap fun cs ↦
    (listPowBounded12 V m).map fun vs ↦
      buildTailRec inst 12 (cs.zip vs)

/-- Exact generator `P_s` of all maximal `(12, ≺)`-canonical plans of length `s` for any color
ordering `ord` of the template colors (Lemma 13, `lem:heads_and_tails`). -/
def generateHeadsAndTailsWithOrder (inst : PaintingInstance) (ord : List ℕ) (s : ℕ) :
    List EncodedPlan :=
  ((generateHeadsSupWithOrder inst ord s).flatMap fun H ↦
    (generateTails inst s).map fun T ↦ H ++ T).filter (isValidPlanBool inst)

/-- Exact generator `P_s` of all maximal `(12, <)`-canonical plans of length `s` using template
colors (Lemma 13, `lem:heads_and_tails`). -/
def generateHeadsAndTails (inst : PaintingInstance) (s : ℕ) : List EncodedPlan :=
  generateHeadsAndTailsWithOrder inst (usedColorsSorted inst) s

/-- Exact generator `H_s` of all `(12, ≺)`-canonical heads of length-`s` plans for any color
ordering `ord` of the template colors (Lemma 10, `lem:heads`). -/
def generateHeadsWithOrder (inst : PaintingInstance) (ord : List ℕ) (s : ℕ) :
    List EncodedPlan :=
  (generateHeadsAndTailsWithOrder inst ord s).map fun P ↦ P.take (P.length - 12)

/-- Exact generator `H_s` of all `(12, <)`-canonical heads of length-`s` plans using template
colors (Lemma 10, `lem:heads`). -/
def generateHeads (inst : PaintingInstance) (s : ℕ) : List EncodedPlan :=
  generateHeadsWithOrder inst (usedColorsSorted inst) s

/-- `buildHeadStroke` is uniformly polynomial-time. -/
private theorem computableInPolyTime_buildHeadStroke_comp {γ : Type} {enc : γ ↪ List Bool}
    {inst : γ → PaintingInstance} {D : γ → List ℕ} {col : γ → ℕ}
    (hinst : ComputableInPolyTime inst enc encPaintingInstance)
    (hD : ComputableInPolyTime D enc (encList encNat))
    (hcol : ComputableInPolyTime col enc encNat) :
    ComputableInPolyTime (fun x ↦ buildHeadStroke (inst x) (D x) (col x)) enc encEncodedStroke := by
  unfold buildHeadStroke
  have hV : ComputableInPolyTime (fun x ↦ (inst x).graph.distinctVertices) enc (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices.comp (encPaintingInstance_graph_polyTime hinst)
  have harea : ComputableInPolyTime
      (fun x ↦ (inst x).graph.distinctVertices.filter fun v ↦
        (D x).contains v || decide (templateColor (inst x) v = col x))
      enc (encList encNat) := by
    refine ComputableInPolyTime.filterWithInput hV ?_
    have h1 : ComputableInPolyTime (fun p : γ × ℕ ↦ (D p.1).contains p.2)
        (encPair enc encNat) encBool :=
      ComputableInPolyTime.contains (hD.comp (ComputableInPolyTime.fst enc encNat))
        (ComputableInPolyTime.snd enc encNat)
    have h2 : ComputableInPolyTime
        (fun p : γ × ℕ ↦ decide (templateColor (inst p.1) p.2 = col p.1))
        (encPair enc encNat) encBool :=
      ComputableInPolyTime.decide_eq'
        (computableInPolyTime_templateColor_comp (hinst.comp (ComputableInPolyTime.fst enc encNat))
          (ComputableInPolyTime.snd enc encNat))
        (hcol.comp (ComputableInPolyTime.fst enc encNat))
    exact ComputableInPolyTime.bool_or' h1 h2
  exact ComputableInPolyTime.pair (enc := encEncodedStroke) harea hcol

/-- `generateHeadsSupWithOrder` is uniformly polynomial-time in `(inst, ord, s)`. -/
theorem computableInPolyTime_generateHeadsSupWithOrder :
    ComputableInPolyTime
      (fun p : (PaintingInstance × List ℕ) × ℕ ↦ generateHeadsSupWithOrder p.1.1 p.1.2 p.2)
      (encPair (encPair encPaintingInstance (encList encNat)) encNat) encEncodedPlanList := by
  unfold generateHeadsSupWithOrder
  let encOrd := encPair encPaintingInstance (encList encNat)
  let encP := encPair encOrd encNat
  have hfst : ComputableInPolyTime (fun p : (PaintingInstance × List ℕ) × ℕ ↦ p.1) encP encOrd :=
    ComputableInPolyTime.fst encOrd encNat
  have hinst : ComputableInPolyTime (fun p : (PaintingInstance × List ℕ) × ℕ ↦ p.1.1)
      encP encPaintingInstance :=
    (ComputableInPolyTime.fst encPaintingInstance (encList encNat)).comp hfst
  have hcols : ComputableInPolyTime (fun p : (PaintingInstance × List ℕ) × ℕ ↦ p.1.2)
      encP (encList encNat) :=
    (ComputableInPolyTime.snd encPaintingInstance (encList encNat)).comp hfst
  have hs : ComputableInPolyTime (fun p : (PaintingInstance × List ℕ) × ℕ ↦ p.2) encP encNat :=
    ComputableInPolyTime.snd encOrd encNat
  have hG : ComputableInPolyTime (fun p : (PaintingInstance × List ℕ) × ℕ ↦ p.1.1.graph)
      encP encGraph :=
    encPaintingInstance_graph_polyTime hinst
  have hc : ComputableInPolyTime (fun p : (PaintingInstance × List ℕ) × ℕ ↦ p.1.2.length)
      encP encNat :=
    ComputableInPolyTime.unary_to_binary.comp ((ComputableInPolyTime.length_list encNat).comp hcols)
  have hp4s : ComputableInPolyTime
      (fun p : (PaintingInstance × List ℕ) × ℕ ↦ dominatingP4s p.1.1.graph)
      encP (encList (encList encNat)) :=
    computableInPolyTime_dominatingP4s.comp hG
  have hcond1 : ComputableInPolyTime
      (fun p : (PaintingInstance × List ℕ) × ℕ ↦
        decide (p.2 < p.1.2.length) || decide (p.1.2.length + 12 < p.2))
      encP encBool :=
    ComputableInPolyTime.bool_or'
      (ComputableInPolyTime.binary_lt' hs hc)
      (ComputableInPolyTime.binary_lt'
        (ComputableInPolyTime.binary_add' hc (ComputableInPolyTime.const 12)) hs)
  have hcond2 : ComputableInPolyTime
      (fun p : (PaintingInstance × List ℕ) × ℕ ↦ decide (p.2 ≤ 12)) encP encBool :=
    ComputableInPolyTime.binary_le' hs (ComputableInPolyTime.const 12)
  have hbranch2 : ComputableInPolyTime
      (fun p : (PaintingInstance × List ℕ) × ℕ ↦
        if (dominatingP4s p.1.1.graph).isEmpty then [] else [[]])
      encP encEncodedPlanList :=
    ComputableInPolyTime.ite'
      ((ComputableInPolyTime.listIsEmpty' (encList encNat)).comp hp4s)
      (ComputableInPolyTime.const []) (ComputableInPolyTime.const [[]])
  have hbranch3 : ComputableInPolyTime
      (fun p : (PaintingInstance × List ℕ) × ℕ ↦
        (dominatingP4s p.1.1.graph).flatMap fun D ↦
          (((listPowBounded12 p.1.2 (p.1.2.length + 12 - p.2)).map fun R ↦
              p.1.2.filter fun col ↦ !(R.contains col)).filter fun F ↦
                decide (F.length = p.2 - 12)).map fun F ↦
                  F.map (buildHeadStroke p.1.1 D))
      encP encEncodedPlanList := by
    refine ComputableInPolyTime.flatMapWithInput hp4s ?_
    let encQ := encPair encP (encList encNat)
    have hinstQ : ComputableInPolyTime
        (fun q : ((PaintingInstance × List ℕ) × ℕ) × List ℕ ↦ q.1.1.1)
        encQ encPaintingInstance :=
      hinst.comp (ComputableInPolyTime.fst encP (encList encNat))
    have hsQ : ComputableInPolyTime
        (fun q : ((PaintingInstance × List ℕ) × ℕ) × List ℕ ↦ q.1.2) encQ encNat :=
      hs.comp (ComputableInPolyTime.fst encP (encList encNat))
    have hcolsQ : ComputableInPolyTime
        (fun q : ((PaintingInstance × List ℕ) × ℕ) × List ℕ ↦ q.1.1.2)
        encQ (encList encNat) :=
      hcols.comp (ComputableInPolyTime.fst encP (encList encNat))
    have hcQ : ComputableInPolyTime
        (fun q : ((PaintingInstance × List ℕ) × ℕ) × List ℕ ↦ q.1.1.2.length)
        encQ encNat :=
      hc.comp (ComputableInPolyTime.fst encP (encList encNat))
    have hrQ : ComputableInPolyTime
        (fun q : ((PaintingInstance × List ℕ) × ℕ) × List ℕ ↦ q.1.1.2.length + 12 - q.1.2)
        encQ encNat :=
      ComputableInPolyTime.binary_sub'
        (ComputableInPolyTime.binary_add' hcQ (ComputableInPolyTime.const 12)) hsQ
    have hpowQ : ComputableInPolyTime
        (fun q : ((PaintingInstance × List ℕ) × ℕ) × List ℕ ↦
          listPowBounded12 q.1.1.2 (q.1.1.2.length + 12 - q.1.2))
        encQ (encList (encList encNat)) :=
      computableInPolyTime_listPowBounded12_comp hcolsQ hrQ
    have hmapF : ComputableInPolyTime
        (fun q : ((PaintingInstance × List ℕ) × ℕ) × List ℕ ↦
          (listPowBounded12 q.1.1.2 (q.1.1.2.length + 12 - q.1.2)).map fun R ↦
            q.1.1.2.filter fun col ↦ !(R.contains col))
        encQ (encList (encList encNat)) := by
      refine ComputableInPolyTime.mapWithInput hpowQ ?_
      let encR := encPair encQ (encList encNat)
      refine ComputableInPolyTime.filterWithInput
        (hcolsQ.comp (ComputableInPolyTime.fst encQ (encList encNat))) ?_
      exact ComputableInPolyTime.bool_not.comp
        (ComputableInPolyTime.contains
          ((ComputableInPolyTime.snd encQ (encList encNat)).comp
            (ComputableInPolyTime.fst encR encNat))
          (ComputableInPolyTime.snd encR encNat))
    have hfiltF : ComputableInPolyTime
        (fun q : ((PaintingInstance × List ℕ) × ℕ) × List ℕ ↦
          ((listPowBounded12 q.1.1.2 (q.1.1.2.length + 12 - q.1.2)).map fun R ↦
            q.1.1.2.filter fun col ↦ !(R.contains col)).filter fun F ↦
              decide (F.length = q.1.2 - 12))
        encQ (encList (encList encNat)) := by
      refine ComputableInPolyTime.filterWithInput hmapF ?_
      exact ComputableInPolyTime.decide_eq'
        (ComputableInPolyTime.unary_to_binary.comp
          ((ComputableInPolyTime.length_list encNat).comp
            (ComputableInPolyTime.snd encQ (encList encNat))))
        (ComputableInPolyTime.binary_sub'
          (hsQ.comp (ComputableInPolyTime.fst encQ (encList encNat)))
          (ComputableInPolyTime.const 12))
    refine ComputableInPolyTime.mapWithInput hfiltF ?_
    let encR := encPair encQ (encList encNat)
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.snd encQ (encList encNat)) ?_
    exact computableInPolyTime_buildHeadStroke_comp
      (hinstQ.comp ((ComputableInPolyTime.fst encQ (encList encNat)).comp
        (ComputableInPolyTime.fst encR encNat)))
      ((ComputableInPolyTime.snd encP (encList encNat)).comp
        ((ComputableInPolyTime.fst encQ (encList encNat)).comp
          (ComputableInPolyTime.fst encR encNat)))
      (ComputableInPolyTime.snd encR encNat)
  exact ComputableInPolyTime.ite' hcond1 (ComputableInPolyTime.const [])
    (ComputableInPolyTime.ite' hcond2 hbranch2 hbranch3)

/-- Helper specializing a `(inst, ord, s)` polynomial-time generator to `usedColorsSorted inst`. -/
private theorem computableInPolyTime_withUsedColors
    {f : (PaintingInstance × List ℕ) × ℕ → List EncodedPlan}
    (hf : ComputableInPolyTime (fun p : (PaintingInstance × List ℕ) × ℕ ↦ f p)
      (encPair (encPair encPaintingInstance (encList encNat)) encNat) encEncodedPlanList) :
    ComputableInPolyTime (fun p : PaintingInstance × ℕ ↦ f ((p.1, usedColorsSorted p.1), p.2))
      (encPair encPaintingInstance encNat) encEncodedPlanList := by
  have h1 : ComputableInPolyTime (fun p : PaintingInstance × ℕ ↦ (p.1, usedColorsSorted p.1))
      (encPair encPaintingInstance encNat) (encPair encPaintingInstance (encList encNat)) :=
    ComputableInPolyTime.pair (ComputableInPolyTime.fst encPaintingInstance encNat)
      (computableInPolyTime_usedColorsSorted.comp
        (ComputableInPolyTime.fst encPaintingInstance encNat))
  exact hf.comp'
    (ComputableInPolyTime.pair h1 (ComputableInPolyTime.snd encPaintingInstance encNat))

/-- `generateHeadsSup` is uniformly polynomial-time. -/
theorem computableInPolyTime_generateHeadsSup :
    ComputableInPolyTime (fun p : PaintingInstance × ℕ ↦ generateHeadsSup p.1 p.2)
      (encPair encPaintingInstance encNat) encEncodedPlanList :=
  computableInPolyTime_withUsedColors computableInPolyTime_generateHeadsSupWithOrder

/-- `buildTailStep` is uniformly polynomial-time. -/
private theorem computableInPolyTime_buildTailStep :
    ComputableInPolyTime
      (fun q : (PaintingInstance × (ℕ × ℕ)) × EncodedPlan ↦ buildTailStep q.1.1 q.1.2 q.2)
      (encPair (encPair encPaintingInstance (encPair encNat encNat)) encEncodedPlan)
      encEncodedPlan := by
  unfold buildTailStep
  let encA := encPair encPaintingInstance (encPair encNat encNat)
  let encQ := encPair encA encEncodedPlan
  have hinst : ComputableInPolyTime (fun q : (PaintingInstance × (ℕ × ℕ)) × EncodedPlan ↦ q.1.1)
      encQ encPaintingInstance :=
    (ComputableInPolyTime.fst encPaintingInstance (encPair encNat encNat)).comp
      (ComputableInPolyTime.fst encA encEncodedPlan)
  have hG : ComputableInPolyTime
      (fun q : (PaintingInstance × (ℕ × ℕ)) × EncodedPlan ↦ q.1.1.graph) encQ encGraph :=
    encPaintingInstance_graph_polyTime hinst
  have hV : ComputableInPolyTime
      (fun q : (PaintingInstance × (ℕ × ℕ)) × EncodedPlan ↦ q.1.1.graph.distinctVertices)
      encQ (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices.comp hG
  have hc : ComputableInPolyTime
      (fun q : (PaintingInstance × (ℕ × ℕ)) × EncodedPlan ↦ q.1.2.1) encQ encNat :=
    (ComputableInPolyTime.fst encNat encNat).comp
      ((ComputableInPolyTime.snd encPaintingInstance (encPair encNat encNat)).comp
        (ComputableInPolyTime.fst encA encEncodedPlan))
  have hv : ComputableInPolyTime
      (fun q : (PaintingInstance × (ℕ × ℕ)) × EncodedPlan ↦ q.1.2.2) encQ encNat :=
    (ComputableInPolyTime.snd encNat encNat).comp
      ((ComputableInPolyTime.snd encPaintingInstance (encPair encNat encNat)).comp
        (ComputableInPolyTime.fst encA encEncodedPlan))
  have hacc : ComputableInPolyTime
      (fun q : (PaintingInstance × (ℕ × ℕ)) × EncodedPlan ↦ q.2) encQ encEncodedPlan :=
    ComputableInPolyTime.snd encA encEncodedPlan
  have hallow : ComputableInPolyTime
      (fun q : (PaintingInstance × (ℕ × ℕ)) × EncodedPlan ↦
        q.1.1.graph.distinctVertices.filter fun u ↦
          decide (templateColor q.1.1 u = q.1.2.1) || q.2.any fun σ ↦ σ.1.contains u)
      encQ (encList encNat) := by
    refine ComputableInPolyTime.filterWithInput hV ?_
    let encR := encPair encQ encNat
    have h1 : ComputableInPolyTime
        (fun r : ((PaintingInstance × (ℕ × ℕ)) × EncodedPlan) × ℕ ↦
          decide (templateColor r.1.1.1 r.2 = r.1.1.2.1))
        encR encBool :=
      ComputableInPolyTime.decide_eq'
        (computableInPolyTime_templateColor_comp
          (hinst.comp (ComputableInPolyTime.fst encQ encNat))
          (ComputableInPolyTime.snd encQ encNat))
        (hc.comp (ComputableInPolyTime.fst encQ encNat))
    have h2 : ComputableInPolyTime
        (fun r : ((PaintingInstance × (ℕ × ℕ)) × EncodedPlan) × ℕ ↦
          r.1.2.any fun σ ↦ σ.1.contains r.2)
        encR encBool :=
      ComputableInPolyTime.anyWithInput (hacc.comp (ComputableInPolyTime.fst encQ encNat))
        (ComputableInPolyTime.contains
          ((ComputableInPolyTime.fst (encList encNat) encNat).comp
            (ComputableInPolyTime.snd encR encEncodedStroke))
          ((ComputableInPolyTime.snd encQ encNat).comp
            (ComputableInPolyTime.fst encR encEncodedStroke)))
    exact ComputableInPolyTime.bool_or' h1 h2
  have harea : ComputableInPolyTime
      (fun q : (PaintingInstance × (ℕ × ℕ)) × EncodedPlan ↦
        bfsVerts q.1.1.graph
          (q.1.1.graph.distinctVertices.filter fun u ↦
            decide (templateColor q.1.1 u = q.1.2.1) || q.2.any fun σ ↦ σ.1.contains u)
          q.1.2.2)
      encQ (encList encNat) :=
    computableInPolyTime_bfsVerts_comp hG hallow hv
  exact ComputableInPolyTime.cons'
    (ComputableInPolyTime.pair (enc := encEncodedStroke) harea hc) hacc

/-- For every fixed constant `k`, `buildTailRec _ k _` is uniformly polynomial-time. -/
private theorem computableInPolyTime_buildTailRec (k : ℕ) :
    ComputableInPolyTime
      (fun p : PaintingInstance × List (ℕ × ℕ) ↦ buildTailRec p.1 k p.2)
      (encPair encPaintingInstance (encList (encPair encNat encNat))) encEncodedPlan := by
  induction k with
  | zero =>
    exact ComputableInPolyTime.const []
  | succ k ih =>
    unfold buildTailRec
    let encPairNN := encPair encNat encNat
    let encP := encPair encPaintingInstance (encList encPairNN)
    have hhead : ComputableInPolyTime
        (fun p : PaintingInstance × List (ℕ × ℕ) ↦ p.2.head?)
        encP (encOption encPairNN) :=
      (ComputableInPolyTime.head? encPairNN).comp
        (ComputableInPolyTime.snd encPaintingInstance (encList encPairNN))
    refine ComputableInPolyTime.optionElimWithInput hhead (ComputableInPolyTime.const []) ?_
    let encQ := encPair encP encPairNN
    have hinst : ComputableInPolyTime
        (fun q : (PaintingInstance × List (ℕ × ℕ)) × (ℕ × ℕ) ↦ q.1.1) encQ encPaintingInstance :=
      (ComputableInPolyTime.fst encPaintingInstance (encList encPairNN)).comp
        (ComputableInPolyTime.fst encP encPairNN)
    have hdrop : ComputableInPolyTime
        (fun q : (PaintingInstance × List (ℕ × ℕ)) × (ℕ × ℕ) ↦ q.1.2.drop 1)
        encQ (encList encPairNN) :=
      ComputableInPolyTime.listDropWithInput
        ((ComputableInPolyTime.snd encPaintingInstance (encList encPairNN)).comp
          (ComputableInPolyTime.fst encP encPairNN))
        (ComputableInPolyTime.const 1)
    have hpair_rec := ComputableInPolyTime.pair
      (enc := encPair encPaintingInstance (encList encPairNN)) hinst hdrop
    have hrec := ih.comp' hpair_rec
    have h1 := ComputableInPolyTime.pair
      (enc := encPair encPaintingInstance encPairNN) hinst
      (ComputableInPolyTime.snd encP encPairNN)
    have h2 := ComputableInPolyTime.pair
      (enc := encPair (encPair encPaintingInstance encPairNN) encEncodedPlan) h1 hrec
    have h3 := computableInPolyTime_buildTailStep.comp' h2
    exact h3

/-- `generateTails` is uniformly polynomial-time. -/
theorem computableInPolyTime_generateTails :
    ComputableInPolyTime (fun p : PaintingInstance × ℕ ↦ generateTails p.1 p.2)
      (encPair encPaintingInstance encNat) encEncodedPlanList := by
  unfold generateTails
  let encP := encPair encPaintingInstance encNat
  have hinst : ComputableInPolyTime (fun p : PaintingInstance × ℕ ↦ p.1)
      encP encPaintingInstance :=
    ComputableInPolyTime.fst encPaintingInstance encNat
  have hs : ComputableInPolyTime (fun p : PaintingInstance × ℕ ↦ p.2) encP encNat :=
    ComputableInPolyTime.snd encPaintingInstance encNat
  have hm : ComputableInPolyTime
      (fun p : PaintingInstance × ℕ ↦ if decide (p.2 ≤ 12) then p.2 else 12) encP encNat :=
    ComputableInPolyTime.ite'
      (ComputableInPolyTime.binary_le' hs (ComputableInPolyTime.const 12))
      hs (ComputableInPolyTime.const 12)
  have hcols : ComputableInPolyTime (fun p : PaintingInstance × ℕ ↦ usedColorsSorted p.1)
      encP (encList encNat) :=
    computableInPolyTime_usedColorsSorted.comp hinst
  have hV : ComputableInPolyTime (fun p : PaintingInstance × ℕ ↦ p.1.graph.distinctVertices)
      encP (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices.comp (encPaintingInstance_graph_polyTime hinst)
  have hcsList : ComputableInPolyTime
      (fun p : PaintingInstance × ℕ ↦
        listPowBounded12 (usedColorsSorted p.1) (if decide (p.2 ≤ 12) then p.2 else 12))
      encP (encList (encList encNat)) :=
    computableInPolyTime_listPowBounded12_comp hcols hm
  refine ComputableInPolyTime.flatMapWithInput hcsList ?_
  let encQ := encPair encP (encList encNat)
  have hvsList : ComputableInPolyTime
      (fun q : (PaintingInstance × ℕ) × List ℕ ↦
        listPowBounded12 q.1.1.graph.distinctVertices (if decide (q.1.2 ≤ 12) then q.1.2 else 12))
      encQ (encList (encList encNat)) :=
    computableInPolyTime_listPowBounded12_comp
      (hV.comp (ComputableInPolyTime.fst encP (encList encNat)))
      (hm.comp (ComputableInPolyTime.fst encP (encList encNat)))
  refine ComputableInPolyTime.mapWithInput hvsList ?_
  let encR := encPair encQ (encList encNat)
  have hinstR : ComputableInPolyTime
      (fun r : ((PaintingInstance × ℕ) × List ℕ) × List ℕ ↦ r.1.1.1) encR encPaintingInstance :=
    hinst.comp ((ComputableInPolyTime.fst encP (encList encNat)).comp
      (ComputableInPolyTime.fst encQ (encList encNat)))
  have hzipR : ComputableInPolyTime
      (fun r : ((PaintingInstance × ℕ) × List ℕ) × List ℕ ↦ r.1.2.zip r.2)
      encR (encList (encPair encNat encNat)) :=
    (ComputableInPolyTime.zip encNat encNat).comp'
      (ComputableInPolyTime.pair (enc := encPair (encList encNat) (encList encNat))
        ((ComputableInPolyTime.snd encP (encList encNat)).comp
          (ComputableInPolyTime.fst encQ (encList encNat)))
        (ComputableInPolyTime.snd encQ (encList encNat)))
  exact (computableInPolyTime_buildTailRec 12).comp'
    (ComputableInPolyTime.pair
      (enc := encPair encPaintingInstance (encList (encPair encNat encNat))) hinstR hzipR)

/-- `generateHeadsAndTailsWithOrder` is uniformly polynomial-time in `(inst, ord, s)`. -/
theorem computableInPolyTime_generateHeadsAndTailsWithOrder :
    ComputableInPolyTime
      (fun p : (PaintingInstance × List ℕ) × ℕ ↦ generateHeadsAndTailsWithOrder p.1.1 p.1.2 p.2)
      (encPair (encPair encPaintingInstance (encList encNat)) encNat) encEncodedPlanList := by
  unfold generateHeadsAndTailsWithOrder
  let encOrd := encPair encPaintingInstance (encList encNat)
  let encP := encPair encOrd encNat
  have hfst : ComputableInPolyTime (fun p : (PaintingInstance × List ℕ) × ℕ ↦ p.1) encP encOrd :=
    ComputableInPolyTime.fst encOrd encNat
  have hinst : ComputableInPolyTime (fun p : (PaintingInstance × List ℕ) × ℕ ↦ p.1.1)
      encP encPaintingInstance :=
    (ComputableInPolyTime.fst encPaintingInstance (encList encNat)).comp hfst
  have hs : ComputableInPolyTime (fun p : (PaintingInstance × List ℕ) × ℕ ↦ p.2) encP encNat :=
    ComputableInPolyTime.snd encOrd encNat
  have hcomb : ComputableInPolyTime
      (fun p : (PaintingInstance × List ℕ) × ℕ ↦
        (generateHeadsSupWithOrder p.1.1 p.1.2 p.2).flatMap fun H ↦
          (generateTails p.1.1 p.2).map fun T ↦ H ++ T)
      encP encEncodedPlanList := by
    refine ComputableInPolyTime.flatMapWithInput computableInPolyTime_generateHeadsSupWithOrder ?_
    let encQ := encPair encP encEncodedPlan
    have htails : ComputableInPolyTime
        (fun q : ((PaintingInstance × List ℕ) × ℕ) × EncodedPlan ↦
          generateTails q.1.1.1 q.1.2)
        encQ encEncodedPlanList :=
      computableInPolyTime_generateTails.comp'
        (ComputableInPolyTime.pair
          (hinst.comp (ComputableInPolyTime.fst encP encEncodedPlan))
          (hs.comp (ComputableInPolyTime.fst encP encEncodedPlan)))
    refine ComputableInPolyTime.mapWithInput htails ?_
    exact ComputableInPolyTime.listAppend'
      ((ComputableInPolyTime.snd encP encEncodedPlan).comp
        (ComputableInPolyTime.fst encQ encEncodedPlan))
      (ComputableInPolyTime.snd encQ encEncodedPlan)
  exact ComputableInPolyTime.filterWithInput hcomb
    (computableInPolyTime_isValidPlanBool_comp
      (hinst.comp (ComputableInPolyTime.fst encP encEncodedPlan))
      (ComputableInPolyTime.snd encP encEncodedPlan))

/-- `generateHeadsAndTails` is uniformly polynomial-time. -/
theorem computableInPolyTime_generateHeadsAndTails :
    ComputableInPolyTime (fun p : PaintingInstance × ℕ ↦ generateHeadsAndTails p.1 p.2)
      (encPair encPaintingInstance encNat) encEncodedPlanList :=
  computableInPolyTime_withUsedColors computableInPolyTime_generateHeadsAndTailsWithOrder

/-- `generateHeadsWithOrder` is uniformly polynomial-time in `(inst, ord, s)`. -/
theorem computableInPolyTime_generateHeadsWithOrder :
    ComputableInPolyTime
      (fun p : (PaintingInstance × List ℕ) × ℕ ↦ generateHeadsWithOrder p.1.1 p.1.2 p.2)
      (encPair (encPair encPaintingInstance (encList encNat)) encNat) encEncodedPlanList := by
  unfold generateHeadsWithOrder
  let encOrd := encPair encPaintingInstance (encList encNat)
  let encP := encPair encOrd encNat
  refine ComputableInPolyTime.mapWithInput computableInPolyTime_generateHeadsAndTailsWithOrder ?_
  let encQ := encPair encP encEncodedPlan
  have hlen : ComputableInPolyTime
      (fun q : ((PaintingInstance × List ℕ) × ℕ) × EncodedPlan ↦ q.2.length - 12)
      encQ encUnary :=
    ComputableInPolyTime.unary_sub'
      ((ComputableInPolyTime.length_list encEncodedStroke).comp
        (ComputableInPolyTime.snd encP encEncodedPlan))
      (ComputableInPolyTime.const 12)
  exact ComputableInPolyTime.listTakeWithInput (ComputableInPolyTime.snd encP encEncodedPlan) hlen

/-- `generateHeads` is uniformly polynomial-time. -/
theorem computableInPolyTime_generateHeads :
    ComputableInPolyTime (fun p : PaintingInstance × ℕ ↦ generateHeads p.1 p.2)
      (encPair encPaintingInstance encNat) encEncodedPlanList :=
  computableInPolyTime_withUsedColors computableInPolyTime_generateHeadsWithOrder

/-! ### Semantic characterizations of the generators -/

/-- Exact length of `buildTailRec` when `pairs.length ≤ k`. -/
theorem length_buildTailRec {inst : PaintingInstance} :
    ∀ {k : ℕ} {pairs : List (ℕ × ℕ)}, pairs.length ≤ k →
      (buildTailRec inst k pairs).length = pairs.length := by
  intro k
  induction k with
  | zero =>
    intro pairs hlen
    cases pairs with
    | nil => rfl
    | cons _ _ => simp at hlen
  | succ k ih =>
    intro pairs hlen
    cases pairs with
    | nil => rfl
    | cons p ps =>
      simp only [buildTailRec, List.head?_cons, Option.elim_some, List.drop_succ_cons,
        List.drop_zero, buildTailStep, List.length_cons]
      exact congrArg (· + 1) (ih (by simpa using hlen))

/-- Exact characterization of stroke `j` of `buildTailRec inst k pairs` (for `pairs.length ≤ k`). -/
theorem buildTailRec_getElem {inst : PaintingInstance} :
    ∀ {k : ℕ} {pairs : List (ℕ × ℕ)} (hlen : pairs.length ≤ k) (j : ℕ) (hj : j < pairs.length),
      let T := buildTailRec inst k pairs
      (T[j]'(by rw [length_buildTailRec hlen]; exact hj)).2 = pairs[j].1 ∧
        (T[j]'(by rw [length_buildTailRec hlen]; exact hj)).1 =
          bfsVerts inst.graph
            (inst.graph.distinctVertices.filter fun u ↦
              decide (templateColor inst u = pairs[j].1) ||
                (T.drop (j + 1)).any fun σ ↦ σ.1.contains u)
            pairs[j].2 := by
  intro k
  induction k with
  | zero =>
    intro pairs hlen j hj
    omega
  | succ k ih =>
    intro pairs hlen j hj
    cases pairs with
    | nil => simp at hj
    | cons p ps =>
      have hps_len : ps.length ≤ k := by simpa using hlen
      have hT_eq : buildTailRec inst (k + 1) (p :: ps) =
          buildTailStep inst p (buildTailRec inst k ps) := rfl
      cases j with
      | zero =>
        simp only [hT_eq, buildTailStep, List.getElem_cons_zero, List.drop_succ_cons,
          List.drop_zero, true_and]
      | succ j' =>
        have hj' : j' < ps.length := by simpa using hj
        obtain ⟨hcol, harea⟩ := ih hps_len j' hj'
        simpa only [hT_eq, buildTailStep, List.getElem_cons_succ, List.drop_succ_cons] using
          ⟨hcol, harea⟩

/-- Decoded stroke of `buildHeadStroke inst D col`. -/
theorem decodeStroke_buildHeadStroke (inst : PaintingInstance) (D : List ℕ) (col : ℕ) :
    decodeStroke inst.graph (buildHeadStroke inst D col) =
      ⟨inst.template ⁻¹' {col} ∪ {v | v.1 ∈ D}, col⟩ := by
  unfold buildHeadStroke
  ext v
  · simp only [decodeStroke_area, Set.mem_ofPred_eq, List.mem_filter,
      inst.graph.mem_distinctVertices.mpr v.2, true_and, Bool.or_eq_true, List.contains_iff_mem,
      decide_eq_true_eq, templateColor_eq_template inst v, Set.mem_union, Set.mem_preimage,
      Set.mem_singleton_iff, or_comm]
  · exact decodeStroke_color _ _

/-- Membership characterization of `generateTails`. -/
theorem mem_generateTails_iff {inst : PaintingInstance} {s : ℕ} {T : EncodedPlan} :
    T ∈ generateTails inst s ↔
      ∃ cs ∈ listPow (min s 12) (usedColorsSorted inst),
      ∃ vs ∈ listPow (min s 12) inst.graph.distinctVertices,
        buildTailRec inst 12 (cs.zip vs) = T := by
  unfold generateTails
  dsimp only
  have hm_eq : (if decide (s ≤ 12) then s else 12) = min s 12 := by
    by_cases h : s ≤ 12 <;> simp [h]; omega
  rw [hm_eq, listPowBounded12_eq _ (Nat.min_le_right s 12),
    listPowBounded12_eq _ (Nat.min_le_right s 12), List.mem_flatMap]
  simp only [List.mem_map]

/-- Membership characterization of `generateHeadsSupWithOrder`. -/
theorem mem_generateHeadsSupWithOrder_iff {inst : PaintingInstance} {ord : List ℕ} {s : ℕ}
    {H : EncodedPlan} :
    H ∈ generateHeadsSupWithOrder inst ord s ↔
      let c := ord.length
      c ≤ s ∧ s ≤ c + 12 ∧
        ((s ≤ 12 ∧ dominatingP4s inst.graph ≠ [] ∧ H = []) ∨
          (12 < s ∧ ∃ D ∈ dominatingP4s inst.graph,
            ∃ R ∈ listPow (c + 12 - s) ord,
              let F := ord.filter fun col ↦ !(R.contains col)
              F.length = s - 12 ∧ F.map (buildHeadStroke inst D) = H)) := by
  unfold generateHeadsSupWithOrder
  dsimp only
  set c := ord.length
  by_cases hout : s < c ∨ c + 12 < s
  · have hcond : (decide (s < c) || decide (c + 12 < s)) = true := by
      rcases hout with h | h <;> simp [h]
    simp only [hcond, ↓reduceIte, List.not_mem_nil, false_iff]
    omega
  · have hsc : c ≤ s := by omega
    have hsc12 : s ≤ c + 12 := by omega
    have hcond : (decide (s < c) || decide (c + 12 < s)) = false := by
      simp [show ¬ s < c by omega, show ¬ c + 12 < s by omega]
    simp only [hcond, Bool.false_eq_true, ↓reduceIte, hsc, hsc12, true_and]
    by_cases hs12 : s ≤ 12
    · simp only [hs12, decide_true, ↓reduceIte, true_and, show ¬ 12 < s by omega, false_and,
        or_false]
      cases hp : dominatingP4s inst.graph with
      | nil => simp
      | cons L Ls =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.mem_singleton,
          ne_eq, reduceCtorEq, not_false_eq_true, true_and]
    · have hgt12 : 12 < s := by omega
      simp only [hs12, decide_false, Bool.false_eq_true, ↓reduceIte, false_and, false_or, hgt12,
        true_and, listPowBounded12_eq _ (by omega : c + 12 - s ≤ 12), List.mem_flatMap,
        List.mem_map, List.mem_filter, decide_eq_true_eq]
      constructor
      · rintro ⟨D, hD, F, ⟨⟨R, hR, rfl⟩, hFlen⟩, rfl⟩
        exact ⟨D, hD, R, hR, hFlen, rfl⟩
      · rintro ⟨D, hD, R, hR, hFlen, rfl⟩
        exact ⟨D, hD, _, ⟨⟨R, hR, rfl⟩, hFlen⟩, rfl⟩

/-- Membership characterization of `generateHeadsSup`. -/
theorem mem_generateHeadsSup_iff {inst : PaintingInstance} {s : ℕ} {H : EncodedPlan} :
    H ∈ generateHeadsSup inst s ↔
      let cols := usedColorsSorted inst
      let c := cols.length
      c ≤ s ∧ s ≤ c + 12 ∧
        ((s ≤ 12 ∧ dominatingP4s inst.graph ≠ [] ∧ H = []) ∨
          (12 < s ∧ ∃ D ∈ dominatingP4s inst.graph,
            ∃ R ∈ listPow (c + 12 - s) cols,
              let F := cols.filter fun col ↦ !(R.contains col)
              F.length = s - 12 ∧ F.map (buildHeadStroke inst D) = H)) :=
  mem_generateHeadsSupWithOrder_iff

/-- Membership characterization of `generateHeadsAndTailsWithOrder`. -/
theorem mem_generateHeadsAndTailsWithOrder_iff {inst : PaintingInstance} {ord : List ℕ} {s : ℕ}
    {P : EncodedPlan} :
    P ∈ generateHeadsAndTailsWithOrder inst ord s ↔
      (∃ H ∈ generateHeadsSupWithOrder inst ord s, ∃ T ∈ generateTails inst s, H ++ T = P) ∧
        isValidPlanBool inst P = true := by
  unfold generateHeadsAndTailsWithOrder
  simp only [List.mem_filter, List.mem_flatMap, List.mem_map]

/-- `generateHeadsAndTails` specializes `generateHeadsAndTailsWithOrder` to `usedColorsSorted`. -/
theorem generateHeadsAndTails_eq (inst : PaintingInstance) (s : ℕ) :
    generateHeadsAndTails inst s =
      generateHeadsAndTailsWithOrder inst (usedColorsSorted inst) s := by rfl

/-- Membership characterization of `generateHeadsAndTails`. -/
theorem mem_generateHeadsAndTails_iff {inst : PaintingInstance} {s : ℕ} {P : EncodedPlan} :
    P ∈ generateHeadsAndTails inst s ↔
      (∃ H ∈ generateHeadsSup inst s, ∃ T ∈ generateTails inst s, H ++ T = P) ∧
        isValidPlanBool inst P = true :=
  mem_generateHeadsAndTailsWithOrder_iff

/-- Membership characterization of `generateHeadsWithOrder`. -/
theorem mem_generateHeadsWithOrder_iff {inst : PaintingInstance} {ord : List ℕ} {s : ℕ}
    {H : EncodedPlan} :
    H ∈ generateHeadsWithOrder inst ord s ↔
      ∃ P ∈ generateHeadsAndTailsWithOrder inst ord s, P.take (P.length - 12) = H := by
  unfold generateHeadsWithOrder
  exact List.mem_map

/-- Membership characterization of `generateHeads`. -/
theorem mem_generateHeads_iff {inst : PaintingInstance} {s : ℕ} {H : EncodedPlan} :
    H ∈ generateHeads inst s ↔
      ∃ P ∈ generateHeadsAndTails inst s, P.take (P.length - 12) = H :=
  mem_generateHeadsWithOrder_iff

end CanonicalGenerators

end Papers.arxiv_2602_00690
