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

public import CslibFrontier.Computability.Complexity.Classes.P
public import Papers.arxiv_2602_00690.PolyTimeHelpers

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Tactic.PolyTime
import Papers.arxiv_2602_00690.GraphObservations

/-!
# Polynomial-Time Miniature Painting on Cographs (`arXiv:2602.00690v1`, Theorem 8)

This module formalizes Theorem 8 (`cor:painting_cographs`) of Rosenke and Scheibner
(`arXiv:2602.00690v1`): an explicit polynomial-time algorithm computing an optimal painting plan for
every cograph (connected or disconnected), together with membership of cograph **Miniature
Painting** in `Cslib.Complexity.P encPaintingDecisionInstance`.

## Main definitions

* `findDomNeighbor`: polynomial-time search for a neighbor `u₂ ∈ K` forming a dominating edge
  `{u₁, u₂}` inside a connected cograph component `K`.
* `componentColors`: sorted deduplicated list of template colors occurring in component `K`.
* `solveConnectedCograph`: polynomial-time optimal solver on a single connected cograph component.
* `solveCograph`: polynomial-time optimal solver on arbitrary cographs by decomposing into
  connected components.

## Main results

* `computableInPolyTime_solveCograph`: `solveCograph` is computable in polynomial time.
* `isOptimalPlan_solveCograph`: for every nonempty cograph instance, `decodePlan _ (solveCograph _)`
  is an optimal painting plan.
* `cor_painting_cographs`: Theorem 8 (`cor:painting_cographs`) — **Miniature Painting** on cographs
  belongs to `Cslib.Complexity.P encPaintingDecisionInstance`.
-/

public section

namespace Papers.arxiv_2602_00690

open SimpleGraph Cslib.Complexity Turing.MultiTapeTM

/-! ### Component helpers and dominating-edge search -/

section CographHelpers

/-- Find a vertex `u₂ ∈ K` adjacent to `u₁` in `G` such that `{u₁, u₂}` dominates `K` in `G`
(defaulting to `u₁` if none exists). -/
def findDomNeighbor (G : Cslib.Complexity.Graph) (K : List ℕ) (u₁ : ℕ) : ℕ :=
  (K.find? fun u₂ ↦
    G.adjBool u₁ u₂ &&
      K.all fun v ↦
        decide (v = u₁) || decide (v = u₂) || G.adjBool v u₁ || G.adjBool v u₂).elim u₁ id

/-- Sorted deduplicated list of template colors occurring on vertices of `K`. -/
def componentColors (inst : PaintingInstance) (K : List ℕ) : List ℕ :=
  (usedColorsSorted inst).filter fun c ↦ K.any fun v ↦ decide (templateColor inst v = c)

/-- Membership characterization of `componentColors`. -/
theorem mem_componentColors_iff {inst : PaintingInstance} {K : List ℕ}
    (hK : ∀ v ∈ K, v ∈ inst.graph.vertices) {c : ℕ} :
    c ∈ componentColors inst K ↔ ∃ v ∈ K, templateColor inst v = c := by
  unfold componentColors
  simp only [List.mem_filter, List.any_eq_true, decide_eq_true_eq, mem_usedColorsSorted_iff]
  constructor
  · rintro ⟨_, v, hvK, rfl⟩
    exact ⟨v, hvK, rfl⟩
  · rintro ⟨v, hvK, rfl⟩
    exact ⟨⟨⟨v, hK v hvK⟩, (templateColor_eq_template inst ⟨v, hK v hvK⟩).symm⟩, v, hvK, rfl⟩

/-- `componentColors inst K` is duplicate-free. -/
theorem nodup_componentColors (inst : PaintingInstance) (K : List ℕ) :
    (componentColors inst K).Nodup :=
  (nodup_usedColorsSorted inst).filter _

/-- `findDomNeighbor` is uniformly polynomial-time. -/
theorem computableInPolyTime_findDomNeighbor :
    ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × List ℕ) × ℕ ↦ findDomNeighbor p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph (encList encNat)) encNat) encNat := by
  unfold findDomNeighbor
  let encP := encPair (encPair encGraph (encList encNat)) encNat
  have hK : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × List ℕ) × ℕ ↦ p.1.2) encP (encList encNat) :=
    (ComputableInPolyTime.snd encGraph (encList encNat)).comp
      (ComputableInPolyTime.fst (encPair encGraph (encList encNat)) encNat)
  have hfind : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × List ℕ) × ℕ ↦
        p.1.2.find? fun u₂ ↦
          p.1.1.adjBool p.2 u₂ &&
            p.1.2.all fun v ↦
              decide (v = p.2) || decide (v = u₂) || p.1.1.adjBool v p.2 ||
                p.1.1.adjBool v u₂)
      encP (encOption encNat) := by
    refine ComputableInPolyTime.findWithInput hK ?_
    let encQ := encPair encP encNat
    have hG : ComputableInPolyTime
        (fun q : ((Cslib.Complexity.Graph × List ℕ) × ℕ) × ℕ ↦ q.1.1.1) encQ encGraph :=
      (ComputableInPolyTime.fst encGraph (encList encNat)).comp
        ((ComputableInPolyTime.fst (encPair encGraph (encList encNat)) encNat).comp
          (ComputableInPolyTime.fst encP encNat))
    have hK' : ComputableInPolyTime
        (fun q : ((Cslib.Complexity.Graph × List ℕ) × ℕ) × ℕ ↦ q.1.1.2) encQ (encList encNat) :=
      hK.comp (ComputableInPolyTime.fst encP encNat)
    have hu1 : ComputableInPolyTime
        (fun q : ((Cslib.Complexity.Graph × List ℕ) × ℕ) × ℕ ↦ q.1.2) encQ encNat :=
      (ComputableInPolyTime.snd (encPair encGraph (encList encNat)) encNat).comp
        (ComputableInPolyTime.fst encP encNat)
    have hu2 : ComputableInPolyTime
        (fun q : ((Cslib.Complexity.Graph × List ℕ) × ℕ) × ℕ ↦ q.2) encQ encNat :=
      ComputableInPolyTime.snd encP encNat
    have hadj12 : ComputableInPolyTime
        (fun q : ((Cslib.Complexity.Graph × List ℕ) × ℕ) × ℕ ↦ q.1.1.1.adjBool q.1.2 q.2)
        encQ encBool := by fun_prop
    have hall : ComputableInPolyTime
        (fun q : ((Cslib.Complexity.Graph × List ℕ) × ℕ) × ℕ ↦
          q.1.1.2.all fun v ↦
            decide (v = q.1.2) || decide (v = q.2) || q.1.1.1.adjBool v q.1.2 ||
              q.1.1.1.adjBool v q.2)
        encQ encBool := by
      refine ComputableInPolyTime.allWithInput hK' ?_
      fun_prop
    exact ComputableInPolyTime.bool_and' hadj12 hall
  exact ComputableInPolyTime.optionElimWithInput hfind
    (ComputableInPolyTime.snd (encPair encGraph (encList encNat)) encNat)
    (ComputableInPolyTime.snd encP encNat)

/-- Compositional polynomial-time rule for `findDomNeighbor`. -/
theorem computableInPolyTime_findDomNeighbor_comp {γ : Type} {enc : γ ↪ List Bool}
    {G : γ → Cslib.Complexity.Graph} {K : γ → List ℕ} {u₁ : γ → ℕ}
    (hG : ComputableInPolyTime G enc encGraph)
    (hK : ComputableInPolyTime K enc (encList encNat))
    (hu₁ : ComputableInPolyTime u₁ enc encNat) :
    ComputableInPolyTime (fun x ↦ findDomNeighbor (G x) (K x) (u₁ x)) enc encNat := by
  have h1 := ComputableInPolyTime.pair (enc := encPair encGraph (encList encNat)) hG hK
  have h2 := ComputableInPolyTime.pair
    (enc := encPair (encPair encGraph (encList encNat)) encNat) h1 hu₁
  have h3 := computableInPolyTime_findDomNeighbor.comp' h2
  exact h3

/-- `componentColors` is uniformly polynomial-time. -/
theorem computableInPolyTime_componentColors :
    ComputableInPolyTime (fun p : PaintingInstance × List ℕ ↦ componentColors p.1 p.2)
      (encPair encPaintingInstance (encList encNat)) (encList encNat) := by
  unfold componentColors
  let encP := encPair encPaintingInstance (encList encNat)
  have hcols : ComputableInPolyTime
      (fun p : PaintingInstance × List ℕ ↦ usedColorsSorted p.1) encP (encList encNat) :=
    computableInPolyTime_usedColorsSorted.comp
      (ComputableInPolyTime.fst encPaintingInstance (encList encNat))
  refine ComputableInPolyTime.filterWithInput hcols ?_
  let encQ := encPair encP encNat
  have hK : ComputableInPolyTime
      (fun q : (PaintingInstance × List ℕ) × ℕ ↦ q.1.2) encQ (encList encNat) :=
    (ComputableInPolyTime.snd encPaintingInstance (encList encNat)).comp
      (ComputableInPolyTime.fst encP encNat)
  refine ComputableInPolyTime.anyWithInput hK ?_
  let encR := encPair encQ encNat
  have hinst : ComputableInPolyTime
      (fun r : ((PaintingInstance × List ℕ) × ℕ) × ℕ ↦ r.1.1.1) encR encPaintingInstance :=
    (ComputableInPolyTime.fst encPaintingInstance (encList encNat)).comp
      ((ComputableInPolyTime.fst encP encNat).comp (ComputableInPolyTime.fst encQ encNat))
  have hc : ComputableInPolyTime
      (fun r : ((PaintingInstance × List ℕ) × ℕ) × ℕ ↦ r.1.2) encR encNat :=
    (ComputableInPolyTime.snd encP encNat).comp (ComputableInPolyTime.fst encQ encNat)
  exact ComputableInPolyTime.decide_eq'
    (computableInPolyTime_templateColor_comp hinst (ComputableInPolyTime.snd encQ encNat)) hc

/-- Correctness of `findDomNeighbor` on a connected cograph component of size `≥ 2`. -/
theorem findDomNeighbor_spec {G : Cslib.Complexity.Graph} {K : List ℕ} {u₁ : ℕ}
    (hcog : G.induced.IsCograph)
    (hKsub : ∀ v ∈ K, v ∈ G.vertices)
    (hKarea : IsPaintingArea G.induced {v | v.1 ∈ K})
    (hu₁K : u₁ ∈ K)
    (hother : ∃ w ∈ K, w ≠ u₁) :
    let u₂ := findDomNeighbor G K u₁
    u₂ ∈ K ∧ G.adjBool u₁ u₂ = true ∧
      ∀ v ∈ K, v = u₁ ∨ v = u₂ ∨ G.adjBool v u₁ = true ∨ G.adjBool v u₂ = true := by
  let S : Set {v // v ∈ G.vertices} := {v | v.1 ∈ K}
  have hScog : (G.induced.induce S).IsCograph := hcog.induce S
  have hSconn : (G.induced.induce S).Connected := hKarea.connected
  obtain ⟨w, hwK, hwne⟩ := hother
  have hnt : Nontrivial S := ⟨⟨⟨u₁, hKsub u₁ hu₁K⟩, hu₁K⟩, ⟨⟨w, hKsub w hwK⟩, hwK⟩, by
    intro hEq; exact hwne (congrArg (fun z : S ↦ z.1.1) hEq).symm⟩
  obtain ⟨u₂sub, hadj12, hdom⟩ :=
    forall_exists_dominating_edge_of_isCograph hSconn hScog ⟨⟨u₁, hKsub u₁ hu₁K⟩, hu₁K⟩
  have hex : ∃ u₂ ∈ K,
      (G.adjBool u₁ u₂ &&
        K.all fun v ↦ decide (v = u₁) || decide (v = u₂) || G.adjBool v u₁ || G.adjBool v u₂) =
        true := by
    refine ⟨u₂sub.1.1, u₂sub.2, ?_⟩
    rw [Bool.and_eq_true, List.all_eq_true]
    refine ⟨(Graph.adjBool_eq_true_iff _ _ _).mpr hadj12, fun v hvK ↦ ?_⟩
    simp only [Bool.or_eq_true, decide_eq_true_eq, Graph.adjBool_eq_true_iff]
    rcases SimpleGraph.isDominatingSet_iff.mp hdom ⟨⟨v, hKsub v hvK⟩, hvK⟩ with
      (h1 | h2) | ⟨d, hd1 | hd2, hadj⟩
    · exact Or.inl (Or.inl (Or.inl (congrArg (fun z : S ↦ z.1.1) h1)))
    · exact Or.inl (Or.inl (Or.inr (congrArg (fun z : S ↦ z.1.1) h2)))
    · subst hd1; exact Or.inl (Or.inr hadj)
    · subst hd2; exact Or.inr hadj
  cases hfind : K.find? (fun u₂ ↦
      G.adjBool u₁ u₂ &&
        K.all fun v ↦ decide (v = u₁) || decide (v = u₂) || G.adjBool v u₁ || G.adjBool v u₂) with
  | none =>
    obtain ⟨u₂, hu₂K, hpred⟩ := hex
    have := List.find?_eq_none.mp hfind u₂ hu₂K
    simp [hpred] at this
  | some u₂ =>
    have hu₂K : u₂ ∈ K := List.mem_of_find?_eq_some hfind
    have hpred := List.find?_some hfind
    rw [Bool.and_eq_true, List.all_eq_true] at hpred
    dsimp only [findDomNeighbor]
    rw [hfind, Option.elim_some, id_eq]
    refine ⟨hu₂K, hpred.1, fun v hvK ↦ ?_⟩
    have hv := hpred.2 v hvK
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hv
    rcases hv with ((h1 | h2) | h3) | h4
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr h4))

/-- A subset of `K` containing a dominating edge `{u₁, u₂}` of `K` is a valid painting area. -/
private theorem isPaintingArea_of_contains_domEdge {G : Cslib.Complexity.Graph} {K A : List ℕ}
    {u₁ u₂ : ℕ} (hKsub : ∀ v ∈ K, v ∈ G.vertices) (hAsub : ∀ v ∈ A, v ∈ K)
    (hu₁A : u₁ ∈ A) (hu₂A : u₂ ∈ A) (hadj12 : G.adjBool u₁ u₂ = true)
    (hdom : ∀ v ∈ K, v = u₁ ∨ v = u₂ ∨ G.adjBool v u₁ = true ∨ G.adjBool v u₂ = true) :
    IsPaintingArea G.induced {v | v.1 ∈ A} := by
  rw [isPaintingArea_iff]
  have hu₁G : u₁ ∈ G.vertices := hKsub u₁ (hAsub u₁ hu₁A)
  have hu₂G : u₂ ∈ G.vertices := hKsub u₂ (hAsub u₂ hu₂A)
  let a₁ : {v : {x // x ∈ G.vertices} | v.1 ∈ A} := ⟨⟨u₁, hu₁G⟩, hu₁A⟩
  let a₂ : {v : {x // x ∈ G.vertices} | v.1 ∈ A} := ⟨⟨u₂, hu₂G⟩, hu₂A⟩
  have ha12 : (G.induced.induce {v | v.1 ∈ A}).Adj a₁ a₂ :=
    (Graph.adjBool_eq_true_iff _ _ _).mp hadj12
  refine ⟨⟨⟨u₁, hu₁G⟩, hu₁A⟩, fun x y ↦ ?_⟩
  have hreach : ∀ z : {v : {x // x ∈ G.vertices} | v.1 ∈ A},
      (G.induced.induce {v | v.1 ∈ A}).Reachable a₁ z := by
    intro z
    rcases hdom z.1.1 (hAsub z.1.1 z.2) with h1 | h2 | h3 | h4
    · have : z = a₁ := Subtype.ext (Subtype.ext h1)
      rw [this]
    · have : z = a₂ := Subtype.ext (Subtype.ext h2)
      rw [this]; exact ha12.reachable
    · have hadj : (G.induced.induce {v | v.1 ∈ A}).Adj a₁ z :=
        Adj.symm ((Graph.adjBool_eq_true_iff _ _ _).mp h3)
      exact hadj.reachable
    · have hadj : (G.induced.induce {v | v.1 ∈ A}).Adj a₂ z :=
        Adj.symm ((Graph.adjBool_eq_true_iff _ _ _).mp h4)
      exact ha12.reachable.trans hadj.reachable
  exact (hreach x).symm.trans (hreach y)

end CographHelpers

/-! ### Optimal polynomial-time solver on connected and arbitrary cographs -/

section CographSolver

/-- Helper constructing the stroke painting `u₁`, `u₂`, and all vertices of `K` with template color
`c`. -/
def cographHubStroke (inst : PaintingInstance) (K : List ℕ) (u₁ u₂ c : ℕ) : EncodedStroke :=
  (K.filter fun v ↦
    decide (v = u₁) || decide (v = u₂) || decide (templateColor inst v = c), c)

/-- Optimal polynomial-time painting plan on a single connected cograph component `K`. -/
def solveConnectedCograph (inst : PaintingInstance) (K : List ℕ) : EncodedPlan :=
  let colsK := componentColors inst K
  if decide (colsK.length ≤ 1) then
    [(K, colsK.headD 0)]
  else
    match colsK.find? fun c ↦
      isPaintingAreaBool inst.graph (K.filter fun v ↦ decide (templateColor inst v = c)) with
    | some c₁ =>
      let Kc₁ := K.filter fun v ↦ decide (templateColor inst v = c₁)
      let u₁ := Kc₁.headD 0
      let u₂ := findDomNeighbor inst.graph K u₁
      let c₂ := templateColor inst u₂
      let others := colsK.filter fun c ↦ !(decide (c = c₁)) && !(decide (c = c₂))
      others.map (cographHubStroke inst K u₁ u₂) ++
        (if decide (c₂ = c₁) then [] else [cographHubStroke inst K u₁ u₂ c₂]) ++
        [(Kc₁, c₁)]
    | none =>
      let u₁ := K.headD 0
      let u₂ := findDomNeighbor inst.graph K u₁
      let c₁ := templateColor inst u₁
      let c₂ := templateColor inst u₂
      let others := colsK.filter fun c ↦ !(decide (c = c₂))
      others.map (cographHubStroke inst K u₁ u₂) ++
        [cographHubStroke inst K u₁ u₂ c₂, ([u₁], c₁)]

/-- Optimal polynomial-time painting plan on an arbitrary cograph instance `inst` via connected
component decomposition. -/
def solveCograph (inst : PaintingInstance) : EncodedPlan :=
  (connectedComponentsList inst.graph).flatMap (solveConnectedCograph inst)

/-- `cographHubStroke` is uniformly polynomial-time. -/
private theorem computableInPolyTime_cographHubStroke_comp {γ : Type} {enc : γ ↪ List Bool}
    {inst : γ → PaintingInstance} {K : γ → List ℕ} {u₁ u₂ c : γ → ℕ}
    (hinst : ComputableInPolyTime inst enc encPaintingInstance)
    (hK : ComputableInPolyTime K enc (encList encNat))
    (hu₁ : ComputableInPolyTime u₁ enc encNat)
    (hu₂ : ComputableInPolyTime u₂ enc encNat)
    (hc : ComputableInPolyTime c enc encNat) :
    ComputableInPolyTime (fun x ↦ cographHubStroke (inst x) (K x) (u₁ x) (u₂ x) (c x))
      enc encEncodedStroke := by
  unfold cographHubStroke
  have hfilt : ComputableInPolyTime
      (fun x ↦ (K x).filter fun v ↦
        decide (v = u₁ x) || decide (v = u₂ x) || decide (templateColor (inst x) v = c x))
      enc (encList encNat) := by
    refine ComputableInPolyTime.filterWithInput hK ?_
    have h1 : ComputableInPolyTime (fun p : γ × ℕ ↦ decide (p.2 = u₁ p.1))
        (encPair enc encNat) encBool :=
      ComputableInPolyTime.decide_eq' (ComputableInPolyTime.snd enc encNat)
        (hu₁.comp (ComputableInPolyTime.fst enc encNat))
    have h2 : ComputableInPolyTime (fun p : γ × ℕ ↦ decide (p.2 = u₂ p.1))
        (encPair enc encNat) encBool :=
      ComputableInPolyTime.decide_eq' (ComputableInPolyTime.snd enc encNat)
        (hu₂.comp (ComputableInPolyTime.fst enc encNat))
    have h3 : ComputableInPolyTime (fun p : γ × ℕ ↦ decide (templateColor (inst p.1) p.2 = c p.1))
        (encPair enc encNat) encBool :=
      ComputableInPolyTime.decide_eq'
        (computableInPolyTime_templateColor_comp (hinst.comp (ComputableInPolyTime.fst enc encNat))
          (ComputableInPolyTime.snd enc encNat))
        (hc.comp (ComputableInPolyTime.fst enc encNat))
    exact ComputableInPolyTime.bool_or' (ComputableInPolyTime.bool_or' h1 h2) h3
  exact ComputableInPolyTime.pair (enc := encEncodedStroke) hfilt hc

/-- `solveConnectedCograph` is uniformly polynomial-time. -/
theorem computableInPolyTime_solveConnectedCograph :
    ComputableInPolyTime (fun p : PaintingInstance × List ℕ ↦ solveConnectedCograph p.1 p.2)
      (encPair encPaintingInstance (encList encNat)) encEncodedPlan := by
  unfold solveConnectedCograph
  let encP := encPair encPaintingInstance (encList encNat)
  have hinst : ComputableInPolyTime (fun p : PaintingInstance × List ℕ ↦ p.1)
      encP encPaintingInstance :=
    ComputableInPolyTime.fst encPaintingInstance (encList encNat)
  have hG : ComputableInPolyTime (fun p : PaintingInstance × List ℕ ↦ p.1.graph)
      encP encGraph :=
    encPaintingInstance_graph_polyTime hinst
  have hK : ComputableInPolyTime (fun p : PaintingInstance × List ℕ ↦ p.2)
      encP (encList encNat) :=
    ComputableInPolyTime.snd encPaintingInstance (encList encNat)
  have hcols : ComputableInPolyTime (fun p : PaintingInstance × List ℕ ↦ componentColors p.1 p.2)
      encP (encList encNat) :=
    computableInPolyTime_componentColors
  have hle1 : ComputableInPolyTime
      (fun p : PaintingInstance × List ℕ ↦ decide ((componentColors p.1 p.2).length ≤ 1))
      encP encBool :=
    ComputableInPolyTime.unary_le' ((ComputableInPolyTime.length_list encNat).comp hcols)
      (ComputableInPolyTime.const 1)
  have hbase : ComputableInPolyTime
      (fun p : PaintingInstance × List ℕ ↦ [(p.2, (componentColors p.1 p.2).headD 0)])
      encP encEncodedPlan :=
    ComputableInPolyTime.cons'
      (ComputableInPolyTime.pair (enc := encEncodedStroke) hK
        ((ComputableInPolyTime.headD (encA := encNat) 0).comp hcols))
      (ComputableInPolyTime.const [])
  have hfind : ComputableInPolyTime
      (fun p : PaintingInstance × List ℕ ↦
        (componentColors p.1 p.2).find? fun c ↦
          isPaintingAreaBool p.1.graph (p.2.filter fun v ↦ decide (templateColor p.1 v = c)))
      encP (encOption encNat) := by
    refine ComputableInPolyTime.findWithInput hcols ?_
    let encQ := encPair encP encNat
    have hGq : ComputableInPolyTime
        (fun q : (PaintingInstance × List ℕ) × ℕ ↦ q.1.1.graph) encQ encGraph :=
      hG.comp (ComputableInPolyTime.fst encP encNat)
    have hKq : ComputableInPolyTime
        (fun q : (PaintingInstance × List ℕ) × ℕ ↦ q.1.2) encQ (encList encNat) :=
      hK.comp (ComputableInPolyTime.fst encP encNat)
    have hfilt : ComputableInPolyTime
        (fun q : (PaintingInstance × List ℕ) × ℕ ↦
          q.1.2.filter fun v ↦ decide (templateColor q.1.1 v = q.2))
        encQ (encList encNat) := by
      refine ComputableInPolyTime.filterWithInput hKq ?_
      let encR := encPair encQ encNat
      exact ComputableInPolyTime.decide_eq'
        (computableInPolyTime_templateColor_comp
          (hinst.comp ((ComputableInPolyTime.fst encP encNat).comp
            (ComputableInPolyTime.fst encQ encNat)))
          (ComputableInPolyTime.snd encQ encNat))
        ((ComputableInPolyTime.snd encP encNat).comp (ComputableInPolyTime.fst encQ encNat))
    exact computableInPolyTime_isPaintingAreaBool_comp hGq hfilt
  have hnone : ComputableInPolyTime
      (fun p : PaintingInstance × List ℕ ↦
        let u₁ := p.2.headD 0
        let u₂ := findDomNeighbor p.1.graph p.2 u₁
        let c₁ := templateColor p.1 u₁
        let c₂ := templateColor p.1 u₂
        let others := (componentColors p.1 p.2).filter fun c ↦ !(decide (c = c₂))
        others.map (cographHubStroke p.1 p.2 u₁ u₂) ++
          [cographHubStroke p.1 p.2 u₁ u₂ c₂, ([u₁], c₁)])
      encP encEncodedPlan := by
    have hu1 : ComputableInPolyTime (fun p : PaintingInstance × List ℕ ↦ p.2.headD 0)
        encP encNat :=
      (ComputableInPolyTime.headD 0).comp hK
    have hu2 : ComputableInPolyTime
        (fun p : PaintingInstance × List ℕ ↦ findDomNeighbor p.1.graph p.2 (p.2.headD 0))
        encP encNat :=
      computableInPolyTime_findDomNeighbor_comp hG hK hu1
    have hc1 : ComputableInPolyTime
        (fun p : PaintingInstance × List ℕ ↦ templateColor p.1 (p.2.headD 0)) encP encNat :=
      computableInPolyTime_templateColor_comp hinst hu1
    have hc2 : ComputableInPolyTime
        (fun p : PaintingInstance × List ℕ ↦
          templateColor p.1 (findDomNeighbor p.1.graph p.2 (p.2.headD 0))) encP encNat :=
      computableInPolyTime_templateColor_comp hinst hu2
    have hothers : ComputableInPolyTime
        (fun p : PaintingInstance × List ℕ ↦
          (componentColors p.1 p.2).filter fun c ↦
            !(decide (c = templateColor p.1 (findDomNeighbor p.1.graph p.2 (p.2.headD 0)))))
        encP (encList encNat) :=
      ComputableInPolyTime.filterWithInput hcols
        (ComputableInPolyTime.bool_not.comp
          (ComputableInPolyTime.decide_eq'
            (ComputableInPolyTime.snd encP encNat)
            (hc2.comp (ComputableInPolyTime.fst encP encNat))))
    have hmap : ComputableInPolyTime
        (fun p : PaintingInstance × List ℕ ↦
          ((componentColors p.1 p.2).filter fun c ↦
              !(decide (c = templateColor p.1 (findDomNeighbor p.1.graph p.2 (p.2.headD 0))))).map
            (cographHubStroke p.1 p.2 (p.2.headD 0)
              (findDomNeighbor p.1.graph p.2 (p.2.headD 0))))
        encP encEncodedPlan :=
      ComputableInPolyTime.mapWithInput hothers
        (computableInPolyTime_cographHubStroke_comp
          (hinst.comp (ComputableInPolyTime.fst encP encNat))
          (hK.comp (ComputableInPolyTime.fst encP encNat))
          (hu1.comp (ComputableInPolyTime.fst encP encNat))
          (hu2.comp (ComputableInPolyTime.fst encP encNat))
          (ComputableInPolyTime.snd encP encNat))
    have hs1 : ComputableInPolyTime
        (fun p : PaintingInstance × List ℕ ↦
          cographHubStroke p.1 p.2 (p.2.headD 0)
            (findDomNeighbor p.1.graph p.2 (p.2.headD 0))
            (templateColor p.1 (findDomNeighbor p.1.graph p.2 (p.2.headD 0))))
        encP encEncodedStroke :=
      computableInPolyTime_cographHubStroke_comp hinst hK hu1 hu2 hc2
    have hs2 : ComputableInPolyTime
        (fun p : PaintingInstance × List ℕ ↦
          ([p.2.headD 0], templateColor p.1 (p.2.headD 0)))
        encP encEncodedStroke :=
      ComputableInPolyTime.pair (enc := encEncodedStroke)
        (ComputableInPolyTime.cons' hu1 (ComputableInPolyTime.const [])) hc1
    exact ComputableInPolyTime.listAppend' hmap
      (ComputableInPolyTime.cons' hs1
        (ComputableInPolyTime.cons' hs2 (ComputableInPolyTime.const [])))
  have hsome : ComputableInPolyTime
      (fun q : (PaintingInstance × List ℕ) × ℕ ↦
        let Kc₁ := q.1.2.filter fun v ↦ decide (templateColor q.1.1 v = q.2)
        let u₁ := Kc₁.headD 0
        let u₂ := findDomNeighbor q.1.1.graph q.1.2 u₁
        let c₂ := templateColor q.1.1 u₂
        let others := (componentColors q.1.1 q.1.2).filter fun c ↦
          !(decide (c = q.2)) && !(decide (c = c₂))
        others.map (cographHubStroke q.1.1 q.1.2 u₁ u₂) ++
          (if decide (c₂ = q.2) then [] else [cographHubStroke q.1.1 q.1.2 u₁ u₂ c₂]) ++
          [(Kc₁, q.2)])
      (encPair encP encNat) encEncodedPlan := by
    let encQ := encPair encP encNat
    have hinstQ : ComputableInPolyTime
        (fun q : (PaintingInstance × List ℕ) × ℕ ↦ q.1.1) encQ encPaintingInstance :=
      hinst.comp (ComputableInPolyTime.fst encP encNat)
    have hGQ : ComputableInPolyTime
        (fun q : (PaintingInstance × List ℕ) × ℕ ↦ q.1.1.graph) encQ encGraph :=
      hG.comp (ComputableInPolyTime.fst encP encNat)
    have hKQ : ComputableInPolyTime
        (fun q : (PaintingInstance × List ℕ) × ℕ ↦ q.1.2) encQ (encList encNat) :=
      hK.comp (ComputableInPolyTime.fst encP encNat)
    have hc1Q : ComputableInPolyTime
        (fun q : (PaintingInstance × List ℕ) × ℕ ↦ q.2) encQ encNat :=
      ComputableInPolyTime.snd encP encNat
    have hcolsQ : ComputableInPolyTime
        (fun q : (PaintingInstance × List ℕ) × ℕ ↦ componentColors q.1.1 q.1.2)
        encQ (encList encNat) :=
      hcols.comp (ComputableInPolyTime.fst encP encNat)
    have hKc1 : ComputableInPolyTime
        (fun q : (PaintingInstance × List ℕ) × ℕ ↦
          q.1.2.filter fun v ↦ decide (templateColor q.1.1 v = q.2))
        encQ (encList encNat) :=
      ComputableInPolyTime.filterWithInput hKQ
        (ComputableInPolyTime.decide_eq'
          (computableInPolyTime_templateColor_comp
            (hinstQ.comp (ComputableInPolyTime.fst encQ encNat))
            (ComputableInPolyTime.snd encQ encNat))
          (hc1Q.comp (ComputableInPolyTime.fst encQ encNat)))
    have hu1 : ComputableInPolyTime
        (fun q : (PaintingInstance × List ℕ) × ℕ ↦
          (q.1.2.filter fun v ↦ decide (templateColor q.1.1 v = q.2)).headD 0)
        encQ encNat :=
      (ComputableInPolyTime.headD 0).comp hKc1
    have hu2 : ComputableInPolyTime
        (fun q : (PaintingInstance × List ℕ) × ℕ ↦
          findDomNeighbor q.1.1.graph q.1.2
            ((q.1.2.filter fun v ↦ decide (templateColor q.1.1 v = q.2)).headD 0))
        encQ encNat :=
      computableInPolyTime_findDomNeighbor_comp hGQ hKQ hu1
    have hc2 : ComputableInPolyTime
        (fun q : (PaintingInstance × List ℕ) × ℕ ↦
          templateColor q.1.1
            (findDomNeighbor q.1.1.graph q.1.2
              ((q.1.2.filter fun v ↦ decide (templateColor q.1.1 v = q.2)).headD 0)))
        encQ encNat :=
      computableInPolyTime_templateColor_comp hinstQ hu2
    have hothers : ComputableInPolyTime
        (fun q : (PaintingInstance × List ℕ) × ℕ ↦
          (componentColors q.1.1 q.1.2).filter fun c ↦
            !(decide (c = q.2)) &&
              !(decide (c = templateColor q.1.1
                (findDomNeighbor q.1.1.graph q.1.2
                  ((q.1.2.filter fun v ↦ decide (templateColor q.1.1 v = q.2)).headD 0)))))
        encQ (encList encNat) :=
      ComputableInPolyTime.filterWithInput hcolsQ
        (ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.bool_not.comp
            (ComputableInPolyTime.decide_eq'
              (ComputableInPolyTime.snd encQ encNat)
              (hc1Q.comp (ComputableInPolyTime.fst encQ encNat))))
          (ComputableInPolyTime.bool_not.comp
            (ComputableInPolyTime.decide_eq'
              (ComputableInPolyTime.snd encQ encNat)
              (hc2.comp (ComputableInPolyTime.fst encQ encNat)))))
    have hmap : ComputableInPolyTime
        (fun q : (PaintingInstance × List ℕ) × ℕ ↦
          ((componentColors q.1.1 q.1.2).filter fun c ↦
              !(decide (c = q.2)) &&
                !(decide (c = templateColor q.1.1
                  (findDomNeighbor q.1.1.graph q.1.2
                    ((q.1.2.filter fun v ↦ decide (templateColor q.1.1 v = q.2)).headD 0))))).map
            (cographHubStroke q.1.1 q.1.2
              ((q.1.2.filter fun v ↦ decide (templateColor q.1.1 v = q.2)).headD 0)
              (findDomNeighbor q.1.1.graph q.1.2
                ((q.1.2.filter fun v ↦ decide (templateColor q.1.1 v = q.2)).headD 0))))
        encQ encEncodedPlan :=
      ComputableInPolyTime.mapWithInput hothers
        (computableInPolyTime_cographHubStroke_comp
          (hinstQ.comp (ComputableInPolyTime.fst encQ encNat))
          (hKQ.comp (ComputableInPolyTime.fst encQ encNat))
          (hu1.comp (ComputableInPolyTime.fst encQ encNat))
          (hu2.comp (ComputableInPolyTime.fst encQ encNat))
          (ComputableInPolyTime.snd encQ encNat))
    have hmid : ComputableInPolyTime
        (fun q : (PaintingInstance × List ℕ) × ℕ ↦
          if decide (templateColor q.1.1
            (findDomNeighbor q.1.1.graph q.1.2
              ((q.1.2.filter fun v ↦ decide (templateColor q.1.1 v = q.2)).headD 0)) = q.2)
          then []
          else [cographHubStroke q.1.1 q.1.2
            ((q.1.2.filter fun v ↦ decide (templateColor q.1.1 v = q.2)).headD 0)
            (findDomNeighbor q.1.1.graph q.1.2
              ((q.1.2.filter fun v ↦ decide (templateColor q.1.1 v = q.2)).headD 0))
            (templateColor q.1.1
              (findDomNeighbor q.1.1.graph q.1.2
                ((q.1.2.filter fun v ↦ decide (templateColor q.1.1 v = q.2)).headD 0)))])
        encQ encEncodedPlan :=
      ComputableInPolyTime.ite' (ComputableInPolyTime.decide_eq' hc2 hc1Q)
        (ComputableInPolyTime.const [])
        (ComputableInPolyTime.cons'
          (computableInPolyTime_cographHubStroke_comp hinstQ hKQ hu1 hu2 hc2)
          (ComputableInPolyTime.const []))
    have hlast : ComputableInPolyTime
        (fun q : (PaintingInstance × List ℕ) × ℕ ↦
          [(q.1.2.filter fun v ↦ decide (templateColor q.1.1 v = q.2), q.2)])
        encQ encEncodedPlan :=
      ComputableInPolyTime.cons'
        (ComputableInPolyTime.pair (enc := encEncodedStroke) hKc1 hc1Q)
        (ComputableInPolyTime.const [])
    exact ComputableInPolyTime.listAppend'
      (ComputableInPolyTime.listAppend' hmap hmid) hlast
  have hbranch : ComputableInPolyTime
      (fun p : PaintingInstance × List ℕ ↦
        Option.elim
          ((componentColors p.1 p.2).find? fun c ↦
            isPaintingAreaBool p.1.graph (p.2.filter fun v ↦ decide (templateColor p.1 v = c)))
          (let u₁ := p.2.headD 0
           let u₂ := findDomNeighbor p.1.graph p.2 u₁
           let c₁ := templateColor p.1 u₁
           let c₂ := templateColor p.1 u₂
           let others := (componentColors p.1 p.2).filter fun c ↦ !(decide (c = c₂))
           others.map (cographHubStroke p.1 p.2 u₁ u₂) ++
             [cographHubStroke p.1 p.2 u₁ u₂ c₂, ([u₁], c₁)])
          (fun c₁ ↦
            let Kc₁ := p.2.filter fun v ↦ decide (templateColor p.1 v = c₁)
            let u₁ := Kc₁.headD 0
            let u₂ := findDomNeighbor p.1.graph p.2 u₁
            let c₂ := templateColor p.1 u₂
            let others := (componentColors p.1 p.2).filter fun c ↦
              !(decide (c = c₁)) && !(decide (c = c₂))
            others.map (cographHubStroke p.1 p.2 u₁ u₂) ++
              (if decide (c₂ = c₁) then [] else [cographHubStroke p.1 p.2 u₁ u₂ c₂]) ++
              [(Kc₁, c₁)]))
      encP encEncodedPlan :=
    ComputableInPolyTime.optionElimWithInput hfind hnone hsome
  convert ComputableInPolyTime.ite' hle1 hbase hbranch using 1
  funext p
  dsimp only
  split_ifs
  · rfl
  · cases ((componentColors p.1 p.2).find? fun c ↦
      isPaintingAreaBool p.1.graph (p.2.filter fun v ↦ decide (templateColor p.1 v = c))) <;> rfl

/-- `solveCograph` is computable in polynomial time. -/
theorem computableInPolyTime_solveCograph :
    ComputableInPolyTime solveCograph encPaintingInstance encEncodedPlan := by
  unfold solveCograph
  have hcomps : ComputableInPolyTime
      (fun inst : PaintingInstance ↦ connectedComponentsList inst.graph)
      encPaintingInstance (encList (encList encNat)) :=
    computableInPolyTime_connectedComponentsList.comp
      (encPaintingInstance_graph_polyTime ComputableInPolyTime.id')
  exact ComputableInPolyTime.flatMapWithInput hcomps computableInPolyTime_solveConnectedCograph

/-! ### Correctness and optimality on connected components -/

/-- Evaluating mapped `cographHubStroke`s at a vertex `v ∈ K \ {u₁, u₂}` whose template color
appears in `cols` returns `some (templateColor inst v)`. -/
private theorem evalPlanBool_map_cographHubStroke {inst : PaintingInstance} {K cols : List ℕ}
    {u₁ u₂ v : ℕ} (hvK : v ∈ K) (hv1 : v ≠ u₁) (hv2 : v ≠ u₂)
    (hcol : templateColor inst v ∈ cols) :
    evalPlanBool (cols.map (cographHubStroke inst K u₁ u₂)) v = some (templateColor inst v) := by
  induction cols with
  | nil => simp at hcol
  | cons c cs ih =>
    rw [List.map_cons,
      show cographHubStroke inst K u₁ u₂ c :: cs.map (cographHubStroke inst K u₁ u₂) =
        [cographHubStroke inst K u₁ u₂ c] ++ cs.map (cographHubStroke inst K u₁ u₂) from rfl,
      evalPlanBool_append]
    by_cases hmem : templateColor inst v ∈ cs
    · rw [ih hmem, Option.some_or]
    · have hc_eq : c = templateColor inst v := by
        rcases List.mem_cons.mp hcol with rfl | h
        · rfl
        · exact (hmem h).elim
      have hnone : evalPlanBool (cs.map (cographHubStroke inst K u₁ u₂)) v = none := by
        refine evalPlanBool_eq_none_of_forall_notMem fun σ hσ hvσ ↦ ?_
        obtain ⟨c', hc'cs, rfl⟩ := List.mem_map.mp hσ
        simp only [cographHubStroke, List.mem_filter, Bool.or_eq_true, decide_eq_true_eq] at hvσ
        rcases hvσ.2 with (h1 | h2) | h3
        · exact hv1 h1
        · exact hv2 h2
        · exact hmem (h3 ▸ hc'cs)
      rw [hnone, Option.none_or, evalPlanBool_singleton]
      simp [cographHubStroke, hvK, hc_eq]

/-- Exact validity, component confinement, and lower-bound optimality of
`solveConnectedCograph inst K` on a connected component `K` of a cograph `inst.graph`. -/
theorem solveConnectedCograph_spec {inst : PaintingInstance} {K : List ℕ}
    (hcog : inst.graph.induced.IsCograph) (hKmem : K ∈ connectedComponentsList inst.graph) :
    let P := solveConnectedCograph inst K
    P ≠ [] ∧
      (∀ σ ∈ P, IsPaintingArea inst.graph.induced {v | v.1 ∈ σ.1} ∧ ∀ v ∈ σ.1, v ∈ K) ∧
      (∀ v : {x // x ∈ inst.graph.vertices}, v.1 ∈ K →
        evalPlanBool P v.1 = some (inst.template v)) ∧
      (∀ Q : List (Stroke {x // x ∈ inst.graph.vertices} ℕ),
        (∀ τ ∈ Q, IsPaintingArea inst.graph.induced τ.area ∧ ∀ v ∈ τ.area, v.1 ∈ K) →
        (∀ v : {x // x ∈ inst.graph.vertices}, v.1 ∈ K →
          applyPlan Q emptyPainting v = some (inst.template v)) →
        P.length ≤ Q.length) := by
  have hKarea : IsPaintingArea inst.graph.induced {v | v.1 ∈ K} :=
    isPaintingArea_of_mem_connectedComponentsList hKmem
  have hKsub : ∀ v ∈ K, v ∈ inst.graph.vertices :=
    subset_vertices_of_mem_connectedComponentsList hKmem
  obtain ⟨v₀, hv₀K⟩ := hKarea.nonempty
  set colsK := componentColors inst K
  have hcols_nd : colsK.Nodup := nodup_componentColors inst K
  have hcols_ne : colsK ≠ [] := by
    intro hnil
    have hmem : inst.template v₀ ∈ colsK :=
      (mem_componentColors_iff hKsub).mpr ⟨v₀.1, hv₀K, templateColor_eq_template inst v₀⟩
    simp [hnil] at hmem
  -- Universal lower bound: any plan painting `K` uses at least `colsK.length` strokes.
  have hlb_cols : ∀ Q : List (Stroke {x // x ∈ inst.graph.vertices} ℕ),
      (∀ v : {x // x ∈ inst.graph.vertices}, v.1 ∈ K →
        applyPlan Q emptyPainting v = some (inst.template v)) →
      colsK.length ≤ Q.length := by
    intro Q hQpaint
    have hsub : colsK.toFinset ⊆ (Q.map Stroke.color).toFinset := by
      intro c hc
      rw [List.mem_toFinset] at hc ⊢
      obtain ⟨u, huK, rfl⟩ := (mem_componentColors_iff hKsub).mp hc
      have huG : u ∈ inst.graph.vertices := hKsub u huK
      have hQ := hQpaint ⟨u, huG⟩ huK
      obtain ⟨i, hi, _, _, hcol⟩ := exists_last_stroke_of_applyPlan_eq_some hQ
      rw [List.mem_map]
      refine ⟨Q[i], List.getElem_mem hi, ?_⟩
      rw [hcol, templateColor_eq_template inst ⟨u, huG⟩]
    calc colsK.length = colsK.toFinset.card := (List.toFinset_card_of_nodup hcols_nd).symm
      _ ≤ (Q.map Stroke.color).toFinset.card := Finset.card_le_card hsub
      _ ≤ (Q.map Stroke.color).length := List.toFinset_card_le _
      _ = Q.length := List.length_map _
  set P := solveConnectedCograph inst K
  by_cases hle1 : colsK.length ≤ 1
  · have hP_eq : P = [(K, colsK.headD 0)] := by
      simp [P, solveConnectedCograph, colsK, hle1]
    rw [hP_eq]
    have hlen1 : colsK.length = 1 := by
      have hpos : 0 < colsK.length := List.length_pos_iff.mpr hcols_ne
      omega
    cases hcs : colsK with
    | nil => exact (hcols_ne hcs).elim
    | cons c₀ rest =>
      have hrest : rest = [] := by
        have : (c₀ :: rest).length = 1 := hcs ▸ hlen1
        cases rest <;> simp at this ⊢
      subst hrest
      refine ⟨by simp, ?_, ?_, ?_⟩
      · intro σ hσ
        simp only [List.mem_singleton] at hσ
        subst hσ
        exact ⟨hKarea, fun _ h ↦ h⟩
      · intro v hvK
        have hv_col : templateColor inst v.1 = c₀ := by
          have hm : templateColor inst v.1 ∈ colsK :=
            (mem_componentColors_iff hKsub).mpr ⟨v.1, hvK, rfl⟩
          simpa [hcs] using hm
        rw [← templateColor_eq_template inst v, hv_col, evalPlanBool_singleton]
        simp [hvK]
      · intro Q _ hQpaint
        have := hlb_cols Q hQpaint
        simpa [hcs] using this
  · have hcols_ge2 : 2 ≤ colsK.length := by omega
    have hother_of_mem : ∀ u₁ ∈ K, ∃ w ∈ K, w ≠ u₁ := by
      intro u₁ hu₁K
      have hex_ne : ∃ c ∈ colsK, c ≠ templateColor inst u₁ := by
        by_contra hall
        push Not at hall
        have hlen_le1 : colsK.length ≤ 1 := by
          cases hcs : colsK with
          | nil => simp
          | cons a as =>
            cases as with
            | nil => simp
            | cons b bs =>
              have ha := hall a (by simp [hcs])
              have hb := hall b (by simp [hcs])
              have hnd : a ∉ b :: bs := (List.nodup_cons.mp (hcs ▸ hcols_nd)).1
              exact (hnd (by simp [ha, hb])).elim
        omega
      obtain ⟨c, hc, hcne⟩ := hex_ne
      obtain ⟨w, hwK, rfl⟩ := (mem_componentColors_iff hKsub).mp hc
      exact ⟨w, hwK, fun h ↦ hcne (congrArg (templateColor inst) h)⟩
    cases hfind : colsK.find? (fun c ↦
        isPaintingAreaBool inst.graph (K.filter fun v ↦ decide (templateColor inst v = c))) with
    | some c₁ =>
      have hc₁_mem : c₁ ∈ colsK := List.mem_of_find?_eq_some hfind
      have hc₁_area_bool : isPaintingAreaBool inst.graph
          (K.filter fun v ↦ decide (templateColor inst v = c₁)) = true := by
        simpa using List.find?_some hfind
      set Kc₁ := K.filter fun v ↦ decide (templateColor inst v = c₁)
      have hKc₁_area : IsPaintingArea inst.graph.induced {v | v.1 ∈ Kc₁} :=
        (isPaintingAreaBool_eq_true_iff inst.graph Kc₁).mp hc₁_area_bool
      have hKc₁_ne : Kc₁ ≠ [] := by
        obtain ⟨u, huK, huc₁⟩ := (mem_componentColors_iff hKsub).mp hc₁_mem
        exact List.ne_nil_of_mem (List.mem_filter.mpr ⟨huK, decide_eq_true huc₁⟩)
      set u₁ := Kc₁.headD 0
      have hu₁_Kc₁ : u₁ ∈ Kc₁ := by
        cases hkc : Kc₁ with
        | nil => exact (hKc₁_ne hkc).elim
        | cons a as => simp [u₁, hkc]
      have hu₁K : u₁ ∈ K := (List.mem_filter.mp hu₁_Kc₁).1
      have hu₁_col : templateColor inst u₁ = c₁ :=
        of_decide_eq_true (List.mem_filter.mp hu₁_Kc₁).2
      set u₂ := findDomNeighbor inst.graph K u₁
      obtain ⟨hu₂K, hadj12, hdom⟩ :=
        findDomNeighbor_spec hcog hKsub hKarea hu₁K (hother_of_mem u₁ hu₁K)
      set c₂ := templateColor inst u₂
      have hc₂_mem : c₂ ∈ colsK := (mem_componentColors_iff hKsub).mpr ⟨u₂, hu₂K, rfl⟩
      set others := colsK.filter fun c ↦ !(decide (c = c₁)) && !(decide (c = c₂))
      have hhub_valid : ∀ c : ℕ,
          IsPaintingArea inst.graph.induced {v | v.1 ∈ (cographHubStroke inst K u₁ u₂ c).1} ∧
            ∀ v ∈ (cographHubStroke inst K u₁ u₂ c).1, v ∈ K := by
        intro c
        refine ⟨isPaintingArea_of_contains_domEdge hKsub
            (fun v hv ↦ (List.mem_filter.mp hv).1)
            (List.mem_filter.mpr ⟨hu₁K, by simp⟩)
            (List.mem_filter.mpr ⟨hu₂K, by simp [u₂]⟩)
            hadj12 hdom,
          fun v hv ↦ (List.mem_filter.mp hv).1⟩
      have hlen_eq : (others.map (cographHubStroke inst K u₁ u₂) ++
          (if decide (c₂ = c₁) then [] else [cographHubStroke inst K u₁ u₂ c₂]) ++
          [(Kc₁, c₁)]).length = colsK.length := by
        have hlen_others :
            others.length = if c₂ = c₁ then colsK.length - 1 else colsK.length - 2 := by
          have hsub_len : ∀ (l : List ℕ), l.Nodup → ∀ (a b : ℕ), a ∈ l → b ∈ l →
              (l.filter fun x ↦ !(decide (x = a)) && !(decide (x = b))).length =
                if b = a then l.length - 1 else l.length - 2 := by
            intro l hnd a b ha hb
            have hcard : (l.filter fun x ↦ !(decide (x = a)) && !(decide (x = b))).toFinset =
                (l.toFinset.erase a).erase b := by
              ext x
              simp only [List.mem_toFinset, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
                decide_eq_false_iff_not, Finset.mem_erase]
              tauto
            rw [← List.toFinset_card_of_nodup (hnd.filter _), hcard]
            have ha' : a ∈ l.toFinset := List.mem_toFinset.mpr ha
            have hb' : b ∈ l.toFinset := List.mem_toFinset.mpr hb
            rw [← List.toFinset_card_of_nodup hnd]
            by_cases hba : b = a
            · subst hba
              simp [Finset.card_erase_of_mem ha']
            · simp only [hba, ↓reduceIte]
              have hb_er : b ∈ l.toFinset.erase a := Finset.mem_erase.mpr ⟨hba, hb'⟩
              rw [Finset.card_erase_of_mem hb_er, Finset.card_erase_of_mem ha']
              omega
          exact hsub_len colsK hcols_nd c₁ c₂ hc₁_mem hc₂_mem
        simp only [List.length_append, List.length_map, List.length_singleton, hlen_others]
        by_cases hba : c₂ = c₁ <;> simp [hba] <;> omega
      have hP_eq : P = others.map (cographHubStroke inst K u₁ u₂) ++
          (if decide (c₂ = c₁) then [] else [cographHubStroke inst K u₁ u₂ c₂]) ++
          [(Kc₁, c₁)] := by
        unfold P solveConnectedCograph
        dsimp only
        change (if decide (colsK.length ≤ 1) then _ else _) = _
        simp only [hle1, decide_false, Bool.false_eq_true, ↓reduceIte]
        change (match colsK.find? _ with | some _ => _ | none => _) = _
        rw [hfind]
      rw [hP_eq]
      refine ⟨by simp, ?_, ?_, ?_⟩
      · intro σ hσ
        simp only [List.mem_append, List.mem_map, List.mem_singleton] at hσ
        rcases hσ with (⟨c, _, rfl⟩ | hmid) | rfl
        · exact hhub_valid c
        · by_cases hba : c₂ = c₁
          · simp [hba] at hmid
          · simp only [hba, decide_false, Bool.false_eq_true, ↓reduceIte,
              List.mem_singleton] at hmid
            subst hmid
            exact hhub_valid c₂
        · exact ⟨hKc₁_area, fun v hv ↦ (List.mem_filter.mp hv).1⟩
      · intro v hvK
        rw [← templateColor_eq_template inst v]
        set cv := templateColor inst v.1
        have hcv_mem : cv ∈ colsK := (mem_componentColors_iff hKsub).mpr ⟨v.1, hvK, rfl⟩
        rw [evalPlanBool_append, evalPlanBool_append, evalPlanBool_singleton]
        by_cases hcv1 : cv = c₁
        · have hvKc₁ : v.1 ∈ Kc₁ := List.mem_filter.mpr ⟨hvK, decide_eq_true hcv1⟩
          simp [hvKc₁, hcv1]
        · have hv_not_Kc₁ : v.1 ∉ Kc₁ := fun h ↦ hcv1 (of_decide_eq_true (List.mem_filter.mp h).2)
          simp only [hv_not_Kc₁, ↓reduceIte, Option.none_or]
          have hv_ne_u1 : v.1 ≠ u₁ := fun h ↦ hcv1 (by rw [← hu₁_col, ← h])
          by_cases hcv2 : cv = c₂
          · have hc21 : c₂ ≠ c₁ := fun h ↦ hcv1 (hcv2.trans h)
            simp [hc21, evalPlanBool_singleton, cographHubStroke, hvK, hcv2, cv]
          · have hv_ne_u2 : v.1 ≠ u₂ := fun h ↦ hcv2 (by dsimp only [cv, c₂]; rw [h])
            have hv_not_mid : evalPlanBool
                (if decide (c₂ = c₁) then [] else [cographHubStroke inst K u₁ u₂ c₂]) v.1 =
                none := by
              by_cases hc21 : c₂ = c₁
              · simp [hc21, evalPlanBool_nil]
              · simp only [hc21, decide_false, Bool.false_eq_true, ↓reduceIte,
                  evalPlanBool_singleton]
                have hnf : v.1 ∉ (cographHubStroke inst K u₁ u₂ c₂).1 := by
                  simp [cographHubStroke, hv_ne_u1, hv_ne_u2, cv, hcv2]
                simp [hnf]
            rw [hv_not_mid, Option.none_or]
            have hcv_others : cv ∈ others :=
              List.mem_filter.mpr ⟨hcv_mem, by simp [hcv1, hcv2]⟩
            exact evalPlanBool_map_cographHubStroke hvK hv_ne_u1 hv_ne_u2 hcv_others
      · intro Q _ hQpaint
        rw [hlen_eq]
        exact hlb_cols Q hQpaint
    | none =>
      have hno_area : ∀ c ∈ colsK,
          ¬ IsPaintingArea inst.graph.induced
            {v | v.1 ∈ K.filter fun w ↦ decide (templateColor inst w = c)} := by
        intro c hc harea
        have hfalse := List.find?_eq_none.mp hfind c hc
        have htrue := (isPaintingAreaBool_eq_true_iff inst.graph _).mpr harea
        simp [htrue] at hfalse
      have hKne : K ≠ [] := List.ne_nil_of_mem hv₀K
      set u₁ := K.headD 0
      have hu₁K : u₁ ∈ K := by
        cases hks : K with
        | nil => exact (hKne hks).elim
        | cons a as => simp [u₁, hks]
      set u₂ := findDomNeighbor inst.graph K u₁
      obtain ⟨hu₂K, hadj12, hdom⟩ :=
        findDomNeighbor_spec hcog hKsub hKarea hu₁K (hother_of_mem u₁ hu₁K)
      have hu12_ne : u₁ ≠ u₂ := by
        intro hEq
        have hadj : inst.graph.toSimpleGraph.Adj u₁ u₂ :=
          (Graph.adjBool_eq_true_iff _ _ _).mp hadj12
        exact inst.graph.toSimpleGraph.loopless.irrefl u₁ (hEq ▸ hadj)
      set c₁ := templateColor inst u₁
      set c₂ := templateColor inst u₂
      have hc₂_mem : c₂ ∈ colsK := (mem_componentColors_iff hKsub).mpr ⟨u₂, hu₂K, rfl⟩
      set others := colsK.filter fun c ↦ !(decide (c = c₂))
      have hhub_valid : ∀ c : ℕ,
          IsPaintingArea inst.graph.induced {v | v.1 ∈ (cographHubStroke inst K u₁ u₂ c).1} ∧
            ∀ v ∈ (cographHubStroke inst K u₁ u₂ c).1, v ∈ K := by
        intro c
        refine ⟨isPaintingArea_of_contains_domEdge hKsub
            (fun v hv ↦ (List.mem_filter.mp hv).1)
            (List.mem_filter.mpr ⟨hu₁K, by simp⟩)
            (List.mem_filter.mpr ⟨hu₂K, by simp [u₂]⟩)
            hadj12 hdom,
          fun v hv ↦ (List.mem_filter.mp hv).1⟩
      have hlen_eq : (others.map (cographHubStroke inst K u₁ u₂) ++
          [cographHubStroke inst K u₁ u₂ c₂, ([u₁], c₁)]).length = colsK.length + 1 := by
        have hlen_others : others.length = colsK.length - 1 := by
          have hcard : others.toFinset = colsK.toFinset.erase c₂ := by
            ext x
            simp [others, Finset.mem_erase, and_comm]
          rw [← List.toFinset_card_of_nodup (hcols_nd.filter _), hcard,
            Finset.card_erase_of_mem (List.mem_toFinset.mpr hc₂_mem),
            List.toFinset_card_of_nodup hcols_nd]
        simp only [List.length_append, List.length_map, List.length_cons, List.length_nil,
          hlen_others]
        omega
      have hP_eq : P = others.map (cographHubStroke inst K u₁ u₂) ++
          [cographHubStroke inst K u₁ u₂ c₂, ([u₁], c₁)] := by
        unfold P solveConnectedCograph
        dsimp only
        change (if decide (colsK.length ≤ 1) then _ else _) = _
        simp only [hle1, decide_false, Bool.false_eq_true, ↓reduceIte]
        change (match colsK.find? _ with | some _ => _ | none => _) = _
        rw [hfind]
      rw [hP_eq]
      refine ⟨by simp, ?_, ?_, ?_⟩
      · intro σ hσ
        simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hσ
        rcases hσ with ⟨c, _, rfl⟩ | rfl | rfl
        · exact hhub_valid c
        · exact hhub_valid c₂
        · refine ⟨?_, fun v hv ↦ by simp only [List.mem_singleton] at hv; exact hv ▸ hu₁K⟩
          have hsing : ({v : {x // x ∈ inst.graph.vertices} | v.1 ∈ ([u₁] : List ℕ)} :
              Set {x // x ∈ inst.graph.vertices}) = {⟨u₁, hKsub u₁ hu₁K⟩} := by
            ext x; simp [Subtype.ext_iff]
          rw [hsing]
          exact isPaintingArea_singleton _ _
      · intro v hvK
        rw [← templateColor_eq_template inst v]
        set cv := templateColor inst v.1
        have hcv_mem : cv ∈ colsK := (mem_componentColors_iff hKsub).mpr ⟨v.1, hvK, rfl⟩
        rw [show [cographHubStroke inst K u₁ u₂ c₂, ([u₁], c₁)] =
          [cographHubStroke inst K u₁ u₂ c₂] ++ [([u₁], c₁)] from rfl,
          evalPlanBool_append, evalPlanBool_append, evalPlanBool_singleton, evalPlanBool_singleton]
        by_cases hvu1 : v.1 = u₁
        · simp [hvu1, cv, c₁]
        · simp only [List.mem_singleton, hvu1, ↓reduceIte, Option.none_or]
          by_cases hcv2 : cv = c₂
          · simp [cographHubStroke, hvK, hcv2, cv]
          · have hvu2 : v.1 ≠ u₂ := fun h ↦ hcv2 (by dsimp only [cv, c₂]; rw [h])
            have hv_not_hub2 : v.1 ∉ (cographHubStroke inst K u₁ u₂ c₂).1 := by
              simp [cographHubStroke, hvu1, hvu2, cv, hcv2]
            simp only [hv_not_hub2, ↓reduceIte, Option.none_or]
            have hcv_others : cv ∈ others := List.mem_filter.mpr ⟨hcv_mem, by simp [hcv2]⟩
            exact evalPlanBool_map_cographHubStroke hvK hvu1 hvu2 hcv_others
      · -- Sharp lower bound: `Q.length ≥ colsK.length + 1` since no color class is connected.
        intro Q hQareas hQpaint
        rw [hlen_eq]
        have hQne : Q ≠ [] := by
          intro hnil
          have := hQpaint v₀ hv₀K
          simp [hnil, applyPlan_nil, emptyPainting_apply] at this
        have hQpos : 0 < Q.length := List.length_pos_iff.mpr hQne
        set lastIdx := Q.length - 1
        have hlast_lt : lastIdx < Q.length := by omega
        set clast := Q[lastIdx].color
        have hlast_spec := hQareas Q[lastIdx] (List.getElem_mem hlast_lt)
        obtain ⟨u_last, hu_last⟩ := hlast_spec.1.nonempty
        have hu_lastK : u_last.1 ∈ K := hlast_spec.2 u_last hu_last
        have hclast_eq : inst.template u_last = clast := by
          have h1 := hQpaint u_last hu_lastK
          have h2 : applyPlan Q emptyPainting u_last = some clast :=
            applyPlan_eq_some_of_last hlast_lt hu_last (fun j hj hlt ↦ by omega)
          exact Option.some.inj (h1.symm.trans h2)
        have hclast_mem : clast ∈ colsK :=
          (mem_componentColors_iff hKsub).mpr
            ⟨u_last.1, hu_lastK, (templateColor_eq_template inst u_last).trans hclast_eq⟩
        -- `Q[lastIdx].area ⊆ {v | v.1 ∈ K ∧ templateColor inst v.1 = clast}`
        have hsub_clast : Q[lastIdx].area ⊆
            {v : {x // x ∈ inst.graph.vertices} |
              v.1 ∈ K.filter fun w ↦ decide (templateColor inst w = clast)} := by
          intro w hw
          have hwK : w.1 ∈ K := hlast_spec.2 w hw
          have h1 := hQpaint w hwK
          have h2 : applyPlan Q emptyPainting w = some clast :=
            applyPlan_eq_some_of_last hlast_lt hw (fun j hj hlt ↦ by omega)
          have htw : inst.template w = clast := Option.some.inj (h1.symm.trans h2)
          exact List.mem_filter.mpr ⟨hwK,
            decide_eq_true ((templateColor_eq_template inst w).trans htw)⟩
        -- Inclusion must be strict because `Q[lastIdx].area` is a painting area, whereas
        -- the full `clast`-class in `K` is not!
        have hstrict : ∃ w : {x // x ∈ inst.graph.vertices},
            w.1 ∈ K ∧ inst.template w = clast ∧ w ∉ Q[lastIdx].area := by
          by_contra hall
          push Not at hall
          have hEq : Q[lastIdx].area =
              {v : {x // x ∈ inst.graph.vertices} |
                v.1 ∈ K.filter fun w ↦ decide (templateColor inst w = clast)} := by
            ext w
            refine ⟨fun hw ↦ hsub_clast hw, fun hw ↦ ?_⟩
            obtain ⟨hwK, hdec⟩ := List.mem_filter.mp hw
            have hcol : inst.template w = clast :=
              (templateColor_eq_template inst w).symm.trans (of_decide_eq_true hdec)
            exact hall w hwK hcol
          exact hno_area clast hclast_mem (hEq ▸ hlast_spec.1)
        obtain ⟨w, hwK, htw, hw_not_last⟩ := hstrict
        -- Hence `w` is finalized at some index `i < lastIdx` of color `clast`, so `Q.take lastIdx`
        -- already covers EVERY color in `colsK`!
        have hsub_init : colsK.toFinset ⊆ ((Q.take lastIdx).map Stroke.color).toFinset := by
          intro c hc
          rw [List.mem_toFinset] at hc ⊢
          by_cases hcc : c = clast
          · subst hcc
            obtain ⟨i, hi, hwi, _, hcol_i⟩ :=
              exists_last_stroke_of_applyPlan_eq_some (hQpaint w hwK)
            have hilt : i < lastIdx := by
              by_contra hge
              have hi_eq : i = lastIdx := by omega
              subst hi_eq
              exact hw_not_last hwi
            rw [List.mem_map]
            refine ⟨(Q.take lastIdx)[i]'(by rw [List.length_take]; omega),
              List.getElem_mem (by rw [List.length_take]; omega), ?_⟩
            simp only [List.getElem_take]
            exact hcol_i.trans htw
          · obtain ⟨z, hzK, rfl⟩ := (mem_componentColors_iff hKsub).mp hc
            have hzG : z ∈ inst.graph.vertices := hKsub z hzK
            obtain ⟨i, hi, _, _, hcol_i⟩ :=
              exists_last_stroke_of_applyPlan_eq_some (hQpaint ⟨z, hzG⟩ hzK)
            have hcol_eq : Q[i].color = templateColor inst z :=
              hcol_i.trans (templateColor_eq_template inst ⟨z, hzG⟩).symm
            have hilt : i < lastIdx := by
              by_contra hge
              have hi_eq : i = lastIdx := by omega
              subst hi_eq
              exact hcc hcol_eq.symm
            rw [List.mem_map]
            refine ⟨(Q.take lastIdx)[i]'(by rw [List.length_take]; omega),
              List.getElem_mem (by rw [List.length_take]; omega), ?_⟩
            simp only [List.getElem_take]
            exact hcol_eq
        have hle_init : colsK.length ≤ lastIdx := by
          calc colsK.length = colsK.toFinset.card := (List.toFinset_card_of_nodup hcols_nd).symm
            _ ≤ ((Q.take lastIdx).map Stroke.color).toFinset.card := Finset.card_le_card hsub_init
            _ ≤ ((Q.take lastIdx).map Stroke.color).length := List.toFinset_card_le _
            _ = lastIdx := by simp [List.length_take, lastIdx]
        omega

/-! ### Component decomposition and Theorem 8 (`cor:painting_cographs`) -/

/-- Every connected painting area of `G.induced` lies entirely inside the unique component
`bfsVerts G G.distinctVertices v₀.1` of any of its vertices `v₀`. -/
private theorem subset_component_of_isPaintingArea {G : Cslib.Complexity.Graph}
    {A : Set {x // x ∈ G.vertices}} (hA : IsPaintingArea G.induced A)
    {C : List ℕ} (hC : C ∈ connectedComponentsList G)
    {u : {x // x ∈ G.vertices}} (huA : u ∈ A) (huC : u.1 ∈ C) :
    ∀ v ∈ A, v.1 ∈ C := by
  intro v hvA
  obtain ⟨p⟩ := hA.preconnected ⟨u, huA⟩ ⟨v, hvA⟩
  have hreach : G.induced.Reachable u v := ⟨p.map (Embedding.induce A).toHom⟩
  have hCu : bfsVerts G G.distinctVertices u.1 = C := by
    have hu_in_self : u.1 ∈ bfsVerts G G.distinctVertices u.1 :=
      mem_bfsVerts_iff.mpr ⟨u.2, u.2, G.mem_distinctVertices.mpr u.2,
        G.mem_distinctVertices.mpr u.2, Reachable.rfl⟩
    by_contra hne
    exact disjoint_of_mem_connectedComponentsList (bfsVerts_mem_connectedComponentsList u) hC hne
      hu_in_self huC
  rw [← hCu, bfsVerts_univ_eq_of_reachable hreach]
  exact mem_bfsVerts_iff.mpr ⟨v.2, v.2, G.mem_distinctVertices.mpr v.2,
    G.mem_distinctVertices.mpr v.2, Reachable.rfl⟩

/-- **Theorem 8 (`cor:painting_cographs`, optimization form)**: for every nonempty cograph
instance `inst`, `decodePlan inst.graph (solveCograph inst)` is an optimal painting plan. -/
theorem isOptimalPlan_solveCograph {inst : PaintingInstance}
    (hcog : inst.graph.induced.IsCograph)
    (hne : Nonempty {x // x ∈ inst.graph.vertices}) :
    IsOptimalPlan inst.graph.induced inst.template
      (decodePlan inst.graph (solveCograph inst)) := by
  set comps := connectedComponentsList inst.graph
  have hcomps_nd : comps.Nodup := nodup_connectedComponentsList inst.graph
  obtain ⟨v₀⟩ := hne
  have hcomp0 : bfsVerts inst.graph inst.graph.distinctVertices v₀.1 ∈ comps :=
    bfsVerts_mem_connectedComponentsList v₀
  have hplan : IsPaintingPlan inst.graph.induced inst.template
      (decodePlan inst.graph (solveCograph inst)) := by
    rw [isPaintingPlan_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro hnil
      have hflat : solveCograph inst = [] := decodePlan_eq_nil_iff.mp hnil
      have hne0 := (solveConnectedCograph_spec hcog hcomp0).1
      have hmem_flat : ∀ σ ∈ solveConnectedCograph inst
          (bfsVerts inst.graph inst.graph.distinctVertices v₀.1), σ ∈ solveCograph inst :=
        fun σ hσ ↦ List.mem_flatMap.mpr ⟨_, hcomp0, hσ⟩
      cases hP0 : solveConnectedCograph inst
          (bfsVerts inst.graph inst.graph.distinctVertices v₀.1) with
      | nil => exact hne0 hP0
      | cons hd tl =>
        have := hmem_flat hd (by simp [hP0])
        simp [hflat] at this
    · intro τ hτ
      obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hτ
      obtain ⟨K, hK, hσK⟩ := List.mem_flatMap.mp hσ
      exact ((solveConnectedCograph_spec hcog hK).2.1 σ hσK).1
    · funext v
      rw [totalPainting_apply, ← evalPlanBool_eq_applyPlan]
      set Kv := bfsVerts inst.graph inst.graph.distinctVertices v.1
      have hKv_mem : Kv ∈ comps := bfsVerts_mem_connectedComponentsList v
      have hv_Kv : v.1 ∈ Kv := mem_bfsVerts_iff.mpr ⟨v.2, v.2,
        inst.graph.mem_distinctVertices.mpr v.2, inst.graph.mem_distinctVertices.mpr v.2,
        Reachable.rfl⟩
      -- Any stroke from another component `K' ≠ Kv` does not contain `v.1`.
      have hnot_other : ∀ K' ∈ comps, K' ≠ Kv →
          ∀ σ ∈ solveConnectedCograph inst K', v.1 ∉ σ.1 := by
        intro K' hK' hneK σ hσ hvσ
        have hvK' : v.1 ∈ K' := ((solveConnectedCograph_spec hcog hK').2.1 σ hσ).2 v.1 hvσ
        exact disjoint_of_mem_connectedComponentsList hKv_mem hK' hneK.symm hv_Kv hvK'
      -- Evaluate `evalPlanBool` on the flatMap: only component `Kv` matches `v.1`.
      have heval_flat : ∀ (L : List (List ℕ)), L.Nodup → (∀ K' ∈ L, K' ∈ comps) →
          Kv ∈ L →
          evalPlanBool (L.flatMap (solveConnectedCograph inst)) v.1 =
            evalPlanBool (solveConnectedCograph inst Kv) v.1 := by
        intro L hnd hsub hKvL
        induction L with
        | nil => simp at hKvL
        | cons K' Ks ih =>
          obtain ⟨hK'_not, hnd_Ks⟩ := List.nodup_cons.mp hnd
          rw [List.flatMap_cons, evalPlanBool_append]
          by_cases hEq : K' = Kv
          · subst hEq
            have hnone_Ks : evalPlanBool (Ks.flatMap (solveConnectedCograph inst)) v.1 = none := by
              refine evalPlanBool_eq_none_of_forall_notMem fun σ hσ ↦ ?_
              obtain ⟨K'', hK''Ks, hσK''⟩ := List.mem_flatMap.mp hσ
              have hne'' : K'' ≠ Kv := fun h ↦ hK'_not (h ▸ hK''Ks)
              exact hnot_other K'' (hsub K'' (List.mem_cons_of_mem Kv hK''Ks)) hne'' σ hσK''
            rw [hnone_Ks, Option.none_or]
          · have hKvKs : Kv ∈ Ks := by
              rcases List.mem_cons.mp hKvL with rfl | h
              · exact (hEq rfl).elim
              · exact h
            rw [ih hnd_Ks (fun x hx ↦ hsub x (List.mem_cons_of_mem K' hx)) hKvKs,
              (solveConnectedCograph_spec hcog hKv_mem).2.2.1 v hv_Kv, Option.some_or]
      unfold solveCograph
      rw [heval_flat comps hcomps_nd (fun _ h ↦ h) hKv_mem]
      exact (solveConnectedCograph_spec hcog hKv_mem).2.2.1 v hv_Kv
  rw [isOptimalPlan_iff]
  refine ⟨hplan, fun Q hQ ↦ ?_⟩
  rw [length_decodePlan]
  unfold solveCograph
  rw [List.length_flatMap]
  -- Partition `Q` by component using classical decidability: each stroke of `Q` belongs to a
  -- unique component `K ∈ comps`.
  classical
  let filtQ (K : List ℕ) : List (Stroke {x // x ∈ inst.graph.vertices} ℕ) :=
    Q.filter fun τ ↦ decide (∃ u ∈ τ.area, u.1 ∈ K)
  have hQ_len_ge : (comps.map fun K ↦ (filtQ K).length).sum ≤ Q.length := by
    have hsum_filter : ∀ (L : List (List ℕ)), L.Nodup → (∀ K ∈ L, K ∈ comps) →
        ∀ (R : List (Stroke {x // x ∈ inst.graph.vertices} ℕ)),
          (∀ τ ∈ R, IsPaintingArea inst.graph.induced τ.area) →
          (L.map fun K ↦ (R.filter fun τ ↦ decide (∃ u ∈ τ.area, u.1 ∈ K)).length).sum ≤
            R.length := by
      intro L hnd hsub R hR
      induction R with
      | nil => simp
      | cons τ Rs ih =>
        have hτ := hR τ List.mem_cons_self
        have hRs := fun σ hσ ↦ hR σ (List.mem_cons_of_mem τ hσ)
        have hsum_step :
            (L.map fun K ↦ ((τ :: Rs).filter fun s ↦ decide (∃ u ∈ s.area, u.1 ∈ K)).length).sum =
            (L.map fun K ↦ if decide (∃ u ∈ τ.area, u.1 ∈ K) then 1 else 0).sum +
            (L.map fun K ↦ (Rs.filter fun s ↦ decide (∃ u ∈ s.area, u.1 ∈ K)).length).sum := by
          clear ih hnd hsub
          induction L with
          | nil => simp
          | cons K Ks ihL =>
            simp only [List.map_cons, List.sum_cons]
            rw [ihL, List.filter_cons]
            by_cases h : ∃ u ∈ τ.area, u.1 ∈ K <;> simp [h] <;> omega
        rw [hsum_step, List.length_cons]
        have hle1 : (L.map fun K ↦ if decide (∃ u ∈ τ.area, u.1 ∈ K) then 1 else 0).sum ≤ 1 := by
          clear ih hsum_step hRs
          induction L with
          | nil => simp
          | cons K Ks ihL =>
            obtain ⟨hK_not, hnd_Ks⟩ := List.nodup_cons.mp hnd
            simp only [List.map_cons, List.sum_cons]
            by_cases hhit : ∃ u ∈ τ.area, u.1 ∈ K
            · simp only [hhit, decide_true, ↓reduceIte]
              have hzero : (Ks.map fun K' ↦ if decide (∃ u ∈ τ.area, u.1 ∈ K') then 1 else 0).sum =
                  0 := by
                rw [List.sum_eq_zero_iff]
                intro x hx
                obtain ⟨K', hK'Ks, rfl⟩ := List.mem_map.mp hx
                have hnot : ¬ ∃ w ∈ τ.area, w.1 ∈ K' := by
                  rintro ⟨w, hwτ, hwK'⟩
                  obtain ⟨u, huτ, huK⟩ := hhit
                  have hwK : w.1 ∈ K :=
                    subset_component_of_isPaintingArea hτ (hsub K List.mem_cons_self) huτ huK w hwτ
                  have hne' : K ≠ K' := fun h ↦ hK_not (h ▸ hK'Ks)
                  exact disjoint_of_mem_connectedComponentsList
                    (hsub K List.mem_cons_self) (hsub K' (List.mem_cons_of_mem K hK'Ks))
                    hne' hwK hwK'
                simp [hnot]
              omega
            · simp only [hhit, decide_false, Bool.false_eq_true, ↓reduceIte, zero_add]
              exact ihL hnd_Ks (fun x hx ↦ hsub x (List.mem_cons_of_mem K hx))
        have hih := ih hRs
        omega
    exact hsum_filter comps hcomps_nd (fun _ h ↦ h) Q (fun τ hτ ↦ hQ.area_isPaintingArea hτ)
  have hcomp_le : ∀ K ∈ comps, (solveConnectedCograph inst K).length ≤ (filtQ K).length := by
    intro K hK
    refine (solveConnectedCograph_spec hcog hK).2.2.2 (filtQ K) ?_ ?_
    · intro τ hτ
      obtain ⟨hτQ, hhit⟩ := List.mem_filter.mp hτ
      obtain ⟨u, huτ, huK⟩ := of_decide_eq_true hhit
      have harea := hQ.area_isPaintingArea hτQ
      exact ⟨harea, subset_component_of_isPaintingArea harea hK huτ huK⟩
    · intro v hvK
      have hvQ : applyPlan Q emptyPainting v = some (inst.template v) :=
        congrFun hQ.applyPlan_eq v
      -- Filtering out strokes disjoint from `K` does not change `applyPlan` on `v ∈ K`.
      have hfilt_eq : ∀ (R : List (Stroke {x // x ∈ inst.graph.vertices} ℕ))
          (p : Painting {x // x ∈ inst.graph.vertices} ℕ),
          (∀ τ ∈ R, IsPaintingArea inst.graph.induced τ.area) →
          applyPlan (R.filter fun τ ↦ decide (∃ u ∈ τ.area, u.1 ∈ K)) p v = applyPlan R p v := by
        intro R
        induction R with
        | nil => intro _ _; simp [applyPlan_nil]
        | cons τ Rs ih =>
          intro p hR
          have hRs := fun s hs ↦ hR s (List.mem_cons_of_mem τ hs)
          simp only [List.filter_cons, applyPlan_cons]
          by_cases hhit : ∃ u ∈ τ.area, u.1 ∈ K
          · simp only [hhit, decide_true, ↓reduceIte, applyPlan_cons]
            exact ih (applyStroke τ p) hRs
          · simp only [hhit, decide_false, Bool.false_eq_true, ↓reduceIte]
            have hv_not : v ∉ τ.area := fun hvτ ↦ hhit ⟨v, hvτ, hvK⟩
            have hgen : ∀ (S : List (Stroke {x // x ∈ inst.graph.vertices} ℕ))
                (p₁ p₂ : Painting {x // x ∈ inst.graph.vertices} ℕ),
                p₁ v = p₂ v → applyPlan S p₁ v = applyPlan S p₂ v := by
              intro S
              induction S with
              | nil => intro p₁ p₂ h; simpa [applyPlan_nil] using h
              | cons σ Ss ihS =>
                intro p₁ p₂ h
                simp only [applyPlan_cons]
                refine ihS _ _ ?_
                by_cases hvm : v ∈ σ.area
                · rw [applyStroke_of_mem hvm, applyStroke_of_mem hvm]
                · rw [applyStroke_of_notMem hvm, applyStroke_of_notMem hvm, h]
            exact (ih p hRs).trans (hgen Rs p (applyStroke τ p)
              (applyStroke_of_notMem hv_not).symm)
      rw [hfilt_eq Q emptyPainting (fun τ hτ ↦ hQ.area_isPaintingArea hτ)]
      exact hvQ
  have hsum_le : (comps.map fun K ↦ (solveConnectedCograph inst K).length).sum ≤
      (comps.map fun K ↦ (filtQ K).length).sum := by
    have hgen : ∀ (L : List (List ℕ)), (∀ K ∈ L, K ∈ comps) →
        (L.map fun K ↦ (solveConnectedCograph inst K).length).sum ≤
          (L.map fun K ↦ (filtQ K).length).sum := by
      intro L hsub
      induction L with
      | nil => simp
      | cons K Ks ih =>
        simp only [List.map_cons, List.sum_cons]
        exact Nat.add_le_add (hcomp_le K (hsub K List.mem_cons_self))
          (ih (fun x hx ↦ hsub x (List.mem_cons_of_mem K hx)))
    exact hgen comps (fun _ h ↦ h)
  exact hsum_le.trans hQ_len_ge

/-- **Theorem 8 (`cor:painting_cographs`)**: the decision problem **Miniature Painting** restricted
to cographs belongs to `Cslib.Complexity.P encPaintingDecisionInstance`. -/
theorem cor_painting_cographs :
    MiniaturePaintingLang (fun inst ↦ inst.graph.induced.IsCograph) ∈
      Cslib.Complexity.P encPaintingDecisionInstance := by
  rw [Cslib.Complexity.mem_P]
  let decider (x : PaintingDecisionInstance) : Bool :=
    isCographBool x.inst.graph &&
      !x.inst.graph.distinctVertices.isEmpty &&
      decide ((solveCograph x.inst).length ≤ x.bound)
  refine ⟨decider, ?_, ?_⟩
  · dsimp only [decider]
    have hinst : ComputableInPolyTime PaintingDecisionInstance.inst
        encPaintingDecisionInstance encPaintingInstance :=
      computableInPolyTime_paintingDecisionInstance_inst
    have hG : ComputableInPolyTime (fun x : PaintingDecisionInstance ↦ x.inst.graph)
        encPaintingDecisionInstance encGraph :=
      encPaintingInstance_graph_polyTime hinst
    have hcog : ComputableInPolyTime (fun x : PaintingDecisionInstance ↦ isCographBool x.inst.graph)
        encPaintingDecisionInstance encBool :=
      computableInPolyTime_isCographBool.comp hG
    have hne : ComputableInPolyTime
        (fun x : PaintingDecisionInstance ↦ !x.inst.graph.distinctVertices.isEmpty)
        encPaintingDecisionInstance encBool :=
      ComputableInPolyTime.bool_not.comp
        ((ComputableInPolyTime.listIsEmpty' encNat).comp
          (Graph.computableInPolyTime_distinctVertices.comp hG))
    have hlen : ComputableInPolyTime
        (fun x : PaintingDecisionInstance ↦ (solveCograph x.inst).length)
        encPaintingDecisionInstance encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.length_list encEncodedStroke).comp
          (computableInPolyTime_solveCograph.comp hinst))
    have hle : ComputableInPolyTime
        (fun x : PaintingDecisionInstance ↦ decide ((solveCograph x.inst).length ≤ x.bound))
        encPaintingDecisionInstance encBool :=
      ComputableInPolyTime.binary_le' hlen computableInPolyTime_paintingDecisionInstance_bound
    exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hcog hne) hle
  · intro x
    dsimp only [decider]
    rw [mem_miniaturePaintingLang_iff, canPaintInLe_iff, Bool.and_eq_true, Bool.and_eq_true,
      Bool.not_eq_true', List.isEmpty_eq_false_iff, decide_eq_true_eq, isCographBool_eq_true_iff]
    constructor
    · rintro ⟨hcog, P, hP, hPlen⟩
      have hpos : 0 < P.length := List.length_pos_iff.mpr hP.ne_nil
      obtain ⟨v₀, _⟩ := (hP.area_isPaintingArea (List.getElem_mem hpos)).nonempty
      have hVne : x.inst.graph.distinctVertices ≠ [] :=
        List.ne_nil_of_mem (x.inst.graph.mem_distinctVertices.mpr v₀.2)
      have hopt := isOptimalPlan_solveCograph hcog ⟨v₀⟩
      have hopt_le : (solveCograph x.inst).length ≤ P.length := by
        simpa [length_decodePlan] using hopt.length_le hP
      exact ⟨⟨hcog, hVne⟩, hopt_le.trans hPlen⟩
    · rintro ⟨⟨hcog, hVne⟩, hle⟩
      have hne : Nonempty {v // v ∈ x.inst.graph.vertices} := by
        cases hV : x.inst.graph.distinctVertices with
        | nil => exact (hVne hV).elim
        | cons v _ =>
          exact ⟨⟨v, x.inst.graph.mem_distinctVertices.mp (by simp [hV])⟩⟩
      have hopt := isOptimalPlan_solveCograph hcog hne
      exact ⟨hcog, decodePlan x.inst.graph (solveCograph x.inst), hopt.isPaintingPlan,
        by simpa [length_decodePlan] using hle⟩

end CographSolver

end Papers.arxiv_2602_00690
