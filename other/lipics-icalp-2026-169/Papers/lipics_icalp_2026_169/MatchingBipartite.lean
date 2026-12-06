module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Bodirsky and Armin Weiß, "The
   Complexity of Finding Coset-Generating Polymorphisms and the Promise Metaproblem",
   lipics-icalp-2026-169, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2026.169. Original paper
   copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Complexity.Problems.Graph
public import CslibFrontier.Computability.Complexity.Problems.NAEThreeSAT
public import CslibFrontier.Computability.Complexity.Problems.OneInThreeSAT
public import CslibFrontier.Computability.Complexity.Reduction
public import CslibFrontier.Logics.Propositional.CNF
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
import CslibFrontier.Computability.Complexity.Classes.NP.Closure
import CslibFrontier.Computability.Complexity.Problems.OneInThreeSAT.Reduction
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Logics.Propositional.CNF.ExactThree
import CslibFrontier.Logics.Propositional.CNF.NotAllEqual
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-!
# NP-Completeness of Partitioning Edges into a Matching and a Bipartite Graph

This module formalizes **Lemma 16** and **Lemma 20** (Appendix A) of the paper: deciding whether
the edge set of a finite undirected simple graph can be partitioned into a matching and the edge set
of a bipartite graph is NP-complete, via reduction from positive not-all-equal 3-SAT (composed
with `Cslib.Complexity.toNAEEUThreeSAT` from `PositiveOneInExactThreeSAT`).

It also provides `normWithStar`, which normalizes an arbitrary encoded graph to consecutive
vertices `0, ..., N - 1` with a disjoint `K_{1,4}` star attached, preserving membership in
`MatchingBipartite` for use in **Theorem 1 / Theorem 13**.
-/

public section

namespace Papers.lipics_icalp_2026_169

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

/-- A graph `G` has a `(2, 1)`-edge partition (matching plus bipartite graph) if its induced
simple graph on declared vertices decomposes into edge-disjoint simple graphs `M` (a matching,
every vertex having degree at most 1) and `B` (bipartite). -/
@[expose] public def HasMatchingBipartitePartition (G : Graph) : Prop :=
  ∃ (M B : SimpleGraph {v // v ∈ G.vertices}),
    Disjoint M B ∧ M ⊔ B = G.induced ∧ (∀ v, (M.neighborSet v).Subsingleton) ∧ B.IsBipartite

/-- The decision problem **Matching-plus-Bipartite** (`(2, 1)` graph coloring) from **Lemma 16**
and **Lemma 20**. -/
@[expose] public def MatchingBipartite : Set Graph :=
  {G | HasMatchingBipartitePartition G}

theorem mem_matchingBipartite_iff (G : Graph) :
    G ∈ MatchingBipartite ↔ HasMatchingBipartitePartition G := Iff.rfl

/-- A graph has a matching-plus-bipartite edge partition if and only if its vertices admit a
`Bool`-coloring such that every vertex has at most one monochromatic neighbor. -/
theorem hasMatchingBipartitePartition_iff_coloring (G : Graph) :
    HasMatchingBipartitePartition G ↔
      ∃ col : ℕ → Bool, ∀ u ∈ G.vertices, ∀ v₁ ∈ G.vertices, ∀ v₂ ∈ G.vertices,
        G.toSimpleGraph.Adj u v₁ → G.toSimpleGraph.Adj u v₂ →
        col u = col v₁ → col u = col v₂ → v₁ = v₂ := by
  have hfin2 : ∀ a b : Fin 2, decide (a = 0) = decide (b = 0) → a = b := by decide
  constructor
  · rintro ⟨M, B, _, hunion, hmatch, hbip⟩
    obtain ⟨C⟩ := hbip
    let col : ℕ → Bool := fun u => if h : u ∈ G.vertices then decide (C ⟨u, h⟩ = 0) else false
    refine ⟨col, fun u hu v₁ hv₁ v₂ hv₂ hadj₁ hadj₂ hcol₁ hcol₂ => ?_⟩
    have hsub₁ : (M ⊔ B).Adj ⟨u, hu⟩ ⟨v₁, hv₁⟩ := by rw [hunion]; exact hadj₁
    have hsub₂ : (M ⊔ B).Adj ⟨u, hu⟩ ⟨v₂, hv₂⟩ := by rw [hunion]; exact hadj₂
    have hm₁ : M.Adj ⟨u, hu⟩ ⟨v₁, hv₁⟩ := by
      rcases hsub₁ with hm | hb
      · exact hm
      · have hne := C.valid hb
        have h1 : decide (C ⟨u, hu⟩ = 0) = decide (C ⟨v₁, hv₁⟩ = 0) := by
          simpa [col, hu, hv₁] using hcol₁
        exact absurd (hfin2 _ _ h1) hne
    have hm₂ : M.Adj ⟨u, hu⟩ ⟨v₂, hv₂⟩ := by
      rcases hsub₂ with hm | hb
      · exact hm
      · have hne := C.valid hb
        have h1 : decide (C ⟨u, hu⟩ = 0) = decide (C ⟨v₂, hv₂⟩ = 0) := by
          simpa [col, hu, hv₂] using hcol₂
        exact absurd (hfin2 _ _ h1) hne
    exact congrArg Subtype.val ((hmatch ⟨u, hu⟩) hm₁ hm₂)
  · rintro ⟨col, hcol⟩
    let M : SimpleGraph {v // v ∈ G.vertices} :=
      { Adj := fun u v => G.induced.Adj u v ∧ col u.1 = col v.1
        symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
        loopless := ⟨fun _ h => G.induced.loopless.irrefl _ h.1⟩ }
    let B : SimpleGraph {v // v ∈ G.vertices} :=
      { Adj := fun u v => G.induced.Adj u v ∧ col u.1 ≠ col v.1
        symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
        loopless := ⟨fun _ h => G.induced.loopless.irrefl _ h.1⟩ }
    refine ⟨M, B, ?_, ?_, ?_, ?_⟩
    · rw [disjoint_iff_inf_le]
      intro u v ⟨hm, hb⟩
      exact hb.2 hm.2
    · ext u v
      simp only [SimpleGraph.sup_adj, M, B]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        by_cases hc : col u.1 = col v.1
        · exact Or.inl ⟨h, hc⟩
        · exact Or.inr ⟨h, hc⟩
    · intro u v₁ hv₁ v₂ hv₂
      exact Subtype.ext (hcol u.1 u.2 v₁.1 v₁.2 v₂.1 v₂.2 hv₁.1 hv₂.1 hv₁.2 hv₂.2)
    · refine ⟨SimpleGraph.Coloring.mk (fun v => if col v.1 then 0 else 1) ?_⟩
      intro u v ⟨_, hne⟩
      cases hu : col u.1 <;> cases hv : col v.1 <;> simp_all

/-- Certificate verifier for `MatchingBipartite`: interprets the Boolean certificate at each
declared vertex's first occurrence as a 2-coloring and checks that every vertex has at most one
monochromatic neighbor. -/
@[expose] public def matchingBipartiteVerifier (p : Graph × List Bool) : Bool :=
  let G := p.1
  let w := p.2
  G.vertices.all fun u =>
    let cu := w.getD (G.vertices.idxOf u) false
    G.vertices.all fun v₁ =>
      G.vertices.all fun v₂ =>
        !(G.adjBool u v₁ && G.adjBool u v₂ &&
          (cu == w.getD (G.vertices.idxOf v₁) false) &&
          (cu == w.getD (G.vertices.idxOf v₂) false) &&
          !(v₁ == v₂))

@[fun_prop]
private theorem computableInPolyTime_matchingBipartiteVerifier :
    ComputableInPolyTime matchingBipartiteVerifier (encPair encGraph encBits) encBool := by
  unfold matchingBipartiteVerifier
  fun_prop

/-- `MatchingBipartite` belongs to `NP`. -/
theorem matchingBipartite_mem_NP : MatchingBipartite ∈ NP encGraph := by
  refine ⟨Polynomial.X, matchingBipartiteVerifier,
    computableInPolyTime_matchingBipartiteVerifier, fun G => ?_⟩
  simp only [Polynomial.eval_X, MatchingBipartite, Set.mem_ofPred_eq,
    hasMatchingBipartitePartition_iff_coloring]
  constructor
  · rintro ⟨col, hcol⟩
    let w : List Bool :=
      G.vertices.map col ++ List.replicate ((encGraph G).length - G.vertices.length) false
    have hlen : w.length = (encGraph G).length := by
      have hle := G.length_vertices_le_encGraph
      simp only [w, List.length_append, List.length_map, List.length_replicate]
      omega
    have hw_val : ∀ v ∈ G.vertices, w.getD (G.vertices.idxOf v) false = col v := fun v hv => by
      have hidx := List.idxOf_lt_length_iff.2 hv
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hidx]),
        List.getElem?_eq_getElem (by simp [hidx]), Option.getD_some, List.getElem_map,
        List.getElem_idxOf hidx]
    refine ⟨w, hlen, ?_⟩
    simp only [matchingBipartiteVerifier, List.all_eq_true]
    intro u hu v₁ hv₁ v₂ hv₂
    by_contra hbad
    rw [Bool.not_eq_true, Bool.not_eq_false', Bool.and_eq_true, Bool.and_eq_true,
      Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hbad
    rcases hbad with ⟨⟨⟨⟨h1, h2⟩, hc1⟩, hc2⟩, hne⟩
    rw [beq_iff_eq, hw_val u hu, hw_val v₁ hv₁] at hc1
    rw [beq_iff_eq, hw_val u hu, hw_val v₂ hv₂] at hc2
    rw [beq_eq_false_iff_ne] at hne
    exact hne (hcol u hu v₁ hv₁ v₂ hv₂ ((Graph.adjBool_eq_true_iff G u v₁).1 h1)
      ((Graph.adjBool_eq_true_iff G u v₂).1 h2) hc1 hc2)
  · rintro ⟨w, -, hw⟩
    refine ⟨fun v => w.getD (G.vertices.idxOf v) false, ?_⟩
    intro u hu v₁ hv₁ v₂ hv₂ hadj₁ hadj₂ hc₁ hc₂
    dsimp only at hc₁ hc₂
    simp only [matchingBipartiteVerifier, List.all_eq_true] at hw
    have h1 := ((hw u hu) v₁ hv₁) v₂ hv₂
    have hadj₁' : G.adjBool u v₁ = true := (Graph.adjBool_eq_true_iff G u v₁).2 hadj₁
    have hadj₂' : G.adjBool u v₂ = true := (Graph.adjBool_eq_true_iff G u v₂).2 hadj₂
    rw [Bool.not_eq_true', ← hc₁, ← hc₂] at h1
    simp only [hadj₁', hadj₂', beq_self_eq_true, Bool.true_and,
      Bool.not_eq_false', beq_iff_eq] at h1
    exact h1

/-! ### Reduction from `PositiveOneInExactThreeSAT` (Appendix A) -/

/-- Literal vertex index `3 * i + j` for clause `i` and literal slot `j`. -/
@[expose] public def litV (i j : ℕ) : ℕ := 3 * i + j

/-- Variable gadget vertex index `3 * m + 2 * k + l`. -/
@[expose] public def varV (m k l : ℕ) : ℕ := 3 * m + 2 * k + l

private lemma polyTime_cons {γ α : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {h : γ → α} {t : γ → List α}
    (hh : ComputableInPolyTime h encIn encA)
    (ht : ComputableInPolyTime t encIn (encList encA)) :
    ComputableInPolyTime (fun x => h x :: t x) encIn (encList encA) :=
  (cons encA).comp (hh.prod ht)

private lemma polyTime_append {γ α : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {l₁ l₂ : γ → List α}
    (h₁ : ComputableInPolyTime l₁ encIn (encList encA))
    (h₂ : ComputableInPolyTime l₂ encIn (encList encA)) :
    ComputableInPolyTime (fun x => l₁ x ++ l₂ x) encIn (encList encA) :=
  (listAppend encA).comp (h₁.prod h₂)

/-- A 5-clique `K_5`, which has no matching-plus-bipartite partition (used for syntax fallback). -/
@[expose] public def k5Graph : Graph :=
  { vertices := [0, 1, 2, 3, 4]
    edges := [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)] }

private theorem k5Graph_adj {x y : ℕ} (hx : x < 5) (hy : y < 5) (hne : x ≠ y) :
    k5Graph.toSimpleGraph.Adj x y := by
  rw [Graph.toSimpleGraph_adj]
  refine ⟨hne, ?_⟩
  interval_cases x <;> interval_cases y <;> simp_all [k5Graph]

private theorem k5Graph_not_mem : k5Graph ∉ MatchingBipartite := by
  simp only [MatchingBipartite, Set.mem_ofPred_eq, hasMatchingBipartitePartition_iff_coloring]
  rintro ⟨col, hcol⟩
  have h5 (u v₁ v₂ : ℕ) (hu : u < 5) (hv₁ : v₁ < 5) (hv₂ : v₂ < 5)
      (h1 : u ≠ v₁) (h2 : u ≠ v₂) (hc1 : col u = col v₁) (hc2 : col u = col v₂) :
      v₁ = v₂ :=
    hcol u (by simp [k5Graph]; omega) v₁ (by simp [k5Graph]; omega)
      v₂ (by simp [k5Graph]; omega)
      (k5Graph_adj hu hv₁ h1) (k5Graph_adj hu hv₂ h2) hc1 hc2
  have htri {a b c : ℕ} (ha : a < 5) (hb : b < 5) (hc : c < 5)
      (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
      ¬ (col a = col b ∧ col a = col c) := by
    rintro ⟨h1, h2⟩
    exact hbc (h5 a b c ha hb hc hab hac h1 h2)
  have hbool5 : ∀ b0 b1 b2 b3 b4 : Bool,
      (b0 = b1 ∧ b0 = b2) ∨ (b0 = b1 ∧ b0 = b3) ∨ (b0 = b1 ∧ b0 = b4) ∨
      (b0 = b2 ∧ b0 = b3) ∨ (b0 = b2 ∧ b0 = b4) ∨ (b0 = b3 ∧ b0 = b4) ∨
      (b1 = b2 ∧ b1 = b3) ∨ (b1 = b2 ∧ b1 = b4) ∨ (b1 = b3 ∧ b1 = b4) ∨
      (b2 = b3 ∧ b2 = b4) := by decide
  rcases hbool5 (col 0) (col 1) (col 2) (col 3) (col 4) with
      h | h | h | h | h | h | h | h | h | h
  · exact htri (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h
  · exact htri (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h
  · exact htri (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h
  · exact htri (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h
  · exact htri (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h
  · exact htri (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h
  · exact htri (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h
  · exact htri (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h
  · exact htri (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h
  · exact htri (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h

/-- Build the Lemma 16 / 20 graph directly from an NAE-3SAT formula `ψ` using literal vertices
`3*i + j` and variable-pair vertices `3*m + 2*k + ℓ` over `vs := ψ.distinctVars`. -/
@[expose] public def graphOfNAE (ψ : CNF ℕ) : Graph :=
  let vs := ψ.distinctVars
  let m := ψ.length
  let n := vs.length
  let triEdges := (List.range m).flatMap fun i =>
    [(litV i 0, litV i 1), (litV i 0, litV i 2), (litV i 1, litV i 2)]
  let pairEdges := (List.range n).map fun k => (varV m k 0, varV m k 1)
  let incEdges := (List.range m).flatMap fun i =>
    (List.range 3).flatMap fun j =>
      let k := vs.idxOf ((ψ.getD i []).getD j (0, true)).1
      [(litV i j, varV m k 0), (litV i j, varV m k 1)]
  { vertices := List.range (3 * m + 2 * n)
    edges := triEdges ++ pairEdges ++ incEdges }

/-- Reduction map from `PositiveOneInExactThreeSAT` CNF formulas to `MatchingBipartite`. -/
@[expose] public def toMatchingBipartite (φ : CNF ℕ) : Graph :=
  if PositiveOneInExactThreeSAT.syntaxCheck φ then
    graphOfNAE (φ.flatMap NAEEUThreeSAT.clause)
  else k5Graph

@[fun_prop]
private theorem computableInPolyTime_litV {γ : Type} {enc : γ ↪ List Bool}
    {fi fj : γ → ℕ} (hi : ComputableInPolyTime fi enc encUnary)
    (hj : ComputableInPolyTime fj enc encUnary) :
    ComputableInPolyTime (fun x => litV (fi x) (fj x)) enc encNat := by
  have h1 : ComputableInPolyTime (fun x => 3 * fi x + fj x) enc encUnary :=
    unary_add' (unary_mul' (const 3) hi) hj
  exact unary_to_binary.comp h1

@[fun_prop]
private theorem computableInPolyTime_varV {γ : Type} {enc : γ ↪ List Bool}
    {fm fk fl : γ → ℕ} (hm : ComputableInPolyTime fm enc encUnary)
    (hk : ComputableInPolyTime fk enc encUnary)
    (hl : ComputableInPolyTime fl enc encUnary) :
    ComputableInPolyTime (fun x => varV (fm x) (fk x) (fl x)) enc encNat := by
  have h1 : ComputableInPolyTime (fun x => 3 * fm x + 2 * fk x + fl x) enc encUnary :=
    unary_add' (unary_add' (unary_mul' (const 3) hm) (unary_mul' (const 2) hk)) hl
  exact unary_to_binary.comp h1

@[fun_prop]
private theorem computableInPolyTime_graphOfNAE :
    ComputableInPolyTime graphOfNAE encCNF encGraph := by
  unfold graphOfNAE
  dsimp only
  have hvs : ComputableInPolyTime CNF.distinctVars encCNF (encList encNat) :=
    SAT.computableInPolyTime_distinctVars
  have hlen : ComputableInPolyTime (fun ψ : CNF ℕ => ψ.length) encCNF encUnary := by
    unfold encCNF
    exact ComputableInPolyTime.length (encList (encPair encNat encBool))
  have hvlen : ComputableInPolyTime (fun ψ : CNF ℕ => ψ.distinctVars.length) encCNF encUnary :=
    (ComputableInPolyTime.length encNat).comp hvs
  have hverts : ComputableInPolyTime
      (fun ψ : CNF ℕ => List.range (3 * ψ.length + 2 * ψ.distinctVars.length))
      encCNF (encList encNat) := by
    have hcnt : ComputableInPolyTime
        (fun ψ : CNF ℕ => 3 * ψ.length + 2 * ψ.distinctVars.length) encCNF encUnary :=
      unary_add' (unary_mul' (const 3) hlen) (unary_mul' (const 2) hvlen)
    have hrange : ComputableInPolyTime
        (fun ψ : CNF ℕ => List.range (3 * ψ.length + 2 * ψ.distinctVars.length))
        encCNF (encList encUnary) :=
      ComputableInPolyTime.range.comp hcnt
    have hmap : ComputableInPolyTime (fun p : CNF ℕ × ℕ => p.2) (encPair encCNF encUnary) encNat :=
      unary_to_binary.comp (snd encCNF encUnary)
    simpa only [List.map_id'] using mapWith hmap id' hrange
  have htri : ComputableInPolyTime (fun ψ : CNF ℕ => (List.range ψ.length).flatMap fun i =>
      [(litV i 0, litV i 1), (litV i 0, litV i 2), (litV i 1, litV i 2)])
      encCNF (encList (encPair encNat encNat)) := by
    have hbody : ComputableInPolyTime (fun p : CNF ℕ × ℕ =>
        [(litV p.2 0, litV p.2 1), (litV p.2 0, litV p.2 2), (litV p.2 1, litV p.2 2)])
        (encPair encCNF encUnary) (encList (encPair encNat encNat)) := by
      have hi : ComputableInPolyTime (fun p : CNF ℕ × ℕ => p.2)
          (encPair encCNF encUnary) encUnary := snd _ _
      have h0 := computableInPolyTime_litV hi (const 0)
      have h1 := computableInPolyTime_litV hi (const 1)
      have h2 := computableInPolyTime_litV hi (const 2)
      exact polyTime_cons (h0.prod h1) (polyTime_cons (h0.prod h2) (polyTime_cons (h1.prod h2)
        (const [])))
    exact flatMapWith hbody id' (range.comp hlen)
  have hpair : ComputableInPolyTime
      (fun ψ : CNF ℕ => (List.range ψ.distinctVars.length).map fun k =>
        (varV ψ.length k 0, varV ψ.length k 1))
      encCNF (encList (encPair encNat encNat)) := by
    have hbody : ComputableInPolyTime
        (fun p : CNF ℕ × ℕ => (varV p.1.length p.2 0, varV p.1.length p.2 1))
        (encPair encCNF encUnary) (encPair encNat encNat) := by
      have hm : ComputableInPolyTime (fun p : CNF ℕ × ℕ => p.1.length)
          (encPair encCNF encUnary) encUnary := hlen.comp (fst _ _)
      have hk : ComputableInPolyTime (fun p : CNF ℕ × ℕ => p.2)
          (encPair encCNF encUnary) encUnary := snd _ _
      have h0 := computableInPolyTime_varV hm hk (const 0)
      have h1 := computableInPolyTime_varV hm hk (const 1)
      exact h0.prod h1
    exact mapWith hbody id' (range.comp hvlen)
  have hinc : ComputableInPolyTime (fun ψ : CNF ℕ => (List.range ψ.length).flatMap fun i =>
      (List.range 3).flatMap fun j =>
        let k := ψ.distinctVars.idxOf ((ψ.getD i []).getD j (0, true)).1
        [(litV i j, varV ψ.length k 0), (litV i j, varV ψ.length k 1)])
      encCNF (encList (encPair encNat encNat)) := by
    have hinner : ComputableInPolyTime (fun p : (CNF ℕ × ℕ) × ℕ =>
        let k := p.1.1.distinctVars.idxOf ((p.1.1.getD p.1.2 []).getD p.2 (0, true)).1
        [(litV p.1.2 p.2, varV p.1.1.length k 0), (litV p.1.2 p.2, varV p.1.1.length k 1)])
        (encPair (encPair encCNF encUnary) encUnary) (encList (encPair encNat encNat)) := by
      have hψ : ComputableInPolyTime (fun p : (CNF ℕ × ℕ) × ℕ => p.1.1)
          (encPair (encPair encCNF encUnary) encUnary) encCNF := (fst _ _).comp (fst _ _)
      have hi : ComputableInPolyTime (fun p : (CNF ℕ × ℕ) × ℕ => p.1.2)
          (encPair (encPair encCNF encUnary) encUnary) encUnary := (snd _ _).comp (fst _ _)
      have hj : ComputableInPolyTime (fun p : (CNF ℕ × ℕ) × ℕ => p.2)
          (encPair (encPair encCNF encUnary) encUnary) encUnary := snd _ _
      have hcl : ComputableInPolyTime (fun p : (CNF ℕ × ℕ) × ℕ => p.1.1.getD p.1.2 [])
          (encPair (encPair encCNF encUnary) encUnary) (encList (encPair encNat encBool)) :=
        listGetDWithInput (encA := encList (encPair encNat encBool))
          (by simpa [encCNF] using hψ) hi []
      have hlit : ComputableInPolyTime (fun p : (CNF ℕ × ℕ) × ℕ =>
          ((p.1.1.getD p.1.2 []).getD p.2 (0, true)).1)
          (encPair (encPair encCNF encUnary) encUnary) encNat :=
        (fst encNat encBool).comp (listGetDWithInput hcl hj (0, true))
      have hk : ComputableInPolyTime (fun p : (CNF ℕ × ℕ) × ℕ =>
          p.1.1.distinctVars.idxOf ((p.1.1.getD p.1.2 []).getD p.2 (0, true)).1)
          (encPair (encPair encCNF encUnary) encUnary) encUnary :=
        idxOfWithInput (hvs.comp hψ) hlit
      have hm := hlen.comp hψ
      have hlitV := computableInPolyTime_litV hi hj
      have hvar0 := computableInPolyTime_varV hm hk (const 0)
      have hvar1 := computableInPolyTime_varV hm hk (const 1)
      exact polyTime_cons (hlitV.prod hvar0) (polyTime_cons (hlitV.prod hvar1) (const []))
    have hmid : ComputableInPolyTime (fun p : CNF ℕ × ℕ =>
        (List.range 3).flatMap fun j =>
          let k := p.1.distinctVars.idxOf ((p.1.getD p.2 []).getD j (0, true)).1
          [(litV p.2 j, varV p.1.length k 0), (litV p.2 j, varV p.1.length k 1)])
        (encPair encCNF encUnary) (encList (encPair encNat encNat)) :=
      flatMapWith hinner id' (const (List.range 3))
    exact flatMapWith hmid id' (range.comp hlen)
  have hedges : ComputableInPolyTime (fun ψ : CNF ℕ =>
      ((List.range ψ.length).flatMap fun i =>
        [(litV i 0, litV i 1), (litV i 0, litV i 2), (litV i 1, litV i 2)]) ++
      ((List.range ψ.distinctVars.length).map fun k =>
        (varV ψ.length k 0, varV ψ.length k 1)) ++
      ((List.range ψ.length).flatMap fun i =>
        (List.range 3).flatMap fun j =>
          let k := ψ.distinctVars.idxOf ((ψ.getD i []).getD j (0, true)).1
          [(litV i j, varV ψ.length k 0), (litV i j, varV ψ.length k 1)]))
      encCNF (encList (encPair encNat encNat)) :=
    polyTime_append (polyTime_append htri hpair) hinc
  exact encGraph_mk_polyTime hverts hedges

@[fun_prop]
private theorem computableInPolyTime_toMatchingBipartite :
    ComputableInPolyTime toMatchingBipartite encCNF encGraph := by
  unfold toMatchingBipartite
  have hflat : ComputableInPolyTime (fun φ : CNF ℕ => φ.flatMap NAEEUThreeSAT.clause)
      encCNF encCNF := by
    unfold encCNF
    exact flatMapWith (NAEEUThreeSAT.computableInPolyTime_clause.comp (snd _ _)) id' id'
  exact ite PositiveOneInExactThreeSAT.computableInPolyTime_syntaxCheck
    (computableInPolyTime_graphOfNAE.comp hflat) (const k5Graph)

private theorem positive_clause_flatMap {φ : CNF ℕ}
    (hsyn : PositiveOneInExactThreeSAT.syntaxCheck φ = true) :
    let ψ : CNF ℕ := φ.flatMap NAEEUThreeSAT.clause
    ψ.IsExactThreeDistinct ∧
    (∀ c ∈ ψ, ∀ l ∈ c, l.2 = true) ∧
    (∀ v ∈ ψ.distinctVars, ∃ i₁ i₂ i₃, i₁ < i₂ ∧ i₂ < i₃ ∧ i₃ < ψ.length ∧
      (∃ j₁ < 3, (ψ.getD i₁ []).getD j₁ (0, true) = (v, true)) ∧
      (∃ j₂ < 3, (ψ.getD i₂ []).getD j₂ (0, true) = (v, true)) ∧
      (∃ j₃ < 3, (ψ.getD i₃ []).getD j₃ (0, true) = (v, true))) := by
  have hsyn' := (PositiveOneInExactThreeSAT.syntaxCheck_iff φ).1 hsyn
  let ψ : CNF ℕ := φ.flatMap NAEEUThreeSAT.clause
  have hex3 : ψ.IsExactThreeDistinct := fun c hc => by
    simp only [ψ, List.mem_flatMap] at hc
    obtain ⟨c0, hc0, hc_in⟩ := hc
    exact NAEEUThreeSAT.exact_clause c0 (hsyn'.1 c0 hc0) c hc_in
  have hpos : ∀ c ∈ ψ, ∀ l ∈ c, l.2 = true := fun c hc l hl => by
    simp only [ψ, List.mem_flatMap] at hc
    obtain ⟨c0, hc0, hc_in⟩ := hc
    have hcl := (hsyn'.1 c0 hc0).1
    have hc0pos := (OneSAT.positiveCheck_iff φ).1 hsyn'.2 c0 hc0
    obtain ⟨a, b, d, rfl⟩ := List.length_eq_three.1 hcl
    have ha : a.2 = true := hc0pos a (by simp)
    have hb : b.2 = true := hc0pos b (by simp)
    have hd : d.2 = true := hc0pos d (by simp)
    rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩; rcases d with ⟨d1, d2⟩
    subst ha hb hd
    simp only [NAEEUThreeSAT.clause, Clause.oneNAEEncoding, NAEEUThreeSAT.liftLiteral, List.getD,
      List.mem_cons, List.not_mem_nil, or_false] at hc_in
    rcases hc_in with rfl | rfl | rfl | rfl <;>
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl <;> rfl
  have hψ_len (xs : CNF ℕ) :
      (xs.flatMap NAEEUThreeSAT.clause).length = 4 * xs.length := by
    induction xs with
    | nil => simp
    | cons hd tl ih =>
      have hdlen : (NAEEUThreeSAT.clause hd).length = 4 := by
        simp [NAEEUThreeSAT.clause, Clause.oneNAEEncoding]
      simp [List.flatMap_cons, hdlen, ih]; omega
  have hget4_aux : ∀ (xs : CNF ℕ) (p r : ℕ), p < xs.length → r < 4 →
      4 * p + r < (xs.flatMap NAEEUThreeSAT.clause).length ∧
      (xs.flatMap NAEEUThreeSAT.clause).getD (4 * p + r) [] =
        (NAEEUThreeSAT.clause (xs.getD p [])).getD r [] := by
    intro xs
    induction xs with
    | nil => intro p _ hp _; simp at hp
    | cons hd tl ih =>
      intro p r hp hr
      have hdlen : (NAEEUThreeSAT.clause hd).length = 4 := by
        simp [NAEEUThreeSAT.clause, Clause.oneNAEEncoding]
      rcases p with _ | p'
      · refine ⟨by simp [List.flatMap_cons, hdlen]; omega, ?_⟩
        simp only [Nat.mul_zero, Nat.zero_add, List.flatMap_cons, List.getD_cons_zero]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hdlen, hr]),
          ← List.getD_eq_getElem?_getD]
      · have hp' : p' < tl.length := by simpa using hp
        obtain ⟨ih_lt, ih_eq⟩ := ih p' r hp' hr
        refine ⟨by simp only [List.flatMap_cons, List.length_append, hdlen]; omega, ?_⟩
        simp only [List.flatMap_cons, List.getD_cons_succ]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [hdlen]; omega),
          hdlen, show 4 * (p' + 1) + r - 4 = 4 * p' + r by omega, ← List.getD_eq_getElem?_getD]
        exact ih_eq
  refine ⟨hex3, hpos, fun v hv => ?_⟩
  rw [CNF.mem_distinctVars, CNF.mem_vars] at hv
  obtain ⟨c, hc, bv, hl⟩ := hv
  simp only [List.mem_flatMap] at hc
  obtain ⟨c0, hc0, hc_in⟩ := hc
  obtain ⟨p, hp, rfl⟩ := List.mem_iff_getElem.1 hc0
  have hcl := (hsyn'.1 φ[p] hc0).1
  have hc0pos := (OneSAT.positiveCheck_iff φ).1 hsyn'.2 φ[p] hc0
  obtain ⟨a, b, d, hpat⟩ := List.length_eq_three.1 hcl
  have ha : a.2 = true := hc0pos a (by simp [hpat])
  have hb : b.2 = true := hc0pos b (by simp [hpat])
  have hd : d.2 = true := hc0pos d (by simp [hpat])
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩; rcases d with ⟨d1, d2⟩
  subst ha hb hd
  rw [hpat] at hc_in
  have hbv : bv = true := hpos _ (List.mem_flatMap.2 ⟨φ[p], hc0, by rw [hpat]; exact hc_in⟩)
    (v, bv) hl
  subst hbv
  have hl1 : v = a1 + 1 ∨ v = b1 + 1 ∨ v = d1 + 1 ∨ v = 0 := by
    simp only [NAEEUThreeSAT.clause, Clause.oneNAEEncoding, NAEEUThreeSAT.liftLiteral, List.getD,
      List.mem_cons, List.not_mem_nil, or_false] at hc_in
    rcases hc_in with rfl | rfl | rfl | rfl <;>
      · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hl
        rcases hl with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
  have hfp : φ.getD p [] = [(a1, true), (b1, true), (d1, true)] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp, Option.getD_some, hpat]
  have hg (r : ℕ) (hr : r < 4) := hget4_aux φ p r hp hr
  rcases hl1 with rfl | rfl | rfl | rfl
  · refine ⟨4 * p + 0, 4 * p + 1, 4 * p + 2, by omega, by omega, (hg 2 (by omega)).1, ?_⟩
    refine ⟨⟨0, by omega, ?_⟩, ⟨0, by omega, ?_⟩, ⟨0, by omega, ?_⟩⟩
    · rw [(hg 0 (by omega)).2, hfp]; rfl
    · rw [(hg 1 (by omega)).2, hfp]; rfl
    · rw [(hg 2 (by omega)).2, hfp]; rfl
  · refine ⟨4 * p + 0, 4 * p + 1, 4 * p + 3, by omega, by omega, (hg 3 (by omega)).1, ?_⟩
    refine ⟨⟨1, by omega, ?_⟩, ⟨1, by omega, ?_⟩, ⟨0, by omega, ?_⟩⟩
    · rw [(hg 0 (by omega)).2, hfp]; rfl
    · rw [(hg 1 (by omega)).2, hfp]; rfl
    · rw [(hg 3 (by omega)).2, hfp]; rfl
  · refine ⟨4 * p + 0, 4 * p + 2, 4 * p + 3, by omega, by omega, (hg 3 (by omega)).1, ?_⟩
    refine ⟨⟨2, by omega, ?_⟩, ⟨1, by omega, ?_⟩, ⟨1, by omega, ?_⟩⟩
    · rw [(hg 0 (by omega)).2, hfp]; rfl
    · rw [(hg 2 (by omega)).2, hfp]; rfl
    · rw [(hg 3 (by omega)).2, hfp]; rfl
  · refine ⟨4 * p + 1, 4 * p + 2, 4 * p + 3, by omega, by omega, (hg 3 (by omega)).1, ?_⟩
    refine ⟨⟨2, by omega, ?_⟩, ⟨2, by omega, ?_⟩, ⟨2, by omega, ?_⟩⟩
    · rw [(hg 1 (by omega)).2, hfp]; rfl
    · rw [(hg 2 (by omega)).2, hfp]; rfl
    · rw [(hg 3 (by omega)).2, hfp]; rfl

private theorem graphOfNAE_mem_iff {ψ : CNF ℕ}
    (hex3 : ψ.IsExactThreeDistinct) (hpos : ∀ c ∈ ψ, ∀ l ∈ c, l.2 = true)
    (h3 : ∀ v ∈ ψ.distinctVars, ∃ i₁ i₂ i₃, i₁ < i₂ ∧ i₂ < i₃ ∧ i₃ < ψ.length ∧
      (∃ j₁ < 3, (ψ.getD i₁ []).getD j₁ (0, true) = (v, true)) ∧
      (∃ j₂ < 3, (ψ.getD i₂ []).getD j₂ (0, true) = (v, true)) ∧
      (∃ j₃ < 3, (ψ.getD i₃ []).getD j₃ (0, true) = (v, true))) :
    graphOfNAE ψ ∈ MatchingBipartite ↔ ψ.NAESatisfiable := by
  let vs := ψ.distinctVars
  let m := ψ.length
  let n := vs.length
  have hmem_v (i j : ℕ) (hi : i < m) (hj : j < 3) :
      ((ψ.getD i []).getD j (0, true)).1 ∈ vs := by
    rw [CNF.mem_distinctVars, CNF.mem_vars]
    have hcl : ψ[i].length = 3 := (hex3 _ (List.getElem_mem hi)).1
    have hget : (ψ.getD i []).getD j (0, true) = (ψ[i]'hi)[j]'(by omega) := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
        Option.getD_some, List.getElem?_eq_getElem (by omega : j < ψ[i].length),
        Option.getD_some]
    refine ⟨ψ[i], List.getElem_mem hi, ((ψ.getD i []).getD j (0, true)).2, ?_⟩
    rw [Prod.mk.eta, hget]
    exact List.getElem_mem (by omega)
  have hidx_lt (i j : ℕ) (hi : i < m) (hj : j < 3) :
      vs.idxOf ((ψ.getD i []).getD j (0, true)).1 < n :=
    List.idxOf_lt_length_iff.2 (hmem_v i j hi hj)
  have hadj_tri {i j₁ j₂ : ℕ} (hi : i < m) (hj₁ : j₁ < 3) (hj₂ : j₂ < 3) (hne : j₁ ≠ j₂) :
      (graphOfNAE ψ).toSimpleGraph.Adj (litV i j₁) (litV i j₂) := by
    rw [Graph.toSimpleGraph_adj]
    refine ⟨by simp only [litV]; omega, ?_⟩
    have hdir (a b : ℕ) (ha : a < 3) (hb : b < 3) (hab : a < b) :
        (litV i a, litV i b) ∈ (graphOfNAE ψ).edges := by
      simp only [graphOfNAE, List.mem_append]
      left; left
      rw [List.mem_flatMap]
      refine ⟨i, List.mem_range.2 hi, ?_⟩
      interval_cases a <;> interval_cases b <;> simp_all
    rcases lt_trichotomy j₁ j₂ with h | rfl | h
    · exact Or.inl (hdir j₁ j₂ hj₁ hj₂ h)
    · exact absurd rfl hne
    · exact Or.inr (hdir j₂ j₁ hj₂ hj₁ h)
  have hadj_pair {k : ℕ} (hk : k < n) :
      (graphOfNAE ψ).toSimpleGraph.Adj (varV m k 0) (varV m k 1) := by
    rw [Graph.toSimpleGraph_adj]
    refine ⟨by simp only [varV]; omega, Or.inl ?_⟩
    simp only [graphOfNAE, List.mem_append]
    left; right
    exact List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩
  have hadj_inc {i j l : ℕ} (hi : i < m) (hj : j < 3) (hl : l < 2) :
      (graphOfNAE ψ).toSimpleGraph.Adj (litV i j)
        (varV m (vs.idxOf ((ψ.getD i []).getD j (0, true)).1) l) := by
    rw [Graph.toSimpleGraph_adj]
    refine ⟨by simp only [litV, varV]; omega, Or.inl ?_⟩
    simp only [graphOfNAE, List.mem_append]
    right
    rw [List.mem_flatMap]
    refine ⟨i, List.mem_range.2 hi, List.mem_flatMap.2 ⟨j, List.mem_range.2 hj, ?_⟩⟩
    interval_cases l
    · simp [m, vs]
    · simp [m, vs]
  rw [MatchingBipartite, Set.mem_ofPred_eq, hasMatchingBipartitePartition_iff_coloring]
  constructor
  · rintro ⟨col, hcol⟩
    let σ : ℕ → Bool := fun v => !(col (varV m (vs.idxOf v) 0))
    have hvmem (u : ℕ) (hu : u < 3 * m + 2 * n) : u ∈ (graphOfNAE ψ).vertices := by
      simp only [graphOfNAE, List.mem_range]
      exact hu
    have hbin : ∀ x y a b c : Bool, x ≠ y →
        ((x = a ∧ x = b) ∨ (x = a ∧ x = c) ∨ (x = b ∧ x = c)) ∨
        ((y = a ∧ y = b) ∨ (y = a ∧ y = c) ∨ (y = b ∧ y = c)) := by
      decide
    have hpair_same (k : ℕ) (hk : k < n) : col (varV m k 0) = col (varV m k 1) := by
      by_contra hdiff
      have hvk : vs[k] ∈ vs := List.getElem_mem hk
      obtain ⟨i₁, i₂, i₃, h12, h23, h3m, ⟨j₁, hj₁, he₁⟩, ⟨j₂, hj₂, he₂⟩, ⟨j₃, hj₃, he₃⟩⟩ :=
        h3 vs[k] hvk
      have hkeq (i j : ℕ) (he : (ψ.getD i []).getD j (0, true) = (vs[k], true)) :
          vs.idxOf ((ψ.getD i []).getD j (0, true)).1 = k := by
        rw [he]
        exact (CNF.nodup_distinctVars ψ).idxOf_getElem k hk
      have ha1 (l : ℕ) (hl : l < 2) := hkeq i₁ j₁ he₁ ▸ hadj_inc (by omega) hj₁ hl
      have ha2 (l : ℕ) (hl : l < 2) := hkeq i₂ j₂ he₂ ▸ hadj_inc (by omega) hj₂ hl
      have ha3 (l : ℕ) (hl : l < 2) := hkeq i₃ j₃ he₃ ▸ hadj_inc h3m hj₃ hl
      have hl_mem (i j : ℕ) (hi : i < m) (hj : j < 3) :
          litV i j ∈ (graphOfNAE ψ).vertices := hvmem _ (by simp only [litV]; omega)
      have hv_mem (l : ℕ) (hl : l < 2) :
          varV m k l ∈ (graphOfNAE ψ).vertices := hvmem _ (by simp only [varV]; omega)
      rcases hbin (col (varV m k 0)) (col (varV m k 1))
          (col (litV i₁ j₁)) (col (litV i₂ j₂)) (col (litV i₃ j₃)) hdiff with
          (⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩) | (⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩)
      · have heq := hcol _ (hv_mem 0 (by omega)) _ (hl_mem i₁ j₁ (by omega) hj₁)
          _ (hl_mem i₂ j₂ (by omega) hj₂) (ha1 0 (by omega)).symm (ha2 0 (by omega)).symm hA hB
        simp only [litV] at heq; omega
      · have heq := hcol _ (hv_mem 0 (by omega)) _ (hl_mem i₁ j₁ (by omega) hj₁)
          _ (hl_mem i₃ j₃ h3m hj₃) (ha1 0 (by omega)).symm (ha3 0 (by omega)).symm hA hB
        simp only [litV] at heq; omega
      · have heq := hcol _ (hv_mem 0 (by omega)) _ (hl_mem i₂ j₂ (by omega) hj₂)
          _ (hl_mem i₃ j₃ h3m hj₃) (ha2 0 (by omega)).symm (ha3 0 (by omega)).symm hA hB
        simp only [litV] at heq; omega
      · have heq := hcol _ (hv_mem 1 (by omega)) _ (hl_mem i₁ j₁ (by omega) hj₁)
          _ (hl_mem i₂ j₂ (by omega) hj₂) (ha1 1 (by omega)).symm (ha2 1 (by omega)).symm hA hB
        simp only [litV] at heq; omega
      · have heq := hcol _ (hv_mem 1 (by omega)) _ (hl_mem i₁ j₁ (by omega) hj₁)
          _ (hl_mem i₃ j₃ h3m hj₃) (ha1 1 (by omega)).symm (ha3 1 (by omega)).symm hA hB
        simp only [litV] at heq; omega
      · have heq := hcol _ (hv_mem 1 (by omega)) _ (hl_mem i₂ j₂ (by omega) hj₂)
          _ (hl_mem i₃ j₃ h3m hj₃) (ha2 1 (by omega)).symm (ha3 1 (by omega)).symm hA hB
        simp only [litV] at heq; omega
    have hlit_opp (i j : ℕ) (hi : i < m) (hj : j < 3) :
        col (litV i j) = σ ((ψ.getD i []).getD j (0, true)).1 := by
      let k := vs.idxOf ((ψ.getD i []).getD j (0, true)).1
      have hk : k < n := hidx_lt i j hi hj
      have hsame := hpair_same k hk
      have hne : col (litV i j) ≠ col (varV m k 0) := by
        intro heq
        have h01 := hcol (litV i j) (hvmem _ (by simp only [litV]; omega))
          (varV m k 0) (hvmem _ (by simp only [varV]; omega))
          (varV m k 1) (hvmem _ (by simp only [varV]; omega))
          (hadj_inc hi hj (by omega)) (hadj_inc hi hj (by omega)) heq (heq.trans hsame)
        simp only [varV] at h01; omega
      dsimp only [σ]
      have hnb : ∀ a b : Bool, a ≠ b → a = !b := by decide
      exact hnb _ _ hne
    refine ⟨σ, ?_⟩
    simp only [CNF.evalNAE, Bool.and_eq_true, CNF.eval_eq_true_iff]
    constructor <;> intro c hc
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hc
      have hcl : ψ[i].length = 3 := (hex3 _ hc).1
      have hnot_all : ¬ (col (litV i 0) = col (litV i 1) ∧ col (litV i 0) = col (litV i 2)) := by
        rintro ⟨h01, h02⟩
        have h12 := hcol (litV i 0) (hvmem _ (by simp only [litV]; omega))
          (litV i 1) (hvmem _ (by simp only [litV]; omega))
          (litV i 2) (hvmem _ (by simp only [litV]; omega))
          (hadj_tri hi (by omega) (by omega) (by omega))
          (hadj_tri hi (by omega) (by omega) (by omega)) h01 h02
        simp only [litV] at h12; omega
      have hlit_pos (j : ℕ) (hj : j < 3) :
          (ψ[i]'hi)[j]'(by omega) = (((ψ.getD i []).getD j (0, true)).1, true) := by
        have h1 := hpos _ hc _ (List.getElem_mem (by omega : j < ψ[i].length))
        have h2 : (ψ.getD i []).getD j (0, true) = (ψ[i]'hi)[j]'(by omega) := by
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem hi, Option.getD_some,
            List.getElem?_eq_getElem (by omega : j < ψ[i].length), Option.getD_some]
        ext
        · rw [← h2]
        · exact h1
      have hc_l0 : ψ[i][0]'(by omega) = (((ψ.getD i []).getD 0 (0, true)).1, true) :=
        hlit_pos 0 (by omega)
      have hc_l1 : ψ[i][1]'(by omega) = (((ψ.getD i []).getD 1 (0, true)).1, true) :=
        hlit_pos 1 (by omega)
      have hc_l2 : ψ[i][2]'(by omega) = (((ψ.getD i []).getD 2 (0, true)).1, true) :=
        hlit_pos 2 (by omega)
      have hctup' : ψ[i] = [ψ[i][0], ψ[i][1], ψ[i][2]] :=
        List.ext_getElem (by simp [hcl]) fun k hk _ => by
          rcases k with _ | _ | _ | k <;> first | rfl | exact False.elim (by omega)
      rw [hctup', hc_l0, hc_l1, hc_l2]
      have hl0 := hlit_opp i 0 hi (by omega)
      have hl1 := hlit_opp i 1 hi (by omega)
      have hl2 := hlit_opp i 2 hi (by omega)
      simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Literal.eval,
        beq_true]
      rw [← hl0, ← hl1, ← hl2]
      have hbool_or : ∀ a b c : Bool, ¬ (a = b ∧ a = c) → (a || (b || c)) = true := by decide
      exact hbool_or _ _ _ hnot_all
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hc
      have hcl : ψ[i].length = 3 := (hex3 _ hc).1
      have hnot_all : ¬ (col (litV i 0) = col (litV i 1) ∧ col (litV i 0) = col (litV i 2)) := by
        rintro ⟨h01, h02⟩
        have h12 := hcol (litV i 0) (hvmem _ (by simp only [litV]; omega))
          (litV i 1) (hvmem _ (by simp only [litV]; omega))
          (litV i 2) (hvmem _ (by simp only [litV]; omega))
          (hadj_tri hi (by omega) (by omega) (by omega))
          (hadj_tri hi (by omega) (by omega) (by omega)) h01 h02
        simp only [litV] at h12; omega
      have hlit_pos (j : ℕ) (hj : j < 3) :
          (ψ[i]'hi)[j]'(by omega) = (((ψ.getD i []).getD j (0, true)).1, true) := by
        have h1 := hpos _ hc _ (List.getElem_mem (by omega : j < ψ[i].length))
        have h2 : (ψ.getD i []).getD j (0, true) = (ψ[i]'hi)[j]'(by omega) := by
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem hi, Option.getD_some,
            List.getElem?_eq_getElem (by omega : j < ψ[i].length), Option.getD_some]
        ext
        · rw [← h2]
        · exact h1
      have hc_l0 : ψ[i][0]'(by omega) = (((ψ.getD i []).getD 0 (0, true)).1, true) :=
        hlit_pos 0 (by omega)
      have hc_l1 : ψ[i][1]'(by omega) = (((ψ.getD i []).getD 1 (0, true)).1, true) :=
        hlit_pos 1 (by omega)
      have hc_l2 : ψ[i][2]'(by omega) = (((ψ.getD i []).getD 2 (0, true)).1, true) :=
        hlit_pos 2 (by omega)
      have hctup' : ψ[i] = [ψ[i][0], ψ[i][1], ψ[i][2]] :=
        List.ext_getElem (by simp [hcl]) fun k hk _ => by
          rcases k with _ | _ | _ | k <;> first | rfl | exact False.elim (by omega)
      rw [hctup', hc_l0, hc_l1, hc_l2]
      have hl0 := hlit_opp i 0 hi (by omega)
      have hl1 := hlit_opp i 1 hi (by omega)
      have hl2 := hlit_opp i 2 hi (by omega)
      simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Literal.eval,
        beq_true]
      rw [← hl0, ← hl1, ← hl2]
      have hbool_or_not : ∀ a b c : Bool, ¬ (a = b ∧ a = c) → (!a || (!b || !c)) = true := by
        decide
      exact hbool_or_not _ _ _ hnot_all
  · rintro ⟨σ, hσ⟩
    let col : ℕ → Bool := fun u =>
      if u < 3 * m then
        let i := u / 3
        let j := u % 3
        σ ((ψ.getD i []).getD j (0, true)).1
      else
        let k := (u - 3 * m) / 2
        !(σ (vs.getD k 0))
    refine ⟨col, fun u hu v₁ hv₁ v₂ hv₂ hadj₁ hadj₂ hcol₁ hcol₂ => ?_⟩
    have hcol_lit {i j : ℕ} (hi : i < m) (hj : j < 3) :
        col (litV i j) = σ ((ψ.getD i []).getD j (0, true)).1 := by
      have hlt : litV i j < 3 * m := by simp only [litV]; omega
      change (if litV i j < 3 * m then _ else _) = _
      split_ifs
      simp only [litV]
      have h1 : (3 * i + j) / 3 = i := by omega
      have h2 : (3 * i + j) % 3 = j := by omega
      rw [h1, h2]
    have hcol_var {k l : ℕ} (hk : k < n) (hl : l < 2) :
        col (varV m k l) = !(σ (vs.getD k 0)) := by
      have hge : ¬ (varV m k l < 3 * m) := by simp only [varV]; omega
      change (if varV m k l < 3 * m then _ else _) = _
      split_ifs
      simp only [varV]
      have h1 : (3 * m + 2 * k + l - 3 * m) / 2 = k := by omega
      rw [h1]
    have hinc_diff {i j l : ℕ} (hi : i < m) (hj : j < 3) (hl : l < 2) :
        col (litV i j) ≠ col (varV m (vs.idxOf ((ψ.getD i []).getD j (0, true)).1) l) := by
      have hk := hidx_lt i j hi hj
      rw [hcol_lit hi hj, hcol_var hk hl]
      have hget : vs.getD (vs.idxOf ((ψ.getD i []).getD j (0, true)).1) 0 =
          ((ψ.getD i []).getD j (0, true)).1 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some,
          List.getElem_idxOf hk]
      rw [hget]
      cases σ ((ψ.getD i []).getD j (0, true)).1 <;> simp
    have hedge (a b : ℕ) (hadj : (graphOfNAE ψ).toSimpleGraph.Adj a b) (heq : col a = col b) :
        (∃ i < m, ∃ ja < 3, ∃ jb < 3, ja ≠ jb ∧ a = litV i ja ∧ b = litV i jb) ∨
        (∃ k < n, (a = varV m k 0 ∧ b = varV m k 1) ∨
          (a = varV m k 1 ∧ b = varV m k 0)) := by
      rw [Graph.toSimpleGraph_adj] at hadj
      obtain ⟨hne, hor⟩ := hadj
      have hmem (x y : ℕ) (hxy : (x, y) ∈ (graphOfNAE ψ).edges) (hce : col x = col y) :
          (∃ i < m, ∃ jx < 3, ∃ jy < 3, jx ≠ jy ∧ x = litV i jx ∧ y = litV i jy) ∨
          (∃ k < n, x = varV m k 0 ∧ y = varV m k 1) := by
        simp only [graphOfNAE, List.mem_append, List.mem_flatMap, List.mem_map,
          List.mem_range] at hxy
        rcases hxy with (⟨i, hi, htri⟩ | ⟨k, hk, hpr⟩) | ⟨i, hi, j, hj, hinc⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at htri
          left
          rcases htri with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨i, hi, 0, by omega, 1, by omega, by omega, rfl, rfl⟩
          · exact ⟨i, hi, 0, by omega, 2, by omega, by omega, rfl, rfl⟩
          · exact ⟨i, hi, 1, by omega, 2, by omega, by omega, rfl, rfl⟩
        · right; rcases hpr with ⟨rfl, rfl⟩; exact ⟨k, hk, rfl, rfl⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hinc
          rcases hinc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact absurd hce (hinc_diff hi hj (by omega))
          · exact absurd hce (hinc_diff hi hj (by omega))
      rcases hor with h | h
      · rcases hmem a b h heq with ⟨i, hi, ja, hja, jb, hjb, hne', rfl, rfl⟩ | ⟨k, hk, rfl, rfl⟩
        · left; exact ⟨i, hi, ja, hja, jb, hjb, hne', rfl, rfl⟩
        · right; exact ⟨k, hk, Or.inl ⟨rfl, rfl⟩⟩
      · rcases hmem b a h heq.symm with ⟨i, hi, jb, hjb, ja, hja, hne', rfl, rfl⟩ | ⟨k, hk, rfl,
        rfl⟩
        · left; exact ⟨i, hi, ja, hja, jb, hjb, hne'.symm, rfl, rfl⟩
        · right; exact ⟨k, hk, Or.inr ⟨rfl, rfl⟩⟩
    rcases hedge u v₁ hadj₁ hcol₁ with
        ⟨i₁, hi₁, ju₁, hju₁, j₁, hj₁, hne₁, rfl, rfl⟩ | ⟨k₁, hk₁, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · rcases hedge (litV i₁ ju₁) v₂ hadj₂ hcol₂ with
          ⟨i₂, hi₂, ju₂, hju₂, j₂, hj₂, hne₂, hlit_eq, rfl⟩ | ⟨k₂, hk₂, ⟨heq, _⟩ | ⟨heq, _⟩⟩
      · have hi_eq : i₁ = i₂ := by simp only [litV] at hlit_eq; omega
        have hj_eq : ju₁ = ju₂ := by simp only [litV] at hlit_eq; omega
        subst hi_eq hj_eq
        by_cases hj12 : j₁ = j₂
        · subst hj12; rfl
        · have hnae : ψ[i₁].eval σ = true ∧ ψ[i₁].eval (fun v => !σ v) = true := by
            rw [CNF.evalNAE, Bool.and_eq_true, CNF.eval_eq_true_iff,
              CNF.eval_eq_true_iff] at hσ
            exact ⟨hσ.1 _ (List.getElem_mem hi₁), hσ.2 _ (List.getElem_mem hi₁)⟩
          have hcl : ψ[i₁].length = 3 := (hex3 _ (List.getElem_mem hi₁)).1
          have hlit_pos (j : ℕ) (hj : j < 3) :
              (ψ[i₁]'hi₁)[j]'(by omega) = (((ψ.getD i₁ []).getD j (0, true)).1, true) := by
            have hp1 := hpos _ (List.getElem_mem hi₁) _
              (List.getElem_mem (by omega : j < ψ[i₁].length))
            have hp2 : (ψ.getD i₁ []).getD j (0, true) = (ψ[i₁]'hi₁)[j]'(by omega) := by
              rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem hi₁, Option.getD_some,
                List.getElem?_eq_getElem (by omega : j < ψ[i₁].length), Option.getD_some]
            ext
            · rw [← hp2]
            · exact hp1
          have hc_l0 : ψ[i₁][0]'(by omega) = (((ψ.getD i₁ []).getD 0 (0, true)).1, true) :=
            hlit_pos 0 (by omega)
          have hc_l1 : ψ[i₁][1]'(by omega) = (((ψ.getD i₁ []).getD 1 (0, true)).1, true) :=
            hlit_pos 1 (by omega)
          have hc_l2 : ψ[i₁][2]'(by omega) = (((ψ.getD i₁ []).getD 2 (0, true)).1, true) :=
            hlit_pos 2 (by omega)
          have hctup' : ψ[i₁] = [ψ[i₁][0], ψ[i₁][1], ψ[i₁][2]] :=
            List.ext_getElem (by simp [hcl]) fun k hk _ => by
              rcases k with _ | _ | _ | k <;> first | rfl | exact False.elim (by omega)
          rw [hctup', hc_l0, hc_l1, hc_l2] at hnae
          simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false,
            Literal.eval, beq_true] at hnae
          have hcol_eq (t : ℕ) (ht : t < 3) : col (litV i₁ t) = col (litV i₁ ju₁) := by
            have hcov : t = ju₁ ∨ t = j₁ ∨ t = j₂ := by omega
            rcases hcov with rfl | rfl | rfl
            · rfl
            · exact hcol₁.symm
            · exact hcol₂.symm
          have h01 : col (litV i₁ 0) = col (litV i₁ 1) ∧ col (litV i₁ 0) = col (litV i₁ 2) :=
            ⟨(hcol_eq 0 (by omega)).trans (hcol_eq 1 (by omega)).symm,
             (hcol_eq 0 (by omega)).trans (hcol_eq 2 (by omega)).symm⟩
          rw [hcol_lit hi₁ (by omega), hcol_lit hi₁ (by omega),
            hcol_lit hi₁ (by omega)] at h01
          have hbool_nae : ∀ a b c : Bool,
              (a || (b || c)) = true → (!a || (!b || !c)) = true → a = b ∧ a = c → False := by
            decide
          exact False.elim (hbool_nae _ _ _ hnae.1 hnae.2 h01)
      · simp only [litV, varV] at heq; omega
      · simp only [litV, varV] at heq; omega
    · rcases hedge (varV m k₁ 0) v₂ hadj₂ hcol₂ with
          ⟨i₂, _, ju₂, hju₂, _, _, _, heq, _⟩ | ⟨k₂, _, ⟨heq, rfl⟩ | ⟨heq, rfl⟩⟩
      · simp only [litV, varV] at heq; omega
      · simp only [varV] at heq; exact congrArg (fun k => varV m k 1) (by omega)
      · simp only [varV] at heq; omega
    · rcases hedge (varV m k₁ 1) v₂ hadj₂ hcol₂ with
          ⟨i₂, _, ju₂, hju₂, _, _, _, heq, _⟩ | ⟨k₂, _, ⟨heq, rfl⟩ | ⟨heq, rfl⟩⟩
      · simp only [litV, varV] at heq; omega
      · simp only [varV] at heq; omega
      · simp only [varV] at heq; exact congrArg (fun k => varV m k 0) (by omega)

/-- Total reduction correctness from `PositiveOneInExactThreeSAT` to `MatchingBipartite`. -/
theorem toMatchingBipartite_mem_iff (φ : CNF ℕ) :
    toMatchingBipartite φ ∈ MatchingBipartite ↔ φ ∈ PositiveOneInExactThreeSAT := by
  unfold toMatchingBipartite
  split_ifs with hsyn
  · obtain ⟨hex3, hpos, h3⟩ := positive_clause_flatMap hsyn
    rw [graphOfNAE_mem_iff hex3 hpos h3]
    have hsyn' := (PositiveOneInExactThreeSAT.syntaxCheck_iff φ).1 hsyn
    rw [NAEEUThreeSAT.naeSatisfiable_formula φ hsyn'.1]
    exact ⟨fun h => ⟨hsyn'.1, hsyn'.2, h⟩, fun h => h.2.2⟩
  · refine ⟨fun hk5 => False.elim (k5Graph_not_mem hk5), fun hphi => ?_⟩
    have hsyn' : PositiveOneInExactThreeSAT.syntaxCheck φ = true :=
      (PositiveOneInExactThreeSAT.syntaxCheck_iff φ).2 ⟨hphi.1, hphi.2.1⟩
    exact absurd hsyn' hsyn

/-- **Lemma 16 / Lemma 20 (NP-hardness)**: `MatchingBipartite` is NP-hard. -/
theorem matchingBipartite_npHard : NPHard encGraph MatchingBipartite :=
  NPHard.trans PositiveOneInExactThreeSAT_npHard
    ⟨toMatchingBipartite, computableInPolyTime_toMatchingBipartite,
      fun φ => (toMatchingBipartite_mem_iff φ).symm⟩

/-- **Lemma 16 / Lemma 20**: `MatchingBipartite` is NP-complete. -/
theorem matchingBipartite_npComplete : NPComplete encGraph MatchingBipartite :=
  ⟨matchingBipartite_mem_NP, matchingBipartite_npHard⟩

/-! ### Normalization and Degree-≥-4 Star Gadget (used in Theorem 1 / Theorem 13) -/

/-- Reindex a graph's distinct declared vertices to `0, ..., n - 1` (removing self-loops and
undeclared endpoints) and attach a disjoint `K_{1,4}` star at vertex `n` with leaves
`n+1, n+2, n+3, n+4`. Every edge endpoint is strictly less than `n + 5 = vertices.length`,
vertex `n` has 4 distinct neighbors, and membership in `MatchingBipartite` is preserved. -/
@[expose] public def normWithStar (G : Graph) : Graph :=
  let vs := G.distinctVertices
  let n := vs.length
  let baseEdges := (G.edges.filter fun e =>
    decide (e.1 ≠ e.2) && vs.contains e.1 && vs.contains e.2).map fun e =>
    (vs.idxOf e.1, vs.idxOf e.2)
  let starEdges := [(n, n + 1), (n, n + 2), (n, n + 3), (n, n + 4)]
  { vertices := List.range (n + 5)
    edges := baseEdges ++ starEdges }

theorem normWithStar_vertices (G : Graph) :
    (normWithStar G).vertices = List.range (G.distinctVertices.length + 5) := rfl

theorem normWithStar_edges (G : Graph) :
    (normWithStar G).edges =
      ((G.edges.filter fun e =>
        decide (e.1 ≠ e.2) && G.distinctVertices.contains e.1 &&
          G.distinctVertices.contains e.2).map fun e =>
        (G.distinctVertices.idxOf e.1, G.distinctVertices.idxOf e.2)) ++
      [(G.distinctVertices.length, G.distinctVertices.length + 1),
       (G.distinctVertices.length, G.distinctVertices.length + 2),
       (G.distinctVertices.length, G.distinctVertices.length + 3),
       (G.distinctVertices.length, G.distinctVertices.length + 4)] := rfl

@[fun_prop]
theorem computableInPolyTime_normWithStar :
    ComputableInPolyTime normWithStar encGraph encGraph := by
  unfold normWithStar
  dsimp only
  have hvs : ComputableInPolyTime (fun G : Graph => G.distinctVertices) encGraph (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices
  have hn : ComputableInPolyTime (fun G : Graph => G.distinctVertices.length) encGraph encUnary :=
    (ComputableInPolyTime.length encNat).comp hvs
  have hverts : ComputableInPolyTime (fun G : Graph => List.range (G.distinctVertices.length + 5))
      encGraph (encList encNat) := by
    have hcnt : ComputableInPolyTime (fun G : Graph => G.distinctVertices.length + 5)
        encGraph encUnary := unary_add' hn (const 5)
    have hrange : ComputableInPolyTime
        (fun G : Graph => List.range (G.distinctVertices.length + 5))
        encGraph (encList encUnary) :=
      ComputableInPolyTime.range.comp hcnt
    have hmap : ComputableInPolyTime (fun p : Graph × ℕ => p.2)
        (encPair encGraph encUnary) encNat :=
      unary_to_binary.comp (snd encGraph encUnary)
    simpa only [List.map_id'] using mapWith hmap id' hrange
  have he : ComputableInPolyTime (fun G : Graph => G.edges) encGraph
      (encList (encPair encNat encNat)) := encGraph_edges_polyTime id'
  have hfilt : ComputableInPolyTime (fun G : Graph => G.edges.filter fun e =>
      decide (e.1 ≠ e.2) && G.distinctVertices.contains e.1 && G.distinctVertices.contains e.2)
      encGraph (encList (encPair encNat encNat)) := by
    have hpred : ComputableInPolyTime (fun p : Graph × (ℕ × ℕ) =>
        decide (p.2.1 ≠ p.2.2) && p.1.distinctVertices.contains p.2.1 &&
          p.1.distinctVertices.contains p.2.2)
        (encPair encGraph (encPair encNat encNat)) encBool := by
      have hG : ComputableInPolyTime (fun p : Graph × (ℕ × ℕ) => p.1.distinctVertices)
          (encPair encGraph (encPair encNat encNat)) (encList encNat) :=
        hvs.comp (fst _ _)
      have he1 : ComputableInPolyTime (fun p : Graph × (ℕ × ℕ) => p.2.1)
          (encPair encGraph (encPair encNat encNat)) encNat :=
        (fst _ _).comp (snd _ _)
      have he2 : ComputableInPolyTime (fun p : Graph × (ℕ × ℕ) => p.2.2)
          (encPair encGraph (encPair encNat encNat)) encNat :=
        (snd _ _).comp (snd _ _)
      have hne : ComputableInPolyTime (fun p : Graph × (ℕ × ℕ) => decide (p.2.1 ≠ p.2.2))
          (encPair encGraph (encPair encNat encNat)) encBool :=
        decide_not (decide_eq' he1 he2)
      have hc1 := contains hG he1
      have hc2 := contains hG he2
      exact bool_and' (bool_and' hne hc1) hc2
    exact filterWithInput he hpred
  have hbase : ComputableInPolyTime (fun G : Graph =>
      (G.edges.filter fun e => decide (e.1 ≠ e.2) &&
        G.distinctVertices.contains e.1 && G.distinctVertices.contains e.2).map fun e =>
        (G.distinctVertices.idxOf e.1, G.distinctVertices.idxOf e.2))
      encGraph (encList (encPair encNat encNat)) := by
    have hbody : ComputableInPolyTime (fun p : Graph × (ℕ × ℕ) =>
        (p.1.distinctVertices.idxOf p.2.1, p.1.distinctVertices.idxOf p.2.2))
        (encPair encGraph (encPair encNat encNat)) (encPair encNat encNat) := by
      have hi1 : ComputableInPolyTime (fun p : Graph × (ℕ × ℕ) =>
          p.1.distinctVertices.idxOf p.2.1) (encPair encGraph (encPair encNat encNat)) encNat :=
        unary_to_binary.comp
          (idxOfWithInput (hvs.comp (fst _ _)) ((fst _ _).comp (snd _ _)))
      have hi2 : ComputableInPolyTime (fun p : Graph × (ℕ × ℕ) =>
          p.1.distinctVertices.idxOf p.2.2) (encPair encGraph (encPair encNat encNat)) encNat :=
        unary_to_binary.comp
          (idxOfWithInput (hvs.comp (fst _ _)) ((snd _ _).comp (snd _ _)))
      exact hi1.prod hi2
    exact mapWith hbody id' hfilt
  have hstar : ComputableInPolyTime (fun G : Graph =>
      [(G.distinctVertices.length, G.distinctVertices.length + 1),
       (G.distinctVertices.length, G.distinctVertices.length + 2),
       (G.distinctVertices.length, G.distinctVertices.length + 3),
       (G.distinctVertices.length, G.distinctVertices.length + 4)])
      encGraph (encList (encPair encNat encNat)) := by
    have hnb : ComputableInPolyTime (fun G : Graph => G.distinctVertices.length)
        encGraph encNat := unary_to_binary.comp hn
    have h1 : ComputableInPolyTime (fun G : Graph => G.distinctVertices.length + 1)
        encGraph encNat := unary_to_binary.comp (unary_add' hn (const 1))
    have h2 : ComputableInPolyTime (fun G : Graph => G.distinctVertices.length + 2)
        encGraph encNat := unary_to_binary.comp (unary_add' hn (const 2))
    have h3 : ComputableInPolyTime (fun G : Graph => G.distinctVertices.length + 3)
        encGraph encNat := unary_to_binary.comp (unary_add' hn (const 3))
    have h4 : ComputableInPolyTime (fun G : Graph => G.distinctVertices.length + 4)
        encGraph encNat := unary_to_binary.comp (unary_add' hn (const 4))
    exact polyTime_cons (hnb.prod h1)
      (polyTime_cons (hnb.prod h2)
        (polyTime_cons (hnb.prod h3)
          (polyTime_cons (hnb.prod h4) (const []))))
  exact encGraph_mk_polyTime hverts (polyTime_append hbase hstar)

theorem normWithStar_edges_bounded (G : Graph) :
    ∀ e ∈ (normWithStar G).edges,
      e.1 < G.distinctVertices.length + 5 ∧
      e.2 < G.distinctVertices.length + 5 ∧
      e.1 ≠ e.2 := by
  intro e he
  simp only [normWithStar, List.mem_append, List.mem_map, List.mem_filter,
    Bool.and_eq_true, decide_eq_true_eq, List.contains_eq_mem] at he
  rcases he with ⟨⟨a, b⟩, ⟨_, ⟨hne, ha⟩, hb⟩, hpr⟩ | hstar
  · subst hpr
    dsimp only at hne ha hb ⊢
    have ha' : G.distinctVertices.idxOf a < G.distinctVertices.length :=
      List.idxOf_lt_length_iff.2 ha
    have hb' : G.distinctVertices.idxOf b < G.distinctVertices.length :=
      List.idxOf_lt_length_iff.2 hb
    refine ⟨by omega, by omega, fun h => hne ?_⟩
    have h1 := List.getElem_idxOf ha'
    have h2 := List.getElem_idxOf hb'
    have hget := congrArg (fun k => G.distinctVertices.getD k 0) h
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha', Option.getD_some, h1,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb', Option.getD_some, h2] at hget
    exact hget
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hstar
    rcases hstar with rfl | rfl | rfl | rfl <;> dsimp <;> omega

theorem normWithStar_star_adj (G : Graph) (k : ℕ) (hk1 : 1 ≤ k) (hk4 : k ≤ 4) :
    (normWithStar G).toSimpleGraph.Adj
      G.distinctVertices.length (G.distinctVertices.length + k) := by
  rw [Graph.toSimpleGraph_adj]
  refine ⟨by omega, Or.inl ?_⟩
  simp only [normWithStar, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
  right
  interval_cases k <;> simp

theorem normWithStar_mem_iff (G : Graph) :
    normWithStar G ∈ MatchingBipartite ↔ G ∈ MatchingBipartite := by
  simp only [MatchingBipartite, Set.mem_ofPred_eq, hasMatchingBipartitePartition_iff_coloring]
  let vs := G.distinctVertices
  let n := vs.length
  have getD_vs {i : ℕ} (hi : i < n) : vs.getD i 0 = vs[i]'hi := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  constructor
  · rintro ⟨col', hcol'⟩
    refine ⟨fun u => col' (vs.idxOf u), fun u hu v₁ hv₁ v₂ hv₂ hadj₁ hadj₂ hc₁ hc₂ => ?_⟩
    have hu' : u ∈ vs := Graph.mem_distinctVertices.2 hu
    have hv₁' : v₁ ∈ vs := Graph.mem_distinctVertices.2 hv₁
    have hv₂' : v₂ ∈ vs := Graph.mem_distinctVertices.2 hv₂
    have hi_u : vs.idxOf u < n := List.idxOf_lt_length_iff.2 hu'
    have hi_v1 : vs.idxOf v₁ < n := List.idxOf_lt_length_iff.2 hv₁'
    have hi_v2 : vs.idxOf v₂ < n := List.idxOf_lt_length_iff.2 hv₂'
    have hadj_map (a b : ℕ) (ha : a ∈ vs) (hb : b ∈ vs) (hab : G.toSimpleGraph.Adj a b) :
        (normWithStar G).toSimpleGraph.Adj (vs.idxOf a) (vs.idxOf b) := by
      rw [Graph.toSimpleGraph_adj] at hab ⊢
      obtain ⟨hne, hor⟩ := hab
      have hia : vs.idxOf a < n := List.idxOf_lt_length_iff.2 ha
      have hib : vs.idxOf b < n := List.idxOf_lt_length_iff.2 hb
      refine ⟨fun h => hne ?_, ?_⟩
      · have hget := congrArg (fun k => vs.getD k 0) h
        rw [getD_vs hia, List.getElem_idxOf hia, getD_vs hib, List.getElem_idxOf hib] at hget
        exact hget
      · rcases hor with h | h
        · left; simp only [normWithStar, List.mem_append, List.mem_map, List.mem_filter,
            Bool.and_eq_true, decide_eq_true_eq, List.contains_eq_mem]
          left; exact ⟨(a, b), ⟨h, ⟨hne, ha⟩, hb⟩, rfl⟩
        · right; simp only [normWithStar, List.mem_append, List.mem_map, List.mem_filter,
            Bool.and_eq_true, decide_eq_true_eq, List.contains_eq_mem]
          left; exact ⟨(b, a), ⟨h, ⟨hne.symm, hb⟩, ha⟩, rfl⟩
    have hidx_eq := hcol' (vs.idxOf u)
      (by simp only [normWithStar, List.mem_range]; change vs.idxOf u < n + 5; omega)
      (vs.idxOf v₁)
      (by simp only [normWithStar, List.mem_range]; change vs.idxOf v₁ < n + 5; omega)
      (vs.idxOf v₂)
      (by simp only [normWithStar, List.mem_range]; change vs.idxOf v₂ < n + 5; omega)
      (hadj_map u v₁ hu' hv₁' hadj₁) (hadj_map u v₂ hu' hv₂' hadj₂) hc₁ hc₂
    have hget := congrArg (fun k => vs.getD k 0) hidx_eq
    rw [getD_vs hi_v1, List.getElem_idxOf hi_v1, getD_vs hi_v2, List.getElem_idxOf hi_v2] at hget
    exact hget
  · rintro ⟨col, hcol⟩
    let col' : ℕ → Bool := fun x =>
      if x < n then col (vs.getD x 0) else decide (x = n)
    refine ⟨col', fun u hu v₁ hv₁ v₂ hv₂ hadj₁ hadj₂ hc₁ hc₂ => ?_⟩
    have hun : u < n + 5 := by
      simp only [normWithStar, List.mem_range] at hu; omega
    have hv1n : v₁ < n + 5 := by
      simp only [normWithStar, List.mem_range] at hv₁; omega
    have hv2n : v₂ < n + 5 := by
      simp only [normWithStar, List.mem_range] at hv₂; omega
    by_cases hu_lt : u < n
    · have hbase_adj (x : ℕ) (_ : x < n + 5) (hadj : (normWithStar G).toSimpleGraph.Adj u x) :
          x < n ∧ G.toSimpleGraph.Adj (vs.getD u 0) (vs.getD x 0) := by
        rw [Graph.toSimpleGraph_adj] at hadj
        obtain ⟨_, hor⟩ := hadj
        have hmem_e (a b : ℕ) (hba : a < n) (hmem : (a, b) ∈ (normWithStar G).edges) :
            b < n ∧ G.toSimpleGraph.Adj (vs.getD a 0) (vs.getD b 0) := by
          simp only [normWithStar, List.mem_append, List.mem_map, List.mem_filter,
            Bool.and_eq_true, decide_eq_true_eq, List.contains_eq_mem] at hmem
          rcases hmem with ⟨⟨a', b'⟩, ⟨he', ⟨hne', ha'⟩, hb'⟩, hprod⟩ | hstar
          · rcases Prod.mk.inj hprod with ⟨rfl, rfl⟩
            have hia : vs.idxOf a' < n := List.idxOf_lt_length_iff.2 ha'
            have hib : vs.idxOf b' < n := List.idxOf_lt_length_iff.2 hb'
            refine ⟨hib, ?_⟩
            rw [getD_vs hia, List.getElem_idxOf hia, getD_vs hib, List.getElem_idxOf hib,
              Graph.toSimpleGraph_adj]
            exact ⟨hne', Or.inl he'⟩
          · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hstar
            dsimp only [n, vs] at hba
            rcases hstar with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
        have hmem_e' (a b : ℕ) (hbb : b < n) (hmem : (a, b) ∈ (normWithStar G).edges) :
            a < n ∧ G.toSimpleGraph.Adj (vs.getD b 0) (vs.getD a 0) := by
          simp only [normWithStar, List.mem_append, List.mem_map, List.mem_filter,
            Bool.and_eq_true, decide_eq_true_eq, List.contains_eq_mem] at hmem
          rcases hmem with ⟨⟨a', b'⟩, ⟨he', ⟨hne', ha'⟩, hb'⟩, hprod⟩ | hstar
          · rcases Prod.mk.inj hprod with ⟨rfl, rfl⟩
            have hia : vs.idxOf a' < n := List.idxOf_lt_length_iff.2 ha'
            have hib : vs.idxOf b' < n := List.idxOf_lt_length_iff.2 hb'
            refine ⟨hia, ?_⟩
            rw [getD_vs hia, List.getElem_idxOf hia, getD_vs hib, List.getElem_idxOf hib,
              Graph.toSimpleGraph_adj]
            exact ⟨hne'.symm, Or.inr he'⟩
          · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hstar
            dsimp only [n, vs] at hbb
            rcases hstar with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
        rcases hor with h | h
        · exact hmem_e u x hu_lt h
        · exact hmem_e' x u hu_lt h
      obtain ⟨hv1_lt, hg1⟩ := hbase_adj v₁ hv1n hadj₁
      obtain ⟨hv2_lt, hg2⟩ := hbase_adj v₂ hv2n hadj₂
      have hc1' : col (vs.getD u 0) = col (vs.getD v₁ 0) := by
        simpa [col', hu_lt, hv1_lt] using hc₁
      have hc2' : col (vs.getD u 0) = col (vs.getD v₂ 0) := by
        simpa [col', hu_lt, hv2_lt] using hc₂
      have heq_v := hcol (vs.getD u 0)
        (Graph.mem_distinctVertices.1 (by rw [getD_vs hu_lt]; exact List.getElem_mem hu_lt))
        (vs.getD v₁ 0)
        (Graph.mem_distinctVertices.1 (by rw [getD_vs hv1_lt]; exact List.getElem_mem hv1_lt))
        (vs.getD v₂ 0)
        (Graph.mem_distinctVertices.1 (by rw [getD_vs hv2_lt]; exact List.getElem_mem hv2_lt))
        hg1 hg2 hc1' hc2'
      rw [getD_vs hv1_lt, getD_vs hv2_lt] at heq_v
      exact ((Graph.nodup_distinctVertices G).getElem_inj_iff).1 heq_v
    · have hno_star (a b : ℕ) (ha : n ≤ a) (hab : (normWithStar G).toSimpleGraph.Adj a b) :
          col' a ≠ col' b := by
        rw [Graph.toSimpleGraph_adj] at hab
        obtain ⟨_, hor⟩ := hab
        have hmem_ab (x y : ℕ) (hmem : (x, y) ∈ (normWithStar G).edges)
            (hx : n ≤ x ∨ n ≤ y) : col' x ≠ col' y := by
          have hlen : G.distinctVertices.length = n := rfl
          simp only [normWithStar, List.mem_append, List.mem_map, List.mem_filter,
            Bool.and_eq_true, decide_eq_true_eq, List.contains_eq_mem, hlen] at hmem
          rcases hmem with ⟨⟨a', b'⟩, ⟨_, ⟨_, ha'⟩, hb'⟩, hprod⟩ | hstar
          · rcases Prod.mk.inj hprod with ⟨rfl, rfl⟩
            dsimp only [vs, n] at *
            have h1 : G.distinctVertices.idxOf a' < G.distinctVertices.length :=
              List.idxOf_lt_length_iff.2 ha'
            have h2 : G.distinctVertices.idxOf b' < G.distinctVertices.length :=
              List.idxOf_lt_length_iff.2 hb'
            omega
          · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hstar
            rcases hstar with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              simp [col']
        rcases hor with h | h
        · exact hmem_ab a b h (Or.inl ha)
        · exact (hmem_ab b a h (Or.inr ha)).symm
      exact absurd hc₁ (hno_star u v₁ (by omega) hadj₁)

end Papers.lipics_icalp_2026_169
