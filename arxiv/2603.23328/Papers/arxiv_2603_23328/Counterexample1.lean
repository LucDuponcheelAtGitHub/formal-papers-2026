module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolay Ulyanov, "Graph Puzzles II.1:
   Counterexamples to Jain's Second Unit Vector Flows Conjecture", arXiv:2603.23328 (v1),
   https://arxiv.org/abs/2603.23328v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Circulant
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2603_23328.Counterexample1Coords

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Great-Circle Triples, Möbius Ladder Quotient, and Flow Analysis of Counterexample 1

This module completes the formalization of the 50-point sphere configuration `counterexample1Set`
from Nikolay Ulyanov, *Graph Puzzles II.1: Counterexamples to Jain's Second Unit Vector Flows
Conjecture* (`arXiv:2603.23328` / `arXiv:2603.23328v1`), formalized under standard Lean axioms.

## Main declarations

- **40 equidistant great-circle triples**:
  - `ce1OrientedBaseTriple`, `ce1SignedTripleFinset`, `ce1UnorderedTriples`,
    `mem_ce1UnorderedTriples_iff`, `card_ce1UnorderedTriples`, `ce1SphereTriples`,
    `ce1SphereTriples_ncard`: complete classification of all 40 unordered equidistant great-circle
    triples in `counterexample1Set`.
- **Petersen and 10-vertex Möbius ladder quotients and `10 + 10 + 5` orbit partition**:
  - `mobiusLadder10`, `isRegularOfDegree_mobiusLadder10`: the 10-vertex cubic Möbius ladder
    `SimpleGraph.circulantGraph {1, 5}` on `ZMod 10`.
  - `ce1OldTripleGraph`, `ce1OldTripleGraphIsoPetersen`, `ce1OldTripleGraphIsoIcosTripleGraph`,
    `ce1NewTripleGraph`, `ce1NewTripleGraphIsoMobiusLadder`: antipodal triple-pair incidence
    graphs and explicit graph isomorphisms with the Petersen graph and `mobiusLadder10`.
  - `ce1PetersenOnlyOrbits`, `ce1NewOrbits`, `ce1SharedOrbits`, `ce1OrbitPartition_union`,
    `isPerfectMatching_ce1OldSharedSubgraph`, `isPerfectMatching_ce1NewSharedSubgraph`,
    `isPerfectMatching_petersenSharedSubgraph`, `isPerfectMatching_mobiusSharedSubgraph`: the
    `10 + 10 + 5` edge-orbit partition and perfect matchings induced by the 5 shared orbits.
- **No nowhere-zero `5`-flow and explicit nowhere-zero `6`-flow**:
  - `not_exists_ce1Rep_zmod5_solution`,
    `not_exists_isSphereNowhereZeroKFlowOn_counterexample1Set_five`,
    `not_exists_isSphereNowhereZeroKFlowOn_ce1AllCirclesExpansionSet_five`,
    `not_jainSphereNZ5FlowConjecture_of_counterexample1`: refutation of Jain's second unit vector
    flows conjecture via `ZMod 5` linear elimination.
  - `ce1NZ6RepVal`, `ce1NZ6Labeling`, `isSphereNowhereZeroKFlowOn_counterexample1Set_six`,
    `exists_isSphereNowhereZeroKFlowOn_counterexample1Set_six`,
    `exists_abs_ce1NZ6Labeling_eq_five`: explicit nowhere-zero `6`-flow labeling attaining `±5`.

## Source correspondence

- Section 3.1 (*Counterexample 1*, `gp2-1.tex` lines 211--223, 40 great-circle triples, Petersen
  and $10$-vertex Möbius ladder antipodal quotients sharing a $5$-edge perfect matching,
  non-existence of a nowhere-zero $5$-flow, and explicit nowhere-zero $6$-flow) together with the
  mod-$k$ flow remark in Section 4: `ce1UnorderedTriples`, `mem_ce1UnorderedTriples_iff`,
  `card_ce1UnorderedTriples`, `ce1SphereTriples_ncard`, `mobiusLadder10`,
  `ce1OldTripleGraphIsoPetersen`, `ce1NewTripleGraphIsoMobiusLadder`, `ce1OrbitPartition_union`,
  `isPerfectMatching_petersenSharedSubgraph`, `isPerfectMatching_mobiusSharedSubgraph`,
  `not_exists_ce1Rep_zmod5_solution`,
  `not_exists_isSphereNowhereZeroKFlowOn_counterexample1Set_five`,
  `not_exists_isSphereNowhereZeroKFlowOn_ce1AllCirclesExpansionSet_five`,
  `not_jainSphereNZ5FlowConjecture_of_counterexample1`,
  `isSphereNowhereZeroKFlowOn_counterexample1Set_six`,
  `exists_isSphereNowhereZeroKFlowOn_counterexample1Set_six`.

## Formalization Notes

- Both the repaired 50-point single-circle expansion `counterexample1Set` and the literal 150-point
  all-circles expansion `ce1AllCirclesExpansionSet` admit no nowhere-zero $5$-flow labeling
  (`not_exists_isSphereNowhereZeroKFlowOn_counterexample1Set_five`,
  `not_exists_isSphereNowhereZeroKFlowOn_ce1AllCirclesExpansionSet_five`). See
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2603_23328

/-! ### 1. Classification of All 40 Equidistant Great-Circle Triples -/

/-- Decidable zero-sum predicate on index triples `(p₁, p₂, p₃)` in `Fin 25 × Bool` expressing
`ce1Point p₁ + ce1Point p₂ + ce1Point p₃ = 0`. -/
def isCe1IndexTriple (p₁ p₂ p₃ : Fin 25 × Bool) : Prop :=
  ∀ d : Fin 3,
    ce1PointIntCoord p₁ d + ce1PointIntCoord p₂ d + ce1PointIntCoord p₃ d = (0, 0, 0, 0)

theorem isCe1IndexTriple_def (p₁ p₂ p₃ : Fin 25 × Bool) :
    isCe1IndexTriple p₁ p₂ p₃ ↔
      ∀ d : Fin 3,
        ce1PointIntCoord p₁ d + ce1PointIntCoord p₂ d + ce1PointIntCoord p₃ d = (0, 0, 0, 0) := by
  rfl

/-- Decidability of the exact integer coordinate triple-sum predicate `isCe1IndexTriple`. -/
instance instDecidableIsCe1IndexTriple (p₁ p₂ p₃ : Fin 25 × Bool) :
    Decidable (isCe1IndexTriple p₁ p₂ p₃) :=
  inferInstanceAs (Decidable (∀ d : Fin 3,
    ce1PointIntCoord p₁ d + ce1PointIntCoord p₂ d + ce1PointIntCoord p₃ d = (0, 0, 0, 0)))

private lemma isEquidistantGreatCircleTriple_ce1Point_iff (p₁ p₂ p₃ : Fin 25 × Bool) :
    IsEquidistantGreatCircleTriple (ce1Point p₁) (ce1Point p₂) (ce1Point p₃) ↔
      isCe1IndexTriple p₁ p₂ p₃ := by
  rw [isEquidistantGreatCircleTriple_iff_sum_eq_zero]
  constructor
  · intro h d
    have hd : ((ce1Point p₁ : EuclideanSpace ℝ (Fin 3)) +
        (ce1Point p₂ : EuclideanSpace ℝ (Fin 3)) +
        (ce1Point p₃ : EuclideanSpace ℝ (Fin 3))).ofLp d = 0 := by rw [h]; rfl
    simp only [PiLp.add_apply, ce1Point_ofLp_eq_ce1HalfEval, ← ce1HalfEval_add] at hd
    exact ce1HalfEval_eq_zero_iff.mp hd
  · intro h; ext d
    simp only [PiLp.add_apply, PiLp.zero_apply, ce1Point_ofLp_eq_ce1HalfEval, ← ce1HalfEval_add,
      h d, ce1HalfEval_zero]

/-- The 20 oriented signed base triples of `(Fin 25 × Bool)`-indices in `counterexample1Set`:
`0..9` are the 10 base triples of `icosidodecahedronSet`, and `10..19` are the 10 new triples
involving the added small-circle intersection orbits `15..24`. -/
def ce1OrientedBaseTriple (m : Fin 20) : (Fin 25 × Bool) × (Fin 25 × Bool) × (Fin 25 × Bool) :=
  match m.1 with
  | 0 => ((0, false), (7, true), (9, false))
  | 1 => ((0, true), (8, false), (10, true))
  | 2 => ((1, false), (3, true), (5, false))
  | 3 => ((1, true), (4, false), (6, true))
  | 4 => ((2, false), (11, true), (13, false))
  | 5 => ((2, true), (12, false), (14, true))
  | 6 => ((3, false), (9, true), (14, false))
  | 7 => ((4, true), (8, true), (12, true))
  | 8 => ((5, true), (10, false), (11, false))
  | 9 => ((6, false), (7, false), (13, true))
  | 10 => ((2, false), (15, false), (17, false))
  | 11 => ((2, false), (16, false), (18, false))
  | 12 => ((5, false), (19, false), (21, false))
  | 13 => ((5, false), (20, false), (22, false))
  | 14 => ((6, false), (19, true), (23, false))
  | 15 => ((6, false), (20, true), (24, false))
  | 16 => ((8, false), (15, false), (23, false))
  | 17 => ((8, false), (16, false), (24, false))
  | 18 => ((9, false), (17, false), (22, true))
  | _ => ((9, false), (18, false), (21, true))

/-- All 40 unordered 3-element subsets of `Fin 25 × Bool` forming equidistant great-circle triples
in `counterexample1Set`, indexed by `(m, s) : Fin 20 × Bool`. -/
def ce1SignedTripleFinset (ms : Fin 20 × Bool) : Finset (Fin 25 × Bool) :=
  let t := ce1OrientedBaseTriple ms.1
  if ms.2 then {(t.1.1, !t.1.2), (t.2.1.1, !t.2.1.2), (t.2.2.1, !t.2.2.2)}
  else {t.1, t.2.1, t.2.2}

theorem ce1SignedTripleFinset_def (ms : Fin 20 × Bool) :
    ce1SignedTripleFinset ms =
      let t := ce1OrientedBaseTriple ms.1
      if ms.2 then {(t.1.1, !t.1.2), (t.2.1.1, !t.2.1.2), (t.2.2.1, !t.2.2.2)}
      else {t.1, t.2.1, t.2.2} := by rfl

/-- The `Finset` of all 40 unordered equidistant great-circle triples (as 3-element `Finset`s of
indices in `Fin 25 × Bool`) of `counterexample1Set`. -/
def ce1UnorderedTriples : Finset (Finset (Fin 25 × Bool)) :=
  Finset.univ.image ce1SignedTripleFinset

theorem ce1UnorderedTriples_def :
    ce1UnorderedTriples = Finset.univ.image ce1SignedTripleFinset := by rfl

private lemma ce1SignedTripleFinset_injective : Function.Injective ce1SignedTripleFinset := by
  rintro ⟨m₁, s₁⟩ ms₂ h; fin_cases m₁ <;> cases s₁ <;> revert ms₂ h <;> decide

private lemma ce1OrientedBaseTriple_isCe1IndexTriple (m : Fin 20) :
    let t := ce1OrientedBaseTriple m
    isCe1IndexTriple t.1 t.2.1 t.2.2 := by revert m; decide

private lemma ce1SignedTripleFinset_sound (ms : Fin 20 × Bool) :
    ∃ p₁ p₂ p₃ : Fin 25 × Bool,
      ce1SignedTripleFinset ms = {p₁, p₂, p₃} ∧ isCe1IndexTriple p₁ p₂ p₃ := by
  rcases ms with ⟨m, s⟩; cases s
  · exact ⟨(ce1OrientedBaseTriple m).1, (ce1OrientedBaseTriple m).2.1,
      (ce1OrientedBaseTriple m).2.2, rfl, ce1OrientedBaseTriple_isCe1IndexTriple m⟩
  · refine ⟨((ce1OrientedBaseTriple m).1.1, !(ce1OrientedBaseTriple m).1.2),
      ((ce1OrientedBaseTriple m).2.1.1, !(ce1OrientedBaseTriple m).2.1.2),
      ((ce1OrientedBaseTriple m).2.2.1, !(ce1OrientedBaseTriple m).2.2.2), rfl, ?_⟩
    revert m; decide

private lemma ce1SignedTripleFinset_flip (m : Fin 20) (s : Bool) :
    Finset.image (fun q : Fin 25 × Bool ↦ (q.1, !q.2)) (ce1SignedTripleFinset (m, s)) =
      ce1SignedTripleFinset (m, !s) := by revert m s; decide

private def ce1LookupPoint (v₀ v₁ v₂ : ℤ × ℤ × ℤ × ℤ) : Option (Fin 25 × Bool) :=
  (List.finRange 25).findSome? fun i ↦
    if ce1RepIntCoord i 0 == v₀ && ce1RepIntCoord i 1 == v₁ && ce1RepIntCoord i 2 == v₂ then
      some (i, false)
    else if (-ce1RepIntCoord i 0) == v₀ && (-ce1RepIntCoord i 1) == v₁ &&
        (-ce1RepIntCoord i 2) == v₂ then
      some (i, true)
    else none

private lemma ce1LookupPoint_complete (p : Fin 25 × Bool) :
    ce1LookupPoint (ce1PointIntCoord p 0) (ce1PointIntCoord p 1) (ce1PointIntCoord p 2) =
      some p := by revert p; decide

private def ce1LookupCheck (i₁ : Fin 25) (p₂ : Fin 25 × Bool) : Bool :=
  match ce1LookupPoint
    (-(ce1PointIntCoord (i₁, false) 0 + ce1PointIntCoord p₂ 0))
    (-(ce1PointIntCoord (i₁, false) 1 + ce1PointIntCoord p₂ 1))
    (-(ce1PointIntCoord (i₁, false) 2 + ce1PointIntCoord p₂ 2)) with
  | none => true
  | some p₃ => decide (({(i₁, false), p₂, p₃} : Finset (Fin 25 × Bool)) ∈ ce1UnorderedTriples)

private lemma ce1LookupCheck_eq_true (i₁ : Fin 25) (p₂ : Fin 25 × Bool) :
    ce1LookupCheck i₁ p₂ = true := by
  fin_cases i₁ <;> revert p₂ <;> decide

private lemma ce1IndexTriple_mem_ce1UnorderedTriples (p₁ p₂ p₃ : Fin 25 × Bool)
    (h : isCe1IndexTriple p₁ p₂ p₃) :
    ({p₁, p₂, p₃} : Finset (Fin 25 × Bool)) ∈ ce1UnorderedTriples := by
  have hfalse : ∀ (i₁ : Fin 25) (q₂ q₃ : Fin 25 × Bool),
      isCe1IndexTriple (i₁, false) q₂ q₃ →
        ({(i₁, false), q₂, q₃} : Finset (Fin 25 × Bool)) ∈ ce1UnorderedTriples := by
    intro i₁ q₂ q₃ htr
    have heq : ∀ d : Fin 3,
        -(ce1PointIntCoord (i₁, false) d + ce1PointIntCoord q₂ d) = ce1PointIntCoord q₃ d :=
      fun d ↦ (eq_neg_of_add_eq_zero_right (show _ + _ = 0 from htr d)).symm
    have hlk := ce1LookupCheck_eq_true i₁ q₂
    unfold ce1LookupCheck at hlk
    rw [heq 0, heq 1, heq 2, ce1LookupPoint_complete q₃] at hlk
    exact of_decide_eq_true hlk
  rcases p₁ with ⟨i₁, b₁⟩; cases b₁
  · exact hfalse i₁ p₂ p₃ h
  · have hneg : isCe1IndexTriple (i₁, false) (p₂.1, !p₂.2) (p₃.1, !p₃.2) := by
      have htr := ((isEquidistantGreatCircleTriple_ce1Point_iff (i₁, true) p₂ p₃).mpr h).neg
      rw [← ce1Point_not (i₁, true), ← ce1Point_not p₂, ← ce1Point_not p₃] at htr
      exact (isEquidistantGreatCircleTriple_ce1Point_iff _ _ _).mp htr
    rcases Finset.mem_image.mp (hfalse i₁ (p₂.1, !p₂.2) (p₃.1, !p₃.2) hneg) with ⟨⟨m, s⟩, _, hset⟩
    have himg := congrArg (Finset.image (fun q : Fin 25 × Bool ↦ (q.1, !q.2))) hset.symm
    rcases p₂ with ⟨i₂, b₂⟩; rcases p₃ with ⟨i₃, b₃⟩
    have h1 : Finset.image (fun q : Fin 25 × Bool ↦ (q.1, !q.2))
        ({(i₁, false), (i₂, !b₂), (i₃, !b₃)} : Finset (Fin 25 × Bool)) =
        {(i₁, true), (i₂, b₂), (i₃, b₃)} := by simp [Finset.image_insert]
    rw [h1, ce1SignedTripleFinset_flip m s] at himg
    rw [himg, ce1UnorderedTriples]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ (m, !s))

/-- Exact characterization of `ce1UnorderedTriples`: a subset `T` of `Fin 25 × Bool` belongs to
`ce1UnorderedTriples` iff `T = {p₁, p₂, p₃}` for three points forming an equidistant great-circle
triple in `counterexample1Set`. -/
theorem mem_ce1UnorderedTriples_iff (T : Finset (Fin 25 × Bool)) :
    T ∈ ce1UnorderedTriples ↔
      ∃ p₁ p₂ p₃ : Fin 25 × Bool, T = {p₁, p₂, p₃} ∧
        IsEquidistantGreatCircleTriple (ce1Point p₁) (ce1Point p₂) (ce1Point p₃) := by
  constructor
  · intro hT
    rcases Finset.mem_image.mp hT with ⟨ms, _, rfl⟩
    obtain ⟨p₁, p₂, p₃, hset, htr⟩ := ce1SignedTripleFinset_sound ms
    exact ⟨p₁, p₂, p₃, hset, (isEquidistantGreatCircleTriple_ce1Point_iff p₁ p₂ p₃).mpr htr⟩
  · rintro ⟨p₁, p₂, p₃, rfl, htr⟩
    exact ce1IndexTriple_mem_ce1UnorderedTriples p₁ p₂ p₃
      ((isEquidistantGreatCircleTriple_ce1Point_iff p₁ p₂ p₃).mp htr)

/-- There are `40` unordered equidistant great-circle triples in `counterexample1Set` in total. -/
theorem card_ce1UnorderedTriples : ce1UnorderedTriples.card = 40 := by
  rw [ce1UnorderedTriples, Finset.card_image_of_injective _ ce1SignedTripleFinset_injective,
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]

/-- Geometric set of all unordered equidistant great-circle triples `{a, b, c}` of points in
`counterexample1Set` on `Sphere2`. -/
def ce1SphereTriples : Set (Set Sphere2) :=
  {S : Set Sphere2 | ∃ a ∈ counterexample1Set, ∃ b ∈ counterexample1Set,
    ∃ c ∈ counterexample1Set, IsEquidistantGreatCircleTriple a b c ∧ S = {a, b, c}}

theorem ce1SphereTriples_def :
    ce1SphereTriples =
      {S : Set Sphere2 | ∃ a ∈ counterexample1Set, ∃ b ∈ counterexample1Set,
        ∃ c ∈ counterexample1Set, IsEquidistantGreatCircleTriple a b c ∧ S = {a, b, c}} := by rfl

private noncomputable def ce1TripleFinsetToSphereSet (T : Finset (Fin 25 × Bool)) : Set Sphere2 :=
  ce1Point '' (T : Set (Fin 25 × Bool))

private lemma ce1TripleFinsetToSphereSet_inj : Function.Injective ce1TripleFinsetToSphereSet :=
  fun _ _ h ↦ Finset.coe_inj.mp (Set.image_injective.mpr ce1Point_injective h)

private lemma ce1SphereTriples_eq_image :
    ce1SphereTriples = ce1TripleFinsetToSphereSet '' (ce1UnorderedTriples : Set _) := by
  ext S
  simp only [ce1SphereTriples, counterexample1Set_def, Set.mem_range, Set.mem_ofPred_eq,
    Set.mem_image, Finset.mem_coe, mem_ce1UnorderedTriples_iff]
  constructor
  · rintro ⟨_, ⟨p₁, rfl⟩, _, ⟨p₂, rfl⟩, _, ⟨p₃, rfl⟩, htr, rfl⟩
    exact ⟨{p₁, p₂, p₃}, ⟨p₁, p₂, p₃, rfl, htr⟩, by
      simp [ce1TripleFinsetToSphereSet, Set.image_insert_eq]⟩
  · rintro ⟨_, ⟨p₁, p₂, p₃, rfl, htr⟩, rfl⟩
    exact ⟨ce1Point p₁, ⟨p₁, rfl⟩, ce1Point p₂, ⟨p₂, rfl⟩, ce1Point p₃, ⟨p₃, rfl⟩, htr, by
      simp [ce1TripleFinsetToSphereSet, Set.image_insert_eq]⟩

/-- Geometric set-cardinality form: `counterexample1Set` spans exactly `40` unordered equidistant
great-circle triples on `Sphere2`. -/
theorem ce1SphereTriples_ncard : ce1SphereTriples.ncard = 40 := by
  rw [ce1SphereTriples_eq_image, Set.ncard_image_of_injective _ ce1TripleFinsetToSphereSet_inj,
    Set.ncard_coe_finset, card_ce1UnorderedTriples]

/-! ### 2. Petersen and 10-Vertex Möbius Ladder Quotients and `10 + 10 + 5` Orbit Partition -/

/-- The canonical 10-vertex Möbius ladder graph on `ZMod 10`, defined as the circulant graph with
cycle jumps `±1` and diametral rungs `5`. -/
def mobiusLadder10 : SimpleGraph (ZMod 10) :=
  SimpleGraph.circulantGraph ({1, (5 : ZMod 10)} : Set (ZMod 10))

theorem mobiusLadder10_def :
    mobiusLadder10 = SimpleGraph.circulantGraph ({1, (5 : ZMod 10)} : Set (ZMod 10)) := by rfl

/-- Decidability of adjacency in the 10-vertex Möbius ladder `mobiusLadder10`. -/
instance instDecidableRelMobiusLadder10Adj : DecidableRel mobiusLadder10.Adj := fun u v ↦
  decidable_of_iff (u ≠ v ∧ ((u - v = 1 ∨ u - v = 5) ∨ (v - u = 1 ∨ v - u = 5))) <| by
    simp [mobiusLadder10]

/-- `mobiusLadder10` is a cubic (`3`-regular) simple graph on 10 vertices. -/
theorem isRegularOfDegree_mobiusLadder10 : mobiusLadder10.IsRegularOfDegree 3 := by
  simp only [SimpleGraph.IsRegularOfDegree]; decide

/-- Unordered 3-element subset of antipodal representative indices `Fin 25` underlying the `m`-th
antipodal great-circle triple-pair (`m : Fin 20`). -/
def ce1QuotientTriple (m : Fin 20) : Finset (Fin 25) :=
  let t := ce1OrientedBaseTriple m; {t.1.1, t.2.1.1, t.2.2.1}

theorem ce1QuotientTriple_def (m : Fin 20) :
    ce1QuotientTriple m =
      let t := ce1OrientedBaseTriple m; {t.1.1, t.2.1.1, t.2.2.1} := by rfl

/-- Antipodal quotient triple-incidence graph on the 10 original icosahedral-dodecahedral
triple-pairs (`0..9`). -/
def ce1OldTripleGraph : SimpleGraph (Fin 10) where
  Adj m₁ m₂ := m₁ ≠ m₂ ∧
    (ce1QuotientTriple (Fin.castLE (by decide) m₁) ∩
      ce1QuotientTriple (Fin.castLE (by decide) m₂)).Nonempty
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by rwa [Finset.inter_comm]⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Decidability of adjacency in `ce1OldTripleGraph`. -/
instance instDecidableRelCe1OldTripleGraphAdj : DecidableRel ce1OldTripleGraph.Adj := fun m₁ m₂ ↦
  inferInstanceAs (Decidable (m₁ ≠ m₂ ∧
    (ce1QuotientTriple (Fin.castLE (by decide) m₁) ∩
      ce1QuotientTriple (Fin.castLE (by decide) m₂)).Nonempty))

private def ce1OldToPetersenFun : Fin 10 → Fin 5 × Bool
  | 0 => (0, false) | 1 => (0, true) | 2 => (1, true) | 3 => (4, true) | 4 => (3, false)
  | 5 => (2, false) | 6 => (1, false) | 7 => (2, true) | 8 => (3, true) | 9 => (4, false)

private def petersenToCe1OldFun : Fin 5 × Bool → Fin 10
  | (0, false) => 0 | (0, true) => 1 | (1, false) => 6 | (1, true) => 2 | (2, false) => 5
  | (2, true) => 7 | (3, false) => 4 | (3, true) => 8 | (4, false) => 9 | (4, true) => 3

/-- Explicit graph isomorphism between `ce1OldTripleGraph` and `SimpleGraph.petersenGraph`. -/
def ce1OldTripleGraphIsoPetersen : ce1OldTripleGraph ≃g SimpleGraph.petersenGraph where
  toFun := ce1OldToPetersenFun
  invFun := petersenToCe1OldFun
  left_inv := by decide
  right_inv := by decide
  map_rel_iff' := by intro m₁ m₂; revert m₁ m₂; decide

/-- Graph isomorphism identifying `ce1OldTripleGraph` with `icosTripleGraph`. -/
def ce1OldTripleGraphIsoIcosTripleGraph : ce1OldTripleGraph ≃g icosTripleGraph :=
  ce1OldTripleGraphIsoPetersen.trans icosQuotientGraphIsoPetersen.symm

/-- Antipodal quotient triple-incidence graph on the 10 new triple-pairs (`10..19`). -/
def ce1NewTripleGraph : SimpleGraph (Fin 10) where
  Adj k₁ k₂ := k₁ ≠ k₂ ∧
    (ce1QuotientTriple ⟨10 + k₁.1, by omega⟩ ∩
      ce1QuotientTriple ⟨10 + k₂.1, by omega⟩).Nonempty
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by rwa [Finset.inter_comm]⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Decidability of adjacency in `ce1NewTripleGraph`. -/
instance instDecidableRelCe1NewTripleGraphAdj : DecidableRel ce1NewTripleGraph.Adj := fun k₁ k₂ ↦
  inferInstanceAs (Decidable (k₁ ≠ k₂ ∧
    (ce1QuotientTriple ⟨10 + k₁.1, by omega⟩ ∩
      ce1QuotientTriple ⟨10 + k₂.1, by omega⟩).Nonempty))

private def ce1NewToMobiusFun : Fin 10 → ZMod 10
  | 0 => 0 | 1 => 5 | 2 => 3 | 3 => 8 | 4 => 2 | 5 => 7 | 6 => 1 | 7 => 6 | 8 => 9 | 9 => 4

private def mobiusToCe1NewFun (z : ZMod 10) : Fin 10 :=
  match z.val with
  | 0 => 0 | 1 => 6 | 2 => 4 | 3 => 2 | 4 => 9 | 5 => 1 | 6 => 7 | 7 => 5 | 8 => 3 | _ => 8

/-- **Explicit graph isomorphism `ce1NewTripleGraph ≃g mobiusLadder10`** identifying the 10 new
antipodal great-circle triple-pairs (`10..19`) with the 10-vertex Möbius ladder. -/
def ce1NewTripleGraphIsoMobiusLadder : ce1NewTripleGraph ≃g mobiusLadder10 where
  toFun := ce1NewToMobiusFun
  invFun := mobiusToCe1NewFun
  left_inv := by decide
  right_inv := by decide
  map_rel_iff' := by intro k₁ k₂; revert k₁ k₂; decide

/-- The 10 antipodal point-pair orbits appearing exclusively in the Petersen quotient (`0..9`). -/
def ce1PetersenOnlyOrbits : Finset (Fin 25) := {0, 1, 3, 4, 7, 10, 11, 12, 13, 14}

theorem ce1PetersenOnlyOrbits_def :
    ce1PetersenOnlyOrbits = {0, 1, 3, 4, 7, 10, 11, 12, 13, 14} := by rfl

/-- The 10 added antipodal point-pair orbits (`15..24`), appearing exclusively in the Möbius
ladder quotient (`10..19`). -/
def ce1NewOrbits : Finset (Fin 25) := {15, 16, 17, 18, 19, 20, 21, 22, 23, 24}

theorem ce1NewOrbits_def :
    ce1NewOrbits = {15, 16, 17, 18, 19, 20, 21, 22, 23, 24} := by rfl

/-- The 5 original decagonal-circle orbits (`{2, 5, 6, 8, 9}`) shared by both quotient graphs. -/
def ce1SharedOrbits : Finset (Fin 25) := {2, 5, 6, 8, 9}

theorem ce1SharedOrbits_def : ce1SharedOrbits = {2, 5, 6, 8, 9} := by rfl

/-- `ce1PetersenOnlyOrbits` contains exactly `10` antipodal point-pair orbits. -/
theorem card_ce1PetersenOnlyOrbits : ce1PetersenOnlyOrbits.card = 10 := by decide

/-- `ce1NewOrbits` contains exactly `10` antipodal point-pair orbits. -/
theorem card_ce1NewOrbits : ce1NewOrbits.card = 10 := by decide

/-- `ce1SharedOrbits` contains exactly `5` antipodal point-pair orbits. -/
theorem card_ce1SharedOrbits : ce1SharedOrbits.card = 5 := by decide

/-- `ce1PetersenOnlyOrbits` and `ce1NewOrbits` are disjoint. -/
theorem disjoint_ce1PetersenOnlyOrbits_ce1NewOrbits :
    Disjoint ce1PetersenOnlyOrbits ce1NewOrbits := by decide

/-- `ce1PetersenOnlyOrbits` and `ce1SharedOrbits` are disjoint. -/
theorem disjoint_ce1PetersenOnlyOrbits_ce1SharedOrbits :
    Disjoint ce1PetersenOnlyOrbits ce1SharedOrbits := by decide

/-- `ce1NewOrbits` and `ce1SharedOrbits` are disjoint. -/
theorem disjoint_ce1NewOrbits_ce1SharedOrbits :
    Disjoint ce1NewOrbits ce1SharedOrbits := by decide

/-- The 25 antipodal point-pair orbits partition into `10` Petersen-only orbits, `10` new orbits,
and `5` shared orbits. -/
theorem ce1OrbitPartition_union :
    ce1PetersenOnlyOrbits ∪ ce1NewOrbits ∪ ce1SharedOrbits = Finset.univ := by decide

/-- Predicate that orbit `i : Fin 25` is the shared edge-orbit of two distinct triple-pairs in
`ce1OldTripleGraph`. -/
def ce1AppearsInOldQuotient (i : Fin 25) : Prop :=
  ∃ m₁ m₂ : Fin 10, m₁ ≠ m₂ ∧
    i ∈ ce1QuotientTriple (Fin.castLE (by decide) m₁) ∩
      ce1QuotientTriple (Fin.castLE (by decide) m₂)

theorem ce1AppearsInOldQuotient_def (i : Fin 25) :
    ce1AppearsInOldQuotient i ↔ ∃ m₁ m₂ : Fin 10, m₁ ≠ m₂ ∧
      i ∈ ce1QuotientTriple (Fin.castLE (by decide) m₁) ∩
        ce1QuotientTriple (Fin.castLE (by decide) m₂) := by rfl

/-- Decidability of `ce1AppearsInOldQuotient`. -/
instance instDecidablePredCe1AppearsInOldQuotient : DecidablePred ce1AppearsInOldQuotient :=
  fun i ↦ inferInstanceAs (Decidable (∃ m₁ m₂ : Fin 10, m₁ ≠ m₂ ∧
    i ∈ ce1QuotientTriple (Fin.castLE (by decide) m₁) ∩
      ce1QuotientTriple (Fin.castLE (by decide) m₂)))

/-- Predicate that orbit `i : Fin 25` is the shared edge-orbit of two distinct triple-pairs in
`ce1NewTripleGraph`. -/
def ce1AppearsInNewQuotient (i : Fin 25) : Prop :=
  ∃ k₁ k₂ : Fin 10, k₁ ≠ k₂ ∧
    i ∈ ce1QuotientTriple ⟨10 + k₁.1, by omega⟩ ∩ ce1QuotientTriple ⟨10 + k₂.1, by omega⟩

theorem ce1AppearsInNewQuotient_def (i : Fin 25) :
    ce1AppearsInNewQuotient i ↔ ∃ k₁ k₂ : Fin 10, k₁ ≠ k₂ ∧
      i ∈ ce1QuotientTriple ⟨10 + k₁.1, by omega⟩ ∩
        ce1QuotientTriple ⟨10 + k₂.1, by omega⟩ := by rfl

/-- Decidability of `ce1AppearsInNewQuotient`. -/
instance instDecidablePredCe1AppearsInNewQuotient : DecidablePred ce1AppearsInNewQuotient :=
  fun i ↦ inferInstanceAs (Decidable (∃ k₁ k₂ : Fin 10, k₁ ≠ k₂ ∧
    i ∈ ce1QuotientTriple ⟨10 + k₁.1, by omega⟩ ∩ ce1QuotientTriple ⟨10 + k₂.1, by omega⟩))

/-- Exact incidence characterization of `ce1PetersenOnlyOrbits`: orbits occurring as edges in
`ce1OldTripleGraph` and not in `ce1NewTripleGraph`. -/
theorem mem_ce1PetersenOnlyOrbits_iff (i : Fin 25) :
    i ∈ ce1PetersenOnlyOrbits ↔ ce1AppearsInOldQuotient i ∧ ¬ ce1AppearsInNewQuotient i := by
  fin_cases i <;> decide

/-- Exact incidence characterization of `ce1NewOrbits`: orbits occurring as edges in
`ce1NewTripleGraph` and not in `ce1OldTripleGraph`. -/
theorem mem_ce1NewOrbits_iff (i : Fin 25) :
    i ∈ ce1NewOrbits ↔ ¬ ce1AppearsInOldQuotient i ∧ ce1AppearsInNewQuotient i := by
  fin_cases i <;> decide

/-- Exact incidence characterization of `ce1SharedOrbits`: orbits occurring as edges in both
`ce1OldTripleGraph` and `ce1NewTripleGraph`. -/
theorem mem_ce1SharedOrbits_iff (i : Fin 25) :
    i ∈ ce1SharedOrbits ↔ ce1AppearsInOldQuotient i ∧ ce1AppearsInNewQuotient i := by
  fin_cases i <;> decide

/-- Spanning subgraph of `ce1OldTripleGraph` formed by the 5 shared orbits `ce1SharedOrbits`. -/
def ce1OldSharedSubgraph : ce1OldTripleGraph.Subgraph where
  verts := Set.univ
  Adj m₁ m₂ := m₁ ≠ m₂ ∧
    ((ce1QuotientTriple (Fin.castLE (by decide) m₁) ∩
      ce1QuotientTriple (Fin.castLE (by decide) m₂)) ∩ ce1SharedOrbits).Nonempty
  adj_sub h := ⟨h.1, h.2.mono Finset.inter_subset_left⟩
  edge_vert _ := Set.mem_univ _
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by
    rwa [Finset.inter_comm (ce1QuotientTriple _)]⟩⟩

/-- Decidability of adjacency in `ce1OldSharedSubgraph`. -/
instance instDecidableRelCe1OldSharedSubgraphAdj : DecidableRel ce1OldSharedSubgraph.Adj :=
  fun m₁ m₂ ↦ inferInstanceAs (Decidable (m₁ ≠ m₂ ∧
    ((ce1QuotientTriple (Fin.castLE (by decide) m₁) ∩
      ce1QuotientTriple (Fin.castLE (by decide) m₂)) ∩ ce1SharedOrbits).Nonempty))

/-- Spanning subgraph of `ce1NewTripleGraph` formed by the 5 shared orbits `ce1SharedOrbits`. -/
def ce1NewSharedSubgraph : ce1NewTripleGraph.Subgraph where
  verts := Set.univ
  Adj k₁ k₂ := k₁ ≠ k₂ ∧
    ((ce1QuotientTriple ⟨10 + k₁.1, by omega⟩ ∩
      ce1QuotientTriple ⟨10 + k₂.1, by omega⟩) ∩ ce1SharedOrbits).Nonempty
  adj_sub h := ⟨h.1, h.2.mono Finset.inter_subset_left⟩
  edge_vert _ := Set.mem_univ _
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by
    rwa [Finset.inter_comm (ce1QuotientTriple _)]⟩⟩

/-- Decidability of adjacency in `ce1NewSharedSubgraph`. -/
instance instDecidableRelCe1NewSharedSubgraphAdj : DecidableRel ce1NewSharedSubgraph.Adj :=
  fun k₁ k₂ ↦ inferInstanceAs (Decidable (k₁ ≠ k₂ ∧
    ((ce1QuotientTriple ⟨10 + k₁.1, by omega⟩ ∩
      ce1QuotientTriple ⟨10 + k₂.1, by omega⟩) ∩ ce1SharedOrbits).Nonempty))

/-- The 5 shared orbits `ce1SharedOrbits` form a perfect matching in `ce1OldTripleGraph`. -/
theorem isPerfectMatching_ce1OldSharedSubgraph : ce1OldSharedSubgraph.IsPerfectMatching := by
  simp only [SimpleGraph.Subgraph.isPerfectMatching_iff, ExistsUnique]
  intro v; fin_cases v <;> decide

/-- The 5 shared orbits `ce1SharedOrbits` form a perfect matching in `ce1NewTripleGraph`. -/
theorem isPerfectMatching_ce1NewSharedSubgraph : ce1NewSharedSubgraph.IsPerfectMatching := by
  simp only [SimpleGraph.Subgraph.isPerfectMatching_iff, ExistsUnique]
  intro v; fin_cases v <;> decide

/-- Image of `ce1OldSharedSubgraph` in `SimpleGraph.petersenGraph` is a perfect matching. -/
theorem isPerfectMatching_petersenSharedSubgraph :
    (ce1OldSharedSubgraph.map ce1OldTripleGraphIsoPetersen.toHom).IsPerfectMatching :=
  ⟨(SimpleGraph.Subgraph.Iso.isMatching_map ce1OldTripleGraphIsoPetersen).mpr
    isPerfectMatching_ce1OldSharedSubgraph.1,
   fun v ↦ ⟨ce1OldTripleGraphIsoPetersen.symm v, Set.mem_univ _,
    ce1OldTripleGraphIsoPetersen.apply_symm_apply v⟩⟩

/-- Image of `ce1NewSharedSubgraph` in `mobiusLadder10` is a perfect matching. -/
theorem isPerfectMatching_mobiusSharedSubgraph :
    (ce1NewSharedSubgraph.map ce1NewTripleGraphIsoMobiusLadder.toHom).IsPerfectMatching :=
  ⟨(SimpleGraph.Subgraph.Iso.isMatching_map ce1NewTripleGraphIsoMobiusLadder).mpr
    isPerfectMatching_ce1NewSharedSubgraph.1,
   fun v ↦ ⟨ce1NewTripleGraphIsoMobiusLadder.symm v, Set.mem_univ _,
    ce1NewTripleGraphIsoMobiusLadder.apply_symm_apply v⟩⟩

/-! ### 3. Non-Existence of Nowhere-Zero 5-Flows and Explicit Nowhere-Zero 6-Flow -/

private def ce1ZMod5Valid (g3 g4 g6 g7 g8 g15 : ZMod 5) : Bool :=
  (g6 != 0) && (g7 != 0) && (g8 != 0) && (g7 - 1 != 0) && (g8 - 1 != 0) && (g6 + g7 != 0) &&
  (g3 != 0) && (g4 != 0) && (g15 != 0) &&
  let g9 := g7 - 1
  let g10 := g8 - 1
  let g1 := g4 - g6
  let g5 := g3 - g1
  let g14 := g9 - g3
  let g12 := -g4 - g8
  let g11 := g5 - g10
  let g2 := g12 - g14
  let g17 := -g2 - g15
  let g23 := -g8 - g15
  let g19 := g6 + g23
  let g21 := -g5 - g19
  let g22 := g9 + g17
  let g20 := -g5 - g22
  let g24 := g20 - g6
  let g16 := -g8 - g24
  let g18 := g21 - g9
  (g1 != 0) && (g5 != 0) && (g14 != 0) && (g12 != 0) && (g11 != 0) && (g2 != 0) &&
  (g17 != 0) && (g23 != 0) && (g19 != 0) && (g21 != 0) && (g22 != 0) && (g20 != 0) &&
  (g24 != 0) && (g16 != 0) && (g18 != 0)

private lemma ce1ZMod5Valid_eq_false (g6 g7 g8 : ZMod 5) :
    ∀ g3 g4 g15 : ZMod 5, ce1ZMod5Valid g3 g4 g6 g7 g8 g15 = false := by
  fin_cases g6 <;> fin_cases g7 <;> fin_cases g8 <;> first | (intro _ _ _; rfl) | decide

/-- **No nowhere-zero `ZMod 5` solution on `counterexample1Set`**: no assignment
`f : Fin 25 → ZMod 5` of nonzero residues mod `5` satisfies all 20 signed triple-sum equations of
`ce1OrientedBaseTriple`. -/
theorem not_exists_ce1Rep_zmod5_solution :
    ¬ ∃ f : Fin 25 → ZMod 5, (∀ i : Fin 25, f i ≠ 0) ∧
      (∀ m : Fin 20,
        let t := ce1OrientedBaseTriple m
        (if t.1.2 then -f t.1.1 else f t.1.1) +
          (if t.2.1.2 then -f t.2.1.1 else f t.2.1.1) +
          (if t.2.2.2 then -f t.2.2.1 else f t.2.2.1) = 0) := by
  rintro ⟨f, hf_ne, hf_tr⟩
  have hpow4 : ∀ x : ZMod 5, x ≠ 0 → x ^ 3 * x = 1 := by decide
  let c : ZMod 5 := f 0 ^ 3
  let g : Fin 25 → ZMod 5 := fun i ↦ c * f i
  have hg0 : g 0 = 1 := hpow4 (f 0) (hf_ne 0)
  have hg_ne : ∀ i : Fin 25, g i ≠ 0 := fun i h0 ↦ hf_ne i <| by
    calc f i = 1 * f i := (one_mul _).symm
      _ = f 0 * g i := by dsimp [g, c]; rw [← hpow4 (f 0) (hf_ne 0)]; ring
      _ = 0 := by rw [h0, mul_zero]
  have hg_tr : ∀ m : Fin 20,
      let t := ce1OrientedBaseTriple m
      (if t.1.2 then -g t.1.1 else g t.1.1) +
        (if t.2.1.2 then -g t.2.1.1 else g t.2.1.1) +
        (if t.2.2.2 then -g t.2.2.1 else g t.2.2.1) = 0 := fun m ↦ by
    have hm := congrArg (c * ·) (hf_tr m)
    rcases t_eq : ce1OrientedBaseTriple m with ⟨⟨i₁, b₁⟩, ⟨i₂, b₂⟩, ⟨i₃, b₃⟩⟩
    rw [t_eq] at hm
    cases b₁ <;> cases b₂ <;> cases b₃ <;> (dsimp [g, t_eq] at hm ⊢; linear_combination hm)
  have eq0 : g 7 - 1 = g 9 := by
    have h := hg_tr 0; dsimp [ce1OrientedBaseTriple] at h; linear_combination hg0 - h
  have eq1 : g 8 - 1 = g 10 := by
    have h := hg_tr 1; dsimp [ce1OrientedBaseTriple] at h; linear_combination hg0 + h
  have eq3 : g 4 - g 6 = g 1 := by
    have h := hg_tr 3; dsimp [ce1OrientedBaseTriple] at h; linear_combination h
  have eq2 : g 3 - g 1 = g 5 := by
    have h := hg_tr 2; dsimp [ce1OrientedBaseTriple] at h; linear_combination -h
  have eq6 : g 9 - g 3 = g 14 := by
    have h := hg_tr 6; dsimp [ce1OrientedBaseTriple] at h; linear_combination -h
  have eq7 : -g 4 - g 8 = g 12 := by
    have h := hg_tr 7; dsimp [ce1OrientedBaseTriple] at h; linear_combination h
  have eq9 : g 6 + g 7 = g 13 := by
    have h := hg_tr 9; dsimp [ce1OrientedBaseTriple] at h; linear_combination h
  have eq8 : g 5 - g 10 = g 11 := by
    have h := hg_tr 8; dsimp [ce1OrientedBaseTriple] at h; linear_combination -h
  have eq5 : g 12 - g 14 = g 2 := by
    have h := hg_tr 5; dsimp [ce1OrientedBaseTriple] at h; linear_combination h
  have eq10 : -g 2 - g 15 = g 17 := by
    have h := hg_tr 10; dsimp [ce1OrientedBaseTriple] at h; linear_combination -h
  have eq16 : -g 8 - g 15 = g 23 := by
    have h := hg_tr 16; dsimp [ce1OrientedBaseTriple] at h; linear_combination -h
  have eq14 : g 6 + g 23 = g 19 := by
    have h := hg_tr 14; dsimp [ce1OrientedBaseTriple] at h; linear_combination h
  have eq12 : -g 5 - g 19 = g 21 := by
    have h := hg_tr 12; dsimp [ce1OrientedBaseTriple] at h; linear_combination -h
  have eq18 : g 9 + g 17 = g 22 := by
    have h := hg_tr 18; dsimp [ce1OrientedBaseTriple] at h; linear_combination h
  have eq13 : -g 5 - g 22 = g 20 := by
    have h := hg_tr 13; dsimp [ce1OrientedBaseTriple] at h; linear_combination -h
  have eq15 : g 20 - g 6 = g 24 := by
    have h := hg_tr 15; dsimp [ce1OrientedBaseTriple] at h; linear_combination -h
  have eq17 : -g 8 - g 24 = g 16 := by
    have h := hg_tr 17; dsimp [ce1OrientedBaseTriple] at h; linear_combination -h
  have eq19 : g 21 - g 9 = g 18 := by
    have h := hg_tr 19; dsimp [ce1OrientedBaseTriple] at h; linear_combination -h
  have htrue : ce1ZMod5Valid (g 3) (g 4) (g 6) (g 7) (g 8) (g 15) = true := by
    dsimp only [ce1ZMod5Valid]
    rw [eq0, eq1, eq9, eq3, eq2, eq6, eq7, eq8, eq5, eq10, eq16, eq14, eq12, eq18, eq13, eq15,
      eq17, eq19]
    simp [hg_ne]
  rw [ce1ZMod5Valid_eq_false] at htrue
  exact Bool.false_ne_true htrue

/-- **Main Counterexample 1 Theorem**: the 50-point sphere configuration `counterexample1Set`
admits **no** nowhere-zero `5`-flow (`IsSphereNowhereZeroKFlowOn counterexample1Set 5`). -/
theorem not_exists_isSphereNowhereZeroKFlowOn_counterexample1Set_five :
    ¬ ∃ q : Sphere2 → ℤ, IsSphereNowhereZeroKFlowOn counterexample1Set 5 q := by
  rintro ⟨q, hq⟩
  rw [isSphereNowhereZeroKFlowOn_def, counterexample1Set_def] at hq
  rcases hq with ⟨hq_nz, hq_anti, hq_tri⟩
  apply not_exists_ce1Rep_zmod5_solution
  refine ⟨fun i ↦ (q (ce1Rep i) : ZMod 5), fun i h0 ↦ ?_, fun m ↦ ?_⟩
  · obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (q (ce1Rep i)) 5).mp h0
    have hbd := hq_nz (ce1Rep i) ⟨(i, false), ce1Point_false i⟩
    have hlt := abs_lt.mp hbd.2; have hnz := hbd.1; omega
  · have hval : ∀ p : Fin 25 × Bool,
        q (ce1Point p) = if p.2 then -q (ce1Rep p.1) else q (ce1Rep p.1) := by
      rintro ⟨i, b⟩; cases b
      · simp
      · simp only [ce1Point_true, ite_true]
        linarith [hq_anti (ce1Rep i) ⟨(i, false), ce1Point_false i⟩ ⟨(i, true), ce1Point_true i⟩]
    let t := ce1OrientedBaseTriple m
    have htr : IsEquidistantGreatCircleTriple (ce1Point t.1) (ce1Point t.2.1) (ce1Point t.2.2) :=
      (isEquidistantGreatCircleTriple_ce1Point_iff t.1 t.2.1 t.2.2).mpr
        (ce1OrientedBaseTriple_isCe1IndexTriple m)
    have hsum := congrArg (Int.cast : ℤ → ZMod 5) <|
      hq_tri (ce1Point t.1) ⟨t.1, rfl⟩ (ce1Point t.2.1) ⟨t.2.1, rfl⟩
        (ce1Point t.2.2) ⟨t.2.2, rfl⟩ htr
    simp only [hval] at hsum
    rcases t_eq : ce1OrientedBaseTriple m with ⟨⟨i₁, b₁⟩, ⟨i₂, b₂⟩, ⟨i₃, b₃⟩⟩
    change _ = (0 : ZMod 5) at hsum; simp only [t, t_eq] at hsum ⊢
    cases b₁ <;> cases b₂ <;> cases b₃ <;> simpa using hsum

/-- The 150-point all-circles small-circle expansion `ce1AllCirclesExpansionSet` also admits
**no** nowhere-zero `5`-flow labeling. -/
theorem not_exists_isSphereNowhereZeroKFlowOn_ce1AllCirclesExpansionSet_five :
    ¬ ∃ q : Sphere2 → ℤ, IsSphereNowhereZeroKFlowOn ce1AllCirclesExpansionSet 5 q :=
  fun ⟨q, hq⟩ ↦ not_exists_isSphereNowhereZeroKFlowOn_counterexample1Set_five
    ⟨q, hq.mono_set counterexample1Set_subset_ce1AllCirclesExpansionSet⟩

/-- **Refutation of Jain's Second Unit Vector Flows Conjecture** via the 50-point configuration
`counterexample1Set`. -/
theorem not_jainSphereNZ5FlowConjecture_of_counterexample1 : ¬ JainSphereNZ5FlowConjecture := by
  rw [jainSphereNZ5FlowConjecture_def]
  exact fun ⟨q, hq⟩ ↦ not_exists_isSphereNowhereZeroKFlowOn_counterexample1Set_five
    ⟨q, hq.on_subset counterexample1Set⟩

/-- Explicit nowhere-zero `6`-flow values in `{-5, ..., -1, 1, ..., 5}` on the 25 canonical
antipodal representatives of `counterexample1Set`. -/
def ce1NZ6RepVal : Fin 25 → ℤ :=
  ![-5, 3, 3, 2, 2, -1, -1, -4, -4, 1, 1, -2, 2, -5, -1,
    -1, 1, -2, -4, 4, 2, -3, -1, 5, 3]

theorem ce1NZ6RepVal_def :
    ce1NZ6RepVal =
      ![-5, 3, 3, 2, 2, -1, -1, -4, -4, 1, 1, -2, 2, -5, -1,
        -1, 1, -2, -4, 4, 2, -3, -1, 5, 3] := by rfl

/-- Explicit integer labeling `q : Sphere2 → ℤ` extending the antipodal nowhere-zero `6`-flow on
`counterexample1Set` (and defaulting to `1` outside `counterexample1Set`). -/
noncomputable def ce1NZ6Labeling (x : Sphere2) : ℤ := by
  classical
  exact if h : ∃ p : Fin 25 × Bool, ce1Point p = x then
    if h.choose.2 then -ce1NZ6RepVal h.choose.1 else ce1NZ6RepVal h.choose.1
  else 1

private lemma ce1NZ6Labeling_ce1Point (p : Fin 25 × Bool) :
    ce1NZ6Labeling (ce1Point p) = if p.2 then -ce1NZ6RepVal p.1 else ce1NZ6RepVal p.1 := by
  classical
  have hex : ∃ q : Fin 25 × Bool, ce1Point q = ce1Point p := ⟨p, rfl⟩
  simp only [ce1NZ6Labeling, hex, ↓reduceDIte]
  rw [ce1Point_injective hex.choose_spec]

private lemma ce1NZ6_sum_signedTriple (ms : Fin 20 × Bool) :
    (∑ p ∈ ce1SignedTripleFinset ms,
      if p.2 then -ce1NZ6RepVal p.1 else ce1NZ6RepVal p.1) = 0 := by
  revert ms; decide

/-- `ce1NZ6Labeling` is a valid nowhere-zero `6`-flow labeling on `counterexample1Set`. -/
theorem isSphereNowhereZeroKFlowOn_counterexample1Set_six :
    IsSphereNowhereZeroKFlowOn counterexample1Set 6 ce1NZ6Labeling := by
  rw [isSphereNowhereZeroKFlowOn_def, counterexample1Set_def]
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨p, rfl⟩; rw [ce1NZ6Labeling_ce1Point]; revert p; decide
  · rintro _ ⟨⟨i, b⟩, rfl⟩ _
    have hnot : -ce1Point (i, b) = ce1Point (i, !b) := (ce1Point_not (i, b)).symm
    rw [hnot, ce1NZ6Labeling_ce1Point, ce1NZ6Labeling_ce1Point]; cases b <;> simp
  · rintro _ ⟨p₁, rfl⟩ _ ⟨p₂, rfl⟩ _ ⟨p₃, rfl⟩ htr
    have hmem := ce1IndexTriple_mem_ce1UnorderedTriples p₁ p₂ p₃
      ((isEquidistantGreatCircleTriple_ce1Point_iff p₁ p₂ p₃).mp htr)
    have hdist : p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ :=
      ⟨fun h ↦ htr.ne_ab (congrArg ce1Point h),
       fun h ↦ htr.ne_ac (congrArg ce1Point h),
       fun h ↦ htr.ne_bc (congrArg ce1Point h)⟩
    have hsum_set : (∑ p ∈ ({p₁, p₂, p₃} : Finset (Fin 25 × Bool)),
        (if p.2 then -ce1NZ6RepVal p.1 else ce1NZ6RepVal p.1)) =
        (if p₁.2 then -ce1NZ6RepVal p₁.1 else ce1NZ6RepVal p₁.1) +
        (if p₂.2 then -ce1NZ6RepVal p₂.1 else ce1NZ6RepVal p₂.1) +
        (if p₃.2 then -ce1NZ6RepVal p₃.1 else ce1NZ6RepVal p₃.1) := by
      rw [Finset.sum_insert (by simp [hdist.1, hdist.2.1]),
        Finset.sum_insert (by simp [hdist.2.2]), Finset.sum_singleton, add_assoc]
    rw [ce1NZ6Labeling_ce1Point, ce1NZ6Labeling_ce1Point, ce1NZ6Labeling_ce1Point, ← hsum_set]
    rcases Finset.mem_image.mp hmem with ⟨ms, _, hT⟩
    rw [← hT]; exact ce1NZ6_sum_signedTriple ms

/-- `counterexample1Set` admits a nowhere-zero `6`-flow labeling. -/
theorem exists_isSphereNowhereZeroKFlowOn_counterexample1Set_six :
    ∃ q : Sphere2 → ℤ, IsSphereNowhereZeroKFlowOn counterexample1Set 6 q :=
  ⟨ce1NZ6Labeling, isSphereNowhereZeroKFlowOn_counterexample1Set_six⟩

/-- `ce1NZ6Labeling` attains absolute value `5` on `counterexample1Set`. -/
theorem exists_abs_ce1NZ6Labeling_eq_five :
    ∃ p ∈ counterexample1Set, |ce1NZ6Labeling p| = 5 := by
  rw [counterexample1Set_def]
  exact ⟨ce1Rep 0, ⟨(0, false), ce1Point_false 0⟩,
    by rw [← ce1Point_false, ce1NZ6Labeling_ce1Point]; decide⟩

end Papers.arxiv_2603_23328
