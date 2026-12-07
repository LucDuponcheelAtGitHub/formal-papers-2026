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

public import Papers.arxiv_2603_23328.Counterexample2Coords

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Great-Circle Classification and Flow Results on the 36-Point Sphere Configuration

This module completes the analysis of the 36-point square-root configuration `counterexample2Set`
on `Sphere2` from Nikolay Ulyanov, *Graph Puzzles II.1: Counterexamples to Jain's Second Unit
Vector Flows Conjecture* (`arXiv:2603.23328` / `arXiv:2603.23328v1`), under standard Lean axioms.

## Main declarations

- **Pruned and induced equidistant great-circle triples**:
  - `Papers.arxiv_2603_23328.ce2Triple`,
    `Papers.arxiv_2603_23328.ce2Triple_isEquidistantGreatCircleTriple`, and
    `Papers.arxiv_2603_23328.ce2Triple_sum_eq_zero`: the 13 pruned antipodal base triples on
    `counterexample2Set` and proofs that each forms an equidistant great-circle triple summing to
    zero.
  - `Papers.arxiv_2603_23328.ce2AllBaseTriple`, `Papers.arxiv_2603_23328.ce2UnorderedTriples`,
    `Papers.arxiv_2603_23328.mem_ce2UnorderedTriples_iff`,
    `Papers.arxiv_2603_23328.card_ce2UnorderedTriples`,
    `Papers.arxiv_2603_23328.ce2SphereTriples`, and
    `Papers.arxiv_2603_23328.ce2SphereTriples_ncard`: complete classification of all induced
    equidistant great-circle triples in `counterexample2Set` into 14 antipodal pairs (`28`
    unordered triples on `Sphere2`).
- **Impossibility of mod-$5$ and nowhere-zero $5$-flow labelings, and disproof of Jain's second
  conjecture**:
  - `Papers.arxiv_2603_23328.not_exists_ce2_zmod5_flow`: no `ZMod 5`-valued nowhere-zero
    antipodal zero-sum triple labeling exists on `counterexample2Set`.
  - `Papers.arxiv_2603_23328.not_exists_isSphereNowhereZeroKFlowOn_counterexample2Set_five`,
    `Papers.arxiv_2603_23328.not_exists_nz5_on_counterexample2Set`, and
    `Papers.arxiv_2603_23328.not_jainSphereNZ5FlowConjecture_of_counterexample2`.
- **Explicit nowhere-zero $6$-flow labeling**:
  - `Papers.arxiv_2603_23328.ce2NZ6RepVal`, `Papers.arxiv_2603_23328.ce2NZ6Labeling`,
    `Papers.arxiv_2603_23328.isSphereNowhereZeroKFlowOn_counterexample2Set_six`,
    `Papers.arxiv_2603_23328.exists_isSphereNowhereZeroKFlowOn_counterexample2Set_six`,
    `Papers.arxiv_2603_23328.exists_abs_eq_five_ce2NZ6Labeling`, and
    `Papers.arxiv_2603_23328.exists_nz6_on_counterexample2Set`.

## Source correspondence

- Section 3.2 (*Counterexample 2*, 13 pruned great-circle triples, full induced triple structure on
  the 36-point set, impossibility of a nowhere-zero $5$-flow labeling, disproof of Conjecture 1.2,
  and existence of a nowhere-zero $6$-flow labeling attaining $\pm 5$) together with the mod-$k$
  flow observation in the final remarks: `ce2Triple`, `ce2Triple_isEquidistantGreatCircleTriple`,
  `ce2UnorderedTriples`, `mem_ce2UnorderedTriples_iff`, `card_ce2UnorderedTriples`,
  `ce2SphereTriples_ncard`, `not_exists_ce2_zmod5_flow`,
  `not_exists_isSphereNowhereZeroKFlowOn_counterexample2Set_five`,
  `not_jainSphereNZ5FlowConjecture_of_counterexample2`,
  `isSphereNowhereZeroKFlowOn_counterexample2Set_six`,
  `exists_isSphereNowhereZeroKFlowOn_counterexample2Set_six`,
  `exists_abs_eq_five_ce2NZ6Labeling`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_23328

/-! ### 1. The 13 Pruned Antipodal Great-Circle Triples -/

/-- The 13 pruned signed antipodal base triples among the 36 points of `counterexample2Set`. -/
def ce2Triple : Fin 13 → (Fin 18 × Bool) × (Fin 18 × Bool) × (Fin 18 × Bool)
  | 0 => ((0, false), (5, false), (4, true)) | 1 => ((0, false), (9, false), (7, true))
  | 2 => ((1, false), (3, true), (2, true)) | 3 => ((1, false), (13, true), (10, true))
  | 4 => ((1, false), (12, true), (11, true)) | 5 => ((2, false), (7, true), (14, true))
  | 6 => ((2, false), (6, true), (15, true)) | 7 => ((3, false), (9, true), (16, true))
  | 8 => ((3, false), (8, true), (17, true)) | 9 => ((4, false), (11, true), (14, true))
  | 10 => ((4, false), (10, true), (15, true)) | 11 => ((5, false), (13, true), (16, true))
  | 12 => ((5, false), (12, true), (17, true))

/-- Every triple `ce2Triple t` forms an equidistant great-circle triple on `Sphere2`. -/
theorem ce2Triple_isEquidistantGreatCircleTriple (t : Fin 13) :
    IsEquidistantGreatCircleTriple (ce2Point (ce2Triple t).1)
      (ce2Point (ce2Triple t).2.1) (ce2Point (ce2Triple t).2.2) := by
  rw [isEquidistantGreatCircleTriple_ce2Point_iff]; fin_cases t <;> decide

/-- Every triple `ce2Triple t` sums to zero in `EuclideanSpace ℝ (Fin 3)`. -/
theorem ce2Triple_sum_eq_zero (t : Fin 13) :
    (ce2Point (ce2Triple t).1 : EuclideanSpace ℝ (Fin 3)) +
      (ce2Point (ce2Triple t).2.1 : EuclideanSpace ℝ (Fin 3)) +
      (ce2Point (ce2Triple t).2.2 : EuclideanSpace ℝ (Fin 3)) = 0 :=
  (ce2Triple_isEquidistantGreatCircleTriple t).sum_eq_zero

/-! ### 2. Classification of All 28 Induced Great-Circle Triples on `counterexample2Set` -/

/-- All 14 antipodal base triples induced on `counterexample2Set`: the 13 pruned triples
`ce2Triple` together with the 14th induced triple `((0, false), (8, false), (6, true))`. -/
def ce2AllBaseTriple : Fin 14 → (Fin 18 × Bool) × (Fin 18 × Bool) × (Fin 18 × Bool)
  | 0 => ((0, false), (5, false), (4, true)) | 1 => ((0, false), (9, false), (7, true))
  | 2 => ((1, false), (3, true), (2, true)) | 3 => ((1, false), (13, true), (10, true))
  | 4 => ((1, false), (12, true), (11, true)) | 5 => ((2, false), (7, true), (14, true))
  | 6 => ((2, false), (6, true), (15, true)) | 7 => ((3, false), (9, true), (16, true))
  | 8 => ((3, false), (8, true), (17, true)) | 9 => ((4, false), (11, true), (14, true))
  | 10 => ((4, false), (10, true), (15, true)) | 11 => ((5, false), (13, true), (16, true))
  | 12 => ((5, false), (12, true), (17, true)) | 13 => ((0, false), (8, false), (6, true))

@[simp]
theorem ce2AllBaseTriple_castSucc (t : Fin 13) : ce2AllBaseTriple t.castSucc = ce2Triple t := by
  fin_cases t <;> rfl

@[simp]
theorem ce2AllBaseTriple_last :
    ce2AllBaseTriple 13 = ((0, false), (8, false), (6, true)) := by rfl

/-- All 28 unordered 3-element subsets of `Fin 18 × Bool` forming equidistant great-circle triples
in `counterexample2Set`, indexed by `(m, s) : Fin 14 × Bool`. -/
def ce2SignedTripleFinset (ms : Fin 14 × Bool) : Finset (Fin 18 × Bool) :=
  let t := ce2AllBaseTriple ms.1
  if ms.2 then {(t.1.1, !t.1.2), (t.2.1.1, !t.2.1.2), (t.2.2.1, !t.2.2.2)}
  else {t.1, t.2.1, t.2.2}

/-- The `Finset` of all 28 unordered equidistant great-circle triples (as 3-element `Finset`s of
indices in `Fin 18 × Bool`) induced on `counterexample2Set`. -/
def ce2UnorderedTriples : Finset (Finset (Fin 18 × Bool)) :=
  Finset.univ.image ce2SignedTripleFinset

theorem ce2UnorderedTriples_def :
    ce2UnorderedTriples = Finset.univ.image ce2SignedTripleFinset := by rfl

private lemma ce2SignedTripleFinset_injective : Function.Injective ce2SignedTripleFinset := by
  intro ms₁ ms₂ h; rcases ms₁ with ⟨m₁, s₁⟩
  fin_cases m₁ <;> cases s₁ <;> revert ms₂ h <;> decide

private lemma ce2SignedTripleFinset_sound (ms : Fin 14 × Bool) :
    ∃ p₁ p₂ p₃ : Fin 18 × Bool,
      ce2SignedTripleFinset ms = {p₁, p₂, p₃} ∧ isCe2IndexTriple p₁ p₂ p₃ := by
  rcases ms with ⟨m, s⟩; cases s
  · refine ⟨(ce2AllBaseTriple m).1, (ce2AllBaseTriple m).2.1, (ce2AllBaseTriple m).2.2, rfl, ?_⟩
    fin_cases m <;> decide
  · refine ⟨((ce2AllBaseTriple m).1.1, !(ce2AllBaseTriple m).1.2),
      ((ce2AllBaseTriple m).2.1.1, !(ce2AllBaseTriple m).2.1.2),
      ((ce2AllBaseTriple m).2.2.1, !(ce2AllBaseTriple m).2.2.2), rfl, ?_⟩
    fin_cases m <;> decide

private def findCe2PointByHalfCoord (c₀ c₁ c₂ : ℤ × ℤ × ℤ) : Option (Fin 18 × Bool) :=
  (List.finRange 18).findSome? fun i ↦
    if ce2RepHalfCoord i 0 == c₀ && ce2RepHalfCoord i 1 == c₁ &&
        ce2RepHalfCoord i 2 == c₂ then some (i, false)
    else if (-ce2RepHalfCoord i 0) == c₀ && (-ce2RepHalfCoord i 1) == c₁ &&
        (-ce2RepHalfCoord i 2) == c₂ then some (i, true)
    else none

private lemma findCe2PointByHalfCoord_ce2HalfCoord (w : Fin 18 × Bool) :
    findCe2PointByHalfCoord (ce2HalfCoord w 0) (ce2HalfCoord w 1)
      (ce2HalfCoord w 2) = some w := by
  rcases w with ⟨i, b⟩; fin_cases i <;> cases b <;> decide

private lemma findCe2Point_neg_sum_exists_ms (i₁ : Fin 18) (p₂ : Fin 18 × Bool) :
    ∀ p₃ ∈ findCe2PointByHalfCoord
      (-(ce2HalfCoord (i₁, false) 0 + ce2HalfCoord p₂ 0))
      (-(ce2HalfCoord (i₁, false) 1 + ce2HalfCoord p₂ 1))
      (-(ce2HalfCoord (i₁, false) 2 + ce2HalfCoord p₂ 2)),
      ∃ ms : Fin 14 × Bool,
        ({(i₁, false), p₂, p₃} : Finset (Fin 18 × Bool)) = ce2SignedTripleFinset ms := by
  fin_cases i₁ <;> revert p₂ <;> decide

private lemma isCe2IndexTriple_false_exists_ms (i₁ : Fin 18) (p₂ p₃ : Fin 18 × Bool)
    (h : isCe2IndexTriple (i₁, false) p₂ p₃) :
    ∃ ms : Fin 14 × Bool,
      ({(i₁, false), p₂, p₃} : Finset (Fin 18 × Bool)) = ce2SignedTripleFinset ms := by
  have heq : ∀ d : Fin 3,
      -(ce2HalfCoord (i₁, false) d + ce2HalfCoord p₂ d) = ce2HalfCoord p₃ d := fun d ↦ by
    have hd := h d
    ext
    · exact by have h1 := congrArg Prod.fst hd; dsimp at h1 ⊢; omega
    · exact by have h2 := congrArg (Prod.fst ∘ Prod.snd) hd; dsimp at h2 ⊢; omega
    · exact by have h3 := congrArg (Prod.snd ∘ Prod.snd) hd; dsimp at h3 ⊢; omega
  have hmem : p₃ ∈ findCe2PointByHalfCoord
      (-(ce2HalfCoord (i₁, false) 0 + ce2HalfCoord p₂ 0))
      (-(ce2HalfCoord (i₁, false) 1 + ce2HalfCoord p₂ 1))
      (-(ce2HalfCoord (i₁, false) 2 + ce2HalfCoord p₂ 2)) := by
    rw [heq 0, heq 1, heq 2, findCe2PointByHalfCoord_ce2HalfCoord]
    exact Option.mem_def.mpr rfl
  exact findCe2Point_neg_sum_exists_ms i₁ p₂ p₃ hmem

private lemma ce2IndexTriple_mem_ce2UnorderedTriples (p₁ p₂ p₃ : Fin 18 × Bool)
    (h : isCe2IndexTriple p₁ p₂ p₃) :
    ({p₁, p₂, p₃} : Finset (Fin 18 × Bool)) ∈ ce2UnorderedTriples := by
  rcases p₁ with ⟨i₁, b₁⟩; cases b₁
  · obtain ⟨ms, hset⟩ := isCe2IndexTriple_false_exists_ms i₁ p₂ p₃ h
    rw [hset, ce2UnorderedTriples]; exact Finset.mem_image_of_mem _ (Finset.mem_univ ms)
  · have hneg : isCe2IndexTriple (i₁, false) (p₂.1, !p₂.2) (p₃.1, !p₃.2) := by
      have htr : IsEquidistantGreatCircleTriple (-ce2Point (i₁, true)) (-ce2Point p₂)
          (-ce2Point p₃) :=
        ((isEquidistantGreatCircleTriple_ce2Point_iff (i₁, true) p₂ p₃).mpr h).neg
      rw [← ce2Point_not (i₁, true), ← ce2Point_not p₂, ← ce2Point_not p₃] at htr
      exact (isEquidistantGreatCircleTriple_ce2Point_iff (i₁, false) (p₂.1, !p₂.2)
        (p₃.1, !p₃.2)).mp htr
    obtain ⟨⟨m, s⟩, hset⟩ :=
      isCe2IndexTriple_false_exists_ms i₁ (p₂.1, !p₂.2) (p₃.1, !p₃.2) hneg
    have hflip : ({(i₁, true), p₂, p₃} : Finset (Fin 18 × Bool)) =
        ce2SignedTripleFinset (m, !s) := by
      have himg := congrArg (Finset.image (fun q : Fin 18 × Bool ↦ (q.1, !q.2))) hset
      rcases p₂ with ⟨i₂, b₂⟩; rcases p₃ with ⟨i₃, b₃⟩
      have h1 : Finset.image (fun q : Fin 18 × Bool ↦ (q.1, !q.2))
          ({(i₁, false), (i₂, !b₂), (i₃, !b₃)} : Finset (Fin 18 × Bool)) =
          {(i₁, true), (i₂, b₂), (i₃, b₃)} := by simp [Finset.image_insert]
      have h2 : Finset.image (fun q : Fin 18 × Bool ↦ (q.1, !q.2))
          (ce2SignedTripleFinset (m, s)) = ce2SignedTripleFinset (m, !s) := by
        fin_cases m <;> cases s <;> decide
      rwa [h1, h2] at himg
    rw [hflip, ce2UnorderedTriples]; exact Finset.mem_image_of_mem _ (Finset.mem_univ (m, !s))

/-- Exact characterization of `ce2UnorderedTriples`: a subset `T` of `Fin 18 × Bool` belongs to
`ce2UnorderedTriples` if and only if `T = {p₁, p₂, p₃}` for three vertices forming an equidistant
great-circle triple in `counterexample2Set`. -/
theorem mem_ce2UnorderedTriples_iff (T : Finset (Fin 18 × Bool)) :
    T ∈ ce2UnorderedTriples ↔
      ∃ p₁ p₂ p₃ : Fin 18 × Bool, T = {p₁, p₂, p₃} ∧
        IsEquidistantGreatCircleTriple (ce2Point p₁) (ce2Point p₂) (ce2Point p₃) := by
  constructor
  · intro hT
    rcases Finset.mem_image.mp hT with ⟨ms, _, rfl⟩
    obtain ⟨p₁, p₂, p₃, hset, htr⟩ := ce2SignedTripleFinset_sound ms
    exact ⟨p₁, p₂, p₃, hset, (isEquidistantGreatCircleTriple_ce2Point_iff p₁ p₂ p₃).mpr htr⟩
  · rintro ⟨p₁, p₂, p₃, rfl, htr⟩
    exact ce2IndexTriple_mem_ce2UnorderedTriples p₁ p₂ p₃
      ((isEquidistantGreatCircleTriple_ce2Point_iff p₁ p₂ p₃).mp htr)

/-- There are `28` unordered equidistant great-circle triples induced on `counterexample2Set`. -/
theorem card_ce2UnorderedTriples : ce2UnorderedTriples.card = 28 := by
  rw [ce2UnorderedTriples, Finset.card_image_of_injective _ ce2SignedTripleFinset_injective,
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]

/-- Geometric set of all unordered equidistant great-circle triples `{a, b, c}` of points in
`counterexample2Set` on `Sphere2`. -/
def ce2SphereTriples : Set (Set Sphere2) :=
  {S : Set Sphere2 | ∃ a ∈ counterexample2Set, ∃ b ∈ counterexample2Set,
    ∃ c ∈ counterexample2Set, IsEquidistantGreatCircleTriple a b c ∧ S = {a, b, c}}

theorem ce2SphereTriples_def :
    ce2SphereTriples =
      {S : Set Sphere2 | ∃ a ∈ counterexample2Set, ∃ b ∈ counterexample2Set,
        ∃ c ∈ counterexample2Set, IsEquidistantGreatCircleTriple a b c ∧ S = {a, b, c}} := by rfl

private noncomputable def ce2TripleFinsetToSphereSet (T : Finset (Fin 18 × Bool)) : Set Sphere2 :=
  ce2Point '' (T : Set (Fin 18 × Bool))

private lemma ce2TripleFinsetToSphereSet_inj : Function.Injective ce2TripleFinsetToSphereSet := by
  intro T₁ T₂ h; exact Finset.coe_inj.mp (Set.image_injective.mpr ce2Point_injective h)

private lemma ce2SphereTriples_eq_image :
    ce2SphereTriples = ce2TripleFinsetToSphereSet '' (ce2UnorderedTriples : Set _) := by
  ext S
  simp only [ce2SphereTriples, Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe,
    mem_ce2UnorderedTriples_iff, mem_counterexample2Set_iff]
  constructor
  · rintro ⟨_, ⟨p₁, rfl⟩, _, ⟨p₂, rfl⟩, _, ⟨p₃, rfl⟩, htr, rfl⟩
    refine ⟨{p₁, p₂, p₃}, ⟨p₁, p₂, p₃, rfl, htr⟩, ?_⟩
    simp [ce2TripleFinsetToSphereSet, Set.image_insert_eq]
  · rintro ⟨T, ⟨p₁, p₂, p₃, rfl, htr⟩, rfl⟩
    refine ⟨ce2Point p₁, ⟨p₁, rfl⟩, ce2Point p₂, ⟨p₂, rfl⟩, ce2Point p₃, ⟨p₃, rfl⟩, htr, ?_⟩
    simp [ce2TripleFinsetToSphereSet, Set.image_insert_eq]

/-- Geometric set-cardinality form: there are `28` unordered equidistant great-circle triples in
`counterexample2Set` on `Sphere2`. -/
theorem ce2SphereTriples_ncard : ce2SphereTriples.ncard = 28 := by
  rw [ce2SphereTriples_eq_image, Set.ncard_image_of_injective _ ce2TripleFinsetToSphereSet_inj,
    Set.ncard_coe_finset, card_ce2UnorderedTriples]

/-! ### 3. Impossibility of Mod-5 and Nowhere-Zero 5-Flows, and Disproof of Jain's Conjecture -/

private def ce2ZMod5SystemOK (a b c d x : ZMod 5) : Bool :=
  (a != 0) && (b != 0) && (c != 0) && (d != 0) && (x != 0) &&
  (c - d != 0) && (a + b != 0) && (a + b - x != 0) && (c - x != 0) &&
  (a - c + x != 0) && (-a - b + d + x != 0) && (a + 2 * b - d - x != 0) &&
  (a + 2 * b + c - 2 * d - x != 0) && (-2 * b - c + 2 * d + x != 0) &&
  (2 * b + 2 * c - 2 * d - x != 0) && (a - b - 2 * c + 2 * d + x != 0) &&
  (-a + b + 2 * c - d - x != 0) && (a - 2 * c + d + x != 0)

private lemma ce2ZMod5SystemOK_eq_false (a b c d x : ZMod 5) :
    ce2ZMod5SystemOK a b c d x = false := by
  fin_cases a <;> revert b c d x <;> decide

private lemma ce2ZMod5System_of_triples (v : Fin 18 → ZMod 5)
    (e0 : v 0 + v 5 + -v 4 = 0) (e1 : v 0 + v 9 + -v 7 = 0)
    (e2 : v 1 + -v 3 + -v 2 = 0) (e3 : v 1 + -v 13 + -v 10 = 0)
    (e4 : v 1 + -v 12 + -v 11 = 0) (e5 : v 2 + -v 7 + -v 14 = 0)
    (e6 : v 2 + -v 6 + -v 15 = 0) (e7 : v 3 + -v 9 + -v 16 = 0)
    (e8 : v 3 + -v 8 + -v 17 = 0) (e9 : v 4 + -v 11 + -v 14 = 0)
    (e10 : v 4 + -v 10 + -v 15 = 0) (e11 : v 5 + -v 13 + -v 16 = 0)
    (e12 : v 5 + -v 12 + -v 17 = 0) (hvi : ∀ i : Fin 18, v i ≠ 0) :
    ce2ZMod5SystemOK (v 2) (v 3) (v 4) (v 5) (v 10) = true := by
  have hv0 : v 4 - v 5 = v 0 := by linear_combination -e0
  have hv1 : v 2 + v 3 = v 1 := by linear_combination -e2
  have hv13 : v 2 + v 3 - v 10 = v 13 := by linear_combination -e2 + e3
  have hv15 : v 4 - v 10 = v 15 := by linear_combination e10
  have hv6 : v 2 - v 4 + v 10 = v 6 := by linear_combination e6 - e10
  have hv16 : -v 2 - v 3 + v 5 + v 10 = v 16 := by linear_combination e2 - e3 + e11
  have hv9 : v 2 + 2 * v 3 - v 5 - v 10 = v 9 := by linear_combination -e2 + e3 + e7 - e11
  have hv7 : v 2 + 2 * v 3 + v 4 - 2 * v 5 - v 10 = v 7 := by
    linear_combination -e0 + e1 - e2 + e3 + e7 - e11
  have hv14 : -2 * v 3 - v 4 + 2 * v 5 + v 10 = v 14 := by
    linear_combination e0 - e1 + e2 - e3 + e5 - e7 + e11
  have hv11 : 2 * v 3 + 2 * v 4 - 2 * v 5 - v 10 = v 11 := by
    linear_combination -e0 + e1 - e2 + e3 - e5 + e7 + e9 - e11
  have hv12 : v 2 - v 3 - 2 * v 4 + 2 * v 5 + v 10 = v 12 := by
    linear_combination e0 - e1 - e3 + e4 + e5 - e7 - e9 + e11
  have hv17 : -v 2 + v 3 + 2 * v 4 - v 5 - v 10 = v 17 := by
    linear_combination -e0 + e1 + e3 - e4 - e5 + e7 + e9 - e11 + e12
  have hv8 : v 2 - 2 * v 4 + v 5 + v 10 = v 8 := by
    linear_combination e0 - e1 - e3 + e4 + e5 - e7 + e8 - e9 + e11 - e12
  have hb : ∀ i : Fin 18, (v i != 0) = true := fun i ↦ bne_iff_ne.mpr (hvi i)
  simp only [ce2ZMod5SystemOK, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hb 2, hb 3⟩, hb 4⟩, hb 5⟩, hb 10⟩,
    hv0 ▸ hb 0⟩, hv1 ▸ hb 1⟩, hv13 ▸ hb 13⟩, hv15 ▸ hb 15⟩, hv6 ▸ hb 6⟩,
    hv16 ▸ hb 16⟩, hv9 ▸ hb 9⟩, hv7 ▸ hb 7⟩, hv14 ▸ hb 14⟩, hv11 ▸ hb 11⟩,
    hv12 ▸ hb 12⟩, hv17 ▸ hb 17⟩, hv8 ▸ hb 8⟩

/-- `counterexample2Set` admits **no** nowhere-zero `ZMod 5`-valued antipodal labeling whose sum
vanishes on every equidistant great-circle triple in `counterexample2Set`. -/
theorem not_exists_ce2_zmod5_flow :
    ¬ ∃ q : Sphere2 → ZMod 5,
      (∀ p ∈ counterexample2Set, q p ≠ 0) ∧
      (∀ p ∈ counterexample2Set, -p ∈ counterexample2Set → q (-p) + q p = 0) ∧
      (∀ a ∈ counterexample2Set, ∀ b ∈ counterexample2Set, ∀ c ∈ counterexample2Set,
        IsEquidistantGreatCircleTriple a b c → q a + q b + q c = 0) := by
  rintro ⟨q, hnz, hant, hsum⟩
  have hmem : ∀ u : Fin 18 × Bool, ce2Point u ∈ counterexample2Set :=
    fun u ↦ mem_counterexample2Set_iff.mpr ⟨u, rfl⟩
  let v : Fin 18 → ZMod 5 := fun i ↦ q (ce2Rep i)
  have hpt : ∀ u : Fin 18 × Bool, q (ce2Point u) = if u.2 then -v u.1 else v u.1 := by
    rintro ⟨i, (_ | _)⟩
    · simp [v]
    · have h := hant (ce2Rep i) (ce2Point_false i ▸ hmem (i, false))
        (ce2Point_true i ▸ hmem (i, true))
      simp only [ce2Point_true, ite_true, v]; linear_combination h
  have htr : ∀ t : Fin 13,
      (if (ce2Triple t).1.2 then -v (ce2Triple t).1.1 else v (ce2Triple t).1.1) +
      (if (ce2Triple t).2.1.2 then -v (ce2Triple t).2.1.1 else v (ce2Triple t).2.1.1) +
      (if (ce2Triple t).2.2.2 then -v (ce2Triple t).2.2.1 else v (ce2Triple t).2.2.1) = 0 := by
    intro t
    have ht := hsum _ (hmem _) _ (hmem _) _ (hmem _) (ce2Triple_isEquidistantGreatCircleTriple t)
    rwa [hpt, hpt, hpt] at ht
  have hok := ce2ZMod5System_of_triples v (htr 0) (htr 1) (htr 2) (htr 3) (htr 4) (htr 5)
    (htr 6) (htr 7) (htr 8) (htr 9) (htr 10) (htr 11) (htr 12)
    (fun i ↦ hnz (ce2Rep i) (ce2Point_false i ▸ hmem (i, false)))
  exact Bool.false_ne_true ((ce2ZMod5SystemOK_eq_false _ _ _ _ _).symm.trans hok)

/-- `counterexample2Set` admits **no** nowhere-zero $5$-flow labeling
(`IsSphereNowhereZeroKFlowOn counterexample2Set 5`). -/
theorem not_exists_isSphereNowhereZeroKFlowOn_counterexample2Set_five :
    ¬ ∃ q : Sphere2 → ℤ, IsSphereNowhereZeroKFlowOn counterexample2Set 5 q := by
  rintro ⟨q, hq⟩
  rw [isSphereNowhereZeroKFlowOn_def] at hq
  rcases hq with ⟨hq_nz, hq_anti, hq_tri⟩
  apply not_exists_ce2_zmod5_flow
  refine ⟨fun p ↦ (q p : ZMod 5), fun p hp h0 ↦ ?_, fun p hp hnp ↦ ?_,
    fun a ha b hb c hc htr ↦ ?_⟩
  · obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (q p) 5).mp h0
    have hnz := (hq_nz p hp).1; have hlt := abs_lt.mp (hq_nz p hp).2; omega
  · dsimp only; rw [← Int.cast_add, hq_anti p hp hnp, Int.cast_zero]
  · dsimp only; rw [← Int.cast_add, ← Int.cast_add, hq_tri a ha b hb c hc htr, Int.cast_zero]

/-- Ambient-sum formulation: no integer labeling $q : S^2 \to \mathbb{Z}$ on `counterexample2Set`
can take values in $\{-4, -3, -2, -1, 1, 2, 3, 4\}$ while satisfying antipodal negation
$q(-p) + q(p) = 0$ and vanishing on every zero-sum triple in `counterexample2Set`. -/
theorem not_exists_nz5_on_counterexample2Set :
    ¬ ∃ q : Sphere2 → ℤ,
      (∀ p ∈ counterexample2Set, q p ≠ 0 ∧ |q p| < 5) ∧
      (∀ p ∈ counterexample2Set, q (-p) + q p = 0) ∧
      (∀ a ∈ counterexample2Set, ∀ b ∈ counterexample2Set, ∀ c ∈ counterexample2Set,
        (a : EuclideanSpace ℝ (Fin 3)) + (b : EuclideanSpace ℝ (Fin 3)) +
          (c : EuclideanSpace ℝ (Fin 3)) = 0 →
        q a + q b + q c = 0) := by
  rintro ⟨q, hnz, hant, hsum⟩
  apply not_exists_isSphereNowhereZeroKFlowOn_counterexample2Set_five
  refine ⟨q, (isSphereNowhereZeroKFlowOn_def counterexample2Set 5 q).mpr ⟨hnz,
    fun p hp _ ↦ hant p hp, fun a ha b hb c hc htr ↦ hsum a ha b hb c hc htr.sum_eq_zero⟩⟩

/-- **Disproof of Jain's Second Unit Vector Flows Conjecture** via the 36-point square-root
configuration `counterexample2Set`: no global nowhere-zero $5$-flow labeling exists on
`Sphere2`. -/
theorem not_jainSphereNZ5FlowConjecture_of_counterexample2 :
    ¬ JainSphereNZ5FlowConjecture := by
  rw [jainSphereNZ5FlowConjecture_def]; rintro ⟨q, hq⟩
  exact not_exists_isSphereNowhereZeroKFlowOn_counterexample2Set_five
    ⟨q, hq.on_subset counterexample2Set⟩

/-! ### 4. Explicit Nowhere-Zero 6-Flow Labeling on `counterexample2Set` -/

/-- Explicit nowhere-zero $6$-flow values in $\{-5, \ldots, -1, 1, \ldots, 5\}$ on the 18
antipodal representatives `ce2Rep`. -/
def ce2NZ6RepVal : Fin 18 → ℤ :=
  ![1, -3, -1, -2, -3, -4, -2, 4, -3, 3, -4, 2, -5, 1, -5, 1, -5, 1]

private def ce2SignedNZ6Val (u : Fin 18 × Bool) : ℤ :=
  if u.2 then -ce2NZ6RepVal u.1 else ce2NZ6RepVal u.1

/-- Doubled $\mathbb{Z}$-linear functional realizing `2 * ce2NZ6RepVal` uniformly across all
doubled coordinate triples in `counterexample2Set`, guaranteeing automatic vanishing on every
induced zero-sum triple. -/
private def ce2DoubleLinearFlow (f : Fin 3 → ℤ × ℤ × ℤ) : ℤ :=
  3 * (f 0).1 + 7 * (f 0).2.1 - (f 1).1 - (f 1).2.1 + 3 * (f 2).2.2

private lemma ce2DoubleLinearFlow_zero : ce2DoubleLinearFlow (fun _ ↦ (0, 0, 0)) = 0 := by
  simp [ce2DoubleLinearFlow]

private lemma ce2DoubleLinearFlow_neg (f : Fin 3 → ℤ × ℤ × ℤ) :
    ce2DoubleLinearFlow (fun d ↦ -f d) = -ce2DoubleLinearFlow f := by
  simp only [ce2DoubleLinearFlow, Prod.fst_neg, Prod.snd_neg]; ring

private lemma ce2DoubleLinearFlow_add (f g : Fin 3 → ℤ × ℤ × ℤ) :
    ce2DoubleLinearFlow (fun d ↦ f d + g d) = ce2DoubleLinearFlow f + ce2DoubleLinearFlow g := by
  simp only [ce2DoubleLinearFlow, Prod.fst_add, Prod.snd_add]; ring

private lemma ce2DoubleLinearFlow_ce2HalfCoord (u : Fin 18 × Bool) :
    ce2DoubleLinearFlow (ce2HalfCoord u) = 2 * ce2SignedNZ6Val u := by
  have hrep : ∀ i : Fin 18, ce2DoubleLinearFlow (ce2RepHalfCoord i) = 2 * ce2NZ6RepVal i := by
    intro i; fin_cases i <;> decide
  rcases u with ⟨i, (_ | _)⟩
  · exact hrep i
  · change ce2DoubleLinearFlow (fun d ↦ -ce2RepHalfCoord i d) = 2 * -ce2NZ6RepVal i
    rw [ce2DoubleLinearFlow_neg, hrep i]; ring

/-- Explicit nowhere-zero $6$-flow labeling on `Sphere2` taking `ce2Point (i, false)` to
`ce2NZ6RepVal i`, `ce2Point (i, true)` to `-ce2NZ6RepVal i`, and points outside
`counterexample2Set` to `1`. -/
noncomputable def ce2NZ6Labeling (p : Sphere2) : ℤ := by
  classical
  exact if h : ∃ u : Fin 18 × Bool, ce2Point u = p then ce2SignedNZ6Val h.choose else 1

@[simp]
theorem ce2NZ6Labeling_ce2Point (u : Fin 18 × Bool) :
    ce2NZ6Labeling (ce2Point u) = if u.2 then -ce2NZ6RepVal u.1 else ce2NZ6RepVal u.1 := by
  classical
  have hex : ∃ v : Fin 18 × Bool, ce2Point v = ce2Point u := ⟨u, rfl⟩
  simp only [ce2NZ6Labeling, dite_eq_left hex]; rw [ce2Point_injective hex.choose_spec]; rfl

/-- Explicit verification that `ce2NZ6Labeling` is a nowhere-zero $6$-flow labeling restricted to
`counterexample2Set`. -/
theorem isSphereNowhereZeroKFlowOn_counterexample2Set_six :
    IsSphereNowhereZeroKFlowOn counterexample2Set 6 ce2NZ6Labeling := by
  rw [isSphereNowhereZeroKFlowOn_def]; refine ⟨?_, ?_, ?_⟩
  · intro p hp
    rcases mem_counterexample2Set_iff.mp hp with ⟨⟨i, b⟩, rfl⟩
    rw [ce2NZ6Labeling_ce2Point]; cases b <;> fin_cases i <;> decide
  · intro p hp _
    rcases mem_counterexample2Set_iff.mp hp with ⟨u, rfl⟩
    rw [← ce2Point_not, ce2NZ6Labeling_ce2Point, ce2NZ6Labeling_ce2Point]
    rcases u with ⟨i, (_ | _)⟩ <;> simp
  · intro a ha b hb c hc htr
    rcases mem_counterexample2Set_iff.mp ha with ⟨u, rfl⟩
    rcases mem_counterexample2Set_iff.mp hb with ⟨v, rfl⟩
    rcases mem_counterexample2Set_iff.mp hc with ⟨w, rfl⟩
    have hhalf : isCe2IndexTriple u v w :=
      (isEquidistantGreatCircleTriple_ce2Point_iff u v w).mp htr
    have h2 : 2 * (ce2NZ6Labeling (ce2Point u) + ce2NZ6Labeling (ce2Point v) +
        ce2NZ6Labeling (ce2Point w)) = 0 := by
      have hu : 2 * ce2NZ6Labeling (ce2Point u) = ce2DoubleLinearFlow (ce2HalfCoord u) := by
        rw [ce2NZ6Labeling_ce2Point]; exact (ce2DoubleLinearFlow_ce2HalfCoord u).symm
      have hv : 2 * ce2NZ6Labeling (ce2Point v) = ce2DoubleLinearFlow (ce2HalfCoord v) := by
        rw [ce2NZ6Labeling_ce2Point]; exact (ce2DoubleLinearFlow_ce2HalfCoord v).symm
      have hw : 2 * ce2NZ6Labeling (ce2Point w) = ce2DoubleLinearFlow (ce2HalfCoord w) := by
        rw [ce2NZ6Labeling_ce2Point]; exact (ce2DoubleLinearFlow_ce2HalfCoord w).symm
      calc
        2 * (ce2NZ6Labeling (ce2Point u) + ce2NZ6Labeling (ce2Point v) +
            ce2NZ6Labeling (ce2Point w))
          = ce2DoubleLinearFlow (ce2HalfCoord u) + ce2DoubleLinearFlow (ce2HalfCoord v) +
              ce2DoubleLinearFlow (ce2HalfCoord w) := by omega
        _ = ce2DoubleLinearFlow
              (fun d ↦ ce2HalfCoord u d + ce2HalfCoord v d + ce2HalfCoord w d) := by
            rw [← ce2DoubleLinearFlow_add, ← ce2DoubleLinearFlow_add]
        _ = 0 := by
            have hfn : (fun d ↦ ce2HalfCoord u d + ce2HalfCoord v d + ce2HalfCoord w d) =
                fun _ ↦ (0, 0, 0) := funext hhalf
            rw [hfn, ce2DoubleLinearFlow_zero]
    omega

/-- `counterexample2Set` admits a nowhere-zero $6$-flow labeling on `Sphere2`. -/
theorem exists_isSphereNowhereZeroKFlowOn_counterexample2Set_six :
    ∃ q : Sphere2 → ℤ, IsSphereNowhereZeroKFlowOn counterexample2Set 6 q :=
  ⟨ce2NZ6Labeling, isSphereNowhereZeroKFlowOn_counterexample2Set_six⟩

/-- The nowhere-zero $6$-flow labeling `ce2NZ6Labeling` attains absolute value $5$ on
`counterexample2Set`. -/
theorem exists_abs_eq_five_ce2NZ6Labeling :
    ∃ p ∈ counterexample2Set, |ce2NZ6Labeling p| = 5 := by
  refine ⟨ce2Point (12, false), mem_counterexample2Set_iff.mpr ⟨(12, false), rfl⟩, ?_⟩
  rw [ce2NZ6Labeling_ce2Point]; decide

/-- Combined summary of the explicit nowhere-zero $6$-flow labeling `ce2NZ6Labeling` on
`counterexample2Set` in ambient zero-sum form. -/
theorem exists_nz6_on_counterexample2Set :
    (∀ p ∈ counterexample2Set, ce2NZ6Labeling p ≠ 0 ∧ |ce2NZ6Labeling p| < 6) ∧
    (∃ p ∈ counterexample2Set, |ce2NZ6Labeling p| = 5) ∧
    (∀ p ∈ counterexample2Set, ce2NZ6Labeling (-p) + ce2NZ6Labeling p = 0) ∧
    (∀ a ∈ counterexample2Set, ∀ b ∈ counterexample2Set, ∀ c ∈ counterexample2Set,
      (a : EuclideanSpace ℝ (Fin 3)) + (b : EuclideanSpace ℝ (Fin 3)) +
        (c : EuclideanSpace ℝ (Fin 3)) = 0 →
      ce2NZ6Labeling a + ce2NZ6Labeling b + ce2NZ6Labeling c = 0) := by
  have h6 := (isSphereNowhereZeroKFlowOn_def counterexample2Set 6 ce2NZ6Labeling).mp
    isSphereNowhereZeroKFlowOn_counterexample2Set_six
  refine ⟨h6.1, exists_abs_eq_five_ce2NZ6Labeling,
    fun p hp ↦ h6.2.1 p hp (neg_mem_counterexample2Set hp),
    fun a ha b hb c hc hsum ↦
      h6.2.2 a ha b hb c hc ((isEquidistantGreatCircleTriple_iff_sum_eq_zero a b c).mpr hsum)⟩

end Papers.arxiv_2603_23328
