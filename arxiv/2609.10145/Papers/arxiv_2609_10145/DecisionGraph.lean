module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Kashif Rashid, "A Robust Binary Nonlinear Solver for Multi-stage Decisions", arXiv:2609.10145,
   https://arxiv.org/abs/2609.10145 (staged source Multistage_framework_v2.tex). Original paper
   copyright (c) 2026 the author, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
   penalty formulations, test-case properties, and algorithm semantics translated and formalized in
   Lean 4; no endorsement by the original author is implied.
   See README.md. -/

public import PaperLib.Optimization.Bilevel.LayeredDAG
public import PaperLib.Optimization.Qubo.Basic
public import Mathlib.Data.Nat.Log

import Mathlib.Data.Nat.Bitwise

/-!
# Multi-stage Decision Graph, Layered DAG Realization, and Binary Encoding

Lean 4 formalization of the multi-stage decision graph framework, layered directed acyclic graph
representation, stage-by-stage binary bit-width encoding, and bit-block slicing from Kashif Rashid,
*A Robust Binary Nonlinear Solver for Multi-stage Decisions* (`arXiv:2609.10145`,
`Multistage_framework_v2.tex`), built on
`Optimization.Bilevel.LayeredDAG` and `Optimization.Qubo`.

## Main declarations

- **Uniform path-space combinatorics**:
  - `Papers.arxiv_2609_10145.uniformPathSpace_card`,
    `Papers.arxiv_2609_10145.binaryPathSpace_card`.
- **Multi-stage decision graphs and feasibility**:
  - `Papers.arxiv_2609_10145.MultiStageGraph`,
    `Papers.arxiv_2609_10145.MultiStageGraph.totalChoices`,
    `Papers.arxiv_2609_10145.MultiStageGraph.totalChoices_pos`,
    `Papers.arxiv_2609_10145.MultiStageGraph.card_choiceTuple`,
    `Papers.arxiv_2609_10145.MultiStageGraph.full`,
    `Papers.arxiv_2609_10145.MultiStageGraph.empty`,
    `Papers.arxiv_2609_10145.MultiStageGraph.setLink`,
    `Papers.arxiv_2609_10145.MultiStageGraph.IsFullyConnected`,
    `Papers.arxiv_2609_10145.MultiStageGraph.isFullyConnected_full`,
    `Papers.arxiv_2609_10145.MultiStageGraph.IsFeasiblePath`,
    `Papers.arxiv_2609_10145.MultiStageGraph.IsFullyConnected.isFeasiblePath`,
    `Papers.arxiv_2609_10145.MultiStageGraph.card_feasiblePath_of_isFullyConnected`.
- **Canonical `Optimization.Bilevel.LayeredDAG` realization**:
  - `Papers.arxiv_2609_10145.StageVertex`, `Papers.arxiv_2609_10145.StageHom`,
    `Papers.arxiv_2609_10145.stageLayer`,
    `Papers.arxiv_2609_10145.MultiStageGraph.toLayeredDAG`,
    `Papers.arxiv_2609_10145.MultiStageGraph.walkOfFeasiblePath`,
    `Papers.arxiv_2609_10145.MultiStageGraph.feasiblePathOfWalk`,
    `Papers.arxiv_2609_10145.MultiStageGraph.feasiblePathEquivArrowWalk`,
    `Papers.arxiv_2609_10145.MultiStageGraph.isAcyclic_assignment`,
    `Papers.arxiv_2609_10145.MultiStageGraph.isPath_of_arrowWalk`.
- **Binary bit-width encoding, block slicing, and `Optimization.Qubo` bridge**:
  - `Papers.arxiv_2609_10145.minBitWidth`,
    `Papers.arxiv_2609_10145.le_two_pow_minBitWidth`,
    `Papers.arxiv_2609_10145.minBitWidth_le_iff`,
    `Papers.arxiv_2609_10145.bLeng`, `Papers.arxiv_2609_10145.sLeng`,
    `Papers.arxiv_2609_10145.decodeBits`, `Papers.arxiv_2609_10145.encodeBits`,
    `Papers.arxiv_2609_10145.decodeBits_lt`, `Papers.arxiv_2609_10145.decodeBits_encodeBits`,
    `Papers.arxiv_2609_10145.encodeBits_decodeBits`,
    `Papers.arxiv_2609_10145.bitsEquivFinPowTwo`,
    `Papers.arxiv_2609_10145.decodeBits_eq_binaryAncillaVal`,
    `Papers.arxiv_2609_10145.encodeBits_eq_binaryAncillaOfNat`,
    `Papers.arxiv_2609_10145.stageOffset`,
    `Papers.arxiv_2609_10145.stageOffset_add_lt`,
    `Papers.arxiv_2609_10145.extractStageBits`,
    `Papers.arxiv_2609_10145.decodeStageChoice`,
    `Papers.arxiv_2609_10145.decodeStageChoice_lt`,
    `Papers.arxiv_2609_10145.stageSlack`, `Papers.arxiv_2609_10145.InStageRange`,
    `Papers.arxiv_2609_10145.encodeStageChoices`,
    `Papers.arxiv_2609_10145.card_binaryBlockSpace`,
    `Papers.arxiv_2609_10145.totalChoices_le_binaryBlockSpace`,
    `Papers.arxiv_2609_10145.exists_inStageRange_decodeStageChoice_eq`.
- **Six-stage benchmark witness (Figures 1–2)**:
  - `Papers.arxiv_2609_10145.sixStageChoices`,
    `Papers.arxiv_2609_10145.sixStageFullGraph`,
    `Papers.arxiv_2609_10145.sixStagePartialGraph`,
    `Papers.arxiv_2609_10145.bLeng_minBitWidth_sixStageChoices`,
    `Papers.arxiv_2609_10145.two_pow_eleven_eq`,
    `Papers.arxiv_2609_10145.card_binaryBlockSpace_sixStageChoices`,
    `Papers.arxiv_2609_10145.prod_sixStageChoices_eq`,
    `Papers.arxiv_2609_10145.sixStageWitness_properties`.

## Source correspondence

Corresponds to `Multistage_framework_v2.tex`:

- Section *Multi-stage Decision Framework* (lines 135–140): uniform $M^N$ and binary $2^N$
  path-space cardinalities (`uniformPathSpace_card`, `binaryPathSpace_card`).
- Section *Multi-stage Decision Framework* (lines 144–148) and *Define MyProb* (lines 486–488):
  stage choice counts, active/deactivated link maps `[j-1, i, j, k, 1/0]`, full/empty
  initialization, and path feasibility (`MultiStageGraph`, `full`, `empty`, `setLink`,
  `IsFullyConnected`, `IsFeasiblePath`, `toLayeredDAG`, `feasiblePathEquivArrowWalk`).
- Section *Multi-stage Decision Framework* (lines 159–169), *Binary Nonlinear Solver*
  (lines 240–245), and *Process MyProb* (lines 518–543): bit-width sizing $m_k^b$, binary
  string length $b_{\mathrm{leng}}$, total length $s_{\mathrm{leng}} = b_{\mathrm{leng}} +
  c_{\mathrm{leng}}$, stage block indices $[k_{\mathrm{st}}, k_{\mathrm{ed}}]$, choice slack,
  valid index ranges, and binary decoding/encoding (`minBitWidth`, `bLeng`, `sLeng`,
  `decodeBits`, `encodeBits`, `stageOffset`, `extractStageBits`, `decodeStageChoice`,
  `stageSlack`, `InStageRange`).
- Figures 1–2 (`Multistage_framework_v2.tex`, lines 199–216): 6-stage configuration
  `[4, 3, 3, 4, 2, 3]` requiring $2^{11} = 2048$ binary combinations (`sixStageChoices`,
  `bLeng_minBitWidth_sixStageChoices`, `two_pow_eleven_eq`, `prod_sixStageChoices_eq`).

## Formalization Notes

Because `Multistage_framework_v2.tex` omits the explicit edge table of Figure 2,
`sixStagePartialGraph` is a synthetic partially connected witness matching the reported
`[4, 3, 3, 4, 2, 3]` stage dimensions and $2^{11} = 2048$ binary space.
-/

public section

namespace Papers.arxiv_2609_10145

/-! ### Uniform path-space combinatorics -/

section UniformPathSpace

/-- The uniform decision-path space over `N` stages with `M` choices per stage has cardinality
`M ^ N`. -/
theorem uniformPathSpace_card (N M : ℕ) : Fintype.card (Fin N → Fin M) = M ^ N := by
  simp [Fintype.card_fin]

/-- The binary decision-path space over `N` stages (`M = 2`) has cardinality `2 ^ N`. -/
theorem binaryPathSpace_card (N : ℕ) : Fintype.card (Fin N → Bool) = 2 ^ N := by
  simp [Fintype.card_bool, Fintype.card_fin]

end UniformPathSpace

/-! ### Multi-stage decision graphs -/

/-- A directed multi-stage decision graph with `N` stages, positive choice counts `choices j` at
each stage `j : Fin N`, and Boolean stage-to-stage adjacency maps `link`. -/
@[ext]
structure MultiStageGraph (N : ℕ) where
  /-- Number of selectable component choices at each stage `j : Fin N`. -/
  choices : Fin N → ℕ
  /-- Positivity of the choice count at every stage. -/
  choices_pos : ∀ j, 0 < choices j
  /-- Adjacency map from component `i` at stage `j` to component `k` at stage `j + 1`. -/
  link : ∀ (j : Fin N) (hj : j.1 + 1 < N),
    Fin (choices j) → Fin (choices ⟨j.1 + 1, hj⟩) → Bool

namespace MultiStageGraph

section Basic

variable {N : ℕ}

/-- Total number of stage-choice combinations `∏ j, G.choices j` of a multi-stage graph `G`. -/
@[expose]
def totalChoices (G : MultiStageGraph N) : ℕ := ∏ j : Fin N, G.choices j

/-- Definitional unfolding lemma for `MultiStageGraph.totalChoices`. -/
theorem totalChoices_def (G : MultiStageGraph N) :
    G.totalChoices = ∏ j : Fin N, G.choices j := rfl

/-- Over zero stages, the total number of choice tuples is `1`. -/
@[simp, grind =]
theorem totalChoices_zero (G : MultiStageGraph 0) : G.totalChoices = 1 := by
  simp [G.totalChoices_def]

/-- Every multi-stage decision graph has at least one stage-choice tuple. -/
theorem totalChoices_pos (G : MultiStageGraph N) : 0 < G.totalChoices :=
  Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ ↦ (G.choices_pos j).ne')

/-- The type of all stage-choice tuples `(j : Fin N) → Fin (G.choices j)` has cardinality
`G.totalChoices`. -/
theorem card_choiceTuple (G : MultiStageGraph N) :
    Fintype.card ((j : Fin N) → Fin (G.choices j)) = G.totalChoices := by
  simp [Fintype.card_pi, Fintype.card_fin, G.totalChoices_def]

/-- Construct the fully connected multi-stage graph with all adjacent-stage links active. -/
@[expose]
def full {N : ℕ} (choices : Fin N → ℕ) (choices_pos : ∀ j, 0 < choices j) :
    MultiStageGraph N where
  choices := choices
  choices_pos := choices_pos
  link _ _ _ _ := true

/-- Definitional unfolding of `MultiStageGraph.full`. -/
theorem full_def {N : ℕ} (choices : Fin N → ℕ) (choices_pos : ∀ j, 0 < choices j) :
    full choices choices_pos = ⟨choices, choices_pos, fun _ _ _ _ ↦ true⟩ := rfl

/-- The choice counts of `MultiStageGraph.full` equal the supplied `choices`. -/
@[simp, grind =]
theorem full_choices {N : ℕ} (choices : Fin N → ℕ) (choices_pos : ∀ j, 0 < choices j) :
    (full choices choices_pos).choices = choices := rfl

/-- Every adjacent-stage link in `MultiStageGraph.full` is active. -/
@[simp, grind =]
theorem full_link {N : ℕ} (choices : Fin N → ℕ) (choices_pos : ∀ j, 0 < choices j)
    (j : Fin N) (hj : j.1 + 1 < N) (i : Fin (choices j))
    (k : Fin (choices ⟨j.1 + 1, hj⟩)) :
    (full choices choices_pos).link j hj i k = true := rfl

/-- Construct the empty-link multi-stage graph with all adjacent-stage links deactivated. -/
@[expose]
def empty {N : ℕ} (choices : Fin N → ℕ) (choices_pos : ∀ j, 0 < choices j) :
    MultiStageGraph N where
  choices := choices
  choices_pos := choices_pos
  link _ _ _ _ := false

/-- Definitional unfolding of `MultiStageGraph.empty`. -/
theorem empty_def {N : ℕ} (choices : Fin N → ℕ) (choices_pos : ∀ j, 0 < choices j) :
    empty choices choices_pos = ⟨choices, choices_pos, fun _ _ _ _ ↦ false⟩ := rfl

/-- The choice counts of `MultiStageGraph.empty` equal the supplied `choices`. -/
@[simp, grind =]
theorem empty_choices {N : ℕ} (choices : Fin N → ℕ) (choices_pos : ∀ j, 0 < choices j) :
    (empty choices choices_pos).choices = choices := rfl

/-- Every adjacent-stage link in `MultiStageGraph.empty` is inactive. -/
@[simp, grind =]
theorem empty_link {N : ℕ} (choices : Fin N → ℕ) (choices_pos : ∀ j, 0 < choices j)
    (j : Fin N) (hj : j.1 + 1 < N) (i : Fin (choices j))
    (k : Fin (choices ⟨j.1 + 1, hj⟩)) :
    (empty choices choices_pos).link j hj i k = false := rfl

/-- Activate (`flag = true`) or deactivate (`flag = false`) the link between component `i` at
stage `j` and component `k` at stage `j + 1`, matching `[j-1, i, j, k, 1/0]`. -/
@[expose]
def setLink (G : MultiStageGraph N) (j : Fin N) (hj : j.1 + 1 < N)
    (i : Fin (G.choices j)) (k : Fin (G.choices ⟨j.1 + 1, hj⟩)) (flag : Bool) :
    MultiStageGraph N where
  choices := G.choices
  choices_pos := G.choices_pos
  link j' hj' i' k' :=
    if j' = j ∧ i'.1 = i.1 ∧ k'.1 = k.1 then flag else G.link j' hj' i' k'

/-- Definitional unfolding of `MultiStageGraph.setLink`. -/
theorem setLink_def (G : MultiStageGraph N) (j : Fin N) (hj : j.1 + 1 < N)
    (i : Fin (G.choices j)) (k : Fin (G.choices ⟨j.1 + 1, hj⟩)) (flag : Bool) :
    G.setLink j hj i k flag =
      ⟨G.choices, G.choices_pos, fun j' hj' i' k' ↦
        if j' = j ∧ i'.1 = i.1 ∧ k'.1 = k.1 then flag else G.link j' hj' i' k'⟩ := rfl

/-- `setLink` preserves stage choice counts. -/
@[simp, grind =]
theorem setLink_choices (G : MultiStageGraph N) (j : Fin N) (hj : j.1 + 1 < N)
    (i : Fin (G.choices j)) (k : Fin (G.choices ⟨j.1 + 1, hj⟩)) (flag : Bool) :
    (G.setLink j hj i k flag).choices = G.choices := rfl

/-- `setLink` preserves `totalChoices`. -/
@[simp, grind =]
theorem totalChoices_setLink (G : MultiStageGraph N) (j : Fin N) (hj : j.1 + 1 < N)
    (i : Fin (G.choices j)) (k : Fin (G.choices ⟨j.1 + 1, hj⟩)) (flag : Bool) :
    (G.setLink j hj i k flag).totalChoices = G.totalChoices := rfl

/-- Evaluation of `link` after `setLink`. -/
@[simp, grind =]
theorem setLink_link (G : MultiStageGraph N) (j : Fin N) (hj : j.1 + 1 < N)
    (i : Fin (G.choices j)) (k : Fin (G.choices ⟨j.1 + 1, hj⟩)) (flag : Bool)
    (j' : Fin N) (hj' : j'.1 + 1 < N) (i' : Fin (G.choices j'))
    (k' : Fin (G.choices ⟨j'.1 + 1, hj'⟩)) :
    (G.setLink j hj i k flag).link j' hj' i' k' =
      if j' = j ∧ i'.1 = i.1 ∧ k'.1 = k.1 then flag else G.link j' hj' i' k' := rfl

/-- Evaluating `setLink` at the modified link `(j, i, k)` returns `flag`. -/
theorem setLink_link_self (G : MultiStageGraph N) (j : Fin N) (hj : j.1 + 1 < N)
    (i : Fin (G.choices j)) (k : Fin (G.choices ⟨j.1 + 1, hj⟩)) (flag : Bool) :
    (G.setLink j hj i k flag).link j hj i k = flag := by
  rw [G.setLink_link]
  simp

/-- Evaluating `setLink` at any distinct link `(j', i', k')` leaves `G.link` unchanged. -/
theorem setLink_link_of_ne (G : MultiStageGraph N) (j : Fin N) (hj : j.1 + 1 < N)
    (i : Fin (G.choices j)) (k : Fin (G.choices ⟨j.1 + 1, hj⟩)) (flag : Bool)
    (j' : Fin N) (hj' : j'.1 + 1 < N) (i' : Fin (G.choices j'))
    (k' : Fin (G.choices ⟨j'.1 + 1, hj'⟩)) (hne : j' ≠ j ∨ i'.1 ≠ i.1 ∨ k'.1 ≠ k.1) :
    (G.setLink j hj i k flag).link j' hj' i' k' = G.link j' hj' i' k' := by
  rw [setLink_link, ite_eq_right_iff]
  rintro ⟨rfl, hi, hk⟩
  rcases hne with h | h | h
  · exact absurd rfl h
  · exact absurd hi h
  · exact absurd hk h

/-- Predicate asserting that every adjacent-stage pair of components in `G` is connected. -/
@[expose]
def IsFullyConnected (G : MultiStageGraph N) : Prop :=
  ∀ (j : Fin N) (hj : j.1 + 1 < N) (i : Fin (G.choices j))
    (k : Fin (G.choices ⟨j.1 + 1, hj⟩)), G.link j hj i k = true

/-- Definitional equality for `MultiStageGraph.IsFullyConnected`. -/
theorem isFullyConnected_def (G : MultiStageGraph N) :
    G.IsFullyConnected =
      (∀ (j : Fin N) (hj : j.1 + 1 < N) (i : Fin (G.choices j))
        (k : Fin (G.choices ⟨j.1 + 1, hj⟩)), G.link j hj i k = true) := rfl

/-- Characterization of `MultiStageGraph.IsFullyConnected`. -/
@[grind =]
theorem isFullyConnected_iff (G : MultiStageGraph N) :
    G.IsFullyConnected ↔
      ∀ (j : Fin N) (hj : j.1 + 1 < N) (i : Fin (G.choices j))
        (k : Fin (G.choices ⟨j.1 + 1, hj⟩)), G.link j hj i k = true := by
  rw [G.isFullyConnected_def]

/-- Decidability of `MultiStageGraph.IsFullyConnected`. -/
instance instDecidablePredIsFullyConnected :
    DecidablePred (@MultiStageGraph.IsFullyConnected N) :=
  fun G ↦ decidable_of_iff
    (∀ (j : Fin N) (hj : j.1 + 1 < N) (i : Fin (G.choices j))
      (k : Fin (G.choices ⟨j.1 + 1, hj⟩)), G.link j hj i k = true)
    (isFullyConnected_iff G).symm

/-- `MultiStageGraph.full` is fully connected. -/
theorem isFullyConnected_full (choices : Fin N → ℕ) (choices_pos : ∀ j, 0 < choices j) :
    (full choices choices_pos).IsFullyConnected := fun _ _ _ _ ↦ rfl

/-- Predicate asserting that a stage-choice tuple `y` traverses only active adjacent-stage links
in `G`. -/
@[expose]
def IsFeasiblePath (G : MultiStageGraph N) (y : (j : Fin N) → Fin (G.choices j)) : Prop :=
  ∀ (j : Fin N) (hj : j.1 + 1 < N), G.link j hj (y j) (y ⟨j.1 + 1, hj⟩) = true

/-- Definitional equality for `MultiStageGraph.IsFeasiblePath`. -/
theorem isFeasiblePath_def (G : MultiStageGraph N) (y : (j : Fin N) → Fin (G.choices j)) :
    G.IsFeasiblePath y =
      (∀ (j : Fin N) (hj : j.1 + 1 < N), G.link j hj (y j) (y ⟨j.1 + 1, hj⟩) = true) := rfl

/-- Characterization of `MultiStageGraph.IsFeasiblePath`. -/
@[grind =]
theorem isFeasiblePath_iff (G : MultiStageGraph N) (y : (j : Fin N) → Fin (G.choices j)) :
    G.IsFeasiblePath y ↔
      ∀ (j : Fin N) (hj : j.1 + 1 < N), G.link j hj (y j) (y ⟨j.1 + 1, hj⟩) = true := by
  rw [G.isFeasiblePath_def y]

/-- Decidability of `MultiStageGraph.IsFeasiblePath`. -/
instance instDecidablePredIsFeasiblePath (G : MultiStageGraph N) :
    DecidablePred G.IsFeasiblePath :=
  fun y ↦ decidable_of_iff
    (∀ (j : Fin N) (hj : j.1 + 1 < N), G.link j hj (y j) (y ⟨j.1 + 1, hj⟩) = true)
    (isFeasiblePath_iff G y).symm

/-- In a fully connected multi-stage graph, every stage-choice tuple is a feasible path. -/
theorem IsFullyConnected.isFeasiblePath {G : MultiStageGraph N} (hG : G.IsFullyConnected)
    (y : (j : Fin N) → Fin (G.choices j)) : G.IsFeasiblePath y :=
  fun j hj ↦ hG j hj (y j) (y ⟨j.1 + 1, hj⟩)

/-- In a fully connected multi-stage graph, the feasible paths have cardinality `G.totalChoices`. -/
theorem card_feasiblePath_of_isFullyConnected {G : MultiStageGraph N} (hG : G.IsFullyConnected) :
    Fintype.card {y : (j : Fin N) → Fin (G.choices j) // G.IsFeasiblePath y} =
      G.totalChoices := by
  rw [Fintype.card_congr (Equiv.subtypeUnivEquiv hG.isFeasiblePath), G.card_choiceTuple]

/-- Deactivating a link (`flag = false`) restricts feasible paths: any path feasible after
`G.setLink j hj i k false` was already feasible in `G`. -/
theorem isFeasiblePath_of_setLink_false (G : MultiStageGraph N) (j : Fin N) (hj : j.1 + 1 < N)
    (i : Fin (G.choices j)) (k : Fin (G.choices ⟨j.1 + 1, hj⟩))
    {y : (m : Fin N) → Fin (G.choices m)}
    (hy : (G.setLink j hj i k false).IsFeasiblePath y) :
    G.IsFeasiblePath y := by
  intro m hm
  have hm' := hy m hm
  rw [setLink_link] at hm'
  by_cases h : m = j ∧ (y m).1 = i.1 ∧ (y ⟨m.1 + 1, hm⟩).1 = k.1
  · simp [h] at hm'
  · simpa [h] using hm'

end Basic

end MultiStageGraph

/-! ### Canonical `Optimization.Bilevel.LayeredDAG` realization -/

section LayeredDAGRealization

/-- Vertices of the layered DAG associated with a multi-stage graph `G`: a distinguished `start`
node, component nodes `stage j k`, and a distinguished `terminal` node. -/
inductive StageVertex {N : ℕ} (G : MultiStageGraph N) : Type
  /-- The initial source vertex before stage `0`. -/
  | start : StageVertex G
  /-- Component `k` in decision stage `j`. -/
  | stage (j : Fin N) (k : Fin (G.choices j)) : StageVertex G
  /-- The final sink vertex after stage `N - 1`. -/
  | terminal : StageVertex G
  deriving DecidableEq

/-- Finite type instance for `StageVertex G`. -/
instance instFintypeStageVertex {N : ℕ} (G : MultiStageGraph N) : Fintype (StageVertex G) :=
  let e : StageVertex G ≃ Unit ⊕ (Σ j : Fin N, Fin (G.choices j)) ⊕ Unit :=
    { toFun
        | .start => Sum.inl ()
        | .stage j k => Sum.inr (Sum.inl ⟨j, k⟩)
        | .terminal => Sum.inr (Sum.inr ())
      invFun
        | Sum.inl () => .start
        | Sum.inr (Sum.inl ⟨j, k⟩) => .stage j k
        | Sum.inr (Sum.inr ()) => .terminal
      left_inv x := by cases x <;> rfl
      right_inv x := by rcases x with ⟨⟩ | ⟨⟨j, k⟩⟩ | ⟨⟩ <;> rfl }
  Fintype.ofEquiv _ e.symm

/-- Arrow family of the layered DAG associated with a multi-stage graph `G`: edges from `start`
to stage `0`, active `link` edges from stage `j` to stage `j + 1`, edges from stage `N - 1` to
`terminal`, and a direct `start`–`terminal` edge when `N = 0`. -/
inductive StageHom {N : ℕ} (G : MultiStageGraph N) : StageVertex G → StageVertex G → Type
  /-- Edge from `start` to component `k` at stage `0`. -/
  | startToStage {j : Fin N} (hj : j.1 = 0) (k : Fin (G.choices j)) :
      StageHom G .start (.stage j k)
  /-- Active transition edge from component `i` at stage `j` to `k` at stage `j + 1`. -/
  | stageToStage {j j' : Fin N} (hj : j.1 + 1 < N) (hj' : j' = ⟨j.1 + 1, hj⟩)
      (i : Fin (G.choices j)) (k : Fin (G.choices j'))
      (hlink : G.link j hj i (hj' ▸ k) = true) :
      StageHom G (.stage j i) (.stage j' k)
  /-- Edge from component `i` at the final stage `N - 1` to `terminal`. -/
  | stageToTerminal {j : Fin N} (hj : j.1 + 1 = N) (i : Fin (G.choices j)) :
      StageHom G (.stage j i) .terminal
  /-- Direct `start`–`terminal` edge in the degenerate `0`-stage graph. -/
  | startToTerminal (hN : N = 0) :
      StageHom G .start .terminal

/-- At most one directed edge runs between any two vertices in `StageHom G`. -/
instance instSubsingletonStageHom {N : ℕ} (G : MultiStageGraph N) (u v : StageVertex G) :
    Subsingleton (StageHom G u v) :=
  ⟨fun a b ↦ by cases a <;> cases b <;> rfl⟩

/-- Decidable equality on `StageHom G u v`. -/
instance instDecidableEqStageHom {N : ℕ} (G : MultiStageGraph N) (u v : StageVertex G) :
    DecidableEq (StageHom G u v) :=
  fun a b ↦ isTrue (Subsingleton.elim a b)

/-- Finite type instance for `StageHom G u v`. -/
instance instFintypeStageHom {N : ℕ} (G : MultiStageGraph N) :
    ∀ u v : StageVertex G, Fintype (StageHom G u v)
  | .start, .stage j k =>
    if hj : j.1 = 0 then
      ⟨{.startToStage hj k}, fun e ↦ by cases e; simp⟩
    else
      ⟨∅, fun e ↦ by cases e with | startToStage h _ => exact absurd h hj⟩
  | .stage j i, .stage j' k =>
    if h : ∃ (hj : j.1 + 1 < N) (hj' : j' = ⟨j.1 + 1, hj⟩),
        G.link j hj i (hj' ▸ k) = true then
      ⟨{.stageToStage h.1 h.2.1 i k h.2.2}, fun e ↦ by cases e; simp⟩
    else
      ⟨∅, fun e ↦ by
        cases e with
        | stageToStage hj hj' _ _ hlink => exact absurd ⟨hj, hj', hlink⟩ h⟩
  | .stage j i, .terminal =>
    if hj : j.1 + 1 = N then
      ⟨{.stageToTerminal hj i}, fun e ↦ by cases e; simp⟩
    else
      ⟨∅, fun e ↦ by cases e with | stageToTerminal h _ => exact absurd h hj⟩
  | .start, .terminal =>
    if hN : N = 0 then
      ⟨{.startToTerminal hN}, fun e ↦ by cases e; simp⟩
    else
      ⟨∅, fun e ↦ by cases e with | startToTerminal h => exact absurd h hN⟩
  | .start, .start => ⟨∅, fun e ↦ by cases e⟩
  | .stage _ _, .start => ⟨∅, fun e ↦ by cases e⟩
  | .terminal, .start => ⟨∅, fun e ↦ by cases e⟩
  | .terminal, .stage _ _ => ⟨∅, fun e ↦ by cases e⟩
  | .terminal, .terminal => ⟨∅, fun e ↦ by cases e⟩

/-- Topological layer index of a vertex in `StageVertex G`: `0` at `start`, `j.1 + 1` at
`stage j k`, and `N + 1` at `terminal`. -/
@[expose]
def stageLayer {N : ℕ} (G : MultiStageGraph N) : StageVertex G → ℕ
  | .start => 0
  | .stage j _ => j.1 + 1
  | .terminal => N + 1

/-- Definitional unfolding lemma for `stageLayer`. -/
theorem stageLayer_def {N : ℕ} (G : MultiStageGraph N) (v : StageVertex G) :
    stageLayer G v = match v with
      | .start => 0
      | .stage j _ => j.1 + 1
      | .terminal => N + 1 := rfl

/-- The layer of `StageVertex.start` is `0`. -/
@[simp, grind =]
theorem stageLayer_start {N : ℕ} (G : MultiStageGraph N) :
    stageLayer G .start = 0 := rfl

/-- The layer of `StageVertex.stage j k` is `j.1 + 1`. -/
@[simp, grind =]
theorem stageLayer_stage {N : ℕ} (G : MultiStageGraph N) (j : Fin N) (k : Fin (G.choices j)) :
    stageLayer G (.stage j k) = j.1 + 1 := rfl

/-- The layer of `StageVertex.terminal` is `N + 1`. -/
@[simp, grind =]
theorem stageLayer_terminal {N : ℕ} (G : MultiStageGraph N) :
    stageLayer G .terminal = N + 1 := rfl

private theorem stageLayer_succ_of_hom {N : ℕ} (G : MultiStageGraph N)
    {u v : StageVertex G} (e : StageHom G u v) :
    stageLayer G v = stageLayer G u + 1 := by
  cases e with
  | startToStage hj _ => simp [hj]
  | stageToStage _ hj' _ _ _ => subst hj'; simp
  | stageToTerminal hj _ => simp [hj]
  | startToTerminal hN => simp [hN]

private theorem stageLayer_eq_add_length {N : ℕ} (G : MultiStageGraph N)
    {u v : StageVertex G} (p : TauCeti.ArrowWalk (StageHom G) u v) :
    stageLayer G v = stageLayer G u + p.length := by
  induction p with
  | nil => simp
  | @cons w z q e ih =>
    change TauCeti.ArrowWalk (StageHom G) u w at q
    change StageHom G w z at e
    have hlen : TauCeti.ArrowWalk.length (q.cons e) = q.length + 1 := by simp
    rw [hlen, stageLayer_succ_of_hom G e, ih, Nat.add_assoc]

private theorem length_vertices_eq {V : Type*} (Hom : V → V → Type*) {u v : V}
    (p : TauCeti.ArrowWalk Hom u v) : p.vertices.length = p.length + 1 := by
  induction p with
  | nil => simp
  | @cons w z q e ih =>
    change TauCeti.ArrowWalk Hom u w at q
    change Hom w z at e
    rw [TauCeti.ArrowWalk.vertices_cons, List.length_concat, ih]
    simp

private theorem stageLayer_vertices_getElem {N : ℕ} (G : MultiStageGraph N)
    {v : StageVertex G} (p : TauCeti.ArrowWalk (StageHom G) .start v)
    (k : ℕ) (hk : k < p.vertices.length) :
    stageLayer G (p.vertices[k]) = k := by
  induction p generalizing k with
  | nil =>
    simp only [TauCeti.ArrowWalk.vertices_nil, List.length_singleton] at hk
    obtain rfl : k = 0 := Nat.lt_one_iff.mp hk
    simp
  | @cons w z q e ih =>
    change TauCeti.ArrowWalk (StageHom G) .start w at q
    change StageHom G w z at e
    have hqlen : q.vertices.length = q.length + 1 := length_vertices_eq (StageHom G) q
    have hqlayer : stageLayer G w = q.length := by
      simpa using stageLayer_eq_add_length G q
    have hzlayer : stageLayer G z = q.length + 1 := by
      rw [stageLayer_succ_of_hom G e, hqlayer]
    simp only [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append] at hk ⊢
    have hk'' : k < q.vertices.length + 1 := by
      simpa only [List.length_append, List.length_singleton] using hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk'' with hk' | hk'
    · rw [List.getElem_append_left hk']
      exact ih k hk'
    · subst hk'
      simp [hqlen, hzlayer]

/-- Canonical `Optimization.Bilevel.LayeredDAG` realization of a multi-stage decision graph
`G`. -/
@[expose]
def MultiStageGraph.toLayeredDAG {N : ℕ} (G : MultiStageGraph N) :
    Optimization.Bilevel.LayeredDAG (StageHom G) where
  root := .start
  sink := .terminal
  layer := stageLayer G
  layer_lt {u v} e := by
    rw [stageLayer_succ_of_hom G e]
    exact Nat.lt_succ_self _
  root_lt_sink := by simp

/-- Definitional unfolding of `MultiStageGraph.toLayeredDAG`. -/
theorem MultiStageGraph.toLayeredDAG_def {N : ℕ} (G : MultiStageGraph N) :
    G.toLayeredDAG = ⟨.start, .terminal, stageLayer G,
      fun {u v} e ↦ by rw [stageLayer_succ_of_hom G e]; exact Nat.lt_succ_self _,
      by simp⟩ := rfl

/-- The root of `G.toLayeredDAG` is `StageVertex.start`. -/
@[simp, grind =]
theorem MultiStageGraph.toLayeredDAG_root {N : ℕ} (G : MultiStageGraph N) :
    G.toLayeredDAG.root = .start := rfl

/-- The sink of `G.toLayeredDAG` is `StageVertex.terminal`. -/
@[simp, grind =]
theorem MultiStageGraph.toLayeredDAG_sink {N : ℕ} (G : MultiStageGraph N) :
    G.toLayeredDAG.sink = .terminal := rfl

/-- The layer function of `G.toLayeredDAG` is `stageLayer G`. -/
@[simp, grind =]
theorem MultiStageGraph.toLayeredDAG_layer {N : ℕ} (G : MultiStageGraph N) :
    G.toLayeredDAG.layer = stageLayer G := rfl

/-- Every arrow assignment on `StageHom G` is acyclic via `G.toLayeredDAG`. -/
theorem MultiStageGraph.isAcyclic_assignment {N : ℕ} (G : MultiStageGraph N)
    {K : Type*} [Zero K] [LT K] (w : TauCeti.Assignment (StageHom G) K) :
    w.IsAcyclic :=
  G.toLayeredDAG.isAcyclic_assignment w

/-- Every directed walk in `StageHom G` is a simple path via `G.toLayeredDAG`. -/
theorem MultiStageGraph.isPath_of_arrowWalk {N : ℕ} (G : MultiStageGraph N)
    {u v : StageVertex G} (p : TauCeti.ArrowWalk (StageHom G) u v) :
    p.IsPath :=
  G.toLayeredDAG.isPath_of_arrowWalk p

/-- Initial segment of the directed walk induced by a feasible path `y` up to stage `n`. -/
@[expose]
def MultiStageGraph.walkPrefix {N : ℕ} (G : MultiStageGraph N)
    (y : (j : Fin N) → Fin (G.choices j)) (hy : G.IsFeasiblePath y) :
    ∀ (n : ℕ) (hn : n < N),
      TauCeti.ArrowWalk (StageHom G) .start (.stage ⟨n, hn⟩ (y ⟨n, hn⟩))
  | 0, hn =>
    (TauCeti.ArrowWalk.nil StageVertex.start).cons (StageHom.startToStage rfl (y ⟨0, hn⟩))
  | n + 1, hn =>
    (G.walkPrefix y hy n (Nat.lt_of_succ_lt hn)).cons
      (StageHom.stageToStage (j := ⟨n, Nat.lt_of_succ_lt hn⟩) (j' := ⟨n + 1, hn⟩)
        hn rfl (y ⟨n, Nat.lt_of_succ_lt hn⟩) (y ⟨n + 1, hn⟩)
        (hy ⟨n, Nat.lt_of_succ_lt hn⟩ hn))

/-- Base step unfolding of `MultiStageGraph.walkPrefix` at stage `0`. -/
theorem MultiStageGraph.walkPrefix_zero {N : ℕ} (G : MultiStageGraph N)
    (y : (j : Fin N) → Fin (G.choices j)) (hy : G.IsFeasiblePath y) (hn : 0 < N) :
    G.walkPrefix y hy 0 hn =
      (TauCeti.ArrowWalk.nil StageVertex.start).cons (StageHom.startToStage rfl (y ⟨0, hn⟩)) :=
  rfl

/-- Inductive step unfolding of `MultiStageGraph.walkPrefix` at stage `n + 1`. -/
theorem MultiStageGraph.walkPrefix_succ {N : ℕ} (G : MultiStageGraph N)
    (y : (j : Fin N) → Fin (G.choices j)) (hy : G.IsFeasiblePath y)
    (n : ℕ) (hn : n + 1 < N) :
    G.walkPrefix y hy (n + 1) hn =
      (G.walkPrefix y hy n (Nat.lt_of_succ_lt hn)).cons
        (StageHom.stageToStage (j := ⟨n, Nat.lt_of_succ_lt hn⟩) (j' := ⟨n + 1, hn⟩)
          hn rfl (y ⟨n, Nat.lt_of_succ_lt hn⟩) (y ⟨n + 1, hn⟩)
          (hy ⟨n, Nat.lt_of_succ_lt hn⟩ hn)) :=
  rfl

private theorem walkPrefix_vertices_length {N : ℕ} (G : MultiStageGraph N)
    (y : (j : Fin N) → Fin (G.choices j)) (hy : G.IsFeasiblePath y)
    (n : ℕ) (hn : n < N) :
    (G.walkPrefix y hy n hn).vertices.length = n + 2 := by
  have hlen : (G.walkPrefix y hy n hn).length = n + 1 := by
    induction n with
    | zero => simp [MultiStageGraph.walkPrefix]
    | succ n ih =>
      have hsucc : G.walkPrefix y hy (n + 1) hn =
          (G.walkPrefix y hy n (Nat.lt_of_succ_lt hn)).cons _ := rfl
      rw [hsucc]
      simp [ih (Nat.lt_of_succ_lt hn)]
  rw [length_vertices_eq (StageHom G), hlen]

private theorem walkPrefix_vertices_stage {N : ℕ} (G : MultiStageGraph N)
    (y : (j : Fin N) → Fin (G.choices j)) (hy : G.IsFeasiblePath y)
    (n : ℕ) (hn : n < N) (j : Fin N) (hj : j.1 ≤ n) :
    (G.walkPrefix y hy n hn).vertices[j.1 + 1]'(by
      rw [walkPrefix_vertices_length]; omega) = .stage j (y j) := by
  induction n with
  | zero =>
    obtain rfl : j = ⟨0, hn⟩ := Fin.ext (Nat.eq_zero_of_le_zero hj)
    simp [MultiStageGraph.walkPrefix]
  | succ n ih =>
    have hsucc : G.walkPrefix y hy (n + 1) hn =
        (G.walkPrefix y hy n (Nat.lt_of_succ_lt hn)).cons _ := rfl
    rcases Nat.lt_or_eq_of_le hj with hjlt | hjeq
    · have hle : j.1 ≤ n := Nat.lt_succ_iff.mp hjlt
      simp only [hsucc, TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append]
      rw [List.getElem_append_left (by rw [walkPrefix_vertices_length]; omega)]
      exact ih (Nat.lt_of_succ_lt hn) hle
    · obtain rfl : j = ⟨n + 1, hn⟩ := Fin.ext hjeq
      simp only [hsucc, TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append]
      rw [List.getElem_append_right (by rw [walkPrefix_vertices_length])]
      simp

/-- Construct the `start`–`terminal` directed walk in `StageHom G` associated with a feasible
stage-choice path `y` when `0 < N`. -/
@[expose]
def MultiStageGraph.walkOfFeasiblePath {N : ℕ} (G : MultiStageGraph N) (hN : 0 < N)
    (y : {y : (j : Fin N) → Fin (G.choices j) // G.IsFeasiblePath y}) :
    TauCeti.ArrowWalk (StageHom G) .start .terminal :=
  (G.walkPrefix y.1 y.2 (N - 1) (Nat.sub_lt hN Nat.one_pos)).cons
    (.stageToTerminal (Nat.sub_add_cancel hN) (y.1 ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩))

/-- Definitional unfolding of `MultiStageGraph.walkOfFeasiblePath`. -/
theorem MultiStageGraph.walkOfFeasiblePath_def {N : ℕ} (G : MultiStageGraph N) (hN : 0 < N)
    (y : {y : (j : Fin N) → Fin (G.choices j) // G.IsFeasiblePath y}) :
    G.walkOfFeasiblePath hN y =
      (G.walkPrefix y.1 y.2 (N - 1) (Nat.sub_lt hN Nat.one_pos)).cons
        (.stageToTerminal (Nat.sub_add_cancel hN) (y.1 ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩)) :=
  rfl

private theorem walkOfFeasiblePath_vertices_stage {N : ℕ} (G : MultiStageGraph N) (hN : 0 < N)
    (y : {y : (j : Fin N) → Fin (G.choices j) // G.IsFeasiblePath y}) (j : Fin N) :
    (G.walkOfFeasiblePath hN y).vertices[j.1 + 1]'(by
      rw [MultiStageGraph.walkOfFeasiblePath_def, TauCeti.ArrowWalk.vertices_cons,
        List.length_concat, walkPrefix_vertices_length]
      omega) = .stage j (y.1 j) := by
  simp only [MultiStageGraph.walkOfFeasiblePath_def, TauCeti.ArrowWalk.vertices_cons,
    List.concat_eq_append]
  rw [List.getElem_append_left (by rw [walkPrefix_vertices_length]; omega)]
  exact walkPrefix_vertices_stage G y.1 y.2 (N - 1) (Nat.sub_lt hN Nat.one_pos) j (by omega)

/-- Recover the stage-`j` choice index from a vertex lying at layer `j.1 + 1`. -/
@[expose]
def stageVertexChoice {N : ℕ} (G : MultiStageGraph N) (j : Fin N) :
    (v : StageVertex G) → stageLayer G v = j.1 + 1 → Fin (G.choices j)
  | .start, h => False.elim (by simp at h)
  | .terminal, h => False.elim (by simp at h; omega)
  | .stage j' k, h => (Fin.ext (by simpa using h) : j' = j) ▸ k

/-- Definitional unfolding of `stageVertexChoice` at a stage vertex. -/
@[simp, grind =]
theorem stageVertexChoice_stage {N : ℕ} (G : MultiStageGraph N) (j : Fin N)
    (k : Fin (G.choices j)) (hv : stageLayer G (.stage j k) = j.1 + 1) :
    stageVertexChoice G j (.stage j k) hv = k := rfl

private theorem stage_stageVertexChoice_eq {N : ℕ} (G : MultiStageGraph N) (j : Fin N)
    (v : StageVertex G) (hv : stageLayer G v = j.1 + 1) :
    StageVertex.stage j (stageVertexChoice G j v hv) = v := by
  cases v with
  | start => simp at hv
  | terminal => simp at hv; omega
  | stage j' k =>
    obtain rfl : j' = j := Fin.ext (by simpa using hv)
    rfl

/-- Every `start`–`terminal` walk in `StageHom G` visits `N + 2` vertices. -/
theorem walkStartTerminal_vertices_length {N : ℕ} (G : MultiStageGraph N)
    (p : TauCeti.ArrowWalk (StageHom G) .start .terminal) :
    p.vertices.length = N + 2 := by
  have hlen : p.length = N + 1 := by
    have h := stageLayer_eq_add_length G p
    simp at h
    exact h.symm
  rw [length_vertices_eq (StageHom G), hlen]

/-- The `(j.1 + 1)`-th vertex along a `start`–`terminal` walk in `StageHom G` lies in layer
`j.1 + 1`. -/
theorem walkStartTerminal_vertices_stage {N : ℕ} (G : MultiStageGraph N)
    (p : TauCeti.ArrowWalk (StageHom G) .start .terminal) (j : Fin N) :
    stageLayer G (p.vertices[j.1 + 1]'(by
      rw [walkStartTerminal_vertices_length]; omega)) = j.1 + 1 :=
  stageLayer_vertices_getElem G p (j.1 + 1)
    (by rw [walkStartTerminal_vertices_length]; omega)

/-- Any `start`–`terminal` directed walk in `StageHom G` decodes to a feasible path in `G`. -/
theorem MultiStageGraph.isFeasiblePath_of_arrowWalk {N : ℕ} (G : MultiStageGraph N)
    (p : TauCeti.ArrowWalk (StageHom G) .start .terminal) :
    G.IsFeasiblePath (fun j : Fin N ↦
      stageVertexChoice G j
        (p.vertices[j.1 + 1]'(by rw [walkStartTerminal_vertices_length]; omega))
        (walkStartTerminal_vertices_stage G p j)) := by
  intro j hj
  have hchain := TauCeti.ArrowWalk.isChain_vertices p
  rw [List.isChain_iff_getElem] at hchain
  have hbound : j.1 + 1 + 1 < p.vertices.length := by
    rw [walkStartTerminal_vertices_length]; omega
  obtain ⟨e⟩ := hchain (j.1 + 1) hbound
  have hu : p.vertices[j.1 + 1]'(by rw [walkStartTerminal_vertices_length]; omega) =
      .stage j (stageVertexChoice G j _ (walkStartTerminal_vertices_stage G p j)) :=
    (stage_stageVertexChoice_eq G j _ _).symm
  have hv : p.vertices[j.1 + 1 + 1]'hbound =
      .stage ⟨j.1 + 1, hj⟩
        (stageVertexChoice G ⟨j.1 + 1, hj⟩ _
          (walkStartTerminal_vertices_stage G p ⟨j.1 + 1, hj⟩)) :=
    (stage_stageVertexChoice_eq G ⟨j.1 + 1, hj⟩ _ _).symm
  have e' : StageHom G
      (.stage j (stageVertexChoice G j _ (walkStartTerminal_vertices_stage G p j)))
      (.stage ⟨j.1 + 1, hj⟩ (stageVertexChoice G ⟨j.1 + 1, hj⟩ _
        (walkStartTerminal_vertices_stage G p ⟨j.1 + 1, hj⟩))) := by
    rw [← hu, ← hv]
    exact e
  cases e' with
  | stageToStage hstep hj' i k hlink =>
    obtain rfl : hj' = rfl := rfl
    exact hlink

/-- Extract the feasible stage-choice tuple encoded by a `start`–`terminal` walk in `StageHom G`. -/
@[expose]
def MultiStageGraph.feasiblePathOfWalk {N : ℕ} (G : MultiStageGraph N)
    (p : TauCeti.ArrowWalk (StageHom G) .start .terminal) :
    {y : (j : Fin N) → Fin (G.choices j) // G.IsFeasiblePath y} :=
  ⟨fun j ↦ stageVertexChoice G j
      (p.vertices[j.1 + 1]'(by rw [walkStartTerminal_vertices_length]; omega))
      (walkStartTerminal_vertices_stage G p j),
    G.isFeasiblePath_of_arrowWalk p⟩

/-- Definitional unfolding of `MultiStageGraph.feasiblePathOfWalk`. -/
theorem MultiStageGraph.feasiblePathOfWalk_def {N : ℕ} (G : MultiStageGraph N)
    (p : TauCeti.ArrowWalk (StageHom G) .start .terminal) :
    (G.feasiblePathOfWalk p).1 = fun j ↦ stageVertexChoice G j
      (p.vertices[j.1 + 1]'(by rw [walkStartTerminal_vertices_length]; omega))
      (walkStartTerminal_vertices_stage G p j) := rfl

private theorem walk_start_terminal_vertices_zero {N : ℕ} (G : MultiStageGraph N)
    (p : TauCeti.ArrowWalk (StageHom G) .start .terminal) :
    p.vertices[0]'(by rw [walkStartTerminal_vertices_length]; omega) = .start := by
  simp [TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows]

private theorem walk_start_terminal_vertices_last {N : ℕ} (G : MultiStageGraph N)
    (p : TauCeti.ArrowWalk (StageHom G) .start .terminal) :
    p.vertices[N + 1]'(by rw [walkStartTerminal_vertices_length]; omega) = .terminal := by
  have hrev := TauCeti.ArrowWalk.reverse_vertices p
  have h0 : p.vertices.reverse[0]'(by
      rw [List.length_reverse, walkStartTerminal_vertices_length]; omega) = .terminal := by
    simp [hrev]
  rw [List.getElem_reverse] at h0
  have hidx : p.vertices.length - 1 - 0 = N + 1 := by
    rw [walkStartTerminal_vertices_length]; omega
  simp only [hidx] at h0
  exact h0

/-- When `0 < N`, feasible stage-choice paths in `G` are in explicit bijection with `start`–
`terminal` directed walks in the layered DAG `G.toLayeredDAG`. -/
@[expose]
def MultiStageGraph.feasiblePathEquivArrowWalk {N : ℕ} (G : MultiStageGraph N) (hN : 0 < N) :
    {y : (j : Fin N) → Fin (G.choices j) // G.IsFeasiblePath y} ≃
      TauCeti.ArrowWalk (StageHom G) .start .terminal where
  toFun := G.walkOfFeasiblePath hN
  invFun := G.feasiblePathOfWalk
  left_inv y := by
    ext j
    simp only [MultiStageGraph.feasiblePathOfWalk_def]
    have hget := walkOfFeasiblePath_vertices_stage G hN y j
    have hv : stageLayer G
        ((G.walkOfFeasiblePath hN y).vertices[j.1 + 1]'(by
          rw [walkStartTerminal_vertices_length]; omega)) = j.1 + 1 :=
      walkStartTerminal_vertices_stage G (G.walkOfFeasiblePath hN y) j
    have hinj : ∀ (v : StageVertex G) (h : stageLayer G v = j.1 + 1),
        v = .stage j (y.1 j) → (stageVertexChoice G j v h).1 = (y.1 j).1 := by
      rintro _ h rfl; rfl
    exact hinj _ hv hget
  right_inv p := by
    apply TauCeti.ArrowWalk.vertices_injective
    refine List.ext_getElem
      (by rw [walkStartTerminal_vertices_length, walkStartTerminal_vertices_length])
      fun k hk₁ hk₂ ↦ ?_
    have hk : k < N + 2 := by
      rwa [walkStartTerminal_vertices_length] at hk₂
    rcases k with _ | k
    · exact (walk_start_terminal_vertices_zero G _).trans
        (walk_start_terminal_vertices_zero G p).symm
    · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | heq
      · have hj : k < N := Nat.lt_succ_iff.mp hlt
        have h1 := walkOfFeasiblePath_vertices_stage G hN (G.feasiblePathOfWalk p) ⟨k, hj⟩
        have h2 := stage_stageVertexChoice_eq G ⟨k, hj⟩
          (p.vertices[k + 1]'hk₂)
          (walkStartTerminal_vertices_stage G p ⟨k, hj⟩)
        exact h1.trans h2
      · obtain rfl : k = N := Nat.succ_injective heq
        exact (walk_start_terminal_vertices_last G _).trans
          (walk_start_terminal_vertices_last G p).symm

/-- Forward evaluation of `feasiblePathEquivArrowWalk`. -/
@[simp, grind =]
theorem MultiStageGraph.feasiblePathEquivArrowWalk_apply {N : ℕ} (G : MultiStageGraph N)
    (hN : 0 < N) (y : {y : (j : Fin N) → Fin (G.choices j) // G.IsFeasiblePath y}) :
    G.feasiblePathEquivArrowWalk hN y = G.walkOfFeasiblePath hN y := rfl

/-- Inverse evaluation of `feasiblePathEquivArrowWalk`. -/
@[simp, grind =]
theorem MultiStageGraph.feasiblePathEquivArrowWalk_symm_apply {N : ℕ} (G : MultiStageGraph N)
    (hN : 0 < N) (p : TauCeti.ArrowWalk (StageHom G) .start .terminal) :
    (G.feasiblePathEquivArrowWalk hN).symm p = G.feasiblePathOfWalk p := rfl

end LayeredDAGRealization

/-! ### Binary bit-width encoding, block slicing, and `Optimization.Qubo` bridge -/

section BinaryEncoding

/-- Minimum number of bits `⌈log₂ m⌉` required to index `m` component choices (`0, ..., m - 1`). -/
@[expose]
def minBitWidth (m : ℕ) : ℕ := Nat.clog 2 m

/-- Definitional unfolding of `minBitWidth`. -/
theorem minBitWidth_def (m : ℕ) : minBitWidth m = Nat.clog 2 m := rfl

/-- `2 ^ minBitWidth m` is always at least `m`. -/
theorem le_two_pow_minBitWidth (m : ℕ) : m ≤ 2 ^ minBitWidth m :=
  Nat.le_pow_clog (by decide) m

/-- `minBitWidth m ≤ k` if and only if `m ≤ 2 ^ k`. -/
theorem minBitWidth_le_iff {m k : ℕ} : minBitWidth m ≤ k ↔ m ≤ 2 ^ k :=
  Nat.clog_le_iff_le_pow (by decide)

/-- Total discrete binary string length `bLeng bitWidth = ∑ j, bitWidth j` across all stages. -/
@[expose]
def bLeng {N : ℕ} (bitWidth : Fin N → ℕ) : ℕ := ∑ j : Fin N, bitWidth j

/-- Definitional unfolding of `bLeng`. -/
theorem bLeng_def {N : ℕ} (bitWidth : Fin N → ℕ) :
    bLeng bitWidth = ∑ j : Fin N, bitWidth j := rfl

/-- Over `0` stages, `bLeng` is `0`. -/
@[simp, grind =]
theorem bLeng_zero (bitWidth : Fin 0 → ℕ) : bLeng bitWidth = 0 := by
  simp [bLeng_def]

/-- Total solver binary string length `sLeng = bLeng + cLeng`, combining discrete stage bits
and appended continuous-variable bits. -/
@[expose]
def sLeng {N : ℕ} (bitWidth : Fin N → ℕ) (cLeng : ℕ) : ℕ := bLeng bitWidth + cLeng

/-- Definitional unfolding of `sLeng`. -/
theorem sLeng_def {N : ℕ} (bitWidth : Fin N → ℕ) (cLeng : ℕ) :
    sLeng bitWidth cLeng = bLeng bitWidth + cLeng := rfl

/-- When no continuous bits are appended (`cLeng = 0`), `sLeng` reduces to `bLeng`. -/
@[simp, grind =]
theorem sLeng_zero {N : ℕ} (bitWidth : Fin N → ℕ) :
    sLeng bitWidth 0 = bLeng bitWidth := Nat.add_zero _

/-- Decode a `b`-bit Boolean vector `v : Fin b → Bool` into `ℕ` in little-endian binary order. -/
@[expose]
def decodeBits {b : ℕ} (v : Fin b → Bool) : ℕ :=
  ∑ k : Fin b, if v k then 2 ^ k.1 else 0

/-- Definitional unfolding of `decodeBits`. -/
theorem decodeBits_def {b : ℕ} (v : Fin b → Bool) :
    decodeBits v = ∑ k : Fin b, if v k then 2 ^ k.1 else 0 := rfl

/-- Every `0`-bit vector decodes to `0`. -/
@[simp, grind =]
theorem decodeBits_zero (v : Fin 0 → Bool) : decodeBits v = 0 := by
  simp [decodeBits_def]

/-- Canonical `b`-bit Boolean vector encoding the low `b` bits of `x : ℕ`. -/
@[expose]
def encodeBits (b x : ℕ) : Fin b → Bool := fun k ↦ x.testBit k.1

/-- Definitional unfolding of `encodeBits`. -/
theorem encodeBits_def (b x : ℕ) : encodeBits b x = fun k ↦ x.testBit k.1 := rfl

/-- Pointwise evaluation of `encodeBits`. -/
@[simp, grind =]
theorem encodeBits_apply (b x : ℕ) (k : Fin b) : encodeBits b x k = x.testBit k.1 := rfl

private theorem decodeBits_succ {b : ℕ} (v : Fin (b + 1) → Bool) :
    decodeBits v = (if v 0 then 1 else 0) + 2 * decodeBits (fun k : Fin b ↦ v k.succ) := by
  rw [decodeBits_def, Fin.sum_univ_succ, decodeBits_def, Finset.mul_sum]
  simp only [Fin.val_zero, pow_zero, Fin.val_succ, pow_succ']
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  cases v k.succ <;> simp

/-- Any `b`-bit Boolean vector decodes to a natural number strictly less than `2 ^ b`. -/
theorem decodeBits_lt {b : ℕ} (v : Fin b → Bool) : decodeBits v < 2 ^ b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [decodeBits_succ, pow_succ']
    have hhead : (if v 0 then 1 else 0) ≤ 1 := by cases v 0 <;> simp
    have htail := ih (fun k : Fin b ↦ v k.succ)
    omega

/-- Any `x < 2 ^ b` is recovered by decoding `encodeBits b x`. -/
theorem decodeBits_encodeBits {b x : ℕ} (hx : x < 2 ^ b) : decodeBits (encodeBits b x) = x := by
  induction b generalizing x with
  | zero =>
    simp only [pow_zero] at hx
    obtain rfl : x = 0 := Nat.lt_one_iff.mp hx
    simp
  | succ b ih =>
    rw [decodeBits_succ]
    have h0 : (if encodeBits (b + 1) x 0 then 1 else 0) = x % 2 := by
      rw [encodeBits_apply, Fin.val_zero, Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one x with hx2 | hx2 <;> simp [hx2]
    have htail : (fun k : Fin b ↦ encodeBits (b + 1) x k.succ) = encodeBits b (x / 2) := by
      ext k
      simp [encodeBits_apply, Nat.testBit_succ]
    rw [htail, ih (by rw [pow_succ'] at hx; omega), h0]
    omega

/-- Re-encoding `decodeBits v` into `b` bits recovers `v`. -/
theorem encodeBits_decodeBits (b : ℕ) (v : Fin b → Bool) : encodeBits b (decodeBits v) = v := by
  induction b with
  | zero =>
    ext k
    exact k.elim0
  | succ b ih =>
    ext k
    rw [encodeBits_apply, decodeBits_succ]
    refine Fin.cases ?_ (fun i ↦ ?_) k
    · simp only [Fin.val_zero, Nat.testBit_zero]
      cases h0 : v 0 <;> simp [Nat.add_mul_mod_self_left]
    · simp only [Fin.val_succ, Nat.testBit_succ]
      have hdiv : ((if v 0 then 1 else 0) + 2 * decodeBits (fun j : Fin b ↦ v j.succ)) / 2 =
          decodeBits (fun j : Fin b ↦ v j.succ) := by
        cases h0 : v 0 <;> simp
        omega
      rw [hdiv]
      simpa [encodeBits_apply] using congrFun (ih (fun j : Fin b ↦ v j.succ)) i

/-- Explicit bijection between `b`-bit Boolean vectors and `Fin (2 ^ b)`. -/
@[expose]
def bitsEquivFinPowTwo (b : ℕ) : (Fin b → Bool) ≃ Fin (2 ^ b) where
  toFun v := ⟨decodeBits v, decodeBits_lt v⟩
  invFun y := encodeBits b y.1
  left_inv := encodeBits_decodeBits b
  right_inv y := Fin.ext (decodeBits_encodeBits y.2)

/-- Forward evaluation of `bitsEquivFinPowTwo`. -/
@[simp, grind =]
theorem bitsEquivFinPowTwo_apply (b : ℕ) (v : Fin b → Bool) :
    (bitsEquivFinPowTwo b v).1 = decodeBits v := rfl

/-- Inverse evaluation of `bitsEquivFinPowTwo`. -/
@[simp, grind =]
theorem bitsEquivFinPowTwo_symm_apply (b : ℕ) (y : Fin (2 ^ b)) :
    (bitsEquivFinPowTwo b).symm y = encodeBits b y.1 := rfl

/-- Bridge to `Optimization.Qubo.binaryAncillaVal`: casting `decodeBits v` to `ℝ` equals the
binary ancilla value of its `0`/`1` real indicator vector. -/
theorem decodeBits_eq_binaryAncillaVal {b : ℕ} (v : Fin b → Bool) :
    (decodeBits v : ℝ) = Optimization.Qubo.binaryAncillaVal (fun k ↦ if v k then 1 else 0) := by
  rw [decodeBits_def, Optimization.Qubo.binaryAncillaVal_def]
  push_cast
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  cases v k <;> simp

/-- Bridge to `Optimization.Qubo.binaryAncillaOfNat`: converting `encodeBits b x` to a `0`/`1`
real vector yields `Optimization.Qubo.binaryAncillaOfNat b x`. -/
theorem encodeBits_eq_binaryAncillaOfNat (b x : ℕ) :
    (fun k : Fin b ↦ if encodeBits b x k then (1 : ℝ) else 0) =
      Optimization.Qubo.binaryAncillaOfNat b x := by
  funext k
  rw [encodeBits_apply, Optimization.Qubo.binaryAncillaOfNat_apply]

/-- Starting bit offset `k_st` of stage `j` in the concatenated discrete bit string. -/
@[expose]
def stageOffset {N : ℕ} (bitWidth : Fin N → ℕ) (j : Fin N) : ℕ :=
  ∑ i : Fin N, if i < j then bitWidth i else 0

/-- Definitional unfolding of `stageOffset`. -/
theorem stageOffset_def {N : ℕ} (bitWidth : Fin N → ℕ) (j : Fin N) :
    stageOffset bitWidth j = ∑ i : Fin N, if i < j then bitWidth i else 0 := rfl

/-- The bit offset of stage `0` (when `0 < N`) is `0`. -/
@[simp, grind =]
theorem stageOffset_zero {N : ℕ} (bitWidth : Fin N → ℕ) (hN : 0 < N) :
    stageOffset bitWidth ⟨0, hN⟩ = 0 := by
  rw [stageOffset_def]
  exact Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun h ↦
    False.elim (Nat.not_lt_zero i.1 h)

private theorem stageOffset_add_eq_sum_le {N : ℕ} (bitWidth : Fin N → ℕ) (j : Fin N) :
    stageOffset bitWidth j + bitWidth j = ∑ i : Fin N, if i ≤ j then bitWidth i else 0 := by
  rw [stageOffset_def]
  have hsingle : bitWidth j = ∑ i : Fin N, if i = j then bitWidth i else 0 := by
    simp
  rw [hsingle, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · simp [hlt, hlt.le, hlt.ne]
  · simp
  · simp [hgt.not_gt, hgt.not_ge, hgt.ne']

private theorem stageOffset_add_le_bLeng {N : ℕ} (bitWidth : Fin N → ℕ) (j : Fin N) :
    stageOffset bitWidth j + bitWidth j ≤ bLeng bitWidth := by
  rw [stageOffset_add_eq_sum_le, bLeng_def]
  exact Finset.sum_le_sum fun i _ ↦ by split_ifs <;> omega

private theorem stageOffset_add_le_stageOffset_of_lt {N : ℕ} (bitWidth : Fin N → ℕ)
    {j₁ j₂ : Fin N} (h : j₁ < j₂) :
    stageOffset bitWidth j₁ + bitWidth j₁ ≤ stageOffset bitWidth j₂ := by
  rw [stageOffset_add_eq_sum_le, stageOffset_def]
  exact Finset.sum_le_sum fun i _ ↦ by
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd (lt_of_le_of_lt h1 h) h2
    · exact Nat.zero_le _
    · exact le_rfl

/-- Every local bit index `k < bitWidth j` in stage `j` maps inside `[0, bLeng bitWidth)`. -/
theorem stageOffset_add_lt {N : ℕ} (bitWidth : Fin N → ℕ) (j : Fin N)
    {k : ℕ} (hk : k < bitWidth j) :
    stageOffset bitWidth j + k < bLeng bitWidth :=
  lt_of_lt_of_le (Nat.add_lt_add_left hk _) (stageOffset_add_le_bLeng bitWidth j)

/-- Every local bit index `k < bitWidth j` in stage `j` maps inside `[0, sLeng bitWidth cLeng)`. -/
theorem stageOffset_add_lt_sLeng {N : ℕ} (bitWidth : Fin N → ℕ) (cLeng : ℕ)
    (j : Fin N) {k : ℕ} (hk : k < bitWidth j) :
    stageOffset bitWidth j + k < sLeng bitWidth cLeng :=
  lt_of_lt_of_le (stageOffset_add_lt bitWidth j hk) (Nat.le_add_right _ _)

/-- Extract the `bitWidth j`-bit substring `[k_st, k_ed]` for stage `j` from a full solver vector
`Z : Fin (sLeng bitWidth cLeng) → Bool`. -/
@[expose]
def extractStageBits {N : ℕ} (bitWidth : Fin N → ℕ) (cLeng : ℕ)
    (Z : Fin (sLeng bitWidth cLeng) → Bool) (j : Fin N) : Fin (bitWidth j) → Bool :=
  fun k ↦ Z ⟨stageOffset bitWidth j + k.1, stageOffset_add_lt_sLeng bitWidth cLeng j k.2⟩

/-- Definitional unfolding of `extractStageBits`. -/
theorem extractStageBits_def {N : ℕ} (bitWidth : Fin N → ℕ) (cLeng : ℕ)
    (Z : Fin (sLeng bitWidth cLeng) → Bool) (j : Fin N) :
    extractStageBits bitWidth cLeng Z j = fun k ↦
      Z ⟨stageOffset bitWidth j + k.1, stageOffset_add_lt_sLeng bitWidth cLeng j k.2⟩ := rfl

/-- Pointwise evaluation of `extractStageBits`. -/
@[simp, grind =]
theorem extractStageBits_apply {N : ℕ} (bitWidth : Fin N → ℕ) (cLeng : ℕ)
    (Z : Fin (sLeng bitWidth cLeng) → Bool) (j : Fin N) (k : Fin (bitWidth j)) :
    extractStageBits bitWidth cLeng Z j k =
      Z ⟨stageOffset bitWidth j + k.1, stageOffset_add_lt_sLeng bitWidth cLeng j k.2⟩ := rfl

/-- Decode the component index selected at stage `j` from a full solver vector `Z`. -/
@[expose]
def decodeStageChoice {N : ℕ} (bitWidth : Fin N → ℕ) (cLeng : ℕ)
    (Z : Fin (sLeng bitWidth cLeng) → Bool) (j : Fin N) : ℕ :=
  decodeBits (extractStageBits bitWidth cLeng Z j)

/-- Definitional unfolding of `decodeStageChoice`. -/
theorem decodeStageChoice_def {N : ℕ} (bitWidth : Fin N → ℕ) (cLeng : ℕ)
    (Z : Fin (sLeng bitWidth cLeng) → Bool) (j : Fin N) :
    decodeStageChoice bitWidth cLeng Z j =
      decodeBits (extractStageBits bitWidth cLeng Z j) := rfl

/-- The decoded choice index at stage `j` is strictly less than `2 ^ bitWidth j`. -/
theorem decodeStageChoice_lt {N : ℕ} (bitWidth : Fin N → ℕ) (cLeng : ℕ)
    (Z : Fin (sLeng bitWidth cLeng) → Bool) (j : Fin N) :
    decodeStageChoice bitWidth cLeng Z j < 2 ^ bitWidth j :=
  decodeBits_lt _

/-- Excess binary capacity (slack) `2 ^ bitWidth j - G.choices j` at stage `j`. -/
@[expose]
def stageSlack {N : ℕ} (G : MultiStageGraph N) (bitWidth : Fin N → ℕ) (j : Fin N) : ℕ :=
  2 ^ bitWidth j - G.choices j

/-- Definitional unfolding of `stageSlack`. -/
theorem stageSlack_def {N : ℕ} (G : MultiStageGraph N) (bitWidth : Fin N → ℕ) (j : Fin N) :
    stageSlack G bitWidth j = 2 ^ bitWidth j - G.choices j := rfl

/-- When `G.choices j ≤ 2 ^ bitWidth j`, the choices and slack partition `2 ^ bitWidth j`. -/
theorem choices_add_stageSlack {N : ℕ} (G : MultiStageGraph N) (bitWidth : Fin N → ℕ)
    (j : Fin N) (hbw : G.choices j ≤ 2 ^ bitWidth j) :
    G.choices j + stageSlack G bitWidth j = 2 ^ bitWidth j := by
  rw [stageSlack_def G bitWidth j]
  exact Nat.add_sub_of_le hbw

/-- Predicate asserting that every stage's decoded choice index from `Z` falls within
`[0, G.choices j)`. -/
@[expose]
def InStageRange {N : ℕ} (G : MultiStageGraph N) (bitWidth : Fin N → ℕ) (cLeng : ℕ)
    (Z : Fin (sLeng bitWidth cLeng) → Bool) : Prop :=
  ∀ j : Fin N, decodeStageChoice bitWidth cLeng Z j < G.choices j

/-- Definitional equality for `InStageRange`. -/
theorem inStageRange_def {N : ℕ} (G : MultiStageGraph N) (bitWidth : Fin N → ℕ) (cLeng : ℕ)
    (Z : Fin (sLeng bitWidth cLeng) → Bool) :
    InStageRange G bitWidth cLeng Z =
      (∀ j : Fin N, decodeStageChoice bitWidth cLeng Z j < G.choices j) := rfl

/-- Characterization of `InStageRange`. -/
@[grind =]
theorem inStageRange_iff {N : ℕ} (G : MultiStageGraph N) (bitWidth : Fin N → ℕ) (cLeng : ℕ)
    (Z : Fin (sLeng bitWidth cLeng) → Bool) :
    InStageRange G bitWidth cLeng Z ↔
      ∀ j : Fin N, decodeStageChoice bitWidth cLeng Z j < G.choices j := by
  rw [inStageRange_def G bitWidth cLeng Z]

/-- Decidability of `InStageRange`. -/
instance instDecidablePredInStageRange {N : ℕ} (G : MultiStageGraph N)
    (bitWidth : Fin N → ℕ) (cLeng : ℕ) :
    DecidablePred (InStageRange G bitWidth cLeng) :=
  fun Z ↦ decidable_of_iff
    (∀ j : Fin N, decodeStageChoice bitWidth cLeng Z j < G.choices j)
    (inStageRange_iff G bitWidth cLeng Z).symm

/-- Encode a tuple of stage choices `y : Fin N → ℕ` into a solver binary string of length
`sLeng bitWidth cLeng`, zero-padding any trailing `cLeng` continuous bits. -/
@[expose]
def encodeStageChoices {N : ℕ} (bitWidth : Fin N → ℕ) (cLeng : ℕ) (y : Fin N → ℕ) :
    Fin (sLeng bitWidth cLeng) → Bool :=
  fun m ↦ decide (∃ j : Fin N,
    stageOffset bitWidth j ≤ m.1 ∧ m.1 < stageOffset bitWidth j + bitWidth j ∧
      (y j).testBit (m.1 - stageOffset bitWidth j))

/-- Definitional unfolding of `encodeStageChoices`. -/
theorem encodeStageChoices_def {N : ℕ} (bitWidth : Fin N → ℕ) (cLeng : ℕ) (y : Fin N → ℕ) :
    encodeStageChoices bitWidth cLeng y = fun m ↦ decide (∃ j : Fin N,
      stageOffset bitWidth j ≤ m.1 ∧ m.1 < stageOffset bitWidth j + bitWidth j ∧
        (y j).testBit (m.1 - stageOffset bitWidth j)) := rfl

/-- Extracting the `j`-th stage block from `encodeStageChoices` recovers `encodeBits (bitWidth j)
(y j)`. -/
@[simp, grind =]
theorem extractStageBits_encodeStageChoices {N : ℕ} (bitWidth : Fin N → ℕ) (cLeng : ℕ)
    (y : Fin N → ℕ) (j : Fin N) :
    extractStageBits bitWidth cLeng (encodeStageChoices bitWidth cLeng y) j =
      encodeBits (bitWidth j) (y j) := by
  ext k
  rw [extractStageBits_apply, encodeStageChoices_def, encodeBits_apply]
  dsimp only
  suffices hiff :
      (∃ j', stageOffset bitWidth j' ≤ stageOffset bitWidth j + k.1 ∧
        stageOffset bitWidth j + k.1 < stageOffset bitWidth j' + bitWidth j' ∧
        (y j').testBit (stageOffset bitWidth j + k.1 - stageOffset bitWidth j') = true) ↔
        (y j).testBit k.1 = true by
    simp [hiff]
  constructor
  · rintro ⟨j', hj'1, hj'2, hbit⟩
    have hj_eq : j' = j := by
      rcases lt_trichotomy j' j with hlt | rfl | hgt
      · have hdisj := stageOffset_add_le_stageOffset_of_lt bitWidth hlt
        omega
      · rfl
      · have hdisj := stageOffset_add_le_stageOffset_of_lt bitWidth hgt
        omega
    subst hj_eq
    simpa [Nat.add_sub_cancel_left] using hbit
  · intro hbit
    refine ⟨j, Nat.le_add_right _ _, Nat.add_lt_add_left k.2 _, ?_⟩
    simpa [Nat.add_sub_cancel_left] using hbit

/-- Decoding stage `j` of `encodeStageChoices bitWidth cLeng y` recovers `y j` whenever
`y j < 2 ^ bitWidth j`. -/
@[simp, grind =]
theorem decodeStageChoice_encodeStageChoices {N : ℕ} (bitWidth : Fin N → ℕ) (cLeng : ℕ)
    (y : Fin N → ℕ) (j : Fin N) (hy : y j < 2 ^ bitWidth j) :
    decodeStageChoice bitWidth cLeng (encodeStageChoices bitWidth cLeng y) j = y j := by
  rw [decodeStageChoice_def, extractStageBits_encodeStageChoices, decodeBits_encodeBits hy]

/-- The cardinality of the concatenated discrete binary space `Fin (bLeng bitWidth) → Bool`
equals the product of stage capacities `∏ j, 2 ^ bitWidth j`. -/
theorem card_binaryBlockSpace {N : ℕ} (bitWidth : Fin N → ℕ) :
    Fintype.card (Fin (bLeng bitWidth) → Bool) = ∏ j : Fin N, 2 ^ bitWidth j := by
  rw [binaryPathSpace_card, bLeng_def, Finset.prod_pow_eq_pow_sum]

/-- Whenever `G.choices j ≤ 2 ^ bitWidth j` at every stage, the total choice count `G.totalChoices`
is bounded above by the binary block-space cardinality. -/
theorem totalChoices_le_binaryBlockSpace {N : ℕ} (G : MultiStageGraph N)
    (bitWidth : Fin N → ℕ) (hbw : ∀ j : Fin N, G.choices j ≤ 2 ^ bitWidth j) :
    G.totalChoices ≤ Fintype.card (Fin (bLeng bitWidth) → Bool) := by
  rw [G.totalChoices_def, card_binaryBlockSpace]
  exact Finset.prod_le_prod fun j _ ↦ hbw j

/-- Surjectivity of stage decoding: whenever `G.choices j ≤ 2 ^ bitWidth j` for all `j`, every
stage-choice tuple `y` is realized by a binary vector `Z` satisfying `InStageRange`. -/
theorem exists_inStageRange_decodeStageChoice_eq {N : ℕ} (G : MultiStageGraph N)
    (bitWidth : Fin N → ℕ) (cLeng : ℕ) (hbw : ∀ j : Fin N, G.choices j ≤ 2 ^ bitWidth j)
    (y : (j : Fin N) → Fin (G.choices j)) :
    ∃ Z : Fin (sLeng bitWidth cLeng) → Bool,
      InStageRange G bitWidth cLeng Z ∧
        ∀ j : Fin N, decodeStageChoice bitWidth cLeng Z j = (y j).1 := by
  refine ⟨encodeStageChoices bitWidth cLeng (fun j ↦ (y j).1), ?_, ?_⟩
  · intro j
    rw [decodeStageChoice_encodeStageChoices bitWidth cLeng (fun i ↦ (y i).1) j
      (lt_of_lt_of_le (y j).2 (hbw j))]
    exact (y j).2
  · intro j
    exact decodeStageChoice_encodeStageChoices bitWidth cLeng (fun i ↦ (y i).1) j
      (lt_of_lt_of_le (y j).2 (hbw j))

end BinaryEncoding

/-! ### Six-stage benchmark witness (Figures 1–2) -/

section SixStageWitness

/-- Stage choice vector `[4, 3, 3, 4, 2, 3]` from the 6-stage benchmark in Figures 1–2. -/
@[expose]
def sixStageChoices : Fin 6 → ℕ := ![4, 3, 3, 4, 2, 3]

/-- Definitional unfolding of `sixStageChoices`. -/
theorem sixStageChoices_def : sixStageChoices = ![4, 3, 3, 4, 2, 3] := rfl

/-- Every stage in `sixStageChoices` has a positive number of choices. -/
theorem sixStageChoices_pos (j : Fin 6) : 0 < sixStageChoices j := by
  fin_cases j <;> decide

/-- Fully connected 6-stage decision graph on `sixStageChoices`. -/
@[expose]
def sixStageFullGraph : MultiStageGraph 6 :=
  MultiStageGraph.full sixStageChoices sixStageChoices_pos

/-- Definitional unfolding of `sixStageFullGraph`. -/
theorem sixStageFullGraph_def :
    sixStageFullGraph = MultiStageGraph.full sixStageChoices sixStageChoices_pos := rfl

/-- Synthetic partially connected 6-stage decision graph matching the `[4, 3, 3, 4, 2, 3]`
dimensions of Figure 2 by deactivating link `[0, 0, 1, 0, 0]` (the source manuscript omits the
full edge table). -/
@[expose]
def sixStagePartialGraph : MultiStageGraph 6 :=
  sixStageFullGraph.setLink ⟨0, by decide⟩ (by decide) ⟨0, by decide⟩ ⟨0, by decide⟩ false

/-- Definitional unfolding of `sixStagePartialGraph`. -/
theorem sixStagePartialGraph_def :
    sixStagePartialGraph =
      sixStageFullGraph.setLink ⟨0, by decide⟩ (by decide) ⟨0, by decide⟩ ⟨0, by decide⟩ false :=
  rfl

/-- The 6-stage benchmark requires `bLeng = 11` binary bits (`2 + 2 + 2 + 2 + 1 + 2`). -/
theorem bLeng_minBitWidth_sixStageChoices :
    bLeng (fun j ↦ minBitWidth (sixStageChoices j)) = 11 := by
  rw [bLeng_def, Fin.sum_univ_six]
  simp only [sixStageChoices_def, minBitWidth_def, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  decide

/-- The 11-bit binary system yields `2 ^ 11 = 2048` binary states. -/
theorem two_pow_eleven_eq : 2 ^ 11 = 2048 := by norm_num

/-- The binary block space for `sixStageChoices` has `2 ^ 11 = 2048` states. -/
theorem card_binaryBlockSpace_sixStageChoices :
    Fintype.card (Fin (bLeng (fun j ↦ minBitWidth (sixStageChoices j))) → Bool) = 2048 := by
  rw [binaryPathSpace_card, bLeng_minBitWidth_sixStageChoices, two_pow_eleven_eq]

/-- The total number of discrete stage-choice combinations for `[4, 3, 3, 4, 2, 3]` is `864`. -/
theorem prod_sixStageChoices_eq : ∏ j : Fin 6, sixStageChoices j = 864 := by
  rw [Fin.prod_univ_six]
  simp [sixStageChoices_def]

private theorem sixStagePartialGraph_link (j : Fin 6) (hj : j.1 + 1 < 6)
    (i : Fin (sixStagePartialGraph.choices j))
    (k : Fin (sixStagePartialGraph.choices ⟨j.1 + 1, hj⟩)) :
    sixStagePartialGraph.link j hj i k =
      if j = ⟨0, by decide⟩ ∧ i.1 = 0 ∧ k.1 = 0 then false else true :=
  rfl

/-- `sixStageFullGraph` is fully connected, has `totalChoices = 864 ≤ 2048`, and its layered DAG
realization satisfies acyclicity, whereas `sixStagePartialGraph` is not fully connected and
separates feasible from infeasible paths. -/
theorem sixStageWitness_properties :
    sixStageFullGraph.IsFullyConnected ∧
      ¬ sixStagePartialGraph.IsFullyConnected ∧
      sixStageFullGraph.totalChoices = 864 ∧
      sixStageFullGraph.totalChoices ≤
        Fintype.card (Fin (bLeng (fun j ↦ minBitWidth (sixStageChoices j))) → Bool) ∧
      (0 : TauCeti.Assignment (StageHom sixStageFullGraph) ℝ).IsAcyclic ∧
      ¬ sixStagePartialGraph.IsFeasiblePath
        (fun j : Fin 6 ↦ ⟨0, sixStagePartialGraph.choices_pos j⟩) ∧
      sixStagePartialGraph.IsFeasiblePath
        (fun j : Fin 6 ↦ ⟨if j.1 = 0 then 1 else 0, by
          simp only [sixStagePartialGraph_def, MultiStageGraph.setLink_choices,
            sixStageFullGraph_def, sixStageChoices_def]
          fin_cases j <;> decide⟩) := by
  refine ⟨MultiStageGraph.isFullyConnected_full _ _, ?_, ?_, ?_,
    sixStageFullGraph.isAcyclic_assignment 0, ?_, ?_⟩
  · intro hcon
    have h0 := hcon ⟨0, by decide⟩ (by decide) ⟨0, by decide⟩ ⟨0, by decide⟩
    rw [sixStagePartialGraph_link] at h0
    simp at h0
  · exact prod_sixStageChoices_eq
  · exact totalChoices_le_binaryBlockSpace sixStageFullGraph _ fun j ↦
      le_two_pow_minBitWidth _
  · intro hfeas
    have h0 := hfeas ⟨0, by decide⟩ (by decide)
    rw [sixStagePartialGraph_link] at h0
    simp at h0
  · intro j hj
    rw [sixStagePartialGraph_link]
    fin_cases j <;> simp

end SixStageWitness

end Papers.arxiv_2609_10145
