module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joaquim T. Waddington, Alexander V.
   Gheorghiu, David J. Pym, "Inferentialist Game Semantics (Extended Abstract)",
   arXiv:2607.13855, https://arxiv.org/abs/2607.13855. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Logic.Function.Basic
public import Papers.arxiv_2607_13855.Games
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases

/-!
# 4×4 Sudoku Arena and Worked Examples

Formalization of the 4×4 Sudoku arena and its two worked game examples from Section 4
(`\label{sec:sudoku}`, lines 519–639) of Waddington, Gheorghiu, and Pym (*Inferentialist Game
Semantics*, `arXiv:2607.13855v2`). All results are proved under standard Lean axioms.

## Source correspondence

- `arxiv__2_.tex` (`arXiv:2607.13855v2`), Section 4:
  - States, legality, completeness, accessibility (lines 534–541): `SudokuState`,
    `SudokuState.IsLegal`, `SudokuState.IsComplete`, `SudokuState.Accessible`,
    `SudokuState.isComplete_iff_no_accessible`.
  - Sudoku arena `S` (lines 542–556): `sudokuArena`, `mem_sudokuArena_iff`,
    `sudokuArena_root_isLegal`, `sudokuArena_children_card_le_one`,
    `sudokuArena_node_depth_le_one`, `sudokuArena_no_tree_of_not_isLegal`,
    `not_hasWinningStrategy_of_not_isLegal`.
  - General linear-chain play and winning strategy: `chainFullPlay`, `chainFullPlay_isPlay`,
    `chainFullPlay_hasInitialAnswer`, `hasWinningStrategy_of_single_child_chain`.
  - Worked Example 1 (lines 558–600): `sudokuEx1P`, `sudokuEx1Q1`–`sudokuEx1Q4`,
    `sudokuEx1P_isLegal`, `sudokuEx1Q1_isLegal`,
    `sudokuEx1Q2_not_isLegal`–`sudokuEx1Q4_not_isLegal`,
    `sudokuEx1_accessible_all`, `sudokuEx1Q1_no_accessible`, `sudokuEx1Play`,
    `sudokuEx1Play_isPlay`, `sudokuEx1Play_hasInitialAnswer`, `sudokuEx1_hasWinningStrategy`.
  - Worked Example 2 (lines 602–639): `sudokuEx2P`, `sudokuEx2Q`, `sudokuEx2R`, `sudokuEx2S`,
    `sudokuEx2Play`, `sudokuEx2Play_isPlay`, `sudokuEx2Play_hasInitialAnswer`,
    `sudokuEx2_hasWinningStrategy`.
-/

universe u

public section

namespace Papers.arxiv_2607_13855

/-! ### Linear-Chain Plays and Winning Strategies -/

section Chain

variable {At : Type u} {k : ℕ}

/-- The `i`-th atomic tree along a linear chain `p : Fin (k + 1) → At`: for `i < k`, a
single-child tree rooted at `p i` with leaf child `p (i + 1)`; for `i = k`, the leaf `p k`. -/
noncomputable def chainTree (p : Fin (k + 1) → At) (i : Fin (k + 1)) : AtomicTree At :=
  if h : i.val < k then
    AtomicTree.mk (p i) {AtomicTree.leaf (p ⟨i.val + 1, Nat.succ_lt_succ h⟩)}
  else AtomicTree.leaf (p i)

/-- At non-final index `i : Fin k`, `chainTree p i.castSucc` is the single-child tree
`mk (p i.castSucc) {leaf (p i.succ)}`. -/
@[simp] theorem chainTree_castSucc (p : Fin (k + 1) → At) (i : Fin k) :
    chainTree p i.castSucc = AtomicTree.mk (p i.castSucc) {AtomicTree.leaf (p i.succ)} := by
  simp only [chainTree, Fin.val_castSucc, i.isLt, ↓reduceDIte]; rfl

/-- At `Fin.last k`, `chainTree p (Fin.last k)` is `leaf (p (Fin.last k))`. -/
@[simp] theorem chainTree_last (p : Fin (k + 1) → At) :
    chainTree p (Fin.last k) = AtomicTree.leaf (p (Fin.last k)) := by simp [chainTree]

/-- The root label of `chainTree p i` is `p i`. -/
@[simp] theorem label_chainTree (p : Fin (k + 1) → At) (i : Fin (k + 1)) :
    (chainTree p i).label = p i := by
  rw [chainTree]
  split_ifs
  · simp
  · simp

private lemma chainTree_mem {A : AtomicArena At} {p : Fin (k + 1) → At}
    (hstep : ∀ i : Fin k, AtomicTree.mk (p i.castSucc) {AtomicTree.leaf (p i.succ)} ∈ A)
    (hend : AtomicTree.leaf (p (Fin.last k)) ∈ A) (i : Fin (k + 1)) : chainTree p i ∈ A := by
  by_cases h : i.val < k
  · have hi : i = (⟨i.val, h⟩ : Fin k).castSucc := Fin.ext rfl
    rw [hi, chainTree_castSucc]; exact hstep ⟨i.val, h⟩
  · have hi : i = Fin.last k := Fin.ext (by rw [Fin.val_last]; omega)
    rw [hi, chainTree_last]; exact hend

/-- The root node of the `i`-th chain tree. -/
noncomputable def chainRoot (p : Fin (k + 1) → At) (i : Fin (k + 1)) : ArenaNode At :=
  ArenaNode.mkRoot (chainTree p i)

/-- The label of `chainRoot p i` is `p i`. -/
@[simp] theorem label_chainRoot (p : Fin (k + 1) → At) (i : Fin (k + 1)) :
    (chainRoot p i).label = p i := by rw [chainRoot, ArenaNode.label_mkRoot, label_chainTree]

private lemma chainRoot_inArena {A : AtomicArena At} {p : Fin (k + 1) → At}
    (hstep : ∀ i : Fin k, AtomicTree.mk (p i.castSucc) {AtomicTree.leaf (p i.succ)} ∈ A)
    (hend : AtomicTree.leaf (p (Fin.last k)) ∈ A) (i : Fin (k + 1)) :
    (chainRoot p i).inArena A := by
  rw [ArenaNode.inArena_iff, chainRoot, ArenaNode.root_mkRoot]; exact chainTree_mem hstep hend i

private lemma chainChildMem (p : Fin (k + 1) → At) (i : Fin k) :
    AtomicTree.leaf (p i.succ) ∈ (chainRoot p i.castSucc).subtree.children := by
  rw [chainRoot, ArenaNode.subtree_mkRoot, chainTree_castSucc, AtomicTree.children_mk]
  exact Finset.mem_singleton_self _

/-- The unique child node of `chainRoot p i.castSucc`, labelled `p i.succ`. -/
noncomputable def chainChild (p : Fin (k + 1) → At) (i : Fin k) : ArenaNode At :=
  (chainRoot p i.castSucc).mkChild (AtomicTree.leaf (p i.succ)) (chainChildMem p i)

/-- The label of `chainChild p i` is `p i.succ`. -/
@[simp] theorem label_chainChild (p : Fin (k + 1) → At) (i : Fin k) :
    (chainChild p i).label = p i.succ := by
  rw [chainChild, ArenaNode.label_mkChild, AtomicTree.label_leaf]

private lemma chainChild_inArena {A : AtomicArena At} {p : Fin (k + 1) → At}
    (hstep : ∀ i : Fin k, AtomicTree.mk (p i.castSucc) {AtomicTree.leaf (p i.succ)} ∈ A)
    (hend : AtomicTree.leaf (p (Fin.last k)) ∈ A) (i : Fin k) : (chainChild p i).inArena A := by
  rw [ArenaNode.inArena_iff, chainChild, ArenaNode.root_mkChild, chainRoot, ArenaNode.root_mkRoot]
  exact chainTree_mem hstep hend i.castSucc

private lemma isChild_chainRoot_castSucc_iff (p : Fin (k + 1) → At) (i : Fin k)
    (v : ArenaNode At) : (chainRoot p i.castSucc).IsChild v ↔ v = chainChild p i := by
  refine ⟨fun hv ↦ ?_, fun h ↦ h ▸ ArenaNode.isChild_mkChild _ _ _⟩
  rcases ArenaNode.isChild_iff_exists_mkChild.mp hv with ⟨U, hU, rfl⟩
  rw [chainRoot, ArenaNode.subtree_mkRoot, chainTree_castSucc, AtomicTree.children_mk,
    Finset.mem_singleton] at hU
  subst hU; rfl

private lemma not_isChild_chainRoot_last (p : Fin (k + 1) → At) (v : ArenaNode At) :
    ¬ (chainRoot p (Fin.last k)).IsChild v := by
  intro hv; rcases ArenaNode.isChild_iff_exists_mkChild.mp hv with ⟨U, hU, _⟩
  rw [chainRoot, ArenaNode.subtree_mkRoot, chainTree_last, AtomicTree.children_leaf] at hU
  exact Finset.notMem_empty U hU

private noncomputable def chainStep (p : Fin (k + 1) → At) (m : ℕ) (hm : m ≤ k) (j : ℕ) :
    Step At :=
  if h1 : j < 2 * m + 1 then
    if h2 : j % 2 = 0 then ⟨⟨.P, .question, .node (chainRoot p ⟨j / 2, by omega⟩)⟩, none⟩
    else ⟨⟨.O, .question, .node (chainChild p ⟨j / 2, by omega⟩)⟩, some (j - 1)⟩
  else if h2 : j < 4 * m + 2 then
    if h3 : (4 * m + 1 - j) % 2 = 0 then
      ⟨⟨.O, .answer, .node (chainRoot p ⟨(4 * m + 1 - j) / 2, by omega⟩)⟩, some (4 * m + 1 - j)⟩
    else
      ⟨⟨.P, .answer, .node (chainChild p ⟨(4 * m + 1 - j) / 2, by omega⟩)⟩, some (4 * m + 1 - j)⟩
  else ⟨⟨.P, .answer, .atom (p 0)⟩, none⟩

private lemma chainStep_pAsk (p : Fin (k + 1) → At) (m : ℕ) (hm : m ≤ k) {j : ℕ}
    (h1 : j < 2 * m + 1) (h2 : j % 2 = 0) :
    chainStep p m hm j = ⟨⟨.P, .question, .node (chainRoot p ⟨j / 2, by omega⟩)⟩, none⟩ := by
  simp only [chainStep, h1, h2, ↓reduceDIte]

private lemma chainStep_oAsk (p : Fin (k + 1) → At) (m : ℕ) (hm : m ≤ k) {j : ℕ}
    (h1 : j < 2 * m + 1) (h2 : j % 2 ≠ 0) :
    chainStep p m hm j =
      ⟨⟨.O, .question, .node (chainChild p ⟨j / 2, by omega⟩)⟩, some (j - 1)⟩ := by
  simp only [chainStep, h1, h2, ↓reduceDIte]

private lemma chainStep_oAns (p : Fin (k + 1) → At) (m : ℕ) (hm : m ≤ k) {j : ℕ}
    (h1 : ¬ j < 2 * m + 1) (h2 : j < 4 * m + 2) (h3 : (4 * m + 1 - j) % 2 = 0) :
    chainStep p m hm j =
      ⟨⟨.O, .answer, .node (chainRoot p ⟨(4 * m + 1 - j) / 2, by omega⟩)⟩,
        some (4 * m + 1 - j)⟩ := by
  simp only [chainStep, h1, h2, h3, ↓reduceDIte]

private lemma chainStep_pAnsChild (p : Fin (k + 1) → At) (m : ℕ) (hm : m ≤ k) {j : ℕ}
    (h1 : ¬ j < 2 * m + 1) (h2 : j < 4 * m + 2) (h3 : (4 * m + 1 - j) % 2 ≠ 0) :
    chainStep p m hm j =
      ⟨⟨.P, .answer, .node (chainChild p ⟨(4 * m + 1 - j) / 2, by omega⟩)⟩,
        some (4 * m + 1 - j)⟩ := by
  simp only [chainStep, h1, h2, h3, ↓reduceDIte]

private lemma chainStep_pAnsInit (p : Fin (k + 1) → At) (m : ℕ) (hm : m ≤ k) {j : ℕ}
    (h1 : ¬ j < 2 * m + 1) (h2 : ¬ j < 4 * m + 2) :
    chainStep p m hm j = ⟨⟨.P, .answer, .atom (p 0)⟩, none⟩ := by
  simp only [chainStep, h1, h2, ↓reduceDIte]

private noncomputable def chainBody (p : Fin (k + 1) → At) (m : ℕ) (hm : m ≤ k) (n : ℕ) :
    List (Step At) := (List.range n).map (chainStep p m hm)

/-- The canonical full play body descending a single-child chain `p 0 → p 1 → … → p k` and
unwinding back to the initial answer `P!(p 0)`. -/
noncomputable def chainFullPlay (p : Fin (k + 1) → At) : List (Step At) :=
  chainBody p k le_rfl (4 * k + 3)

private lemma chainBody_succ (p : Fin (k + 1) → At) (m : ℕ) (hm : m ≤ k) (n : ℕ) :
    chainBody p m hm (n + 1) = chainBody p m hm n ++ [chainStep p m hm n] := by
  simp [chainBody, List.range_succ]

private lemma chainBody_congr_m (p : Fin (k + 1) → At) {m₁ m₂ : ℕ} (hm₁ : m₁ ≤ k) (hm₂ : m₂ ≤ k)
    {n : ℕ} (hn₁ : n ≤ 2 * m₁ + 1) (hn₂ : n ≤ 2 * m₂ + 1) :
    chainBody p m₁ hm₁ n = chainBody p m₂ hm₂ n := by
  apply List.map_congr_left
  intro j hj
  rw [List.mem_range] at hj
  simp only [chainStep, show j < 2 * m₁ + 1 by omega, show j < 2 * m₂ + 1 by omega, ↓reduceDIte]

private lemma chainStep_kind_eq (p : Fin (k + 1) → At) (m : ℕ) (hm : m ≤ k) (j : ℕ) :
    (chainStep p m hm j).move.kind = if j < 2 * m + 1 then .question else .answer := by
  rw [chainStep]
  split_ifs
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

private lemma chainStep_ptr_unwind (p : Fin (k + 1) → At) (m : ℕ) (hm : m ≤ k) {j : ℕ}
    (hlo : 2 * m + 1 ≤ j) (hhi : j < 4 * m + 2) :
    (chainStep p m hm j).ptr = some (4 * m + 1 - j) := by
  by_cases h3 : (4 * m + 1 - j) % 2 = 0
  · rw [chainStep_oAns p m hm (by omega) hhi h3]
  · rw [chainStep_pAnsChild p m hm (by omega) hhi h3]

private lemma chainBody_not_hasInitialAnswer (p : Fin (k + 1) → At) (m : ℕ) (hm : m ≤ k)
    {n : ℕ} (hn : n ≤ 4 * m + 2) : ¬ HasInitialAnswer (chainBody p m hm n) := by
  simp only [hasInitialAnswer_iff, isInitialAnswerStep_iff, chainBody, List.mem_map,
    List.mem_range]
  rintro ⟨_, ⟨j, hj, rfl⟩, _, hkind, hptr⟩
  by_cases h1 : j < 2 * m + 1
  · simp only [chainStep_kind_eq, h1, ↓reduceIte] at hkind; exact absurd hkind (by decide)
  · rw [chainStep_ptr_unwind p m hm (by omega) (by omega)] at hptr
    exact Option.some_ne_none _ hptr

private lemma chainBody_hasInitialAnswer (p : Fin (k + 1) → At) (m : ℕ) (hm : m ≤ k) :
    HasInitialAnswer (chainBody p m hm (4 * m + 3)) := by
  simp only [hasInitialAnswer_iff, isInitialAnswerStep_iff, chainBody, List.mem_map,
    List.mem_range]
  refine ⟨chainStep p m hm (4 * m + 2), ⟨4 * m + 2, by omega, rfl⟩, ?_⟩
  rw [chainStep_pAnsInit p m hm (by omega) (by omega)]; exact ⟨rfl, rfl, rfl⟩

private lemma chainBody_isAnsweredAt_iff (p : Fin (k + 1) → At) (m : ℕ) (hm : m ≤ k)
    {n j : ℕ} (hn : n ≤ 4 * m + 2) (hj : j < 2 * m + 1) :
    IsAnsweredAt (chainBody p m hm n) j ↔ 4 * m + 1 - j < n := by
  simp only [isAnsweredAt_iff, chainBody, List.mem_map, List.mem_range]; constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, hkind, hptr⟩
    have hge : 2 * m + 1 ≤ u := by
      by_contra hlt; simp only [chainStep_kind_eq, show u < 2 * m + 1 by omega, ↓reduceIte] at hkind
      exact absurd hkind (by decide)
    rw [chainStep_ptr_unwind p m hm hge (by omega)] at hptr
    have := Option.some.inj hptr; omega
  · intro hlt
    refine ⟨chainStep p m hm (4 * m + 1 - j), ⟨4 * m + 1 - j, hlt, rfl⟩, ?_, ?_⟩
    · simp only [chainStep_kind_eq, show ¬ 4 * m + 1 - j < 2 * m + 1 by omega, ↓reduceIte]
    · rw [chainStep_ptr_unwind p m hm (by omega) (by omega)]
      congr 1
      omega

private lemma chainStep_isLegal {A : AtomicArena At} {p : Fin (k + 1) → At}
    {initAssumps : List At}
    (hstep : ∀ i : Fin k, AtomicTree.mk (p i.castSucc) {AtomicTree.leaf (p i.succ)} ∈ A)
    (hend : AtomicTree.leaf (p (Fin.last k)) ∈ A) (m : ℕ) (hm : m ≤ k)
    {n : ℕ} (hn : n < 4 * m + 3) :
    IsLegalStep A (p 0) initAssumps (chainBody p m hm n) (chainStep p m hm n) := by
  have hlen : (chainBody p m hm n).length = n := by simp [chainBody]
  have hnotOdd : n % 2 = 0 → ¬ Odd (chainBody p m hm n).length := by
    intro hev ho
    rw [hlen] at ho
    rcases ho with ⟨r, hr⟩
    omega
  have hnotEven : n % 2 ≠ 0 → ¬ Even (chainBody p m hm n).length := by
    intro hod he
    rw [hlen] at he
    rcases he with ⟨r, hr⟩
    omega
  rw [isLegalStep_iff]
  by_cases h1 : n < 2 * m + 1
  · by_cases hev : n % 2 = 0
    · rw [chainStep_pAsk p m hm h1 hev]
      refine ⟨⟨fun _ ↦ rfl, fun ho ↦ absurd ho (hnotOdd hev)⟩,
        chainBody_not_hasInitialAnswer p m hm (by omega), rfl,
        chainRoot p ⟨n / 2, by omega⟩, rfl, chainRoot_inArena hstep hend _,
        ArenaNode.isRoot_mkRoot _⟩
    · rw [chainStep_oAsk p m hm h1 hev]
      have hprev := chainStep_pAsk p m hm (j := n - 1) (by omega) (by omega)
      refine ⟨⟨fun he ↦ absurd he (hnotEven hev), fun _ ↦ rfl⟩,
        by rw [hlen]; omega, chainRoot p ⟨(n - 1) / 2, by omega⟩, chainChild p ⟨n / 2, by omega⟩,
        by simp only [chainBody, List.getElem_map, List.getElem_range, hprev],
        by simp only [chainBody, List.getElem_map, List.getElem_range, hprev],
        by rw [chainBody_isAnsweredAt_iff p m hm (by omega) (by omega)]; omega, rfl,
        chainChild_inArena hstep hend _, ?_,
        by simp only [chainBody, List.getElem_map, List.getElem_range, hprev, Player.other_P], ?_⟩
      · have hc : (⟨(n - 1) / 2, by omega⟩ : Fin (k + 1)) = (⟨n / 2, by omega⟩ : Fin k).castSucc :=
          Fin.ext (by simp; omega)
        rw [hc]
        exact (isChild_chainRoot_castSucc_iff p ⟨n / 2, by omega⟩ _).mpr rfl
      · intro _ t ht ⟨_, hptr, _⟩
        simp only [chainBody, List.mem_map, List.mem_range] at ht
        rcases ht with ⟨j, hj, rfl⟩
        by_cases hj2 : j % 2 = 0
        · rw [chainStep_pAsk p m hm (by omega) hj2] at hptr
          exact Option.some_ne_none _ hptr.symm
        · rw [chainStep_oAsk p m hm (by omega) hj2] at hptr
          have := Option.some.inj hptr
          omega
  · by_cases h2 : n < 4 * m + 2
    · have hwb : ∀ (j : ℕ) (hj : j < (chainBody p m hm n).length),
          ((chainBody p m hm n)[j]'hj).move.kind = .question →
          ((chainBody p m hm n)[j]'hj).ptr = some (4 * m + 1 - n) →
          IsAnsweredAt (chainBody p m hm n) j := by
        intro j hj hq hptr
        have hjn : j < n := by rwa [hlen] at hj
        simp only [chainBody, List.getElem_map, List.getElem_range] at hq hptr
        have hj1 : j < 2 * m + 1 := by
          by_contra hge
          simp only [chainStep_kind_eq, hge, ↓reduceIte] at hq
          exact absurd hq (by decide)
        by_cases hj2 : j % 2 = 0
        · rw [chainStep_pAsk p m hm hj1 hj2] at hptr
          exact False.elim (Option.some_ne_none _ hptr.symm)
        · rw [chainStep_oAsk p m hm hj1 hj2] at hptr
          have := Option.some.inj hptr
          rw [chainBody_isAnsweredAt_iff p m hm (by omega) hj1]
          omega
      by_cases hev : (4 * m + 1 - n) % 2 = 0
      · rw [chainStep_oAns p m hm h1 h2 hev]
        have hq := chainStep_pAsk p m hm (j := 4 * m + 1 - n) (by omega) hev
        refine ⟨⟨fun he ↦ absurd he (hnotEven (by omega)), fun _ ↦ rfl⟩,
          by rw [hlen]; omega, chainRoot p ⟨(4 * m + 1 - n) / 2, by omega⟩,
          by simp only [chainBody, List.getElem_map, List.getElem_range, hq],
          by simp only [chainBody, List.getElem_map, List.getElem_range, hq],
          by rw [chainBody_isAnsweredAt_iff p m hm (by omega) (by omega)]; omega, rfl,
          by simp only [chainBody, List.getElem_map, List.getElem_range, hq, Player.other_P],
          hwb, fun h ↦ by simp at h⟩
      · rw [chainStep_pAnsChild p m hm h1 h2 hev]
        have hq := chainStep_oAsk p m hm (j := 4 * m + 1 - n) (by omega) hev
        refine ⟨⟨fun _ ↦ rfl, fun ho ↦ absurd ho (hnotOdd (by omega))⟩,
          by rw [hlen]; omega, chainChild p ⟨(4 * m + 1 - n) / 2, by omega⟩,
          by simp only [chainBody, List.getElem_map, List.getElem_range, hq],
          by simp only [chainBody, List.getElem_map, List.getElem_range, hq],
          by rw [chainBody_isAnsweredAt_iff p m hm (by omega) (by omega)]; omega, rfl,
          by simp only [chainBody, List.getElem_map, List.getElem_range, hq, Player.other_O],
          hwb, ?_⟩
        intro _
        rw [hasOAnswerLabel_iff]
        apply Or.inr
        have ho := chainStep_oAns p m hm (j := n - 1) (by omega) (by omega) (by omega)
        refine ⟨chainStep p m hm (n - 1),
          by simp only [chainBody, List.mem_map, List.mem_range]; exact ⟨n - 1, by omega, rfl⟩,
          by simp only [ho], by simp only [ho], ?_⟩
        rw [ho]
        simp only [Move.label_node, label_chainRoot, label_chainChild]
        congr 1
        apply Fin.ext
        simp
        omega
    · have hneq : n = 4 * m + 2 := by omega
      subst hneq
      rw [chainStep_pAnsInit p m hm h1 h2]
      refine ⟨⟨fun _ ↦ rfl, fun ho ↦ absurd ho (hnotOdd (by omega))⟩,
        rfl, rfl, chainBody_not_hasInitialAnswer p m hm le_rfl, ?_, ?_⟩
      · intro j hj hq
        have hjn : j < 4 * m + 2 := by rwa [hlen] at hj
        simp only [chainBody, List.getElem_map, List.getElem_range] at hq
        have hj1 : j < 2 * m + 1 := by
          by_contra hge; simp only [chainStep_kind_eq, hge, ↓reduceIte] at hq
          exact absurd hq (by decide)
        rw [chainBody_isAnsweredAt_iff p m hm le_rfl hj1]; omega
      · apply Or.inr; rw [hasRootOAnswer_iff]
        have ho := chainStep_oAns p m hm (j := 4 * m + 1) (by omega) (by omega) (by omega)
        refine ⟨chainStep p m hm (4 * m + 1),
          by simp only [chainBody, List.mem_map, List.mem_range]; exact ⟨4 * m + 1, by omega, rfl⟩,
          by simp only [ho], by simp only [ho], chainRoot p ⟨0, Nat.zero_lt_succ k⟩,
          by rw [ho]; simp [show 4 * m + 1 - (4 * m + 1) = 0 by omega],
          ArenaNode.isRoot_mkRoot _, by simp only [label_chainRoot]; rfl⟩

private lemma chainBody_isPlay {A : AtomicArena At} {p : Fin (k + 1) → At} {initAssumps : List At}
    (hstep : ∀ i : Fin k, AtomicTree.mk (p i.castSucc) {AtomicTree.leaf (p i.succ)} ∈ A)
    (hend : AtomicTree.leaf (p (Fin.last k)) ∈ A) (m : ℕ) (hm : m ≤ k)
    (n : ℕ) (hn : n ≤ 4 * m + 3) : IsPlay A (p 0) initAssumps (chainBody p m hm n) := by
  induction n with
  | zero => exact IsPlay.nil
  | succ n ih =>
      rw [chainBody_succ]
      exact IsPlay.snoc (ih (by omega)) (chainStep_isLegal hstep hend m hm hn)

/-- The canonical full play along a single-child chain in `A` is a valid play. -/
theorem chainFullPlay_isPlay {A : AtomicArena At} {p : Fin (k + 1) → At} {initAssumps : List At}
    (hstep : ∀ i : Fin k, AtomicTree.mk (p i.castSucc) {AtomicTree.leaf (p i.succ)} ∈ A)
    (hend : AtomicTree.leaf (p (Fin.last k)) ∈ A) :
    IsPlay A (p 0) initAssumps (chainFullPlay p) :=
  chainBody_isPlay hstep hend k le_rfl (4 * k + 3) le_rfl

/-- The canonical full play along a single-child chain contains Proponent's initial answer. -/
theorem chainFullPlay_hasInitialAnswer (p : Fin (k + 1) → At) :
    HasInitialAnswer (chainFullPlay p) := chainBody_hasInitialAnswer p k le_rfl

private lemma chain_oStep_from_body {A : AtomicArena At} {p : Fin (k + 1) → At}
    {initAssumps : List At} (m : ℕ) (hm : m ≤ k) {n : ℕ} (hlo : 2 * m + 1 ≤ n)
    (hhi : n < 4 * m + 2) (hodd : Odd n) {s : Step At}
    (hleg : IsLegalStep A (p 0) initAssumps (chainBody p m hm n) s) :
    s = chainStep p m hm n ∨ (n = 2 * m + 1 ∧ m < k ∧ s = chainStep p k le_rfl n) := by
  have hlen : (chainBody p m hm n).length = n := by simp [chainBody]
  have hsO : s.move.player = .O := hleg.player_of_odd (by rwa [hlen])
  rcases hodd with ⟨r, rfl⟩
  rw [isLegalStep_iff] at hleg; rcases hleg with ⟨_, hbody⟩
  rcases s with ⟨⟨pl, mk, d⟩, ptr⟩; cases hsO
  cases mk with
  | question =>
      cases ptr with
      | none => exact absurd hbody.2.1 (by simp)
      | some idx =>
          rcases hbody with ⟨hidx, u, v, hq, hu, hna, hd, _, hch, hpl, hnd⟩
          have hidxn : idx < 2 * r + 1 := by rwa [hlen] at hidx
          simp only [chainBody, List.getElem_map, List.getElem_range] at hq hu hpl
          have hidx1 : idx < 2 * m + 1 := by
            by_contra hge; simp only [chainStep_kind_eq, hge, ↓reduceIte] at hq
            exact absurd hq (by decide)
          by_cases hev : idx % 2 = 0
          · rw [chainStep_pAsk p m hm hidx1 hev] at hu
            cases hu
            cases hd
            have hle : idx ≤ 4 * m + 1 - (2 * r + 1) := by
              by_contra hgt
              apply hna
              rw [chainBody_isAnsweredAt_iff p m hm (by omega) hidx1]
              omega
            by_cases hilt : idx / 2 < m
            · exfalso
              have hc : (⟨idx / 2, by omega⟩ : Fin (k + 1)) =
                  (⟨idx / 2, by omega⟩ : Fin k).castSucc := Fin.ext rfl
              rw [hc] at hch
              have hch' := (isChild_chainRoot_castSucc_iff p ⟨idx / 2, by omega⟩ v).mp hch
              subst hch'
              have hmem : chainStep p m hm (idx + 1) ∈ chainBody p m hm (2 * r + 1) := by
                simp only [chainBody, List.mem_map, List.mem_range]
                exact ⟨idx + 1, by omega, rfl⟩
              refine hnd rfl _ hmem ?_
              rw [chainStep_oAsk p m hm (by omega) (by omega)]
              refine ⟨rfl, by simp, ?_⟩
              dsimp
              congr 2
              apply Fin.ext
              simp
              omega
            · have hr_eq : r = m := by omega
              subst r
              by_cases hmk : m < k
              · have hc : (⟨idx / 2, by omega⟩ : Fin (k + 1)) = (⟨m, hmk⟩ : Fin k).castSucc :=
                  Fin.ext (by simp; omega)
                rw [hc] at hch
                have hch' := (isChild_chainRoot_castSucc_iff p ⟨m, hmk⟩ v).mp hch
                subst hch'
                right
                refine ⟨rfl, hmk, ?_⟩
                rw [chainStep_oAsk p k le_rfl (by omega) (by omega)]
                have hidx_eq : idx = 2 * m := by omega
                congr 1
                · congr 3
                  apply Fin.ext
                  simp
                  omega
                · exact congrArg some (by omega)
              · have hl : (⟨idx / 2, by omega⟩ : Fin (k + 1)) = Fin.last k :=
                  Fin.ext (by simp; omega)
                rw [hl] at hch
                exact absurd hch (not_isChild_chainRoot_last p v)
          · rw [chainStep_oAsk p m hm hidx1 hev] at hpl
            simp at hpl
  | answer =>
      cases ptr with
      | none => exact absurd hbody.1 (by simp)
      | some idx =>
          rcases hbody with ⟨hidx, u, hq, hu, hna, hd, hpl, hwb, _⟩
          have hidxn : idx < 2 * r + 1 := by rwa [hlen] at hidx
          simp only [chainBody, List.getElem_map, List.getElem_range] at hq hu hpl
          have hidx1 : idx < 2 * m + 1 := by
            by_contra hge
            simp only [chainStep_kind_eq, hge, ↓reduceIte] at hq
            exact absurd hq (by decide)
          by_cases hev : idx % 2 = 0
          · rw [chainStep_pAsk p m hm hidx1 hev] at hu
            cases hu
            cases hd
            have hle : idx ≤ 4 * m + 1 - (2 * r + 1) := by
              by_contra hgt
              apply hna
              rw [chainBody_isAnsweredAt_iff p m hm (by omega) hidx1]
              omega
            have hge : 4 * m + 1 - (2 * r + 1) ≤ idx := by
              by_contra hlt
              have ho1 := chainStep_oAsk p m hm (j := idx + 1) (by omega) (by omega)
              have hans := hwb (idx + 1) (by rw [hlen]; omega)
                (by simp only [chainBody, List.getElem_map, List.getElem_range, ho1])
                (by simp only [chainBody, List.getElem_map, List.getElem_range, ho1,
                  Nat.add_sub_cancel])
              rw [chainBody_isAnsweredAt_iff p m hm (by omega) (by omega)] at hans
              omega
            have hieq : idx = 4 * m + 1 - (2 * r + 1) := le_antisymm hle hge
            left
            rw [chainStep_oAns p m hm (by omega) hhi (by omega)]
            simp [hieq]
          · rw [chainStep_oAsk p m hm hidx1 hev] at hpl; simp at hpl

private noncomputable def chainStrategy (p : Fin (k + 1) → At) : Strategy At := fun body ↦
  match body.getLast? with
  | none => some (chainStep p 0 (Nat.zero_le k) 0)
  | some s =>
      match s.move.kind, s.ptr with
      | .question, some idx =>
          if h : idx / 2 + 1 ≤ k then
            some ⟨⟨.P, .question, .node (chainRoot p ⟨idx / 2 + 1, Nat.succ_lt_succ h⟩)⟩, none⟩
          else none
      | .answer, some idx =>
          if idx = 0 then some ⟨⟨.P, .answer, .atom (p 0)⟩, none⟩
          else if h : idx / 2 - 1 < k then
            some ⟨⟨.P, .answer, .node (chainChild p ⟨idx / 2 - 1, h⟩)⟩, some (idx - 1)⟩
          else none
      | _, _ => none

private lemma chainStrategy_eval_even (p : Fin (k + 1) → At) (m : ℕ) (hm : m ≤ k) {n : ℕ}
    (hn : n < 4 * m + 3) (he : Even n) :
    chainStrategy p (chainBody p m hm n) = some (chainStep p m hm n) := by
  cases n with
  | zero =>
      simp only [chainBody, List.range_zero, List.map_nil, chainStrategy, List.getLast?_nil]
      rw [chainStep_pAsk p 0 (Nat.zero_le k) (by omega) rfl, chainStep_pAsk p m hm (by omega) rfl]
  | succ n' =>
      rw [chainBody_succ, chainStrategy, List.getLast?_concat]
      rcases he with ⟨r, hr⟩
      by_cases h1 : n' + 1 < 2 * m + 1
      · rw [chainStep_oAsk p m hm (by omega) (by omega), chainStep_pAsk p m hm h1 (by omega)]
        have hle : (n' - 1) / 2 + 1 ≤ k := by omega
        simp only [hle, ↓reduceDIte]
        congr 5
        apply Fin.ext
        simp
        omega
      · by_cases h2 : n' + 1 < 4 * m + 2
        · rw [chainStep_oAns p m hm (by omega) (by omega) (by omega),
            chainStep_pAnsChild p m hm h1 h2 (by omega)]
          have hne : 4 * m + 1 - n' ≠ 0 := by omega
          have hlt : (4 * m + 1 - n') / 2 - 1 < k := by omega
          simp only [hne, ↓reduceIte, hlt, ↓reduceDIte]
          congr 1
          congr 1
          · congr 3
            apply Fin.ext
            simp
            omega
        · rw [chainStep_oAns p m hm (by omega) (by omega) (by omega),
            chainStep_pAnsInit p m hm h1 h2]
          simp [show 4 * m + 1 - n' = 0 by omega]

private def ChainState (p : Fin (k + 1) → At) (body : List (Step At)) : Prop :=
  ∃ (m : ℕ) (hm : m ≤ k) (n : ℕ) (_ : n ≤ 4 * m + 3), body = chainBody p m hm n

private lemma chainState_step {A : AtomicArena At} {p : Fin (k + 1) → At} {initAssumps : List At}
    (hstep : ∀ i : Fin k, AtomicTree.mk (p i.castSucc) {AtomicTree.leaf (p i.succ)} ∈ A)
    (hend : AtomicTree.leaf (p (Fin.last k)) ∈ A) {body body' : List (Step At)}
    (h : ChainState p body)
    (hs : IsSigmaStep A (p 0) initAssumps (chainStrategy p) body body') :
    ChainState p body' := by
  rw [isSigmaStep_iff] at hs; rcases hs with ⟨s, rfl, hleg, hσ⟩
  rcases h with ⟨m, hm, n, hn, rfl⟩
  have hlen : (chainBody p m hm n).length = n := by simp [chainBody]
  rcases Nat.even_or_odd n with he | ho
  · have hlt : n < 4 * m + 3 := by rcases he with ⟨r, rfl⟩; omega
    have := hσ (by rwa [hlen]); rw [chainStrategy_eval_even p m hm hlt he] at this
    cases Option.some.inj this
    exact ⟨m, hm, n + 1, by omega, (chainBody_succ p m hm n).symm⟩
  · by_cases htop : n = 4 * m + 3
    · subst htop
      exact False.elim (IsLegalStep.not_of_hasInitialAnswer
        (chainBody_isPlay hstep hend m hm (4 * m + 3) le_rfl)
        (chainBody_hasInitialAnswer p m hm) s hleg)
    · have hhi : n < 4 * m + 2 := by rcases ho with ⟨r, rfl⟩; omega
      by_cases hlo : 2 * m + 1 ≤ n
      · rcases chain_oStep_from_body m hm hlo hhi ho hleg with rfl | ⟨rfl, hmk, rfl⟩
        · exact ⟨m, hm, n + 1, by omega, (chainBody_succ p m hm n).symm⟩
        · refine ⟨k, le_rfl, 2 * m + 2, by omega, ?_⟩
          rw [chainBody_succ p k le_rfl (2 * m + 1),
            chainBody_congr_m p hm le_rfl le_rfl (by omega)]
      · rcases ho with ⟨r, rfl⟩
        have hrm : r ≤ k := by omega
        rw [chainBody_congr_m p hm hrm (by omega) le_rfl] at hleg ⊢
        rcases chain_oStep_from_body r hrm le_rfl (by omega) ⟨r, rfl⟩ hleg
          with rfl | ⟨_, hrk, rfl⟩
        · exact ⟨r, hrm, 2 * r + 2, by omega, (chainBody_succ p r hrm (2 * r + 1)).symm⟩
        · refine ⟨k, le_rfl, 2 * r + 2, by omega, ?_⟩
          rw [chainBody_succ p k le_rfl (2 * r + 1),
            chainBody_congr_m p hrm le_rfl le_rfl (by omega)]

/-- Any single-child linear chain `p 0 → p 1 → … → p k` ending in a leaf `leaf (p k)` in arena `A`
yields a winning strategy for `p 0` from any assumption set `Q`. -/
theorem hasWinningStrategy_of_single_child_chain {A : AtomicArena At} {Q : Finset At}
    (p : Fin (k + 1) → At)
    (hstep : ∀ i : Fin k, AtomicTree.mk (p i.castSucc) {AtomicTree.leaf (p i.succ)} ∈ A)
    (hend : AtomicTree.leaf (p (Fin.last k)) ∈ A) : HasWinningStrategy A Q (p 0) := by
  rw [hasWinningStrategy_iff]; intro initAssumps _
  have hreachState : ∀ body, SigmaReachable A (p 0) initAssumps (chainStrategy p) body →
      ChainState p body := by
    intro body hr; rw [sigmaReachable_iff] at hr
    induction hr with
    | refl => exact ⟨0, Nat.zero_le k, 0, by omega, rfl⟩
    | tail _ hs ih => exact chainState_step hstep hend ih hs
  refine ⟨chainStrategy p, ?_, ?_, ?_, ?_⟩
  · intro body hreach he s hs
    rcases hreachState body hreach with ⟨m, hm, n, hn, rfl⟩
    have hlen : (chainBody p m hm n).length = n := by simp [chainBody]
    rw [hlen] at he
    have hlt : n < 4 * m + 3 := by
      rcases he with ⟨r, rfl⟩
      omega
    rw [chainStrategy_eval_even p m hm hlt he] at hs
    exact (Option.some.inj hs) ▸ chainStep_isLegal hstep hend m hm hlt
  · intro body hreach he _ _
    rcases hreachState body hreach with ⟨m, hm, n, hn, rfl⟩
    have hlen : (chainBody p m hm n).length = n := by simp [chainBody]
    rw [hlen] at he
    have hlt : n < 4 * m + 3 := by
      rcases he with ⟨r, rfl⟩
      omega
    rw [chainStrategy_eval_even p m hm hlt he]
    rfl
  · have hacc : ∀ d body, ChainState p body → 4 * k + 3 - body.length ≤ d →
        Acc (fun b' b ↦ IsSigmaStep A (p 0) initAssumps (chainStrategy p) b b') body := by
      intro d; induction d with
      | zero =>
          intro body hst hd; refine Acc.intro body fun b' hs' ↦ ?_
          rcases chainState_step hstep hend hst hs' with ⟨m, hm, n, hn, hb'⟩
          rw [isSigmaStep_iff] at hs'; rcases hs' with ⟨_, heq, _, _⟩
          have h1 : b'.length = body.length + 1 := by simp [heq]
          have h2 : b'.length = n := by simp [hb', chainBody]
          omega
      | succ d ih =>
          intro body hst hd; refine Acc.intro body fun b' hs' ↦ ?_
          have hst' := chainState_step hstep hend hst hs'
          rw [isSigmaStep_iff] at hs'; rcases hs' with ⟨_, rfl, _, _⟩
          exact ih _ hst' (by simp; omega)
    exact hacc (4 * k + 3) [] ⟨0, Nat.zero_le k, 0, by omega, rfl⟩ (by simp)
  · intro body hreach hmax
    rw [isMaximalSigmaPlay_iff] at hmax
    rcases hreachState body hreach with ⟨m, hm, n, hn, rfl⟩
    by_cases hlt : n < 4 * m + 3
    · exfalso; refine hmax ⟨_, isSigmaStep_iff.mpr ⟨chainStep p m hm n, rfl,
        chainStep_isLegal hstep hend m hm hlt, fun he ↦ ?_⟩⟩
      have hlen : (chainBody p m hm n).length = n := by simp [chainBody]
      rw [hlen] at he; exact chainStrategy_eval_even p m hm hlt he
    · have heq : n = 4 * m + 3 := by omega
      subst heq; exact chainBody_hasInitialAnswer p m hm

end Chain

/-! ### 4×4 Sudoku States and the Sudoku Arena -/

/-- A 4×4 Sudoku board state: each cell `(r, c)` is empty (`none`) or holds `some v` (`v : Fin 4`
encoding digits `1..4`). -/
abbrev SudokuState : Type := Fin 4 → Fin 4 → Option (Fin 4)

namespace SudokuState

/-- A 4×4 Sudoku state is legal when no digit appears twice in any row, column, or 2×2 box. -/
def IsLegal (s : SudokuState) : Prop :=
  (∀ r c₁ c₂ v, s r c₁ = some v → s r c₂ = some v → c₁ = c₂) ∧
  (∀ r₁ r₂ c v, s r₁ c = some v → s r₂ c = some v → r₁ = r₂) ∧
  (∀ r₁ c₁ r₂ c₂ v, r₁.val / 2 = r₂.val / 2 → c₁.val / 2 = c₂.val / 2 →
    s r₁ c₁ = some v → s r₂ c₂ = some v → r₁ = r₂ ∧ c₁ = c₂)

/-- Characterization of `SudokuState.IsLegal`. -/
theorem isLegal_iff {s : SudokuState} :
    s.IsLegal ↔
      (∀ r c₁ c₂ v, s r c₁ = some v → s r c₂ = some v → c₁ = c₂) ∧
      (∀ r₁ r₂ c v, s r₁ c = some v → s r₂ c = some v → r₁ = r₂) ∧
      (∀ r₁ c₁ r₂ c₂ v, r₁.val / 2 = r₂.val / 2 → c₁.val / 2 = c₂.val / 2 →
        s r₁ c₁ = some v → s r₂ c₂ = some v → r₁ = r₂ ∧ c₁ = c₂) := by exact Iff.rfl

private instance instDecidableIsLegal (s : SudokuState) : Decidable s.IsLegal :=
  let h1 : Decidable (∀ r c₁ c₂ v, s r c₁ = some v → s r c₂ = some v → c₁ = c₂) := inferInstance
  let h2 : Decidable (∀ r₁ r₂ c v, s r₁ c = some v → s r₂ c = some v → r₁ = r₂) := inferInstance
  let h3 : Decidable (∀ r₁ c₁ r₂ c₂ v, r₁.val / 2 = r₂.val / 2 → c₁.val / 2 = c₂.val / 2 →
      s r₁ c₁ = some v → s r₂ c₂ = some v → r₁ = r₂ ∧ c₁ = c₂) := inferInstance
  @instDecidableAnd _ _ h1 (@instDecidableAnd _ _ h2 h3)

/-- A 4×4 Sudoku state is complete (an ending state) when every cell is filled. -/
def IsComplete (s : SudokuState) : Prop := ∀ r c, (s r c).isSome

/-- Characterization of `SudokuState.IsComplete`. -/
theorem isComplete_iff {s : SudokuState} : s.IsComplete ↔ ∀ r c, (s r c).isSome := by exact Iff.rfl

/-- State `q` is accessible from `p` when `q` fills one empty cell of `p` with a digit `1..4`. -/
def Accessible (p q : SudokuState) : Prop :=
  ∃ r c v, p r c = none ∧ q = Function.update p r (Function.update (p r) c (some v))

/-- Characterization of `SudokuState.Accessible`. -/
theorem accessible_iff {p q : SudokuState} :
    p.Accessible q ↔
      ∃ r c v, p r c = none ∧ q = Function.update p r (Function.update (p r) c (some v)) := by
  exact Iff.rfl

/-- A 4×4 Sudoku state is complete iff it has no accessible states. -/
theorem isComplete_iff_no_accessible {s : SudokuState} :
    s.IsComplete ↔ ∀ q, ¬ s.Accessible q := by
  refine ⟨fun hc q ⟨r, c, _, hnone, _⟩ ↦ ?_, fun hno r c ↦ ?_⟩
  · have hsome := hc r c
    rw [hnone] at hsome
    exact absurd hsome (by decide)
  · cases h : s r c with
    | none =>
        exact absurd ⟨r, c, 0, h, rfl⟩
          (hno (Function.update s r (Function.update (s r) c (some 0))))
    | some _ => rfl

end SudokuState

/-- The 4×4 Sudoku arena: for every legal state `p`, contains `mk p {leaf q}` for each state `q`
accessible from `p`, and `leaf p` when `p` has no accessible state. -/
def sudokuArena : AtomicArena SudokuState :=
  { T | (∃ p q, p.IsLegal ∧ p.Accessible q ∧ T = AtomicTree.mk p {AtomicTree.leaf q}) ∨
        (∃ p, p.IsLegal ∧ (∀ q, ¬ p.Accessible q) ∧ T = AtomicTree.leaf p) }

/-- Membership characterization of `sudokuArena`. -/
theorem mem_sudokuArena_iff {T : AtomicTree SudokuState} :
    T ∈ sudokuArena ↔
      (∃ p q, p.IsLegal ∧ p.Accessible q ∧ T = AtomicTree.mk p {AtomicTree.leaf q}) ∨
      (∃ p, p.IsLegal ∧ (∀ q, ¬ p.Accessible q) ∧ T = AtomicTree.leaf p) := by exact Iff.rfl

/-- Every legal state `p` and accessible successor `q` yield `mk p {leaf q} ∈ sudokuArena`. -/
theorem sudokuArena_mk_mem {p q : SudokuState} (hp : p.IsLegal) (hacc : p.Accessible q) :
    AtomicTree.mk p {AtomicTree.leaf q} ∈ sudokuArena := Or.inl ⟨p, q, hp, hacc, rfl⟩

/-- Every legal ending state `p` yields `leaf p ∈ sudokuArena`. -/
theorem sudokuArena_leaf_mem {p : SudokuState} (hp : p.IsLegal)
    (hno : ∀ q, ¬ p.Accessible q) : AtomicTree.leaf p ∈ sudokuArena := Or.inr ⟨p, hp, hno, rfl⟩

/-- The root label of every tree in `sudokuArena` is a legal state. -/
theorem sudokuArena_root_isLegal {T : AtomicTree SudokuState} (hT : T ∈ sudokuArena) :
    T.label.IsLegal := by
  rcases hT with ⟨p, _, hp, _, rfl⟩ | ⟨p, hp, _, rfl⟩
  · simpa using hp
  · simpa using hp

/-- No tree in `sudokuArena` has an illegal state as its root label. -/
theorem sudokuArena_no_tree_of_not_isLegal {p : SudokuState} (hp : ¬ p.IsLegal) :
    ∀ T ∈ sudokuArena, T.label ≠ p := fun _ hT hlab ↦ hp (hlab ▸ sudokuArena_root_isLegal hT)

/-- Every tree root in `sudokuArena` has at most one child. -/
theorem sudokuArena_children_card_le_one {T : AtomicTree SudokuState} (hT : T ∈ sudokuArena) :
    T.children.card ≤ 1 := by
  rcases hT with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩
  · simp
  · simp

/-- Every child of a tree in `sudokuArena` is a leaf (has no children and tree depth `0`). -/
theorem sudokuArena_child_isLeaf {T U : AtomicTree SudokuState} (hT : T ∈ sudokuArena)
    (hU : U ∈ T.children) : U.children = ∅ ∧ U.depth = 0 := by
  rcases hT with ⟨_, q, _, _, rfl⟩ | ⟨_, _, _, rfl⟩
  · rw [AtomicTree.children_mk, Finset.mem_singleton] at hU
    subst hU; exact ⟨AtomicTree.children_leaf q, AtomicTree.depth_leaf q⟩
  · rw [AtomicTree.children_leaf] at hU; exact absurd hU (Finset.notMem_empty U)

/-- Every arena node in `sudokuArena` has node depth at most `1` (corresponding to trees of at
most two vertex levels, which the paper calls "at most depth two"). -/
theorem sudokuArena_node_depth_le_one {v : ArenaNode SudokuState}
    (hv : v.inArena sudokuArena) : v.depth ≤ 1 := by
  rw [ArenaNode.inArena_iff] at hv; rw [ArenaNode.depth_eq]
  rcases v with ⟨root, path, valid⟩
  cases path with
  | nil => simp
  | cons U rest =>
      cases rest with
      | nil => simp
      | cons W rest' =>
          rw [validPath_cons, validPath_cons] at valid; rcases valid with ⟨hU, hW, _⟩
          rw [(sudokuArena_child_isLeaf hv hU).1] at hW; exact absurd hW (Finset.notMem_empty W)

/-- No illegal Sudoku state admits a winning strategy from the empty assumption set. -/
theorem not_hasWinningStrategy_of_not_isLegal {p : SudokuState} (hp : ¬ p.IsLegal) :
    ¬ HasWinningStrategy sudokuArena ∅ p := by
  rw [hasWinningStrategy_iff]; intro hwin
  rcases hwin [] (by simp) with ⟨σ, hσ⟩
  have hexMax : ∀ body, Acc (fun b' b ↦ IsSigmaStep sudokuArena p [] σ b b') body →
      SigmaReachable sudokuArena p [] σ body →
      ∃ b, SigmaReachable sudokuArena p [] σ b ∧ IsMaximalSigmaPlay sudokuArena p [] σ b := by
    intro body hacc; induction hacc with
    | intro x _ ih =>
        intro hx
        by_cases hstep : ∃ y, IsSigmaStep sudokuArena p [] σ x y
        · rcases hstep with ⟨y, hy⟩; exact ih y hy (hx.step hy)
        · exact ⟨x, hx, isMaximalSigmaPlay_iff.mpr hstep⟩
  rcases hexMax [] hσ.wellFounded (.nil _ _ _ _) with ⟨body, hreach, hmax⟩
  have hexRoot : ∀ b, IsPlay sudokuArena p [] b → HasInitialAnswer b →
      ∃ T ∈ sudokuArena, T.label = p := by
    intro b hb; induction hb with
    | nil => intro h; exact absurd h not_hasInitialAnswer_nil
    | @snoc b₀ s hb₀ hleg ih =>
        intro hia'
        rcases hasInitialAnswer_append_singleton.mp hia' with hi0 | hinit
        · exact ih hi0
        · rw [isInitialAnswerStep_iff] at hinit; rcases hinit with ⟨hP, hkind, hptr⟩
          rw [isLegalStep_iff] at hleg; rcases hleg with ⟨_, hbody⟩
          rcases s with ⟨⟨pl, mk, d⟩, ptr⟩
          cases hP
          cases hkind
          cases hptr
          rcases hbody.2.2.2.2 with hmem | hrootO
          · exact absurd hmem List.not_mem_nil
          · rw [hasRootOAnswer_iff] at hrootO
            rcases hrootO with ⟨t, ht, _, _, v, hv, hroot, hlab⟩
            refine ⟨v.root, ArenaNode.inArena_iff.mp (hb₀.node_inArena t ht v hv), ?_⟩
            rw [← hlab, ArenaNode.eq_mkRoot_of_isRoot hroot, ArenaNode.label_mkRoot,
              ArenaNode.root_mkRoot]
  rcases hexRoot body hreach.isPlay (hσ.maximalWins body hreach hmax) with ⟨T, hT, hlab⟩
  exact sudokuArena_no_tree_of_not_isLegal hp T hT hlab

/-! ### Worked Example 1 (Section 4, lines 558–600) -/

/-- Initial state `p` of Worked Example 1 (`1 2 3 4 / 3 4 1 2 / 4 1 2 3 / 2 3 4 _`). -/
def sudokuEx1P : SudokuState
  | 0, 0 => some 0 | 0, 1 => some 1 | 0, 2 => some 2 | 0, 3 => some 3
  | 1, 0 => some 2 | 1, 1 => some 3 | 1, 2 => some 0 | 1, 3 => some 1
  | 2, 0 => some 3 | 2, 1 => some 0 | 2, 2 => some 1 | 2, 3 => some 2
  | 3, 0 => some 1 | 3, 1 => some 2 | 3, 2 => some 3 | 3, 3 => none

/-- State `q₁` of Worked Example 1, placing digit `1` (`0`) in cell `(3, 3)`. -/
def sudokuEx1Q1 : SudokuState :=
  Function.update sudokuEx1P 3 (Function.update (sudokuEx1P 3) 3 (some 0))

/-- State `q₂` of Worked Example 1, placing digit `2` (`1`) in cell `(3, 3)`. -/
def sudokuEx1Q2 : SudokuState :=
  Function.update sudokuEx1P 3 (Function.update (sudokuEx1P 3) 3 (some 1))

/-- State `q₃` of Worked Example 1, placing digit `3` (`2`) in cell `(3, 3)`. -/
def sudokuEx1Q3 : SudokuState :=
  Function.update sudokuEx1P 3 (Function.update (sudokuEx1P 3) 3 (some 2))

/-- State `q₄` of Worked Example 1, placing digit `4` (`3`) in cell `(3, 3)`. -/
def sudokuEx1Q4 : SudokuState :=
  Function.update sudokuEx1P 3 (Function.update (sudokuEx1P 3) 3 (some 3))

/-- The board `sudokuEx1P` is legal. -/
theorem sudokuEx1P_isLegal : sudokuEx1P.IsLegal := by decide

/-- The completed board `sudokuEx1Q1` is legal. -/
theorem sudokuEx1Q1_isLegal : sudokuEx1Q1.IsLegal := by decide

/-- The board `sudokuEx1Q2` (placing digit `2`) is illegal. -/
theorem sudokuEx1Q2_not_isLegal : ¬ sudokuEx1Q2.IsLegal := by decide

/-- The board `sudokuEx1Q3` (placing digit `3`) is illegal. -/
theorem sudokuEx1Q3_not_isLegal : ¬ sudokuEx1Q3.IsLegal := by decide

/-- The board `sudokuEx1Q4` (placing digit `4`) is illegal. -/
theorem sudokuEx1Q4_not_isLegal : ¬ sudokuEx1Q4.IsLegal := by decide

/-- The states accessible from `sudokuEx1P` are precisely `q₁, q₂, q₃, q₄`. -/
theorem sudokuEx1_accessible_all (q : SudokuState) :
    sudokuEx1P.Accessible q ↔
      q = sudokuEx1Q1 ∨ q = sudokuEx1Q2 ∨ q = sudokuEx1Q3 ∨ q = sudokuEx1Q4 := by
  constructor
  · rintro ⟨r, c, v, hnone, rfl⟩
    have hrc : r = 3 ∧ c = 3 := by
      revert r c hnone
      decide
    rcases hrc with ⟨rfl, rfl⟩
    fin_cases v
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨3, 3, 0, rfl, rfl⟩
    · exact ⟨3, 3, 1, rfl, rfl⟩
    · exact ⟨3, 3, 2, rfl, rfl⟩
    · exact ⟨3, 3, 3, rfl, rfl⟩

/-- The completed board `sudokuEx1Q1` has no accessible successor states. -/
theorem sudokuEx1Q1_no_accessible : ∀ q, ¬ sudokuEx1Q1.Accessible q :=
  SudokuState.isComplete_iff_no_accessible.mp (SudokuState.isComplete_iff.mpr (by decide))

/-- None of the illegal states `q₂, q₃, q₄` has a winning strategy in `sudokuArena` from `∅`. -/
theorem sudokuEx1Q_illegal_no_winningStrategy :
    ¬ HasWinningStrategy sudokuArena ∅ sudokuEx1Q2 ∧
    ¬ HasWinningStrategy sudokuArena ∅ sudokuEx1Q3 ∧
    ¬ HasWinningStrategy sudokuArena ∅ sudokuEx1Q4 :=
  ⟨not_hasWinningStrategy_of_not_isLegal sudokuEx1Q2_not_isLegal,
   not_hasWinningStrategy_of_not_isLegal sudokuEx1Q3_not_isLegal,
   not_hasWinningStrategy_of_not_isLegal sudokuEx1Q4_not_isLegal⟩

/-- The two-state chain `p → q₁` of Worked Example 1. -/
def sudokuEx1Chain : Fin 2 → SudokuState | 0 => sudokuEx1P | 1 => sudokuEx1Q1

private lemma sudokuEx1Chain_step (i : Fin 1) :
    AtomicTree.mk (sudokuEx1Chain i.castSucc) {AtomicTree.leaf (sudokuEx1Chain i.succ)} ∈
      sudokuArena := by
  fin_cases i
  exact sudokuArena_mk_mem sudokuEx1P_isLegal
    ((sudokuEx1_accessible_all sudokuEx1Q1).mpr (Or.inl rfl))

/-- Exact winning play body of Worked Example 1 (after initial `O?p`):
`P?p, O?q₁, P?q₁, O!q₁, P!q₁, O!p, P!p`. -/
noncomputable def sudokuEx1Play : List (Step SudokuState) := chainFullPlay sudokuEx1Chain

/-- `sudokuEx1Play` matches the move trace `P?p, O?q₁, P?q₁, O!q₁, P!q₁, O!p, P!p`. -/
theorem sudokuEx1Play_trace :
    sudokuEx1Play.map (fun s ↦ (s.move.player, s.move.kind, s.move.label)) =
      [(.P, .question, sudokuEx1P), (.O, .question, sudokuEx1Q1), (.P, .question, sudokuEx1Q1),
       (.O, .answer, sudokuEx1Q1), (.P, .answer, sudokuEx1Q1), (.O, .answer, sudokuEx1P),
       (.P, .answer, sudokuEx1P)] := by
  have hr : List.range 7 = [0, 1, 2, 3, 4, 5, 6] := rfl
  simp [sudokuEx1Play, chainFullPlay, chainBody, hr, chainStep, sudokuEx1Chain]

/-- `sudokuEx1Play` is a valid play in `sudokuArena` for initial question `sudokuEx1P`. -/
theorem sudokuEx1Play_isPlay : IsPlay sudokuArena sudokuEx1P [] sudokuEx1Play :=
  chainFullPlay_isPlay sudokuEx1Chain_step
    (sudokuArena_leaf_mem sudokuEx1Q1_isLegal sudokuEx1Q1_no_accessible)

/-- `sudokuEx1Play` contains Proponent's answer to the initial question. -/
theorem sudokuEx1Play_hasInitialAnswer : HasInitialAnswer sudokuEx1Play :=
  chainFullPlay_hasInitialAnswer sudokuEx1Chain

/-- Proponent has a winning strategy for `sudokuEx1P` in `sudokuArena` from `∅`. -/
theorem sudokuEx1_hasWinningStrategy : HasWinningStrategy sudokuArena ∅ sudokuEx1P :=
  hasWinningStrategy_of_single_child_chain sudokuEx1Chain sudokuEx1Chain_step
    (sudokuArena_leaf_mem sudokuEx1Q1_isLegal sudokuEx1Q1_no_accessible)

/-! ### Worked Example 2 (Section 4, lines 602–639) -/

/-- Initial state `p` of Worked Example 2 (`1 2 3 4 / 3 4 1 2 / 4 1 2 3 / _ _ 4 _`). -/
def sudokuEx2P : SudokuState
  | 0, 0 => some 0 | 0, 1 => some 1 | 0, 2 => some 2 | 0, 3 => some 3
  | 1, 0 => some 2 | 1, 1 => some 3 | 1, 2 => some 0 | 1, 3 => some 1
  | 2, 0 => some 3 | 2, 1 => some 0 | 2, 2 => some 1 | 2, 3 => some 2
  | 3, 0 => none   | 3, 1 => none   | 3, 2 => some 3 | 3, 3 => none

/-- Intermediate state `q` of Worked Example 2, placing digit `2` (`1`) at cell `(3, 0)`. -/
def sudokuEx2Q : SudokuState :=
  Function.update sudokuEx2P 3 (Function.update (sudokuEx2P 3) 0 (some 1))

/-- Intermediate state `r` of Worked Example 2, placing digit `3` (`2`) at cell `(3, 1)`. -/
def sudokuEx2R : SudokuState :=
  Function.update sudokuEx2Q 3 (Function.update (sudokuEx2Q 3) 1 (some 2))

/-- Final state `s` of Worked Example 2, placing digit `1` (`0`) at cell `(3, 3)`. -/
def sudokuEx2S : SudokuState :=
  Function.update sudokuEx2R 3 (Function.update (sudokuEx2R 3) 3 (some 0))

/-- State `r` of Worked Example 2 coincides with state `p` of Worked Example 1. -/
theorem sudokuEx2R_eq_sudokuEx1P : sudokuEx2R = sudokuEx1P := by
  funext r c
  revert r c
  decide

/-- State `s` of Worked Example 2 coincides with state `q₁` of Worked Example 1. -/
theorem sudokuEx2S_eq_sudokuEx1Q1 : sudokuEx2S = sudokuEx1Q1 := by
  funext r c
  revert r c
  decide

/-- The initial state `sudokuEx2P` is legal. -/
theorem sudokuEx2P_isLegal : sudokuEx2P.IsLegal := by decide

/-- The intermediate state `sudokuEx2Q` is legal. -/
theorem sudokuEx2Q_isLegal : sudokuEx2Q.IsLegal := by decide

/-- The intermediate state `sudokuEx2R` is legal. -/
theorem sudokuEx2R_isLegal : sudokuEx2R.IsLegal := by
  rw [sudokuEx2R_eq_sudokuEx1P]; exact sudokuEx1P_isLegal

/-- The final state `sudokuEx2S` is legal. -/
theorem sudokuEx2S_isLegal : sudokuEx2S.IsLegal := by
  rw [sudokuEx2S_eq_sudokuEx1Q1]; exact sudokuEx1Q1_isLegal

/-- State `q` is accessible from `p` in Worked Example 2. -/
theorem sudokuEx2_accessible_pq : sudokuEx2P.Accessible sudokuEx2Q := ⟨3, 0, 1, rfl, rfl⟩

/-- State `r` is accessible from `q` in Worked Example 2. -/
theorem sudokuEx2_accessible_qr : sudokuEx2Q.Accessible sudokuEx2R := ⟨3, 1, 2, rfl, rfl⟩

/-- State `s` is accessible from `r` in Worked Example 2. -/
theorem sudokuEx2_accessible_rs : sudokuEx2R.Accessible sudokuEx2S := ⟨3, 3, 0, rfl, rfl⟩

/-- The final state `sudokuEx2S` has no accessible successor states. -/
theorem sudokuEx2S_no_accessible : ∀ q, ¬ sudokuEx2S.Accessible q := by
  rw [sudokuEx2S_eq_sudokuEx1Q1]; exact sudokuEx1Q1_no_accessible

/-- The four-state chain `p → q → r → s` of Worked Example 2. -/
def sudokuEx2Chain : Fin 4 → SudokuState
  | 0 => sudokuEx2P | 1 => sudokuEx2Q | 2 => sudokuEx2R | 3 => sudokuEx2S

private lemma sudokuEx2Chain_step (i : Fin 3) :
    AtomicTree.mk (sudokuEx2Chain i.castSucc) {AtomicTree.leaf (sudokuEx2Chain i.succ)} ∈
      sudokuArena := by
  fin_cases i
  · exact sudokuArena_mk_mem sudokuEx2P_isLegal sudokuEx2_accessible_pq
  · exact sudokuArena_mk_mem sudokuEx2Q_isLegal sudokuEx2_accessible_qr
  · exact sudokuArena_mk_mem sudokuEx2R_isLegal sudokuEx2_accessible_rs

/-- Exact winning play body of Worked Example 2 (after initial `O?p`):
`P?p, O?q, P?q, O?r, P?r, O?s, P?s, O!s, P!s, O!r, P!r, O!q, P!q, O!p, P!p`. -/
noncomputable def sudokuEx2Play : List (Step SudokuState) := chainFullPlay sudokuEx2Chain

/-- `sudokuEx2Play` matches the move trace
`P?p, O?q, P?q, O?r, P?r, O?s, P?s, O!s, P!s, O!r, P!r, O!q, P!q, O!p, P!p`. -/
theorem sudokuEx2Play_trace :
    sudokuEx2Play.map (fun s ↦ (s.move.player, s.move.kind, s.move.label)) =
      [(.P, .question, sudokuEx2P), (.O, .question, sudokuEx2Q), (.P, .question, sudokuEx2Q),
       (.O, .question, sudokuEx2R), (.P, .question, sudokuEx2R), (.O, .question, sudokuEx2S),
       (.P, .question, sudokuEx2S), (.O, .answer, sudokuEx2S), (.P, .answer, sudokuEx2S),
       (.O, .answer, sudokuEx2R), (.P, .answer, sudokuEx2R), (.O, .answer, sudokuEx2Q),
       (.P, .answer, sudokuEx2Q), (.O, .answer, sudokuEx2P), (.P, .answer, sudokuEx2P)] := by
  have hr : List.range 15 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] := rfl
  simp [sudokuEx2Play, chainFullPlay, chainBody, hr, chainStep, sudokuEx2Chain]

/-- `sudokuEx2Play` is a valid play in `sudokuArena` for initial question `sudokuEx2P`. -/
theorem sudokuEx2Play_isPlay : IsPlay sudokuArena sudokuEx2P [] sudokuEx2Play :=
  chainFullPlay_isPlay sudokuEx2Chain_step
    (sudokuArena_leaf_mem sudokuEx2S_isLegal sudokuEx2S_no_accessible)

/-- `sudokuEx2Play` contains Proponent's answer to the initial question. -/
theorem sudokuEx2Play_hasInitialAnswer : HasInitialAnswer sudokuEx2Play :=
  chainFullPlay_hasInitialAnswer sudokuEx2Chain

/-- Proponent has a winning strategy for `sudokuEx2P` in `sudokuArena` from `∅`. -/
theorem sudokuEx2_hasWinningStrategy : HasWinningStrategy sudokuArena ∅ sudokuEx2P :=
  hasWinningStrategy_of_single_child_chain sudokuEx2Chain sudokuEx2Chain_step
    (sudokuArena_leaf_mem sudokuEx2S_isLegal sudokuEx2S_no_accessible)

end Papers.arxiv_2607_13855
