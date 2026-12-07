module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shravan Luckraz, "Time Structure in
   Infinite Extensive Games", arXiv:2606.26582 (v3), https://arxiv.org/abs/2606.26582v3. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_26582.Defs
public import PaperLib.Combinatorics.Digraph.Acyclic

import Papers.arxiv_2606_26582.QuotientTimeStructure

/-!
# Extensive-Form Game Figure Counterexamples

Formalization of the three TikZ extensive-form game counterexamples from Shravan Luckraz, "Time
Structure in Infinite
Extensive Games" (`arXiv:2606.26582v3`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `\label{fig:trees2}`: `Fig2Action`, `Fig2Info`, `fig2DecisionHistories`, `figTrees2Game`,
  together with its adjacency, `symRel`, `PerfectRecall`, weak time-structure, and non-strong
  time-structure results.
- `\label{fig:trees3}`: `Fig3Action`, `Fig3Info`, `fig3DecisionHistories`, `figTrees3Game`,
  together with `figTrees3Game_perfectRecall`, orientedness, 4-cycle, and absence of weak/strong
  time structures.
- `\label{fig:trees}`: `FigTreesAction`, `FigTreesInfo`, `figTreesDecisionHistories`,
  `figTreesGame`, contrasting the non-existence of weak/strong time structures on
  `figTreesGame.immediateInfoDigraph` against the existence of a weak time structure (with
  self-loop at `1.1`) on `figTreesGame.infoDigraph`.
-/

public section

namespace Papers.arxiv_2606_26582

section ExtensiveGameHelpers

private def listPrefixes {α : Type*} : List α → List (List α)
  | [] => [[]]
  | x :: xs => [] :: (listPrefixes xs).map (x :: ·)

private lemma mem_listPrefixes_of_prefix {α : Type*} {l₁ l₂ : List α} (h : l₁ <+: l₂) :
    l₁ ∈ listPrefixes l₂ := by
  induction l₂ generalizing l₁ with
  | nil => rw [List.prefix_nil] at h; subst h; simp [listPrefixes]
  | cons x xs ih =>
    cases l₁ with
    | nil => simp [listPrefixes]
    | cons y ys =>
      rw [List.cons_prefix_cons] at h; rcases h with ⟨rfl, hpre⟩
      simp only [listPrefixes, List.mem_cons, List.mem_map]
      exact Or.inr ⟨ys, ih hpre, rfl⟩

private lemma prefix_closed_of_all_prefixes {α : Type*} [DecidableEq α]
    (L : List (List α)) (hall : L.all (fun x ↦ (listPrefixes x).all (· ∈ L)) = true) :
    ∀ h₁ h₂ : List α, h₂ ∈ L → h₁ <+: h₂ → h₁ ∈ L := by
  intro h₁ h₂ h₂m hpre
  rw [List.all_eq_true] at hall
  have hp := hall h₂ h₂m
  rw [List.all_eq_true] at hp
  simpa using hp h₁ (mem_listPrefixes_of_prefix hpre)

private def isPrefixBool {α : Type*} [DecidableEq α] : List α → List α → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => decide (x = y) && isPrefixBool xs ys

private lemma isPrefixBool_eq_true_iff {α : Type*} [DecidableEq α] (l₁ l₂ : List α) :
    isPrefixBool l₁ l₂ = true ↔ l₁ <+: l₂ := by
  induction l₁ generalizing l₂ with
  | nil => simp [isPrefixBool]
  | cons x xs ih =>
    cases l₂ with
    | nil => simp [isPrefixBool]
    | cons y ys =>
      simp only [isPrefixBool, Bool.and_eq_true, decide_eq_true_eq, ih, List.cons_prefix_cons]

private def evalPlayerPrefixExpAux {A P ι : Type*} [DecidableEq P]
    (playerOf : List A → Option P) (infoOf : List A → ι) (p : P) :
    List A → List (ι × A)
  | [] => []
  | a :: r =>
    let prev := evalPlayerPrefixExpAux playerOf infoOf p r
    match playerOf r.reverse with
    | some q => if q = p then (infoOf r.reverse, a) :: prev else prev
    | none => prev

private def evalPlayerPrefixExp {A P ι : Type*} [DecidableEq P]
    (playerOf : List A → Option P) (infoOf : List A → ι) (p : P) (h : List A) :
    List (ι × A) :=
  evalPlayerPrefixExpAux playerOf infoOf p h.reverse

private lemma evalPlayerPrefixExp_append_singleton {A P ι : Type*} [DecidableEq P]
    (playerOf : List A → Option P) (infoOf : List A → ι) (p : P) (h : List A) (a : A) :
    evalPlayerPrefixExp playerOf infoOf p (h ++ [a]) =
      match playerOf h with
      | some q => if q = p then (infoOf h, a) :: evalPlayerPrefixExp playerOf infoOf p h
          else evalPlayerPrefixExp playerOf infoOf p h
      | none => evalPlayerPrefixExp playerOf infoOf p h := by
  change evalPlayerPrefixExpAux playerOf infoOf p (h ++ [a]).reverse = _
  rw [List.reverse_append, List.reverse_singleton, List.singleton_append, evalPlayerPrefixExpAux,
    List.reverse_reverse]
  rfl

private lemma playerPrefixExp_eq_eval {A P ι : Type*} [DecidableEq P]
    (G : ExtensiveGame A P ι) (p : P) (h : List A) :
    G.playerPrefixExp p h = evalPlayerPrefixExp G.playerOf G.infoOf p h := by
  induction h using List.reverseRecOn with
  | nil => exact ExtensiveGame.playerPrefixExp_nil G p
  | append_singleton h a ih =>
    rw [ExtensiveGame.playerPrefixExp_append_singleton, evalPlayerPrefixExp_append_singleton, ih]
    cases G.playerOf h <;> rfl

private lemma infoDigraph_adj_iff_any {A P ι : Type*} [DecidableEq A] [DecidableEq ι]
    (G : ExtensiveGame A P ι) (L : List (List A)) (infoOf : List A → ι)
    (hdec : ∀ h, G.isDecision h ↔ h ∈ L) (hinfo : ∀ h, G.infoOf h = infoOf h) (i j : ι) :
    G.infoDigraph.Adj i j ↔
      L.any (fun h₁ ↦ L.any (fun h₂ ↦
        decide (infoOf h₁ = i) && decide (infoOf h₂ = j) &&
          isPrefixBool h₁ h₂ && decide (h₁ ≠ h₂))) = true := by
  rw [ExtensiveGame.infoDigraph_adj]
  simp only [ExtensiveGame.mem_infoSet_iff, hdec, hinfo, List.any_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, isPrefixBool_eq_true_iff]
  exact ⟨fun ⟨h₁, h₂, ⟨m₁, e₁⟩, ⟨m₂, e₂⟩, p, n⟩ ↦ ⟨h₁, m₁, h₂, m₂, ⟨⟨⟨e₁, e₂⟩, p⟩, n⟩⟩,
    fun ⟨h₁, m₁, h₂, m₂, ⟨⟨⟨e₁, e₂⟩, p⟩, n⟩⟩ ↦ ⟨h₁, h₂, ⟨m₁, e₁⟩, ⟨m₂, e₂⟩, p, n⟩⟩

private lemma symRel_iff_eq_of_antisymm_adj {V : Type*} {D : Digraph V}
    (h : ∀ u v : V, D.Adj u v → D.Adj v u → u = v) {u v : V} :
    symRel D u v ↔ u = v := by
  constructor
  · intro huv
    rw [symRel_iff] at huv
    induction huv with
    | rel a b hab =>
      rw [symGen_iff] at hab
      rcases hab with rfl | ⟨h₁, h₂⟩
      · rfl
      · exact h a b h₁ h₂
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · rintro rfl
    exact symRel_refl D u

end ExtensiveGameHelpers

section FigTrees2Counterexample

/-- Action alphabet for `figTrees2Game`: chance moves (`cL`, `cR`),
Player I actions (`T`, `B`), and Player II actions (`l`, `r`). -/
inductive Fig2Action : Type
  | cL | cR | T | B | l | r
  deriving DecidableEq, Repr

/-- Information set indices for `figTrees2Game`: the root chance node
`chance`, Player I's information set `I`, and Player II's information set `II`. -/
inductive Fig2Info : Type
  | chance | I | II
  deriving DecidableEq, Repr

/-- The five decision histories of `figTrees2Game`. -/
def fig2DecisionHistories : List (List Fig2Action) :=
  [[], [.cL], [.cR], [.cL, .B], [.cR, .l]]

private def fig2PlayerOf : List Fig2Action → Option (Fin 2)
  | [] => none
  | [.cL] | [.cR, .l] => some 0
  | [.cR] | [.cL, .B] => some 1
  | _ => none

private def fig2InfoOf : List Fig2Action → Fig2Info
  | [] => .chance
  | [.cL] | [.cR, .l] => .I
  | [.cR] | [.cL, .B] => .II
  | _ => .chance

/-- Extensive-form game formalizing Figure `\label{fig:trees2}`: a chance move followed by
interleaved two-node information sets `I` and `II`. -/
def figTrees2Game : ExtensiveGame Fig2Action (Fin 2) Fig2Info where
  isDecision h := h ∈ fig2DecisionHistories
  prefix_closed := prefix_closed_of_all_prefixes fig2DecisionHistories (by decide)
  playerOf := fig2PlayerOf
  infoOf := fig2InfoOf
  info_nonempty := by
    intro i; cases i
    · exact ⟨[], by decide, rfl⟩
    · exact ⟨[.cL], by decide, rfl⟩
    · exact ⟨[.cR], by decide, rfl⟩
  same_player := by
    intro h₁ h₂ h₁m h₂m hinfo
    exact (by decide : ∀ h₁ ∈ fig2DecisionHistories, ∀ h₂ ∈ fig2DecisionHistories,
      fig2InfoOf h₁ = fig2InfoOf h₂ → fig2PlayerOf h₁ = fig2PlayerOf h₂) h₁ h₁m h₂ h₂m hinfo

/-- Characterization of decision histories in `figTrees2Game`. -/
@[simp]
lemma figTrees2Game_isDecision_iff {h : List Fig2Action} :
    figTrees2Game.isDecision h ↔ h ∈ fig2DecisionHistories :=
  Iff.rfl

/-- Exact characterization of adjacency in `figTrees2Game.infoDigraph`. -/
theorem figTrees2Game_infoDigraph_adj_iff (i j : Fig2Info) :
    figTrees2Game.infoDigraph.Adj i j ↔
      (i = .chance ∧ (j = .I ∨ j = .II)) ∨ (i = .I ∧ j = .II) ∨ (i = .II ∧ j = .I) := by
  rw [infoDigraph_adj_iff_any figTrees2Game fig2DecisionHistories fig2InfoOf
    (fun _ ↦ figTrees2Game_isDecision_iff) (fun _ ↦ rfl) i j]
  cases i <;> cases j <;> decide

/-- In `figTrees2Game.infoDigraph`, both `(I, II)` and `(II, I)` are directed edges. -/
theorem figTrees2Game_infoDigraph_two_cycle :
    figTrees2Game.infoDigraph.Adj .I .II ∧ figTrees2Game.infoDigraph.Adj .II .I := by
  simp only [figTrees2Game_infoDigraph_adj_iff]; decide

/-- `figTrees2Game` does not admit a strong time structure. -/
theorem figTrees2Game_not_exists_isStrongTimeStructure :
    ¬ ∃ f : Fig2Info → ℝ, IsStrongTimeStructure figTrees2Game.infoDigraph f := by
  rintro ⟨f, hf⟩
  have hstr := isStrongTimeStructure_iff.mp hf
  exact lt_asymm (hstr figTrees2Game_infoDigraph_two_cycle.1)
    (hstr figTrees2Game_infoDigraph_two_cycle.2)

/-- Information sets `I` and `II` collapse into a single `symRel`-class in
`figTrees2Game.infoDigraph`. -/
theorem figTrees2Game_symRel_I_II :
    symRel figTrees2Game.infoDigraph .I .II :=
  symRel_of_adj_symm figTrees2Game_infoDigraph_two_cycle.1 figTrees2Game_infoDigraph_two_cycle.2

/-- Exact characterization of `symRel` on `figTrees2Game.infoDigraph`. -/
theorem figTrees2Game_symRel_iff (i j : Fig2Info) :
    symRel figTrees2Game.infoDigraph i j ↔
      i = j ∨ (i = .I ∧ j = .II) ∨ (i = .II ∧ j = .I) := by
  constructor
  · intro h
    rw [symRel_iff] at h
    induction h with
    | rel a b hab =>
      rw [symGen_iff] at hab
      rcases hab with rfl | ⟨h₁, h₂⟩
      · exact Or.inl rfl
      · rw [figTrees2Game_infoDigraph_adj_iff] at h₁ h₂
        cases a <;> cases b <;> simp_all
    | refl _ => exact Or.inl rfl
    | symm _ _ _ ih =>
      rcases ih with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    | trans _ _ _ _ _ ih₁ ih₂ =>
      rcases ih₁ with heq₁ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · subst heq₁; exact ih₂
      · rcases ih₂ with heq₂ | ⟨h₁, _⟩ | ⟨_, h₂⟩
        · exact Or.inr (Or.inl ⟨rfl, heq₂.symm⟩)
        · cases h₁
        · exact Or.inl h₂.symm
      · rcases ih₂ with heq₂ | ⟨_, h₂⟩ | ⟨h₁, _⟩
        · exact Or.inr (Or.inr ⟨rfl, heq₂.symm⟩)
        · exact Or.inl h₂.symm
        · cases h₁
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact symRel_refl _ _
    · exact figTrees2Game_symRel_I_II
    · exact symRel_symm figTrees2Game_symRel_I_II

/-- `figTrees2Game` admits a weak time structure (`chance ↦ 0`, `I ↦ 1`, `II ↦ 1`). -/
theorem figTrees2Game_exists_isWeakTimeStructure :
    ∃ f : Fig2Info → ℝ, IsWeakTimeStructure figTrees2Game.infoDigraph f := by
  let f : Fig2Info → ℝ
    | .chance => 0
    | .I => 1
    | .II => 1
  refine ⟨f, isWeakTimeStructure_iff.mpr ⟨fun u v huv ↦ ?_, fun u v hne huv ↦ ?_⟩⟩
  · rw [figTrees2Game_infoDigraph_adj_iff] at huv
    cases u <;> cases v <;> simp only [f] <;>
      first | (norm_num; done) | exact absurd huv (by decide)
  · rw [figTrees2Game_infoDigraph_adj_iff] at huv
    cases u <;> cases v <;> simp only [f] <;>
      first
      | (norm_num; done)
      | exact absurd huv (by decide)
      | exact (hne (SymQuot.sound figTrees2Game_symRel_I_II)).elim
      | exact (hne (SymQuot.sound (symRel_symm figTrees2Game_symRel_I_II))).elim

/-- `SymQuot figTrees2Game.infoDigraph` is acyclic. -/
theorem figTrees2Game_symQuot_isAcyclic :
    SymQuot.IsAcyclic figTrees2Game.infoDigraph := by
  obtain ⟨f, hf⟩ := figTrees2Game_exists_isWeakTimeStructure
  exact hf.symQuot_isAcyclic

/-- `figTrees2Game` also satisfies perfect recall. -/
theorem figTrees2Game_perfectRecall : figTrees2Game.PerfectRecall := by
  rw [ExtensiveGame.perfectRecall_iff]
  intro p h₁ h₂ h₁m h₂m hp hinfo
  rw [figTrees2Game_isDecision_iff] at h₁m h₂m
  rw [playerPrefixExp_eq_eval, playerPrefixExp_eq_eval]
  exact (by decide : ∀ p : Fin 2, ∀ h₁ ∈ fig2DecisionHistories, ∀ h₂ ∈ fig2DecisionHistories,
    fig2PlayerOf h₁ = some p → fig2InfoOf h₁ = fig2InfoOf h₂ →
    evalPlayerPrefixExp fig2PlayerOf fig2InfoOf p h₁ =
      evalPlayerPrefixExp fig2PlayerOf fig2InfoOf p h₂) p h₁ h₁m h₂ h₂m hp hinfo

end FigTrees2Counterexample

section FigTrees3Counterexample

/-- Action alphabet for `figTrees3Game`, matching every edge label in the
TikZ extensive-form diagram. -/
inductive Fig3Action : Type
  | a1 | b1 | a2 | b2 | a1' | b1' | a2' | b2' | a1'' | b1'' | a2'' | b2''
  deriving DecidableEq, Repr

/-- The six information sets of `figTrees3Game`: `1.1`, `2.1`, `1.2`,
`2.3`, `1.3`, and `2.2`. -/
inductive Fig3Info : Type
  | i11 | i21 | i12 | i23 | i13 | i22
  deriving DecidableEq, Repr

/-- The eleven decision histories of `figTrees3Game`. -/
def fig3DecisionHistories : List (List Fig3Action) :=
  [ [], [.a1], [.b1], [.a1, .a2], [.b1, .a2, .a1''],
    [.a1, .b2], [.a1, .a2, .b2'], [.b1, .b2], [.a1, .b2, .b1'],
    [.b1, .a2], [.b1, .b2, .b2''] ]

private def fig3PlayerOf : List Fig3Action → Option (Fin 2)
  | [] | [.a1, .b2] | [.a1, .a2, .b2'] | [.b1, .a2] | [.b1, .b2, .b2''] => some 0
  | [.a1] | [.b1] | [.a1, .a2] | [.b1, .a2, .a1''] | [.b1, .b2] | [.a1, .b2, .b1'] => some 1
  | _ => none

private def fig3InfoOf : List Fig3Action → Fig3Info
  | [] => .i11
  | [.a1] | [.b1] => .i21
  | [.a1, .a2] | [.b1, .a2, .a1''] => .i22
  | [.a1, .b2] | [.a1, .a2, .b2'] => .i12
  | [.b1, .b2] | [.a1, .b2, .b1'] => .i23
  | [.b1, .a2] | [.b1, .b2, .b2''] => .i13
  | _ => .i11

/-- Extensive-form game formalizing Figure `\label{fig:trees3}`: a two-player perfect-recall
game whose informational digraph contains a directed 4-cycle `2.2 → 1.2 → 2.3 → 1.3 → 2.2` and
no 2-cycles or self-loops. -/
def figTrees3Game : ExtensiveGame Fig3Action (Fin 2) Fig3Info where
  isDecision h := h ∈ fig3DecisionHistories
  prefix_closed := prefix_closed_of_all_prefixes fig3DecisionHistories (by decide)
  playerOf := fig3PlayerOf
  infoOf := fig3InfoOf
  info_nonempty := by
    intro i; cases i
    · exact ⟨[], by decide, rfl⟩
    · exact ⟨[.a1], by decide, rfl⟩
    · exact ⟨[.a1, .b2], by decide, rfl⟩
    · exact ⟨[.b1, .b2], by decide, rfl⟩
    · exact ⟨[.b1, .a2], by decide, rfl⟩
    · exact ⟨[.a1, .a2], by decide, rfl⟩
  same_player := by
    intro h₁ h₂ h₁m h₂m hinfo
    exact (by decide : ∀ h₁ ∈ fig3DecisionHistories, ∀ h₂ ∈ fig3DecisionHistories,
      fig3InfoOf h₁ = fig3InfoOf h₂ → fig3PlayerOf h₁ = fig3PlayerOf h₂) h₁ h₁m h₂ h₂m hinfo

/-- Characterization of decision histories in `figTrees3Game`. -/
@[simp]
lemma figTrees3Game_isDecision_iff {h : List Fig3Action} :
    figTrees3Game.isDecision h ↔ h ∈ fig3DecisionHistories :=
  Iff.rfl

/-- `figTrees3Game` satisfies perfect recall. -/
theorem figTrees3Game_perfectRecall : figTrees3Game.PerfectRecall := by
  rw [ExtensiveGame.perfectRecall_iff]
  intro p h₁ h₂ h₁m h₂m hp hinfo
  rw [figTrees3Game_isDecision_iff] at h₁m h₂m
  rw [playerPrefixExp_eq_eval, playerPrefixExp_eq_eval]
  exact (by decide : ∀ p : Fin 2, ∀ h₁ ∈ fig3DecisionHistories, ∀ h₂ ∈ fig3DecisionHistories,
    fig3PlayerOf h₁ = some p → fig3InfoOf h₁ = fig3InfoOf h₂ →
    evalPlayerPrefixExp fig3PlayerOf fig3InfoOf p h₁ =
      evalPlayerPrefixExp fig3PlayerOf fig3InfoOf p h₂) p h₁ h₁m h₂ h₂m hp hinfo

/-- Exact adjacency characterization for `figTrees3Game.infoDigraph`. -/
theorem figTrees3Game_infoDigraph_adj_iff (i j : Fig3Info) :
    figTrees3Game.infoDigraph.Adj i j ↔
      (i = .i11 ∧ j ≠ .i11) ∨
      (i = .i21 ∧ (j = .i12 ∨ j = .i23 ∨ j = .i13 ∨ j = .i22)) ∨
      (i = .i22 ∧ j = .i12) ∨ (i = .i12 ∧ j = .i23) ∨
      (i = .i23 ∧ j = .i13) ∨ (i = .i13 ∧ j = .i22) := by
  rw [infoDigraph_adj_iff_any figTrees3Game fig3DecisionHistories fig3InfoOf
    (fun _ ↦ figTrees3Game_isDecision_iff) (fun _ ↦ rfl) i j]
  cases i <;> cases j <;> decide

/-- `figTrees3Game.infoDigraph` has no self-loops. -/
theorem figTrees3Game_infoDigraph_isLoopless :
    figTrees3Game.infoDigraph.IsLoopless := by
  rw [Digraph.isLoopless_iff]
  intro i
  rw [figTrees3Game_infoDigraph_adj_iff]
  cases i <;> decide

/-- `figTrees3Game.infoDigraph` is oriented (contains no symmetric 2-cycles). -/
theorem figTrees3Game_infoDigraph_isOriented :
    figTrees3Game.infoDigraph.IsOriented := by
  rw [Digraph.isOriented_iff]
  intro i j
  rw [figTrees3Game_infoDigraph_adj_iff, figTrees3Game_infoDigraph_adj_iff]
  cases i <;> cases j <;> decide

/-- `symRel` on `figTrees3Game.infoDigraph` reduces to equality. -/
theorem figTrees3Game_symRel_iff (i j : Fig3Info) :
    symRel figTrees3Game.infoDigraph i j ↔ i = j :=
  symRel_iff_eq_of_antisymm_adj fun _ _ huv hvu ↦
    (Digraph.isOriented_iff.mp figTrees3Game_infoDigraph_isOriented huv hvu).elim

/-- The directed 4-cycle `2.2 → 1.2 → 2.3 → 1.3 → 2.2` in `figTrees3Game.infoDigraph`. -/
theorem figTrees3Game_infoDigraph_four_cycle :
    figTrees3Game.infoDigraph.Adj .i22 .i12 ∧
      figTrees3Game.infoDigraph.Adj .i12 .i23 ∧
      figTrees3Game.infoDigraph.Adj .i23 .i13 ∧
      figTrees3Game.infoDigraph.Adj .i13 .i22 := by
  simp only [figTrees3Game_infoDigraph_adj_iff]; decide

/-- `SymQuot figTrees3Game.infoDigraph` is not acyclic. -/
theorem figTrees3Game_not_symQuot_isAcyclic :
    ¬ SymQuot.IsAcyclic figTrees3Game.infoDigraph := by
  intro hacyc
  rw [SymQuot.isAcyclic_iff_antisymm] at hacyc
  have hc := figTrees3Game_infoDigraph_four_cycle
  have hle₁ := SymQuot.le_of_adj hc.1
  have hle₂ := SymQuot.le_trans (SymQuot.le_of_adj hc.2.1)
    (SymQuot.le_trans (SymQuot.le_of_adj hc.2.2.1) (SymQuot.le_of_adj hc.2.2.2))
  have heq := hacyc _ _ hle₁ hle₂
  rw [SymQuot.mk_eq_mk_iff, figTrees3Game_symRel_iff] at heq
  cases heq

/-- `figTrees3Game` does not admit a weak time structure. -/
theorem figTrees3Game_not_exists_isWeakTimeStructure :
    ¬ ∃ f : Fig3Info → ℝ, IsWeakTimeStructure figTrees3Game.infoDigraph f := by
  rintro ⟨f, hf⟩
  exact figTrees3Game_not_symQuot_isAcyclic hf.symQuot_isAcyclic

/-- `figTrees3Game` does not admit a strong time structure. -/
theorem figTrees3Game_not_exists_isStrongTimeStructure :
    ¬ ∃ f : Fig3Info → ℝ, IsStrongTimeStructure figTrees3Game.infoDigraph f := by
  rintro ⟨f, hf⟩
  exact figTrees3Game_not_exists_isWeakTimeStructure
    ⟨f, isWeakTimeStructure_of_isStrongTimeStructure hf⟩

end FigTrees3Counterexample

section FigTreesCounterexample

/-- Action alphabet for `figTreesGame`. -/
inductive FigTreesAction : Type
  | a | b
  deriving DecidableEq, Repr

/-- The five information sets of `figTreesGame`: `0.1`, the left decision
singleton `Rleft`, `0.2`, `0.3`, and `1.1`. -/
inductive FigTreesInfo : Type
  | i01 | iRleft | i02 | i03 | i11
  deriving DecidableEq, Repr

/-- The six decision histories of `figTreesGame`: `Rtop = []`, `Rleft = [a]`, `Rright = [b]`,
`Rbottom = [b, b]`, `Ltop = [b, b, b]`, and `Lmid = [b, b, b, b]`. -/
def figTreesDecisionHistories : List (List FigTreesAction) :=
  [[], [.a], [.b], [.b, .b], [.b, .b, .b], [.b, .b, .b, .b]]

private def figTreesPlayerOf : List FigTreesAction → Option (Fin 2)
  | [] | [.a] | [.b, .b] | [.b, .b, .b] => some 0
  | [.b] | [.b, .b, .b, .b] => some 1
  | _ => none

private def figTreesInfoOf : List FigTreesAction → FigTreesInfo
  | [] => .i01
  | [.a] => .iRleft
  | [.b] | [.b, .b, .b, .b] => .i11
  | [.b, .b] => .i02
  | [.b, .b, .b] => .i03
  | _ => .i01

/-- Extensive-form game formalizing Figure `\label{fig:trees}`: an imperfect-recall game whose
immediate-step digraph contains the directed 3-cycle `0.3 → 1.1 → 0.2 → 0.3` and whose
proper-prefix informational digraph has self-ancestry `(1.1, 1.1)` and collapses
`{0.2, 0.3, 1.1}`. -/
def figTreesGame : ExtensiveGame FigTreesAction (Fin 2) FigTreesInfo where
  isDecision h := h ∈ figTreesDecisionHistories
  prefix_closed := prefix_closed_of_all_prefixes figTreesDecisionHistories (by decide)
  playerOf := figTreesPlayerOf
  infoOf := figTreesInfoOf
  info_nonempty := by
    intro i; cases i
    · exact ⟨[], by decide, rfl⟩
    · exact ⟨[.a], by decide, rfl⟩
    · exact ⟨[.b, .b], by decide, rfl⟩
    · exact ⟨[.b, .b, .b], by decide, rfl⟩
    · exact ⟨[.b], by decide, rfl⟩
  same_player := by
    intro h₁ h₂ h₁m h₂m hinfo
    exact (by decide : ∀ h₁ ∈ figTreesDecisionHistories, ∀ h₂ ∈ figTreesDecisionHistories,
      figTreesInfoOf h₁ = figTreesInfoOf h₂ →
      figTreesPlayerOf h₁ = figTreesPlayerOf h₂) h₁ h₁m h₂ h₂m hinfo

/-- Characterization of decision histories in `figTreesGame`. -/
@[simp]
lemma figTreesGame_isDecision_iff {h : List FigTreesAction} :
    figTreesGame.isDecision h ↔ h ∈ figTreesDecisionHistories :=
  Iff.rfl

/-- `figTreesGame` violates perfect recall at information set `1.1`: `[b]` and `[b, b, b, b]`
yield distinct experience sequences for player `1`. -/
theorem figTreesGame_not_perfectRecall : ¬ figTreesGame.PerfectRecall := by
  rw [ExtensiveGame.perfectRecall_iff]
  intro hpr
  have h1 : figTreesGame.isDecision [.b] := figTreesGame_isDecision_iff.mpr (by decide)
  have h2 : figTreesGame.isDecision [.b, .b, .b, .b] :=
    figTreesGame_isDecision_iff.mpr (by decide)
  have heq := hpr 1 [.b] [.b, .b, .b, .b] h1 h2 rfl rfl
  rw [playerPrefixExp_eq_eval, playerPrefixExp_eq_eval] at heq
  exact (by decide :
    evalPlayerPrefixExp figTreesPlayerOf figTreesInfoOf 1 [.b] ≠
      evalPlayerPrefixExp figTreesPlayerOf figTreesInfoOf 1 [.b, .b, .b, .b]) heq

/-- Exact adjacency characterization for `figTreesGame.immediateInfoDigraph`. -/
theorem figTreesGame_immediateInfoDigraph_adj_iff (i j : FigTreesInfo) :
    figTreesGame.immediateInfoDigraph.Adj i j ↔
      (i = .i01 ∧ (j = .iRleft ∨ j = .i11)) ∨
      (i = .i11 ∧ j = .i02) ∨ (i = .i02 ∧ j = .i03) ∨ (i = .i03 ∧ j = .i11) := by
  rw [ExtensiveGame.immediateInfoDigraph_adj]
  simp only [ExtensiveGame.mem_infoSet_iff, figTreesGame_isDecision_iff]
  change (∃ h act, (h ∈ figTreesDecisionHistories ∧ figTreesInfoOf h = i) ∧
      (h ++ [act] ∈ figTreesDecisionHistories ∧ figTreesInfoOf (h ++ [act]) = j)) ↔ _
  have hcomp :
      figTreesDecisionHistories.any (fun h ↦
        [FigTreesAction.a, FigTreesAction.b].any (fun act ↦
          decide (figTreesInfoOf h = i) &&
            decide (h ++ [act] ∈ figTreesDecisionHistories) &&
            decide (figTreesInfoOf (h ++ [act]) = j))) = true ↔
        (i = .i01 ∧ (j = .iRleft ∨ j = .i11)) ∨
        (i = .i11 ∧ j = .i02) ∨ (i = .i02 ∧ j = .i03) ∨ (i = .i03 ∧ j = .i11) := by
    cases i <;> cases j <;> decide
  rw [← hcomp, List.any_eq_true]
  simp only [List.any_eq_true, List.mem_cons, List.not_mem_nil, or_false,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h, act, ⟨hm, hi⟩, ⟨hm', hj⟩⟩
    exact ⟨h, hm, act, by cases act <;> simp, ⟨⟨hi, hm'⟩, hj⟩⟩
  · rintro ⟨h, hm, act, -, ⟨⟨hi, hm'⟩, hj⟩⟩
    exact ⟨h, act, ⟨hm, hi⟩, ⟨hm', hj⟩⟩

/-- In `figTreesGame.immediateInfoDigraph`, `0.3 → 1.1 → 0.2 → 0.3` is a directed 3-cycle. -/
theorem figTreesGame_immediateInfoDigraph_three_cycle :
    figTreesGame.immediateInfoDigraph.Adj .i03 .i11 ∧
      figTreesGame.immediateInfoDigraph.Adj .i11 .i02 ∧
      figTreesGame.immediateInfoDigraph.Adj .i02 .i03 := by
  simp only [figTreesGame_immediateInfoDigraph_adj_iff]; decide

/-- `figTreesGame.immediateInfoDigraph` has no symmetric pairs of distinct information sets. -/
theorem figTreesGame_immediateInfoDigraph_no_symm_pair (i j : FigTreesInfo) :
    figTreesGame.immediateInfoDigraph.Adj i j →
      figTreesGame.immediateInfoDigraph.Adj j i → i = j := by
  rw [figTreesGame_immediateInfoDigraph_adj_iff, figTreesGame_immediateInfoDigraph_adj_iff]
  cases i <;> cases j <;> decide

/-- `symRel` on `figTreesGame.immediateInfoDigraph` reduces to equality. -/
theorem figTreesGame_immediateInfoDigraph_symRel_iff (i j : FigTreesInfo) :
    symRel figTreesGame.immediateInfoDigraph i j ↔ i = j :=
  symRel_iff_eq_of_antisymm_adj figTreesGame_immediateInfoDigraph_no_symm_pair

/-- `SymQuot figTreesGame.immediateInfoDigraph` is not acyclic. -/
theorem figTreesGame_immediateInfoDigraph_not_symQuot_isAcyclic :
    ¬ SymQuot.IsAcyclic figTreesGame.immediateInfoDigraph := by
  intro hacyc
  rw [SymQuot.isAcyclic_iff_antisymm] at hacyc
  have hc := figTreesGame_immediateInfoDigraph_three_cycle
  have hle₁ := SymQuot.le_of_adj hc.1
  have hle₂ := SymQuot.le_trans (SymQuot.le_of_adj hc.2.1) (SymQuot.le_of_adj hc.2.2)
  have heq := hacyc _ _ hle₁ hle₂
  rw [SymQuot.mk_eq_mk_iff, figTreesGame_immediateInfoDigraph_symRel_iff] at heq
  cases heq

/-- `figTreesGame.immediateInfoDigraph` does not admit a weak time structure. -/
theorem figTreesGame_immediateInfoDigraph_not_exists_isWeakTimeStructure :
    ¬ ∃ f : FigTreesInfo → ℝ, IsWeakTimeStructure figTreesGame.immediateInfoDigraph f := by
  rintro ⟨f, hf⟩
  exact figTreesGame_immediateInfoDigraph_not_symQuot_isAcyclic hf.symQuot_isAcyclic

/-- `figTreesGame.immediateInfoDigraph` does not admit a strong time structure. -/
theorem figTreesGame_immediateInfoDigraph_not_exists_isStrongTimeStructure :
    ¬ ∃ f : FigTreesInfo → ℝ, IsStrongTimeStructure figTreesGame.immediateInfoDigraph f := by
  rintro ⟨f, hf⟩
  exact figTreesGame_immediateInfoDigraph_not_exists_isWeakTimeStructure
    ⟨f, isWeakTimeStructure_of_isStrongTimeStructure hf⟩

/-- Exact adjacency characterization for `figTreesGame.infoDigraph` (proper-prefix precedence). -/
theorem figTreesGame_infoDigraph_adj_iff (i j : FigTreesInfo) :
    figTreesGame.infoDigraph.Adj i j ↔
      (i = .i01 ∧ j ≠ .i01) ∨
      (i = .i11 ∧ (j = .i02 ∨ j = .i03 ∨ j = .i11)) ∨
      (i = .i02 ∧ (j = .i03 ∨ j = .i11)) ∨ (i = .i03 ∧ j = .i11) := by
  rw [infoDigraph_adj_iff_any figTreesGame figTreesDecisionHistories figTreesInfoOf
    (fun _ ↦ figTreesGame_isDecision_iff) (fun _ ↦ rfl) i j]
  cases i <;> cases j <;> decide

/-- Under proper-prefix precedence (`figTreesGame.infoDigraph`), `1.1` has a self-loop
(self-ancestry) via `[b] <+: [b, b, b, b]`. -/
theorem figTreesGame_infoDigraph_self_loop_i11 :
    figTreesGame.infoDigraph.Adj .i11 .i11 := by
  simp only [figTreesGame_infoDigraph_adj_iff]; decide

/-- Under proper-prefix precedence (`figTreesGame.infoDigraph`), `{0.2, 0.3, 1.1}` collapse into
a single `symRel`-equivalence class, while `0.1` and `Rleft` remain separate. -/
theorem figTreesGame_infoDigraph_symRel_collapse :
    symRel figTreesGame.infoDigraph .i02 .i11 ∧
      symRel figTreesGame.infoDigraph .i11 .i03 ∧
      symRel figTreesGame.infoDigraph .i02 .i03 := by
  have h02_11 : symRel figTreesGame.infoDigraph .i02 .i11 := by
    apply symRel_of_adj_symm <;> simp only [figTreesGame_infoDigraph_adj_iff] <;> decide
  have h11_03 : symRel figTreesGame.infoDigraph .i11 .i03 := by
    apply symRel_of_adj_symm <;> simp only [figTreesGame_infoDigraph_adj_iff] <;> decide
  exact ⟨h02_11, h11_03, symRel_trans h02_11 h11_03⟩

/-- Exact characterization of `symRel` on `figTreesGame.infoDigraph`. -/
theorem figTreesGame_infoDigraph_symRel_iff (i j : FigTreesInfo) :
    symRel figTreesGame.infoDigraph i j ↔
      i = j ∨ (i ≠ .i01 ∧ i ≠ .iRleft ∧ j ≠ .i01 ∧ j ≠ .iRleft) := by
  constructor
  · intro h
    rw [symRel_iff] at h
    induction h with
    | rel a b hab =>
      rw [symGen_iff] at hab
      rcases hab with rfl | ⟨h₁, h₂⟩
      · exact Or.inl rfl
      · rw [figTreesGame_infoDigraph_adj_iff] at h₁ h₂
        cases a <;> cases b <;> simp_all
    | refl _ => exact Or.inl rfl
    | symm _ _ _ ih =>
      rcases ih with rfl | ⟨ha1, ha2, hb1, hb2⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hb1, hb2, ha1, ha2⟩
    | trans _ _ _ _ _ ih₁ ih₂ =>
      rcases ih₁ with rfl | ⟨ha1, ha2, hb1, hb2⟩ <;>
        rcases ih₂ with rfl | ⟨hb1', hb2', hc1, hc2⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hb1', hb2', hc1, hc2⟩
      · exact Or.inr ⟨ha1, ha2, hb1, hb2⟩
      · exact Or.inr ⟨ha1, ha2, hc1, hc2⟩
  · rintro (rfl | ⟨hi1, hi2, hj1, hj2⟩)
    · exact symRel_refl _ _
    · obtain ⟨h02_11, h11_03, h02_03⟩ := figTreesGame_infoDigraph_symRel_collapse
      cases i <;> cases j <;> first
        | exact (hi1 rfl).elim
        | exact (hi2 rfl).elim
        | exact (hj1 rfl).elim
        | exact (hj2 rfl).elim
        | exact symRel_refl _ _
        | exact h02_11
        | exact symRel_symm h02_11
        | exact h11_03
        | exact symRel_symm h11_03
        | exact h02_03
        | exact symRel_symm h02_03

/-- `figTreesGame.infoDigraph` admits no strong time structure (since `(1.1, 1.1)` is a
self-loop). -/
theorem figTreesGame_infoDigraph_not_exists_isStrongTimeStructure :
    ¬ ∃ f : FigTreesInfo → ℝ, IsStrongTimeStructure figTreesGame.infoDigraph f := by
  rintro ⟨f, hf⟩
  exact lt_irrefl (f .i11)
    (isStrongTimeStructure_iff.mp hf figTreesGame_infoDigraph_self_loop_i11)

/-- In contrast to `figTreesGame.immediateInfoDigraph`, proper-prefix `figTreesGame.infoDigraph`
admits a weak time structure (`0.1 ↦ 0`, `Rleft ↦ 1`, and `{0.2, 0.3, 1.1} ↦ 1`). -/
theorem figTreesGame_infoDigraph_exists_isWeakTimeStructure :
    ∃ f : FigTreesInfo → ℝ, IsWeakTimeStructure figTreesGame.infoDigraph f := by
  let f : FigTreesInfo → ℝ
    | .i01 => 0
    | .iRleft => 1
    | .i02 => 1
    | .i03 => 1
    | .i11 => 1
  refine ⟨f, isWeakTimeStructure_iff.mpr ⟨fun u v huv ↦ ?_, fun u v hne huv ↦ ?_⟩⟩
  · rw [figTreesGame_infoDigraph_adj_iff] at huv
    cases u <;> cases v <;> simp only [f] <;>
      first | (norm_num; done) | exact absurd huv (by decide)
  · rw [figTreesGame_infoDigraph_adj_iff] at huv
    cases u <;> cases v <;> simp only [f] <;>
      first
      | (norm_num; done)
      | exact absurd huv (by decide)
      | exact (hne rfl).elim
      | exact (hne (SymQuot.sound ((figTreesGame_infoDigraph_symRel_iff _ _).mpr
          (Or.inr ⟨by decide, by decide, by decide, by decide⟩)))).elim

end FigTreesCounterexample

end Papers.arxiv_2606_26582
