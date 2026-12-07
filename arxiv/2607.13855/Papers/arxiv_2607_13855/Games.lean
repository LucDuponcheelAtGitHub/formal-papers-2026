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

public import Mathlib.Logic.Relation
public import Papers.arxiv_2607_13855.Arena

/-!
# Moves, Plays, Strategies, Monotonicity, and Stalling Counterexample

Formalization of justified moves, plays, winning strategies, monotonicity of winning strategies,
and the stalling counterexample to the literal finite-maximal-only strategy condition, following
Section 3 and Appendix A of Waddington, Gheorghiu, and Pym (*Inferentialist Game Semantics*,
`arXiv:2607.13855v2`).

All results are proved under standard Lean axioms over an arbitrary universe-polymorphic atom
carrier `At : Type u`.

## Source correspondence

- `arxiv__2_.tex` (`arXiv:2607.13855v2`):
  - Definition 8 (`\label{def:move}`, lines 376–382): `Player`, `MoveKind`, `MoveDatum`, `Move`,
    `Move.label`.
  - Definition 9 (`\label{def:play}`, lines 396–419): `Step`, `IsLegalStep`, `IsPlay`
    (with unanswered-justifier and non-duplicate Opponent question calibration).
  - Definition 10 (`\label{def:strategy}`, lines 423–444): `Strategy`, `IsSigmaStep`,
    `SigmaReachable`, `IsMaximalSigmaPlay`, `Strategy.IsWinningForInit`, `HasWinningStrategy`
    (with well-foundedness condition `Acc`).
  - Lemma 11 (`\label{lem:monotonicity}`, lines 455–458; proof in `\label{app:games}`,
    lines 1275–1313): `HasWinningStrategy.mono`.
  - Stalling counterexample for the literal finite-maximal-only condition:
    `exists_literal_stalling_counterexample`.
-/

universe u

public section

namespace Papers.arxiv_2607_13855

/-! ### Moves, Justified Steps, and Plays -/

/-- The two players in a game: Proponent (`P`) and Opponent (`O`). -/
inductive Player : Type
  | P
  | O
  deriving DecidableEq

/-- Swaps Proponent and Opponent. -/
def Player.other : Player → Player
  | .P => .O
  | .O => .P

/-- The opponent of Proponent is Opponent. -/
@[simp] theorem Player.other_P : Player.P.other = Player.O := by rfl

/-- The opponent of Opponent is Proponent. -/
@[simp] theorem Player.other_O : Player.O.other = Player.P := by rfl

/-- Swapping players twice returns the original player. -/
@[simp] theorem Player.other_other (p : Player) : p.other.other = p := by
  cases p with
  | P => rfl
  | O => rfl

/-- Whether a move is a question or an answer. -/
inductive MoveKind : Type
  | question
  | answer
  deriving DecidableEq

/-- The datum carried by a move: either a raw atom (for initial moves) or an arena node. -/
inductive MoveDatum (At : Type u) : Type u
  | atom (a : At)
  | node (v : ArenaNode At)

/-- A game move: a player, a move kind, and a datum. -/
structure Move (At : Type u) : Type u where
  /-- The player making the move. -/
  player : Player
  /-- Whether the move is a question or an answer. -/
  kind : MoveKind
  /-- The atom or arena node carried by the move. -/
  datum : MoveDatum At

/-- The atom label of a move. -/
def Move.label {At : Type u} (m : Move At) : At :=
  match m.datum with
  | .atom a => a
  | .node v => v.label

/-- The label of an atom-datum move is that atom. -/
@[simp] theorem Move.label_atom {At : Type u} (p : Player) (k : MoveKind) (a : At) :
    (Move.mk p k (.atom a)).label = a := by rfl

/-- The label of a node-datum move is the node's label. -/
@[simp] theorem Move.label_node {At : Type u} (p : Player) (k : MoveKind) (v : ArenaNode At) :
    (Move.mk p k (.node v)).label = v.label := by rfl

/-- A justified step in the body of a play: a move together with an optional pointer to an
earlier body step (`none` points to the initial question). -/
structure Step (At : Type u) : Type u where
  /-- The move played at this step. -/
  move : Move At
  /-- Optional index into the preceding play body (`none` points to the initial question). -/
  ptr : Option ℕ

/-- Predicate stating that step `s` is Proponent's answer to the initial question. -/
def IsInitialAnswerStep {At : Type u} (s : Step At) : Prop :=
  s.move.player = .P ∧ s.move.kind = .answer ∧ s.ptr = none

/-- Characterization of `IsInitialAnswerStep`. -/
theorem isInitialAnswerStep_iff {At : Type u} {s : Step At} :
    IsInitialAnswerStep s ↔ s.move.player = .P ∧ s.move.kind = .answer ∧ s.ptr = none := by
  exact Iff.rfl

/-- Predicate stating that `body` contains a Proponent answer to the initial question. -/
def HasInitialAnswer {At : Type u} (body : List (Step At)) : Prop :=
  ∃ s ∈ body, IsInitialAnswerStep s

/-- Characterization of `HasInitialAnswer`. -/
theorem hasInitialAnswer_iff {At : Type u} {body : List (Step At)} :
    HasInitialAnswer body ↔ ∃ s ∈ body, IsInitialAnswerStep s := by exact Iff.rfl

/-- The empty body contains no initial answer. -/
@[simp] theorem not_hasInitialAnswer_nil {At : Type u} : ¬ HasInitialAnswer ([] : List (Step At)) :=
  fun ⟨_, h, _⟩ ↦ List.not_mem_nil h

/-- Appending a step yields an initial answer iff one existed already or the new step is one. -/
theorem hasInitialAnswer_append_singleton {At : Type u} {body : List (Step At)} {s : Step At} :
    HasInitialAnswer (body ++ [s]) ↔ HasInitialAnswer body ∨ IsInitialAnswerStep s := by
  simp [hasInitialAnswer_iff]

/-- Predicate stating that the question at body index `k` has been answered in `body`. -/
def IsAnsweredAt {At : Type u} (body : List (Step At)) (k : ℕ) : Prop :=
  ∃ s ∈ body, s.move.kind = .answer ∧ s.ptr = some k

/-- Characterization of `IsAnsweredAt`. -/
theorem isAnsweredAt_iff {At : Type u} {body : List (Step At)} {k : ℕ} :
    IsAnsweredAt body k ↔ ∃ s ∈ body, s.move.kind = .answer ∧ s.ptr = some k := by exact Iff.rfl

/-- Answering persists under list extension. -/
theorem IsAnsweredAt.mono_append {At : Type u} {body suff : List (Step At)} {k : ℕ}
    (h : IsAnsweredAt body k) : IsAnsweredAt (body ++ suff) k := by
  rcases h with ⟨s, hs, hk, hp⟩; exact ⟨s, List.mem_append_left suff hs, hk, hp⟩

/-- Predicate stating that atom `a` is available as an Opponent answer (either as an initial
assumption or as an Opponent answer in `body`). -/
def HasOAnswerLabel {At : Type u} (initAssumps : List At) (body : List (Step At)) (a : At) :
    Prop :=
  a ∈ initAssumps ∨
    ∃ s ∈ body, s.move.player = .O ∧ s.move.kind = .answer ∧ s.move.label = a

/-- Characterization of `HasOAnswerLabel`. -/
theorem hasOAnswerLabel_iff {At : Type u} {initAssumps : List At} {body : List (Step At)} {a : At} :
    HasOAnswerLabel initAssumps body a ↔
      a ∈ initAssumps ∨
        ∃ s ∈ body, s.move.player = .O ∧ s.move.kind = .answer ∧ s.move.label = a := by
  exact Iff.rfl

/-- Predicate stating that `body` contains an Opponent answer at a root node labelled `a`. -/
def HasRootOAnswer {At : Type u} (body : List (Step At)) (a : At) : Prop :=
  ∃ s ∈ body, s.move.player = .O ∧ s.move.kind = .answer ∧
    ∃ v, s.move.datum = .node v ∧ v.isRoot ∧ v.label = a

/-- Characterization of `HasRootOAnswer`. -/
theorem hasRootOAnswer_iff {At : Type u} {body : List (Step At)} {a : At} :
    HasRootOAnswer body a ↔
      ∃ s ∈ body, s.move.player = .O ∧ s.move.kind = .answer ∧
        ∃ v, s.move.datum = .node v ∧ v.isRoot ∧ v.label = a := by exact Iff.rfl

/-- Predicate stating that `body` contains an unanswered Proponent question. -/
def HasUnansweredPQuestion {At : Type u} (body : List (Step At)) : Prop :=
  ∃ (k : ℕ) (hk : k < body.length),
    (body[k]).move.player = .P ∧ (body[k]).move.kind = .question ∧ ¬ IsAnsweredAt body k

/-- Characterization of `HasUnansweredPQuestion`. -/
theorem hasUnansweredPQuestion_iff {At : Type u} {body : List (Step At)} :
    HasUnansweredPQuestion body ↔
      ∃ (k : ℕ) (hk : k < body.length),
        (body[k]).move.player = .P ∧ (body[k]).move.kind = .question ∧ ¬ IsAnsweredAt body k := by
  exact Iff.rfl

/-- Single-step legality of appending step `s` to play body `body` in arena `A` for initial
question `r` and initial assumptions `initAssumps`. -/
def IsLegalStep {At : Type u} (A : AtomicArena At) (r : At) (initAssumps : List At)
    (body : List (Step At)) (s : Step At) : Prop :=
  ((Even body.length → s.move.player = .P) ∧ (Odd body.length → s.move.player = .O)) ∧
  match s.move.kind, s.ptr with
  | .question, none =>
      ¬ HasInitialAnswer body ∧ s.move.player = .P ∧
        ∃ v, s.move.datum = .node v ∧ v.inArena A ∧ v.isRoot
  | .question, some k =>
      ∃ (hk : k < body.length) (u v : ArenaNode At),
        (body[k]).move.kind = .question ∧ (body[k]).move.datum = .node u ∧
        ¬ IsAnsweredAt body k ∧ s.move.datum = .node v ∧ v.inArena A ∧ u.IsChild v ∧
        s.move.player = (body[k]).move.player.other ∧
        (s.move.player = .O → ∀ t ∈ body,
          ¬ (t.move.kind = .question ∧ t.ptr = some k ∧ t.move.datum = .node v))
  | .answer, none =>
      s.move.player = .P ∧ s.move.datum = .atom r ∧ ¬ HasInitialAnswer body ∧
        (∀ (k : ℕ) (hk : k < body.length),
          (body[k]).move.kind = .question → IsAnsweredAt body k) ∧
        (r ∈ initAssumps ∨ HasRootOAnswer body r)
  | .answer, some k =>
      ∃ (hk : k < body.length) (u : ArenaNode At),
        (body[k]).move.kind = .question ∧ (body[k]).move.datum = .node u ∧
        ¬ IsAnsweredAt body k ∧ s.move.datum = .node u ∧
        s.move.player = (body[k]).move.player.other ∧
        (∀ (j : ℕ) (hj : j < body.length),
          (body[j]).move.kind = .question → (body[j]).ptr = some k → IsAnsweredAt body j) ∧
        (s.move.player = .P → HasOAnswerLabel initAssumps body u.label)

/-- Characterization of `IsLegalStep`. -/
theorem isLegalStep_iff {At : Type u} {A : AtomicArena At} {r : At} {initAssumps : List At}
    {body : List (Step At)} {s : Step At} :
    IsLegalStep A r initAssumps body s ↔
      ((Even body.length → s.move.player = .P) ∧ (Odd body.length → s.move.player = .O)) ∧
      match s.move.kind, s.ptr with
      | .question, none =>
          ¬ HasInitialAnswer body ∧ s.move.player = .P ∧
            ∃ v, s.move.datum = .node v ∧ v.inArena A ∧ v.isRoot
      | .question, some k =>
          ∃ (hk : k < body.length) (u v : ArenaNode At),
            (body[k]).move.kind = .question ∧ (body[k]).move.datum = .node u ∧
            ¬ IsAnsweredAt body k ∧ s.move.datum = .node v ∧ v.inArena A ∧ u.IsChild v ∧
            s.move.player = (body[k]).move.player.other ∧
            (s.move.player = .O → ∀ t ∈ body,
              ¬ (t.move.kind = .question ∧ t.ptr = some k ∧ t.move.datum = .node v))
      | .answer, none =>
          s.move.player = .P ∧ s.move.datum = .atom r ∧ ¬ HasInitialAnswer body ∧
            (∀ (k : ℕ) (hk : k < body.length),
              (body[k]).move.kind = .question → IsAnsweredAt body k) ∧
            (r ∈ initAssumps ∨ HasRootOAnswer body r)
      | .answer, some k =>
          ∃ (hk : k < body.length) (u : ArenaNode At),
            (body[k]).move.kind = .question ∧ (body[k]).move.datum = .node u ∧
            ¬ IsAnsweredAt body k ∧ s.move.datum = .node u ∧
            s.move.player = (body[k]).move.player.other ∧
            (∀ (j : ℕ) (hj : j < body.length),
              (body[j]).move.kind = .question → (body[j]).ptr = some k → IsAnsweredAt body j) ∧
            (s.move.player = .P → HasOAnswerLabel initAssumps body u.label) := by exact Iff.rfl

namespace IsLegalStep

/-- Every legal step at an even body length is a Proponent move. -/
theorem player_of_even {At : Type u} {A : AtomicArena At} {r : At} {initAssumps : List At}
    {body : List (Step At)} {s : Step At} (h : IsLegalStep A r initAssumps body s)
    (he : Even body.length) : s.move.player = .P := h.1.1 he

/-- Every legal step at an odd body length is an Opponent move. -/
theorem player_of_odd {At : Type u} {A : AtomicArena At} {r : At} {initAssumps : List At}
    {body : List (Step At)} {s : Step At} (h : IsLegalStep A r initAssumps body s)
    (ho : Odd body.length) : s.move.player = .O := h.1.2 ho

/-- Step legality is monotone with respect to arena inclusion. -/
theorem mono {At : Type u} {A B : AtomicArena At} {r : At} {initAssumps : List At}
    {body : List (Step At)} {s : Step At} (hAB : A ⊆ B)
    (h : IsLegalStep A r initAssumps body s) : IsLegalStep B r initAssumps body s := by
  rcases h with ⟨halt, hbody⟩; refine ⟨halt, ?_⟩
  rcases s with ⟨⟨p, mk, d⟩, ptr⟩
  cases mk with
  | question =>
      cases ptr with
      | none =>
          rcases hbody with ⟨h1, h2, v, hv, hA, hroot⟩
          exact ⟨h1, h2, v, hv, ArenaNode.inArena_iff.mpr (hAB (ArenaNode.inArena_iff.mp hA)),
            hroot⟩
      | some idx =>
          rcases hbody with ⟨hk, u, v, hq, hu, hna, hv, hA, hch, hp, hnd⟩
          exact ⟨hk, u, v, hq, hu, hna, hv,
            ArenaNode.inArena_iff.mpr (hAB (ArenaNode.inArena_iff.mp hA)), hch, hp, hnd⟩
  | answer =>
      cases ptr with
      | none => exact hbody
      | some _ => exact hbody

/-- Step legality depends on `initAssumps` only through membership. -/
theorem congr_init {At : Type u} {A : AtomicArena At} {r : At} {init₁ init₂ : List At}
    {body : List (Step At)} {s : Step At} (hinit : ∀ a, a ∈ init₁ ↔ a ∈ init₂)
    (h : IsLegalStep A r init₁ body s) : IsLegalStep A r init₂ body s := by
  rcases h with ⟨halt, hbody⟩
  refine ⟨halt, ?_⟩
  rcases s with ⟨⟨p, mk, d⟩, ptr⟩
  cases mk with
  | question =>
      cases ptr with
      | none => exact hbody
      | some _ => exact hbody
  | answer =>
      cases ptr with
      | none =>
          rcases hbody with ⟨hp, hd, hna, hall, hr⟩
          exact ⟨hp, hd, hna, hall, hr.imp (hinit r).mp id⟩
      | some idx =>
          rcases hbody with ⟨hk, u, hq, hu, hna, hd, hp, hwb, hlab⟩
          exact ⟨hk, u, hq, hu, hna, hd, hp, hwb, fun hP ↦ (hlab hP).imp (hinit u.label).mp id⟩

/-- Any justification pointer in a legal step points strictly before the current body length. -/
theorem ptr_lt {At : Type u} {A : AtomicArena At} {r : At} {initAssumps : List At}
    {body : List (Step At)} {s : Step At} {k : ℕ}
    (h : IsLegalStep A r initAssumps body s) (hptr : s.ptr = some k) : k < body.length := by
  rcases h with ⟨_, hbody⟩
  rcases s with ⟨⟨p, mk, d⟩, ptr⟩
  cases hptr
  cases mk with
  | question => exact hbody.1
  | answer => exact hbody.1

end IsLegalStep

/-- Inductive validity of a play body in arena `A` for initial question `r` and initial
assumptions `initAssumps`. -/
inductive IsPlay {At : Type u} (A : AtomicArena At) (r : At) (initAssumps : List At) :
    List (Step At) → Prop
  | nil : IsPlay A r initAssumps []
  | snoc {body s} : IsPlay A r initAssumps body → IsLegalStep A r initAssumps body s →
      IsPlay A r initAssumps (body ++ [s])

namespace IsPlay

/-- Extracting the prefix play and final legal step from a snoc play. -/
theorem of_snoc {At : Type u} {A : AtomicArena At} {r : At} {initAssumps : List At}
    {body : List (Step At)} {s : Step At} (h : IsPlay A r initAssumps (body ++ [s])) :
    IsPlay A r initAssumps body ∧ IsLegalStep A r initAssumps body s := by
  generalize heq : body ++ [s] = l at h
  cases h with
  | nil => exact absurd heq (List.append_ne_nil_of_right_ne_nil _ (by simp))
  | @snoc b t hplay hstep =>
      have hlen : b.length = body.length := by
        have hlen' := congrArg List.length heq
        simp at hlen'
        exact hlen'.symm
      rcases List.append_inj heq.symm hlen with ⟨rfl, ht⟩
      cases (List.cons.inj ht).1
      exact ⟨hplay, hstep⟩

/-- Play validity is monotone with respect to arena inclusion. -/
theorem mono {At : Type u} {A B : AtomicArena At} {r : At} {initAssumps : List At}
    {body : List (Step At)} (hAB : A ⊆ B) (h : IsPlay A r initAssumps body) :
    IsPlay B r initAssumps body := by
  induction h with
  | nil => exact .nil
  | snoc _ hstep ih => exact .snoc ih (hstep.mono hAB)

/-- Play validity depends on `initAssumps` only through membership. -/
theorem congr_init {At : Type u} {A : AtomicArena At} {r : At} {init₁ init₂ : List At}
    {body : List (Step At)} (hinit : ∀ a, a ∈ init₁ ↔ a ∈ init₂)
    (h : IsPlay A r init₁ body) : IsPlay A r init₂ body := by
  induction h with
  | nil => exact .nil
  | snoc _ hstep ih => exact .snoc ih (hstep.congr_init hinit)

/-- Every pointer at index `i` in a valid play points to a strictly earlier index `k < i`. -/
theorem ptr_lt {At : Type u} {A : AtomicArena At} {r : At} {initAssumps : List At}
    {body : List (Step At)} (h : IsPlay A r initAssumps body) :
    ∀ (i : ℕ) (hi : i < body.length) (k : ℕ), (body[i]).ptr = some k → k < i := by
  induction h with
  | nil => intro i hi; exact absurd hi (Nat.not_lt_zero _)
  | @snoc b s _ hstep ih =>
      intro i hi k hptr
      by_cases hlt : i < b.length
      · rw [List.getElem_append_left hlt] at hptr; exact ih i hlt k hptr
      · have heq : i = b.length := by simp at hi; omega
        subst heq
        simp only [List.getElem_append_right (le_refl _), Nat.sub_self,
          List.getElem_singleton] at hptr
        exact hstep.ptr_lt hptr

/-- Every node occurring in a valid play belongs to the arena. -/
theorem node_inArena {At : Type u} {A : AtomicArena At} {r : At} {initAssumps : List At}
    {body : List (Step At)} (h : IsPlay A r initAssumps body) :
    ∀ s ∈ body, ∀ v, s.move.datum = .node v → v.inArena A := by
  induction h with
  | nil => intro _ hs; exact absurd hs List.not_mem_nil
  | @snoc b s _ hstep ih =>
      intro t ht v hv
      rcases List.mem_append.mp ht with htb | hts
      · exact ih t htb v hv
      · cases List.mem_singleton.mp hts
        rcases hstep with ⟨_, hbody⟩; rcases s with ⟨⟨p, mk, d⟩, ptr⟩
        cases mk with
        | question =>
            cases ptr with
            | none =>
                rcases hbody with ⟨_, _, w, hw, hA, _⟩
                cases hw.symm.trans hv; exact hA
            | some idx =>
                rcases hbody with ⟨_, _, w, _, _, _, hw, hA, _⟩
                cases hw.symm.trans hv; exact hA
        | answer =>
            cases ptr with
            | none => rcases hbody with ⟨_, hatom, _⟩; cases hatom.symm.trans hv
            | some idx =>
                rcases hbody with ⟨hk, u, _, hu, _, hd, _⟩
                cases hd.symm.trans hv; exact ih (b[idx]) (List.getElem_mem hk) v hu

/-- In a valid play, every question at node `v` matches `v`'s polarity. -/
theorem question_polarity {At : Type u} {A : AtomicArena At} {r : At} {initAssumps : List At}
    {body : List (Step At)} (h : IsPlay A r initAssumps body) :
    ∀ s ∈ body, s.move.kind = .question → ∀ v, s.move.datum = .node v →
      (v.isPNode ↔ s.move.player = .P) ∧ (v.isONode ↔ s.move.player = .O) := by
  induction h with
  | nil => intro _ hs; exact absurd hs List.not_mem_nil
  | @snoc b s _ hstep ih =>
      intro t ht hq v hv
      rcases List.mem_append.mp ht with htb | hts
      · exact ih t htb hq v hv
      · cases List.mem_singleton.mp hts
        rcases hstep with ⟨_, hbody⟩; rcases s with ⟨⟨p, mk, d⟩, ptr⟩
        cases hq
        cases ptr with
        | none =>
            rcases hbody with ⟨_, hp, w, hw, _, hroot⟩
            cases hw.symm.trans hv; cases hp
            have hP : v.isPNode := by
              rw [ArenaNode.eq_mkRoot_of_isRoot hroot]; exact ArenaNode.isPNode_mkRoot _
            exact ⟨by simp [hP], by simp [(ArenaNode.isPNode_iff_not_isONode v).mp hP]⟩
        | some idx =>
            rcases hbody with ⟨hk, u, w, hq', hu, _, hw, _, hch, hp, _⟩
            cases hw.symm.trans hv
            have ihu := ih (b[idx]) (List.getElem_mem hk) hq' u hu
            cases hbp : (b[idx]).move.player
            · have hvO : v.isONode := hch.isONode_of_isPNode (ihu.1.mpr hbp)
              rw [hbp, Player.other_P] at hp; cases hp
              exact ⟨by simp [(ArenaNode.isONode_iff_not_isPNode v).mp hvO], by simp [hvO]⟩
            · have hvP : v.isPNode := hch.isPNode_of_isONode (ihu.2.mpr hbp)
              rw [hbp, Player.other_O] at hp; cases hp
              exact ⟨by simp [hvP], by simp [(ArenaNode.isPNode_iff_not_isONode v).mp hvP]⟩

private lemma all_questions_answered_of_hasInitialAnswer {At : Type u} {A : AtomicArena At}
    {r : At} {initAssumps : List At} {body : List (Step At)} (h : IsPlay A r initAssumps body)
    (hi : HasInitialAnswer body) :
    ∀ (k : ℕ) (hk : k < body.length), (body[k]).move.kind = .question → IsAnsweredAt body k := by
  induction h with
  | nil => exact absurd hi not_hasInitialAnswer_nil
  | @snoc b s _ hstep ih =>
      rcases hasInitialAnswer_append_singleton.mp hi with hib | hs
      · have hall := ih hib; exfalso
        rcases hstep with ⟨_, hbody⟩; rcases s with ⟨⟨p, mk, d⟩, ptr⟩
        cases mk with
        | question =>
            cases ptr with
            | none => exact hbody.1 hib
            | some idx => rcases hbody with ⟨hk, _, _, hq, _, hna, _⟩; exact hna (hall idx hk hq)
        | answer =>
            cases ptr with
            | none => exact hbody.2.2.1 hib
            | some idx => rcases hbody with ⟨hk, _, hq, _, hna, _⟩; exact hna (hall idx hk hq)
      · rcases hs with ⟨_, hmk, hptr⟩
        rcases hstep with ⟨_, hbody⟩; rcases s with ⟨⟨p, mk, d⟩, ptr⟩
        cases hmk; cases hptr
        rcases hbody with ⟨_, _, _, hall, _⟩
        intro k hk hq
        have hlt : k < b.length := by
          by_contra hge
          have heq : k = b.length := by simp at hk; omega
          subst heq; simp at hq
        rw [List.getElem_append_left hlt] at hq
        exact (hall k hlt hq).mono_append

/-- In a valid play within arena `A`, any Opponent move legal in another arena `B` is already legal
in `A`. -/
theorem o_move_stays_in_subarena {At : Type u} {A B : AtomicArena At} {r : At}
    {initAssumps : List At} {body : List (Step At)} {s : Step At}
    (hplay : IsPlay A r initAssumps body) (hodd : Odd body.length)
    (hstepB : IsLegalStep B r initAssumps body s) : IsLegalStep A r initAssumps body s := by
  have hsO : s.move.player = .O := hstepB.player_of_odd hodd
  rcases hstepB with ⟨halt, hbody⟩; refine ⟨halt, ?_⟩
  rcases s with ⟨⟨p, mk, d⟩, ptr⟩; cases hsO
  cases mk with
  | question =>
      cases ptr with
      | none => exact absurd hbody.2.1 (by simp)
      | some idx =>
          rcases hbody with ⟨hk, u, v, hq, hu, hna, hv, _, hch, hp, hnd⟩
          have huA := hplay.node_inArena (body[idx]) (List.getElem_mem hk) u hu
          exact ⟨hk, u, v, hq, hu, hna, hv, hch.inArena_iff.mpr huA, hch, hp, hnd⟩
  | answer =>
      cases ptr with
      | none => exact absurd hbody.1 (by simp)
      | some idx => exact hbody

end IsPlay

/-- Once a valid play contains an initial answer, no further step is legal. -/
theorem IsLegalStep.not_of_hasInitialAnswer {At : Type u} {A : AtomicArena At} {r : At}
    {initAssumps : List At} {body : List (Step At)} (hplay : IsPlay A r initAssumps body)
    (hi : HasInitialAnswer body) (s : Step At) : ¬ IsLegalStep A r initAssumps body s := by
  have hall := hplay.all_questions_answered_of_hasInitialAnswer hi
  intro hstep
  rcases hstep with ⟨_, hbody⟩
  rcases s with ⟨⟨p, mk, d⟩, ptr⟩
  cases mk with
  | question =>
      cases ptr with
      | none => exact hbody.1 hi
      | some idx => rcases hbody with ⟨hk, _, _, hq, _, hna, _⟩; exact hna (hall idx hk hq)
  | answer =>
      cases ptr with
      | none => exact hbody.2.2.1 hi
      | some idx => rcases hbody with ⟨hk, _, hq, _, hna, _⟩; exact hna (hall idx hk hq)

/-! ### Strategies, Winning Strategies, and Monotonicity -/

/-- A Proponent strategy maps each play body to an optional next move. -/
abbrev Strategy (At : Type u) : Type u := List (Step At) → Option (Step At)

/-- Single transition of a play governed by Proponent strategy `σ`: on even-length bodies
Proponent plays `σ body`, while on odd-length bodies Opponent may play any legal move. -/
def IsSigmaStep {At : Type u} (A : AtomicArena At) (r : At) (initAssumps : List At)
    (σ : Strategy At) (body body' : List (Step At)) : Prop :=
  ∃ s, body' = body ++ [s] ∧ IsLegalStep A r initAssumps body s ∧
    (Even body.length → σ body = some s)

/-- Characterization of `IsSigmaStep`. -/
theorem isSigmaStep_iff {At : Type u} {A : AtomicArena At} {r : At} {initAssumps : List At}
    {σ : Strategy At} {body body' : List (Step At)} :
    IsSigmaStep A r initAssumps σ body body' ↔
      ∃ s, body' = body ++ [s] ∧ IsLegalStep A r initAssumps body s ∧
        (Even body.length → σ body = some s) := by exact Iff.rfl

/-- Reachability from the empty body via `σ`-governed transitions. -/
def SigmaReachable {At : Type u} (A : AtomicArena At) (r : At) (initAssumps : List At)
    (σ : Strategy At) : List (Step At) → Prop :=
  Relation.ReflTransGen (IsSigmaStep A r initAssumps σ) []

/-- Characterization of `SigmaReachable`. -/
theorem sigmaReachable_iff {At : Type u} {A : AtomicArena At} {r : At} {initAssumps : List At}
    {σ : Strategy At} {body : List (Step At)} :
    SigmaReachable A r initAssumps σ body ↔
      Relation.ReflTransGen (IsSigmaStep A r initAssumps σ) [] body := by exact Iff.rfl

/-- The empty body is reachable under any strategy. -/
theorem SigmaReachable.nil {At : Type u} (A : AtomicArena At) (r : At) (initAssumps : List At)
    (σ : Strategy At) : SigmaReachable A r initAssumps σ [] := Relation.ReflTransGen.refl

/-- Extending a reachable play by a `σ`-step yields a reachable play. -/
theorem SigmaReachable.step {At : Type u} {A : AtomicArena At} {r : At} {initAssumps : List At}
    {σ : Strategy At} {body body' : List (Step At)}
    (h : SigmaReachable A r initAssumps σ body)
    (hs : IsSigmaStep A r initAssumps σ body body') :
    SigmaReachable A r initAssumps σ body' := Relation.ReflTransGen.tail h hs

/-- Every `σ`-reachable body is a valid play. -/
theorem SigmaReachable.isPlay {At : Type u} {A : AtomicArena At} {r : At} {initAssumps : List At}
    {σ : Strategy At} {body : List (Step At)}
    (h : SigmaReachable A r initAssumps σ body) : IsPlay A r initAssumps body := by
  induction h with
  | refl => exact .nil
  | tail _ hstep ih => rcases hstep with ⟨s, rfl, hleg, _⟩; exact .snoc ih hleg

/-- A body is maximal under `σ` when no `σ`-step extends it. -/
def IsMaximalSigmaPlay {At : Type u} (A : AtomicArena At) (r : At) (initAssumps : List At)
    (σ : Strategy At) (body : List (Step At)) : Prop :=
  ¬ ∃ body', IsSigmaStep A r initAssumps σ body body'

/-- Characterization of `IsMaximalSigmaPlay`. -/
theorem isMaximalSigmaPlay_iff {At : Type u} {A : AtomicArena At} {r : At} {initAssumps : List At}
    {σ : Strategy At} {body : List (Step At)} :
    IsMaximalSigmaPlay A r initAssumps σ body ↔
      ¬ ∃ body', IsSigmaStep A r initAssumps σ body body' := by exact Iff.rfl

/-- Winning strategy condition for a fixed enumeration `initAssumps` of initial assumptions. -/
structure Strategy.IsWinningForInit {At : Type u} (σ : Strategy At)
    (A : AtomicArena At) (r : At) (initAssumps : List At) : Prop where
  /-- Every move prescribed by `σ` at a reachable Proponent turn is legal. -/
  coherence : ∀ body, SigmaReachable A r initAssumps σ body → Even body.length →
    ∀ s, σ body = some s → IsLegalStep A r initAssumps body s
  /-- Whenever no initial answer has been given and no unanswered P-question remains, `σ`
  prescribes a move. -/
  responsiveness : ∀ body, SigmaReachable A r initAssumps σ body → Even body.length →
    ¬ HasInitialAnswer body → ¬ HasUnansweredPQuestion body → (σ body).isSome
  /-- Every play following `σ` terminates in finitely many steps (no infinite stalling). -/
  wellFounded : Acc (fun b' b ↦ IsSigmaStep A r initAssumps σ b b') []
  /-- Every maximal reachable `σ`-play contains a Proponent answer to the initial question. -/
  maximalWins : ∀ body, SigmaReachable A r initAssumps σ body →
    IsMaximalSigmaPlay A r initAssumps σ body → HasInitialAnswer body

private lemma isSigmaStep_eq_of_congr_init {At : Type u} {A : AtomicArena At} {r : At}
    {init₁ init₂ : List At} {σ : Strategy At} (hinit : ∀ a, a ∈ init₁ ↔ a ∈ init₂) :
    IsSigmaStep A r init₁ σ = IsSigmaStep A r init₂ σ := by
  funext b b'; apply propext
  exact ⟨fun ⟨s, heq, hleg, hσ⟩ ↦ ⟨s, heq, hleg.congr_init hinit, hσ⟩,
    fun ⟨s, heq, hleg, hσ⟩ ↦ ⟨s, heq, hleg.congr_init fun a ↦ (hinit a).symm, hσ⟩⟩

/-- Winning status depends on `initAssumps` only through membership. -/
theorem Strategy.IsWinningForInit.congr_init {At : Type u} {σ : Strategy At}
    {A : AtomicArena At} {r : At} {init₁ init₂ : List At}
    (hinit : ∀ a, a ∈ init₁ ↔ a ∈ init₂) (h : σ.IsWinningForInit A r init₁) :
    σ.IsWinningForInit A r init₂ := by
  have heq := isSigmaStep_eq_of_congr_init (A := A) (r := r) (σ := σ) hinit
  refine ⟨?_, ?_, by rw [← heq]; exact h.wellFounded, ?_⟩
  · intro body hreach he s hs
    rw [sigmaReachable_iff, ← heq] at hreach
    exact (h.coherence body hreach he s hs).congr_init hinit
  · intro body hreach he hna hun
    rw [sigmaReachable_iff, ← heq] at hreach
    exact h.responsiveness body hreach he hna hun
  · intro body hreach hmax
    rw [sigmaReachable_iff, ← heq] at hreach
    rw [isMaximalSigmaPlay_iff, ← heq] at hmax
    exact h.maximalWins body hreach hmax

/-- Existence of a winning strategy for atom `r` from assumptions `Q` in arena `A`. -/
def HasWinningStrategy {At : Type u} (A : AtomicArena At) (Q : Finset At) (r : At) : Prop :=
  ∀ initAssumps : List At, (∀ a, a ∈ initAssumps ↔ a ∈ Q) →
    ∃ σ : Strategy At, σ.IsWinningForInit A r initAssumps

/-- Characterization of `HasWinningStrategy`. -/
theorem hasWinningStrategy_iff {At : Type u} {A : AtomicArena At} {Q : Finset At} {r : At} :
    HasWinningStrategy A Q r ↔
      ∀ initAssumps : List At, (∀ a, a ∈ initAssumps ↔ a ∈ Q) →
        ∃ σ : Strategy At, σ.IsWinningForInit A r initAssumps := by exact Iff.rfl

/-- `HasWinningStrategy A Q r` is equivalent to the existence of a winning strategy for any single
list enumeration `l` of `Q`. -/
theorem hasWinningStrategy_iff_exists_for_list {At : Type u} {A : AtomicArena At}
    {Q : Finset At} {r : At} {l : List At} (hl : ∀ a, a ∈ l ↔ a ∈ Q) :
    HasWinningStrategy A Q r ↔ ∃ σ : Strategy At, σ.IsWinningForInit A r l :=
  ⟨fun h ↦ h l hl, fun ⟨σ, hσ⟩ _ hinit ↦
    ⟨σ, hσ.congr_init fun a ↦ (hl a).trans (hinit a).symm⟩⟩

/-- If `r ∈ Q`, Proponent wins immediately in any arena `A` by answering the initial question. -/
theorem hasWinningStrategy_of_mem {At : Type u} {A : AtomicArena At} {Q : Finset At} {r : At}
    (hr : r ∈ Q) : HasWinningStrategy A Q r := by
  intro initAssumps hinit
  let ansStep : Step At := ⟨⟨.P, .answer, .atom r⟩, none⟩
  let σ : Strategy At := fun body ↦ if body = [] then some ansStep else none
  have hleg0 : IsLegalStep A r initAssumps [] ansStep :=
    ⟨⟨fun _ ↦ rfl, fun ho ↦ absurd (⟨0, rfl⟩ : Even 0) (Nat.not_even_iff_odd.mpr ho)⟩,
      ⟨rfl, rfl, not_hasInitialAnswer_nil, fun k hk _ ↦ absurd hk (Nat.not_lt_zero _),
        Or.inl ((hinit r).mpr hr)⟩⟩
  have hno1 : ∀ t, ¬ IsLegalStep A r initAssumps [ansStep] t :=
    IsLegalStep.not_of_hasInitialAnswer (IsPlay.snoc IsPlay.nil hleg0)
      ⟨ansStep, List.mem_singleton_self _, rfl, rfl, rfl⟩
  have hreach_iff : ∀ body, SigmaReachable A r initAssumps σ body →
      body = [] ∨ body = [ansStep] := by
    intro body hreach
    induction hreach with
    | refl => exact Or.inl rfl
    | tail _ hstep ih =>
        rcases hstep with ⟨s, rfl, hleg, hσ⟩
        rcases ih with rfl | rfl
        · have hs : some ansStep = some s := by simpa [σ] using hσ (⟨0, rfl⟩ : Even 0)
          cases Option.some.inj hs; exact Or.inr rfl
        · exact absurd hleg (hno1 s)
  refine ⟨σ, ?_, ?_, ?_, ?_⟩
  · intro body hreach _ s hs
    rcases hreach_iff body hreach with rfl | rfl
    · simp only [σ, ↓reduceIte, Option.some.injEq] at hs; exact hs ▸ hleg0
    · simp [σ] at hs
  · intro body hreach he _ _
    rcases hreach_iff body hreach with rfl | rfl
    · simp [σ]
    · simp only [List.length_singleton] at he; exact absurd he (by decide)
  · refine Acc.intro [] fun b' ⟨s, hb', _, hσ⟩ ↦ ?_
    have hs : some ansStep = some s := by simpa [σ] using hσ (⟨0, rfl⟩ : Even 0)
    cases Option.some.inj hs; subst hb'
    exact Acc.intro [ansStep] fun _ ⟨t, _, hleg, _⟩ ↦ absurd hleg (hno1 t)
  · intro body hreach hmax
    rcases hreach_iff body hreach with rfl | rfl
    · exact absurd ⟨[ansStep], ansStep, rfl, hleg0, fun _ ↦ by simp [σ]⟩ hmax
    · exact ⟨ansStep, List.mem_singleton_self _, rfl, rfl, rfl⟩

/-- Monotonicity of winning strategies under arena extension. -/
theorem HasWinningStrategy.mono {At : Type u} {A B : AtomicArena At} {Q : Finset At} {r : At}
    (hAB : A ⊆ B) (h : HasWinningStrategy A Q r) : HasWinningStrategy B Q r := by
  intro initAssumps hinit
  rcases h initAssumps hinit with ⟨σ, hσ⟩
  have hstep_iff : ∀ body, SigmaReachable A r initAssumps σ body → ∀ body',
      IsSigmaStep B r initAssumps σ body body' ↔ IsSigmaStep A r initAssumps σ body body' := by
    intro body hreach body'
    refine ⟨fun ⟨s, heq, hlegB, hσs⟩ ↦ ⟨s, heq, ?_, hσs⟩,
      fun ⟨s, heq, hlegA, hσs⟩ ↦ ⟨s, heq, hlegA.mono hAB, hσs⟩⟩
    rcases Nat.even_or_odd body.length with he | ho
    · exact hσ.coherence body hreach he s (hσs he)
    · exact hreach.isPlay.o_move_stays_in_subarena ho hlegB
  have hreach_iff : ∀ body,
      SigmaReachable B r initAssumps σ body ↔ SigmaReachable A r initAssumps σ body := by
    intro body
    refine ⟨fun hB ↦ ?_, fun hA ↦ ?_⟩
    · induction hB with
      | refl => exact .nil _ _ _ _
      | tail _ hstep ih => exact ih.step ((hstep_iff _ ih _).mp hstep)
    · induction hA with
      | refl => exact .nil _ _ _ _
      | tail _ hstep ih =>
          rcases hstep with ⟨s, rfl, hleg, hσs⟩; exact ih.step ⟨s, rfl, hleg.mono hAB, hσs⟩
  have hacc : ∀ body, SigmaReachable A r initAssumps σ body →
      Acc (fun b' b ↦ IsSigmaStep A r initAssumps σ b b') body →
      Acc (fun b' b ↦ IsSigmaStep B r initAssumps σ b b') body := by
    intro body hreach hA
    induction hA with
    | intro x _ ih =>
        refine Acc.intro x fun y hyB ↦ ?_
        have hyA := (hstep_iff x hreach y).mp hyB
        exact ih y hyA (hreach.step hyA)
  refine ⟨σ, ?_, ?_, hacc [] (.nil _ _ _ _) hσ.wellFounded, ?_⟩
  · intro body hreach he s hs
    exact (hσ.coherence body ((hreach_iff body).mp hreach) he s hs).mono hAB
  · intro body hreach he hna hun
    exact hσ.responsiveness body ((hreach_iff body).mp hreach) he hna hun
  · intro body hreach hmax
    have hreachA := (hreach_iff body).mp hreach
    exact hσ.maximalWins body hreachA fun ⟨b', hsA⟩ ↦ hmax ⟨b', (hstep_iff body hreachA b').mpr hsA⟩

/-! ### Stalling Counterexample for the Literal Finite-Maximal-Only Condition -/

/-- Literal single-step legality without the unanswered-justifier restriction on questions or the
ban on repeated Opponent questions. -/
def LiteralIsLegalStep {At : Type u} (A : AtomicArena At) (r : At) (initAssumps : List At)
    (body : List (Step At)) (s : Step At) : Prop :=
  ((Even body.length → s.move.player = .P) ∧ (Odd body.length → s.move.player = .O)) ∧
  match s.move.kind, s.ptr with
  | .question, none =>
      ¬ HasInitialAnswer body ∧ s.move.player = .P ∧
        ∃ v, s.move.datum = .node v ∧ v.inArena A ∧ v.isRoot
  | .question, some k =>
      ∃ (hk : k < body.length) (u v : ArenaNode At),
        (body[k]).move.kind = .question ∧ (body[k]).move.datum = .node u ∧
        s.move.datum = .node v ∧ v.inArena A ∧ u.IsChild v ∧
        s.move.player = (body[k]).move.player.other
  | .answer, none =>
      s.move.player = .P ∧ s.move.datum = .atom r ∧ ¬ HasInitialAnswer body ∧
        (∀ (k : ℕ) (hk : k < body.length),
          (body[k]).move.kind = .question → IsAnsweredAt body k) ∧
        (r ∈ initAssumps ∨ HasRootOAnswer body r)
  | .answer, some k =>
      ∃ (hk : k < body.length) (u : ArenaNode At),
        (body[k]).move.kind = .question ∧ (body[k]).move.datum = .node u ∧
        ¬ IsAnsweredAt body k ∧ s.move.datum = .node u ∧
        s.move.player = (body[k]).move.player.other ∧
        (s.move.player = .P → HasOAnswerLabel initAssumps body u.label)

/-- Literal inductive play validity using `LiteralIsLegalStep`. -/
inductive LiteralIsPlay {At : Type u} (A : AtomicArena At) (r : At) (initAssumps : List At) :
    List (Step At) → Prop
  | nil : LiteralIsPlay A r initAssumps []
  | snoc {body s} : LiteralIsPlay A r initAssumps body →
      LiteralIsLegalStep A r initAssumps body s → LiteralIsPlay A r initAssumps (body ++ [s])

/-- Literal `σ`-governed transition relation. -/
def IsLiteralSigmaStep {At : Type u} (A : AtomicArena At) (r : At) (initAssumps : List At)
    (σ : Strategy At) (body body' : List (Step At)) : Prop :=
  ∃ s, body' = body ++ [s] ∧ LiteralIsLegalStep A r initAssumps body s ∧
    (Even body.length → σ body = some s)

/-- Reachability under `IsLiteralSigmaStep`. -/
def LiteralSigmaReachable {At : Type u} (A : AtomicArena At) (r : At) (initAssumps : List At)
    (σ : Strategy At) : List (Step At) → Prop :=
  Relation.ReflTransGen (IsLiteralSigmaStep A r initAssumps σ) []

/-- Maximality under `IsLiteralSigmaStep`. -/
def IsLiteralMaximalSigmaPlay {At : Type u} (A : AtomicArena At) (r : At) (initAssumps : List At)
    (σ : Strategy At) (body : List (Step At)) : Prop :=
  ¬ ∃ body', IsLiteralSigmaStep A r initAssumps σ body body'

/-- Literal finite-maximal-only winning condition (omitting well-foundedness `Acc`). -/
structure Strategy.IsLiteralWinning {At : Type u} (σ : Strategy At)
    (A : AtomicArena At) (r : At) (initAssumps : List At) : Prop where
  /-- Every move prescribed by `σ` at a reachable Proponent turn is literally legal. -/
  coherence : ∀ body, LiteralSigmaReachable A r initAssumps σ body → Even body.length →
    ∀ s, σ body = some s → LiteralIsLegalStep A r initAssumps body s
  /-- Responsiveness on reachable Proponent turns with no unanswered P-question. -/
  responsiveness : ∀ body, LiteralSigmaReachable A r initAssumps σ body → Even body.length →
    ¬ HasInitialAnswer body → ¬ HasUnansweredPQuestion body → (σ body).isSome
  /-- Every maximal finite reachable literal `σ`-play contains an initial answer. -/
  maximalWins : ∀ body, LiteralSigmaReachable A r initAssumps σ body →
    IsLiteralMaximalSigmaPlay A r initAssumps σ body → HasInitialAnswer body

private lemma literalReach_ptr_lt {At : Type u} {A : AtomicArena At} {r : At}
    {initAssumps : List At} {σ : Strategy At} {body : List (Step At)}
    (h : LiteralSigmaReachable A r initAssumps σ body) :
    ∀ (i : ℕ) (hi : i < body.length) (k : ℕ), (body[i]).ptr = some k → k < i := by
  induction h with
  | refl => intro i hi; exact absurd hi (Nat.not_lt_zero _)
  | @tail b _ _ hstep ih =>
      rcases hstep with ⟨s, rfl, hleg, _⟩
      intro i hi k hptr
      by_cases hlt : i < b.length
      · rw [List.getElem_append_left hlt] at hptr; exact ih i hlt k hptr
      · have heq : i = b.length := by simp at hi; omega
        subst heq
        simp only [List.getElem_append_right (le_refl _), Nat.sub_self,
          List.getElem_singleton] at hptr
        rcases hleg with ⟨_, hbody⟩
        rcases s with ⟨⟨p, mk, d⟩, ptr⟩
        cases hptr
        cases mk with
        | question => exact hbody.1
        | answer => exact hbody.1

/-- On the single-rule arena `A = { false ⇒ true }`, a stalling Proponent strategy satisfies the
literal finite-maximal-only winning condition for `true` from `∅`, whereas no well-founded winning
strategy exists. -/
theorem exists_literal_stalling_counterexample :
    ∃ (A : AtomicArena Bool),
      (∃ σ : Strategy Bool, σ.IsLiteralWinning A true []) ∧
      ¬ HasWinningStrategy A ∅ true := by
  classical
  let leafF : AtomicTree Bool := AtomicTree.leaf false
  let rootT : AtomicTree Bool := AtomicTree.mk true {leafF}
  let A : AtomicArena Bool := {rootT}
  let rootNode : ArenaNode Bool := ArenaNode.mkRoot rootT
  have hleafF : leafF ∈ rootNode.subtree.children := by simp [rootNode, rootT]
  let childNode : ArenaNode Bool := rootNode.mkChild leafF hleafF
  let pQStep : Step Bool := ⟨⟨.P, .question, .node rootNode⟩, none⟩
  let pAnsStep : Step Bool := ⟨⟨.P, .answer, .atom true⟩, none⟩
  let σ : Strategy Bool := fun body ↦
    if HasInitialAnswer body then none
    else if (∀ (k : ℕ) (hk : k < body.length),
        (body[k]).move.kind = .question → IsAnsweredAt body k) ∧ HasRootOAnswer body true then
      some pAnsStep
    else some pQStep
  have hσ_leg : ∀ body, Even body.length → ∀ s, σ body = some s →
      LiteralIsLegalStep A true [] body s := by
    intro body he s hs
    have hnoO : ¬ Odd body.length := Nat.not_odd_iff_even.mpr he
    simp only [σ] at hs
    by_cases h1 : HasInitialAnswer body
    · rw [ite_eq_left_iff.mpr fun hn ↦ absurd h1 hn] at hs; cases hs
    · rw [ite_eq_right_iff.mpr fun hy ↦ absurd hy h1] at hs
      by_cases h2 : (∀ (k : ℕ) (hk : k < body.length),
          (body[k]).move.kind = .question → IsAnsweredAt body k) ∧ HasRootOAnswer body true
      · rw [ite_eq_left_iff.mpr fun hn ↦ absurd h2 hn] at hs
        cases Option.some.inj hs
        exact ⟨⟨fun _ ↦ rfl, fun ho ↦ absurd ho hnoO⟩, ⟨rfl, rfl, h1, h2.1, Or.inr h2.2⟩⟩
      · rw [ite_eq_right_iff.mpr fun hy ↦ absurd hy h2] at hs
        cases Option.some.inj hs
        exact ⟨⟨fun _ ↦ rfl, fun ho ↦ absurd ho hnoO⟩,
          ⟨h1, rfl, rootNode, rfl, by simp [rootNode, A], ArenaNode.isRoot_mkRoot rootT⟩⟩
  refine ⟨A, ⟨σ, fun b _ he s hs ↦ hσ_leg b he s hs, ?_, ?_⟩, ?_⟩
  · intro body _ _ hna _
    simp only [σ, hna, ↓reduceIte]
    split_ifs
    · rfl
    · rfl
  · intro body hreach hmax
    by_contra hna
    rcases Nat.even_or_odd body.length with he | ho
    · have hsome : (σ body).isSome := by
        simp only [σ, hna, ↓reduceIte]
        split_ifs
        · rfl
        · rfl
      rcases Option.isSome_iff_exists.mp hsome with ⟨s, hs⟩
      exact hmax ⟨body ++ [s], s, rfl, hσ_leg body he s hs, fun _ ↦ hs⟩
    · cases hreach with
      | refl => exact absurd ho (by decide)
      | @tail pref _ hprev hlast =>
          rcases hlast with ⟨t, rfl, hleg, hσt⟩
          have hePref : Even pref.length := by
            simp only [List.length_append, List.length_singleton] at ho
            rcases ho with ⟨m, hm⟩; exact ⟨m, by omega⟩
          have hnaPref : ¬ HasInitialAnswer pref :=
            fun h ↦ hna (hasInitialAnswer_append_singleton.mpr (Or.inl h))
          have htEq : t = pQStep := by
            have ht := hσt hePref
            simp only [σ, hnaPref, ↓reduceIte] at ht
            split_ifs at ht with h2
            · cases Option.some.inj ht
              exact absurd (hasInitialAnswer_append_singleton.mpr (Or.inr ⟨rfl, rfl, rfl⟩)) hna
            · exact (Option.some.inj ht).symm
          subst htEq
          let k := pref.length
          let oAns : Step Bool := ⟨⟨.O, .answer, .node rootNode⟩, some k⟩
          have hnotAns : ¬ IsAnsweredAt (pref ++ [pQStep]) k := by
            rintro ⟨u, hu, _, hptr⟩
            rcases List.mem_iff_getElem.mp hu with ⟨i, hi, rfl⟩
            have hlt := literalReach_ptr_lt (Relation.ReflTransGen.tail hprev
              ⟨pQStep, rfl, hleg, hσt⟩) i hi k hptr
            by_cases hi' : i < pref.length
            · omega
            · have heq : i = pref.length := by simp at hi; omega
              subst heq; simp [pQStep] at hptr
          have hoLeg : LiteralIsLegalStep A true [] (pref ++ [pQStep]) oAns := by
            refine ⟨⟨fun he ↦ absurd he (Nat.not_even_iff_odd.mpr ho), fun _ ↦ rfl⟩,
              ⟨by simp [k], rootNode, by simp [k, pQStep], by simp [k, pQStep], hnotAns, rfl,
                by simp [k, pQStep, oAns], fun h ↦ by cases h⟩⟩
          exact hmax ⟨(pref ++ [pQStep]) ++ [oAns], oAns, rfl, hoLeg,
            fun he ↦ absurd he (Nat.not_even_iff_odd.mpr ho)⟩
  · intro hwin
    rcases hwin [] (by simp) with ⟨τ, hτ⟩
    have hno_win : ∀ body, Acc (fun b' b ↦ IsSigmaStep A true [] τ b b') body →
        SigmaReachable A true [] τ body → (∀ t ∈ body, t.move.kind = .question) →
        (Odd body.length → ∃ pref, body = pref ++ [pQStep]) → False := by
      intro body hacc
      induction hacc with
      | intro b _ ih =>
          intro hreach hallQ hoddP
          rcases Nat.even_or_odd b.length with he | ho
          · have hna : ¬ HasInitialAnswer b := by
              rintro ⟨t, ht, _, hmk, _⟩
              have hq := hallQ t ht
              rw [hmk] at hq
              cases hq
            cases hτb : τ b with
            | none =>
                apply hna
                apply hτ.maximalWins b hreach
                rintro ⟨b', s, _, _, hσs⟩
                rw [hτb] at hσs
                cases hσs he
            | some s =>
                have hsLeg := hτ.coherence b hreach he s hτb
                have hsP := hsLeg.player_of_even he
                have hsRootQ : s = pQStep := by
                  rcases hsLeg with ⟨_, hbody⟩
                  rcases s with ⟨⟨p, mk, d⟩, ptr⟩
                  cases hsP
                  cases mk with
                  | question =>
                      cases ptr with
                      | none =>
                          rcases hbody with ⟨_, _, v, hv, hA, hroot⟩
                          cases hv
                          have hvr : v.root = rootT :=
                            Set.mem_singleton_iff.mp (ArenaNode.inArena_iff.mp hA)
                          have : v = rootNode := ArenaNode.ext
                            (hvr.trans (ArenaNode.root_mkRoot rootT).symm)
                            ((ArenaNode.isRoot_iff.mp hroot).trans
                              (ArenaNode.path_mkRoot rootT).symm)
                          cases this
                          rfl
                      | some idx =>
                          rcases hbody with ⟨hk, u, v, _, hu, _, _, _, hch, hp, _⟩
                          have hbuO : (b[idx]).move.player = .O := by
                            cases h : (b[idx]).move.player with
                            | P => simp [h] at hp
                            | O => rfl
                          have huO := ((hreach.isPlay.question_polarity (b[idx])
                            (List.getElem_mem hk) (hallQ _ (List.getElem_mem hk)) u hu).2).mpr hbuO
                          have huRoot : u.root = rootT := Set.mem_singleton_iff.mp
                            (ArenaNode.inArena_iff.mp
                              (hreach.isPlay.node_inArena (b[idx]) (List.getElem_mem hk) u hu))
                          cases up : u.path with
                          | nil =>
                              rw [ArenaNode.isONode_iff, ArenaNode.depth_eq, up] at huO
                              exact absurd huO (by decide)
                          | cons w rest =>
                              have hval := u.valid
                              rw [huRoot, up, validPath_cons] at hval
                              rcases hval with ⟨hw, hrest⟩
                              have hwEq : w = leafF := by simpa [rootT] using hw
                              subst hwEq
                              cases rest with
                              | nil =>
                                  have hsub : v.subtree ∈ u.subtree.children :=
                                    hch.subtree_mem_children
                                  rw [ArenaNode.subtree_eq, up] at hsub
                                  simp [leafF] at hsub
                              | cons w' rest' =>
                                  rw [validPath_cons] at hrest
                                  rcases hrest with ⟨hw', _⟩
                                  simp [leafF] at hw'
                  | answer =>
                      cases ptr with
                      | none =>
                          rcases hbody with ⟨_, _, _, _, hr⟩
                          rcases hr with hm | ⟨t, ht, _, hmk, _⟩
                          · exact absurd hm List.not_mem_nil
                          · have hq := hallQ t ht
                            rw [hmk] at hq
                            cases hq
                      | some idx =>
                          rcases hbody with ⟨_, u, _, _, _, _, _, _, hlab⟩
                          rcases hlab rfl with hm | ⟨t, ht, _, hmk, _⟩
                          · exact absurd hm List.not_mem_nil
                          · have hq := hallQ t ht
                            rw [hmk] at hq
                            cases hq
                subst hsRootQ
                have hstep1 : IsSigmaStep A true [] τ b (b ++ [pQStep]) :=
                  ⟨pQStep, rfl, hsLeg, fun _ ↦ hτb⟩
                have hallQ1 : ∀ t ∈ b ++ [pQStep], t.move.kind = .question := fun t ht ↦ by
                  rcases List.mem_append.mp ht with htb | hts
                  · exact hallQ t htb
                  · cases List.mem_singleton.mp hts
                    rfl
                exact ih (b ++ [pQStep]) hstep1 (hreach.step hstep1) hallQ1 fun _ ↦ ⟨b, rfl⟩
          · rcases hoddP ho with ⟨pref, rfl⟩
            let k := pref.length
            let oQStep : Step Bool := ⟨⟨.O, .question, .node childNode⟩, some k⟩
            have hnotAns : ¬ IsAnsweredAt (pref ++ [pQStep]) k := by
              rintro ⟨t, ht, hmk, _⟩
              have hq := hallQ t ht
              rw [hmk] at hq
              cases hq
            have hnodup : ∀ t ∈ pref ++ [pQStep],
                ¬ (t.move.kind = .question ∧ t.ptr = some k ∧ t.move.datum = .node childNode) := by
              intro t ht ⟨_, hptr, _⟩
              rcases List.mem_iff_getElem.mp ht with ⟨i, hi, rfl⟩
              have hlt := hreach.isPlay.ptr_lt i hi k hptr
              by_cases hi' : i < pref.length
              · omega
              · have heq : i = pref.length := by simp at hi; omega
                subst heq; simp [pQStep] at hptr
            have hoLeg : IsLegalStep A true [] (pref ++ [pQStep]) oQStep :=
              ⟨⟨fun he' ↦ absurd he' (Nat.not_even_iff_odd.mpr ho), fun _ ↦ rfl⟩,
                ⟨by simp [k], rootNode, childNode, by simp [k, pQStep], by simp [k, pQStep],
                  hnotAns, rfl, by simp [childNode, rootNode, A],
                  ArenaNode.isChild_mkChild rootNode leafF hleafF,
                  by simp [k, pQStep, oQStep], fun _ ↦ hnodup⟩⟩
            have hstep2 :
                IsSigmaStep A true [] τ (pref ++ [pQStep]) ((pref ++ [pQStep]) ++ [oQStep]) :=
              ⟨oQStep, rfl, hoLeg, fun he' ↦ absurd he' (Nat.not_even_iff_odd.mpr ho)⟩
            have hallQ2 : ∀ t ∈ (pref ++ [pQStep]) ++ [oQStep], t.move.kind = .question := by
              intro t ht
              rcases List.mem_append.mp ht with ht1 | ht2
              · exact hallQ t ht1
              · cases List.mem_singleton.mp ht2; rfl
            have he2 : Even ((pref ++ [pQStep]) ++ [oQStep]).length := by
              rw [List.length_append, List.length_singleton]; exact Odd.add_one ho
            exact ih ((pref ++ [pQStep]) ++ [oQStep]) hstep2 (hreach.step hstep2) hallQ2
              fun ho2 ↦ absurd he2 (Nat.not_even_iff_odd.mpr ho2)
    exact hno_win [] hτ.wellFounded (.nil _ _ _ _) (fun _ h ↦ absurd h List.not_mem_nil)
      (fun ho ↦ absurd (⟨0, rfl⟩ : Even 0) (Nat.not_even_iff_odd.mpr ho))

end Papers.arxiv_2607_13855
