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

public import Papers.arxiv_2607_13855.Translation

import Mathlib.Data.Finset.Card

/-!
# Sub-Play Relocation and Simulation Invariant for Game Soundness

Auxiliary node-relocation operations, finite-product well-foundedness (`acc_pi_finset`),
occurrence-tagged sub-play projections, the `(App)` strategy combinator `appStrategy`, and the
odd-step preservation of the simulation invariant `SimInv` used in the proof of Theorem 14
(`\label{thm:game-soundness}`, lines 810–892) of Waddington, Gheorghiu, and Pym (*Inferentialist
Game Semantics*, `arXiv:2607.13855v2`).

All results are proved under standard Lean axioms over an arbitrary universe-polymorphic atom
carrier `At : Type u`.

## Main declarations

- **Node relocation**: `mkChalNode`, `relocNode`, `unrelocNode` and their structural lemmas.
- **Finite-product accessibility**: `acc_pi_finset`.
- **Tagged sub-play simulation**: `SimTag`, `subProj`, `stepTag`, `tagList`, `ambIdx`, `chalIdx`,
  `liftPStep`, `appStrategy`, `tagAt`, `SubMatch`, `SimInv`, `SimInv.extend`.
-/

universe u

public section

namespace Papers.arxiv_2607_13855

/-! ### Sub-Tree Node Relocation -/

/-- The Opponent challenge node at immediate child subtree `U ∈ Ψ.children` of root tree `Ψ`. -/
def mkChalNode {At : Type u} (Ψ U : AtomicTree At) (hU : U ∈ Ψ.children) : ArenaNode At :=
  (ArenaNode.mkRoot Ψ).mkChild U (by simpa using hU)

/-- The root tree of `mkChalNode Ψ U hU` is `Ψ`. -/
@[simp] theorem mkChalNode_root {At : Type u} (Ψ U : AtomicTree At) (hU : U ∈ Ψ.children) :
    (mkChalNode Ψ U hU).root = Ψ := by
  simp [mkChalNode]

/-- The subtree at `mkChalNode Ψ U hU` is `U`. -/
@[simp] theorem mkChalNode_subtree {At : Type u} (Ψ U : AtomicTree At) (hU : U ∈ Ψ.children) :
    (mkChalNode Ψ U hU).subtree = U := by
  simp [mkChalNode]

/-- The label of `mkChalNode Ψ U hU` is `U.label`. -/
@[simp] theorem mkChalNode_label {At : Type u} (Ψ U : AtomicTree At) (hU : U ∈ Ψ.children) :
    (mkChalNode Ψ U hU).label = U.label := by
  simp [mkChalNode]

/-- Extending `ArenaNode.mkRoot Ψ` to child `U` coincides with `mkChalNode Ψ U hU`. -/
theorem mkChild_mkRoot_eq_mkChalNode {At : Type u} (Ψ U : AtomicTree At) (hU : U ∈ Ψ.children)
    (hU' : U ∈ (ArenaNode.mkRoot Ψ).subtree.children) :
    (ArenaNode.mkRoot Ψ).mkChild U hU' = mkChalNode Ψ U hU := by
  apply ArenaNode.ext
  · simp [mkChalNode]
  · simp [mkChalNode]

/-- Relocates an arena node `v` rooted in `U.children` to the copy sitting below `U` inside `Ψ`. -/
def relocNode {At : Type u} (Ψ U : AtomicTree At) (hU : U ∈ Ψ.children)
    (v : ArenaNode At) (hv : v.root ∈ U.children) : ArenaNode At :=
  ⟨Ψ, U :: v.root :: v.path,
    (validPath_cons Ψ U _).mpr ⟨hU, (validPath_cons U v.root v.path).mpr ⟨hv, v.valid⟩⟩⟩

/-- Inverse relocation stripping the top two path steps `U :: V :: rest` back to `(V, rest)`. -/
def unrelocNode {At : Type u} (w : ArenaNode At) : ArenaNode At :=
  match hp : w.path with
  | _ :: V :: rest =>
      ⟨V, rest, by
        have hv := w.valid
        rw [hp, validPath_cons, validPath_cons] at hv
        exact hv.2.2⟩
  | _ => w

private lemma unrelocNode_of_path {At : Type u} {w : ArenaNode At} {U V : AtomicTree At}
    {rest : List (AtomicTree At)} (h : w.path = U :: V :: rest) :
    (unrelocNode w).root = V ∧ (unrelocNode w).path = rest := by
  rcases w with ⟨r, p, _⟩
  dsimp only at h
  subst h
  exact ⟨rfl, rfl⟩

/-- The root tree of `relocNode Ψ U hU v hv` is `Ψ`. -/
@[simp] theorem relocNode_root {At : Type u} (Ψ U : AtomicTree At) (hU : U ∈ Ψ.children)
    (v : ArenaNode At) (hv : v.root ∈ U.children) : (relocNode Ψ U hU v hv).root = Ψ := by
  rfl

/-- Relocation preserves node labels. -/
@[simp] theorem relocNode_label {At : Type u} (Ψ U : AtomicTree At) (hU : U ∈ Ψ.children)
    (v : ArenaNode At) (hv : v.root ∈ U.children) :
    (relocNode Ψ U hU v hv).label = v.label := by
  rw [ArenaNode.label_eq, ArenaNode.label_eq, ArenaNode.subtree_eq, ArenaNode.subtree_eq]
  rcases v with ⟨r, p, _⟩
  cases p with
  | nil => simp [relocNode, List.getLast?_eq_some_getLast]
  | cons _ _ => simp [relocNode, List.getLast?_eq_some_getLast]

/-- `unrelocNode` is left-inverse to `relocNode`. -/
@[simp] theorem unrelocNode_relocNode {At : Type u} (Ψ U : AtomicTree At) (hU : U ∈ Ψ.children)
    (v : ArenaNode At) (hv : v.root ∈ U.children) :
    unrelocNode (relocNode Ψ U hU v hv) = v := by
  apply ArenaNode.ext
  · rfl
  · rfl

/-- `relocNode Ψ U hU` is injective on nodes rooted in `U.children`. -/
theorem relocNode_injective {At : Type u} (Ψ U : AtomicTree At) (hU : U ∈ Ψ.children)
    {v₁ v₂ : ArenaNode At} (hv₁ : v₁.root ∈ U.children) (hv₂ : v₂.root ∈ U.children)
    (h : relocNode Ψ U hU v₁ hv₁ = relocNode Ψ U hU v₂ hv₂) : v₁ = v₂ := by
  have h' := congrArg unrelocNode h
  rwa [unrelocNode_relocNode, unrelocNode_relocNode] at h'

/-- Relocating a root node in `U.children` yields an immediate child of `mkChalNode Ψ U hU`. -/
theorem isChild_relocNode_of_isRoot {At : Type u} (Ψ U : AtomicTree At) (hU : U ∈ Ψ.children)
    {v : ArenaNode At} (hv : v.root ∈ U.children) (hr : v.isRoot) :
    (mkChalNode Ψ U hU).IsChild (relocNode Ψ U hU v hv) := by
  rw [ArenaNode.isChild_iff]
  refine ⟨v.root, by simp [mkChalNode, relocNode], ?_⟩
  rw [ArenaNode.isRoot_iff] at hr
  simp [mkChalNode, relocNode, hr]

/-- Relocation preserves the immediate-child relation `ArenaNode.IsChild`. -/
theorem isChild_relocNode_of_isChild {At : Type u} (Ψ U : AtomicTree At) (hU : U ∈ Ψ.children)
    {u v : ArenaNode At} (hu : u.root ∈ U.children) (huv : u.IsChild v) :
    (relocNode Ψ U hU u hu).IsChild (relocNode Ψ U hU v
      (by
        rcases ArenaNode.isChild_iff.mp huv with ⟨_, hr, _⟩
        exact hr ▸ hu)) := by
  rcases ArenaNode.isChild_iff.mp huv with ⟨W, hr, hp⟩
  rw [ArenaNode.isChild_iff]
  exact ⟨W, rfl, by simp [relocNode, hr, hp]⟩

/-- Any child of a relocated node comes from a child in `U.children` via `unrelocNode`. -/
theorem unrelocNode_isChild_of_relocNode_isChild {At : Type u} (Ψ U : AtomicTree At)
    (hU : U ∈ Ψ.children) {u w : ArenaNode At} (hu : u.root ∈ U.children)
    (hch : (relocNode Ψ U hU u hu).IsChild w) :
    u.IsChild (unrelocNode w) ∧
      ∃ (hw : (unrelocNode w).root ∈ U.children), relocNode Ψ U hU (unrelocNode w) hw = w := by
  rcases ArenaNode.isChild_iff.mp hch with ⟨W, hr, hp⟩
  have hpath : w.path = U :: u.root :: (u.path ++ [W]) := by simpa [relocNode] using hp
  rcases unrelocNode_of_path hpath with ⟨hunr_r, hunr_p⟩
  refine ⟨ArenaNode.isChild_iff.mpr ⟨W, hunr_r, hunr_p⟩, hunr_r ▸ hu, ?_⟩
  exact ArenaNode.ext hr.symm (by simp [relocNode, hpath, hunr_r, hunr_p])

/-- Every question in a valid play that has reached an initial answer is answered. -/
theorem all_questions_answered_of_hasInitialAnswer {At : Type u} {A : AtomicArena At}
    {r : At} {init : List At} {body : List (Step At)} (h : IsPlay A r init body)
    (hi : HasInitialAnswer body) :
    ∀ (k : ℕ) (hk : k < body.length), (body[k]).move.kind = .question → IsAnsweredAt body k := by
  induction h with
  | nil => exact absurd hi not_hasInitialAnswer_nil
  | @snoc b s hb hstep _ =>
      rcases hasInitialAnswer_append_singleton.mp hi with hib | hs
      · exact absurd hstep (IsLegalStep.not_of_hasInitialAnswer hb hib s)
      · rcases isInitialAnswerStep_iff.mp hs with ⟨_, hmk, hptr⟩
        rcases isLegalStep_iff.mp hstep with ⟨_, hbody⟩
        rcases s with ⟨⟨p, mk, d⟩, ptr⟩
        cases hmk
        cases hptr
        rcases hbody with ⟨_, _, _, hall, _⟩
        intro k hk hq
        have hlt : k < b.length := by
          by_contra hge
          have heq : k = b.length := by
            simp at hk
            omega
          subst heq
          simp at hq
        rw [List.getElem_append_left hlt] at hq
        exact (hall k hlt hq).mono_append

/-- Finite-product accessibility on coordinates indexed by a finite set `K`. -/
theorem acc_pi_finset {ι : Type u} {β : ι → Type u} {r : ∀ i, β i → β i → Prop}
    (K : Finset ι) :
    ∀ (f : ∀ i, β i), (∀ i ∈ K, Acc (r i) (f i)) →
      Acc (fun g f ↦ ∃ i ∈ K, r i (g i) (f i) ∧ ∀ j ∈ K, j ≠ i → g j = f j) f := by
  classical
  induction K using Finset.induction_on with
  | empty =>
      intro f _
      exact Acc.intro f fun _ ⟨_, hi, _⟩ ↦ (Finset.notMem_empty _ hi).elim
  | @insert a s has ihs =>
      intro f hf
      have hgen : ∀ (x : β a), Acc (r a) x → ∀ (g : ∀ i, β i), g a = x →
          (∀ i ∈ s, Acc (r i) (g i)) →
            Acc (fun h g ↦ ∃ i ∈ insert a s, r i (h i) (g i) ∧
              ∀ j ∈ insert a s, j ≠ i → h j = g j) g := by
        intro x hx
        induction hx with
        | intro x _ ihx =>
            intro g hga hgs
            induction ihs g hgs with
            | intro g' _ ihg' =>
                refine Acc.intro g' fun h ⟨i, hi, hri, hoth⟩ ↦ ?_
                rcases Finset.mem_insert.mp hi with rfl | his
                · refine ihx (h i) (hga ▸ hri) h rfl fun j hj ↦ ?_
                  rw [hoth j (Finset.mem_insert_of_mem hj) (fun hji ↦ has (hji ▸ hj))]
                  exact hgs j hj
                · refine ihg' h ⟨i, his, hri, fun j hj hji ↦
                    hoth j (Finset.mem_insert_of_mem hj) hji⟩
                    ((hoth a (Finset.mem_insert_self a s) (fun hai ↦ has (hai ▸ his))).trans hga)
                    fun j hj ↦ ?_
                  by_cases hji : j = i
                  · subst hji
                    exact (hgs j hj).inv hri
                  · rw [hoth j (Finset.mem_insert_of_mem hj) hji]
                    exact hgs j hj
      exact hgen (f a) (hf a (Finset.mem_insert_self a s)) f rfl
        (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### Occurrence Tags, Sub-Play Projections, and `(App)` Strategy Combinator -/

/-- Classification tag attached to each ambient play step during an `(App)` simulation. -/
inductive SimTag (At : Type u) : Type u
  | rootQ
  | concede
  | finalAns
  | challenge (U : AtomicTree At)
  | sub (U : AtomicTree At) (simPos : ℕ) (reloc : Bool) (simStep : Step At)

/-- Extracts the simulated sub-play for child `U` from a tagged ambient history `acc`. -/
noncomputable def subProj {At : Type u} (U : AtomicTree At)
    (acc : List (Step At × SimTag At)) : List (Step At) := by
  classical
  exact acc.filterMap fun p ↦ match p.2 with
    | .sub V _ _ ss => if V = U then some ss else none
    | _ => none

/-- The sub-play projection of the empty history is empty. -/
@[simp] theorem subProj_nil {At : Type u} (U : AtomicTree At) : subProj U [] = [] := by
  classical
  simp [subProj]

/-- Appending a `.sub U` step extends `subProj U` by `ss`. -/
theorem subProj_snoc_sub_eq {At : Type u} (U : AtomicTree At) (acc : List (Step At × SimTag At))
    (s : Step At) (pos : ℕ) (reloc : Bool) (ss : Step At) :
    subProj U (acc ++ [(s, .sub U pos reloc ss)]) = subProj U acc ++ [ss] := by
  classical
  simp [subProj, List.filterMap_append]

/-- Appending a `.sub V` step for `V ≠ U` leaves `subProj U` unchanged. -/
theorem subProj_snoc_sub_ne {At : Type u} {U V : AtomicTree At} (h : V ≠ U)
    (acc : List (Step At × SimTag At)) (s : Step At) (pos : ℕ) (reloc : Bool) (ss : Step At) :
    subProj U (acc ++ [(s, .sub V pos reloc ss)]) = subProj U acc := by
  classical
  simp [subProj, List.filterMap_append, h]

/-- Appending `.rootQ` leaves `subProj U` unchanged. -/
theorem subProj_snoc_rootQ {At : Type u} (U : AtomicTree At) (acc : List (Step At × SimTag At))
    (s : Step At) : subProj U (acc ++ [(s, .rootQ)]) = subProj U acc := by
  classical
  simp [subProj, List.filterMap_append]

/-- Appending `.concede` leaves `subProj U` unchanged. -/
theorem subProj_snoc_concede {At : Type u} (U : AtomicTree At) (acc : List (Step At × SimTag At))
    (s : Step At) : subProj U (acc ++ [(s, .concede)]) = subProj U acc := by
  classical
  simp [subProj, List.filterMap_append]

/-- Appending `.finalAns` leaves `subProj U` unchanged. -/
theorem subProj_snoc_finalAns {At : Type u} (U : AtomicTree At) (acc : List (Step At × SimTag At))
    (s : Step At) : subProj U (acc ++ [(s, .finalAns)]) = subProj U acc := by
  classical
  simp [subProj, List.filterMap_append]

/-- Appending `.challenge V` leaves `subProj U` unchanged. -/
theorem subProj_snoc_challenge {At : Type u} (U V : AtomicTree At)
    (acc : List (Step At × SimTag At)) (s : Step At) :
    subProj U (acc ++ [(s, .challenge V)]) = subProj U acc := by
  classical
  simp [subProj, List.filterMap_append]

/-- Computes the simulation tag of a newly appended step `s` after tagged history `acc`. -/
noncomputable def stepTag {At : Type u} (acc : List (Step At × SimTag At)) (s : Step At) :
    SimTag At := by
  classical
  exact if acc = [] then .rootQ
  else if Even acc.length then
    match s.move.kind, s.ptr with
    | .answer, none => .finalAns
    | _, none =>
        match acc.getLast? with
        | some (_, .challenge U) => .sub U (subProj U acc).length false s
        | some (_, .sub U _ _ _) => .sub U (subProj U acc).length false s
        | _ => .finalAns
    | .answer, some k =>
        match acc[k]? with
        | some (_, .challenge U) =>
            .sub U (subProj U acc).length false ⟨⟨.P, .answer, .atom U.label⟩, none⟩
        | some (_, .sub U pos reloc _) =>
            let d := match s.move.datum with
              | .node w => if reloc then .node (unrelocNode w) else .node w
              | .atom a => .atom a
            .sub U (subProj U acc).length reloc ⟨⟨s.move.player, .answer, d⟩, some pos⟩
        | _ => .finalAns
    | .question, some k =>
        match acc[k]? with
        | some (_, .challenge U) =>
            let d := match s.move.datum with
              | .node w => .node (unrelocNode w)
              | .atom a => .atom a
            .sub U (subProj U acc).length true ⟨⟨s.move.player, .question, d⟩, none⟩
        | some (_, .sub U pos reloc _) =>
            let d := match s.move.datum with
              | .node w => if reloc then .node (unrelocNode w) else .node w
              | .atom a => .atom a
            .sub U (subProj U acc).length reloc ⟨⟨s.move.player, .question, d⟩, some pos⟩
        | _ => .finalAns
  else
    match s.ptr with
    | some 0 =>
        if s.move.kind = .answer then .concede
        else match s.move.datum with
          | .node w => .challenge w.subtree
          | .atom _ => .concede
    | some k =>
        match acc[k]? with
        | some (_, .sub U pos reloc _) =>
            let d := match s.move.datum with
              | .node w => if reloc then .node (unrelocNode w) else .node w
              | .atom a => .atom a
            .sub U (subProj U acc).length reloc ⟨⟨s.move.player, s.move.kind, d⟩, some pos⟩
        | _ => .concede
    | none => .concede

/-- On an empty history, `stepTag` assigns `.rootQ`. -/
@[simp] theorem stepTag_nil {At : Type u} (s : Step At) : stepTag [] s = .rootQ := by
  classical
  simp [stepTag]

/-- On a nonempty even history, an initial-answer step receives tag `.finalAns`. -/
theorem stepTag_even_finalAns {At : Type u} {acc : List (Step At × SimTag At)}
    (hne : acc ≠ []) (he : Even acc.length) (pl : Player) (d : MoveDatum At) :
    stepTag acc ⟨⟨pl, .answer, d⟩, none⟩ = .finalAns := by
  classical
  simp [stepTag, hne, he]

/-- On a nonempty even history, answering challenge `c` tags the simulated initial answer. -/
theorem stepTag_even_ans_chal {At : Type u} {acc : List (Step At × SimTag At)}
    (hne : acc ≠ []) (he : Even acc.length) {c : ℕ} {sc : Step At} {U : AtomicTree At}
    (hc : acc[c]? = some (sc, .challenge U)) (pl : Player) (d : MoveDatum At) :
    stepTag acc ⟨⟨pl, .answer, d⟩, some c⟩ =
      .sub U (subProj U acc).length false ⟨⟨.P, .answer, .atom U.label⟩, none⟩ := by
  classical
  simp [stepTag, hne, he, hc]

/-- On a nonempty even history, answering a `.sub U` step tags the simulated sub-answer. -/
theorem stepTag_even_ans_sub {At : Type u} {acc : List (Step At × SimTag At)}
    (hne : acc ≠ []) (he : Even acc.length) {k pos : ℕ} {sk ssk : Step At}
    {U : AtomicTree At} {reloc : Bool} (hk : acc[k]? = some (sk, .sub U pos reloc ssk))
    (pl : Player) (w : ArenaNode At) :
    stepTag acc ⟨⟨pl, .answer, .node w⟩, some k⟩ =
      .sub U (subProj U acc).length reloc
        ⟨⟨pl, .answer, if reloc then .node (unrelocNode w) else .node w⟩, some pos⟩ := by
  classical
  simp [stepTag, hne, he, hk]

/-- On a nonempty even history, questioning a child of challenge `c` tags a relocated root
question. -/
theorem stepTag_even_q_chal {At : Type u} {acc : List (Step At × SimTag At)}
    (hne : acc ≠ []) (he : Even acc.length) {c : ℕ} {sc : Step At} {U : AtomicTree At}
    (hc : acc[c]? = some (sc, .challenge U)) (pl : Player) (w : ArenaNode At) :
    stepTag acc ⟨⟨pl, .question, .node w⟩, some c⟩ =
      .sub U (subProj U acc).length true ⟨⟨pl, .question, .node (unrelocNode w)⟩, none⟩ := by
  classical
  simp [stepTag, hne, he, hc]

/-- On a nonempty even history ending in `.challenge U`, a root question in `A` is tagged in
sub-play `U`. -/
theorem stepTag_even_q_none_chal {At : Type u} {acc : List (Step At × SimTag At)}
    (hne : acc ≠ []) (he : Even acc.length) {sl : Step At} {U : AtomicTree At}
    (hlast : acc.getLast? = some (sl, .challenge U)) (pl : Player) (d : MoveDatum At) :
    stepTag acc ⟨⟨pl, .question, d⟩, none⟩ =
      .sub U (subProj U acc).length false ⟨⟨pl, .question, d⟩, none⟩ := by
  classical
  simp [stepTag, hne, he, hlast]

/-- On a nonempty even history ending in `.sub U`, a root question in `A` is tagged in
sub-play `U`. -/
theorem stepTag_even_q_none_sub {At : Type u} {acc : List (Step At × SimTag At)}
    (hne : acc ≠ []) (he : Even acc.length) {sl ss0 : Step At} {U : AtomicTree At}
    {p0 : ℕ} {r0 : Bool} (hlast : acc.getLast? = some (sl, .sub U p0 r0 ss0))
    (pl : Player) (d : MoveDatum At) :
    stepTag acc ⟨⟨pl, .question, d⟩, none⟩ =
      .sub U (subProj U acc).length false ⟨⟨pl, .question, d⟩, none⟩ := by
  classical
  simp [stepTag, hne, he, hlast]

/-- On a nonempty even history, questioning a child of a `.sub U` step tags a sub-question. -/
theorem stepTag_even_q_sub {At : Type u} {acc : List (Step At × SimTag At)}
    (hne : acc ≠ []) (he : Even acc.length) {k pos : ℕ} {sk ssk : Step At}
    {U : AtomicTree At} {reloc : Bool} (hk : acc[k]? = some (sk, .sub U pos reloc ssk))
    (pl : Player) (w : ArenaNode At) :
    stepTag acc ⟨⟨pl, .question, .node w⟩, some k⟩ =
      .sub U (subProj U acc).length reloc
        ⟨⟨pl, .question, if reloc then .node (unrelocNode w) else .node w⟩, some pos⟩ := by
  classical
  simp [stepTag, hne, he, hk]

/-- Builds the full tagged history from a raw play body `body`. -/
noncomputable def tagList {At : Type u} (body : List (Step At)) :
    List (Step At × SimTag At) :=
  body.foldl (fun acc s ↦ acc ++ [(s, stepTag acc s)]) []

/-- The tagged history of the empty body is empty. -/
@[simp] theorem tagList_nil {At : Type u} : tagList ([] : List (Step At)) = [] := by
  rfl

/-- Appending a step appends `(s, stepTag (tagList body) s)` to `tagList body`. -/
theorem tagList_snoc {At : Type u} (body : List (Step At)) (s : Step At) :
    tagList (body ++ [s]) = tagList body ++ [(s, stepTag (tagList body) s)] := by
  simp [tagList]

/-- `tagList body` has the same length as `body`. -/
@[simp] theorem tagList_length {At : Type u} (body : List (Step At)) :
    (tagList body).length = body.length := by
  induction body using List.reverseRecOn with
  | nil => rfl
  | append_singleton b s ih => simp [tagList_snoc, ih]

private lemma tagList_fst {At : Type u} (body : List (Step At)) :
    (tagList body).map Prod.fst = body := by
  induction body using List.reverseRecOn with
  | nil => rfl
  | append_singleton b s ih => simp [tagList_snoc, ih]

private lemma tagList_getElem_fst {At : Type u} (body : List (Step At)) {i : ℕ}
    (hi : i < body.length) :
    ((tagList body)[i]'(by rw [tagList_length]; exact hi)).1 = body[i] := by
  have h := congrArg (fun l : List (Step At) ↦ l[i]?) (tagList_fst body)
  simp only [List.getElem?_map, List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem (by rw [tagList_length]; exact hi : i < (tagList body).length),
    Option.map_some, Option.some.injEq] at h
  exact h

/-- `tagList body` is nonempty whenever `body` has positive length. -/
theorem tagList_ne_nil_of_pos {At : Type u} {body : List (Step At)} (hne : 0 < body.length) :
    tagList body ≠ [] := by
  intro h
  have hlen := congrArg List.length h
  rw [tagList_length, List.length_nil] at hlen
  omega

/-- Finds the ambient body index corresponding to position `p` of sub-play `U`. -/
noncomputable def ambIdx {At : Type u} (acc : List (Step At × SimTag At))
    (U : AtomicTree At) (p : ℕ) : Option ℕ := by
  classical
  exact acc.findIdx? fun x ↦ match x.2 with
    | .sub V pos _ _ => decide (V = U ∧ pos = p)
    | _ => false

/-- Finds the ambient body index of the challenge `.challenge U`. -/
noncomputable def chalIdx {At : Type u} (acc : List (Step At × SimTag At))
    (U : AtomicTree At) : Option ℕ := by
  classical
  exact acc.findIdx? fun x ↦ match x.2 with
    | .challenge V => decide (V = U)
    | _ => false

/-- Transports a Proponent step `ss` from sub-play `U` into the ambient play for `Ψ`. -/
noncomputable def liftPStep {At : Type u} (Ψ U : AtomicTree At) (hU : U ∈ Ψ.children)
    (acc : List (Step At × SimTag At)) (c : ℕ) (ss : Step At) : Step At := by
  classical
  exact match ss.move.kind, ss.ptr with
  | .answer, none => ⟨⟨.P, .answer, .node (mkChalNode Ψ U hU)⟩, some c⟩
  | .question, none =>
      match ss.move.datum with
      | .node v =>
          if hv : v.root ∈ U.children then
            ⟨⟨.P, .question, .node (relocNode Ψ U hU v hv)⟩, some c⟩
          else ⟨ss.move, none⟩
      | .atom _ => ss
  | .question, some p =>
      match ambIdx acc U p with
      | some k =>
          match acc[k]?, ss.move.datum with
          | some (_, .sub _ _ true _), .node v =>
              if hv : v.root ∈ U.children then
                ⟨⟨.P, .question, .node (relocNode Ψ U hU v hv)⟩, some k⟩
              else ⟨ss.move, some k⟩
          | _, _ => ⟨ss.move, some k⟩
      | none => ss
  | .answer, some p =>
      match ambIdx acc U p with
      | some k =>
          match acc[k]? with
          | some (sk, _) => ⟨⟨.P, .answer, sk.move.datum⟩, some k⟩
          | none => ss
      | none => ss

/-- `liftPStep` maps a sub-play initial answer to an answer at `mkChalNode Ψ U hU`. -/
theorem liftPStep_ans_none {At : Type u} (Ψ U : AtomicTree At) (hU : U ∈ Ψ.children)
    (acc : List (Step At × SimTag At)) (c : ℕ) (pl : Player) (d : MoveDatum At) :
    liftPStep Ψ U hU acc c ⟨⟨pl, .answer, d⟩, none⟩ =
      ⟨⟨.P, .answer, .node (mkChalNode Ψ U hU)⟩, some c⟩ := by
  classical
  simp [liftPStep]

/-- `liftPStep` maps a sub-play non-initial answer to an answer at the ambient step `k`. -/
theorem liftPStep_ans_some {At : Type u} (Ψ U : AtomicTree At) (hU : U ∈ Ψ.children)
    (acc : List (Step At × SimTag At)) (c p k : ℕ) (sk : Step At) (tk : SimTag At)
    (hamb : ambIdx acc U p = some k) (hget : acc[k]? = some (sk, tk))
    (pl : Player) (d : MoveDatum At) :
    liftPStep Ψ U hU acc c ⟨⟨pl, .answer, d⟩, some p⟩ =
      ⟨⟨.P, .answer, sk.move.datum⟩, some k⟩ := by
  classical
  simp [liftPStep, hamb, hget]

/-- `liftPStep` relocates a root question in `U.children` below `mkChalNode Ψ U hU`. -/
theorem liftPStep_q_none_reloc {At : Type u} (Ψ U : AtomicTree At) (hU : U ∈ Ψ.children)
    (acc : List (Step At × SimTag At)) (c : ℕ) (pl : Player) (v : ArenaNode At)
    (hv : v.root ∈ U.children) :
    liftPStep Ψ U hU acc c ⟨⟨pl, .question, .node v⟩, none⟩ =
      ⟨⟨.P, .question, .node (relocNode Ψ U hU v hv)⟩, some c⟩ := by
  classical
  simp [liftPStep, hv]

/-- `liftPStep` leaves a root question outside `U.children` unchanged. -/
theorem liftPStep_q_none_keep {At : Type u} (Ψ U : AtomicTree At) (hU : U ∈ Ψ.children)
    (acc : List (Step At × SimTag At)) (c : ℕ) (pl : Player) (v : ArenaNode At)
    (hv : v.root ∉ U.children) :
    liftPStep Ψ U hU acc c ⟨⟨pl, .question, .node v⟩, none⟩ =
      ⟨⟨pl, .question, .node v⟩, none⟩ := by
  classical
  simp [liftPStep, hv]

/-- `liftPStep` keeps non-relocated child questions in `A` unchanged except for pointer `k`. -/
theorem liftPStep_q_some_false {At : Type u} (Ψ U : AtomicTree At) (hU : U ∈ Ψ.children)
    (acc : List (Step At × SimTag At)) (c p k : ℕ) (sk ssk : Step At)
    (hamb : ambIdx acc U p = some k) (hget : acc[k]? = some (sk, .sub U p false ssk))
    (pl : Player) (v : ArenaNode At) :
    liftPStep Ψ U hU acc c ⟨⟨pl, .question, .node v⟩, some p⟩ =
      ⟨⟨pl, .question, .node v⟩, some k⟩ := by
  classical
  simp [liftPStep, hamb, hget]

/-- `liftPStep` relocates child questions in a relocated sub-tree using `relocNode`. -/
theorem liftPStep_q_some_true {At : Type u} (Ψ U : AtomicTree At) (hU : U ∈ Ψ.children)
    (acc : List (Step At × SimTag At)) (c p k : ℕ) (sk ssk : Step At)
    (hamb : ambIdx acc U p = some k) (hget : acc[k]? = some (sk, .sub U p true ssk))
    (pl : Player) (v : ArenaNode At) (hv : v.root ∈ U.children) :
    liftPStep Ψ U hU acc c ⟨⟨pl, .question, .node v⟩, some p⟩ =
      ⟨⟨.P, .question, .node (relocNode Ψ U hU v hv)⟩, some k⟩ := by
  classical
  simp [liftPStep, hamb, hget, hv]

/-- Composite Proponent strategy for the `(App)` case at tree `Ψ` given sub-strategies `σU`. -/
noncomputable def appStrategy {At : Type u} (Ψ : AtomicTree At)
    (σU : AtomicTree At → Strategy At) (body : List (Step At)) : Option (Step At) := by
  classical
  exact if body = [] then some ⟨⟨.P, .question, .node (ArenaNode.mkRoot Ψ)⟩, none⟩
  else
    let acc := tagList body
    match acc.getLast? with
    | some (_, .concede) => some ⟨⟨.P, .answer, .atom Ψ.label⟩, none⟩
    | some (_, .challenge U) =>
        if hU : U ∈ Ψ.children then
          match σU U (subProj U acc) with
          | some ss => some (liftPStep Ψ U hU acc (acc.length - 1) ss)
          | none => none
        else none
    | some (_, .sub U _ _ _) =>
        if hU : U ∈ Ψ.children then
          match chalIdx acc U, σU U (subProj U acc) with
          | some c, some ss => some (liftPStep Ψ U hU acc c ss)
          | _, _ => none
        else none
    | _ => none

/-- On the empty body, `appStrategy` plays the root question at `Ψ`. -/
@[simp] theorem appStrategy_nil {At : Type u} (Ψ : AtomicTree At)
    (σU : AtomicTree At → Strategy At) :
    appStrategy Ψ σU [] = some ⟨⟨.P, .question, .node (ArenaNode.mkRoot Ψ)⟩, none⟩ := by
  classical
  simp [appStrategy]

/-- After Opponent concedes the root of `Ψ`, `appStrategy` answers the initial question. -/
theorem appStrategy_concede {At : Type u} (Ψ : AtomicTree At)
    (σU : AtomicTree At → Strategy At) {body : List (Step At)} (hne : body ≠ [])
    {sl : Step At} (hlast : (tagList body).getLast? = some (sl, .concede)) :
    appStrategy Ψ σU body = some ⟨⟨.P, .answer, .atom Ψ.label⟩, none⟩ := by
  classical
  simp [appStrategy, hne, hlast]

/-- Immediately after `.challenge U`, `appStrategy` lifts the response of `σU U`. -/
theorem appStrategy_challenge {At : Type u} (Ψ : AtomicTree At)
    (σU : AtomicTree At → Strategy At) {body : List (Step At)} (hne : body ≠ [])
    {sl : Step At} {U : AtomicTree At} (hU : U ∈ Ψ.children)
    (hlast : (tagList body).getLast? = some (sl, .challenge U))
    {ss : Step At} (hss : σU U (subProj U (tagList body)) = some ss) :
    appStrategy Ψ σU body =
      some (liftPStep Ψ U hU (tagList body) ((tagList body).length - 1) ss) := by
  classical
  simp [appStrategy, hne, hlast, hU, hss]

/-- After an Opponent sub-move in `U`, `appStrategy` lifts the response of `σU U`. -/
theorem appStrategy_sub {At : Type u} (Ψ : AtomicTree At)
    (σU : AtomicTree At → Strategy At) {body : List (Step At)} (hne : body ≠ [])
    {sl ss0 : Step At} {U : AtomicTree At} {p0 : ℕ} {r0 : Bool} (hU : U ∈ Ψ.children)
    (hlast : (tagList body).getLast? = some (sl, .sub U p0 r0 ss0))
    {c : ℕ} (hc : chalIdx (tagList body) U = some c)
    {ss : Step At} (hss : σU U (subProj U (tagList body)) = some ss) :
    appStrategy Ψ σU body = some (liftPStep Ψ U hU (tagList body) c ss) := by
  classical
  simp [appStrategy, hne, hlast, hU, hc, hss]

private lemma move_label_eq_of_datum_eq {At : Type u} {m₁ m₂ : Move At}
    (h : m₁.datum = m₂.datum) : m₁.label = m₂.label := by
  rcases m₁ with ⟨_, _, d₁⟩
  rcases m₂ with ⟨_, _, d₂⟩
  dsimp only at h
  cases h
  cases d₁ with
  | atom _ => simp
  | node _ => simp

/-- Retrieves the optional simulation tag at index `i` of `body`. -/
noncomputable def tagAt {At : Type u} (body : List (Step At)) (i : ℕ) : Option (SimTag At) :=
  ((tagList body)[i]?).map Prod.snd

/-- If `tagAt body i = some t`, then `i < body.length`. -/
theorem tagAt_lt {At : Type u} {body : List (Step At)} {i : ℕ} {t : SimTag At}
    (h : tagAt body i = some t) : i < body.length := by
  by_contra hge
  have hnone : (tagList body)[i]? = none := List.getElem?_eq_none (by rw [tagList_length]; omega)
  simp [tagAt, hnone] at h

/-- Appending a step preserves `tagAt` on all earlier indices `i < body.length`. -/
theorem tagAt_snoc_of_lt {At : Type u} (body : List (Step At)) (s : Step At) {i : ℕ}
    (hi : i < body.length) : tagAt (body ++ [s]) i = tagAt body i := by
  simp only [tagAt, tagList_snoc]
  rw [List.getElem?_append_left (by rw [tagList_length]; exact hi)]

/-- At `body.length`, `tagAt (body ++ [s])` equals `some (stepTag (tagList body) s)`. -/
theorem tagAt_snoc_self {At : Type u} (body : List (Step At)) (s : Step At) :
    tagAt (body ++ [s]) body.length = some (stepTag (tagList body) s) := by
  simp only [tagAt, tagList_snoc]
  rw [List.getElem?_append_right (by rw [tagList_length]), tagList_length, Nat.sub_self]
  rfl

/-- Unpacks `tagAt body i = some t` into `(tagList body)[i]? = some (body[i], t)`. -/
theorem tagAt_eq_some_getElem {At : Type u} {body : List (Step At)} {i : ℕ} {t : SimTag At}
    (h : tagAt body i = some t) :
    (tagList body)[i]? = some (body[i]'(tagAt_lt h), t) := by
  have hi := tagAt_lt h
  have hi' : i < (tagList body).length := by rw [tagList_length]; exact hi
  rw [List.getElem?_eq_getElem hi']
  simp only [tagAt, List.getElem?_eq_getElem hi', Option.map_some, Option.some.injEq] at h
  exact congrArg some (Prod.ext (tagList_getElem_fst body hi) h)

/-- Expresses `(tagList body).getLast?` in terms of `tagAt body (body.length - 1)`. -/
theorem getLast?_tagList_of_tagAt {At : Type u} {body : List (Step At)} {t : SimTag At}
    (hne : 0 < body.length) (ht : tagAt body (body.length - 1) = some t) :
    (tagList body).getLast? = some (body[body.length - 1]'(by omega), t) := by
  rw [List.getLast?_eq_getElem?, tagList_length]
  exact tagAt_eq_some_getElem ht

private lemma findIdx?_eq_some_of_unique {α : Type u} {l : List α} {p : α → Bool} {i : ℕ}
    (hi : i < l.length) (hpi : p l[i] = true)
    (huniq : ∀ (j : ℕ) (hj : j < l.length), p l[j] = true → j = i) :
    l.findIdx? p = some i := by
  rw [List.findIdx?_eq_some_iff_findIdx_eq]
  have hlt : l.findIdx p < l.length := by
    rw [List.findIdx_lt_length]
    exact ⟨l[i], List.getElem_mem hi, hpi⟩
  exact ⟨hi, huniq (l.findIdx p) hlt (List.findIdx_getElem (w := hlt))⟩

/-! ### Step Correspondence `SubMatch` and Simulation Invariant `SimInv` -/

/-- Step-level correspondence between an ambient step `s` at index `i` and a simulated step `ss`
in sub-play `U` opened at challenge index `c`. -/
def SubMatch {At : Type u} (A : AtomicArena At) (Ψ U : AtomicTree At)
    (hU : U ∈ Ψ.children) (body : List (Step At)) (c i : ℕ) (reloc : Bool)
    (s ss : Step At) : Prop :=
  (ss = ⟨⟨.P, .answer, .atom U.label⟩, none⟩ ∧ reloc = false ∧
    s = ⟨⟨.P, .answer, .node (mkChalNode Ψ U hU)⟩, some c⟩) ∨
  (¬ (ss.move.kind = .answer ∧ ss.ptr = none) ∧
    s.move.player = ss.move.player ∧ s.move.kind = ss.move.kind ∧
    (reloc = false → s.move.datum = ss.move.datum ∧
      (∀ v, ss.move.datum = .node v → v.inArena A)) ∧
    (reloc = true → ∃ (v : ArenaNode At) (hv : v.root ∈ U.children),
      ss.move.datum = .node v ∧ s.move.datum = .node (relocNode Ψ U hU v hv)) ∧
    (ss.ptr = none → (reloc = false ∧ s.ptr = none) ∨ (reloc = true ∧ s.ptr = some c)) ∧
    (∀ q, ss.ptr = some q → ∃ k < i, ∃ ssk,
      tagAt body k = some (.sub U q reloc ssk) ∧ s.ptr = some k))

/-- Characterization of `SubMatch`. -/
theorem subMatch_iff {At : Type u} {A : AtomicArena At} {Ψ U : AtomicTree At}
    {hU : U ∈ Ψ.children} {body : List (Step At)} {c i : ℕ} {reloc : Bool}
    {s ss : Step At} :
    SubMatch A Ψ U hU body c i reloc s ss ↔
      (ss = ⟨⟨.P, .answer, .atom U.label⟩, none⟩ ∧ reloc = false ∧
        s = ⟨⟨.P, .answer, .node (mkChalNode Ψ U hU)⟩, some c⟩) ∨
      (¬ (ss.move.kind = .answer ∧ ss.ptr = none) ∧
        s.move.player = ss.move.player ∧ s.move.kind = ss.move.kind ∧
        (reloc = false → s.move.datum = ss.move.datum ∧
          (∀ v, ss.move.datum = .node v → v.inArena A)) ∧
        (reloc = true → ∃ (v : ArenaNode At) (hv : v.root ∈ U.children),
          ss.move.datum = .node v ∧ s.move.datum = .node (relocNode Ψ U hU v hv)) ∧
        (ss.ptr = none → (reloc = false ∧ s.ptr = none) ∨ (reloc = true ∧ s.ptr = some c)) ∧
        (∀ q, ss.ptr = some q → ∃ k < i, ∃ ssk,
          tagAt body k = some (.sub U q reloc ssk) ∧ s.ptr = some k)) := by
  exact Iff.rfl

/-- `SubMatch` at `i ≤ body.length` is preserved when appending a step `t` to `body`. -/
theorem SubMatch.snoc {At : Type u} {A : AtomicArena At} {Ψ U : AtomicTree At}
    {hU : U ∈ Ψ.children} {body : List (Step At)} {c i : ℕ} {reloc : Bool}
    {s ss t : Step At} (hi : i ≤ body.length) (h : SubMatch A Ψ U hU body c i reloc s ss) :
    SubMatch A Ψ U hU (body ++ [t]) c i reloc s ss := by
  rcases h with h1 | ⟨h1, h2, h3, h4, h5, h6, h7⟩
  · exact Or.inl h1
  · refine Or.inr ⟨h1, h2, h3, h4, h5, h6, fun q hq ↦ ?_⟩
    rcases h7 q hq with ⟨k, hk, ssk, htk, hpk⟩
    exact ⟨k, hk, ssk, by rw [tagAt_snoc_of_lt body t (lt_of_lt_of_le hk hi)]; exact htk, hpk⟩

/-- Full simulation invariant maintained across all `appStrategy`-reachable plays. -/
structure SimInv {At : Type u} (A : AtomicArena At) (Ψ : AtomicTree At)
    (init : List At) (σU : AtomicTree At → Strategy At) (body : List (Step At)) : Prop where
  /-- `body` is a valid play in `A` for initial question `Ψ.label` and assumptions `init`. -/
  play : IsPlay A Ψ.label init body
  /-- If `body` is nonempty, step `0` is the root question at `Ψ` with tag `.rootQ`. -/
  head : ∀ _ : 0 < body.length,
    body[0] = ⟨⟨.P, .question, .node (ArenaNode.mkRoot Ψ)⟩, none⟩ ∧ tagAt body 0 = some .rootQ
  /-- Structural specification of every tagged step in `body`. -/
  tags : ∀ (i : ℕ) (_ : i < body.length) (t : SimTag At), tagAt body i = some t →
    match t with
    | .rootQ => i = 0
    | .concede => i > 0 ∧ body[i] = ⟨⟨.O, .answer, .node (ArenaNode.mkRoot Ψ)⟩, some 0⟩
    | .finalAns => i > 0 ∧ body[i] = ⟨⟨.P, .answer, .atom Ψ.label⟩, none⟩
    | .challenge U =>
        i > 0 ∧ ∃ hU : U ∈ Ψ.children,
          body[i] = ⟨⟨.O, .question, .node (mkChalNode Ψ U hU)⟩, some 0⟩ ∧
          (∀ j, tagAt body j = some (.challenge U) → j = i)
    | .sub U pos reloc ss =>
        ∃ (hU : U ∈ Ψ.children) (c : ℕ), c < i ∧ tagAt body c = some (.challenge U) ∧
          ∃ (_ : pos < (subProj U (tagList body)).length),
            (subProj U (tagList body))[pos] = ss ∧
            (∀ j reloc' ss', tagAt body j = some (.sub U pos reloc' ss') → j = i) ∧
            SubMatch A Ψ U hU body c i reloc body[i] ss
  /-- Every step of `subProj U (tagList body)` arises from some `.sub U` tag in `body`. -/
  surj : ∀ (U : AtomicTree At) (pos : ℕ), pos < (subProj U (tagList body)).length →
    ∃ i reloc ss, tagAt body i = some (.sub U pos reloc ss)
  /-- For every challenged child `U`, `subProj U (tagList body)` is reachable under `σU U`. -/
  subReach : ∀ (U : AtomicTree At) (c : ℕ), tagAt body c = some (.challenge U) →
      SigmaReachable (A ∪ (↑U.children : AtomicArena At)) U.label init (σU U)
        (subProj U (tagList body))
  /-- Before the initial answer is given, no step has tag `.finalAns`. -/
  noFinal : ¬ HasInitialAnswer body → ∀ i, tagAt body i ≠ some .finalAns
  /-- Parity invariant at Opponent turns (`Odd body.length`). -/
  oddState : ¬ HasInitialAnswer body → Odd body.length →
    (∀ i, tagAt body i ≠ some .concede) ∧
    (∀ U c, tagAt body c = some (.challenge U) → Odd (subProj U (tagList body)).length)
  /-- Parity invariant at nonempty Proponent turns (`Even body.length`). -/
  evenState : ¬ HasInitialAnswer body → Even body.length → 0 < body.length →
    (tagAt body (body.length - 1) = some .concede ∧
      ∀ U c, tagAt body c = some (.challenge U) → HasInitialAnswer (subProj U (tagList body))) ∨
    (∃ U, (tagAt body (body.length - 1) = some (.challenge U) ∨
        ∃ pos reloc ss, tagAt body (body.length - 1) = some (.sub U pos reloc ss)) ∧
      (∀ i, tagAt body i ≠ some .concede) ∧
      Even (subProj U (tagList body)).length ∧ ¬ HasInitialAnswer (subProj U (tagList body)) ∧
      ∀ V c, tagAt body c = some (.challenge V) → V ≠ U → Odd (subProj V (tagList body)).length)

/-- The empty play body satisfies `SimInv`. -/
theorem SimInv.nil {At : Type u} (A : AtomicArena At) (Ψ : AtomicTree At)
    (init : List At) (σU : AtomicTree At → Strategy At) : SimInv A Ψ init σU [] where
  play := .nil
  head h := absurd h (Nat.not_lt_zero _)
  tags _ hi _ _ := absurd hi (Nat.not_lt_zero _)
  surj _ _ hpos := by
    rw [tagList_nil, subProj_nil] at hpos
    exact absurd hpos (Nat.not_lt_zero _)
  subReach _ _ h := absurd (tagAt_lt h) (Nat.not_lt_zero _)
  noFinal _ _ h := absurd (tagAt_lt h) (Nat.not_lt_zero _)
  oddState _ ho := absurd (⟨0, rfl⟩ : Even 0) (Nat.not_even_iff_odd.mpr ho)
  evenState _ _ hne := absurd hne (Nat.not_lt_zero _)

/-- `chalIdx` locates the unique challenge index `c` of `U`. -/
theorem SimInv.chalIdx_eq {At : Type u} {A : AtomicArena At} {Ψ : AtomicTree At}
    {init : List At} {σU : AtomicTree At → Strategy At} {body : List (Step At)}
    (inv : SimInv A Ψ init σU body) {U : AtomicTree At} {c : ℕ}
    (hchal : tagAt body c = some (.challenge U)) :
    chalIdx (tagList body) U = some c := by
  classical
  have hc := tagAt_lt hchal
  rcases inv.tags c hc _ hchal with ⟨_, _, _, huniq⟩
  have hget := tagAt_eq_some_getElem hchal
  refine findIdx?_eq_some_of_unique (by rw [tagList_length]; exact hc) ?_ fun j hj hp ↦ ?_
  · rw [List.getElem?_eq_getElem (by rw [tagList_length]; exact hc)] at hget
    have h2 := congrArg Prod.snd (Option.some.inj hget)
    simp [h2]
  · cases htj : ((tagList body)[j]'hj).2 with
    | challenge V =>
        simp only [htj, decide_eq_true_eq] at hp
        exact huniq j (by simp [tagAt, List.getElem?_eq_getElem hj, htj, hp])
    | _ => simp [htj] at hp

/-- `ambIdx` locates the unique ambient index `i` realizing position `pos` of sub-play `U`. -/
theorem SimInv.ambIdx_eq {At : Type u} {A : AtomicArena At} {Ψ : AtomicTree At}
    {init : List At} {σU : AtomicTree At → Strategy At} {body : List (Step At)}
    (inv : SimInv A Ψ init σU body) {U : AtomicTree At} {pos i : ℕ} {reloc : Bool} {ss : Step At}
    (hsub : tagAt body i = some (.sub U pos reloc ss)) :
    ambIdx (tagList body) U pos = some i := by
  classical
  have hi := tagAt_lt hsub
  rcases inv.tags i hi _ hsub with ⟨_, _, _, _, _, _, huniq, _⟩
  have hget := tagAt_eq_some_getElem hsub
  refine findIdx?_eq_some_of_unique (by rw [tagList_length]; exact hi) ?_ fun j hj hp ↦ ?_
  · rw [List.getElem?_eq_getElem (by rw [tagList_length]; exact hi)] at hget
    have h2 := congrArg Prod.snd (Option.some.inj hget)
    simp [h2]
  · cases htj : ((tagList body)[j]'hj).2 with
    | sub V pos' reloc' ss' =>
        simp only [htj, decide_eq_true_eq] at hp
        rcases hp with ⟨rfl, rfl⟩
        exact huniq j reloc' ss' (by simp [tagAt, List.getElem?_eq_getElem hj, htj])
    | _ => simp [htj] at hp

/-- Every valid index `i < body.length` has some simulation tag `tagAt body i = some t`. -/
theorem SimInv.tagAt_some {At : Type u} {body : List (Step At)} {i : ℕ}
    (hi : i < body.length) : ∃ t, tagAt body i = some t :=
  ⟨((tagList body)[i]'(by rw [tagList_length]; exact hi)).2, by
    simp [tagAt, List.getElem?_eq_getElem (by rw [tagList_length]; exact hi)]⟩

/-- A challenge at index `c` is answered in `body` iff sub-play `U` has an initial answer. -/
theorem SimInv.isAnsweredAt_chal_iff {At : Type u} {A : AtomicArena At} {Ψ : AtomicTree At}
    {init : List At} {σU : AtomicTree At → Strategy At} {body : List (Step At)}
    (inv : SimInv A Ψ init σU body) {U : AtomicTree At} {c : ℕ}
    (hchal : tagAt body c = some (.challenge U)) :
    IsAnsweredAt body c ↔ HasInitialAnswer (subProj U (tagList body)) := by
  have hc := tagAt_lt hchal
  have hcpos : 0 < c := (inv.tags c hc _ hchal).1
  constructor
  · intro hans
    rcases isAnsweredAt_iff.mp hans with ⟨s, hs, hkind, hptr⟩
    rcases List.mem_iff_getElem.mp hs with ⟨i, hi, rfl⟩
    rcases SimInv.tagAt_some hi with ⟨t, ht⟩
    have hti := inv.tags i hi t ht
    cases t with
    | rootQ =>
        have hi0 : i = 0 := hti
        have h0 := (inv.head (by omega)).1
        simp only [hi0] at hptr
        rw [h0] at hptr
        cases hptr
    | concede =>
        rw [hti.2] at hptr
        have := Option.some.inj hptr
        omega
    | finalAns =>
        rw [hti.2] at hptr
        cases hptr
    | challenge V =>
        rcases hti with ⟨_, _, h1, _⟩
        rw [h1] at hkind
        cases hkind
    | sub V pos reloc ss =>
        rcases hti with ⟨hV, c', hc', hchal', hpos, hss, _, hbr⟩
        rcases subMatch_iff.mp hbr with ⟨rfl, rfl, h1⟩ | ⟨hnot, _, hkind', _, _, _, hptrs⟩
        · rw [h1] at hptr
          have hcc' := Option.some.inj hptr
          subst hcc'
          have hVU : V = U := SimTag.challenge.inj (Option.some.inj (hchal'.symm.trans hchal))
          subst hVU
          exact hasInitialAnswer_iff.mpr ⟨_, hss ▸ List.getElem_mem hpos,
            isInitialAnswerStep_iff.mpr ⟨rfl, rfl, rfl⟩⟩
        · cases hsp : ss.ptr with
          | none => exact absurd ⟨hkind'.symm.trans hkind, hsp⟩ hnot
          | some q =>
              rcases hptrs q hsp with ⟨k, _, ssk, htk, hpk⟩
              have hkc := Option.some.inj (hpk.symm.trans hptr)
              subst hkc
              rw [hchal] at htk
              cases htk
  · intro hi
    rcases hasInitialAnswer_iff.mp hi with ⟨ss, hss, hinit⟩
    rcases List.mem_iff_getElem.mp hss with ⟨pos, hpos, rfl⟩
    rcases inv.surj U pos hpos with ⟨i, reloc, ss', hti⟩
    have hi' := tagAt_lt hti
    rcases inv.tags i hi' _ hti with ⟨_, c', _, hchal', _, hss', _, hbr⟩
    rcases isInitialAnswerStep_iff.mp hinit with ⟨_, hk, hptr⟩
    rcases subMatch_iff.mp hbr with ⟨_, _, h1⟩ | ⟨hnot, _⟩
    · have hcc' : c' = c := (inv.tags c hc _ hchal).2.2.2 c' hchal'
      subst hcc'
      exact isAnsweredAt_iff.mpr ⟨body[i], List.getElem_mem hi', by rw [h1], by rw [h1]⟩
    · exact absurd ⟨hss' ▸ hk, hss' ▸ hptr⟩ hnot

/-- Ambient step `k` tagged `.sub U pos` is answered in `body` iff `pos` is answered in `U`. -/
theorem SimInv.isAnsweredAt_sub_iff {At : Type u} {A : AtomicArena At} {Ψ : AtomicTree At}
    {init : List At} {σU : AtomicTree At → Strategy At} {body : List (Step At)}
    (inv : SimInv A Ψ init σU body) {U : AtomicTree At} {k pos : ℕ} {reloc : Bool} {ssk : Step At}
    (htk : tagAt body k = some (.sub U pos reloc ssk)) :
    IsAnsweredAt body k ↔ IsAnsweredAt (subProj U (tagList body)) pos := by
  have hk := tagAt_lt htk
  have hkpos : 0 < k := by
    rcases inv.tags k hk _ htk with ⟨_, c, _, _⟩
    omega
  constructor
  · intro hans
    rcases isAnsweredAt_iff.mp hans with ⟨s, hs, hkind, hptr⟩
    rcases List.mem_iff_getElem.mp hs with ⟨i, hi, rfl⟩
    rcases SimInv.tagAt_some hi with ⟨t, ht⟩
    have hti := inv.tags i hi t ht
    cases t with
    | rootQ =>
        have hi0 : i = 0 := hti
        have h0 := (inv.head (by omega)).1
        simp only [hi0] at hptr
        rw [h0] at hptr
        cases hptr
    | concede =>
        rw [hti.2] at hptr
        have := Option.some.inj hptr
        omega
    | finalAns =>
        rw [hti.2] at hptr
        cases hptr
    | challenge V =>
        rcases hti with ⟨_, _, h1, _⟩
        rw [h1] at hkind
        cases hkind
    | sub V pos' reloc' ss' =>
        rcases hti with ⟨_, c', _, hchal', hpos', hss', _, hbr⟩
        rcases subMatch_iff.mp hbr with ⟨_, _, h1⟩ | ⟨hnot, _, hkind', _, _, _, hptrs⟩
        · rw [h1] at hptr
          have hck := Option.some.inj hptr
          subst hck
          rw [htk] at hchal'
          cases hchal'
        · cases hsp : ss'.ptr with
          | none => exact absurd ⟨hkind'.symm.trans hkind, hsp⟩ hnot
          | some q =>
              rcases hptrs q hsp with ⟨k', _, ssk', htk', hpk'⟩
              have hkk' := Option.some.inj (hpk'.symm.trans hptr)
              subst hkk'
              rw [htk] at htk'
              cases htk'
              exact isAnsweredAt_iff.mpr ⟨ss', hss' ▸ List.getElem_mem hpos',
                hkind'.symm.trans hkind, hsp⟩
  · intro hans
    rcases isAnsweredAt_iff.mp hans with ⟨ss', hss', hkind, hptr⟩
    rcases List.mem_iff_getElem.mp hss' with ⟨pos', hpos', rfl⟩
    rcases inv.surj U pos' hpos' with ⟨i, reloc', ss'', hti⟩
    have hi := tagAt_lt hti
    rcases inv.tags i hi _ hti with ⟨_, _, _, _, _, hss'', _, hbr⟩
    rcases subMatch_iff.mp hbr with ⟨hss_eq, _, _⟩ | ⟨_, _, hkind', _, _, _, hptrs⟩
    · rw [hss'', hss_eq] at hptr
      cases hptr
    · rcases hptrs pos (hss'' ▸ hptr) with ⟨k', _, ssk', htk', hpk'⟩
      rcases inv.tags k hk _ htk with ⟨_, _, _, _, _, _, hu, _⟩
      have hkk' : k' = k := hu k' reloc' ssk' htk'
      subst hkk'
      exact isAnsweredAt_iff.mpr ⟨body[i], List.getElem_mem hi,
        hkind'.trans (hss'' ▸ hkind), hpk'⟩

/-- Every Opponent answer label available in `subProj U` is available in `body`. -/
theorem SimInv.hasOAnswerLabel_of_proj {At : Type u} {A : AtomicArena At} {Ψ : AtomicTree At}
    {init : List At} {σU : AtomicTree At → Strategy At} {body : List (Step At)}
    (inv : SimInv A Ψ init σU body) {U : AtomicTree At} {a : At}
    (h : HasOAnswerLabel init (subProj U (tagList body)) a) :
    HasOAnswerLabel init body a := by
  rcases hasOAnswerLabel_iff.mp h with ha | ⟨ss, hss, hp, hk, hlab⟩
  · exact hasOAnswerLabel_iff.mpr (Or.inl ha)
  · rcases List.mem_iff_getElem.mp hss with ⟨pos, hpos, rfl⟩
    rcases inv.surj U pos hpos with ⟨i, reloc, ss', hti⟩
    have hi := tagAt_lt hti
    rcases inv.tags i hi _ hti with ⟨hU, _, _, _, _, hss', _, hbr⟩
    rcases subMatch_iff.mp hbr with ⟨hss_eq, _, _⟩ | ⟨_, hp', hk', hnr, hr, _, _⟩
    · rw [hss', hss_eq] at hp
      cases hp
    · refine hasOAnswerLabel_iff.mpr (Or.inr ⟨body[i], List.getElem_mem hi,
        hp'.trans (hss' ▸ hp), hk'.trans (hss' ▸ hk), ?_⟩)
      cases reloc with
      | false => rw [move_label_eq_of_datum_eq (hnr rfl).1, ← hss', hlab]
      | true =>
          rcases hr rfl with ⟨v, hv, hdv, hdw⟩
          have h1 : (body[i]).move.label = (relocNode Ψ U hU v hv).label := by
            simpa using move_label_eq_of_datum_eq
              (m₂ := ⟨.O, .answer, .node (relocNode Ψ U hU v hv)⟩) hdw
          have h2 : ss'.move.label = v.label := by
            simpa using move_label_eq_of_datum_eq (m₂ := ⟨.O, .answer, .node v⟩) hdv
          rw [h1, relocNode_label, ← h2, ← hss', hlab]

/-- If child `U` has not been challenged in `body`, its projected sub-play is empty. -/
theorem SimInv.proj_eq_nil_of_no_chal {At : Type u} {A : AtomicArena At} {Ψ : AtomicTree At}
    {init : List At} {σU : AtomicTree At → Strategy At} {body : List (Step At)}
    (inv : SimInv A Ψ init σU body) {U : AtomicTree At}
    (hno : ∀ j, tagAt body j ≠ some (.challenge U)) : subProj U (tagList body) = [] := by
  by_contra hne
  rcases inv.surj U 0 (List.length_pos_of_ne_nil hne) with ⟨i, _, _, hti⟩
  rcases inv.tags i (tagAt_lt hti) _ hti with ⟨_, c, _, hchal, _⟩
  exact hno c hchal

/-- One-step extension principle for `SimInv`. -/
theorem SimInv.extend {At : Type u} {A : AtomicArena At} {Ψ : AtomicTree At}
    {init : List At} {σU : AtomicTree At → Strategy At} {body : List (Step At)}
    (inv : SimInv A Ψ init σU body) (s : Step At) (hleg : IsLegalStep A Ψ.label init body s)
    (hhead_new : body.length = 0 →
      s = ⟨⟨.P, .question, .node (ArenaNode.mkRoot Ψ)⟩, none⟩ ∧ stepTag (tagList body) s = .rootQ)
    (hnew_tag :
      match stepTag (tagList body) s with
      | .rootQ => body.length = 0
      | .concede => body.length > 0 ∧ s = ⟨⟨.O, .answer, .node (ArenaNode.mkRoot Ψ)⟩, some 0⟩
      | .finalAns => body.length > 0 ∧ s = ⟨⟨.P, .answer, .atom Ψ.label⟩, none⟩
      | .challenge U =>
          body.length > 0 ∧ ∃ hU : U ∈ Ψ.children,
            s = ⟨⟨.O, .question, .node (mkChalNode Ψ U hU)⟩, some 0⟩ ∧
            (∀ j, tagAt body j ≠ some (.challenge U))
      | .sub U pos reloc ss =>
          pos = (subProj U (tagList body)).length ∧
          ∃ (hU : U ∈ Ψ.children) (c : ℕ), c < body.length ∧ tagAt body c = some (.challenge U) ∧
            IsSigmaStep (A ∪ (↑U.children : AtomicArena At)) U.label init (σU U)
              (subProj U (tagList body)) (subProj U (tagList body) ++ [ss]) ∧
            SubMatch A Ψ U hU body c body.length reloc s ss)
    (hnoFinal_new : ¬ HasInitialAnswer (body ++ [s]) → stepTag (tagList body) s ≠ .finalAns)
    (hodd_new : ¬ HasInitialAnswer (body ++ [s]) → Odd (body ++ [s]).length →
      (∀ i, tagAt (body ++ [s]) i ≠ some .concede) ∧
      (∀ U c, tagAt (body ++ [s]) c = some (.challenge U) →
        Odd (subProj U (tagList (body ++ [s]))).length))
    (heven_new : ¬ HasInitialAnswer (body ++ [s]) → Even (body ++ [s]).length →
      0 < (body ++ [s]).length →
      (tagAt (body ++ [s]) ((body ++ [s]).length - 1) = some .concede ∧
        ∀ U c, tagAt (body ++ [s]) c = some (.challenge U) →
          HasInitialAnswer (subProj U (tagList (body ++ [s])))) ∨
      (∃ U, (tagAt (body ++ [s]) ((body ++ [s]).length - 1) = some (.challenge U) ∨
          ∃ pos reloc ss,
            tagAt (body ++ [s]) ((body ++ [s]).length - 1) = some (.sub U pos reloc ss)) ∧
        (∀ i, tagAt (body ++ [s]) i ≠ some .concede) ∧
        Even (subProj U (tagList (body ++ [s]))).length ∧
        ¬ HasInitialAnswer (subProj U (tagList (body ++ [s]))) ∧
        ∀ V c, tagAt (body ++ [s]) c = some (.challenge V) → V ≠ U →
          Odd (subProj V (tagList (body ++ [s]))).length)) :
    SimInv A Ψ init σU (body ++ [s]) := by
  have hproj_old : ∀ (U : AtomicTree At) (pos : ℕ)
      (_ : pos < (subProj U (tagList body)).length),
      ∃ _ : pos < (subProj U (tagList (body ++ [s]))).length,
        (subProj U (tagList (body ++ [s])))[pos] = (subProj U (tagList body))[pos] := by
    intro U pos hpos
    rw [tagList_snoc]
    cases hst : stepTag (tagList body) s with
    | rootQ => simp [subProj_snoc_rootQ, hpos]
    | concede => simp [subProj_snoc_concede, hpos]
    | finalAns => simp [subProj_snoc_finalAns, hpos]
    | challenge V => simp [subProj_snoc_challenge, hpos]
    | sub V p reloc ss =>
        by_cases hVU : V = U
        · subst hVU
          refine ⟨by simp [subProj_snoc_sub_eq]; omega, ?_⟩
          simp [subProj_snoc_sub_eq, List.getElem_append_left hpos]
        · simp [subProj_snoc_sub_ne hVU, hpos]
  refine ⟨.snoc inv.play hleg, ?_, ?_, ?_, ?_, ?_, hodd_new, heven_new⟩
  · intro hne
    by_cases h0 : body.length = 0
    · rcases hhead_new h0 with ⟨hs, ht⟩
      refine ⟨by rw [List.getElem_append_right (by omega)]; simp [h0, hs], ?_⟩
      rw [← h0, tagAt_snoc_self, ht]
    · have hpos : 0 < body.length := Nat.pos_of_ne_zero h0
      rw [List.getElem_append_left hpos, tagAt_snoc_of_lt body s hpos]
      exact inv.head hpos
  · intro i hi t ht
    by_cases hlt : i < body.length
    · rw [tagAt_snoc_of_lt body s hlt] at ht
      rw [List.getElem_append_left hlt]
      have hti := inv.tags i hlt t ht
      cases t with
      | rootQ => exact hti
      | concede => exact hti
      | finalAns => exact hti
      | challenge U =>
          rcases hti with ⟨hipos, hU, hbi, huniq⟩
          refine ⟨hipos, hU, hbi, fun j htj ↦ ?_⟩
          have hj := tagAt_lt htj
          by_cases hjlt : j < body.length
          · rw [tagAt_snoc_of_lt body s hjlt] at htj
            exact huniq j htj
          · have hjeq : j = body.length := by simp at hj; omega
            subst hjeq
            rw [tagAt_snoc_self] at htj
            have hst := Option.some.inj htj
            rw [hst] at hnew_tag
            rcases hnew_tag with ⟨_, _, _, hno⟩
            exact absurd ht (hno i)
      | sub U pos reloc ss =>
          rcases hti with ⟨hU, c, hc, hchal, hpos, hss, huniq, hbr⟩
          rcases hproj_old U pos hpos with ⟨hpos', hss'⟩
          refine ⟨hU, c, hc, by rw [tagAt_snoc_of_lt body s (hc.trans hlt)]; exact hchal, hpos',
            hss'.trans hss, fun j reloc' ss' htj ↦ ?_, hbr.snoc hlt.le⟩
          have hj := tagAt_lt htj
          by_cases hjlt : j < body.length
          · rw [tagAt_snoc_of_lt body s hjlt] at htj
            exact huniq j reloc' ss' htj
          · have hjeq : j = body.length := by simp at hj; omega
            subst hjeq
            rw [tagAt_snoc_self] at htj
            have hst := Option.some.inj htj
            rw [hst] at hnew_tag
            rcases hnew_tag with ⟨hpos_eq, _⟩
            omega
    · have hieq : i = body.length := by simp at hi; omega
      subst hieq
      rw [tagAt_snoc_self] at ht
      have hst : stepTag (tagList body) s = t := Option.some.inj ht
      simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_singleton]
      cases t with
      | rootQ =>
          rw [hst] at hnew_tag
          exact hnew_tag
      | concede =>
          rw [hst] at hnew_tag
          exact hnew_tag
      | finalAns =>
          rw [hst] at hnew_tag
          exact hnew_tag
      | challenge U =>
          rw [hst] at hnew_tag
          rcases hnew_tag with ⟨hpos, hU, hs, hno⟩
          refine ⟨hpos, hU, hs, fun j htj ↦ ?_⟩
          have hj := tagAt_lt htj
          by_cases hjlt : j < body.length
          · rw [tagAt_snoc_of_lt body s hjlt] at htj
            exact absurd htj (hno j)
          · simp at hj
            omega
      | sub U pos reloc ss =>
          rw [hst] at hnew_tag
          rcases hnew_tag with ⟨rfl, hU, c, hc, hchal, _, hbr⟩
          have hproj_eq : subProj U (tagList (body ++ [s])) = subProj U (tagList body) ++ [ss] := by
            rw [tagList_snoc, hst, subProj_snoc_sub_eq]
          refine ⟨hU, c, hc, by rw [tagAt_snoc_of_lt body s hc]; exact hchal,
            by rw [hproj_eq]; simp, by simp [hproj_eq], fun j reloc' ss' htj ↦ ?_,
            hbr.snoc le_rfl⟩
          have hj := tagAt_lt htj
          by_cases hjlt : j < body.length
          · rw [tagAt_snoc_of_lt body s hjlt] at htj
            rcases inv.tags j hjlt _ htj with ⟨_, _, _, _, hbad, _⟩
            omega
          · simp at hj
            omega
  · intro U pos hpos
    rw [tagList_snoc] at hpos
    have hlift : ∀ _ : pos < (subProj U (tagList body)).length,
        ∃ i reloc ss, tagAt (body ++ [s]) i = some (.sub U pos reloc ss) := fun h ↦ by
      rcases inv.surj U pos h with ⟨i, r, ss, hti⟩
      exact ⟨i, r, ss, by rw [tagAt_snoc_of_lt body s (tagAt_lt hti)]; exact hti⟩
    cases hst : stepTag (tagList body) s with
    | rootQ => rw [hst, subProj_snoc_rootQ] at hpos; exact hlift hpos
    | concede => rw [hst, subProj_snoc_concede] at hpos; exact hlift hpos
    | finalAns => rw [hst, subProj_snoc_finalAns] at hpos; exact hlift hpos
    | challenge V => rw [hst, subProj_snoc_challenge] at hpos; exact hlift hpos
    | sub V p r ss =>
        by_cases hVU : V = U
        · subst hVU
          rw [hst, subProj_snoc_sub_eq, List.length_append, List.length_singleton] at hpos
          by_cases hlt : pos < (subProj V (tagList body)).length
          · exact hlift hlt
          · have hpeq : pos = (subProj V (tagList body)).length := by omega
            rw [hst] at hnew_tag
            rcases hnew_tag with ⟨hpeq', _⟩
            exact ⟨body.length, r, ss, by rw [tagAt_snoc_self, hst, hpeq', ← hpeq]⟩
        · rw [hst, subProj_snoc_sub_ne hVU] at hpos
          exact hlift hpos
  · intro U c hchal
    rw [tagList_snoc]
    have hc := tagAt_lt hchal
    by_cases hclt : c < body.length
    · rw [tagAt_snoc_of_lt body s hclt] at hchal
      have hreach := inv.subReach U c hchal
      cases hst : stepTag (tagList body) s with
      | rootQ => rw [subProj_snoc_rootQ]; exact hreach
      | concede => rw [subProj_snoc_concede]; exact hreach
      | finalAns => rw [subProj_snoc_finalAns]; exact hreach
      | challenge V => rw [subProj_snoc_challenge]; exact hreach
      | sub V p r ss =>
          by_cases hVU : V = U
          · subst hVU
            rw [subProj_snoc_sub_eq]
            rw [hst] at hnew_tag
            rcases hnew_tag with ⟨_, _, _, _, _, hsig, _⟩
            exact hreach.step hsig
          · rw [subProj_snoc_sub_ne hVU]
            exact hreach
    · have hceq : c = body.length := by simp at hc; omega
      subst hceq
      rw [tagAt_snoc_self] at hchal
      have hst := Option.some.inj hchal
      rw [hst, subProj_snoc_challenge]
      rw [hst] at hnew_tag
      rcases hnew_tag with ⟨_, _, _, hno⟩
      rw [inv.proj_eq_nil_of_no_chal hno]
      exact .nil _ _ _ _
  · intro hna i hti
    have hnab : ¬ HasInitialAnswer body := fun h ↦
      hna (hasInitialAnswer_append_singleton.mpr (Or.inl h))
    have hi := tagAt_lt hti
    by_cases hlt : i < body.length
    · rw [tagAt_snoc_of_lt body s hlt] at hti
      exact inv.noFinal hnab i hti
    · have hieq : i = body.length := by simp at hi; omega
      subst hieq
      rw [tagAt_snoc_self] at hti
      exact hnoFinal_new hna (Option.some.inj hti)

/-- Case split on `tagAt (body ++ [s]) i = some t`. -/
theorem tagAt_snoc_cases {At : Type u} {body : List (Step At)} {s : Step At} {i : ℕ}
    {t : SimTag At} (h : tagAt (body ++ [s]) i = some t) :
    (i < body.length ∧ tagAt body i = some t) ∨
      (i = body.length ∧ stepTag (tagList body) s = t) := by
  have hi := tagAt_lt h
  by_cases hlt : i < body.length
  · exact Or.inl ⟨hlt, by rwa [tagAt_snoc_of_lt body s hlt] at h⟩
  · have hieq : i = body.length := by simp at hi; omega
    subst hieq
    rw [tagAt_snoc_self] at h
    exact Or.inr ⟨rfl, Option.some.inj h⟩

/-- On an odd-length history, an Opponent answer at pointer `some 0` receives tag `.concede`. -/
theorem stepTag_odd_concede {At : Type u} {body : List (Step At)} (hodd : Odd body.length)
    (d : MoveDatum At) :
    stepTag (tagList body) ⟨⟨.O, .answer, d⟩, some 0⟩ = .concede := by
  classical
  have hne : 0 < body.length := by
    rcases hodd with ⟨m, hm⟩
    omega
  have hnotnil := tagList_ne_nil_of_pos hne
  have hnotEven : ¬ Even body.length := Nat.not_even_iff_odd.mpr hodd
  simp [stepTag, hnotnil, hnotEven]

/-- On an odd-length history, an Opponent question at pointer `some 0` and node `w` receives tag
`.challenge w.subtree`. -/
theorem stepTag_odd_challenge {At : Type u} {body : List (Step At)} (hodd : Odd body.length)
    (w : ArenaNode At) :
    stepTag (tagList body) ⟨⟨.O, .question, .node w⟩, some 0⟩ = .challenge w.subtree := by
  classical
  have hne : 0 < body.length := by
    rcases hodd with ⟨m, hm⟩
    omega
  have hnotnil := tagList_ne_nil_of_pos hne
  have hnotEven : ¬ Even body.length := Nat.not_even_iff_odd.mpr hodd
  simp [stepTag, hnotnil, hnotEven]

/-- On an odd-length history, an Opponent step pointing to `k > 0` tagged `.sub U pos reloc` is
tagged in sub-play `U`. -/
theorem stepTag_odd_sub {At : Type u} {body : List (Step At)} (hodd : Odd body.length)
    {k : ℕ} (hkpos : 0 < k) {U : AtomicTree At} {pos : ℕ} {reloc : Bool} {ssk : Step At}
    (htk : tagAt body k = some (.sub U pos reloc ssk)) (mk : MoveKind) (w : ArenaNode At) :
    stepTag (tagList body) ⟨⟨.O, mk, .node w⟩, some k⟩ =
      .sub U (subProj U (tagList body)).length reloc
        ⟨⟨.O, mk, if reloc then .node (unrelocNode w) else .node w⟩, some pos⟩ := by
  classical
  have hne : 0 < body.length := by
    rcases hodd with ⟨m, hm⟩
    omega
  have hnotnil := tagList_ne_nil_of_pos hne
  have hnotEven : ¬ Even (tagList body).length := by
    rw [tagList_length]
    exact Nat.not_even_iff_odd.mpr hodd
  have hget := tagAt_eq_some_getElem htk
  cases k with
  | zero => omega
  | succ k' => simp only [stepTag, hnotnil, ↓reduceIte, hnotEven, hget]

end Papers.arxiv_2607_13855

end
