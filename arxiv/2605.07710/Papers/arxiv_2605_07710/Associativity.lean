module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakub Kopystiański, Jan Otop, "Learning
   Tree Automata with Term Rewriting", arXiv:2605.07710, https://arxiv.org/abs/2605.07710.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_07710.Defs
public import Mathlib.Computability.DFA
import Cslib.Computability.Languages.MyhillNerode
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith

/-!
# Associativity Advice and Regular Yield Languages

Formalization of Section 5.2 (Lemma `l:associativity`, `main.tex:874-924`) and the palindrome
example from Section 3 (Remark, `main.tex:406-422`) of *Learning Tree Automata with Term Rewriting*
(`arXiv:2605.07710`).

## Main definitions

* `Papers.arxiv_2605_07710.AssocSymbol`, `assocSig`: ranked signature with one binary symbol
  `f` and constants from an alphabet `α`.
* `Papers.arxiv_2605_07710.yield`: left-to-right sequence of leaf constants of a tree.
* `Papers.arxiv_2605_07710.treeLangFromWords`: `\mathcal{T}^{\mathcal{K}}`, all trees whose
  yield lies in word language `K` (`main.tex:877-878`).
* `Papers.arxiv_2605_07710.assocRule`: the associativity rule
  `f(X, f(Y, Z)) → f(f(X, Y), Z)` (`main.tex:888`).
* `Papers.arxiv_2605_07710.palTreeLang`: the regular tree language closed under
  `f(a, f(X, a))` and `f(b, f(X, b))` from Section 3 (`main.tex:414-420`).

## Main results

* `consistent_assoc_iff_regular_yield`: Lemma `l:associativity` (`main.tex:885-890`) — a regular
  tree language `L` over binary `f` and constants `α` is consistent with associativity iff
  `L = \mathcal{T}^{\mathcal{K}}` for some regular word language `K` over `α`.
* `isRegularTreeLang_treeLangFromWords`: conversely, `\mathcal{T}^{\mathcal{K}}` is regular
  whenever `K` is a regular word language.
* `isRegularTreeLang_palTreeLang`, `no_assoc_regular_oddPalindrome_treeLang`: formalization of
  the Section 3 Remark (`main.tex:406-422`).
-/

public section

namespace Papers.arxiv_2605_07710

universe u

/-! ### Signature, yields, and the associativity rule -/

/-- Symbols of the associativity signature: one binary symbol `bin` (`f`) and constants `const a`
for `a : α` (`main.tex:875`). -/
inductive AssocSymbol (α : Type u) : Type u
  /-- The binary symbol `f`. -/
  | bin : AssocSymbol α
  /-- A constant leaf symbol from `α`. -/
  | const (a : α) : AssocSymbol α
  deriving DecidableEq

/-- Signature with one binary symbol `f` and constant symbols `α` (`main.tex:875`). -/
abbrev assocSig (α : Type u) : Signature.{u} where
  Symbol := AssocSymbol α
  arity
    | .bin => 2
    | .const _ => 0

/-- Leaf tree `const a` over `assocSig α`. -/
@[expose] def assocLeaf {α : Type u} (a : α) : Tree (assocSig α) :=
  .app (.const a) Fin.elim0

/-- Binary tree node `f(t₁, t₂)` over `assocSig α`. -/
@[expose] def assocNode {α : Type u} (t₁ t₂ : Tree (assocSig α)) : Tree (assocSig α) :=
  .app .bin fun i ↦ if i.val = 0 then t₁ else t₂

/-- Binary term node `f(t₁, t₂)` with variables in `X`. -/
@[expose] def assocTermNode {α : Type u} {X : Type*}
    (t₁ t₂ : Term (assocSig α) X) : Term (assocSig α) X :=
  .app .bin fun i ↦ if i.val = 0 then t₁ else t₂

/-- The associativity rewrite rule `f(X, f(Y, Z)) → f(f(X, Y), Z)` (`main.tex:888`). -/
@[expose] def assocRule (α : Type u) : RewriteRule (assocSig α) (Fin 3) where
  lhs := assocTermNode (.var 0) (assocTermNode (.var 1) (.var 2))
  rhs := assocTermNode (assocTermNode (.var 0) (.var 1)) (.var 2)

/-- Yield of a tree over `assocSig α`: left-to-right list of leaf labels (`main.tex:876`). -/
@[expose] def yield {α : Type u} : Tree (assocSig α) → List α
  | .var e => e.elim
  | .app .bin args => yield (args 0) ++ yield (args 1)
  | .app (.const a) _ => [a]

@[simp] theorem yield_assocLeaf {α : Type u} (a : α) : yield (assocLeaf a) = [a] := rfl

@[simp] theorem yield_assocNode {α : Type u} (t₁ t₂ : Tree (assocSig α)) :
    yield (assocNode t₁ t₂) = yield t₁ ++ yield t₂ := rfl

theorem yield_ne_nil {α : Type u} (t : Tree (assocSig α)) : yield t ≠ [] := by
  induction t with
  | var e => exact e.elim
  | app f args ih =>
    cases f with
    | bin =>
      change yield (args 0) ++ yield (args 1) ≠ []
      exact List.append_ne_nil_of_left_ne_nil (ih 0) _
    | const a => simp [yield]

/-- The tree language `\mathcal{T}^{\mathcal{K}}` consisting of all trees whose yield belongs to
the word language `K` (`main.tex:877-878`). -/
def treeLangFromWords {α : Type u} (K : Language α) : Set (Tree (assocSig α)) :=
  { t | yield t ∈ K }

theorem mem_treeLangFromWords_iff {α : Type u} (K : Language α) (t : Tree (assocSig α)) :
    t ∈ treeLangFromWords K ↔ yield t ∈ K := Iff.rfl

/-! ### Left-skewed normal form under associativity -/

private theorem yield_groundStep_assoc {α : Type u} {s t : Tree (assocSig α)}
    (h : GroundStep ({assocRule α} : TRS (assocSig α) (Fin 3)) s t) :
    yield s = yield t := by
  induction h with
  | @rule r hr σ =>
    simp only [Set.mem_singleton_iff] at hr
    subst hr
    have hl : (assocRule α).lhs.subst σ =
        assocNode (σ 0) (assocNode (σ 1) (σ 2)) := by
      simp only [assocRule, assocTermNode, assocNode, Term.subst_app]
      congr 1; funext i; fin_cases i
      · rfl
      · simp only [Fin.isValue, one_ne_zero, ↓reduceIte, Term.subst_app]
        congr 1; funext j; fin_cases j <;> rfl
    have hr' : (assocRule α).rhs.subst σ =
        assocNode (assocNode (σ 0) (σ 1)) (σ 2) := by
      simp only [assocRule, assocTermNode, assocNode, Term.subst_app]
      congr 1; funext i; fin_cases i
      · simp only [Fin.isValue, ↓reduceIte, Term.subst_app]
        congr 1; funext j; fin_cases j <;> rfl
      · rfl
    rw [hl, hr', yield_assocNode, yield_assocNode, yield_assocNode, yield_assocNode,
      List.append_assoc]
  | congr f idx args₁ args₂ _ heq ih =>
    cases f with
    | const a => exact idx.elim0
    | bin =>
      change yield (args₁ 0) ++ yield (args₁ 1) = yield (args₂ 0) ++ yield (args₂ 1)
      fin_cases idx
      · change yield (args₁ 0) = yield (args₂ 0) at ih
        rw [ih, heq 1 (fun h ↦ by have := congrArg Fin.val h; simp at this)]
      · change yield (args₁ 1) = yield (args₂ 1) at ih
        rw [ih, heq 0 (fun h ↦ by have := congrArg Fin.val h; simp at this)]

private theorem yield_groundSteps_assoc {α : Type u} {s t : Tree (assocSig α)}
    (h : GroundSteps ({assocRule α} : TRS (assocSig α) (Fin 3)) s t) :
    yield s = yield t := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => exact ih.trans (yield_groundStep_assoc hstep)

/-- Build a left-skewed tree by appending leaf symbols from `l` to the right of `acc`. -/
@[expose] def leftSkewAux {α : Type u} : Tree (assocSig α) → List α → Tree (assocSig α)
  | acc, [] => acc
  | acc, a :: l => leftSkewAux (assocNode acc (assocLeaf a)) l

/-- Canonical left-skewed tree for a nonempty word `a :: l` (`main.tex:910-912`). -/
@[expose] def leftSkew {α : Type u} (a : α) (l : List α) : Tree (assocSig α) :=
  leftSkewAux (assocLeaf a) l

theorem yield_leftSkewAux {α : Type u} (acc : Tree (assocSig α)) (l : List α) :
    yield (leftSkewAux acc l) = yield acc ++ l := by
  induction l generalizing acc with
  | nil => simp [leftSkewAux]
  | cons a l ih =>
    simp only [leftSkewAux, ih, yield_assocNode, yield_assocLeaf, List.append_assoc,
      List.singleton_append]

theorem leftSkewAux_append {α : Type u} (acc : Tree (assocSig α)) (l₁ l₂ : List α) :
    leftSkewAux acc (l₁ ++ l₂) = leftSkewAux (leftSkewAux acc l₁) l₂ := by
  induction l₁ generalizing acc with
  | nil => rfl
  | cons a l₁ ih => simp only [List.cons_append, leftSkewAux, ih]

private theorem groundStep_assoc_root {α : Type u} (t₁ t₂ t₃ : Tree (assocSig α)) :
    GroundStep ({assocRule α} : TRS (assocSig α) (Fin 3))
      (assocNode t₁ (assocNode t₂ t₃)) (assocNode (assocNode t₁ t₂) t₃) := by
  let σ : Fin 3 → Tree (assocSig α) := ![t₁, t₂, t₃]
  have hl : (assocRule α).lhs.subst σ = assocNode t₁ (assocNode t₂ t₃) := by
    simp only [assocRule, assocTermNode, assocNode, Term.subst_app]
    congr 1; funext i; fin_cases i
    · rfl
    · simp only [Fin.isValue, one_ne_zero, ↓reduceIte, Term.subst_app]
      congr 1; funext j; fin_cases j <;> rfl
  have hr : (assocRule α).rhs.subst σ = assocNode (assocNode t₁ t₂) t₃ := by
    simp only [assocRule, assocTermNode, assocNode, Term.subst_app]
    congr 1; funext i; fin_cases i
    · simp only [Fin.isValue, ↓reduceIte, Term.subst_app]
      congr 1; funext j; fin_cases j <;> rfl
    · rfl
  rw [← hl, ← hr]
  exact GroundStep.rule (Set.mem_singleton _) σ

private theorem groundSteps_assocNode_left {α : Type u} {u₁ u₂ v : Tree (assocSig α)}
    (h : GroundSteps ({assocRule α} : TRS (assocSig α) (Fin 3)) u₁ u₂) :
    GroundSteps ({assocRule α} : TRS (assocSig α) (Fin 3)) (assocNode u₁ v) (assocNode u₂ v) := by
  refine GroundSteps.congr fun i ↦ ?_
  fin_cases i
  · exact h
  · exact .refl

private theorem groundSteps_assocNode_right {α : Type u} {u v₁ v₂ : Tree (assocSig α)}
    (h : GroundSteps ({assocRule α} : TRS (assocSig α) (Fin 3)) v₁ v₂) :
    GroundSteps ({assocRule α} : TRS (assocSig α) (Fin 3)) (assocNode u v₁) (assocNode u v₂) := by
  refine GroundSteps.congr fun i ↦ ?_
  fin_cases i
  · exact .refl
  · exact h

private theorem assoc_steps_leftSkewAux {α : Type u} (u v : Tree (assocSig α)) :
    GroundSteps ({assocRule α} : TRS (assocSig α) (Fin 3))
      (assocNode u v) (leftSkewAux u (yield v)) := by
  induction v generalizing u with
  | var e => exact e.elim
  | app f args ih =>
    cases f with
    | const a =>
      have hleaf : Term.app (AssocSymbol.const a) args = assocLeaf a := by
        simp only [assocLeaf]; congr 1; funext i; exact i.elim0
      rw [hleaf, yield_assocLeaf]
      exact .refl
    | bin =>
      have hnode : Term.app AssocSymbol.bin args = assocNode (args 0) (args 1) := by
        simp only [assocNode]; congr 1; funext i; fin_cases i <;> rfl
      rw [hnode, yield_assocNode, leftSkewAux_append]
      have h1 : GroundSteps ({assocRule α} : TRS (assocSig α) (Fin 3))
          (assocNode u (assocNode (args 0) (args 1)))
          (assocNode (assocNode u (args 0)) (args 1)) :=
        Relation.ReflTransGen.single (groundStep_assoc_root u (args 0) (args 1))
      have h2 : GroundSteps ({assocRule α} : TRS (assocSig α) (Fin 3))
          (assocNode (assocNode u (args 0)) (args 1))
          (assocNode (leftSkewAux u (yield (args 0))) (args 1)) :=
        groundSteps_assocNode_left (ih 0 u)
      have h3 := ih 1 (leftSkewAux u (yield (args 0)))
      exact (h1.trans h2).trans h3

/-- Every tree over `assocSig α` rewrites under associativity to the canonical left-skewed tree
with the same yield (`main.tex:899-901`). -/
theorem assoc_steps_to_leftSkew {α : Type u} (t : Tree (assocSig α)) :
    ∃ a l, yield t = a :: l ∧
      GroundSteps ({assocRule α} : TRS (assocSig α) (Fin 3)) t (leftSkew a l) := by
  induction t with
  | var e => exact e.elim
  | app f args ih =>
    cases f with
    | const a =>
      have hleaf : Term.app (AssocSymbol.const a) args = assocLeaf a := by
        simp only [assocLeaf]; congr 1; funext i; exact i.elim0
      rw [hleaf]
      exact ⟨a, [], rfl, .refl⟩
    | bin =>
      have hnode : Term.app AssocSymbol.bin args = assocNode (args 0) (args 1) := by
        simp only [assocNode]; congr 1; funext i; fin_cases i <;> rfl
      rw [hnode]
      rcases ih 0 with ⟨a, l₁, hy₁, hs₁⟩
      refine ⟨a, l₁ ++ yield (args 1), by rw [yield_assocNode, hy₁]; rfl, ?_⟩
      have h1 := groundSteps_assocNode_left (v := args 1) hs₁
      have h2 := assoc_steps_leftSkewAux (leftSkew a l₁) (args 1)
      simpa only [leftSkew, leftSkewAux_append] using h1.trans h2

/-! ### Lemma `l:associativity` (`main.tex:885-890`) -/

/-- DFA over `α` constructed from a DFTA `A` over `assocSig α` to recognize the yields of
left-skewed trees accepted by `A` (`main.tex:917-923`). -/
@[expose] def leftSkewDFA {α : Type u} {Q : Type*} (A : DFTA (assocSig α) Q) :
    DFA α (Option Q) where
  step
    | none, a => some (A.evalTree (assocLeaf a))
    | some q, a => some (A.delta .bin fun i ↦ if i.val = 0 then q else A.evalTree (assocLeaf a))
  start := none
  accept := { s | ∃ q ∈ A.accept, s = some q }

private theorem leftSkewDFA_evalFrom {α : Type u} {Q : Type*} (A : DFTA (assocSig α) Q)
    (acc : Tree (assocSig α)) (l : List α) :
    (leftSkewDFA A).evalFrom (some (A.evalTree acc)) l = some (A.evalTree (leftSkewAux acc l)) := by
  induction l generalizing acc with
  | nil => rfl
  | cons a l ih =>
    simp only [DFA.evalFrom, List.foldl_cons, leftSkewAux]
    have hstep : (leftSkewDFA A).step (some (A.evalTree acc)) a =
        some (A.evalTree (assocNode acc (assocLeaf a))) := by
      simp only [leftSkewDFA, assocNode, DFTA.evalTree_app]
      congr 1; congr 1; funext i; split_ifs <;> rfl
    rw [hstep]
    exact ih (assocNode acc (assocLeaf a))

private theorem leftSkewDFA_eval_cons {α : Type u} {Q : Type*} (A : DFTA (assocSig α) Q)
    (a : α) (l : List α) :
    (leftSkewDFA A).eval (a :: l) = some (A.evalTree (leftSkew a l)) := by
  change (leftSkewDFA A).evalFrom ((leftSkewDFA A).step none a) l = _
  exact leftSkewDFA_evalFrom A (assocLeaf a) l

/-- **Lemma `l:associativity`** (`main.tex:885-890`): let `L` be a regular tree language over a
binary symbol `f` and constants `α`. The associativity rule `f(X, f(Y, Z)) → f(f(X, Y), Z)` is
consistent with `L` if and only if `L = \mathcal{T}^{\mathcal{K}}` for some regular word
language `K` over `α`. -/
theorem consistent_assoc_iff_regular_yield {α : Type u} {L : Set (Tree (assocSig α))}
    (hreg : IsRegularTreeLang L) :
    Consistent ({assocRule α} : TRS (assocSig α) (Fin 3)) L ↔
      ∃ K : Language α, K.IsRegular ∧ L = treeLangFromWords K := by
  constructor
  · intro hcons
    rcases (isRegularTreeLang_iff L).1 hreg with ⟨Q, hQ, A, hAL⟩
    let D := leftSkewDFA A
    have hKreg : D.accepts.IsRegular := by
      classical
      let _ : Fintype Q := Fintype.ofFinite Q
      let e : Option Q ≃ Fin (Fintype.card (Option Q)) := Fintype.equivFin (Option Q)
      let D' : DFA α (Fin (Fintype.card (Option Q))) :=
        { step := fun s a ↦ e (D.step (e.symm s) a)
          start := e D.start
          accept := e.symm ⁻¹' D.accept }
      have heval : ∀ w : List α, D'.eval w = e (D.eval w) := by
        intro w
        have hfrom : ∀ (s : Option Q) (w : List α),
            D'.evalFrom (e s) w = e (D.evalFrom s w) := by
          intro s w
          induction w generalizing s with
          | nil => rfl
          | cons a w ih =>
            change D'.evalFrom (e (D.step (e.symm (e s)) a)) w = _
            rw [e.symm_apply_apply]
            exact ih (D.step s a)
        exact hfrom D.start w
      refine ⟨Fin (Fintype.card (Option Q)), inferInstance, D', ?_⟩
      ext w
      change D'.eval w ∈ e.symm ⁻¹' D.accept ↔ D.eval w ∈ D.accept
      rw [heval w, Set.mem_preimage, e.symm_apply_apply]
    refine ⟨D.accepts, hKreg, ?_⟩
    ext t
    rw [mem_treeLangFromWords_iff]
    rcases assoc_steps_to_leftSkew t with ⟨a, l, hy, hsteps⟩
    rw [hy]
    have hmem_iff : t ∈ L ↔ leftSkew a l ∈ L :=
      (consistent_iff _ _).1 hcons t (leftSkew a l) hsteps
    rw [hmem_iff, ← hAL, DFTA.mem_lang_iff]
    change A.evalTree (leftSkew a l) ∈ A.accept ↔ D.eval (a :: l) ∈ D.accept
    rw [leftSkewDFA_eval_cons]
    simp [D, leftSkewDFA]
  · rintro ⟨K, _, rfl⟩
    rw [consistent_iff]
    intro s t hst
    rw [mem_treeLangFromWords_iff, mem_treeLangFromWords_iff, yield_groundSteps_assoc hst]

/-- Conversely, for any regular word language `K` over `α`, the tree language
`\mathcal{T}^{\mathcal{K}}` is a regular tree language (via the finite transition-monoid DFTA). -/
theorem isRegularTreeLang_treeLangFromWords {α : Type u} {K : Language α}
    (hK : K.IsRegular) : IsRegularTreeLang (treeLangFromWords K) := by
  rcases hK with ⟨Q, hQ, D, rfl⟩
  let A : DFTA (assocSig α) (Q → Q) :=
    { accept := { f | f D.start ∈ D.accept }
      delta
        | .const a, _ => fun q ↦ D.step q a
        | .bin, u => fun q ↦ u 1 (u 0 q) }
  have heval : ∀ t : Tree (assocSig α), A.evalTree t = fun q ↦ D.evalFrom q (yield t) := by
    intro t
    induction t with
    | var e => exact e.elim
    | app f args ih =>
      cases f with
      | const a =>
        funext q
        rfl
      | bin =>
        funext q
        change A.evalTree (args 1) (A.evalTree (args 0) q) =
          D.evalFrom q (yield (args 0) ++ yield (args 1))
        rw [ih 0, ih 1, DFA.evalFrom_of_append]
  have hlang : A.lang = treeLangFromWords D.accepts := by
    ext t
    rw [A.mem_lang_iff, mem_treeLangFromWords_iff, heval t]
    rfl
  rw [← hlang]
  exact isRegularTreeLang_of_dfta A

/-! ### Section 3 Remark: palindrome tree language vs. associativity (`main.tex:406-422`) -/

/-- The regular tree language over constants `Bool` (`a = false, b = true`) and binary `f`
generated by `a, b` and the contexts `f(a, f(X, a))`, `f(b, f(X, b))` (`main.tex:414-418`). -/
inductive PalTree : Tree (assocSig Bool) → Prop
  /-- Base constants `a` and `b`. -/
  | leaf (c : Bool) : PalTree (assocLeaf c)
  /-- Closure under `f(c, f(t, c))`. -/
  | wrap (c : Bool) {t : Tree (assocSig Bool)} :
      PalTree t → PalTree (assocNode (assocLeaf c) (assocNode t (assocLeaf c)))

/-- Set form of the Section 3 palindrome tree language. -/
def palTreeLang : Set (Tree (assocSig Bool)) := { t | PalTree t }

/-- States of the 6-state bottom-up DFTA recognizing `palTreeLang`. -/
private inductive PalState
  | leafFalse | leafTrue | pal | innerFalse | innerTrue | dead
  deriving DecidableEq

private instance : Finite PalState :=
  Finite.of_surjective (fun i : Fin 6 ↦
    match i with
    | 0 => PalState.leafFalse
    | 1 => PalState.leafTrue
    | 2 => PalState.pal
    | 3 => PalState.innerFalse
    | 4 => PalState.innerTrue
    | 5 => PalState.dead) fun s ↦ by
      cases s
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨4, rfl⟩
      · exact ⟨5, rfl⟩

private def palStep (q0 q1 : PalState) : PalState :=
  match q0, q1 with
  | .leafFalse, .innerFalse => .pal
  | .leafTrue, .innerTrue => .pal
  | .leafFalse, .leafFalse => .innerFalse
  | .leafTrue, .leafFalse => .innerFalse
  | .pal, .leafFalse => .innerFalse
  | .leafFalse, .leafTrue => .innerTrue
  | .leafTrue, .leafTrue => .innerTrue
  | .pal, .leafTrue => .innerTrue
  | _, _ => .dead

private def palDFTA : DFTA (assocSig Bool) PalState where
  accept := { .leafFalse, .leafTrue, .pal }
  delta
    | .const false, _ => .leafFalse
    | .const true, _ => .leafTrue
    | .bin, u => palStep (u 0) (u 1)

private theorem palDFTA_classify (t : Tree (assocSig Bool)) :
    (palDFTA.evalTree t = .leafFalse ↔ t = assocLeaf false) ∧
    (palDFTA.evalTree t = .leafTrue ↔ t = assocLeaf true) ∧
    (palDFTA.evalTree t = .innerFalse ↔ ∃ u, PalTree u ∧ t = assocNode u (assocLeaf false)) ∧
    (palDFTA.evalTree t = .innerTrue ↔ ∃ u, PalTree u ∧ t = assocNode u (assocLeaf true)) ∧
    ((palDFTA.evalTree t = .leafFalse ∨ palDFTA.evalTree t = .leafTrue ∨
      palDFTA.evalTree t = .pal) ↔ PalTree t) := by
  induction t with
  | var e => exact e.elim
  | app f args ih =>
    cases f with
    | const c =>
      have hleaf : Term.app (AssocSymbol.const c) args = assocLeaf c := by
        simp only [assocLeaf]; congr 1; funext i; exact i.elim0
      rw [hleaf]
      cases c
      · refine ⟨by simp [palDFTA, assocLeaf], by simp [palDFTA, assocLeaf], ?_, ?_, ?_⟩
        · constructor
          · intro h; simp [palDFTA, assocLeaf] at h
          · rintro ⟨u, _, h⟩; simp [assocLeaf, assocNode] at h
        · constructor
          · intro h; simp [palDFTA, assocLeaf] at h
          · rintro ⟨u, _, h⟩; simp [assocLeaf, assocNode] at h
        · exact ⟨fun _ ↦ PalTree.leaf false, fun _ ↦ Or.inl rfl⟩
      · refine ⟨by simp [palDFTA, assocLeaf], by simp [palDFTA, assocLeaf], ?_, ?_, ?_⟩
        · constructor
          · intro h; simp [palDFTA, assocLeaf] at h
          · rintro ⟨u, _, h⟩; simp [assocLeaf, assocNode] at h
        · constructor
          · intro h; simp [palDFTA, assocLeaf] at h
          · rintro ⟨u, _, h⟩; simp [assocLeaf, assocNode] at h
        · exact ⟨fun _ ↦ PalTree.leaf true, fun _ ↦ Or.inr (Or.inl rfl)⟩
    | bin =>
      have hnode : Term.app AssocSymbol.bin args = assocNode (args 0) (args 1) := by
        simp only [assocNode]; congr 1; funext i; fin_cases i <;> rfl
      rw [hnode]
      have h0 := ih 0
      have h1 := ih 1
      have hneF : assocNode (args 0) (args 1) ≠ assocLeaf false := by
        simp [assocNode, assocLeaf]
      have hneT : assocNode (args 0) (args 1) ≠ assocLeaf true := by
        simp [assocNode, assocLeaf]
      have hev : palDFTA.evalTree (assocNode (args 0) (args 1)) =
          palStep (palDFTA.evalTree (args 0)) (palDFTA.evalTree (args 1)) := rfl
      have hbin_inj : ∀ {a₁ b₁ a₂ b₂ : Tree (assocSig Bool)},
          assocNode a₁ b₁ = assocNode a₂ b₂ → a₁ = a₂ ∧ b₁ = b₂ := by
        intro a₁ b₁ a₂ b₂ h
        simp only [assocNode, Term.app.injEq, true_and] at h
        have h' := eq_of_heq h
        exact ⟨congrFun h' 0, congrFun h' 1⟩
      rw [hev]
      generalize hq0 : palDFTA.evalTree (args 0) = q0 at h0 ⊢
      generalize hq1 : palDFTA.evalTree (args 1) = q1 at h1 ⊢
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · constructor
        · intro h; cases q0 <;> cases q1 <;> simp [palStep] at h
        · intro h; exact absurd h hneF
      · constructor
        · intro h; cases q0 <;> cases q1 <;> simp [palStep] at h
        · intro h; exact absurd h hneT
      · constructor
        · intro h
          cases q0 <;> cases q1 <;> simp [palStep] at h
          · exact ⟨args 0, h0.2.2.2.2.1 (Or.inl rfl), by rw [h1.1.1 rfl]⟩
          · exact ⟨args 0, h0.2.2.2.2.1 (Or.inr (Or.inl rfl)), by rw [h1.1.1 rfl]⟩
          · exact ⟨args 0, h0.2.2.2.2.1 (Or.inr (Or.inr rfl)), by rw [h1.1.1 rfl]⟩
        · rintro ⟨u, hu, heq⟩
          rcases hbin_inj heq with ⟨rfl, hr⟩
          have hq1F : q1 = .leafFalse := h1.1.2 hr
          have hq0P := h0.2.2.2.2.2 hu
          subst hq1F
          rcases hq0P with rfl | rfl | rfl <;> rfl
      · constructor
        · intro h
          cases q0 <;> cases q1 <;> simp [palStep] at h
          · exact ⟨args 0, h0.2.2.2.2.1 (Or.inl rfl), by rw [h1.2.1.1 rfl]⟩
          · exact ⟨args 0, h0.2.2.2.2.1 (Or.inr (Or.inl rfl)), by rw [h1.2.1.1 rfl]⟩
          · exact ⟨args 0, h0.2.2.2.2.1 (Or.inr (Or.inr rfl)), by rw [h1.2.1.1 rfl]⟩
        · rintro ⟨u, hu, heq⟩
          rcases hbin_inj heq with ⟨rfl, hr⟩
          have hq1T : q1 = .leafTrue := h1.2.1.2 hr
          have hq0P := h0.2.2.2.2.2 hu
          subst hq1T
          rcases hq0P with rfl | rfl | rfl <;> rfl
      · constructor
        · intro h
          cases q0 <;> cases q1 <;> simp [palStep] at h
          · rcases h1.2.2.1.1 rfl with ⟨u, hu, heq⟩
            rw [h0.1.1 rfl, heq]
            exact PalTree.wrap false hu
          · rcases h1.2.2.2.1.1 rfl with ⟨u, hu, heq⟩
            rw [h0.2.1.1 rfl, heq]
            exact PalTree.wrap true hu
        · intro hp
          generalize ht : assocNode (args 0) (args 1) = t' at hp
          cases hp with
          | leaf c => cases c <;> exact absurd ht (by assumption)
          | @wrap c u hu =>
            rcases hbin_inj ht with ⟨hl, hr⟩
            cases c
            · have hq0F : q0 = .leafFalse := h0.1.2 hl
              have hq1I : q1 = .innerFalse := h1.2.2.1.2 ⟨u, hu, hr⟩
              subst hq0F; subst hq1I; simp [palStep]
            · have hq0T : q0 = .leafTrue := h0.2.1.2 hl
              have hq1I : q1 = .innerTrue := h1.2.2.2.1.2 ⟨u, hu, hr⟩
              subst hq0T; subst hq1I; simp [palStep]

/-- The palindrome tree language of Section 3 (`main.tex:414-418`) is regular. -/
theorem isRegularTreeLang_palTreeLang : IsRegularTreeLang palTreeLang := by
  have hlang : palDFTA.lang = palTreeLang := by
    ext t
    rw [palDFTA.mem_lang_iff]
    change (palDFTA.evalTree t = .leafFalse ∨ palDFTA.evalTree t = .leafTrue ∨
      palDFTA.evalTree t = .pal) ↔ PalTree t
    exact (palDFTA_classify t).2.2.2.2
  rw [← hlang]
  exact isRegularTreeLang_of_dfta palDFTA

/-- Odd-length binary palindromes `w = w.reverse ∧ w.length % 2 = 1`. -/
def oddPalindromeLang : Language Bool :=
  { w | w = w.reverse ∧ w.length % 2 = 1 }

/-- The yields of `palTreeLang` are precisely the odd-length palindromes over `Bool`. -/
theorem yields_palTreeLang_eq_oddPalindromeLang :
    { w | ∃ t ∈ palTreeLang, yield t = w } = oddPalindromeLang := by
  ext w
  constructor
  · rintro ⟨t, ht, rfl⟩
    induction ht with
    | leaf c => simp [oddPalindromeLang]
    | wrap c _ ih =>
      rcases ih with ⟨hrev, hodd⟩
      refine ⟨?_, ?_⟩
      · simp only [yield_assocNode, yield_assocLeaf, List.reverse_append, List.reverse_cons,
          List.reverse_nil, List.nil_append, List.singleton_append]
        rw [← hrev]
        rfl
      · simp only [yield_assocNode, yield_assocLeaf, List.length_append, List.length_singleton]
        omega
  · rintro ⟨hrev, hodd⟩
    -- Strong induction on `w.length`.
    induction hn : w.length using Nat.strong_induction_on generalizing w with
    | _ n ih =>
      match w with
      | [] => simp at hodd
      | [c] => exact ⟨assocLeaf c, PalTree.leaf c, rfl⟩
      | c :: d₀ :: rest =>
        rcases List.eq_nil_or_concat (d₀ :: rest) with hnil | ⟨inner, d, hconcat⟩
        · exact absurd hnil (List.cons_ne_nil _ _)
        · rw [hconcat] at hrev hn hodd ⊢
          have hcd : c = d ∧ inner = inner.reverse := by
            have h1 : c :: (inner ++ [d]) = d :: (inner.reverse ++ [c]) := by
              simpa [List.reverse_append, List.reverse_cons] using hrev
            injection h1 with hcd hrest
            have h2 : inner = inner.reverse := by
              have := congrArg List.dropLast hrest
              simpa [List.dropLast_append_of_ne_nil] using this
            exact ⟨hcd, h2⟩
          rcases hcd with ⟨rfl, hinner_rev⟩
          have hlen_inner : inner.length < n := by
            simp only [List.length_cons, List.length_concat] at hn
            omega
          have hodd_inner : inner.length % 2 = 1 := by
            simp only [List.length_cons, List.length_concat] at hodd
            omega
          rcases ih inner.length hlen_inner inner hinner_rev hodd_inner rfl with ⟨u, hu, hyu⟩
          refine ⟨assocNode (assocLeaf c) (assocNode u (assocLeaf c)), PalTree.wrap c hu, ?_⟩
          simp only [yield_assocNode, yield_assocLeaf, hyu, List.singleton_append,
            List.concat_eq_append]

/-- The word language of odd-length binary palindromes is not regular (via Myhill–Nerode). -/
theorem not_isRegular_oddPalindromeLang : ¬ oddPalindromeLang.IsRegular := by
  intro hreg
  have hfin := Language.IsRegular.finite_nerodeQuotient hreg
  let f : ℕ → oddPalindromeLang.NerodeQuotient :=
    fun n ↦ Quotient.mk _ (List.replicate n false ++ [true])
  have hinj : Function.Injective f := by
    intro m n hmn
    have hrel := Quotient.exact hmn
    have htest := hrel (List.replicate m false)
    have hleft : (List.replicate m false ++ [true]) ++ List.replicate m false ∈
        oddPalindromeLang := by
      refine ⟨?_, ?_⟩
      · simp [List.reverse_append, List.reverse_replicate]
      · simp only [List.length_append, List.length_replicate, List.length_singleton]
        omega
    have hright : (List.replicate n false ++ [true]) ++ List.replicate m false ∈
        oddPalindromeLang := htest.1 hleft
    rcases hright with ⟨hrev, _⟩
    have hrev' : List.replicate n false ++ (true :: List.replicate m false) =
        List.replicate m false ++ (true :: List.replicate n false) := by
      simpa [List.reverse_append, List.reverse_replicate, List.append_assoc] using hrev
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hget := congrArg (fun l ↦ l[m]?) hrev'
      have hl : (List.replicate n false ++ (true :: List.replicate m false))[m]? = some false := by
        rw [List.getElem?_append_left (by simp [hlt])]
        simp [hlt]
      have hr : (List.replicate m false ++ (true :: List.replicate n false))[m]? = some true := by
        rw [List.getElem?_append_right (by simp)]
        simp
      rw [hl, hr] at hget
      exact absurd hget (by decide)
    · have hget := congrArg (fun l ↦ l[n]?) hrev'
      have hl : (List.replicate n false ++ (true :: List.replicate m false))[n]? = some true := by
        rw [List.getElem?_append_right (by simp)]
        simp
      have hr : (List.replicate m false ++ (true :: List.replicate n false))[n]? = some false := by
        rw [List.getElem?_append_left (by simp [hgt])]
        simp [hgt]
      rw [hl, hr] at hget
      exact absurd hget (by decide)
  have : Finite ℕ := Finite.of_injective f hinj
  exact not_finite ℕ

/-- **Section 3 Remark (`main.tex:412-420`)**: no regular tree language consistent with
associativity can have the odd-length palindromes as its yield language; in particular,
`palTreeLang` is not consistent with associativity and cannot be extended to any regular
associative tree language with the same yields. -/
theorem no_assoc_regular_oddPalindrome_treeLang {L : Set (Tree (assocSig Bool))}
    (hreg : IsRegularTreeLang L)
    (hcons : Consistent ({assocRule Bool} : TRS (assocSig Bool) (Fin 3)) L) :
    { w | ∃ t ∈ L, yield t = w } ≠ oddPalindromeLang := by
  intro hy
  rcases (consistent_assoc_iff_regular_yield hreg).1 hcons with ⟨K, hKreg, rfl⟩
  have hKeq : K \ {[]} = oddPalindromeLang := by
    ext w
    rw [← hy]
    constructor
    · rintro ⟨hwK, hwne⟩
      match w with
      | [] => exact absurd rfl hwne
      | a :: l =>
        refine ⟨leftSkew a l, ?_, ?_⟩
        · rw [mem_treeLangFromWords_iff, leftSkew, yield_leftSkewAux, yield_assocLeaf]
          exact hwK
        · rw [leftSkew, yield_leftSkewAux, yield_assocLeaf]; rfl
    · rintro ⟨t, ht, rfl⟩
      exact ⟨(mem_treeLangFromWords_iff K t).1 ht, yield_ne_nil t⟩
  have hoddReg : oddPalindromeLang.IsRegular := by
    rw [← hKeq]
    have hnonempty : ({[]} : Language Bool)ᶜ.IsRegular := by
      have h1 : (1 : Language Bool).IsRegular := Cslib.Language.IsRegular.one
      exact Cslib.Language.IsRegular.compl h1
    have hdiff : K \ {[]} = K ⊓ ({[]} : Language Bool)ᶜ := rfl
    rw [hdiff]
    exact Cslib.Language.IsRegular.inf hKreg hnonempty
  exact not_isRegular_oddPalindromeLang hoddReg

end Papers.arxiv_2605_07710
