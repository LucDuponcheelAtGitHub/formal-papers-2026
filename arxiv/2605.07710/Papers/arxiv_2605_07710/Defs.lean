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

public import Cslib.Foundations.Relation.Confluence
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.List.Nodup
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith

/-!
# Signatures, Terms, Tree Automata, Term Rewriting Systems, and Advice Consistency

Core definitions and basic lemmas for *Learning Tree Automata with Term Rewriting*
(`arXiv:2605.07710`, Sections 2, 3, and 3.3).

## Main definitions

* `Papers.arxiv_2605_07710.Signature`: ranked alphabet `(Symbol, arity)` and constant existence.
* `Papers.arxiv_2605_07710.Term`, `Papers.arxiv_2605_07710.Tree`: ranked terms and ground
  terms (trees), with size, variable occurrence list, linearity, groundness, and substitutions.
* `Papers.arxiv_2605_07710.Context`: ranked tree contexts with a single hole, proved equivalent
  to single-variable terms with one variable occurrence.
* `Papers.arxiv_2605_07710.DFTA`: bottom-up deterministic finite tree automaton with tree
  evaluation (`evalTree`, corresponding to `\widehat{\delta}`), term state transformations
  (`evalTerm`, corresponding to `\vec{\delta}_{\mathcal{A}}`), context evaluation (`evalContext`),
  and recognized tree language (`lang`).
* `Papers.arxiv_2605_07710.RewriteRule`, `TRS`, `TermStep`, `GroundStep`, `GroundSteps`:
  term rewriting systems and their single-step and reflexive-transitive rewrite relations,
  reusing `Cslib`'s `Relation.Normal`, `Relation.Terminating`, `Relation.Confluent`, and
  `Relation.Convergent`.
* `Papers.arxiv_2605_07710.Consistent`, `PosConsistent`, `NegConsistent` (Definition
  `def:consistent`, `main.tex:363-374`) and `AdviceLearningInstance` (`main.tex:381-391`).

## Main results

* `Context.equivSingleVarTerm`: 1-to-1 correspondence between `Context S` and terms over `Unit`
  with a single occurrence of `()`.
* `groundSteps_iff_termSteps`: over signatures with a constant symbol, ground rewriting agrees
  with general term rewriting restricted to ground terms.
* `consistent_iff_pos_and_neg`, `posConsistent_iff_negConsistent_compl`: basic consistency
  identities (`main.tex:376`, `main.tex:596-597`).
* `inconsistency_yields_counterexample`: soundness of counterexample extraction from an
  inconsistent candidate automaton (`main.tex:393-404`).
* `membership_cache_sound_of_convergent`: soundness of membership query caching modulo normal
  forms of a convergent advice subset (`main.tex:730-750`).
-/

public section

namespace Papers.arxiv_2605_07710

universe u v w

/-! ### Signatures, terms, and trees (Section 2.1–2.2) -/

/-- A ranked alphabet (signature) `S = (F, Ar)` consisting of a type of symbols and an arity
function `arity : Symbol → ℕ` (`main.tex:231-233`). -/
structure Signature where
  /-- The type of function symbols. -/
  Symbol : Type u
  /-- The arity assigned to each function symbol. -/
  arity : Symbol → ℕ

/-- A signature contains at least one constant (arity-`0`) symbol (`main.tex:244`). -/
def Signature.HasConstant (S : Signature.{u}) : Prop :=
  ∃ c : S.Symbol, S.arity c = 0

theorem Signature.hasConstant_iff (S : Signature.{u}) :
    S.HasConstant ↔ ∃ c : S.Symbol, S.arity c = 0 := Iff.rfl

/-- Terms over a ranked signature `S` and a type of variables `X` (`main.tex:237-241`). -/
inductive Term (S : Signature.{u}) (X : Type v) : Type (max u v)
  /-- A variable occurrence. -/
  | var (x : X) : Term S X
  /-- Application of a function symbol `f` to `S.arity f` subterms. -/
  | app (f : S.Symbol) (args : Fin (S.arity f) → Term S X) : Term S X

/-- Ground terms (ranked trees) over `S`, represented as `Term S Empty` (`main.tex:242-243`,
`main.tex:259`). -/
abbrev Tree (S : Signature.{u}) : Type u := Term S Empty

namespace Term

variable {S : Signature.{u}} {X : Type v} {Y : Type w} {Z : Type*}

/-- Number of nodes (variables and function-symbol occurrences) in a term. -/
@[expose] def size : Term S X → ℕ
  | .var _ => 1
  | .app f args => 1 + ∑ i : Fin (S.arity f), (args i).size

@[simp] theorem size_var (x : X) : (Term.var (S := S) x).size = 1 := rfl

@[simp] theorem size_app (f : S.Symbol) (args : Fin (S.arity f) → Term S X) :
    (Term.app f args).size = 1 + ∑ i : Fin (S.arity f), (args i).size := rfl

theorem size_pos (t : Term S X) : 0 < t.size := by
  cases t <;> simp [size]

/-- Left-to-right list of variable occurrences in a term. -/
@[expose] def varList : Term S X → List X
  | .var x => [x]
  | .app f args => (List.finRange (S.arity f)).flatMap fun i ↦ (args i).varList

@[simp] theorem varList_var (x : X) : (Term.var (S := S) x).varList = [x] := rfl

@[simp] theorem varList_app (f : S.Symbol) (args : Fin (S.arity f) → Term S X) :
    (Term.app f args).varList = (List.finRange (S.arity f)).flatMap fun i ↦ (args i).varList :=
  rfl

/-- A term is linear if every variable occurs at most once in it (`main.tex:245`). -/
def IsLinear (t : Term S X) : Prop := t.varList.Nodup

theorem isLinear_iff (t : Term S X) : t.IsLinear ↔ t.varList.Nodup := Iff.rfl

/-- A term is ground if it contains no variables (`main.tex:242-243`). -/
def IsGround (t : Term S X) : Prop := t.varList = []

theorem isGround_iff (t : Term S X) : t.IsGround ↔ t.varList = [] := Iff.rfl

theorem isLinear_var (x : X) : (Term.var (S := S) x).IsLinear := by
  simp [IsLinear]

theorem isLinear_app_iff (f : S.Symbol) (args : Fin (S.arity f) → Term S X) :
    (Term.app f args).IsLinear ↔
      (∀ i, (args i).IsLinear) ∧
        ∀ i j, i ≠ j → List.Disjoint (args i).varList (args j).varList := by
  simp only [IsLinear, varList_app, List.nodup_flatMap, List.mem_finRange, true_implies]
  constructor
  · rintro ⟨hsub, hpw⟩
    refine ⟨hsub, fun i j hij x hxi hxj ↦ ?_⟩
    have hdisj : List.Disjoint (args i).varList (args j).varList := by
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hpair := List.pairwise_iff_getElem.1 hpw
        have hi : i.val < (List.finRange (S.arity f)).length := by simp
        have hj : j.val < (List.finRange (S.arity f)).length := by simp
        have := hpair i.val j.val hi hj hlt
        simpa [List.getElem_finRange] using this
      · have hpair := List.pairwise_iff_getElem.1 hpw
        have hi : i.val < (List.finRange (S.arity f)).length := by simp
        have hj : j.val < (List.finRange (S.arity f)).length := by simp
        have := hpair j.val i.val hj hi hgt
        exact (by simpa [List.getElem_finRange] using this :
          List.Disjoint (args j).varList (args i).varList).symm
    exact hdisj hxi hxj
  · rintro ⟨hsub, hdisj⟩
    refine ⟨hsub, List.pairwise_iff_getElem.2 fun a b ha hb hab ↦ ?_⟩
    have ha' : a < S.arity f := by simpa using ha
    have hb' : b < S.arity f := by simpa using hb
    have hne : (⟨a, ha'⟩ : Fin (S.arity f)) ≠ ⟨b, hb'⟩ := by
      intro h; exact absurd (congrArg Fin.val h) (Nat.ne_of_lt hab)
    simpa [List.getElem_finRange] using hdisj ⟨a, ha'⟩ ⟨b, hb'⟩ hne

theorem isGround_var_iff (x : X) : ¬ (Term.var (S := S) x).IsGround := by
  simp [IsGround]

theorem isGround_app_iff (f : S.Symbol) (args : Fin (S.arity f) → Term S X) :
    (Term.app f args).IsGround ↔ ∀ i, (args i).IsGround := by
  simp [IsGround, List.flatMap_eq_nil_iff]

/-- Homomorphic extension of a substitution `σ : X → Term S Y` to `Term S X` (`main.tex:247-253`).
-/
@[expose] def subst (σ : X → Term S Y) : Term S X → Term S Y
  | .var x => σ x
  | .app f args => .app f fun i ↦ (args i).subst σ

@[simp] theorem subst_var (σ : X → Term S Y) (x : X) :
    (Term.var (S := S) x).subst σ = σ x := rfl

@[simp] theorem subst_app (σ : X → Term S Y) (f : S.Symbol)
    (args : Fin (S.arity f) → Term S X) :
    (Term.app f args).subst σ = .app f fun i ↦ (args i).subst σ := rfl

theorem subst_id (t : Term S X) : t.subst Term.var = t := by
  induction t with
  | var x => rfl
  | app f args ih =>
    simp only [subst_app]
    congr 1; funext i; exact ih i

theorem subst_comp (τ : Y → Term S Z) (σ : X → Term S Y) (t : Term S X) :
    (t.subst σ).subst τ = t.subst (fun x ↦ (σ x).subst τ) := by
  induction t with
  | var x => rfl
  | app f args ih =>
    simp only [subst_app]
    congr 1; funext i; exact ih i

theorem subst_congr {σ₁ σ₂ : X → Term S Y} {t : Term S X}
    (h : ∀ x ∈ t.varList, σ₁ x = σ₂ x) : t.subst σ₁ = t.subst σ₂ := by
  induction t with
  | var x => exact h x (by simp)
  | app f args ih =>
    simp only [subst_app]
    congr 1; funext i
    exact ih i fun x hx ↦ h x (by simp only [varList_app, List.mem_flatMap]; exact ⟨i, by simp, hx⟩)

/-- Single-variable substitution `t[x ↦ s]` (`main.tex:254-255`). -/
@[expose] def substSingle [DecidableEq X] (x : X) (s : Term S X) (t : Term S X) : Term S X :=
  t.subst fun y ↦ if y = x then s else .var y

/-- Embed a ground tree `t : Tree S` into `Term S X`. -/
@[expose] def ofTree (t : Tree S) : Term S X :=
  t.subst Empty.elim

theorem varList_ofTree (t : Tree S) : (ofTree (X := X) t).varList = [] := by
  induction t with
  | var e => exact e.elim
  | app f args ih =>
    simp only [ofTree, subst_app, varList_app, List.flatMap_eq_nil_iff]
    intro i _; exact ih i

theorem isGround_ofTree (t : Tree S) : (ofTree (X := X) t).IsGround :=
  varList_ofTree t

theorem subst_ofTree (σ : X → Term S Y) (t : Tree S) :
    (ofTree t).subst σ = ofTree t := by
  rw [ofTree, subst_comp]
  congr 1; funext e; exact e.elim

theorem subst_ofTree_tree (σ : X → Tree S) (t : Tree S) :
    (ofTree t).subst σ = t := by
  rw [ofTree, subst_comp]
  conv_rhs => rw [← subst_id t]
  congr 1; funext e; exact e.elim

theorem ofTree_injective : Function.Injective (ofTree (S := S) (X := X)) := by
  intro t₁ t₂ h
  induction t₁ generalizing t₂ with
  | var e => exact e.elim
  | app f₁ args₁ ih =>
    cases t₂ with
    | var e => exact e.elim
    | app f₂ args₂ =>
      simp only [ofTree, subst_app, Term.app.injEq] at h
      rcases h with ⟨rfl, hargs⟩
      congr 1; funext i
      exact ih i (congr_fun (eq_of_heq hargs) i)

theorem size_ofTree (t : Tree S) : (ofTree (X := X) t).size = t.size := by
  induction t with
  | var e => exact e.elim
  | app f args ih =>
    simp only [ofTree, subst_app, size_app]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ ih i

/-- Convert any ground term `t : Term S X` (`t.IsGround`) into a `Tree S`. -/
@[expose] def toTree : (t : Term S X) → t.IsGround → Tree S
  | .var x, h => absurd h (isGround_var_iff x)
  | .app f args, h => .app f fun i ↦ (args i).toTree ((isGround_app_iff f args).1 h i)

theorem ofTree_toTree (t : Term S X) (h : t.IsGround) : ofTree (t.toTree h) = t := by
  induction t with
  | var x => exact absurd h (isGround_var_iff x)
  | app f args ih =>
    simp only [toTree, ofTree, subst_app]
    congr 1; funext i
    exact ih i ((isGround_app_iff f args).1 h i)

theorem toTree_ofTree (t : Tree S) : (ofTree (X := X) t).toTree (isGround_ofTree t) = t :=
  ofTree_injective (ofTree_toTree (ofTree t) (isGround_ofTree t))

theorem isGround_iff_exists_tree (t : Term S X) : t.IsGround ↔ ∃ s : Tree S, ofTree s = t :=
  ⟨fun h ↦ ⟨t.toTree h, ofTree_toTree t h⟩, fun ⟨s, hs⟩ ↦ hs ▸ isGround_ofTree s⟩

/-- A ground constant tree constructed from a constant symbol `c` with `S.arity c = 0`. -/
@[expose] def constTree (c : S.Symbol) (hc : S.arity c = 0) : Tree S :=
  .app c fun i ↦ (hc ▸ i).elim0

theorem nonempty_tree_of_hasConstant (h : S.HasConstant) : Nonempty (Tree S) :=
  let ⟨c, hc⟩ := h; ⟨constTree c hc⟩

end Term

/-! ### Contexts (Section 2.2) -/

/-- A context over `S` is a ranked tree with a single hole (`main.tex:264-265`). -/
inductive Context (S : Signature.{u}) : Type u
  /-- The trivial (empty) context consisting solely of the hole. -/
  | hole : Context S
  /-- A function symbol `f` with a chosen hole index `idx`, sibling ground trees on all other
  positions, and an inner context inside position `idx`. -/
  | node (f : S.Symbol) (idx : Fin (S.arity f))
      (siblings : (j : Fin (S.arity f)) → j ≠ idx → Tree S) (inner : Context S) : Context S

namespace Context

variable {S : Signature.{u}}

/-- Plug a tree `t` into the hole of a context `c`, written `c(t)` (`main.tex:265`). -/
@[expose] def plug : Context S → Tree S → Tree S
  | .hole, t => t
  | .node f idx sibs inner, t =>
    .app f fun j ↦ if h : j = idx then inner.plug t else sibs j h

@[simp] theorem plug_hole (t : Tree S) : (Context.hole (S := S)).plug t = t := rfl

@[simp] theorem plug_node (f : S.Symbol) (idx : Fin (S.arity f))
    (sibs : (j : Fin (S.arity f)) → j ≠ idx → Tree S) (inner : Context S) (t : Tree S) :
    (Context.node f idx sibs inner).plug t =
      .app f fun j ↦ if h : j = idx then inner.plug t else sibs j h := rfl

/-- Composition of contexts `(c₁.comp c₂).plug t = c₁.plug (c₂.plug t)`. -/
@[expose] def comp : Context S → Context S → Context S
  | .hole, c₂ => c₂
  | .node f idx sibs inner, c₂ => .node f idx sibs (inner.comp c₂)

@[simp] theorem plug_comp (c₁ c₂ : Context S) (t : Tree S) :
    (c₁.comp c₂).plug t = c₁.plug (c₂.plug t) := by
  induction c₁ with
  | hole => rfl
  | node f idx sibs inner ih =>
    simp only [comp, plug_node]
    congr 1; funext j; split_ifs with h
    · exact ih
    · rfl

/-- View a context as a term over the single variable `() : Unit` (`main.tex:264`). -/
@[expose] def toTerm : Context S → Term S Unit
  | .hole => .var ()
  | .node f idx sibs inner =>
    .app f fun j ↦ if h : j = idx then inner.toTerm else Term.ofTree (sibs j h)

theorem varList_toTerm (c : Context S) : c.toTerm.varList = [()] := by
  induction c with
  | hole => rfl
  | node f idx sibs inner ih =>
    simp only [toTerm, Term.varList_app]
    have hsplit : ∀ j : Fin (S.arity f),
        (if h : j = idx then inner.toTerm else Term.ofTree (sibs j h)).varList =
          if j = idx then [()] else [] := by
      intro j; split_ifs with h
      · exact ih
      · exact Term.varList_ofTree (sibs j h)
    simp_rw [hsplit]
    have hmem : idx ∈ List.finRange (S.arity f) := List.mem_finRange idx
    have hnodup : (List.finRange (S.arity f)).Nodup := List.nodup_finRange (S.arity f)
    clear hsplit ih sibs inner
    generalize List.finRange (S.arity f) = l at hmem hnodup ⊢
    induction l with
    | nil => simp at hmem
    | cons a l ihl =>
      rw [List.nodup_cons] at hnodup
      rw [List.flatMap_cons]
      rcases List.mem_cons.1 hmem with rfl | hm
      · have hzero : l.flatMap (fun j ↦ if j = idx then [()] else []) = [] := by
          rw [List.flatMap_eq_nil_iff]
          intro j hj
          have hne : j ≠ idx := fun heq ↦ hnodup.1 (heq ▸ hj)
          simp [hne]
        simp [hzero]
      · have hne : a ≠ idx := fun heq ↦ hnodup.1 (heq ▸ hm)
        simp [hne, ihl hm hnodup.2]

theorem plug_eq_subst_toTerm (c : Context S) (t : Tree S) :
    c.plug t = c.toTerm.subst (fun _ ↦ t) := by
  induction c with
  | hole => rfl
  | node f idx sibs inner ih =>
    simp only [plug_node, toTerm, Term.subst_app]
    congr 1; funext j; split_ifs with h
    · exact ih
    · exact (Term.subst_ofTree_tree (fun _ ↦ t) (sibs j h)).symm

private theorem exists_unique_pos_of_length_one {α : Type*} {n : ℕ}
    (g : Fin n → List α) (h : ((List.finRange n).flatMap g).length = 1) :
    ∃ idx : Fin n, (g idx).length = 1 ∧ ∀ j, j ≠ idx → g j = [] := by
  have hsum : (List.finRange n).flatMap g ≠ [] := by
    intro hemp; rw [hemp] at h; simp at h
  obtain ⟨idx, _, hne⟩ : ∃ i ∈ List.finRange n, g i ≠ [] := by
    by_contra hall
    push Not at hall
    exact hsum (List.flatMap_eq_nil_iff.2 hall)
  have hpos : 0 < (g idx).length := List.length_pos_iff.2 hne
  have hlen : ((List.finRange n).flatMap g).length = ∑ i : Fin n, (g i).length := by
    rw [List.length_flatMap, ← Fin.sum_univ_def]
  rw [hlen] at h
  have hother : ∀ j, j ≠ idx → (g j).length = 0 := by
    intro j hj
    by_contra hjpos
    have h2 : 2 ≤ (g idx).length + (g j).length := by omega
    have hle : (g idx).length + (g j).length ≤ ∑ i : Fin n, (g i).length := by
      have hpair : ({idx, j} : Finset (Fin n)).sum (fun i ↦ (g i).length) =
          (g idx).length + (g j).length := Finset.sum_pair hj.symm
      rw [← hpair]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    omega
  refine ⟨idx, ?_, fun j hj ↦ List.eq_nil_of_length_eq_zero (hother j hj)⟩
  have hsingle : ∑ i : Fin n, (g i).length = (g idx).length := by
    rw [Finset.sum_eq_single idx]
    · intro j _ hj; exact hother j hj
    · intro habs; exact absurd (Finset.mem_univ idx) habs
  omega

/-- Extract a `Context S` from any term over `Unit` with exactly one occurrence of `()`. -/
noncomputable def ofSingleVarTerm : (t : Term S Unit) → t.varList.length = 1 → Context S
  | .var (), _ => .hole
  | .app f args, h =>
    let hex := exists_unique_pos_of_length_one (fun i ↦ (args i).varList) h
    let idx := Classical.choose hex
    let hspec := Classical.choose_spec hex
    .node f idx (fun j hj ↦ (args j).toTree (hspec.2 j hj))
      (ofSingleVarTerm (args idx) hspec.1)

theorem toTerm_ofSingleVarTerm (t : Term S Unit) (h : t.varList.length = 1) :
    (ofSingleVarTerm t h).toTerm = t := by
  induction t with
  | var u => cases u; rfl
  | app f args ih =>
    simp only [ofSingleVarTerm, toTerm]
    congr 1; funext j
    split_ifs with hj
    · subst hj
      exact ih _ _
    · exact Term.ofTree_toTree (args j) _

theorem toTerm_injective : Function.Injective (toTerm (S := S)) := by
  intro c₁ c₂ h
  induction c₁ generalizing c₂ with
  | hole =>
    cases c₂ with
    | hole => rfl
    | node _ _ _ _ => simp [toTerm] at h
  | node f₁ idx₁ sibs₁ inner₁ ih =>
    cases c₂ with
    | hole => simp [toTerm] at h
    | node f₂ idx₂ sibs₂ inner₂ =>
      simp only [toTerm, Term.app.injEq] at h
      rcases h with ⟨rfl, hargs⟩
      have hargs' : ∀ j, (if h : j = idx₁ then inner₁.toTerm else Term.ofTree (sibs₁ j h)) =
          (if h : j = idx₂ then inner₂.toTerm else Term.ofTree (sibs₂ j h)) :=
        congr_fun (eq_of_heq hargs)
      have hidx : idx₁ = idx₂ := by
        by_contra hne
        have hlen := congrArg (fun t ↦ t.varList.length) (hargs' idx₁)
        simp [hne, varList_toTerm, Term.varList_ofTree] at hlen
      subst hidx
      have hinner : inner₁ = inner₂ := by
        apply ih
        have := hargs' idx₁
        simpa using this
      subst hinner
      congr 1
      funext j hj
      have := hargs' j
      simp only [hj, ↓reduceDIte] at this
      exact Term.ofTree_injective this

/-- Exact equivalence between `Context S` and terms over `Unit` with a single occurrence of `()`
(`main.tex:264-265`). -/
noncomputable def equivSingleVarTerm :
    Context S ≃ { t : Term S Unit // t.varList.length = 1 } where
  toFun c := ⟨c.toTerm, by rw [varList_toTerm]; rfl⟩
  invFun t := ofSingleVarTerm t.1 t.2
  left_inv c := toTerm_injective (toTerm_ofSingleVarTerm c.toTerm _)
  right_inv t := Subtype.ext (toTerm_ofSingleVarTerm t.1 t.2)

end Context

/-! ### Bottom-up deterministic finite tree automata (Section 2.3) -/

/-- A bottom-up deterministic finite tree automaton (DFTA) `A = (S, Q, Q_acc, δ)`
(`main.tex:269-275`). Finiteness of `Q` is carried by `[Finite Q]` (or `[Fintype Q]`). -/
@[ext]
structure DFTA (S : Signature.{u}) (Q : Type v) where
  /-- The set of accepting states `Q_acc`. -/
  accept : Set Q
  /-- The bottom-up transition function `δ`, taking a symbol `f` and `S.arity f` states. -/
  delta : (f : S.Symbol) → (Fin (S.arity f) → Q) → Q

namespace DFTA

variable {S : Signature.{u}} {Q : Type v} {Q' : Type w} {X : Type*}

/-- Bottom-up evaluation of a ground tree `t`, denoted `\widehat{\delta}(t)`
(`main.tex:276-280`). -/
@[expose] def evalTree (A : DFTA S Q) : Tree S → Q
  | .var e => e.elim
  | .app f args => A.delta f fun i ↦ A.evalTree (args i)

@[simp] theorem evalTree_app (A : DFTA S Q) (f : S.Symbol)
    (args : Fin (S.arity f) → Tree S) :
    A.evalTree (.app f args) = A.delta f fun i ↦ A.evalTree (args i) := rfl

theorem evalTree_constTree (A : DFTA S Q) (c : S.Symbol) (hc : S.arity c = 0) :
    A.evalTree (Term.constTree c hc) = A.delta c fun i ↦ (hc ▸ i).elim0 := by
  simp only [Term.constTree, evalTree_app]
  congr 1; funext i; exact (hc ▸ i).elim0

/-- State transformation `\vec{\delta}_A(t)` induced by a term `t` with variables in `X`
(`main.tex:437-443`). -/
@[expose] def evalTerm (A : DFTA S Q) : Term S X → (X → Q) → Q
  | .var x, ρ => ρ x
  | .app f args, ρ => A.delta f fun i ↦ A.evalTerm (args i) ρ

@[simp] theorem evalTerm_var (A : DFTA S Q) (x : X) (ρ : X → Q) :
    A.evalTerm (.var x) ρ = ρ x := rfl

@[simp] theorem evalTerm_app (A : DFTA S Q) (f : S.Symbol)
    (args : Fin (S.arity f) → Term S X) (ρ : X → Q) :
    A.evalTerm (.app f args) ρ = A.delta f fun i ↦ A.evalTerm (args i) ρ := rfl

theorem evalTerm_congr (A : DFTA S Q) {t : Term S X} {ρ₁ ρ₂ : X → Q}
    (h : ∀ x ∈ t.varList, ρ₁ x = ρ₂ x) : A.evalTerm t ρ₁ = A.evalTerm t ρ₂ := by
  induction t with
  | var x => exact h x (by simp)
  | app f args ih =>
    simp only [evalTerm_app]
    congr 1; funext i
    exact ih i fun x hx ↦
      h x (by simp only [Term.varList_app, List.mem_flatMap]; exact ⟨i, by simp, hx⟩)

theorem evalTree_subst (A : DFTA S Q) (σ : X → Tree S) (t : Term S X) :
    A.evalTree (t.subst σ) = A.evalTerm t (fun x ↦ A.evalTree (σ x)) := by
  induction t with
  | var x => rfl
  | app f args ih =>
    simp only [Term.subst_app, evalTree_app, evalTerm_app]
    congr 1; funext i; exact ih i

theorem evalTerm_ofTree (A : DFTA S Q) (t : Tree S) (ρ : X → Q) :
    A.evalTerm (Term.ofTree t) ρ = A.evalTree t := by
  induction t with
  | var e => exact e.elim
  | app f args ih =>
    simp only [Term.ofTree, Term.subst_app, evalTerm_app, evalTree_app]
    congr 1; funext i; exact ih i

theorem evalTerm_subst (A : DFTA S Q) {Y : Type*} (σ : X → Term S Y)
    (t : Term S X) (ρ : Y → Q) :
    A.evalTerm (t.subst σ) ρ = A.evalTerm t (fun x ↦ A.evalTerm (σ x) ρ) := by
  induction t with
  | var x => rfl
  | app f args ih =>
    simp only [Term.subst_app, evalTerm_app]
    congr 1; funext i; exact ih i

/-- Evaluation of a context `c` starting from a state `q` at the hole. -/
@[expose] def evalContext (A : DFTA S Q) : Context S → Q → Q
  | .hole, q => q
  | .node f idx sibs inner, q =>
    A.delta f fun j ↦ if h : j = idx then A.evalContext inner q else A.evalTree (sibs j h)

@[simp] theorem evalContext_hole (A : DFTA S Q) (q : Q) :
    A.evalContext .hole q = q := rfl

@[simp] theorem evalContext_node (A : DFTA S Q) (f : S.Symbol) (idx : Fin (S.arity f))
    (sibs : (j : Fin (S.arity f)) → j ≠ idx → Tree S) (inner : Context S) (q : Q) :
    A.evalContext (.node f idx sibs inner) q =
      A.delta f fun j ↦ if h : j = idx then A.evalContext inner q else A.evalTree (sibs j h) := rfl

theorem evalTree_plug (A : DFTA S Q) (c : Context S) (t : Tree S) :
    A.evalTree (c.plug t) = A.evalContext c (A.evalTree t) := by
  induction c with
  | hole => rfl
  | node f idx sibs inner ih =>
    simp only [Context.plug_node, evalTree_app, evalContext_node]
    congr 1; funext j; split_ifs with h
    · exact ih
    · rfl

theorem evalContext_comp (A : DFTA S Q) (c₁ c₂ : Context S) (q : Q) :
    A.evalContext (c₁.comp c₂) q = A.evalContext c₁ (A.evalContext c₂ q) := by
  induction c₁ with
  | hole => rfl
  | node f idx sibs inner ih =>
    simp only [Context.comp, evalContext_node]
    congr 1; funext j; split_ifs with h
    · exact ih
    · rfl

theorem evalContext_eq_evalTerm_toTerm (A : DFTA S Q) (c : Context S) (q : Q) :
    A.evalContext c q = A.evalTerm c.toTerm (fun _ ↦ q) := by
  induction c with
  | hole => rfl
  | node f idx sibs inner ih =>
    simp only [evalContext_node, Context.toTerm, evalTerm_app]
    congr 1; funext j; split_ifs with h
    · exact ih
    · exact (A.evalTerm_ofTree (sibs j h) _).symm

/-- The tree language `\mathcal{L}(A)` recognized by `A` (`main.tex:281-283`). -/
def lang (A : DFTA S Q) : Set (Tree S) := { t | A.evalTree t ∈ A.accept }

@[simp] theorem mem_lang_iff (A : DFTA S Q) (t : Tree S) :
    t ∈ A.lang ↔ A.evalTree t ∈ A.accept := Iff.rfl

/-- A state `q` is reachable in `A` if some ground tree evaluates to `q` (`main.tex:297`). -/
def Reachable (A : DFTA S Q) (q : Q) : Prop :=
  ∃ t : Tree S, A.evalTree t = q

theorem reachable_iff (A : DFTA S Q) (q : Q) :
    A.Reachable q ↔ ∃ t : Tree S, A.evalTree t = q := Iff.rfl

theorem reachable_evalTree (A : DFTA S Q) (t : Tree S) : A.Reachable (A.evalTree t) :=
  ⟨t, rfl⟩

/-- All states of `A` are reachable. -/
def AllReachable (A : DFTA S Q) : Prop :=
  ∀ q : Q, A.Reachable q

theorem allReachable_iff (A : DFTA S Q) : A.AllReachable ↔ ∀ q : Q, A.Reachable q := Iff.rfl

/-- Complement DFTA obtained by swapping accepting and non-accepting states (`main.tex:599`). -/
@[expose] def compl (A : DFTA S Q) : DFTA S Q where
  accept := A.acceptᶜ
  delta := A.delta

@[simp] theorem evalTree_compl (A : DFTA S Q) (t : Tree S) :
    A.compl.evalTree t = A.evalTree t := by
  induction t with
  | var e => exact e.elim
  | app f args ih =>
    simp only [evalTree_app, compl]
    congr 1; funext i; exact ih i

@[simp] theorem lang_compl (A : DFTA S Q) : A.compl.lang = A.langᶜ := by
  ext t
  simp only [lang, Set.mem_ofPred_eq, Set.mem_compl_iff, evalTree_compl]
  rfl

/-- Transport a DFTA along an equivalence `e : Q ≃ Q'`. -/
@[expose] def mapEquiv (A : DFTA S Q) (e : Q ≃ Q') : DFTA S Q' where
  accept := e.symm ⁻¹' A.accept
  delta f u := e (A.delta f fun i ↦ e.symm (u i))

theorem evalTree_mapEquiv (A : DFTA S Q) (e : Q ≃ Q') (t : Tree S) :
    (A.mapEquiv e).evalTree t = e (A.evalTree t) := by
  induction t with
  | var x => exact x.elim
  | app f args ih =>
    rw [evalTree_app, evalTree_app]
    change e (A.delta f fun i ↦ e.symm ((A.mapEquiv e).evalTree (args i))) = _
    congr 1; congr 1; funext i
    rw [ih i, e.symm_apply_apply]

theorem lang_mapEquiv (A : DFTA S Q) (e : Q ≃ Q') : (A.mapEquiv e).lang = A.lang := by
  ext t
  simp only [lang, Set.mem_ofPred_eq, evalTree_mapEquiv]
  change e.symm (e (A.evalTree t)) ∈ A.accept ↔ A.evalTree t ∈ A.accept
  rw [e.symm_apply_apply]

end DFTA

/-- A tree language `L` over `S` is regular if it is recognized by some DFTA with finitely many
states (`main.tex:281-293`). -/
def IsRegularTreeLang {S : Signature.{u}} (L : Set (Tree S)) : Prop :=
  ∃ (Q : Type u) (_ : Finite Q) (A : DFTA S Q), A.lang = L

theorem isRegularTreeLang_iff {S : Signature.{u}} (L : Set (Tree S)) :
    IsRegularTreeLang L ↔ ∃ (Q : Type u) (_ : Finite Q) (A : DFTA S Q), A.lang = L := Iff.rfl

theorem isRegularTreeLang_of_dfta {S : Signature.{u}} {Q : Type v} [Finite Q]
    (A : DFTA S Q) : IsRegularTreeLang A.lang := by
  classical
  let _ : Fintype Q := Fintype.ofFinite Q
  let e : Q ≃ ULift.{u} (Fin (Fintype.card Q)) :=
    (Fintype.equivFin Q).trans Equiv.ulift.symm
  exact ⟨ULift.{u} (Fin (Fintype.card Q)), inferInstance, A.mapEquiv e, A.lang_mapEquiv e⟩

theorem IsRegularTreeLang.compl {S : Signature.{u}} {L : Set (Tree S)}
    (hL : IsRegularTreeLang L) : IsRegularTreeLang Lᶜ := by
  rcases hL with ⟨Q, hQ, A, rfl⟩
  exact ⟨Q, hQ, A.compl, A.lang_compl⟩

/-! ### Term rewriting systems (Section 2.6) -/

/-- A rewrite rule `l → r` over signature `S` and variables `X` (`main.tex:321`). -/
@[ext]
structure RewriteRule (S : Signature.{u}) (X : Type v) where
  /-- Left-hand side of the rewrite rule. -/
  lhs : Term S X
  /-- Right-hand side of the rewrite rule. -/
  rhs : Term S X

/-- A term rewriting system (TRS) over `S` and `X` (`main.tex:319-320`). -/
abbrev TRS (S : Signature.{u}) (X : Type v) := Set (RewriteRule S X)

/-- Single-step rewrite relation `\rightarrow_{\mathcal{R}}` on `Term S X` (`main.tex:322-327`). -/
inductive TermStep {S : Signature.{u}} {X : Type v} (R : TRS S X) :
    Term S X → Term S X → Prop
  /-- Applying a rewrite rule under a substitution at the root. -/
  | rule {r : RewriteRule S X} (hr : r ∈ R) (σ : X → Term S X) :
      TermStep R (r.lhs.subst σ) (r.rhs.subst σ)
  /-- Applying a rewrite step inside one immediate subterm of a symbol application. -/
  | congr (f : S.Symbol) (idx : Fin (S.arity f))
      (args₁ args₂ : Fin (S.arity f) → Term S X)
      (hstep : TermStep R (args₁ idx) (args₂ idx))
      (heq : ∀ j, j ≠ idx → args₁ j = args₂ j) :
      TermStep R (.app f args₁) (.app f args₂)

/-- Multi-step rewrite relation `\rightarrow^*_{\mathcal{R}}` on `Term S X` (`main.tex:328`). -/
abbrev TermSteps {S : Signature.{u}} {X : Type v} (R : TRS S X) :
    Term S X → Term S X → Prop :=
  Relation.ReflTransGen (TermStep R)

/-- Single-step ground rewrite relation on ranked trees `Tree S` via grounding substitutions. -/
inductive GroundStep {S : Signature.{u}} {X : Type v} (R : TRS S X) :
    Tree S → Tree S → Prop
  /-- Applying a rewrite rule under a grounding substitution at the root. -/
  | rule {r : RewriteRule S X} (hr : r ∈ R) (σ : X → Tree S) :
      GroundStep R (r.lhs.subst σ) (r.rhs.subst σ)
  /-- Applying a rewrite step inside one immediate subtree. -/
  | congr (f : S.Symbol) (idx : Fin (S.arity f))
      (args₁ args₂ : Fin (S.arity f) → Tree S)
      (hstep : GroundStep R (args₁ idx) (args₂ idx))
      (heq : ∀ j, j ≠ idx → args₁ j = args₂ j) :
      GroundStep R (.app f args₁) (.app f args₂)

/-- Multi-step ground rewrite relation on ranked trees `Tree S`. -/
abbrev GroundSteps {S : Signature.{u}} {X : Type v} (R : TRS S X) :
    Tree S → Tree S → Prop :=
  Relation.ReflTransGen (GroundStep R)

section RewritingLemmas

variable {S : Signature.{u}} {X : Type v} {R R' : TRS S X}

theorem TermStep.subst {s t : Term S X} (h : TermStep R s t) (τ : X → Term S X) :
    TermStep R (s.subst τ) (t.subst τ) := by
  induction h with
  | rule hr σ =>
    rw [Term.subst_comp, Term.subst_comp]
    exact .rule hr (fun x ↦ (σ x).subst τ)
  | congr f idx args₁ args₂ _ heq ih =>
    exact .congr f idx _ _ ih fun j hj ↦ congrArg (Term.subst τ) (heq j hj)

theorem TermSteps.subst {s t : Term S X} (h : TermSteps R s t) (τ : X → Term S X) :
    TermSteps R (s.subst τ) (t.subst τ) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (hstep.subst τ)

theorem TermStep.groundSubst {s t : Term S X} (h : TermStep R s t) (τ : X → Tree S) :
    GroundStep R (s.subst τ) (t.subst τ) := by
  induction h with
  | rule hr σ =>
    rw [Term.subst_comp, Term.subst_comp]
    exact .rule hr (fun x ↦ (σ x).subst τ)
  | congr f idx args₁ args₂ _ heq ih =>
    exact .congr f idx _ _ ih fun j hj ↦ congrArg (Term.subst τ) (heq j hj)

theorem TermSteps.groundSubst {s t : Term S X} (h : TermSteps R s t) (τ : X → Tree S) :
    GroundSteps R (s.subst τ) (t.subst τ) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (hstep.groundSubst τ)

theorem GroundStep.toTermStep {s t : Tree S} (h : GroundStep R s t) :
    TermStep R (Term.ofTree s) (Term.ofTree t) := by
  induction h with
  | @rule r hr σ =>
    have h₁ : Term.ofTree (X := X) (r.lhs.subst σ) =
        r.lhs.subst (fun x ↦ Term.ofTree (X := X) (σ x)) := by
      rw [Term.ofTree, Term.subst_comp]; rfl
    have h₂ : Term.ofTree (X := X) (r.rhs.subst σ) =
        r.rhs.subst (fun x ↦ Term.ofTree (X := X) (σ x)) := by
      rw [Term.ofTree, Term.subst_comp]; rfl
    rw [h₁, h₂]
    exact .rule hr (fun x ↦ Term.ofTree (X := X) (σ x))
  | congr f idx args₁ args₂ _ heq ih =>
    exact .congr f idx _ _ ih fun j hj ↦ congrArg Term.ofTree (heq j hj)

theorem GroundSteps.toTermSteps {s t : Tree S} (h : GroundSteps R s t) :
    TermSteps R (Term.ofTree s) (Term.ofTree t) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail hstep.toTermStep

/-- Over any signature with at least one constant (`main.tex:244`), multi-step rewriting in
`Term S X` between ground trees coincides with multi-step ground rewriting in `Tree S`. -/
theorem groundSteps_iff_termSteps (hc : S.HasConstant) {s t : Tree S} :
    GroundSteps R s t ↔ TermSteps R (Term.ofTree s) (Term.ofTree t) := by
  refine ⟨GroundSteps.toTermSteps, fun h ↦ ?_⟩
  obtain ⟨t₀⟩ := Term.nonempty_tree_of_hasConstant hc
  have h' := h.groundSubst (fun _ ↦ t₀)
  rwa [Term.subst_ofTree_tree, Term.subst_ofTree_tree] at h'

theorem GroundStep.plug {s t : Tree S} (c : Context S) (h : GroundStep R s t) :
    GroundStep R (c.plug s) (c.plug t) := by
  induction c with
  | hole => exact h
  | node f idx sibs inner ih =>
    refine .congr f idx _ _ ?_ fun j hj ↦ ?_
    · simpa using ih
    · simp [hj]

theorem GroundSteps.plug {s t : Tree S} (c : Context S) (h : GroundSteps R s t) :
    GroundSteps R (c.plug s) (c.plug t) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (hstep.plug c)

theorem GroundSteps.congr {f : S.Symbol} {args₁ args₂ : Fin (S.arity f) → Tree S}
    (h : ∀ i, GroundSteps R (args₁ i) (args₂ i)) :
    GroundSteps R (.app f args₁) (.app f args₂) := by
  classical
  have haux : ∀ (k : ℕ) (hk : k ≤ S.arity f),
      GroundSteps R (.app f args₁)
        (.app f fun i ↦ if i.val < k then args₂ i else args₁ i) := by
    intro k
    induction k with
    | zero =>
      intro _
      have : (fun i : Fin (S.arity f) ↦ if i.val < 0 then args₂ i else args₁ i) = args₁ := by
        funext i; simp
      rw [this]
    | succ k ih =>
      intro hk
      have ih' := ih (Nat.le_of_succ_le hk)
      let idx : Fin (S.arity f) := ⟨k, hk⟩
      let c : Context S := .node f idx
        (fun j _ ↦ if j.val < k then args₂ j else args₁ j) .hole
      have hstep : GroundSteps R (c.plug (args₁ idx)) (c.plug (args₂ idx)) :=
        (h idx).plug c
      have hleft : c.plug (args₁ idx) =
          .app f fun i ↦ if i.val < k then args₂ i else args₁ i := by
        simp only [c, Context.plug_node, Context.plug_hole]
        congr 1; funext j; split_ifs with h1 h2
        · subst h1; exact absurd h2 (by simp [idx])
        · subst h1; rfl
        · rfl
        · rfl
      have hright : c.plug (args₂ idx) =
          .app f fun i ↦ if i.val < k + 1 then args₂ i else args₁ i := by
        simp only [c, Context.plug_node, Context.plug_hole]
        congr 1; funext j; split_ifs with h1 h2 h3
        · subst h1; rfl
        · subst h1; exact absurd (Nat.lt_succ_self k) h2
        · rfl
        · have hjne : j.val ≠ k := fun hv ↦ h1 (Fin.ext hv)
          omega
        · have hjne : j.val ≠ k := fun hv ↦ h1 (Fin.ext hv)
          omega
        · rfl
      rw [hleft, hright] at hstep
      exact ih'.trans hstep
  have hfinal := haux (S.arity f) le_rfl
  have heq : (fun i : Fin (S.arity f) ↦ if i.val < S.arity f then args₂ i else args₁ i) =
      args₂ := by
    funext i; simp [i.isLt]
  rwa [heq] at hfinal

theorem groundStep_iff_exists_context {s t : Tree S} :
    GroundStep R s t ↔
      ∃ (c : Context S) (r : RewriteRule S X) (_ : r ∈ R) (σ : X → Tree S),
        s = c.plug (r.lhs.subst σ) ∧ t = c.plug (r.rhs.subst σ) := by
  constructor
  · intro h
    induction h with
    | rule hr σ => exact ⟨.hole, _, hr, σ, rfl, rfl⟩
    | congr f idx args₁ args₂ _ heq ih =>
      rcases ih with ⟨c, r, hr, σ, hs, ht⟩
      refine ⟨.node f idx (fun j _ ↦ args₁ j) c, r, hr, σ, ?_, ?_⟩
      · simp only [Context.plug_node]
        congr 1; funext j; split_ifs with hj
        · subst hj; exact hs
        · rfl
      · simp only [Context.plug_node]
        congr 1; funext j; split_ifs with hj
        · subst hj; exact ht
        · exact (heq j hj).symm
  · rintro ⟨c, r, hr, σ, rfl, rfl⟩
    exact (GroundStep.rule hr σ).plug c

theorem GroundStep.mono (hsub : R ⊆ R') {s t : Tree S} (h : GroundStep R s t) :
    GroundStep R' s t := by
  induction h with
  | rule hr σ => exact .rule (hsub hr) σ
  | congr f idx args₁ args₂ _ heq ih => exact .congr f idx args₁ args₂ ih heq

theorem GroundSteps.mono (hsub : R ⊆ R') {s t : Tree S} (h : GroundSteps R s t) :
    GroundSteps R' s t := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (hstep.mono hsub)

/-! ### Normal forms and convergence (Section 2.6, reusing `Cslib.Foundations.Relation`) -/

/-- A term `t` is in normal form with respect to `R` (`main.tex:332`). -/
abbrev IsNormalForm (R : TRS S X) (t : Term S X) : Prop :=
  Relation.Normal (TermStep R) t

/-- A TRS `R` is terminating (`main.tex:339-340`). -/
abbrev IsTerminating (R : TRS S X) : Prop :=
  Relation.Terminating (TermStep R)

/-- A TRS `R` is confluent (`main.tex:341-342`). -/
abbrev IsConfluent (R : TRS S X) : Prop :=
  Relation.Confluent (TermStep R)

/-- A TRS `R` is convergent if it is terminating and confluent (`main.tex:343`). -/
abbrev IsConvergent (R : TRS S X) : Prop :=
  Relation.Convergent (TermStep R)

/-- Every term has a unique normal form in a convergent TRS (`main.tex:344-347`), directly via
`Cslib`'s `Relation.Convergent.unique_normal`. -/
theorem convergent_exists_unique_normalForm (hR : IsConvergent R) (t : Term S X) :
    ∃! n : Term S X, TermSteps R t n ∧ IsNormalForm R n :=
  hR.unique_normal t

/-- The unique normal form `\mathbf{NF}_{\mathcal{R}}(t)` of `t` in a convergent TRS `R`
(`main.tex:333-334`). -/
noncomputable def normalForm (hR : IsConvergent R) (t : Term S X) : Term S X :=
  Classical.choose (convergent_exists_unique_normalForm hR t).exists

theorem normalForm_spec (hR : IsConvergent R) (t : Term S X) :
    TermSteps R t (normalForm hR t) ∧ IsNormalForm R (normalForm hR t) :=
  Classical.choose_spec (convergent_exists_unique_normalForm hR t).exists

theorem normalForm_unique (hR : IsConvergent R) {t n : Term S X}
    (hsteps : TermSteps R t n) (hnf : IsNormalForm R n) :
    n = normalForm hR t :=
  (convergent_exists_unique_normalForm hR t).unique ⟨hsteps, hnf⟩ (normalForm_spec hR t)

end RewritingLemmas

/-! ### Consistency of a TRS with a tree language (Section 3, `def:consistent`) -/

/-- A TRS `R` is (fully) consistent with tree language `L` iff for all trees `s, t`,
`s →*_R t` implies `s ∈ L ↔ t ∈ L` (`def:consistent`, `main.tex:368-369`). -/
def Consistent {S : Signature.{u}} {X : Type v} (R : TRS S X) (L : Set (Tree S)) : Prop :=
  ∀ s t : Tree S, GroundSteps R s t → (s ∈ L ↔ t ∈ L)

theorem consistent_iff {S : Signature.{u}} {X : Type v} (R : TRS S X) (L : Set (Tree S)) :
    Consistent R L ↔ ∀ s t : Tree S, GroundSteps R s t → (s ∈ L ↔ t ∈ L) := Iff.rfl

/-- A TRS `R` is positively consistent with `L` iff for all trees `s, t`,
`s →*_R t` implies `s ∈ L → t ∈ L` (`def:consistent`, `main.tex:370`). -/
def PosConsistent {S : Signature.{u}} {X : Type v} (R : TRS S X) (L : Set (Tree S)) : Prop :=
  ∀ s t : Tree S, GroundSteps R s t → (s ∈ L → t ∈ L)

theorem posConsistent_iff {S : Signature.{u}} {X : Type v} (R : TRS S X) (L : Set (Tree S)) :
    PosConsistent R L ↔ ∀ s t : Tree S, GroundSteps R s t → (s ∈ L → t ∈ L) := Iff.rfl

/-- A TRS `R` is negatively consistent with `L` iff for all trees `s, t`,
`s →*_R t` implies `s ∉ L → t ∉ L` (`def:consistent`, `main.tex:371-372`). -/
def NegConsistent {S : Signature.{u}} {X : Type v} (R : TRS S X) (L : Set (Tree S)) : Prop :=
  ∀ s t : Tree S, GroundSteps R s t → (s ∉ L → t ∉ L)

theorem negConsistent_iff {S : Signature.{u}} {X : Type v} (R : TRS S X) (L : Set (Tree S)) :
    NegConsistent R L ↔ ∀ s t : Tree S, GroundSteps R s t → (s ∉ L → t ∉ L) := Iff.rfl

section ConsistencyBasics

variable {S : Signature.{u}} {X : Type v} {R R' : TRS S X} {L : Set (Tree S)}

/-- Full consistency holds iff both positive and negative consistency hold (`main.tex:376`). -/
theorem consistent_iff_pos_and_neg :
    Consistent R L ↔ PosConsistent R L ∧ NegConsistent R L := by
  constructor
  · intro h
    exact ⟨fun s t hst hs ↦ (h s t hst).1 hs, fun s t hst hs ht ↦ hs ((h s t hst).2 ht)⟩
  · rintro ⟨hpos, hneg⟩ s t hst
    refine ⟨hpos s t hst, fun ht ↦ ?_⟩
    by_contra hs
    exact hneg s t hst hs ht

/-- Positive consistency with `L` is dual to negative consistency with `Lᶜ` (`main.tex:596-597`). -/
theorem posConsistent_iff_negConsistent_compl :
    PosConsistent R L ↔ NegConsistent R Lᶜ := by
  simp [PosConsistent, NegConsistent]

/-- Negative consistency with `L` is dual to positive consistency with `Lᶜ`. -/
theorem negConsistent_iff_posConsistent_compl :
    NegConsistent R L ↔ PosConsistent R Lᶜ := by
  simp [PosConsistent, NegConsistent]

theorem consistent_iff_step :
    Consistent R L ↔ ∀ s t : Tree S, GroundStep R s t → (s ∈ L ↔ t ∈ L) := by
  refine ⟨fun h s t hst ↦ h s t (Relation.ReflTransGen.single hst), fun h s t hst ↦ ?_⟩
  induction hst with
  | refl => rfl
  | tail _ hstep ih => exact ih.trans (h _ _ hstep)

theorem posConsistent_iff_step :
    PosConsistent R L ↔ ∀ s t : Tree S, GroundStep R s t → (s ∈ L → t ∈ L) := by
  refine ⟨fun h s t hst ↦ h s t (Relation.ReflTransGen.single hst), fun h s t hst ↦ ?_⟩
  induction hst with
  | refl => exact id
  | tail _ hstep ih => exact fun hs ↦ h _ _ hstep (ih hs)

theorem negConsistent_iff_step :
    NegConsistent R L ↔ ∀ s t : Tree S, GroundStep R s t → (s ∉ L → t ∉ L) := by
  refine ⟨fun h s t hst ↦ h s t (Relation.ReflTransGen.single hst), fun h s t hst ↦ ?_⟩
  induction hst with
  | refl => exact id
  | tail _ hstep ih => exact fun hs ↦ h _ _ hstep (ih hs)

theorem Consistent.mono (hsub : R' ⊆ R) (h : Consistent R L) : Consistent R' L :=
  fun s t hst ↦ h s t (hst.mono hsub)

theorem PosConsistent.mono (hsub : R' ⊆ R) (h : PosConsistent R L) : PosConsistent R' L :=
  fun s t hst ↦ h s t (hst.mono hsub)

theorem NegConsistent.mono (hsub : R' ⊆ R) (h : NegConsistent R L) : NegConsistent R' L :=
  fun s t hst ↦ h s t (hst.mono hsub)

/-! ### Active learning with advice & membership caching (Section 3, Section 3.3) -/

/-- Specification of an instance of the active tree-automata learning with advice problem
(`main.tex:381-391`). -/
structure AdviceLearningInstance (S : Signature.{u}) (X : Type v) where
  /-- The unknown regular target tree language `U`. -/
  target : Set (Tree S)
  /-- Regularity of the target language. -/
  target_regular : IsRegularTreeLang target
  /-- Fully consistent advice TRS `R_=`. -/
  adviceEq : TRS S X
  /-- Positively consistent advice TRS `R_+`. -/
  advicePos : TRS S X
  /-- Negatively consistent advice TRS `R_-`. -/
  adviceNeg : TRS S X
  /-- Soundness of `R_=`. -/
  adviceEq_consistent : Consistent adviceEq target
  /-- Soundness of `R_+`. -/
  advicePos_consistent : PosConsistent advicePos target
  /-- Soundness of `R_-`. -/
  adviceNeg_consistent : NegConsistent adviceNeg target

/-- Soundness of inferring a counterexample from a violation of full, positive, or negative
consistency (`main.tex:393-404`): if `s →*_R t` violates consistency with candidate language `C`,
while `R` is consistent with target `U`, then at least one of `s` or `t` witnesses `C ≠ U`. -/
theorem inconsistency_yields_counterexample {U C : Set (Tree S)} {s t : Tree S}
    (hU : Consistent R U) (hst : GroundSteps R s t) (hviol : ¬ (s ∈ C ↔ t ∈ C)) :
    ¬ (s ∈ C ↔ s ∈ U) ∨ ¬ (t ∈ C ↔ t ∈ U) := by
  have hUt := hU s t hst
  tauto

/-- Positive-consistency counterpart of `inconsistency_yields_counterexample` (`main.tex:400-403`).
-/
theorem posInconsistency_yields_counterexample {U C : Set (Tree S)} {s t : Tree S}
    (hU : PosConsistent R U) (hst : GroundSteps R s t) (hs : s ∈ C) (ht : t ∉ C) :
    ¬ (s ∈ C ↔ s ∈ U) ∨ ¬ (t ∈ C ↔ t ∈ U) := by
  have hUt := hU s t hst
  tauto

/-- Negative-consistency counterpart of `inconsistency_yields_counterexample`. -/
theorem negInconsistency_yields_counterexample {U C : Set (Tree S)} {s t : Tree S}
    (hU : NegConsistent R U) (hst : GroundSteps R s t) (hs : s ∉ C) (ht : t ∈ C) :
    ¬ (s ∈ C ↔ s ∈ U) ∨ ¬ (t ∈ C ↔ t ∈ U) := by
  have hUt := hU s t hst
  tauto

/-- Soundness of membership query caching modulo a convergent subset `R_mem ⊆ R`
(`main.tex:739-746`): if `R` is consistent with `L`, `R_mem ⊆ R` is convergent, and two trees
`s, t` share the same normal form under `R_mem`, then `s ∈ L ↔ t ∈ L`. -/
theorem membership_cache_sound_of_convergent (hc : S.HasConstant) {Rmem : TRS S X}
    (hsub : Rmem ⊆ R) (hconv : IsConvergent Rmem) (hcons : Consistent R L)
    {s t : Tree S}
    (hnf : normalForm hconv (Term.ofTree s) = normalForm hconv (Term.ofTree t)) :
    s ∈ L ↔ t ∈ L := by
  obtain ⟨t₀⟩ := Term.nonempty_tree_of_hasConstant hc
  have h1 := (normalForm_spec hconv (Term.ofTree s)).1.groundSubst (fun _ ↦ t₀)
  have h2 := (normalForm_spec hconv (Term.ofTree t)).1.groundSubst (fun _ ↦ t₀)
  rw [Term.subst_ofTree_tree] at h1 h2
  have hconsMem := hcons.mono hsub
  have h1' := hconsMem _ _ h1
  have h2' := hconsMem _ _ h2
  rw [hnf] at h1'
  exact h1'.trans h2'.symm

end ConsistencyBasics

end Papers.arxiv_2605_07710
