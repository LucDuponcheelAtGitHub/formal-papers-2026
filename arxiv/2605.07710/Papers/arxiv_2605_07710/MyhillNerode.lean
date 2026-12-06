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
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith

/-!
# Myhill–Nerode Theorem and Minimal DFTAs for Tree Languages

Formalization of Section 2.4 (`main.tex:286-298`) of *Learning Tree Automata with Term Rewriting*
(`arXiv:2605.07710`).

## Main definitions

* `Papers.arxiv_2605_07710.treeCongruence`: the Myhill–Nerode congruence `\sim_{\mathcal{L}}`
  on ranked trees (`main.tex:287-289`).
* `Papers.arxiv_2605_07710.myhillNerodeDFTA`: canonical quotient DFTA over
  `Quotient (treeCongruence L)`.
* `Papers.arxiv_2605_07710.DFTAEquiv`: isomorphism of bottom-up DFTAs.
* `Papers.arxiv_2605_07710.DFTA.IsMinimal`: minimal DFTA recognizing a tree language `L`.

## Main results

* `myhill_nerode_tree`: Lemma (`main.tex:291-293`) — a tree language `L` is regular iff
  `\sim_{\mathcal{L}}` has finitely many equivalence classes.
* `exists_minimal_dfta`, `DFTA.IsMinimal.allReachable`, `DFTA.IsMinimal.distinguishable`,
  `DFTA.IsMinimal.equivMyhillNerode`, `DFTA.IsMinimal.unique_iso`: existence, reachability,
  context-distinguishability, and uniqueness up to isomorphism of minimal DFTAs
  (`main.tex:295-297`).
-/

public section

namespace Papers.arxiv_2605_07710

universe u v w

/-! ### Myhill–Nerode congruence for tree languages -/

/-- The Myhill–Nerode equivalence relation `t₁ ~_L t₂` on ranked trees (`main.tex:287-289`):
`t₁` and `t₂` are equivalent iff every context `c` satisfies `c(t₁) ∈ L ↔ c(t₂) ∈ L`. -/
def treeCongruence {S : Signature.{u}} (L : Set (Tree S)) : Setoid (Tree S) where
  r t₁ t₂ := ∀ c : Context S, c.plug t₁ ∈ L ↔ c.plug t₂ ∈ L
  iseqv :=
    ⟨fun _ _ ↦ Iff.rfl,
     fun h c ↦ (h c).symm,
     fun h₁ h₂ c ↦ (h₁ c).trans (h₂ c)⟩

theorem treeCongruence_iff {S : Signature.{u}} (L : Set (Tree S)) (t₁ t₂ : Tree S) :
    (treeCongruence L).r t₁ t₂ ↔ ∀ c : Context S, c.plug t₁ ∈ L ↔ c.plug t₂ ∈ L :=
  Iff.rfl

/-- `~_L` is a congruence with respect to every symbol `f ∈ S`. -/
theorem treeCongruence_app {S : Signature.{u}} (L : Set (Tree S)) (f : S.Symbol)
    {args₁ args₂ : Fin (S.arity f) → Tree S}
    (h : ∀ i, (treeCongruence L).r (args₁ i) (args₂ i)) :
    (treeCongruence L).r (.app f args₁) (.app f args₂) := by
  classical
  have haux : ∀ (k : ℕ) (hk : k ≤ S.arity f),
      (treeCongruence L).r (.app f args₁)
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
      refine (treeCongruence L).trans (ih (Nat.le_of_succ_le hk)) ?_
      intro c
      let idx : Fin (S.arity f) := ⟨k, hk⟩
      let c₁ : Context S := .node f idx
        (fun j _ ↦ if j.val < k then args₂ j else args₁ j) .hole
      have hstep := h idx (c.comp c₁)
      rw [Context.plug_comp, Context.plug_comp] at hstep
      have hleft : c₁.plug (args₁ idx) =
          .app f fun i ↦ if i.val < k then args₂ i else args₁ i := by
        simp only [c₁, Context.plug_node, Context.plug_hole]
        congr 1; funext j; split_ifs with h1 h2
        · subst h1; exact absurd h2 (by simp [idx])
        · subst h1; rfl
        · rfl
        · rfl
      have hright : c₁.plug (args₂ idx) =
          .app f fun i ↦ if i.val < k + 1 then args₂ i else args₁ i := by
        simp only [c₁, Context.plug_node, Context.plug_hole]
        congr 1; funext j; split_ifs with h1 h2 h3
        · subst h1; rfl
        · subst h1; exact absurd (Nat.lt_succ_self k) h2
        · rfl
        · have hjne : j.val ≠ k := fun hv ↦ h1 (Fin.ext hv)
          omega
        · have hjne : j.val ≠ k := fun hv ↦ h1 (Fin.ext hv)
          omega
        · rfl
      rwa [hleft, hright] at hstep
  have hfinal := haux (S.arity f) le_rfl
  have heq : (fun i : Fin (S.arity f) ↦ if i.val < S.arity f then args₂ i else args₁ i) =
      args₂ := by
    funext i; simp [i.isLt]
  rwa [heq] at hfinal

/-- Canonical Myhill–Nerode quotient DFTA for a tree language `L` (`main.tex:295-297`). -/
noncomputable def myhillNerodeDFTA {S : Signature.{u}} (L : Set (Tree S)) :
    DFTA S (Quotient (treeCongruence L)) where
  accept :=
    { q | Quotient.lift (fun t ↦ t ∈ L)
        (fun _ _ h ↦ propext ((treeCongruence_iff L _ _).1 h .hole)) q }
  delta f u := Quotient.mk (treeCongruence L) (.app f fun i ↦ Quotient.out (u i))

theorem evalTree_myhillNerodeDFTA {S : Signature.{u}} (L : Set (Tree S)) (t : Tree S) :
    (myhillNerodeDFTA L).evalTree t = Quotient.mk (treeCongruence L) t := by
  induction t with
  | var e => exact e.elim
  | app f args ih =>
    rw [DFTA.evalTree_app]
    change Quotient.mk (treeCongruence L)
        (.app f fun i ↦ Quotient.out ((myhillNerodeDFTA L).evalTree (args i))) = _
    apply Quotient.sound
    apply treeCongruence_app
    intro i
    rw [ih i]
    exact Quotient.exact (Quotient.out_eq (Quotient.mk (treeCongruence L) (args i)))

theorem lang_myhillNerodeDFTA {S : Signature.{u}} (L : Set (Tree S)) :
    (myhillNerodeDFTA L).lang = L := by
  ext t
  rw [DFTA.mem_lang_iff, evalTree_myhillNerodeDFTA]
  rfl

theorem evalTree_eq_imp_treeCongruence {S : Signature.{u}} {Q : Type v}
    (A : DFTA S Q) {t₁ t₂ : Tree S} (h : A.evalTree t₁ = A.evalTree t₂) :
    (treeCongruence A.lang).r t₁ t₂ := by
  intro c
  simp only [DFTA.mem_lang_iff, DFTA.evalTree_plug, h]

/-- Surjection from the reachable states of any DFTA recognizing `L` onto the Myhill–Nerode
quotient of `L`. -/
theorem natCard_quotient_le_of_dfta {S : Signature.{u}} {Q : Type v} [Finite Q]
    (A : DFTA S Q) {L : Set (Tree S)} (hL : A.lang = L) :
    Finite (Quotient (treeCongruence L)) ∧
      Nat.card (Quotient (treeCongruence L)) ≤ Nat.card Q := by
  classical
  subst hL
  let R := { q : Q // A.Reachable q }
  let f : R → Quotient (treeCongruence A.lang) := fun q ↦
    Quotient.mk (treeCongruence A.lang) (Classical.choose ((A.reachable_iff q.1).1 q.2))
  have hf_eval : ∀ t : Tree S,
      f ⟨A.evalTree t, A.reachable_evalTree t⟩ = Quotient.mk (treeCongruence A.lang) t := by
    intro t
    apply Quotient.sound
    apply evalTree_eq_imp_treeCongruence A
    exact Classical.choose_spec ((A.reachable_iff (A.evalTree t)).1 (A.reachable_evalTree t))
  have hf_surj : Function.Surjective f := by
    intro x
    induction x using Quotient.ind with
    | _ t => exact ⟨⟨A.evalTree t, A.reachable_evalTree t⟩, hf_eval t⟩
  have : Finite (Quotient (treeCongruence A.lang)) := Finite.of_surjective f hf_surj
  refine ⟨this, ?_⟩
  exact (Nat.card_le_card_of_surjective f hf_surj).trans
    (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective)

/-- **Myhill–Nerode theorem for tree languages** (`main.tex:291-293`): a tree language `L` over
`S` is regular if and only if `\sim_L` has finitely many equivalence classes. -/
theorem myhill_nerode_tree {S : Signature.{u}} (L : Set (Tree S)) :
    IsRegularTreeLang L ↔ Finite (Quotient (treeCongruence L)) := by
  constructor
  · intro hreg
    rcases (isRegularTreeLang_iff L).1 hreg with ⟨Q, _, A, hL⟩
    exact (natCard_quotient_le_of_dfta A hL).1
  · intro _
    have hreg := isRegularTreeLang_of_dfta (myhillNerodeDFTA L)
    rwa [lang_myhillNerodeDFTA] at hreg

/-! ### Minimal DFTAs: existence, reachability, distinguishability, and uniqueness -/

/-- An isomorphism of bottom-up DFTAs over the same signature `S` (`main.tex:296`). -/
structure DFTAEquiv {S : Signature.{u}} {Q : Type v} {Q' : Type w}
    (A : DFTA S Q) (B : DFTA S Q') where
  /-- Bijection between state sets. -/
  toEquiv : Q ≃ Q'
  /-- Preservation of accepting states. -/
  map_accept : ∀ q : Q, toEquiv q ∈ B.accept ↔ q ∈ A.accept
  /-- Compatibility with transitions. -/
  map_delta : ∀ (f : S.Symbol) (u : Fin (S.arity f) → Q),
    toEquiv (A.delta f u) = B.delta f fun i ↦ toEquiv (u i)

namespace DFTAEquiv

variable {S : Signature.{u}} {Q : Type v} {Q' : Type w} {Q'' : Type*}

/-- Identity DFTA isomorphism. -/
def refl (A : DFTA S Q) : DFTAEquiv A A where
  toEquiv := Equiv.refl Q
  map_accept _ := Iff.rfl
  map_delta _ _ := rfl

/-- Inverse DFTA isomorphism. -/
def symm {A : DFTA S Q} {B : DFTA S Q'} (e : DFTAEquiv A B) : DFTAEquiv B A where
  toEquiv := e.toEquiv.symm
  map_accept q := by
    have := e.map_accept (e.toEquiv.symm q)
    simpa using this.symm
  map_delta f u := by
    apply e.toEquiv.injective
    rw [e.toEquiv.apply_symm_apply, e.map_delta]
    congr 1; funext i; exact (e.toEquiv.apply_symm_apply (u i)).symm

/-- Composition of DFTA isomorphisms. -/
def trans {A : DFTA S Q} {B : DFTA S Q'} {C : DFTA S Q''}
    (e₁ : DFTAEquiv A B) (e₂ : DFTAEquiv B C) : DFTAEquiv A C where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_accept q := (e₂.map_accept (e₁.toEquiv q)).trans (e₁.map_accept q)
  map_delta f u := by
    simp only [Equiv.trans_apply, e₁.map_delta, e₂.map_delta]

theorem map_evalTree {A : DFTA S Q} {B : DFTA S Q'} (e : DFTAEquiv A B) (t : Tree S) :
    e.toEquiv (A.evalTree t) = B.evalTree t := by
  induction t with
  | var x => exact x.elim
  | app f args ih =>
    simp only [DFTA.evalTree_app, e.map_delta]
    congr 1; funext i; exact ih i

end DFTAEquiv

namespace DFTA

variable {S : Signature.{u}} {Q : Type v} {Q' : Type w}

/-- Two states of `A` are context-equivalent iff no context separates them. -/
def StateEquiv (A : DFTA S Q) (q₁ q₂ : Q) : Prop :=
  ∀ c : Context S, A.evalContext c q₁ ∈ A.accept ↔ A.evalContext c q₂ ∈ A.accept

theorem stateEquiv_iff (A : DFTA S Q) (q₁ q₂ : Q) :
    A.StateEquiv q₁ q₂ ↔
      ∀ c : Context S, A.evalContext c q₁ ∈ A.accept ↔ A.evalContext c q₂ ∈ A.accept :=
  Iff.rfl

/-- A DFTA is context-distinguishable (reduced) if distinct states are separated by some context.
-/
def Distinguishable (A : DFTA S Q) : Prop :=
  ∀ q₁ q₂ : Q, A.StateEquiv q₁ q₂ → q₁ = q₂

theorem distinguishable_iff (A : DFTA S Q) :
    A.Distinguishable ↔ ∀ q₁ q₂ : Q, A.StateEquiv q₁ q₂ → q₁ = q₂ :=
  Iff.rfl

/-- A DFTA `A` with finite state space `Q` is minimal for `L` if it recognizes `L` and achieves the
minimum number of states among all finite DFTAs recognizing `L` (`main.tex:295-297`). -/
def IsMinimal (A : DFTA S Q) (L : Set (Tree S)) : Prop :=
  Finite Q ∧ A.lang = L ∧
    ∀ {Q' : Type u} [Finite Q'] (B : DFTA S Q'), B.lang = L → Nat.card Q ≤ Nat.card Q'

theorem isMinimal_iff (A : DFTA S Q) (L : Set (Tree S)) :
    A.IsMinimal L ↔
      Finite Q ∧ A.lang = L ∧
        ∀ {Q' : Type u} [Finite Q'] (B : DFTA S Q'), B.lang = L → Nat.card Q ≤ Nat.card Q' :=
  Iff.rfl

/-- Minimality implies the state count is at most that of any finite DFTA in any universe. -/
theorem IsMinimal.card_le {A : DFTA S Q} {L : Set (Tree S)} (hmin : A.IsMinimal L)
    {Q' : Type w} [Finite Q'] (B : DFTA S Q') (hB : B.lang = L) :
    Nat.card Q ≤ Nat.card Q' := by
  classical
  let _ : Fintype Q' := Fintype.ofFinite Q'
  let e : Q' ≃ ULift.{u} (Fin (Fintype.card Q')) :=
    (Fintype.equivFin Q').trans Equiv.ulift.symm
  have h1 := hmin.2.2 (B.mapEquiv e) (by rw [B.lang_mapEquiv, hB])
  have h2 : Nat.card (ULift.{u} (Fin (Fintype.card Q'))) = Nat.card Q' := by
    rw [Nat.card_congr e.symm]
  rwa [h2] at h1

/-- The canonical Myhill–Nerode quotient DFTA is minimal for any regular tree language `L`. -/
theorem myhillNerodeDFTA_isMinimal {L : Set (Tree S)} (hL : IsRegularTreeLang L) :
    (myhillNerodeDFTA L).IsMinimal L := by
  have : Finite (Quotient (treeCongruence L)) := (myhill_nerode_tree L).1 hL
  refine ⟨this, lang_myhillNerodeDFTA L, fun B hB ↦ ?_⟩
  exact (natCard_quotient_le_of_dfta B hB).2

/-- Every regular tree language is recognized by a minimal DFTA (`main.tex:295`). -/
theorem exists_minimal_dfta {L : Set (Tree S)} (hL : IsRegularTreeLang L) :
    ∃ (Q : Type u) (A : DFTA S Q), A.IsMinimal L :=
  ⟨Quotient (treeCongruence L), myhillNerodeDFTA L, myhillNerodeDFTA_isMinimal hL⟩

/-- Restricting a DFTA `A` to its reachable states yields a DFTA recognizing the same language. -/
noncomputable def restrictReachable (A : DFTA S Q) : DFTA S { q : Q // A.Reachable q } where
  accept := { q | q.1 ∈ A.accept }
  delta f u :=
    ⟨A.delta f fun i ↦ (u i).1,
     (A.reachable_iff _).2
       ⟨.app f fun i ↦ Classical.choose ((A.reachable_iff (u i).1).1 (u i).2), by
          simp only [DFTA.evalTree_app]
          congr 1; funext i
          exact Classical.choose_spec ((A.reachable_iff (u i).1).1 (u i).2)⟩⟩

theorem evalTree_restrictReachable (A : DFTA S Q) (t : Tree S) :
    (A.restrictReachable.evalTree t).1 = A.evalTree t := by
  induction t with
  | var e => exact e.elim
  | app f args ih =>
    rw [DFTA.evalTree_app, DFTA.evalTree_app]
    change A.delta f (fun i ↦ (A.restrictReachable.evalTree (args i)).1) = _
    congr 1; funext i; exact ih i

theorem lang_restrictReachable (A : DFTA S Q) : A.restrictReachable.lang = A.lang := by
  ext t
  rw [DFTA.mem_lang_iff, DFTA.mem_lang_iff]
  change (A.restrictReachable.evalTree t).1 ∈ A.accept ↔ A.evalTree t ∈ A.accept
  rw [evalTree_restrictReachable]

/-- Every state in a minimal DFTA is reachable (`main.tex:297`). -/
theorem IsMinimal.allReachable {A : DFTA S Q} {L : Set (Tree S)} (hmin : A.IsMinimal L) :
    A.AllReachable := by
  classical
  have : Finite Q := hmin.1
  let _ : Fintype Q := Fintype.ofFinite Q
  have hle : Nat.card Q ≤ Nat.card { q : Q // A.Reachable q } :=
    hmin.card_le A.restrictReachable (by rw [lang_restrictReachable, hmin.2.1])
  have hge : Nat.card { q : Q // A.Reachable q } ≤ Nat.card Q :=
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  have heq : Fintype.card { q : Q // A.Reachable q } = Fintype.card Q := by
    simpa [Nat.card_eq_fintype_card] using le_antisymm hge hle
  have hbij : Function.Bijective (Subtype.val : { q : Q // A.Reachable q } → Q) :=
    (Fintype.bijective_iff_injective_and_card _).2 ⟨Subtype.val_injective, heq⟩
  rw [A.allReachable_iff]
  intro q
  obtain ⟨⟨q', hq'⟩, hval⟩ := hbij.2 q
  dsimp only at hval
  subst hval
  exact hq'

/-- Every minimal DFTA recognizing `L` is canonically isomorphic to `myhillNerodeDFTA L`
(`main.tex:295-297`). -/
noncomputable def IsMinimal.equivMyhillNerode {A : DFTA S Q} {L : Set (Tree S)}
    (hmin : A.IsMinimal L) : DFTAEquiv A (myhillNerodeDFTA L) := by
  classical
  have : Finite Q := hmin.1
  have hreach : ∀ q : Q, ∃ t : Tree S, A.evalTree t = q :=
    fun q ↦ (A.reachable_iff q).1 ((A.allReachable_iff).1 hmin.allReachable q)
  have hreg : IsRegularTreeLang L := by
    rw [← hmin.2.1]; exact isRegularTreeLang_of_dfta A
  have : Finite (Quotient (treeCongruence L)) := (myhill_nerode_tree L).1 hreg
  let φ : Q → Quotient (treeCongruence L) := fun q ↦
    Quotient.mk (treeCongruence L) (Classical.choose (hreach q))
  have hφ_eval : ∀ t : Tree S, φ (A.evalTree t) = Quotient.mk (treeCongruence L) t := by
    intro t
    apply Quotient.sound
    rw [← hmin.2.1]
    apply evalTree_eq_imp_treeCongruence A
    exact Classical.choose_spec (hreach (A.evalTree t))
  have hφ_surj : Function.Surjective φ := by
    intro x
    induction x using Quotient.ind with
    | _ t => exact ⟨A.evalTree t, hφ_eval t⟩
  have hle₁ : Nat.card Q ≤ Nat.card (Quotient (treeCongruence L)) :=
    hmin.card_le (myhillNerodeDFTA L) (lang_myhillNerodeDFTA L)
  have hle₂ : Nat.card (Quotient (treeCongruence L)) ≤ Nat.card Q :=
    Nat.card_le_card_of_surjective φ hφ_surj
  have hcard : Nat.card Q = Nat.card (Quotient (treeCongruence L)) := le_antisymm hle₁ hle₂
  have hφ_bij : Function.Bijective φ := by
    let _ : Fintype Q := Fintype.ofFinite Q
    let _ : Fintype (Quotient (treeCongruence L)) := Fintype.ofFinite _
    rw [Fintype.bijective_iff_surjective_and_card]
    exact ⟨hφ_surj, by simpa [Nat.card_eq_fintype_card] using hcard⟩
  refine
    { toEquiv := Equiv.ofBijective φ hφ_bij
      map_accept := fun q ↦ ?_
      map_delta := fun f u ↦ ?_ }
  · obtain ⟨t, rfl⟩ := hreach q
    simp only [Equiv.ofBijective_apply, hφ_eval, myhillNerodeDFTA, Set.mem_ofPred_eq]
    rw [← hmin.2.1]
    exact A.mem_lang_iff t
  · let ts : Fin (S.arity f) → Tree S := fun i ↦ Classical.choose (hreach (u i))
    have hts : ∀ i, A.evalTree (ts i) = u i := fun i ↦ Classical.choose_spec (hreach (u i))
    have hterm : A.delta f u = A.evalTree (.app f ts) := by
      simp only [DFTA.evalTree_app]
      congr 1; funext i; exact (hts i).symm
    simp only [Equiv.ofBijective_apply]
    rw [hterm, hφ_eval]
    simp only [myhillNerodeDFTA]
    apply Quotient.sound
    apply treeCongruence_app
    intro i
    rw [← hts i, hφ_eval]
    exact (treeCongruence L).symm
      (Quotient.exact (Quotient.out_eq (Quotient.mk (treeCongruence L) (ts i))))

/-- Distinct states in a minimal DFTA are distinguishable by some context (`main.tex:475`, `519`).
-/
theorem IsMinimal.distinguishable {A : DFTA S Q} {L : Set (Tree S)} (hmin : A.IsMinimal L) :
    A.Distinguishable := by
  intro q₁ q₂ hse
  let e := hmin.equivMyhillNerode
  apply e.toEquiv.injective
  obtain ⟨t₁, rfl⟩ := (A.reachable_iff q₁).1 ((A.allReachable_iff).1 hmin.allReachable q₁)
  obtain ⟨t₂, rfl⟩ := (A.reachable_iff q₂).1 ((A.allReachable_iff).1 hmin.allReachable q₂)
  rw [e.map_evalTree, e.map_evalTree, evalTree_myhillNerodeDFTA, evalTree_myhillNerodeDFTA]
  apply Quotient.sound
  intro c
  rw [← hmin.2.1]
  simpa only [DFTA.mem_lang_iff, DFTA.evalTree_plug] using hse c

/-- Any two minimal DFTAs recognizing `L` are isomorphic via a unique isomorphism
(`main.tex:295-296`). -/
theorem IsMinimal.unique_iso {A : DFTA S Q} {B : DFTA S Q'} {L : Set (Tree S)}
    (hA : A.IsMinimal L) (hB : B.IsMinimal L) :
    Nonempty (DFTAEquiv A B) ∧ ∀ e₁ e₂ : DFTAEquiv A B, e₁.toEquiv = e₂.toEquiv := by
  refine ⟨⟨hA.equivMyhillNerode.trans hB.equivMyhillNerode.symm⟩, fun e₁ e₂ ↦ ?_⟩
  ext q
  obtain ⟨t, rfl⟩ := (A.reachable_iff q).1 ((A.allReachable_iff).1 hA.allReachable q)
  rw [e₁.map_evalTree, e₂.map_evalTree]

/-- A finite DFTA recognizing `L` is minimal if and only if all of its states are reachable and
distinct states are context-distinguishable. -/
theorem isMinimal_iff_allReachable_distinguishable [Finite Q] (A : DFTA S Q) :
    A.IsMinimal A.lang ↔ A.AllReachable ∧ A.Distinguishable := by
  refine ⟨fun h ↦ ⟨h.allReachable, h.distinguishable⟩, fun ⟨hreach, hdist⟩ ↦ ?_⟩
  have hreach' : ∀ q : Q, ∃ t : Tree S, A.evalTree t = q :=
    fun q ↦ (A.reachable_iff q).1 ((A.allReachable_iff).1 hreach q)
  refine ⟨inferInstance, rfl, fun {Q'} _ B hB ↦ ?_⟩
  have hquot := natCard_quotient_le_of_dfta B hB
  have : Finite (Quotient (treeCongruence A.lang)) := hquot.1
  let φ : Q → Quotient (treeCongruence A.lang) := fun q ↦
    Quotient.mk (treeCongruence A.lang) (Classical.choose (hreach' q))
  have hφ_inj : Function.Injective φ := by
    intro q₁ q₂ hq
    apply hdist
    have hrel := Quotient.exact hq
    intro c
    have h1 := Classical.choose_spec (hreach' q₁)
    have h2 := Classical.choose_spec (hreach' q₂)
    have hc := hrel c
    simpa only [DFTA.mem_lang_iff, DFTA.evalTree_plug, h1, h2] using hc
  exact (Nat.card_le_card_of_injective φ hφ_inj).trans hquot.2

end DFTA

end Papers.arxiv_2605_07710
