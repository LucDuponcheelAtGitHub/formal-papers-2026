module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ádám Kurucz, Péter Bereczky, Dániel
   Horpácsi, "Dependently Typed Model Composition for Matching Logic", arXiv:2609.34892v1,
   https://arxiv.org/abs/2609.34892, DOI: https://doi.org/10.4204/EPTCS.452.13 (EPTCS 452, 2026,
   pp. 191-216). Original paper copyright (c) 2026 Á. Kurucz, P. Bereczky & D. Horpácsi, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Image
public import Mathlib.Data.Set.Lattice.Bounded
public import Mathlib.Data.Set.Lattice.Indexed
public import Mathlib.Order.FixedPoints
public import Papers.arxiv_2609_34892.Syntax

/-!
# Dependently Typed Matching Logic Models and Semantics

This module formalizes many-sorted matching $\mu$-logic models, pointwise set-extended polyadic
symbol application, free-variable valuations with sort-polymorphic classical updates, pre-fixpoint
least fixpoint operators on subsets, locally nameless pattern interpretation, and satisfaction of
patterns and theories under standard Lean axioms.

Pattern semantics is defined structurally via bound optional environments (`evalAux` /
`evalListAux`) assigning `∅` to dangling de Bruijn indices, and is proved equal to the locally
nameless binder-opening equations under existential (`eval_exists_eq_of_notMem_fvEV`,
`eval_exists_eq_freshEV`) and least-fixpoint (`eval_mu_eq_of_notMem_fvSV`, `eval_mu_eq_freshSV`)
quantifiers without requiring decidable equality on sorts or variable names.

## Main declarations

* `Papers.arxiv_2609_34892.Model`, `Model.carrierNonempty`, `HList.memSet`, `Model.appExt`,
  `mem_appExt_iff`, `appExt_singleton`: many-sorted matching logic models with inhabited sort
  carriers and pointwise subset extension of polyadic symbol interpretations.
* `Papers.arxiv_2609_34892.Valuation`, `Valuation.updateEV`, `Valuation.updateSV`: element and
  set variable valuations together with classical single-variable updates requiring no decidable
  equality instances on sorts or variables.
* `Papers.arxiv_2609_34892.lfpSet`, `lfpSet_eq_lfp`, `lfpSet_fixed_of_monotone`,
  `Equiv.image_lfpSet`: least fixpoint operator defined as the intersection of all pre-fixpoints,
  its agreement with Knaster–Tarski `OrderHom.lfp` on monotone operators, and transport along
  carrier equivalences.
* `Papers.arxiv_2609_34892.evalAux`, `evalListAux`, `eval`, `evalList`,
  `eval_exists_eq_of_notMem_fvEV`, `eval_exists_eq_freshEV`, `eval_mu_eq_of_notMem_fvSV`,
  `eval_mu_eq_freshSV`, `eval_congr_on_fv`: total locally nameless pattern semantics, equivalence
  with fresh free-variable opening under binders, and dependence only on free variables.
* `Papers.arxiv_2609_34892.Theory`, `SatisfiesPattern`, `SatisfiesTheory`: sorted closed-pattern
  theories and validity of patterns and theories in a model, instantiated on the concrete
  arithmetic model `lnExampleModel`.

## Source correspondence

* Definition 4 (`main.tex:490–496`) — Many-sorted matching logic models (`Model`,
  `Model.carrierNonempty`).
* Eq. (`\textsc{AppExt}`, `main.tex:500`) — Extended polyadic symbol application on subsets
  (`HList.memSet`, `Model.appExt`, `mem_appExt_iff`, `appExt_singleton`).
* Definition 5 (`main.tex:506–508`) — Element and set variable valuations and updates (`Valuation`,
  `Valuation.updateEV`, `Valuation.updateSV`).
* Definition 6 (`main.tex:512–527`) — Pattern interpretation and least-fixpoint semantics (`lfpSet`,
  `evalAux`, `evalListAux`, `eval`, `evalList`, `eval_exists_eq_of_notMem_fvEV`,
  `eval_exists_eq_freshEV`, `eval_mu_eq_of_notMem_fvSV`, `eval_mu_eq_freshSV`, `eval_congr_on_fv`).
* Definition 7 (`main.tex:531–533`) — Pattern and theory satisfaction (`Theory`, `SatisfiesPattern`,
  `SatisfiesTheory`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_34892

universe u v w

/-! ### Models and extended polyadic symbol application -/

/-- A many-sorted matching logic model over signature `sig`, assigning an inhabited carrier type to
each sort and a set-valued polyadic interpretation to each symbol. -/
structure Model (sig : Signature.{u}) : Type (u + 1) where
  /-- Sort-indexed carrier family of the model. -/
  carrier : sig.Sorts → Type u
  /-- Witness that the carrier of every sort is non-empty. -/
  inh : ∀ s : sig.Sorts, carrier s
  /-- Polyadic symbol interpretation mapping argument tuples to subsets of the return carrier. -/
  app : ∀ σ : sig.Symb, HList carrier (sig.params σ) → Set (carrier (sig.ret σ))

/-- Every sort carrier in a matching logic model is non-empty, witnessed by `M.inh`. -/
theorem Model.carrierNonempty {sig : Signature.{u}} (M : Model sig) (s : sig.Sorts) :
    Nonempty (M.carrier s) :=
  ⟨M.inh s⟩

/-- Pointwise set-membership predicate holding when each entry of a heterogeneous element tuple
`as : HList F xs` belongs to the corresponding subset entry of `As : HList (Set ∘ F) xs`. -/
@[expose] def HList.memSet {A : Type u} {F : A → Type v} :
    {xs : List A} → HList F xs → HList (fun a ↦ Set (F a)) xs → Prop
  | [], .hnil, .hnil => True
  | _ :: _, .hcons a as, .hcons S Ss => a ∈ S ∧ HList.memSet as Ss

section HListMemSetAPI
variable {A : Type u} {B : Type v} {F : A → Type v} {G : A → Type w}

@[simp] theorem HList.memSet_hnil :
    HList.memSet (.hnil : HList F []) .hnil :=
  trivial

@[simp] theorem HList.memSet_hcons {x : A} {xs : List A} (a : F x) (as : HList F xs)
    (S : Set (F x)) (Ss : HList (fun a ↦ Set (F a)) xs) :
    HList.memSet (.hcons a as) (.hcons S Ss) ↔ a ∈ S ∧ HList.memSet as Ss :=
  Iff.rfl

/-- Pointwise membership in a heterogeneous list of singletons characterizes tuple equality. -/
@[simp] theorem HList.memSet_singleton {xs : List A} (as bs : HList F xs) :
    HList.memSet as (bs.map fun _ b ↦ ({b} : Set _)) ↔ as = bs := by
  induction xs with
  | nil =>
    cases as; cases bs
    simp
  | cons x xs ih =>
    cases as with
    | hcons a as =>
      cases bs with
      | hcons b bs =>
        simp [ih]

/-- Every heterogeneous element tuple belongs pointwise to its corresponding tuple of singletons. -/
theorem HList.memSet_self_singleton {xs : List A} (as : HList F xs) :
    HList.memSet as (as.map fun _ a ↦ ({a} : Set _)) :=
  (HList.memSet_singleton as as).mpr rfl

/-- Pointwise subset relation between two heterogeneous lists of carrier subsets over the same
index list. -/
@[expose] def HList.Subset : {xs : List A} → HList (fun a ↦ Set (F a)) xs →
    HList (fun a ↦ Set (F a)) xs → Prop
  | [], .hnil, .hnil => True
  | _ :: _, .hcons S Ss, .hcons T Ts => S ⊆ T ∧ HList.Subset Ss Ts

@[simp] theorem HList.subset_hnil :
    HList.Subset (.hnil : HList (fun a ↦ Set (F a)) []) .hnil :=
  trivial

@[simp] theorem HList.subset_hcons {x : A} {xs : List A} (S T : Set (F x))
    (Ss Ts : HList (fun a ↦ Set (F a)) xs) :
    HList.Subset (.hcons S Ss) (.hcons T Ts) ↔ S ⊆ T ∧ HList.Subset Ss Ts :=
  Iff.rfl

/-- Monotonicity of `HList.memSet` with respect to pointwise subset inclusion `HList.Subset`. -/
theorem HList.memSet_mono : {xs : List A} → {as : HList F xs} →
    {As Bs : HList (fun a ↦ Set (F a)) xs} →
    HList.memSet as As → HList.Subset As Bs → HList.memSet as Bs
  | [], .hnil, .hnil, .hnil, _, _ => trivial
  | _ :: _, .hcons _ _, .hcons _ _, .hcons _ _, hmem, hsub =>
      ⟨hsub.1 hmem.1, HList.memSet_mono hmem.2 hsub.2⟩

/-- Transport of `HList.memSet` across fiberwise equivalences `e : ∀ a, F a ≃ G a`: a tuple `bs`
belongs pointwise to the fiberwise image of `As` if and only if its fiberwise inverse image belongs
pointwise to `As`. -/
theorem HList.memSet_map_image_equiv (e : ∀ a, F a ≃ G a) :
    {xs : List A} → (bs : HList G xs) → (As : HList (fun a ↦ Set (F a)) xs) →
      (HList.memSet bs (As.map fun a S ↦ e a '' S) ↔
        HList.memSet (bs.map fun a b ↦ (e a).symm b) As)
  | [], .hnil, .hnil => by exact Iff.rfl
  | x :: xs, .hcons b bs, .hcons S Ss => by
    simp only [HList.map_hcons, HList.memSet_hcons, HList.memSet_map_image_equiv e bs Ss]
    refine and_congr_left' ⟨?_, ?_⟩
    · rintro ⟨a, ha, rfl⟩
      simpa using ha
    · intro hb
      exact ⟨(e x).symm b, hb, (e x).apply_symm_apply b⟩

/-- Compatibility of `HList.memSet` with `HList.mapMoveEquiv` over a mapped index list. -/
@[simp] theorem HList.memSet_mapMoveEquiv (H : B → Type w) (f : A → B) :
    (l : List A) → (as : HList H (l.map f)) → (As : HList (fun b ↦ Set (H b)) (l.map f)) →
      (HList.memSet (HList.mapMoveEquiv H f l as)
        (HList.mapMoveEquiv (fun b ↦ Set (H b)) f l As) ↔ HList.memSet as As)
  | [], .hnil, .hnil => by exact Iff.rfl
  | x :: xs, .hcons a as, .hcons S Ss => by
    simp [HList.memSet_mapMoveEquiv H f xs as Ss]

/-- Compatibility of `HList.memSet` with `(HList.mapMoveEquiv _ _ _).symm`. -/
@[simp] theorem HList.memSet_mapMoveEquiv_symm (H : B → Type w) (f : A → B) :
    (l : List A) → (as : HList (H ∘ f) l) → (As : HList (fun a ↦ Set (H (f a))) l) →
      (HList.memSet ((HList.mapMoveEquiv H f l).symm as)
        ((HList.mapMoveEquiv (fun b ↦ Set (H b)) f l).symm As) ↔ HList.memSet as As)
  | [], .hnil, .hnil => by exact Iff.rfl
  | x :: xs, .hcons a as, .hcons S Ss => by
    simp [HList.memSet_mapMoveEquiv_symm H f xs as Ss]

/-- Compatibility of `HList.memSet` with index-list equality transport `HList.castIdx`. -/
@[simp] theorem HList.memSet_castIdx {l₁ l₂ : List A} (h : l₁ = l₂)
    (as : HList F l₁) (As : HList (fun a ↦ Set (F a)) l₁) :
    HList.memSet (HList.castIdx h as) (HList.castIdx h As) ↔ HList.memSet as As := by
  cases h
  rfl

end HListMemSetAPI

/-- Pointwise subset extension $\sigma_M(A_1, \dots, A_n) := \bigcup_{a_i \in A_i}
\sigma_M(a_1, \dots, a_n)$ of polyadic symbol application in model `M`. -/
@[expose] def Model.appExt {sig : Signature.{u}} (M : Model sig) (σ : sig.Symb)
    (As : HList (fun s ↦ Set (M.carrier s)) (sig.params σ)) : Set (M.carrier (sig.ret σ)) :=
  ⋃ (as : HList M.carrier (sig.params σ)) (_ : HList.memSet as As), M.app σ as

/-- Unfolding equation for `Model.appExt`. -/
theorem Model.appExt_def {sig : Signature.{u}} (M : Model sig) (σ : sig.Symb)
    (As : HList (fun s ↦ Set (M.carrier s)) (sig.params σ)) :
    M.appExt σ As =
      ⋃ (as : HList M.carrier (sig.params σ)) (_ : HList.memSet as As), M.app σ as :=
  rfl

/-- An element belongs to the extended symbol application `M.appExt σ As` if and only if it belongs
to `M.app σ as` for some argument tuple `as` chosen pointwise from `As`. -/
@[simp] theorem mem_appExt_iff {sig : Signature.{u}} {M : Model sig} {σ : sig.Symb}
    {As : HList (fun s ↦ Set (M.carrier s)) (sig.params σ)} {y : M.carrier (sig.ret σ)} :
    y ∈ M.appExt σ As ↔ ∃ as, HList.memSet as As ∧ y ∈ M.app σ as := by
  simp [Model.appExt]

/-- Evaluating extended symbol application on a tuple of singleton subsets recovers `M.app σ as`. -/
@[simp] theorem appExt_singleton {sig : Signature.{u}} (M : Model sig) (σ : sig.Symb)
    (as : HList M.carrier (sig.params σ)) :
    M.appExt σ (as.map fun _ a ↦ ({a} : Set _)) = M.app σ as := by
  ext y
  simp [mem_appExt_iff (M := M)]

/-- Extended symbol application `M.appExt σ` is monotone with respect to pointwise subset inclusion
`HList.Subset`. -/
theorem appExt_mono {sig : Signature.{u}} (M : Model sig) (σ : sig.Symb)
    {As Bs : HList (fun s ↦ Set (M.carrier s)) (sig.params σ)} (hsub : HList.Subset As Bs) :
    M.appExt σ As ⊆ M.appExt σ Bs := by
  intro y hy
  rw [mem_appExt_iff] at hy ⊢
  rcases hy with ⟨as, has, hy⟩
  exact ⟨as, HList.memSet_mono has hsub, hy⟩

/-! ### Variable valuations and classical updates -/

/-- A many-sorted variable valuation in model `M`, interpreting free element variables as carrier
elements and free set variables as carrier subsets for every sort. -/
@[ext]
structure Valuation (sig : Signature.{u}) (M : Model sig) : Type u where
  /-- Interpretation of free element variables of each sort `s` in `M.carrier s`. -/
  evarVal : ∀ s : sig.Sorts, sig.EV s → M.carrier s
  /-- Interpretation of free set variables of each sort `s` as subsets of `M.carrier s`. -/
  svarVal : ∀ s : sig.Sorts, sig.SV s → Set (M.carrier s)

/-- Update a valuation `ρ` by mapping the free element variable `x` of sort `s` to `c : M.carrier s`
and leaving all other element variables and all set variables unchanged, defined classically without
decidable equality on sorts or variable names. -/
@[expose] noncomputable def Valuation.updateEV {sig : Signature.{u}} {M : Model sig}
    (ρ : Valuation sig M) {s : sig.Sorts} (x : sig.EV s) (c : M.carrier s) : Valuation sig M where
  evarVal s' y := by
    classical
    exact if h : ∃ hs : s' = s, hs ▸ y = x then h.choose.symm ▸ c else ρ.evarVal s' y
  svarVal := ρ.svarVal

/-- Update a valuation `ρ` by mapping the free set variable `X` of sort `s` to
`A : Set (M.carrier s)` and leaving all element variables and all other set variables unchanged,
defined classically without decidable equality on sorts or variable names. -/
@[expose] noncomputable def Valuation.updateSV {sig : Signature.{u}} {M : Model sig}
    (ρ : Valuation sig M) {s : sig.Sorts} (X : sig.SV s) (A : Set (M.carrier s)) :
    Valuation sig M where
  evarVal := ρ.evarVal
  svarVal s' Y := by
    classical
    exact if h : ∃ hs : s' = s, hs ▸ Y = X then h.choose.symm ▸ A else ρ.svarVal s' Y

section ValuationAPI
variable {sig : Signature.{u}} {M : Model sig}

/-- Evaluating `ρ.updateEV x c` at the updated element variable `(s, x)` returns `c`. -/
@[simp] theorem Valuation.updateEV_evarVal_same (ρ : Valuation sig M) {s : sig.Sorts}
    (x : sig.EV s) (c : M.carrier s) :
    (ρ.updateEV x c).evarVal s x = c := by
  dsimp [Valuation.updateEV]
  split_ifs with h
  · have hc : h.choose = rfl := Subsingleton.elim _ _
    exact Eq.recOn hc rfl
  · exact False.elim (h ⟨rfl, rfl⟩)

/-- Updating an element variable leaves the set-variable valuation unchanged. -/
@[simp] theorem Valuation.updateEV_svarVal (ρ : Valuation sig M) {s : sig.Sorts}
    (x : sig.EV s) (c : M.carrier s) :
    (ρ.updateEV x c).svarVal = ρ.svarVal :=
  rfl

/-- Updating `ρ` at element variable `x` leaves any distinct variable `y` (`x ≠ y`) of the same
sort unchanged. -/
theorem Valuation.updateEV_evarVal_of_ne (ρ : Valuation sig M) {s : sig.Sorts}
    {x y : sig.EV s} (c : M.carrier s) (hne : x ≠ y) :
    (ρ.updateEV x c).evarVal s y = ρ.evarVal s y := by
  dsimp [Valuation.updateEV]
  split_ifs with h
  · rcases h with ⟨hs, hyx⟩
    cases hs
    exact False.elim (hne hyx.symm)
  · rfl

/-- Updating `ρ` at element variable `x` of sort `s` leaves all element variables of any distinct
sort `s' ≠ s` unchanged. -/
theorem Valuation.updateEV_evarVal_of_sort_ne (ρ : Valuation sig M) {s s' : sig.Sorts}
    (x : sig.EV s) (c : M.carrier s) (y : sig.EV s') (hne : s' ≠ s) :
    (ρ.updateEV x c).evarVal s' y = ρ.evarVal s' y := by
  dsimp [Valuation.updateEV]
  split_ifs with h
  · exact False.elim (hne h.1)
  · rfl

/-- Evaluating `ρ.updateSV X A` at the updated set variable `(s, X)` returns `A`. -/
@[simp] theorem Valuation.updateSV_svarVal_same (ρ : Valuation sig M) {s : sig.Sorts}
    (X : sig.SV s) (A : Set (M.carrier s)) :
    (ρ.updateSV X A).svarVal s X = A := by
  dsimp [Valuation.updateSV]
  split_ifs with h
  · have hc : h.choose = rfl := Subsingleton.elim _ _
    exact Eq.recOn hc rfl
  · exact False.elim (h ⟨rfl, rfl⟩)

/-- Updating a set variable leaves the element-variable valuation unchanged. -/
@[simp] theorem Valuation.updateSV_evarVal (ρ : Valuation sig M) {s : sig.Sorts}
    (X : sig.SV s) (A : Set (M.carrier s)) :
    (ρ.updateSV X A).evarVal = ρ.evarVal :=
  rfl

/-- Updating `ρ` at set variable `X` leaves any distinct set variable `Y` (`X ≠ Y`) of the same
sort unchanged. -/
theorem Valuation.updateSV_svarVal_of_ne (ρ : Valuation sig M) {s : sig.Sorts}
    {X Y : sig.SV s} (A : Set (M.carrier s)) (hne : X ≠ Y) :
    (ρ.updateSV X A).svarVal s Y = ρ.svarVal s Y := by
  dsimp [Valuation.updateSV]
  split_ifs with h
  · rcases h with ⟨hs, hYX⟩
    cases hs
    exact False.elim (hne hYX.symm)
  · rfl

/-- Updating `ρ` at set variable `X` of sort `s` leaves all set variables of any distinct sort
`s' ≠ s` unchanged. -/
theorem Valuation.updateSV_svarVal_of_sort_ne (ρ : Valuation sig M) {s s' : sig.Sorts}
    (X : sig.SV s) (A : Set (M.carrier s)) (Y : sig.SV s') (hne : s' ≠ s) :
    (ρ.updateSV X A).svarVal s' Y = ρ.svarVal s' Y := by
  dsimp [Valuation.updateSV]
  split_ifs with h
  · exact False.elim (hne h.1)
  · rfl

/-- Element-variable and set-variable updates on a valuation commute unconditionally. -/
theorem Valuation.updateEV_updateSV_comm (ρ : Valuation sig M) {s₁ s₂ : sig.Sorts}
    (x : sig.EV s₁) (c : M.carrier s₁) (X : sig.SV s₂) (A : Set (M.carrier s₂)) :
    (ρ.updateEV x c).updateSV X A = (ρ.updateSV X A).updateEV x c := by
  ext <;> rfl

export Valuation (updateEV_evarVal_same updateEV_svarVal updateEV_evarVal_of_ne
  updateEV_evarVal_of_sort_ne updateSV_svarVal_same updateSV_evarVal
  updateSV_svarVal_of_ne updateSV_svarVal_of_sort_ne)

end ValuationAPI

/-! ### Least fixpoint as intersection of pre-fixpoints -/

/-- Least fixpoint operator on subsets of `α`, defined for an arbitrary operator
`F : Set α → Set α` as the intersection $\bigcap \{ A \subseteq \alpha \mid F(A) \subseteq A \}$ of
all pre-fixpoints of `F`. -/
@[expose] def lfpSet {α : Type u} (F : Set α → Set α) : Set α :=
  ⋂₀ { A : Set α | F A ⊆ A }

/-- Unfolding equation for `lfpSet`. -/
theorem lfpSet_def {α : Type u} (F : Set α → Set α) :
    lfpSet F = ⋂₀ { A : Set α | F A ⊆ A } :=
  rfl

/-- An element belongs to `lfpSet F` if and only if it belongs to every pre-fixpoint `A` satisfying
`F A ⊆ A`. -/
@[simp] theorem mem_lfpSet_iff {α : Type u} {F : Set α → Set α} {x : α} :
    x ∈ lfpSet F ↔ ∀ A : Set α, F A ⊆ A → x ∈ A :=
  Set.mem_sInter

/-- Every pre-fixpoint `A` (`F A ⊆ A`) contains `lfpSet F`. -/
theorem lfpSet_subset_of_prefixpoint {α : Type u} {F : Set α → Set α} {A : Set α}
    (hA : F A ⊆ A) : lfpSet F ⊆ A :=
  Set.sInter_subset_of_mem hA

/-- Any subset contained in every pre-fixpoint of `F` is contained in `lfpSet F`. -/
theorem subset_lfpSet_of_forall_prefixpoint {α : Type u} {F : Set α → Set α} {B : Set α}
    (hB : ∀ A : Set α, F A ⊆ A → B ⊆ A) : B ⊆ lfpSet F :=
  Set.subset_sInter hB

/-- Pointwise smaller set operators have smaller pre-fixpoint intersections. -/
theorem lfpSet_mono {α : Type u} {F₁ F₂ : Set α → Set α} (h : ∀ A, F₁ A ⊆ F₂ A) :
    lfpSet F₁ ⊆ lfpSet F₂ :=
  Set.subset_sInter fun A hA ↦ lfpSet_subset_of_prefixpoint ((h A).trans hA)

/-- When `F` is monotone, `lfpSet F` coincides with the Knaster–Tarski least fixpoint
`OrderHom.lfp` on the complete lattice `Set α`. -/
theorem lfpSet_eq_lfp {α : Type u} {F : Set α → Set α} (hF : Monotone F) :
    lfpSet F = (⟨F, hF⟩ : Set α →o Set α).lfp := by
  let f : Set α →o Set α := ⟨F, hF⟩
  exact Set.Subset.antisymm (lfpSet_subset_of_prefixpoint f.map_lfp.le)
    (Set.subset_sInter fun _ hA ↦ f.lfp_le hA)

/-- When `F` is monotone, `lfpSet F` is an exact fixpoint of `F`. -/
theorem lfpSet_fixed_of_monotone {α : Type u} {F : Set α → Set α} (hF : Monotone F) :
    F (lfpSet F) = lfpSet F := by
  rw [lfpSet_eq_lfp hF]
  exact (⟨F, hF⟩ : Set α →o Set α).map_lfp

/-- Transport of pre-fixpoint intersections across an arbitrary equivalence `e : α ≃ β` intertwining
`F₁ : Set α → Set α` and `F₂ : Set β → Set β` (without requiring monotonicity of `F₁` or `F₂`). -/
theorem Equiv.image_lfpSet {α : Type u} {β : Type v} (e : α ≃ β)
    (F₁ : Set α → Set α) (F₂ : Set β → Set β)
    (hF : ∀ A : Set β, F₂ A = e '' F₁ (e.symm '' A)) :
    lfpSet F₂ = e '' lfpSet F₁ := by
  ext y
  simp only [mem_lfpSet_iff, Set.mem_image]
  constructor
  · intro hy
    refine ⟨e.symm y, fun A hA ↦ ?_, e.apply_symm_apply y⟩
    have hB : F₂ (e '' A) ⊆ e '' A := by
      rw [hF (e '' A), e.symm_image_image A]
      exact Set.image_mono hA
    rcases hy (e '' A) hB with ⟨x, hx, hxy⟩
    simpa [← hxy] using hx
  · rintro ⟨x, hx, rfl⟩ B hB
    have hA : F₁ (e.symm '' B) ⊆ e.symm '' B := by
      intro z hz
      have hez : e z ∈ F₂ B := by
        rw [hF B]
        exact ⟨z, hz, rfl⟩
      exact ⟨e z, hB hez, e.symm_apply_apply z⟩
    rcases hx (e.symm '' B) hA with ⟨w, hw, hwx⟩
    simpa [← hwx] using hw

/-! ### Locally nameless pattern interpretation -/

/-- Prepend a newly bound interpretation `v : F s'` at index `0` (`In.inEq`) to a bound-variable
environment over `l`. -/
@[expose] def consBEnv {A : Type u} {F : A → Type v} {s' : A} {l : List A}
    (v : F s') (env : ∀ r, In r l → F r) : ∀ r, In r (s' :: l) → F r
  | _, .inEq => v
  | r, .inCons i => env r i

@[simp] theorem consBEnv_inEq {A : Type u} {F : A → Type v} {s' : A} {l : List A}
    (v : F s') (env : ∀ r, In r l → F r) :
    consBEnv v env s' .inEq = v :=
  rfl

@[simp] theorem consBEnv_inCons {A : Type u} {F : A → Type v} {s' r : A} {l : List A}
    (v : F s') (env : ∀ t, In t l → F t) (i : In r l) :
    consBEnv v env r (.inCons i) = env r i :=
  rfl

mutual

/-- Structural evaluation of a pattern in model `M` under free-variable valuation `ρ` and optional
bound element-variable and set-variable environments `benvE` and `benvS` (mapping `none` to `∅`). -/
@[expose] def evalAux {sig : Signature.{u}} (M : Model sig) (ρ : Valuation sig M) :
    {ex mu : List sig.Sorts} → {s : sig.Sorts} →
      (∀ r, In r ex → Option (M.carrier r)) →
      (∀ r, In r mu → Option (Set (M.carrier r))) →
      Pattern sig ex mu s → Set (M.carrier s)
  | _, _, s, _, _, .fevar x => {ρ.evarVal s x}
  | _, _, s, _, _, .fsvar X => ρ.svarVal s X
  | _, _, s, benvE, _, .bevar i => (benvE s i).elim ∅ singleton
  | _, _, s, _, benvS, .bsvar i => (benvS s i).elim ∅ id
  | _, _, _, benvE, benvS, .app σ args =>
      M.appExt σ (evalListAux M ρ benvE benvS args)
  | _, _, _, benvE, benvS, .not φ =>
      (evalAux M ρ benvE benvS φ)ᶜ
  | _, _, _, benvE, benvS, .and φ₁ φ₂ =>
      evalAux M ρ benvE benvS φ₁ ∩ evalAux M ρ benvE benvS φ₂
  | _, _, _, benvE, benvS, .exists_ s' φ =>
      ⋃ c : M.carrier s', evalAux M ρ (consBEnv (some c) benvE) benvS φ
  | _, _, s, benvE, benvS, .mu φ =>
      lfpSet (fun A : Set (M.carrier s) ↦ evalAux M ρ benvE (consBEnv (some A) benvS) φ)

/-- Structural evaluation of an argument pattern list producing a heterogeneous list of carrier
subsets. -/
@[expose] def evalListAux {sig : Signature.{u}} (M : Model sig) (ρ : Valuation sig M) :
    {ex mu xs : List sig.Sorts} →
      (∀ r, In r ex → Option (M.carrier r)) →
      (∀ r, In r mu → Option (Set (M.carrier r))) →
      PatternList sig ex mu xs → HList (fun s ↦ Set (M.carrier s)) xs
  | _, _, _, _, _, .nil => .hnil
  | _, _, _, benvE, benvS, .cons φ φs =>
      .hcons (evalAux M ρ benvE benvS φ) (evalListAux M ρ benvE benvS φs)

end

/-- Semantic interpretation $\bar{\rho}(\varphi)$ of a pattern `φ` in model `M` under valuation `ρ`,
evaluating any dangling bound de Bruijn indices to the empty set `∅`. -/
@[expose] def eval {sig : Signature.{u}} {ex mu : List sig.Sorts} {s : sig.Sorts}
    (M : Model sig) (ρ : Valuation sig M) (φ : Pattern sig ex mu s) : Set (M.carrier s) :=
  evalAux M ρ (fun _ _ ↦ none) (fun _ _ ↦ none) φ

/-- Semantic interpretation of an argument pattern list in model `M` under valuation `ρ`. -/
@[expose] def evalList {sig : Signature.{u}} {ex mu xs : List sig.Sorts}
    (M : Model sig) (ρ : Valuation sig M) (args : PatternList sig ex mu xs) :
    HList (fun s ↦ Set (M.carrier s)) xs :=
  evalListAux M ρ (fun _ _ ↦ none) (fun _ _ ↦ none) args

section EvalAPI
variable {sig : Signature.{u}} {ex mu ss : List sig.Sorts} {s s' : sig.Sorts}
  (M : Model sig) (ρ : Valuation sig M)
  (benvE : ∀ r, In r ex → Option (M.carrier r))
  (benvS : ∀ r, In r mu → Option (Set (M.carrier r)))

/-- Unfolding equation for `eval` in terms of `evalAux`. -/
theorem eval_def (φ : Pattern sig ex mu s) :
    eval M ρ φ = evalAux M ρ (fun _ _ ↦ none) (fun _ _ ↦ none) φ := by rfl

/-- Unfolding equation for `evalList` in terms of `evalListAux`. -/
theorem evalList_def (args : PatternList sig ex mu ss) :
    evalList M ρ args = evalListAux M ρ (fun _ _ ↦ none) (fun _ _ ↦ none) args := by rfl

@[simp] theorem evalAux_fevar (x : sig.EV s) :
    evalAux M ρ benvE benvS (.fevar x) = {ρ.evarVal s x} := by rfl
@[simp] theorem evalAux_fsvar (X : sig.SV s) :
    evalAux M ρ benvE benvS (.fsvar X) = ρ.svarVal s X := by rfl
@[simp] theorem evalAux_bevar (i : In s ex) :
    evalAux M ρ benvE benvS (.bevar i) = (benvE s i).elim ∅ singleton := by rfl
@[simp] theorem evalAux_bsvar (i : In s mu) :
    evalAux M ρ benvE benvS (.bsvar i) = (benvS s i).elim ∅ id := by rfl
@[simp] theorem evalAux_app (σ : sig.Symb) (args : PatternList sig ex mu (sig.params σ)) :
    evalAux M ρ benvE benvS (.app σ args) = M.appExt σ (evalListAux M ρ benvE benvS args) := by rfl
@[simp] theorem evalAux_not (φ : Pattern sig ex mu s) :
    evalAux M ρ benvE benvS φ.not = (evalAux M ρ benvE benvS φ)ᶜ := by rfl
@[simp] theorem evalAux_and (φ₁ φ₂ : Pattern sig ex mu s) :
    evalAux M ρ benvE benvS (φ₁.and φ₂) =
      evalAux M ρ benvE benvS φ₁ ∩ evalAux M ρ benvE benvS φ₂ := by rfl
@[simp] theorem evalAux_exists (φ : Pattern sig (s' :: ex) mu s) :
    evalAux M ρ benvE benvS (.exists_ s' φ) =
      ⋃ c : M.carrier s', evalAux M ρ (consBEnv (some c) benvE) benvS φ := by rfl
@[simp] theorem evalAux_mu (φ : Pattern sig ex (s :: mu) s) :
    evalAux M ρ benvE benvS φ.mu =
      lfpSet (fun A ↦ evalAux M ρ benvE (consBEnv (some A) benvS) φ) := by rfl
@[simp] theorem evalListAux_nil :
    evalListAux M ρ benvE benvS (.nil : PatternList sig ex mu []) = .hnil := by rfl
@[simp] theorem evalListAux_cons (φ : Pattern sig ex mu s) (φs : PatternList sig ex mu ss) :
    evalListAux M ρ benvE benvS (.cons φ φs) =
      .hcons (evalAux M ρ benvE benvS φ) (evalListAux M ρ benvE benvS φs) := by rfl

/-- Evaluating `PatternList.ofHList args` under `evalListAux` maps `evalAux` across `args`. -/
@[simp] theorem evalListAux_ofHList {xs : List sig.Sorts}
    (args : HList (Pattern sig ex mu) xs) :
    evalListAux M ρ benvE benvS (PatternList.ofHList args) =
      args.map (fun _ ↦ evalAux M ρ benvE benvS) := by
  induction args with
  | hnil => rfl
  | hcons _ _ ih => simp [ih]

@[simp] theorem eval_fevar (x : sig.EV s) :
    eval M ρ (.fevar (ex := ex) (mu := mu) x) = {ρ.evarVal s x} := by rfl
@[simp] theorem eval_fsvar (X : sig.SV s) :
    eval M ρ (.fsvar (ex := ex) (mu := mu) X) = ρ.svarVal s X := by rfl
@[simp] theorem eval_bevar (i : In s ex) :
    eval M ρ (.bevar (mu := mu) i) = ∅ := by rfl
@[simp] theorem eval_bsvar (i : In s mu) :
    eval M ρ (.bsvar (ex := ex) i) = ∅ := by rfl
@[simp] theorem eval_not (φ : Pattern sig ex mu s) :
    eval M ρ φ.not = (eval M ρ φ)ᶜ := by rfl

/-- Negation interprets as set difference from `Set.univ` ($M_s \setminus \bar{\rho}(\varphi)$). -/
theorem eval_not_eq_diff (φ : Pattern sig ex mu s) :
    eval M ρ φ.not = Set.univ \ eval M ρ φ := by
  simp [Set.compl_eq_univ_sdiff]

@[simp] theorem eval_and (φ₁ φ₂ : Pattern sig ex mu s) :
    eval M ρ (φ₁.and φ₂) = eval M ρ φ₁ ∩ eval M ρ φ₂ := by rfl
@[simp] theorem eval_or (φ₁ φ₂ : Pattern sig ex mu s) :
    eval M ρ (φ₁.or φ₂) = eval M ρ φ₁ ∪ eval M ρ φ₂ := by
  rw [Pattern.or_def]; simp
@[simp] theorem eval_imp (φ₁ φ₂ : Pattern sig ex mu s) :
    eval M ρ (φ₁.imp φ₂) = (eval M ρ φ₁)ᶜ ∪ eval M ρ φ₂ := by
  rw [Pattern.imp_def, eval_or, eval_not]
@[simp] theorem evalList_nil :
    evalList M ρ (.nil : PatternList sig ex mu []) = .hnil := by rfl
@[simp] theorem evalList_cons (φ : Pattern sig ex mu s) (φs : PatternList sig ex mu ss) :
    evalList M ρ (.cons φ φs) = .hcons (eval M ρ φ) (evalList M ρ φs) := by rfl
@[simp] theorem eval_app (σ : sig.Symb) (args : PatternList sig ex mu (sig.params σ)) :
    eval M ρ (.app σ args) = M.appExt σ (evalList M ρ args) := by rfl

/-- Evaluating `PatternList.ofHList args` under `evalList` maps `eval M ρ` fiberwise across
`args`. -/
@[simp] theorem evalList_ofHList {xs : List sig.Sorts} (args : HList (Pattern sig ex mu) xs) :
    evalList M ρ (PatternList.ofHList args) = args.map (fun _ ↦ eval M ρ) :=
  evalListAux_ofHList M ρ (fun _ _ ↦ none) (fun _ _ ↦ none) args

/-- Evaluating `Pattern.mkApp σ args` applies `M.appExt σ` to the fiberwise evaluation of `args`. -/
theorem eval_mkApp (σ : sig.Symb) (args : HList (Pattern sig ex mu) (sig.params σ)) :
    eval M ρ (Pattern.mkApp σ args) = M.appExt σ (args.map fun _ ↦ eval M ρ) := by
  simp

end EvalAPI

/-! ### Locally nameless binder-opening equivalence and free-variable congruence -/

private def insertBEnvAt {A : Type u} {F : A → Type v} (pre : List A) {s' : A} {post : List A}
    (v : F s') (env : ∀ r, In r (pre ++ post) → F r) :
    ∀ r, In r (pre ++ s' :: post) → F r :=
  fun r i ↦ match splitInMid pre i with
    | .inl h => h ▸ v
    | .inr j => env r j

private theorem insertBEnvAt_nil {A : Type u} {F : A → Type v} {s' : A} {post : List A}
    (v : F s') (env : ∀ r, In r post → F r) :
    insertBEnvAt [] v env = consBEnv v env := by
  funext r i
  cases i <;> rfl

private theorem consBEnv_insertBEnvAt {A : Type u} {F : A → Type v} (pre : List A)
    {t s' : A} {post : List A} (w : F t) (v : F s')
    (env : ∀ r, In r (pre ++ post) → F r) :
    consBEnv w (insertBEnvAt pre v env) = insertBEnvAt (t :: pre) v (consBEnv w env) := by
  funext r i
  cases i with
  | inEq => rfl
  | inCons i' =>
    dsimp [consBEnv, insertBEnvAt]
    conv in splitInMid (t :: pre) _ => whnf
    cases splitInMid pre i' <;> rfl

mutual

private theorem evalAux_insertBEVarAt {sig : Signature.{u}} (M : Model sig) (ρ : Valuation sig M)
    {s' : sig.Sorts} {x : sig.EV s'} (c : M.carrier s') :
    (exPre : List sig.Sorts) → {exPost mu : List sig.Sorts} → {s : sig.Sorts} →
      (benvE : ∀ r, In r (exPre ++ exPost) → Option (M.carrier r)) →
      (benvS : ∀ r, In r mu → Option (Set (M.carrier r))) →
      (φ : Pattern sig (exPre ++ s' :: exPost) mu s) →
      x ∉ φ.fvEV s' →
      evalAux M ρ (insertBEnvAt exPre (some c) benvE) benvS φ =
        evalAux M (ρ.updateEV x c) benvE benvS (Pattern.substBEVarAt exPre (.fevar x) φ)
  | exPre, _, _, s, _, _, .fevar y, hx => by
    simp only [Pattern.substBEVarAt_fevar, evalAux_fevar]
    congr 1
    dsimp [Valuation.updateEV]
    split_ifs with h
    · rcases h with ⟨hs, hyx⟩
      cases hs
      exact False.elim (hx ⟨rfl, hyx.symm⟩)
    · rfl
  | _, _, _, _, _, _, .fsvar _, _ => by rfl
  | exPre, _, _, _, _, _, .bevar i, _ => by
    dsimp [evalAux, insertBEnvAt]
    conv in Pattern.substBEVarAt _ _ _ => whnf
    cases splitInMid exPre i with
    | inl h =>
      subst h
      simp
    | inr j => rfl
  | _, _, _, _, _, _, .bsvar _, _ => by rfl
  | exPre, _, _, _, benvE, benvS, .app σ args, hx => by
    simp only [Pattern.substBEVarAt_app, evalAux_app]
    congr 1
    exact evalListAux_insertBEVarAt M ρ c exPre benvE benvS args hx
  | exPre, _, _, _, benvE, benvS, .not φ, hx => by
    simp only [Pattern.substBEVarAt_not, evalAux_not]
    exact congrArg compl (evalAux_insertBEVarAt M ρ c exPre benvE benvS φ hx)
  | exPre, _, _, _, benvE, benvS, .and φ₁ φ₂, hx => by
    simp only [Pattern.fvEV_and, Set.mem_union, not_or] at hx
    simp only [Pattern.substBEVarAt_and, evalAux_and]
    exact congrArg₂ (· ∩ ·) (evalAux_insertBEVarAt M ρ c exPre benvE benvS φ₁ hx.1)
      (evalAux_insertBEVarAt M ρ c exPre benvE benvS φ₂ hx.2)
  | exPre, _, _, _, benvE, benvS, .exists_ t φ, hx => by
    simp only [Pattern.fvEV_exists] at hx
    simp only [Pattern.substBEVarAt_exists, Pattern.weakenBEVar_fevar, evalAux_exists]
    refine Set.iUnion_congr fun d ↦ ?_
    rw [consBEnv_insertBEnvAt]
    exact evalAux_insertBEVarAt M ρ c (t :: exPre) (consBEnv (some d) benvE) benvS φ hx
  | exPre, _, _, s, benvE, benvS, .mu φ, hx => by
    simp only [Pattern.fvEV_mu] at hx
    simp only [Pattern.substBEVarAt_mu, Pattern.weakenBSVar_fevar, evalAux_mu]
    congr 1
    funext A
    exact evalAux_insertBEVarAt M ρ c exPre benvE (consBEnv (some A) benvS) φ hx

private theorem evalListAux_insertBEVarAt {sig : Signature.{u}} (M : Model sig)
    (ρ : Valuation sig M) {s' : sig.Sorts} {x : sig.EV s'} (c : M.carrier s') :
    (exPre : List sig.Sorts) → {exPost mu xs : List sig.Sorts} →
      (benvE : ∀ r, In r (exPre ++ exPost) → Option (M.carrier r)) →
      (benvS : ∀ r, In r mu → Option (Set (M.carrier r))) →
      (args : PatternList sig (exPre ++ s' :: exPost) mu xs) →
      x ∉ args.fvEV s' →
      evalListAux M ρ (insertBEnvAt exPre (some c) benvE) benvS args =
        evalListAux M (ρ.updateEV x c) benvE benvS (PatternList.substBEVarAt exPre (.fevar x) args)
  | _, _, _, _, _, _, .nil, _ => by rfl
  | exPre, _, _, _, benvE, benvS, .cons φ φs, hx => by
    simp only [PatternList.fvEV_cons, Set.mem_union, not_or] at hx
    exact congrArg₂ (HList.hcons (F := fun s ↦ Set (M.carrier s)))
      (evalAux_insertBEVarAt M ρ c exPre benvE benvS φ hx.1)
      (evalListAux_insertBEVarAt M ρ c exPre benvE benvS φs hx.2)

end

mutual

private theorem evalAux_insertBSVarAt {sig : Signature.{u}} (M : Model sig) (ρ : Valuation sig M)
    {s' : sig.Sorts} {X : sig.SV s'} (A : Set (M.carrier s')) :
    (muPre : List sig.Sorts) → {ex muPost : List sig.Sorts} → {s : sig.Sorts} →
      (benvE : ∀ r, In r ex → Option (M.carrier r)) →
      (benvS : ∀ r, In r (muPre ++ muPost) → Option (Set (M.carrier r))) →
      (φ : Pattern sig ex (muPre ++ s' :: muPost) s) →
      X ∉ φ.fvSV s' →
      evalAux M ρ benvE (insertBEnvAt muPre (some A) benvS) φ =
        evalAux M (ρ.updateSV X A) benvE benvS (Pattern.substBSVarAt muPre (.fsvar X) φ)
  | _, _, _, _, _, _, .fevar _, _ => by rfl
  | muPre, _, _, s, _, _, .fsvar Y, hX => by
    simp only [Pattern.substBSVarAt_fsvar, evalAux_fsvar]
    dsimp [Valuation.updateSV]
    split_ifs with h
    · rcases h with ⟨hs, hYX⟩
      cases hs
      exact False.elim (hX ⟨rfl, hYX.symm⟩)
    · rfl
  | _, _, _, _, _, _, .bevar _, _ => by rfl
  | muPre, _, _, _, _, _, .bsvar i, _ => by
    dsimp [evalAux, insertBEnvAt]
    conv in Pattern.substBSVarAt _ _ _ => whnf
    cases splitInMid muPre i with
    | inl h =>
      subst h
      simp
    | inr j => rfl
  | muPre, _, _, _, benvE, benvS, .app σ args, hX => by
    simp only [Pattern.substBSVarAt_app, evalAux_app]
    congr 1
    exact evalListAux_insertBSVarAt M ρ A muPre benvE benvS args hX
  | muPre, _, _, _, benvE, benvS, .not φ, hX => by
    simp only [Pattern.substBSVarAt_not, evalAux_not]
    exact congrArg compl (evalAux_insertBSVarAt M ρ A muPre benvE benvS φ hX)
  | muPre, _, _, _, benvE, benvS, .and φ₁ φ₂, hX => by
    simp only [Pattern.fvSV_and, Set.mem_union, not_or] at hX
    simp only [Pattern.substBSVarAt_and, evalAux_and]
    exact congrArg₂ (· ∩ ·) (evalAux_insertBSVarAt M ρ A muPre benvE benvS φ₁ hX.1)
      (evalAux_insertBSVarAt M ρ A muPre benvE benvS φ₂ hX.2)
  | muPre, _, _, _, benvE, benvS, .exists_ t φ, hX => by
    simp only [Pattern.fvSV_exists] at hX
    simp only [Pattern.substBSVarAt_exists, Pattern.weakenBEVar_fsvar, evalAux_exists]
    refine Set.iUnion_congr fun d ↦ ?_
    exact evalAux_insertBSVarAt M ρ A muPre (consBEnv (some d) benvE) benvS φ hX
  | muPre, _, _, s, benvE, benvS, .mu φ, hX => by
    simp only [Pattern.fvSV_mu] at hX
    simp only [Pattern.substBSVarAt_mu, Pattern.weakenBSVar_fsvar, evalAux_mu]
    congr 1
    funext B
    rw [consBEnv_insertBEnvAt]
    exact evalAux_insertBSVarAt M ρ A (s :: muPre) benvE (consBEnv (some B) benvS) φ hX

private theorem evalListAux_insertBSVarAt {sig : Signature.{u}} (M : Model sig)
    (ρ : Valuation sig M) {s' : sig.Sorts} {X : sig.SV s'} (A : Set (M.carrier s')) :
    (muPre : List sig.Sorts) → {ex muPost xs : List sig.Sorts} →
      (benvE : ∀ r, In r ex → Option (M.carrier r)) →
      (benvS : ∀ r, In r (muPre ++ muPost) → Option (Set (M.carrier r))) →
      (args : PatternList sig ex (muPre ++ s' :: muPost) xs) →
      X ∉ args.fvSV s' →
      evalListAux M ρ benvE (insertBEnvAt muPre (some A) benvS) args =
        evalListAux M (ρ.updateSV X A) benvE benvS (PatternList.substBSVarAt muPre (.fsvar X) args)
  | _, _, _, _, _, _, .nil, _ => by rfl
  | muPre, _, _, _, benvE, benvS, .cons φ φs, hX => by
    simp only [PatternList.fvSV_cons, Set.mem_union, not_or] at hX
    exact congrArg₂ (HList.hcons (F := fun s ↦ Set (M.carrier s)))
      (evalAux_insertBSVarAt M ρ A muPre benvE benvS φ hX.1)
      (evalListAux_insertBSVarAt M ρ A muPre benvE benvS φs hX.2)

end

/-- Locally nameless interpretation of existential quantification: for any element variable
`x ∉ φ.fvEV s'`, `eval M ρ (.exists_ s' φ)` equals the union over `c : M.carrier s'` of evaluating
the opened body `φ.openBEVar x` under the updated valuation `ρ.updateEV x c`. -/
theorem eval_exists_eq_of_notMem_fvEV {sig : Signature.{u}} {s s' : sig.Sorts}
    {ex mu : List sig.Sorts} (M : Model sig) (ρ : Valuation sig M)
    (φ : Pattern sig (s' :: ex) mu s) {x : sig.EV s'} (hx : x ∉ φ.fvEV s') :
    eval M ρ (.exists_ s' φ) = ⋃ c : M.carrier s', eval M (ρ.updateEV x c) (φ.openBEVar x) := by
  change (⋃ c : M.carrier s',
      evalAux M ρ (consBEnv (some c) (fun _ _ ↦ none)) (fun _ _ ↦ none) φ) =
    ⋃ c : M.carrier s',
      evalAux M (ρ.updateEV x c) (fun _ _ ↦ none) (fun _ _ ↦ none)
        (Pattern.substBEVarAt [] (.fevar x) φ)
  refine Set.iUnion_congr fun c ↦ ?_
  rw [← insertBEnvAt_nil]
  exact evalAux_insertBEVarAt M ρ c [] (fun _ _ ↦ none) (fun _ _ ↦ none) φ hx

/-- Locally nameless interpretation of existential quantification using the canonically chosen fresh
element variable `φ.freshEV s'` when `sig.EV s'` is infinite. -/
theorem eval_exists_eq_freshEV {sig : Signature.{u}} {s s' : sig.Sorts}
    {ex mu : List sig.Sorts} (M : Model sig) (ρ : Valuation sig M)
    (φ : Pattern sig (s' :: ex) mu s) [Infinite (sig.EV s')] :
    eval M ρ (.exists_ s' φ) =
      ⋃ c : M.carrier s', eval M (ρ.updateEV (φ.freshEV s') c) (φ.openBEVar (φ.freshEV s')) :=
  eval_exists_eq_of_notMem_fvEV M ρ φ (φ.freshEV_notMem s')

/-- Locally nameless interpretation of the least-fixpoint binder: for any set variable
`X ∉ φ.fvSV s`, `eval M ρ (.mu φ)` equals the least fixpoint `lfpSet` of the set operator obtained
by opening `φ` with `X` and updating `ρ` at `X`. -/
theorem eval_mu_eq_of_notMem_fvSV {sig : Signature.{u}} {s : sig.Sorts}
    {ex mu : List sig.Sorts} (M : Model sig) (ρ : Valuation sig M)
    (φ : Pattern sig ex (s :: mu) s) {X : sig.SV s} (hX : X ∉ φ.fvSV s) :
    eval M ρ (.mu φ) = lfpSet (fun A ↦ eval M (ρ.updateSV X A) (φ.openBSVar X)) := by
  change lfpSet (fun A ↦ evalAux M ρ (fun _ _ ↦ none) (consBEnv (some A) (fun _ _ ↦ none)) φ) =
    lfpSet (fun A ↦ evalAux M (ρ.updateSV X A) (fun _ _ ↦ none) (fun _ _ ↦ none)
      (Pattern.substBSVarAt [] (.fsvar X) φ))
  congr 1
  funext A
  rw [← insertBEnvAt_nil]
  exact evalAux_insertBSVarAt M ρ A [] (fun _ _ ↦ none) (fun _ _ ↦ none) φ hX

/-- Locally nameless interpretation of the least-fixpoint binder using the canonically chosen fresh
set variable `φ.freshSV s` when `sig.SV s` is infinite. -/
theorem eval_mu_eq_freshSV {sig : Signature.{u}} {s : sig.Sorts}
    {ex mu : List sig.Sorts} (M : Model sig) (ρ : Valuation sig M)
    (φ : Pattern sig ex (s :: mu) s) [Infinite (sig.SV s)] :
    eval M ρ (.mu φ) =
      lfpSet (fun A ↦ eval M (ρ.updateSV (φ.freshSV s) A) (φ.openBSVar (φ.freshSV s))) :=
  eval_mu_eq_of_notMem_fvSV M ρ φ (φ.freshSV_notMem s)

mutual

/-- Structural evaluation `evalAux` depends on the valuation `ρ` only at free element and set
variables actually occurring in `φ`. -/
theorem evalAux_congr_on_fv {sig : Signature.{u}} (M : Model sig) {ρ₁ ρ₂ : Valuation sig M}
    {ex mu : List sig.Sorts} {s : sig.Sorts}
    (benvE : ∀ r, In r ex → Option (M.carrier r))
    (benvS : ∀ r, In r mu → Option (Set (M.carrier r)))
    (φ : Pattern sig ex mu s)
    (hEV : ∀ r (x : sig.EV r), x ∈ φ.fvEV r → ρ₁.evarVal r x = ρ₂.evarVal r x)
    (hSV : ∀ r (X : sig.SV r), X ∈ φ.fvSV r → ρ₁.svarVal r X = ρ₂.svarVal r X) :
    evalAux M ρ₁ benvE benvS φ = evalAux M ρ₂ benvE benvS φ := by
  match φ with
  | .fevar x => exact congrArg singleton (hEV s x (Pattern.mem_fvEV_fevar_self x))
  | .fsvar X => exact hSV s X (Pattern.mem_fvSV_fsvar_self X)
  | .bevar _ => rfl
  | .bsvar _ => rfl
  | .app σ args =>
      exact congrArg (M.appExt σ) (evalListAux_congr_on_fv M benvE benvS args hEV hSV)
  | .not φ => exact congrArg compl (evalAux_congr_on_fv M benvE benvS φ hEV hSV)
  | .and φ₁ φ₂ =>
      exact congrArg₂ (· ∩ ·)
        (evalAux_congr_on_fv M benvE benvS φ₁
          (fun r x hx ↦ hEV r x (Set.mem_union_left _ hx))
          (fun r X hX ↦ hSV r X (Set.mem_union_left _ hX)))
        (evalAux_congr_on_fv M benvE benvS φ₂
          (fun r x hx ↦ hEV r x (Set.mem_union_right _ hx))
          (fun r X hX ↦ hSV r X (Set.mem_union_right _ hX)))
  | .exists_ _ φ =>
      exact Set.iUnion_congr fun c ↦
        evalAux_congr_on_fv M (consBEnv (some c) benvE) benvS φ hEV hSV
  | .mu φ =>
      simp only [evalAux_mu]
      congr 1
      funext A
      exact evalAux_congr_on_fv M benvE (consBEnv (some A) benvS) φ hEV hSV

/-- Structural evaluation `evalListAux` depends on `ρ` only at free variables occurring in
`args`. -/
theorem evalListAux_congr_on_fv {sig : Signature.{u}} (M : Model sig) {ρ₁ ρ₂ : Valuation sig M}
    {ex mu xs : List sig.Sorts}
    (benvE : ∀ r, In r ex → Option (M.carrier r))
    (benvS : ∀ r, In r mu → Option (Set (M.carrier r)))
    (args : PatternList sig ex mu xs)
    (hEV : ∀ r (x : sig.EV r), x ∈ args.fvEV r → ρ₁.evarVal r x = ρ₂.evarVal r x)
    (hSV : ∀ r (X : sig.SV r), X ∈ args.fvSV r → ρ₁.svarVal r X = ρ₂.svarVal r X) :
    evalListAux M ρ₁ benvE benvS args = evalListAux M ρ₂ benvE benvS args := by
  match args with
  | .nil => rfl
  | .cons φ φs =>
      simp only [evalListAux_cons]
      rw [evalAux_congr_on_fv M benvE benvS φ
          (fun r x hx ↦ hEV r x (Set.mem_union_left _ hx))
          (fun r X hX ↦ hSV r X (Set.mem_union_left _ hX)),
        evalListAux_congr_on_fv M benvE benvS φs
          (fun r x hx ↦ hEV r x (Set.mem_union_right _ hx))
          (fun r X hX ↦ hSV r X (Set.mem_union_right _ hX))]

end

/-- Pattern evaluation `eval M ρ φ` depends only on the values assigned by `ρ` to free element and
set variables occurring in `φ`. -/
theorem eval_congr_on_fv {sig : Signature.{u}} {ex mu : List sig.Sorts} {s : sig.Sorts}
    (M : Model sig) {ρ₁ ρ₂ : Valuation sig M} (φ : Pattern sig ex mu s)
    (hEV : ∀ r (x : sig.EV r), x ∈ φ.fvEV r → ρ₁.evarVal r x = ρ₂.evarVal r x)
    (hSV : ∀ r (X : sig.SV r), X ∈ φ.fvSV r → ρ₁.svarVal r X = ρ₂.svarVal r X) :
    eval M ρ₁ φ = eval M ρ₂ φ :=
  evalAux_congr_on_fv M (fun _ _ ↦ none) (fun _ _ ↦ none) φ hEV hSV

/-! ### Theories and satisfaction -/

/-- A matching logic theory over signature `sig`, encoded as a set of dependent pairs `(s, φ)`
consisting of a sort `s` and a bound-variable-closed pattern `φ : Pattern sig [] [] s`. -/
abbrev Theory (sig : Signature.{u}) : Type u :=
  Set ((s : sig.Sorts) × Pattern sig [] [] s)

/-- A closed-environment pattern `φ` of sort `s` holds in model `M` ($M \models \varphi$) when
`eval M ρ φ = Set.univ` for every variable valuation `ρ`. -/
@[expose] def SatisfiesPattern {sig : Signature.{u}} (M : Model sig) {s : sig.Sorts}
    (φ : Pattern sig [] [] s) : Prop :=
  ∀ ρ : Valuation sig M, eval M ρ φ = Set.univ

/-- Model `M` satisfies (validates) a theory `Γ` ($M \models \Gamma$) when every axiom pattern in
`Γ` holds in `M`. -/
@[expose] def SatisfiesTheory {sig : Signature.{u}} (M : Model sig) (Γ : Theory sig) : Prop :=
  ∀ p ∈ Γ, SatisfiesPattern M p.2

section SatisfactionAPI
variable {sig : Signature.{u}} {M : Model sig} {s : sig.Sorts}

/-- Unfolding equation for `SatisfiesPattern`. -/
theorem satisfiesPattern_def (M : Model sig) (φ : Pattern sig [] [] s) :
    SatisfiesPattern M φ = (∀ ρ : Valuation sig M, eval M ρ φ = Set.univ) :=
  rfl

/-- Equivalence characterization of `SatisfiesPattern`. -/
theorem satisfiesPattern_iff {φ : Pattern sig [] [] s} :
    SatisfiesPattern M φ ↔ ∀ ρ : Valuation sig M, eval M ρ φ = Set.univ :=
  Iff.rfl

/-- Elementwise characterization of `SatisfiesPattern`. -/
theorem satisfiesPattern_iff_mem {φ : Pattern sig [] [] s} :
    SatisfiesPattern M φ ↔ ∀ (ρ : Valuation sig M) (c : M.carrier s), c ∈ eval M ρ φ := by
  simp [SatisfiesPattern, Set.eq_univ_iff_forall]

/-- Unfolding equation for `SatisfiesTheory`. -/
theorem satisfiesTheory_def (M : Model sig) (Γ : Theory sig) :
    SatisfiesTheory M Γ = (∀ p ∈ Γ, SatisfiesPattern M p.2) :=
  rfl

/-- Equivalence characterization of `SatisfiesTheory`. -/
theorem satisfiesTheory_iff {Γ : Theory sig} :
    SatisfiesTheory M Γ ↔ ∀ p ∈ Γ, SatisfiesPattern M p.2 :=
  Iff.rfl

/-- Every model satisfies the empty theory. -/
@[simp] theorem satisfiesTheory_empty (M : Model sig) :
    SatisfiesTheory M (∅ : Theory sig) := by
  change ∀ p ∈ (∅ : Theory sig), SatisfiesPattern M p.2
  intro _ hp
  exact False.elim hp

/-- Satisfaction of a singleton theory reduces to satisfaction of its single pattern. -/
@[simp] theorem satisfiesTheory_singleton (M : Model sig)
    (p : (s : sig.Sorts) × Pattern sig [] [] s) :
    SatisfiesTheory M ({p} : Theory sig) ↔ SatisfiesPattern M p.2 := by
  simp [satisfiesTheory_iff (M := M)]

/-- Satisfaction of `insert p Γ` splits into satisfaction of `p.2` and satisfaction of `Γ`. -/
@[simp] theorem satisfiesTheory_insert (M : Model sig)
    (p : (s : sig.Sorts) × Pattern sig [] [] s) (Γ : Theory sig) :
    SatisfiesTheory M (insert p Γ) ↔ SatisfiesPattern M p.2 ∧ SatisfiesTheory M Γ := by
  simp [satisfiesTheory_iff (M := M)]

/-- A model satisfies the union of two theories if and only if it satisfies each constituent
theory. -/
@[simp] theorem satisfiesTheory_union (M : Model sig) (Γ₁ Γ₂ : Theory sig) :
    SatisfiesTheory M (Γ₁ ∪ Γ₂) ↔ SatisfiesTheory M Γ₁ ∧ SatisfiesTheory M Γ₂ := by
  constructor
  · intro h
    exact ⟨fun p hp ↦ h p (Or.inl hp), fun p hp ↦ h p (Or.inr hp)⟩
  · rintro ⟨h₁, h₂⟩ p (hp | hp)
    · exact h₁ p hp
    · exact h₂ p hp

/-- Antitonicity of theory satisfaction with respect to theory inclusion. -/
theorem satisfiesTheory_anti {Γ₁ Γ₂ : Theory sig} (hsub : Γ₁ ⊆ Γ₂) (h₂ : SatisfiesTheory M Γ₂) :
    SatisfiesTheory M Γ₁ :=
  fun p hp ↦ h₂ p (hsub hp)

end SatisfactionAPI

/-! ### Benchmark arithmetic model instantiation -/

/-- Standard arithmetic model for `lnExampleSignature` interpreting `nat` as `ℕ`, `bool` as `Bool`,
`isZero` as the singleton zero-test `{decide (n = 0)}`, and `plus` as singleton addition
`{n + m}`. -/
@[expose] def lnExampleModel : Model lnExampleSignature where
  carrier
    | .nat => ℕ
    | .bool => Bool
  inh
    | .nat => (0 : ℕ)
    | .bool => true
  app
    | .isZero, .hcons n .hnil => {decide (n = 0)}
    | .plus, .hcons n (.hcons m .hnil) => {n + m}

/-- Canonical default variable valuation in `lnExampleModel` mapping element variables to `0` /
`true` and set variables to `∅`. -/
@[expose] def lnExampleValuation : Valuation lnExampleSignature lnExampleModel where
  evarVal
    | .nat, _ => (0 : ℕ)
    | .bool, _ => true
  svarVal _ _ := ∅

/-- In `lnExampleModel`, the closed locally nameless pattern `lnSumZeroPattern`
($\exists_{\mathrm{nat}}.\, \mathrm{isZero}(\exists_{\mathrm{nat}}.\,
\mathrm{plus}(\mathrm{bevar}\, 0, \mathrm{bevar}\, 1))$) evaluates to `Set.univ` (`{true, false}`)
and hence holds in `lnExampleModel`: instantiating the outer existential with `0` and the inner
existential with `0` yields `true`, while instantiating the inner existential with `1` yields
`false`. -/
theorem satisfiesPattern_lnSumZeroPattern :
    SatisfiesPattern lnExampleModel lnSumZeroPattern := by
  refine (satisfiesPattern_iff_mem (M := lnExampleModel) (φ := lnSumZeroPattern)).mpr ?_
  intro _ b
  refine Set.mem_iUnion.mpr ⟨(0 : ℕ), ?_⟩
  refine (mem_appExt_iff (M := lnExampleModel) (σ := .isZero)).mpr ?_
  cases (b : Bool) with
  | false =>
    refine ⟨.hcons (1 : ℕ) .hnil, ⟨Set.mem_iUnion.mpr ⟨(1 : ℕ), ?_⟩, trivial⟩, rfl⟩
    exact (mem_appExt_iff (M := lnExampleModel) (σ := .plus)).mpr
      ⟨.hcons (1 : ℕ) (.hcons (0 : ℕ) .hnil), ⟨rfl, rfl, trivial⟩, rfl⟩
  | true =>
    refine ⟨.hcons (0 : ℕ) .hnil, ⟨Set.mem_iUnion.mpr ⟨(0 : ℕ), ?_⟩, trivial⟩, rfl⟩
    exact (mem_appExt_iff (M := lnExampleModel) (σ := .plus)).mpr
      ⟨.hcons (0 : ℕ) (.hcons (0 : ℕ) .hnil), ⟨rfl, rfl, trivial⟩, rfl⟩

end Papers.arxiv_2609_34892
