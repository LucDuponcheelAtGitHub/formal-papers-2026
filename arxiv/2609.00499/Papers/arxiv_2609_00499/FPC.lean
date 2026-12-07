module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anatole Dahan, "Subgroup Accessibility in
   Group Order Logic", arXiv:2609.00499, https://arxiv.org/abs/2609.00499. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_00499.TupleEncoding
public import Mathlib.GroupTheory.SpecificGroups.Alternating

import Mathlib.GroupTheory.Perm.Sign

/-!
# Syntax and Semantics of `FO`, `FP`, `FPC`, and Group Order Logic `FP + ord`

Two-sorted syntax and finite-structure semantics of `FO`, `FP`, `FPC`, and Group Order Logic
`FP + ord` from Section 2 (`prelim.tex:13-116`) of Anatole Dahan, *Subgroup Accessibility in Group
Order Logic* (`arXiv:2609.00499`):
- Unified terms/formulas (`FPOrdTerm`, `FPOrdFormula`), inflationary fixed-point stages (`ifpIter`),
  and evaluation (`evalTerm`, `evalFormula`).
- Syntactic fragments (`IsFO`, `IsFP`, `IsFPC`), derived connectives, context shifting/lifting,
  isomorphism invariance (`evalFormula_equiv`), and `FO ≤ FP ≤ FPC ≤ FP + ord`.
- Transposition (`Sym(A)`) and 3-cycle (`Alt(A)`) formulas (`prelim.tex:98-116`).
-/

public section

namespace Papers.arxiv_2609_00499

universe u u' v s₁ s₂ s₃

/-! ### Tuple Cons, Second-Order Assignments, and Inflationary Fixed-Point Iteration -/

/-- Prepend a single typed value `a : SortVal A s` to a tuple `v : Tuple A Γ` without casts. -/
@[expose] def consTuple {A : Type u} [Fintype A] {s : VarSort} {Γ : List VarSort}
    (a : SortVal A s) (v : Tuple A Γ) : Tuple A (s :: Γ)
  | ⟨0, _⟩ => a
  | ⟨k + 1, hk⟩ => v ⟨k, Nat.lt_of_succ_lt_succ hk⟩

@[simp] lemma consTuple_zero {A : Type u} [Fintype A] {s : VarSort} {Γ : List VarSort}
    (a : SortVal A s) (v : Tuple A Γ) : consTuple a v 0 = a := by rfl

@[simp] lemma consTuple_succ {A : Type u} [Fintype A] {s : VarSort} {Γ : List VarSort}
    (a : SortVal A s) (v : Tuple A Γ) (i : Fin Γ.length) : consTuple a v i.succ = v i := by rfl

lemma consTuple_mk_zero {A : Type u} [Fintype A] {s : VarSort} {Γ : List VarSort}
    (a : SortVal A s) (v : Tuple A Γ) (h : 0 < (s :: Γ).length) :
    consTuple a v ⟨0, h⟩ = a := by rfl

@[simp] lemma consTuple_mk_succ {A : Type u} [Fintype A] {s : VarSort} {Γ : List VarSort}
    (a : SortVal A s) (v : Tuple A Γ) (k : ℕ) (h : k + 1 < (s :: Γ).length) :
    consTuple a v ⟨k + 1, h⟩ = v ⟨k, Nat.lt_of_succ_lt_succ h⟩ := by rfl

lemma mapTuple_consTuple {A : Type u} {B : Type u'} [Fintype A] [Fintype B]
    {s : VarSort} {Γ : List VarSort} (f : A ≃ B) (a : SortVal A s) (v : Tuple A Γ) :
    mapTuple f (consTuple a v) = consTuple (mapSortVal f s a) (mapTuple f v) := by
  ext ⟨i, hi⟩; cases i <;> rfl

lemma cast_sortVal_eq {A : Type u} [Fintype A] {s₁ s₂ : VarSort}
    {a : SortVal A s₁} {b : SortVal A s₂} (h : s₁ = s₂) (hab : HEq a b) :
    cast (congrArg (SortVal A) h) a = b := by subst h; cases hab; rfl

lemma tuple_get_heq {A : Type u} [Fintype A] {w : List VarSort} (x : Tuple A w)
    {i j : Fin w.length} (h : i.val = j.val) : HEq (x i) (x j) := by
  have : i = j := Fin.ext h; subst this; exact HEq.rfl

lemma appendTuple_apply_left {A : Type u} [Fintype A] {w₁ w₂ : List VarSort}
    (x₁ : Tuple A w₁) (x₂ : Tuple A w₂) (i : Fin (w₁ ++ w₂).length) (h : i.val < w₁.length) :
    appendTuple x₁ x₂ i =
      cast (congrArg (SortVal A) (List.getElem_append_left h).symm) (x₁ ⟨i.val, h⟩) := by
  change (if h' : i.val < w₁.length then _ else _) = _; simp only [h, ↓reduceDIte]

lemma appendTuple_apply_right {A : Type u} [Fintype A] {w₁ w₂ : List VarSort}
    (x₁ : Tuple A w₁) (x₂ : Tuple A w₂) (i : Fin (w₁ ++ w₂).length) (h : ¬ i.val < w₁.length) :
    appendTuple x₁ x₂ i =
      cast (congrArg (SortVal A) (List.getElem_append_right (Nat.le_of_not_lt h)).symm)
        (x₂ ⟨i.val - w₁.length, by
          have hi : i.val < w₁.length + w₂.length := by simpa [List.length_append] using i.isLt
          omega⟩) := by
  change (if h' : i.val < w₁.length then _ else _) = _; simp only [h, ↓reduceDIte]

lemma consTuple_appendTuple {A : Type u} [Fintype A] {s : VarSort} {w Γ : List VarSort}
    (a : SortVal A s) (x : Tuple A w) (v : Tuple A Γ) :
    consTuple a (appendTuple x v) = appendTuple (consTuple a x) v := by
  ext ⟨i, hi⟩
  cases i with
  | zero =>
    rw [appendTuple_apply_left (consTuple a x) v ⟨0, hi⟩ (Nat.zero_lt_succ _)]
    rfl
  | succ k =>
    change appendTuple x v ⟨k, Nat.lt_of_succ_lt_succ hi⟩ =
      appendTuple (consTuple a x) v ⟨k + 1, hi⟩
    by_cases hk : k < w.length
    · rw [appendTuple_apply_left x v _ hk,
        appendTuple_apply_left (consTuple a x) v _ (Nat.succ_lt_succ hk)]
      rfl
    · have hk' : ¬ (k + 1 < (s :: w).length) := fun h ↦ hk (Nat.lt_of_succ_lt_succ h)
      rw [appendTuple_apply_right x v _ hk, appendTuple_apply_right (consTuple a x) v _ hk']
      have hi' : k < w.length + Γ.length := by
        simpa only [List.length_cons, List.length_append] using Nat.lt_of_succ_lt_succ hi
      have hv : HEq (v ⟨k + 1 - (w.length + 1), by omega⟩) (v ⟨k - w.length, by omega⟩) :=
        tuple_get_heq v (Nat.succ_sub_succ k w.length)
      exact eq_of_heq ((cast_heq _ _).trans (hv.symm.trans (cast_heq _ _).symm))

lemma appendTuple_nil_left {A : Type u} [Fintype A] {Γ : List VarSort}
    (x : Tuple A []) (v : Tuple A Γ) : appendTuple x v = v := by
  ext ⟨i, hi⟩
  rw [appendTuple_apply_right x v ⟨i, hi⟩ (Nat.not_lt_zero _)]
  rfl

/-- Second-order predicate assignment interpreting each variable in `Δ`. -/
@[expose] def PredAssign (A : Type u) [Fintype A] (Δ : List (List VarSort)) : Type u :=
  ∀ j : Fin Δ.length, Tuple A (Δ[j]) → Prop

/-- The empty second-order assignment. -/
@[expose] def PredAssign.nil {A : Type u} [Fintype A] : PredAssign A [] := fun j ↦ j.elim0

/-- Extend a second-order assignment `I` by binding variable `0` to predicate `X`. -/
@[expose] def PredAssign.cons {A : Type u} [Fintype A] {w : List VarSort} {Δ : List (List VarSort)}
    (X : Tuple A w → Prop) (I : PredAssign A Δ) : PredAssign A (w :: Δ)
  | ⟨0, _⟩ => X
  | ⟨k + 1, hk⟩ => I ⟨k, Nat.lt_of_succ_lt_succ hk⟩

@[simp] lemma PredAssign.cons_zero {A : Type u} [Fintype A] {w : List VarSort}
    {Δ : List (List VarSort)} (X : Tuple A w → Prop) (I : PredAssign A Δ) :
    PredAssign.cons X I 0 = X := by rfl

@[simp] lemma PredAssign.cons_succ {A : Type u} [Fintype A] {w : List VarSort}
    {Δ : List (List VarSort)} (X : Tuple A w → Prop) (I : PredAssign A Δ) (j : Fin Δ.length) :
    PredAssign.cons X I j.succ = I j := by rfl

/-- Transport a second-order predicate assignment along a domain bijection `f : A ≃ B`. -/
@[expose] def mapPredAssign {A : Type u} {B : Type u'} [Fintype A] [Fintype B]
    {Δ : List (List VarSort)} (f : A ≃ B) (I : PredAssign A Δ) : PredAssign B Δ :=
  fun j y ↦ I j ((mapTuple f).symm y)

lemma mapPredAssign_apply {A : Type u} {B : Type u'} [Fintype A] [Fintype B]
    {Δ : List (List VarSort)} (f : A ≃ B) (I : PredAssign A Δ) (j : Fin Δ.length)
    (x : Tuple A (Δ[j])) : mapPredAssign f I j (mapTuple f x) ↔ I j x := by
  simp [mapPredAssign]

lemma mapPredAssign_nil {A : Type u} {B : Type u'} [Fintype A] [Fintype B] (f : A ≃ B) :
    mapPredAssign f (PredAssign.nil (A := A)) = PredAssign.nil := by funext j; exact j.elim0

lemma mapPredAssign_cons {A : Type u} {B : Type u'} [Fintype A] [Fintype B]
    {w : List VarSort} {Δ : List (List VarSort)} (f : A ≃ B)
    (X : Tuple A w → Prop) (I : PredAssign A Δ) :
    mapPredAssign f (PredAssign.cons X I) =
      PredAssign.cons (fun y ↦ X ((mapTuple f).symm y)) (mapPredAssign f I) := by
  funext ⟨j, hj⟩; cases j <;> rfl

/-- `k`-th inflationary fixed-point stage of an operator `F` (`prelim.tex:23`). -/
@[expose] def ifpIter {α : Type*} (F : (α → Prop) → α → Prop) : ℕ → α → Prop
  | 0, _ => False
  | k + 1, a => ifpIter F k a ∨ F (ifpIter F k) a

@[simp] lemma ifpIter_zero {α : Type*} (F : (α → Prop) → α → Prop) (a : α) :
    ifpIter F 0 a ↔ False := Iff.rfl

lemma ifpIter_succ {α : Type*} (F : (α → Prop) → α → Prop) (k : ℕ) (a : α) :
    ifpIter F (k + 1) a ↔ ifpIter F k a ∨ F (ifpIter F k) a := Iff.rfl

lemma ifpIter_mono {α : Type*} (F : (α → Prop) → α → Prop) {k m : ℕ} (hkm : k ≤ m) {a : α}
    (ha : ifpIter F k a) : ifpIter F m a := by
  induction hkm with | refl => exact ha | step _ ih => exact Or.inl ih

private lemma ifpIter_stationary {α : Type*} (F : (α → Prop) → α → Prop) {k : ℕ}
    (hstep : ∀ a, ifpIter F (k + 1) a ↔ ifpIter F k a) :
    ∀ {m : ℕ}, k ≤ m → ∀ a, ifpIter F m a ↔ ifpIter F k a := by
  intro m hkm
  induction hkm with
  | refl => intro _; exact Iff.rfl
  | @step n _ ih =>
    have hn : ifpIter F n = ifpIter F k := funext fun a ↦ propext (ih a)
    intro a; change ifpIter F n a ∨ F (ifpIter F n) a ↔ ifpIter F k a; rw [hn]; exact hstep a

lemma ifpIter_stabilizes {α : Type*} [Fintype α] (F : (α → Prop) → α → Prop) :
    ∀ {m : ℕ}, Fintype.card α ≤ m → ∀ a, ifpIter F m a ↔ ifpIter F (Fintype.card α) a := by
  classical
  let S : ℕ → Finset α := fun k ↦ Finset.univ.filter (ifpIter F k)
  have hS_mono : ∀ k, S k ⊆ S (k + 1) := fun k a ha ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢; exact Or.inl ha
  have hstab : ∃ k ≤ Fintype.card α, ∀ a, ifpIter F (k + 1) a ↔ ifpIter F k a := by
    by_contra hno
    push Not at hno
    have hgrow : ∀ j ≤ Fintype.card α + 1, j ≤ (S j).card := by
      intro j hj
      induction j with
      | zero => exact Nat.zero_le _
      | succ k ih =>
        obtain ⟨a, ha⟩ := hno k (Nat.le_of_succ_le_succ hj)
        have hss : S k ⊂ S (k + 1) := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨hS_mono k, fun heq ↦ ?_⟩
          have hmem : a ∈ S (k + 1) ↔ a ∈ S k := by rw [heq]
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
          rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact h2 (hmem.mp h1)
          · exact h1 (hmem.mpr h2)
        have hlt := Finset.card_lt_card hss
        have hih := ih (Nat.le_of_succ_le hj)
        omega
    have hbig := hgrow (Fintype.card α + 1) le_rfl
    have hle : (S (Fintype.card α + 1)).card ≤ Fintype.card α := Finset.card_le_univ _
    omega
  obtain ⟨k, hk, hstep⟩ := hstab
  intro m hm a
  exact (ifpIter_stationary F hstep (hk.trans hm) a).trans (ifpIter_stationary F hstep hk a).symm

lemma ifpIter_card_eq_exists {α : Type*} [Fintype α] (F : (α → Prop) → α → Prop) (a : α) :
    ifpIter F (Fintype.card α) a ↔ ∃ k, ifpIter F k a := by
  refine ⟨fun h ↦ ⟨Fintype.card α, h⟩, fun ⟨k, hk⟩ ↦ ?_⟩
  by_cases hle : k ≤ Fintype.card α
  · exact ifpIter_mono F hle hk
  · exact (ifpIter_stabilizes F (Nat.le_of_not_le hle) a).mp hk

lemma ifpIter_equiv {α β : Type*} (e : α ≃ β)
    (F : (α → Prop) → α → Prop) (G : (β → Prop) → β → Prop)
    (hFG : ∀ (X : α → Prop) (Y : β → Prop), (∀ a, Y (e a) ↔ X a) →
      ∀ a, G Y (e a) ↔ F X a) :
    ∀ (k : ℕ) (a : α), ifpIter G k (e a) ↔ ifpIter F k a
  | 0, _ => Iff.rfl
  | k + 1, a => or_congr (ifpIter_equiv e F G hFG k a) (hFG _ _ (ifpIter_equiv e F G hFG k) a)

/-! ### Unified Two-Sorted Syntax and Semantics of `FP + ord` -/

mutual
  /-- Terms of `FP + ord` over signature `sig`, second-order context `Δ`, and first-order
  context `Γ` (`prelim.tex:26`). -/
  inductive FPOrdTerm (sig : TypedRelSig.{v}) :
      List (List VarSort) → List VarSort → VarSort → Type v
    | var {Δ Γ} (i : Fin Γ.length) : FPOrdTerm sig Δ Γ (Γ[i])
    | count {Δ Γ} (φ : FPOrdFormula sig Δ (.elem :: Γ)) : FPOrdTerm sig Δ Γ .numb

  /-- Formulas of `FP + ord` over signature `sig`, second-order context `Δ`, and first-order
  context `Γ` (`prelim.tex:21-26, 92-97`). -/
  inductive FPOrdFormula (sig : TypedRelSig.{v}) :
      List (List VarSort) → List VarSort → Type v
    | falsum {Δ Γ} : FPOrdFormula sig Δ Γ
    | eq {Δ Γ} {s : VarSort} (t₁ t₂ : FPOrdTerm sig Δ Γ s) : FPOrdFormula sig Δ Γ
    | leNumb {Δ Γ} (t₁ t₂ : FPOrdTerm sig Δ Γ .numb) : FPOrdFormula sig Δ Γ
    | rel {Δ Γ} {w : List VarSort} (R : sig.Rel w)
        (ts : ∀ i : Fin w.length, FPOrdTerm sig Δ Γ (w[i])) : FPOrdFormula sig Δ Γ
    | predVar {Δ Γ} (j : Fin Δ.length)
        (ts : ∀ i : Fin (Δ[j]).length, FPOrdTerm sig Δ Γ ((Δ[j])[i])) : FPOrdFormula sig Δ Γ
    | not {Δ Γ} (φ : FPOrdFormula sig Δ Γ) : FPOrdFormula sig Δ Γ
    | and {Δ Γ} (φ₁ φ₂ : FPOrdFormula sig Δ Γ) : FPOrdFormula sig Δ Γ
    | or {Δ Γ} (φ₁ φ₂ : FPOrdFormula sig Δ Γ) : FPOrdFormula sig Δ Γ
    | imp {Δ Γ} (φ₁ φ₂ : FPOrdFormula sig Δ Γ) : FPOrdFormula sig Δ Γ
    | all {Δ Γ} (s : VarSort) (φ : FPOrdFormula sig Δ (s :: Γ)) : FPOrdFormula sig Δ Γ
    | ex {Δ Γ} (s : VarSort) (φ : FPOrdFormula sig Δ (s :: Γ)) : FPOrdFormula sig Δ Γ
    | ifp {Δ Γ} (w : List VarSort) (step : FPOrdFormula sig (w :: Δ) (w ++ Γ))
        (ts : ∀ i : Fin w.length, FPOrdTerm sig Δ Γ (w[i])) : FPOrdFormula sig Δ Γ
    | ord {Δ Γ} (wp wt : List VarSort) (φ : FPOrdFormula sig Δ ((wp ++ (wt ++ wt)) ++ Γ))
        (ts : Fin (2 * wt.length) → FPOrdTerm sig Δ Γ .numb) : FPOrdFormula sig Δ Γ
end

mutual
  /-- Auxiliary evaluator for `FP + ord` terms. -/
  @[expose] noncomputable def evalTermAux {sig : TypedRelSig.{v}} (A : Type u) [Fintype A]
      [TypedStructure sig A] {Δ : List (List VarSort)} {Γ : List VarSort} {s : VarSort}
      (I : PredAssign A Δ) (t : FPOrdTerm sig Δ Γ s) (v : Tuple A Γ) : SortVal A s :=
    match t with
    | .var i => v i
    | .count φ =>
      mkNumb ⟨(@Finset.filter A (fun a : A ↦ (evalFormulaAux A I φ (consTuple a v)).down)
          (Classical.decPred _) Finset.univ).card,
        Nat.lt_succ_of_le (@Finset.card_filter_le A Finset.univ _ (Classical.decPred _))⟩
  termination_by structural t

  /-- Auxiliary evaluator for `FP + ord` formulas. -/
  @[expose] noncomputable def evalFormulaAux {sig : TypedRelSig.{v}} (A : Type u) [Fintype A]
      [TypedStructure sig A] {Δ : List (List VarSort)} {Γ : List VarSort}
      (I : PredAssign A Δ) (φ : FPOrdFormula sig Δ Γ) (v : Tuple A Γ) : ULift.{u} Prop :=
    ULift.up <| match φ with
    | .falsum => False
    | .eq t₁ t₂ => evalTermAux A I t₁ v = evalTermAux A I t₂ v
    | .leNumb t₁ t₂ => (numbFin (evalTermAux A I t₁ v)).val ≤ (numbFin (evalTermAux A I t₂ v)).val
    | .rel R ts => TypedStructure.interp R (fun i ↦ evalTermAux A I (ts i) v)
    | .predVar j ts => I j (fun i ↦ evalTermAux A I (ts i) v)
    | .not φ => ¬ (evalFormulaAux A I φ v).down
    | .and φ₁ φ₂ => (evalFormulaAux A I φ₁ v).down ∧ (evalFormulaAux A I φ₂ v).down
    | .or φ₁ φ₂ => (evalFormulaAux A I φ₁ v).down ∨ (evalFormulaAux A I φ₂ v).down
    | .imp φ₁ φ₂ => (evalFormulaAux A I φ₁ v).down → (evalFormulaAux A I φ₂ v).down
    | .all s φ => ∀ a : SortVal A s, (evalFormulaAux A I φ (consTuple a v)).down
    | .ex s φ => ∃ a : SortVal A s, (evalFormulaAux A I φ (consTuple a v)).down
    | .ifp w step ts =>
      ifpIter (fun X a ↦ (evalFormulaAux A (PredAssign.cons X I) step (appendTuple a v)).down)
        (Fintype.card (Tuple A w)) (fun i ↦ evalTermAux A I (ts i) v)
    | .ord wp wt φ ts =>
      Nat.testBit
        (Nat.card (groupSpan (wp := wp) (wt := wt)
          (fun pst ↦ (evalFormulaAux A I φ (appendTuple pst v)).down)))
        (tupleVal (Fintype.card A) (fun i ↦ numbFin (evalTermAux A I (ts i) v))) = true
  termination_by structural φ
end

/-- Evaluate an `FP + ord` term on a finite `sig`-structure `A` (`prelim.tex:26`). -/
@[expose] noncomputable def evalTerm {sig : TypedRelSig.{v}} (A : Type u) [Fintype A]
    [TypedStructure sig A] {Δ : List (List VarSort)} {Γ : List VarSort} {s : VarSort}
    (I : PredAssign A Δ) (t : FPOrdTerm sig Δ Γ s) (v : Tuple A Γ) : SortVal A s :=
  evalTermAux A I t v

/-- Evaluate an `FP + ord` formula on a finite `sig`-structure `A`
(`prelim.tex:21-26, 92-97`). -/
@[expose] noncomputable def evalFormula {sig : TypedRelSig.{v}} (A : Type u) [Fintype A]
    [TypedStructure sig A] {Δ : List (List VarSort)} {Γ : List VarSort}
    (I : PredAssign A Δ) (φ : FPOrdFormula sig Δ Γ) (v : Tuple A Γ) : Prop :=
  (evalFormulaAux A I φ v).down

section EvalSimp
variable {sig : TypedRelSig.{v}} (A : Type u) [Fintype A] [TypedStructure sig A]

@[simp] lemma evalTerm_var {Δ Γ} (I : PredAssign A Δ) (i : Fin Γ.length) (v : Tuple A Γ) :
    evalTerm A I (.var i : FPOrdTerm sig Δ Γ (Γ[i])) v = v i := by rfl

lemma evalTerm_count {Δ Γ} (I : PredAssign A Δ) (φ : FPOrdFormula sig Δ (.elem :: Γ))
    (v : Tuple A Γ) [inst : DecidablePred (fun a : A ↦ evalFormula A I φ (consTuple a v))] :
    (numbFin (evalTerm A I (.count φ) v)).val =
      (Finset.univ.filter (fun a : A ↦ evalFormula A I φ (consTuple a v))).card := by
  simp only [evalTerm, evalTermAux, evalFormula, numbFin_mkNumb]
  exact congrArg Finset.card (@Finset.filter_congr_decidable A Finset.univ _
    (Classical.decPred _) inst)

@[simp] lemma evalFormula_falsum {Δ Γ} (I : PredAssign A Δ) (v : Tuple A Γ) :
    evalFormula A I (.falsum : FPOrdFormula sig Δ Γ) v ↔ False := by rfl
@[simp] lemma evalFormula_eq {Δ Γ s} (I : PredAssign A Δ) (t₁ t₂ : FPOrdTerm sig Δ Γ s)
    (v : Tuple A Γ) : evalFormula A I (.eq t₁ t₂) v ↔ evalTerm A I t₁ v = evalTerm A I t₂ v := by
  rfl
@[simp] lemma evalFormula_leNumb {Δ Γ} (I : PredAssign A Δ) (t₁ t₂ : FPOrdTerm sig Δ Γ .numb)
    (v : Tuple A Γ) : evalFormula A I (.leNumb t₁ t₂) v ↔
      (numbFin (evalTerm A I t₁ v)).val ≤ (numbFin (evalTerm A I t₂ v)).val := by rfl
@[simp] lemma evalFormula_rel {Δ Γ w} (I : PredAssign A Δ) (R : sig.Rel w)
    (ts : ∀ i : Fin w.length, FPOrdTerm sig Δ Γ (w[i])) (v : Tuple A Γ) :
    evalFormula A I (.rel R ts) v ↔ TypedStructure.interp R (fun i ↦ evalTerm A I (ts i) v) := by
  rfl
@[simp] lemma evalFormula_predVar {Δ Γ} (I : PredAssign A Δ) (j : Fin Δ.length)
    (ts : ∀ i : Fin (Δ[j]).length, FPOrdTerm sig Δ Γ ((Δ[j])[i])) (v : Tuple A Γ) :
    evalFormula A I (.predVar j ts) v ↔ I j (fun i ↦ evalTerm A I (ts i) v) := by rfl
@[simp] lemma evalFormula_not {Δ Γ} (I : PredAssign A Δ) (φ : FPOrdFormula sig Δ Γ)
    (v : Tuple A Γ) : evalFormula A I (.not φ) v ↔ ¬ evalFormula A I φ v := by rfl
@[simp] lemma evalFormula_and {Δ Γ} (I : PredAssign A Δ) (φ₁ φ₂ : FPOrdFormula sig Δ Γ)
    (v : Tuple A Γ) :
    evalFormula A I (.and φ₁ φ₂) v ↔ evalFormula A I φ₁ v ∧ evalFormula A I φ₂ v := by rfl
@[simp] lemma evalFormula_or {Δ Γ} (I : PredAssign A Δ) (φ₁ φ₂ : FPOrdFormula sig Δ Γ)
    (v : Tuple A Γ) :
    evalFormula A I (.or φ₁ φ₂) v ↔ evalFormula A I φ₁ v ∨ evalFormula A I φ₂ v := by rfl
@[simp] lemma evalFormula_imp {Δ Γ} (I : PredAssign A Δ) (φ₁ φ₂ : FPOrdFormula sig Δ Γ)
    (v : Tuple A Γ) :
    evalFormula A I (.imp φ₁ φ₂) v ↔ (evalFormula A I φ₁ v → evalFormula A I φ₂ v) := by rfl
@[simp] lemma evalFormula_all {Δ Γ} (I : PredAssign A Δ) (s : VarSort)
    (φ : FPOrdFormula sig Δ (s :: Γ)) (v : Tuple A Γ) :
    evalFormula A I (.all s φ) v ↔ ∀ a : SortVal A s, evalFormula A I φ (consTuple a v) := by rfl
@[simp] lemma evalFormula_ex {Δ Γ} (I : PredAssign A Δ) (s : VarSort)
    (φ : FPOrdFormula sig Δ (s :: Γ)) (v : Tuple A Γ) :
    evalFormula A I (.ex s φ) v ↔ ∃ a : SortVal A s, evalFormula A I φ (consTuple a v) := by rfl
@[simp] lemma evalFormula_ifp {Δ Γ} (I : PredAssign A Δ) (w : List VarSort)
    (step : FPOrdFormula sig (w :: Δ) (w ++ Γ))
    (ts : ∀ i : Fin w.length, FPOrdTerm sig Δ Γ (w[i])) (v : Tuple A Γ) :
    evalFormula A I (.ifp w step ts) v ↔
      ifpIter (fun X a ↦ evalFormula A (PredAssign.cons X I) step (appendTuple a v))
        (Fintype.card (Tuple A w)) (fun i ↦ evalTerm A I (ts i) v) := by rfl
@[simp] lemma evalFormula_ord {Δ Γ} (I : PredAssign A Δ) (wp wt : List VarSort)
    (φ : FPOrdFormula sig Δ ((wp ++ (wt ++ wt)) ++ Γ))
    (ts : Fin (2 * wt.length) → FPOrdTerm sig Δ Γ .numb) (v : Tuple A Γ) :
    evalFormula A I (.ord wp wt φ ts) v ↔
      Nat.testBit (Nat.card (groupSpan (wp := wp) (wt := wt)
          (fun pst ↦ evalFormula A I φ (appendTuple pst v))))
        (tupleVal (Fintype.card A) (fun i ↦ numbFin (evalTerm A I (ts i) v))) = true := by rfl

end EvalSimp

/-! ### Syntactic Fragments `FO`, `FP`, `FPC` and Derived Connectives -/

mutual
  /-- Syntactic fragment predicate on terms parameterized by `allowIfp` and `allowCount`. -/
  @[expose] def IsFragTerm (allowIfp allowCount : Bool) {sig : TypedRelSig.{v}}
      {Δ : List (List VarSort)} {Γ : List VarSort} {s : VarSort} :
      FPOrdTerm sig Δ Γ s → Prop
    | .var _ => True
    | .count φ => allowCount = true ∧ IsFragFormula allowIfp allowCount φ

  /-- Syntactic fragment predicate on formulas parameterized by `allowIfp` and `allowCount`. -/
  @[expose] def IsFragFormula (allowIfp allowCount : Bool) {sig : TypedRelSig.{v}}
      {Δ : List (List VarSort)} {Γ : List VarSort} :
      FPOrdFormula sig Δ Γ → Prop
    | .falsum => True
    | .eq t₁ t₂ => IsFragTerm allowIfp allowCount t₁ ∧ IsFragTerm allowIfp allowCount t₂
    | .leNumb t₁ t₂ => IsFragTerm allowIfp allowCount t₁ ∧ IsFragTerm allowIfp allowCount t₂
    | .rel _ ts => ∀ i, IsFragTerm allowIfp allowCount (ts i)
    | .predVar _ ts => ∀ i, IsFragTerm allowIfp allowCount (ts i)
    | .not φ => IsFragFormula allowIfp allowCount φ
    | .and φ₁ φ₂ => IsFragFormula allowIfp allowCount φ₁ ∧ IsFragFormula allowIfp allowCount φ₂
    | .or φ₁ φ₂ => IsFragFormula allowIfp allowCount φ₁ ∧ IsFragFormula allowIfp allowCount φ₂
    | .imp φ₁ φ₂ => IsFragFormula allowIfp allowCount φ₁ ∧ IsFragFormula allowIfp allowCount φ₂
    | .all _ φ => IsFragFormula allowIfp allowCount φ
    | .ex _ φ => IsFragFormula allowIfp allowCount φ
    | .ifp _ step ts =>
      allowIfp = true ∧ IsFragFormula allowIfp allowCount step ∧
        ∀ i, IsFragTerm allowIfp allowCount (ts i)
    | .ord _ _ _ _ => False
end

mutual
  lemma isFragTerm_mono {a₁ a₂ b₁ b₂ : Bool} (h₁ : a₁ = true → b₁ = true)
      (h₂ : a₂ = true → b₂ = true) {sig : TypedRelSig.{v}} {Δ Γ s}
      (t : FPOrdTerm sig Δ Γ s) (ht : IsFragTerm a₁ a₂ t) : IsFragTerm b₁ b₂ t := by
    match t with
    | .var _ => trivial
    | .count φ => exact ⟨h₂ ht.1, isFragFormula_mono h₁ h₂ φ ht.2⟩
  termination_by structural t

  lemma isFragFormula_mono {a₁ a₂ b₁ b₂ : Bool} (h₁ : a₁ = true → b₁ = true)
      (h₂ : a₂ = true → b₂ = true) {sig : TypedRelSig.{v}} {Δ Γ}
      (φ : FPOrdFormula sig Δ Γ) (hφ : IsFragFormula a₁ a₂ φ) : IsFragFormula b₁ b₂ φ := by
    match φ with
    | .falsum => trivial
    | .eq t₁ t₂ => exact ⟨isFragTerm_mono h₁ h₂ t₁ hφ.1, isFragTerm_mono h₁ h₂ t₂ hφ.2⟩
    | .leNumb t₁ t₂ => exact ⟨isFragTerm_mono h₁ h₂ t₁ hφ.1, isFragTerm_mono h₁ h₂ t₂ hφ.2⟩
    | .rel _ ts => exact fun i ↦ isFragTerm_mono h₁ h₂ (ts i) (hφ i)
    | .predVar _ ts => exact fun i ↦ isFragTerm_mono h₁ h₂ (ts i) (hφ i)
    | .not φ => exact isFragFormula_mono h₁ h₂ φ hφ
    | .and φ₁ φ₂ => exact ⟨isFragFormula_mono h₁ h₂ φ₁ hφ.1, isFragFormula_mono h₁ h₂ φ₂ hφ.2⟩
    | .or φ₁ φ₂ => exact ⟨isFragFormula_mono h₁ h₂ φ₁ hφ.1, isFragFormula_mono h₁ h₂ φ₂ hφ.2⟩
    | .imp φ₁ φ₂ => exact ⟨isFragFormula_mono h₁ h₂ φ₁ hφ.1, isFragFormula_mono h₁ h₂ φ₂ hφ.2⟩
    | .all _ φ => exact isFragFormula_mono h₁ h₂ φ hφ
    | .ex _ φ => exact isFragFormula_mono h₁ h₂ φ hφ
    | .ifp _ step ts =>
      exact ⟨h₁ hφ.1, isFragFormula_mono h₁ h₂ step hφ.2.1,
        fun i ↦ isFragTerm_mono h₁ h₂ (ts i) (hφ.2.2 i)⟩
    | .ord _ _ _ _ => exact False.elim hφ
  termination_by structural φ
end

/-- Formula predicate for the `FO` fragment (no `count`, `ifp`, or `ord`). -/
@[expose] def IsFO {sig : TypedRelSig.{v}} {Δ : List (List VarSort)} {Γ : List VarSort}
    (φ : FPOrdFormula sig Δ Γ) : Prop := IsFragFormula false false φ
/-- Formula predicate for the `FP` fragment (no `count` or `ord`). -/
@[expose] def IsFP {sig : TypedRelSig.{v}} {Δ : List (List VarSort)} {Γ : List VarSort}
    (φ : FPOrdFormula sig Δ Γ) : Prop := IsFragFormula true false φ
/-- Formula predicate for the `FPC` fragment (no `ord`). -/
@[expose] def IsFPC {sig : TypedRelSig.{v}} {Δ : List (List VarSort)} {Γ : List VarSort}
    (φ : FPOrdFormula sig Δ Γ) : Prop := IsFragFormula true true φ

lemma IsFO.toIsFP {sig : TypedRelSig.{v}} {Δ Γ} {φ : FPOrdFormula sig Δ Γ} (h : IsFO φ) :
    IsFP φ := isFragFormula_mono (fun h ↦ by cases h) id φ h
lemma IsFP.toIsFPC {sig : TypedRelSig.{v}} {Δ Γ} {φ : FPOrdFormula sig Δ Γ} (h : IsFP φ) :
    IsFPC φ := isFragFormula_mono id (fun h ↦ by cases h) φ h
lemma IsFO.toIsFPC {sig : TypedRelSig.{v}} {Δ Γ} {φ : FPOrdFormula sig Δ Γ} (h : IsFO φ) :
    IsFPC φ := h.toIsFP.toIsFPC

section Derived
variable {sig : TypedRelSig.{v}} {Δ : List (List VarSort)} {Γ : List VarSort}
/-- Derived truth formula `⊤`. -/
@[expose] def topFormula : FPOrdFormula sig Δ Γ := .not .falsum
/-- Derived inequality `t₁ ≠ t₂`. -/
@[expose] def neFormula {s : VarSort} (t₁ t₂ : FPOrdTerm sig Δ Γ s) : FPOrdFormula sig Δ Γ :=
  .not (.eq t₁ t₂)
/-- Derived strict numerical order `t₁ < t₂`. -/
@[expose] def ltNumb (t₁ t₂ : FPOrdTerm sig Δ Γ .numb) : FPOrdFormula sig Δ Γ :=
  .and (.leNumb t₁ t₂) (neFormula t₁ t₂)
/-- Derived biconditional `φ₁ ↔ φ₂`. -/
@[expose] def iffFormula (φ₁ φ₂ : FPOrdFormula sig Δ Γ) : FPOrdFormula sig Δ Γ :=
  .and (.imp φ₁ φ₂) (.imp φ₂ φ₁)

/-- Finite conjunction of a list of formulas. -/
@[expose] def conjList : List (FPOrdFormula sig Δ Γ) → FPOrdFormula sig Δ Γ
  | [] => topFormula
  | φ :: rest => .and φ (conjList rest)

/-- Finite disjunction of a list of formulas. -/
@[expose] def disjList : List (FPOrdFormula sig Δ Γ) → FPOrdFormula sig Δ Γ
  | [] => .falsum
  | φ :: rest => .or φ (disjList rest)

/-- Universal quantification over a tuple of variables of typeword `w`. -/
@[expose] def allTuple : ∀ (w : List VarSort), FPOrdFormula sig Δ (w ++ Γ) → FPOrdFormula sig Δ Γ
  | [], φ => φ
  | s :: ws, φ => allTuple ws (.all s φ)

/-- Existential quantification over a tuple of variables of typeword `w`. -/
@[expose] def exTuple : ∀ (w : List VarSort), FPOrdFormula sig Δ (w ++ Γ) → FPOrdFormula sig Δ Γ
  | [], φ => φ
  | s :: ws, φ => exTuple ws (.ex s φ)

end Derived

section DerivedEval

variable {sig : TypedRelSig.{v}} (A : Type u) [Fintype A] [TypedStructure sig A]

@[simp] lemma evalFormula_top {Δ Γ} (I : PredAssign A Δ) (v : Tuple A Γ) :
    evalFormula A I (topFormula (sig := sig)) v ↔ True := by simp [topFormula]

@[simp] lemma evalFormula_ne {Δ Γ s} (I : PredAssign A Δ) (t₁ t₂ : FPOrdTerm sig Δ Γ s)
    (v : Tuple A Γ) :
    evalFormula A I (neFormula t₁ t₂) v ↔ evalTerm A I t₁ v ≠ evalTerm A I t₂ v := by rfl

lemma evalFormula_ltNumb {Δ Γ} (I : PredAssign A Δ) (t₁ t₂ : FPOrdTerm sig Δ Γ .numb)
    (v : Tuple A Γ) : evalFormula A I (ltNumb t₁ t₂) v ↔
      (numbFin (evalTerm A I t₁ v)).val < (numbFin (evalTerm A I t₂ v)).val := by
  simp only [ltNumb, evalFormula_and, evalFormula_leNumb, evalFormula_ne]
  exact ⟨fun ⟨hle, hne⟩ ↦ Nat.lt_of_le_of_ne hle fun hv ↦ hne (numbFin_injective (Fin.ext hv)),
    fun hlt ↦ ⟨Nat.le_of_lt hlt, fun heq ↦
      Nat.ne_of_lt hlt (congrArg (fun x ↦ (numbFin x).val) heq)⟩⟩

@[simp] lemma evalFormula_iff {Δ Γ} (I : PredAssign A Δ) (φ₁ φ₂ : FPOrdFormula sig Δ Γ)
    (v : Tuple A Γ) :
    evalFormula A I (iffFormula φ₁ φ₂) v ↔ (evalFormula A I φ₁ v ↔ evalFormula A I φ₂ v) := by
  simp [iffFormula, iff_iff_implies_and_implies]

lemma evalFormula_conjList {Δ Γ} (I : PredAssign A Δ) (φs : List (FPOrdFormula sig Δ Γ))
    (v : Tuple A Γ) : evalFormula A I (conjList φs) v ↔ ∀ φ ∈ φs, evalFormula A I φ v := by
  induction φs with | nil => simp [conjList] | cons _ _ ih => simp [conjList, ih]

lemma evalFormula_disjList {Δ Γ} (I : PredAssign A Δ) (φs : List (FPOrdFormula sig Δ Γ))
    (v : Tuple A Γ) : evalFormula A I (disjList φs) v ↔ ∃ φ ∈ φs, evalFormula A I φ v := by
  induction φs with | nil => simp [disjList] | cons _ _ ih => simp [disjList, ih]

lemma evalFormula_allTuple {Δ Γ} (I : PredAssign A Δ) :
    ∀ (w : List VarSort) (φ : FPOrdFormula sig Δ (w ++ Γ)) (v : Tuple A Γ),
      evalFormula A I (allTuple w φ) v ↔ ∀ x : Tuple A w, evalFormula A I φ (appendTuple x v)
  | [], φ, v => by
    simp only [allTuple]
    exact ⟨fun h x ↦ by simpa [appendTuple_nil_left x v] using h,
      fun h ↦ by simpa [appendTuple_nil_left nilTuple v] using h nilTuple⟩
  | s :: ws, φ, v => by
    rw [allTuple, evalFormula_allTuple I ws (.all s φ) v]; simp only [evalFormula_all]
    refine ⟨fun h x ↦ ?_, fun h y a ↦ by rw [consTuple_appendTuple]; exact h (consTuple a y)⟩
    let a : SortVal A s := x ⟨0, Nat.succ_pos _⟩; let y : Tuple A ws := fun i ↦ x i.succ
    have hx : x = consTuple a y := by ext ⟨i, hi⟩; cases i <;> rfl
    rw [hx, ← consTuple_appendTuple a y v]; exact h y a

lemma evalFormula_exTuple {Δ Γ} (I : PredAssign A Δ) :
    ∀ (w : List VarSort) (φ : FPOrdFormula sig Δ (w ++ Γ)) (v : Tuple A Γ),
      evalFormula A I (exTuple w φ) v ↔ ∃ x : Tuple A w, evalFormula A I φ (appendTuple x v)
  | [], φ, v => by
    simp only [exTuple]
    exact ⟨fun h ↦ ⟨nilTuple, by simpa [appendTuple_nil_left nilTuple v] using h⟩,
      fun ⟨x, hx⟩ ↦ by simpa [appendTuple_nil_left x v] using hx⟩
  | s :: ws, φ, v => by
    rw [exTuple, evalFormula_exTuple I ws (.ex s φ) v]; simp only [evalFormula_ex]
    refine ⟨fun ⟨y, a, h⟩ ↦ ⟨consTuple a y, by rw [← consTuple_appendTuple]; exact h⟩, ?_⟩
    rintro ⟨x, h⟩
    let a : SortVal A s := x ⟨0, Nat.succ_pos _⟩; let y : Tuple A ws := fun i ↦ x i.succ
    refine ⟨y, a, ?_⟩
    rw [consTuple_appendTuple a y v]
    have hx : consTuple a y = x := by ext ⟨i, hi⟩; cases i <;> rfl
    simpa [hx] using h

end DerivedEval

/-- `FO` formula over `[.numb]` asserting that the numerical variable equals `0` (`∀ y, μ ≤ y`). -/
def zeroNumb {sig : TypedRelSig.{v}} {Δ : List (List VarSort)} : FPOrdFormula sig Δ [.numb] :=
  .all .numb (.leNumb (.var ⟨1, by decide⟩) (.var ⟨0, by decide⟩))

lemma zeroNumb_isFO {sig : TypedRelSig.{v}} {Δ : List (List VarSort)} :
    IsFO (zeroNumb (sig := sig) (Δ := Δ)) := ⟨trivial, trivial⟩

lemma evalFormula_zeroNumb {sig : TypedRelSig.{v}} (A : Type u) [Fintype A]
    [TypedStructure sig A] {Δ} (I : PredAssign A Δ) (v : Tuple A [.numb]) :
    evalFormula A I (zeroNumb (sig := sig)) v ↔ (numbFin (v ⟨0, by decide⟩)).val = 0 := by
  simp only [zeroNumb, evalFormula_all, evalFormula_leNumb, evalTerm_var]
  refine ⟨fun h ↦ ?_, fun h a ↦ by simp only [consTuple, h]; exact Nat.zero_le _⟩
  have h0 := h (mkNumb ⟨0, Nat.succ_pos _⟩)
  simp only [consTuple, numbFin_mkNumb] at h0; omega

/-! ### Isomorphism Invariance and `TypedLogic` Instances -/

private lemma natCard_groupSpan_equiv {A : Type u} {B : Type u'} [Fintype A] [Fintype B]
    {wp wt : List VarSort} (f : A ≃ B)
    {R_A : Tuple A (wp ++ (wt ++ wt)) → Prop} {R_B : Tuple B (wp ++ (wt ++ wt)) → Prop}
    (hR : ∀ pst, R_B (mapTuple f pst) ↔ R_A pst) :
    Nat.card (groupSpan R_B) = Nat.card (groupSpan R_A) := by
  let eT : Tuple A wt ≃ Tuple B wt := mapTuple f
  let Ψ : Equiv.Perm (Tuple A wt) ≃* Equiv.Perm (Tuple B wt) :=
    { toEquiv := Equiv.permCongr eT
      map_mul' := fun σ τ ↦ by ext x; simp [Equiv.permCongr_apply] }
  have himg : Ψ '' definedPermSet R_A = definedPermSet R_B := by
    ext τ; simp only [Set.mem_image, mem_definedPermSet_iff]
    constructor
    · rintro ⟨σ, ⟨p, hp⟩, rfl⟩
      refine ⟨mapTuple f p, fun s t ↦ ?_⟩
      dsimp only
      have hst : appendTuple (mapTuple f p) (appendTuple s t) =
          mapTuple f (appendTuple p (appendTuple (eT.symm s) (eT.symm t))) := by
        simp [mapTuple_append, eT]
      have hp' := hp (eT.symm s) (eT.symm t); dsimp only at hp'
      rw [hst, hR, hp']
      change σ (eT.symm s) = eT.symm t ↔ eT (σ (eT.symm s)) = t
      exact ⟨fun h ↦ by rw [h, eT.apply_symm_apply], fun h ↦ by rw [← h, eT.symm_apply_apply]⟩
    · rintro ⟨p, hp⟩
      refine ⟨Ψ.symm τ, ⟨(mapTuple f).symm p, fun s t ↦ ?_⟩, Ψ.apply_symm_apply τ⟩
      dsimp only
      have hst : mapTuple f (appendTuple ((mapTuple f).symm p) (appendTuple s t)) =
          appendTuple p (appendTuple (eT s) (eT t)) := by
        simp [mapTuple_append, eT]
      have hp' := hp (eT s) (eT t); dsimp only at hp'
      rw [← hR, hst, hp']
      change τ (eT s) = eT t ↔ eT.symm (τ (eT s)) = t
      exact ⟨fun h ↦ by rw [h, eT.symm_apply_apply], fun h ↦ by rw [← h, eT.apply_symm_apply]⟩
  have hmap : Subgroup.map Ψ.toMonoidHom (groupSpan R_A) = groupSpan R_B := by
    rw [groupSpan_def, groupSpan_def, MonoidHom.map_closure]; exact congrArg Subgroup.closure himg
  rw [← hmap]
  exact Nat.card_congr (Subgroup.equivMapOfInjective (groupSpan R_A) Ψ.toMonoidHom Ψ.injective).symm

mutual
  /-- Isomorphism invariance of term evaluation (`prelim.tex:63`). -/
  theorem evalTerm_equiv {sig : TypedRelSig.{v}} {A : Type u} {B : Type u'}
      [Fintype A] [Fintype B] [TypedStructure sig A] [TypedStructure sig B]
      (e : TypedEquiv sig A B) {Δ : List (List VarSort)} {Γ : List VarSort} {s : VarSort}
      (I : PredAssign A Δ) (t : FPOrdTerm sig Δ Γ s) (v : Tuple A Γ) :
      evalTerm B (mapPredAssign e.toEquiv I) t (mapTuple e.toEquiv v) =
        mapSortVal e.toEquiv s (evalTerm A I t v) := by
    match t with
    | .var i => simp [mapTuple_apply]
    | .count φ =>
      classical
      apply numbFin_injective; ext
      rw [numbFin_mapSortVal, evalTerm_count, evalTerm_count]
      refine (Finset.card_bij (fun a _ ↦ e.toEquiv a) ?_ ?_ ?_).symm
      · intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
        let a' : SortVal A .elem := a
        have hcons : consTuple (s := .elem) (e.toEquiv a) (mapTuple e.toEquiv v) =
            mapTuple e.toEquiv (consTuple a' v) := (mapTuple_consTuple e.toEquiv a' v).symm
        rw [hcons]; exact (evalFormula_equiv e I φ (consTuple a' v)).mpr ha
      · intro _ _ _ _ h; exact e.toEquiv.injective h
      · intro b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
        refine ⟨e.toEquiv.symm b, ?_, e.toEquiv.apply_symm_apply b⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        let a' : SortVal A .elem := e.toEquiv.symm b
        have hcons : consTuple (s := .elem) b (mapTuple e.toEquiv v) =
            mapTuple e.toEquiv (consTuple a' v) := by
          rw [mapTuple_consTuple e.toEquiv a' v]; congr 1; exact (e.toEquiv.apply_symm_apply b).symm
        rw [hcons] at hb; exact (evalFormula_equiv e I φ (consTuple a' v)).mp hb
  termination_by structural t

  /-- Isomorphism invariance of `FP + ord` formula evaluation (`prelim.tex:63`). -/
  theorem evalFormula_equiv {sig : TypedRelSig.{v}} {A : Type u} {B : Type u'}
      [Fintype A] [Fintype B] [TypedStructure sig A] [TypedStructure sig B]
      (e : TypedEquiv sig A B) {Δ : List (List VarSort)} {Γ : List VarSort}
      (I : PredAssign A Δ) (φ : FPOrdFormula sig Δ Γ) (v : Tuple A Γ) :
      evalFormula B (mapPredAssign e.toEquiv I) φ (mapTuple e.toEquiv v) ↔
        evalFormula A I φ v := by
    match φ with
    | .falsum => exact Iff.rfl
    | .eq t₁ t₂ =>
      simp only [evalFormula_eq, evalTerm_equiv e I t₁ v, evalTerm_equiv e I t₂ v]
      exact (mapSortVal e.toEquiv _).injective.eq_iff
    | .leNumb t₁ t₂ =>
      simp only [evalFormula_leNumb, evalTerm_equiv e I t₁ v, evalTerm_equiv e I t₂ v,
        numbFin_mapSortVal]
    | .rel R ts =>
      simp only [evalFormula_rel]
      have hts : (fun i ↦ evalTerm B (mapPredAssign e.toEquiv I) (ts i) (mapTuple e.toEquiv v)) =
          mapTuple e.toEquiv (fun i ↦ evalTerm A I (ts i) v) := by
        ext i; exact evalTerm_equiv e I (ts i) v
      rw [hts]; exact e.map_rel R _
    | .predVar j ts =>
      simp only [evalFormula_predVar]
      have hts : (fun i ↦ evalTerm B (mapPredAssign e.toEquiv I) (ts i) (mapTuple e.toEquiv v)) =
          mapTuple e.toEquiv (fun i ↦ evalTerm A I (ts i) v) := by
        ext i; exact evalTerm_equiv e I (ts i) v
      rw [hts]; exact mapPredAssign_apply e.toEquiv I j _
    | .not φ => exact not_congr (evalFormula_equiv e I φ v)
    | .and φ₁ φ₂ => exact and_congr (evalFormula_equiv e I φ₁ v) (evalFormula_equiv e I φ₂ v)
    | .or φ₁ φ₂ => exact or_congr (evalFormula_equiv e I φ₁ v) (evalFormula_equiv e I φ₂ v)
    | .imp φ₁ φ₂ => exact imp_congr (evalFormula_equiv e I φ₁ v) (evalFormula_equiv e I φ₂ v)
    | .all s φ =>
      simp only [evalFormula_all]
      refine (Equiv.forall_congr (mapSortVal e.toEquiv s) fun a ↦ ?_).symm
      rw [← mapTuple_consTuple]; exact (evalFormula_equiv e I φ (consTuple a v)).symm
    | .ex s φ =>
      simp only [evalFormula_ex]
      refine (Equiv.exists_congr (mapSortVal e.toEquiv s) fun a ↦ ?_).symm
      rw [← mapTuple_consTuple]; exact (evalFormula_equiv e I φ (consTuple a v)).symm
    | .ifp w step ts =>
      simp only [evalFormula_ifp]
      have hcard : Fintype.card (Tuple B w) = Fintype.card (Tuple A w) :=
        (Fintype.card_congr (mapTuple e.toEquiv)).symm
      have hts : (fun i ↦ evalTerm B (mapPredAssign e.toEquiv I) (ts i) (mapTuple e.toEquiv v)) =
          mapTuple e.toEquiv (fun i ↦ evalTerm A I (ts i) v) := by
        ext i; exact evalTerm_equiv e I (ts i) v
      rw [hcard, hts]
      refine ifpIter_equiv (mapTuple e.toEquiv) _ _ ?_ _ _
      intro X Y hXY a
      have hY : Y = fun y ↦ X ((mapTuple e.toEquiv).symm y) :=
        funext fun y ↦ propext (by simpa using hXY ((mapTuple e.toEquiv).symm y))
      rw [hY, ← mapPredAssign_cons, ← mapTuple_append]
      exact evalFormula_equiv e (PredAssign.cons X I) step (appendTuple a v)
    | .ord wp wt φ ts =>
      simp only [evalFormula_ord]
      have hord : Nat.card (groupSpan (wp := wp) (wt := wt)
            (fun pst ↦ evalFormula B (mapPredAssign e.toEquiv I) φ
              (appendTuple pst (mapTuple e.toEquiv v)))) =
          Nat.card (groupSpan (wp := wp) (wt := wt)
            (fun pst ↦ evalFormula A I φ (appendTuple pst v))) := by
        refine natCard_groupSpan_equiv e.toEquiv fun pst ↦ ?_
        rw [← mapTuple_append]; exact evalFormula_equiv e I φ (appendTuple pst v)
      have hpos : tupleVal (Fintype.card B)
            (fun i ↦ numbFin (evalTerm B (mapPredAssign e.toEquiv I) (ts i)
              (mapTuple e.toEquiv v))) =
          tupleVal (Fintype.card A) (fun i ↦ numbFin (evalTerm A I (ts i) v)) := by
        simp only [tupleVal, (Fintype.card_congr e.toEquiv).symm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [evalTerm_equiv e I (ts i) v, numbFin_mapSortVal]
      rw [hord, hpos]
  termination_by structural φ
end

/-- Containment `ℒ₁ ≤ ℒ₂` between typed logics (`prelim.tex:13`): every query definable in `ℒ₁`
is definable in `ℒ₂`. -/
def LogicLe (ℒ₁ : TypedLogic.{v, u, s₁}) (ℒ₂ : TypedLogic.{v, u, s₂}) : Prop :=
  ∀ {sig : TypedRelSig.{v}} {w : List VarSort} (φ : ℒ₁.Formula sig w),
    ∃ ψ : ℒ₂.Formula sig w,
      ∀ (A : Type u) [Fintype A] [TypedStructure sig A] (xs : Tuple A w),
        ℒ₂.Realize A ψ xs ↔ ℒ₁.Realize A φ xs

lemma LogicLe.refl (ℒ : TypedLogic.{v, u, s₁}) : LogicLe ℒ ℒ := fun φ ↦ ⟨φ, fun _ _ _ _ ↦ Iff.rfl⟩

lemma LogicLe.trans {ℒ₁ : TypedLogic.{v, u, s₁}} {ℒ₂ : TypedLogic.{v, u, s₂}}
    {ℒ₃ : TypedLogic.{v, u, s₃}} (h₁₂ : LogicLe ℒ₁ ℒ₂) (h₂₃ : LogicLe ℒ₂ ℒ₃) :
    LogicLe ℒ₁ ℒ₃ := by
  intro sig w φ; obtain ⟨ψ, hψ⟩ := h₁₂ φ; obtain ⟨χ, hχ⟩ := h₂₃ ψ
  exact ⟨χ, fun A _ _ xs ↦ (hχ A xs).trans (hψ A xs)⟩

/-- First-order logic `FO` as an isomorphism-invariant `TypedLogic` (`prelim.tex:21`). -/
@[expose] noncomputable def foLogic : TypedLogic.{v, u, v} where
  Formula sig w := { φ : FPOrdFormula sig [] w // IsFO φ }
  realizeSet := fun A _ _ φ ↦ {xs | evalFormula A PredAssign.nil φ.1 xs}
  realize_equiv := fun e φ xs ↦ by
    simpa [mapPredAssign_nil] using evalFormula_equiv e PredAssign.nil φ.1 xs

/-- Inflationary fixed-point logic `FP` as an isomorphism-invariant `TypedLogic`
(`prelim.tex:22-23`). -/
@[expose] noncomputable def fpLogic : TypedLogic.{v, u, v} where
  Formula sig w := { φ : FPOrdFormula sig [] w // IsFP φ }
  realizeSet := fun A _ _ φ ↦ {xs | evalFormula A PredAssign.nil φ.1 xs}
  realize_equiv := fun e φ xs ↦ by
    simpa [mapPredAssign_nil] using evalFormula_equiv e PredAssign.nil φ.1 xs

/-- Fixed-point logic with counting `FPC` as an isomorphism-invariant `TypedLogic`
(`prelim.tex:26`). -/
@[expose] noncomputable def fpcLogic : TypedLogic.{v, u, v} where
  Formula sig w := { φ : FPOrdFormula sig [] w // IsFPC φ }
  realizeSet := fun A _ _ φ ↦ {xs | evalFormula A PredAssign.nil φ.1 xs}
  realize_equiv := fun e φ xs ↦ by
    simpa [mapPredAssign_nil] using evalFormula_equiv e PredAssign.nil φ.1 xs

/-- Group Order Logic `FP + ord` as an isomorphism-invariant `TypedLogic`
(`prelim.tex:74, 92-97`). -/
@[expose] noncomputable def fpOrdLogic : TypedLogic.{v, u, v} where
  Formula sig w := FPOrdFormula sig [] w
  realizeSet := fun A _ _ φ ↦ {xs | evalFormula A PredAssign.nil φ xs}
  realize_equiv := fun e φ xs ↦ by
    simpa [mapPredAssign_nil] using evalFormula_equiv e PredAssign.nil φ xs

theorem foLogic_le_fpLogic : LogicLe foLogic.{v, u} fpLogic.{v, u} :=
  fun φ ↦ ⟨⟨φ.1, φ.2.toIsFP⟩, fun _ _ _ _ ↦ Iff.rfl⟩

theorem fpLogic_le_fpcLogic : LogicLe fpLogic.{v, u} fpcLogic.{v, u} :=
  fun φ ↦ ⟨⟨φ.1, φ.2.toIsFPC⟩, fun _ _ _ _ ↦ Iff.rfl⟩

theorem fpcLogic_le_fpOrdLogic : LogicLe fpcLogic.{v, u} fpOrdLogic.{v, u} :=
  fun φ ↦ ⟨φ.1, fun _ _ _ _ ↦ Iff.rfl⟩

/-! ### Variable Shifting and Second-Order Signature Lifting -/

/-- Lift a variable renaming under a single bound variable of sort `s`. -/
def renameVarCons {Γ Γ' : List VarSort} (s : VarSort)
    (ρ : Fin Γ.length → Fin Γ'.length) : Fin (s :: Γ).length → Fin (s :: Γ').length
  | ⟨0, _⟩ => ⟨0, Nat.succ_pos _⟩
  | ⟨k + 1, hk⟩ => (ρ ⟨k, Nat.lt_of_succ_lt_succ hk⟩).succ

lemma renameVarCons_sort {Γ Γ' : List VarSort} (s : VarSort)
    {ρ : Fin Γ.length → Fin Γ'.length} (hρ : ∀ i, Γ'[ρ i] = Γ[i]) :
    ∀ i : Fin (s :: Γ).length, (s :: Γ')[renameVarCons s ρ i] = (s :: Γ)[i]
  | ⟨0, _⟩ => rfl
  | ⟨k + 1, hk⟩ => hρ ⟨k, Nat.lt_of_succ_lt_succ hk⟩

/-- Lift a variable renaming under a tuple prefix of sort word `w`. -/
def renameVarAppend {Γ Γ' : List VarSort} (w : List VarSort)
    (ρ : Fin Γ.length → Fin Γ'.length) (i : Fin (w ++ Γ).length) : Fin (w ++ Γ').length :=
  if h : i.val < w.length then
    ⟨i.val, Nat.lt_of_lt_of_le h (by simp)⟩
  else
    have hi : i.val < w.length + Γ.length := by simpa [List.length_append] using i.isLt
    have hlt : i.val - w.length < Γ.length := by omega
    ⟨w.length + (ρ ⟨i.val - w.length, hlt⟩).val,
      Nat.lt_of_lt_of_eq (Nat.add_lt_add_left (ρ _).isLt w.length) (List.length_append.symm)⟩

lemma renameVarAppend_sort {Γ Γ' : List VarSort} (w : List VarSort)
    {ρ : Fin Γ.length → Fin Γ'.length} (hρ : ∀ i, Γ'[ρ i] = Γ[i])
    (i : Fin (w ++ Γ).length) : (w ++ Γ')[renameVarAppend w ρ i] = (w ++ Γ)[i] := by
  by_cases h : i.val < w.length
  · simp only [renameVarAppend, h, ↓reduceDIte]
    simp [List.getElem_append_left h]
  · have hle : w.length ≤ i.val := Nat.le_of_not_lt h
    have hi : i.val < w.length + Γ.length := by simpa [List.length_append] using i.isLt
    have hlt : i.val - w.length < Γ.length := by omega
    simp only [renameVarAppend, h, ↓reduceDIte]
    simpa [List.getElem_append_right (Nat.le_add_right _ _), List.getElem_append_right hle]
      using hρ ⟨i.val - w.length, hlt⟩

private lemma cast_appendTuple_renameVarAppend {A : Type u} [Fintype A]
    {w Γ Γ' : List VarSort} (ρ : Fin Γ.length → Fin Γ'.length) (hρ : ∀ i, Γ'[ρ i] = Γ[i])
    (a : Tuple A w) (v : Tuple A Γ) (v' : Tuple A Γ')
    (hv : ∀ i, cast (congrArg (SortVal A) (hρ i)) (v' (ρ i)) = v i)
    (i : Fin (w ++ Γ).length) :
    cast (congrArg (SortVal A) (renameVarAppend_sort w hρ i))
      (appendTuple a v' (renameVarAppend w ρ i)) = appendTuple a v i := by
  refine cast_sortVal_eq (renameVarAppend_sort w hρ i) ?_
  by_cases h : i.val < w.length
  · have hr : renameVarAppend w ρ i = ⟨i.val, Nat.lt_of_lt_of_le h (by simp)⟩ := by
      simp [renameVarAppend, h]
    refine (tuple_get_heq (appendTuple a v') (congrArg Fin.val hr)).trans ?_
    rw [appendTuple_apply_left a v' _ h, appendTuple_apply_left a v i h]
    exact (cast_heq _ _).trans (cast_heq _ _).symm
  · have hi : i.val < w.length + Γ.length := by simpa [List.length_append] using i.isLt
    have hlt : i.val - w.length < Γ.length := by omega
    have hnot : ¬ (w.length + (ρ ⟨i.val - w.length, hlt⟩).val < w.length) := by omega
    have hlt' : w.length + (ρ ⟨i.val - w.length, hlt⟩).val < (w ++ Γ').length :=
      Nat.lt_of_lt_of_eq (Nat.add_lt_add_left (ρ _).isLt w.length) (List.length_append.symm)
    have hr : renameVarAppend w ρ i = ⟨w.length + (ρ ⟨i.val - w.length, hlt⟩).val, hlt'⟩ := by
      simp [renameVarAppend, h]
    refine (tuple_get_heq (appendTuple a v') (congrArg Fin.val hr)).trans ?_
    rw [appendTuple_apply_right a v' _ hnot, appendTuple_apply_right a v i h]
    have hvi : HEq (v' (ρ ⟨i.val - w.length, hlt⟩)) (v ⟨i.val - w.length, hlt⟩) := by
      rw [← hv ⟨i.val - w.length, hlt⟩]; exact (cast_heq _ _).symm
    exact (cast_heq _ _).trans
      ((tuple_get_heq v' (Nat.add_sub_cancel_left _ _)).trans (hvi.trans (cast_heq _ _).symm))

mutual
  /-- Rename free first-order variables in a term along `ρ`. -/
  @[expose] def renameTerm {sig : TypedRelSig.{v}} {Δ : List (List VarSort)} {Γ Γ' : List VarSort}
      (ρ : Fin Γ.length → Fin Γ'.length) (hρ : ∀ i, Γ'[ρ i] = Γ[i]) {s : VarSort}
      (t : FPOrdTerm sig Δ Γ s) : FPOrdTerm sig Δ Γ' s :=
    match t with
    | .var i => hρ i ▸ .var (ρ i)
    | .count φ => .count (renameFormula (renameVarCons .elem ρ) (renameVarCons_sort .elem hρ) φ)
  termination_by structural t

  /-- Rename free first-order variables in a formula along `ρ`. -/
  @[expose] def renameFormula {sig : TypedRelSig.{v}} {Δ : List (List VarSort)}
      {Γ Γ' : List VarSort} (ρ : Fin Γ.length → Fin Γ'.length) (hρ : ∀ i, Γ'[ρ i] = Γ[i])
      (φ : FPOrdFormula sig Δ Γ) : FPOrdFormula sig Δ Γ' :=
    match φ with
    | .falsum => .falsum
    | .eq t₁ t₂ => .eq (renameTerm ρ hρ t₁) (renameTerm ρ hρ t₂)
    | .leNumb t₁ t₂ => .leNumb (renameTerm ρ hρ t₁) (renameTerm ρ hρ t₂)
    | .rel R ts => .rel R (fun i ↦ renameTerm ρ hρ (ts i))
    | .predVar j ts => .predVar j (fun i ↦ renameTerm ρ hρ (ts i))
    | .not φ => .not (renameFormula ρ hρ φ)
    | .and φ₁ φ₂ => .and (renameFormula ρ hρ φ₁) (renameFormula ρ hρ φ₂)
    | .or φ₁ φ₂ => .or (renameFormula ρ hρ φ₁) (renameFormula ρ hρ φ₂)
    | .imp φ₁ φ₂ => .imp (renameFormula ρ hρ φ₁) (renameFormula ρ hρ φ₂)
    | .all s φ => .all s (renameFormula (renameVarCons s ρ) (renameVarCons_sort s hρ) φ)
    | .ex s φ => .ex s (renameFormula (renameVarCons s ρ) (renameVarCons_sort s hρ) φ)
    | .ifp w step ts =>
      .ifp w (renameFormula (renameVarAppend w ρ) (renameVarAppend_sort w hρ) step)
        (fun i ↦ renameTerm ρ hρ (ts i))
    | .ord wp wt φ ts =>
      .ord wp wt (renameFormula (renameVarAppend (wp ++ (wt ++ wt)) ρ)
        (renameVarAppend_sort (wp ++ (wt ++ wt)) hρ) φ) (fun i ↦ renameTerm ρ hρ (ts i))
  termination_by structural φ
end

private lemma evalTerm_cast {sig : TypedRelSig.{v}} {A : Type u} [Fintype A] [TypedStructure sig A]
    {Δ Γ} {s s' : VarSort} (h : s = s') (I : PredAssign A Δ) (t : FPOrdTerm sig Δ Γ s)
    (v : Tuple A Γ) :
    evalTerm A I (h ▸ t) v = cast (congrArg (SortVal A) h) (evalTerm A I t v) := by subst h; rfl

mutual
  lemma evalTerm_rename {sig : TypedRelSig.{v}} (A : Type u) [Fintype A]
      [TypedStructure sig A] {Δ Γ Γ'} (I : PredAssign A Δ)
      (ρ : Fin Γ.length → Fin Γ'.length) (hρ : ∀ i, Γ'[ρ i] = Γ[i])
      (v : Tuple A Γ) (v' : Tuple A Γ')
      (hv : ∀ i, cast (congrArg (SortVal A) (hρ i)) (v' (ρ i)) = v i)
      {s : VarSort} (t : FPOrdTerm sig Δ Γ s) :
      evalTerm A I (renameTerm ρ hρ t) v' = evalTerm A I t v := by
    match t with
    | .var i => simp only [renameTerm, evalTerm_cast, evalTerm_var]; exact hv i
    | .count φ =>
      classical
      apply numbFin_injective; ext; simp only [renameTerm]; rw [evalTerm_count, evalTerm_count]
      congr 1; ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine evalFormula_rename A I (renameVarCons .elem ρ) (renameVarCons_sort .elem hρ)
        (consTuple a v) (consTuple a v') ?_ φ
      rintro ⟨k, hk⟩; cases k with | zero => rfl | succ k => exact hv ⟨k, Nat.lt_of_succ_lt_succ hk⟩
  termination_by structural t

  lemma evalFormula_rename {sig : TypedRelSig.{v}} (A : Type u) [Fintype A]
      [TypedStructure sig A] {Δ Γ Γ'} (I : PredAssign A Δ)
      (ρ : Fin Γ.length → Fin Γ'.length) (hρ : ∀ i, Γ'[ρ i] = Γ[i])
      (v : Tuple A Γ) (v' : Tuple A Γ')
      (hv : ∀ i, cast (congrArg (SortVal A) (hρ i)) (v' (ρ i)) = v i)
      (φ : FPOrdFormula sig Δ Γ) :
      evalFormula A I (renameFormula ρ hρ φ) v' ↔ evalFormula A I φ v := by
    match φ with
    | .falsum => exact Iff.rfl
    | .eq t₁ t₂ =>
      simp only [renameFormula, evalFormula_eq,
        evalTerm_rename A I ρ hρ v v' hv t₁, evalTerm_rename A I ρ hρ v v' hv t₂]
    | .leNumb t₁ t₂ =>
      simp only [renameFormula, evalFormula_leNumb,
        evalTerm_rename A I ρ hρ v v' hv t₁, evalTerm_rename A I ρ hρ v v' hv t₂]
    | .rel R ts =>
      simp only [renameFormula, evalFormula_rel]
      have hts : (fun i ↦ evalTerm A I (renameTerm ρ hρ (ts i)) v') =
          fun i ↦ evalTerm A I (ts i) v := funext fun i ↦ evalTerm_rename A I ρ hρ v v' hv (ts i)
      rw [hts]
    | .predVar j ts =>
      simp only [renameFormula, evalFormula_predVar]
      have hts : (fun i ↦ evalTerm A I (renameTerm ρ hρ (ts i)) v') =
          fun i ↦ evalTerm A I (ts i) v := funext fun i ↦ evalTerm_rename A I ρ hρ v v' hv (ts i)
      rw [hts]
    | .not φ => exact not_congr (evalFormula_rename A I ρ hρ v v' hv φ)
    | .and φ₁ φ₂ =>
      exact and_congr (evalFormula_rename A I ρ hρ v v' hv φ₁)
        (evalFormula_rename A I ρ hρ v v' hv φ₂)
    | .or φ₁ φ₂ =>
      exact or_congr (evalFormula_rename A I ρ hρ v v' hv φ₁)
        (evalFormula_rename A I ρ hρ v v' hv φ₂)
    | .imp φ₁ φ₂ =>
      exact imp_congr (evalFormula_rename A I ρ hρ v v' hv φ₁)
        (evalFormula_rename A I ρ hρ v v' hv φ₂)
    | .all s φ =>
      refine forall_congr' fun a ↦ evalFormula_rename A I _ _ (consTuple a v) (consTuple a v') ?_ φ
      rintro ⟨k, hk⟩; cases k with | zero => rfl | succ k => exact hv ⟨k, Nat.lt_of_succ_lt_succ hk⟩
    | .ex s φ =>
      refine exists_congr fun a ↦ evalFormula_rename A I _ _ (consTuple a v) (consTuple a v') ?_ φ
      rintro ⟨k, hk⟩; cases k with | zero => rfl | succ k => exact hv ⟨k, Nat.lt_of_succ_lt_succ hk⟩
    | .ifp w step ts =>
      simp only [renameFormula, evalFormula_ifp]
      have hts : (fun i ↦ evalTerm A I (renameTerm ρ hρ (ts i)) v') =
          fun i ↦ evalTerm A I (ts i) v := funext fun i ↦ evalTerm_rename A I ρ hρ v v' hv (ts i)
      rw [hts]
      refine ifpIter_equiv (Equiv.refl _) _ _ ?_ _ _
      intro X Y hXY a
      rw [show Y = X from funext fun x ↦ propext (hXY x)]
      exact evalFormula_rename A (PredAssign.cons X I) _ _ (appendTuple a v) (appendTuple a v')
        (cast_appendTuple_renameVarAppend ρ hρ a v v' hv) step
    | .ord wp wt φ ts =>
      simp only [renameFormula, evalFormula_ord]
      have hts : (fun i ↦ numbFin (evalTerm A I (renameTerm ρ hρ (ts i)) v')) =
          fun i ↦ numbFin (evalTerm A I (ts i) v) := by
        funext i; rw [evalTerm_rename A I ρ hρ v v' hv (ts i)]
      have hR : (fun pst ↦ evalFormula A I
            (renameFormula (renameVarAppend (wp ++ (wt ++ wt)) ρ)
              (renameVarAppend_sort (wp ++ (wt ++ wt)) hρ) φ) (appendTuple pst v')) =
          fun pst ↦ evalFormula A I φ (appendTuple pst v) :=
        funext fun pst ↦ propext (evalFormula_rename A I _ _ (appendTuple pst v)
          (appendTuple pst v') (cast_appendTuple_renameVarAppend ρ hρ pst v v' hv) φ)
      rw [hts, hR]
  termination_by structural φ
end

/-- Shift free variables of a formula by prepending a prefix `w` to the context `Γ`. -/
@[expose] def shiftFormula {sig : TypedRelSig.{v}} {Δ : List (List VarSort)} (w : List VarSort)
    {Γ : List VarSort} (φ : FPOrdFormula sig Δ Γ) : FPOrdFormula sig Δ (w ++ Γ) :=
  renameFormula (fun i ↦ ⟨w.length + i.val, by rw [List.length_append]; omega⟩)
    (fun i ↦ by simp [List.getElem_append_right (Nat.le_add_right _ _)]) φ

lemma evalFormula_shiftFormula {sig : TypedRelSig.{v}} (A : Type u) [Fintype A]
    [TypedStructure sig A] {Δ Γ} (I : PredAssign A Δ) (w : List VarSort)
    (φ : FPOrdFormula sig Δ Γ) (x : Tuple A w) (v : Tuple A Γ) :
    evalFormula A I (shiftFormula w φ) (appendTuple x v) ↔ evalFormula A I φ v := by
  refine evalFormula_rename A I _ _ v (appendTuple x v) (fun i ↦ ?_) φ
  refine cast_sortVal_eq (by simp [List.getElem_append_right (Nat.le_add_right _ _)]) ?_
  have hnot : ¬ (w.length + i.val < w.length) := by omega
  rw [appendTuple_apply_right x v _ hnot]
  exact (cast_heq _ _).trans (tuple_get_heq v (Nat.add_sub_cancel_left w.length i.val))

private def insertAt : ℕ → List VarSort → List (List VarSort) → List (List VarSort)
  | 0, w₀, Δ => w₀ :: Δ
  | _ + 1, w₀, [] => [w₀]
  | k + 1, w₀, w :: Δ => w :: insertAt k w₀ Δ
private def newPredIdx (w₀ : List VarSort) :
    ∀ (k : ℕ) (Δ : List (List VarSort)), Fin (insertAt k w₀ Δ).length
  | 0, _ => ⟨0, Nat.succ_pos _⟩
  | _ + 1, [] => ⟨0, Nat.succ_pos _⟩
  | k + 1, _ :: Δ => (newPredIdx w₀ k Δ).succ
private lemma newPredIdx_getElem (w₀ : List VarSort) :
    ∀ (k : ℕ) (Δ : List (List VarSort)), (insertAt k w₀ Δ)[newPredIdx w₀ k Δ] = w₀
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | k + 1, _ :: Δ => newPredIdx_getElem w₀ k Δ
private def liftPredIdx (w₀ : List VarSort) :
    ∀ (k : ℕ) (Δ : List (List VarSort)), Fin Δ.length → Fin (insertAt k w₀ Δ).length
  | 0, _, j => j.succ
  | _ + 1, [], j => j.elim0
  | _ + 1, _ :: _, ⟨0, _⟩ => ⟨0, Nat.succ_pos _⟩
  | k + 1, _ :: Δ, ⟨m + 1, hm⟩ => (liftPredIdx w₀ k Δ ⟨m, Nat.lt_of_succ_lt_succ hm⟩).succ
private lemma liftPredIdx_getElem (w₀ : List VarSort) :
    ∀ (k : ℕ) (Δ : List (List VarSort)) (j : Fin Δ.length),
      (insertAt k w₀ Δ)[liftPredIdx w₀ k Δ j] = Δ[j]
  | 0, _, _ => rfl
  | _ + 1, [], j => j.elim0
  | _ + 1, _ :: _, ⟨0, _⟩ => rfl
  | k + 1, _ :: Δ, ⟨m + 1, hm⟩ => liftPredIdx_getElem w₀ k Δ ⟨m, Nat.lt_of_succ_lt_succ hm⟩
private def insertPredAssign {A : Type u} [Fintype A] {w₀ : List VarSort} :
    ∀ (k : ℕ) {Δ : List (List VarSort)},
      (Tuple A w₀ → Prop) → PredAssign A Δ → PredAssign A (insertAt k w₀ Δ)
  | 0, _, X, I => PredAssign.cons X I
  | _ + 1, [], X, _ => PredAssign.cons X PredAssign.nil
  | k + 1, _ :: _, X, I =>
    PredAssign.cons (I ⟨0, Nat.succ_pos _⟩) (insertPredAssign k X (fun j ↦ I j.succ))
private lemma insertPredAssign_newPredIdx {A : Type u} [Fintype A] {w₀ : List VarSort} :
    ∀ (k : ℕ) (Δ : List (List VarSort)) (X : Tuple A w₀ → Prop) (I : PredAssign A Δ)
      (xs : Tuple A w₀),
      insertPredAssign k X I (newPredIdx w₀ k Δ)
        (cast (congrArg (Tuple A) (newPredIdx_getElem w₀ k Δ).symm) xs) ↔ X xs
  | 0, _, _, _, _ => Iff.rfl
  | _ + 1, [], _, _, _ => Iff.rfl
  | k + 1, _ :: Δ, X, I, xs => insertPredAssign_newPredIdx k Δ X (fun j ↦ I j.succ) xs
private lemma insertPredAssign_liftPredIdx {A : Type u} [Fintype A] {w₀ : List VarSort} :
    ∀ (k : ℕ) (Δ : List (List VarSort)) (X : Tuple A w₀ → Prop) (I : PredAssign A Δ)
      (j : Fin Δ.length) (xs : Tuple A (Δ[j])),
      insertPredAssign k X I (liftPredIdx w₀ k Δ j)
        (cast (congrArg (Tuple A) (liftPredIdx_getElem w₀ k Δ j).symm) xs) ↔ I j xs
  | 0, _, _, _, _, _ => Iff.rfl
  | _ + 1, [], _, _, j, _ => j.elim0
  | _ + 1, _ :: _, _, _, ⟨0, _⟩, _ => Iff.rfl
  | k + 1, _ :: Δ, X, I, ⟨m + 1, hm⟩, xs =>
    insertPredAssign_liftPredIdx k Δ X (fun j ↦ I j.succ) ⟨m, Nat.lt_of_succ_lt_succ hm⟩ xs
/-- Cast a typed tuple of terms along an equality `w = w'` of sort profiles. -/
def castTermTuple {sig : TypedRelSig.{v}} {Δ Γ} {w w' : List VarSort} (h : w = w')
    (ts : ∀ i : Fin w.length, FPOrdTerm sig Δ Γ (w[i])) :
    ∀ i : Fin w'.length, FPOrdTerm sig Δ Γ (w'[i]) := h ▸ ts
lemma evalTerm_castTermTuple {sig : TypedRelSig.{v}} {A : Type u} [Fintype A]
    [TypedStructure sig A] {Δ Γ} {w w' : List VarSort} (h : w = w') (I : PredAssign A Δ)
    (ts : ∀ i : Fin w.length, FPOrdTerm sig Δ Γ (w[i])) (v : Tuple A Γ) :
    (fun i ↦ evalTerm A I (castTermTuple h ts i) v) =
      cast (congrArg (Tuple A) h) (fun i ↦ evalTerm A I (ts i) v) := by subst h; rfl
lemma pred_castTermTuple {sig : TypedRelSig.{v}} {Δ Γ} {w w' : List VarSort}
    (P : ∀ {s}, FPOrdTerm sig Δ Γ s → Prop) (h : w = w')
    {ts : ∀ i : Fin w.length, FPOrdTerm sig Δ Γ (w[i])}
    (hts : ∀ i, P (ts i)) (i : Fin w'.length) : P (castTermTuple h ts i) := by subst h; exact hts i

mutual
  private def liftSigRelTermAux {sig : TypedRelSig.{v}} (w₀ : List VarSort) (k : ℕ)
      {Δ : List (List VarSort)} {Γ : List VarSort} {s : VarSort}
      (t : FPOrdTerm (sigExtendRel sig w₀) Δ Γ s) : FPOrdTerm sig (insertAt k w₀ Δ) Γ s :=
    match t with
    | .var i => .var i
    | .count φ => .count (liftSigRelFormulaAux w₀ k φ)
  termination_by structural t

  private def liftSigRelFormulaAux {sig : TypedRelSig.{v}} (w₀ : List VarSort) (k : ℕ)
      {Δ : List (List VarSort)} {Γ : List VarSort}
      (φ : FPOrdFormula (sigExtendRel sig w₀) Δ Γ) : FPOrdFormula sig (insertAt k w₀ Δ) Γ :=
    match φ with
    | .falsum => .falsum
    | .eq t₁ t₂ => .eq (liftSigRelTermAux w₀ k t₁) (liftSigRelTermAux w₀ k t₂)
    | .leNumb t₁ t₂ => .leNumb (liftSigRelTermAux w₀ k t₁) (liftSigRelTermAux w₀ k t₂)
    | .rel R ts =>
      match R with
      | .inl R₀ => .rel R₀ (fun i ↦ liftSigRelTermAux w₀ k (ts i))
      | .inr ⟨⟨hw⟩⟩ =>
        .predVar (newPredIdx w₀ k Δ) (castTermTuple (hw.trans (newPredIdx_getElem w₀ k Δ).symm)
          (fun i ↦ liftSigRelTermAux w₀ k (ts i)))
    | .predVar j ts =>
      .predVar (liftPredIdx w₀ k Δ j) (castTermTuple (liftPredIdx_getElem w₀ k Δ j).symm
        (fun i ↦ liftSigRelTermAux w₀ k (ts i)))
    | .not φ => .not (liftSigRelFormulaAux w₀ k φ)
    | .and φ₁ φ₂ => .and (liftSigRelFormulaAux w₀ k φ₁) (liftSigRelFormulaAux w₀ k φ₂)
    | .or φ₁ φ₂ => .or (liftSigRelFormulaAux w₀ k φ₁) (liftSigRelFormulaAux w₀ k φ₂)
    | .imp φ₁ φ₂ => .imp (liftSigRelFormulaAux w₀ k φ₁) (liftSigRelFormulaAux w₀ k φ₂)
    | .all s φ => .all s (liftSigRelFormulaAux w₀ k φ)
    | .ex s φ => .ex s (liftSigRelFormulaAux w₀ k φ)
    | .ifp w step ts =>
      .ifp w (liftSigRelFormulaAux w₀ (k + 1) step) (fun i ↦ liftSigRelTermAux w₀ k (ts i))
    | .ord wp wt φ ts =>
      .ord wp wt (liftSigRelFormulaAux w₀ k φ) (fun i ↦ liftSigRelTermAux w₀ k (ts i))
  termination_by structural φ
end

/-- Translate a formula over the extended signature `sigExtendRel sig w₀` into a formula over
`sig` with an extra second-order variable of type `w₀` at index `0`. -/
def liftSigRelFormula {sig : TypedRelSig.{v}} {w₀ : List VarSort}
    {Δ : List (List VarSort)} {Γ : List VarSort}
    (φ : FPOrdFormula (sigExtendRel sig w₀) Δ Γ) : FPOrdFormula sig (w₀ :: Δ) Γ :=
  liftSigRelFormulaAux w₀ 0 φ

mutual
  private lemma liftSigRelTermAux_isFrag {a₁ a₂ : Bool} {sig : TypedRelSig.{v}}
      {w₀ : List VarSort} {k : ℕ} {Δ Γ s} (t : FPOrdTerm (sigExtendRel sig w₀) Δ Γ s)
      (h : IsFragTerm a₁ a₂ t) : IsFragTerm a₁ a₂ (liftSigRelTermAux w₀ k t) := by
    match t with
    | .var _ => trivial
    | .count φ => exact ⟨h.1, liftSigRelFormulaAux_isFrag φ h.2⟩
  termination_by structural t

  private lemma liftSigRelFormulaAux_isFrag {a₁ a₂ : Bool} {sig : TypedRelSig.{v}}
      {w₀ : List VarSort} {k : ℕ} {Δ Γ} (φ : FPOrdFormula (sigExtendRel sig w₀) Δ Γ)
      (h : IsFragFormula a₁ a₂ φ) : IsFragFormula a₁ a₂ (liftSigRelFormulaAux w₀ k φ) := by
    match φ with
    | .falsum => trivial
    | .eq t₁ t₂ => exact ⟨liftSigRelTermAux_isFrag t₁ h.1, liftSigRelTermAux_isFrag t₂ h.2⟩
    | .leNumb t₁ t₂ => exact ⟨liftSigRelTermAux_isFrag t₁ h.1, liftSigRelTermAux_isFrag t₂ h.2⟩
    | .rel R ts =>
      cases R with
      | inl _ => exact fun i ↦ liftSigRelTermAux_isFrag (ts i) (h i)
      | inr r =>
        rcases r with ⟨⟨hw⟩⟩
        exact pred_castTermTuple (fun {_} t ↦ IsFragTerm a₁ a₂ t) _
          (fun i ↦ liftSigRelTermAux_isFrag (ts i) (h i))
    | .predVar _ ts =>
      exact pred_castTermTuple (fun {_} t ↦ IsFragTerm a₁ a₂ t) _
        (fun i ↦ liftSigRelTermAux_isFrag (ts i) (h i))
    | .not φ => exact liftSigRelFormulaAux_isFrag φ h
    | .and φ₁ φ₂ => exact ⟨liftSigRelFormulaAux_isFrag φ₁ h.1, liftSigRelFormulaAux_isFrag φ₂ h.2⟩
    | .or φ₁ φ₂ => exact ⟨liftSigRelFormulaAux_isFrag φ₁ h.1, liftSigRelFormulaAux_isFrag φ₂ h.2⟩
    | .imp φ₁ φ₂ => exact ⟨liftSigRelFormulaAux_isFrag φ₁ h.1, liftSigRelFormulaAux_isFrag φ₂ h.2⟩
    | .all _ φ => exact liftSigRelFormulaAux_isFrag φ h
    | .ex _ φ => exact liftSigRelFormulaAux_isFrag φ h
    | .ifp _ step ts =>
      exact ⟨h.1, liftSigRelFormulaAux_isFrag step h.2.1,
        fun i ↦ liftSigRelTermAux_isFrag (ts i) (h.2.2 i)⟩
    | .ord _ _ _ _ => exact False.elim h
  termination_by structural φ
end

lemma liftSigRelFormula_isFrag {a₁ a₂ : Bool} {sig : TypedRelSig.{v}} {w₀ : List VarSort} {Δ Γ}
    {φ : FPOrdFormula (sigExtendRel sig w₀) Δ Γ} (h : IsFragFormula a₁ a₂ φ) :
    IsFragFormula a₁ a₂ (liftSigRelFormula φ) := liftSigRelFormulaAux_isFrag φ h
lemma liftSigRelFormula_isFO {sig : TypedRelSig.{v}} {w₀ : List VarSort} {Δ Γ}
    {φ : FPOrdFormula (sigExtendRel sig w₀) Δ Γ} (h : IsFO φ) : IsFO (liftSigRelFormula φ) :=
  liftSigRelFormula_isFrag h
lemma liftSigRelFormula_isFP {sig : TypedRelSig.{v}} {w₀ : List VarSort} {Δ Γ}
    {φ : FPOrdFormula (sigExtendRel sig w₀) Δ Γ} (h : IsFP φ) : IsFP (liftSigRelFormula φ) :=
  liftSigRelFormula_isFrag h
lemma liftSigRelFormula_isFPC {sig : TypedRelSig.{v}} {w₀ : List VarSort} {Δ Γ}
    {φ : FPOrdFormula (sigExtendRel sig w₀) Δ Γ} (h : IsFPC φ) : IsFPC (liftSigRelFormula φ) :=
  liftSigRelFormula_isFrag h

mutual
  private lemma evalTerm_liftSigRelAux {sig : TypedRelSig.{v}} (A : Type u) [Fintype A]
      [TypedStructure sig A] {w₀ : List VarSort} (X : Tuple A w₀ → Prop) (k : ℕ)
      {Δ Γ s} (I : PredAssign A Δ) (t : FPOrdTerm (sigExtendRel sig w₀) Δ Γ s) (v : Tuple A Γ) :
      evalTerm A (insertPredAssign k X I) (liftSigRelTermAux w₀ k t) v =
        @evalTerm (sigExtendRel sig w₀) A _ (structExtendRel X) Δ Γ s I t v := by
    match t with
    | .var _ => rfl
    | .count φ =>
      classical
      apply numbFin_injective; ext; simp only [liftSigRelTermAux]
      rw [evalTerm_count, evalTerm_count]; congr 1; ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact evalFormula_liftSigRelAux A X k I φ (consTuple a v)
  termination_by structural t

  private lemma evalFormula_liftSigRelAux {sig : TypedRelSig.{v}} (A : Type u) [Fintype A]
      [TypedStructure sig A] {w₀ : List VarSort} (X : Tuple A w₀ → Prop) (k : ℕ)
      {Δ Γ} (I : PredAssign A Δ) (φ : FPOrdFormula (sigExtendRel sig w₀) Δ Γ) (v : Tuple A Γ) :
      evalFormula A (insertPredAssign k X I) (liftSigRelFormulaAux w₀ k φ) v ↔
        @evalFormula (sigExtendRel sig w₀) A _ (structExtendRel X) Δ Γ I φ v := by
    match φ with
    | .falsum => exact Iff.rfl
    | .eq t₁ t₂ =>
      simp only [liftSigRelFormulaAux, evalFormula_eq,
        evalTerm_liftSigRelAux A X k I t₁ v, evalTerm_liftSigRelAux A X k I t₂ v]
    | .leNumb t₁ t₂ =>
      simp only [liftSigRelFormulaAux, evalFormula_leNumb,
        evalTerm_liftSigRelAux A X k I t₁ v, evalTerm_liftSigRelAux A X k I t₂ v]
    | .rel (w := w) R ts =>
      have hts : (fun i ↦ evalTerm A (insertPredAssign k X I) (liftSigRelTermAux w₀ k (ts i)) v) =
          fun i ↦ @evalTerm (sigExtendRel sig w₀) A _ (structExtendRel X) Δ Γ _ I (ts i) v :=
        funext fun i ↦ evalTerm_liftSigRelAux A X k I (ts i) v
      cases R with
      | inl R₀ => simp only [liftSigRelFormulaAux, evalFormula_rel]; rw [hts]; rfl
      | inr r =>
        rcases r with ⟨⟨hw⟩⟩; subst w
        change insertPredAssign k X I (newPredIdx w₀ k Δ)
            (fun i ↦ evalTerm A (insertPredAssign k X I)
              (castTermTuple (rfl.trans (newPredIdx_getElem w₀ k Δ).symm)
                (fun i ↦ liftSigRelTermAux w₀ k (ts i)) i) v) ↔
          X (fun i ↦ @evalTerm (sigExtendRel sig w₀) A _ (structExtendRel X) Δ Γ _ I (ts i) v)
        rw [evalTerm_castTermTuple, hts]; exact insertPredAssign_newPredIdx k Δ X I _
    | .predVar j ts =>
      simp only [liftSigRelFormulaAux, evalFormula_predVar]; rw [evalTerm_castTermTuple]
      have hts : (fun i ↦ evalTerm A (insertPredAssign k X I) (liftSigRelTermAux w₀ k (ts i)) v) =
          fun i ↦ @evalTerm (sigExtendRel sig w₀) A _ (structExtendRel X) Δ Γ _ I (ts i) v :=
        funext fun i ↦ evalTerm_liftSigRelAux A X k I (ts i) v
      rw [hts]; exact insertPredAssign_liftPredIdx k Δ X I j _
    | .not φ => exact not_congr (evalFormula_liftSigRelAux A X k I φ v)
    | .and φ₁ φ₂ =>
      exact and_congr (evalFormula_liftSigRelAux A X k I φ₁ v)
        (evalFormula_liftSigRelAux A X k I φ₂ v)
    | .or φ₁ φ₂ =>
      exact or_congr (evalFormula_liftSigRelAux A X k I φ₁ v)
        (evalFormula_liftSigRelAux A X k I φ₂ v)
    | .imp φ₁ φ₂ =>
      exact imp_congr (evalFormula_liftSigRelAux A X k I φ₁ v)
        (evalFormula_liftSigRelAux A X k I φ₂ v)
    | .all s φ => exact forall_congr' fun a ↦ evalFormula_liftSigRelAux A X k I φ (consTuple a v)
    | .ex s φ => exact exists_congr fun a ↦ evalFormula_liftSigRelAux A X k I φ (consTuple a v)
    | .ifp w step ts =>
      change ifpIter (fun Y a ↦ evalFormula A (PredAssign.cons Y (insertPredAssign k X I))
            (liftSigRelFormulaAux w₀ (k + 1) step) (appendTuple a v))
            (Fintype.card (Tuple A w))
            (fun i ↦ evalTerm A (insertPredAssign k X I) (liftSigRelTermAux w₀ k (ts i)) v) ↔
          ifpIter (fun Y a ↦ @evalFormula (sigExtendRel sig w₀) A _ (structExtendRel X)
            (w :: Δ) (w ++ Γ) (PredAssign.cons Y I) step (appendTuple a v))
            (Fintype.card (Tuple A w))
            (fun i ↦ @evalTerm (sigExtendRel sig w₀) A _ (structExtendRel X) Δ Γ _ I (ts i) v)
      have hts : (fun i ↦ evalTerm A (insertPredAssign k X I) (liftSigRelTermAux w₀ k (ts i)) v) =
          fun i ↦ @evalTerm (sigExtendRel sig w₀) A _ (structExtendRel X) Δ Γ _ I (ts i) v :=
        funext fun i ↦ evalTerm_liftSigRelAux A X k I (ts i) v
      rw [hts]
      refine ifpIter_equiv (Equiv.refl _) _ _ ?_ _ _
      intro Y₁ Y₂ hY a
      rw [show Y₂ = Y₁ from funext fun x ↦ propext (hY x)]
      exact evalFormula_liftSigRelAux A X (k + 1) (PredAssign.cons Y₁ I) step (appendTuple a v)
    | .ord wp wt φ ts =>
      simp only [liftSigRelFormulaAux, evalFormula_ord]
      have hts : (fun i ↦ numbFin (evalTerm A (insertPredAssign k X I)
            (liftSigRelTermAux w₀ k (ts i)) v)) =
          fun i ↦ numbFin (@evalTerm (sigExtendRel sig w₀) A _ (structExtendRel X)
            Δ Γ .numb I (ts i) v) := by
        funext i; rw [evalTerm_liftSigRelAux A X k I (ts i) v]
      have hR : (fun pst ↦ evalFormula A (insertPredAssign k X I)
            (liftSigRelFormulaAux w₀ k φ) (appendTuple pst v)) =
          fun pst ↦ @evalFormula (sigExtendRel sig w₀) A _ (structExtendRel X)
            Δ _ I φ (appendTuple pst v) :=
        funext fun pst ↦ propext (evalFormula_liftSigRelAux A X k I φ (appendTuple pst v))
      rw [hts, hR]
  termination_by structural φ
end

theorem evalFormula_liftSigRelFormula {sig : TypedRelSig.{v}} (A : Type u) [Fintype A]
    [TypedStructure sig A] {w₀ : List VarSort} (X : Tuple A w₀ → Prop)
    {Δ : List (List VarSort)} {Γ : List VarSort} (I : PredAssign A Δ)
    (φ : FPOrdFormula (sigExtendRel sig w₀) Δ Γ) (v : Tuple A Γ) :
    evalFormula A (PredAssign.cons X I) (liftSigRelFormula φ) v ↔
      @evalFormula (sigExtendRel sig w₀) A _ (structExtendRel X) Δ Γ I φ v :=
  evalFormula_liftSigRelAux A X 0 I φ v

/-! ### Canonical Examples: Transpositions (`Sym(A)`) and 3-Cycles (`Alt(A)`) -/

private def tupleSingleEquiv (A : Type u) [Fintype A] : Tuple A [.elem] ≃ A where
  toFun x := x ⟨0, Nat.succ_pos _⟩
  invFun a | ⟨0, _⟩ => a
  left_inv x := by ext ⟨i, hi⟩; cases i with | zero => rfl | succ _ => simp at hi
  right_inv _ := rfl

/-- `FO` formula `φ(p₁, p₂, s, t)` defining transpositions `(p₁ p₂)` (`prelim.tex:99-106`). -/
@[expose] def transpositionFormula {sig : TypedRelSig.{v}} :
    FPOrdFormula sig [] [.elem, .elem, .elem, .elem] :=
  let p₁ : FPOrdTerm sig [] [.elem, .elem, .elem, .elem] .elem := .var ⟨0, by decide⟩
  let p₂ : FPOrdTerm sig [] [.elem, .elem, .elem, .elem] .elem := .var ⟨1, by decide⟩
  let s  : FPOrdTerm sig [] [.elem, .elem, .elem, .elem] .elem := .var ⟨2, by decide⟩
  let t  : FPOrdTerm sig [] [.elem, .elem, .elem, .elem] .elem := .var ⟨3, by decide⟩
  disjList [.and (.eq s p₁) (.eq t p₂), .and (.eq s p₂) (.eq t p₁),
    .and (.eq s t) (.and (neFormula s p₁) (neFormula s p₂))]

lemma transpositionFormula_isFO {sig : TypedRelSig.{v}} :
    IsFO (transpositionFormula (sig := sig)) := by
  simp [transpositionFormula, disjList, neFormula, IsFO, IsFragFormula, IsFragTerm]

theorem groupSpan_transpositionFormula {sig : TypedRelSig.{v}} (A : Type u) [Fintype A]
    [TypedStructure sig A] :
    groupSpan (wp := [.elem, .elem]) (wt := [.elem])
      (evalFormula A PredAssign.nil (transpositionFormula (sig := sig))) = ⊤ := by
  classical
  have hsub : {σ : Equiv.Perm (Tuple A [.elem]) | σ.IsSwap} ⊆
      definedPermSet (wp := [.elem, .elem]) (wt := [.elem])
        (evalFormula A PredAssign.nil (transpositionFormula (sig := sig))) := by
    rintro σ ⟨x, y, _, rfl⟩
    rw [mem_definedPermSet_iff]
    let p : Tuple A [.elem, .elem] :=
      consTuple (tupleSingleEquiv A x) (consTuple (tupleSingleEquiv A y) nilTuple)
    refine ⟨p, fun s t ↦ ?_⟩
    have h0 : appendTuple p (appendTuple s t) ⟨0, by decide⟩ = tupleSingleEquiv A x := by
      rw [appendTuple_apply_left p _ _ (by decide)]; rfl
    have h1 : appendTuple p (appendTuple s t) ⟨1, by decide⟩ = tupleSingleEquiv A y := by
      rw [appendTuple_apply_left p _ _ (by decide)]; rfl
    have h2 : appendTuple p (appendTuple s t) ⟨2, by decide⟩ = tupleSingleEquiv A s := by
      rw [appendTuple_apply_right p _ _ (by decide), appendTuple_apply_left s t _ (by decide)]; rfl
    have h3 : appendTuple p (appendTuple s t) ⟨3, by decide⟩ = tupleSingleEquiv A t := by
      rw [appendTuple_apply_right p _ _ (by decide), appendTuple_apply_right s t _ (by decide)]; rfl
    simp only [transpositionFormula, disjList, evalFormula_or, evalFormula_and, evalFormula_eq,
      evalFormula_ne, evalFormula_falsum, evalTerm_var, h0, h1, h2, h3, or_false]
    constructor
    · rintro (⟨hs, ht⟩ | ⟨hs, ht⟩ | ⟨hst, hne₁, hne₂⟩)
      · rw [(tupleSingleEquiv A).injective hs, (tupleSingleEquiv A).injective ht,
          Equiv.swap_apply_left]
      · rw [(tupleSingleEquiv A).injective hs, (tupleSingleEquiv A).injective ht,
          Equiv.swap_apply_right]
      · have hst' := (tupleSingleEquiv A).injective hst; rw [← hst']
        exact Equiv.swap_apply_of_ne_of_ne (fun h ↦ hne₁ (congrArg (tupleSingleEquiv A) h))
          (fun h ↦ hne₂ (congrArg (tupleSingleEquiv A) h))
    · intro hst
      by_cases hsx : s = x
      · subst hsx; left; exact ⟨rfl, congrArg (tupleSingleEquiv A) (by simpa using hst.symm)⟩
      · by_cases hsy : s = y
        · subst hsy; right; left
          exact ⟨rfl, congrArg (tupleSingleEquiv A) (by simpa using hst.symm)⟩
        · right; right
          have hfix : Equiv.swap x y s = s := Equiv.swap_apply_of_ne_of_ne hsx hsy
          exact ⟨congrArg (tupleSingleEquiv A) (by rw [← hst, hfix]),
            fun h ↦ hsx ((tupleSingleEquiv A).injective h),
            fun h ↦ hsy ((tupleSingleEquiv A).injective h)⟩
  rw [eq_top_iff, ← Equiv.Perm.closure_isSwap, groupSpan_def]
  exact Subgroup.closure_mono hsub

theorem natCard_groupSpan_transpositionFormula {sig : TypedRelSig.{v}} (A : Type u) [Fintype A]
    [TypedStructure sig A] :
    Nat.card (groupSpan (wp := [.elem, .elem]) (wt := [.elem])
      (evalFormula A PredAssign.nil (transpositionFormula (sig := sig)))) =
      (Fintype.card A).factorial := by
  classical
  rw [groupSpan_transpositionFormula, Nat.card_congr Subgroup.topEquiv.toEquiv,
    Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_congr (tupleSingleEquiv A)]

/-- `FO` formula `ψ(p₁, p₂, p₃, s, t)` defining 3-cycles `(p₁ p₂ p₃)` (`prelim.tex:107-116`). -/
@[expose] def threeCycleFormula {sig : TypedRelSig.{v}} :
    FPOrdFormula sig [] [.elem, .elem, .elem, .elem, .elem] :=
  let p₁ : FPOrdTerm sig [] [.elem, .elem, .elem, .elem, .elem] .elem := .var ⟨0, by decide⟩
  let p₂ : FPOrdTerm sig [] [.elem, .elem, .elem, .elem, .elem] .elem := .var ⟨1, by decide⟩
  let p₃ : FPOrdTerm sig [] [.elem, .elem, .elem, .elem, .elem] .elem := .var ⟨2, by decide⟩
  let s  : FPOrdTerm sig [] [.elem, .elem, .elem, .elem, .elem] .elem := .var ⟨3, by decide⟩
  let t  : FPOrdTerm sig [] [.elem, .elem, .elem, .elem, .elem] .elem := .var ⟨4, by decide⟩
  disjList [.and (.eq s p₁) (.eq t p₂), .and (.eq s p₂) (.eq t p₃), .and (.eq s p₃) (.eq t p₁),
    .and (.eq s t) (.and (neFormula s p₁) (.and (neFormula s p₂) (neFormula s p₃)))]

lemma threeCycleFormula_isFO {sig : TypedRelSig.{v}} :
    IsFO (threeCycleFormula (sig := sig)) := by
  simp [threeCycleFormula, disjList, neFormula, IsFO, IsFragFormula, IsFragTerm]

theorem groupSpan_threeCycleFormula {sig : TypedRelSig.{v}} (A : Type u) [Fintype A]
    [DecidableEq A] [TypedStructure sig A] :
    groupSpan (wp := [.elem, .elem, .elem]) (wt := [.elem])
      (evalFormula A PredAssign.nil (threeCycleFormula (sig := sig))) =
      alternatingGroup (Tuple A [.elem]) := by
  let R : Tuple A ([.elem, .elem, .elem] ++ ([.elem] ++ [.elem])) → Prop :=
    evalFormula A PredAssign.nil (threeCycleFormula (sig := sig))
  have hR_eval : ∀ (p : Tuple A [.elem, .elem, .elem]) (s t : Tuple A [.elem]),
      R (appendTuple p (appendTuple s t)) ↔
        let a := (tupleSingleEquiv A).symm (p ⟨0, by decide⟩)
        let b := (tupleSingleEquiv A).symm (p ⟨1, by decide⟩)
        let c := (tupleSingleEquiv A).symm (p ⟨2, by decide⟩)
        (s = a ∧ t = b) ∨ (s = b ∧ t = c) ∨ (s = c ∧ t = a) ∨
          (s = t ∧ s ≠ a ∧ s ≠ b ∧ s ≠ c) := by
    intro p s t
    have h0 : appendTuple p (appendTuple s t) ⟨0, by decide⟩ = p ⟨0, by decide⟩ := by
      rw [appendTuple_apply_left p _ _ (by decide)]; rfl
    have h1 : appendTuple p (appendTuple s t) ⟨1, by decide⟩ = p ⟨1, by decide⟩ := by
      rw [appendTuple_apply_left p _ _ (by decide)]; rfl
    have h2 : appendTuple p (appendTuple s t) ⟨2, by decide⟩ = p ⟨2, by decide⟩ := by
      rw [appendTuple_apply_left p _ _ (by decide)]; rfl
    have h3 : appendTuple p (appendTuple s t) ⟨3, by decide⟩ = tupleSingleEquiv A s := by
      rw [appendTuple_apply_right p _ _ (by decide), appendTuple_apply_left s t _ (by decide)]; rfl
    have h4 : appendTuple p (appendTuple s t) ⟨4, by decide⟩ = tupleSingleEquiv A t := by
      rw [appendTuple_apply_right p _ _ (by decide), appendTuple_apply_right s t _ (by decide)]; rfl
    simp only [R, threeCycleFormula, disjList, evalFormula_or, evalFormula_and, evalFormula_eq,
      evalFormula_ne, evalFormula_falsum, evalTerm_var, h0, h1, h2, h3, h4, or_false]
    let a₀ : A := p ⟨0, by decide⟩; let b₀ : A := p ⟨1, by decide⟩; let c₀ : A := p ⟨2, by decide⟩
    have heq : ∀ (x : Tuple A [.elem]) (z : A),
        (tupleSingleEquiv A x = z) ↔ x = (tupleSingleEquiv A).symm z :=
      fun _ _ ↦ ((tupleSingleEquiv A).eq_symm_apply).symm
    change (tupleSingleEquiv A s = a₀ ∧ tupleSingleEquiv A t = b₀) ∨
        (tupleSingleEquiv A s = b₀ ∧ tupleSingleEquiv A t = c₀) ∨
        (tupleSingleEquiv A s = c₀ ∧ tupleSingleEquiv A t = a₀) ∨
        (tupleSingleEquiv A s = tupleSingleEquiv A t ∧
          tupleSingleEquiv A s ≠ a₀ ∧ tupleSingleEquiv A s ≠ b₀ ∧ tupleSingleEquiv A s ≠ c₀) ↔ _
    simp only [ne_eq, heq, Equiv.symm_apply_apply]; exact Iff.rfl
  apply le_antisymm
  · rw [groupSpan_def, Subgroup.closure_le]
    intro σ hσ; rw [mem_definedPermSet_iff] at hσ; rcases hσ with ⟨p, hp⟩
    let a := (tupleSingleEquiv A).symm (p ⟨0, by decide⟩)
    let b := (tupleSingleEquiv A).symm (p ⟨1, by decide⟩)
    let c := (tupleSingleEquiv A).symm (p ⟨2, by decide⟩)
    have hp' : ∀ s t, ((s = a ∧ t = b) ∨ (s = b ∧ t = c) ∨ (s = c ∧ t = a) ∨
        (s = t ∧ s ≠ a ∧ s ≠ b ∧ s ≠ c)) ↔ σ s = t :=
      fun s t ↦ (hR_eval p s t).symm.trans (hp s t)
    by_cases hab : a = b
    · by_cases hbc : b = c
      · have hσ : σ = 1 := Equiv.ext fun s ↦ by
          by_cases hsa : s = a
          · subst hsa; exact (hp' a a).mp (Or.inl ⟨rfl, hab⟩)
          · exact (hp' s s).mp
              (Or.inr (Or.inr (Or.inr ⟨rfl, hsa, hab ▸ hsa, (hab.trans hbc) ▸ hsa⟩)))
        rw [hσ]; exact one_mem _
      · exact absurd (((hp' a b).mp (Or.inl ⟨rfl, rfl⟩)).symm.trans
          ((hp' a c).mp (Or.inr (Or.inl ⟨hab, rfl⟩)))) hbc
    · by_cases hbc : b = c
      · exact absurd (((hp' b c).mp (Or.inr (Or.inl ⟨rfl, rfl⟩))).symm.trans
          ((hp' b a).mp (Or.inr (Or.inr (Or.inl ⟨hbc, rfl⟩))))) (Ne.symm (hbc ▸ hab))
      · by_cases hca : c = a
        · exact absurd (((hp' a b).mp (Or.inl ⟨rfl, rfl⟩)).symm.trans
            ((hp' a a).mp (Or.inr (Or.inr (Or.inl ⟨hca.symm, rfl⟩))))) (Ne.symm hab)
        · have hσ : σ = Equiv.swap a c * Equiv.swap a b := by
            ext s
            by_cases hsa : s = a
            · subst hsa
              simp [(hp' a b).mp (Or.inl ⟨rfl, rfl⟩),
                Equiv.swap_apply_of_ne_of_ne (Ne.symm hab) hbc]
            · by_cases hsb : s = b
              · subst hsb; simp [(hp' b c).mp (Or.inr (Or.inl ⟨rfl, rfl⟩))]
              · by_cases hsc : s = c
                · subst hsc
                  simp [(hp' c a).mp (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))),
                    Equiv.swap_apply_of_ne_of_ne hca (Ne.symm hbc)]
                · rw [(hp' s s).mp (Or.inr (Or.inr (Or.inr ⟨rfl, hsa, hsb, hsc⟩)))]
                  simp [Equiv.swap_apply_of_ne_of_ne hsa hsb, Equiv.swap_apply_of_ne_of_ne hsa hsc]
          rw [hσ, SetLike.mem_coe, Equiv.Perm.mem_alternatingGroup, map_mul,
            Equiv.Perm.sign_swap (Ne.symm hca), Equiv.Perm.sign_swap hab]; rfl
  · have h3 : {σ : Equiv.Perm (Tuple A [.elem]) | σ.IsThreeCycle} ⊆ definedPermSet R := by
      intro σ hσ; rw [mem_definedPermSet_iff]
      obtain ⟨a, ha⟩ : σ.support.Nonempty := by rw [← Finset.card_pos, hσ.card_support]; decide
      have ha_ne : σ a ≠ a := Equiv.Perm.mem_support.mp ha
      let b := σ a; let c := σ b
      have hab : a ≠ b := ha_ne.symm
      have hca_eq : σ c = a := by
        have hpow3 : σ ^ 3 = 1 := by rw [← hσ.orderOf, pow_orderOf_eq_one]
        change (σ ^ 3) a = a; rw [hpow3]; rfl
      have hbc : b ≠ c := fun h ↦ ha_ne (by simpa [b, c] using σ.injective h.symm)
      have hca : c ≠ a := fun h ↦ ha_ne (by simpa [b, c, h] using hca_eq)
      let p : Tuple A [.elem, .elem, .elem] :=
        consTuple (tupleSingleEquiv A a)
          (consTuple (tupleSingleEquiv A b) (consTuple (tupleSingleEquiv A c) nilTuple))
      refine ⟨p, fun s t ↦ ?_⟩
      dsimp only; rw [hR_eval]
      have hsupp : σ.support = {a, b, c} := by
        refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact ha
          · exact Equiv.Perm.mem_support.mpr hbc.symm
          · exact Equiv.Perm.mem_support.mpr (hca_eq ▸ hca.symm)
        · rw [hσ.card_support, Finset.card_insert_of_notMem (by simp [hab, hca.symm]),
            Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
      have hp0 : (tupleSingleEquiv A).symm (p ⟨0, by decide⟩) = a := by simp [p, consTuple]
      have hp1 : (tupleSingleEquiv A).symm (p ⟨1, by decide⟩) = b := by simp [p, consTuple]
      have hp2 : (tupleSingleEquiv A).symm (p ⟨2, by decide⟩) = c := by simp [p, consTuple]
      simp only [hp0, hp1, hp2]
      refine ⟨?_, fun hst ↦ ?_⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, hsa, hsb, hsc⟩)
        · rfl
        · rfl
        · exact hca_eq
        · by_contra hne'; have hmem : s ∈ σ.support := Equiv.Perm.mem_support.mpr hne'
          rw [hsupp] at hmem; simp [hsa, hsb, hsc] at hmem
      · by_cases hsa : s = a
        · subst hsa; exact .inl ⟨rfl, hst.symm⟩
        · by_cases hsb : s = b
          · subst hsb; exact .inr (.inl ⟨rfl, hst.symm⟩)
          · by_cases hsc : s = c
            · subst hsc; exact .inr (.inr (.inl ⟨rfl, by rw [← hst, hca_eq]⟩))
            · have hfix : σ s = s :=
                Equiv.Perm.notMem_support.mp (by rw [hsupp]; simp [hsa, hsb, hsc])
              exact .inr (.inr (.inr ⟨by rw [← hst, hfix], hsa, hsb, hsc⟩))
    have hgen : alternatingGroup (Tuple A [.elem]) ≤
        Subgroup.closure {σ : Equiv.Perm (Tuple A [.elem]) | σ.IsThreeCycle} := by
      intro σ hσ
      have hmem : (⟨σ, hσ⟩ : alternatingGroup (Tuple A [.elem])) ∈
          Subgroup.closure {g : alternatingGroup (Tuple A [.elem]) | g.1.IsThreeCycle} := by
        rw [alternatingGroup.closure_isThreeCycles_eq_top]; trivial
      have hmap := Subgroup.mem_map_of_mem (alternatingGroup (Tuple A [.elem])).subtype hmem
      rw [MonoidHom.map_closure] at hmap
      refine Subgroup.closure_mono ?_ hmap
      rintro _ ⟨g, hg, rfl⟩; exact hg
    rw [groupSpan_def]; exact hgen.trans (Subgroup.closure_mono h3)

theorem natCard_groupSpan_threeCycleFormula {sig : TypedRelSig.{v}} (A : Type u) [Fintype A]
    [TypedStructure sig A] (hA : 2 ≤ Fintype.card A) :
    Nat.card (groupSpan (wp := [.elem, .elem, .elem]) (wt := [.elem])
      (evalFormula A PredAssign.nil (threeCycleFormula (sig := sig)))) =
      (Fintype.card A).factorial / 2 := by
  classical
  rw [groupSpan_threeCycleFormula]
  have : Nontrivial (Tuple A [.elem]) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_congr (tupleSingleEquiv A)]; omega)
  rw [nat_card_alternatingGroup, Nat.card_eq_fintype_card, Fintype.card_congr (tupleSingleEquiv A)]

end Papers.arxiv_2609_00499
