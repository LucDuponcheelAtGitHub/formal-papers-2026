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

public import Papers.arxiv_2609_00499.FPC

/-!
# Context Renaming, Predicate Substitution, and Permutation-Graph Combinators

Reusable syntactic combinators for `FO`, `FP`, `FPC`, and `FP + ord` over `FPOrdTerm` /
`FPOrdFormula`:
1. **Fragment preservation (`IsFO`, `IsFP`, `IsFPC`)**.
2. **First-order context renaming and weakening**: `mapVarTerm`, `mapVarFormula`, `shiftTerm`,
   `castCtxFormula`, `weakenMidFormula`, `weakenRightFormula`, `swapPrefixFormula`,
   `applyFormulaTerms`.
3. **Second-order predicate renaming and substitution (`prelim.tex:15-16`)**: `mapPredFormula`,
   `shiftPredFormula`, `substPredAt`, `substPred0`, `liftSigRelToCtx`.
4. **Permutation-graph (`Bij`), inverse, and composition (`appendix.tex:50-53, 114-116, 199`)**:
   `isPermGraphFormula`, `isPermGraphOfFormula`, `permInvFormula`, `permCompFormula`,
   `permInvCompFormula`.
-/

public section

namespace Papers.arxiv_2609_00499

universe u v

/-! ### Syntactic Fragment Preservation (`IsFO`, `IsFP`, `IsFPC`) -/

/-- Public term fragment predicate parameterized by whether `ifp` and `count` are permitted. -/
@[expose] def IsTermFrag (allowIfp allowCount : Bool) {sig : TypedRelSig.{v}}
    {Δ : List (List VarSort)} {Γ : List VarSort} {s : VarSort}
    (t : FPOrdTerm sig Δ Γ s) : Prop := IsFragTerm allowIfp allowCount t

/-- Public formula fragment predicate parameterized by whether `ifp` and `count` are permitted. -/
@[expose] def IsFormulaFrag (allowIfp allowCount : Bool) {sig : TypedRelSig.{v}}
    {Δ : List (List VarSort)} {Γ : List VarSort}
    (φ : FPOrdFormula sig Δ Γ) : Prop := IsFragFormula allowIfp allowCount φ

section FragmentLemmas
variable {sig : TypedRelSig.{v}} {Δ : List (List VarSort)} {Γ : List VarSort}

lemma IsTermFrag.mono {a₁ a₂ b₁ b₂ : Bool} (h₁ : a₁ = true → b₁ = true)
    (h₂ : a₂ = true → b₂ = true) {s : VarSort} {t : FPOrdTerm sig Δ Γ s}
    (ht : IsTermFrag a₁ a₂ t) : IsTermFrag b₁ b₂ t := isFragTerm_mono h₁ h₂ t ht
lemma IsFormulaFrag.mono {a₁ a₂ b₁ b₂ : Bool} (h₁ : a₁ = true → b₁ = true)
    (h₂ : a₂ = true → b₂ = true) {φ : FPOrdFormula sig Δ Γ}
    (hφ : IsFormulaFrag a₁ a₂ φ) : IsFormulaFrag b₁ b₂ φ := isFragFormula_mono h₁ h₂ φ hφ
lemma IsFormulaFrag.ofFO {a b : Bool} {φ : FPOrdFormula sig Δ Γ} (h : IsFO φ) :
    IsFormulaFrag a b φ := isFragFormula_mono (fun h ↦ by cases h) (fun h ↦ by cases h) φ h
lemma IsFormulaFrag.ofFP {b : Bool} {φ : FPOrdFormula sig Δ Γ} (h : IsFP φ) :
    IsFormulaFrag true b φ := isFragFormula_mono id (fun h ↦ by cases h) φ h

section
variable {φ φ₁ φ₂ : FPOrdFormula sig Δ Γ}
lemma IsFormulaFrag.toIsFO (h : IsFormulaFrag false false φ) : IsFO φ := h
lemma IsFormulaFrag.toIsFP (h : IsFormulaFrag true false φ) : IsFP φ := h
lemma IsFormulaFrag.toIsFPC (h : IsFormulaFrag true true φ) : IsFPC φ := h
lemma IsFO.toFrag (h : IsFO φ) : IsFormulaFrag false false φ := h
lemma IsFP.toFrag (h : IsFP φ) : IsFormulaFrag true false φ := h
lemma IsFPC.toFrag (h : IsFPC φ) : IsFormulaFrag true true φ := h
end

section
variable {a b : Bool}
lemma var_isFrag (i : Fin Γ.length) : IsTermFrag a b (.var i : FPOrdTerm sig Δ Γ (Γ[i])) :=
  trivial
lemma count_isFrag {φ : FPOrdFormula sig Δ (.elem :: Γ)} (h : IsFormulaFrag a true φ) :
    IsTermFrag a true (.count φ) := ⟨rfl, h⟩
lemma count_isFPC {φ : FPOrdFormula sig Δ (.elem :: Γ)} (h : IsFPC φ) :
    IsTermFrag true true (.count φ) := ⟨rfl, h⟩
lemma falsum_isFrag : IsFormulaFrag a b (.falsum : FPOrdFormula sig Δ Γ) := trivial
lemma falsum_isFO : IsFO (.falsum : FPOrdFormula sig Δ Γ) := trivial
lemma eq_isFrag {s : VarSort} {t₁ t₂ : FPOrdTerm sig Δ Γ s}
    (h₁ : IsTermFrag a b t₁) (h₂ : IsTermFrag a b t₂) : IsFormulaFrag a b (.eq t₁ t₂) := ⟨h₁, h₂⟩
lemma eq_isFO {s : VarSort} {t₁ t₂ : FPOrdTerm sig Δ Γ s}
    (h₁ : IsTermFrag false false t₁) (h₂ : IsTermFrag false false t₂) : IsFO (.eq t₁ t₂) := ⟨h₁, h₂⟩
section
variable {t₁ t₂ : FPOrdTerm sig Δ Γ .numb}
lemma leNumb_isFrag (h₁ : IsTermFrag a b t₁) (h₂ : IsTermFrag a b t₂) :
    IsFormulaFrag a b (.leNumb t₁ t₂) := ⟨h₁, h₂⟩
lemma leNumb_isFO (h₁ : IsTermFrag false false t₁) (h₂ : IsTermFrag false false t₂) :
    IsFO (.leNumb t₁ t₂) := ⟨h₁, h₂⟩
end
lemma rel_isFrag {w : List VarSort} (R : sig.Rel w)
    {ts : ∀ i : Fin w.length, FPOrdTerm sig Δ Γ (w[i])} (h : ∀ i, IsTermFrag a b (ts i)) :
    IsFormulaFrag a b (.rel R ts) := h
lemma rel_isFO {w : List VarSort} (R : sig.Rel w)
    {ts : ∀ i : Fin w.length, FPOrdTerm sig Δ Γ (w[i])}
    (h : ∀ i, IsTermFrag false false (ts i)) : IsFO (.rel R ts) := h
lemma predVar_isFrag (j : Fin Δ.length)
    {ts : ∀ i : Fin (Δ[j]).length, FPOrdTerm sig Δ Γ ((Δ[j])[i])}
    (h : ∀ i, IsTermFrag a b (ts i)) : IsFormulaFrag a b (.predVar j ts) := h
lemma predVar_isFO (j : Fin Δ.length)
    {ts : ∀ i : Fin (Δ[j]).length, FPOrdTerm sig Δ Γ ((Δ[j])[i])}
    (h : ∀ i, IsTermFrag false false (ts i)) : IsFO (.predVar j ts) := h
section
variable {φ φ₁ φ₂ : FPOrdFormula sig Δ Γ}
lemma not_isFrag (h : IsFormulaFrag a b φ) : IsFormulaFrag a b (.not φ) := h
lemma and_isFrag (h₁ : IsFormulaFrag a b φ₁) (h₂ : IsFormulaFrag a b φ₂) :
    IsFormulaFrag a b (.and φ₁ φ₂) := ⟨h₁, h₂⟩
lemma or_isFrag (h₁ : IsFormulaFrag a b φ₁) (h₂ : IsFormulaFrag a b φ₂) :
    IsFormulaFrag a b (.or φ₁ φ₂) := ⟨h₁, h₂⟩
lemma imp_isFrag (h₁ : IsFormulaFrag a b φ₁) (h₂ : IsFormulaFrag a b φ₂) :
    IsFormulaFrag a b (.imp φ₁ φ₂) := ⟨h₁, h₂⟩
lemma iffFormula_isFrag (h₁ : IsFormulaFrag a b φ₁) (h₂ : IsFormulaFrag a b φ₂) :
    IsFormulaFrag a b (iffFormula φ₁ φ₂) := ⟨⟨h₁, h₂⟩, ⟨h₂, h₁⟩⟩
end
end

section
variable {φ φ₁ φ₂ : FPOrdFormula sig Δ Γ}
lemma not_isFO (h : IsFO φ) : IsFO (.not φ) := h
lemma not_isFP (h : IsFP φ) : IsFP (.not φ) := h
lemma not_isFPC (h : IsFPC φ) : IsFPC (.not φ) := h
lemma and_isFO (h₁ : IsFO φ₁) (h₂ : IsFO φ₂) : IsFO (.and φ₁ φ₂) := ⟨h₁, h₂⟩
lemma and_isFP (h₁ : IsFP φ₁) (h₂ : IsFP φ₂) : IsFP (.and φ₁ φ₂) := ⟨h₁, h₂⟩
lemma and_isFPC (h₁ : IsFPC φ₁) (h₂ : IsFPC φ₂) : IsFPC (.and φ₁ φ₂) := ⟨h₁, h₂⟩
lemma or_isFO (h₁ : IsFO φ₁) (h₂ : IsFO φ₂) : IsFO (.or φ₁ φ₂) := ⟨h₁, h₂⟩
lemma or_isFP (h₁ : IsFP φ₁) (h₂ : IsFP φ₂) : IsFP (.or φ₁ φ₂) := ⟨h₁, h₂⟩
lemma or_isFPC (h₁ : IsFPC φ₁) (h₂ : IsFPC φ₂) : IsFPC (.or φ₁ φ₂) := ⟨h₁, h₂⟩
lemma imp_isFO (h₁ : IsFO φ₁) (h₂ : IsFO φ₂) : IsFO (.imp φ₁ φ₂) := ⟨h₁, h₂⟩
lemma imp_isFP (h₁ : IsFP φ₁) (h₂ : IsFP φ₂) : IsFP (.imp φ₁ φ₂) := ⟨h₁, h₂⟩
lemma imp_isFPC (h₁ : IsFPC φ₁) (h₂ : IsFPC φ₂) : IsFPC (.imp φ₁ φ₂) := ⟨h₁, h₂⟩
lemma iffFormula_isFO (h₁ : IsFO φ₁) (h₂ : IsFO φ₂) :
    IsFO (iffFormula φ₁ φ₂) := ⟨⟨h₁, h₂⟩, ⟨h₂, h₁⟩⟩
lemma iffFormula_isFP (h₁ : IsFP φ₁) (h₂ : IsFP φ₂) :
    IsFP (iffFormula φ₁ φ₂) := ⟨⟨h₁, h₂⟩, ⟨h₂, h₁⟩⟩
lemma iffFormula_isFPC (h₁ : IsFPC φ₁) (h₂ : IsFPC φ₂) :
    IsFPC (iffFormula φ₁ φ₂) := ⟨⟨h₁, h₂⟩, ⟨h₂, h₁⟩⟩
end

lemma all_isFrag {a b : Bool} {s : VarSort} {φ : FPOrdFormula sig Δ (s :: Γ)}
    (h : IsFormulaFrag a b φ) : IsFormulaFrag a b (.all s φ) := h
lemma ex_isFrag {a b : Bool} {s : VarSort} {φ : FPOrdFormula sig Δ (s :: Γ)}
    (h : IsFormulaFrag a b φ) : IsFormulaFrag a b (.ex s φ) := h
section
variable {s : VarSort} {φ : FPOrdFormula sig Δ (s :: Γ)}
lemma all_isFO (h : IsFO φ) : IsFO (.all s φ) := h
lemma all_isFP (h : IsFP φ) : IsFP (.all s φ) := h
lemma all_isFPC (h : IsFPC φ) : IsFPC (.all s φ) := h
lemma ex_isFO (h : IsFO φ) : IsFO (.ex s φ) := h
lemma ex_isFP (h : IsFP φ) : IsFP (.ex s φ) := h
lemma ex_isFPC (h : IsFPC φ) : IsFPC (.ex s φ) := h
end
lemma ifp_isFP {w : List VarSort} {step : FPOrdFormula sig (w :: Δ) (w ++ Γ)}
    {ts : ∀ i : Fin w.length, FPOrdTerm sig Δ Γ (w[i])}
    (hstep : IsFP step) (hts : ∀ i, IsTermFrag true false (ts i)) :
    IsFP (.ifp w step ts) := ⟨rfl, hstep, hts⟩
lemma ifp_isFPC {w : List VarSort} {step : FPOrdFormula sig (w :: Δ) (w ++ Γ)}
    {ts : ∀ i : Fin w.length, FPOrdTerm sig Δ Γ (w[i])}
    (hstep : IsFPC step) (hts : ∀ i, IsTermFrag true true (ts i)) :
    IsFPC (.ifp w step ts) := ⟨rfl, hstep, hts⟩
lemma topFormula_isFrag {a b : Bool} :
    IsFormulaFrag a b (topFormula (sig := sig) (Δ := Δ) (Γ := Γ)) := trivial
lemma topFormula_isFO : IsFO (topFormula (sig := sig) (Δ := Δ) (Γ := Γ)) := trivial
lemma topFormula_isFP : IsFP (topFormula (sig := sig) (Δ := Δ) (Γ := Γ)) := trivial
lemma topFormula_isFPC : IsFPC (topFormula (sig := sig) (Δ := Δ) (Γ := Γ)) := trivial
lemma neFormula_isFrag {a b : Bool} {s : VarSort} {t₁ t₂ : FPOrdTerm sig Δ Γ s}
    (h₁ : IsTermFrag a b t₁) (h₂ : IsTermFrag a b t₂) :
    IsFormulaFrag a b (neFormula t₁ t₂) := ⟨h₁, h₂⟩
lemma neFormula_isFO {s : VarSort} {t₁ t₂ : FPOrdTerm sig Δ Γ s}
    (h₁ : IsTermFrag false false t₁) (h₂ : IsTermFrag false false t₂) :
    IsFO (neFormula t₁ t₂) := ⟨h₁, h₂⟩
lemma ltNumb_isFrag {a b : Bool} {t₁ t₂ : FPOrdTerm sig Δ Γ .numb}
    (h₁ : IsTermFrag a b t₁) (h₂ : IsTermFrag a b t₂) :
    IsFormulaFrag a b (ltNumb t₁ t₂) := ⟨⟨h₁, h₂⟩, ⟨h₁, h₂⟩⟩
lemma ltNumb_isFO {t₁ t₂ : FPOrdTerm sig Δ Γ .numb}
    (h₁ : IsTermFrag false false t₁) (h₂ : IsTermFrag false false t₂) :
    IsFO (ltNumb t₁ t₂) := ⟨⟨h₁, h₂⟩, ⟨h₁, h₂⟩⟩
lemma conjList_isFrag {a b : Bool} {φs : List (FPOrdFormula sig Δ Γ)}
    (h : ∀ φ ∈ φs, IsFormulaFrag a b φ) : IsFormulaFrag a b (conjList φs) := by
  induction φs with | nil => exact topFormula_isFrag | cons _ _ ih =>
    exact and_isFrag (h _ List.mem_cons_self) (ih fun ψ hψ ↦ h ψ (List.mem_cons_of_mem _ hψ))
lemma disjList_isFrag {a b : Bool} {φs : List (FPOrdFormula sig Δ Γ)}
    (h : ∀ φ ∈ φs, IsFormulaFrag a b φ) : IsFormulaFrag a b (disjList φs) := by
  induction φs with | nil => exact falsum_isFrag | cons _ _ ih =>
    exact or_isFrag (h _ List.mem_cons_self) (ih fun ψ hψ ↦ h ψ (List.mem_cons_of_mem _ hψ))
section
variable {φs : List (FPOrdFormula sig Δ Γ)}
lemma conjList_isFO (h : ∀ φ ∈ φs, IsFO φ) : IsFO (conjList φs) := conjList_isFrag h
lemma conjList_isFP (h : ∀ φ ∈ φs, IsFP φ) : IsFP (conjList φs) := conjList_isFrag h
lemma conjList_isFPC (h : ∀ φ ∈ φs, IsFPC φ) : IsFPC (conjList φs) := conjList_isFrag h
lemma disjList_isFO (h : ∀ φ ∈ φs, IsFO φ) : IsFO (disjList φs) := disjList_isFrag h
lemma disjList_isFP (h : ∀ φ ∈ φs, IsFP φ) : IsFP (disjList φs) := disjList_isFrag h
lemma disjList_isFPC (h : ∀ φ ∈ φs, IsFPC φ) : IsFPC (disjList φs) := disjList_isFrag h
end
lemma allTuple_isFrag {a b : Bool} : ∀ (w : List VarSort) {φ : FPOrdFormula sig Δ (w ++ Γ)},
    IsFormulaFrag a b φ → IsFormulaFrag a b (allTuple w φ)
  | [], _, h => h | _ :: ws, _, h => allTuple_isFrag ws (all_isFrag h)
lemma exTuple_isFrag {a b : Bool} : ∀ (w : List VarSort) {φ : FPOrdFormula sig Δ (w ++ Γ)},
    IsFormulaFrag a b φ → IsFormulaFrag a b (exTuple w φ)
  | [], _, h => h | _ :: ws, _, h => exTuple_isFrag ws (ex_isFrag h)
section
variable {w : List VarSort} {φ : FPOrdFormula sig Δ (w ++ Γ)}
lemma allTuple_isFO (h : IsFO φ) : IsFO (allTuple w φ) := allTuple_isFrag w h
lemma allTuple_isFP (h : IsFP φ) : IsFP (allTuple w φ) := allTuple_isFrag w h
lemma allTuple_isFPC (h : IsFPC φ) : IsFPC (allTuple w φ) := allTuple_isFrag w h
lemma exTuple_isFO (h : IsFO φ) : IsFO (exTuple w φ) := exTuple_isFrag w h
lemma exTuple_isFP (h : IsFP φ) : IsFP (exTuple w φ) := exTuple_isFrag w h
lemma exTuple_isFPC (h : IsFPC φ) : IsFPC (exTuple w φ) := exTuple_isFrag w h
end

end FragmentLemmas

/-! ### Typed Variable Helper and Tuple `HEq` Utilities -/

/-- Typed variable term at index `i` transported along `hi : Γ[i] = s`. -/
@[expose] def varAt {sig : TypedRelSig.{v}} {Δ : List (List VarSort)} {Γ : List VarSort}
    (i : Fin Γ.length) {s : VarSort} (hi : Γ[i] = s) : FPOrdTerm sig Δ Γ s := hi ▸ .var i

lemma varAt_isFrag {a b : Bool} {sig : TypedRelSig.{v}} {Δ : List (List VarSort)}
    {Γ : List VarSort} (i : Fin Γ.length) {s : VarSort} (hi : Γ[i] = s) :
    IsTermFrag a b (varAt (sig := sig) (Δ := Δ) i hi) := by subst hi; trivial

lemma evalTerm_varAt_heq {sig : TypedRelSig.{v}} (A : Type u) [Fintype A] [TypedStructure sig A]
    {Δ : List (List VarSort)} {Γ : List VarSort} (I : PredAssign A Δ) (i : Fin Γ.length)
    {s : VarSort} (hi : Γ[i] = s) (v : Tuple A Γ) {x : SortVal A s} (hx : HEq (v i) x) :
    evalTerm A I (varAt (sig := sig) i hi) v = x := by subst hi; cases hx; rfl

lemma appendTuple_get_left_heq {A : Type u} [Fintype A] {w₁ w₂ : List VarSort}
    (x : Tuple A w₁) (y : Tuple A w₂) {i : Fin (w₁ ++ w₂).length} {j : Fin w₁.length}
    (hij : i.val = j.val) : HEq (appendTuple x y i) (x j) := by
  have h : i.val < w₁.length := hij ▸ j.isLt
  rw [appendTuple_apply_left x y i h]; exact (cast_heq _ _).trans (tuple_get_heq x hij)

lemma appendTuple_get_right_heq {A : Type u} [Fintype A] {w₁ w₂ : List VarSort}
    (x : Tuple A w₁) (y : Tuple A w₂) {i : Fin (w₁ ++ w₂).length} {j : Fin w₂.length}
    (hij : i.val = w₁.length + j.val) : HEq (appendTuple x y i) (y j) := by
  have h : ¬ i.val < w₁.length := by omega
  rw [appendTuple_apply_right x y i h]
  exact (cast_heq _ _).trans (tuple_get_heq y (by dsimp; omega))

lemma cast_tuple_heq {A : Type u} [Fintype A] {w w' : List VarSort}
    (h : w = w') (t : Tuple A w) (i : Fin w'.length) :
    HEq (cast (congrArg (Tuple A) h) t i) (t ⟨i.val, h ▸ i.isLt⟩) := by subst h; exact HEq.rfl

lemma appendTuple_cast_right {A : Type u} [Fintype A] {w₁ w₂ w₂' : List VarSort}
    (h : w₂ = w₂') (x : Tuple A w₁) (y : Tuple A w₂) :
    cast (congrArg (Tuple A) (congrArg (w₁ ++ ·) h)) (appendTuple x y) =
      appendTuple x (cast (congrArg (Tuple A) h) y) := by subst h; rfl

/-! ### General First-Order Context Renaming and Weakening -/

private lemma isFragTerm_cast {a b : Bool} {sig : TypedRelSig.{v}} {Δ : List (List VarSort)}
    {Γ : List VarSort} {s s' : VarSort} (h : s = s') {t : FPOrdTerm sig Δ Γ s}
    (ht : IsFragTerm a b t) : IsFragTerm a b (h ▸ t) := by subst h; exact ht

mutual
  private lemma renameTerm_isFrag {a b : Bool} {sig : TypedRelSig.{v}} {Δ : List (List VarSort)}
      {Γ Γ' : List VarSort} (ρ : Fin Γ.length → Fin Γ'.length) (hρ : ∀ i, Γ'[ρ i] = Γ[i])
      {s : VarSort} (t : FPOrdTerm sig Δ Γ s) (ht : IsFragTerm a b t) :
      IsFragTerm a b (renameTerm ρ hρ t) := by
    match t with
    | .var i => exact isFragTerm_cast (hρ i) trivial
    | .count φ => exact ⟨ht.1, renameFormula_isFrag _ _ φ ht.2⟩
  termination_by structural t

  private lemma renameFormula_isFrag {a b : Bool} {sig : TypedRelSig.{v}} {Δ : List (List VarSort)}
      {Γ Γ' : List VarSort} (ρ : Fin Γ.length → Fin Γ'.length) (hρ : ∀ i, Γ'[ρ i] = Γ[i])
      (φ : FPOrdFormula sig Δ Γ) (hφ : IsFragFormula a b φ) :
      IsFragFormula a b (renameFormula ρ hρ φ) := by
    match φ with
    | .falsum => trivial
    | .eq _ _ | .leNumb _ _ => exact ⟨renameTerm_isFrag ρ hρ _ hφ.1, renameTerm_isFrag ρ hρ _ hφ.2⟩
    | .rel _ ts | .predVar _ ts => exact fun i ↦ renameTerm_isFrag ρ hρ (ts i) (hφ i)
    | .not φ => exact renameFormula_isFrag ρ hρ φ hφ
    | .and φ₁ φ₂ | .or φ₁ φ₂ | .imp φ₁ φ₂ =>
      exact ⟨renameFormula_isFrag ρ hρ φ₁ hφ.1, renameFormula_isFrag ρ hρ φ₂ hφ.2⟩
    | .all _ φ | .ex _ φ => exact renameFormula_isFrag _ _ φ hφ
    | .ifp _ step ts =>
      exact ⟨hφ.1, renameFormula_isFrag _ _ step hφ.2.1,
        fun i ↦ renameTerm_isFrag ρ hρ (ts i) (hφ.2.2 i)⟩
    | .ord _ _ _ _ => exact False.elim hφ
  termination_by structural φ
end

section VarRename
variable {sig : TypedRelSig.{v}} {Δ : List (List VarSort)}

/-- Rename free first-order variables in a term along `ρ : Fin Γ.length → Fin Γ'.length`. -/
@[expose] def mapVarTerm {Γ Γ' : List VarSort} (ρ : Fin Γ.length → Fin Γ'.length)
    (hρ : ∀ i, Γ'[ρ i] = Γ[i]) {s : VarSort} (t : FPOrdTerm sig Δ Γ s) : FPOrdTerm sig Δ Γ' s :=
  renameTerm ρ hρ t

/-- Rename free first-order variables in a formula along `ρ : Fin Γ.length → Fin Γ'.length`. -/
@[expose] def mapVarFormula {Γ Γ' : List VarSort} (ρ : Fin Γ.length → Fin Γ'.length)
    (hρ : ∀ i, Γ'[ρ i] = Γ[i]) (φ : FPOrdFormula sig Δ Γ) : FPOrdFormula sig Δ Γ' :=
  renameFormula ρ hρ φ

lemma evalTerm_mapVarTerm (A : Type u) [Fintype A] [TypedStructure sig A] {Γ Γ' : List VarSort}
    (I : PredAssign A Δ) (ρ : Fin Γ.length → Fin Γ'.length) (hρ : ∀ i, Γ'[ρ i] = Γ[i])
    (v : Tuple A Γ) (v' : Tuple A Γ')
    (hv : ∀ i, cast (congrArg (SortVal A) (hρ i)) (v' (ρ i)) = v i)
    {s : VarSort} (t : FPOrdTerm sig Δ Γ s) :
    evalTerm A I (mapVarTerm ρ hρ t) v' = evalTerm A I t v :=
  evalTerm_rename A I ρ hρ v v' hv t

lemma evalFormula_mapVarFormula (A : Type u) [Fintype A] [TypedStructure sig A]
    {Γ Γ' : List VarSort} (I : PredAssign A Δ) (ρ : Fin Γ.length → Fin Γ'.length)
    (hρ : ∀ i, Γ'[ρ i] = Γ[i]) (v : Tuple A Γ) (v' : Tuple A Γ')
    (hv : ∀ i, cast (congrArg (SortVal A) (hρ i)) (v' (ρ i)) = v i)
    (φ : FPOrdFormula sig Δ Γ) :
    evalFormula A I (mapVarFormula ρ hρ φ) v' ↔ evalFormula A I φ v :=
  evalFormula_rename A I ρ hρ v v' hv φ

lemma evalFormula_mapVarFormula_heq (A : Type u) [Fintype A] [TypedStructure sig A]
    {Γ Γ' : List VarSort} (I : PredAssign A Δ) (ρ : Fin Γ.length → Fin Γ'.length)
    (hρ : ∀ i, Γ'[ρ i] = Γ[i]) (v : Tuple A Γ) (v' : Tuple A Γ')
    (hv : ∀ i, HEq (v' (ρ i)) (v i)) (φ : FPOrdFormula sig Δ Γ) :
    evalFormula A I (mapVarFormula ρ hρ φ) v' ↔ evalFormula A I φ v :=
  evalFormula_mapVarFormula A I ρ hρ v v' (fun i ↦ cast_sortVal_eq (hρ i) (hv i)) φ

lemma mapVarTerm_isFrag {a b : Bool} {Γ Γ' : List VarSort} (ρ : Fin Γ.length → Fin Γ'.length)
    (hρ : ∀ i, Γ'[ρ i] = Γ[i]) {s : VarSort} {t : FPOrdTerm sig Δ Γ s} (ht : IsTermFrag a b t) :
    IsTermFrag a b (mapVarTerm ρ hρ t) := renameTerm_isFrag ρ hρ t ht
lemma mapVarFormula_isFrag {a b : Bool} {Γ Γ' : List VarSort} (ρ : Fin Γ.length → Fin Γ'.length)
    (hρ : ∀ i, Γ'[ρ i] = Γ[i]) {φ : FPOrdFormula sig Δ Γ} (hφ : IsFormulaFrag a b φ) :
    IsFormulaFrag a b (mapVarFormula ρ hρ φ) := renameFormula_isFrag ρ hρ φ hφ
lemma mapVarFormula_isFO {Γ Γ' : List VarSort} (ρ : Fin Γ.length → Fin Γ'.length)
    (hρ : ∀ i, Γ'[ρ i] = Γ[i]) {φ : FPOrdFormula sig Δ Γ} (hφ : IsFO φ) :
    IsFO (mapVarFormula ρ hρ φ) := mapVarFormula_isFrag ρ hρ hφ
lemma mapVarFormula_isFP {Γ Γ' : List VarSort} (ρ : Fin Γ.length → Fin Γ'.length)
    (hρ : ∀ i, Γ'[ρ i] = Γ[i]) {φ : FPOrdFormula sig Δ Γ} (hφ : IsFP φ) :
    IsFP (mapVarFormula ρ hρ φ) := mapVarFormula_isFrag ρ hρ hφ
lemma mapVarFormula_isFPC {Γ Γ' : List VarSort} (ρ : Fin Γ.length → Fin Γ'.length)
    (hρ : ∀ i, Γ'[ρ i] = Γ[i]) {φ : FPOrdFormula sig Δ Γ} (hφ : IsFPC φ) :
    IsFPC (mapVarFormula ρ hρ φ) := mapVarFormula_isFrag ρ hρ hφ

section
variable {Γ : List VarSort} (w : List VarSort) {φ : FPOrdFormula sig Δ Γ}
lemma shiftFormula_isFrag {a b : Bool} (hφ : IsFormulaFrag a b φ) :
    IsFormulaFrag a b (shiftFormula w φ) := renameFormula_isFrag _ _ φ hφ
lemma shiftFormula_isFO (hφ : IsFO φ) : IsFO (shiftFormula w φ) := shiftFormula_isFrag w hφ
lemma shiftFormula_isFP (hφ : IsFP φ) : IsFP (shiftFormula w φ) := shiftFormula_isFrag w hφ
lemma shiftFormula_isFPC (hφ : IsFPC φ) : IsFPC (shiftFormula w φ) := shiftFormula_isFrag w hφ
end

/-- Shift free variables of a term by prepending `w` to the context `Γ`. -/
@[expose] def shiftTerm (w : List VarSort) {Γ : List VarSort} {s : VarSort}
    (t : FPOrdTerm sig Δ Γ s) : FPOrdTerm sig Δ (w ++ Γ) s :=
  mapVarTerm (fun i ↦ ⟨w.length + i.val, by rw [List.length_append]; omega⟩)
    (fun i ↦ by simp [List.getElem_append_right (Nat.le_add_right _ _)]) t

lemma evalTerm_shiftTerm (A : Type u) [Fintype A] [TypedStructure sig A] {Γ s}
    (I : PredAssign A Δ) (w : List VarSort) (t : FPOrdTerm sig Δ Γ s)
    (x : Tuple A w) (v : Tuple A Γ) :
    evalTerm A I (shiftTerm w t) (appendTuple x v) = evalTerm A I t v :=
  evalTerm_mapVarTerm A I _ _ v (appendTuple x v)
    (fun _ ↦ cast_sortVal_eq (by simp [List.getElem_append_right (Nat.le_add_right _ _)])
      (appendTuple_get_right_heq x v rfl)) t

lemma shiftTerm_isFrag {a b : Bool} {Γ s} (w : List VarSort) {t : FPOrdTerm sig Δ Γ s}
    (ht : IsTermFrag a b t) : IsTermFrag a b (shiftTerm w t) := mapVarTerm_isFrag _ _ ht

/-- Transport a formula along a context equality `Γ = Γ'`. -/
@[expose] def castCtxFormula {Γ Γ' : List VarSort} (h : Γ = Γ') (φ : FPOrdFormula sig Δ Γ) :
    FPOrdFormula sig Δ Γ' := h ▸ φ

lemma evalFormula_castCtxFormula (A : Type u) [Fintype A] [TypedStructure sig A]
    {Γ Γ' : List VarSort} (h : Γ = Γ') (I : PredAssign A Δ)
    (φ : FPOrdFormula sig Δ Γ) (v : Tuple A Γ') :
    evalFormula A I (castCtxFormula h φ) v ↔
      evalFormula A I φ (cast (congrArg (Tuple A) h.symm) v) := by subst h; rfl

section
variable {Γ Γ' : List VarSort} (h : Γ = Γ') {φ : FPOrdFormula sig Δ Γ}
lemma castCtxFormula_isFrag {a b : Bool} (hφ : IsFormulaFrag a b φ) :
    IsFormulaFrag a b (castCtxFormula h φ) := by subst h; exact hφ
lemma castCtxFormula_isFO (hφ : IsFO φ) : IsFO (castCtxFormula h φ) := castCtxFormula_isFrag h hφ
lemma castCtxFormula_isFP (hφ : IsFP φ) : IsFP (castCtxFormula h φ) := castCtxFormula_isFrag h hφ
lemma castCtxFormula_isFPC (hφ : IsFPC φ) :
    IsFPC (castCtxFormula h φ) := castCtxFormula_isFrag h hφ
end

lemma appendTuple_assoc {A : Type u} [Fintype A] {w₁ w₂ w₃ : List VarSort}
    (x₁ : Tuple A w₁) (x₂ : Tuple A w₂) (x₃ : Tuple A w₃) :
    cast (congrArg (Tuple A) (List.append_assoc w₁ w₂ w₃))
      (appendTuple (appendTuple x₁ x₂) x₃) = appendTuple x₁ (appendTuple x₂ x₃) := by
  ext ⟨i, hi⟩; apply eq_of_heq
  have hi' := hi; simp only [List.length_append] at hi'
  refine (cast_tuple_heq (List.append_assoc w₁ w₂ w₃) _ ⟨i, hi⟩).trans ?_
  by_cases h1 : i < w₁.length
  · exact (appendTuple_get_left_heq (appendTuple x₁ x₂) x₃ (j := ⟨i, by simp; omega⟩) rfl).trans
      ((appendTuple_get_left_heq x₁ x₂ (j := ⟨i, h1⟩) rfl).trans
        (appendTuple_get_left_heq x₁ (appendTuple x₂ x₃) (j := ⟨i, h1⟩) rfl).symm)
  · by_cases h2 : i < w₁.length + w₂.length
    · exact (appendTuple_get_left_heq (appendTuple x₁ x₂) x₃ (j := ⟨i, by simp; omega⟩) rfl).trans
        ((appendTuple_get_right_heq x₁ x₂ (j := ⟨i - w₁.length, by omega⟩) (by dsimp; omega)).trans
          ((appendTuple_get_left_heq x₂ x₃ (j := ⟨i - w₁.length, by omega⟩) rfl).symm.trans
            (appendTuple_get_right_heq x₁ (appendTuple x₂ x₃) (j := ⟨i - w₁.length, by simp; omega⟩)
              (by dsimp; omega)).symm))
    · exact (appendTuple_get_right_heq (appendTuple x₁ x₂) x₃
          (j := ⟨i - w₁.length - w₂.length, by omega⟩) (by simp; omega)).trans
        ((appendTuple_get_right_heq x₂ x₃ (i := ⟨i - w₁.length, by simp; omega⟩)
            (j := ⟨i - w₁.length - w₂.length, by omega⟩) (by dsimp; omega)).symm.trans
          (appendTuple_get_right_heq x₁ (appendTuple x₂ x₃) (j := ⟨i - w₁.length, by simp; omega⟩)
            (by dsimp; omega)).symm)

lemma cast_appendTuple_symm {A : Type u} [Fintype A] {w₁ w₂ w₃ : List VarSort}
    (x₁ : Tuple A w₁) (x₂ : Tuple A w₂) (x₃ : Tuple A w₃) :
    cast (congrArg (Tuple A) (List.append_assoc w₁ w₂ w₃).symm)
      (appendTuple x₁ (appendTuple x₂ x₃)) = appendTuple (appendTuple x₁ x₂) x₃ := by
  rw [← appendTuple_assoc]; exact cast_cast _ _ _

private def weakenMidIdx (pre mid suf : List VarSort)
    (i : Fin (pre ++ suf).length) : Fin (pre ++ (mid ++ suf)).length :=
  if h : i.val < pre.length then ⟨i.val, by simp; omega⟩
  else ⟨pre.length + mid.length + (i.val - pre.length), by
    have := i.isLt; simp only [List.length_append] at this ⊢; omega⟩

private lemma weakenMidIdx_sort (pre mid suf : List VarSort) (i : Fin (pre ++ suf).length) :
    (pre ++ (mid ++ suf))[weakenMidIdx pre mid suf i] = (pre ++ suf)[i] := by
  by_cases h : i.val < pre.length
  · simp [weakenMidIdx, h, List.getElem_append_left]
  · simp only [weakenMidIdx, h, ↓reduceDIte, Fin.getElem_fin]
    rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega),
      List.getElem_append_right (Nat.le_of_not_lt h)]; congr 1; omega

/-- Insert unused variables `mid` between `pre` and `suf` in `pre ++ suf`. -/
def weakenMidFormula (pre mid suf : List VarSort) (φ : FPOrdFormula sig Δ (pre ++ suf)) :
    FPOrdFormula sig Δ (pre ++ (mid ++ suf)) :=
  mapVarFormula (weakenMidIdx pre mid suf) (weakenMidIdx_sort pre mid suf) φ

lemma evalFormula_weakenMidFormula (A : Type u) [Fintype A] [TypedStructure sig A]
    (I : PredAssign A Δ) (pre mid suf : List VarSort) (φ : FPOrdFormula sig Δ (pre ++ suf))
    (x : Tuple A pre) (y : Tuple A mid) (z : Tuple A suf) :
    evalFormula A I (weakenMidFormula pre mid suf φ) (appendTuple x (appendTuple y z)) ↔
      evalFormula A I φ (appendTuple x z) := by
  refine evalFormula_mapVarFormula_heq A I _ _ (appendTuple x z)
    (appendTuple x (appendTuple y z)) (fun i ↦ ?_) φ
  have hi := i.isLt; simp only [List.length_append] at hi
  by_cases h : i.val < pre.length
  · exact (appendTuple_get_left_heq x (appendTuple y z) (j := ⟨i.val, h⟩)
      (by simp [weakenMidIdx, h])).trans (appendTuple_get_left_heq x z (j := ⟨i.val, h⟩) rfl).symm
  · exact (appendTuple_get_right_heq x (appendTuple y z)
        (j := ⟨mid.length + (i.val - pre.length), by simp; omega⟩)
        (by simp [weakenMidIdx, h]; omega)).trans
      ((appendTuple_get_right_heq y z (i := ⟨mid.length + (i.val - pre.length), by simp; omega⟩)
          (j := ⟨i.val - pre.length, by omega⟩) rfl).trans
        (appendTuple_get_right_heq x z (i := i) (j := ⟨i.val - pre.length, by omega⟩)
          (by dsimp; omega)).symm)

section
variable (pre mid suf : List VarSort) {φ : FPOrdFormula sig Δ (pre ++ suf)}
lemma weakenMidFormula_isFrag {a b : Bool} (hφ : IsFormulaFrag a b φ) :
    IsFormulaFrag a b (weakenMidFormula pre mid suf φ) := mapVarFormula_isFrag _ _ hφ
lemma weakenMidFormula_isFO (hφ : IsFO φ) :
    IsFO (weakenMidFormula pre mid suf φ) := weakenMidFormula_isFrag pre mid suf hφ
lemma weakenMidFormula_isFP (hφ : IsFP φ) :
    IsFP (weakenMidFormula pre mid suf φ) := weakenMidFormula_isFrag pre mid suf hφ
lemma weakenMidFormula_isFPC (hφ : IsFPC φ) :
    IsFPC (weakenMidFormula pre mid suf φ) := weakenMidFormula_isFrag pre mid suf hφ
end

/-- Append unused suffix variables `suf` to a formula in context `w`. -/
@[expose] def weakenRightFormula (w suf : List VarSort) (φ : FPOrdFormula sig Δ w) :
    FPOrdFormula sig Δ (w ++ suf) :=
  mapVarFormula (fun i ↦ ⟨i.val, by simp; omega⟩)
    (fun i ↦ by simp [List.getElem_append_left i.isLt]) φ

lemma evalFormula_weakenRightFormula (A : Type u) [Fintype A] [TypedStructure sig A]
    (I : PredAssign A Δ) (w suf : List VarSort) (φ : FPOrdFormula sig Δ w)
    (x : Tuple A w) (y : Tuple A suf) :
    evalFormula A I (weakenRightFormula w suf φ) (appendTuple x y) ↔ evalFormula A I φ x :=
  evalFormula_mapVarFormula_heq A I _ _ x (appendTuple x y)
    (fun _ ↦ appendTuple_get_left_heq x y rfl) φ

section
variable (w suf : List VarSort) {φ : FPOrdFormula sig Δ w}
lemma weakenRightFormula_isFrag {a b : Bool} (hφ : IsFormulaFrag a b φ) :
    IsFormulaFrag a b (weakenRightFormula w suf φ) := mapVarFormula_isFrag _ _ hφ
lemma weakenRightFormula_isFO (hφ : IsFO φ) :
    IsFO (weakenRightFormula w suf φ) := weakenRightFormula_isFrag w suf hφ
lemma weakenRightFormula_isFP (hφ : IsFP φ) :
    IsFP (weakenRightFormula w suf φ) := weakenRightFormula_isFrag w suf hφ
lemma weakenRightFormula_isFPC (hφ : IsFPC φ) :
    IsFPC (weakenRightFormula w suf φ) := weakenRightFormula_isFrag w suf hφ
end

private def swapPrefixIdx (w₁ w₂ Γ : List VarSort)
    (i : Fin (w₁ ++ (w₂ ++ Γ)).length) : Fin (w₂ ++ (w₁ ++ Γ)).length :=
  if h1 : i.val < w₁.length then ⟨w₂.length + i.val, by simp [List.length_append]; omega⟩
  else if h2 : i.val < w₁.length + w₂.length then
    ⟨i.val - w₁.length, by simp [List.length_append]; omega⟩
  else ⟨i.val, by have := i.isLt; simp only [List.length_append] at this ⊢; omega⟩

private lemma swapPrefixIdx_sort (w₁ w₂ Γ : List VarSort) (i : Fin (w₁ ++ (w₂ ++ Γ)).length) :
    (w₂ ++ (w₁ ++ Γ))[swapPrefixIdx w₁ w₂ Γ i] = (w₁ ++ (w₂ ++ Γ))[i] := by
  simp only [swapPrefixIdx]; split_ifs with h1 h2 <;> simp only [Fin.getElem_fin]
  · rw [List.getElem_append_right (Nat.le_add_right _ _), List.getElem_append_left (by omega),
      List.getElem_append_left h1]; congr 1; omega
  · rw [List.getElem_append_left (by omega),
      List.getElem_append_right (Nat.le_of_not_lt h1), List.getElem_append_left (by omega)]
  · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega),
      List.getElem_append_right (by omega), List.getElem_append_right (by omega)]; congr 1; omega

/-- Swap the two leading context blocks `w₁` and `w₂` in `w₁ ++ (w₂ ++ Γ)`. -/
def swapPrefixFormula (w₁ w₂ Γ : List VarSort)
    (φ : FPOrdFormula sig Δ (w₁ ++ (w₂ ++ Γ))) : FPOrdFormula sig Δ (w₂ ++ (w₁ ++ Γ)) :=
  mapVarFormula (swapPrefixIdx w₁ w₂ Γ) (swapPrefixIdx_sort w₁ w₂ Γ) φ

lemma evalFormula_swapPrefixFormula (A : Type u) [Fintype A] [TypedStructure sig A]
    (I : PredAssign A Δ) (w₁ w₂ Γ : List VarSort) (φ : FPOrdFormula sig Δ (w₁ ++ (w₂ ++ Γ)))
    (x₁ : Tuple A w₁) (x₂ : Tuple A w₂) (v : Tuple A Γ) :
    evalFormula A I (swapPrefixFormula w₁ w₂ Γ φ) (appendTuple x₂ (appendTuple x₁ v)) ↔
      evalFormula A I φ (appendTuple x₁ (appendTuple x₂ v)) := by
  refine evalFormula_mapVarFormula_heq A I _ _ (appendTuple x₁ (appendTuple x₂ v))
    (appendTuple x₂ (appendTuple x₁ v)) (fun i ↦ ?_) φ
  have hi := i.isLt; simp only [List.length_append] at hi
  by_cases h1 : i.val < w₁.length
  · exact (appendTuple_get_right_heq x₂ (appendTuple x₁ v) (j := ⟨i.val, by simp; omega⟩)
        (by simp [swapPrefixIdx, h1])).trans
      ((appendTuple_get_left_heq x₁ v (i := ⟨i.val, by simp; omega⟩) (j := ⟨i.val, h1⟩) rfl).trans
        (appendTuple_get_left_heq x₁ (appendTuple x₂ v) (j := ⟨i.val, h1⟩) rfl).symm)
  · by_cases h2 : i.val < w₁.length + w₂.length
    · exact (appendTuple_get_left_heq x₂ (appendTuple x₁ v) (j := ⟨i.val - w₁.length, by omega⟩)
          (by simp [swapPrefixIdx, h1, h2])).trans
        ((appendTuple_get_left_heq x₂ v (i := ⟨i.val - w₁.length, by simp; omega⟩)
            (j := ⟨i.val - w₁.length, by omega⟩) rfl).symm.trans
          (appendTuple_get_right_heq x₁ (appendTuple x₂ v) (i := i)
            (j := ⟨i.val - w₁.length, by simp; omega⟩) (by dsimp; omega)).symm)
    · exact (appendTuple_get_right_heq x₂ (appendTuple x₁ v)
          (j := ⟨i.val - w₂.length, by simp; omega⟩) (by simp [swapPrefixIdx, h1, h2]; omega)).trans
        ((appendTuple_get_right_heq x₁ v (i := ⟨i.val - w₂.length, by simp; omega⟩)
            (j := ⟨i.val - w₁.length - w₂.length, by omega⟩) (by dsimp; omega)).trans
          ((appendTuple_get_right_heq x₂ v (i := ⟨i.val - w₁.length, by simp; omega⟩)
              (j := ⟨i.val - w₁.length - w₂.length, by omega⟩) (by dsimp; omega)).symm.trans
            (appendTuple_get_right_heq x₁ (appendTuple x₂ v) (i := i)
              (j := ⟨i.val - w₁.length, by simp; omega⟩) (by dsimp; omega)).symm))

section
variable (w₁ w₂ Γ : List VarSort) {φ : FPOrdFormula sig Δ (w₁ ++ (w₂ ++ Γ))}
lemma swapPrefixFormula_isFrag {a b : Bool} (hφ : IsFormulaFrag a b φ) :
    IsFormulaFrag a b (swapPrefixFormula w₁ w₂ Γ φ) := mapVarFormula_isFrag _ _ hφ
lemma swapPrefixFormula_isFO (hφ : IsFO φ) :
    IsFO (swapPrefixFormula w₁ w₂ Γ φ) := swapPrefixFormula_isFrag w₁ w₂ Γ hφ
lemma swapPrefixFormula_isFP (hφ : IsFP φ) :
    IsFP (swapPrefixFormula w₁ w₂ Γ φ) := swapPrefixFormula_isFrag w₁ w₂ Γ hφ
lemma swapPrefixFormula_isFPC (hφ : IsFPC φ) :
    IsFPC (swapPrefixFormula w₁ w₂ Γ φ) := swapPrefixFormula_isFrag w₁ w₂ Γ hφ
end

/-- Instantiate the leading tuple `w` of `φ` with terms `ts` via
`∃ x : w, (⋀ᵢ xᵢ = tsᵢ) ∧ φ(x, v)`. -/
def applyFormulaTerms {w Γ : List VarSort} (φ : FPOrdFormula sig Δ (w ++ Γ))
    (ts : ∀ i : Fin w.length, FPOrdTerm sig Δ Γ (w[i])) : FPOrdFormula sig Δ Γ :=
  exTuple w (.and (conjList (List.ofFn fun i : Fin w.length ↦ .eq
    (varAt ⟨i.val, by simp; omega⟩ (List.getElem_append_left i.isLt)) (shiftTerm w (ts i)))) φ)

lemma evalFormula_applyFormulaTerms (A : Type u) [Fintype A] [TypedStructure sig A]
    {w Γ : List VarSort} (I : PredAssign A Δ) (φ : FPOrdFormula sig Δ (w ++ Γ))
    (ts : ∀ i : Fin w.length, FPOrdTerm sig Δ Γ (w[i])) (v : Tuple A Γ) :
    evalFormula A I (applyFormulaTerms φ ts) v ↔
      evalFormula A I φ (appendTuple (fun i ↦ evalTerm A I (ts i) v) v) := by
  simp only [applyFormulaTerms, evalFormula_exTuple, evalFormula_and, evalFormula_conjList]
  let x₀ : Tuple A w := fun i ↦ evalTerm A I (ts i) v
  constructor
  · rintro ⟨x, heq, hφ⟩
    have hx : x = x₀ := by
      ext i; have hi := heq _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
      simp only [evalFormula_eq, evalTerm_shiftTerm] at hi
      exact (evalTerm_varAt_heq A I _ _ _ (appendTuple_get_left_heq x v rfl)).symm.trans hi
    rwa [hx] at hφ
  · intro hφ; refine ⟨x₀, fun ψ hψ ↦ ?_, hφ⟩
    rcases List.mem_ofFn.mp hψ with ⟨i, rfl⟩; simp only [evalFormula_eq, evalTerm_shiftTerm]
    exact evalTerm_varAt_heq A I _ _ _ (appendTuple_get_left_heq x₀ v rfl)

lemma applyFormulaTerms_isFrag {a b : Bool} {w Γ : List VarSort}
    {φ : FPOrdFormula sig Δ (w ++ Γ)} {ts : ∀ i : Fin w.length, FPOrdTerm sig Δ Γ (w[i])}
    (hφ : IsFormulaFrag a b φ) (hts : ∀ i, IsTermFrag a b (ts i)) :
    IsFormulaFrag a b (applyFormulaTerms φ ts) :=
  exTuple_isFrag w (and_isFrag (conjList_isFrag fun _ hψ ↦ by
    rcases List.mem_ofFn.mp hψ with ⟨i, rfl⟩
    exact eq_isFrag (varAt_isFrag _ _) (shiftTerm_isFrag w (hts i))) hφ)

end VarRename

/-! ### Second-Order Predicate Renaming and Substitution (`prelim.tex:15-16`) -/

/-- Concatenate two second-order predicate assignments `I₁` and `I₂`. -/
@[expose] def appendPredAssign {A : Type u} [Fintype A] {Δ₁ Δ₂ : List (List VarSort)}
    (I₁ : PredAssign A Δ₁) (I₂ : PredAssign A Δ₂) : PredAssign A (Δ₁ ++ Δ₂) :=
  fun j xs ↦
    if h : j.val < Δ₁.length then
      I₁ ⟨j.val, h⟩ (cast (congrArg (Tuple A) (List.getElem_append_left h)) xs)
    else
      have hj : j.val < Δ₁.length + Δ₂.length := by simpa [List.length_append] using j.isLt
      I₂ ⟨j.val - Δ₁.length, by omega⟩
        (cast (congrArg (Tuple A) (List.getElem_append_right (Nat.le_of_not_lt h))) xs)

section PredSubst
variable {sig : TypedRelSig.{v}}

private def mapPredCons (w : List VarSort) {Δ Δ' : List (List VarSort)}
    (σ : Fin Δ.length → Fin Δ'.length) : Fin (w :: Δ).length → Fin (w :: Δ').length
  | ⟨0, _⟩ => ⟨0, Nat.succ_pos _⟩
  | ⟨k + 1, hk⟩ => (σ ⟨k, Nat.lt_of_succ_lt_succ hk⟩).succ

private lemma mapPredCons_sort (w : List VarSort) {Δ Δ' : List (List VarSort)}
    {σ : Fin Δ.length → Fin Δ'.length} (hσ : ∀ j, Δ'[σ j] = Δ[j]) :
    ∀ j : Fin (w :: Δ).length, (w :: Δ')[mapPredCons w σ j] = (w :: Δ)[j]
  | ⟨0, _⟩ => rfl
  | ⟨k + 1, hk⟩ => hσ ⟨k, Nat.lt_of_succ_lt_succ hk⟩

mutual
  /-- Rename second-order predicate variables in a term along `σ`. -/
  def mapPredTerm {Δ Δ' : List (List VarSort)} (σ : Fin Δ.length → Fin Δ'.length)
      (hσ : ∀ j, Δ'[σ j] = Δ[j]) {Γ : List VarSort} {s : VarSort} (t : FPOrdTerm sig Δ Γ s) :
      FPOrdTerm sig Δ' Γ s :=
    match t with
    | .var i => .var i | .count φ => .count (mapPredFormula σ hσ φ)
  termination_by structural t

  /-- Rename second-order predicate variables in a formula along `σ`. -/
  def mapPredFormula {Δ Δ' : List (List VarSort)} (σ : Fin Δ.length → Fin Δ'.length)
      (hσ : ∀ j, Δ'[σ j] = Δ[j]) {Γ : List VarSort} (φ : FPOrdFormula sig Δ Γ) :
      FPOrdFormula sig Δ' Γ :=
    match φ with
    | .falsum => .falsum
    | .eq t₁ t₂ => .eq (mapPredTerm σ hσ t₁) (mapPredTerm σ hσ t₂)
    | .leNumb t₁ t₂ => .leNumb (mapPredTerm σ hσ t₁) (mapPredTerm σ hσ t₂)
    | .rel R ts => .rel R (fun i ↦ mapPredTerm σ hσ (ts i))
    | .predVar j ts =>
      .predVar (σ j) (castTermTuple (hσ j).symm (fun i ↦ mapPredTerm σ hσ (ts i)))
    | .not φ => .not (mapPredFormula σ hσ φ)
    | .and φ₁ φ₂ => .and (mapPredFormula σ hσ φ₁) (mapPredFormula σ hσ φ₂)
    | .or φ₁ φ₂ => .or (mapPredFormula σ hσ φ₁) (mapPredFormula σ hσ φ₂)
    | .imp φ₁ φ₂ => .imp (mapPredFormula σ hσ φ₁) (mapPredFormula σ hσ φ₂)
    | .all s φ => .all s (mapPredFormula σ hσ φ)
    | .ex s φ => .ex s (mapPredFormula σ hσ φ)
    | .ifp w step ts =>
      .ifp w (mapPredFormula (mapPredCons w σ) (mapPredCons_sort w hσ) step)
        (fun i ↦ mapPredTerm σ hσ (ts i))
    | .ord wp wt φ ts => .ord wp wt (mapPredFormula σ hσ φ) (fun i ↦ mapPredTerm σ hσ (ts i))
  termination_by structural φ
end

mutual
  lemma evalTerm_mapPredTerm (A : Type u) [Fintype A] [TypedStructure sig A]
      {Δ Δ' : List (List VarSort)} {Γ : List VarSort} {s : VarSort}
      (I : PredAssign A Δ) (I' : PredAssign A Δ') (σ : Fin Δ.length → Fin Δ'.length)
      (hσ : ∀ j, Δ'[σ j] = Δ[j])
      (hI : ∀ j x, I' (σ j) (cast (congrArg (Tuple A) (hσ j).symm) x) ↔ I j x)
      (t : FPOrdTerm sig Δ Γ s) (v : Tuple A Γ) :
      evalTerm A I' (mapPredTerm σ hσ t) v = evalTerm A I t v := by
    match t with
    | .var _ => rfl
    | .count φ =>
      classical
      apply numbFin_injective; ext; simp only [mapPredTerm]; rw [evalTerm_count, evalTerm_count]
      congr 1; ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact evalFormula_mapPredFormula A I I' σ hσ hI φ (consTuple (a : SortVal A .elem) v)
  termination_by structural t

  lemma evalFormula_mapPredFormula (A : Type u) [Fintype A] [TypedStructure sig A]
      {Δ Δ' : List (List VarSort)} {Γ : List VarSort}
      (I : PredAssign A Δ) (I' : PredAssign A Δ') (σ : Fin Δ.length → Fin Δ'.length)
      (hσ : ∀ j, Δ'[σ j] = Δ[j])
      (hI : ∀ j x, I' (σ j) (cast (congrArg (Tuple A) (hσ j).symm) x) ↔ I j x)
      (φ : FPOrdFormula sig Δ Γ) (v : Tuple A Γ) :
      evalFormula A I' (mapPredFormula σ hσ φ) v ↔ evalFormula A I φ v := by
    match φ with
    | .falsum => exact Iff.rfl
    | .eq t₁ t₂ | .leNumb t₁ t₂ =>
      simp only [mapPredFormula, evalFormula_eq, evalFormula_leNumb]
      rw [evalTerm_mapPredTerm A I I' σ hσ hI t₁ v, evalTerm_mapPredTerm A I I' σ hσ hI t₂ v]
    | .rel _ ts =>
      simp only [mapPredFormula, evalFormula_rel]
      apply iff_of_eq; congr 1; funext i; exact evalTerm_mapPredTerm A I I' σ hσ hI (ts i) v
    | .predVar j ts =>
      simp only [mapPredFormula, evalFormula_predVar, evalTerm_castTermTuple]
      rw [show (fun i ↦ evalTerm A I' (mapPredTerm σ hσ (ts i)) v) =
          fun i ↦ evalTerm A I (ts i) v from
        funext fun i ↦ evalTerm_mapPredTerm A I I' σ hσ hI (ts i) v]
      exact hI j _
    | .not φ => exact not_congr (evalFormula_mapPredFormula A I I' σ hσ hI φ v)
    | .and φ₁ φ₂ =>
      exact and_congr (evalFormula_mapPredFormula A I I' σ hσ hI φ₁ v)
        (evalFormula_mapPredFormula A I I' σ hσ hI φ₂ v)
    | .or φ₁ φ₂ =>
      exact or_congr (evalFormula_mapPredFormula A I I' σ hσ hI φ₁ v)
        (evalFormula_mapPredFormula A I I' σ hσ hI φ₂ v)
    | .imp φ₁ φ₂ =>
      exact imp_congr (evalFormula_mapPredFormula A I I' σ hσ hI φ₁ v)
        (evalFormula_mapPredFormula A I I' σ hσ hI φ₂ v)
    | .all _ φ => exact forall_congr' fun _ ↦ evalFormula_mapPredFormula A I I' σ hσ hI φ _
    | .ex _ φ => exact exists_congr fun _ ↦ evalFormula_mapPredFormula A I I' σ hσ hI φ _
    | .ifp w step ts =>
      simp only [mapPredFormula, evalFormula_ifp]
      rw [show (fun i ↦ evalTerm A I' (mapPredTerm σ hσ (ts i)) v) =
          fun i ↦ evalTerm A I (ts i) v from
        funext fun i ↦ evalTerm_mapPredTerm A I I' σ hσ hI (ts i) v]
      refine ifpIter_equiv (Equiv.refl _) _ _ (fun X Y hXY a ↦ ?_) _ _
      rw [show Y = X from funext fun x ↦ propext (hXY x)]
      refine evalFormula_mapPredFormula A (PredAssign.cons X I) (PredAssign.cons X I')
        (mapPredCons w σ) (mapPredCons_sort w hσ) (fun ⟨k, hk⟩ x ↦ ?_) step (appendTuple a v)
      cases k with | zero => exact Iff.rfl | succ k => exact hI ⟨k, Nat.lt_of_succ_lt_succ hk⟩ x
    | .ord _ _ φ ts =>
      simp only [mapPredFormula, evalFormula_ord]
      rw [show (fun i ↦ numbFin (evalTerm A I' (mapPredTerm σ hσ (ts i)) v)) =
          fun i ↦ numbFin (evalTerm A I (ts i) v) from
        funext fun i ↦ by rw [evalTerm_mapPredTerm A I I' σ hσ hI (ts i) v],
        show (fun pst ↦ evalFormula A I' (mapPredFormula σ hσ φ) (appendTuple pst v)) =
          fun pst ↦ evalFormula A I φ (appendTuple pst v) from
        funext fun pst ↦ propext (evalFormula_mapPredFormula A I I' σ hσ hI φ (appendTuple pst v))]
  termination_by structural φ
end

mutual
  private lemma mapPredTerm_isFragAux {a b : Bool} {Δ Δ' : List (List VarSort)} {Γ : List VarSort}
      {s : VarSort} (σ : Fin Δ.length → Fin Δ'.length) (hσ : ∀ j, Δ'[σ j] = Δ[j])
      (t : FPOrdTerm sig Δ Γ s) (ht : IsFragTerm a b t) :
      IsFragTerm a b (mapPredTerm σ hσ t) := by
    match t with
    | .var _ => trivial
    | .count φ => exact ⟨ht.1, mapPredFormula_isFragAux σ hσ φ ht.2⟩
  termination_by structural t

  private lemma mapPredFormula_isFragAux {a b : Bool} {Δ Δ' : List (List VarSort)}
      {Γ : List VarSort} (σ : Fin Δ.length → Fin Δ'.length) (hσ : ∀ j, Δ'[σ j] = Δ[j])
      (φ : FPOrdFormula sig Δ Γ) (hφ : IsFragFormula a b φ) :
      IsFragFormula a b (mapPredFormula σ hσ φ) := by
    match φ with
    | .falsum => trivial
    | .eq t₁ t₂ | .leNumb t₁ t₂ =>
      exact ⟨mapPredTerm_isFragAux σ hσ t₁ hφ.1, mapPredTerm_isFragAux σ hσ t₂ hφ.2⟩
    | .rel _ ts => exact fun i ↦ mapPredTerm_isFragAux σ hσ (ts i) (hφ i)
    | .predVar _ ts =>
      exact pred_castTermTuple (fun {_} t ↦ IsFragTerm a b t) _
        (fun i ↦ mapPredTerm_isFragAux σ hσ (ts i) (hφ i))
    | .not φ => exact mapPredFormula_isFragAux σ hσ φ hφ
    | .and φ₁ φ₂ | .or φ₁ φ₂ | .imp φ₁ φ₂ =>
      exact ⟨mapPredFormula_isFragAux σ hσ φ₁ hφ.1, mapPredFormula_isFragAux σ hσ φ₂ hφ.2⟩
    | .all _ φ | .ex _ φ => exact mapPredFormula_isFragAux σ hσ φ hφ
    | .ifp _ step ts =>
      exact ⟨hφ.1, mapPredFormula_isFragAux _ _ step hφ.2.1,
        fun i ↦ mapPredTerm_isFragAux σ hσ (ts i) (hφ.2.2 i)⟩
    | .ord _ _ _ _ => exact False.elim hφ
  termination_by structural φ
end

lemma mapPredFormula_isFrag {a b : Bool} {Δ Δ' : List (List VarSort)} {Γ : List VarSort}
    (σ : Fin Δ.length → Fin Δ'.length) (hσ : ∀ j, Δ'[σ j] = Δ[j])
    {φ : FPOrdFormula sig Δ Γ} (hφ : IsFormulaFrag a b φ) :
    IsFormulaFrag a b (mapPredFormula σ hσ φ) := mapPredFormula_isFragAux σ hσ φ hφ

/-- Shift second-order predicate indices by prepending a prefix `Δ_pre` to `Δ`. -/
def shiftPredFormula (Δ_pre : List (List VarSort)) {Δ : List (List VarSort)} {Γ : List VarSort}
    (φ : FPOrdFormula sig Δ Γ) : FPOrdFormula sig (Δ_pre ++ Δ) Γ :=
  mapPredFormula (fun j ↦ ⟨Δ_pre.length + j.val, by rw [List.length_append]; omega⟩)
    (fun j ↦ by simp [List.getElem_append_right (Nat.le_add_right _ _)]) φ

lemma evalFormula_shiftPredFormula (A : Type u) [Fintype A] [TypedStructure sig A]
    {Δ_pre Δ : List (List VarSort)} {Γ : List VarSort}
    (I_pre : PredAssign A Δ_pre) (I : PredAssign A Δ)
    (φ : FPOrdFormula sig Δ Γ) (v : Tuple A Γ) :
    evalFormula A (appendPredAssign I_pre I) (shiftPredFormula Δ_pre φ) v ↔
      evalFormula A I φ v := by
  refine evalFormula_mapPredFormula A I (appendPredAssign I_pre I) _ _ (fun j x ↦ ?_) φ v
  have hn : ¬ (Δ_pre.length + j.val < Δ_pre.length) := by omega
  simp only [appendPredAssign, hn, ↓reduceDIte, cast_cast]
  have hgoal : ∀ (j' : Fin Δ.length) (hj : j' = j) (h : Tuple A (Δ[j]) = Tuple A (Δ[j'])),
      I j' (cast h x) ↔ I j x := fun _ hj _ ↦ by subst hj; rfl
  exact hgoal _ (Fin.ext (Nat.add_sub_cancel_left _ _)) _

lemma shiftPredFormula_isFrag {a b : Bool} (Δ_pre : List (List VarSort)) {Δ Γ}
    {φ : FPOrdFormula sig Δ Γ} (hφ : IsFormulaFrag a b φ) :
    IsFormulaFrag a b (shiftPredFormula Δ_pre φ) := mapPredFormula_isFrag _ _ hφ
lemma shiftPredFormula_isFO (Δ_pre : List (List VarSort)) {Δ Γ} {φ : FPOrdFormula sig Δ Γ}
    (hφ : IsFO φ) : IsFO (shiftPredFormula Δ_pre φ) := shiftPredFormula_isFrag Δ_pre hφ
lemma shiftPredFormula_isFP (Δ_pre : List (List VarSort)) {Δ Γ} {φ : FPOrdFormula sig Δ Γ}
    (hφ : IsFP φ) : IsFP (shiftPredFormula Δ_pre φ) := shiftPredFormula_isFrag Δ_pre hφ
lemma shiftPredFormula_isFPC (Δ_pre : List (List VarSort)) {Δ Γ} {φ : FPOrdFormula sig Δ Γ}
    (hφ : IsFPC φ) : IsFPC (shiftPredFormula Δ_pre φ) := shiftPredFormula_isFrag Δ_pre hφ

/-- Weaken a formula with no free second-order variables (`Δ = []`) to arbitrary `Δ`. -/
def weakenEmptyPredFormula (Δ : List (List VarSort)) {Γ : List VarSort}
    (φ : FPOrdFormula sig [] Γ) : FPOrdFormula sig Δ Γ :=
  mapPredFormula (Δ := []) (Δ' := Δ) Fin.elim0 (fun j : Fin [].length ↦ j.elim0) φ

/-- Evaluating `weakenEmptyPredFormula Δ φ` under `I` agrees with `PredAssign.nil`. -/
lemma evalFormula_weakenEmptyPredFormula (A : Type u) [Fintype A] [TypedStructure sig A]
    {Δ : List (List VarSort)} {Γ : List VarSort} (I : PredAssign A Δ)
    (φ : FPOrdFormula sig [] Γ) (v : Tuple A Γ) :
    evalFormula A I (weakenEmptyPredFormula Δ φ) v ↔ evalFormula A PredAssign.nil φ v :=
  evalFormula_mapPredFormula A PredAssign.nil I Fin.elim0 (fun j : Fin [].length ↦ j.elim0)
    (fun j : Fin [].length ↦ j.elim0) φ v

/-- Fragment preservation for `weakenEmptyPredFormula`. -/
lemma weakenEmptyPredFormula_isFrag {a b : Bool} (Δ : List (List VarSort)) {Γ : List VarSort}
    {φ : FPOrdFormula sig [] Γ} (hφ : IsFormulaFrag a b φ) :
    IsFormulaFrag a b (weakenEmptyPredFormula Δ φ) := by
  unfold weakenEmptyPredFormula
  exact mapPredFormula_isFrag (Δ := []) (Δ' := Δ) Fin.elim0 (fun j : Fin [].length ↦ j.elim0) hφ

/-- `IsFPC` preservation for `weakenEmptyPredFormula`. -/
lemma weakenEmptyPredFormula_isFPC (Δ : List (List VarSort)) {Γ : List VarSort}
    {φ : FPOrdFormula sig [] Γ} (hφ : IsFPC φ) :
    IsFPC (weakenEmptyPredFormula Δ φ) := weakenEmptyPredFormula_isFrag Δ hφ

/-- Appending a singleton predicate assignment `[X]` to `I` equals `PredAssign.cons X I`. -/
lemma appendPredAssign_cons_nil {A : Type u} [Fintype A] {w : List VarSort}
    {Δ : List (List VarSort)} (X : Tuple A w → Prop) (I : PredAssign A Δ) :
    appendPredAssign (PredAssign.cons X PredAssign.nil) I = PredAssign.cons X I := by
  funext ⟨j, hj⟩; cases j with | zero => rfl | succ _ => rfl

/-- Insert sort profile `w₀` at index `k` in second-order context `Δ`. -/
@[expose] def insertPredCtx : ℕ → List VarSort → List (List VarSort) → List (List VarSort)
  | 0, w₀, Δ => w₀ :: Δ
  | _ + 1, w₀, [] => [w₀]
  | k + 1, w₀, w :: Δ => w :: insertPredCtx k w₀ Δ

@[simp] lemma insertPredCtx_zero (w₀ : List VarSort) (Δ : List (List VarSort)) :
    insertPredCtx 0 w₀ Δ = w₀ :: Δ := rfl

@[simp] lemma insertPredCtx_succ_nil (k : ℕ) (w₀ : List VarSort) :
    insertPredCtx (k + 1) w₀ [] = [w₀] := rfl

@[simp] lemma insertPredCtx_succ_cons (k : ℕ) (w₀ w : List VarSort) (Δ : List (List VarSort)) :
    insertPredCtx (k + 1) w₀ (w :: Δ) = w :: insertPredCtx k w₀ Δ := rfl

private def splitPredIdx (w₀ : List VarSort) :
    ∀ (k : ℕ) (Δ : List (List VarSort)) (j : Fin (insertPredCtx k w₀ Δ).length),
      Sum (PLift ((insertPredCtx k w₀ Δ)[j] = w₀))
          { j' : Fin Δ.length // (insertPredCtx k w₀ Δ)[j] = Δ[j'] }
  | 0, _, ⟨0, _⟩ => .inl ⟨rfl⟩
  | 0, _, ⟨m + 1, hm⟩ => .inr ⟨⟨m, Nat.lt_of_succ_lt_succ hm⟩, rfl⟩
  | _ + 1, [], ⟨0, _⟩ => .inl ⟨rfl⟩
  | _ + 1, [], ⟨m + 1, hm⟩ => by simp [insertPredCtx] at hm
  | k + 1, _ :: _, ⟨0, _⟩ => .inr ⟨⟨0, Nat.succ_pos _⟩, rfl⟩
  | k + 1, _ :: Δ, ⟨m + 1, hm⟩ =>
    match splitPredIdx w₀ k Δ ⟨m, Nat.lt_of_succ_lt_succ hm⟩ with
    | .inl ⟨hw⟩ => .inl ⟨hw⟩
    | .inr ⟨j', hj'⟩ => .inr ⟨j'.succ, hj'⟩

/-- Insert predicate `X` at index `k` in second-order predicate assignment `I`. -/
@[expose]
def insertPredAssignCtx {A : Type u} [Fintype A] {w₀ : List VarSort} :
    ∀ (k : ℕ) {Δ : List (List VarSort)},
      (Tuple A w₀ → Prop) → PredAssign A Δ → PredAssign A (insertPredCtx k w₀ Δ)
  | 0, _, X, I => PredAssign.cons X I
  | _ + 1, [], X, _ => PredAssign.cons X PredAssign.nil
  | k + 1, _ :: _, X, I =>
    PredAssign.cons (I ⟨0, Nat.succ_pos _⟩) (insertPredAssignCtx k X (fun j ↦ I j.succ))

private lemma insertPredAssignCtx_split {A : Type u} [Fintype A] {w₀ : List VarSort}
    (X : Tuple A w₀ → Prop) :
    ∀ (k : ℕ) (Δ : List (List VarSort)) (I : PredAssign A Δ)
      (j : Fin (insertPredCtx k w₀ Δ).length) (xs : Tuple A ((insertPredCtx k w₀ Δ)[j])),
      match splitPredIdx w₀ k Δ j with
      | .inl ⟨hw⟩ => insertPredAssignCtx k X I j xs ↔ X (cast (congrArg (Tuple A) hw) xs)
      | .inr ⟨j', hj'⟩ =>
        insertPredAssignCtx k X I j xs ↔ I j' (cast (congrArg (Tuple A) hj') xs)
  | 0, _, _, ⟨0, _⟩, _ | 0, _, _, ⟨_ + 1, _⟩, _ | _ + 1, [], _, ⟨0, _⟩, _
  | _ + 1, _ :: _, _, ⟨0, _⟩, _ => Iff.rfl
  | _ + 1, [], _, ⟨_ + 1, hm⟩, _ => by simp [insertPredCtx] at hm
  | k + 1, _ :: Δ, I, ⟨m + 1, hm⟩, xs => by
    have ih := insertPredAssignCtx_split X k Δ (fun j ↦ I j.succ)
      ⟨m, Nat.lt_of_succ_lt_succ hm⟩ xs
    dsimp only [splitPredIdx]
    rcases h : splitPredIdx w₀ k Δ ⟨m, Nat.lt_of_succ_lt_succ hm⟩ with ⟨hw⟩ | ⟨j', hj'⟩ <;>
      · rw [h] at ih; exact ih

private def splitPredIdxEq {w₀ : List VarSort} {k : ℕ} {Δ₀ Δ : List (List VarSort)}
    (hΔ : Δ₀ = insertPredCtx k w₀ Δ) (j : Fin Δ₀.length) :
    Sum (PLift (Δ₀[j] = w₀)) { j' : Fin Δ.length // Δ₀[j] = Δ[j'] } :=
  Eq.rec (motive := fun D _ ↦ ∀ j : Fin D.length,
    Sum (PLift (D[j] = w₀)) { j' : Fin Δ.length // D[j] = Δ[j'] })
    (splitPredIdx w₀ k Δ) hΔ.symm j

private lemma splitPredIdxEq_eval {A : Type u} [Fintype A] {w₀ : List VarSort} {k : ℕ}
    {Δ₀ Δ : List (List VarSort)} (hΔ : Δ₀ = insertPredCtx k w₀ Δ)
    (X : Tuple A w₀ → Prop) (I : PredAssign A Δ) (j : Fin Δ₀.length) (xs : Tuple A (Δ₀[j])) :
    match splitPredIdxEq hΔ j with
    | .inl ⟨hw⟩ => (hΔ.symm ▸ insertPredAssignCtx k X I) j xs ↔ X (cast (congrArg (Tuple A) hw) xs)
    | .inr ⟨j', hj'⟩ =>
      (hΔ.symm ▸ insertPredAssignCtx k X I) j xs ↔ I j' (cast (congrArg (Tuple A) hj') xs) := by
  subst hΔ; have h := insertPredAssignCtx_split X k Δ I j xs
  rcases hs : splitPredIdx w₀ k Δ j with ⟨hw⟩ | ⟨j', hj'⟩ <;>
    · rw [hs] at h; simpa [splitPredIdxEq, hs] using h

private lemma cons_cast_insertPredAssignCtx {A : Type u} [Fintype A] {w w₀ : List VarSort}
    {k : ℕ} {Δ₀ Δ : List (List VarSort)} (hΔ : Δ₀ = insertPredCtx k w₀ Δ)
    (hΔ' : w :: Δ₀ = insertPredCtx (k + 1) w₀ (w :: Δ))
    (Y : Tuple A w → Prop) (X : Tuple A w₀ → Prop) (I : PredAssign A Δ) :
    PredAssign.cons Y (hΔ.symm ▸ insertPredAssignCtx k X I) =
      hΔ'.symm ▸ insertPredAssignCtx (k + 1) X (PredAssign.cons Y I) := by subst hΔ; rfl

mutual
  private def substPredTermAtAux (w₀ : List VarSort) (k : ℕ) {Δ₀ Δ : List (List VarSort)}
      (hΔ : Δ₀ = insertPredCtx k w₀ Δ) {Γ : List VarSort}
      (ψ : FPOrdFormula sig Δ (w₀ ++ Γ)) {s : VarSort}
      (t : FPOrdTerm sig Δ₀ Γ s) : FPOrdTerm sig Δ Γ s :=
    match t with
    | .var i => .var i
    | .count φ => .count (substPredAtAux w₀ k hΔ (weakenMidFormula w₀ [.elem] Γ ψ) φ)
  termination_by structural t

  private def substPredAtAux (w₀ : List VarSort) (k : ℕ) {Δ₀ Δ : List (List VarSort)}
      (hΔ : Δ₀ = insertPredCtx k w₀ Δ) {Γ : List VarSort}
      (ψ : FPOrdFormula sig Δ (w₀ ++ Γ)) (φ : FPOrdFormula sig Δ₀ Γ) : FPOrdFormula sig Δ Γ :=
    match φ with
    | .falsum => .falsum
    | .eq t₁ t₂ => .eq (substPredTermAtAux w₀ k hΔ ψ t₁) (substPredTermAtAux w₀ k hΔ ψ t₂)
    | .leNumb t₁ t₂ =>
      .leNumb (substPredTermAtAux w₀ k hΔ ψ t₁) (substPredTermAtAux w₀ k hΔ ψ t₂)
    | .rel R ts => .rel R (fun i ↦ substPredTermAtAux w₀ k hΔ ψ (ts i))
    | .predVar j ts =>
      match splitPredIdxEq hΔ j with
      | .inl ⟨hw⟩ =>
        applyFormulaTerms ψ (castTermTuple hw (fun i ↦ substPredTermAtAux w₀ k hΔ ψ (ts i)))
      | .inr ⟨j', hj'⟩ =>
        .predVar j' (castTermTuple hj' (fun i ↦ substPredTermAtAux w₀ k hΔ ψ (ts i)))
    | .not φ => .not (substPredAtAux w₀ k hΔ ψ φ)
    | .and φ₁ φ₂ => .and (substPredAtAux w₀ k hΔ ψ φ₁) (substPredAtAux w₀ k hΔ ψ φ₂)
    | .or φ₁ φ₂ => .or (substPredAtAux w₀ k hΔ ψ φ₁) (substPredAtAux w₀ k hΔ ψ φ₂)
    | .imp φ₁ φ₂ => .imp (substPredAtAux w₀ k hΔ ψ φ₁) (substPredAtAux w₀ k hΔ ψ φ₂)
    | .all s φ => .all s (substPredAtAux w₀ k hΔ (weakenMidFormula w₀ [s] Γ ψ) φ)
    | .ex s φ => .ex s (substPredAtAux w₀ k hΔ (weakenMidFormula w₀ [s] Γ ψ) φ)
    | .ifp w step ts =>
      .ifp w (substPredAtAux w₀ (k + 1) (congrArg (w :: ·) hΔ)
          (weakenMidFormula w₀ w Γ (shiftPredFormula [w] ψ)) step)
        (fun i ↦ substPredTermAtAux w₀ k hΔ ψ (ts i))
    | .ord wp wt φ ts =>
      .ord wp wt (substPredAtAux w₀ k hΔ (weakenMidFormula w₀ (wp ++ (wt ++ wt)) Γ ψ) φ)
        (fun i ↦ substPredTermAtAux w₀ k hΔ ψ (ts i))
  termination_by structural φ
end

/-- Substitute `ψ` for the second-order variable at index `k` in a formula (`prelim.tex:15-16`). -/
def substPredAt (w₀ : List VarSort) (k : ℕ) {Δ : List (List VarSort)} {Γ : List VarSort}
    (ψ : FPOrdFormula sig Δ (w₀ ++ Γ))
    (φ : FPOrdFormula sig (insertPredCtx k w₀ Δ) Γ) : FPOrdFormula sig Δ Γ :=
  substPredAtAux w₀ k rfl ψ φ

private lemma weakenMid_consTuple_pred {A : Type u} [Fintype A] [TypedStructure sig A]
    (w₀ : List VarSort) (s : VarSort) {Δ : List (List VarSort)} {Γ : List VarSort}
    (I : PredAssign A Δ) (ψ : FPOrdFormula sig Δ (w₀ ++ Γ)) (a : SortVal A s) (v : Tuple A Γ) :
    (fun x ↦ evalFormula A I (weakenMidFormula w₀ [s] Γ ψ)
        (appendTuple x (consTuple a v))) =
      fun x ↦ evalFormula A I ψ (appendTuple x v) :=
  funext fun x ↦ propext (by
    rw [← appendTuple_nil_left nilTuple v, consTuple_appendTuple, evalFormula_weakenMidFormula,
      appendTuple_nil_left nilTuple v])

mutual
  private lemma evalTerm_substPredAtAux (A : Type u) [Fintype A] [TypedStructure sig A]
      (w₀ : List VarSort) (k : ℕ) {Δ₀ Δ : List (List VarSort)}
      (hΔ : Δ₀ = insertPredCtx k w₀ Δ) {Γ : List VarSort} {s : VarSort}
      (I : PredAssign A Δ) (ψ : FPOrdFormula sig Δ (w₀ ++ Γ))
      (t : FPOrdTerm sig Δ₀ Γ s) (v : Tuple A Γ) :
      evalTerm A I (substPredTermAtAux w₀ k hΔ ψ t) v =
        evalTerm A (hΔ.symm ▸ insertPredAssignCtx k
          (fun x ↦ evalFormula A I ψ (appendTuple x v)) I) t v := by
    match t with
    | .var _ => rfl
    | .count φ =>
      classical
      apply numbFin_injective; ext; simp only [substPredTermAtAux]
      rw [evalTerm_count, evalTerm_count]; congr 1; ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      let a' : SortVal A .elem := a
      have ih := evalFormula_substPredAtAux A w₀ k hΔ I (weakenMidFormula w₀ [.elem] Γ ψ) φ
        (consTuple a' v)
      rwa [weakenMid_consTuple_pred] at ih
  termination_by structural t

  private lemma evalFormula_substPredAtAux (A : Type u) [Fintype A] [TypedStructure sig A]
      (w₀ : List VarSort) (k : ℕ) {Δ₀ Δ : List (List VarSort)}
      (hΔ : Δ₀ = insertPredCtx k w₀ Δ) {Γ : List VarSort}
      (I : PredAssign A Δ) (ψ : FPOrdFormula sig Δ (w₀ ++ Γ))
      (φ : FPOrdFormula sig Δ₀ Γ) (v : Tuple A Γ) :
      evalFormula A I (substPredAtAux w₀ k hΔ ψ φ) v ↔
        evalFormula A (hΔ.symm ▸ insertPredAssignCtx k
          (fun x ↦ evalFormula A I ψ (appendTuple x v)) I) φ v := by
    let X : Tuple A w₀ → Prop := fun x ↦ evalFormula A I ψ (appendTuple x v)
    match φ with
    | .falsum => exact Iff.rfl
    | .eq t₁ t₂ | .leNumb t₁ t₂ =>
      simp only [substPredAtAux, evalFormula_eq, evalFormula_leNumb]
      rw [evalTerm_substPredAtAux A w₀ k hΔ I ψ t₁ v, evalTerm_substPredAtAux A w₀ k hΔ I ψ t₂ v]
    | .rel _ ts =>
      simp only [substPredAtAux, evalFormula_rel]
      apply iff_of_eq; congr 1; funext i; exact evalTerm_substPredAtAux A w₀ k hΔ I ψ (ts i) v
    | .predVar j ts =>
      have hts : (fun i ↦ evalTerm A I (substPredTermAtAux w₀ k hΔ ψ (ts i)) v) =
          fun i ↦ evalTerm A (hΔ.symm ▸ insertPredAssignCtx k X I) (ts i) v :=
        funext fun i ↦ evalTerm_substPredAtAux A w₀ k hΔ I ψ (ts i) v
      have hsp := splitPredIdxEq_eval hΔ X I j
        (fun i ↦ evalTerm A (hΔ.symm ▸ insertPredAssignCtx k X I) (ts i) v)
      dsimp only [substPredAtAux]; rw [evalFormula_predVar]
      rcases hcase : splitPredIdxEq hΔ j with ⟨_⟩ | ⟨_, _⟩ <;> rw [hcase] at hsp
      · rw [evalFormula_applyFormulaTerms, evalTerm_castTermTuple, hts]; exact hsp.symm
      · rw [evalFormula_predVar, evalTerm_castTermTuple, hts]; exact hsp.symm
    | .not φ => exact not_congr (evalFormula_substPredAtAux A w₀ k hΔ I ψ φ v)
    | .and φ₁ φ₂ =>
      exact and_congr (evalFormula_substPredAtAux A w₀ k hΔ I ψ φ₁ v)
        (evalFormula_substPredAtAux A w₀ k hΔ I ψ φ₂ v)
    | .or φ₁ φ₂ =>
      exact or_congr (evalFormula_substPredAtAux A w₀ k hΔ I ψ φ₁ v)
        (evalFormula_substPredAtAux A w₀ k hΔ I ψ φ₂ v)
    | .imp φ₁ φ₂ =>
      exact imp_congr (evalFormula_substPredAtAux A w₀ k hΔ I ψ φ₁ v)
        (evalFormula_substPredAtAux A w₀ k hΔ I ψ φ₂ v)
    | .all s φ =>
      simp only [substPredAtAux, evalFormula_all]; refine forall_congr' fun a ↦ ?_
      have ih := evalFormula_substPredAtAux A w₀ k hΔ I (weakenMidFormula w₀ [s] Γ ψ) φ
        (consTuple a v)
      rwa [weakenMid_consTuple_pred] at ih
    | .ex s φ =>
      simp only [substPredAtAux, evalFormula_ex]; refine exists_congr fun a ↦ ?_
      have ih := evalFormula_substPredAtAux A w₀ k hΔ I (weakenMidFormula w₀ [s] Γ ψ) φ
        (consTuple a v)
      rwa [weakenMid_consTuple_pred] at ih
    | .ifp w step ts =>
      simp only [substPredAtAux, evalFormula_ifp]
      rw [show (fun i ↦ evalTerm A I (substPredTermAtAux w₀ k hΔ ψ (ts i)) v) =
          fun i ↦ evalTerm A (hΔ.symm ▸ insertPredAssignCtx k X I) (ts i) v from
        funext fun i ↦ evalTerm_substPredAtAux A w₀ k hΔ I ψ (ts i) v]
      refine ifpIter_equiv (Equiv.refl _) _ _ (fun Y₁ Y₂ hY a ↦ ?_) _ _
      rw [show Y₂ = Y₁ from funext fun x ↦ propext (hY x)]
      have hψ : (fun x ↦ evalFormula A (PredAssign.cons Y₁ I) (weakenMidFormula w₀ w Γ
          (shiftPredFormula [w] ψ)) (appendTuple x (appendTuple a v))) = X := funext fun x ↦
        propext (by rw [evalFormula_weakenMidFormula, ← appendPredAssign_cons_nil Y₁ I,
          evalFormula_shiftPredFormula])
      rw [cons_cast_insertPredAssignCtx hΔ (congrArg (w :: ·) hΔ) Y₁ X I, ← hψ]
      exact evalFormula_substPredAtAux A w₀ (k + 1) (congrArg (w :: ·) hΔ)
        (PredAssign.cons Y₁ I) (weakenMidFormula w₀ w Γ (shiftPredFormula [w] ψ)) step _
    | .ord wp wt φ ts =>
      simp only [substPredAtAux, evalFormula_ord]
      have hR : (fun pst ↦ evalFormula A I (substPredAtAux w₀ k hΔ
            (weakenMidFormula w₀ (wp ++ (wt ++ wt)) Γ ψ) φ) (appendTuple pst v)) =
          fun pst ↦ evalFormula A (hΔ.symm ▸ insertPredAssignCtx k X I) φ (appendTuple pst v) :=
        funext fun pst ↦ propext (by
          have hψ : (fun x ↦ evalFormula A I (weakenMidFormula w₀ (wp ++ (wt ++ wt)) Γ ψ)
                (appendTuple x (appendTuple pst v))) = X :=
            funext fun x ↦ propext (evalFormula_weakenMidFormula A I w₀ _ Γ ψ x pst v)
          simpa [hψ] using evalFormula_substPredAtAux A w₀ k hΔ I
            (weakenMidFormula w₀ (wp ++ (wt ++ wt)) Γ ψ) φ (appendTuple pst v))
      rw [show (fun i ↦ numbFin (evalTerm A I (substPredTermAtAux w₀ k hΔ ψ (ts i)) v)) =
          fun i ↦ numbFin (evalTerm A (hΔ.symm ▸ insertPredAssignCtx k X I) (ts i) v) from
        funext fun i ↦ by rw [evalTerm_substPredAtAux], hR]
  termination_by structural φ
end

theorem evalFormula_substPredAt (A : Type u) [Fintype A] [TypedStructure sig A]
    (w₀ : List VarSort) (k : ℕ) {Δ : List (List VarSort)} {Γ : List VarSort}
    (I : PredAssign A Δ) (ψ : FPOrdFormula sig Δ (w₀ ++ Γ))
    (φ : FPOrdFormula sig (insertPredCtx k w₀ Δ) Γ) (v : Tuple A Γ) :
    evalFormula A I (substPredAt w₀ k ψ φ) v ↔
      evalFormula A (insertPredAssignCtx k (fun x ↦ evalFormula A I ψ (appendTuple x v)) I)
        φ v :=
  evalFormula_substPredAtAux A w₀ k rfl I ψ φ v

mutual
  private lemma substPredTermAt_isFragAux {a b : Bool} (w₀ : List VarSort) (k : ℕ)
      {Δ₀ Δ : List (List VarSort)} (hΔ : Δ₀ = insertPredCtx k w₀ Δ) {Γ : List VarSort} {s : VarSort}
      {ψ : FPOrdFormula sig Δ (w₀ ++ Γ)} (hψ : IsFragFormula a b ψ)
      (t : FPOrdTerm sig Δ₀ Γ s) (ht : IsFragTerm a b t) :
      IsFragTerm a b (substPredTermAtAux w₀ k hΔ ψ t) := by
    match t with
    | .var _ => trivial
    | .count φ =>
      exact ⟨ht.1, substPredAt_isFragAux w₀ k hΔ (weakenMidFormula_isFrag w₀ [.elem] Γ hψ) φ ht.2⟩
  termination_by structural t

  private lemma substPredAt_isFragAux {a b : Bool} (w₀ : List VarSort) (k : ℕ)
      {Δ₀ Δ : List (List VarSort)} (hΔ : Δ₀ = insertPredCtx k w₀ Δ) {Γ : List VarSort}
      {ψ : FPOrdFormula sig Δ (w₀ ++ Γ)} (hψ : IsFragFormula a b ψ)
      (φ : FPOrdFormula sig Δ₀ Γ) (hφ : IsFragFormula a b φ) :
      IsFragFormula a b (substPredAtAux w₀ k hΔ ψ φ) := by
    match φ with
    | .falsum => trivial
    | .eq _ _ | .leNumb _ _ =>
      exact ⟨substPredTermAt_isFragAux w₀ k hΔ hψ _ hφ.1,
        substPredTermAt_isFragAux w₀ k hΔ hψ _ hφ.2⟩
    | .rel _ ts => exact fun i ↦ substPredTermAt_isFragAux w₀ k hΔ hψ (ts i) (hφ i)
    | .predVar j ts =>
      dsimp only [substPredAtAux]
      have hts := fun i ↦ substPredTermAt_isFragAux w₀ k hΔ hψ (ts i) (hφ i)
      cases splitPredIdxEq hΔ j with
      | inl _ => exact applyFormulaTerms_isFrag hψ (pred_castTermTuple _ _ hts)
      | inr _ => exact pred_castTermTuple _ _ hts
    | .not φ => exact substPredAt_isFragAux w₀ k hΔ hψ φ hφ
    | .and _ _ | .or _ _ | .imp _ _ =>
      exact ⟨substPredAt_isFragAux w₀ k hΔ hψ _ hφ.1, substPredAt_isFragAux w₀ k hΔ hψ _ hφ.2⟩
    | .all s φ | .ex s φ =>
      exact substPredAt_isFragAux w₀ k hΔ (weakenMidFormula_isFrag w₀ [s] Γ hψ) φ hφ
    | .ifp w step ts =>
      exact ⟨hφ.1, substPredAt_isFragAux w₀ (k + 1) (congrArg (w :: ·) hΔ)
        (weakenMidFormula_isFrag w₀ w Γ (shiftPredFormula_isFrag [w] hψ)) step hφ.2.1,
        fun i ↦ substPredTermAt_isFragAux w₀ k hΔ hψ (ts i) (hφ.2.2 i)⟩
    | .ord _ _ _ _ => exact False.elim hφ
  termination_by structural φ
end

lemma substPredAt_isFrag {a b : Bool} (w₀ : List VarSort) (k : ℕ)
    {Δ : List (List VarSort)} {Γ : List VarSort} {ψ : FPOrdFormula sig Δ (w₀ ++ Γ)}
    {φ : FPOrdFormula sig (insertPredCtx k w₀ Δ) Γ}
    (hψ : IsFormulaFrag a b ψ) (hφ : IsFormulaFrag a b φ) :
    IsFormulaFrag a b (substPredAt w₀ k ψ φ) := substPredAt_isFragAux w₀ k rfl hψ φ hφ

/-- Substitute `ψ` for the leading second-order predicate variable (index `0`) of `φ`
(`prelim.tex:15-16`). -/
def substPred0 {w₀ : List VarSort} {Δ : List (List VarSort)} {Γ : List VarSort}
    (ψ : FPOrdFormula sig Δ (w₀ ++ Γ)) (φ : FPOrdFormula sig (w₀ :: Δ) Γ) :
    FPOrdFormula sig Δ Γ :=
  substPredAt w₀ 0 ψ φ

theorem evalFormula_substPred0 (A : Type u) [Fintype A] [TypedStructure sig A]
    {w₀ : List VarSort} {Δ : List (List VarSort)} {Γ : List VarSort} (I : PredAssign A Δ)
    (ψ : FPOrdFormula sig Δ (w₀ ++ Γ)) (φ : FPOrdFormula sig (w₀ :: Δ) Γ) (v : Tuple A Γ) :
    evalFormula A I (substPred0 ψ φ) v ↔
      evalFormula A (PredAssign.cons (fun x ↦ evalFormula A I ψ (appendTuple x v)) I) φ v :=
  evalFormula_substPredAt A w₀ 0 I ψ φ v

lemma substPred0_isFrag {a b : Bool} {w₀ : List VarSort} {Δ : List (List VarSort)}
    {Γ : List VarSort} {ψ : FPOrdFormula sig Δ (w₀ ++ Γ)}
    {φ : FPOrdFormula sig (w₀ :: Δ) Γ} (hψ : IsFormulaFrag a b ψ) (hφ : IsFormulaFrag a b φ) :
    IsFormulaFrag a b (substPred0 ψ φ) := substPredAt_isFrag w₀ 0 hψ hφ
section
variable {w₀ Δ Γ} {ψ : FPOrdFormula sig Δ (w₀ ++ Γ)} {φ : FPOrdFormula sig (w₀ :: Δ) Γ}
lemma substPred0_isFO (hψ : IsFO ψ) (hφ : IsFO φ) : IsFO (substPred0 ψ φ) := substPred0_isFrag hψ hφ
lemma substPred0_isFP (hψ : IsFP ψ) (hφ : IsFP φ) : IsFP (substPred0 ψ φ) := substPred0_isFrag hψ hφ
lemma substPred0_isFPC (hψ : IsFPC ψ) (hφ : IsFPC φ) :
    IsFPC (substPred0 ψ φ) := substPred0_isFrag hψ hφ
end

/-- Lift a closed-second-order formula over `sigExtendRel sig w₀` into second-order context
`w₀ :: Δ` and first-order context `Γ₀ ++ Γ_extra`. -/
def liftSigRelToCtx {w₀ Γ₀ : List VarSort} (Δ : List (List VarSort)) (Γ_extra : List VarSort)
    (φ : FPOrdFormula (sigExtendRel sig w₀) [] Γ₀) :
    FPOrdFormula sig (w₀ :: Δ) (Γ₀ ++ Γ_extra) :=
  weakenRightFormula Γ₀ Γ_extra
    (mapPredFormula (Δ := [w₀]) (Δ' := w₀ :: Δ) (fun _ ↦ ⟨0, Nat.succ_pos _⟩)
      (fun ⟨j, hj⟩ ↦ by cases j with | zero => rfl | succ _ => simp at hj)
      (liftSigRelFormula φ))

theorem evalFormula_substPred0_liftSigRel (A : Type u) [Fintype A] [TypedStructure sig A]
    {w₀ Γ₀ : List VarSort} {Δ : List (List VarSort)} (Γ_extra : List VarSort)
    (I : PredAssign A Δ) (ψ : FPOrdFormula sig Δ (w₀ ++ (Γ₀ ++ Γ_extra)))
    (φ : FPOrdFormula (sigExtendRel sig w₀) [] Γ₀)
    (v₀ : Tuple A Γ₀) (v_ext : Tuple A Γ_extra) :
    evalFormula A I (substPred0 ψ (liftSigRelToCtx Δ Γ_extra φ)) (appendTuple v₀ v_ext) ↔
      @evalFormula (sigExtendRel sig w₀) A _
        (structExtendRel (fun x ↦ evalFormula A I ψ (appendTuple x (appendTuple v₀ v_ext))))
        [] Γ₀ PredAssign.nil φ v₀ := by
  rw [evalFormula_substPred0, liftSigRelToCtx, evalFormula_weakenRightFormula]
  let X : Tuple A w₀ → Prop := fun x ↦ evalFormula A I ψ (appendTuple x (appendTuple v₀ v_ext))
  exact (evalFormula_mapPredFormula A (PredAssign.cons X PredAssign.nil) (PredAssign.cons X I)
    (fun _ ↦ ⟨0, Nat.succ_pos _⟩)
    (fun ⟨j, hj⟩ ↦ by cases j with | zero => rfl | succ _ => simp at hj)
    (fun ⟨j, hj⟩ _ ↦ by cases j with | zero => exact Iff.rfl | succ _ => simp at hj)
    (liftSigRelFormula φ) v₀).trans (evalFormula_liftSigRelFormula A X PredAssign.nil φ v₀)

section
variable {w₀ Γ₀ : List VarSort} (Δ : List (List VarSort)) (Γ_extra : List VarSort)
  {φ : FPOrdFormula (sigExtendRel sig w₀) [] Γ₀}
private lemma liftSigRelToCtx_isFrag {a b : Bool} (h : IsFormulaFrag a b φ) :
    IsFormulaFrag a b (liftSigRelToCtx Δ Γ_extra φ) :=
  weakenRightFormula_isFrag Γ₀ Γ_extra (mapPredFormula_isFrag _ _ (liftSigRelFormula_isFrag h))
lemma liftSigRelToCtx_isFO (h : IsFO φ) :
    IsFO (liftSigRelToCtx Δ Γ_extra φ) := liftSigRelToCtx_isFrag Δ Γ_extra h
lemma liftSigRelToCtx_isFP (h : IsFP φ) :
    IsFP (liftSigRelToCtx Δ Γ_extra φ) := liftSigRelToCtx_isFrag Δ Γ_extra h
lemma liftSigRelToCtx_isFPC (h : IsFPC φ) :
    IsFPC (liftSigRelToCtx Δ Γ_extra φ) := liftSigRelToCtx_isFrag Δ Γ_extra h
end

end PredSubst

/-! ### Permutation-Graph (`Bij`), Inverse, and Composition Formulas -/

section PermGraphs
variable {sig : TypedRelSig.{v}}

section
variable {Δ : List (List VarSort)} {Γ : List VarSort} (wt : List VarSort) (j : Fin Δ.length)
  (hj : Δ[j] = wt ++ wt) (p₁ p₂ : Fin wt.length → Fin Γ.length)
  (hp₁ : ∀ i, Γ[p₁ i] = wt[i]) (hp₂ : ∀ i, Γ[p₂ i] = wt[i])

private def predPairAt : FPOrdFormula sig Δ Γ :=
  .predVar j (castTermTuple hj.symm fun i ↦
    if h : i.val < wt.length then
      varAt (p₁ ⟨i.val, h⟩) ((hp₁ ⟨i.val, h⟩).trans (List.getElem_append_left h).symm)
    else
      have hi : i.val < wt.length + wt.length := by simpa [List.length_append] using i.isLt
      varAt (p₂ ⟨i.val - wt.length, by omega⟩)
        ((hp₂ ⟨i.val - wt.length, by omega⟩).trans
          (List.getElem_append_right (Nat.le_of_not_lt h)).symm))

private lemma predPairAt_isFO : IsFO (predPairAt (sig := sig) wt j hj p₁ p₂ hp₁ hp₂) :=
  predVar_isFO j (pred_castTermTuple _ _ fun _ ↦ by split_ifs <;> exact varAt_isFrag _ _)

private lemma evalFormula_predPairAt (A : Type u) [Fintype A] [TypedStructure sig A]
    (I : PredAssign A Δ) (v : Tuple A Γ) (s t : Tuple A wt)
    (hs : ∀ i, HEq (v (p₁ i)) (s i)) (ht : ∀ i, HEq (v (p₂ i)) (t i)) :
    evalFormula A I (predPairAt (sig := sig) wt j hj p₁ p₂ hp₁ hp₂) v ↔
      I j (cast (congrArg (Tuple A) hj.symm) (appendTuple s t)) := by
  simp only [predPairAt, evalFormula_predVar, evalTerm_castTermTuple]
  apply iff_of_eq; congr 2; ext i; split_ifs with h
  · exact evalTerm_varAt_heq A I _ _ v
      ((hs ⟨i.val, h⟩).trans (appendTuple_get_left_heq s t (j := ⟨i.val, h⟩) rfl).symm)
  · have hi : i.val < wt.length + wt.length := by simpa [List.length_append] using i.isLt
    exact evalTerm_varAt_heq A I _ _ v ((ht _).trans (appendTuple_get_right_heq s t
      (j := ⟨i.val - wt.length, by omega⟩) (by dsimp; omega)).symm)
end

section
variable {Δ : List (List VarSort)} {Γ : List VarSort} (wt : List VarSort)
  (p₁ p₂ : Fin wt.length → Fin Γ.length) (hp₁ : ∀ i, Γ[p₁ i] = wt[i]) (hp₂ : ∀ i, Γ[p₂ i] = wt[i])

private def eqTupleAt : FPOrdFormula sig Δ Γ :=
  conjList (List.ofFn fun i : Fin wt.length ↦ .eq (varAt (p₁ i) (hp₁ i)) (varAt (p₂ i) (hp₂ i)))

private lemma eqTupleAt_isFO : IsFO (eqTupleAt (sig := sig) (Δ := Δ) wt p₁ p₂ hp₁ hp₂) :=
  conjList_isFO fun _ hψ ↦ by
    rcases List.mem_ofFn.mp hψ with ⟨_, rfl⟩; exact eq_isFO (varAt_isFrag _ _) (varAt_isFrag _ _)

private lemma evalFormula_eqTupleAt (A : Type u) [Fintype A] [TypedStructure sig A]
    (I : PredAssign A Δ) (v : Tuple A Γ) (t₁ t₂ : Tuple A wt)
    (h₁ : ∀ i, HEq (v (p₁ i)) (t₁ i)) (h₂ : ∀ i, HEq (v (p₂ i)) (t₂ i)) :
    evalFormula A I (eqTupleAt (sig := sig) wt p₁ p₂ hp₁ hp₂) v ↔ t₁ = t₂ := by
  simp only [eqTupleAt, evalFormula_conjList]; constructor
  · intro h; ext i; have hi := h _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
    rw [evalFormula_eq, evalTerm_varAt_heq A I _ _ v (h₁ i),
      evalTerm_varAt_heq A I _ _ v (h₂ i)] at hi; exact hi
  · intro h ψ hψ; subst h; rcases List.mem_ofFn.mp hψ with ⟨i, rfl⟩
    rw [evalFormula_eq, evalTerm_varAt_heq A I _ _ v (h₁ i),
      evalTerm_varAt_heq A I _ _ v (h₂ i)]
end

/-- `FO` formula asserting that the second-order predicate `j` (of profile `wt ++ wt`) is the
graph of a permutation of `Tuple A wt` (`Bij(X)` in `appendix.tex:199`). -/
def isPermGraphFormula {Δ : List (List VarSort)} {Γ : List VarSort}
    (wt : List VarSort) (j : Fin Δ.length) (hj : Δ[j] = wt ++ wt) : FPOrdFormula sig Δ Γ :=
  let p0 {Γ'} : Fin wt.length → Fin (wt ++ Γ').length := fun i ↦ ⟨i.val, by simp; omega⟩
  let hp0 {Γ'} (i : Fin wt.length) : (wt ++ Γ')[p0 i] = wt[i] := List.getElem_append_left i.isLt
  let p1 {Γ'} : Fin wt.length → Fin (wt ++ (wt ++ Γ')).length :=
    fun i ↦ ⟨wt.length + i.val, by simp [List.length_append]; omega⟩
  let hp1 {Γ'} (i : Fin wt.length) : (wt ++ (wt ++ Γ'))[p1 i] = wt[i] := by
    simp [p1, List.getElem_append_right (Nat.le_add_right _ _), List.getElem_append_left i.isLt]
  let p2 : Fin wt.length → Fin (wt ++ (wt ++ (wt ++ Γ))).length :=
    fun i ↦ ⟨2 * wt.length + i.val, by simp [List.length_append]; omega⟩
  let hp2 (i : Fin wt.length) : (wt ++ (wt ++ (wt ++ Γ)))[p2 i] = wt[i] := by
    simp only [p2, Fin.getElem_fin]; rw [List.getElem_append_right (by omega),
      List.getElem_append_right (by omega), List.getElem_append_left (by omega)]; congr 1; omega
  .and (allTuple wt (exTuple wt (predPairAt wt j hj p1 p0 hp1 hp0)))
    (.and (allTuple wt (allTuple wt (allTuple wt
        (.imp (.and (predPairAt wt j hj p2 p1 hp2 hp1) (predPairAt wt j hj p2 p0 hp2 hp0))
          (eqTupleAt wt p1 p0 hp1 hp0)))))
      (allTuple wt (exTuple wt (predPairAt wt j hj p0 p1 hp0 hp1))))

lemma isPermGraphFormula_isFO {Δ : List (List VarSort)} {Γ : List VarSort}
    (wt : List VarSort) (j : Fin Δ.length) (hj : Δ[j] = wt ++ wt) :
    IsFO (isPermGraphFormula (sig := sig) (Γ := Γ) wt j hj) :=
  and_isFO (allTuple_isFO (exTuple_isFO (predPairAt_isFO _ _ _ _ _ _ _))) (and_isFO
    (allTuple_isFO (allTuple_isFO (allTuple_isFO (imp_isFO (and_isFO (predPairAt_isFO _ _ _ _ _ _ _)
      (predPairAt_isFO _ _ _ _ _ _ _)) (eqTupleAt_isFO _ _ _ _ _)))))
    (allTuple_isFO (exTuple_isFO (predPairAt_isFO _ _ _ _ _ _ _))))

private lemma isPermGraph_iff_total_func_surj {α : Type*} [Finite α] (R : α → α → Prop) :
    (∃ σ : Equiv.Perm α, ∀ s t, R s t ↔ σ s = t) ↔
      (∀ s, ∃ t, R s t) ∧ (∀ s t₁ t₂, R s t₁ → R s t₂ → t₁ = t₂) ∧ (∀ t, ∃ s, R s t) := by
  classical
  constructor
  · rintro ⟨σ, hσ⟩; exact ⟨fun s ↦ ⟨σ s, (hσ s (σ s)).mpr rfl⟩,
      fun s t₁ t₂ h₁ h₂ ↦ ((hσ s t₁).mp h₁).symm.trans ((hσ s t₂).mp h₂),
      fun t ↦ ⟨σ⁻¹ t, (hσ (σ⁻¹ t) t).mpr (σ.apply_symm_apply t)⟩⟩
  · rintro ⟨htot, hfun, hsurj⟩; let f : α → α := fun s ↦ (htot s).choose
    have hf : ∀ s t, R s t ↔ f s = t := fun s t ↦
      ⟨fun h ↦ hfun s (f s) t (htot s).choose_spec h, fun h ↦ h ▸ (htot s).choose_spec⟩
    have hfsurj : Function.Surjective f := fun t ↦ by
      obtain ⟨s, hs⟩ := hsurj t; exact ⟨s, (hf s t).mp hs⟩
    exact ⟨Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr hfsurj, hfsurj⟩, hf⟩

theorem evalFormula_isPermGraphFormula (A : Type u) [Fintype A] [TypedStructure sig A]
    {Δ : List (List VarSort)} {Γ : List VarSort} (I : PredAssign A Δ) (wt : List VarSort)
    (j : Fin Δ.length) (hj : Δ[j] = wt ++ wt) (v : Tuple A Γ) :
    evalFormula A I (isPermGraphFormula (sig := sig) wt j hj) v ↔
      ∃ σ : Equiv.Perm (Tuple A wt),
        IsPermGraph (fun st ↦ I j (cast (congrArg (Tuple A) hj.symm) st)) σ := by
  let R : Tuple A wt → Tuple A wt → Prop :=
    fun s t ↦ I j (cast (congrArg (Tuple A) hj.symm) (appendTuple s t))
  change _ ↔ ∃ σ : Equiv.Perm (Tuple A wt), ∀ s t, R s t ↔ σ s = t
  rw [isPermGraph_iff_total_func_surj R]
  simp only [isPermGraphFormula, evalFormula_and, evalFormula_allTuple, evalFormula_exTuple,
    evalFormula_imp]
  have h0 : ∀ {Γ'} (a : Tuple A wt) (u : Tuple A Γ') (i : Fin wt.length),
      HEq (appendTuple a u ⟨i.val, by simp; omega⟩) (a i) :=
    fun a u _ ↦ appendTuple_get_left_heq a u rfl
  have h1 : ∀ {Γ'} (a b : Tuple A wt) (u : Tuple A Γ') (i : Fin wt.length),
      HEq (appendTuple a (appendTuple b u) ⟨wt.length + i.val, by simp; omega⟩) (b i) :=
    fun a b u i ↦
      (appendTuple_get_right_heq a (appendTuple b u) (j := ⟨i.val, by simp; omega⟩) rfl).trans
        (appendTuple_get_left_heq b u rfl)
  have h2 : ∀ (a b c : Tuple A wt) (i : Fin wt.length), HEq (appendTuple a (appendTuple b
      (appendTuple c v)) ⟨2 * wt.length + i.val, by simp; omega⟩) (c i) := fun a b c i ↦
    (appendTuple_get_right_heq a _ (j := ⟨wt.length + i.val, by simp; omega⟩)
      (by dsimp; omega)).trans ((appendTuple_get_right_heq b _ (j := ⟨i.val, by simp; omega⟩)
        rfl).trans (appendTuple_get_left_heq c v rfl))
  refine and_congr (forall_congr' fun s ↦ exists_congr fun t ↦
      evalFormula_predPairAt wt j hj _ _ _ _ A I _ s t (h1 t s v) (h0 t _))
    (and_congr (forall_congr' fun s ↦ forall_congr' fun t₁ ↦ forall_congr' fun t₂ ↦ by
      rw [evalFormula_predPairAt wt j hj _ _ _ _ A I _ s t₁ (h2 t₂ t₁ s) (h1 t₂ t₁ _),
        evalFormula_predPairAt wt j hj _ _ _ _ A I _ s t₂ (h2 t₂ t₁ s) (h0 t₂ _),
        evalFormula_eqTupleAt wt _ _ _ _ A I _ t₁ t₂ (h1 t₂ t₁ _) (h0 t₂ _)]; exact and_imp)
      (forall_congr' fun t ↦ exists_congr fun s ↦
        evalFormula_predPairAt wt j hj _ _ _ _ A I _ s t (h0 s _) (h1 s t v)))

/-- Formula asserting that `φ(s, t, v)` defines a permutation graph on `Tuple A wt`
(`appendix.tex:199`). -/
def isPermGraphOfFormula {Δ : List (List VarSort)} {wt Γ : List VarSort}
    (φ : FPOrdFormula sig Δ ((wt ++ wt) ++ Γ)) : FPOrdFormula sig Δ Γ :=
  substPred0 φ (isPermGraphFormula wt ⟨0, Nat.succ_pos _⟩ rfl)

theorem evalFormula_isPermGraphOfFormula (A : Type u) [Fintype A] [TypedStructure sig A]
    {Δ : List (List VarSort)} {wt Γ : List VarSort} (I : PredAssign A Δ)
    (φ : FPOrdFormula sig Δ ((wt ++ wt) ++ Γ)) (v : Tuple A Γ) :
    evalFormula A I (isPermGraphOfFormula φ) v ↔
      ∃ σ : Equiv.Perm (Tuple A wt),
        IsPermGraph (fun st ↦ evalFormula A I φ (appendTuple st v)) σ := by
  rw [isPermGraphOfFormula, evalFormula_substPred0, evalFormula_isPermGraphFormula]; rfl

section
variable {Δ wt Γ} {φ : FPOrdFormula sig Δ ((wt ++ wt) ++ Γ)}
lemma isPermGraphOfFormula_isFO (h : IsFO φ) : IsFO (isPermGraphOfFormula φ) :=
  substPred0_isFO h (isPermGraphFormula_isFO wt _ rfl)
lemma isPermGraphOfFormula_isFP (h : IsFP φ) : IsFP (isPermGraphOfFormula φ) :=
  substPred0_isFP h (isPermGraphFormula_isFO wt _ rfl).toIsFP
lemma isPermGraphOfFormula_isFPC (h : IsFPC φ) : IsFPC (isPermGraphOfFormula φ) :=
  substPred0_isFPC h (isPermGraphFormula_isFO wt _ rfl).toIsFPC
end

/-- Inverse relation formula `R⁻¹(s, t) := R(t, s)` on `(wt ++ wt) ++ Γ`. -/
def permInvFormula {Δ : List (List VarSort)} {wt Γ : List VarSort}
    (φ : FPOrdFormula sig Δ ((wt ++ wt) ++ Γ)) : FPOrdFormula sig Δ ((wt ++ wt) ++ Γ) :=
  castCtxFormula (List.append_assoc wt wt Γ).symm
    (swapPrefixFormula wt wt Γ (castCtxFormula (List.append_assoc wt wt Γ) φ))

lemma evalFormula_permInvFormula (A : Type u) [Fintype A] [TypedStructure sig A]
    {Δ wt Γ} (I : PredAssign A Δ) (φ : FPOrdFormula sig Δ ((wt ++ wt) ++ Γ))
    (s t : Tuple A wt) (v : Tuple A Γ) :
    evalFormula A I (permInvFormula φ) (appendTuple (appendTuple s t) v) ↔
      evalFormula A I φ (appendTuple (appendTuple t s) v) := by
  rw [permInvFormula, evalFormula_castCtxFormula, appendTuple_assoc,
    evalFormula_swapPrefixFormula, evalFormula_castCtxFormula, cast_appendTuple_symm]

lemma isPermGraph_permInvFormula (A : Type u) [Fintype A] [TypedStructure sig A]
    {Δ wt Γ} (I : PredAssign A Δ) {φ : FPOrdFormula sig Δ ((wt ++ wt) ++ Γ)}
    {v : Tuple A Γ} {σ : Equiv.Perm (Tuple A wt)}
    (hσ : IsPermGraph (fun st ↦ evalFormula A I φ (appendTuple st v)) σ) :
    IsPermGraph (fun st ↦ evalFormula A I (permInvFormula φ) (appendTuple st v)) σ⁻¹ := by
  intro s t; dsimp only; rw [evalFormula_permInvFormula]
  exact (hσ t s).trans ⟨fun h ↦ h ▸ σ.symm_apply_apply t, fun h ↦ h ▸ σ.apply_symm_apply s⟩

private lemma permInvFormula_isFrag {a b : Bool} {Δ wt Γ}
    {φ : FPOrdFormula sig Δ ((wt ++ wt) ++ Γ)} (h : IsFormulaFrag a b φ) :
    IsFormulaFrag a b (permInvFormula φ) :=
  castCtxFormula_isFrag _ (swapPrefixFormula_isFrag _ _ _ (castCtxFormula_isFrag _ h))
section
variable {Δ wt Γ} {φ : FPOrdFormula sig Δ ((wt ++ wt) ++ Γ)}
lemma permInvFormula_isFO (h : IsFO φ) : IsFO (permInvFormula φ) := permInvFormula_isFrag h
lemma permInvFormula_isFP (h : IsFP φ) : IsFP (permInvFormula φ) := permInvFormula_isFrag h
lemma permInvFormula_isFPC (h : IsFPC φ) : IsFPC (permInvFormula φ) := permInvFormula_isFrag h
end

private def permCompLeft {Δ : List (List VarSort)} {wt Γ : List VarSort}
    (φ₁ : FPOrdFormula sig Δ ((wt ++ wt) ++ Γ)) : FPOrdFormula sig Δ (wt ++ ((wt ++ wt) ++ Γ)) :=
  castCtxFormula (congrArg (wt ++ ·) (List.append_assoc wt wt Γ).symm)
    (castCtxFormula (List.append_assoc wt wt (wt ++ Γ))
      (weakenMidFormula (wt ++ wt) wt Γ (permInvFormula φ₁)))

private def permCompRight {Δ : List (List VarSort)} {wt Γ : List VarSort}
    (φ₂ : FPOrdFormula sig Δ ((wt ++ wt) ++ Γ)) : FPOrdFormula sig Δ (wt ++ ((wt ++ wt) ++ Γ)) :=
  castCtxFormula (congrArg (wt ++ ·) (List.append_assoc wt wt Γ).symm)
    (weakenMidFormula wt wt (wt ++ Γ) (castCtxFormula (List.append_assoc wt wt Γ) φ₂))

/-- Relational composition `∃ z, φ₁(x, z) ∧ φ₂(z, y)`, representing `σ₂ * σ₁` when `φ₁` defines
`σ₁` and `φ₂` defines `σ₂` (`appendix.tex:175-185`). -/
def permCompFormula {Δ : List (List VarSort)} {wt Γ : List VarSort}
    (φ₁ φ₂ : FPOrdFormula sig Δ ((wt ++ wt) ++ Γ)) : FPOrdFormula sig Δ ((wt ++ wt) ++ Γ) :=
  exTuple wt (.and (permCompLeft φ₁) (permCompRight φ₂))

lemma evalFormula_permCompFormula (A : Type u) [Fintype A] [TypedStructure sig A]
    {Δ wt Γ} (I : PredAssign A Δ) (φ₁ φ₂ : FPOrdFormula sig Δ ((wt ++ wt) ++ Γ))
    (x y : Tuple A wt) (v : Tuple A Γ) :
    evalFormula A I (permCompFormula φ₁ φ₂) (appendTuple (appendTuple x y) v) ↔
      ∃ z : Tuple A wt, evalFormula A I φ₁ (appendTuple (appendTuple x z) v) ∧
        evalFormula A I φ₂ (appendTuple (appendTuple z y) v) := by
  simp only [permCompFormula, evalFormula_exTuple, evalFormula_and]
  refine exists_congr fun z ↦ and_congr ?_ ?_
  · rw [permCompLeft, evalFormula_castCtxFormula,
      appendTuple_cast_right (List.append_assoc wt wt Γ), appendTuple_assoc,
      evalFormula_castCtxFormula, cast_appendTuple_symm, evalFormula_weakenMidFormula,
      evalFormula_permInvFormula]
  · rw [permCompRight, evalFormula_castCtxFormula,
      appendTuple_cast_right (List.append_assoc wt wt Γ), appendTuple_assoc,
      evalFormula_weakenMidFormula, evalFormula_castCtxFormula, cast_appendTuple_symm]

theorem isPermGraph_permCompFormula (A : Type u) [Fintype A] [TypedStructure sig A]
    {Δ wt Γ} (I : PredAssign A Δ) {φ₁ φ₂ : FPOrdFormula sig Δ ((wt ++ wt) ++ Γ)}
    {v : Tuple A Γ} {σ₁ σ₂ : Equiv.Perm (Tuple A wt)}
    (h₁ : IsPermGraph (fun st ↦ evalFormula A I φ₁ (appendTuple st v)) σ₁)
    (h₂ : IsPermGraph (fun st ↦ evalFormula A I φ₂ (appendTuple st v)) σ₂) :
    IsPermGraph (fun st ↦ evalFormula A I (permCompFormula φ₁ φ₂) (appendTuple st v))
      (σ₂ * σ₁) := by
  intro x y; dsimp only; rw [evalFormula_permCompFormula]; constructor
  · rintro ⟨z, hz₁, hz₂⟩; simp [Equiv.Perm.coe_mul, (h₁ x z).mp hz₁, (h₂ z y).mp hz₂]
  · intro hxy; refine ⟨σ₁ x, (h₁ x (σ₁ x)).mpr rfl, (h₂ (σ₁ x) y).mpr ?_⟩
    simpa [Equiv.Perm.coe_mul] using hxy

private lemma permCompFormula_isFrag {a b : Bool} {Δ wt Γ}
    {φ₁ φ₂ : FPOrdFormula sig Δ ((wt ++ wt) ++ Γ)} (h₁ : IsFormulaFrag a b φ₁)
    (h₂ : IsFormulaFrag a b φ₂) : IsFormulaFrag a b (permCompFormula φ₁ φ₂) :=
  exTuple_isFrag _ (and_isFrag (castCtxFormula_isFrag _ (castCtxFormula_isFrag _
      (weakenMidFormula_isFrag _ _ _ (permInvFormula_isFrag h₁))))
    (castCtxFormula_isFrag _ (weakenMidFormula_isFrag _ _ _ (castCtxFormula_isFrag _ h₂))))
section
variable {Δ wt Γ} {φ₁ φ₂ : FPOrdFormula sig Δ ((wt ++ wt) ++ Γ)}
lemma permCompFormula_isFO (h₁ : IsFO φ₁) (h₂ : IsFO φ₂) :
    IsFO (permCompFormula φ₁ φ₂) := permCompFormula_isFrag h₁ h₂
lemma permCompFormula_isFP (h₁ : IsFP φ₁) (h₂ : IsFP φ₂) :
    IsFP (permCompFormula φ₁ φ₂) := permCompFormula_isFrag h₁ h₂
lemma permCompFormula_isFPC (h₁ : IsFPC φ₁) (h₂ : IsFPC φ₂) :
    IsFPC (permCompFormula φ₁ φ₂) := permCompFormula_isFrag h₁ h₂
end

/-- Inverse-composition formula `∃ z, φ₁(x, z) ∧ φ₂(y, z)`, representing `σ₂⁻¹ * σ₁` when `φ₁`
defines `σ₁` and `φ₂` defines `σ₂` (`appendix.tex:50-53, 114-116`). -/
def permInvCompFormula {Δ : List (List VarSort)} {wt Γ : List VarSort}
    (φ₁ φ₂ : FPOrdFormula sig Δ ((wt ++ wt) ++ Γ)) : FPOrdFormula sig Δ ((wt ++ wt) ++ Γ) :=
  permCompFormula φ₁ (permInvFormula φ₂)

lemma evalFormula_permInvCompFormula (A : Type u) [Fintype A] [TypedStructure sig A]
    {Δ wt Γ} (I : PredAssign A Δ) (φ₁ φ₂ : FPOrdFormula sig Δ ((wt ++ wt) ++ Γ))
    (x y : Tuple A wt) (v : Tuple A Γ) :
    evalFormula A I (permInvCompFormula φ₁ φ₂) (appendTuple (appendTuple x y) v) ↔
      ∃ z : Tuple A wt,
        evalFormula A I φ₁ (appendTuple (appendTuple x z) v) ∧
          evalFormula A I φ₂ (appendTuple (appendTuple y z) v) := by
  rw [permInvCompFormula, evalFormula_permCompFormula]
  exact exists_congr fun z ↦ and_congr Iff.rfl (evalFormula_permInvFormula A I φ₂ z y v)

theorem isPermGraph_permInvCompFormula (A : Type u) [Fintype A] [TypedStructure sig A]
    {Δ wt Γ} (I : PredAssign A Δ) {φ₁ φ₂ : FPOrdFormula sig Δ ((wt ++ wt) ++ Γ)}
    {v : Tuple A Γ} {σ₁ σ₂ : Equiv.Perm (Tuple A wt)}
    (h₁ : IsPermGraph (fun st ↦ evalFormula A I φ₁ (appendTuple st v)) σ₁)
    (h₂ : IsPermGraph (fun st ↦ evalFormula A I φ₂ (appendTuple st v)) σ₂) :
    IsPermGraph (fun st ↦ evalFormula A I (permInvCompFormula φ₁ φ₂) (appendTuple st v))
      (σ₂⁻¹ * σ₁) :=
  isPermGraph_permCompFormula A I h₁ (isPermGraph_permInvFormula A I h₂)

section
variable {Δ wt Γ} {φ₁ φ₂ : FPOrdFormula sig Δ ((wt ++ wt) ++ Γ)}
lemma permInvCompFormula_isFO (h₁ : IsFO φ₁) (h₂ : IsFO φ₂) :
    IsFO (permInvCompFormula φ₁ φ₂) := permCompFormula_isFO h₁ (permInvFormula_isFO h₂)
lemma permInvCompFormula_isFP (h₁ : IsFP φ₁) (h₂ : IsFP φ₂) :
    IsFP (permInvCompFormula φ₁ φ₂) := permCompFormula_isFP h₁ (permInvFormula_isFP h₂)
lemma permInvCompFormula_isFPC (h₁ : IsFPC φ₁) (h₂ : IsFPC φ₂) :
    IsFPC (permInvCompFormula φ₁ φ₂) := permCompFormula_isFPC h₁ (permInvFormula_isFPC h₂)
end

end PermGraphs

end Papers.arxiv_2609_00499
