module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melissa Antonelli, Arnaud Durand, Rui Li,
   "Recursion and proof theoretical characterizations of small circuit classes with modulo
   counting via discrete differential equations (long version)", arXiv:2605.23805v1,
   https://arxiv.org/abs/2605.23805v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_23805.TACRuleBasicHelpers
import Mathlib.Tactic.FinCases

/-!
# Extended Language, Term Bounds, and Graph Elimination (`arXiv:2605.23805`, Sec. 4.1 & 4.3)

This module builds the syntactic infrastructure for conservative extensions of `TAC⁰`
(`ArXiv_ICALP.tex:2302`, Clote–Takeuti) and `TAC⁰[n]` (`prop:conservext`,
`ArXiv_ICALP.tex:3070`) by `esb`-definable function symbols `f₀, ..., f_{k-1}`:

- `tac0FamilySpec` unifies `tac0Spec` (`none`) and `tac0RuleSpec n` (`some n`).
- `ExtTacFunc`, `extTacLang`, `embedExtLang`, `embedT`, `embedF` define the extended language.
- `openAt` and `bfDepth` open arbitrary `BoundedFormula.all` quantifiers cleanly on `Formula ℕ`.
- `ExtDefSpec`, `ExtDerives`, `ExtIsEsb` define the extended theories `TAC⁰(f₁, ..., fₖ)` and
  `TAC⁰[n](f)`.
- `boundTerm` constructs a base-language monotone upper bound for every extended term.
- `termGraph` defines the `TAC⁰`-`esb` graph formula of any extended term and proves its unique
  existence, embedding equivalence, extended equivalence, and substitution invariance in context.
-/

namespace Papers.arxiv_2605_23805

open FirstOrder FirstOrder.Language

public section

/-! ### Unified `TAC⁰` / `TAC⁰[n]` Family Specification -/

/-- Unified specification of `TAC⁰` (`pm = none`) and `TAC⁰[n]` (`pm = some n`), with
`hasCmod = false` definitionally. -/
@[expose] def tac0FamilySpec (pm : Option ℕ) : TheorySpec where
  hasCmod := false
  cmodMod := none
  pindMod := pm
  extraAxioms := ∅

theorem tac0Family_derives_iff (pm : Option ℕ) {Γ Δ : List (L_TAC0.Formula ℕ)} :
    Derives (tac0FamilySpec pm) Γ Δ ↔ Derives tac0Spec Γ Δ :=
  match pm with | none => Iff.rfl | some n => tac0Rule_derives_iff_tac0_derives n

theorem tac0Family_esb_iff (pm : Option ℕ) {φ : L_TAC0.Formula ℕ} :
    IsEsb (tac0FamilySpec pm) φ ↔ IsEsb tac0Spec φ :=
  match pm with | none => Iff.rfl | some n => tac0Rule_esb_iff_tac0_esb n

theorem tac0Family_derives_of_tac0 {pm : Option ℕ} {Γ Δ : List (L_TAC0.Formula ℕ)}
    (h : Derives tac0Spec Γ Δ) : Derives (tac0FamilySpec pm) Γ Δ :=
  (tac0Family_derives_iff pm).mpr h

theorem tac0Family_esb_of_tac0 {pm : Option ℕ} {φ : L_TAC0.Formula ℕ}
    (h : IsEsb tac0Spec φ) : IsEsb (tac0FamilySpec pm) φ :=
  (tac0Family_esb_iff pm).mpr h

/-! ### Opening Quantifiers (`openAt`) and Formula Depth (`bfDepth`) -/

/-- Map `ℕ ⊕ Fin (1 + m) → ℕ ⊕ Fin m` opening the outermost bound variable `0 : Fin (1 + m)` to
free variable `x : ℕ` and shifting inner bound variables `j + 1 ↦ j`. -/
@[expose] def openMap (x : ℕ) : ∀ {m : ℕ}, ℕ ⊕ Fin (1 + m) → ℕ ⊕ Fin m
  | _, Sum.inl y => Sum.inl y
  | _, Sum.inr ⟨0, _⟩ => Sum.inl x
  | _, Sum.inr ⟨j + 1, h⟩ => Sum.inr ⟨j, by omega⟩

/-- Open the outermost bound variable `0` of a `BoundedFormula ℕ (1 + m)` to free variable `x`. -/
@[expose] def openAt {L : FirstOrder.Language} (x : ℕ) :
    ∀ {m : ℕ}, L.BoundedFormula ℕ (1 + m) → L.BoundedFormula ℕ m
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .equal (t₁.relabel (openMap x)) (t₂.relabel (openMap x))
  | _, .rel R ts => .rel R (fun i => (ts i).relabel (openMap x))
  | _, .imp φ ψ => .imp (openAt x φ) (openAt x ψ)
  | _, .all φ => .all (openAt x φ)

/-- Connective/quantifier depth of a `BoundedFormula`, preserved by `openAt` and `relabel`. -/
@[expose] def bfDepth {L : FirstOrder.Language} : ∀ {m : ℕ}, L.BoundedFormula ℕ m → ℕ
  | _, .falsum => 0
  | _, .equal _ _ => 0
  | _, .rel _ _ => 0
  | _, .imp φ ψ => max (bfDepth φ) (bfDepth ψ) + 1
  | _, .all φ => bfDepth φ + 1

theorem bfDepth_openAt {L : FirstOrder.Language} (x : ℕ) :
    ∀ {m : ℕ} (φ : L.BoundedFormula ℕ (1 + m)), bfDepth (openAt x φ) = bfDepth φ
  | _, .falsum => by simp [openAt, bfDepth]
  | _, .equal _ _ => by simp [openAt, bfDepth]
  | _, .rel _ _ => by simp [openAt, bfDepth]
  | _, .imp φ ψ => by simp [openAt, bfDepth, bfDepth_openAt x φ, bfDepth_openAt x ψ]
  | m, .all φ => by simp [openAt, bfDepth, bfDepth_openAt (m := m + 1) x φ]

private theorem openMap_relabelAux_bind (x y : ℕ) {m : ℕ} (v : ℕ ⊕ Fin m) :
    openMap y (BoundedFormula.relabelAux
      (fun z => if z = x then Sum.inr (0 : Fin 1) else Sum.inl z) m v) =
    Sum.elim (fun z => if z = x then Sum.inl y else Sum.inl z) Sum.inr v := by
  cases v with
  | inl z =>
    by_cases hz : z = x
    · subst hz
      have h0 : BoundedFormula.relabelAux
          (fun z_1 => if z_1 = z then Sum.inr (0 : Fin 1) else Sum.inl z_1) m (Sum.inl z) =
          Sum.inr ⟨0, by omega⟩ := by
        simp [BoundedFormula.relabelAux, Fin.ext_iff]
      rw [h0]; simp [openMap]
    · simp [BoundedFormula.relabelAux, hz, openMap]
  | inr j =>
    have hval : (Fin.natAdd 1 j : Fin (1 + m)).val = j.val + 1 := by simp [Fin.natAdd]; omega
    rcases hj : Fin.natAdd 1 j with ⟨val, hlt⟩
    have hv : val = j.val + 1 := by simpa [hj] using hval
    subst hv
    simp [BoundedFormula.relabelAux, hj, openMap]

private theorem term_relabel_openMap_relabelAux {L : FirstOrder.Language} (x y : ℕ) {m : ℕ}
    (t : L.Term (ℕ ⊕ Fin m)) :
    (t.relabel (BoundedFormula.relabelAux
      (fun z => if z = x then Sum.inr (0 : Fin 1) else Sum.inl z) m)).relabel (openMap y) =
    t.subst (Sum.elim (Term.relabel Sum.inl ∘ fun z => if z = x then Term.var y else Term.var z)
      (Term.var ∘ Sum.inr)) := by
  induction t with
  | var v =>
    simp only [Term.relabel, openMap_relabelAux_bind]
    cases v with
    | inl z => by_cases hz : z = x <;> simp [hz, Term.subst, Term.relabel]
    | inr j => simp [Term.subst]
  | func f ts ih =>
    simp only [Term.relabel, Term.subst]; congr 1; funext i; exact ih i

theorem openAt_bindVar_eq_subst1 {L : FirstOrder.Language} (x y : ℕ) (φ : L.Formula ℕ) :
    openAt y (bindVar x φ) = subst1 x (Term.var y) φ := by
  have hgen : ∀ {m : ℕ} (ψ : L.BoundedFormula ℕ m),
      openAt y (BoundedFormula.relabel
        (fun z => if z = x then Sum.inr (0 : Fin 1) else Sum.inl z) ψ) =
      ψ.subst (fun z => if z = x then Term.var y else Term.var z) := by
    intro m ψ
    induction ψ with
    | falsum =>
      simp [BoundedFormula.relabel, BoundedFormula.subst, BoundedFormula.mapTermRel, openAt]
    | equal t₁ t₂ =>
      simp only [BoundedFormula.relabel, BoundedFormula.subst, BoundedFormula.mapTermRel, openAt]
      rw [term_relabel_openMap_relabelAux, term_relabel_openMap_relabelAux]
    | rel R ts =>
      simp only [BoundedFormula.relabel, BoundedFormula.subst, BoundedFormula.mapTermRel, openAt]
      congr 1; funext i; exact term_relabel_openMap_relabelAux x y (ts i)
    | imp ψ₁ ψ₂ ih1 ih2 =>
      rw [BoundedFormula.relabel_imp, openAt, ih1, ih2]; rfl
    | all ψ ih =>
      rw [BoundedFormula.relabel_all, openAt, ih]; rfl
  exact hgen φ

theorem openAt_bindVar_self {L : FirstOrder.Language} (x : ℕ) (φ : L.Formula ℕ) :
    openAt x (bindVar x φ) = φ := by
  rw [openAt_bindVar_eq_subst1]
  have hfn : (fun z => if z = x then (Term.var x : L.Term ℕ) else Term.var z) = Term.var := by
    funext z; by_cases hz : z = x <;> simp [hz]
  change φ.subst _ = _; rw [hfn, formula_subst_var]

private theorem relabelAux_openMap_eq {L : FirstOrder.Language} (x : ℕ) {m : ℕ}
    (t : L.Term (ℕ ⊕ Fin (1 + m))) (hx : x ∉ t.varFinsetLeft) :
    (t.relabel (openMap x)).relabel (BoundedFormula.relabelAux
      (fun z => if z = x then Sum.inr (0 : Fin 1) else Sum.inl z) m) = t := by
  induction t with
  | var v =>
    cases v with
    | inl z =>
      have hzx : z ≠ x := fun h => hx (by subst h; simp [Term.varFinsetLeft])
      simp [Term.relabel, openMap, BoundedFormula.relabelAux, hzx]
    | inr j =>
      rcases j with ⟨val, hlt⟩
      cases val with
      | zero =>
        simp [Term.relabel, openMap, BoundedFormula.relabelAux, Fin.ext_iff]
      | succ j =>
        simp only [Term.relabel]
        change Term.var (BoundedFormula.relabelAux
          (fun z => if z = x then Sum.inr (0 : Fin 1) else Sum.inl z) m
          (Sum.inr ⟨j, by omega⟩)) = _
        simp [BoundedFormula.relabelAux, Fin.ext_iff]; omega
  | func f ts ih =>
    simp only [Term.relabel]; congr 1; funext i
    exact ih i fun h => hx (by
      simp only [Term.varFinsetLeft, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨i, h⟩)

private theorem bindVar_openAt_aux {L : FirstOrder.Language} (x : ℕ) :
    ∀ {m : ℕ} (χ : L.BoundedFormula ℕ (1 + m)), x ∉ χ.freeVarFinset →
      BoundedFormula.relabel
        (fun z => if z = x then Sum.inr (0 : Fin 1) else Sum.inl z) (openAt x χ) = χ
  | _, .falsum, _ => by simp [openAt, BoundedFormula.relabel, BoundedFormula.mapTermRel]
  | _, .equal t₁ t₂, hχ => by
    simp only [openAt, BoundedFormula.relabel, BoundedFormula.mapTermRel]
    rw [relabelAux_openMap_eq x t₁ (fun h => hχ (Finset.mem_union_left _ h)),
      relabelAux_openMap_eq x t₂ (fun h => hχ (Finset.mem_union_right _ h))]
  | _, .rel R ts, hχ => by
    simp only [openAt, BoundedFormula.relabel, BoundedFormula.mapTermRel]
    congr 1; funext i
    exact relabelAux_openMap_eq x (ts i) (fun h => hχ (by
      simp only [BoundedFormula.freeVarFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨i, h⟩))
  | _, .imp χ₁ χ₂, hχ => by
    simp only [openAt, BoundedFormula.relabel_imp]
    rw [bindVar_openAt_aux x χ₁ (fun h => hχ (Finset.mem_union_left _ h)),
      bindVar_openAt_aux x χ₂ (fun h => hχ (Finset.mem_union_right _ h))]
  | m, .all χ, hχ => by
    simp only [openAt, BoundedFormula.relabel_all]
    exact congrArg BoundedFormula.all (bindVar_openAt_aux (m := m + 1) x χ hχ)

theorem bindVar_openAt_eq {L : FirstOrder.Language} (x : ℕ) (ψ : L.BoundedFormula ℕ 1)
    (hx : x ∉ ψ.freeVarFinset) : bindVar x (openAt x ψ) = ψ :=
  bindVar_openAt_aux (m := 0) x ψ hx

theorem all_eq_allVar_openAt {L : FirstOrder.Language} (x : ℕ) (ψ : L.BoundedFormula ℕ 1)
    (hx : x ∉ ψ.freeVarFinset) : ψ.all = allVar x (openAt x ψ) := by
  rw [allVar_eq_all, bindVar_openAt_eq x ψ hx]

private theorem openMap_varFinsetLeft_subset {L : FirstOrder.Language} (x : ℕ) {m : ℕ}
    (t : L.Term (ℕ ⊕ Fin (1 + m))) :
    (t.relabel (openMap x)).varFinsetLeft ⊆ insert x t.varFinsetLeft := by
  induction t with
  | var v =>
    cases v with
    | inl z => simp [Term.relabel, openMap, Term.varFinsetLeft]
    | inr j =>
      rcases j with ⟨val, hlt⟩
      cases val <;> simp [Term.relabel, openMap, Term.varFinsetLeft]
  | func f ts ih =>
    intro z hz
    simp only [Term.relabel, Term.varFinsetLeft, Finset.mem_biUnion, Finset.mem_univ,
      true_and] at hz
    obtain ⟨i, hi⟩ := hz
    rcases Finset.mem_insert.mp (ih i hi) with rfl | hm
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (by
        simp only [Term.varFinsetLeft, Finset.mem_biUnion, Finset.mem_univ, true_and]
        exact ⟨i, hm⟩)

theorem openAt_freeVarFinset_subset {L : FirstOrder.Language} (x : ℕ) :
    ∀ {m : ℕ} (ψ : L.BoundedFormula ℕ (1 + m)),
      (openAt x ψ).freeVarFinset ⊆ insert x ψ.freeVarFinset
  | _, .falsum => by simp [openAt, BoundedFormula.freeVarFinset]
  | _, .equal t₁ t₂ => fun z hz => by
    simp only [openAt, BoundedFormula.freeVarFinset, Finset.mem_union] at hz
    simp only [BoundedFormula.freeVarFinset, Finset.mem_insert, Finset.mem_union]
    rcases hz with h1 | h2
    · rcases Finset.mem_insert.mp (openMap_varFinsetLeft_subset x t₁ h1) with rfl | h'
      · exact Or.inl rfl
      · exact Or.inr (Or.inl h')
    · rcases Finset.mem_insert.mp (openMap_varFinsetLeft_subset x t₂ h2) with rfl | h'
      · exact Or.inl rfl
      · exact Or.inr (Or.inr h')
  | _, .rel R ts => fun z hz => by
    simp only [openAt, BoundedFormula.freeVarFinset, Finset.mem_biUnion, Finset.mem_univ,
      true_and] at hz
    obtain ⟨i, hi⟩ := hz
    rcases Finset.mem_insert.mp (openMap_varFinsetLeft_subset x (ts i) hi) with rfl | h'
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (by
        simp only [BoundedFormula.freeVarFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]
        exact ⟨i, h'⟩)
  | _, .imp ψ₁ ψ₂ => fun z hz => by
    simp only [openAt, BoundedFormula.freeVarFinset, Finset.mem_union] at hz
    simp only [BoundedFormula.freeVarFinset, Finset.mem_insert, Finset.mem_union]
    rcases hz with h1 | h2
    · rcases Finset.mem_insert.mp (openAt_freeVarFinset_subset x ψ₁ h1) with rfl | h'
      · exact Or.inl rfl
      · exact Or.inr (Or.inl h')
    · rcases Finset.mem_insert.mp (openAt_freeVarFinset_subset x ψ₂ h2) with rfl | h'
      · exact Or.inl rfl
      · exact Or.inr (Or.inr h')
  | m, .all ψ => by
    simpa only [openAt, BoundedFormula.freeVarFinset] using
      openAt_freeVarFinset_subset (m := m + 1) x ψ

theorem openAt_subst {L : FirstOrder.Language} (x : ℕ) (ψ : L.BoundedFormula ℕ 1)
    (σ : ℕ → L.Term ℕ) (hx : ∀ y ∈ ψ.freeVarFinset, x ∉ (σ y).varFinset)
    (hxψ : x ∉ ψ.freeVarFinset) :
    openAt (m := 0) x (ψ.subst σ) =
      (openAt (m := 0) x ψ).subst (Function.update σ x (Term.var x)) := by
  have h1 : ψ = bindVar x (openAt (m := 0) x ψ) := (bindVar_openAt_eq x ψ hxψ).symm
  conv_lhs => rw [h1]
  rw [bindVar_subst x x (openAt (m := 0) x ψ) σ (fun y hy => by
    have hmem : y ∈ ψ.freeVarFinset := by
      have hsub := openAt_freeVarFinset_subset (m := 0) x ψ (Finset.mem_of_mem_erase hy)
      rcases Finset.mem_insert.mp hsub with rfl | h'
      · exact absurd rfl (Finset.ne_of_mem_erase hy)
      · exact h'
    exact hx y hmem), openAt_bindVar_self]

/-! ### Extended Language `extTacLang` and Language Homomorphism -/

/-- Function symbols of `L_TAC0` augmented with `k` new symbols of arities `ar : Fin k → ℕ`. -/
inductive ExtTacFunc (k : ℕ) (ar : Fin k → ℕ) : ℕ → Type where
  | base {m : ℕ} (f : TacFunc false m) : ExtTacFunc k ar m
  | ext (i : Fin k) : ExtTacFunc k ar (ar i)

/-- Extended first-order language `L_TAC0(f₀, ..., f_{k-1})`. -/
abbrev extTacLang (k : ℕ) (ar : Fin k → ℕ) : FirstOrder.Language where
  Functions := ExtTacFunc k ar
  Relations := TacRel

/-- Language inclusion `L_TAC0 →ᴸ extTacLang k ar`. -/
@[expose] def embedExtLang {k : ℕ} {ar : Fin k → ℕ} : L_TAC0 →ᴸ extTacLang k ar where
  onFunction _ f := ExtTacFunc.base f
  onRelation _ r := r

/-- Embed a base `L_TAC0` term into `extTacLang k ar`. -/
abbrev embedT {k : ℕ} {ar : Fin k → ℕ} : L_TAC0.Term ℕ → (extTacLang k ar).Term ℕ :=
  embedExtLang.onTerm

/-- Embed a base `L_TAC0` formula into `extTacLang k ar`. -/
abbrev embedF {k : ℕ} {ar : Fin k → ℕ} : L_TAC0.Formula ℕ → (extTacLang k ar).Formula ℕ :=
  embedExtLang.onFormula

/-- Extended variable term `x`. -/
abbrev eVarT {k : ℕ} {ar : Fin k → ℕ} (x : ℕ) : (extTacLang k ar).Term ℕ := Term.var x
/-- Extended constant `0`. -/ abbrev eZeroT {k : ℕ} {ar : Fin k → ℕ} :
    (extTacLang k ar).Term ℕ := Term.func (.base .zero) Fin.elim0
/-- Extended constant `1`. -/ abbrev eOneT {k : ℕ} {ar : Fin k → ℕ} :
    (extTacLang k ar).Term ℕ := Term.func (.base .one) Fin.elim0
/-- Extended addition term. -/ abbrev eAddT {k : ℕ} {ar : Fin k → ℕ}
    (s t : (extTacLang k ar).Term ℕ) : (extTacLang k ar).Term ℕ := Term.func (.base .add) ![s, t]
/-- Extended halving term. -/ abbrev eDiv2T {k : ℕ} {ar : Fin k → ℕ}
    (t : (extTacLang k ar).Term ℕ) : (extTacLang k ar).Term ℕ := Term.func (.base .div2) ![t]
/-- Extended length term. -/ abbrev eLenT {k : ℕ} {ar : Fin k → ℕ} (t : (extTacLang k ar).Term ℕ) :
    (extTacLang k ar).Term ℕ := Term.func (.base .len) ![t]
/-- Extended truncated subtraction term. -/ abbrev eSubT {k : ℕ} {ar : Fin k → ℕ}
    (s t : (extTacLang k ar).Term ℕ) : (extTacLang k ar).Term ℕ := Term.func (.base .sub) ![s, t]
/-- Extended padding term. -/ abbrev ePadT {k : ℕ} {ar : Fin k → ℕ}
    (s t : (extTacLang k ar).Term ℕ) : (extTacLang k ar).Term ℕ := Term.func (.base .pad) ![s, t]
/-- Extended `msp` term. -/ abbrev eMspT {k : ℕ} {ar : Fin k → ℕ}
    (s t : (extTacLang k ar).Term ℕ) : (extTacLang k ar).Term ℕ := Term.func (.base .msp) ![s, t]
/-- Extended doubling term `t + t`. -/ abbrev eTwoMulT {k : ℕ} {ar : Fin k → ℕ}
    (t : (extTacLang k ar).Term ℕ) : (extTacLang k ar).Term ℕ := eAddT t t
/-- Extended parity term `t mod 2`. -/ abbrev eMod2T {k : ℕ} {ar : Fin k → ℕ}
    (t : (extTacLang k ar).Term ℕ) : (extTacLang k ar).Term ℕ := eSubT t (eTwoMulT (eDiv2T t))
/-- Extended bit extraction term `bit(i, a)`. -/ abbrev eBitT {k : ℕ} {ar : Fin k → ℕ}
    (i a : (extTacLang k ar).Term ℕ) : (extTacLang k ar).Term ℕ := eMod2T (eMspT a i)
/-- Extended equality formula `s = t`. -/ abbrev eEqF {k : ℕ} {ar : Fin k → ℕ}
    (s t : (extTacLang k ar).Term ℕ) : (extTacLang k ar).Formula ℕ := s.equal t
/-- Extended inequality `s ≤ t`. -/ abbrev eLeF {k : ℕ} {ar : Fin k → ℕ}
    (s t : (extTacLang k ar).Term ℕ) : (extTacLang k ar).Formula ℕ :=
  Relations.formula TacRel.le ![s, t]
/-- Extended disequality formula `s ≠ t`. -/ abbrev eNeF {k : ℕ} {ar : Fin k → ℕ}
    (s t : (extTacLang k ar).Term ℕ) : (extTacLang k ar).Formula ℕ := (eEqF s t).not
/-- Extended strict inequality `s < t`. -/ abbrev eLtF {k : ℕ} {ar : Fin k → ℕ}
    (s t : (extTacLang k ar).Term ℕ) : (extTacLang k ar).Formula ℕ := eLeF s t ⊓ eNeF s t
/-- Extended bounded existential `∃ x ≤ t, φ`. -/ abbrev eBdEx {k : ℕ} {ar : Fin k → ℕ}
    (x : ℕ) (t : (extTacLang k ar).Term ℕ) (φ : (extTacLang k ar).Formula ℕ) :
    (extTacLang k ar).Formula ℕ := exVar x (eLeF (eVarT x) t ⊓ φ)
/-- Extended bounded universal `∀ x ≤ t, φ`. -/ abbrev eBdAll {k : ℕ} {ar : Fin k → ℕ}
    (x : ℕ) (t : (extTacLang k ar).Term ℕ) (φ : (extTacLang k ar).Formula ℕ) :
    (extTacLang k ar).Formula ℕ := allVar x ((eLeF (eVarT x) t).imp φ)
/-- Extended strictly bounded existential `∃ x < t, φ`. -/ abbrev eBdExLt {k : ℕ} {ar : Fin k → ℕ}
    (x : ℕ) (t : (extTacLang k ar).Term ℕ) (φ : (extTacLang k ar).Formula ℕ) :
    (extTacLang k ar).Formula ℕ := eBdEx x t (eNeF (eVarT x) t ⊓ φ)
/-- Extended strictly bounded universal `∀ x < t, φ`. -/ abbrev eBdAllLt {k : ℕ} {ar : Fin k → ℕ}
    (x : ℕ) (t : (extTacLang k ar).Term ℕ) (φ : (extTacLang k ar).Formula ℕ) :
    (extTacLang k ar).Formula ℕ := eBdAll x t ((eNeF (eVarT x) t).imp φ)
/-- Extended sharply bounded existential `∃ x ≤ |t|, φ`. -/ abbrev eSbdEx {k : ℕ} {ar : Fin k → ℕ}
    (x : ℕ) (t : (extTacLang k ar).Term ℕ) (φ : (extTacLang k ar).Formula ℕ) :
    (extTacLang k ar).Formula ℕ := eBdEx x (eLenT t) φ
/-- Extended sharply bounded universal `∀ x ≤ |t|, φ`. -/ abbrev eSbdAll {k : ℕ} {ar : Fin k → ℕ}
    (x : ℕ) (t : (extTacLang k ar).Term ℕ) (φ : (extTacLang k ar).Formula ℕ) :
    (extTacLang k ar).Formula ℕ := eBdAll x (eLenT t) φ

/-- Extended bounded unique existence `∃! x ≤ t, φ`. -/
@[expose] def eBdExUnique {k : ℕ} {ar : Fin k → ℕ} (x : ℕ) (t : (extTacLang k ar).Term ℕ)
    (φ : (extTacLang k ar).Formula ℕ) : (extTacLang k ar).Formula ℕ :=
  let z := freshVar x t φ
  eBdEx x t φ ⊓
    allVar x (allVar z (((eLeF (eVarT x) t ⊓ φ) ⊓
      (eLeF (eVarT z) t ⊓ subst1 x (eVarT z) φ)).imp (eEqF (eVarT x) (eVarT z))))

/-- Extended bit-comprehension axiom `(BC)` (`ArXiv_ICALP.tex:2099`). -/
@[expose] def eBitCompAxiom {k : ℕ} {ar : Fin k → ℕ} (y i : ℕ) (s : (extTacLang k ar).Term ℕ)
    (A : (extTacLang k ar).Formula ℕ) : (extTacLang k ar).Formula ℕ :=
  eBdExLt y (ePadT eOneT s)
    (eBdAllLt i (eLenT s) ((eEqF (eBitT (eVarT i) (eVarT y)) eOneT).iff A))

/-- Extended `n-PIND` step formula. -/
@[expose] def ePindStepA {k : ℕ} {ar : Fin k → ℕ} (n : ℕ) (Bk : (extTacLang k ar).Formula ℕ)
    (z'Var yVar zVar : ℕ) : (extTacLang k ar).Formula ℕ :=
  eBdExLt z'Var (embedT (numeral 2))
    (Bk ⊓ ((eEqF (eVarT z'Var) eZeroT ⊓ eEqF (eVarT zVar) (eVarT yVar)) ⊔
      (eEqF (eVarT z'Var) eOneT ⊓
        ((eLtF (eVarT yVar) (embedT (numeral (n - 1))) ⊓
            eEqF (eVarT zVar) (eAddT (eVarT yVar) eOneT)) ⊔
         (eLeF (embedT (numeral (n - 1))) (eVarT yVar) ⊓ eEqF (eVarT zVar) eZeroT)))))

theorem embedT_var {k : ℕ} {ar : Fin k → ℕ} (x : ℕ) :
    embedT (ar := ar) (varT x) = eVarT x := rfl

theorem embedF_varT {k : ℕ} {ar : Fin k → ℕ} (x : ℕ) :
    embedT (ar := ar) (varT x) = eVarT x := rfl

theorem embedT_varFinset {k : ℕ} {ar : Fin k → ℕ} (t : L_TAC0.Term ℕ) :
    (embedT (ar := ar) t).varFinset = t.varFinset := by
  induction t with
  | var x => rfl
  | func f ts ih =>
    simp only [embedT, LHom.onTerm, Term.varFinset]
    congr 1; funext i; exact ih i

theorem embedT_subst {k : ℕ} {ar : Fin k → ℕ} (t : L_TAC0.Term ℕ) (σ : ℕ → L_TAC0.Term ℕ) :
    embedT (ar := ar) (t.subst σ) = (embedT t).subst (embedT ∘ σ) := by
  induction t with
  | var x => rfl
  | func f ts ih =>
    simp only [embedT, LHom.onTerm, Term.subst]; congr 1; funext i; exact ih i

theorem embedF_freeVarFinset {k : ℕ} {ar : Fin k → ℕ} (φ : L_TAC0.Formula ℕ) :
    (embedF (ar := ar) φ).freeVarFinset = φ.freeVarFinset := by
  have ht : ∀ {m : ℕ} (t : L_TAC0.Term (ℕ ⊕ Fin m)),
      (embedExtLang (ar := ar).onTerm t).varFinsetLeft = t.varFinsetLeft := by
    intro m t
    induction t with
    | var v => cases v <;> rfl
    | func f ts ih =>
      simp only [LHom.onTerm, Term.varFinsetLeft]; congr 1; funext i; exact ih i
  have hgen : ∀ {m : ℕ} (ψ : L_TAC0.BoundedFormula ℕ m),
      (embedExtLang (ar := ar).onBoundedFormula ψ).freeVarFinset = ψ.freeVarFinset := by
    intro m ψ
    induction ψ with
    | falsum => rfl
    | equal t₁ t₂ => simp [LHom.onBoundedFormula, Term.bdEqual, BoundedFormula.freeVarFinset, ht]
    | rel R ts =>
      simp only [LHom.onBoundedFormula, Relations.boundedFormula, BoundedFormula.freeVarFinset]
      congr 1; funext i; exact ht (ts i)
    | imp ψ₁ ψ₂ ih1 ih2 =>
      simp [LHom.onBoundedFormula, BoundedFormula.freeVarFinset, ih1, ih2]
    | all ψ ih => simp [LHom.onBoundedFormula, BoundedFormula.freeVarFinset, ih]
  exact hgen φ

theorem embedF_subst {k : ℕ} {ar : Fin k → ℕ} (φ : L_TAC0.Formula ℕ) (σ : ℕ → L_TAC0.Term ℕ) :
    embedF (ar := ar) (φ.subst σ) = (embedF φ).subst (embedT ∘ σ) := by
  have ht : ∀ {m : ℕ} (t : L_TAC0.Term (ℕ ⊕ Fin m)),
      embedExtLang (ar := ar).onTerm
        (t.subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr))) =
      (embedExtLang.onTerm t).subst
        (Sum.elim (Term.relabel Sum.inl ∘ embedT ∘ σ) (Term.var ∘ Sum.inr)) := by
    intro m t
    induction t with
    | var v =>
      cases v with
      | inl x =>
        simp only [LHom.onTerm, Term.subst, Sum.elim_inl, Function.comp_apply]
        induction σ x with
        | var y => rfl
        | func f us ih =>
          simp only [Term.relabel, LHom.onTerm]; congr 1; funext i; exact ih i
      | inr j => rfl
    | func f ts ih =>
      simp only [LHom.onTerm, Term.subst]; congr 1; funext i; exact ih i
  have hgen : ∀ {m : ℕ} (ψ : L_TAC0.BoundedFormula ℕ m),
      embedExtLang (ar := ar).onBoundedFormula (ψ.subst σ) =
      (embedExtLang.onBoundedFormula ψ).subst (embedT ∘ σ) := by
    intro m ψ
    induction ψ with
    | falsum => rfl
    | equal t₁ t₂ =>
      simp only [LHom.onBoundedFormula, Term.bdEqual, BoundedFormula.subst,
        BoundedFormula.mapTermRel, ht]
    | rel R ts =>
      simp only [LHom.onBoundedFormula, Relations.boundedFormula, BoundedFormula.subst,
        BoundedFormula.mapTermRel]
      congr 1; funext i; exact ht (ts i)
    | imp ψ₁ ψ₂ ih1 ih2 =>
      change (embedExtLang.onBoundedFormula (ψ₁.subst σ)).imp
        (embedExtLang.onBoundedFormula (ψ₂.subst σ)) =
        ((embedExtLang.onBoundedFormula ψ₁).subst _).imp
          ((embedExtLang.onBoundedFormula ψ₂).subst _)
      rw [ih1, ih2]
    | all ψ ih =>
      change (embedExtLang.onBoundedFormula (ψ.subst σ)).all =
        ((embedExtLang.onBoundedFormula ψ).subst _).all
      rw [ih]
  exact hgen φ

theorem embedF_subst1 {k : ℕ} {ar : Fin k → ℕ} (x : ℕ) (t : L_TAC0.Term ℕ) (φ : L_TAC0.Formula ℕ) :
    embedF (ar := ar) (subst1 x t φ) = subst1 x (embedT t) (embedF φ) := by
  rw [subst1, embedF_subst, subst1]
  congr 1; funext y; by_cases hy : y = x <;> simp [hy, embedT, LHom.onTerm]

theorem embedF_bindVar {k : ℕ} {ar : Fin k → ℕ} (x : ℕ) (φ : L_TAC0.Formula ℕ) :
    embedExtLang (ar := ar).onBoundedFormula (bindVar x φ) = bindVar x (embedF φ) := by
  have ht : ∀ {m : ℕ} (t : L_TAC0.Term (ℕ ⊕ Fin m)) (g : ℕ ⊕ Fin m → ℕ ⊕ Fin (1 + m)),
      embedExtLang (ar := ar).onTerm (t.relabel g) =
      (embedExtLang.onTerm t).relabel g := by
    intro m t g
    induction t with
    | var v => rfl
    | func f ts ih => simp only [Term.relabel, LHom.onTerm]; congr 1; funext i; exact ih i
  have hgen : ∀ {m : ℕ} (ψ : L_TAC0.BoundedFormula ℕ m),
      embedExtLang (ar := ar).onBoundedFormula
        (BoundedFormula.relabel (fun y => if y = x then Sum.inr (0 : Fin 1) else Sum.inl y) ψ) =
      BoundedFormula.relabel (fun y => if y = x then Sum.inr (0 : Fin 1) else Sum.inl y)
        (embedExtLang.onBoundedFormula ψ) := by
    intro m ψ
    induction ψ with
    | falsum => rfl
    | equal t₁ t₂ =>
      simp only [LHom.onBoundedFormula, Term.bdEqual, BoundedFormula.relabel,
        BoundedFormula.mapTermRel, ht]
    | rel R ts =>
      simp only [LHom.onBoundedFormula, Relations.boundedFormula, BoundedFormula.relabel,
        BoundedFormula.mapTermRel]
      congr 1; funext i; exact ht (ts i) _
    | imp ψ₁ ψ₂ ih1 ih2 =>
      simp only [LHom.onBoundedFormula, BoundedFormula.relabel_imp, ih1, ih2]
    | all ψ ih =>
      simp only [LHom.onBoundedFormula, BoundedFormula.relabel_all, ih]
  exact hgen φ

theorem embedF_allVar {k : ℕ} {ar : Fin k → ℕ} (x : ℕ) (φ : L_TAC0.Formula ℕ) :
    embedF (ar := ar) (allVar x φ) = allVar x (embedF φ) :=
  congrArg BoundedFormula.all (embedF_bindVar x φ)

theorem embedF_exVar {k : ℕ} {ar : Fin k → ℕ} (x : ℕ) (φ : L_TAC0.Formula ℕ) :
    embedF (ar := ar) (exVar x φ) = exVar x (embedF φ) := by
  change (embedExtLang.onBoundedFormula (bindVar x φ).not).all.not = _
  rw [show embedExtLang.onBoundedFormula (bindVar x φ).not =
    (embedExtLang.onBoundedFormula (bindVar x φ)).not from rfl, embedF_bindVar]; rfl

private theorem embedT_relabel_inl {k : ℕ} {ar : Fin k → ℕ} (t : L_TAC0.Term ℕ) :
    embedExtLang (ar := ar).onTerm (t.relabel (Sum.inl : ℕ → ℕ ⊕ Fin 0)) =
      (embedT t).relabel Sum.inl := by
  induction t with
  | var x => rfl
  | func f ts ih => simp only [Term.relabel, embedT, LHom.onTerm]; congr 1; funext i; exact ih i

theorem embedF_eqF {k : ℕ} {ar : Fin k → ℕ} (t₁ t₂ : L_TAC0.Term ℕ) :
    embedF (ar := ar) (eqF t₁ t₂) = eEqF (embedT t₁) (embedT t₂) := by
  change BoundedFormula.equal (embedExtLang.onTerm (t₁.relabel Sum.inl))
    (embedExtLang.onTerm (t₂.relabel Sum.inl)) = _
  rw [embedT_relabel_inl, embedT_relabel_inl]; rfl

theorem embedF_leF {k : ℕ} {ar : Fin k → ℕ} (t₁ t₂ : L_TAC0.Term ℕ) :
    embedF (ar := ar) (leF t₁ t₂) = eLeF (embedT t₁) (embedT t₂) := by
  change BoundedFormula.rel TacRel.le
      (fun i => embedExtLang.onTerm ((![t₁, t₂] i).relabel Sum.inl)) =
    BoundedFormula.rel TacRel.le (fun i => (![embedT t₁, embedT t₂] i).relabel Sum.inl)
  congr 1; funext i; fin_cases i <;> simp [embedT_relabel_inl]

theorem embedF_bdEx {k : ℕ} {ar : Fin k → ℕ} (x : ℕ) (t : L_TAC0.Term ℕ) (φ : L_TAC0.Formula ℕ) :
    embedF (ar := ar) (bdEx x t φ) = eBdEx x (embedT t) (embedF φ) := by
  rw [bdEx_eq_exVar, embedF_exVar]; congr 1
  change embedF (leF (varT x) t) ⊓ embedF φ = _; rw [embedF_leF]; rfl

theorem embedF_bdAll {k : ℕ} {ar : Fin k → ℕ} (x : ℕ) (t : L_TAC0.Term ℕ) (φ : L_TAC0.Formula ℕ) :
    embedF (ar := ar) (bdAll x t φ) = eBdAll x (embedT t) (embedF φ) := by
  rw [bdAll_eq_allVar, embedF_allVar]; congr 1
  change (embedF (leF (varT x) t)).imp (embedF φ) = _; rw [embedF_leF]; rfl

theorem embedF_bdExUnique {k : ℕ} {ar : Fin k → ℕ} (x : ℕ) (t : L_TAC0.Term ℕ)
    (φ : L_TAC0.Formula ℕ) :
    embedF (ar := ar) (bdExUnique x t φ) = eBdExUnique x (embedT t) (embedF φ) := by
  have hfr : freshVar x (embedT (ar := ar) t) (embedF φ) = freshVar x t φ := by
    simp [freshVar_eq_max, embedT_varFinset, embedF_freeVarFinset]
  simp only [bdExUnique_eq_inf, eBdExUnique, hfr]
  change embedF (bdEx x t φ) ⊓ embedF (allVar x _) = _
  rw [embedF_bdEx, embedF_allVar, embedF_allVar]
  congr 3
  change ((embedF (leF _ _) ⊓ embedF φ) ⊓ (embedF (leF _ _) ⊓ embedF (subst1 _ _ φ))).imp
    (embedF (eqF _ _)) = _
  rw [embedF_leF, embedF_leF, embedF_subst1, embedF_eqF]; rfl

theorem embedF_bitCompAxiom {k : ℕ} {ar : Fin k → ℕ} (y i : ℕ) (s : L_TAC0.Term ℕ)
    (A : L_TAC0.Formula ℕ) :
    embedF (ar := ar) (bitCompAxiom y i s A) = eBitCompAxiom y i (embedT s) (embedF A) := by
  have h0 : embedT (ar := ar) oneT = eOneT := by
    simp only [embedT, LHom.onTerm, eOneT]
    congr 1; funext j; exact Fin.elim0 j
  have h1 : ∀ (f : TacFunc false 1) (u : L_TAC0.Term ℕ),
      embedT (ar := ar) (Term.func f ![u]) = Term.func (ExtTacFunc.base f) ![embedT u] :=
    fun f u => by
      simp only [embedT, LHom.onTerm]; congr 1; funext j; fin_cases j; rfl
  have h2 : ∀ (f : TacFunc false 2) (u v : L_TAC0.Term ℕ),
      embedT (ar := ar) (Term.func f ![u, v]) =
        Term.func (ExtTacFunc.base f) ![embedT u, embedT v] :=
    fun f u v => by
      simp only [embedT, LHom.onTerm]; congr 1; funext j; fin_cases j <;> rfl
  have hpad : embedT (ar := ar) (padT oneT s) = ePadT eOneT (embedT s) := by
    rw [padT_eq_func, h2, h0]
  have hlen : embedT (ar := ar) (lenT s) = eLenT (embedT s) := h1 .len s
  have hbit : embedT (ar := ar) (bitT (varT i) (varT y)) = eBitT (eVarT i) (eVarT y) := by
    rw [bitT_eq_mod2, mod2T_eq_sub, twoMulT_eq_add]
    simp only [subT_eq_func, addT_eq_func, div2T_eq_func, mspT_eq_func, h1, h2, embedT_var]
  simp only [bitCompAxiom_eq_bdEx, eBitCompAxiom, bdExLt_eq_bdEx, eBdExLt, bdAllLt_eq_bdAll,
    eBdAllLt]
  rw [embedF_bdEx, hpad]
  change eBdEx y (ePadT eOneT (embedT s)) ((embedF (eqF _ _)).not ⊓ embedF (bdAll i _ _)) = _
  rw [embedF_eqF, embedF_bdAll, hpad, hlen]
  change eBdEx y (ePadT eOneT (embedT s)) (eNeF (eVarT y) (ePadT eOneT (embedT s)) ⊓
    eBdAll i (eLenT (embedT s)) (((embedF (eqF _ _)).not).imp
      ((embedF (eqF _ _)).iff (embedF A)))) = _
  rw [embedF_eqF, embedF_eqF, hlen, hbit, h0]; rfl

/-! ### Extended Theory Specification `ExtDefSpec` and Derivability `(ExtDerives, ExtIsEsb)` -/

/-- Specification of `k` `esb`-definable function symbols extending `tac0FamilySpec pm`. -/
structure ExtDefSpec (pm : Option ℕ) (k : ℕ) where
  /-- Arities of the new function symbols. -/ ar : Fin k → ℕ
  /-- Defining `esb` graph formulas. -/ defF : (i : Fin k) → L_TAC0.Formula ℕ
  /-- Bounding terms for the defining graphs. -/ defB : (i : Fin k) → L_TAC0.Term ℕ
  isEsb : ∀ i, IsEsb (tac0FamilySpec pm) (defF i)
  fvF : ∀ i, ∀ v ∈ (defF i).freeVarFinset, v ≤ ar i
  fvB : ∀ i, ∀ v ∈ (defB i).varFinset, v < ar i
  exUnique : ∀ i, Derives (tac0FamilySpec pm) [] [bdExUnique (ar i) (defB i) (defF i)]
  uniq : ∀ i, Derives (tac0FamilySpec pm) []
    [allVar (ar i) (allVar (ar i + 1)
      ((defF i ⊓ subst1 (ar i) (varT (ar i + 1)) (defF i)).imp
        (eqF (varT (ar i)) (varT (ar i + 1)))))]

private theorem subst1_self_cb {L : FirstOrder.Language} (x : ℕ) (φ : L.Formula ℕ) :
    subst1 x (Term.var x) φ = φ := by
  have hfn : (fun y => if y = x then (Term.var x : L.Term ℕ) else Term.var y) = Term.var := by
    funext y; by_cases hy : y = x <;> simp [hy]
  change φ.subst _ = _; rw [hfn, formula_subst_var]

/-- Build `ExtDefSpec pm k` from `k` functions satisfying `IsEsbDefinable (tac0FamilySpec pm) 0`. -/
theorem ExtDefSpec.ofEsbDefinable (pm : Option ℕ) {k : ℕ} (ar : Fin k → ℕ)
    (fs : ∀ i : Fin k, (Fin (ar i) → ℕ) → ℕ)
    (hdef : ∀ i, IsEsbDefinable (tac0FamilySpec pm) 0 (fs i)) :
    Nonempty (ExtDefSpec pm k) := by
  choose A t hEsb hfvA hfvT hEx hUniq _ using hdef
  have hstrip : ∀ {T : TheorySpec} (p : ℕ) (φ : (tacLang T.hasCmod).Formula ℕ),
      Derives T [] [allVars p φ] → Derives T [] [φ] := fun p => by
    induction p with
    | zero => exact fun _ h => h
    | succ p ih =>
      intro φ h
      refine ih φ (.cut (allVar p (allVars p φ)) (.permR (List.Perm.swap _ _ _) (.weakR _ h))
        (.allL p (varT p) (allVars p φ) (by rw [subst1_self_cb]; exact .id _)))
  refine ⟨⟨ar, A, t, hEsb, hfvA, hfvT, fun i => ?_, fun i => hstrip (ar i) _ (hUniq i)⟩⟩
  have hEx0 : Derives (tac0FamilySpec pm) [] [bdEx (ar i) (t i) (A i)] := hstrip (ar i) _ (hEx i)
  have hUn0 : Derives (tac0FamilySpec pm) [] [allVar (ar i) (allVar (ar i + 1)
      ((A i ⊓ subst1 (ar i) (varT (ar i + 1)) (A i)).imp
        (eqF (varT (ar i)) (varT (ar i + 1)))))] := hstrip (ar i) _ (hUniq i)
  refine Derives.andR hEx0 ?_
  set z := freshVar (ar i) (t i) (A i)
  have hz_gt : ar i < z := freshVar_gt_var (ar i) (t i) (A i)
  refine .allR (ar i) (ar i) _ (fun _ h => nomatch h) (fun _ h => nomatch h)
    (not_mem_freeVarFinset_allVar _ _) ?_
  rw [subst1_self_cb]
  refine .allR z z _ (fun _ h => nomatch h) (fun _ h => nomatch h)
    (not_mem_freeVarFinset_allVar _ _) ?_
  rw [subst1_self_cb]; refine .impR _ _ (Derives.andL (Derives.andL ?_))
  have hinst1 : Derives (tac0FamilySpec pm) [] [allVar (ar i + 1)
      ((A i ⊓ subst1 (ar i) (varT (ar i + 1)) (A i)).imp
        (eqF (varT (ar i)) (varT (ar i + 1))))] :=
    .cut _ (.permR (List.Perm.swap _ _ _) (.weakR _ hUn0))
      (.allL (ar i) (varT (ar i)) _ (by rw [subst1_self_cb]; exact .id _))
  have hinst2 : Derives (tac0FamilySpec pm) []
      [(A i ⊓ subst1 (ar i) (varT z) (A i)).imp (eqF (varT (ar i)) (varT z))] := by
    refine .cut _ (.permR (List.Perm.swap _ _ _) (.weakR _ hinst1))
      (.allL (ar i + 1) (varT z) _ ?_)
    have hsub : subst1 (ar i + 1) (varT z)
        ((A i ⊓ subst1 (ar i) (varT (ar i + 1)) (A i)).imp
          (eqF (varT (ar i)) (varT (ar i + 1)))) =
        (A i ⊓ subst1 (ar i) (varT z) (A i)).imp (eqF (varT (ar i)) (varT z)) := by
      change ((A i).subst _ ⊓ (subst1 (ar i) (varT (ar i + 1)) (A i)).subst _).imp
        ((eqF (varT (ar i)) (varT (ar i + 1))).subst _) = _
      have hA1 : (A i).subst (fun y => if y = ar i + 1 then varT z else varT y) = A i := by
        rw [formula_subst_congr (σ₂ := Term.var) (fun v hv => by
          have := hfvA i v hv; have hne : v ≠ ar i + 1 := by omega
          simp [hne]), formula_subst_var]
      have hA2 : (subst1 (ar i) (varT (ar i + 1)) (A i)).subst
          (fun y => if y = ar i + 1 then varT z else varT y) = subst1 (ar i) (varT z) (A i) := by
        simp only [subst1, formula_subst_subst]
        refine formula_subst_congr fun v hv => ?_
        have := hfvA i v hv
        by_cases hv1 : v = ar i
        · subst hv1; simp [Term.subst]
        · have hv2 : v ≠ ar i + 1 := by omega
          simp [hv1, hv2, Term.subst]
      rw [hA1, hA2, subst_eqF]; simp
    rw [hsub]; exact .id _
  exact Derives.mp (hinst2.weakL_subset (by simp))
    (Derives.andR (Derives.of_mem (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self)
      (.cut _ (Derives.of_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
          List.mem_cons_self)
        (Derives.andL (Derives.of_mem (List.mem_cons_of_mem _ List.mem_cons_self)
          List.mem_cons_self))))

/-- Defining axiom for the `i`-th extended function symbol `f_i`:
`defF_i(v_0, ..., v_{m-1}, f_i(v_0, ..., v_{m-1}))`. -/
@[expose] def extDefAxiom {pm : Option ℕ} {k : ℕ} (E : ExtDefSpec pm k) (i : Fin k) :
    (extTacLang k E.ar).Formula ℕ :=
  subst1 (E.ar i) (Term.func (.ext i) (fun j => eVarT j.val)) (embedF (E.defF i))

mutual

/-- Sequent derivability in the extended theory `TAC⁰(f₀, ..., f_{k-1})` (`pm = none`) or
`TAC⁰[n](f₀, ..., f_{k-1})` (`pm = some n`). -/
inductive ExtDerives (pm : Option ℕ) {k : ℕ} (E : ExtDefSpec pm k) :
    List ((extTacLang k E.ar).Formula ℕ) → List ((extTacLang k E.ar).Formula ℕ) → Prop where
  | id (φ) : ExtDerives pm E [φ] [φ]
  | weakL {Γ Δ} (φ) : ExtDerives pm E Γ Δ → ExtDerives pm E (φ :: Γ) Δ
  | weakR {Γ Δ} (φ) : ExtDerives pm E Γ Δ → ExtDerives pm E Γ (φ :: Δ)
  | contrL {Γ Δ} (φ) : ExtDerives pm E (φ :: φ :: Γ) Δ → ExtDerives pm E (φ :: Γ) Δ
  | contrR {Γ Δ} (φ) : ExtDerives pm E Γ (φ :: φ :: Δ) → ExtDerives pm E Γ (φ :: Δ)
  | permL {Γ₁ Γ₂ Δ} : Γ₁.Perm Γ₂ → ExtDerives pm E Γ₁ Δ → ExtDerives pm E Γ₂ Δ
  | permR {Γ Δ₁ Δ₂} : Δ₁.Perm Δ₂ → ExtDerives pm E Γ Δ₁ → ExtDerives pm E Γ Δ₂
  | cut {Γ Δ} (φ) : ExtDerives pm E Γ (φ :: Δ) → ExtDerives pm E (φ :: Γ) Δ → ExtDerives pm E Γ Δ
  | botL : ExtDerives pm E [⊥] []
  | impL {Γ Δ} (φ ψ) :
      ExtDerives pm E Γ (φ :: Δ) → ExtDerives pm E (ψ :: Γ) Δ → ExtDerives pm E (φ.imp ψ :: Γ) Δ
  | impR {Γ Δ} (φ ψ) : ExtDerives pm E (φ :: Γ) (ψ :: Δ) → ExtDerives pm E Γ (φ.imp ψ :: Δ)
  | allL {Γ Δ} (x : ℕ) (t : (extTacLang k E.ar).Term ℕ) (φ : (extTacLang k E.ar).Formula ℕ) :
      ExtDerives pm E (subst1 x t φ :: Γ) Δ → ExtDerives pm E (allVar x φ :: Γ) Δ
  | allR {Γ Δ} (x a : ℕ) (φ : (extTacLang k E.ar).Formula ℕ) :
      FreshForList a Γ → FreshForList a Δ → a ∉ (allVar x φ).freeVarFinset →
      ExtDerives pm E Γ (subst1 x (eVarT a) φ :: Δ) → ExtDerives pm E Γ (allVar x φ :: Δ)
  | eqRefl (t : (extTacLang k E.ar).Term ℕ) : ExtDerives pm E [] [eEqF t t]
  | eqSubst (x : ℕ) (t₁ t₂ : (extTacLang k E.ar).Term ℕ) (φ : (extTacLang k E.ar).Formula ℕ) :
      ExtDerives pm E [eEqF t₁ t₂, subst1 x t₁ φ] [subst1 x t₂ φ]
  | basicAx (φ : L_TAC0.Formula ℕ) (hφ : φ ∈ basicAxiomList false)
      (σ : ℕ → (extTacLang k E.ar).Term ℕ) :
      ExtDerives pm E [] [(embedF φ).subst σ]
  | bitExt (σ : ℕ → (extTacLang k E.ar).Term ℕ) :
      ExtDerives pm E [] [(embedF (bitExtAxiom false)).subst σ]
  | extDefAx (i : Fin k) (σ : ℕ → (extTacLang k E.ar).Term ℕ) :
      ExtDerives pm E [] [(extDefAxiom E i).subst σ]
  | bitComp (y i : ℕ) (s : (extTacLang k E.ar).Term ℕ) (A : (extTacLang k E.ar).Formula ℕ) :
      y ≠ i → y ∉ s.varFinset → i ∉ s.varFinset → y ∉ A.freeVarFinset →
      ExtIsEsb pm E A → ExtDerives pm E [] [eBitCompAxiom y i s A]
  | esbLIND {Γ Δ} (a : ℕ) (t : (extTacLang k E.ar).Term ℕ) (A : (extTacLang k E.ar).Formula ℕ) :
      ExtIsEsb pm E A → FreshForList a Γ → FreshForList a Δ →
      ExtDerives pm E (A :: Γ) (subst1 a (eAddT (eVarT a) eOneT) A :: Δ) →
      ExtDerives pm E (subst1 a eZeroT A :: Γ) (subst1 a (eLenT t) A :: Δ)
  | nPIND {Γ Δ} (n : ℕ) (hn : pm = some n)
      (a b y z z' : ℕ) (t : (extTacLang k E.ar).Term ℕ) (B Bk : (extTacLang k E.ar).Formula ℕ) :
      a ≠ b → y ≠ a → y ∉ t.varFinset → (y = b ∨ y ∉ B.freeVarFinset) →
      z ≠ a → z ≠ b → z' ≠ a → z' ≠ b → z' ≠ z →
      b ∉ Bk.freeVarFinset → z ∉ Bk.freeVarFinset → z ∉ B.freeVarFinset →
      ExtIsEsb pm E B → ExtIsEsb pm E Bk →
      FreshForList a Γ → FreshForList a Δ → FreshForList b Γ → FreshForList b Δ →
      ExtDerives pm E (eLtF (eVarT b) (embedT (numeral n)) :: subst1 a (eDiv2T (eVarT a)) B :: Γ)
        (eBdExLt z (embedT (numeral n)) (subst1 b (eVarT z) B ⊓ ePindStepA n Bk z' b z) :: Δ) →
      ExtDerives pm E Γ (eBdExLt z' (embedT (numeral 2)) Bk :: Δ) →
      ExtDerives pm E (eLtF (eVarT b) (embedT (numeral n)) :: subst1 a eZeroT B :: Γ)
        (exVar y (subst1 a t (subst1 b (eVarT y) B)) :: Δ)

/-- Essentially sharply bounded (`esb`) formulas in the extended theory. -/
inductive ExtIsEsb (pm : Option ℕ) {k : ℕ} (E : ExtDefSpec pm k) :
    (extTacLang k E.ar).Formula ℕ → Prop where
  | falsum : ExtIsEsb pm E ⊥
  | equal (t₁ t₂) : ExtIsEsb pm E (eEqF t₁ t₂)
  | le (t₁ t₂) : ExtIsEsb pm E (eLeF t₁ t₂)
  | imp {φ ψ} : ExtIsEsb pm E φ → ExtIsEsb pm E ψ → ExtIsEsb pm E (φ.imp ψ)
  | sbdEx {x t φ} : x ∉ t.varFinset → ExtIsEsb pm E φ → ExtIsEsb pm E (eSbdEx x t φ)
  | sbdAll {x t φ} : x ∉ t.varFinset → ExtIsEsb pm E φ → ExtIsEsb pm E (eSbdAll x t φ)
  | exUniqueEx {x s A B} :
      x ∉ s.varFinset → ExtIsEsb pm E A → ExtIsEsb pm E B →
      ExtDerives pm E [] [eBdExUnique x s A] → ExtIsEsb pm E (eBdEx x s (A ⊓ B))
  | exUniqueAll {x s A B} :
      x ∉ s.varFinset → ExtIsEsb pm E A → ExtIsEsb pm E B →
      ExtDerives pm E [] [eBdExUnique x s A] → ExtIsEsb pm E (eBdAll x s (A.imp B))

end

/-! ### Derived `LK` Rules and Embedding `Derives → ExtDerives` -/

namespace ExtDerives

variable {pm : Option ℕ} {k : ℕ} {E : ExtDefSpec pm k}

theorem weakL_list {Γ Δ} (Γ' : List ((extTacLang k E.ar).Formula ℕ))
    (h : ExtDerives pm E Γ Δ) : ExtDerives pm E (Γ' ++ Γ) Δ :=
  Γ'.rec h (fun φ _ ih => .weakL φ ih)

theorem weakR_list {Γ Δ} (Δ' : List ((extTacLang k E.ar).Formula ℕ))
    (h : ExtDerives pm E Γ Δ) : ExtDerives pm E Γ (Δ' ++ Δ) :=
  Δ'.rec h (fun φ _ ih => .weakR φ ih)

private theorem exists_perm_cons_of_mem {α : Type*} {a : α} {l : List α} (h : a ∈ l) :
    ∃ l', l.Perm (a :: l') := by
  induction l with
  | nil => cases h
  | cons b l ih =>
    rcases List.mem_cons.mp h with rfl | hl
    · exact ⟨l, List.Perm.refl _⟩
    · obtain ⟨l', hl'⟩ := ih hl; exact ⟨b :: l', (List.Perm.cons b hl').trans (.swap a b l')⟩

private theorem weakL_subset_aux {Γ₁ Γ₀ Γ₂ Δ} (hsub : ∀ φ ∈ Γ₁, φ ∈ Γ₂)
    (h : ExtDerives pm E (Γ₁ ++ Γ₀) Δ) : ExtDerives pm E (Γ₂ ++ Γ₀) Δ := by
  induction Γ₁ generalizing Γ₀ with
  | nil => exact weakL_list Γ₂ h
  | cons φ Γ₁ ih =>
    obtain ⟨Γ₂', hperm⟩ := exists_perm_cons_of_mem (hsub φ List.mem_cons_self)
    have h2 := ih (fun ψ hψ => hsub ψ (List.mem_cons_of_mem _ hψ)) (.permL List.perm_middle.symm h)
    exact .permL (hperm.symm.append_right Γ₀) (.contrL φ
      (.permL ((hperm.append_right _).trans (List.Perm.cons φ List.perm_middle)) h2))

theorem weakL_subset {Γ₁ Γ₂ Δ} (hsub : ∀ φ ∈ Γ₁, φ ∈ Γ₂)
    (h : ExtDerives pm E Γ₁ Δ) : ExtDerives pm E Γ₂ Δ := by
  simpa using weakL_subset_aux (Γ₀ := []) hsub (by simpa using h)

private theorem weakR_subset_aux {Γ Δ₁ Δ₀ Δ₂} (hsub : ∀ φ ∈ Δ₁, φ ∈ Δ₂)
    (h : ExtDerives pm E Γ (Δ₁ ++ Δ₀)) : ExtDerives pm E Γ (Δ₂ ++ Δ₀) := by
  induction Δ₁ generalizing Δ₀ with
  | nil => exact weakR_list Δ₂ h
  | cons φ Δ₁ ih =>
    obtain ⟨Δ₂', hperm⟩ := exists_perm_cons_of_mem (hsub φ List.mem_cons_self)
    have h2 := ih (fun ψ hψ => hsub ψ (List.mem_cons_of_mem _ hψ)) (.permR List.perm_middle.symm h)
    exact .permR (hperm.symm.append_right Δ₀) (.contrR φ
      (.permR ((hperm.append_right _).trans (List.Perm.cons φ List.perm_middle)) h2))

theorem weakR_subset {Γ Δ₁ Δ₂} (hsub : ∀ φ ∈ Δ₁, φ ∈ Δ₂)
    (h : ExtDerives pm E Γ Δ₁) : ExtDerives pm E Γ Δ₂ := by
  simpa using weakR_subset_aux (Δ₀ := []) hsub (by simpa using h)

theorem of_mem {Γ Δ} {φ} (hL : φ ∈ Γ) (hR : φ ∈ Δ) : ExtDerives pm E Γ Δ :=
  (ExtDerives.id φ).weakL_subset (by simp [hL]) |>.weakR_subset (by simp [hR])
theorem botL_gen {Γ Δ} (h : (⊥ : (extTacLang k E.ar).Formula ℕ) ∈ Γ) : ExtDerives pm E Γ Δ :=
  ExtDerives.botL.weakL_subset (by simp [h]) |>.weakR_subset (by simp)
theorem notL {Γ Δ} {φ} (h : ExtDerives pm E Γ (φ :: Δ)) : ExtDerives pm E (φ.not :: Γ) Δ :=
  .impL φ ⊥ h (botL_gen List.mem_cons_self)
theorem notR {Γ Δ} {φ} (h : ExtDerives pm E (φ :: Γ) Δ) : ExtDerives pm E Γ (φ.not :: Δ) :=
  .impR φ ⊥ (.weakR ⊥ h)
theorem andL {Γ Δ} {φ ψ} (h : ExtDerives pm E (φ :: ψ :: Γ) Δ) :
    ExtDerives pm E (φ ⊓ ψ :: Γ) Δ :=
  notL (.impR φ ψ.not (notR (.permL (List.Perm.swap ψ φ Γ) h)))
theorem andR {Γ Δ} {φ ψ} (h1 : ExtDerives pm E Γ (φ :: Δ)) (h2 : ExtDerives pm E Γ (ψ :: Δ)) :
    ExtDerives pm E Γ (φ ⊓ ψ :: Δ) := notR (.impL φ ψ.not h1 (notL h2))
theorem orL {Γ Δ} {φ ψ} (h1 : ExtDerives pm E (φ :: Γ) Δ) (h2 : ExtDerives pm E (ψ :: Γ) Δ) :
    ExtDerives pm E (φ ⊔ ψ :: Γ) Δ := .impL φ.not ψ (notR h1) h2
theorem orR1 {Γ Δ} {φ ψ} (h : ExtDerives pm E Γ (φ :: Δ)) : ExtDerives pm E Γ (φ ⊔ ψ :: Δ) :=
  .impR φ.not ψ (notL (.permR (List.Perm.swap _ _ _) (.weakR ψ h)))
theorem orR2 {Γ Δ} {φ ψ} (h : ExtDerives pm E Γ (ψ :: Δ)) : ExtDerives pm E Γ (φ ⊔ ψ :: Δ) :=
  .impR φ.not ψ (.weakL φ.not h)
theorem iffL1 {Γ Δ} {φ ψ} (h1 : ExtDerives pm E Γ (φ :: Δ)) (h2 : ExtDerives pm E (ψ :: Γ) Δ) :
    ExtDerives pm E (φ.iff ψ :: Γ) Δ :=
  andL (.impL φ ψ (.weakL (ψ.imp φ) h1) (.permL (List.Perm.swap _ _ _) (.weakL (ψ.imp φ) h2)))
theorem iffL2 {Γ Δ} {φ ψ} (h1 : ExtDerives pm E Γ (ψ :: Δ)) (h2 : ExtDerives pm E (φ :: Γ) Δ) :
    ExtDerives pm E (φ.iff ψ :: Γ) Δ :=
  andL (.permL (List.Perm.swap _ _ _)
    (.impL ψ φ (.weakL (φ.imp ψ) h1) (.permL (List.Perm.swap _ _ _) (.weakL (φ.imp ψ) h2))))
theorem iffR {Γ Δ} {φ ψ} (h1 : ExtDerives pm E (φ :: Γ) (ψ :: Δ))
    (h2 : ExtDerives pm E (ψ :: Γ) (φ :: Δ)) : ExtDerives pm E Γ (φ.iff ψ :: Δ) :=
  andR (.impR φ ψ h1) (.impR ψ φ h2)

theorem exR {Γ Δ} (x : ℕ) (t : (extTacLang k E.ar).Term ℕ) (φ : (extTacLang k E.ar).Formula ℕ)
    (h : ExtDerives pm E Γ (subst1 x t φ :: Δ)) : ExtDerives pm E Γ (exVar x φ :: Δ) :=
  notR (.allL x t φ.not (notL h))

theorem exL {Γ Δ} (x a : ℕ) (φ : (extTacLang k E.ar).Formula ℕ)
    (hΓ : FreshForList a Γ) (hΔ : FreshForList a Δ) (hφ : a ∉ (exVar x φ).freeVarFinset)
    (h : ExtDerives pm E (subst1 x (eVarT a) φ :: Γ) Δ) : ExtDerives pm E (exVar x φ :: Γ) Δ := by
  refine notL (.allR x a φ.not hΓ hΔ ?_ (notR h))
  simpa [exVar_eq_ex, allVar_eq_all, BoundedFormula.ex, BoundedFormula.not,
    BoundedFormula.freeVarFinset,
    bindVar_eq_relabel, BoundedFormula.relabel_imp, BoundedFormula.relabel,
      BoundedFormula.mapTermRel] using hφ

theorem mp {Γ Δ} {φ ψ} (himp : ExtDerives pm E Γ (φ.imp ψ :: Δ))
    (hφ : ExtDerives pm E Γ (φ :: Δ)) : ExtDerives pm E Γ (ψ :: Δ) :=
  .cut (φ.imp ψ) (.permR (List.Perm.swap _ _ _) (.weakR ψ himp))
    (.impL φ ψ (.permR (List.Perm.swap _ _ _) (.weakR ψ hφ))
      (of_mem List.mem_cons_self List.mem_cons_self))

private theorem subst_eEqF_left {k : ℕ} {ar : Fin k → ℕ} (w : ℕ) (s u : (extTacLang k ar).Term ℕ)
    (hw : w ∉ u.varFinset) : subst1 w s (eEqF (eVarT w) u) = eEqF s u := by
  change BoundedFormula.equal _ _ = BoundedFormula.equal _ _
  have h1 : (Term.relabel (Sum.inl : ℕ → ℕ ⊕ Fin 0) (eVarT w)).subst
      (Sum.elim (Term.relabel Sum.inl ∘ fun y => if y = w then s else eVarT y)
        (Term.var ∘ Sum.inr)) = s.relabel Sum.inl := by simp [Term.relabel, Term.subst]
  have h2 : ∀ v : (extTacLang k ar).Term ℕ, w ∉ v.varFinset →
      (v.relabel (Sum.inl : ℕ → ℕ ⊕ Fin 0)).subst
        (Sum.elim (Term.relabel Sum.inl ∘ fun y => if y = w then s else eVarT y)
          (Term.var ∘ Sum.inr)) = v.relabel Sum.inl := by
    intro v hv; induction v with
    | var y =>
      have hyw : y ≠ w := fun h => hv (by subst h; simp [Term.varFinset])
      simp [Term.relabel, Term.subst, hyw]
    | func f ts ih =>
      simp only [Term.relabel, Term.subst]; congr 1; funext i
      exact ih i fun h => hv (by
        simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]; exact ⟨i, h⟩)
  dsimp only; rw [h1, h2 u hw]

theorem eqSymm {Γ Δ} (t₁ t₂ : (extTacLang k E.ar).Term ℕ) :
    ExtDerives pm E (eEqF t₁ t₂ :: Γ) (eEqF t₂ t₁ :: Δ) := by
  let w := max (t₁.varFinset.sup _root_.id) (t₂.varFinset.sup _root_.id) + 1
  have hw1 : w ∉ t₁.varFinset := fun h => by
    have hle : w ≤ t₁.varFinset.sup _root_.id := Finset.le_sup (f := _root_.id) h; omega
  have hs := ExtDerives.eqSubst (pm := pm) (E := E) w t₁ t₂ (eEqF (eVarT w) t₁)
  rw [subst_eEqF_left w t₁ t₁ hw1, subst_eEqF_left w t₂ t₁ hw1] at hs
  exact .cut (eEqF t₁ t₁)
    ((ExtDerives.eqRefl t₁).weakL_subset (by simp) |>.weakR_subset (by simp))
    (hs.weakL_subset (by intro ψ hψ; simp at hψ ⊢; tauto) |>.weakR_subset (by simp))

theorem eqRewriteR {Γ Δ} (x : ℕ) (t₁ t₂ : (extTacLang k E.ar).Term ℕ)
    (φ : (extTacLang k E.ar).Formula ℕ) (heq : ExtDerives pm E Γ [eEqF t₁ t₂])
    (hφ : ExtDerives pm E Γ (subst1 x t₁ φ :: Δ)) : ExtDerives pm E Γ (subst1 x t₂ φ :: Δ) :=
  .cut (eEqF t₁ t₂) (heq.weakR_subset (by simp))
    (.cut (subst1 x t₁ φ) (.weakL _ (.permR (List.Perm.swap _ _ _) (.weakR _ hφ)))
      ((ExtDerives.eqSubst x t₁ t₂ φ).weakL_subset (by intro ψ hψ; simp at hψ ⊢; tauto)
        |>.weakR_subset (by simp)))

theorem eqTrans {Γ Δ} (t₁ t₂ t₃ : (extTacLang k E.ar).Term ℕ)
    (h12 : ExtDerives pm E Γ [eEqF t₁ t₂]) (h23 : ExtDerives pm E Γ (eEqF t₂ t₃ :: Δ)) :
    ExtDerives pm E Γ (eEqF t₁ t₃ :: Δ) := by
  let w := max (t₁.varFinset.sup _root_.id)
    (max (t₂.varFinset.sup _root_.id) (t₃.varFinset.sup _root_.id)) + 1
  have hw3 : w ∉ t₃.varFinset := fun h => by
    have hle : w ≤ t₃.varFinset.sup _root_.id := Finset.le_sup (f := _root_.id) h; omega
  have h21 : ExtDerives pm E Γ [eEqF t₂ t₁] := .cut _ (h12.weakR_subset (by simp)) (eqSymm t₁ t₂)
  have hr := eqRewriteR w t₂ t₁ (eEqF (eVarT w) t₃) h21 (by rwa [subst_eEqF_left w t₂ t₃ hw3])
  rwa [subst_eEqF_left w t₁ t₃ hw3] at hr

/-- Simultaneous embedding of base `Derives` and `IsEsb` into `ExtDerives` and `ExtIsEsb`. -/
theorem of_base_and_esb :
    (∀ Γ Δ, Derives (tac0FamilySpec pm) Γ Δ →
      ExtDerives pm E (Γ.map embedF) (Δ.map embedF)) ∧
    (∀ φ, IsEsb (tac0FamilySpec pm) φ → ExtIsEsb pm E (embedF φ)) := by
  have hfr_map : ∀ {a : ℕ} {L : List (L_TAC0.Formula ℕ)}, FreshForList a L →
      FreshForList a (L.map (embedF (ar := E.ar))) := fun hL ψ hψ => by
    obtain ⟨χ, hχ, rfl⟩ := List.mem_map.mp hψ; rw [embedF_freeVarFinset]; exact hL χ hχ
  have hlen : ∀ t : L_TAC0.Term ℕ, embedT (ar := E.ar) (lenT t) = eLenT (embedT t) := fun t => by
    simp only [embedT, LHom.onTerm, eLenT]; congr 1; funext j; fin_cases j; rfl
  have hboth : (∀ Γ Δ, Derives (TheorySpec.mk false none none ∅) Γ Δ →
      ExtDerives pm E (Γ.map embedF) (Δ.map embedF)) ∧
      (∀ φ, IsEsb (TheorySpec.mk false none none ∅) φ → ExtIsEsb pm E (embedF φ)) := by
    refine (fun b01 b02 b03 b04 b05 b06 b07 b08 b09 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20
        b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 =>
      ⟨fun _ _ h => @Derives.rec (TheorySpec.mk false none none ∅)
          (fun Γ Δ _ => ExtDerives pm E (Γ.map embedF) (Δ.map embedF))
          (fun φ _ => ExtIsEsb pm E (embedF φ)) b01 b02 b03 b04 b05 b06
          b07 b08 b09 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28
          b29 b30 _ _ h,
       fun _ h => @IsEsb.rec (TheorySpec.mk false none none ∅)
          (fun Γ Δ _ => ExtDerives pm E (Γ.map embedF) (Δ.map embedF))
          (fun φ _ => ExtIsEsb pm E (embedF φ)) b01 b02 b03 b04 b05 b06 b07
          b08 b09 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29
          b30 _ h⟩) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_
    · intro φ; exact .id (embedF φ)
    · intro _ _ φ _ ih; exact .weakL (embedF φ) ih
    · intro _ _ φ _ ih; exact .weakR (embedF φ) ih
    · intro _ _ φ _ ih; exact .contrL (embedF φ) ih
    · intro _ _ φ _ ih; exact .contrR (embedF φ) ih
    · intro _ _ _ hp _ ih; exact .permL (hp.map embedF) ih
    · intro _ _ _ hp _ ih; exact .permR (hp.map embedF) ih
    · intro _ _ φ _ _ ih1 ih2; exact .cut (embedF φ) ih1 ih2
    · exact .botL
    · intro _ _ φ ψ _ _ ih1 ih2; exact .impL (embedF φ) (embedF ψ) ih1 ih2
    · intro _ _ φ ψ _ ih; exact .impR (embedF φ) (embedF ψ) ih
    · intro Γ Δ x t φ _ ih
      rw [List.map_cons, embedF_allVar]; rw [List.map_cons, embedF_subst1] at ih
      exact .allL x (embedT t) (embedF φ) ih
    · intro Γ Δ x a φ hΓ hΔ hφ _ ih
      rw [List.map_cons, embedF_allVar]; rw [List.map_cons, embedF_subst1] at ih
      refine .allR x a (embedF φ) (hfr_map hΓ) (hfr_map hΔ)
        (by rw [← embedF_allVar, embedF_freeVarFinset]; exact hφ) ih
    · intro t; simp only [List.map_nil, List.map_cons, embedF_eqF]; exact .eqRefl _
    · intro x t₁ t₂ φ
      simp only [List.map_cons, List.map_nil, embedF_eqF, embedF_subst1]; exact .eqSubst x _ _ _
    · intro φ hφ σ; simp only [List.map_nil, List.map_cons, embedF_subst]
      exact .basicAx φ hφ (embedT ∘ σ)
    · intro σ; simp only [List.map_nil, List.map_cons, embedF_subst]
      exact .bitExt (embedT ∘ σ)
    · intro y i s A h1 h2 h3 h4 _ ihA
      simp only [List.map_nil, List.map_cons, embedF_bitCompAxiom]
      exact .bitComp y i (embedT s) (embedF A) h1
        (by rwa [embedT_varFinset]) (by rwa [embedT_varFinset]) (by rwa [embedF_freeVarFinset]) ihA
    · intro hT; cases hT
    · intro _ hφ; exact False.elim hφ
    · intro Γ Δ a t A _ hΓ hΔ _ ihA ihd
      simp only [List.map_cons, embedF_subst1] at ihd ⊢
      have hz : embedT (ar := E.ar) zeroT = eZeroT := by
        simp only [embedT, LHom.onTerm, eZeroT]; congr 1; funext j; exact Fin.elim0 j
      have ho : embedT (ar := E.ar) oneT = eOneT := by
        simp only [embedT, LHom.onTerm, eOneT]; congr 1; funext j; exact Fin.elim0 j
      have ha : embedT (ar := E.ar) (addT (varT a) oneT) = eAddT (eVarT a) eOneT := by
        simp only [embedT, LHom.onTerm, eAddT]
        congr 1; funext j; fin_cases j
        · rfl
        · exact ho
      rw [hz, hlen]; rw [ha] at ihd
      exact .esbLIND a (embedT t) (embedF A) ihA (hfr_map hΓ) (hfr_map hΔ) ihd
    · intro _ _ _ _ hn; cases hn
    · exact .falsum
    · intro t₁ t₂; rw [embedF_eqF]; exact .equal _ _
    · intro t₁ t₂; rw [embedF_leF]; exact .le _ _
    · intro _ _ _ _ ih1 ih2; exact .imp ih1 ih2
    · intro x t φ hx _ ih; rw [sbdEx_eq_bdEx, embedF_bdEx, hlen]
      exact .sbdEx (by rwa [embedT_varFinset]) ih
    · intro x t φ hx _ ih; rw [sbdAll_eq_bdAll, embedF_bdAll, hlen]
      exact .sbdAll (by rwa [embedT_varFinset]) ih
    · intro x s A B hx _ _ _ ihA ihB ihU; rw [embedF_bdEx]
      exact .exUniqueEx (by rwa [embedT_varFinset]) ihA ihB (by
        change ExtDerives pm E [] [eBdExUnique x (embedT s) (embedF A)]
        rw [← embedF_bdExUnique]; exact ihU)
    · intro x s A B hx _ _ _ ihA ihB ihU; rw [embedF_bdAll]
      exact .exUniqueAll (by rwa [embedT_varFinset]) ihA ihB (by
        change ExtDerives pm E [] [eBdExUnique x (embedT s) (embedF A)]
        rw [← embedF_bdExUnique]; exact ihU)
  exact ⟨fun _ _ h => hboth.1 _ _ ((tac0Family_derives_iff pm).mp h),
    fun _ h => hboth.2 _ ((tac0Family_esb_iff pm).mp h)⟩

theorem of_base {Γ Δ} (h : Derives (tac0FamilySpec pm) Γ Δ) :
    ExtDerives pm E (Γ.map embedF) (Δ.map embedF) := of_base_and_esb.1 Γ Δ h

end ExtDerives

/-! ### Monotone Base Upper Bounds (`boundBaseTerm` and `boundTerm`) -/

/-- Monotone base-language upper bound for `t.subst σ` when variables are bounded by `σ`. -/
@[expose] def boundBaseTerm : L_TAC0.Term ℕ → (ℕ → L_TAC0.Term ℕ) → L_TAC0.Term ℕ
  | .var x, σ => σ x
  | .func .zero _, _ => zeroT
  | .func .one _, _ => oneT
  | .func .add ts, σ => addT (boundBaseTerm (ts 0) σ) (boundBaseTerm (ts 1) σ)
  | .func .sub ts, σ => boundBaseTerm (ts 0) σ
  | .func .div2 ts, σ => boundBaseTerm (ts 0) σ
  | .func .len ts, σ => lenT (boundBaseTerm (ts 0) σ)
  | .func .msp ts, σ => boundBaseTerm (ts 0) σ
  | .func .pad ts, σ => padT (boundBaseTerm (ts 0) σ) (boundBaseTerm (ts 1) σ)
  | .func .smash ts, σ => smashT (boundBaseTerm (ts 0) σ) (boundBaseTerm (ts 1) σ)

theorem boundBaseTerm_varFinset (t : L_TAC0.Term ℕ) (σ : ℕ → L_TAC0.Term ℕ) :
    (boundBaseTerm t σ).varFinset ⊆ t.varFinset.biUnion (fun v => (σ v).varFinset) := by
  have hbin : ∀ {f₁ f₂ : TacFunc false 2} {ts : Fin 2 → L_TAC0.Term ℕ} {z : ℕ},
      (∀ i : Fin 2, (boundBaseTerm (ts i) σ).varFinset ⊆
        (ts i).varFinset.biUnion (fun v => (σ v).varFinset)) →
      z ∈ (Term.func f₁ ![boundBaseTerm (ts 0) σ, boundBaseTerm (ts 1) σ]).varFinset →
      z ∈ (Term.func f₂ ts).varFinset.biUnion (fun v => (σ v).varFinset) := by
    intro f₁ f₂ ts z ih hz
    simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and] at hz ⊢
    obtain ⟨i, hi⟩ := hz; fin_cases i
    · obtain ⟨v, hv, hzv⟩ := Finset.mem_biUnion.mp (ih 0 hi); exact ⟨v, ⟨0, hv⟩, hzv⟩
    · obtain ⟨v, hv, hzv⟩ := Finset.mem_biUnion.mp (ih 1 hi); exact ⟨v, ⟨1, hv⟩, hzv⟩
  have hfst : ∀ {m : ℕ} {f : TacFunc false (m + 1)} {ts : Fin (m + 1) → L_TAC0.Term ℕ} {z : ℕ},
      z ∈ (ts 0).varFinset.biUnion (fun v => (σ v).varFinset) →
      z ∈ (Term.func f ts).varFinset.biUnion (fun v => (σ v).varFinset) := by
    intro m f ts z hz
    obtain ⟨v, hv, hzv⟩ := Finset.mem_biUnion.mp hz
    exact Finset.mem_biUnion.mpr ⟨v, by
      simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]; exact ⟨0, hv⟩, hzv⟩
  induction t with
  | var x => simp [boundBaseTerm, Term.varFinset]
  | func f ts ih =>
    cases f with
    | zero => simp [boundBaseTerm, zeroT_eq_func, Term.varFinset]
    | one => simp [boundBaseTerm, oneT_eq_func, Term.varFinset]
    | cmod h => nomatch h
    | add => exact fun _ hz => hbin ih hz
    | sub => exact fun _ hz => hfst (ih 0 hz)
    | div2 => exact fun _ hz => hfst (ih 0 hz)
    | len =>
      intro z hz
      simp only [boundBaseTerm, lenT_eq_func, Term.varFinset, Finset.mem_biUnion, Finset.mem_univ,
        true_and] at hz
      obtain ⟨i, hi⟩ := hz; fin_cases i; exact hfst (ih 0 hi)
    | msp => exact fun _ hz => hfst (ih 0 hz)
    | pad => exact fun _ hz => hbin ih hz
    | smash => exact fun _ hz => hbin ih hz

private theorem cast_head_cb {Γ : List (L_TAC0.Formula ℕ)} {φ ψ : L_TAC0.Formula ℕ}
    (h : φ = ψ) (hd : Derives tac0Spec Γ [φ]) : Derives tac0Spec Γ [ψ] := h ▸ hd

private theorem basicAx_eq_cb {Γ : List (L_TAC0.Formula ℕ)} {φ ψ : L_TAC0.Formula ℕ}
    (hφ : φ ∈ basicAxiomList false) (σ : ℕ → L_TAC0.Term ℕ) (heq : φ.subst σ = ψ) :
    Derives tac0Spec Γ [ψ] :=
  cast_head_cb heq (basicAx_tac0 (Γ := Γ) φ hφ σ)

private theorem weakL0_cb {Γ : List (L_TAC0.Formula ℕ)} {φ : L_TAC0.Formula ℕ}
    (h : Derives tac0Spec [] [φ]) : Derives tac0Spec Γ [φ] :=
  Γ.rec h (fun ψ _ ih => Derives.weakL ψ ih)

/-- `TAC⁰` derives `t.subst σ₁ ≤ boundBaseTerm t σ₂` whenever `σ₁ v ≤ σ₂ v` for all `v ∈ t`. -/
theorem derives_boundBaseTerm_mono {Γ : List (L_TAC0.Formula ℕ)} (t : L_TAC0.Term ℕ)
    (σ₁ σ₂ : ℕ → L_TAC0.Term ℕ)
    (hσ : ∀ v ∈ t.varFinset, Derives tac0Spec Γ [leF (σ₁ v) (σ₂ v)]) :
    Derives tac0Spec Γ [leF (t.subst σ₁) (boundBaseTerm t σ₂)] := by
  have hsub_u : ∀ (f : TacFunc false 1) (u : L_TAC0.Term ℕ) (σ : ℕ → L_TAC0.Term ℕ),
      (Term.func f ![u]).subst σ = Term.func f ![u.subst σ] := fun f u σ => by
    change Term.func f (fun i => (![u] i).subst σ) = _; congr 1; funext i; fin_cases i; rfl
  have hsub_b : ∀ (f : TacFunc false 2) (u v : L_TAC0.Term ℕ) (σ : ℕ → L_TAC0.Term ℕ),
      (Term.func f ![u, v]).subst σ = Term.func f ![u.subst σ, v.subst σ] := fun f u v σ => by
    change Term.func f (fun i => (![u, v] i).subst σ) = _; congr 1; funext i; fin_cases i <;> rfl
  have hlen_mono : ∀ u v : L_TAC0.Term ℕ,
      Derives tac0Spec Γ [leF u v] → Derives tac0Spec Γ [leF (lenT u) (lenT v)] := by
    intro u v huv
    have hmem : (leF (varT 0) (varT 1)).imp (leF (lenT (varT 0)) (lenT (varT 1))) ∈
        basicAxiomList false := by simp [basicAxiomList_eq_axioms]
    exact Derives.mp (basicAx_eq_cb hmem (fun | 0 => u | 1 => v | k => varT k) (by
      change (leF _ _).subst _ ⟹ (leF _ _).subst _ = _
      rw [subst_leF, subst_leF, hsub_u, hsub_u]; rfl)) huv
  induction t with
  | var x => exact hσ x (by simp [Term.varFinset])
  | func f ts ih =>
    have hi : ∀ j, Derives tac0Spec Γ [leF ((ts j).subst σ₁) (boundBaseTerm (ts j) σ₂)] := fun j =>
      ih j fun v hv => hσ v (by
        simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]; exact ⟨j, hv⟩)
    have hts1 : ∀ (f : TacFunc false 1) (us : Fin 1 → L_TAC0.Term ℕ),
        (Term.func f us).subst σ₁ = Term.func f ![(us 0).subst σ₁] := fun f us => by
      change Term.func f (fun i => (us i).subst σ₁) = _; congr 1; funext i; fin_cases i; rfl
    have hts2 : ∀ (f : TacFunc false 2) (us : Fin 2 → L_TAC0.Term ℕ),
        (Term.func f us).subst σ₁ = Term.func f ![(us 0).subst σ₁, (us 1).subst σ₁] :=
      fun f us => by
        change Term.func f (fun i => (us i).subst σ₁) = _; congr 1; funext i; fin_cases i <;> rfl
    cases f with
    | cmod h => nomatch h
    | zero =>
      exact cast_head_cb (by
        have : (Term.func TacFunc.zero ts).subst σ₁ = zeroT := by
          change Term.func (L := L_TAC0) TacFunc.zero _ = Term.func TacFunc.zero Fin.elim0
          congr 1; funext i; exact Fin.elim0 i
        rw [this]; rfl) (weakL0_cb (derives_leRefl zeroT))
    | one =>
      exact cast_head_cb (by
        have : (Term.func TacFunc.one ts).subst σ₁ = oneT := by
          change Term.func (L := L_TAC0) TacFunc.one _ = Term.func TacFunc.one Fin.elim0
          congr 1; funext i; exact Fin.elim0 i
        rw [this]; rfl) (weakL0_cb (derives_leRefl oneT))
    | add => exact cast_head_cb (by rw [hts2]; rfl) (derives_add_le_add _ _ _ _ (hi 0) (hi 1))
    | sub =>
      have hmem : leF (subT (varT 0) (varT 1)) (varT 0) ∈ basicAxiomList false := by
        simp [basicAxiomList_eq_axioms]
      have hsub : Derives tac0Spec Γ [leF (subT ((ts 0).subst σ₁) ((ts 1).subst σ₁))
          ((ts 0).subst σ₁)] :=
        basicAx_eq_cb hmem (fun | 0 => (ts 0).subst σ₁ | 1 => (ts 1).subst σ₁ | k => varT k)
          (by rw [subst_leF, hsub_b]; rfl)
      exact cast_head_cb (by rw [hts2]; rfl) (derives_leTrans _ _ _ hsub (hi 0))
    | div2 =>
      have hmem : leF (div2T (varT 0)) (varT 0) ∈ basicAxiomList false := by
        simp [basicAxiomList_eq_axioms]
      have hd : Derives tac0Spec Γ [leF (div2T ((ts 0).subst σ₁)) ((ts 0).subst σ₁)] :=
        basicAx_eq_cb hmem (fun | 0 => (ts 0).subst σ₁ | k => varT k)
          (by rw [subst_leF, hsub_u]; rfl)
      exact cast_head_cb (by rw [hts1]; rfl) (derives_leTrans _ _ _ hd (hi 0))
    | len => exact cast_head_cb (by rw [hts1]; rfl) (hlen_mono _ _ (hi 0))
    | msp =>
      have hmem : leF (mspT (varT 0) (varT 1)) (varT 0) ∈ basicAxiomList false := by
        simp [basicAxiomList_eq_axioms]
      have hm : Derives tac0Spec Γ [leF (mspT ((ts 0).subst σ₁) ((ts 1).subst σ₁))
          ((ts 0).subst σ₁)] :=
        basicAx_eq_cb hmem (fun | 0 => (ts 0).subst σ₁ | 1 => (ts 1).subst σ₁ | k => varT k)
          (by rw [subst_leF, hsub_b]; rfl)
      exact cast_head_cb (by rw [hts2]; rfl) (derives_leTrans _ _ _ hm (hi 0))
    | pad =>
      have hmem : (leF (varT 0) (varT 1) ⊓ leF (lenT (varT 2)) (lenT (varT 3))).imp
          (leF (padT (varT 0) (varT 2)) (padT (varT 1) (varT 3))) ∈ basicAxiomList false := by
        simp [basicAxiomList_eq_axioms]
      let σp : ℕ → L_TAC0.Term ℕ := fun
        | 0 => (ts 0).subst σ₁ | 1 => boundBaseTerm (ts 0) σ₂
        | 2 => (ts 1).subst σ₁ | 3 => boundBaseTerm (ts 1) σ₂ | k => varT k
      have hp := Derives.mp (basicAx_eq_cb hmem σp (by
        change ((leF _ _).subst _ ⊓ (leF _ _).subst _) ⟹ (leF _ _).subst _ = _
        rw [subst_leF, subst_leF, subst_leF, hsub_u, hsub_u, hsub_b, hsub_b]; rfl))
        (Derives.andR (hi 0) (hlen_mono _ _ (hi 1)))
      exact cast_head_cb (by rw [hts2]; rfl) hp
    | smash =>
      have hmem : (leF (lenT (varT 0)) (lenT (varT 2)) ⊓ leF (lenT (varT 1)) (lenT (varT 3))).imp
          (leF (smashT (varT 0) (varT 1)) (smashT (varT 2) (varT 3))) ∈ basicAxiomList false := by
        simp [basicAxiomList_eq_axioms]
      let σs : ℕ → L_TAC0.Term ℕ := fun
        | 0 => (ts 0).subst σ₁ | 1 => (ts 1).subst σ₁
        | 2 => boundBaseTerm (ts 0) σ₂ | 3 => boundBaseTerm (ts 1) σ₂ | k => varT k
      have hs := Derives.mp (basicAx_eq_cb hmem σs (by
        change ((leF _ _).subst _ ⊓ (leF _ _).subst _) ⟹ (leF _ _).subst _ = _
        rw [subst_leF, subst_leF, subst_leF, hsub_u, hsub_u, hsub_u, hsub_u, hsub_b, hsub_b]; rfl))
        (Derives.andR (hlen_mono _ _ (hi 0)) (hlen_mono _ _ (hi 1)))
      exact cast_head_cb (by rw [hts2]; rfl) hs

/-- Base-language upper bound `boundTerm E t` for any extended term `t`. -/
@[expose] def boundTerm {pm : Option ℕ} {k : ℕ} (E : ExtDefSpec pm k) :
    (extTacLang k E.ar).Term ℕ → L_TAC0.Term ℕ
  | .var x => varT x
  | .func f ts => match f, ts with
    | .base fb, ts => match fb, ts with
      | .zero, _ => zeroT
      | .one, _ => oneT
      | .cmod h, _ => nomatch h
      | .add, ts => addT (boundTerm E (ts 0)) (boundTerm E (ts 1))
      | .sub, ts => boundTerm E (ts 0)
      | .div2, ts => boundTerm E (ts 0)
      | .len, ts => lenT (boundTerm E (ts 0))
      | .msp, ts => boundTerm E (ts 0)
      | .pad, ts => padT (boundTerm E (ts 0)) (boundTerm E (ts 1))
      | .smash, ts => smashT (boundTerm E (ts 0)) (boundTerm E (ts 1))
    | .ext i, ts =>
        boundBaseTerm (E.defB i)
          (fun v => if h : v < E.ar i then boundTerm E (ts ⟨v, h⟩) else zeroT)

theorem boundTerm_varFinset {pm : Option ℕ} {k : ℕ} (E : ExtDefSpec pm k)
    (t : (extTacLang k E.ar).Term ℕ) : (boundTerm E t).varFinset ⊆ t.varFinset := by
  have hbin : ∀ {f : TacFunc false 2} {ts : Fin 2 → (extTacLang k E.ar).Term ℕ} {z : ℕ},
      (∀ i, (boundTerm E (ts i)).varFinset ⊆ (ts i).varFinset) →
      z ∈ (Term.func f ![boundTerm E (ts 0), boundTerm E (ts 1)]).varFinset →
      z ∈ (Term.func (ExtTacFunc.base f) ts).varFinset := by
    intro f ts z ih hz
    simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and] at hz ⊢
    obtain ⟨i, hi⟩ := hz; fin_cases i
    · exact ⟨0, ih 0 hi⟩
    · exact ⟨1, ih 1 hi⟩
  have hfst : ∀ {m : ℕ} {f : TacFunc false (m + 1)}
      {ts : Fin (m + 1) → (extTacLang k E.ar).Term ℕ} {z : ℕ},
      z ∈ (ts 0).varFinset → z ∈ (Term.func (ExtTacFunc.base f) ts).varFinset := fun hz => by
    simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]; exact ⟨0, hz⟩
  induction t with
  | var x => simp [boundTerm, Term.varFinset]
  | func f ts ih =>
    cases f with
    | base fb =>
      cases fb with
      | cmod h => nomatch h
      | zero => simp [boundTerm, zeroT_eq_func, Term.varFinset]
      | one => simp [boundTerm, oneT_eq_func, Term.varFinset]
      | add => exact fun _ hz => hbin ih hz
      | sub => exact fun _ hz => hfst (ih 0 hz)
      | div2 => exact fun _ hz => hfst (ih 0 hz)
      | len =>
        intro z hz
        simp only [boundTerm, lenT_eq_func, Term.varFinset, Finset.mem_biUnion, Finset.mem_univ,
          true_and] at hz
        obtain ⟨i, hi⟩ := hz; fin_cases i; exact hfst (ih 0 hi)
      | msp => exact fun _ hz => hfst (ih 0 hz)
      | pad => exact fun _ hz => hbin ih hz
      | smash => exact fun _ hz => hbin ih hz
    | ext i =>
      intro z hz
      obtain ⟨v, hv, hzv⟩ := Finset.mem_biUnion.mp (boundBaseTerm_varFinset (E.defB i) _ hz)
      have hlt : v < E.ar i := E.fvB i v hv
      simp only [hlt, ↓reduceDIte] at hzv
      simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨⟨v, hlt⟩, ih ⟨v, hlt⟩ hzv⟩

/-- Helper: in `TAC⁰`, `t ≤ boundTerm E (embedT t)` for every base term `t`. -/
theorem derives_le_boundTerm_embed {pm : Option ℕ} {k : ℕ} (E : ExtDefSpec pm k)
    (t : L_TAC0.Term ℕ) : Derives tac0Spec [] [leF t (boundTerm E (embedT t))] := by
  have hEq : boundTerm E (embedT t) = boundBaseTerm t Term.var := by
    induction t with
    | var x => rfl
    | func f ts ih =>
      change boundTerm E (Term.func (ExtTacFunc.base f) (fun i => embedT (ts i))) = _
      cases f with | cmod h => nomatch h | _ => simp [boundTerm, boundBaseTerm, ih]
  rw [hEq]
  have h := derives_boundBaseTerm_mono (Γ := []) t Term.var Term.var (fun v _ => derives_leRefl _)
  rwa [term_subst_var] at h

/-! ### Folded Bounded Existentials (`foldBdEx`) and Term Graphs (`termGraph`) -/

/-- Fold a finite list of bounded existentials `∃ w_j ≤ b_j, g_j ∧ ... ∧ inner`. -/
@[expose] def foldBdEx : (m : ℕ) → (Fin m → ℕ × L_TAC0.Term ℕ × L_TAC0.Formula ℕ) →
    L_TAC0.Formula ℕ → L_TAC0.Formula ℕ
  | 0, _, inner => inner
  | m + 1, gs, inner =>
      let (w, b, g) := gs (Fin.last m)
      bdEx w b (g ⊓ foldBdEx m (fun j => gs j.castSucc) inner)

private theorem fv_inf_cb (φ ψ : L_TAC0.Formula ℕ) :
    (φ ⊓ ψ).freeVarFinset = φ.freeVarFinset ∪ ψ.freeVarFinset := by
  change (φ.imp ψ.not).not.freeVarFinset = _; simp [BoundedFormula.freeVarFinset]

private theorem fv_eqF_cb (t₁ t₂ : L_TAC0.Term ℕ) {v : ℕ}
    (hv : v ∈ (eqF t₁ t₂).freeVarFinset) : v ∈ t₁.varFinset ∪ t₂.varFinset := by
  change v ∈ (t₁.relabel Sum.inl).varFinsetLeft ∪ (t₂.relabel Sum.inl).varFinsetLeft at hv
  exact (Finset.mem_union.mp hv).elim
    (fun h => Finset.mem_union_left _ (relabel_varFinsetLeft_subset t₁ h))
    (fun h => Finset.mem_union_right _ (relabel_varFinsetLeft_subset t₂ h))

theorem foldBdEx_freeVarFinset {m : ℕ} (gs : Fin m → ℕ × L_TAC0.Term ℕ × L_TAC0.Formula ℕ)
    (inner : L_TAC0.Formula ℕ) {v : ℕ} (hv : v ∈ (foldBdEx m gs inner).freeVarFinset) :
    (v ∈ inner.freeVarFinset ∧ ∀ j : Fin m, v ≠ (gs j).1) ∨
      ∃ j : Fin m, v ≠ (gs j).1 ∧
        (v ∈ (gs j).2.1.varFinset ∨ v ∈ (gs j).2.2.freeVarFinset) := by
  induction m with
  | zero => exact Or.inl ⟨hv, fun j => Fin.elim0 j⟩
  | succ m ih =>
    simp only [foldBdEx, bdEx_eq_exVar] at hv
    have hsub := Finset.mem_erase.mp (freeVarFinset_exVar_subset _ _ hv)
    have hne : v ≠ (gs (Fin.last m)).1 := hsub.1
    have h2 := hsub.2
    rw [fv_inf_cb, fv_inf_cb, Finset.mem_union, Finset.mem_union] at h2
    rcases h2 with hle | (hg | hrest)
    · simp only [leF_eq_rel, Relations.formula, Relations.boundedFormula,
      BoundedFormula.freeVarFinset,
        Finset.mem_biUnion, Finset.mem_univ, true_and] at hle
      obtain ⟨l, hl⟩ := hle; fin_cases l
      · have hl' := relabel_varFinsetLeft_subset _ hl
        exact absurd (by simpa [Term.varFinset] using hl') hne
      · exact Or.inr ⟨Fin.last m, hne, Or.inl (relabel_varFinsetLeft_subset _ hl)⟩
    · exact Or.inr ⟨Fin.last m, hne, Or.inr hg⟩
    · rcases ih _ hrest with ⟨hin, hall⟩ | ⟨j, hne', hj⟩
      · refine Or.inl ⟨hin, fun j => ?_⟩
        refine Fin.lastCases hne (fun j' => hall j') j
      · exact Or.inr ⟨j.castSucc, hne', hj⟩

theorem foldBdEx_isEsb {m : ℕ} (gs : Fin m → ℕ × L_TAC0.Term ℕ × L_TAC0.Formula ℕ)
    (inner : L_TAC0.Formula ℕ)
    (hfr : ∀ j, (gs j).1 ∉ (gs j).2.1.varFinset)
    (hesb : ∀ j, IsEsb tac0Spec (gs j).2.2)
    (huniq : ∀ j, Derives tac0Spec [] [bdExUnique (gs j).1 (gs j).2.1 (gs j).2.2])
    (hinner : IsEsb tac0Spec inner) : IsEsb tac0Spec (foldBdEx m gs inner) := by
  induction m with
  | zero => exact hinner
  | succ m ih =>
    exact IsEsb.exUniqueEx (hfr (Fin.last m)) (hesb (Fin.last m))
      (ih _ (fun j => hfr j.castSucc) (fun j => hesb j.castSucc) (fun j => huniq j.castSucc))
      (huniq (Fin.last m))

/-- Canonical core graph formula for `t` with canonical output variable `t.varFinset.sup id + 1`. -/
@[expose] def termGraphCore {pm : Option ℕ} {k : ℕ} (E : ExtDefSpec pm k) :
    (extTacLang k E.ar).Term ℕ → L_TAC0.Formula ℕ
  | .var v => eqF (varT (v + 1)) (varT v)
  | .func f ts =>
      let out0 := (Term.func f ts).varFinset.sup id + 1
      let baseIdx := out0 + 1
      let gs : Fin _ → ℕ × L_TAC0.Term ℕ × L_TAC0.Formula ℕ := fun j =>
        (baseIdx + j.val, boundTerm E (ts j),
          subst1 ((ts j).varFinset.sup id + 1) (varT (baseIdx + j.val)) (termGraphCore E (ts j)))
      let inner : L_TAC0.Formula ℕ := match f with
        | .base fb => eqF (varT out0) (Term.func fb (fun j => varT (baseIdx + j.val)))
        | .ext i => (E.defF i).subst (fun v =>
            if v < E.ar i then varT (baseIdx + v)
            else if v = E.ar i then varT out0 else varT v)
      foldBdEx _ gs inner

/-- `TAC⁰` graph formula `termGraph E t s` expressing `s = t` for any base term `s`. -/
@[expose] def termGraph {pm : Option ℕ} {k : ℕ} (E : ExtDefSpec pm k)
    (t : (extTacLang k E.ar).Term ℕ) (s : L_TAC0.Term ℕ) : L_TAC0.Formula ℕ :=
  subst1 (t.varFinset.sup id + 1) s (termGraphCore E t)

theorem termGraphCore_freeVarFinset {pm : Option ℕ} {k : ℕ} (E : ExtDefSpec pm k)
    (t : (extTacLang k E.ar).Term ℕ) :
    (termGraphCore E t).freeVarFinset ⊆ insert (t.varFinset.sup id + 1) t.varFinset := by
  induction t with
  | var x =>
    intro v hv
    have h := fv_eqF_cb _ _ hv
    simp only [Term.varFinset, Finset.sup_singleton, id_eq, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_union] at h ⊢
    exact h
  | func f ts ih =>
    intro v hv
    let out0 := (Term.func f ts).varFinset.sup id + 1
    let baseIdx := out0 + 1
    rcases foldBdEx_freeVarFinset _ _ hv with ⟨hin, hne⟩ | ⟨j, hnej, hj⟩
    · cases f with
      | base fb =>
        have h := fv_eqF_cb _ _ hin
        rcases Finset.mem_union.mp h with h1 | h2
        · simp only [Term.varFinset, Finset.mem_singleton] at h1
          exact h1 ▸ Finset.mem_insert_self _ _
        · simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and,
            Finset.mem_singleton] at h2
          obtain ⟨j, rfl⟩ := h2; exact absurd rfl (hne j)
      | ext i =>
        obtain ⟨u, hu, hvu⟩ := Finset.mem_biUnion.mp (freeVarFinset_subst_subset _ _ hin)
        have hui := E.fvF i u hu
        by_cases hlt : u < E.ar i
        · simp only [hlt, ↓reduceIte, Term.varFinset, Finset.mem_singleton] at hvu
          exact absurd hvu (hne ⟨u, hlt⟩)
        · have hueq : u = E.ar i := by omega
          subst hueq
          simp only [lt_irrefl, ↓reduceIte, Term.varFinset, Finset.mem_singleton] at hvu
          subst hvu; exact Finset.mem_insert_self _ _
    · rcases hj with hb | hg
      · have hmem := boundTerm_varFinset E (ts j) hb
        exact Finset.mem_insert_of_mem (by
          simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]
          exact ⟨j, hmem⟩)
      · obtain ⟨u, hu, hvu⟩ := Finset.mem_biUnion.mp (freeVarFinset_subst_subset _ _ hg)
        rcases Finset.mem_insert.mp (ih j hu) with rfl | ht
        · simp only [↓reduceIte, Term.varFinset, Finset.mem_singleton] at hvu
          exact absurd hvu hnej
        · have hne_sup : u ≠ (ts j).varFinset.sup id + 1 := by
            have hle : u ≤ (ts j).varFinset.sup id := Finset.le_sup (f := id) ht; omega
          simp only [hne_sup, ↓reduceIte, Term.varFinset, Finset.mem_singleton] at hvu
          subst hvu
          exact Finset.mem_insert_of_mem (by
            simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]
            exact ⟨j, ht⟩)

theorem termGraph_freeVarFinset {pm : Option ℕ} {k : ℕ} (E : ExtDefSpec pm k)
    (t : (extTacLang k E.ar).Term ℕ) (s : L_TAC0.Term ℕ) :
    (termGraph E t s).freeVarFinset ⊆ s.varFinset ∪ t.varFinset := by
  intro v hv
  obtain ⟨u, hu, hvu⟩ := Finset.mem_biUnion.mp (freeVarFinset_subst_subset _ _ hv)
  rcases Finset.mem_insert.mp (termGraphCore_freeVarFinset E t hu) with rfl | ht
  · simp only [↓reduceIte] at hvu; exact Finset.mem_union_left _ hvu
  · have hne : u ≠ t.varFinset.sup id + 1 := by
      have hle : u ≤ t.varFinset.sup id := Finset.le_sup (f := id) ht; omega
    simp only [hne, ↓reduceIte, Term.varFinset, Finset.mem_singleton] at hvu
    subst hvu; exact Finset.mem_union_right _ ht

theorem termGraph_subst1_out {pm : Option ℕ} {k : ℕ} (E : ExtDefSpec pm k)
    (t : (extTacLang k E.ar).Term ℕ) (out : ℕ) (s : L_TAC0.Term ℕ) (hout : out ∉ t.varFinset) :
    subst1 out s (termGraph E t (varT out)) = termGraph E t s := by
  simp only [termGraph, subst1, formula_subst_subst]
  refine formula_subst_congr fun v hv => ?_
  rcases Finset.mem_insert.mp (termGraphCore_freeVarFinset E t hv) with rfl | ht
  · simp [Term.subst]
  · have hne1 : v ≠ t.varFinset.sup id + 1 := by
      have hle : v ≤ t.varFinset.sup id := Finset.le_sup (f := id) ht; omega
    have hne2 : v ≠ out := fun h => hout (h ▸ ht)
    simp [hne1, hne2, Term.subst]

theorem termGraph_var {pm : Option ℕ} {k : ℕ} (E : ExtDefSpec pm k) (v : ℕ) (s : L_TAC0.Term ℕ) :
    termGraph E (eVarT v) s = eqF s (varT v) := by
  change (eqF (varT (v + 1)) (varT v)).subst _ = _
  rw [subst_eqF]
  simp [Term.subst, Term.varFinset]

/-! ### Semantic Characterization Equations for Extended Syntax and Term Graphs -/

section ExtApi
variable {L : FirstOrder.Language} {m l : ℕ}
@[simp] theorem bfDepth_falsum : bfDepth (.falsum : L.BoundedFormula ℕ m) = 0 := rfl
@[simp] theorem bfDepth_equal (t₁ t₂) : bfDepth (.equal t₁ t₂ : L.BoundedFormula ℕ m) = 0 := rfl
@[simp] theorem bfDepth_rel (R : L.Relations l) (ts) :
    bfDepth (.rel R ts : L.BoundedFormula ℕ m) = 0 := rfl
@[simp] theorem bfDepth_imp (φ ψ : L.BoundedFormula ℕ m) :
    bfDepth (φ.imp ψ) = max (bfDepth φ) (bfDepth ψ) + 1 := rfl
@[simp] theorem bfDepth_all (φ : L.BoundedFormula ℕ (m + 1)) : bfDepth φ.all = bfDepth φ + 1 := rfl
@[simp] theorem openAt_falsum (x : ℕ) : openAt x (.falsum : L.BoundedFormula ℕ (1 + m)) = .falsum :=
  by rw [openAt]
@[simp] theorem openAt_equal (x : ℕ) (t₁ t₂) :
    openAt x (.equal t₁ t₂ : L.BoundedFormula ℕ (1 + m)) =
      .equal (t₁.relabel (openMap x)) (t₂.relabel (openMap x)) := by rw [openAt]
@[simp] theorem openAt_rel (x : ℕ) (R : L.Relations l) (ts) :
    openAt x (.rel R ts : L.BoundedFormula ℕ (1 + m)) =
      .rel R (fun i => (ts i).relabel (openMap x)) := by rw [openAt]
@[simp] theorem openAt_imp (x : ℕ) (φ ψ : L.BoundedFormula ℕ (1 + m)) :
    openAt x (φ.imp ψ) = (openAt x φ).imp (openAt x ψ) := by rw [openAt]
@[simp] theorem openAt_all (x : ℕ) (φ : L.BoundedFormula ℕ (1 + m + 1)) :
    openAt x φ.all = (openAt x φ).all := by rw [openAt]
@[simp] theorem foldBdEx_zero (gs : Fin 0 → ℕ × L_TAC0.Term ℕ × L_TAC0.Formula ℕ) (inner) :
    foldBdEx 0 gs inner = inner := rfl
@[simp] theorem foldBdEx_succ (gs : Fin (m + 1) → ℕ × L_TAC0.Term ℕ × L_TAC0.Formula ℕ) (inner) :
    foldBdEx (m + 1) gs inner = bdEx (gs (Fin.last m)).1 (gs (Fin.last m)).2.1
      ((gs (Fin.last m)).2.2 ⊓ foldBdEx m (fun j => gs j.castSucc) inner) := rfl
theorem termGraph_eq_core {pm : Option ℕ} {k : ℕ} (E : ExtDefSpec pm k)
    (t : (extTacLang k E.ar).Term ℕ) (s : L_TAC0.Term ℕ) :
    termGraph E t s = subst1 (t.varFinset.sup id + 1) s (termGraphCore E t) := rfl
theorem termGraphCore_var {pm : Option ℕ} {k : ℕ} (E : ExtDefSpec pm k) (v : ℕ) :
    termGraphCore E (eVarT v) = eqF (varT (v + 1)) (varT v) := rfl
theorem boundTerm_var {pm : Option ℕ} {k : ℕ} (E : ExtDefSpec pm k) (x : ℕ) :
    boundTerm E (eVarT x) = varT x := rfl
theorem boundTerm_func_base {pm : Option ℕ} {k : ℕ} (E : ExtDefSpec pm k) {n : ℕ}
    (fb : TacFunc false n) (ts : Fin n → (extTacLang k E.ar).Term ℕ) :
    boundTerm E (Term.func (.base fb) ts) = match fb, ts with
      | .zero, _ => zeroT | .one, _ => oneT | .cmod h, _ => nomatch h
      | .add, ts => addT (boundTerm E (ts 0)) (boundTerm E (ts 1))
      | .sub, ts => boundTerm E (ts 0) | .div2, ts => boundTerm E (ts 0)
      | .len, ts => lenT (boundTerm E (ts 0)) | .msp, ts => boundTerm E (ts 0)
      | .pad, ts => padT (boundTerm E (ts 0)) (boundTerm E (ts 1))
      | .smash, ts => smashT (boundTerm E (ts 0)) (boundTerm E (ts 1)) := by
  cases fb with | cmod h => exact nomatch h | _ => rfl
theorem boundBaseTerm_var (x : ℕ) (σ : ℕ → L_TAC0.Term ℕ) : boundBaseTerm (varT x) σ = σ x := rfl
theorem boundBaseTerm_func {n : ℕ} (fb : TacFunc false n) (ts : Fin n → L_TAC0.Term ℕ)
    (σ : ℕ → L_TAC0.Term ℕ) : boundBaseTerm (Term.func fb ts) σ = match fb, ts with
      | .zero, _ => zeroT | .one, _ => oneT | .cmod h, _ => nomatch h
      | .add, ts => addT (boundBaseTerm (ts 0) σ) (boundBaseTerm (ts 1) σ)
      | .sub, ts => boundBaseTerm (ts 0) σ | .div2, ts => boundBaseTerm (ts 0) σ
      | .len, ts => lenT (boundBaseTerm (ts 0) σ) | .msp, ts => boundBaseTerm (ts 0) σ
      | .pad, ts => padT (boundBaseTerm (ts 0) σ) (boundBaseTerm (ts 1) σ)
      | .smash, ts => smashT (boundBaseTerm (ts 0) σ) (boundBaseTerm (ts 1) σ) := by
  cases fb with | cmod h => exact nomatch h | _ => rfl
theorem embedT_eq_onTerm {k : ℕ} {ar : Fin k → ℕ} (t : L_TAC0.Term ℕ) :
    embedT (ar := ar) t = embedExtLang.onTerm t := rfl
theorem extDefAxiom_eq_subst {pm : Option ℕ} {k : ℕ} (E : ExtDefSpec pm k) (i : Fin k) :
    extDefAxiom E i = subst1 (E.ar i) (Term.func (ExtTacFunc.ext i) (fun j => eVarT j.val))
      (embedF (E.defF i)) := rfl
theorem eBdExUnique_eq_inf {k : ℕ} {ar : Fin k → ℕ} (x : ℕ) (t : (extTacLang k ar).Term ℕ)
    (φ : (extTacLang k ar).Formula ℕ) : eBdExUnique x t φ =
      let z := freshVar x t φ
      eBdEx x t φ ⊓ allVar x (allVar z (((eLeF (eVarT x) t ⊓ φ) ⊓
        (eLeF (eVarT z) t ⊓ subst1 x (eVarT z) φ)).imp (eEqF (eVarT x) (eVarT z)))) := rfl
theorem ePindStepA_eq_bdExLt {k : ℕ} {ar : Fin k → ℕ} (n : ℕ) (Bk : (extTacLang k ar).Formula ℕ)
    (z'Var yVar zVar : ℕ) : ePindStepA n Bk z'Var yVar zVar =
      eBdExLt z'Var (embedT (numeral 2))
        (Bk ⊓ ((eEqF (eVarT z'Var) eZeroT ⊓ eEqF (eVarT zVar) (eVarT yVar)) ⊔
          (eEqF (eVarT z'Var) eOneT ⊓
            ((eLtF (eVarT yVar) (embedT (numeral (n - 1))) ⊓
                eEqF (eVarT zVar) (eAddT (eVarT yVar) eOneT)) ⊔
             (eLeF (embedT (numeral (n - 1))) (eVarT yVar) ⊓ eEqF (eVarT zVar) eZeroT))))) := rfl
theorem eBitCompAxiom_eq_bdExLt {k : ℕ} {ar : Fin k → ℕ} (y i : ℕ) (s : (extTacLang k ar).Term ℕ)
    (A : (extTacLang k ar).Formula ℕ) : eBitCompAxiom y i s A =
      eBdExLt y (ePadT eOneT s)
        (eBdAllLt i (eLenT s) ((eEqF (eBitT (eVarT i) (eVarT y)) eOneT).imp A ⊓
          A.imp (eEqF (eBitT (eVarT i) (eVarT y)) eOneT))) := rfl
end ExtApi

end

end Papers.arxiv_2605_23805
