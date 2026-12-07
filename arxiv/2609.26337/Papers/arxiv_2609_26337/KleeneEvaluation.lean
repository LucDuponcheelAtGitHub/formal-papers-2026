module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robbe Van den Eede, "An Infinitary and a
   Cyclic Sequent Calculus for Non-Monotone Inductive Definitions", arXiv:2609.26337 (v1),
   https://arxiv.org/abs/2609.26337. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2609_26337.Defs

/-!
# Positivity, Stratification, and Kleene Three-Valued Evaluation

This module formalizes the syntactic properties of positive and stratified
$\mathrm{FO(ID)}$-definitions from Section 2 (`foid.tex`), including the even-number definition
(`ex:def_even`), together with the order-theoretic and monotonicity properties of Kleene's
three-valued truth assignment from Appendix A (`app-well-founded-semantics.tex`).

## Main declarations

- `Papers.arxiv_2609_26337.FOFormula.negPreds_eq_empty_of_isPositiveBody`: Positive formulas
  have no negative predicate occurrences.
- `Papers.arxiv_2609_26337.FOIDDef.isStratified_of_isPositive`: Every positive definition is
  stratified.
- `Papers.arxiv_2609_26337.evenDef`: The inductive definition of even numbers (`ex:def_even`),
  shown neither positive nor stratified (`evenDef_not_isPositive`, `evenDef_not_isStratified`).
- `Papers.arxiv_2609_26337.ThreeVal.leT_iff`, `Papers.arxiv_2609_26337.ThreeVal.leP_iff`,
  `Papers.arxiv_2609_26337.ThreeVal.leT_trans`,
  `Papers.arxiv_2609_26337.ThreeValStruct.leT_iff`,
  `Papers.arxiv_2609_26337.ThreeValStruct.leP_iff`,
  `Papers.arxiv_2609_26337.ThreeValStruct.setAtoms_interpPred`,
  `Papers.arxiv_2609_26337.evalMergedBody_def`: Order and evaluation unfolding characterizations.
- `Papers.arxiv_2609_26337.FOFormula.eval_mono_leP`,
  `Papers.arxiv_2609_26337.evalMergedBody_mono_leP`: Precision monotonicity of Kleene evaluation
  and merged rule bodies (`app-well-founded-semantics.tex` line 72).
- `Papers.arxiv_2609_26337.FOFormula.isTwoValued_eval_of_allPreds`: Two-valuedness of Kleene
  evaluation when all occurring predicates are two-valued (`app-well-founded-semantics.tex`
  line 73).
- `Papers.arxiv_2609_26337.FOFormula.eval_mono_leT_of_polarity`: Polarity-sensitive truth-order
  monotonicity of Kleene evaluation.
-/

public section

namespace Papers.arxiv_2609_26337

/-! ### Section 2.1: Positivity, Stratification, and the Even Definition -/

/-- A positive $\mathrm{FO}$-formula contains no negative occurrences of predicate symbols. -/
theorem FOFormula.negPreds_eq_empty_of_isPositiveBody {φ : FOFormula}
    (hφ : φ.IsPositiveBody) : φ.negPreds = ∅ := by
  induction φ with
  | top | bot | eq _ _ | atom _ _ => rfl
  | neg _ | imp _ _ => exact False.elim hφ
  | conj ψ χ ihψ ihχ =>
    change ψ.negPreds ∪ χ.negPreds = ∅
    rw [ihψ hφ.1, ihχ hφ.2, Finset.empty_union]
  | disj ψ χ ihψ ihχ =>
    change ψ.negPreds ∪ χ.negPreds = ∅
    rw [ihψ hφ.1, ihχ hφ.2, Finset.empty_union]
  | all _ ψ ih => exact ih hφ
  | ex _ ψ ih => exact ih hφ

/-- Every positive $\mathrm{FO(ID)}$-definition is stratified, witnessed by `fun _ ↦ 0`. -/
theorem FOIDDef.isStratified_of_isPositive {Φ : FOIDDef} (hΦ : Φ.IsPositive) :
    Φ.IsStratified := by
  refine ⟨fun _ ↦ 0, fun r hr Q _ ↦ ⟨fun _ ↦ le_rfl, fun hneg ↦ ?_⟩⟩
  have hpos : r.body.IsPositiveBody := (FOIDDef.isPositive_iff Φ).mp hΦ r hr
  rw [FOFormula.negPreds_eq_empty_of_isPositiveBody hpos] at hneg
  exact False.elim (Finset.notMem_empty Q hneg)

/-- The unary predicate symbol $\mathit{Even}/1$ (`name = 0`, `arity = 1`). -/
@[expose] def evenPred : PredSym := ⟨0, 1⟩

/-- The unary parameter predicate symbol $\mathit{Nat}/1$ (`name = 1`, `arity = 1`). -/
@[expose] def natPred : PredSym := ⟨1, 1⟩

/-- The $0$-ary constant symbol $\mathsf{zero}/0$ (`name = 0`, `arity = 0`). -/
@[expose] def zeroSym : FuncSym := ⟨0, 0⟩

/-- The unary function symbol $\mathsf{succ}/1$ (`name = 1`, `arity = 1`). -/
@[expose] def succSym : FuncSym := ⟨1, 1⟩

/-- The base rule $\mathit{Even}(\mathsf{zero}) \leftarrow \top$ (`ex:def_even`). -/
@[expose] def evenZeroRule : DefRule where
  vars := []
  headPred := evenPred
  headArgs := fun _ ↦ .app zeroSym Fin.elim0
  body := .top

/-- The recursive rule $\forall n : \mathit{Even}(\mathsf{succ}(n)) \leftarrow
\mathit{Nat}(n) \land \lnot \mathit{Even}(n)$ (`ex:def_even`), using object symbol `2` so it is
distinct from `zeroSym` (`0`) and `succSym` (`1`). -/
@[expose] def evenSuccRule : DefRule where
  vars := [2]
  headPred := evenPred
  headArgs := fun _ ↦ .app succSym fun _ ↦ .var 2
  body := .conj (.atom natPred fun _ ↦ .var 2) (.neg (.atom evenPred fun _ ↦ .var 2))

/-- The inductive definition `evenDef` of even numbers (`ex:def_even`). -/
@[expose] def evenDef : FOIDDef :=
  {evenZeroRule, evenSuccRule}

theorem mem_evenDef_iff {r : DefRule} :
    r ∈ evenDef ↔ r = evenZeroRule ∨ r = evenSuccRule := by
  change r ∈ ({evenZeroRule, evenSuccRule} : Finset DefRule) ↔ _
  simp

theorem evenPred_mem_evenDef : evenPred ∈ evenDef.defPreds :=
  FOIDDef.mem_defPreds.mpr ⟨evenZeroRule, mem_evenDef_iff.mpr (Or.inl rfl), rfl⟩

/-- The definition `evenDef` is not positive, since `evenSuccRule` contains a negation. -/
theorem evenDef_not_isPositive : ¬ evenDef.IsPositive := fun hpos ↦
  ((FOIDDef.isPositive_iff evenDef).mp hpos evenSuccRule (mem_evenDef_iff.mpr (Or.inr rfl))).2

/-- The definition `evenDef` admits no stratification, because `evenSuccRule` forces
$\ell(\mathit{Even}) < \ell(\mathit{Even})$ (`foid.tex` line 72). -/
theorem evenDef_not_isStratified : ¬ evenDef.IsStratified := by
  intro hstrat
  rcases (FOIDDef.isStratified_iff evenDef).mp hstrat with ⟨ℓ, hℓ⟩
  have hmem : evenSuccRule ∈ evenDef := mem_evenDef_iff.mpr (Or.inr rfl)
  have hneg : evenPred ∈ evenSuccRule.body.negPreds := by
    change evenPred ∈ (∅ ∪ {evenPred} : Finset PredSym)
    simp
  exact Nat.lt_irrefl (ℓ evenPred) ((hℓ evenSuccRule hmem evenPred evenPred_mem_evenDef).2 hneg)

/-! ### Section 2.2 & Appendix A: Orders $\le_{\mathrm{t}}$, $\le_{\mathrm{p}}$,
and Kleene Monotonicity -/

theorem ThreeVal.leT_iff {v₁ v₂ : ThreeVal} :
    v₁.leT v₂ ↔ v₁.rankT ≤ v₂.rankT := Iff.rfl

theorem ThreeVal.leP_iff {v₁ v₂ : ThreeVal} :
    v₁.leP v₂ ↔ v₁ = .u ∨ v₁ = v₂ := Iff.rfl

theorem ThreeValStruct.leT_iff {D : Type*} {A B : ThreeValStruct D} :
    A.leT B ↔ A.voc = B.voc ∧ A.interpFunc = B.interpFunc ∧
      ∀ (P : PredSym) (args : Fin P.arity → D),
        (A.interpPred P args).leT (B.interpPred P args) := by rfl

theorem ThreeValStruct.leP_iff {D : Type*} {A B : ThreeValStruct D} :
    A.leP B ↔ A.voc = B.voc ∧ A.interpFunc = B.interpFunc ∧
      ∀ (P : PredSym) (args : Fin P.arity → D),
        (A.interpPred P args).leP (B.interpPred P args) := by rfl

theorem ThreeValStruct.setAtoms_interpPred {D : Type*} (A : ThreeValStruct D)
    (U : Set (DomainAtom D)) (v : ThreeVal) (P : PredSym) (args : Fin P.arity → D) :
    (A.setAtoms U v).interpPred P args =
      @ite _ ((⟨P, args⟩ : DomainAtom D) ∈ U) (Classical.propDecidable _) v
        (A.interpPred P args) := rfl

theorem evalMergedBody_def {D : Type*} (Φ : FOIDDef) (A : ThreeValStruct D)
    (atA : DomainAtom D) :
    evalMergedBody Φ A atA = ThreeVal.supT { v | ∃ r ∈ Φ, ∃ hrP : r.headPred = atA.pred,
      ∃ as : List D, as.length = r.vars.length ∧
        (∀ i : Fin atA.pred.arity,
          (r.headArgs (i.cast (congrArg PredSym.arity hrP).symm)).eval
            (A.updateObjs r.vars as).interpFunc = atA.args i) ∧
        v = r.body.eval (A.updateObjs r.vars as) } := rfl

/-- Reflexivity of the truth order $\le_{\mathrm{t}}$ on `ThreeVal`. -/
@[simp]
theorem ThreeVal.leT_refl (v : ThreeVal) : v.leT v :=
  ThreeVal.leT_iff.mpr le_rfl

/-- Antisymmetry of the truth order $\le_{\mathrm{t}}$ on `ThreeVal`. -/
theorem ThreeVal.leT_antisymm {v₁ v₂ : ThreeVal} (h₁ : v₁.leT v₂) (h₂ : v₂.leT v₁) :
    v₁ = v₂ := by
  cases v₁ <;> cases v₂ <;> simp_all [ThreeVal.leT_iff]

/-- Transitivity of the truth order $\le_{\mathrm{t}}$ on `ThreeVal`. -/
theorem ThreeVal.leT_trans {v₁ v₂ v₃ : ThreeVal} (h₁ : v₁.leT v₂) (h₂ : v₂.leT v₃) :
    v₁.leT v₃ :=
  ThreeVal.leT_iff.mpr (le_trans (ThreeVal.leT_iff.mp h₁) (ThreeVal.leT_iff.mp h₂))

/-- Antisymmetry of the precision order $\le_{\mathrm{p}}$ on `ThreeVal`. -/
theorem ThreeVal.leP_antisymm {v₁ v₂ : ThreeVal} (h₁ : v₁.leP v₂) (h₂ : v₂.leP v₁) :
    v₁ = v₂ := by
  cases v₁ <;> cases v₂ <;> simp_all [ThreeVal.leP_iff]

/-- Transitivity of the precision order $\le_{\mathrm{p}}$ on `ThreeVal`. -/
theorem ThreeVal.leP_trans {v₁ v₂ v₃ : ThreeVal} (h₁ : v₁.leP v₂) (h₂ : v₂.leP v₃) :
    v₁.leP v₃ := by
  cases v₁ <;> cases v₂ <;> cases v₃ <;> simp_all [ThreeVal.leP_iff]

/-- Two-valued truth values are maximal in the precision order $\le_{\mathrm{p}}$. -/
theorem ThreeVal.eq_of_leP_of_isTwoValued {v₁ v₂ : ThreeVal}
    (hle : v₁.leP v₂) (htwo : v₁.IsTwoValued) : v₁ = v₂ := by
  rcases ThreeVal.leP_iff.mp hle with rfl | h
  · exact False.elim (htwo rfl)
  · exact h

/-- Antisymmetry of $\le_{\mathrm{t}}$ on three-valued structures. -/
theorem ThreeValStruct.leT_antisymm {D : Type*} {A B : ThreeValStruct D}
    (h₁ : A.leT B) (h₂ : B.leT A) : A = B := by
  rcases ThreeValStruct.leT_iff.mp h₁ with ⟨hv₁, hf₁, hp₁⟩
  rcases ThreeValStruct.leT_iff.mp h₂ with ⟨_, _, hp₂⟩
  ext P args
  · simp [hv₁]
  · rw [hf₁]
  · exact ThreeVal.leT_antisymm (hp₁ P args) (hp₂ P args)

/-- Transitivity of $\le_{\mathrm{t}}$ on three-valued structures. -/
theorem ThreeValStruct.leT_trans {D : Type*} {A B C : ThreeValStruct D}
    (h₁ : A.leT B) (h₂ : B.leT C) : A.leT C := by
  rcases ThreeValStruct.leT_iff.mp h₁ with ⟨hv₁, hf₁, hp₁⟩
  rcases ThreeValStruct.leT_iff.mp h₂ with ⟨hv₂, hf₂, hp₂⟩
  exact ThreeValStruct.leT_iff.mpr
    ⟨hv₁.trans hv₂, hf₁.trans hf₂, fun P args ↦ ThreeVal.leT_trans (hp₁ P args) (hp₂ P args)⟩

/-- Antisymmetry of $\le_{\mathrm{p}}$ on three-valued structures. -/
theorem ThreeValStruct.leP_antisymm {D : Type*} {A B : ThreeValStruct D}
    (h₁ : A.leP B) (h₂ : B.leP A) : A = B := by
  rcases ThreeValStruct.leP_iff.mp h₁ with ⟨hv₁, hf₁, hp₁⟩
  rcases ThreeValStruct.leP_iff.mp h₂ with ⟨_, _, hp₂⟩
  ext P args
  · simp [hv₁]
  · rw [hf₁]
  · exact ThreeVal.leP_antisymm (hp₁ P args) (hp₂ P args)

/-- Transitivity of $\le_{\mathrm{p}}$ on three-valued structures. -/
theorem ThreeValStruct.leP_trans {D : Type*} {A B C : ThreeValStruct D}
    (h₁ : A.leP B) (h₂ : B.leP C) : A.leP C := by
  rcases ThreeValStruct.leP_iff.mp h₁ with ⟨hv₁, hf₁, hp₁⟩
  rcases ThreeValStruct.leP_iff.mp h₂ with ⟨hv₂, hf₂, hp₂⟩
  exact ThreeValStruct.leP_iff.mpr
    ⟨hv₁.trans hv₂, hf₁.trans hf₂, fun P args ↦ ThreeVal.leP_trans (hp₁ P args) (hp₂ P args)⟩

/-- Precision monotonicity of Kleene negation. -/
theorem ThreeVal.neg_mono_leP {v₁ v₂ : ThreeVal} (h : v₁.leP v₂) : v₁.neg.leP v₂.neg := by
  cases v₁ <;> cases v₂ <;> simp_all [ThreeVal.leP_iff]

/-- Precision monotonicity of Kleene conjunction (`minT`). -/
theorem ThreeVal.minT_mono_leP {v₁ v₂ w₁ w₂ : ThreeVal}
    (hv : v₁.leP v₂) (hw : w₁.leP w₂) : (v₁.minT w₁).leP (v₂.minT w₂) := by
  cases v₁ <;> cases v₂ <;> cases w₁ <;> cases w₂ <;>
    simp_all [ThreeVal.leP_iff, ThreeVal.minT]

/-- Precision monotonicity of Kleene disjunction (`maxT`). -/
theorem ThreeVal.maxT_mono_leP {v₁ v₂ w₁ w₂ : ThreeVal}
    (hv : v₁.leP v₂) (hw : w₁.leP w₂) : (v₁.maxT w₁).leP (v₂.maxT w₂) := by
  cases v₁ <;> cases v₂ <;> cases w₁ <;> cases w₂ <;>
    simp_all [ThreeVal.leP_iff, ThreeVal.maxT]

theorem ThreeVal.infT_eq_f_iff (S : Set ThreeVal) :
    ThreeVal.infT S = .f ↔ ThreeVal.f ∈ S := by
  classical
  change (if ThreeVal.f ∈ S then ThreeVal.f
    else if ThreeVal.u ∈ S then ThreeVal.u else ThreeVal.t) = .f ↔ ThreeVal.f ∈ S
  split_ifs <;> simp_all

theorem ThreeVal.infT_eq_t_iff (S : Set ThreeVal) :
    ThreeVal.infT S = .t ↔ ThreeVal.f ∉ S ∧ ThreeVal.u ∉ S := by
  classical
  change (if ThreeVal.f ∈ S then ThreeVal.f
    else if ThreeVal.u ∈ S then ThreeVal.u else ThreeVal.t) = .t ↔
    ThreeVal.f ∉ S ∧ ThreeVal.u ∉ S
  split_ifs <;> simp_all

theorem ThreeVal.supT_eq_t_iff (S : Set ThreeVal) :
    ThreeVal.supT S = .t ↔ ThreeVal.t ∈ S := by
  classical
  change (if ThreeVal.t ∈ S then ThreeVal.t
    else if ThreeVal.u ∈ S then ThreeVal.u else ThreeVal.f) = .t ↔ ThreeVal.t ∈ S
  split_ifs <;> simp_all

theorem ThreeVal.supT_eq_f_iff (S : Set ThreeVal) :
    ThreeVal.supT S = .f ↔ ThreeVal.t ∉ S ∧ ThreeVal.u ∉ S := by
  classical
  change (if ThreeVal.t ∈ S then ThreeVal.t
    else if ThreeVal.u ∈ S then ThreeVal.u else ThreeVal.f) = .f ↔
    ThreeVal.t ∉ S ∧ ThreeVal.u ∉ S
  split_ifs <;> simp_all

/-- Precision monotonicity of Kleene universal quantification (`infT`). -/
theorem ThreeVal.infT_mono_leP {S₁ S₂ : Set ThreeVal}
    (h₁ : ∀ v₁ ∈ S₁, ∃ v₂ ∈ S₂, v₁.leP v₂)
    (h₂ : ∀ v₂ ∈ S₂, ∃ v₁ ∈ S₁, v₁.leP v₂) :
    (ThreeVal.infT S₁).leP (ThreeVal.infT S₂) := by
  cases hinf : ThreeVal.infT S₁
  · have hf₁ : .f ∈ S₁ := (ThreeVal.infT_eq_f_iff S₁).mp hinf
    rcases h₁ .f hf₁ with ⟨v₂, hv₂, hle⟩
    have hv₂eq : v₂ = .f := (ThreeVal.eq_of_leP_of_isTwoValued hle ThreeVal.isTwoValued_f).symm
    subst hv₂eq
    rw [(ThreeVal.infT_eq_f_iff S₂).mpr hv₂]
    exact ThreeVal.leP_refl .f
  · exact ThreeVal.u_leP _
  · rcases (ThreeVal.infT_eq_t_iff S₁).mp hinf with ⟨hf₁, hu₁⟩
    have hS₂ : .f ∉ S₂ ∧ .u ∉ S₂ := by
      refine ⟨fun hf₂ ↦ ?_, fun hu₂ ↦ ?_⟩
      · rcases h₂ .f hf₂ with ⟨v₁, hv₁, hle⟩
        cases v₁
        · exact hf₁ hv₁
        · exact hu₁ hv₁
        · cases ThreeVal.eq_of_leP_of_isTwoValued hle ThreeVal.isTwoValued_t
      · rcases h₂ .u hu₂ with ⟨v₁, hv₁, hle⟩
        cases v₁
        · exact hf₁ hv₁
        · exact hu₁ hv₁
        · cases ThreeVal.eq_of_leP_of_isTwoValued hle ThreeVal.isTwoValued_t
    rw [(ThreeVal.infT_eq_t_iff S₂).mpr hS₂]
    exact ThreeVal.leP_refl .t

/-- Precision monotonicity of Kleene existential quantification (`supT`). -/
theorem ThreeVal.supT_mono_leP {S₁ S₂ : Set ThreeVal}
    (h₁ : ∀ v₁ ∈ S₁, ∃ v₂ ∈ S₂, v₁.leP v₂)
    (h₂ : ∀ v₂ ∈ S₂, ∃ v₁ ∈ S₁, v₁.leP v₂) :
    (ThreeVal.supT S₁).leP (ThreeVal.supT S₂) := by
  cases hsup : ThreeVal.supT S₁
  · rcases (ThreeVal.supT_eq_f_iff S₁).mp hsup with ⟨ht₁, hu₁⟩
    have hS₂ : .t ∉ S₂ ∧ .u ∉ S₂ := by
      refine ⟨fun ht₂ ↦ ?_, fun hu₂ ↦ ?_⟩
      · rcases h₂ .t ht₂ with ⟨v₁, hv₁, hle⟩
        cases v₁
        · cases ThreeVal.eq_of_leP_of_isTwoValued hle ThreeVal.isTwoValued_f
        · exact hu₁ hv₁
        · exact ht₁ hv₁
      · rcases h₂ .u hu₂ with ⟨v₁, hv₁, hle⟩
        cases v₁
        · cases ThreeVal.eq_of_leP_of_isTwoValued hle ThreeVal.isTwoValued_f
        · exact hu₁ hv₁
        · exact ht₁ hv₁
    rw [(ThreeVal.supT_eq_f_iff S₂).mpr hS₂]
    exact ThreeVal.leP_refl .f
  · exact ThreeVal.u_leP _
  · have ht₁ : .t ∈ S₁ := (ThreeVal.supT_eq_t_iff S₁).mp hsup
    rcases h₁ .t ht₁ with ⟨v₂, hv₂, hle⟩
    have hv₂eq : v₂ = .t := (ThreeVal.eq_of_leP_of_isTwoValued hle ThreeVal.isTwoValued_t).symm
    subst hv₂eq
    rw [(ThreeVal.supT_eq_t_iff S₂).mpr hv₂]
    exact ThreeVal.leP_refl .t

theorem ThreeValStruct.updateObj_leP {D : Type*} {A B : ThreeValStruct D}
    (h : A.leP B) (x : ObjSym) (a : D) :
    (A.updateObj x a).leP (B.updateObj x a) := by
  rcases ThreeValStruct.leP_iff.mp h with ⟨hv, hf, hp⟩
  refine ThreeValStruct.leP_iff.mpr ⟨?_, ?_, hp⟩
  · change insert (.func (FuncSym.ofObj x)) A.voc = insert (.func (FuncSym.ofObj x)) B.voc
    rw [hv]
  · change (fun f args ↦ if f = FuncSym.ofObj x then a else A.interpFunc f args) =
      (fun f args ↦ if f = FuncSym.ofObj x then a else B.interpFunc f args)
    rw [hf]

theorem ThreeValStruct.updateObjs_leP {D : Type*} {A B : ThreeValStruct D}
    (h : A.leP B) (xs : List ObjSym) (as : List D) :
    (A.updateObjs xs as).leP (B.updateObjs xs as) := by
  induction xs generalizing as with
  | nil => exact h
  | cons x xs ih =>
    cases as with
    | nil => exact h
    | cons a as => exact ThreeValStruct.updateObj_leP (ih as) x a

/-- Kleene truth evaluation of $\mathrm{FO}$-formulae is monotone with respect to the precision
order $\le_{\mathrm{p}}$ (`app-well-founded-semantics.tex` line 72). -/
theorem FOFormula.eval_mono_leP {D : Type*} {A B : ThreeValStruct D}
    (h : A.leP B) (φ : FOFormula) : (φ.eval A).leP (φ.eval B) := by
  induction φ generalizing A B with
  | top | bot => exact ThreeVal.leP_refl _
  | eq t s =>
    have hf : A.interpFunc = B.interpFunc := (ThreeValStruct.leP_iff.mp h).2.1
    change (@ite _ (t.eval A.interpFunc = s.eval A.interpFunc) (Classical.propDecidable _)
        ThreeVal.t ThreeVal.f).leP
      (@ite _ (t.eval B.interpFunc = s.eval B.interpFunc) (Classical.propDecidable _)
        ThreeVal.t ThreeVal.f)
    rw [hf]
    exact ThreeVal.leP_refl _
  | atom P args =>
    have hf : A.interpFunc = B.interpFunc := (ThreeValStruct.leP_iff.mp h).2.1
    have hp := (ThreeValStruct.leP_iff.mp h).2.2
    change (A.interpPred P fun i ↦ (args i).eval A.interpFunc).leP
      (B.interpPred P fun i ↦ (args i).eval B.interpFunc)
    rw [hf]
    exact hp P _
  | neg ψ ih => exact ThreeVal.neg_mono_leP (ih h)
  | conj ψ χ ihψ ihχ => exact ThreeVal.minT_mono_leP (ihψ h) (ihχ h)
  | disj ψ χ ihψ ihχ => exact ThreeVal.maxT_mono_leP (ihψ h) (ihχ h)
  | imp ψ χ ihψ ihχ =>
    exact ThreeVal.maxT_mono_leP (ThreeVal.neg_mono_leP (ihψ h)) (ihχ h)
  | all x ψ ih =>
    change (ThreeVal.infT { v | ∃ a : D, v = ψ.eval (A.updateObj x a) }).leP
      (ThreeVal.infT { v | ∃ a : D, v = ψ.eval (B.updateObj x a) })
    refine ThreeVal.infT_mono_leP ?_ ?_
    · rintro v₁ ⟨a, rfl⟩
      exact ⟨ψ.eval (B.updateObj x a), ⟨a, rfl⟩, ih (ThreeValStruct.updateObj_leP h x a)⟩
    · rintro v₂ ⟨a, rfl⟩
      exact ⟨ψ.eval (A.updateObj x a), ⟨a, rfl⟩, ih (ThreeValStruct.updateObj_leP h x a)⟩
  | ex x ψ ih =>
    change (ThreeVal.supT { v | ∃ a : D, v = ψ.eval (A.updateObj x a) }).leP
      (ThreeVal.supT { v | ∃ a : D, v = ψ.eval (B.updateObj x a) })
    refine ThreeVal.supT_mono_leP ?_ ?_
    · rintro v₁ ⟨a, rfl⟩
      exact ⟨ψ.eval (B.updateObj x a), ⟨a, rfl⟩, ih (ThreeValStruct.updateObj_leP h x a)⟩
    · rintro v₂ ⟨a, rfl⟩
      exact ⟨ψ.eval (A.updateObj x a), ⟨a, rfl⟩, ih (ThreeValStruct.updateObj_leP h x a)⟩

/-- If `A.leP B` and `φ.eval A = .t`, then `φ.eval B = .t`. -/
theorem FOFormula.eval_eq_t_of_leP {D : Type*} {A B : ThreeValStruct D}
    (h : A.leP B) {φ : FOFormula} (ht : φ.eval A = .t) : φ.eval B = .t := by
  have hle := FOFormula.eval_mono_leP h φ
  rw [ht] at hle
  exact (ThreeVal.eq_of_leP_of_isTwoValued hle ThreeVal.isTwoValued_t).symm

/-- If `A.leP B` and `φ.eval A = .f`, then `φ.eval B = .f`. -/
theorem FOFormula.eval_eq_f_of_leP {D : Type*} {A B : ThreeValStruct D}
    (h : A.leP B) {φ : FOFormula} (hf : φ.eval A = .f) : φ.eval B = .f := by
  have hle := FOFormula.eval_mono_leP h φ
  rw [hf] at hle
  exact (ThreeVal.eq_of_leP_of_isTwoValued hle ThreeVal.isTwoValued_f).symm

/-- Evaluation of $\varphi_{P(\bar{a})}^{\mathfrak{A}}$ is monotone with respect to
$\le_{\mathrm{p}}$. -/
theorem evalMergedBody_mono_leP {D : Type*} (Φ : FOIDDef) {A B : ThreeValStruct D}
    (h : A.leP B) (atA : DomainAtom D) :
    (evalMergedBody Φ A atA).leP (evalMergedBody Φ B atA) := by
  rw [evalMergedBody_def, evalMergedBody_def]
  refine ThreeVal.supT_mono_leP ?_ ?_
  · rintro v₁ ⟨r, hrΦ, hrP, as, hlen, hargs, rfl⟩
    have hfun : (A.updateObjs r.vars as).interpFunc = (B.updateObjs r.vars as).interpFunc :=
      (ThreeValStruct.leP_iff.mp (ThreeValStruct.updateObjs_leP h r.vars as)).2.1
    refine ⟨r.body.eval (B.updateObjs r.vars as),
      ⟨r, hrΦ, hrP, as, hlen, fun i ↦ by rw [← hfun]; exact hargs i, rfl⟩,
      FOFormula.eval_mono_leP (ThreeValStruct.updateObjs_leP h r.vars as) r.body⟩
  · rintro v₂ ⟨r, hrΦ, hrP, as, hlen, hargs, rfl⟩
    have hfun : (A.updateObjs r.vars as).interpFunc = (B.updateObjs r.vars as).interpFunc :=
      (ThreeValStruct.leP_iff.mp (ThreeValStruct.updateObjs_leP h r.vars as)).2.1
    refine ⟨r.body.eval (A.updateObjs r.vars as),
      ⟨r, hrΦ, hrP, as, hlen, fun i ↦ by rw [hfun]; exact hargs i, rfl⟩,
      FOFormula.eval_mono_leP (ThreeValStruct.updateObjs_leP h r.vars as) r.body⟩

private theorem ThreeVal.isTwoValued_neg {v : ThreeVal} (hv : v.IsTwoValued) :
    v.neg.IsTwoValued := by
  cases v
  · exact ThreeVal.isTwoValued_t
  · exact False.elim (hv rfl)
  · exact ThreeVal.isTwoValued_f

private theorem ThreeVal.isTwoValued_minT {v w : ThreeVal}
    (hv : v.IsTwoValued) (hw : w.IsTwoValued) : (v.minT w).IsTwoValued := by
  cases v <;> cases w <;> simp_all [ThreeVal.IsTwoValued, ThreeVal.minT]

private theorem ThreeVal.isTwoValued_maxT {v w : ThreeVal}
    (hv : v.IsTwoValued) (hw : w.IsTwoValued) : (v.maxT w).IsTwoValued := by
  cases v <;> cases w <;> simp_all [ThreeVal.IsTwoValued, ThreeVal.maxT]

private theorem ThreeVal.neg_anti_leT {v₁ v₂ : ThreeVal} (h : v₂.leT v₁) :
    v₁.neg.leT v₂.neg := by
  cases v₁ <;> cases v₂ <;> simp_all [ThreeVal.leT_iff]

private theorem ThreeVal.minT_mono_leT {v₁ v₂ w₁ w₂ : ThreeVal}
    (hv : v₁.leT v₂) (hw : w₁.leT w₂) : (v₁.minT w₁).leT (v₂.minT w₂) := by
  cases v₁ <;> cases v₂ <;> cases w₁ <;> cases w₂ <;>
    simp_all [ThreeVal.leT_iff, ThreeVal.minT]

private theorem ThreeVal.maxT_mono_leT {v₁ v₂ w₁ w₂ : ThreeVal}
    (hv : v₁.leT v₂) (hw : w₁.leT w₂) : (v₁.maxT w₁).leT (v₂.maxT w₂) := by
  cases v₁ <;> cases v₂ <;> cases w₁ <;> cases w₂ <;>
    simp_all [ThreeVal.leT_iff, ThreeVal.maxT]

/-- If every predicate occurring in `φ` is two-valued in `A`, then `φ.eval A` is two-valued. -/
theorem FOFormula.isTwoValued_eval_of_allPreds {D : Type*} (A : ThreeValStruct D) (φ : FOFormula)
    (htwo : ∀ P ∈ φ.allPreds, ∀ args : Fin P.arity → D, (A.interpPred P args).IsTwoValued) :
    (φ.eval A).IsTwoValued := by
  induction φ generalizing A with
  | top => exact ThreeVal.isTwoValued_t
  | bot => exact ThreeVal.isTwoValued_f
  | eq t s =>
    change (@ite _ (t.eval A.interpFunc = s.eval A.interpFunc) (Classical.propDecidable _)
      ThreeVal.t ThreeVal.f).IsTwoValued
    split_ifs
    · exact ThreeVal.isTwoValued_t
    · exact ThreeVal.isTwoValued_f
  | atom P args =>
    exact htwo P (by simp [FOFormula.allPreds]) _
  | neg ψ ih =>
    exact ThreeVal.isTwoValued_neg (ih A fun P hP ↦ htwo P (by
      simp only [FOFormula.mem_allPreds, FOFormula.posPreds_neg, FOFormula.negPreds_neg] at hP ⊢
      exact hP.symm))
  | conj ψ χ ihψ ihχ =>
    exact ThreeVal.isTwoValued_minT
      (ihψ A fun P hP ↦ htwo P (by
        simp only [FOFormula.allPreds, FOFormula.posPreds, FOFormula.negPreds,
          FOFormula.predsByPolarity, Finset.mem_union] at hP ⊢; tauto))
      (ihχ A fun P hP ↦ htwo P (by
        simp only [FOFormula.allPreds, FOFormula.posPreds, FOFormula.negPreds,
          FOFormula.predsByPolarity, Finset.mem_union] at hP ⊢; tauto))
  | disj ψ χ ihψ ihχ =>
    exact ThreeVal.isTwoValued_maxT
      (ihψ A fun P hP ↦ htwo P (by
        simp only [FOFormula.allPreds, FOFormula.posPreds, FOFormula.negPreds,
          FOFormula.predsByPolarity, Finset.mem_union] at hP ⊢; tauto))
      (ihχ A fun P hP ↦ htwo P (by
        simp only [FOFormula.allPreds, FOFormula.posPreds, FOFormula.negPreds,
          FOFormula.predsByPolarity, Finset.mem_union] at hP ⊢; tauto))
  | imp ψ χ ihψ ihχ =>
    exact ThreeVal.isTwoValued_maxT
      (ThreeVal.isTwoValued_neg (ihψ A fun P hP ↦ htwo P (by
        simp only [FOFormula.allPreds, FOFormula.posPreds, FOFormula.negPreds,
          FOFormula.predsByPolarity, Finset.mem_union] at hP ⊢; tauto)))
      (ihχ A fun P hP ↦ htwo P (by
        simp only [FOFormula.allPreds, FOFormula.posPreds, FOFormula.negPreds,
          FOFormula.predsByPolarity, Finset.mem_union] at hP ⊢; tauto))
  | all x ψ ih =>
    intro hu
    let S : Set ThreeVal := { v | ∃ a : D, v = ψ.eval (A.updateObj x a) }
    have hnotu : ThreeVal.u ∉ S := fun ⟨a, ha⟩ ↦ ih (A.updateObj x a) htwo ha.symm
    classical
    change (if ThreeVal.f ∈ S then ThreeVal.f
      else if ThreeVal.u ∈ S then ThreeVal.u else ThreeVal.t) = .u at hu
    by_cases hf : ThreeVal.f ∈ S
    · rw [ite_eq_left hf] at hu; cases hu
    · rw [ite_eq_right hf, ite_eq_right hnotu] at hu; cases hu
  | ex x ψ ih =>
    intro hu
    let S : Set ThreeVal := { v | ∃ a : D, v = ψ.eval (A.updateObj x a) }
    have hnotu : ThreeVal.u ∉ S := fun ⟨a, ha⟩ ↦ ih (A.updateObj x a) htwo ha.symm
    classical
    change (if ThreeVal.t ∈ S then ThreeVal.t
      else if ThreeVal.u ∈ S then ThreeVal.u else ThreeVal.f) = .u at hu
    by_cases ht : ThreeVal.t ∈ S
    · rw [ite_eq_left ht] at hu; cases hu
    · rw [ite_eq_right ht, ite_eq_right hnotu] at hu; cases hu

/-- `.f` is the bottom element in $\le_{\mathrm{t}}$. -/
@[simp]
theorem ThreeVal.f_leT (v : ThreeVal) : ThreeVal.f.leT v :=
  Nat.zero_le v.rankT

/-- `.t` is the top element in $\le_{\mathrm{t}}$. -/
@[simp]
theorem ThreeVal.leT_t (v : ThreeVal) : v.leT ThreeVal.t := by
  cases v <;> simp [ThreeVal.leT_iff]

/-- Polarity-aware truth-order monotonicity of Kleene evaluation: increasing positive predicates
and decreasing negative predicates in $\le_{\mathrm{t}}$ increases `φ.eval` in
$\le_{\mathrm{t}}$. -/
theorem FOFormula.eval_mono_leT_of_polarity {D : Type*} (φ : FOFormula) {A B : ThreeValStruct D}
    (hfunc : A.interpFunc = B.interpFunc)
    (hpos : ∀ P ∈ φ.posPreds, ∀ args : Fin P.arity → D,
      (A.interpPred P args).leT (B.interpPred P args))
    (hneg : ∀ P ∈ φ.negPreds, ∀ args : Fin P.arity → D,
      (B.interpPred P args).leT (A.interpPred P args)) :
    (φ.eval A).leT (φ.eval B) := by
  induction φ generalizing A B with
  | top | bot => exact le_rfl
  | eq t s =>
    change (@ite _ (t.eval A.interpFunc = s.eval A.interpFunc) (Classical.propDecidable _)
        ThreeVal.t ThreeVal.f).leT
      (@ite _ (t.eval B.interpFunc = s.eval B.interpFunc) (Classical.propDecidable _)
        ThreeVal.t ThreeVal.f)
    rw [hfunc]
    exact ThreeVal.leT_refl _
  | atom P args =>
    change (A.interpPred P fun i ↦ (args i).eval A.interpFunc).leT
      (B.interpPred P fun i ↦ (args i).eval B.interpFunc)
    rw [hfunc]
    exact hpos P (by simp [FOFormula.posPreds, FOFormula.predsByPolarity]) _
  | neg ψ ih =>
    exact ThreeVal.neg_anti_leT (ih hfunc.symm hneg hpos)
  | conj ψ χ ihψ ihχ =>
    exact ThreeVal.minT_mono_leT
      (ihψ hfunc (fun P hP ↦ hpos P (Finset.mem_union_left _ hP))
        (fun P hP ↦ hneg P (Finset.mem_union_left _ hP)))
      (ihχ hfunc (fun P hP ↦ hpos P (Finset.mem_union_right _ hP))
        (fun P hP ↦ hneg P (Finset.mem_union_right _ hP)))
  | disj ψ χ ihψ ihχ =>
    exact ThreeVal.maxT_mono_leT
      (ihψ hfunc (fun P hP ↦ hpos P (Finset.mem_union_left _ hP))
        (fun P hP ↦ hneg P (Finset.mem_union_left _ hP)))
      (ihχ hfunc (fun P hP ↦ hpos P (Finset.mem_union_right _ hP))
        (fun P hP ↦ hneg P (Finset.mem_union_right _ hP)))
  | imp ψ χ ihψ ihχ =>
    exact ThreeVal.maxT_mono_leT
      (ThreeVal.neg_anti_leT (ihψ hfunc.symm
        (fun P hP ↦ hneg P (Finset.mem_union_left _ hP))
        (fun P hP ↦ hpos P (Finset.mem_union_left _ hP))))
      (ihχ hfunc
        (fun P hP ↦ hpos P (Finset.mem_union_right _ hP))
        (fun P hP ↦ hneg P (Finset.mem_union_right _ hP)))
  | all x ψ ih =>
    have hstep : ∀ a : D, (ψ.eval (A.updateObj x a)).leT (ψ.eval (B.updateObj x a)) := fun a ↦ by
      refine ih ?_ hpos hneg
      change (fun f args ↦ if f = FuncSym.ofObj x then a else A.interpFunc f args) =
        (fun f args ↦ if f = FuncSym.ofObj x then a else B.interpFunc f args)
      rw [hfunc]
    cases hB : FOFormula.eval B (.all x ψ)
    · rcases (ThreeVal.infT_eq_f_iff _).mp hB with ⟨a, ha⟩
      have hle := hstep a; rw [← ha] at hle
      have hA_a : ψ.eval (A.updateObj x a) = .f :=
        ThreeVal.leT_antisymm hle (ThreeVal.f_leT _)
      have hA : FOFormula.eval A (.all x ψ) = .f :=
        (ThreeVal.infT_eq_f_iff _).mpr ⟨a, hA_a.symm⟩
      rw [hA]; exact ThreeVal.leT_refl _
    · by_cases hfA : ThreeVal.f ∈ { v | ∃ a : D, v = ψ.eval (A.updateObj x a) }
      · have hA : FOFormula.eval A (.all x ψ) = .f := (ThreeVal.infT_eq_f_iff _).mpr hfA
        rw [hA]; exact ThreeVal.f_leT _
      · have hnot : ¬ (ThreeVal.f ∉ { v | ∃ a : D, v = ψ.eval (B.updateObj x a) } ∧
            ThreeVal.u ∉ { v | ∃ a : D, v = ψ.eval (B.updateObj x a) }) := fun h ↦ by
          have ht := (ThreeVal.infT_eq_t_iff _).mpr h
          change FOFormula.eval B (.all x ψ) = .t at ht
          rw [hB] at ht; cases ht
        have hex : ∃ a : D, (ψ.eval (A.updateObj x a)).leT .u := by
          by_cases hfB : ThreeVal.f ∈ { v | ∃ a : D, v = ψ.eval (B.updateObj x a) }
          · rcases hfB with ⟨a, ha⟩
            exact ⟨a, ThreeVal.leT_trans (hstep a) (by rw [← ha]; exact ThreeVal.f_leT _)⟩
          · have huB : ThreeVal.u ∈ { v | ∃ a : D, v = ψ.eval (B.updateObj x a) } := by
              by_contra hnu; exact hnot ⟨hfB, hnu⟩
            rcases huB with ⟨a, ha⟩
            exact ⟨a, by simpa [← ha] using hstep a⟩
        rcases hex with ⟨a, ha⟩
        cases hv : ψ.eval (A.updateObj x a)
        · exact False.elim (hfA ⟨a, hv.symm⟩)
        · have huA : ThreeVal.u ∈ { v | ∃ a : D, v = ψ.eval (A.updateObj x a) } := ⟨a, hv.symm⟩
          have hA : FOFormula.eval A (.all x ψ) = .u := by
            classical
            change (if ThreeVal.f ∈ { v | ∃ a : D, v = ψ.eval (A.updateObj x a) } then ThreeVal.f
              else if ThreeVal.u ∈ { v | ∃ a : D, v = ψ.eval (A.updateObj x a) } then ThreeVal.u
              else ThreeVal.t) = .u
            rw [ite_eq_right hfA, ite_eq_left huA]
          rw [hA]; exact ThreeVal.leT_refl _
        · rw [hv, ThreeVal.leT_iff] at ha; simp at ha
    · exact ThreeVal.leT_t _
  | ex x ψ ih =>
    have hstep : ∀ a : D, (ψ.eval (A.updateObj x a)).leT (ψ.eval (B.updateObj x a)) := fun a ↦ by
      refine ih ?_ hpos hneg
      change (fun f args ↦ if f = FuncSym.ofObj x then a else A.interpFunc f args) =
        (fun f args ↦ if f = FuncSym.ofObj x then a else B.interpFunc f args)
      rw [hfunc]
    cases hA : FOFormula.eval A (.ex x ψ)
    · exact ThreeVal.f_leT _
    · have hnot : ¬ (ThreeVal.t ∉ { v | ∃ a : D, v = ψ.eval (A.updateObj x a) } ∧
          ThreeVal.u ∉ { v | ∃ a : D, v = ψ.eval (A.updateObj x a) }) := fun h ↦ by
        have hf := (ThreeVal.supT_eq_f_iff _).mpr h
        change FOFormula.eval A (.ex x ψ) = .f at hf
        rw [hA] at hf; cases hf
      have hex : ∃ a : D, ThreeVal.u.leT (ψ.eval (B.updateObj x a)) := by
        by_cases htA : ThreeVal.t ∈ { v | ∃ a : D, v = ψ.eval (A.updateObj x a) }
        · rcases htA with ⟨a, ha⟩
          exact ⟨a, ThreeVal.leT_trans (by rw [← ha]; simp [ThreeVal.leT_iff]) (hstep a)⟩
        · have huA : ThreeVal.u ∈ { v | ∃ a : D, v = ψ.eval (A.updateObj x a) } := by
            by_contra hnu; exact hnot ⟨htA, hnu⟩
          rcases huA with ⟨a, ha⟩
          exact ⟨a, by simpa [← ha] using hstep a⟩
      rcases hex with ⟨a, ha⟩
      cases hv : ψ.eval (B.updateObj x a)
      · rw [hv, ThreeVal.leT_iff] at ha; simp at ha
      · by_cases htB : ThreeVal.t ∈ { v | ∃ a : D, v = ψ.eval (B.updateObj x a) }
        · have hB : FOFormula.eval B (.ex x ψ) = .t := (ThreeVal.supT_eq_t_iff _).mpr htB
          rw [hB]; exact ThreeVal.leT_t _
        · have huB : ThreeVal.u ∈ { v | ∃ a : D, v = ψ.eval (B.updateObj x a) } := ⟨a, hv.symm⟩
          have hB : FOFormula.eval B (.ex x ψ) = .u := by
            classical
            change (if ThreeVal.t ∈ { v | ∃ a : D, v = ψ.eval (B.updateObj x a) } then ThreeVal.t
              else if ThreeVal.u ∈ { v | ∃ a : D, v = ψ.eval (B.updateObj x a) } then ThreeVal.u
              else ThreeVal.f) = .u
            rw [ite_eq_right htB, ite_eq_left huB]
          rw [hB]; exact ThreeVal.leT_refl _
      · have hB : FOFormula.eval B (.ex x ψ) = .t :=
          (ThreeVal.supT_eq_t_iff _).mpr ⟨a, hv.symm⟩
        rw [hB]; exact ThreeVal.leT_t _
    · rcases (ThreeVal.supT_eq_t_iff _).mp hA with ⟨a, ha⟩
      have hle := hstep a; rw [← ha] at hle
      have hB_a : ψ.eval (B.updateObj x a) = .t :=
        ThreeVal.leT_antisymm (ThreeVal.leT_t _) hle
      have hB : FOFormula.eval B (.ex x ψ) = .t :=
        (ThreeVal.supT_eq_t_iff _).mpr ⟨a, hB_a.symm⟩
      rw [hB]; exact ThreeVal.leT_refl _

end Papers.arxiv_2609_26337
