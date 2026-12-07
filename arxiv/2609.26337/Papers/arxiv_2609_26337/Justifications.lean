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

public import «Papers».arxiv_2609_26337.ProofTheory.Defs
public import «Papers».arxiv_2609_26337.WellFoundedSemantics
import Mathlib.Tactic.FinCases

/-!
# Justification Theory and Characterization of the Well-Founded Semantics

This module develops the justification theory of Appendix C (`app-justifications.tex`), proving
evaluation and substitution properties for domain-extended terms and formulas over $\Sigma^{C_D}$,
showing that every infinite branch in a locally complete justification visits atomic facts
infinitely often, constructing the concrete justification graphs for even numbers and graph
reachability from Figures 2–4, and characterizing two-valued well-founded models via good
justifications.

## Main declarations

- `Papers.arxiv_2609_26337.FOFormula.eval_toDomFormula`,
  `Papers.arxiv_2609_26337.DomFormula.eval_substConst`,
  `Papers.arxiv_2609_26337.DefRule.eval_body_toDomFormula_simulSubst`: Kleene evaluation and
  domain-constant substitution API for `DomFormula`.
- `Papers.arxiv_2609_26337.Justification.infBranch_infinitely_many_atomic`: Every infinite branch
  in a locally complete justification visits atomic facts infinitely often.
- `Papers.arxiv_2609_26337.evenTwoJust`, `Papers.arxiv_2609_26337.reachNegJust`,
  `Papers.arxiv_2609_26337.reachPosJust`: Concrete justifications for evenness and reachability.
- `Papers.arxiv_2609_26337.prop_wf_sem_just`: Characterization of
  $\mathcal{I} \models_{\mathrm{wf}} \Phi$ via good justifications of defined atoms.

## Source correspondence

- `app-justifications.tex`: Appendix C, Definitions C.1, C.2, and C.3, Examples C.4 and C.5
  (Figures 2–4), and Proposition C.9.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_26337

/-! ### Section 1: Evaluation, Substitution, and Complexity on `DomTerm` and `DomFormula` -/

private theorem dom_fresh_sup_not_mem (S : Finset ObjSym) : S.sup id + 1 ∉ S := fun hmem ↦
  Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Finset.le_sup (f := id) hmem))

private theorem DomTerm.eq_var_of_arity_eq_zero {D : Type*} {f : FuncSym} (hf : f.arity = 0)
    (args : Fin f.arity → DomTerm D) : DomTerm.app f args = DomTerm.var f.name := by
  rcases f with ⟨name, arity⟩; dsimp at hf; subst hf
  exact congrArg (DomTerm.app (FuncSym.ofObj name)) (Subsingleton.elim args Fin.elim0)

private theorem DomTerm.simulSubst_app_of_arity_ne_zero {D : Type*} {f : FuncSym} (hf : f.arity ≠ 0)
    (args : Fin f.arity → DomTerm D) (σ : ObjSym → DomTerm D) :
    (DomTerm.app f args).simulSubst σ = .app f fun i ↦ (args i).simulSubst σ := ite_eq_right hf

private theorem DomTerm.freeObjs_app_of_arity_ne_zero {D : Type*} {f : FuncSym} (hf : f.arity ≠ 0)
    (args : Fin f.arity → DomTerm D) :
    (DomTerm.app f args).freeObjs = Finset.univ.biUnion fun i ↦ (args i).freeObjs := ite_eq_right hf

private theorem DomTerm.eval_var {D : Type*} (fn : (f : FuncSym) → (Fin f.arity → D) → D)
    (x : ObjSym) : (DomTerm.var x).eval fn = fn (FuncSym.ofObj x) Fin.elim0 :=
  congrArg (fn (FuncSym.ofObj x)) (Subsingleton.elim _ Fin.elim0)

/-- Simultaneous substitution on domain-extended terms commutes with term evaluation. -/
theorem DomTerm.eval_simulSubst {D : Type*}
    {fn₁ fn₂ : (f : FuncSym) → (Fin f.arity → D) → D} (t : DomTerm D) (σ : ObjSym → DomTerm D)
    (hfunc : ∀ f : FuncSym, f.arity ≠ 0 → fn₁ f = fn₂ f)
    (hσ : ∀ z ∈ t.freeObjs, (σ z).eval fn₁ = fn₂ (FuncSym.ofObj z) Fin.elim0) :
    (t.simulSubst σ).eval fn₁ = t.eval fn₂ := by
  induction t with
  | const _ => rfl
  | app f args ih =>
    by_cases hf : f.arity = 0
    · have hm : f.name ∈ (DomTerm.app f args).freeObjs := by
        rw [DomTerm.eq_var_of_arity_eq_zero hf args]; exact Finset.mem_singleton_self _
      rw [DomTerm.eq_var_of_arity_eq_zero hf args, DomTerm.eval_var]; exact hσ f.name hm
    · rw [DomTerm.simulSubst_app_of_arity_ne_zero hf]
      change fn₁ f (fun i ↦ ((args i).simulSubst σ).eval fn₁) = fn₂ f fun i ↦ (args i).eval fn₂
      rw [hfunc f hf]; congr 1; funext i; refine ih i fun z hz ↦ hσ z ?_
      rw [DomTerm.freeObjs_app_of_arity_ne_zero hf]
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hz⟩

private theorem DomTerm.simulSubst_var {D : Type*} (t : DomTerm D) :
    t.simulSubst DomTerm.var = t := by
  induction t with
  | const _ => rfl
  | app f args ih =>
    by_cases hf : f.arity = 0
    · rw [DomTerm.eq_var_of_arity_eq_zero hf args]; rfl
    · rw [DomTerm.simulSubst_app_of_arity_ne_zero hf]; exact congrArg (DomTerm.app f) (funext ih)

private theorem DomTerm.eval_updateObj_of_not_mem_freeObjs {D : Type*} (A : ThreeValStruct D)
    {t : DomTerm D} {x : ObjSym} (hx : x ∉ t.freeObjs) (a : D) :
    t.eval (A.updateObj x a).interpFunc = t.eval A.interpFunc := by
  have h := DomTerm.eval_simulSubst (fn₁ := (A.updateObj x a).interpFunc) (fn₂ := A.interpFunc)
    t DomTerm.var (fun _ hf ↦ A.updateObj_interpFunc_of_arity_ne_zero x a hf) fun z hz ↦ by
      rw [DomTerm.eval_var]
      exact A.updateObj_interpFunc_ofObj_ne (fun heq ↦ hx (by rwa [← heq])) a Fin.elim0
  rwa [DomTerm.simulSubst_var] at h

private theorem DomFormula.simulSubst_all_eq {D : Type*} (y : ObjSym) (ψ : DomFormula D)
    (σ : ObjSym → DomTerm D) : (DomFormula.all y ψ).simulSubst σ =
      let cap := (ψ.freeObjs.erase y).biUnion fun z ↦ (σ z).freeObjs
      if y ∉ cap then .all y (ψ.simulSubst (Function.update σ y (DomTerm.var y)))
      else .all ((ψ.freeObjs ∪ cap).sup id + 1)
        (ψ.simulSubst (Function.update σ y (DomTerm.var ((ψ.freeObjs ∪ cap).sup id + 1)))) := rfl

private theorem DomFormula.simulSubst_ex_eq {D : Type*} (y : ObjSym) (ψ : DomFormula D)
    (σ : ObjSym → DomTerm D) : (DomFormula.ex y ψ).simulSubst σ =
      let cap := (ψ.freeObjs.erase y).biUnion fun z ↦ (σ z).freeObjs
      if y ∉ cap then .ex y (ψ.simulSubst (Function.update σ y (DomTerm.var y)))
      else .ex ((ψ.freeObjs ∪ cap).sup id + 1)
        (ψ.simulSubst (Function.update σ y (DomTerm.var ((ψ.freeObjs ∪ cap).sup id + 1)))) := rfl

/-- Simultaneous substitution preserves connective-quantifier complexity on `DomFormula`. -/
@[simp] theorem DomFormula.complexity_simulSubst {D : Type*} (φ : DomFormula D)
    (σ : ObjSym → DomTerm D) : (φ.simulSubst σ).complexity = φ.complexity := by
  induction φ generalizing σ with
  | top | bot | eq _ _ | atom _ _ => rfl
  | neg ψ ih => exact congrArg (· + 1) (ih σ)
  | conj ψ χ ih₁ ih₂ | disj ψ χ ih₁ ih₂ | imp ψ χ ih₁ ih₂ =>
    change (ψ.simulSubst σ).complexity + (χ.simulSubst σ).complexity + 1 = _; rw [ih₁ σ, ih₂ σ]; rfl
  | all y ψ ih =>
    rw [DomFormula.simulSubst_all_eq]; dsimp only; split_ifs <;> exact congrArg (· + 1) (ih _)
  | ex y ψ ih =>
    rw [DomFormula.simulSubst_ex_eq]; dsimp only; split_ifs <;> exact congrArg (· + 1) (ih _)

/-- Domain-constant substitution preserves connective-quantifier complexity on `DomFormula`. -/
@[simp] theorem DomFormula.complexity_substConst {D : Type*} (φ : DomFormula D) (x : ObjSym)
    (a : D) : (φ.substConst x a).complexity = φ.complexity := φ.complexity_simulSubst _

private theorem DomFormula.eval_atom_eq {D : Type*} (A : ThreeValStruct D) (P : PredSym)
    (args : Fin P.arity → DomTerm D) :
    (DomFormula.atom P args).eval A = A.interpPred P fun i ↦ (args i).eval A.interpFunc := rfl
private theorem DomFormula.eval_neg_eq {D : Type*} (A : ThreeValStruct D) (φ : DomFormula D) :
    (DomFormula.neg φ).eval A = (φ.eval A).neg := rfl
private theorem DomFormula.eval_conj_eq {D : Type*} (A : ThreeValStruct D) (φ ψ : DomFormula D) :
    (DomFormula.conj φ ψ).eval A = (φ.eval A).minT (ψ.eval A) := rfl
private theorem DomFormula.eval_disj_eq {D : Type*} (A : ThreeValStruct D) (φ ψ : DomFormula D) :
    (DomFormula.disj φ ψ).eval A = (φ.eval A).maxT (ψ.eval A) := rfl
private theorem DomFormula.eval_imp_eq {D : Type*} (A : ThreeValStruct D) (φ ψ : DomFormula D) :
    (DomFormula.imp φ ψ).eval A = (φ.eval A).neg.maxT (ψ.eval A) := rfl
private theorem DomFormula.eval_eq_def {D : Type*} (A : ThreeValStruct D) (t s : DomTerm D) :
    (DomFormula.eq t s).eval A =
      @ite _ (t.eval A.interpFunc = s.eval A.interpFunc) (Classical.propDecidable _) .t .f := rfl
private theorem DomFormula.eval_all_def {D : Type*} (A : ThreeValStruct D) (x : ObjSym)
    (φ : DomFormula D) :
    (DomFormula.all x φ).eval A = ThreeVal.infT { v | ∃ a : D, v = φ.eval (A.updateObj x a) } := rfl
private theorem DomFormula.eval_ex_def {D : Type*} (A : ThreeValStruct D) (x : ObjSym)
    (φ : DomFormula D) :
    (DomFormula.ex x φ).eval A = ThreeVal.supT { v | ∃ a : D, v = φ.eval (A.updateObj x a) } := rfl

/-- Lifting an $\mathrm{FO}$-formula to $\Sigma^{C_D}$ preserves Kleene truth evaluation. -/
@[simp] theorem FOFormula.eval_toDomFormula {D : Type*} (A : ThreeValStruct D) (φ : FOFormula) :
    (φ.toDomFormula : DomFormula D).eval A = φ.eval A := by
  induction φ generalizing A with
  | top | bot => rfl
  | eq t s =>
    change (DomFormula.eq t.toDomTerm s.toDomTerm).eval A = _
    rw [DomFormula.eval_eq_def, FOTerm.eval_toDomTerm, FOTerm.eval_toDomTerm]; rfl
  | atom P args =>
    change (A.interpPred P fun i ↦ ((args i).toDomTerm : DomTerm D).eval A.interpFunc) = _
    simp only [FOTerm.eval_toDomTerm]; rfl
  | neg ψ ih => exact congrArg ThreeVal.neg (ih A)
  | conj ψ χ ih₁ ih₂ => exact congrArg₂ ThreeVal.minT (ih₁ A) (ih₂ A)
  | disj ψ χ ih₁ ih₂ => exact congrArg₂ ThreeVal.maxT (ih₁ A) (ih₂ A)
  | imp ψ χ ih₁ ih₂ => exact congrArg₂ ThreeVal.maxT (congrArg ThreeVal.neg (ih₁ A)) (ih₂ A)
  | all x ψ ih =>
    change ThreeVal.infT { v | ∃ a : D, v = ψ.toDomFormula.eval (A.updateObj x a) } = _
    simp only [ih]; rfl
  | ex x ψ ih =>
    change ThreeVal.supT { v | ∃ a : D, v = ψ.toDomFormula.eval (A.updateObj x a) } = _
    simp only [ih]; rfl

private theorem eval_simulSubst_quant_set {D : Type*} {y w : ObjSym} {ψ : DomFormula D}
    {σ : ObjSym → DomTerm D} {A B : ThreeValStruct D}
    (ih : ∀ (σ' : ObjSym → DomTerm D) {A' B' : ThreeValStruct D},
      (∀ f : FuncSym, f.arity ≠ 0 → A'.interpFunc f = B'.interpFunc f) →
      A'.interpPred = B'.interpPred →
      (∀ z ∈ ψ.freeObjs,
        (σ' z).eval A'.interpFunc = B'.interpFunc (FuncSym.ofObj z) Fin.elim0) →
      (ψ.simulSubst σ').eval A' = ψ.eval B')
    (hfunc : ∀ f : FuncSym, f.arity ≠ 0 → A.interpFunc f = B.interpFunc f)
    (hpred : A.interpPred = B.interpPred)
    (hσ : ∀ z ∈ ψ.freeObjs.erase y,
      (σ z).eval A.interpFunc = B.interpFunc (FuncSym.ofObj z) Fin.elim0)
    (hw : w ∉ (ψ.freeObjs.erase y).biUnion fun z ↦ (σ z).freeObjs) :
    { v | ∃ a : D,
        v = (ψ.simulSubst (Function.update σ y (DomTerm.var w))).eval (A.updateObj w a) } =
      { v | ∃ a : D, v = ψ.eval (B.updateObj y a) } := by
  ext v; refine exists_congr fun a ↦ (congrArg (v = ·) ?_).to_iff
  refine ih (Function.update σ y (DomTerm.var w)) (fun f hf ↦ ?_) ?_ (fun z hz ↦ ?_)
  · rw [A.updateObj_interpFunc_of_arity_ne_zero w a hf,
      B.updateObj_interpFunc_of_arity_ne_zero y a hf]; exact hfunc f hf
  · rw [A.updateObj_interpPred, B.updateObj_interpPred, hpred]
  · by_cases hzy : z = y
    · subst hzy; rw [Function.update_self, DomTerm.eval_var, A.updateObj_interpFunc_self,
        B.updateObj_interpFunc_self]
    · have hz_er : z ∈ ψ.freeObjs.erase y := Finset.mem_erase.mpr ⟨hzy, hz⟩
      have hw_not : w ∉ (σ z).freeObjs := fun hm ↦ hw (Finset.mem_biUnion.mpr ⟨z, hz_er, hm⟩)
      rw [Function.update_of_ne hzy, DomTerm.eval_updateObj_of_not_mem_freeObjs A hw_not a,
        hσ z hz_er, B.updateObj_interpFunc_ofObj_ne hzy]

/-- Evaluation theorem for capture-avoiding simultaneous substitution on `DomFormula`. -/
theorem DomFormula.eval_simulSubst {D : Type*} (φ : DomFormula D) (σ : ObjSym → DomTerm D)
    {A B : ThreeValStruct D}
    (hfunc : ∀ f : FuncSym, f.arity ≠ 0 → A.interpFunc f = B.interpFunc f)
    (hpred : A.interpPred = B.interpPred)
    (hσ : ∀ z ∈ φ.freeObjs,
      (σ z).eval A.interpFunc = B.interpFunc (FuncSym.ofObj z) Fin.elim0) :
    (φ.simulSubst σ).eval A = φ.eval B := by
  induction φ generalizing σ A B with
  | top | bot => rfl
  | eq u v =>
    change (DomFormula.eq (u.simulSubst σ) (v.simulSubst σ)).eval A = (DomFormula.eq u v).eval B
    rw [DomFormula.eval_eq_def, DomFormula.eval_eq_def,
      DomTerm.eval_simulSubst u σ hfunc (fun z hz ↦ hσ z (Finset.mem_union_left _ hz)),
      DomTerm.eval_simulSubst v σ hfunc (fun z hz ↦ hσ z (Finset.mem_union_right _ hz))]
  | atom P args =>
    change A.interpPred P (fun i ↦ ((args i).simulSubst σ).eval A.interpFunc) = _
    rw [hpred]; congr 1; funext i
    exact DomTerm.eval_simulSubst (args i) σ hfunc fun z hz ↦
      hσ z (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hz⟩)
  | neg ψ ih => exact congrArg ThreeVal.neg (ih σ hfunc hpred hσ)
  | conj ψ χ ih₁ ih₂ =>
    exact congrArg₂ ThreeVal.minT
      (ih₁ σ hfunc hpred fun z hz ↦ hσ z (Finset.mem_union_left _ hz))
      (ih₂ σ hfunc hpred fun z hz ↦ hσ z (Finset.mem_union_right _ hz))
  | disj ψ χ ih₁ ih₂ =>
    exact congrArg₂ ThreeVal.maxT
      (ih₁ σ hfunc hpred fun z hz ↦ hσ z (Finset.mem_union_left _ hz))
      (ih₂ σ hfunc hpred fun z hz ↦ hσ z (Finset.mem_union_right _ hz))
  | imp ψ χ ih₁ ih₂ =>
    exact congrArg₂ ThreeVal.maxT
      (congrArg ThreeVal.neg (ih₁ σ hfunc hpred fun z hz ↦ hσ z (Finset.mem_union_left _ hz)))
      (ih₂ σ hfunc hpred fun z hz ↦ hσ z (Finset.mem_union_right _ hz))
  | all y ψ ih =>
    let cap := (ψ.freeObjs.erase y).biUnion fun z ↦ (σ z).freeObjs
    rw [DomFormula.simulSubst_all_eq]; dsimp only
    split_ifs with hy <;> rw [DomFormula.eval_all_def, DomFormula.eval_all_def]
    · exact congrArg ThreeVal.infT (eval_simulSubst_quant_set ih hfunc hpred hσ
        (fun hm ↦ dom_fresh_sup_not_mem (ψ.freeObjs ∪ cap) (Finset.mem_union_right _ hm)))
    · exact congrArg ThreeVal.infT (eval_simulSubst_quant_set ih hfunc hpred hσ hy)
  | ex y ψ ih =>
    let cap := (ψ.freeObjs.erase y).biUnion fun z ↦ (σ z).freeObjs
    rw [DomFormula.simulSubst_ex_eq]; dsimp only
    split_ifs with hy <;> rw [DomFormula.eval_ex_def, DomFormula.eval_ex_def]
    · exact congrArg ThreeVal.supT (eval_simulSubst_quant_set ih hfunc hpred hσ
        (fun hm ↦ dom_fresh_sup_not_mem (ψ.freeObjs ∪ cap) (Finset.mem_union_right _ hm)))
    · exact congrArg ThreeVal.supT (eval_simulSubst_quant_set ih hfunc hpred hσ hy)

/-- Evaluating a formula after substituting domain constant $c_a$ for $x$ agrees with updating $x$
to $a$ in the three-valued structure. -/
@[simp] theorem DomFormula.eval_substConst {D : Type*} (A : ThreeValStruct D) (φ : DomFormula D)
    (x : ObjSym) (a : D) : (φ.substConst x a).eval A = φ.eval (A.updateObj x a) := by
  refine DomFormula.eval_simulSubst φ _
    (fun _ hf ↦ (A.updateObj_interpFunc_of_arity_ne_zero x a hf).symm) rfl (fun z _ ↦ ?_)
  by_cases hzx : z = x
  · subst hzx; rw [Function.update_self, DomTerm.eval_const, A.updateObj_interpFunc_self]
  · rw [Function.update_of_ne hzx, DomTerm.eval_var, A.updateObj_interpFunc_ofObj_ne hzx]

private theorem eval_domSubstMapOfLists {D : Type*} (A : ThreeValStruct D)
    {xs : List ObjSym} {cs : List D} (hlen : cs.length = xs.length) (z : ObjSym) :
    (domSubstMapOfLists xs cs z).eval A.interpFunc =
      (A.updateObjs xs cs).interpFunc (FuncSym.ofObj z) Fin.elim0 := by
  induction xs generalizing cs with
  | nil => cases cs <;> [exact DomTerm.eval_var A.interpFunc z; cases hlen]
  | cons x xs ih =>
    cases cs with
    | nil => cases hlen
    | cons c cs =>
      change (if z = x then DomTerm.const c else domSubstMapOfLists xs cs z).eval A.interpFunc =
        ((A.updateObjs xs cs).updateObj x c).interpFunc (FuncSym.ofObj z) Fin.elim0
      by_cases hzx : z = x
      · subst hzx
        rw [ite_eq_left rfl, DomTerm.eval_const, ThreeValStruct.updateObj_interpFunc_self]
      · rw [ite_eq_right hzx, ThreeValStruct.updateObj_interpFunc_ofObj_ne _ hzx,
          ih (Nat.succ.inj hlen)]

/-- Evaluating an $\mathrm{FO}$-formula lifted to $\Sigma^{C_D}$ under simultaneous constant
substitution $[\bar{c}/\bar{x}]$ agrees with evaluating it in $\mathfrak{A}[\bar{x} : \bar{c}]$. -/
theorem FOFormula.eval_toDomFormula_simulSubst_domSubstMapOfLists {D : Type*}
    (A : ThreeValStruct D) (φ : FOFormula) {xs : List ObjSym} {cs : List D}
    (hlen : cs.length = xs.length) :
    (φ.toDomFormula.simulSubst (domSubstMapOfLists xs cs)).eval A =
      φ.eval (A.updateObjs xs cs) :=
  (DomFormula.eval_simulSubst φ.toDomFormula _
    (fun _ hf ↦ (A.updateObjs_interpFunc_of_arity_ne_zero xs cs hf).symm)
    (funext fun P ↦ (A.updateObjs_interpPred xs cs P).symm)
    (fun z _ ↦ eval_domSubstMapOfLists A hlen z)).trans
    (FOFormula.eval_toDomFormula (A.updateObjs xs cs) φ)

/-- Evaluating the domain-constant-instantiated body $\varphi[\bar{c}/\bar{x}]$ of a definitional
rule $r$ agrees with evaluating $r.\mathrm{body}$ in $\mathfrak{A}[\bar{x} : \bar{c}]$. -/
theorem DefRule.eval_body_toDomFormula_simulSubst {D : Type*} (A : ThreeValStruct D)
    (r : DefRule) {cs : List D} (hlen : cs.length = r.vars.length) :
    (r.body.toDomFormula.simulSubst (domSubstMapOfLists r.vars cs)).eval A =
      r.body.eval (A.updateObjs r.vars cs) :=
  FOFormula.eval_toDomFormula_simulSubst_domSubstMapOfLists A r.body hlen

/-- Kleene evaluation of `DomFormula` is monotone with respect to the precision order
$\le_{\mathrm{p}}$. -/
theorem DomFormula.eval_mono_leP {D : Type*} {A B : ThreeValStruct D}
    (h : A.leP B) (φ : DomFormula D) : (φ.eval A).leP (φ.eval B) := by
  induction φ generalizing A B with
  | top | bot => exact ThreeVal.leP_refl _
  | eq t s =>
    rw [DomFormula.eval_eq_def, DomFormula.eval_eq_def, (ThreeValStruct.leP_iff.mp h).2.1]
    exact ThreeVal.leP_refl _
  | atom P args =>
    rw [DomFormula.eval_atom_eq, DomFormula.eval_atom_eq, (ThreeValStruct.leP_iff.mp h).2.1]
    exact (ThreeValStruct.leP_iff.mp h).2.2 P _
  | neg ψ ih => exact ThreeVal.neg_mono_leP (ih h)
  | conj ψ χ ihψ ihχ => exact ThreeVal.minT_mono_leP (ihψ h) (ihχ h)
  | disj ψ χ ihψ ihχ => exact ThreeVal.maxT_mono_leP (ihψ h) (ihχ h)
  | imp ψ χ ihψ ihχ => exact ThreeVal.maxT_mono_leP (ThreeVal.neg_mono_leP (ihψ h)) (ihχ h)
  | all x ψ ih =>
    rw [DomFormula.eval_all_def, DomFormula.eval_all_def]
    refine ThreeVal.infT_mono_leP ?_ ?_ <;>
      (rintro _ ⟨a, rfl⟩; exact ⟨_, ⟨a, rfl⟩, ih (ThreeValStruct.updateObj_leP h x a)⟩)
  | ex x ψ ih =>
    rw [DomFormula.eval_ex_def, DomFormula.eval_ex_def]
    refine ThreeVal.supT_mono_leP ?_ ?_ <;>
      (rintro _ ⟨a, rfl⟩; exact ⟨_, ⟨a, rfl⟩, ih (ThreeValStruct.updateObj_leP h x a)⟩)

private theorem IsJustificationStep.complexity_lt_of_not_isAtomic {D : Type*} {Φ : FOIDDef}
    {O : TwoValStruct D} {α β : Fact D} {children : Set (Fact D)}
    (hstep : IsJustificationStep Φ O α children) (hnot : ¬ α.IsAtomic) (hmem : β ∈ children) :
    β.form.complexity < α.form.complexity := by
  cases hstep with
  | paramAtom hatom _ _ => exact False.elim (hnot hatom)
  | defAtomTrue _ _ | defAtomFalse _ => exact False.elim (hnot trivial)
  | negTrue φ | negFalse φ => rw [Set.mem_singleton_iff.mp hmem]; exact Nat.lt_succ_self _
  | conjTrue φ ψ | disjFalse φ ψ | impFalse φ ψ =>
    rcases Set.mem_insert_iff.mp hmem with rfl | h2
    · change φ.complexity < φ.complexity + ψ.complexity + 1; omega
    · rw [Set.mem_singleton_iff.mp h2]
      change ψ.complexity < φ.complexity + ψ.complexity + 1; omega
  | conjFalseLeft φ ψ | disjTrueLeft φ ψ | impTrueLeft φ ψ =>
    rw [Set.mem_singleton_iff.mp hmem]
    change φ.complexity < φ.complexity + ψ.complexity + 1; omega
  | conjFalseRight φ ψ | disjTrueRight φ ψ | impTrueRight φ ψ =>
    rw [Set.mem_singleton_iff.mp hmem]
    change ψ.complexity < φ.complexity + ψ.complexity + 1; omega
  | allTrue x φ | exFalse x φ =>
    rcases hmem with ⟨a, rfl⟩
    exact (DomFormula.complexity_substConst φ x a).trans_lt (Nat.lt_succ_self _)
  | allFalse x φ a | exTrue x φ a =>
    rw [Set.mem_singleton_iff.mp hmem]
    exact (DomFormula.complexity_substConst φ x a).trans_lt (Nat.lt_succ_self _)

/-- Every infinite branch in a locally complete justification visits atomic facts infinitely often
(`app-justifications.tex` line 132 footnote). -/
theorem Justification.infBranch_infinitely_many_atomic {D : Type*} {Φ : FOIDDef}
    {O : TwoValStruct D} {Node : Type*} {J : Justification Φ O Node}
    (hlc : J.IsLocallyComplete) {b : ℕ → Node} (hb : J.IsInfBranch b) (k : ℕ) :
    ∃ i ≥ k, (J.label (b i)).IsAtomic := by
  suffices ∀ (c : ℕ) (m : ℕ), (J.label (b m)).form.complexity = c →
      ∃ i ≥ m, (J.label (b i)).IsAtomic from
    this (J.label (b k)).form.complexity k rfl
  intro c; induction c using Nat.strong_induction_on with | ind c ih =>
  intro m hc
  by_cases hat : (J.label (b m)).IsAtomic
  · exact ⟨m, le_rfl, hat⟩
  · have hlt := (J.step_valid (b m) (hlc (b m))).complexity_lt_of_not_isAtomic hat
      ⟨b (m + 1), hb.2 m, rfl⟩
    rw [hc] at hlt
    rcases ih _ hlt (m + 1) rfl with ⟨i, hi, hiat⟩
    exact ⟨i, Nat.le_of_succ_le hi, hiat⟩

/-! ### Section 2: Concrete Justification Examples (`ex:just-even` and `ex:just-reachable`) -/

private theorem children_eq_empty {N α : Type*} (E : N → N → Bool) (L : N → α) {n : N}
    (h : ∀ m, E n m = false) : { x | ∃ m, E n m = true ∧ L m = x } = ∅ := by ext x; simp [h]

private theorem children_eq_singleton {N α : Type*} (E : N → N → Bool) (L : N → α) {n m₀ : N}
    (h : ∀ m, E n m = true ↔ m = m₀) : { x | ∃ m, E n m = true ∧ L m = x } = {L m₀} := by
  ext x; simp [h, eq_comm]

private theorem children_eq_pair {N α : Type*} (E : N → N → Bool) (L : N → α) {n m₁ m₂ : N}
    (h : ∀ m, E n m = true ↔ m = m₁ ∨ m = m₂) :
    { x | ∃ m, E n m = true ∧ L m = x } = {L m₁, L m₂} := by
  ext x; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, h]
  exact ⟨by rintro ⟨_, rfl | rfl, rfl⟩ <;> simp,
    by rintro (rfl | rfl) <;> [exact ⟨m₁, Or.inl rfl, rfl⟩; exact ⟨m₂, Or.inr rfl, rfl⟩]⟩

private def evenTwoLabel : Fin 9 → Fact ℕ
  | 0 => ⟨.atom evenPred fun _ ↦ .const 2, true⟩
  | 1 => ⟨.conj (.atom natPred fun _ ↦ .const 1) (.neg (.atom evenPred fun _ ↦ .const 1)), true⟩
  | 2 => ⟨.atom natPred fun _ ↦ .const 1, true⟩
  | 3 => ⟨.neg (.atom evenPred fun _ ↦ .const 1), true⟩
  | 4 => ⟨.atom evenPred fun _ ↦ .const 1, false⟩
  | 5 => ⟨.conj (.atom natPred fun _ ↦ .const 0) (.neg (.atom evenPred fun _ ↦ .const 0)), false⟩
  | 6 => ⟨.neg (.atom evenPred fun _ ↦ .const 0), false⟩
  | 7 => ⟨.atom evenPred fun _ ↦ .const 0, true⟩
  | 8 => ⟨.top, true⟩

private def evenTwoEdgeB : Fin 9 → Fin 9 → Bool
  | 0, 1 | 1, 2 | 1, 3 | 3, 4 | 4, 5 | 5, 6 | 6, 7 | 7, 8 => true
  | _, _ => false

private theorem justDerives_even_succ (k : ℕ) :
    JustDerives evenDef natEvenContext
      (.conj (.atom natPred fun _ ↦ .const k) (.neg (.atom evenPred fun _ ↦ .const k)))
      evenPred (fun _ ↦ .const (k + 1)) :=
  ⟨evenSuccRule, mem_evenDef_iff.mpr (Or.inr rfl), rfl, [k], rfl, rfl, fun _ ↦ rfl⟩

private theorem justDerives_even_one_iff (ψ : DomFormula ℕ) :
    JustDerives evenDef natEvenContext ψ evenPred (fun _ ↦ .const 1) ↔
      ψ = .conj (.atom natPred fun _ ↦ .const 0) (.neg (.atom evenPred fun _ ↦ .const 0)) := by
  refine ⟨?_, fun h ↦ h ▸ justDerives_even_succ 0⟩
  rintro ⟨r, hr, hrP, cs, hlen, rfl, hargs⟩
  rcases mem_evenDef_iff.mp hr with rfl | rfl
  · exfalso; have h0 := hargs ⟨0, by decide⟩; cases cs <;> [cases h0; cases hlen]
  · rcases cs with _ | ⟨c, _ | _⟩
    · cases hlen
    · have h0 : c + 1 = 1 := hargs ⟨0, by decide⟩; obtain rfl : c = 0 := by omega
      rfl
    · cases hlen

/-- The finite 9-node justification tree of $(\mathit{Even}(2), \mathbf{t})$ with respect to
`evenDef` and `natEvenContext` (`ex:just-even`, `fig:just-two-even`). -/
def evenTwoJust : Justification evenDef natEvenContext (Fin 9) where
  edgeSet := { p | evenTwoEdgeB p.1 p.2 = true }
  root := 0
  label := evenTwoLabel
  isBud _ := false
  bud_valid _ h := by cases h
  step_valid n _ := by
    change IsJustificationStep evenDef natEvenContext (evenTwoLabel n)
      { α | ∃ m, evenTwoEdgeB n m = true ∧ evenTwoLabel m = α }
    fin_cases n
    · rw [children_eq_singleton evenTwoEdgeB evenTwoLabel (m₀ := 1) (by decide)]
      exact .defAtomTrue evenPred_mem_evenDef (justDerives_even_succ 1)
    · rw [children_eq_pair evenTwoEdgeB evenTwoLabel (m₁ := 2) (m₂ := 3) (by decide)]
      exact .conjTrue _ _
    · rw [children_eq_empty evenTwoEdgeB evenTwoLabel (by decide)]
      refine .paramAtom trivial (fun P _ heq hm ↦ ?_) ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
      injection heq with hP; subst hP
      rcases FOIDDef.mem_defPreds.mp hm with ⟨r, hr, hhead⟩
      rcases mem_evenDef_iff.mp hr with rfl | rfl <;> cases hhead
    · rw [children_eq_singleton evenTwoEdgeB evenTwoLabel (m₀ := 4) (by decide)]; exact .negTrue _
    · rw [children_eq_singleton evenTwoEdgeB evenTwoLabel (m₀ := 5) (by decide)]
      have hset : ({evenTwoLabel 5} : Set (Fact ℕ)) =
          { α | ∃ ψ, JustDerives evenDef natEvenContext ψ evenPred (fun _ ↦ .const 1) ∧
            α = ⟨ψ, false⟩ } := by ext α; simp [justDerives_even_one_iff, evenTwoLabel]
      rw [hset]; exact .defAtomFalse evenPred_mem_evenDef
    · rw [children_eq_singleton evenTwoEdgeB evenTwoLabel (m₀ := 6) (by decide)]
      exact .conjFalseRight _ _
    · rw [children_eq_singleton evenTwoEdgeB evenTwoLabel (m₀ := 7) (by decide)]; exact .negFalse _
    · rw [children_eq_singleton evenTwoEdgeB evenTwoLabel (m₀ := 8) (by decide)]
      exact .defAtomTrue evenPred_mem_evenDef
        ⟨evenZeroRule, mem_evenDef_iff.mpr (Or.inl rfl), rfl, [], rfl, rfl, fun _ ↦ rfl⟩
    · rw [children_eq_empty evenTwoEdgeB evenTwoLabel (by decide)]
      exact .paramAtom trivial (fun _ _ h ↦ by cases h) ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- The justification `evenTwoJust` of $(\mathit{Even}(2), \mathbf{t})$ is locally complete and
good because it has only finite branches (`ex:just-even`, `app-justifications.tex` line 144). -/
theorem evenTwoJust_isLocallyComplete_and_isGood :
    evenTwoJust.IsLocallyComplete ∧ evenTwoJust.IsGood := by
  refine ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun b hb ↦ ?_⟩
  have hlt : ∀ n m : Fin 9, evenTwoEdgeB n m = true → n.1 < m.1 := by decide
  have hge : ∀ i : ℕ, i ≤ (b i).1 := fun i ↦ by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih => exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt ih (hlt (b i) (b (i + 1)) (hb.2 i)))
  exact False.elim (Nat.not_lt_of_ge (hge 9) (b 9).2)

/-- The unary defined predicate symbol $\mathit{Reachable}/1$ (`ex:just-reachable`). -/
def reachablePred : PredSym := ⟨0, 1⟩
/-- The binary parameter predicate symbol $\mathit{Edge}/2$ (`ex:just-reachable`). -/
def edgePred : PredSym := ⟨1, 2⟩
/-- The $0$-ary parameter function symbol $\mathit{start}/0$ (`ex:just-reachable`). -/
def startSym : FuncSym := ⟨0, 0⟩

/-- Base rule $\mathit{Reachable}(\mathit{start}) \leftarrow \top$ (`ex:just-reachable`). -/
def reachableBaseRule : DefRule := ⟨[], reachablePred, fun _ ↦ .app startSym Fin.elim0, .top⟩

/-- Recursive rule $\forall x, y : \mathit{Reachable}(y) \leftarrow
\mathit{Reachable}(x) \land \mathit{Edge}(x, y)$ (`ex:just-reachable`). -/
def reachableStepRule : DefRule where
  vars := [1, 2]
  headPred := reachablePred
  headArgs := fun _ ↦ .var 2
  body := .conj (.atom reachablePred fun _ ↦ .var 1)
    (.atom edgePred fun i ↦ if i.1 = 0 then .var 1 else .var 2)

/-- The inductive definition of graph reachability (`ex:just-reachable`). -/
def reachableDef : FOIDDef := {reachableBaseRule, reachableStepRule}

/-- Two-element context `{false, true}` (`false` = $a$, `true` = $b$) with
$\mathit{start}^{\mathcal{O}} = a$ and $\mathit{Edge}^{\mathcal{O}} = \{(b, b)\}$
(`ex:just-reachable`). -/
def reachableContext : TwoValStruct Bool where
  voc := {.pred reachablePred, .pred edgePred, .func startSym}
  interpFunc _ _ := false
  interpPred P args :=
    if h : P = edgePred then
      args (Fin.cast (congrArg PredSym.arity h).symm ⟨0, by decide⟩) &&
      args (Fin.cast (congrArg PredSym.arity h).symm ⟨1, by decide⟩)
    else false

private theorem mem_reachableDef_iff {r : DefRule} :
    r ∈ reachableDef ↔ r = reachableBaseRule ∨ r = reachableStepRule := by
  change r ∈ ({reachableBaseRule, reachableStepRule} : Finset DefRule) ↔ _; simp

private theorem reachablePred_mem_reachableDef : reachablePred ∈ reachableDef.defPreds :=
  FOIDDef.mem_defPreds.mpr ⟨reachableBaseRule, mem_reachableDef_iff.mpr (Or.inl rfl), rfl⟩

private theorem edgePred_not_mem_reachableDef : edgePred ∉ reachableDef.defPreds := by
  intro hm; rcases FOIDDef.mem_defPreds.mp hm with ⟨r, hr, hhead⟩
  rcases mem_reachableDef_iff.mp hr with rfl | rfl <;> cases hhead

private def reachBodyFormula (x y : Bool) : DomFormula Bool :=
  .conj (.atom reachablePred fun _ ↦ .const x)
    (.atom edgePred fun i ↦ if i.1 = 0 then .const x else .const y)

private theorem reachableStepBody_inst (x y : Bool) :
    reachableStepRule.body.toDomFormula.simulSubst
      (domSubstMapOfLists reachableStepRule.vars [x, y]) = reachBodyFormula x y :=
  congrArg (DomFormula.conj _) (congrArg (DomFormula.atom edgePred) (funext fun i ↦ by
    fin_cases i <;> rfl))

private theorem justDerives_reachable_true_iff (ψ : DomFormula Bool) :
    JustDerives reachableDef reachableContext ψ reachablePred (fun _ ↦ .const true) ↔
      ψ = reachBodyFormula false true ∨ ψ = reachBodyFormula true true := by
  constructor
  · rintro ⟨r, hr, hrP, cs, hlen, rfl, hargs⟩
    rcases mem_reachableDef_iff.mp hr with rfl | rfl
    · exfalso; have h0 := hargs ⟨0, by decide⟩; cases cs <;> [cases h0; cases hlen]
    · rcases cs with _ | ⟨x, _ | ⟨y, _ | _⟩⟩
      · cases hlen
      · cases hlen
      · obtain rfl : y = true := hargs ⟨0, by decide⟩
        rw [reachableStepBody_inst]; cases x <;> [exact Or.inl rfl; exact Or.inr rfl]
      · cases hlen
  · have hmk (x : Bool) : JustDerives reachableDef reachableContext
        (reachBodyFormula x true) reachablePred (fun _ ↦ .const true) :=
      ⟨reachableStepRule, mem_reachableDef_iff.mpr (Or.inr rfl), rfl, [x, true], rfl,
        (reachableStepBody_inst x true).symm, fun _ ↦ rfl⟩
    rintro (rfl | rfl) <;> [exact hmk false; exact hmk true]

private def reachNegLabel : Fin 4 → Fact Bool
  | 0 => ⟨.atom reachablePred fun _ ↦ .const true, false⟩
  | 1 => ⟨reachBodyFormula false true, false⟩
  | 2 => ⟨reachBodyFormula true true, false⟩
  | 3 => ⟨.atom edgePred fun i ↦ if i.1 = 0 then .const false else .const true, false⟩

private def reachNegEdgeB : Fin 4 → Fin 4 → Bool
  | 0, 1 | 0, 2 | 2, 0 | 1, 3 => true
  | _, _ => false

/-- The 4-node cyclic justification graph of $(\mathit{Reachable}(b), \mathbf{f})$ with a negative
infinite branch (`ex:just-reachable`, `fig:just-b-not-reachable`). -/
def reachNegJust : Justification reachableDef reachableContext (Fin 4) where
  edgeSet := { p | reachNegEdgeB p.1 p.2 = true }
  root := 0
  label := reachNegLabel
  isBud _ := false
  bud_valid _ h := by cases h
  step_valid n _ := by
    change IsJustificationStep reachableDef reachableContext (reachNegLabel n)
      { α | ∃ m, reachNegEdgeB n m = true ∧ reachNegLabel m = α }
    fin_cases n
    · rw [children_eq_pair reachNegEdgeB reachNegLabel (m₁ := 1) (m₂ := 2) (by decide)]
      have hset : ({reachNegLabel 1, reachNegLabel 2} : Set (Fact Bool)) =
          { α | ∃ ψ, JustDerives reachableDef reachableContext ψ reachablePred
            (fun _ ↦ .const true) ∧ α = ⟨ψ, false⟩ } := by
        ext α; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq,
          justDerives_reachable_true_iff, reachNegLabel]
        exact ⟨by rintro (rfl | rfl) <;> [exact ⟨_, Or.inl rfl, rfl⟩; exact ⟨_, Or.inr rfl, rfl⟩],
          by rintro ⟨_, rfl | rfl, rfl⟩ <;> simp⟩
      rw [hset]; exact .defAtomFalse reachablePred_mem_reachableDef
    · rw [children_eq_singleton reachNegEdgeB reachNegLabel (m₀ := 3) (by decide)]
      exact .conjFalseRight _ _
    · rw [children_eq_singleton reachNegEdgeB reachNegLabel (m₀ := 0) (by decide)]
      exact .conjFalseLeft _ _
    · rw [children_eq_empty reachNegEdgeB reachNegLabel (by decide)]
      refine .paramAtom trivial (fun P _ heq ↦ ?_)
        ⟨fun h ↦ ThreeVal.noConfusion h, Bool.noConfusion⟩
      injection heq with hP; subst hP; exact edgePred_not_mem_reachableDef

/-- The justification `reachNegJust` of $(\mathit{Reachable}(b), \mathbf{f})$ is locally complete
and good, as every infinite branch is negative (`ex:just-reachable`, `app-justifications.tex`
line 145). -/
theorem reachNegJust_isLocallyComplete_and_isGood :
    reachNegJust.IsLocallyComplete ∧ reachNegJust.IsGood :=
  ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun b _ ↦
    ⟨0, fun i _ _ ↦ (by decide : ∀ m : Fin 4, (reachNegLabel m).sign = false) (b i)⟩⟩

private def reachPosLabel : Fin 3 → Fact Bool
  | 0 => ⟨.atom reachablePred fun _ ↦ .const true, true⟩
  | 1 => ⟨reachBodyFormula true true, true⟩
  | 2 => ⟨.atom edgePred fun _ ↦ .const true, true⟩

private def reachPosEdgeB : Fin 3 → Fin 3 → Bool
  | 0, 1 | 1, 0 | 1, 2 => true
  | _, _ => false

/-- The 3-node cyclic justification graph of $(\mathit{Reachable}(b), \mathbf{t})$ with a positive
infinite branch (`ex:just-reachable`, `fig:just-b-reachable`). -/
def reachPosJust : Justification reachableDef reachableContext (Fin 3) where
  edgeSet := { p | reachPosEdgeB p.1 p.2 = true }
  root := 0
  label := reachPosLabel
  isBud _ := false
  bud_valid _ h := by cases h
  step_valid n _ := by
    change IsJustificationStep reachableDef reachableContext (reachPosLabel n)
      { α | ∃ m, reachPosEdgeB n m = true ∧ reachPosLabel m = α }
    fin_cases n
    · rw [children_eq_singleton reachPosEdgeB reachPosLabel (m₀ := 1) (by decide)]
      exact .defAtomTrue reachablePred_mem_reachableDef
        ((justDerives_reachable_true_iff _).mpr (Or.inr rfl))
    · rw [children_eq_pair reachPosEdgeB reachPosLabel (m₁ := 0) (m₂ := 2) (by decide)]
      have hlbl2 : reachPosLabel 2 =
          ⟨.atom edgePred fun i ↦ if i.1 = 0 then .const true else .const true, true⟩ := by
        change (⟨.atom edgePred fun _ ↦ .const true, true⟩ : Fact Bool) = _
        congr 2; funext i; split_ifs <;> rfl
      rw [hlbl2]; exact .conjTrue _ _
    · rw [children_eq_empty reachPosEdgeB reachPosLabel (by decide)]
      refine .paramAtom trivial (fun P _ heq ↦ ?_) ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
      injection heq with hP; subst hP; exact edgePred_not_mem_reachableDef

/-- The justification `reachPosJust` of $(\mathit{Reachable}(b), \mathbf{t})$ is locally complete
but not good because it admits a positive infinite branch (`ex:just-reachable`,
`app-justifications.tex` line 146). -/
theorem reachPosJust_isLocallyComplete_and_not_isGood :
    reachPosJust.IsLocallyComplete ∧ ¬ reachPosJust.IsGood := by
  refine ⟨fun _ ↦ rfl, fun ⟨_, hneg⟩ ↦ ?_⟩
  let b : ℕ → Fin 3 := fun i ↦ if i % 2 = 0 then 0 else 1
  have hb : reachPosJust.IsInfBranch b := ⟨rfl, fun i ↦ by
    change reachPosEdgeB (b i) (b (i + 1)) = true
    by_cases hi : i % 2 = 0
    · have hi1 : (i + 1) % 2 ≠ 0 := by omega
      simp only [b, hi, hi1, ↓reduceIte]; rfl
    · have hi1 : (i + 1) % 2 = 0 := by omega
      simp only [b, hi, hi1, ↓reduceIte]; rfl⟩
  rcases hneg b hb with ⟨i₀, hi₀⟩
  have hneg0 := hi₀ (2 * i₀) (by omega)
  rw [show b (2 * i₀) = 0 from ite_eq_left (by omega)] at hneg0
  exact Bool.noConfusion (hneg0 trivial)

/-! ### Section 3: Characterization of Well-Founded Semantics (`prop:wf-sem-just`) -/

universe u

private theorem antitone_ordinal_stabilizes (f : ℕ → Ordinal.{u})
    (hanti : ∀ i : ℕ, f (i + 1) ≤ f i) : ∃ i₀ : ℕ, ∀ i ≥ i₀, f i = f i₀ := by
  rcases WellFounded.min_mem Ordinal.lt_wf (Set.range f) ⟨f 0, 0, rfl⟩ with ⟨i₀, hi₀⟩
  have hle : ∀ i ≥ i₀, f i ≤ f i₀ := fun i hi ↦ by
    induction i, hi using Nat.le_induction with
    | base => exact le_rfl
    | succ k _ ih => exact (hanti k).trans ih
  refine ⟨i₀, fun i hi ↦ le_antisymm (hle i hi) ?_⟩
  rw [hi₀]; by_contra hlt
  exact WellFounded.not_lt_min Ordinal.lt_wf (Set.range f) ⟨i, rfl⟩ (lt_of_not_ge hlt)

private theorem eval_neg_eq_toThreeVal {D : Type*} {M : ThreeValStruct D} {ψ : DomFormula D}
    {v : Bool} : (DomFormula.neg ψ).eval M = Bool.toThreeVal v ↔
      ψ.eval M = Bool.toThreeVal (!v) := by
  rw [DomFormula.eval_neg_eq]; cases ψ.eval M <;> cases v <;> decide
private theorem eval_conj_eq_t_iff {D : Type*} {M : ThreeValStruct D} {ψ χ : DomFormula D} :
    (DomFormula.conj ψ χ).eval M = .t ↔ ψ.eval M = .t ∧ χ.eval M = .t := by
  rw [DomFormula.eval_conj_eq]; cases ψ.eval M <;> cases χ.eval M <;> decide
private theorem eval_conj_eq_f_iff {D : Type*} {M : ThreeValStruct D} {ψ χ : DomFormula D} :
    (DomFormula.conj ψ χ).eval M = .f ↔ ψ.eval M = .f ∨ χ.eval M = .f := by
  rw [DomFormula.eval_conj_eq]; cases ψ.eval M <;> cases χ.eval M <;> decide
private theorem eval_disj_eq_t_iff {D : Type*} {M : ThreeValStruct D} {ψ χ : DomFormula D} :
    (DomFormula.disj ψ χ).eval M = .t ↔ ψ.eval M = .t ∨ χ.eval M = .t := by
  rw [DomFormula.eval_disj_eq]; cases ψ.eval M <;> cases χ.eval M <;> decide
private theorem eval_disj_eq_f_iff {D : Type*} {M : ThreeValStruct D} {ψ χ : DomFormula D} :
    (DomFormula.disj ψ χ).eval M = .f ↔ ψ.eval M = .f ∧ χ.eval M = .f := by
  rw [DomFormula.eval_disj_eq]; cases ψ.eval M <;> cases χ.eval M <;> decide
private theorem eval_imp_eq_t_iff {D : Type*} {M : ThreeValStruct D} {ψ χ : DomFormula D} :
    (DomFormula.imp ψ χ).eval M = .t ↔ ψ.eval M = .f ∨ χ.eval M = .t := by
  rw [DomFormula.eval_imp_eq]; cases ψ.eval M <;> cases χ.eval M <;> decide
private theorem eval_imp_eq_f_iff {D : Type*} {M : ThreeValStruct D} {ψ χ : DomFormula D} :
    (DomFormula.imp ψ χ).eval M = .f ↔ ψ.eval M = .t ∧ χ.eval M = .f := by
  rw [DomFormula.eval_imp_eq]; cases ψ.eval M <;> cases χ.eval M <;> decide

private theorem eval_all_eq_t_iff {D : Type*} {M : ThreeValStruct D} {x : ObjSym}
    {ψ : DomFormula D} :
    (DomFormula.all x ψ).eval M = .t ↔ ∀ a : D, (ψ.substConst x a).eval M = .t := by
  rw [DomFormula.eval_all_def, ThreeVal.infT_eq_t_iff]
  constructor
  · rintro ⟨hnf, hnu⟩ a; rw [DomFormula.eval_substConst]
    cases hv : ψ.eval (M.updateObj x a) <;>
      [exact False.elim (hnf ⟨a, hv.symm⟩); exact False.elim (hnu ⟨a, hv.symm⟩); rfl]
  · intro h; refine ⟨?_, ?_⟩ <;> rintro ⟨a, ha⟩ <;>
      (have ht := h a; rw [DomFormula.eval_substConst] at ht; rw [ht] at ha; cases ha)

private theorem eval_all_eq_f_iff {D : Type*} {M : ThreeValStruct D} {x : ObjSym}
    {ψ : DomFormula D} :
    (DomFormula.all x ψ).eval M = .f ↔ ∃ a : D, (ψ.substConst x a).eval M = .f := by
  rw [DomFormula.eval_all_def, ThreeVal.infT_eq_f_iff]
  exact exists_congr fun a ↦ by rw [DomFormula.eval_substConst, eq_comm]

private theorem eval_ex_eq_t_iff {D : Type*} {M : ThreeValStruct D} {x : ObjSym}
    {ψ : DomFormula D} :
    (DomFormula.ex x ψ).eval M = .t ↔ ∃ a : D, (ψ.substConst x a).eval M = .t := by
  rw [DomFormula.eval_ex_def, ThreeVal.supT_eq_t_iff]
  exact exists_congr fun a ↦ by rw [DomFormula.eval_substConst, eq_comm]

private theorem eval_ex_eq_f_iff {D : Type*} {M : ThreeValStruct D} {x : ObjSym}
    {ψ : DomFormula D} :
    (DomFormula.ex x ψ).eval M = .f ↔ ∀ a : D, (ψ.substConst x a).eval M = .f := by
  rw [DomFormula.eval_ex_def, ThreeVal.supT_eq_f_iff]
  constructor
  · rintro ⟨hnt, hnu⟩ a; rw [DomFormula.eval_substConst]
    cases hv : ψ.eval (M.updateObj x a) <;>
      [rfl; exact False.elim (hnu ⟨a, hv.symm⟩); exact False.elim (hnt ⟨a, hv.symm⟩)]
  · intro h; refine ⟨?_, ?_⟩ <;> rintro ⟨a, ha⟩ <;>
      (have hf := h a; rw [DomFormula.eval_substConst] at hf; rw [hf] at ha; cases ha)

private theorem paramAtom_eval_eq {D : Type*} {Φ : FOIDDef} {O : TwoValStruct D}
    {A : ThreeValStruct D} (hexp : A.ExpandsContext Φ O) {φ : DomFormula D} (hatom : φ.IsAtomic)
    (hnotdef : ∀ (P : PredSym) (args : Fin P.arity → DomTerm D), φ = .atom P args →
      P ∉ Φ.defPreds) :
    φ.eval A = φ.eval O.toThreeValStruct ∧ (φ.eval O.toThreeValStruct).IsTwoValued := by
  rcases hexp with ⟨_, hf, hp⟩
  cases φ with
  | top => exact ⟨rfl, ThreeVal.isTwoValued_t⟩
  | bot => exact ⟨rfl, ThreeVal.isTwoValued_f⟩
  | eq t s =>
    rw [DomFormula.eval_eq_def, DomFormula.eval_eq_def, hf,
      TwoValStruct.toThreeValStruct_interpFunc]
    exact ⟨rfl, by split_ifs <;> [exact ThreeVal.isTwoValued_t; exact ThreeVal.isTwoValued_f]⟩
  | atom P args =>
    rw [DomFormula.eval_atom_eq, DomFormula.eval_atom_eq, hf,
      TwoValStruct.toThreeValStruct_interpFunc, hp P (hnotdef P args rfl),
      TwoValStruct.toThreeValStruct_interpPred]
    exact ⟨rfl, Bool.isTwoValued_toThreeVal _⟩
  | neg _ | conj _ _ | disj _ _ | imp _ _ | all _ _ | ex _ _ => exact False.elim hatom

private theorem updateObjs_interpFunc_eq_of_expands {D : Type*} {Φ : FOIDDef} {O : TwoValStruct D}
    {A : ThreeValStruct D} (hexp : A.ExpandsContext Φ O) (xs : List ObjSym) (cs : List D) :
    (A.updateObjs xs cs).interpFunc = (O.updateObjs xs cs).interpFunc := by
  have h2 : (A.updateObjs xs cs).interpFunc =
      (O.toThreeValStruct.updateObjs xs cs).interpFunc := by
    induction xs generalizing cs with
    | nil => exact hexp.2.1
    | cons x xs ih =>
      cases cs with
      | nil => exact hexp.2.1
      | cons c cs =>
        change (fun f args ↦ if f = FuncSym.ofObj x then c
            else (A.updateObjs xs cs).interpFunc f args) =
          (fun f args ↦ if f = FuncSym.ofObj x then c
            else (O.toThreeValStruct.updateObjs xs cs).interpFunc f args)
        rw [ih cs]
  rw [h2, ← O.toThreeValStruct_updateObjs xs cs]; rfl

private theorem evalMergedBody_eq_t_iff_justDerives {D : Type*} {Φ : FOIDDef} {O : TwoValStruct D}
    {A : ThreeValStruct D} (hexp : A.ExpandsContext Φ O) {P : PredSym}
    {ss : Fin P.arity → DomTerm D} :
    evalMergedBody Φ A ⟨P, fun k ↦ (ss k).eval O.interpFunc⟩ = .t ↔
      ∃ ψ : DomFormula D, JustDerives Φ O ψ P ss ∧ ψ.eval A = .t := by
  rw [evalMergedBody_def, ThreeVal.supT_eq_t_iff]
  constructor
  · rintro ⟨r, hr, hrP, cs, hlen, hargs, hval⟩
    exact ⟨_, ⟨r, hr, hrP, cs, hlen, rfl, fun i ↦ by
      rw [← updateObjs_interpFunc_eq_of_expands hexp]; exact hargs i⟩,
      (DefRule.eval_body_toDomFormula_simulSubst A r hlen).trans hval.symm⟩
  · rintro ⟨_, ⟨r, hr, hrP, cs, hlen, rfl, hargs⟩, hψt⟩
    exact ⟨r, hr, hrP, cs, hlen, fun i ↦ by
      rw [updateObjs_interpFunc_eq_of_expands hexp]; exact hargs i,
      ((DefRule.eval_body_toDomFormula_simulSubst A r hlen).symm.trans hψt).symm⟩

private theorem evalMergedBody_eq_f_iff_justDerives {D : Type*} {Φ : FOIDDef} {O : TwoValStruct D}
    {A : ThreeValStruct D} (hexp : A.ExpandsContext Φ O) {P : PredSym}
    {ss : Fin P.arity → DomTerm D} :
    evalMergedBody Φ A ⟨P, fun k ↦ (ss k).eval O.interpFunc⟩ = .f ↔
      ∀ ψ : DomFormula D, JustDerives Φ O ψ P ss → ψ.eval A = .f := by
  rw [evalMergedBody_def, ThreeVal.supT_eq_f_iff]
  constructor
  · rintro ⟨hnt, hnu⟩ _ ⟨r, hr, hrP, cs, hlen, rfl, hargs⟩
    have hargs' : ∀ i : Fin P.arity,
        (r.headArgs (i.cast (congrArg PredSym.arity hrP).symm)).eval
          (A.updateObjs r.vars cs).interpFunc = (ss i).eval O.interpFunc := fun i ↦ by
      rw [updateObjs_interpFunc_eq_of_expands hexp]; exact hargs i
    rw [DefRule.eval_body_toDomFormula_simulSubst A r hlen]
    cases hb : r.body.eval (A.updateObjs r.vars cs) <;>
      [rfl; exact False.elim (hnu ⟨r, hr, hrP, cs, hlen, hargs', hb.symm⟩);
       exact False.elim (hnt ⟨r, hr, hrP, cs, hlen, hargs', hb.symm⟩)]
  · intro hall; refine ⟨?_, ?_⟩ <;> rintro ⟨r, hr, hrP, cs, hlen, hargs, hval⟩ <;>
      (have hf := hall _ ⟨r, hr, hrP, cs, hlen, rfl, fun i ↦ by
         rw [← updateObjs_interpFunc_eq_of_expands hexp]; exact hargs i⟩
       rw [DefRule.eval_body_toDomFormula_simulSubst A r hlen] at hf
       rw [hf] at hval; cases hval)

private theorem single_child_le {D : Type u} {A : Ordinal.{u} → ThreeValStruct D}
    {j : Ordinal.{u}} {γ : Fact D} (hev : γ.form.eval (A j) = Bool.toThreeVal γ.sign) :
    ∀ δ ∈ ({γ} : Set (Fact D)), ∃ i ≤ j, δ.form.eval (A i) = Bool.toThreeVal δ.sign :=
  fun _ hδ ↦ ⟨j, le_rfl, (Set.mem_singleton_iff.mp hδ) ▸ hev⟩

private theorem pair_children_le {D : Type u} {A : Ordinal.{u} → ThreeValStruct D}
    {j : Ordinal.{u}} {γ₁ γ₂ : Fact D}
    (h₁ : γ₁.form.eval (A j) = Bool.toThreeVal γ₁.sign)
    (h₂ : γ₂.form.eval (A j) = Bool.toThreeVal γ₂.sign) :
    ∀ δ ∈ ({γ₁, γ₂} : Set (Fact D)), ∃ i ≤ j, δ.form.eval (A i) = Bool.toThreeVal δ.sign := by
  rintro δ (rfl | hδ) <;> [exact ⟨j, le_rfl, h₁⟩;
    (rw [Set.mem_singleton_iff] at hδ; subst hδ; exact ⟨j, le_rfl, h₂⟩)]

private theorem valid_step_paramAtom {D : Type u} {Φ : FOIDDef} {O : TwoValStruct D}
    {A : Ordinal.{u} → ThreeValStruct D} {j : Ordinal.{u}} (hexp : (A j).ExpandsContext Φ O)
    (φ : DomFormula D) {v : Bool} (hatom : φ.IsAtomic)
    (hnotdef : ∀ (P : PredSym) (args : Fin P.arity → DomTerm D), φ = .atom P args →
      P ∉ Φ.defPreds)
    (heval : φ.eval (A j) = Bool.toThreeVal v) :
    ∃ children : Set (Fact D), IsJustificationStep Φ O ⟨φ, v⟩ children ∧
      (∀ γ ∈ children, ∃ i ≤ j, γ.form.eval (A i) = Bool.toThreeVal γ.sign) ∧
      ((⟨φ, v⟩ : Fact D).IsAtomic → (⟨φ, v⟩ : Fact D).IsPositive →
        ∀ γ ∈ children, ∃ i < j, γ.form.eval (A i) = Bool.toThreeVal γ.sign) := by
  rw [(paramAtom_eval_eq hexp hatom hnotdef).1] at heval
  refine ⟨∅, .paramAtom hatom hnotdef ?_, fun _ ↦ False.elim, fun _ _ _ ↦ False.elim⟩
  change φ.eval O.toThreeValStruct = .t ↔ v = true; rw [heval]; cases v <;> simp

private theorem exists_valid_step_of_wfInduction {D : Type u} {Φ : FOIDDef} {O : TwoValStruct D}
    {β : Ordinal.{u}} {A : Ordinal.{u} → ThreeValStruct D} (hA : IsWfInduction Φ O β A)
    {α : Fact D} {j : Ordinal.{u}} (hj : j ≤ β)
    (heval : α.form.eval (A j) = Bool.toThreeVal α.sign) :
    ∃ children : Set (Fact D), IsJustificationStep Φ O α children ∧
      (∀ γ ∈ children, ∃ i ≤ j, γ.form.eval (A i) = Bool.toThreeVal γ.sign) ∧
      (α.IsAtomic → α.IsPositive →
        ∀ γ ∈ children, ∃ i < j, γ.form.eval (A i) = Bool.toThreeVal γ.sign) := by
  rcases α with ⟨φ, v⟩
  have hexp : (A j).ExpandsContext Φ O := hA.expands j hj
  cases φ with
  | top => exact valid_step_paramAtom hexp .top trivial (fun _ _ h ↦ by cases h) heval
  | bot => exact valid_step_paramAtom hexp .bot trivial (fun _ _ h ↦ by cases h) heval
  | eq t s => exact valid_step_paramAtom hexp (.eq t s) trivial (fun _ _ h ↦ by cases h) heval
  | atom P ss =>
    by_cases hP : P ∈ Φ.defPreds
    · have hat_eval : (A j).evalAtom ⟨P, fun k ↦ (ss k).eval O.interpFunc⟩ =
          (DomFormula.atom P ss).eval (A j) := by rw [DomFormula.eval_atom_eq, hexp.2.1]; rfl
      cases v
      · have hall := (evalMergedBody_eq_f_iff_justDerives hexp).mp
          (hA.evalMergedBody_eq_f_of_evalAtom_eq_f hP hj (hat_eval.trans heval))
        exact ⟨{ γ | ∃ ψ, JustDerives Φ O ψ P ss ∧ γ = ⟨ψ, false⟩ }, .defAtomFalse hP,
          fun _ ⟨ψ, hder, hγ⟩ ↦ ⟨j, le_rfl, hγ ▸ hall ψ hder⟩, fun _ ↦ Bool.noConfusion⟩
      · rcases hA.exists_lt_evalMergedBody_eq_t_of_evalAtom_eq_t hP hj (hat_eval.trans heval) with
          ⟨i, hij, _, _, hm_t⟩
        rcases (evalMergedBody_eq_t_iff_justDerives (hA.expands i (hij.le.trans hj))).mp hm_t with
          ⟨ψ, hder, hψt⟩
        exact ⟨{⟨ψ, true⟩}, .defAtomTrue hP hder,
          fun _ hγ ↦ ⟨i, hij.le, (Set.mem_singleton_iff.mp hγ) ▸ hψt⟩,
          fun _ _ _ hγ ↦ ⟨i, hij, (Set.mem_singleton_iff.mp hγ) ▸ hψt⟩⟩
    · exact valid_step_paramAtom hexp (.atom P ss) trivial
        (fun Q _ heq ↦ by injection heq with hQ; subst hQ; exact hP) heval
  | neg ψ =>
    have hψ := eval_neg_eq_toThreeVal.mp heval
    cases v <;> [exact ⟨{⟨ψ, true⟩}, .negFalse ψ, single_child_le hψ, False.elim⟩;
      exact ⟨{⟨ψ, false⟩}, .negTrue ψ, single_child_le hψ, False.elim⟩]
  | conj ψ χ =>
    cases v
    · rcases eval_conj_eq_f_iff.mp heval with hψ | hχ <;>
        [exact ⟨{⟨ψ, false⟩}, .conjFalseLeft ψ χ, single_child_le hψ, False.elim⟩;
         exact ⟨{⟨χ, false⟩}, .conjFalseRight ψ χ, single_child_le hχ, False.elim⟩]
    · rcases eval_conj_eq_t_iff.mp heval with ⟨hψ, hχ⟩
      exact ⟨{⟨ψ, true⟩, ⟨χ, true⟩}, .conjTrue ψ χ, pair_children_le hψ hχ, False.elim⟩
  | disj ψ χ =>
    cases v
    · rcases eval_disj_eq_f_iff.mp heval with ⟨hψ, hχ⟩
      exact ⟨{⟨ψ, false⟩, ⟨χ, false⟩}, .disjFalse ψ χ, pair_children_le hψ hχ, False.elim⟩
    · rcases eval_disj_eq_t_iff.mp heval with hψ | hχ <;>
        [exact ⟨{⟨ψ, true⟩}, .disjTrueLeft ψ χ, single_child_le hψ, False.elim⟩;
         exact ⟨{⟨χ, true⟩}, .disjTrueRight ψ χ, single_child_le hχ, False.elim⟩]
  | imp ψ χ =>
    cases v
    · rcases eval_imp_eq_f_iff.mp heval with ⟨hψ, hχ⟩
      exact ⟨{⟨ψ, true⟩, ⟨χ, false⟩}, .impFalse ψ χ, pair_children_le hψ hχ, False.elim⟩
    · rcases eval_imp_eq_t_iff.mp heval with hψ | hχ <;>
        [exact ⟨{⟨ψ, false⟩}, .impTrueLeft ψ χ, single_child_le hψ, False.elim⟩;
         exact ⟨{⟨χ, true⟩}, .impTrueRight ψ χ, single_child_le hχ, False.elim⟩]
  | all x ψ =>
    cases v
    · rcases eval_all_eq_f_iff.mp heval with ⟨a, ha⟩
      exact ⟨{⟨ψ.substConst x a, false⟩}, .allFalse x ψ a, single_child_le ha, False.elim⟩
    · exact ⟨{ γ | ∃ a : D, γ = ⟨ψ.substConst x a, true⟩ }, .allTrue x ψ,
        fun _ ⟨a, hγ⟩ ↦ ⟨j, le_rfl, hγ ▸ eval_all_eq_t_iff.mp heval a⟩, False.elim⟩
  | ex x ψ =>
    cases v
    · exact ⟨{ γ | ∃ a : D, γ = ⟨ψ.substConst x a, false⟩ }, .exFalse x ψ,
        fun _ ⟨a, hγ⟩ ↦ ⟨j, le_rfl, hγ ▸ eval_ex_eq_f_iff.mp heval a⟩, False.elim⟩
    · rcases eval_ex_eq_t_iff.mp heval with ⟨a, ha⟩
      exact ⟨{⟨ψ.substConst x a, true⟩}, .exTrue x ψ a, single_child_le ha, False.elim⟩

private noncomputable def minStage {β : Ordinal.{u}} {P : Ordinal.{u} → Prop} (hβ : P β) :
    Ordinal.{u} :=
  WellFounded.min Ordinal.lt_wf { i | i ≤ β ∧ P i } ⟨β, le_rfl, hβ⟩

private theorem minStage_spec {β : Ordinal.{u}} {P : Ordinal.{u} → Prop} (hβ : P β) :
    minStage hβ ≤ β ∧ P (minStage hβ) :=
  WellFounded.min_mem Ordinal.lt_wf { i | i ≤ β ∧ P i } ⟨β, le_rfl, hβ⟩

private theorem minStage_le {β : Ordinal.{u}} {P : Ordinal.{u} → Prop} (hβ : P β)
    {i : Ordinal.{u}} (hi : i ≤ β) (hPi : P i) : minStage hβ ≤ i :=
  not_lt.mp (WellFounded.not_lt_min Ordinal.lt_wf { k | k ≤ β ∧ P k } ⟨hi, hPi⟩)

private theorem DomFormula.eval_eq_of_leP {D : Type*} {A B : ThreeValStruct D} (h : A.leP B)
    {φ : DomFormula D} {v : Bool} (hev : φ.eval A = Bool.toThreeVal v) :
    φ.eval B = Bool.toThreeVal v :=
  (ThreeVal.eq_of_leP_of_isTwoValued (hev ▸ DomFormula.eval_mono_leP h φ)
    (Bool.isTwoValued_toThreeVal v)).symm

private theorem eq_toThreeVal_of_ne_u_of_ne_opp {x : ThreeVal} {s : Bool} (hu : x ≠ .u)
    (hopp : x ≠ Bool.toThreeVal (!s)) : x = Bool.toThreeVal s := by
  cases x <;> cases s <;>
    first | rfl | exact False.elim (hu rfl) | exact False.elim (hopp rfl)

/-- Every fact $\alpha$ whose truth sign matches its Kleene evaluation in the well-founded model
`W` of $\Phi$ in $\mathcal{O}$ admits a good justification with respect to $\Phi$ and
$\mathcal{O}$. -/
theorem hasGoodJustification_of_eval_wfModel {D : Type u} {Φ : FOIDDef} {O : TwoValStruct D}
    {W : ThreeValStruct D} (hW : IsWfModel Φ O W) {α : Fact D}
    (heval : α.form.eval W = Bool.toThreeVal α.sign) :
    HasGoodJustification Φ O α := by
  rcases hW with ⟨β, A, ⟨hA, _⟩, rfl⟩
  let ValidNode := { γ : Fact D // γ.form.eval (A β) = Bool.toThreeVal γ.sign }
  let ordStage (n : ValidNode) : Ordinal.{u} :=
    minStage (P := fun i ↦ n.1.form.eval (A i) = Bool.toThreeVal n.1.sign) n.2
  have hord_spec (n : ValidNode) :
      ordStage n ≤ β ∧ n.1.form.eval (A (ordStage n)) = Bool.toThreeVal n.1.sign :=
    minStage_spec n.2
  choose chOf hstepOf hleOf hltOf using fun n : ValidNode ↦
    exists_valid_step_of_wfInduction hA (hord_spec n).1 (hord_spec n).2
  have hvalid_child (n : ValidNode) {γ : Fact D} (hγ : γ ∈ chOf n) :
      γ.form.eval (A β) = Bool.toThreeVal γ.sign := by
    rcases hleOf n _ hγ with ⟨i, hi, hev⟩
    exact DomFormula.eval_eq_of_leP (hA.leP_of_le (hi.trans (hord_spec n).1) le_rfl) hev
  let J : Justification Φ O ValidNode :=
    { edgeSet := { p | p.2.1 ∈ chOf p.1 }, root := ⟨α, heval⟩, label := Subtype.val
      isBud := fun _ ↦ false, bud_valid := fun _ h ↦ by cases h
      step_valid := fun n _ ↦ by
        have hset : { γ | ∃ m : ValidNode, m.1 ∈ chOf n ∧ m.1 = γ } = chOf n := by
          ext γ; exact ⟨fun ⟨_, hm, h⟩ ↦ h ▸ hm, fun hγ ↦ ⟨⟨γ, hvalid_child n hγ⟩, hγ, rfl⟩⟩
        change IsJustificationStep Φ O n.1 { γ | ∃ m : ValidNode, m.1 ∈ chOf n ∧ m.1 = γ }
        rw [hset]; exact hstepOf n }
  refine ⟨ValidNode, J, rfl, fun _ ↦ rfl, fun b hb ↦ ?_⟩
  have hanti (k : ℕ) : ordStage (b (k + 1)) ≤ ordStage (b k) := by
    rcases hleOf (b k) (b (k + 1)).1 (hb.2 k) with ⟨i, hi, hev⟩
    exact (minStage_le (b (k + 1)).2 (hi.trans (hord_spec (b k)).1) hev).trans hi
  rcases antitone_ordinal_stabilizes (fun k ↦ ordStage (b k)) hanti with ⟨i₀, hi₀⟩
  refine ⟨i₀, fun k hk hatom ↦ ?_⟩
  change (b k).1.sign = false
  cases hs : (b k).1.sign
  · rfl
  · exfalso
    have heq_ord : ordStage (b (k + 1)) = ordStage (b k) :=
      (hi₀ (k + 1) (Nat.le_succ_of_le hk)).trans (hi₀ k hk).symm
    rcases hltOf (b k) hatom hs (b (k + 1)).1 (hb.2 k) with ⟨i, hi, hev⟩
    exact not_lt_of_ge (minStage_le (b (k + 1)).2 (hi.le.trans (hord_spec (b k)).1) hev)
      (lt_of_lt_of_eq hi heq_ord.symm)

private def Justification.reroot {D : Type*} {Φ : FOIDDef} {O : TwoValStruct D} {Node : Type*}
    (J : Justification Φ O Node) (r' : Node) : Justification Φ O Node :=
  ⟨J.edgeSet, r', J.label, J.isBud, J.bud_valid, J.step_valid⟩

private theorem Justification.isGood_reroot {D : Type*} {Φ : FOIDDef} {O : TwoValStruct D}
    {Node : Type*} {J : Justification Φ O Node} (hgood : J.IsGood) {r' : Node}
    (hreach : Relation.ReflTransGen J.edge J.root r') : (J.reroot r').IsGood := by
  have hstep {x y : Node} (hxy : J.edge x y) (hx : (J.reroot x).IsGood) :
      (J.reroot y).IsGood := by
    refine ⟨hx.1, fun b hb ↦ ?_⟩
    let b' : ℕ → Node := fun i ↦ match i with | 0 => x | k + 1 => b k
    have hb' : (J.reroot x).IsInfBranch b' := ⟨rfl, fun i ↦ by
      cases i with
      | zero => change J.edge x (b 0); rw [hb.1]; exact hxy
      | succ k => exact hb.2 k⟩
    rcases hx.2 b' hb' with ⟨i₀, hi₀⟩
    exact ⟨i₀, fun i hi hat ↦ hi₀ (i + 1) (Nat.le_succ_of_le hi) hat⟩
  induction hreach with | refl => exact hgood | tail _ hxy ih => exact hstep hxy ih

private theorem Justification.infBranch_of_iterate {D : Type*} {Φ : FOIDDef} {O : TwoValStruct D}
    {Node : Type*} (J : Justification Φ O Node) {P : Node → Prop} (hr : P J.root)
    (next : Subtype P → Subtype P) (hedge : ∀ x : Subtype P, J.edge x.1 (next x).1) :
    J.IsInfBranch fun i ↦ (Nat.iterate next i ⟨J.root, hr⟩).1 :=
  ⟨rfl, fun i ↦ by
    change J.edge (Nat.iterate next i ⟨J.root, hr⟩).1 (Nat.iterate next (i + 1) ⟨J.root, hr⟩).1
    rw [Function.iterate_succ_apply' next i ⟨J.root, hr⟩]; exact hedge _⟩

private theorem exists_opp_child_of_wfInduction {D : Type u} {Φ : FOIDDef} {O : TwoValStruct D}
    {β : Ordinal.{u}} {A : Ordinal.{u} → ThreeValStruct D} (hA : IsWfInduction Φ O β A)
    {α : Fact D} {children : Set (Fact D)} (hstep : IsJustificationStep Φ O α children)
    {j : Ordinal.{u}} (hj : j ≤ β)
    (hopp : α.form.eval (A j) = Bool.toThreeVal (!α.sign)) :
    ∃ γ ∈ children,
      (∃ i ≤ j, γ.form.eval (A i) = Bool.toThreeVal (!γ.sign)) ∧
      (α.IsAtomic → α.IsNegative → ∃ i < j, γ.form.eval (A i) = Bool.toThreeVal (!γ.sign)) := by
  have hexp : (A j).ExpandsContext Φ O := hA.expands j hj
  have here {γ : Fact D} (hm : γ ∈ children)
      (h : γ.form.eval (A j) = Bool.toThreeVal (!γ.sign)) (hn : ¬ α.IsAtomic) :
      ∃ δ ∈ children, (∃ i ≤ j, δ.form.eval (A i) = Bool.toThreeVal (!δ.sign)) ∧
        (α.IsAtomic → α.IsNegative → ∃ i < j, δ.form.eval (A i) = Bool.toThreeVal (!δ.sign)) :=
    ⟨γ, hm, ⟨j, le_rfl, h⟩, fun hat ↦ False.elim (hn hat)⟩
  cases hstep with
  | @paramAtom φ v hatom hnotdef hval =>
    exfalso; rw [(paramAtom_eval_eq hexp hatom hnotdef).1] at hopp
    cases v <;> [exact Bool.false_ne_true (hval.mp hopp);
      (have ht : φ.eval O.toThreeValStruct = .t := hval.mpr rfl; rw [ht] at hopp; cases hopp)]
  | @defAtomTrue P ss ψ hP hder =>
    have hf_at : (A j).evalAtom ⟨P, fun k ↦ (ss k).eval O.interpFunc⟩ = .f := by
      change (A j).interpPred P (fun k ↦ (ss k).eval O.interpFunc) = .f; rw [← hexp.2.1]; exact hopp
    have hall := (evalMergedBody_eq_f_iff_justDerives hexp).mp
      (hA.evalMergedBody_eq_f_of_evalAtom_eq_f hP hj hf_at)
    exact ⟨⟨ψ, true⟩, Set.mem_singleton _, ⟨j, le_rfl, hall ψ hder⟩, fun _ hneg ↦ by cases hneg⟩
  | @defAtomFalse P ss hP =>
    have ht_at : (A j).evalAtom ⟨P, fun k ↦ (ss k).eval O.interpFunc⟩ = .t := by
      change (A j).interpPred P (fun k ↦ (ss k).eval O.interpFunc) = .t; rw [← hexp.2.1]; exact hopp
    rcases hA.exists_lt_evalMergedBody_eq_t_of_evalAtom_eq_t hP hj ht_at with ⟨i, hij, _, _, hm_t⟩
    rcases (evalMergedBody_eq_t_iff_justDerives (hA.expands i (hij.le.trans hj))).mp hm_t with
      ⟨ψ, hder, hψt⟩
    exact ⟨⟨ψ, false⟩, ⟨ψ, hder, rfl⟩, ⟨i, hij.le, hψt⟩, fun _ _ ↦ ⟨i, hij, hψt⟩⟩
  | negTrue φ => exact here (Set.mem_singleton _) (eval_neg_eq_toThreeVal.mp hopp) id
  | negFalse φ => exact here (Set.mem_singleton _) (eval_neg_eq_toThreeVal.mp hopp) id
  | conjTrue φ ψ =>
    rcases eval_conj_eq_f_iff.mp hopp with hφ | hψ <;>
      [exact here (Or.inl rfl) hφ id; exact here (Or.inr (Set.mem_singleton _)) hψ id]
  | conjFalseLeft φ ψ => exact here (Set.mem_singleton _) (eval_conj_eq_t_iff.mp hopp).1 id
  | conjFalseRight φ ψ => exact here (Set.mem_singleton _) (eval_conj_eq_t_iff.mp hopp).2 id
  | disjTrueLeft φ ψ => exact here (Set.mem_singleton _) (eval_disj_eq_f_iff.mp hopp).1 id
  | disjTrueRight φ ψ => exact here (Set.mem_singleton _) (eval_disj_eq_f_iff.mp hopp).2 id
  | disjFalse φ ψ =>
    rcases eval_disj_eq_t_iff.mp hopp with hφ | hψ <;>
      [exact here (Or.inl rfl) hφ id; exact here (Or.inr (Set.mem_singleton _)) hψ id]
  | impTrueLeft φ ψ => exact here (Set.mem_singleton _) (eval_imp_eq_f_iff.mp hopp).1 id
  | impTrueRight φ ψ => exact here (Set.mem_singleton _) (eval_imp_eq_f_iff.mp hopp).2 id
  | impFalse φ ψ =>
    rcases eval_imp_eq_t_iff.mp hopp with hφ | hψ <;>
      [exact here (Or.inl rfl) hφ id; exact here (Or.inr (Set.mem_singleton _)) hψ id]
  | allTrue x φ =>
    rcases eval_all_eq_f_iff.mp hopp with ⟨a, ha⟩; exact here ⟨a, rfl⟩ ha id
  | allFalse x φ a => exact here (Set.mem_singleton _) (eval_all_eq_t_iff.mp hopp a) id
  | exTrue x φ a => exact here (Set.mem_singleton _) (eval_ex_eq_f_iff.mp hopp a) id
  | exFalse x φ =>
    rcases eval_ex_eq_t_iff.mp hopp with ⟨a, ha⟩; exact here ⟨a, rfl⟩ ha id

private theorem eval_ne_opp_of_isGood {D : Type u} {Φ : FOIDDef} {O : TwoValStruct D}
    {β : Ordinal.{u}} {A : Ordinal.{u} → ThreeValStruct D} (hA : IsWfInduction Φ O β A)
    {Node : Type*} {J : Justification Φ O Node} (hgood : J.IsGood) :
    (J.label J.root).form.eval (A β) ≠ Bool.toThreeVal (!(J.label J.root).sign) := by
  intro hopp_root
  let Opp (n : Node) : Prop := (J.label n).form.eval (A β) = Bool.toThreeVal (!(J.label n).sign)
  let ordStage (n : Subtype Opp) : Ordinal.{u} :=
    minStage (P := fun i ↦ (J.label n.1).form.eval (A i) = Bool.toThreeVal (!(J.label n.1).sign))
      n.2
  have hord_spec : ∀ n : Subtype Opp, ordStage n ≤ β ∧
      (J.label n.1).form.eval (A (ordStage n)) = Bool.toThreeVal (!(J.label n.1).sign) :=
    fun n ↦ minStage_spec n.2
  have hnext : ∀ n : Subtype Opp, ∃ m : Subtype Opp,
      J.edge n.1 m.1 ∧ ordStage m ≤ ordStage n ∧
      ((J.label n.1).IsAtomic → (J.label n.1).IsNegative → ordStage m < ordStage n) := fun n ↦ by
    rcases exists_opp_child_of_wfInduction hA (J.step_valid n.1 (hgood.1 n.1))
      (hord_spec n).1 (hord_spec n).2 with ⟨_, ⟨m, hnm, rfl⟩, ⟨i, hi, hev⟩, hstrict⟩
    let m' : Subtype Opp :=
      ⟨m, DomFormula.eval_eq_of_leP (hA.leP_of_le (hi.trans (hord_spec n).1) le_rfl) hev⟩
    refine ⟨m', hnm, (minStage_le m'.2 (hi.trans (hord_spec n).1) hev).trans hi, fun hat hneg ↦ ?_⟩
    rcases hstrict hat hneg with ⟨i', hi'lt, hev'⟩
    exact lt_of_le_of_lt (minStage_le m'.2 (hi'lt.le.trans (hord_spec n).1) hev') hi'lt
  choose nextNode hnext_edge hnext_le hnext_lt using hnext
  let seq : ℕ → Subtype Opp := fun k ↦ Nat.iterate nextNode k ⟨J.root, hopp_root⟩
  have hb := J.infBranch_of_iterate hopp_root nextNode hnext_edge
  have hanti : ∀ k : ℕ, ordStage (seq (k + 1)) ≤ ordStage (seq k) := fun k ↦ by
    change ordStage (Nat.iterate nextNode (k + 1) ⟨J.root, hopp_root⟩) ≤ _
    rw [Function.iterate_succ_apply']; exact hnext_le (seq k)
  rcases antitone_ordinal_stabilizes (fun k ↦ ordStage (seq k)) hanti with ⟨i₀, hi₀⟩
  rcases hgood.2 _ hb with ⟨i₁, hi₁⟩
  rcases J.infBranch_infinitely_many_atomic hgood.1 hb (max i₀ i₁) with ⟨k, hk, hatk⟩
  have hk0 : i₀ ≤ k := (le_max_left i₀ i₁).trans hk
  have hlt : ordStage (seq (k + 1)) < ordStage (seq k) := by
    change ordStage (Nat.iterate nextNode (k + 1) ⟨J.root, hopp_root⟩) < _
    rw [Function.iterate_succ_apply']
    exact hnext_lt (seq k) hatk (hi₁ k ((le_max_right i₀ i₁).trans hk) hatk)
  exact lt_irrefl _ (lt_of_eq_of_lt
    ((hi₀ k hk0).trans (hi₀ (k + 1) (Nat.le_succ_of_le hk0)).symm) hlt)

private theorem compound_eval_of_children_eval {D : Type*} {Φ : FOIDDef} {O : TwoValStruct D}
    {M : ThreeValStruct D} {α : Fact D} {children : Set (Fact D)}
    (hstep : IsJustificationStep Φ O α children) (hnot_at : ¬ α.IsAtomic)
    (hch : ∀ γ ∈ children, γ.form.eval M = Bool.toThreeVal γ.sign) :
    α.form.eval M = Bool.toThreeVal α.sign := by
  cases hstep with
  | paramAtom hat _ _ => exact False.elim (hnot_at hat)
  | defAtomTrue _ _ | defAtomFalse _ => exact False.elim (hnot_at trivial)
  | negTrue φ => rw [DomFormula.eval_neg_eq, hch ⟨φ, false⟩ (Set.mem_singleton _)]; rfl
  | negFalse φ => rw [DomFormula.eval_neg_eq, hch ⟨φ, true⟩ (Set.mem_singleton _)]; rfl
  | conjTrue φ ψ =>
    exact eval_conj_eq_t_iff.mpr
      ⟨hch ⟨φ, true⟩ (Or.inl rfl), hch ⟨ψ, true⟩ (Or.inr (Set.mem_singleton _))⟩
  | conjFalseLeft φ ψ => exact eval_conj_eq_f_iff.mpr (Or.inl (hch _ (Set.mem_singleton _)))
  | conjFalseRight φ ψ => exact eval_conj_eq_f_iff.mpr (Or.inr (hch _ (Set.mem_singleton _)))
  | disjTrueLeft φ ψ => exact eval_disj_eq_t_iff.mpr (Or.inl (hch _ (Set.mem_singleton _)))
  | disjTrueRight φ ψ => exact eval_disj_eq_t_iff.mpr (Or.inr (hch _ (Set.mem_singleton _)))
  | disjFalse φ ψ =>
    exact eval_disj_eq_f_iff.mpr
      ⟨hch ⟨φ, false⟩ (Or.inl rfl), hch ⟨ψ, false⟩ (Or.inr (Set.mem_singleton _))⟩
  | impTrueLeft φ ψ => exact eval_imp_eq_t_iff.mpr (Or.inl (hch _ (Set.mem_singleton _)))
  | impTrueRight φ ψ => exact eval_imp_eq_t_iff.mpr (Or.inr (hch _ (Set.mem_singleton _)))
  | impFalse φ ψ =>
    exact eval_imp_eq_f_iff.mpr
      ⟨hch ⟨φ, true⟩ (Or.inl rfl), hch ⟨ψ, false⟩ (Or.inr (Set.mem_singleton _))⟩
  | allTrue x φ => exact eval_all_eq_t_iff.mpr fun a ↦ hch _ ⟨a, rfl⟩
  | allFalse x φ a => exact eval_all_eq_f_iff.mpr ⟨a, hch _ (Set.mem_singleton _)⟩
  | exTrue x φ a => exact eval_ex_eq_t_iff.mpr ⟨a, hch _ (Set.mem_singleton _)⟩
  | exFalse x φ => exact eval_ex_eq_f_iff.mpr fun a ↦ hch _ ⟨a, rfl⟩

private theorem terminal_eval_of_children_eval {D : Type u} {Φ : FOIDDef} {O : TwoValStruct D}
    {β : Ordinal.{u}} {A : Ordinal.{u} → ThreeValStruct D}
    (hterm : IsTerminalWfInduction Φ O β A)
    {α : Fact D} {children : Set (Fact D)} (hstep : IsJustificationStep Φ O α children)
    (hch : ∀ γ ∈ children, γ.form.eval (A β) = Bool.toThreeVal γ.sign) :
    α.form.eval (A β) ≠ .u := by
  have hexp : (A β).ExpandsContext Φ O := hterm.1.expands β le_rfl
  by_cases hat : α.IsAtomic
  · cases hstep with
    | paramAtom hatom hnotdef _ =>
      rcases paramAtom_eval_eq hexp hatom hnotdef with ⟨heq, htwo⟩; rw [heq]; exact htwo
    | @defAtomTrue P ss ψ hP hder =>
      have hm_t := (evalMergedBody_eq_t_iff_justDerives hexp).mpr
        ⟨ψ, hder, hch ⟨ψ, true⟩ (Set.mem_singleton _)⟩
      have hfix := hterm.evalMergedBody_eq_evalAtom
        (atA := ⟨P, fun k ↦ (ss k).eval O.interpFunc⟩) hP
      rw [hm_t] at hfix; rw [DomFormula.eval_atom_eq, hexp.2.1]
      change (A β).evalAtom ⟨P, fun k ↦ (ss k).eval O.interpFunc⟩ ≠ .u
      rw [← hfix]; exact ThreeVal.isTwoValued_t
    | @defAtomFalse P ss hP =>
      have hm_f := (evalMergedBody_eq_f_iff_justDerives hexp).mpr
        fun ψ hder ↦ hch ⟨ψ, false⟩ ⟨ψ, hder, rfl⟩
      have hfix := hterm.evalMergedBody_eq_evalAtom
        (atA := ⟨P, fun k ↦ (ss k).eval O.interpFunc⟩) hP
      rw [hm_f] at hfix; rw [DomFormula.eval_atom_eq, hexp.2.1]
      change (A β).evalAtom ⟨P, fun k ↦ (ss k).eval O.interpFunc⟩ ≠ .u
      rw [← hfix]; exact ThreeVal.isTwoValued_f
    | negTrue _ | negFalse _ | conjTrue _ _ | conjFalseLeft _ _ | conjFalseRight _ _
    | disjTrueLeft _ _ | disjTrueRight _ _ | disjFalse _ _ | impTrueLeft _ _
    | impTrueRight _ _ | impFalse _ _ | allTrue _ _ | allFalse _ _ _ | exTrue _ _ _
    | exFalse _ _ => exact False.elim hat
  · rw [compound_eval_of_children_eval hstep hat hch]; exact Bool.isTwoValued_toThreeVal _

private theorem IsJustificationStep.defAtomFalse_inv {D : Type*} {Φ : FOIDDef}
    {O : TwoValStruct D} {α : Fact D} {children : Set (Fact D)}
    (hstep : IsJustificationStep Φ O α children) (hat : α.IsAtomic) (hsign : α.sign = false)
    {M : ThreeValStruct D} (hexp : M.ExpandsContext Φ O) (hu : α.form.eval M = .u) :
    ∃ (R : PredSym) (ss : Fin R.arity → DomTerm D),
      R ∈ Φ.defPreds ∧ α = ⟨.atom R ss, false⟩ ∧
      children = { γ | ∃ ψ, JustDerives Φ O ψ R ss ∧ γ = ⟨ψ, false⟩ } := by
  cases hstep with
  | paramAtom hatom hnotdef _ =>
    rcases paramAtom_eval_eq hexp hatom hnotdef with ⟨heq, htwo⟩
    exact False.elim (htwo (heq ▸ hu))
  | defAtomTrue _ _ => cases hsign
  | @defAtomFalse R ss hR => exact ⟨R, ss, hR, rfl, rfl⟩
  | negTrue _ | negFalse _ | conjTrue _ _ | conjFalseLeft _ _ | conjFalseRight _ _
  | disjTrueLeft _ _ | disjTrueRight _ _ | disjFalse _ _ | impTrueLeft _ _
  | impTrueRight _ _ | impFalse _ _ | allTrue _ _ | allFalse _ _ _ | exTrue _ _ _
  | exFalse _ _ => exact False.elim hat

private inductive CanReachIn {Node : Type*} (R : Node → Node → Prop) (P : Node → Prop) :
    ℕ → Node → Prop
  | zero {n : Node} (hn : P n) : CanReachIn R P 0 n
  | succ {k : ℕ} {n m : Node} (hnm : R n m) (hm : CanReachIn R P k m) :
      CanReachIn R P (k + 1) n

private theorem canReachIn_of_reflTransGen {Node : Type*} {R : Node → Node → Prop}
    {P : Node → Prop} {n p : Node} (hnp : Relation.ReflTransGen R n p) (hp : P p) :
    ∃ k : ℕ, CanReachIn R P k n := by
  induction hnp using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, .zero hp⟩
  | head hab _ ih => rcases ih with ⟨k, hk⟩; exact ⟨k + 1, .succ hab hk⟩

private theorem exists_unpolluted_node_of_isGood {D : Type*} {Φ : FOIDDef} {O : TwoValStruct D}
    {Node : Type*} {J : Justification Φ O Node} (hgood : J.IsGood)
    {IsSu : Node → Prop} (hroot_Su : IsSu J.root)
    (hchild_Su : ∀ n : Node, IsSu n → ∃ m : Node, IsSu m ∧ J.edge n m) :
    ∃ n₀ : Node, IsSu n₀ ∧ ∀ p : Node,
      Relation.ReflTransGen (fun n m ↦ IsSu n ∧ IsSu m ∧ J.edge n m) n₀ p →
      ¬ (IsSu p ∧ (J.label p).IsAtomic ∧ (J.label p).IsPositive) := by
  let edgeSu (n m : Node) : Prop := IsSu n ∧ IsSu m ∧ J.edge n m
  let IsPosAtomSu (n : Node) : Prop :=
    IsSu n ∧ (J.label n).IsAtomic ∧ (J.label n).IsPositive
  by_contra hall; push Not at hall
  have hex_dist : ∀ n : Subtype IsSu, ∃ k : ℕ, CanReachIn edgeSu IsPosAtomSu k n.1 := fun n ↦ by
    rcases hall n.1 n.2 with ⟨p, hnp, hp⟩; exact canReachIn_of_reflTransGen hnp hp
  classical
  let dist (n : Subtype IsSu) : ℕ := Nat.find (hex_dist n)
  have hstep_pos : ∀ n : Subtype IsSu, ∃ m : Subtype IsSu,
      J.edge n.1 m.1 ∧ (dist n = 0 ∧ IsPosAtomSu n.1 ∨ dist m < dist n) := fun n ↦ by
    have hspec : CanReachIn edgeSu IsPosAtomSu (dist n) n.1 := Nat.find_spec (hex_dist n)
    cases hd : dist n with
    | zero =>
      rw [hd] at hspec; cases hspec with
      | zero hpos =>
        rcases hchild_Su n.1 n.2 with ⟨m, hmSu, hnm⟩
        exact ⟨⟨m, hmSu⟩, hnm, Or.inl ⟨rfl, hpos⟩⟩
    | succ k =>
      rw [hd] at hspec; cases hspec with
      | succ hnm hmk =>
        let m' : Subtype IsSu := ⟨_, hnm.2.1⟩
        exact ⟨m', hnm.2.2, Or.inr (Nat.lt_succ_of_le (Nat.find_min' (hex_dist m') hmk))⟩
  choose nextPos hnextPos_edge hnextPos_prop using hstep_pos
  let seq : ℕ → Subtype IsSu := fun i ↦ Nat.iterate nextPos i ⟨J.root, hroot_Su⟩
  have hb := J.infBranch_of_iterate hroot_Su nextPos hnextPos_edge
  have hvisit : ∀ (d : ℕ) (k : ℕ), dist (seq k) = d → ∃ i ≥ k, IsPosAtomSu (seq i).1 := by
    intro d; induction d using Nat.strong_induction_on with | ind d ih =>
    intro k hdk
    rcases hnextPos_prop (seq k) with ⟨_, hpos⟩ | hlt
    · exact ⟨k, le_rfl, hpos⟩
    · rw [hdk] at hlt
      have hlt' : dist (seq (k + 1)) < d := by
        change dist (Nat.iterate nextPos (k + 1) ⟨J.root, hroot_Su⟩) < d
        rwa [Function.iterate_succ_apply']
      rcases ih _ hlt' (k + 1) rfl with ⟨i, hi, hipos⟩
      exact ⟨i, Nat.le_of_succ_le hi, hipos⟩
  rcases hgood.2 _ hb with ⟨i₀, hi₀⟩
  rcases hvisit (dist (seq i₀)) i₀ rfl with ⟨i, hi, _, hat, hpos⟩
  exact Bool.noConfusion (hpos.symm.trans (hi₀ i hi hat))

private theorem unpolluted_refinement_of_closed {D : Type u} {Φ : FOIDDef} {O : TwoValStruct D}
    {W : ThreeValStruct D} (hexp : W.ExpandsContext Φ O)
    {Node : Type*} {J : Justification Φ O Node} (hgood : J.IsGood)
    (hno_opp_reach : ∀ {n : Node}, Relation.ReflTransGen J.edge J.root n →
      (J.label n).form.eval W ≠ Bool.toThreeVal (!(J.label n).sign))
    {IsClosed : Node → Prop}
    (hClosed_reach : ∀ {n : Node}, IsClosed n → Relation.ReflTransGen J.edge J.root n)
    (hClosed_u : ∀ {n : Node}, IsClosed n → (J.label n).form.eval W = .u)
    (hClosed_step : ∀ {n m : Node}, IsClosed n → J.edge n m →
      (J.label m).form.eval W = .u → IsClosed m)
    (hClosed_atom_inv : ∀ {n : Node}, IsClosed n → (J.label n).IsAtomic →
      ∃ (R : PredSym) (ss : Fin R.arity → DomTerm D),
        R ∈ Φ.defPreds ∧ J.label n = ⟨.atom R ss, false⟩ ∧
        { γ | ∃ m, J.edge n m ∧ J.label m = γ } =
          { γ | ∃ ψ, JustDerives Φ O ψ R ss ∧ γ = ⟨ψ, false⟩ })
    (hex_atom : ∃ n : Node, IsClosed n ∧ (J.label n).IsAtomic) :
    ∃ W' : ThreeValStruct D, IsRefinement Φ W W' := by
  let UJ : Set (DomainAtom D) :=
    { atA | ∃ (n : Node) (R : PredSym) (ss : Fin R.arity → DomTerm D),
        IsClosed n ∧ J.label n = ⟨.atom R ss, false⟩ ∧
        atA = ⟨R, fun k ↦ (ss k).eval O.interpFunc⟩ }
  have hUJ_ne : UJ.Nonempty := by
    rcases hex_atom with ⟨n₁, hn₁, hat₁⟩
    rcases hClosed_atom_inv hn₁ hat₁ with ⟨R, ss, _, hlbl, _⟩
    exact ⟨⟨R, fun k ↦ (ss k).eval O.interpFunc⟩, n₁, R, ss, hn₁, hlbl, rfl⟩
  have hUJ_u : ∀ atA ∈ UJ, W.evalAtom atA = .u := by
    rintro _ ⟨n, R, ss, hn, hlbl, rfl⟩
    have hun := hClosed_u hn; rw [hlbl, DomFormula.eval_atom_eq, hexp.2.1] at hun; exact hun
  have hUJ_def : UJ ⊆ domainAtomsOf Φ.defPreds := by
    rintro _ ⟨n, R, ss, hn, hlbl, rfl⟩; by_contra hnotdef
    have hWu : W.interpPred R (fun k ↦ (ss k).eval O.interpFunc) = .u :=
      hUJ_u _ ⟨n, R, ss, hn, hlbl, rfl⟩
    rw [hexp.2.2 R hnotdef] at hWu; exact Bool.isTwoValued_toThreeVal _ hWu
  let W' : ThreeValStruct D := W.setAtoms UJ .f
  have hWleP : W.leP W' := by
    refine ThreeValStruct.leP_iff.mpr ⟨rfl, rfl, fun P args ↦ ?_⟩
    rw [ThreeValStruct.setAtoms_interpPred]
    split_ifs with hm
    · rw [show W.interpPred P args = W.evalAtom ⟨P, args⟩ from rfl, hUJ_u ⟨P, args⟩ hm]
      exact ThreeVal.u_leP .f
    · exact ThreeVal.leP_refl _
  have heval_Closed : ∀ (c : ℕ) (m : Node), IsClosed m → (J.label m).form.complexity = c →
      (J.label m).form.eval W' = Bool.toThreeVal (J.label m).sign := by
    intro c; induction c using Nat.strong_induction_on with | ind c ih =>
    intro m hm hc
    by_cases hatm : (J.label m).IsAtomic
    · rcases hClosed_atom_inv hm hatm with ⟨R, ss, _, hlbl, _⟩; rw [hlbl]
      have hmem_UJ : (⟨R, fun k ↦ (ss k).eval O.interpFunc⟩ : DomainAtom D) ∈ UJ :=
        ⟨m, R, ss, hm, hlbl, rfl⟩
      rw [DomFormula.eval_atom_eq, ThreeValStruct.setAtoms_interpFunc, hexp.2.1,
        ThreeValStruct.setAtoms_interpPred]
      classical exact ite_eq_left hmem_UJ
    · have hstep := J.step_valid m (hgood.1 m)
      refine compound_eval_of_children_eval hstep hatm (fun γ hγ ↦ ?_)
      rcases hγ with ⟨k, hmk, rfl⟩
      by_cases hvk : (J.label k).form.eval W = .u
      · have hlt := hstep.complexity_lt_of_not_isAtomic hatm ⟨k, hmk, rfl⟩
        rw [hc] at hlt; exact ih _ hlt k (hClosed_step hm hmk hvk) rfl
      · exact DomFormula.eval_eq_of_leP hWleP
          (eq_toThreeVal_of_ne_u_of_ne_opp hvk (hno_opp_reach ((hClosed_reach hm).tail hmk)))
  refine ⟨W', UJ, hUJ_ne, hUJ_def, hUJ_u, Or.inr ⟨rfl, ?_⟩⟩
  rintro _ ⟨n, R, ss, hn, hlbl, rfl⟩
  have hatn : (J.label n).IsAtomic := by rw [hlbl]; trivial
  rcases hClosed_atom_inv hn hatn with ⟨_, _, _, hlbl', hchildren_eq⟩
  cases hlbl.symm.trans hlbl'
  have hexpW' : W'.ExpandsContext Φ O := ⟨hexp.1, hexp.2.1, fun P hP args ↦ by
    rw [ThreeValStruct.setAtoms_interpPred]
    split_ifs with hm <;> [exact False.elim (hP (hUJ_def hm)); exact hexp.2.2 P hP args]⟩
  refine (evalMergedBody_eq_f_iff_justDerives hexpW').mpr fun ψ hder ↦ ?_
  have hmem_ch : (⟨ψ, false⟩ : Fact D) ∈ { γ | ∃ m, J.edge n m ∧ J.label m = γ } := by
    rw [hchildren_eq]; exact ⟨ψ, hder, rfl⟩
  rcases hmem_ch with ⟨m, hnm, hlbl_m⟩
  have hsign_m : (J.label m).sign = false := congrArg Fact.sign hlbl_m
  have hform_m : ψ = (J.label m).form := (congrArg Fact.form hlbl_m).symm
  rw [hform_m]
  by_cases hvm : (J.label m).form.eval W = .u
  · have hev := heval_Closed (J.label m).form.complexity m (hClosed_step hn hnm hvm) rfl
    rwa [hsign_m] at hev
  · have hev := DomFormula.eval_eq_of_leP hWleP
      (eq_toThreeVal_of_ne_u_of_ne_opp hvm (hno_opp_reach ((hClosed_reach hn).tail hnm)))
    rwa [hsign_m] at hev

private theorem eval_ne_u_of_isGood {D : Type u} {Φ : FOIDDef} {O : TwoValStruct D}
    {β : Ordinal.{u}} {A : Ordinal.{u} → ThreeValStruct D}
    (hterm : IsTerminalWfInduction Φ O β A)
    {Node : Type*} {J : Justification Φ O Node} (hgood : J.IsGood) :
    (J.label J.root).form.eval (A β) ≠ .u := by
  intro hu_root
  let W := A β
  have hexp : W.ExpandsContext Φ O := hterm.1.expands β le_rfl
  let IsSu (n : Node) : Prop :=
    Relation.ReflTransGen J.edge J.root n ∧ (J.label n).form.eval W = .u
  have hno_opp_reach : ∀ {n : Node}, Relation.ReflTransGen J.edge J.root n →
      (J.label n).form.eval W ≠ Bool.toThreeVal (!(J.label n).sign) := fun hreach ↦
    eval_ne_opp_of_isGood hterm.1 (J.isGood_reroot hgood hreach)
  have hchild_Su : ∀ n : Node, IsSu n → ∃ m : Node, IsSu m ∧ J.edge n m := by
    intro n ⟨hreach_n, hun⟩; by_contra hnone; push Not at hnone
    refine terminal_eval_of_children_eval hterm (J.step_valid n (hgood.1 n)) (fun γ hγ ↦ ?_) hun
    rcases hγ with ⟨m, hnm, rfl⟩
    exact eq_toThreeVal_of_ne_u_of_ne_opp (fun hum ↦ hnone m ⟨hreach_n.tail hnm, hum⟩ hnm)
      (hno_opp_reach (hreach_n.tail hnm))
  rcases exists_unpolluted_node_of_isGood hgood ⟨.refl, hu_root⟩ hchild_Su with
    ⟨n₀, hn₀Su, hno_pos⟩
  let IsClosed (n : Node) : Prop :=
    Relation.ReflTransGen (fun x y ↦ IsSu x ∧ IsSu y ∧ J.edge x y) n₀ n
  have hClosed_sub : ∀ {n : Node}, IsClosed n → IsSu n := fun hn ↦ by
    induction hn with | refl => exact hn₀Su | tail _ hxy _ => exact hxy.2.1
  have hex_atom : ∃ n : Node, IsClosed n ∧ (J.label n).IsAtomic := by
    have hnextC : ∀ x : Subtype IsClosed, ∃ y : Subtype IsClosed, J.edge x.1 y.1 := fun x ↦ by
      rcases hchild_Su x.1 (hClosed_sub x.2) with ⟨y, hySu, hxy⟩
      exact ⟨⟨y, x.2.tail ⟨hClosed_sub x.2, hySu, hxy⟩⟩, hxy⟩
    choose nextC hnextC_edge using hnextC
    have hbC := (J.reroot n₀).infBranch_of_iterate (P := IsClosed) .refl nextC hnextC_edge
    rcases (J.reroot n₀).infBranch_infinitely_many_atomic
      (J.isGood_reroot hgood hn₀Su.1).1 hbC 0 with ⟨i, _, hati⟩
    exact ⟨(Nat.iterate nextC i ⟨n₀, .refl⟩).1, (Nat.iterate nextC i ⟨n₀, .refl⟩).2, hati⟩
  exact hterm.2 (unpolluted_refinement_of_closed hexp hgood hno_opp_reach
    (fun hn ↦ (hClosed_sub hn).1) (fun hn ↦ (hClosed_sub hn).2)
    (fun hn hnm hum ↦ hn.tail ⟨hClosed_sub hn, ⟨(hClosed_sub hn).1.tail hnm, hum⟩, hnm⟩)
    (fun {n} hn hat ↦ by
      have hnSu := hClosed_sub hn
      have hsign : (J.label n).sign = false := by
        cases hs : (J.label n).sign <;> [rfl; exact False.elim (hno_pos n hn ⟨hnSu, hat, hs⟩)]
      exact (J.step_valid n (hgood.1 n)).defAtomFalse_inv hat hsign hexp hnSu.2)
    hex_atom)

/-- Any fact admitting a good justification with respect to $\Phi$ and $\mathcal{O}$ evaluates in
the well-founded model `W` of $\Phi$ in $\mathcal{O}$ to its Boolean sign. -/
theorem eval_wfModel_of_hasGoodJustification {D : Type u} {Φ : FOIDDef} {O : TwoValStruct D}
    {W : ThreeValStruct D} (hW : IsWfModel Φ O W) {α : Fact D}
    (hjust : HasGoodJustification Φ O α) : α.form.eval W = Bool.toThreeVal α.sign := by
  rcases hW with ⟨β, A, hterm, rfl⟩
  rcases hjust with ⟨Node, J, hroot, hgood⟩
  have hno_opp := eval_ne_opp_of_isGood hterm.1 hgood
  have hno_u := eval_ne_u_of_isGood hterm hgood
  rw [hroot] at hno_opp hno_u
  exact eq_toThreeVal_of_ne_u_of_ne_opp hno_u hno_opp

/-- Fact-level justification characterization of the well-founded model `W` of $\Phi$ in
$\mathcal{O}$. -/
theorem hasGoodJustification_iff_eval_wfModel {D : Type u} {Φ : FOIDDef} {O : TwoValStruct D}
    {W : ThreeValStruct D} (hW : IsWfModel Φ O W) (α : Fact D) :
    HasGoodJustification Φ O α ↔ α.form.eval W = Bool.toThreeVal α.sign :=
  ⟨eval_wfModel_of_hasGoodJustification hW, hasGoodJustification_of_eval_wfModel hW⟩

/-- If every defined domain atom of $\Phi$ has a good justification matching its truth value in a
two-valued structure $\mathcal{I}$, then $\mathcal{I} \models_{\mathrm{wf}} \Phi$. -/
theorem modelsWfDef_of_hasGoodJustification {D : Type u} {Φ : FOIDDef} {I : TwoValStruct D}
    (h : ∀ P ∈ Φ.defPreds, ∀ args : Fin P.arity → D,
      HasGoodJustification Φ I
        ⟨.atom P fun i ↦ .const (args i), I.interpPred P args⟩) :
    I.ModelsWfDef Φ := by
  rcases exists_terminalWfInduction Φ I with ⟨β, A, hterm⟩
  have hW : IsWfModel Φ I (A β) := ⟨β, A, hterm, rfl⟩
  have hexp : (A β).ExpandsContext Φ I := hterm.1.expands β le_rfl
  refine ⟨β, A, hterm, ?_⟩
  ext P args
  · rw [TwoValStruct.toThreeValStruct_voc, hexp.1]
  · rw [TwoValStruct.toThreeValStruct_interpFunc, hexp.2.1]
  · rw [TwoValStruct.toThreeValStruct_interpPred]
    by_cases hP : P ∈ Φ.defPreds
    · exact (eval_wfModel_of_hasGoodJustification hW (h P hP args)).symm
    · exact (hexp.2.2 P hP args).symm

/-- Characterization of two-valued well-founded satisfaction
$\mathcal{I} \models_{\mathrm{wf}} \Phi$ via good justifications of defined domain atoms
(`prop:wf-sem-just`, `app-justifications.tex` line 152). -/
theorem prop_wf_sem_just {D : Type u} (Φ : FOIDDef) (I : TwoValStruct D) :
    I.ModelsWfDef Φ ↔
      ∀ P ∈ Φ.defPreds, ∀ args : Fin P.arity → D,
        HasGoodJustification Φ I
          ⟨.atom P fun i ↦ .const (args i), I.interpPred P args⟩ :=
  ⟨fun hmod _ _ _ ↦ hasGoodJustification_of_eval_wfModel hmod rfl,
    modelsWfDef_of_hasGoodJustification⟩

end Papers.arxiv_2609_26337
