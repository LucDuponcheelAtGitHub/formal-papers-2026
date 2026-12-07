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
import Mathlib.Data.Finset.Prod
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Generic Calculus Instance and Soundness of Infinitary and Cyclic Calculi

This module proves soundness of Brotherston's generic infinitary calculus $\mathrm{SC}^\infty$,
instantiates $\mathrm{SC}_{\mathrm{FO(ID)}}^\infty$ as an instance of $\mathrm{SC}^\infty$, and
derives soundness of both the infinitary sequent calculus $\mathrm{SC}_{\mathrm{FO(ID)}}^\infty$
and the cyclic sequent calculus $\mathrm{SC}_{\mathrm{FO(ID)}}^\circlearrowleft$ with respect to
the well-founded semantics of $\mathrm{FO(ID)}$. It also formalizes the characterization of
empty-sequent validity via strict three-valuedness (non-totality) and records a counterexample to
unindexed set-sequent derivations in which distinct rule branches collapse to the same sequent.

## Main declarations

- `Papers.arxiv_2609_26337.GenTraceCriteria.soundness`: Soundness of any generic infinitary
  calculus $\mathrm{SC}^\infty$ equipped with trace criteria (`GenTraceCriteria`).
- `Papers.arxiv_2609_26337.foidOtf`: Ordinal trace function $\sigma((\Phi, \varphi), \mathcal{I})$
  measuring the earliest stage at which $\varphi$ becomes two-valued along a well-founded induction
  of $\Phi$ in $\mathcal{I}$.
- `Papers.arxiv_2609_26337.RuleApp.countermodel_step_descent`: Local countermodel preservation
  and ordinal descent across all twenty inference-rule constructors of `RuleApp`.
- `Papers.arxiv_2609_26337.foidGenericLogic`, `Papers.arxiv_2609_26337.IsFOIDAdmissible`,
  `Papers.arxiv_2609_26337.foidGenTraceCriteria`,
  `Papers.arxiv_2609_26337.prop_instance_generic_inf_calculus`: Instantiation of
  $\mathrm{SC}_{\mathrm{FO(ID)}}^\infty$ in Brotherston's generic infinitary framework.
- `Papers.arxiv_2609_26337.InfDerivation.modelsWf_of_isInfProofOf`,
  `Papers.arxiv_2609_26337.thm_soundness_inf`,
  `Papers.arxiv_2609_26337.thm_soundness_cyc`,
  `Papers.arxiv_2609_26337.thm_soundness`: Soundness of $\mathrm{SC}_{\mathrm{FO(ID)}}^\infty$
  and $\mathrm{SC}_{\mathrm{FO(ID)}}^\circlearrowleft$.
- `Papers.arxiv_2609_26337.emptySequent_isWfValid_iff_not_modelsWfDef`,
  `Papers.arxiv_2609_26337.not_isTotalInContext_of_emptySequent_isWfValid`: Semantic
  characterization of $\Phi \vdash \emptyset$ via absence of two-valued models and non-totality.
- `Papers.arxiv_2609_26337.UnindexedSetInfDerivation`,
  `Papers.arxiv_2609_26337.unindexed_set_sequent_soundness_counterexample`: Counterexample
  showing that unindexed set-sequent derivations without premise-indexed rule applications allow
  infinite progressing proofs of invalid positive sequents.

## Source correspondence

- `generic-calculus.tex`: Section 5, Theorem 5.1.
- `cyclic-proofs.tex`: lines 34–37 (empty-sequent non-totality).
- `app-generic-calculuc.tex`: Appendix B, Definition B.1, Proposition B.2.

## Formalization notes

In `arXiv:2609.26337v1` (`infinite-proofs.tex` Definitions 3.1 and 3.2,
`app-generic-calculuc.tex` Proposition B.2), sequents have finite sets
$\Gamma, \Delta$ while derivations label nodes only by rule tags in $\mathrm{SCFORule}$ and equate
child labels with the set of premise sequents. When distinct rule premises absorb into $\Gamma$ or
$\Delta$ to yield the same sequent, a trace can progress along one rule branch while the
countermodel descends along another (`unindexed_set_sequent_soundness_counterexample`). Indexing
edges by `PremTag` and nodes by concrete `RuleApp` instances (`InfDerivation`) restores soundness
(`thm_soundness`) and the generic calculus equivalence (`prop_instance_generic_inf_calculus`).
-/

public section

namespace Papers.arxiv_2609_26337

universe u

/-! ### Section 5 & Appendix B.1: Soundness of the Generic Infinitary Calculus -/

private theorem no_infinitely_progressing_ordinal_seq {α : ℕ → Ordinal.{u}}
    (hle : ∀ i : ℕ, α (i + 1) ≤ α i)
    (hprog : ∀ k : ℕ, ∃ i ≥ k, α (i + 1) < α i) : False := by
  have hantitone : ∀ {i j : ℕ}, i ≤ j → α j ≤ α i := fun hij ↦ by
    induction hij with | refl => exact le_rfl | step _ ih => exact (hle _).trans ih
  let S : Set Ordinal.{u} := Set.range α
  have hSne : S.Nonempty := ⟨α 0, 0, rfl⟩
  rcases WellFounded.min_mem Ordinal.lt_wf S hSne with ⟨m, hm⟩
  rcases hprog m with ⟨i, him, hilt⟩
  exact WellFounded.not_lt_min Ordinal.lt_wf S ⟨i + 1, rfl⟩
    (lt_of_lt_of_le hilt (hm ▸ hantitone him))

private theorem fin3_eq_one_or_two_of_ne_zero {x : Fin 3} (hx : x ≠ 0) : x = 1 ∨ x = 2 := by
  rcases x with ⟨_ | _ | _ | _, _⟩; · exact False.elim (hx rfl)
  · exact Or.inl rfl
  · exact Or.inr rfl
  · omega

/-- Soundness of Brotherston's generic infinitary calculus $\mathrm{SC}^\infty$: every admissible
pre-proof satisfying the generalized trace condition is satisfied at its root by every
interpretation in $\mathcal{L}$. -/
theorem GenTraceCriteria.soundness {L : GenericLogic}
    {IsAdmissible : ∀ {Node : Type}, GenPreProof L Node → Prop}
    (C : GenTraceCriteria L IsAdmissible) {Node : Type} (D : GenPreProof L Node)
    (hadm : IsAdmissible D) (htrace : C.HasGenTraceCondition D) (I₀ : L.Interp) :
    L.models I₀ (D.label D.root) := by
  by_contra hnot₀
  let State := { p : Node × L.Interp // ¬ L.models p.2 (D.label p.1) }
  have hstep : ∀ s : State, ∃ s' : State, D.edge s.1.1 s'.1.1 ∧
      ∀ τ τ' : C.TSet,
        (C.tpair τ τ' (D.label s.1.1) (D.rule s.1.1) (D.label s'.1.1) = 1 →
          C.otf τ' s'.1.2 ≤ C.otf τ s.1.2) ∧
        (C.tpair τ τ' (D.label s.1.1) (D.rule s.1.1) (D.label s'.1.1) = 2 →
          C.otf τ' s'.1.2 < C.otf τ s.1.2) := fun ⟨⟨n, I⟩, hnot⟩ ↦ by
    rcases C.step_descent D hadm I n hnot with ⟨n', I', hed, hnot', hord⟩
    exact ⟨⟨(n', I'), hnot'⟩, hed, hord⟩
  let nextState : State → State := fun s ↦ Classical.choose (hstep s)
  have hnext := fun s : State ↦ Classical.choose_spec (hstep s)
  let sSeq : ℕ → State := fun i ↦ Nat.rec ⟨(D.root, I₀), hnot₀⟩ (fun _ s ↦ nextState s) i
  rcases htrace (fun i ↦ (sSeq i).1.1) ⟨rfl, fun i ↦ (hnext (sSeq i)).1⟩ with ⟨k, τ, hgen, hprog⟩
  refine no_infinitely_progressing_ordinal_seq
    (α := fun i ↦ C.otf (τ i) (sSeq (k + i)).1.2) (fun i ↦ ?_) (fun m ↦ ?_)
  · have hstep_ki := (hnext (sSeq (k + i))).2 (τ i) (τ (i + 1))
    exact (fin3_eq_one_or_two_of_ne_zero (hgen i)).elim hstep_ki.1 fun h2 ↦ (hstep_ki.2 h2).le
  · rcases hprog m with ⟨i, him, h2⟩
    exact ⟨i, him, ((hnext (sSeq (k + i))).2 (τ i) (τ (i + 1))).2 h2⟩

/-! ### Context-Update Preservation of Well-Founded Inductions -/

private theorem updateObjs_interpFunc_eq_of_mem {Dom : Type*} {B₁ B₂ : ThreeValStruct Dom}
    {xs : List ObjSym} {as : List Dom} (hlen : as.length = xs.length) {z : ObjSym}
    (hz : z ∈ xs) :
    (B₁.updateObjs xs as).interpFunc (FuncSym.ofObj z) Fin.elim0 =
      (B₂.updateObjs xs as).interpFunc (FuncSym.ofObj z) Fin.elim0 := by
  induction xs generalizing as with
  | nil => cases hz
  | cons y ys ih =>
    cases as with
    | nil => cases hlen
    | cons a as =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [ThreeValStruct.updateObjs]
      by_cases hzy : z = y
      · subst hzy; simp
      · rw [ThreeValStruct.updateObj_interpFunc_ofObj_ne _ hzy,
          ThreeValStruct.updateObj_interpFunc_ofObj_ne _ hzy]
        exact ih hlen ((List.mem_cons.mp hz).resolve_left hzy)

private theorem updateObjs_interpFunc_of_not_mem {Dom : Type*} (B : ThreeValStruct Dom)
    (xs : List ObjSym) (as : List Dom) {z : ObjSym} (hz : z ∉ xs) :
    (B.updateObjs xs as).interpFunc (FuncSym.ofObj z) Fin.elim0 =
      B.interpFunc (FuncSym.ofObj z) Fin.elim0 := by
  induction xs generalizing as with
  | nil => rfl
  | cons y ys ih =>
    cases as with
    | nil => rfl
    | cons a as =>
      simp only [ThreeValStruct.updateObjs]
      rw [ThreeValStruct.updateObj_interpFunc_ofObj_ne _
        (fun h : z = y ↦ hz (by subst h; exact List.mem_cons_self))]
      exact ih as (fun h ↦ hz (List.mem_cons_of_mem y h))

private theorem evalMergedBody_updateObj_of_not_mem {Dom : Type*} {Φ : FOIDDef} {x : ObjSym}
    (hx : x ∉ Φ.freeObjs) (B : ThreeValStruct Dom) (a : Dom) (atA : DomainAtom Dom) :
    evalMergedBody Φ (B.updateObj x a) atA = evalMergedBody Φ B atA := by
  rw [evalMergedBody_def, evalMergedBody_def]
  congr 1; ext v; simp only [Set.mem_ofPred_eq]
  have hagree : ∀ r ∈ Φ, ∀ as : List Dom, as.length = r.vars.length →
      ∀ z ∈ r.headAtom.freeObjs ∪ r.body.freeObjs,
        (((B.updateObj x a).updateObjs r.vars as).interpFunc (FuncSym.ofObj z) Fin.elim0 =
          (B.updateObjs r.vars as).interpFunc (FuncSym.ofObj z) Fin.elim0) := by
    intro r hr as hlen z hz
    by_cases hzv : z ∈ r.vars
    · exact updateObjs_interpFunc_eq_of_mem hlen hzv
    · have hzx : z ≠ x := fun h ↦
        hx (FOIDDef.mem_freeObjs.mpr ⟨r, hr, Finset.mem_filter.mpr ⟨h ▸ hz, h ▸ hzv⟩⟩)
      rw [updateObjs_interpFunc_of_not_mem _ _ _ hzv, updateObjs_interpFunc_of_not_mem _ _ _ hzv,
        B.updateObj_interpFunc_ofObj_ne hzx a Fin.elim0]
  have hf_ne : ∀ (xs : List ObjSym) (as : List Dom) (f : FuncSym), f.arity ≠ 0 →
      ((B.updateObj x a).updateObjs xs as).interpFunc f = (B.updateObjs xs as).interpFunc f :=
    fun xs as f hf ↦ by
      rw [ThreeValStruct.updateObjs_interpFunc_of_arity_ne_zero _ _ _ hf,
        ThreeValStruct.updateObjs_interpFunc_of_arity_ne_zero _ _ _ hf,
        B.updateObj_interpFunc_of_arity_ne_zero x a hf]
  have hpred_eq : ∀ (xs : List ObjSym) (as : List Dom) (P : PredSym),
      ((B.updateObj x a).updateObjs xs as).interpPred P = (B.updateObjs xs as).interpPred P :=
    fun xs as P ↦ by
      rw [ThreeValStruct.updateObjs_interpPred, ThreeValStruct.updateObjs_interpPred,
        B.updateObj_interpPred]
  constructor <;> rintro ⟨r, hr, hrP, as, hlen, hargs, rfl⟩ <;>
    refine ⟨r, hr, hrP, as, hlen, fun i ↦ ?_, ?_⟩
  · exact (FOTerm.eval_congr_free _ (hf_ne r.vars as) fun z hz ↦ hagree r hr as hlen z
      (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨_, Finset.mem_univ _, hz⟩))).symm.trans
      (hargs i)
  · exact FOFormula.eval_congr_free r.body (hf_ne r.vars as) (fun P _ ↦ hpred_eq r.vars as P)
      (fun z hz ↦ hagree r hr as hlen z (Finset.mem_union_right _ hz))
  · exact (FOTerm.eval_congr_free _ (hf_ne r.vars as) fun z hz ↦ hagree r hr as hlen z
      (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨_, Finset.mem_univ _, hz⟩))).trans
      (hargs i)
  · exact (FOFormula.eval_congr_free r.body (hf_ne r.vars as) (fun P _ ↦ hpred_eq r.vars as P)
      (fun z hz ↦ hagree r hr as hlen z (Finset.mem_union_right _ hz))).symm

private theorem setAtoms_updateObj_comm {Dom : Type*} (B : ThreeValStruct Dom)
    (U : Set (DomainAtom Dom)) (v : ThreeVal) (x : ObjSym) (a : Dom) :
    (B.setAtoms U v).updateObj x a = (B.updateObj x a).setAtoms U v :=
  ThreeValStruct.ext rfl rfl rfl

private theorem isRefinement_updateObj_of_not_mem {Dom : Type*} {Φ : FOIDDef} {x : ObjSym}
    (hx : x ∉ Φ.freeObjs) {B B' : ThreeValStruct Dom} (h : IsRefinement Φ B B') (a : Dom) :
    IsRefinement Φ (B.updateObj x a) (B'.updateObj x a) := by
  rcases h with ⟨U, hUne, hUdef, hUu, ⟨rfl, hbody⟩ | ⟨rfl, hbody⟩⟩
  · refine ⟨U, hUne, hUdef, hUu, Or.inl ⟨setAtoms_updateObj_comm B U .t x a, fun atA hm ↦ ?_⟩⟩
    rw [evalMergedBody_updateObj_of_not_mem hx]; exact hbody atA hm
  · refine ⟨U, hUne, hUdef, hUu, Or.inr ⟨setAtoms_updateObj_comm B U .f x a, fun atA hm ↦ ?_⟩⟩
    rw [evalMergedBody_updateObj_of_not_mem hx]; exact hbody atA hm

private theorem isRefinement_of_updateObj_of_not_mem {Dom : Type*} {Φ : FOIDDef} {x : ObjSym}
    (hx : x ∉ Φ.freeObjs) {B : ThreeValStruct Dom} {a : Dom}
    (h : ∃ C' : ThreeValStruct Dom, IsRefinement Φ (B.updateObj x a) C') :
    ∃ B' : ThreeValStruct Dom, IsRefinement Φ B B' := by
  rcases h with ⟨_, U, hUne, hUdef, hUu, ⟨rfl, hbody⟩ | ⟨rfl, hbody⟩⟩
  · refine ⟨B.setAtoms U .t, U, hUne, hUdef, hUu, Or.inl ⟨rfl, fun atA hm ↦ ?_⟩⟩
    simpa only [evalMergedBody_updateObj_of_not_mem hx] using hbody atA hm
  · refine ⟨B.setAtoms U .f, U, hUne, hUdef, hUu, Or.inr ⟨rfl, fun atA hm ↦ ?_⟩⟩
    have h' := hbody atA hm
    rwa [← setAtoms_updateObj_comm B U .f x a, evalMergedBody_updateObj_of_not_mem hx] at h'

private theorem isWfInduction_updateObj_of_not_mem {Dom : Type u} {Φ : FOIDDef}
    {O : TwoValStruct Dom} {β : Ordinal.{u}} {A : Ordinal.{u} → ThreeValStruct Dom}
    (hA : IsWfInduction Φ O β A) {x : ObjSym} (hx : x ∉ Φ.freeObjs) (a : Dom) :
    IsWfInduction Φ (O.updateObj x a) β (fun i ↦ (A i).updateObj x a) where
  expands i hi := by
    rcases hA.expands i hi with ⟨hv, hf, hp⟩
    exact ⟨by simp [ThreeValStruct.updateObj, TwoValStruct.updateObj, hv],
      by funext f args; simp [ThreeValStruct.updateObj, TwoValStruct.updateObj, hf], hp⟩
  init_zero := by rw [hA.init_zero]; exact ThreeValStruct.ext rfl rfl rfl
  succ_step i hi := isRefinement_updateObj_of_not_mem hx (hA.succ_step i hi) a
  limit_step lam hlam hlim := by
    rcases hA.limit_step lam hlam hlim with ⟨hexp, hle_lt, hleast⟩
    refine ⟨⟨by simp [ThreeValStruct.updateObj, TwoValStruct.updateObj, hexp.1],
        by funext f args; simp [ThreeValStruct.updateObj, TwoValStruct.updateObj, hexp.2.1],
        hexp.2.2⟩,
      fun i hi ↦ ThreeValStruct.updateObj_leP (hle_lt i hi) x a, fun C hCexp hCle ↦ ?_⟩
    have hlam₀ := hleast ⟨O.voc, O.interpFunc, C.interpPred⟩ ⟨rfl, rfl, hCexp.2.2⟩ fun i hi ↦
      ⟨(hA.expands i (hi.le.trans hlam)).1, (hA.expands i (hi.le.trans hlam)).2.1,
        (hCle i hi).2.2⟩
    refine ⟨by simp [ThreeValStruct.updateObj, TwoValStruct.updateObj, hexp.1, hCexp.1], ?_,
      hlam₀.2.2⟩
    rw [hCexp.2.1]; funext f args; simp [ThreeValStruct.updateObj, TwoValStruct.updateObj, hexp.2.1]

private theorem modelsWfDef_updateObj_of_not_mem {Dom : Type u} {Φ : FOIDDef}
    {I : TwoValStruct Dom} (hI : I.ModelsWfDef Φ) {x : ObjSym} (hx : x ∉ Φ.freeObjs) (a : Dom) :
    (I.updateObj x a).ModelsWfDef Φ := by
  rcases hI with ⟨β, A, ⟨hA, hterm⟩, heq⟩
  exact ⟨β, fun i ↦ (A i).updateObj x a, ⟨isWfInduction_updateObj_of_not_mem hA hx a,
    fun href ↦ hterm (isRefinement_of_updateObj_of_not_mem hx href)⟩,
    by rw [TwoValStruct.toThreeValStruct_updateObj, heq]⟩

private theorem isWfInduction_updateObjs_of_not_mem {Dom : Type u} {Φ : FOIDDef}
    {O : TwoValStruct Dom} {β : Ordinal.{u}} {A : Ordinal.{u} → ThreeValStruct Dom}
    (hA : IsWfInduction Φ O β A) {ys : List ObjSym} (hys : ∀ y ∈ ys, y ∉ Φ.freeObjs)
    (as : List Dom) :
    IsWfInduction Φ (O.updateObjs ys as) β (fun i ↦ (A i).updateObjs ys as) := by
  induction ys generalizing as with
  | nil => exact hA
  | cons y ys ih =>
    cases as with
    | nil => exact hA
    | cons a as =>
      exact isWfInduction_updateObj_of_not_mem
        (ih (fun z hz ↦ hys z (List.mem_cons_of_mem y hz)) as) (hys y List.mem_cons_self) a

private theorem modelsWfDef_updateObjs_of_not_mem {Dom : Type u} {Φ : FOIDDef}
    {I : TwoValStruct Dom} (hI : I.ModelsWfDef Φ) {ys : List ObjSym}
    (hys : ∀ y ∈ ys, y ∉ Φ.freeObjs) (as : List Dom) :
    (I.updateObjs ys as).ModelsWfDef Φ := by
  induction ys generalizing as with
  | nil => exact hI
  | cons y ys ih =>
    cases as with
    | nil => exact hI
    | cons a as =>
      exact modelsWfDef_updateObj_of_not_mem
        (ih (fun z hz ↦ hys z (List.mem_cons_of_mem y hz)) as) (hys y List.mem_cons_self) a

/-! ### Ordinal Trace Function `foidOtf` and Local Rule-Application Descent -/

/-- Set of ordinal stages at which $\varphi$ is two-valued along some well-founded induction of
$\Phi$ in $\mathcal{I}$. -/
def WfiStageSet {Dom : Type u} (Φ : FOIDDef) (φ : FOFormula)
    (I : TwoValStruct Dom) : Set Ordinal.{u} :=
  { i : Ordinal.{u} | ∃ (β : Ordinal.{u}) (A : Ordinal.{u} → ThreeValStruct Dom),
    IsWfInduction Φ I β A ∧ i ≤ β ∧ (φ.eval (A i)).IsTwoValued }

/-- Ordinal trace function $\sigma((\Phi, \varphi), \mathcal{I})$ giving the earliest stage at
which $\varphi$ becomes two-valued along some well-founded induction of $\Phi$ in $\mathcal{I}$
(and $0$ if $\mathcal{I} \not\models_{\mathrm{wf}} \Phi$). -/
noncomputable def foidOtf {Dom : Type u} (Φ : FOIDDef) (φ : FOFormula)
    (I : TwoValStruct Dom) : Ordinal.{u} :=
  @ite _ (I.ModelsWfDef Φ) (Classical.propDecidable _) (sInf (WfiStageSet Φ φ I)) 0

private theorem eval_twoValStruct_isTwoValued {Dom : Type*} (I : TwoValStruct Dom)
    (φ : FOFormula) : (φ.eval I.toThreeValStruct).IsTwoValued :=
  FOFormula.isTwoValued_eval_of_allPreds _ _ fun _ _ _ ↦ I.isTwoValued_toThreeValStruct _ _

private theorem eval_twoValStruct_eq_f_iff_not_modelsFO {Dom : Type*} (I : TwoValStruct Dom)
    (φ : FOFormula) : φ.eval I.toThreeValStruct = .f ↔ ¬ I.ModelsFO φ := by
  rw [TwoValStruct.modelsFO_iff]
  have htwo := eval_twoValStruct_isTwoValued I φ
  cases h : φ.eval I.toThreeValStruct
  · simp
  · exact False.elim (htwo h)
  · simp

private theorem leP_toThreeValStruct_of_isWfInduction {Dom : Type u} {Φ : FOIDDef}
    {I : TwoValStruct Dom} (hI : I.ModelsWfDef Φ) {β : Ordinal.{u}}
    {A : Ordinal.{u} → ThreeValStruct Dom} (hA : IsWfInduction Φ I β A) {i : Ordinal.{u}}
    (hi : i ≤ β) : (A i).leP I.toThreeValStruct := by
  rcases hI with ⟨β_t, A_t, hterm, heq⟩
  exact heq ▸ hA.leP_terminal hterm hi

private theorem foidOtf_le_of_isWfInduction {Dom : Type u} {Φ : FOIDDef} {I : TwoValStruct Dom}
    (hI : I.ModelsWfDef Φ) {β : Ordinal.{u}} {A : Ordinal.{u} → ThreeValStruct Dom}
    (hA : IsWfInduction Φ I β A) {i : Ordinal.{u}} (hi : i ≤ β) {φ : FOFormula}
    (htwo : (φ.eval (A i)).IsTwoValued) : foidOtf Φ φ I ≤ i := by
  dsimp only [foidOtf]
  rw [ite_eq_left hI]
  exact csInf_le' ⟨β, A, hA, hi, htwo⟩

private theorem exists_wfi_at_foidOtf {Dom : Type u} {Φ : FOIDDef} {I : TwoValStruct Dom}
    (hI : I.ModelsWfDef Φ) (φ : FOFormula) :
    ∃ (β : Ordinal.{u}) (A : Ordinal.{u} → ThreeValStruct Dom),
      IsWfInduction Φ I β A ∧ foidOtf Φ φ I ≤ β ∧
        φ.eval (A (foidOtf Φ φ I)) = φ.eval I.toThreeValStruct := by
  have hne : (WfiStageSet Φ φ I).Nonempty := by
    rcases hI with ⟨β_t, A_t, hterm, heq⟩
    exact ⟨β_t, β_t, A_t, hterm.1, le_rfl, heq ▸ eval_twoValStruct_isTwoValued I φ⟩
  have hmem : foidOtf Φ φ I ∈ WfiStageSet Φ φ I := by
    dsimp only [foidOtf]; rw [ite_eq_left hI]; exact csInf_mem hne
  rcases hmem with ⟨β, A, hA, hle, htwo⟩
  exact ⟨β, A, hA, hle, ThreeVal.eq_of_leP_of_isTwoValued
    (FOFormula.eval_mono_leP (leP_toThreeValStruct_of_isWfInduction hI hA hle) φ) htwo⟩

private theorem models_and_otf_le_of_eval_eq_t {Dom : Type u} {Φ : FOIDDef}
    {I : TwoValStruct Dom} (hI : I.ModelsWfDef Φ) {β : Ordinal.{u}}
    {A : Ordinal.{u} → ThreeValStruct Dom} (hA : IsWfInduction Φ I β A) {i : Ordinal.{u}}
    (hi : i ≤ β) {φ : FOFormula} (ht : φ.eval (A i) = .t) :
    I.ModelsFO φ ∧ foidOtf Φ φ I ≤ i :=
  ⟨FOFormula.eval_eq_t_of_leP (leP_toThreeValStruct_of_isWfInduction hI hA hi) ht,
    foidOtf_le_of_isWfInduction hI hA hi (ht ▸ ThreeVal.isTwoValued_t)⟩

private theorem not_models_and_otf_le_of_eval_eq_f {Dom : Type u} {Φ : FOIDDef}
    {I : TwoValStruct Dom} (hI : I.ModelsWfDef Φ) {β : Ordinal.{u}}
    {A : Ordinal.{u} → ThreeValStruct Dom} (hA : IsWfInduction Φ I β A) {i : Ordinal.{u}}
    (hi : i ≤ β) {φ : FOFormula} (hf : φ.eval (A i) = .f) :
    ¬ I.ModelsFO φ ∧ foidOtf Φ φ I ≤ i :=
  ⟨(eval_twoValStruct_eq_f_iff_not_modelsFO I φ).mp
    (FOFormula.eval_eq_f_of_leP (leP_toThreeValStruct_of_isWfInduction hI hA hi) hf),
    foidOtf_le_of_isWfInduction hI hA hi (hf ▸ ThreeVal.isTwoValued_f)⟩

private theorem foidOtf_eq_formula {Dom : Type u} (Φ : FOIDDef) (t s : FOTerm)
    (I : TwoValStruct Dom) : foidOtf Φ (.eq t s) I = 0 := by
  by_cases hI : I.ModelsWfDef Φ
  · rcases hI with ⟨β, A, hterm, heq⟩
    have htwo : ((FOFormula.eq t s).eval (A 0)).IsTwoValued := by
      change (@ite _ (t.eval _ = s.eval _) (Classical.propDecidable _)
        ThreeVal.t ThreeVal.f).IsTwoValued
      split_ifs <;> simp
    exact le_zero_iff.mp (foidOtf_le_of_isWfInduction ⟨β, A, hterm, heq⟩ hterm.1 bot_le htwo)
  · dsimp only [foidOtf]; exact ite_eq_right hI

private theorem foidOtf_pos_of_defPred {Dom : Type u} {Φ : FOIDDef} {P : PredSym}
    (hP : P ∈ Φ.defPreds) (vs : Fin P.arity → FOTerm) {I : TwoValStruct Dom}
    (hI : I.ModelsWfDef Φ) : 0 < foidOtf Φ (.atom P vs) I := by
  refine lt_of_le_of_ne bot_le fun h0 ↦ ?_
  rcases exists_wfi_at_foidOtf hI (.atom P vs) with ⟨_, A, hA, _, heval⟩
  rw [← h0, hA.init_zero] at heval
  have hu : (FOFormula.atom P vs).eval (initThreeValStruct Φ I) = .u := by
    rw [FOFormula.eval_atom, ← ThreeValStruct.evalAtom_mk]
    exact initThreeValStruct_evalAtom_of_mem Φ I hP
  exact eval_twoValStruct_isTwoValued I (.atom P vs) (hu ▸ heval).symm

private theorem eval_term_updateObjs_of_not_mem_freeObjs {Dom : Type*} (B : ThreeValStruct Dom)
    {t : FOTerm} {ys : List ObjSym} (hys : ∀ y ∈ ys, y ∉ t.freeObjs) (as : List Dom) :
    t.eval (B.updateObjs ys as).interpFunc = t.eval B.interpFunc := by
  induction ys generalizing as with
  | nil => rfl
  | cons y ys ih =>
    cases as with
    | nil => rfl
    | cons a as =>
      rw [ThreeValStruct.updateObjs, FOTerm.eval_updateObj_of_not_mem_freeObjs _
        (hys y List.mem_cons_self), ih (fun z hz ↦ hys z (List.mem_cons_of_mem y hz)) as]

private theorem eval_updateObjs_of_not_mem_freeObjs {Dom : Type*} (B : ThreeValStruct Dom)
    {φ : FOFormula} {ys : List ObjSym} (hys : ∀ y ∈ ys, y ∉ φ.freeObjs) (as : List Dom) :
    φ.eval (B.updateObjs ys as) = φ.eval B := by
  induction ys generalizing as with
  | nil => rfl
  | cons y ys ih =>
    cases as with
    | nil => rfl
    | cons a as =>
      rw [ThreeValStruct.updateObjs, FOFormula.eval_updateObj_of_not_mem_freeObjs _
        (hys y List.mem_cons_self), ih (fun z hz ↦ hys z (List.mem_cons_of_mem y hz)) as]

private theorem foidOtf_updateObj_le_of_not_mem {Dom : Type u} {Φ : FOIDDef} {x : ObjSym}
    (hxΦ : x ∉ Φ.freeObjs) {φ : FOFormula} (hxφ : x ∉ φ.freeObjs) {I : TwoValStruct Dom}
    (hI : I.ModelsWfDef Φ) (a : Dom) :
    foidOtf Φ φ (I.updateObj x a) ≤ foidOtf Φ φ I := by
  rcases exists_wfi_at_foidOtf hI φ with ⟨β, A, hA, hα, heval⟩
  refine foidOtf_le_of_isWfInduction (modelsWfDef_updateObj_of_not_mem hI hxΦ a)
    (isWfInduction_updateObj_of_not_mem hA hxΦ a) hα ?_
  rw [FOFormula.eval_updateObj_of_not_mem_freeObjs _ hxφ, heval]
  exact eval_twoValStruct_isTwoValued I φ

private theorem foidOtf_updateObjs_le_of_not_mem {Dom : Type u} {Φ : FOIDDef} {ys : List ObjSym}
    (hysΦ : ∀ y ∈ ys, y ∉ Φ.freeObjs) {φ : FOFormula} (hysφ : ∀ y ∈ ys, y ∉ φ.freeObjs)
    {I : TwoValStruct Dom} (hI : I.ModelsWfDef Φ) (as : List Dom) :
    foidOtf Φ φ (I.updateObjs ys as) ≤ foidOtf Φ φ I := by
  induction ys generalizing as with
  | nil => exact le_rfl
  | cons y ys ih =>
    cases as with
    | nil => exact le_rfl
    | cons a as =>
      have hΦ' : ∀ z ∈ ys, z ∉ Φ.freeObjs := fun z hz ↦ hysΦ z (List.mem_cons_of_mem y hz)
      have hφ' : ∀ z ∈ ys, z ∉ φ.freeObjs := fun z hz ↦ hysφ z (List.mem_cons_of_mem y hz)
      exact (foidOtf_updateObj_le_of_not_mem (hysΦ y List.mem_cons_self)
        (hysφ y List.mem_cons_self) (modelsWfDef_updateObjs_of_not_mem hI hΦ' as) a).trans
        (ih hΦ' hφ' as)

private theorem substMapOfLists_vars_not_mem_freeObjs {xs ys : List ObjSym} {y₀ : ObjSym}
    (hlen : ys.length = xs.length) (hy_not : ∀ w ∈ ys, w ≠ y₀)
    {z : ObjSym} (hz_ne : z ∉ xs → z ≠ y₀) :
    y₀ ∉ (substMapOfLists xs (ys.map FOTerm.var) z).freeObjs := by
  induction xs generalizing ys with
  | nil =>
    simp only [substMapOfLists_nil_left, FOTerm.freeObjs_var, Finset.mem_singleton]
    exact Ne.symm (hz_ne List.not_mem_nil)
  | cons x xs ih =>
    cases ys with
    | nil => cases hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [List.map_cons, substMapOfLists]
      by_cases hzx : z = x
      · simp only [hzx, ↓reduceIte, FOTerm.freeObjs_var, Finset.mem_singleton]
        exact Ne.symm (hy_not y List.mem_cons_self)
      · simp only [hzx, ↓reduceIte]
        exact ih hlen (fun w hw ↦ hy_not w (List.mem_cons_of_mem y hw))
          (fun hnot ↦ hz_ne fun hm ↦ (List.mem_cons.mp hm).elim hzx hnot)

private theorem eval_substMapOfLists_vars_of_nodup {Dom : Type*} (B : ThreeValStruct Dom)
    {xs ys : List ObjSym} {as : List Dom} (hys_len : ys.length = xs.length)
    (has_len : as.length = xs.length) (hnodup : ys.Nodup)
    {z : ObjSym} (hz : z ∉ xs → z ∉ ys) :
    (substMapOfLists xs (ys.map FOTerm.var) z).eval (B.updateObjs ys as).interpFunc =
      (B.updateObjs xs as).interpFunc (FuncSym.ofObj z) Fin.elim0 := by
  induction xs generalizing ys as with
  | nil =>
    cases ys with
    | nil => exact FOTerm.eval_var B.interpFunc z
    | cons _ _ => cases hys_len
  | cons x xs ih =>
    cases ys with
    | nil => cases hys_len
    | cons y ys =>
      cases as with
      | nil => cases has_len
      | cons a as =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hys_len has_len
        rcases List.nodup_cons.mp hnodup with ⟨hy_not_mem, hnodup'⟩
        simp only [List.map_cons, substMapOfLists, ThreeValStruct.updateObjs]
        by_cases hzx : z = x
        · subst hzx
          simp only [↓reduceIte, FOTerm.eval_var, ThreeValStruct.updateObj_interpFunc_self]
        · simp only [hzx, ↓reduceIte]
          have hy_not_free : y ∉ (substMapOfLists xs (ys.map FOTerm.var) z).freeObjs :=
            substMapOfLists_vars_not_mem_freeObjs hys_len
              (fun w hw heq ↦ hy_not_mem (by subst heq; exact hw))
              (fun hnot heq ↦ hz (fun hm ↦ (List.mem_cons.mp hm).elim hzx hnot)
                (by subst heq; exact List.mem_cons_self))
          rw [FOTerm.eval_updateObj_of_not_mem_freeObjs _ hy_not_free,
            ThreeValStruct.updateObj_interpFunc_ofObj_ne _ hzx]
          exact ih hys_len has_len hnodup' fun hnot hm ↦
            hz (fun hmx ↦ (List.mem_cons.mp hmx).elim hzx hnot) (List.mem_cons_of_mem y hm)

private theorem eval_subst_var_fresh {Dom : Type*} (B : ThreeValStruct Dom) (φ : FOFormula)
    (x y : ObjSym) (hy : y ∉ φ.freeObjs.erase x) (a : Dom) :
    (φ.subst x (FOTerm.var y)).eval (B.updateObj y a) = φ.eval (B.updateObj x a) := by
  rw [FOFormula.eval_subst, FOTerm.eval_var, B.updateObj_interpFunc_self]
  by_cases hyx : y = x
  · subst hyx; rw [ThreeValStruct.updateObj_updateObj_self]
  · rw [B.updateObj_comm hyx, FOFormula.eval_updateObj_of_not_mem_freeObjs _
      (fun hm ↦ hy (Finset.mem_erase.mpr ⟨hyx, hm⟩))]

private theorem maxT_eq_t_iff {v₁ v₂ : ThreeVal} : v₁.maxT v₂ = .t ↔ v₁ = .t ∨ v₂ = .t := by
  cases v₁ <;> cases v₂ <;> decide
private theorem maxT_eq_f_iff {v₁ v₂ : ThreeVal} : v₁.maxT v₂ = .f ↔ v₁ = .f ∧ v₂ = .f := by
  cases v₁ <;> cases v₂ <;> decide
private theorem minT_eq_t_iff {v₁ v₂ : ThreeVal} : v₁.minT v₂ = .t ↔ v₁ = .t ∧ v₂ = .t := by
  cases v₁ <;> cases v₂ <;> decide
private theorem minT_eq_f_iff {v₁ v₂ : ThreeVal} : v₁.minT v₂ = .f ↔ v₁ = .f ∨ v₂ = .f := by
  cases v₁ <;> cases v₂ <;> decide
private theorem neg_eq_t_iff {v : ThreeVal} : v.neg = .t ↔ v = .f := by cases v <;> decide
private theorem neg_eq_f_iff {v : ThreeVal} : v.neg = .f ↔ v = .t := by cases v <;> decide

private theorem mem_insert_all {α : Type*} [DecidableEq α] {P : α → Prop} {a : α} {S : Finset α}
    (ha : P a) (hS : ∀ x ∈ S, P x) : ∀ x ∈ insert a S, P x :=
  fun x hx ↦ (Finset.mem_insert.mp hx).elim (fun h ↦ h ▸ ha) (hS x)

private theorem otf_step_one {Dom : Type u} {Φ : FOIDDef} {I : TwoValStruct Dom}
    {φ φ' τ τ' : FOFormula} {S : Finset FOFormula} (hotf : foidOtf Φ φ' I ≤ foidOtf Φ φ I)
    (h : (τ = φ ∧ τ' = φ') ∨ (τ ∈ S ∧ τ' = τ)) : foidOtf Φ τ' I ≤ foidOtf Φ τ I := by
  rcases h with ⟨rfl, rfl⟩ | ⟨_, rfl⟩; · exact hotf
  · exact le_rfl

private theorem otf_step_two {Dom : Type u} {Φ : FOIDDef} {I : TwoValStruct Dom}
    {φ φ₁ φ₂ τ τ' : FOFormula} {S : Finset FOFormula}
    (h₁ : foidOtf Φ φ₁ I ≤ foidOtf Φ φ I) (h₂ : foidOtf Φ φ₂ I ≤ foidOtf Φ φ I)
    (h : (τ = φ ∧ (τ' = φ₁ ∨ τ' = φ₂)) ∨ (τ ∈ S ∧ τ' = τ)) :
    foidOtf Φ τ' I ≤ foidOtf Φ τ I := by
  rcases h with ⟨rfl, rfl | rfl⟩ | ⟨_, rfl⟩; · exact h₁
  · exact h₂
  · exact le_rfl

/-- Local countermodel preservation and ordinal trace descent across any concrete `RuleApp`: if
$\mathcal{I}$ is a countermodel for `app.conclusion`, there exist a premise branch `tag`, premise
sequent `S'`, and countermodel `I'` over the same domain satisfying non-strict descent on
`stepTrace` and strict descent on `stepProgress`. -/
theorem RuleApp.countermodel_step_descent {Dom : Type u} (app : RuleApp) (I : TwoValStruct Dom)
    (hcm : app.conclusion.IsCountermodel I) :
    ∃ (tag : PremTag) (S' : FOIDSequent) (I' : TwoValStruct Dom),
      app.premSequent tag = some S' ∧
      S'.IsCountermodel I' ∧
      ∀ τ τ' : FOFormula,
        (app.stepTrace tag τ τ' → foidOtf S'.defn τ' I' ≤ foidOtf app.conclusion.defn τ I) ∧
        (app.stepProgress tag τ τ' → foidOtf S'.defn τ' I' < foidOtf app.conclusion.defn τ I) := by
  rcases hcm with ⟨hΦ, hΓ_all, hΔ_all⟩
  cases app with
  | ax Φ Γ Δ h =>
    exfalso
    rcases h with ⟨φ, hφ⟩ | hbot | htop
    · exact hΔ_all φ (Finset.mem_inter.mp hφ).2 (hΓ_all φ (Finset.mem_inter.mp hφ).1)
    · have ht := hΓ_all .bot hbot; simp [TwoValStruct.ModelsFO] at ht
    · exact hΔ_all .top htop rfl
  | eqR Φ Γ Δ t =>
    exfalso; refine hΔ_all (.eq t t) (Finset.mem_insert_self _ _) ?_
    change (@ite _ (t.eval _ = t.eval _) (Classical.propDecidable _) ThreeVal.t ThreeVal.f) = .t
    simp
  | wk Φ Γ Δ Γ' Δ' hΓ hΔ =>
    exact ⟨.unary, ⟨Φ, Γ', Δ'⟩, I, rfl,
      ⟨hΦ, fun φ hφ ↦ hΓ_all φ (hΓ hφ), fun ψ hψ ↦ hΔ_all ψ (hΔ hψ)⟩,
      fun _ _ ↦ ⟨fun htr ↦ htr.2.2 ▸ le_rfl, False.elim⟩⟩
  | subst Φ Γ Δ x t hxΦ =>
    dsimp only [RuleApp.conclusion] at hΦ hΓ_all hΔ_all ⊢
    let a := t.eval I.interpFunc
    let I' := I.updateObj x a
    have hI' : I'.ModelsWfDef Φ := modelsWfDef_updateObj_of_not_mem hΦ hxΦ a
    refine ⟨.unary, ⟨Φ, Γ, Δ⟩, I', rfl, ⟨hI', ?_, ?_⟩, fun τ τ' ↦ ⟨?_, False.elim⟩⟩
    · intro φ hφ
      have ht := hΓ_all (φ.subst x t) (mem_substFinset.mpr ⟨φ, hφ, rfl⟩)
      rwa [TwoValStruct.modelsFO_iff, FOFormula.eval_subst] at ht
    · intro ψ hψ hmod
      refine hΔ_all (ψ.subst x t) (mem_substFinset.mpr ⟨ψ, hψ, rfl⟩) ?_
      rwa [TwoValStruct.modelsFO_iff, FOFormula.eval_subst]
    · rintro ⟨_, rfl⟩
      rcases exists_wfi_at_foidOtf hΦ (τ'.subst x t) with ⟨β, A, hA, hα, heval⟩
      rw [FOFormula.eval_subst, (hA.expands _ hα).2.1] at heval
      exact foidOtf_le_of_isWfInduction hI' (isWfInduction_updateObj_of_not_mem hA hxΦ a) hα
        (heval ▸ eval_twoValStruct_isTwoValued I (τ'.subst x t))
  | cut Φ Γ Δ φ =>
    by_cases hφ : I.ModelsFO φ
    · exact ⟨.right, ⟨Φ, insert φ Γ, Δ⟩, I, rfl, ⟨hΦ, mem_insert_all hφ hΓ_all, hΔ_all⟩,
        fun _ _ ↦ ⟨fun htr ↦ htr.2 ▸ le_rfl, False.elim⟩⟩
    · exact ⟨.left, ⟨Φ, Γ, insert φ Δ⟩, I, rfl, ⟨hΦ, hΓ_all, mem_insert_all hφ hΔ_all⟩,
        fun _ _ ↦ ⟨fun htr ↦ htr.2 ▸ le_rfl, False.elim⟩⟩
  | negL Φ Γ Δ φ =>
    dsimp only [RuleApp.conclusion] at hΦ hΓ_all hΔ_all ⊢
    rcases exists_wfi_at_foidOtf hΦ (.neg φ) with ⟨β, A, hA, hα, heval⟩
    rw [(TwoValStruct.modelsFO_iff I (.neg φ)).mp (hΓ_all _ (Finset.mem_insert_self _ _))] at heval
    rcases not_models_and_otf_le_of_eval_eq_f hΦ hA hα (neg_eq_t_iff.mp heval) with ⟨hnφ, hotf⟩
    exact ⟨.unary, ⟨Φ, Γ, insert φ Δ⟩, I, rfl,
      ⟨hΦ, fun χ hχ ↦ hΓ_all χ (Finset.mem_insert_of_mem hχ), mem_insert_all hnφ hΔ_all⟩,
      fun _ _ ↦ ⟨fun htr ↦ otf_step_one hotf htr.2.2, False.elim⟩⟩
  | negR Φ Γ Δ φ =>
    dsimp only [RuleApp.conclusion] at hΦ hΓ_all hΔ_all ⊢
    rcases exists_wfi_at_foidOtf hΦ (.neg φ) with ⟨β, A, hA, hα, heval⟩
    rw [(eval_twoValStruct_eq_f_iff_not_modelsFO I (.neg φ)).mpr
      (hΔ_all _ (Finset.mem_insert_self _ _))] at heval
    rcases models_and_otf_le_of_eval_eq_t hΦ hA hα (neg_eq_f_iff.mp heval) with ⟨hmφ, hotf⟩
    exact ⟨.unary, ⟨Φ, insert φ Γ, Δ⟩, I, rfl,
      ⟨hΦ, mem_insert_all hmφ hΓ_all, fun χ hχ ↦ hΔ_all χ (Finset.mem_insert_of_mem hχ)⟩,
      fun _ _ ↦ ⟨fun htr ↦ otf_step_one hotf htr.2.2, False.elim⟩⟩
  | disjL Φ Γ Δ φ ψ =>
    dsimp only [RuleApp.conclusion] at hΦ hΓ_all hΔ_all ⊢
    rcases exists_wfi_at_foidOtf hΦ (.disj φ ψ) with ⟨β, A, hA, hα, heval⟩
    rw [(TwoValStruct.modelsFO_iff I _).mp (hΓ_all _ (Finset.mem_insert_self _ _))] at heval
    have hΓ' : ∀ χ ∈ Γ, I.ModelsFO χ := fun χ hχ ↦ hΓ_all χ (Finset.mem_insert_of_mem hχ)
    rcases maxT_eq_t_iff.mp heval with hφt | hψt
    · rcases models_and_otf_le_of_eval_eq_t hΦ hA hα hφt with ⟨hmφ, hotf⟩
      exact ⟨.left, ⟨Φ, insert φ Γ, Δ⟩, I, rfl, ⟨hΦ, mem_insert_all hmφ hΓ', hΔ_all⟩,
        fun _ _ ↦ ⟨fun htr ↦ otf_step_one hotf htr.2.2, False.elim⟩⟩
    · rcases models_and_otf_le_of_eval_eq_t hΦ hA hα hψt with ⟨hmψ, hotf⟩
      exact ⟨.right, ⟨Φ, insert ψ Γ, Δ⟩, I, rfl, ⟨hΦ, mem_insert_all hmψ hΓ', hΔ_all⟩,
        fun _ _ ↦ ⟨fun htr ↦ otf_step_one hotf htr.2.2, False.elim⟩⟩
  | disjR Φ Γ Δ φ ψ =>
    dsimp only [RuleApp.conclusion] at hΦ hΓ_all hΔ_all ⊢
    rcases exists_wfi_at_foidOtf hΦ (.disj φ ψ) with ⟨β, A, hA, hα, heval⟩
    rw [(eval_twoValStruct_eq_f_iff_not_modelsFO I _).mpr
      (hΔ_all _ (Finset.mem_insert_self _ _))] at heval
    rcases maxT_eq_f_iff.mp heval with ⟨hφf, hψf⟩
    rcases not_models_and_otf_le_of_eval_eq_f hΦ hA hα hφf with ⟨hnφ, hotfφ⟩
    rcases not_models_and_otf_le_of_eval_eq_f hΦ hA hα hψf with ⟨hnψ, hotfψ⟩
    exact ⟨.unary, ⟨Φ, Γ, insert φ (insert ψ Δ)⟩, I, rfl,
      ⟨hΦ, hΓ_all, mem_insert_all hnφ (mem_insert_all hnψ fun χ hχ ↦
        hΔ_all χ (Finset.mem_insert_of_mem hχ))⟩,
      fun _ _ ↦ ⟨fun htr ↦ otf_step_two hotfφ hotfψ htr.2.2, False.elim⟩⟩
  | conjL Φ Γ Δ φ ψ =>
    dsimp only [RuleApp.conclusion] at hΦ hΓ_all hΔ_all ⊢
    rcases exists_wfi_at_foidOtf hΦ (.conj φ ψ) with ⟨β, A, hA, hα, heval⟩
    rw [(TwoValStruct.modelsFO_iff I _).mp (hΓ_all _ (Finset.mem_insert_self _ _))] at heval
    rcases minT_eq_t_iff.mp heval with ⟨hφt, hψt⟩
    rcases models_and_otf_le_of_eval_eq_t hΦ hA hα hφt with ⟨hmφ, hotfφ⟩
    rcases models_and_otf_le_of_eval_eq_t hΦ hA hα hψt with ⟨hmψ, hotfψ⟩
    exact ⟨.unary, ⟨Φ, insert φ (insert ψ Γ), Δ⟩, I, rfl,
      ⟨hΦ, mem_insert_all hmφ (mem_insert_all hmψ fun χ hχ ↦
        hΓ_all χ (Finset.mem_insert_of_mem hχ)), hΔ_all⟩,
      fun _ _ ↦ ⟨fun htr ↦ otf_step_two hotfφ hotfψ htr.2.2, False.elim⟩⟩
  | conjR Φ Γ Δ φ ψ =>
    dsimp only [RuleApp.conclusion] at hΦ hΓ_all hΔ_all ⊢
    rcases exists_wfi_at_foidOtf hΦ (.conj φ ψ) with ⟨β, A, hA, hα, heval⟩
    rw [(eval_twoValStruct_eq_f_iff_not_modelsFO I _).mpr
      (hΔ_all _ (Finset.mem_insert_self _ _))] at heval
    have hΔ' : ∀ χ ∈ Δ, ¬ I.ModelsFO χ := fun χ hχ ↦ hΔ_all χ (Finset.mem_insert_of_mem hχ)
    rcases minT_eq_f_iff.mp heval with hφf | hψf
    · rcases not_models_and_otf_le_of_eval_eq_f hΦ hA hα hφf with ⟨hnφ, hotf⟩
      exact ⟨.left, ⟨Φ, Γ, insert φ Δ⟩, I, rfl, ⟨hΦ, hΓ_all, mem_insert_all hnφ hΔ'⟩,
        fun _ _ ↦ ⟨fun htr ↦ otf_step_one hotf htr.2.2, False.elim⟩⟩
    · rcases not_models_and_otf_le_of_eval_eq_f hΦ hA hα hψf with ⟨hnψ, hotf⟩
      exact ⟨.right, ⟨Φ, Γ, insert ψ Δ⟩, I, rfl, ⟨hΦ, hΓ_all, mem_insert_all hnψ hΔ'⟩,
        fun _ _ ↦ ⟨fun htr ↦ otf_step_one hotf htr.2.2, False.elim⟩⟩
  | impL Φ Γ Δ φ ψ =>
    dsimp only [RuleApp.conclusion] at hΦ hΓ_all hΔ_all ⊢
    rcases exists_wfi_at_foidOtf hΦ (.imp φ ψ) with ⟨β, A, hA, hα, heval⟩
    rw [(TwoValStruct.modelsFO_iff I _).mp (hΓ_all _ (Finset.mem_insert_self _ _))] at heval
    have hΓ' : ∀ χ ∈ Γ, I.ModelsFO χ := fun χ hχ ↦ hΓ_all χ (Finset.mem_insert_of_mem hχ)
    rcases maxT_eq_t_iff.mp heval with hφnt | hψt
    · rcases not_models_and_otf_le_of_eval_eq_f hΦ hA hα (neg_eq_t_iff.mp hφnt) with ⟨hnφ, hotf⟩
      exact ⟨.left, ⟨Φ, Γ, insert φ Δ⟩, I, rfl, ⟨hΦ, hΓ', mem_insert_all hnφ hΔ_all⟩,
        fun _ _ ↦ ⟨fun htr ↦ otf_step_one hotf htr.2.2, False.elim⟩⟩
    · rcases models_and_otf_le_of_eval_eq_t hΦ hA hα hψt with ⟨hmψ, hotf⟩
      exact ⟨.right, ⟨Φ, insert ψ Γ, Δ⟩, I, rfl, ⟨hΦ, mem_insert_all hmψ hΓ', hΔ_all⟩,
        fun _ _ ↦ ⟨fun htr ↦ otf_step_one hotf htr.2.2, False.elim⟩⟩
  | impR Φ Γ Δ φ ψ =>
    dsimp only [RuleApp.conclusion] at hΦ hΓ_all hΔ_all ⊢
    rcases exists_wfi_at_foidOtf hΦ (.imp φ ψ) with ⟨β, A, hA, hα, heval⟩
    rw [(eval_twoValStruct_eq_f_iff_not_modelsFO I _).mpr
      (hΔ_all _ (Finset.mem_insert_self _ _))] at heval
    rcases maxT_eq_f_iff.mp heval with ⟨hφnf, hψf⟩
    rcases models_and_otf_le_of_eval_eq_t hΦ hA hα (neg_eq_f_iff.mp hφnf) with ⟨hmφ, hotfφ⟩
    rcases not_models_and_otf_le_of_eval_eq_f hΦ hA hα hψf with ⟨hnψ, hotfψ⟩
    exact ⟨.unary, ⟨Φ, insert φ Γ, insert ψ Δ⟩, I, rfl,
      ⟨hΦ, mem_insert_all hmφ hΓ_all,
        mem_insert_all hnψ fun χ hχ ↦ hΔ_all χ (Finset.mem_insert_of_mem hχ)⟩,
      fun _ _ ↦ ⟨fun htr ↦ otf_step_two hotfφ hotfψ htr.2.2, False.elim⟩⟩
  | allL Φ Γ Δ x φ t =>
    dsimp only [RuleApp.conclusion] at hΦ hΓ_all hΔ_all ⊢
    let α := foidOtf Φ (.all x φ) I
    rcases exists_wfi_at_foidOtf hΦ (.all x φ) with ⟨β, A, hA, hα, heval⟩
    rw [(TwoValStruct.modelsFO_iff I _).mp (hΓ_all _ (Finset.mem_insert_self _ _))] at heval
    rcases (ThreeVal.infT_eq_t_iff _).mp heval with ⟨hnf, hnu⟩
    have hsub_t : (φ.subst x t).eval (A α) = .t := by
      rw [FOFormula.eval_subst]
      cases hv : φ.eval ((A α).updateObj x (t.eval (A α).interpFunc))
      · exact False.elim (hnf ⟨_, hv.symm⟩)
      · exact False.elim (hnu ⟨_, hv.symm⟩)
      · rfl
    rcases models_and_otf_le_of_eval_eq_t hΦ hA hα hsub_t with ⟨hmsub, hotf⟩
    exact ⟨.unary, ⟨Φ, insert (φ.subst x t) Γ, Δ⟩, I, rfl,
      ⟨hΦ, mem_insert_all hmsub fun χ hχ ↦ hΓ_all χ (Finset.mem_insert_of_mem hχ), hΔ_all⟩,
      fun _ _ ↦ ⟨fun htr ↦ otf_step_one hotf htr.2.2, False.elim⟩⟩
  | allR Φ Γ Δ x y φ hy =>
    dsimp only [RuleApp.conclusion] at hΦ hΓ_all hΔ_all ⊢
    simp only [Finset.mem_union, not_or] at hy
    rcases hy with ⟨⟨⟨hyΦ, hyΓ⟩, hyΔ⟩, hyall⟩
    rcases exists_wfi_at_foidOtf hΦ (.all x φ) with ⟨β, A, hA, hα, heval⟩
    rw [(eval_twoValStruct_eq_f_iff_not_modelsFO I _).mpr
      (hΔ_all _ (Finset.mem_insert_self _ _))] at heval
    rcases (ThreeVal.infT_eq_f_iff _).mp heval with ⟨a, ha⟩
    let I' := I.updateObj y a
    have hI' : I'.ModelsWfDef Φ := modelsWfDef_updateObj_of_not_mem hΦ hyΦ a
    have hsub_f : (φ.subst x (.var y)).eval ((A _).updateObj y a) = .f :=
      (eval_subst_var_fresh _ φ x y hyall a).trans ha.symm
    rcases not_models_and_otf_le_of_eval_eq_f hI' (isWfInduction_updateObj_of_not_mem hA hyΦ a)
      hα hsub_f with ⟨hnsub, hotf⟩
    refine ⟨.unary, ⟨Φ, Γ, insert (φ.subst x (.var y)) Δ⟩, I', rfl,
      ⟨hI', ?_, mem_insert_all hnsub ?_⟩, fun τ _ ↦ ⟨fun htr ↦ ?_, False.elim⟩⟩
    · intro χ hχ
      rw [TwoValStruct.modelsFO_iff, TwoValStruct.toThreeValStruct_updateObj,
        FOFormula.eval_updateObj_of_not_mem_freeObjs _
          (fun hm ↦ hyΓ (mem_freeObjsFinset.mpr ⟨χ, hχ, hm⟩))]
      exact hΓ_all χ hχ
    · intro χ hχ
      rw [TwoValStruct.modelsFO_iff, TwoValStruct.toThreeValStruct_updateObj,
        FOFormula.eval_updateObj_of_not_mem_freeObjs _
          (fun hm ↦ hyΔ (mem_freeObjsFinset.mpr ⟨χ, hχ, hm⟩))]
      exact hΔ_all χ (Finset.mem_insert_of_mem hχ)
    · rcases htr.2.2 with ⟨rfl, rfl⟩ | ⟨hmem, rfl⟩
      · exact hotf
      · rename_i τ₀
        exact foidOtf_updateObj_le_of_not_mem hyΦ
          ((Finset.mem_union.mp hmem).elim
            (fun hΓm hm ↦ hyΓ (mem_freeObjsFinset.mpr ⟨τ₀, hΓm, hm⟩))
            (fun hΔm hm ↦ hyΔ (mem_freeObjsFinset.mpr ⟨τ₀, hΔm, hm⟩))) hΦ a
  | exL Φ Γ Δ x y φ hy =>
    dsimp only [RuleApp.conclusion] at hΦ hΓ_all hΔ_all ⊢
    simp only [Finset.mem_union, not_or] at hy
    rcases hy with ⟨⟨⟨hyΦ, hyΓ⟩, hyΔ⟩, hyex⟩
    rcases exists_wfi_at_foidOtf hΦ (.ex x φ) with ⟨β, A, hA, hα, heval⟩
    rw [(TwoValStruct.modelsFO_iff I _).mp (hΓ_all _ (Finset.mem_insert_self _ _))] at heval
    rcases (ThreeVal.supT_eq_t_iff _).mp heval with ⟨a, ha⟩
    let I' := I.updateObj y a
    have hI' : I'.ModelsWfDef Φ := modelsWfDef_updateObj_of_not_mem hΦ hyΦ a
    have hsub_t : (φ.subst x (.var y)).eval ((A _).updateObj y a) = .t :=
      (eval_subst_var_fresh _ φ x y hyex a).trans ha.symm
    rcases models_and_otf_le_of_eval_eq_t hI' (isWfInduction_updateObj_of_not_mem hA hyΦ a)
      hα hsub_t with ⟨hmsub, hotf⟩
    refine ⟨.unary, ⟨Φ, insert (φ.subst x (.var y)) Γ, Δ⟩, I', rfl,
      ⟨hI', mem_insert_all hmsub ?_, ?_⟩, fun τ _ ↦ ⟨fun htr ↦ ?_, False.elim⟩⟩
    · intro χ hχ
      rw [TwoValStruct.modelsFO_iff, TwoValStruct.toThreeValStruct_updateObj,
        FOFormula.eval_updateObj_of_not_mem_freeObjs _
          (fun hm ↦ hyΓ (mem_freeObjsFinset.mpr ⟨χ, hχ, hm⟩))]
      exact hΓ_all χ (Finset.mem_insert_of_mem hχ)
    · intro χ hχ
      rw [TwoValStruct.modelsFO_iff, TwoValStruct.toThreeValStruct_updateObj,
        FOFormula.eval_updateObj_of_not_mem_freeObjs _
          (fun hm ↦ hyΔ (mem_freeObjsFinset.mpr ⟨χ, hχ, hm⟩))]
      exact hΔ_all χ hχ
    · rcases htr.2.2 with ⟨rfl, rfl⟩ | ⟨hmem, rfl⟩
      · exact hotf
      · rename_i τ₀
        exact foidOtf_updateObj_le_of_not_mem hyΦ
          ((Finset.mem_union.mp hmem).elim
            (fun hΓm hm ↦ hyΓ (mem_freeObjsFinset.mpr ⟨τ₀, hΓm, hm⟩))
            (fun hΔm hm ↦ hyΔ (mem_freeObjsFinset.mpr ⟨τ₀, hΔm, hm⟩))) hΦ a
  | exR Φ Γ Δ x φ t =>
    dsimp only [RuleApp.conclusion] at hΦ hΓ_all hΔ_all ⊢
    let α := foidOtf Φ (.ex x φ) I
    rcases exists_wfi_at_foidOtf hΦ (.ex x φ) with ⟨β, A, hA, hα, heval⟩
    rw [(eval_twoValStruct_eq_f_iff_not_modelsFO I _).mpr
      (hΔ_all _ (Finset.mem_insert_self _ _))] at heval
    rcases (ThreeVal.supT_eq_f_iff _).mp heval with ⟨hnt, hnu⟩
    have hsub_f : (φ.subst x t).eval (A α) = .f := by
      rw [FOFormula.eval_subst]
      cases hv : φ.eval ((A α).updateObj x (t.eval (A α).interpFunc))
      · rfl
      · exact False.elim (hnu ⟨_, hv.symm⟩)
      · exact False.elim (hnt ⟨_, hv.symm⟩)
    rcases not_models_and_otf_le_of_eval_eq_f hΦ hA hα hsub_f with ⟨hnsub, hotf⟩
    exact ⟨.unary, ⟨Φ, Γ, insert (φ.subst x t) Δ⟩, I, rfl,
      ⟨hΦ, hΓ_all, mem_insert_all hnsub fun χ hχ ↦ hΔ_all χ (Finset.mem_insert_of_mem hχ)⟩,
      fun _ _ ↦ ⟨fun htr ↦ otf_step_one hotf htr.2.2, False.elim⟩⟩
  | eqL Φ Γ Δ x y t s _ _ =>
    dsimp only [RuleApp.conclusion] at hΦ hΓ_all hΔ_all ⊢
    have heq_mod := hΓ_all (.eq t s) (Finset.mem_insert_self _ _)
    have hts : t.eval I.interpFunc = s.eval I.interpFunc := by
      change (@ite _ (t.eval I.interpFunc = s.eval I.interpFunc) (Classical.propDecidable _)
        ThreeVal.t ThreeVal.f) = .t at heq_mod
      split_ifs at heq_mod with h; exact h
    refine ⟨.unary, ⟨Φ, substPairFinset Γ x s y t, substPairFinset Δ x s y t⟩, I, rfl,
      ⟨hΦ, ?_, ?_⟩, fun _ _ ↦ ⟨fun htr ↦ ?_, False.elim⟩⟩
    · intro χ hχ
      rcases mem_substPairFinset.mp hχ with ⟨φ, hφ, rfl⟩
      rw [TwoValStruct.modelsFO_iff, ← FOFormula.eval_substPair_swap_of_eval_eq _ φ x y hts]
      exact hΓ_all _ (Finset.mem_insert_of_mem (mem_substPairFinset.mpr ⟨φ, hφ, rfl⟩))
    · intro χ hχ
      rcases mem_substPairFinset.mp hχ with ⟨ψ, hψ, rfl⟩
      rw [TwoValStruct.modelsFO_iff, ← FOFormula.eval_substPair_swap_of_eval_eq _ ψ x y hts]
      exact hΔ_all _ (mem_substPairFinset.mpr ⟨ψ, hψ, rfl⟩)
    · rcases htr.2.2 with ⟨φ, u, v, rfl, rfl⟩
      rcases exists_wfi_at_foidOtf hΦ (φ.substPair u t v s) with ⟨β, A, hA, hα, heval⟩
      have htsA :
          t.eval (A (foidOtf Φ (φ.substPair u t v s) I)).interpFunc =
            s.eval (A (foidOtf Φ (φ.substPair u t v s) I)).interpFunc := by
        rw [(hA.expands _ hα).2.1]; exact hts
      rw [FOFormula.eval_substPair_swap_of_eval_eq _ φ u v htsA] at heval
      exact foidOtf_le_of_isWfInduction hΦ hA hα
        (heval ▸ eval_twoValStruct_isTwoValued I (φ.substPair u t v s))
  | defR Φ Γ Δ r hr ss hlen =>
    dsimp only [RuleApp.conclusion] at hΦ hΓ_all hΔ_all ⊢
    let α := foidOtf Φ (r.instHead ss) I
    rcases exists_wfi_at_foidOtf hΦ (r.instHead ss) with ⟨β, A, hA, hα, heval⟩
    rw [(eval_twoValStruct_eq_f_iff_not_modelsFO I _).mpr
      (hΔ_all _ (Finset.mem_insert_self _ _))] at heval
    let atA : DomainAtom Dom :=
      ⟨r.headPred, fun j ↦ ((r.headArgs j).simulSubst (substMapOfLists r.vars ss)).eval
        (A α).interpFunc⟩
    have hmerged : evalMergedBody Φ (A α) atA = .f :=
      hA.evalMergedBody_eq_f_of_evalAtom_eq_f (FOIDDef.mem_defPreds.mpr ⟨r, hr, rfl⟩) hα heval
    rw [evalMergedBody_def] at hmerged
    rcases (ThreeVal.supT_eq_f_iff _).mp hmerged with ⟨hnt, hnu⟩
    let as : List Dom := ss.map (FOTerm.eval (A α).interpFunc)
    have hmemS : r.body.eval ((A α).updateObjs r.vars as) ∈
        { v | ∃ r' ∈ Φ, ∃ hrP : r'.headPred = atA.pred, ∃ as' : List Dom,
          as'.length = r'.vars.length ∧
          (∀ i : Fin atA.pred.arity,
            (r'.headArgs (i.cast (congrArg PredSym.arity hrP).symm)).eval
              ((A α).updateObjs r'.vars as').interpFunc = atA.args i) ∧
          v = r'.body.eval ((A α).updateObjs r'.vars as') } :=
      ⟨r, hr, rfl, as, by simp [as, hlen], fun i ↦
        (FOTerm.eval_simulSubst (r.headArgs i) (substMapOfLists r.vars ss)
          (fun _ hf ↦ ((A α).updateObjs_interpFunc_of_arity_ne_zero r.vars as hf).symm)
          (fun z _ ↦ eval_substMapOfLists (A α) hlen z)).symm, rfl⟩
    have hbody_f : (r.instBody ss).eval (A α) = .f := by
      rw [DefRule.instBody_def, FOFormula.eval_simulSubst_substMapOfLists (A α) r.body hlen]
      cases hv : r.body.eval ((A α).updateObjs r.vars as)
      · rfl
      · exact False.elim (hnu (hv ▸ hmemS))
      · exact False.elim (hnt (hv ▸ hmemS))
    rcases not_models_and_otf_le_of_eval_eq_f hΦ hA hα hbody_f with ⟨hnbody, hotf⟩
    exact ⟨.unary, ⟨Φ, Γ, insert (r.instBody ss) Δ⟩, I, rfl,
      ⟨hΦ, hΓ_all, mem_insert_all hnbody fun χ hχ ↦ hΔ_all χ (Finset.mem_insert_of_mem hχ)⟩,
      fun _ _ ↦ ⟨fun htr ↦ otf_step_one hotf htr.2.2, False.elim⟩⟩
  | caseL Φ Γ Δ P hP vs ysOf hlen hnodup hfresh =>
    dsimp only [RuleApp.conclusion] at hΦ hΓ_all hΔ_all ⊢
    have hpos : 0 < foidOtf Φ (.atom P vs) I := foidOtf_pos_of_defPred hP vs hΦ
    rcases exists_wfi_at_foidOtf hΦ (.atom P vs) with ⟨β, A, hA, hα, heval⟩
    rw [(TwoValStruct.modelsFO_iff I _).mp (hΓ_all _ (Finset.mem_insert_self _ _))] at heval
    let atA : DomainAtom Dom := ⟨P, fun j ↦ (vs j).eval I.interpFunc⟩
    have hatA_t : (A (foidOtf Φ (.atom P vs) I)).evalAtom atA = .t := by
      change (A (foidOtf Φ (.atom P vs) I)).interpPred P (fun j ↦ (vs j).eval I.interpFunc) = .t
      rwa [← (hA.expands _ hα).2.1]
    rcases hA.exists_lt_evalMergedBody_eq_t_of_evalAtom_eq_t (atA := atA) hP hα hatA_t with
      ⟨α', hα'lt, _, _, hmerged_t⟩
    rw [evalMergedBody_def] at hmerged_t
    rcases (ThreeVal.supT_eq_t_iff _).mp hmerged_t with ⟨r, hrΦ, hrP, as, has_len, hargs, hbody_eq⟩
    let ys := ysOf r
    have hys_len : ys.length = r.vars.length := hlen r hrΦ hrP
    have hys_nodup : ys.Nodup := hnodup r hrΦ hrP
    have hys_fresh := hfresh r hrΦ hrP
    have hysΦ : ∀ y ∈ ys, y ∉ Φ.freeObjs := fun y hy hm ↦
      hys_fresh y hy (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ hm)))
    have hysΓ : ∀ y ∈ ys, y ∉ freeObjsFinset Γ := fun y hy hm ↦
      hys_fresh y hy (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ hm)))
    have hysΔ : ∀ y ∈ ys, y ∉ freeObjsFinset Δ := fun y hy hm ↦
      hys_fresh y hy (Finset.mem_union_left _ (Finset.mem_union_right _ hm))
    have hysP : ∀ y ∈ ys, y ∉ (FOFormula.atom P vs).freeObjs := fun y hy hm ↦
      hys_fresh y hy (Finset.mem_union_right _ hm)
    let I' := I.updateObjs ys as
    have hI' : I'.ModelsWfDef Φ := modelsWfDef_updateObjs_of_not_mem hΦ hysΦ as
    have hα'β : α' ≤ β := hα'lt.le.trans hα
    have hinst_t : (r.instBody (ys.map FOTerm.var)).eval ((A α').updateObjs ys as) = .t := by
      rw [DefRule.instBody_def, hbody_eq]
      exact FOFormula.eval_simulSubst r.body (substMapOfLists r.vars (ys.map FOTerm.var))
        (fun f hf ↦ by
          rw [ThreeValStruct.updateObjs_interpFunc_of_arity_ne_zero _ _ _ hf,
            ThreeValStruct.updateObjs_interpFunc_of_arity_ne_zero _ _ _ hf])
        (fun Q _ ↦ by simp only [ThreeValStruct.updateObjs_interpPred])
        (fun z hz ↦ eval_substMapOfLists_vars_of_nodup (A α') hys_len has_len hys_nodup
          fun hnot hyz ↦ hysΦ z hyz (FOIDDef.mem_freeObjs.mpr ⟨r, hrΦ,
            Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hz, hnot⟩⟩))
    rcases models_and_otf_le_of_eval_eq_t hI' (isWfInduction_updateObjs_of_not_mem hA hysΦ as)
      hα'β hinst_t with ⟨hm_inst, hotf_le⟩
    have hotf_inst : foidOtf Φ (r.instBody (ys.map FOTerm.var)) I' < foidOtf Φ (.atom P vs) I :=
      lt_of_le_of_lt hotf_le hα'lt
    have hm_aux : ∀ χ ∈ caseAuxEqs vs r hrP ys, I'.ModelsFO χ ∧
        foidOtf Φ χ I' < foidOtf Φ (.atom P vs) I := by
      intro χ hχ
      rcases mem_caseAuxEqs.mp hχ with ⟨j, rfl⟩
      refine ⟨?_, by rw [foidOtf_eq_formula]; exact hpos⟩
      have hlhs_eq : (vs j).eval I'.toThreeValStruct.interpFunc = atA.args j := by
        rw [TwoValStruct.toThreeValStruct_updateObjs,
          eval_term_updateObjs_of_not_mem_freeObjs _
            (fun y hy hm ↦ hysP y hy (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hm⟩))]
        rfl
      have hrhs_eq : ((r.headArgs (j.cast (congrArg PredSym.arity hrP).symm)).simulSubst
          (substMapOfLists r.vars (ys.map FOTerm.var))).eval I'.toThreeValStruct.interpFunc =
          atA.args j := by
        rw [TwoValStruct.toThreeValStruct_updateObjs, ← hargs j,
          ← (ThreeValStruct.updateObjs_leP
            (leP_toThreeValStruct_of_isWfInduction hΦ hA hα'β) ys as).2.1]
        exact FOTerm.eval_simulSubst _ _
          (fun f hf ↦ by
            rw [ThreeValStruct.updateObjs_interpFunc_of_arity_ne_zero _ _ _ hf,
              ThreeValStruct.updateObjs_interpFunc_of_arity_ne_zero _ _ _ hf])
          (fun z hz ↦ eval_substMapOfLists_vars_of_nodup (A α') hys_len has_len hys_nodup
            fun hnot hyz ↦ hysΦ z hyz (FOIDDef.mem_freeObjs.mpr ⟨r, hrΦ,
              Finset.mem_filter.mpr ⟨Finset.mem_union_left _
                (Finset.mem_biUnion.mpr ⟨_, Finset.mem_univ _, hz⟩), hnot⟩⟩))
      change (@ite _ (_ = _) (Classical.propDecidable _) ThreeVal.t ThreeVal.f) = .t
      rw [hlhs_eq, hrhs_eq, ite_eq_left rfl]
    refine ⟨.caseRule r, casePremise Φ Γ Δ vs r hrP ys, I', dite_eq_left ⟨hrΦ, hrP⟩,
      ⟨hI', mem_insert_all hm_inst ?_, ?_⟩, fun τ τ' ↦ ⟨fun htr ↦ ?_, fun hpr ↦ ?_⟩⟩
    · intro χ hχ
      rcases Finset.mem_union.mp hχ with hΓm | haux
      · rw [TwoValStruct.modelsFO_iff, TwoValStruct.toThreeValStruct_updateObjs,
          eval_updateObjs_of_not_mem_freeObjs _
            (fun y hy hm ↦ hysΓ y hy (mem_freeObjsFinset.mpr ⟨χ, hΓm, hm⟩))]
        exact hΓ_all χ (Finset.mem_insert_of_mem hΓm)
      · exact (hm_aux χ haux).1
    · intro χ hχ
      rw [TwoValStruct.modelsFO_iff, TwoValStruct.toThreeValStruct_updateObjs,
        eval_updateObjs_of_not_mem_freeObjs _
          (fun y hy hm ↦ hysΔ y hy (mem_freeObjsFinset.mpr ⟨χ, hχ, hm⟩))]
      exact hΔ_all χ hχ
    · rcases htr with ⟨_, _, _, ⟨rfl, rfl | haux⟩ | ⟨hmem, rfl⟩⟩
      · exact hotf_inst.le
      · exact (hm_aux τ' haux).2.le
      · exact foidOtf_updateObjs_le_of_not_mem hysΦ
          ((Finset.mem_union.mp hmem).elim
            (fun hΓm y hy hm ↦ hysΓ y hy (mem_freeObjsFinset.mpr ⟨τ', hΓm, hm⟩))
            (fun hΔm y hy hm ↦ hysΔ y hy (mem_freeObjsFinset.mpr ⟨τ', hΔm, hm⟩))) hΦ as
    · rcases hpr with ⟨_, rfl, rfl | haux⟩
      · exact hotf_inst
      · exact (hm_aux τ' haux).2

/-! ### Appendix B.1: Instantiation of $\mathrm{SC}_{\mathrm{FO(ID)}}^\infty$ -/

/-- The generic logic corresponding to $\mathrm{SC}_{\mathrm{FO(ID)}}^\infty$, with
premise-tagged $\mathrm{FO(ID)}$-sequents, domain-indexed two-valued structures, well-founded
sequent satisfaction, and concrete `RuleApp` rule applications. -/
abbrev foidGenericLogic : GenericLogic where
  Seqs := Option PremTag × FOIDSequent
  Interp := Sigma TwoValStruct
  modelsSet := { p | p.2.2.ModelsWf p.1.2 }
  Rules := RuleApp

/-- Converts an $\mathrm{SC}_{\mathrm{FO(ID)}}^\infty$-pre-proof $\mathcal{D}$ into a generic
$\mathrm{SC}^\infty$-pre-proof over `Option PremTag × Node`. -/
def InfDerivation.toGenPreProof {Node : Type*} (D : InfDerivation Node)
    (hpre : D.IsPreProof) : GenPreProof foidGenericLogic (Option PremTag × Node) where
  edgeSet := { pq | ∃ tag : PremTag, pq.2.1 = some tag ∧ D.edgeTag pq.1.2 pq.2.2 = some tag }
  root := (none, D.root)
  label p := (p.1, D.label p.2)
  rule p :=
    (D.ruleApp p.2).get
      (Option.isSome_iff_ne_none.mpr (mt (D.rule_eq_none_iff p.2).mpr (hpre p.2)))

/-- Admissibility predicate characterizing generic pre-proofs over `foidGenericLogic` whose edges
and labels form valid premise-tagged `RuleApp` steps. -/
def IsFOIDAdmissible {Node : Type} (G : GenPreProof foidGenericLogic Node) : Prop :=
  ∀ n : Node,
    (G.rule n).conclusion = (G.label n).2 ∧
    (∀ m : Node, G.edge n m →
      ∃ tag : PremTag, (G.label m).1 = some tag ∧
        (G.rule n).premSequent tag = some (G.label m).2) ∧
    (∀ (tag : PremTag) (S' : FOIDSequent),
      (G.rule n).premSequent tag = some S' →
      ∃ m : Node, G.edge n m ∧ G.label m = (some tag, S'))

/-- Every `InfDerivation` pre-proof lifts to an admissible generic pre-proof. -/
theorem InfDerivation.isFOIDAdmissible_toGenPreProof {Node : Type} (D : InfDerivation Node)
    (hpre : D.IsPreProof) : IsFOIDAdmissible (D.toGenPreProof hpre) := by
  intro ⟨t, n⟩
  have hsome : (D.ruleApp n).isSome :=
    Option.isSome_iff_ne_none.mpr (mt (D.rule_eq_none_iff n).mpr (hpre n))
  rcases D.valid_step n _ (Option.some_get hsome).symm with ⟨hconc, hprem, hex⟩
  refine ⟨hconc, ?_, ?_⟩
  · rintro ⟨_, m⟩ ⟨tag, rfl, htag⟩; exact ⟨tag, rfl, hprem m tag htag⟩
  · intro tag S' hpS'
    rcases hex tag S' hpS' with ⟨m, htag⟩
    exact ⟨(some tag, m), ⟨tag, rfl, htag⟩,
      congrArg (Prod.mk (some tag)) (Option.some.inj ((hprem m tag htag).symm.trans hpS'))⟩

/-- Trace pair function $\mathrm{TPair}$ for `foidGenericLogic`. -/
noncomputable def foidTPair (τ τ' : FOIDDef × FOFormula)
    (S : Option PremTag × FOIDSequent) (app : RuleApp)
    (S' : Option PremTag × FOIDSequent) : Fin 3 :=
  match S'.1 with
  | none => 0
  | some tag =>
    @ite _ (S.2.defn = τ.1 ∧ τ.2 ∈ S.2.lhs ∪ S.2.rhs ∧
        S'.2.defn = τ'.1 ∧ τ'.2 ∈ S'.2.lhs ∪ S'.2.rhs ∧ τ.1 = τ'.1 ∧
        app.conclusion = S.2 ∧ app.premSequent tag = some S'.2) (Classical.propDecidable _)
      (@ite _ (app.stepProgress tag τ.2 τ'.2) (Classical.propDecidable _) 2
        (@ite _ (app.stepTrace tag τ.2 τ'.2) (Classical.propDecidable _) 1 0))
      0

/-- Brotherston trace criteria (`TVal`, `TPair`, and ordinal trace function $\sigma$) for
`foidGenericLogic`. -/
noncomputable def foidGenTraceCriteria :
    GenTraceCriteria foidGenericLogic IsFOIDAdmissible where
  TSet := FOIDDef × FOFormula
  tvalSet := { p | p.2.2.defn = p.1.1 ∧ p.1.2 ∈ p.2.2.lhs ∪ p.2.2.rhs }
  tval_finite S := by
    refine Set.Finite.subset (({S.2.defn} : Finset FOIDDef) ×ˢ (S.2.lhs ∪ S.2.rhs)).finite_toSet ?_
    rintro ⟨Φ, φ⟩ ⟨hΦ, hmem⟩
    exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr hΦ.symm, hmem⟩)
  tpair := foidTPair
  tpair_zero_of_not_tval τ τ' S app S' hnot := by
    rcases S' with ⟨_ | tag, S₂⟩
    · rfl
    · dsimp only [foidTPair]; rw [ite_eq_right]
      rintro ⟨h1, h2, h3, h4, _⟩
      exact hnot.elim (fun hn ↦ hn ⟨h1, h2⟩) (fun hn ↦ hn ⟨h3, h4⟩)
  otf τ I := foidOtf τ.1 τ.2 I.2
  step_descent G hadm Isig n hnot := by
    rcases Isig with ⟨Dom, I⟩
    have hcm : (G.rule n).conclusion.IsCountermodel I := by
      rw [(hadm n).1]; exact (FOIDSequent.isCountermodel_iff_not_modelsWf _ I).mpr hnot
    rcases (G.rule n).countermodel_step_descent I hcm with ⟨tag, S', I', hprem, hcm', hord⟩
    rcases (hadm n).2.2 tag S' hprem with ⟨n', hed, hlbl⟩
    refine ⟨n', ⟨Dom, I'⟩, hed, ?_, fun ⟨Φ, φ⟩ ⟨Φ', φ'⟩ ↦ ?_⟩
    · change ¬ (G.label n').2.ModelsWf I'; rw [hlbl]
      exact (FOIDSequent.isCountermodel_iff_not_modelsWf S' I').mp hcm'
    · have hconc_def : (G.rule n).conclusion.defn = (G.label n).2.defn :=
        congrArg FOIDSequent.defn (hadm n).1
      constructor <;> intro htp <;> rw [hlbl] at htp <;> dsimp only [foidTPair] at htp
      · split_ifs at htp with hbase hpr htr
        · cases htp
        · rcases hbase with ⟨rfl, _, hS'def, _, _, _⟩
          rw [← hS'def, ← hconc_def]; exact (hord φ φ').1 htr
        · cases htp
        · cases htp
      · split_ifs at htp with hbase hpr htr
        · rcases hbase with ⟨rfl, _, hS'def, _, _, _⟩
          rw [← hS'def, ← hconc_def]; exact (hord φ φ').2 hpr
        · cases htp
        · cases htp
        · cases htp

private theorem InfDerivation.defn_eq_along_path {Node : Type*} (D : InfDerivation Node)
    {π : ℕ → Node} (hpath : D.IsInfPath π) (i : ℕ) :
    (D.label (π i)).defn = (D.label (π 0)).defn := by
  induction i with | zero => rfl | succ i ih => exact (D.defn_eq_of_edge (hpath i)).trans ih

/-- An $\mathrm{SC}_{\mathrm{FO(ID)}}^\infty$-pre-proof satisfies the generalized trace condition
with respect to `foidGenTraceCriteria` if and only if it satisfies the formula trace condition. -/
theorem prop_instance_generic_inf_calculus {Node : Type*} (D : InfDerivation Node)
    (hpre : D.IsPreProof) :
    foidGenTraceCriteria.HasGenTraceCondition (D.toGenPreProof hpre) ↔ D.HasTraceCondition := by
  let G := D.toGenPreProof hpre
  have hrule_eq : ∀ p : Option PremTag × Node, D.ruleApp p.2 = some (G.rule p) := fun p ↦
    (Option.some_get
      (Option.isSome_iff_ne_none.mpr (mt (D.rule_eq_none_iff p.2).mpr (hpre p.2)))).symm
  constructor
  · intro hgen π ⟨hroot, hpath⟩
    let πG : ℕ → Option PremTag × Node := fun i ↦
      match i with | 0 => (none, D.root) | j + 1 => (D.edgeTag (π j) (π (j + 1)), π (j + 1))
    have hπG_snd : ∀ i : ℕ, (πG i).2 = π i := fun i ↦ by
      cases i with | zero => exact hroot.symm | succ _ => rfl
    have hbrG : G.IsInfBranch πG := ⟨rfl, fun i ↦ by
      rcases Option.isSome_iff_exists.mp (hpath i) with ⟨tag, htag⟩
      exact ⟨tag, htag, by rw [hπG_snd i]; exact htag⟩⟩
    rcases hgen πG hbrG with ⟨k, τG, htrG, hprG⟩
    refine ⟨k, fun i ↦ (τG i).2, fun i ↦ ?_, fun m ↦ ?_⟩
    · have hpair : foidTPair (τG i) (τG (i + 1)) (G.label (πG (k + i))) (G.rule (πG (k + i)))
          (G.label (πG (k + i + 1))) ≠ 0 := htrG i
      rcases Option.isSome_iff_exists.mp (hpath (k + i)) with ⟨tag, htag⟩
      have happ_ki : D.ruleApp (π (k + i)) = some (G.rule (πG (k + i))) := by
        rw [← hπG_snd (k + i)]; exact hrule_eq _
      have hlbl_next : G.label (πG (k + i + 1)) = (some tag, D.label (π (k + i + 1))) :=
        Prod.ext htag rfl
      rw [hlbl_next] at hpair; dsimp only [foidTPair] at hpair
      split_ifs at hpair with hbase hpr htr
      · exact ⟨G.rule (πG (k + i)), tag, happ_ki, htag, RuleApp.stepProgress_imp_stepTrace hpr⟩
      · exact ⟨G.rule (πG (k + i)), tag, happ_ki, htag, htr⟩
      · exact False.elim (hpair rfl)
      · exact False.elim (hpair rfl)
    · rcases hprG m with ⟨i, him, hpair⟩
      change foidTPair (τG i) (τG (i + 1)) (G.label (πG (k + i))) (G.rule (πG (k + i)))
        (G.label (πG (k + i + 1))) = 2 at hpair
      rcases Option.isSome_iff_exists.mp (hpath (k + i)) with ⟨tag, htag⟩
      have happ_ki : D.ruleApp (π (k + i)) = some (G.rule (πG (k + i))) := by
        rw [← hπG_snd (k + i)]; exact hrule_eq _
      have hlbl_next : G.label (πG (k + i + 1)) = (some tag, D.label (π (k + i + 1))) :=
        Prod.ext htag rfl
      rw [hlbl_next] at hpair; dsimp only [foidTPair] at hpair
      split_ifs at hpair with hbase hpr htr
      · exact ⟨i, him, G.rule (πG (k + i)), tag, happ_ki, htag, hpr⟩
      · cases hpair
      · cases hpair
      · cases hpair
  · intro htc πG ⟨hrootG, hpathG⟩
    let π : ℕ → Node := fun i ↦ (πG i).2
    have hpath : D.IsInfPath π := fun i ↦ by
      rcases hpathG i with ⟨tag, _, htag⟩; exact Option.isSome_iff_exists.mpr ⟨tag, htag⟩
    rcases htc π ⟨congrArg Prod.snd hrootG, hpath⟩ with ⟨k, τ, htr, hpr⟩
    let Φ := (D.label (π 0)).defn
    have hstepG : ∀ i (app : RuleApp) (tag : PremTag),
        D.ruleApp (π (k + i)) = some app →
        D.edgeTag (π (k + i)) (π (k + i + 1)) = some tag →
        app.stepTrace tag (τ i) (τ (i + 1)) →
        G.label (πG (k + i + 1)) = (some tag, D.label (π (k + i + 1))) ∧
        G.rule (πG (k + i)) = app ∧
        ((G.label (πG (k + i))).2.defn = Φ ∧
          τ i ∈ (G.label (πG (k + i))).2.lhs ∪ (G.label (πG (k + i))).2.rhs ∧
          (D.label (π (k + i + 1))).defn = Φ ∧
          τ (i + 1) ∈ (D.label (π (k + i + 1))).lhs ∪ (D.label (π (k + i + 1))).rhs ∧
          Φ = Φ ∧ app.conclusion = (G.label (πG (k + i))).2 ∧
          app.premSequent tag = some (D.label (π (k + i + 1)))) := by
      intro i app tag happ htag hstep
      rcases hpathG (k + i) with ⟨tag', hfst', htag'⟩
      cases Option.some.inj (htag.symm.trans htag')
      have happ_eq : G.rule (πG (k + i)) = app :=
        Option.some.inj ((hrule_eq (πG (k + i))).symm.trans happ)
      rcases D.valid_step (π (k + i)) app happ with ⟨hconc, hprem, _⟩
      rcases RuleApp.stepTrace_mem hstep with ⟨hmem_c, S', hpS', hmem_p⟩
      have hS'_eq : S' = D.label (π (k + i + 1)) :=
        Option.some.inj (hpS'.symm.trans (hprem _ tag htag))
      subst hS'_eq
      have hlbl_cur : (G.label (πG (k + i))).2 = D.label (π (k + i)) := rfl
      exact ⟨Prod.ext hfst' rfl, happ_eq, D.defn_eq_along_path hpath (k + i),
        by rw [hlbl_cur, ← hconc]; exact hmem_c,
        D.defn_eq_along_path hpath (k + i + 1), hmem_p, rfl, hconc, hpS'⟩
    refine ⟨k, fun i ↦ (Φ, τ i), fun i ↦ ?_, fun m ↦ ?_⟩
    · rcases htr i with ⟨app, tag, happ, htag, hstep⟩
      rcases hstepG i app tag happ htag hstep with ⟨hlblG, happ_eq, hbase⟩
      change foidTPair (Φ, τ i) (Φ, τ (i + 1)) (G.label (πG (k + i))) (G.rule (πG (k + i)))
        (G.label (πG (k + i + 1))) ≠ 0
      rw [hlblG, happ_eq]; dsimp only [foidTPair]
      rw [ite_eq_left hbase]
      by_cases hp2 : app.stepProgress tag (τ i) (τ (i + 1))
      · rw [ite_eq_left hp2]; decide
      · rw [ite_eq_right hp2, ite_eq_left hstep]; decide
    · rcases hpr m with ⟨i, him, app, tag, happ, htag, hstepP⟩
      rcases hstepG i app tag happ htag (RuleApp.stepProgress_imp_stepTrace hstepP) with
        ⟨hlblG, happ_eq, hbase⟩
      refine ⟨i, him, ?_⟩
      change foidTPair (Φ, τ i) (Φ, τ (i + 1)) (G.label (πG (k + i))) (G.rule (πG (k + i)))
        (G.label (πG (k + i + 1))) = 2
      rw [hlblG, happ_eq]; dsimp only [foidTPair]; rw [ite_eq_left hbase, ite_eq_left hstepP]

/-! ### Section 5 & Section 4: Soundness of Infinitary and Cyclic Calculi -/

/-- Universe-polymorphic soundness of $\mathrm{SC}_{\mathrm{FO(ID)}}^\infty$: every proof `D` of a
sequent `S` is satisfied under the well-founded semantics by every two-valued structure over any
domain universe `Type u`. -/
theorem InfDerivation.modelsWf_of_isInfProofOf {Node : Type*} {D : InfDerivation Node}
    {S : FOIDSequent} (hD : D.IsInfProofOf S) {Dom : Type u} (I₀ : TwoValStruct Dom) :
    S.ModelsWf I₀ := by
  rcases hD with ⟨rfl, hpre, htrace⟩
  by_contra hnot₀
  have hcm₀ : (D.label D.root).IsCountermodel I₀ :=
    (FOIDSequent.isCountermodel_iff_not_modelsWf _ I₀).mpr hnot₀
  let State := { p : Node × TwoValStruct Dom // (D.label p.1).IsCountermodel p.2 }
  have hstep : ∀ s : State, ∃ (s' : State) (app : RuleApp) (tag : PremTag),
      D.ruleApp s.1.1 = some app ∧ D.edgeTag s.1.1 s'.1.1 = some tag ∧
      ∀ τ τ' : FOFormula,
        (app.stepTrace tag τ τ' →
          foidOtf (D.label s'.1.1).defn τ' s'.1.2 ≤ foidOtf (D.label s.1.1).defn τ s.1.2) ∧
        (app.stepProgress tag τ τ' →
          foidOtf (D.label s'.1.1).defn τ' s'.1.2 < foidOtf (D.label s.1.1).defn τ s.1.2) :=
    fun ⟨⟨n, I⟩, hcm⟩ ↦ by
      rcases Option.isSome_iff_exists.mp
        (Option.isSome_iff_ne_none.mpr (mt (D.rule_eq_none_iff n).mpr (hpre n))) with ⟨app, happ⟩
      rcases D.valid_step n app happ with ⟨hconc, hprem, hex⟩
      rcases app.countermodel_step_descent I (hconc.symm ▸ hcm) with
        ⟨tag, S', I', hpS', hcm', hord⟩
      rcases hex tag S' hpS' with ⟨n', htag⟩
      have hn'_lbl : D.label n' = S' := Option.some.inj ((hprem n' tag htag).symm.trans hpS')
      refine ⟨⟨(n', I'), hn'_lbl.symm ▸ hcm'⟩, app, tag, happ, htag, fun τ τ' ↦ ?_⟩
      change (app.stepTrace tag τ τ' →
          foidOtf (D.label n').defn τ' I' ≤ foidOtf (D.label n).defn τ I) ∧
        (app.stepProgress tag τ τ' →
          foidOtf (D.label n').defn τ' I' < foidOtf (D.label n).defn τ I)
      rw [hn'_lbl, ← hconc]; exact hord τ τ'
  let nextState : State → State := fun s ↦ Classical.choose (hstep s)
  have hnext := fun s : State ↦ Classical.choose_spec (hstep s)
  let sSeq : ℕ → State := fun i ↦ Nat.rec ⟨(D.root, I₀), hcm₀⟩ (fun _ s ↦ nextState s) i
  have hbranch : D.IsInfBranch (fun i ↦ (sSeq i).1.1) := ⟨rfl, fun i ↦ by
    rcases hnext (sSeq i) with ⟨_, tag, _, htag, _⟩
    exact Option.isSome_iff_exists.mpr ⟨tag, htag⟩⟩
  rcases htrace (fun i ↦ (sSeq i).1.1) hbranch with ⟨k, τ, htr, hpr⟩
  refine no_infinitely_progressing_ordinal_seq
    (α := fun i ↦ foidOtf (D.label (sSeq (k + i)).1.1).defn (τ i) (sSeq (k + i)).1.2)
    (fun i ↦ ?_) (fun m ↦ ?_)
  · rcases hnext (sSeq (k + i)) with ⟨app, tag, happ, htag, hord⟩
    rcases htr i with ⟨app', tag', happ', htag', hst⟩
    cases happ.symm.trans happ'; cases htag.symm.trans htag'
    exact (hord (τ i) (τ (i + 1))).1 hst
  · rcases hpr m with ⟨i, him, app', tag', happ', htag', hsp⟩
    rcases hnext (sSeq (k + i)) with ⟨app, tag, happ, htag, hord⟩
    cases happ.symm.trans happ'; cases htag.symm.trans htag'
    exact ⟨i, him, (hord (τ i) (τ (i + 1))).2 hsp⟩

/-- Soundness of the infinitary sequent calculus $\mathrm{SC}_{\mathrm{FO(ID)}}^\infty$, obtained
via Brotherston's generic infinitary calculus (`foidGenTraceCriteria.soundness` and
`prop_instance_generic_inf_calculus`). -/
theorem thm_soundness_inf {S : FOIDSequent} (h : S.IsInfProvable) : S.IsWfValid := by
  rcases h with ⟨Node, D, rfl, hpre, htrace⟩
  intro Dom I
  exact foidGenTraceCriteria.soundness (D.toGenPreProof hpre)
    (D.isFOIDAdmissible_toGenPreProof hpre)
    ((prop_instance_generic_inf_calculus D hpre).mpr htrace) ⟨Dom, I⟩

/-- The graph $\mathcal{G}_{\mathcal{P}}$ of every cyclic proof $\mathcal{P}$ of $S$ is an
$\mathrm{SC}_{\mathrm{FO(ID)}}^\infty$-proof of $S$. -/
theorem CycPreProof.isInfProofOf_toGraph {Node : Type*} [Fintype Node] [DecidableEq Node]
    {P : CycPreProof Node} {S : FOIDSequent} (hP : P.IsCycProofOf S) :
    P.toGraph.IsInfProofOf S := by
  refine ⟨hP.1, fun n hnone ↦ ?_, hP.2⟩
  have hnone' := (P.toGraph.rule_eq_none_iff n).mp hnone
  change (if P.deriv.ruleApp n = none then P.deriv.ruleApp (P.repeatFun n)
    else P.deriv.ruleApp n) = none at hnone'
  split_ifs at hnone' with hbud
  · exact P.repeat_not_bud n ((P.deriv.rule_eq_none_iff n).mpr hbud)
      ((P.deriv.rule_eq_none_iff _).mpr hnone')
  · exact hbud hnone'

/-- Soundness of the cyclic sequent calculus $\mathrm{SC}_{\mathrm{FO(ID)}}^\circlearrowleft$. -/
theorem thm_soundness_cyc {S : FOIDSequent} (h : S.IsCycProvable) : S.IsWfValid := by
  rcases h with ⟨Node, _, _, P, hP⟩
  exact thm_soundness_inf ⟨Node, P.toGraph, P.isInfProofOf_toGraph hP⟩

/-- Soundness of both $\mathrm{SC}_{\mathrm{FO(ID)}}^\infty$ and
$\mathrm{SC}_{\mathrm{FO(ID)}}^\circlearrowleft$: every sequent admitting an infinitary proof or a
cyclic proof is valid under the well-founded semantics. -/
theorem thm_soundness (S : FOIDSequent) (h : S.IsInfProvable ∨ S.IsCycProvable) : S.IsWfValid :=
  h.elim (thm_soundness_inf (S := S)) (thm_soundness_cyc (S := S))

/-! ### Section 4: Empty-Sequent Validity and Non-Totality -/

/-- An empty-sided $\mathrm{FO(ID)}$-sequent $\Phi \vdash \emptyset$ is valid under the
well-founded semantics if and only if $\Phi$ has no two-valued models. -/
theorem emptySequent_isWfValid_iff_not_modelsWfDef (Φ : FOIDDef) :
    (⟨Φ, ∅, ∅⟩ : FOIDSequent).IsWfValid ↔
      ∀ (D : Type) (I : TwoValStruct D), ¬ I.ModelsWfDef Φ := by
  refine ⟨fun hval D I hmod ↦ ?_, fun hno D I hmod _ ↦ False.elim (hno D I hmod)⟩
  rcases hval D I hmod (fun _ h ↦ False.elim (Finset.notMem_empty _ h)) with ⟨_, h, _⟩
  exact Finset.notMem_empty _ h

/-- If $\Phi \vdash \emptyset$ is valid under the well-founded semantics, then $\Phi$ is not total
in any context $\mathcal{O}$ (its unique well-founded model in every context is strictly
three-valued). -/
theorem not_isTotalInContext_of_emptySequent_isWfValid {Φ : FOIDDef}
    (hval : (⟨Φ, ∅, ∅⟩ : FOIDSequent).IsWfValid) (D : Type) (O : TwoValStruct D) :
    ¬ Φ.IsTotalInContext O := by
  rintro ⟨_, ⟨β, A, hterm, rfl⟩, htwo⟩
  let I : TwoValStruct D :=
    { voc := (A β).voc
      interpFunc := (A β).interpFunc
      interpPred := fun P args ↦ decide ((A β).interpPred P args = .t) }
  have hI_eq : I.toThreeValStruct = A β :=
    ThreeValStruct.ext rfl rfl (funext fun P ↦ funext fun args ↦ by
      change Bool.toThreeVal (decide ((A β).interpPred P args = .t)) = (A β).interpPred P args
      have hv := htwo P args
      cases h : (A β).interpPred P args
      · rfl
      · exact False.elim (hv h)
      · rfl)
  have hexpβ := hterm.1.expands β le_rfl
  have hexp_iff : ∀ B : ThreeValStruct D, B.ExpandsContext Φ O ↔ B.ExpandsContext Φ I :=
    fun B ↦ ⟨fun ⟨hv, hf, hp⟩ ↦ ⟨hv.trans hexpβ.1.symm, hf.trans hexpβ.2.1.symm, fun P hP args ↦ by
        rw [hp P hP args, ← hexpβ.2.2 P hP args, ← hI_eq]; rfl⟩,
      fun ⟨hv, hf, hp⟩ ↦ ⟨hv.trans hexpβ.1, hf.trans hexpβ.2.1, fun P hP args ↦ by
        rw [hp P hP args, ← TwoValStruct.toThreeValStruct_interpPred, hI_eq, hexpβ.2.2 P hP args]⟩⟩
  have hinit_eq : initThreeValStruct Φ O = initThreeValStruct Φ I :=
    ThreeValStruct.ext hexpβ.1.symm hexpβ.2.1.symm (funext fun P ↦ funext fun args ↦ by
      change (if P ∈ Φ.defPreds then ThreeVal.u else Bool.toThreeVal (O.interpPred P args)) =
        (if P ∈ Φ.defPreds then ThreeVal.u else I.toThreeValStruct.interpPred P args)
      split_ifs with hP
      · rfl
      · rw [hI_eq, hexpβ.2.2 P hP args])
  have hI_mod : I.ModelsWfDef Φ := by
    refine ⟨β, A, ⟨⟨fun i hi ↦ (hexp_iff (A i)).mp (hterm.1.expands i hi),
      hinit_eq ▸ hterm.1.init_zero, hterm.1.succ_step, fun lam hlam hlim ↦ ?_⟩, hterm.2⟩, hI_eq⟩
    rcases hterm.1.limit_step lam hlam hlim with ⟨hexpL, hleL, hminL⟩
    exact ⟨(hexp_iff (A lam)).mp hexpL, hleL, fun B hB ↦ hminL B ((hexp_iff B).mpr hB)⟩
  exact (emptySequent_isWfValid_iff_not_modelsWfDef Φ).mp hval D I hI_mod

/-! ### Source Erratum Counterexample: Unindexed Set-Sequent Derivations -/

/-- Unindexed one-step trace relation depending only on `(R, S, S')`, without identifying which
premise branch or concrete `RuleApp` produced `S'`. -/
def UnindexedOneStepTrace (R : SCFORule) (S S' : FOIDSequent) (τ τ' : FOFormula) : Prop :=
  ∃ (app : RuleApp) (tag : PremTag),
    app.rule = R ∧ app.conclusion = S ∧ app.premSequent tag = some S' ∧ app.stepTrace tag τ τ'

/-- Unindexed one-step progression relation depending only on `(R, S, S')`. -/
def UnindexedOneStepProgress (R : SCFORule) (S S' : FOIDSequent) (τ τ' : FOFormula) : Prop :=
  ∃ (app : RuleApp) (tag : PremTag),
    app.rule = R ∧ app.conclusion = S ∧ app.premSequent tag = some S' ∧ app.stepProgress tag τ τ'

/-- Unindexed set-sequent derivation in which nodes carry only an `SCFORule` tag and child labels
are equated as a set of sequents with the premise sequents of some matching rule application. -/
structure UnindexedSetInfDerivation (Node : Type*) where
  /-- Directed edge relation $E \subseteq N \times N$. -/
  edgeSet : Set (Node × Node)
  /-- Root node $r \in N$. -/
  root : Node
  /-- Sequent labeling $\lambda : N \to \mathsf{Seqs}$. -/
  label : Node → FOIDSequent
  /-- Partial rule-tag labeling $\rho : N \rightharpoonup \mathrm{SCFORule}$. -/
  rule : Node → Option SCFORule
  /-- Child sequents match the set of premise sequents of some application of `rule n`. -/
  valid_step : ∀ n R, rule n = some R →
    ∃ app : RuleApp, app.rule = R ∧ app.conclusion = label n ∧
      { S' | ∃ m, (n, m) ∈ edgeSet ∧ label m = S' } =
        { S' | ∃ tag ∈ app.premTags, app.premSequent tag = some S' }
  /-- Buds have no outgoing edges. -/
  bud_no_child : ∀ n, rule n = none → ∀ m, (n, m) ∉ edgeSet

/-- Directed edge relation in an unindexed set-sequent derivation. -/
@[expose] def UnindexedSetInfDerivation.edge {Node : Type*} (D : UnindexedSetInfDerivation Node)
    (n m : Node) : Prop :=
  (n, m) ∈ D.edgeSet

/-- Provability in the unindexed set-sequent formulation of
$\mathrm{SC}_{\mathrm{FO(ID)}}^\infty$. -/
def IsUnindexedInfProvable (S : FOIDSequent) : Prop :=
  ∃ (Node : Type) (D : UnindexedSetInfDerivation Node),
    D.label D.root = S ∧
    (∀ n : Node, D.rule n ≠ none) ∧
    ∀ π : ℕ → Node, (π 0 = D.root ∧ ∀ i : ℕ, D.edge (π i) (π (i + 1))) →
      ∃ (k : ℕ) (τ : ℕ → FOFormula),
        (∀ i : ℕ, ∃ R : SCFORule, D.rule (π (k + i)) = some R ∧
          UnindexedOneStepTrace R (D.label (π (k + i))) (D.label (π (k + i + 1)))
            (τ i) (τ (i + 1))) ∧
        (∀ m : ℕ, ∃ i ≥ m, ∃ R : SCFORule, D.rule (π (k + i)) = some R ∧
          UnindexedOneStepProgress R (D.label (π (k + i))) (D.label (π (k + i + 1)))
            (τ i) (τ (i + 1)))

private abbrev cexPSym : PredSym := PredSym.ofProp 0
private abbrev cexQSym : PredSym := PredSym.ofProp 1
private abbrev cexPAtom : FOFormula := .atom cexPSym Fin.elim0
private abbrev cexQAtom : FOFormula := .atom cexQSym Fin.elim0
private abbrev cexPFromTop : DefRule := ⟨[], cexPSym, Fin.elim0, .top⟩
private abbrev cexPFromQ : DefRule := ⟨[], cexPSym, Fin.elim0, cexQAtom⟩
private abbrev cexQFromP : DefRule := ⟨[], cexQSym, Fin.elim0, cexPAtom⟩
private abbrev cexDef : FOIDDef := {cexPFromTop, cexPFromQ, cexQFromP}
private abbrev cexSeq0 : FOIDSequent := ⟨cexDef, {cexPAtom, cexQAtom, .top}, ∅⟩
private abbrev cexSeq1 : FOIDSequent := ⟨cexDef, {cexQAtom, .top}, ∅⟩

private theorem substMapOfLists_nil_nil : substMapOfLists [] [] = FOTerm.var := by funext _; rfl

private theorem cexSeq0_not_isWfValid : ¬ cexSeq0.IsWfValid := by
  let M : TwoValStruct Unit :=
    { voc := {.pred cexPSym, .pred cexQSym}
      interpFunc := fun _ _ ↦ ()
      interpPred := fun P _ ↦ decide (P = cexPSym ∨ P = cexQSym) }
  intro hval
  have hcm : cexSeq0.IsCountermodel M := by
    refine ⟨?_, ?_, fun _ h ↦ by simp at h⟩
    · rcases (existsUnique_wfModel cexDef M).exists with ⟨W, hW⟩
      change IsWfModel cexDef M M.toThreeValStruct
      suffices hWeq : W = M.toThreeValStruct by rwa [← hWeq]
      rcases hW with ⟨β, A, hterm, rfl⟩
      have hexp := hterm.1.expands β le_rfl
      have hP : (A β).interpPred cexPSym Fin.elim0 = .t := by
        have heq := hterm.evalMergedBody_eq_evalAtom (atA := ⟨cexPSym, Fin.elim0⟩)
          (FOIDDef.mem_defPreds.mpr ⟨cexPFromTop, by simp [cexDef], rfl⟩)
        have ht : evalMergedBody cexDef (A β) ⟨cexPSym, Fin.elim0⟩ = .t := by
          rw [evalMergedBody_def, ThreeVal.supT_eq_t_iff]
          exact ⟨cexPFromTop, by simp [cexDef], rfl, [], rfl, fun i ↦ Fin.elim0 i, rfl⟩
        exact (ht ▸ heq).symm
      have hQ : (A β).interpPred cexQSym Fin.elim0 = .t := by
        have heq := hterm.evalMergedBody_eq_evalAtom (atA := ⟨cexQSym, Fin.elim0⟩)
          (FOIDDef.mem_defPreds.mpr ⟨cexQFromP, by simp [cexDef], rfl⟩)
        have ht : evalMergedBody cexDef (A β) ⟨cexQSym, Fin.elim0⟩ = .t := by
          rw [evalMergedBody_def, ThreeVal.supT_eq_t_iff]
          refine ⟨cexQFromP, by simp [cexDef], rfl, [], rfl, fun i ↦ Fin.elim0 i, ?_⟩
          rw [← hP]; exact congrArg ((A β).interpPred cexPSym) (funext fun i : Fin 0 ↦ Fin.elim0 i)
        exact (ht ▸ heq).symm
      refine ThreeValStruct.ext hexp.1 (funext fun _ ↦ funext fun _ ↦ rfl)
        (funext fun P ↦ funext fun args ↦ ?_)
      by_cases h1 : P = cexPSym
      · subst h1; rw [show args = Fin.elim0 from funext fun i : Fin 0 ↦ Fin.elim0 i, hP]; rfl
      · by_cases h2 : P = cexQSym
        · subst h2; rw [show args = Fin.elim0 from funext fun i : Fin 0 ↦ Fin.elim0 i, hQ]; rfl
        · exact hexp.2.2 P (by simp [cexDef, FOIDDef.mem_defPreds, cexPFromTop, cexPFromQ,
            cexQFromP, Ne.symm h1, Ne.symm h2]) args
    · intro φ hφ
      simp only [Finset.mem_insert, Finset.mem_singleton] at hφ
      rcases hφ with rfl | rfl | rfl <;> rfl
  exact (FOIDSequent.isCountermodel_iff_not_modelsWf cexSeq0 M).mp hcm (hval Unit M)

private theorem cexCasePrem_pFromTop :
    casePremise cexDef {cexQAtom, .top} ∅ Fin.elim0 cexPFromTop rfl [] = cexSeq1 := by
  refine FOIDSequent.ext rfl ?_ rfl
  change insert (cexPFromTop.instBody []) (({cexQAtom, FOFormula.top} : Finset FOFormula) ∪ ∅) =
    ({cexQAtom, FOFormula.top} : Finset FOFormula)
  have hb : cexPFromTop.instBody [] = .top := by simp [DefRule.instBody]
  rw [hb, Finset.union_empty]; ext φ; simp

private theorem cexCasePrem_pFromQ :
    casePremise cexDef {cexQAtom, .top} ∅ Fin.elim0 cexPFromQ rfl [] = cexSeq1 := by
  refine FOIDSequent.ext rfl ?_ rfl
  change insert (cexPFromQ.instBody []) (({cexQAtom, FOFormula.top} : Finset FOFormula) ∪ ∅) =
    ({cexQAtom, FOFormula.top} : Finset FOFormula)
  have hb : cexPFromQ.instBody [] = cexQAtom := by simp [DefRule.instBody, substMapOfLists_nil_nil]
  rw [hb, Finset.union_empty]; ext φ; simp

private theorem cexCasePrem_qFromP :
    casePremise cexDef {cexQAtom, .top} ∅ Fin.elim0 cexQFromP rfl [] = cexSeq0 := by
  refine FOIDSequent.ext rfl ?_ rfl
  change insert (cexQFromP.instBody []) (({cexQAtom, FOFormula.top} : Finset FOFormula) ∪ ∅) =
    ({cexPAtom, cexQAtom, FOFormula.top} : Finset FOFormula)
  have hb : cexQFromP.instBody [] = cexPAtom := by simp [DefRule.instBody, substMapOfLists_nil_nil]
  rw [hb, Finset.union_empty]

private def cexApp0 : RuleApp :=
  .caseL cexDef {cexQAtom, .top} ∅ cexPSym
    (FOIDDef.mem_defPreds.mpr ⟨cexPFromTop, by simp [cexDef], rfl⟩) Fin.elim0 (fun _ ↦ [])
    (by intro r hr _; simp only [cexDef, Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl | rfl <;> rfl)
    (by intro _ _ _; exact List.nodup_nil) (by intro _ _ _ _ hy; cases hy)

private def cexApp1 : RuleApp :=
  .caseL cexDef {cexQAtom, .top} ∅ cexQSym
    (FOIDDef.mem_defPreds.mpr ⟨cexQFromP, by simp [cexDef], rfl⟩) Fin.elim0 (fun _ ↦ [])
    (by intro r hr _; simp only [cexDef, Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl | rfl <;> rfl)
    (by intro _ _ _; exact List.nodup_nil) (by intro _ _ _ _ hy; cases hy)

private def cexUnindexedTree : UnindexedSetInfDerivation ℕ where
  edgeSet := { p | p.2 = p.1 + 1 }
  root := 0
  label i := if i % 2 = 1 then cexSeq1 else cexSeq0
  rule _ := some .caseL
  valid_step i R hR := by
    injection hR with hR'; subst hR'
    rcases Nat.mod_two_eq_zero_or_one i with h0 | h1
    · have hnext : (i + 1) % 2 = 1 := by omega
      refine ⟨cexApp0, rfl, by simp [cexApp0, RuleApp.conclusion, h0], ?_⟩
      ext S'; simp only [Set.mem_ofPred_eq, exists_eq_left, hnext, ↓reduceIte]
      refine ⟨fun h ↦ h ▸ ⟨.caseRule cexPFromTop, by simp [cexApp0, RuleApp.premTags],
          by simp [cexApp0, RuleApp.premSequent, cexCasePrem_pFromTop]⟩, ?_⟩
      rintro ⟨tag, hmem, hp⟩
      simp only [cexApp0, RuleApp.premTags, Finset.mem_image, Finset.mem_filter] at hmem
      rcases hmem with ⟨r, ⟨hr, hrP⟩, rfl⟩
      dsimp only [cexApp0, RuleApp.premSequent] at hp; rw [dite_eq_left ⟨hr, hrP⟩] at hp
      injection hp with hp; rw [← hp]
      simp only [cexDef, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl
      · exact cexCasePrem_pFromTop.symm
      · exact cexCasePrem_pFromQ.symm
      · simp [PredSym.ofProp] at hrP
    · have hnext : (i + 1) % 2 ≠ 1 := by omega
      have hconc1 : cexApp1.conclusion = cexSeq1 := by
        simp [cexApp1, RuleApp.conclusion, cexSeq1, cexQAtom]
      refine ⟨cexApp1, rfl, by simp [h1, hconc1], ?_⟩
      ext S'; simp only [Set.mem_ofPred_eq, exists_eq_left, hnext, ↓reduceIte]
      refine ⟨fun h ↦ h ▸ ⟨.caseRule cexQFromP, by simp [cexApp1, RuleApp.premTags],
          by simp [cexApp1, RuleApp.premSequent, cexCasePrem_qFromP]⟩, ?_⟩
      rintro ⟨tag, hmem, hp⟩
      simp only [cexApp1, RuleApp.premTags, Finset.mem_image, Finset.mem_filter] at hmem
      rcases hmem with ⟨r, ⟨hr, hrQ⟩, rfl⟩
      dsimp only [cexApp1, RuleApp.premSequent] at hp; rw [dite_eq_left ⟨hr, hrQ⟩] at hp
      injection hp with hp; rw [← hp]
      simp only [cexDef, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl <;>
        first | exact cexCasePrem_qFromP.symm | simp [PredSym.ofProp] at hrQ
  bud_no_child _ h := by cases h

/-- Without premise-indexed rule applications, there exists a positive $\mathrm{FO(ID)}$-definition
$\Phi$ and an invalid sequent $\Phi, \Gamma \vdash \emptyset$ that admits an infinite rooted-tree
proof in the unindexed set-sequent formulation of $\mathrm{SC}_{\mathrm{FO(ID)}}^\infty$. -/
theorem unindexed_set_sequent_soundness_counterexample :
    ∃ S : FOIDSequent, S.defn.IsPositive ∧ IsUnindexedInfProvable S ∧ ¬ S.IsWfValid := by
  refine ⟨cexSeq0, ?_, ?_, cexSeq0_not_isWfValid⟩
  · rw [FOIDDef.isPositive_iff]; intro r hr
    simp only [cexDef, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl <;> trivial
  · refine ⟨ℕ, cexUnindexedTree, rfl, fun _ h ↦ by simp [cexUnindexedTree] at h, ?_⟩
    intro π ⟨h0, hstep⟩
    have hπ : ∀ i : ℕ, π i = i := fun i ↦ by
      induction i with
      | zero => exact h0
      | succ i ih => rw [show π (i + 1) = π i + 1 from hstep i, ih]
    have hprog_step : ∀ i : ℕ,
        UnindexedOneStepProgress .caseL (cexUnindexedTree.label i) (cexUnindexedTree.label (i + 1))
          (if i % 2 = 1 then cexQAtom else cexPAtom)
          (if (i + 1) % 2 = 1 then cexQAtom else cexPAtom) := fun i ↦ by
      rcases Nat.mod_two_eq_zero_or_one i with heven | hodd
      · have hnext : (i + 1) % 2 = 1 := by omega
        simp only [cexUnindexedTree, heven, hnext, ↓reduceIte]
        refine ⟨cexApp0, .caseRule cexPFromQ, rfl, rfl,
          by simp [cexApp0, RuleApp.premSequent, cexCasePrem_pFromQ],
          ⟨⟨by simp [cexDef], rfl⟩, rfl, Or.inl ?_⟩⟩
        simp [DefRule.instBody, substMapOfLists_nil_nil]
      · have hnext : (i + 1) % 2 ≠ 1 := by omega
        simp only [cexUnindexedTree, hodd, hnext, ↓reduceIte]
        refine ⟨cexApp1, .caseRule cexQFromP, rfl,
          by simp [cexApp1, RuleApp.conclusion, cexSeq1, cexQAtom],
          by simp [cexApp1, RuleApp.premSequent, cexCasePrem_qFromP],
          ⟨⟨by simp [cexDef], rfl⟩, rfl, Or.inl ?_⟩⟩
        simp [DefRule.instBody, substMapOfLists_nil_nil]
    refine ⟨0, fun i ↦ if i % 2 = 1 then cexQAtom else cexPAtom, fun i ↦ ?_, fun m ↦ ?_⟩
    · simp only [Nat.zero_add, hπ]
      rcases hprog_step i with ⟨app, tag, hr, hc, hp, hpr⟩
      exact ⟨.caseL, rfl, app, tag, hr, hc, hp, RuleApp.stepProgress_imp_stepTrace hpr⟩
    · refine ⟨m, le_rfl, .caseL, rfl, ?_⟩
      simp only [Nat.zero_add, hπ]; exact hprog_step m

end Papers.arxiv_2609_26337
