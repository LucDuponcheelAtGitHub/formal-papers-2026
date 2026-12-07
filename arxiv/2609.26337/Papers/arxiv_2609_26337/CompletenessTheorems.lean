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

public import «Papers».arxiv_2609_26337.Completeness
import «Papers».arxiv_2609_26337.Justifications
import «Papers».arxiv_2609_26337.Soundness
import Mathlib.Data.Nat.Pairing

/-!
# Completeness Theorems and Good Limit Justifications for $\mathrm{SC}_{\mathrm{FO(ID)}}^\infty$

Completes the proof of completeness for $\mathrm{SC}_{\mathrm{FO(ID)}}^\infty$ (`completeness.tex`
Theorem 6.1 and `app-completeness.tex` lines 352–526):

- Constructs good limit justifications `J_ω` along an untraceable branch `π` of the
  unrestricted-cut search tree `searchTree` and proves `prop_cnt_models_defs`: the quotient
  countermodel $\mathcal{I}_\omega$ satisfies `S.defn` under the well-founded semantics via
  `prop_wf_sem_just`.
- Proves `thm_completeness` (`S.IsWfValid → S.IsInfProvable`) and
  `thm_soundness_and_completeness_inf` (`S.IsWfValid ↔ S.IsInfProvable`).

## Main declarations

- `Papers.arxiv_2609_26337.hasGoodJustification_of_modelsDom_iff`: Good limit justification
  $J_\omega$ for any domain fact matching classical evaluation in $\mathcal{I}_\omega$.
- `Papers.arxiv_2609_26337.prop_cnt_models_defs`: $\mathcal{I}_\omega \models_{\mathrm{wf}}
  \Phi$ (Proposition D.10).
- `Papers.arxiv_2609_26337.thm_completeness`,
  `Papers.arxiv_2609_26337.thm_soundness_and_completeness_inf`: Completeness and soundness-and-
  completeness for $\mathrm{SC}_{\mathrm{FO(ID)}}^\infty$ (Theorem 6.1).

## Source correspondence

- `completeness.tex`: Theorem 6.1 (lines 5–8).
- `app-completeness.tex`: Proposition D.10 (lines 352–513) and proof of Theorem 6.1 (lines
  515–525).

## Formalization notes

See `README.md#formalization-notes` and `Papers/arxiv-2609.26337/CompletenessErratum.lean` for
the counterexample showing why `(case)` schedule elements cannot be restricted solely to
syntactic rule-head instances.
-/

public section

namespace Papers.arxiv_2609_26337

/-! ### Section 1: Good Limit Justifications (`prop:cnt-models-defs`) -/

section LimitJustificationProof

private theorem neg_branch_of_finite_prog {S : FOIDSequent}
    {sched : ℕ → ScheduleElem S.defn (fun _ ↦ True)}
    {π : ℕ → SearchNode S (fun _ ↦ True) sched}
    (hunt : IsUntraceableBranch (searchTree S (fun _ ↦ True) sched) π)
    (e : ℕ → ℕ) (τ : ℕ → FOFormula) (hlt : ∀ k, e k < e (k + 1))
    (hseg : ∀ k, IsBranchTraceSeg (searchTree S (fun _ ↦ True) sched) π (e k) (e (k + 1))
      (τ k) (τ (k + 1))) :
    ∃ K : ℕ, ∀ k ≥ K, ¬ IsBranchProgSeg (searchTree S (fun _ ↦ True) sched) π (e k) (e (k + 1))
      (τ k) (τ (k + 1)) := by
  by_contra hnot; push Not at hnot
  obtain ⟨T, hT⟩ := infinitelyProgressingTrace_of_segs e τ hlt hseg hnot
  exact ((isUntraceableBranch_iff _ _).mp hunt).2 ⟨e 0, T, hT⟩

private theorem fresh_sup_add_not_mem (B : Finset ObjSym) {k : ℕ} (hk : 1 ≤ k) :
    B.sup id + k ∉ B := fun hmem ↦
  Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hk) (Finset.le_sup (f := id) hmem))

private structure LimitJustNode {S : FOIDSequent}
    {sched : ℕ → ScheduleElem S.defn (fun _ ↦ True)}
    {π : ℕ → SearchNode S (fun _ ↦ True) sched} (hfair : IsFairSchedule sched)
    (hbr : (searchTree S (fun _ ↦ True) sched).IsInfBranch π) : Type where
  depth : ℕ
  fact : Fact (CountermodelDom hfair hbr)
  foForm : FOFormula
  stage : ℕ
  corr : DomFOCorr hfair hbr fact.form foForm
  inBranch : if fact.sign then foForm ∈ branchLhs π stage else foForm ∈ branchRhs π stage
  parentEdge : List ℕ

private theorem limitJustNode_spec {S : FOIDSequent}
    {sched : ℕ → ScheduleElem S.defn (fun _ ↦ True)}
    {π : ℕ → SearchNode S (fun _ ↦ True) sched} (hfair : IsFairSchedule sched)
    (hbr : (searchTree S (fun _ ↦ True) sched).IsInfBranch π)
    (n : LimitJustNode hfair hbr) :
    ((countermodel hfair hbr).ModelsDom n.fact.form ↔ n.fact.sign = true) ∧
      n.foForm ∈ (if n.fact.sign then limitLhs π else limitRhs π) := by
  rcases n with ⟨dep, ⟨φ, sgn⟩, φ_T, stg, hcorr, hin, ped⟩
  dsimp only
  have hev := domFOCorr_eval_eq hfair hbr hcorr
  cases sgn
  · dsimp only at hin
    have hR : φ_T ∈ limitRhs π := (mem_limitRhs_iff π φ_T).mpr ⟨stg, hin⟩
    have hnmod : ¬ (countermodel hfair hbr).ModelsFO φ_T :=
      (prop_cnt_fo_forms hfair hbr φ_T).2 hR
    refine ⟨⟨fun hm ↦ ?_, fun h ↦ by cases h⟩, by simp [hR]⟩
    exfalso; apply hnmod
    rw [TwoValStruct.modelsFO_iff, ← hev]; exact hm
  · dsimp only at hin
    have hL : φ_T ∈ limitLhs π := (mem_limitLhs_iff π φ_T).mpr ⟨stg, hin⟩
    have hmod : (countermodel hfair hbr).ModelsFO φ_T :=
      (prop_cnt_fo_forms hfair hbr φ_T).1 hL
    refine ⟨⟨fun _ ↦ rfl, fun _ ↦ ?_⟩, by simp [hL]⟩
    change φ.eval (countermodel hfair hbr).toThreeValStruct = .t
    rw [hev]; exact hmod

private theorem eq_branchLhs_to_termEqRel {S : FOIDSequent}
    {sched : ℕ → ScheduleElem S.defn (fun _ ↦ True)}
    {π : ℕ → SearchNode S (fun _ ↦ True) sched} (hfair : IsFairSchedule sched)
    (hbr : (searchTree S (fun _ ↦ True) sched).IsInfBranch π)
    {u v : FOTerm} {e : ℕ} (hmem : FOFormula.eq u v ∈ branchLhs π e) :
    Quotient.mk (termSetoid hfair hbr) u = Quotient.mk (termSetoid hfair hbr) v :=
  (quotient_mk_eq_iff_termEqRel hfair hbr u v).mpr
    ((termEqRel_iff π u v).mpr ((mem_limitLhs_iff π _).mpr ⟨e, hmem⟩))

private theorem caseL_child_spec {S : FOIDSequent}
    {sched : ℕ → ScheduleElem S.defn (fun _ ↦ True)}
    {π : ℕ → SearchNode S (fun _ ↦ True) sched} (hfair : IsFairSchedule sched)
    (hbr : (searchTree S (fun _ ↦ True) sched).IsInfBranch π)
    {P : PredSym} (hP : P ∈ S.defn.defPreds)
    {args : Fin P.arity → DomTerm (CountermodelDom hfair hbr)}
    {args' : Fin P.arity → FOTerm}
    (hargs : ∀ i : Fin P.arity, (args i).eval (countermodel hfair hbr).interpFunc =
      Quotient.mk (termSetoid hfair hbr) (args' i))
    {e : ℕ} (hmem : FOFormula.atom P args' ∈ branchLhs π e) :
    ∃ (ψ : DomFormula (CountermodelDom hfair hbr)) (ψ_T : FOFormula) (r : ℕ),
      e < r ∧ JustDerives S.defn (countermodel hfair hbr) ψ P args ∧
      DomFOCorr hfair hbr ψ ψ_T ∧ ψ_T ∈ branchLhs π r ∧
      IsBranchProgSeg (searchTree S (fun _ ↦ True) sched) π e r (.atom P args') ψ_T := by
  obtain ⟨r, her, hsched⟩ := (isFairSchedule_iff sched).mp hfair (.caseStep P hP args') e
  obtain ⟨rule, hrule, hrP, ys, hlen, haux, hbody, hpr⟩ :=
    branch_step_caseL hbr hsched (branchLhs_mono hbr her hmem)
  let cs : List (CountermodelDom hfair hbr) :=
    ys.map fun y ↦ Quotient.mk (termSetoid hfair hbr) (.var y)
  have hcs_len : cs.length = rule.vars.length := by simp [cs, hlen]
  let ψ := rule.body.toDomFormula.simulSubst (domSubstMapOfLists rule.vars cs)
  let ψ_T := rule.instBody (ys.map FOTerm.var)
  refine ⟨ψ, ψ_T, r + 1, by omega, ⟨rule, hrule, hrP, cs, hcs_len, rfl, fun i ↦ ?_⟩, ?_, hbody,
    branch_active_prog_seg hbr her (Finset.mem_union_left _ hmem) hpr⟩
  · have haux_eq := haux (mem_caseAuxEqs.mpr ⟨i, rfl⟩)
    have hquot : Quotient.mk (termSetoid hfair hbr) (args' i) =
        Quotient.mk (termSetoid hfair hbr)
          ((rule.headArgs (i.cast (congrArg PredSym.arity hrP).symm)).simulSubst
            (substMapOfLists rule.vars (ys.map FOTerm.var))) :=
      eq_branchLhs_to_termEqRel hfair hbr haux_eq
    rw [hargs i, hquot, ← prop_eval_term_eq_quot hfair hbr]
    have hvars :
        (ys.map FOTerm.var).map (FOTerm.eval (countermodel hfair hbr).interpFunc) = cs := by
      simp only [List.map_map, Function.comp_def, prop_eval_term_eq_quot, cs]
    have hev : ∀ t : FOTerm,
        (t.simulSubst (substMapOfLists rule.vars (ys.map FOTerm.var))).eval
          (countermodel hfair hbr).interpFunc =
        t.eval ((countermodel hfair hbr).updateObjs rule.vars cs).interpFunc := by
      intro t
      rw [← TwoValStruct.toThreeValStruct_interpFunc, ← TwoValStruct.toThreeValStruct_interpFunc,
        TwoValStruct.toThreeValStruct_updateObjs]
      refine FOTerm.eval_simulSubst t _ (fun _ hf ↦
        ((countermodel hfair hbr).toThreeValStruct.updateObjs_interpFunc_of_arity_ne_zero
          rule.vars cs hf).symm) fun z _ ↦ ?_
      rw [eval_substMapOfLists (countermodel hfair hbr).toThreeValStruct (by simp [hlen]),
        TwoValStruct.toThreeValStruct_interpFunc, hvars]
    exact (hev _).symm
  · have hinst_eq :
        ψ_T = rule.body.simulSubstList [substMapOfLists rule.vars (ys.map FOTerm.var)] := by
      change rule.body.simulSubst (substMapOfLists rule.vars (ys.map FOTerm.var)) = _
      exact (FOFormula.simulSubstList_singleton rule.body _).symm
    rw [hinst_eq]
    refine domFOCorr_toDomFormula_simulSubst_of_isConstOrVar hfair hbr rule.body _ _
      (isConstOrVar_domSubstMapOfLists _ _) fun z _ ↦ ?_
    rw [FOTerm.simulSubstList_singleton, FOTerm.var_simulSubst]
    have hlist : ∀ (xs : List ObjSym) (ys' : List ObjSym) (_ : ys'.length = xs.length) (w : ObjSym),
        (domSubstMapOfLists xs (ys'.map fun y ↦ Quotient.mk (termSetoid hfair hbr) (.var y)) w).eval
            (countermodel hfair hbr).interpFunc =
          Quotient.mk (termSetoid hfair hbr) (substMapOfLists xs (ys'.map FOTerm.var) w) := by
      intro xs ys' hlen' w
      induction xs generalizing ys' with
      | nil => cases ys' with
        | nil =>
          change (DomTerm.var w : DomTerm (CountermodelDom hfair hbr)).eval
              (countermodel hfair hbr).interpFunc =
            Quotient.mk (termSetoid hfair hbr) (.var w)
          exact countermodel_var_eq_quot hfair hbr w
        | cons _ _ => cases hlen'
      | cons x xs ih =>
        cases ys' with
        | nil => cases hlen'
        | cons y ys' =>
          simp only [List.map_cons, domSubstMapOfLists, substMapOfLists]
          split_ifs
          · rfl
          · exact ih ys' (Nat.succ.inj hlen')
    exact hlist rule.vars ys hlen z

private theorem defR_child_spec {S : FOIDSequent}
    {sched : ℕ → ScheduleElem S.defn (fun _ ↦ True)}
    {π : ℕ → SearchNode S (fun _ ↦ True) sched} (hfair : IsFairSchedule sched)
    (hbr : (searchTree S (fun _ ↦ True) sched).IsInfBranch π)
    {P : PredSym} {args : Fin P.arity → DomTerm (CountermodelDom hfair hbr)}
    {args' : Fin P.arity → FOTerm}
    (hargs : ∀ i : Fin P.arity, (args i).eval (countermodel hfair hbr).interpFunc =
      Quotient.mk (termSetoid hfair hbr) (args' i))
    {e : ℕ} (hmem : FOFormula.atom P args' ∈ branchRhs π e)
    {ψ : DomFormula (CountermodelDom hfair hbr)}
    (hder : JustDerives S.defn (countermodel hfair hbr) ψ P args) :
    ∃ (ψ_T : FOFormula) (r : ℕ),
      e < r ∧ DomFOCorr hfair hbr ψ ψ_T ∧ ψ_T ∈ branchRhs π r ∧
      IsBranchTraceSeg (searchTree S (fun _ ↦ True) sched) π e r (.atom P args') ψ_T := by
  rcases hder with ⟨rule, hrule, hrP, cs, hlen, rfl, hhead⟩
  let ss : List FOTerm := cs.map (fun c ↦ Classical.choose (Quotient.exists_rep c))
  have hss_len : ss.length = rule.vars.length := by simp [ss, hlen]
  have hss_eval : ss.map (FOTerm.eval (countermodel hfair hbr).interpFunc) = cs := by
    have hel : ∀ cs' : List (CountermodelDom hfair hbr),
        (cs'.map fun c ↦ Classical.choose (Quotient.exists_rep c)).map
          (FOTerm.eval (countermodel hfair hbr).interpFunc) = cs' := by
      intro cs'
      induction cs' with
      | nil => rfl
      | cons c cs' ih =>
        simp only [List.map_cons, List.cons.injEq]
        exact ⟨(prop_eval_term_eq_quot hfair hbr _).trans
          (Classical.choose_spec (Quotient.exists_rep c)), ih⟩
    exact hel cs
  let head_ss : Fin P.arity → FOTerm := fun i ↦
    (rule.headArgs (i.cast (congrArg PredSym.arity hrP).symm)).simulSubst
      (substMapOfLists rule.vars ss)
  have heq_args : ∀ i : Fin P.arity, termEqRel π (args' i) (head_ss i) := fun i ↦ by
    have hq : Quotient.mk (termSetoid hfair hbr) (args' i) =
        Quotient.mk (termSetoid hfair hbr) (head_ss i) := by
      rw [← hargs i, ← hhead i, ← prop_eval_term_eq_quot hfair hbr (head_ss i)]
      dsimp only [head_ss]
      rw [← TwoValStruct.toThreeValStruct_interpFunc, ← TwoValStruct.toThreeValStruct_interpFunc,
        TwoValStruct.toThreeValStruct_updateObjs]
      have hsub := FOTerm.eval_simulSubst
        (rule.headArgs (i.cast (congrArg PredSym.arity hrP).symm)) (substMapOfLists rule.vars ss)
        (fun _ hf ↦
          ((countermodel hfair hbr).toThreeValStruct.updateObjs_interpFunc_of_arity_ne_zero
            rule.vars cs hf).symm)
        (fun z _ ↦ by
          have hvars' : ss.map (FOTerm.eval (countermodel hfair hbr).toThreeValStruct.interpFunc) =
              cs := hss_eval
          rw [eval_substMapOfLists (countermodel hfair hbr).toThreeValStruct hss_len, hvars'])
      exact hsub.symm
    exact (quotient_mk_eq_iff_termEqRel hfair hbr _ _).mp hq
  obtain ⟨e', hee', hmem', hseg1⟩ := branchRhs_atom_tuple_eqL_seg hfair hbr heq_args hmem
  obtain ⟨r, her, hsched⟩ :=
    (isFairSchedule_iff sched).mp hfair (.defRStep rule hrule ss hss_len) e'
  have hhead_eq : rule.instHead ss = .atom P head_ss := by
    cases hrP; rfl
  rw [← hhead_eq] at hmem'
  obtain ⟨hbody, htr⟩ := branch_step_defR hbr hsched (branchRhs_mono hbr her hmem')
  have hseg2 := branch_active_trace_seg hbr her (Finset.mem_union_right _ hmem') htr
  rw [hhead_eq] at hseg2
  refine ⟨rule.instBody ss, r + 1, by omega, ?_, hbody, hseg1.trans hseg2⟩
  have hinst_eq : rule.instBody ss = rule.body.simulSubstList [substMapOfLists rule.vars ss] := by
    change rule.body.simulSubst (substMapOfLists rule.vars ss) = _
    exact (FOFormula.simulSubstList_singleton rule.body _).symm
  rw [hinst_eq]
  refine domFOCorr_toDomFormula_simulSubst_of_isConstOrVar hfair hbr rule.body _ _
    (isConstOrVar_domSubstMapOfLists _ _) fun z _ ↦ ?_
  rw [FOTerm.simulSubstList_singleton, FOTerm.var_simulSubst]
  have hlist : ∀ (xs : List ObjSym) (cs' : List (CountermodelDom hfair hbr))
      (_ : cs'.length = xs.length) (w : ObjSym),
      (domSubstMapOfLists xs cs' w).eval (countermodel hfair hbr).interpFunc =
        Quotient.mk (termSetoid hfair hbr)
          (substMapOfLists xs (cs'.map fun c ↦ Classical.choose (Quotient.exists_rep c)) w) := by
    intro xs cs' hlen' w
    induction xs generalizing cs' with
    | nil => cases cs' with
      | nil =>
        change (DomTerm.var w : DomTerm (CountermodelDom hfair hbr)).eval
            (countermodel hfair hbr).interpFunc =
          Quotient.mk (termSetoid hfair hbr) (.var w)
        exact countermodel_var_eq_quot hfair hbr w
      | cons _ _ => cases hlen'
    | cons x xs ih =>
      cases cs' with
      | nil => cases hlen'
      | cons c cs' =>
        simp only [List.map_cons, domSubstMapOfLists, substMapOfLists]
        split_ifs
        · exact (Classical.choose_spec (Quotient.exists_rep c)).symm
        · exact ih cs' (Nat.succ.inj hlen')
  exact hlist rule.vars cs hlen z

private theorem expandLimitNode_exists {S : FOIDSequent}
    {sched : ℕ → ScheduleElem S.defn (fun _ ↦ True)}
    {π : ℕ → SearchNode S (fun _ ↦ True) sched} (hfair : IsFairSchedule sched)
    (hbr : (searchTree S (fun _ ↦ True) sched).IsInfBranch π)
    (n : LimitJustNode hfair hbr) :
    ∃ ch : Set (Fact (CountermodelDom hfair hbr)),
      IsJustificationStep S.defn (countermodel hfair hbr) n.fact ch ∧
      ∀ γ ∈ ch, ∃ (γ_T : FOFormula) (r : ℕ),
        n.stage < r ∧ DomFOCorr hfair hbr γ.form γ_T ∧
        (if γ.sign then γ_T ∈ branchLhs π r else γ_T ∈ branchRhs π r) ∧
        IsBranchTraceSeg (searchTree S (fun _ ↦ True) sched) π n.stage r n.foForm γ_T ∧
        (n.fact.IsAtomic → n.fact.IsPositive →
          IsBranchProgSeg (searchTree S (fun _ ↦ True) sched) π n.stage r n.foForm γ_T) := by
  have hspec := limitJustNode_spec hfair hbr n
  rcases n with ⟨dep, ⟨φ, v⟩, φ_T, e, hcorr, hbr_mem, ped⟩
  dsimp only at hspec hbr_mem ⊢
  have hparam : φ.IsAtomic →
      (∀ (P : PredSym) (args : Fin P.arity → DomTerm (CountermodelDom hfair hbr)),
        φ = .atom P args → P ∉ S.defn.defPreds) →
      ∃ ch : Set (Fact (CountermodelDom hfair hbr)),
        IsJustificationStep S.defn (countermodel hfair hbr) ⟨φ, v⟩ ch ∧
        ∀ γ ∈ ch, ∃ (γ_T : FOFormula) (r : ℕ),
          e < r ∧ DomFOCorr hfair hbr γ.form γ_T ∧
          (if γ.sign then γ_T ∈ branchLhs π r else γ_T ∈ branchRhs π r) ∧
          IsBranchTraceSeg (searchTree S (fun _ ↦ True) sched) π e r φ_T γ_T ∧
          ((⟨φ, v⟩ : Fact (CountermodelDom hfair hbr)).IsAtomic →
            (⟨φ, v⟩ : Fact (CountermodelDom hfair hbr)).IsPositive →
            IsBranchProgSeg (searchTree S (fun _ ↦ True) sched) π e r φ_T γ_T) :=
    fun hat hnot ↦ ⟨∅, .paramAtom hat hnot hspec.1, fun _ h ↦ False.elim h⟩
  cases φ with
  | top => exact hparam trivial (fun _ _ h ↦ by cases h)
  | bot => exact hparam trivial (fun _ _ h ↦ by cases h)
  | eq t s => exact hparam trivial (fun _ _ h ↦ by cases h)
  | atom P args =>
    by_cases hP : P ∈ S.defn.defPreds
    · obtain ⟨args', hφ_eq, hargs⟩ := domFOCorr_atom_inv hfair hbr hcorr
      subst hφ_eq
      cases v
      · refine ⟨{ γ | ∃ ψ, JustDerives S.defn (countermodel hfair hbr) ψ P args ∧ γ = ⟨ψ, false⟩ },
          .defAtomFalse hP, ?_⟩
        rintro _ ⟨ψ, hder, rfl⟩
        obtain ⟨ψ_T, r, hlt, hc', hmem', hseg⟩ := defR_child_spec hfair hbr hargs hbr_mem hder
        exact ⟨ψ_T, r, hlt, hc', hmem', hseg, fun _ hpos ↦ Bool.noConfusion hpos⟩
      · obtain ⟨ψ, ψ_T, r, hlt, hder, hc', hmem', hprog⟩ :=
          caseL_child_spec hfair hbr hP hargs hbr_mem
        refine ⟨{⟨ψ, true⟩}, .defAtomTrue hP hder, ?_⟩
        rintro _ hγ; rw [Set.mem_singleton_iff.mp hγ]
        exact ⟨ψ_T, r, hlt, hc', hmem', hprog.toTraceSeg, fun _ _ ↦ hprog⟩
    · exact hparam trivial fun Q _ heq ↦ by injection heq with hQ; subst hQ; exact hP
  | neg ψ =>
    obtain ⟨ψ_T, hφ_eq, hc⟩ := domFOCorr_neg_inv hfair hbr hcorr
    subst hφ_eq
    obtain ⟨r, her, hsched⟩ := (isFairSchedule_iff sched).mp hfair (.negStep ψ_T) e
    cases v
    · obtain ⟨hψ, htr⟩ := branch_step_negR hbr hsched (branchRhs_mono hbr her hbr_mem)
      refine ⟨{⟨ψ, true⟩}, .negFalse ψ, fun γ hγ ↦ ?_⟩
      rw [Set.mem_singleton_iff.mp hγ]
      exact ⟨ψ_T, r + 1, by omega, hc, hψ,
        branch_active_trace_seg hbr her (Finset.mem_union_right _ hbr_mem) htr,
        fun hat ↦ False.elim hat⟩
    · obtain ⟨hψ, htr⟩ := branch_step_negL hbr hsched (branchLhs_mono hbr her hbr_mem)
      refine ⟨{⟨ψ, false⟩}, .negTrue ψ, fun γ hγ ↦ ?_⟩
      rw [Set.mem_singleton_iff.mp hγ]
      exact ⟨ψ_T, r + 1, by omega, hc, hψ,
        branch_active_trace_seg hbr her (Finset.mem_union_left _ hbr_mem) htr,
        fun hat ↦ False.elim hat⟩
  | conj ψ χ =>
    obtain ⟨ψ_T, χ_T, hφ_eq, hc₁, hc₂⟩ := domFOCorr_conj_inv hfair hbr hcorr
    subst hφ_eq
    obtain ⟨r, her, hsched⟩ := (isFairSchedule_iff sched).mp hfair (.conjStep ψ_T χ_T) e
    cases v
    · rcases branch_step_conjR hbr hsched (branchRhs_mono hbr her hbr_mem) with
        ⟨hψ, htr⟩ | ⟨hχ, htr⟩
      · refine ⟨{⟨ψ, false⟩}, .conjFalseLeft ψ χ, fun γ hγ ↦ ?_⟩
        rw [Set.mem_singleton_iff.mp hγ]
        exact ⟨ψ_T, r + 1, by omega, hc₁, hψ,
          branch_active_trace_seg hbr her (Finset.mem_union_right _ hbr_mem) htr,
          fun hat ↦ False.elim hat⟩
      · refine ⟨{⟨χ, false⟩}, .conjFalseRight ψ χ, fun γ hγ ↦ ?_⟩
        rw [Set.mem_singleton_iff.mp hγ]
        exact ⟨χ_T, r + 1, by omega, hc₂, hχ,
          branch_active_trace_seg hbr her (Finset.mem_union_right _ hbr_mem) htr,
          fun hat ↦ False.elim hat⟩
    · obtain ⟨hψ, hχ, htr₁, htr₂⟩ := branch_step_conjL hbr hsched (branchLhs_mono hbr her hbr_mem)
      refine ⟨{⟨ψ, true⟩, ⟨χ, true⟩}, .conjTrue ψ χ, fun γ hγ ↦ ?_⟩
      rcases hγ with rfl | hγ2
      · exact ⟨ψ_T, r + 1, by omega, hc₁, hψ,
          branch_active_trace_seg hbr her (Finset.mem_union_left _ hbr_mem) htr₁,
          fun hat ↦ False.elim hat⟩
      · rw [Set.mem_singleton_iff.mp hγ2]
        exact ⟨χ_T, r + 1, by omega, hc₂, hχ,
          branch_active_trace_seg hbr her (Finset.mem_union_left _ hbr_mem) htr₂,
          fun hat ↦ False.elim hat⟩
  | disj ψ χ =>
    obtain ⟨ψ_T, χ_T, hφ_eq, hc₁, hc₂⟩ := domFOCorr_disj_inv hfair hbr hcorr
    subst hφ_eq
    obtain ⟨r, her, hsched⟩ := (isFairSchedule_iff sched).mp hfair (.disjStep ψ_T χ_T) e
    cases v
    · obtain ⟨hψ, hχ, htr₁, htr₂⟩ := branch_step_disjR hbr hsched (branchRhs_mono hbr her hbr_mem)
      refine ⟨{⟨ψ, false⟩, ⟨χ, false⟩}, .disjFalse ψ χ, fun γ hγ ↦ ?_⟩
      rcases hγ with rfl | hγ2
      · exact ⟨ψ_T, r + 1, by omega, hc₁, hψ,
          branch_active_trace_seg hbr her (Finset.mem_union_right _ hbr_mem) htr₁,
          fun hat ↦ False.elim hat⟩
      · rw [Set.mem_singleton_iff.mp hγ2]
        exact ⟨χ_T, r + 1, by omega, hc₂, hχ,
          branch_active_trace_seg hbr her (Finset.mem_union_right _ hbr_mem) htr₂,
          fun hat ↦ False.elim hat⟩
    · rcases branch_step_disjL hbr hsched (branchLhs_mono hbr her hbr_mem) with
        ⟨hψ, htr⟩ | ⟨hχ, htr⟩
      · refine ⟨{⟨ψ, true⟩}, .disjTrueLeft ψ χ, fun γ hγ ↦ ?_⟩
        rw [Set.mem_singleton_iff.mp hγ]
        exact ⟨ψ_T, r + 1, by omega, hc₁, hψ,
          branch_active_trace_seg hbr her (Finset.mem_union_left _ hbr_mem) htr,
          fun hat ↦ False.elim hat⟩
      · refine ⟨{⟨χ, true⟩}, .disjTrueRight ψ χ, fun γ hγ ↦ ?_⟩
        rw [Set.mem_singleton_iff.mp hγ]
        exact ⟨χ_T, r + 1, by omega, hc₂, hχ,
          branch_active_trace_seg hbr her (Finset.mem_union_left _ hbr_mem) htr,
          fun hat ↦ False.elim hat⟩
  | imp ψ χ =>
    obtain ⟨ψ_T, χ_T, hφ_eq, hc₁, hc₂⟩ := domFOCorr_imp_inv hfair hbr hcorr
    subst hφ_eq
    obtain ⟨r, her, hsched⟩ := (isFairSchedule_iff sched).mp hfair (.impStep ψ_T χ_T) e
    cases v
    · obtain ⟨hψ, hχ, htr₁, htr₂⟩ := branch_step_impR hbr hsched (branchRhs_mono hbr her hbr_mem)
      refine ⟨{⟨ψ, true⟩, ⟨χ, false⟩}, .impFalse ψ χ, fun γ hγ ↦ ?_⟩
      rcases hγ with rfl | hγ2
      · exact ⟨ψ_T, r + 1, by omega, hc₁, hψ,
          branch_active_trace_seg hbr her (Finset.mem_union_right _ hbr_mem) htr₁,
          fun hat ↦ False.elim hat⟩
      · rw [Set.mem_singleton_iff.mp hγ2]
        exact ⟨χ_T, r + 1, by omega, hc₂, hχ,
          branch_active_trace_seg hbr her (Finset.mem_union_right _ hbr_mem) htr₂,
          fun hat ↦ False.elim hat⟩
    · rcases branch_step_impL hbr hsched (branchLhs_mono hbr her hbr_mem) with
        ⟨hψ, htr⟩ | ⟨hχ, htr⟩
      · refine ⟨{⟨ψ, false⟩}, .impTrueLeft ψ χ, fun γ hγ ↦ ?_⟩
        rw [Set.mem_singleton_iff.mp hγ]
        exact ⟨ψ_T, r + 1, by omega, hc₁, hψ,
          branch_active_trace_seg hbr her (Finset.mem_union_left _ hbr_mem) htr,
          fun hat ↦ False.elim hat⟩
      · refine ⟨{⟨χ, true⟩}, .impTrueRight ψ χ, fun γ hγ ↦ ?_⟩
        rw [Set.mem_singleton_iff.mp hγ]
        exact ⟨χ_T, r + 1, by omega, hc₂, hχ,
          branch_active_trace_seg hbr her (Finset.mem_union_left _ hbr_mem) htr,
          fun hat ↦ False.elim hat⟩
  | all x ψ =>
    obtain ⟨x', ψ_T, hφ_eq, hc⟩ := domFOCorr_all_inv hfair hbr hcorr
    subst hφ_eq
    cases v
    · obtain ⟨r, her, hsched⟩ :=
        (isFairSchedule_iff sched).mp hfair (.allStep x' ψ_T (.var 0)) e
      obtain ⟨z, _, hz, htr⟩ := branch_step_allR hbr hsched (branchRhs_mono hbr her hbr_mem)
      let a : CountermodelDom hfair hbr := Quotient.mk (termSetoid hfair hbr) (.var z)
      refine ⟨{⟨ψ.substConst x a, false⟩}, .allFalse x ψ a, fun γ hγ ↦ ?_⟩
      rw [Set.mem_singleton_iff.mp hγ]
      exact ⟨ψ_T.subst x' (.var z), r + 1, by omega, hc (.var z), hz,
        branch_active_trace_seg hbr her (Finset.mem_union_right _ hbr_mem) htr,
        fun hat ↦ False.elim hat⟩
    · refine ⟨{ γ | ∃ a : CountermodelDom hfair hbr, γ = ⟨ψ.substConst x a, true⟩ },
        .allTrue x ψ, ?_⟩
      rintro _ ⟨a, rfl⟩
      obtain ⟨t, rfl⟩ := Quotient.exists_rep a
      obtain ⟨r, her, hsched⟩ := (isFairSchedule_iff sched).mp hfair (.allStep x' ψ_T t) e
      obtain ⟨hsub, htr⟩ := branch_step_allL hbr hsched (branchLhs_mono hbr her hbr_mem)
      exact ⟨ψ_T.subst x' t, r + 1, by omega, hc t, hsub,
        branch_active_trace_seg hbr her (Finset.mem_union_left _ hbr_mem) htr,
        fun hat ↦ False.elim hat⟩
  | ex x ψ =>
    obtain ⟨x', ψ_T, hφ_eq, hc⟩ := domFOCorr_ex_inv hfair hbr hcorr
    subst hφ_eq
    cases v
    · refine ⟨{ γ | ∃ a : CountermodelDom hfair hbr, γ = ⟨ψ.substConst x a, false⟩ },
        .exFalse x ψ, ?_⟩
      rintro _ ⟨a, rfl⟩
      obtain ⟨t, rfl⟩ := Quotient.exists_rep a
      obtain ⟨r, her, hsched⟩ := (isFairSchedule_iff sched).mp hfair (.exStep x' ψ_T t) e
      obtain ⟨hsub, htr⟩ := branch_step_exR hbr hsched (branchRhs_mono hbr her hbr_mem)
      exact ⟨ψ_T.subst x' t, r + 1, by omega, hc t, hsub,
        branch_active_trace_seg hbr her (Finset.mem_union_right _ hbr_mem) htr,
        fun hat ↦ False.elim hat⟩
    · obtain ⟨r, her, hsched⟩ :=
        (isFairSchedule_iff sched).mp hfair (.exStep x' ψ_T (.var 0)) e
      obtain ⟨z, _, hz, htr⟩ := branch_step_exL hbr hsched (branchLhs_mono hbr her hbr_mem)
      let a : CountermodelDom hfair hbr := Quotient.mk (termSetoid hfair hbr) (.var z)
      refine ⟨{⟨ψ.substConst x a, true⟩}, .exTrue x ψ a, fun γ hγ ↦ ?_⟩
      rw [Set.mem_singleton_iff.mp hγ]
      exact ⟨ψ_T.subst x' (.var z), r + 1, by omega, hc (.var z), hz,
        branch_active_trace_seg hbr her (Finset.mem_union_left _ hbr_mem) htr,
        fun hat ↦ False.elim hat⟩

private noncomputable def expandLimitNode {S : FOIDSequent}
    {sched : ℕ → ScheduleElem S.defn (fun _ ↦ True)}
    {π : ℕ → SearchNode S (fun _ ↦ True) sched} (hfair : IsFairSchedule sched)
    (hbr : (searchTree S (fun _ ↦ True) sched).IsInfBranch π)
    (n : LimitJustNode hfair hbr) :
    { ch : Set (Fact (CountermodelDom hfair hbr)) //
      IsJustificationStep S.defn (countermodel hfair hbr) n.fact ch ∧
      ∀ γ ∈ ch, ∃ (γ_T : FOFormula) (r : ℕ),
        n.stage < r ∧ DomFOCorr hfair hbr γ.form γ_T ∧
        (if γ.sign then γ_T ∈ branchLhs π r else γ_T ∈ branchRhs π r) ∧
        IsBranchTraceSeg (searchTree S (fun _ ↦ True) sched) π n.stage r n.foForm γ_T ∧
        (n.fact.IsAtomic → n.fact.IsPositive →
          IsBranchProgSeg (searchTree S (fun _ ↦ True) sched) π n.stage r n.foForm γ_T) } :=
  Classical.indefiniteDescription _ (expandLimitNode_exists hfair hbr n)

/-- Every domain fact `(φ₀, v₀)` over `CountermodelDom hfair hbr` whose truth sign matches classical
satisfaction in `countermodel hfair hbr` admits a good justification with respect to `S.defn` and
`countermodel hfair hbr`, obtained as the limit `J_ω` of approximations `J_i` along an untraceable
branch `π` (`prop:cnt-models-defs`, `app-completeness.tex` lines 352–513). -/
theorem hasGoodJustification_of_modelsDom_iff
    {S : FOIDSequent} {sched : ℕ → ScheduleElem S.defn (fun _ ↦ True)}
    {π : ℕ → SearchNode S (fun _ ↦ True) sched} (hfair : IsFairSchedule sched)
    (hunt : IsUntraceableBranch (searchTree S (fun _ ↦ True) sched) π)
    {φ₀ : DomFormula (CountermodelDom hfair ((isUntraceableBranch_iff _ _).mp hunt).1)}
    {φ₀_T : FOFormula} {v₀ : Bool}
    (hcorr₀ : DomFOCorr hfair ((isUntraceableBranch_iff _ _).mp hunt).1 φ₀ φ₀_T)
    (hiff₀ : (countermodel hfair ((isUntraceableBranch_iff _ _).mp hunt).1).ModelsDom φ₀ ↔
      v₀ = true) :
    HasGoodJustification S.defn (countermodel hfair ((isUntraceableBranch_iff _ _).mp hunt).1)
      ⟨φ₀, v₀⟩ := by
  have hbr := ((isUntraceableBranch_iff _ _).mp hunt).1
  have hev₀ := domFOCorr_eval_eq hfair hbr hcorr₀
  have hin₀ : if v₀ then φ₀_T ∈ limitLhs π else φ₀_T ∈ limitRhs π := by
    cases hv : v₀
    · rw [hv] at hiff₀
      refine (prop_limit_sequent_partition hfair hbr φ₀_T).elim (fun h ↦ False.elim ?_) And.left
      have hmod : (countermodel hfair hbr).ModelsDom φ₀ := by
        change φ₀.eval (countermodel hfair hbr).toThreeValStruct = .t
        rw [hev₀]; exact (prop_cnt_fo_forms hfair hbr φ₀_T).1 h.1
      have htf := hiff₀.mp hmod; cases htf
    · rw [hv] at hiff₀
      refine (prop_limit_sequent_partition hfair hbr φ₀_T).elim And.left fun h ↦ False.elim ?_
      apply (prop_cnt_fo_forms hfair hbr φ₀_T).2 h.1
      change φ₀_T.eval (countermodel hfair hbr).toThreeValStruct = .t
      rw [← hev₀]; exact hiff₀.mpr rfl
  have hstage₀ : ∃ j : ℕ, if v₀ then φ₀_T ∈ branchLhs π j else φ₀_T ∈ branchRhs π j := by
    cases v₀ with
    | false => exact (mem_limitRhs_iff π φ₀_T).mp hin₀
    | true => exact (mem_limitLhs_iff π φ₀_T).mp hin₀
  obtain ⟨j₀, hj₀⟩ := hstage₀
  let rootNode : LimitJustNode hfair hbr := ⟨0, ⟨φ₀, v₀⟩, φ₀_T, j₀, hcorr₀, hj₀, []⟩
  let chMap (n : LimitJustNode hfair hbr) (γ : Fact (CountermodelDom hfair hbr))
      (hγ : γ ∈ (expandLimitNode hfair hbr n).1) : LimitJustNode hfair hbr :=
    let spec := (expandLimitNode hfair hbr n).2.2 γ hγ
    ⟨n.depth + 1, γ, Classical.choose spec, Classical.choose (Classical.choose_spec spec),
      (Classical.choose_spec (Classical.choose_spec spec)).2.1,
      (Classical.choose_spec (Classical.choose_spec spec)).2.2.1,
      n.stage :: n.parentEdge⟩
  let Jω : Justification S.defn (countermodel hfair hbr) (LimitJustNode hfair hbr) :=
    { edgeSet := { p |
        ∃ (hγ : p.2.fact ∈ (expandLimitNode hfair hbr p.1).1), p.2 = chMap p.1 p.2.fact hγ }
      root := rootNode
      label := fun n ↦ n.fact
      isBud := fun _ ↦ false
      bud_valid := fun _ h ↦ by cases h
      step_valid := fun n _ ↦ by
        have hset : { α | ∃ m : LimitJustNode hfair hbr,
            (∃ (hγ : m.fact ∈ (expandLimitNode hfair hbr n).1), m = chMap n m.fact hγ) ∧
            m.fact = α } = (expandLimitNode hfair hbr n).1 := by
          ext α
          constructor
          · rintro ⟨m, ⟨hγ, _⟩, rfl⟩; exact hγ
          · intro hα
            exact ⟨chMap n α hα, ⟨hα, rfl⟩, rfl⟩
        simp only [Set.mem_ofPred_eq]
        rw [hset]
        exact (expandLimitNode hfair hbr n).2.1 }
  refine ⟨LimitJustNode hfair hbr, Jω, rfl, fun _ ↦ rfl, fun b hb ↦ ?_⟩
  have hlt : ∀ k : ℕ, (b k).stage < (b (k + 1)).stage := fun k ↦ by
    rcases hb.2 k with ⟨hγ, heq⟩
    have hst : (b (k + 1)).stage = (chMap (b k) (b (k + 1)).fact hγ).stage := congrArg (·.stage) heq
    rw [hst]
    exact (Classical.choose_spec (Classical.choose_spec
      ((expandLimitNode hfair hbr (b k)).2.2 (b (k + 1)).fact hγ))).1
  have hseg : ∀ k : ℕ, IsBranchTraceSeg (searchTree S (fun _ ↦ True) sched) π
      (b k).stage (b (k + 1)).stage (b k).foForm (b (k + 1)).foForm := fun k ↦ by
    rcases hb.2 k with ⟨hγ, heq⟩
    dsimp only at heq
    have hraw := (Classical.choose_spec (Classical.choose_spec
      ((expandLimitNode hfair hbr (b k)).2.2 (b (k + 1)).fact hγ))).2.2.2.1
    rw [heq]; exact hraw
  have hprog_of_pos : ∀ k : ℕ, (b k).fact.IsAtomic → (b k).fact.IsPositive →
      IsBranchProgSeg (searchTree S (fun _ ↦ True) sched) π
        (b k).stage (b (k + 1)).stage (b k).foForm (b (k + 1)).foForm := fun k hat hpos ↦ by
    rcases hb.2 k with ⟨hγ, heq⟩
    dsimp only at heq
    have hraw := (Classical.choose_spec (Classical.choose_spec
      ((expandLimitNode hfair hbr (b k)).2.2 (b (k + 1)).fact hγ))).2.2.2.2 hat hpos
    rw [heq]; exact hraw
  obtain ⟨K, hK⟩ := neg_branch_of_finite_prog hunt (fun k ↦ (b k).stage)
    (fun k ↦ (b k).foForm) hlt hseg
  refine ⟨K, fun k hk hat ↦ ?_⟩
  change (Jω.label (b k)).sign = false
  cases hs : (b k).fact.sign
  · rfl
  · exact False.elim (hK k hk (hprog_of_pos k hat hs))

end LimitJustificationProof

/-! ### Section 2: Countermodel Definition Satisfaction and Completeness (Theorem 6.1) -/

/-- Proposition D.10 (`app-completeness.tex` line 352): along any untraceable
branch `π` of the unrestricted-cut search tree under a fair schedule, the quotient countermodel
$\mathcal{I}_\omega$ satisfies `S.defn` under the well-founded semantics. -/
theorem prop_cnt_models_defs {S : FOIDSequent}
    {sched : ℕ → ScheduleElem S.defn (fun _ ↦ True)}
    {π : ℕ → SearchNode S (fun _ ↦ True) sched} (hfair : IsFairSchedule sched)
    (hunt : IsUntraceableBranch (searchTree S (fun _ ↦ True) sched) π) :
    (countermodel hfair ((isUntraceableBranch_iff _ _).mp hunt).1).ModelsWfDef S.defn := by
  have hbr := ((isUntraceableBranch_iff _ _).mp hunt).1
  refine (prop_wf_sem_just S.defn (countermodel hfair hbr)).mpr fun P _ args ↦ ?_
  choose ts hts using fun i : Fin P.arity ↦ Quotient.exists_rep (args i)
  have hcorr : DomFOCorr hfair hbr (.atom P fun i ↦ .const (args i)) (.atom P ts) :=
    domFOCorr_atom_mk hfair hbr P fun i ↦ by rw [DomTerm.eval_const, hts i]
  have hiff : (countermodel hfair hbr).ModelsDom (.atom P fun i ↦ .const (args i)) ↔
      (countermodel hfair hbr).interpPred P args = true := by
    change (Bool.toThreeVal ((countermodel hfair hbr).interpPred P args)) = .t ↔ _
    cases (countermodel hfair hbr).interpPred P args <;> simp
  exact hasGoodJustification_of_modelsDom_iff hfair hunt hcorr hiff

/-- Every valid $\mathrm{FO(ID)}$-sequent under the well-founded semantics admits an
$\mathrm{SC}_{\mathrm{FO(ID)}}^\infty$-proof (`thm:completeness`, `completeness.tex` line 6). -/
theorem thm_completeness (S : FOIDSequent) (hvalid : S.IsWfValid) : S.IsInfProvable := by
  obtain ⟨sched, hfair⟩ := exists_fair_schedule S.defn (fun _ ↦ True)
  let D := searchTree S (fun _ ↦ True) sched
  by_cases htr : D.HasTraceCondition
  · exact ⟨SearchNode S (fun _ ↦ True) sched, D,
      searchTree_root_label S (fun _ ↦ True) sched,
      searchTree_isPreProof S (fun _ ↦ True) sched, htr⟩
  · exfalso
    obtain ⟨π, hunt⟩ := exists_untraceableBranch_of_not_hasTraceCondition htr
    have hbr := ((isUntraceableBranch_iff D π).mp hunt).1
    have hcnt_def : (countermodel hfair hbr).ModelsWfDef S.defn :=
      prop_cnt_models_defs hfair hunt
    have hcnt_lhs : ∀ φ ∈ S.lhs, (countermodel hfair hbr).ModelsFO φ := fun φ hφ ↦
      (prop_cnt_fo_forms hfair hbr φ).1 (lhs_subset_limitLhs hbr hφ)
    have hcnt_rhs : ∀ ψ ∈ S.rhs, ¬ (countermodel hfair hbr).ModelsFO ψ := fun ψ hψ ↦
      (prop_cnt_fo_forms hfair hbr ψ).2 (rhs_subset_limitRhs hbr hψ)
    obtain ⟨ψ, hψ, hmod⟩ := hvalid (CountermodelDom hfair hbr) (countermodel hfair hbr)
      hcnt_def hcnt_lhs
    exact hcnt_rhs ψ hψ hmod

/-- Soundness and completeness of $\mathrm{SC}_{\mathrm{FO(ID)}}^\infty$ with respect to the
well-founded semantics of $\mathrm{FO(ID)}$. -/
theorem thm_soundness_and_completeness_inf (S : FOIDSequent) :
    S.IsWfValid ↔ S.IsInfProvable :=
  ⟨thm_completeness S, thm_soundness_inf⟩

end Papers.arxiv_2609_26337
