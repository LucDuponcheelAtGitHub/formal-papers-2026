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
import «Papers».arxiv_2609_26337.OpenCyclicDerivations
import «Papers».arxiv_2609_26337.Soundness

/-!
# Erratum Counterexample for Unguarded `(ind)` Freshness in $\mathrm{SC}_{\mathrm{FO(ID)}}$

This module formalizes the counterexample to the literal freshness side condition of the finitary
induction rule `(ind)` in `arXiv:2609.26337v1` (`app-relation.tex` line 21), where rule variables
$\bar{y}$ of rules defining $Q \in \Pi$ are only required not to occur freely in $\Phi$, $\Delta$,
or $\Gamma$, omitting free object symbols occurring in the induction hypotheses $\mathrm{IH}_R$
($R \in \Pi$). Under that unguarded formulation, an `(ind)` instance can have finite
$\mathrm{SC}_{\mathrm{FO}}$-provable premises while its conclusion is neither cyclically provable
nor well-foundedly valid (`unguarded_ind_not_derivable_in_cyc`,
`unguarded_ind_soundness_counterexample`). Requiring $\bar{y}$ to be fresh for
$\bigcup_{Q \in \Pi} \mathrm{Free}(\mathrm{IH}_Q)$ as well (in `IndRuleInstance.fresh_rule_vars`)
restores both `lem_ind_derivable_in_cyc` and `thm_ind_thm_is_cyc_thm`.

## Main declarations

- `Papers.arxiv_2609_26337.UnguardedIndRuleInstance`: Unguarded `(ind)` instance omitting
  $\mathrm{IH}_Q$-freshness (`app-relation.tex` line 21).
- `Papers.arxiv_2609_26337.UnguardedFinitaryProves`: Finitary provability with unguarded `(ind)`.
- `Papers.arxiv_2609_26337.unguarded_ind_not_derivable_in_cyc`: Counterexample refuting cyclic
  derivability of unguarded `(ind)` instances.
- `Papers.arxiv_2609_26337.unguarded_ind_soundness_counterexample`: Soundness counterexample for
  $\mathrm{SC}_{\mathrm{FO(ID)}}$ with unguarded `(ind)`.

## Source correspondence

- `app-relation.tex`: Appendix E (line 21).

## Formalization notes

See `README.md#formalization-notes` for full technical documentation of this erratum and its
repair in `ProofTheory/Defs.lean` and `CalculusRelations.lean`.
-/

public section

namespace Papers.arxiv_2609_26337

/-! ### Erratum Counterexample: Omitting $\mathrm{IH}_Q$-Freshness from `(ind)` -/

/-- Variant of `IndRuleInstance` following the literal side condition of `app-relation.tex`
line 21, checking freshness of rule variables $\bar{y}$ only against $\Phi, \Gamma, \Delta$ and
omitting free object symbols of $\mathrm{IH}_Q$ ($Q \in \Pi$). -/
structure UnguardedIndRuleInstance where
  /-- Definition $\Phi$ of the sequent. -/
  defn : FOIDDef
  /-- Antecedent context $\Gamma$. -/
  lhs : Finset FOFormula
  /-- Succedent context $\Delta$. -/
  rhs : Finset FOFormula
  /-- Active defined predicate $P$. -/
  activePred : PredSym
  /-- Argument tuple $\bar{t}$ of the active defined atom $P(\bar{t})$. -/
  activeArgs : Fin activePred.arity → FOTerm
  /-- Selected subset $\Pi \subseteq \mathrm{def}(\Phi)$ of defined predicates. -/
  indPreds : Finset PredSym
  /-- $\Pi \subseteq \mathrm{def}(\Phi)$. -/
  indPreds_sub : indPreds ⊆ defn.defPreds
  /-- $P \in \Pi$. -/
  active_mem : activePred ∈ indPreds
  /-- Induction hypothesis $\mathrm{IH}_Q$ for each predicate $Q$. -/
  ihOf : (Q : PredSym) → IndHyp Q
  /-- Literal paper freshness condition (`app-relation.tex` line 21), omitting $\mathrm{IH}_Q$. -/
  fresh_rule_vars : ∀ r ∈ defn, r.headPred ∈ indPreds → ∀ y ∈ r.vars,
    y ∉ defn.freeObjs ∪ freeObjsFinset lhs ∪ freeObjsFinset rhs

/-- Conclusion sequent $\Phi, \Gamma, P(\bar{t}) \vdash \Delta$ of an unguarded `(ind)` step. -/
def UnguardedIndRuleInstance.conclusion (inst : UnguardedIndRuleInstance) : FOIDSequent :=
  ⟨inst.defn, insert (.atom inst.activePred inst.activeArgs) inst.lhs, inst.rhs⟩

/-- Major premise $\Phi, \Gamma, \mathrm{IH}_P(\bar{t}) \vdash \Delta$ of an unguarded `(ind)`
step. -/
def UnguardedIndRuleInstance.majorPremise (inst : UnguardedIndRuleInstance) : FOIDSequent :=
  ⟨inst.defn, insert ((inst.ihOf inst.activePred).applyTerms inst.activeArgs) inst.lhs, inst.rhs⟩

/-- Minor premise associated with a rule $r \in \Phi$ defining $Q \in \Pi$ for an unguarded
`(ind)` step. -/
def UnguardedIndRuleInstance.minorPremise (inst : UnguardedIndRuleInstance) (r : DefRule) :
    FOIDSequent :=
  ⟨inst.defn, insert (r.body.substPosIH inst.indPreds inst.ihOf) inst.lhs,
    insert ((inst.ihOf r.headPred).applyTerms r.headArgs) inst.rhs⟩

/-- Finite set of premises of an unguarded `(ind)` step. -/
def UnguardedIndRuleInstance.premises (inst : UnguardedIndRuleInstance) : Finset FOIDSequent :=
  insert inst.majorPremise
    ((inst.defn.filter fun r ↦ r.headPred ∈ inst.indPreds).image inst.minorPremise)

@[simp] theorem UnguardedIndRuleInstance.majorPremise_mem_premises
    (inst : UnguardedIndRuleInstance) : inst.majorPremise ∈ inst.premises :=
  Finset.mem_insert_self inst.majorPremise _

/-- Provability in $\mathrm{SC}_{\mathrm{FO(ID)}}$ using the unguarded induction rule from
`app-relation.tex` line 21 without $\mathrm{IH}_Q$-freshness. -/
inductive UnguardedFinitaryProves : FOIDSequent → Prop
  | step (app : RuleApp) (hR : app.rule ≠ .caseL)
      (hprems : ∀ (tag : PremTag) (S' : FOIDSequent),
        app.premSequent tag = some S' → UnguardedFinitaryProves S') :
      UnguardedFinitaryProves app.conclusion
  | ind (inst : UnguardedIndRuleInstance)
      (hprems : ∀ S' ∈ inst.premises, UnguardedFinitaryProves S') :
      UnguardedFinitaryProves inst.conclusion

private theorem PureFOProves.toUnguardedFinitaryProves {S : FOIDSequent} (h : PureFOProves S) :
    UnguardedFinitaryProves S := by
  rw [pureFOProves_iff] at h; obtain ⟨d⟩ := h
  induction d with | step app hnc _ ih => exact UnguardedFinitaryProves.step app hnc ih

private abbrev cexC : ObjSym := 0
private abbrev cexD : ObjSym := 1
private abbrev cexY : ObjSym := 2
private abbrev cexZ : ObjSym := 3
private abbrev cexP : PredSym := ⟨0, 1⟩
private abbrev cexRule : DefRule :=
  ⟨[cexY], cexP, fun _ ↦ .var cexY,
    .disj (.eq (.var cexY) (.var cexC)) (.atom cexP fun _ ↦ .var cexC)⟩
private abbrev cexPhi : FOIDDef := {cexRule}
private abbrev cexIH : IndHyp cexP :=
  ⟨fun _ ↦ cexZ, .conj (.eq (.var cexZ) (.var cexY)) (.neg (.eq (.var cexZ) (.var cexD)))⟩

private def cexInst : UnguardedIndRuleInstance where
  defn := cexPhi; lhs := {.neg (.eq (.var cexD) (.var cexC))}; rhs := ∅
  activePred := cexP; activeArgs := fun _ ↦ .var cexD; indPreds := {cexP}
  indPreds_sub := by simp [cexPhi, FOIDDef.defPreds]
  active_mem := Finset.mem_singleton_self _
  ihOf Q := if h : Q = cexP then h ▸ cexIH else ⟨fun _ ↦ 0, .top⟩
  fresh_rule_vars r hr _ y hy := by
    rcases Finset.mem_singleton.mp hr with rfl; rcases List.mem_singleton.mp hy with rfl; decide

private theorem cexInst_ih_apply (t : FOTerm) :
    (cexInst.ihOf cexP).applyTerms (fun _ ↦ t) =
      .conj (.eq t (.var cexY)) (.neg (.eq t (.var cexD))) := by
  simp [cexInst, cexIH, IndHyp.applyTerms_def, substMapOfLists, FOFormula.simulSubst]

private theorem pfo_step1 {app : RuleApp} (hnc : app.rule ≠ .caseL) {S₁ : FOIDSequent}
    (h1 : ∀ tag S', app.premSequent tag = some S' → S' = S₁) (d : PureFOProves S₁) :
    PureFOProves app.conclusion := PureFOProves.step_one app hnc h1 d

private theorem pfo_conjR {Φ Γ Δ} (φ ψ)
    (d₁ : PureFOProves ⟨Φ, Γ, insert φ Δ⟩) (d₂ : PureFOProves ⟨Φ, Γ, insert ψ Δ⟩) :
    PureFOProves ⟨Φ, Γ, insert (.conj φ ψ) Δ⟩ :=
  PureFOProves.step_two (.conjR Φ Γ Δ φ ψ) (by nofun)
    (by intro S' h; simp [RuleApp.premSequent] at h; exact h.symm)
    (by intro S' h; simp [RuleApp.premSequent] at h; exact h.symm)
    (by intro tag _ hL hR; cases tag <;> simp_all [RuleApp.premSequent]) d₁ d₂

private theorem cexInst_major_pureFO : PureFOProves cexInst.majorPremise := by
  let Γ₀ : Finset FOFormula := {.neg (.eq (.var cexD) (.var cexC))}
  have h1 : PureFOProves ⟨cexPhi, insert (.eq (.var cexD) (.var cexY)) Γ₀,
      insert (.eq (.var cexD) (.var cexD)) ∅⟩ :=
    PureFOProves.step_zero (.eqR cexPhi _ ∅ (.var cexD)) (by nofun)
      (by intro tag S'; cases tag <;> simp [RuleApp.premSequent])
  have h2 := pfo_step1 (app := .negL cexPhi (insert (.eq (.var cexD) (.var cexY)) Γ₀) ∅
      (.eq (.var cexD) (.var cexD))) (by nofun)
    (by intro tag S' h; cases tag <;> simp [RuleApp.premSequent] at h; exact h.symm) h1
  simp only [RuleApp.conclusion] at h2; rw [Finset.insert_comm] at h2
  rw [UnguardedIndRuleInstance.majorPremise]
  change PureFOProves ⟨cexPhi, insert ((cexInst.ihOf cexP).applyTerms fun _ ↦ .var cexD) Γ₀, ∅⟩
  rw [cexInst_ih_apply]
  exact pfo_step1 (app := .conjL cexPhi Γ₀ ∅ (.eq (.var cexD) (.var cexY))
    (.neg (.eq (.var cexD) (.var cexD)))) (by nofun)
    (by intro tag S' h; cases tag <;> simp [RuleApp.premSequent] at h; exact h.symm) h2

private theorem cexInst_minor_pureFO : PureFOProves (cexInst.minorPremise cexRule) := by
  let Γ₀ : Finset FOFormula := {.neg (.eq (.var cexD) (.var cexC))}
  let eqYC := FOFormula.eq (.var cexY) (.var cexC)
  let eqYY := FOFormula.eq (.var cexY) (.var cexY)
  let eqYD := FOFormula.eq (.var cexY) (.var cexD)
  let eqCY := FOFormula.eq (.var cexC) (.var cexY)
  let eqCD := FOFormula.eq (.var cexC) (.var cexD)
  have h4 : 4 ∉ cexPhi.freeObjs := by simp [cexPhi, DefRule.freeObjs]
  have h5 : 5 ∉ cexPhi.freeObjs := by simp [cexPhi, DefRule.freeObjs]
  have heqR_YY : ∀ Γ, PureFOProves ⟨cexPhi, Γ, insert eqYY ∅⟩ := fun Γ ↦ PureFOProves.step_zero
    (.eqR cexPhi Γ ∅ (.var cexY)) (by nofun) (fun t _ ↦ by cases t <;> simp [RuleApp.premSequent])
  have hpNegL : ∀ Φ Γ Δ φ,
      PureFOProves ⟨Φ, Γ, insert φ Δ⟩ → PureFOProves ⟨Φ, insert (.neg φ) Γ, Δ⟩ :=
    fun Φ Γ Δ φ d ↦ pfo_step1 (app := .negL Φ Γ Δ φ) (by nofun)
      (by intro tag S' h; cases tag <;> simp [RuleApp.premSequent] at h; exact h.symm) d
  have hpNegR : ∀ Φ Γ Δ φ,
      PureFOProves ⟨Φ, insert φ Γ, Δ⟩ → PureFOProves ⟨Φ, Γ, insert (.neg φ) Δ⟩ :=
    fun Φ Γ Δ φ d ↦ pfo_step1 (app := .negR Φ Γ Δ φ) (by nofun)
      (by intro tag S' h; cases tag <;> simp [RuleApp.premSequent] at h; exact h.symm) d
  have h1b : PureFOProves ⟨cexPhi, insert eqYC Γ₀, insert (.neg eqYD) ∅⟩ := by
    have hax : PureFOProves ⟨cexPhi, insert eqYC {.neg eqYC}, ∅⟩ := by
      rw [Finset.pair_comm]; exact hpNegL _ _ _ eqYC
        (PureFOProves.ax_mem (φ := eqYC) (by simp) (by simp))
    have heqL := pfo_step1 (app := .eqL cexPhi {eqYC, .neg (.eq (.var 5) (.var cexC))} ∅
        4 5 (.var cexY) (.var cexD) h4 h5) (by nofun)
      (by intro tag S' h; cases tag <;> simp [RuleApp.premSequent] at h; exact h.symm)
      (by simpa [substPairFinset, FOFormula.substPair_def, substPairMap, eqYC,
        FOFormula.simulSubst, FOTerm.simulSubst, cexC, cexY, cexD] using hax)
    exact hpNegR _ _ _ eqYD (by
      simpa [RuleApp.conclusion, substPairFinset, FOFormula.substPair_def, substPairMap,
        FOFormula.simulSubst, FOTerm.simulSubst, eqYC, eqYD, Γ₀, cexC, cexY, cexD] using heqL)
  have h2b : PureFOProves ⟨cexPhi, insert eqCY (insert (.neg eqCD) Γ₀),
      insert (.neg eqYD) ∅⟩ := by
    have hax : PureFOProves ⟨cexPhi, {eqYD}, {eqYD}⟩ :=
      PureFOProves.ax_mem (φ := eqYD) (by simp) (by simp)
    have heqL := pfo_step1 (app := .eqL cexPhi {eqYD} {.eq (.var 4) (.var cexD)}
        4 5 (.var cexC) (.var cexY) h4 h5) (by nofun)
      (by intro tag S' h; cases tag <;> simp [RuleApp.premSequent] at h; exact h.symm)
      (by simpa [substPairFinset, FOFormula.substPair_def, substPairMap, eqYD,
        FOFormula.simulSubst, FOTerm.simulSubst, cexC, cexY, cexD] using hax)
    have heqL' : PureFOProves ⟨cexPhi, insert eqCY {eqYD}, insert eqCD ∅⟩ := by
      simpa [RuleApp.conclusion, substPairFinset, FOFormula.substPair_def, substPairMap,
        FOFormula.simulSubst, FOTerm.simulSubst, eqCY, eqYD, eqCD, cexC, cexY, cexD] using heqL
    exact hpNegR _ _ _ eqYD (PureFOProves.wk (by intro x hx; simp at hx ⊢; tauto)
      Finset.Subset.rfl (hpNegL _ _ _ eqCD heqL'))
  have h2 := pfo_step1 (app := .conjL cexPhi Γ₀ {eqYY.conj (.neg eqYD)} eqCY (.neg eqCD))
    (by nofun) (by intro tag S' h; cases tag <;> simp [RuleApp.premSequent] at h; exact h.symm)
    (pfo_conjR eqYY (.neg eqYD) (heqR_YY _) h2b)
  rw [UnguardedIndRuleInstance.minorPremise]
  change PureFOProves ⟨cexPhi, insert (cexRule.body.substPosIH cexInst.indPreds cexInst.ihOf) Γ₀,
    {(cexInst.ihOf cexP).applyTerms fun _ ↦ .var cexY}⟩
  simp only [FOFormula.substPosIH, FOFormula.substIHByPolarity_disj,
    FOFormula.substIHByPolarity_eq, FOFormula.substIHByPolarity_atom,
    show cexP ∈ cexInst.indPreds from Finset.mem_singleton_self _, true_and, ↓reduceIte]
  rw [cexInst_ih_apply, cexInst_ih_apply]
  simpa [RuleApp.conclusion] using PureFOProves.step_two
    (.disjL cexPhi Γ₀ {.conj eqYY (.neg eqYD)} eqYC (.conj eqCY (.neg eqCD))) (by nofun)
    (by intro S' h; simp [RuleApp.premSequent] at h; exact h.symm)
    (by intro S' h; simp [RuleApp.premSequent] at h; exact h.symm)
    (by intro tag _ hL hR; cases tag <;> simp_all [RuleApp.premSequent])
    (pfo_conjR eqYY (.neg eqYD) (heqR_YY _) h1b) h2

private theorem cexInst_not_isWfValid : ¬ cexInst.conclusion.IsWfValid := by
  let M : TwoValStruct Bool :=
    { voc := Set.univ, interpFunc := fun f _ ↦ decide (f = FuncSym.ofObj cexD)
      interpPred := fun Q _ ↦ decide (Q = cexP) }
  intro hval
  have hcm : cexInst.conclusion.IsCountermodel M := by
    refine ⟨?_, ?_, fun _ h ↦ by simp [cexInst, UnguardedIndRuleInstance.conclusion] at h⟩
    · rcases (existsUnique_wfModel cexPhi M).exists with ⟨W, hW⟩
      change IsWfModel cexPhi M M.toThreeValStruct
      suffices hWeq : W = M.toThreeValStruct by rwa [← hWeq]
      rcases hW with ⟨β, A, hterm, rfl⟩
      have hexp := hterm.1.expands β le_rfl
      have hc_val : (A β).interpFunc (FuncSym.ofObj cexC) Fin.elim0 = false := by
        rw [hexp.2.1]; decide
      have hP_val : ∀ a : Bool, (A β).interpPred cexP (fun _ ↦ a) = .t := fun a ↦ by
        have step : ∀ (b : Bool), (b = true → (A β).interpPred cexP (fun _ ↦ false) = .t) →
            (A β).interpPred cexP (fun _ ↦ b) = .t := fun b hprev ↦ by
          have heq := hterm.evalMergedBody_eq_evalAtom (atA := ⟨cexP, fun _ ↦ b⟩)
            (FOIDDef.mem_defPreds.mpr ⟨cexRule, by simp [cexPhi], rfl⟩)
          have ht : evalMergedBody cexPhi (A β) ⟨cexP, fun _ ↦ b⟩ = .t := by
            rw [evalMergedBody_def, ThreeVal.supT_eq_t_iff]
            refine ⟨cexRule, by simp [cexPhi], rfl, [b], rfl, fun _ ↦ ?_, ?_⟩
            · simp [ThreeValStruct.updateObjs, FOTerm.eval_var]
            · simp only [FOFormula.eval_disj, FOFormula.eval_atom, ThreeValStruct.updateObjs,
                ThreeValStruct.updateObj_interpPred, FOTerm.eval_var]
              have hne : cexC ≠ cexY := by decide
              cases b
              · simp only [FOFormula.eval, FOTerm.eval_var,
                  ThreeValStruct.updateObj_interpFunc_ofObj_ne _ hne, hc_val]
                have hyc : ((A β).updateObj cexY false).interpFunc (FuncSym.ofObj cexY) Fin.elim0 =
                    false := ThreeValStruct.updateObj_interpFunc_self (A β) cexY false Fin.elim0
                rw [hyc]; cases ((A β).interpPred cexP fun _ ↦ false) <;> rfl
              · rw [ThreeValStruct.updateObj_interpFunc_ofObj_ne _ hne, hc_val,
                  show (fun _ : Fin 1 ↦ false) = (fun _ ↦ false) from rfl, hprev rfl]
                cases ((FOFormula.eq (.var cexY) (.var cexC)).eval
                  ((A β).updateObj cexY true)) <;> rfl
          exact (ht ▸ heq).symm
        cases a; · exact step false (by nofun)
        · exact step true fun _ ↦ step false (by nofun)
      refine ThreeValStruct.ext hexp.1 hexp.2.1 (funext fun P ↦ funext fun args ↦ ?_)
      by_cases hP : P = cexP
      · subst hP; rw [show args = fun _ ↦ args 0 from funext fun i ↦
          congrArg args (Subsingleton.elim i 0), hP_val (args 0)]; rfl
      · exact hexp.2.2 P (by simp [cexPhi, FOIDDef.mem_defPreds, Ne.symm hP]) args
    · intro φ hφ; simp only [cexInst, UnguardedIndRuleInstance.conclusion, Finset.mem_insert,
        Finset.mem_singleton] at hφ
      rcases hφ with rfl | rfl <;> [rfl; simp [M, FOFormula.eval, FOTerm.eval_var, cexD, cexC]]
  exact (FOIDSequent.isCountermodel_iff_not_modelsWf _ M).mp hcm (hval Bool M)

/-- Without $\mathrm{IH}_Q$-freshness in `(ind)`, Lemma 8.1 (`lem_ind_derivable_in_cyc`) fails:
there exists an unguarded `(ind)` instance whose premises are all cyclically provable while its
conclusion is neither cyclically provable nor well-foundedly valid (`app-relation.tex`
line 21). -/
theorem unguarded_ind_not_derivable_in_cyc :
    ∃ inst : UnguardedIndRuleInstance, (∀ S' ∈ inst.premises, S'.IsCycProvable) ∧
      ¬ inst.conclusion.IsCycProvable ∧ ¬ inst.conclusion.IsWfValid := by
  refine ⟨cexInst, fun S' hS' ↦ ?_,
    fun hc ↦ cexInst_not_isWfValid (thm_soundness_cyc hc), cexInst_not_isWfValid⟩
  rw [← cycDerivableFrom_empty_iff]
  simp only [UnguardedIndRuleInstance.premises, cexInst, cexPhi, Finset.mem_insert,
    Finset.mem_image, Finset.mem_filter, Finset.mem_singleton] at hS'
  rcases hS' with rfl | ⟨r, ⟨rfl, _⟩, rfl⟩
  exacts [cexInst_major_pureFO.cycDerivableFrom, cexInst_minor_pureFO.cycDerivableFrom]

/-- Without $\mathrm{IH}_Q$-freshness in `(ind)`, $\mathrm{SC}_{\mathrm{FO(ID)}}$ is unsound
(and Theorem 8.2 fails): there exists an unguardedly provable sequent that is neither
well-foundedly valid nor cyclically provable (`app-relation.tex` line 21). -/
theorem unguarded_ind_soundness_counterexample :
    ∃ S : FOIDSequent, UnguardedFinitaryProves S ∧ ¬ S.IsWfValid ∧ ¬ S.IsCycProvable := by
  refine ⟨cexInst.conclusion, .ind cexInst fun S' hS' ↦ ?_,
    cexInst_not_isWfValid, fun hc ↦ cexInst_not_isWfValid (thm_soundness_cyc hc)⟩
  simp only [UnguardedIndRuleInstance.premises, cexInst, cexPhi, Finset.mem_insert,
    Finset.mem_image, Finset.mem_filter, Finset.mem_singleton] at hS'
  rcases hS' with rfl | ⟨r, ⟨rfl, _⟩, rfl⟩
  exacts [cexInst_major_pureFO.toUnguardedFinitaryProves,
    cexInst_minor_pureFO.toUnguardedFinitaryProves]

end Papers.arxiv_2609_26337
