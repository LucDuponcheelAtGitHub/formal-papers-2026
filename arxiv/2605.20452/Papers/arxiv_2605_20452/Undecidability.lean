module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Franziskus Wiesnet, "On the Limits of
   Recursive Characterizations in the Refined $A$-Translation", arXiv:2605.20452,
   https://arxiv.org/abs/2605.20452. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_20452.RefinedATranslation
public import Papers.arxiv_2605_20452.Representability

/-!
# Undecidability of Case Distinction and the Four Refined $A$-Translation Classes

Proof-theoretic equivalences and recursive undecidability results for case distinction
(Proposition 3.3, `prop:casesUndecidable`) and for the four refined $A$-translation derivability
properties of definite, goal, relevant, and irrelevant formulas (Proposition 3.7, `prop:SetsUndec`).

## Main declarations

- `Papers.arxiv_2605_20452.casesProp_iff_provable_HA_or_neg`,
  `Papers.arxiv_2605_20452.not_computablePred_casesUndecidable_of_consistent`,
  `Papers.arxiv_2605_20452.not_computablePred_casesUndecidable`,
  `Papers.arxiv_2605_20452.not_computablePred_casesUndecidable_closedNAForm`,
  `Papers.arxiv_2605_20452.not_computablePred_casesUndecidable_wellTypedClosedMAForm`,
  `Papers.arxiv_2605_20452.not_computablePred_casesUndecidable_formula`:
  Proposition 3.3 (`prop:casesUndecidable`): undecidability of
  $\mathsf{MA}^\omega \vdash (A \to \bot) \to (\neg A \to \bot) \to \bot$ on
  `WellTypedClosedNAForm` (both assuming `System.PA.IsConsistent` and unconditionally via
  `paOmega_isConsistent`), with lifted corollaries on `ClosedNAForm`, `WellTypedClosedMAForm`,
  `ClosedMAForm`, and `Formula`.
- `Papers.arxiv_2605_20452.definiteTarget_imp_bot_iff`,
  `Papers.arxiv_2605_20452.goalTarget_imp_bot_iff_provable_HA`,
  `Papers.arxiv_2605_20452.relevantTarget_iff_of_isNAForm`,
  `Papers.arxiv_2605_20452.irrelevantTarget_imp_gg_neg_bot_iff`:
  faithful syntactic reductions of Lemma 3.5 properties (1)--(4) to $\mathsf{NA}^\omega$,
  $\mathsf{HA}^\omega$, and $\mathsf{PA}^\omega$.
- `Papers.arxiv_2605_20452.not_computablePred_definiteTarget_wellTypedClosedMAForm`,
  `Papers.arxiv_2605_20452.not_computablePred_goalTarget_wellTypedClosedMAForm`,
  `Papers.arxiv_2605_20452.not_computablePred_relevantTarget_wellTypedClosedMAForm`,
  `Papers.arxiv_2605_20452.not_computablePred_irrelevantTarget_wellTypedClosedMAForm`,
  `Papers.arxiv_2605_20452.proposition_setsUndecidable_of_consistent`,
  `Papers.arxiv_2605_20452.proposition_setsUndecidable`, and lifted `*_wellTypedMAForm`,
  `*_closedMAForm`, `*_maForm`, and ambient `Formula` undecidability theorems: Proposition 3.7
  (`prop:SetsUndec`).

## Source correspondence

- `ATrans.tex` (`arXiv:2605.20452v3`, Section 3.1, Proposition 3.3,
  lines 691--704; Section 3.2, Proposition 3.7, lines 885--900).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_20452

/-! ### Embedding and Well-Formedness Helpers -/

private lemma derives_na_to_ma {Γ : List Formula} {A : Formula} (h : Derives .NA Γ A) :
    Derives .MA Γ A := by
  induction h with
  | assume hA hnl hwt hmem =>
    exact .assume (by simpa using Formula.isNAForm_imp_isMAForm (by simpa using hA)) hnl hwt hmem
  | truth => exact .truth
  | conv hs hsnl hc _ ih => exact .conv hs hsnl hc ih
  | boolCases hA hbv hnl hwt =>
    exact .boolCases (by simpa using Formula.isNAForm_imp_isMAForm (by simpa using hA)) hbv hnl hwt
  | natInd hA hbv hnl hwt =>
    exact .natInd (by simpa using Formula.isNAForm_imp_isMAForm (by simpa using hA)) hbv hnl hwt
  | listInd ρ hA hbv hnl hwt =>
    exact .listInd ρ (by simpa using Formula.isNAForm_imp_isMAForm (by simpa using hA)) hbv hnl hwt
  | andIntro _ _ ihA ihB => exact .andIntro ihA ihB
  | andElim0 _ ih => exact .andElim0 ih
  | andElim1 _ ih => exact .andElim1 ih
  | impIntro hA hnl hwt _ ih =>
    exact .impIntro (by simpa using Formula.isNAForm_imp_isMAForm (by simpa using hA)) hnl hwt ih
  | impElim _ _ ihAB ihA => exact .impElim ihAB ihA
  | allIntro hA hbv hnl hwt hxA hxΓ _ ih =>
    exact .allIntro (by simpa using Formula.isNAForm_imp_isMAForm (by simpa using hA))
      hbv hnl hwt hxA hxΓ ih
  | allElim ht htnl hAt _ ih =>
    exact .allElim ht htnl (by simpa using Formula.isNAForm_imp_isMAForm (by simpa using hAt)) ih
  | botPlus hs => cases hs
  | orIntro0 hs | orIntro1 hs | orElim hs | existsIntro hs | existsElim hs =>
    rcases hs with h | h <;> cases h
  | lem hs => cases hs

private lemma validMA_bot : ValidSys .MA .bot := ⟨by simp, by simp, by simp⟩

private lemma validNA {A : Formula} (hAna : A.isNAForm = true) (hAnl : A.noLooseBVar 0 = true)
    (hAwt : A.WellTyped = true) : ValidSys .NA A :=
  ⟨by simpa using hAna, hAnl, hAwt⟩

private lemma validMA_of_NA {A : Formula} (v : ValidSys .NA A) : ValidSys .MA A :=
  ⟨by simpa using Formula.isNAForm_imp_isMAForm (by simpa using v.has), v.nl, v.wt⟩

private lemma validHA_of_NA {A : Formula} (v : ValidSys .NA A) : ValidSys .HA A :=
  ⟨by simpa using Formula.isNAForm_imp_isHAForm (by simpa using v.has), v.nl, v.wt⟩

private lemma noLooseBVar_gg {k : ℕ} {A : Formula} (hA : A.noLooseBVar k = true) :
    A.gg.noLooseBVar k = true := by
  induction A generalizing k with
  | bot => simp
  | atom t =>
    by_cases ht : t = .ff
    · subst ht; rw [← Formula.falsehood_def, Formula.gg_falsehood]; simp [Formula.falsehood_def]
    · rw [Formula.gg_atom_of_ne_ff ht]; simpa [Formula.neg_def, Formula.falsehood_def] using hA
  | imp _ _ ihA ihB | and _ _ ihA ihB =>
    simp only [Formula.noLooseBVar_imp, Formula.noLooseBVar_and, Bool.and_eq_true] at hA
    simp [ihA hA.1, ihB hA.2]
  | all _ _ ih => simp only [Formula.noLooseBVar_all, Formula.gg_all] at hA ⊢; exact ih hA
  | or _ _ ihA ihB =>
    simp only [Formula.noLooseBVar_or, Bool.and_eq_true] at hA
    simp [Formula.weakOr_def, Formula.neg_def, Formula.falsehood_def, ihA hA.1, ihB hA.2]
  | ex _ _ ih =>
    simp only [Formula.noLooseBVar_ex, Formula.gg_ex] at hA ⊢
    simp [Formula.weakEx_def, Formula.neg_def, Formula.falsehood_def, ih hA]

private lemma wellTyped_gg {A : Formula} (hA : A.WellTyped = true) : A.gg.WellTyped = true := by
  induction A with
  | bot => simp
  | atom t =>
    by_cases ht : t = .ff
    · subst ht; rw [← Formula.falsehood_def, Formula.gg_falsehood]
      exact Formula.wellTyped_falsehood
    · rw [Formula.gg_atom_of_ne_ff ht]; simp
  | imp _ _ ihA ihB | and _ _ ihA ihB =>
    simp only [Formula.wellTyped_imp, Formula.wellTyped_and, Bool.and_eq_true] at hA
    simp [ihA hA.1, ihB hA.2]
  | all _ _ ih =>
    simp only [Formula.wellTyped_all, Bool.and_eq_true] at hA
    simp [Formula.bvarHasType_gg hA.1, ih hA.2]
  | or _ _ ihA ihB =>
    simp only [Formula.wellTyped_or, Bool.and_eq_true] at hA
    simp [Formula.weakOr_def, Formula.neg_def, Formula.falsehood_def, ihA hA.1, ihB hA.2]
  | ex _ _ ih =>
    simp only [Formula.wellTyped_ex, Bool.and_eq_true] at hA
    simp [Formula.weakEx_def, Formula.neg_def, Formula.falsehood_def,
      Formula.bvarHasType_gg hA.1, ih hA.2]

private lemma not_computablePred_of_halting_reduction {α : Type*} [Primcodable α]
    {q : α → Prop} {f : ℕ → α} (hf : Primrec f)
    (hiff : ∀ e : ℕ, e ∈ Nat.Partrec.diagonalHaltingSet ↔ q (f e)) : ¬ ComputablePred q :=
  fun hq ↦ Nat.Partrec.isOneOneComplete_diagonalHaltingSet.isManyOneComplete.not_computablePred
    ((ComputablePred.computable_of_manyOneReducible (ManyOneReducible.mk q hf.to_comp) hq).of_eq
      fun e ↦ (hiff e).symm)

/-! ### Undecidability of Case Distinction (Proposition 3.3, `prop:casesUndecidable`) -/

/-- **Proposition 3.3 (`prop:casesUndecidable`), reduction equivalence**: for a closed,
well-typed $\mathsf{NA}^\omega$-formula $A$,
$\mathsf{MA}^\omega \vdash (A \to \bot) \to (\neg A \to \bot) \to \bot$ if and only if
$\mathsf{HA}^\omega \vdash A \vee \neg A$. -/
theorem casesProp_iff_provable_HA_or_neg {A : Formula} (hAna : A.isNAForm = true)
    (hAcl : A.isClosed = true) (hAbwt : A.bvarWellTyped = true) (hAwt : A.WellTyped = true) :
    Provable .MA (.imp (.imp A .bot) (.imp (.imp A.neg .bot) .bot)) ↔
      Provable .HA (.or A A.neg) := by
  have hAnl : A.noLooseBVar 0 = true := Formula.isClosed_imp_noLooseBVar hAcl
  have vA_NA := validNA hAna hAnl hAwt
  have vA_HA := validHA_of_NA vA_NA
  have vNeg_HA := vA_HA.neg
  have vOr_HA := vA_HA.or (.inl rfl) vNeg_HA
  constructor
  · intro hMA
    have hSub := theorem_substBot (sys := .HA) vOr_HA.has vOr_HA.nl vOr_HA.wt
      (by simpa [Formula.neg_def, Formula.falsehood_def] using
        Formula.isNAForm_imp_isMAForm hAna) hMA
    simp only [Formula.substBot_imp, Formula.substBot_bot, Formula.substBot_neg,
      Formula.substBot_of_isNAForm _ hAna] at hSub
    rw [provable_iff] at hSub ⊢
    exact .impElim (.impElim hSub (vA_HA.impIntro (vNeg_HA.orI0 (.inl rfl) vA_HA.assume)))
      (vNeg_HA.impIntro (vA_HA.orI1 (.inl rfl) vNeg_HA.assume))
  · intro hOr
    have hNegCl : A.neg.isClosed = true := by
      rw [Formula.isClosed_def, Formula.neg_def, Formula.falsehood_def, Formula.isClosedAt_imp,
        Bool.and_eq_true]
      exact ⟨Formula.isClosed_def A ▸ hAcl, by simp⟩
    have hNegBwt : A.neg.bvarWellTyped = true := by
      simp [Formula.neg_def, Formula.falsehood_def, hAbwt]
    have vBot1 : ValidSys .MA (.imp A .bot) := (validMA_of_NA vA_NA).imp validMA_bot
    have vBot2 : ValidSys .MA (.imp A.neg .bot) := (validMA_of_NA vA_NA).neg.imp validMA_bot
    rcases provable_HA_disjunctionProperty hOr hAcl hNegCl hAbwt hNegBwt with hA | hNeg
    · have hMA := derives_na_to_ma ((provable_iff _ _).mp (theorem_NA_of_theorem_HA hAna hA))
      exact (provable_iff _ _).mpr (vBot1.impIntro (vBot2.impIntro (.impElim
        (vBot1.assume (hmem := List.mem_cons_of_mem _ List.mem_cons_self)) (Derives.dWeak hMA))))
    · have hNegNA : A.neg.isNAForm = true := by
        simpa [Formula.neg_def, Formula.falsehood_def] using hAna
      have hMA := derives_na_to_ma ((provable_iff _ _).mp (theorem_NA_of_theorem_HA hNegNA hNeg))
      exact (provable_iff _ _).mpr (vBot1.impIntro (vBot2.impIntro (.impElim
        (vBot2.assume (hmem := List.mem_cons_self)) (Derives.dWeak hMA))))

private lemma not_provable_HA_iff_not_or_or_neg (hcon : System.PA.IsConsistent) {A : Formula}
    (hAna : A.isNAForm = true) (hAcl : A.isClosed = true)
    (hAbwt : A.bvarWellTyped = true) (hAwt : A.WellTyped = true) :
    ¬ Provable .HA A ↔ ¬ Provable .HA (.or A A.neg) ∨ Provable .HA A.neg := by
  have vA_HA := validHA_of_NA (validNA hAna (Formula.isClosed_imp_noLooseBVar hAcl) hAwt)
  have vNeg_HA := vA_HA.neg
  have hNegCl : A.neg.isClosed = true := by
    rw [Formula.isClosed_def, Formula.neg_def, Formula.falsehood_def, Formula.isClosedAt_imp,
      Bool.and_eq_true]
    exact ⟨Formula.isClosed_def A ▸ hAcl, by simp⟩
  have hNegBwt : A.neg.bvarWellTyped = true := by
    simp [Formula.neg_def, Formula.falsehood_def, hAbwt]
  constructor
  · intro hnotA
    by_cases hOr : Provable .HA (.or A A.neg)
    · rcases provable_HA_disjunctionProperty hOr hAcl hNegCl hAbwt hNegBwt with hA | hNeg
      · exact absurd hA hnotA
      · exact .inr hNeg
    · exact .inl hOr
  · intro h hA
    rcases h with hnotOr | hNeg
    · exact hnotOr ((provable_iff _ _).mpr
        (vNeg_HA.orI0 (.inl rfl) ((provable_iff _ _).mp hA)))
    · rw [System.isConsistent_iff] at hcon
      apply hcon
      rw [provable_iff] at hNeg hA ⊢
      rw [Formula.neg_def] at hNeg
      exact .impElim hNeg.toPA hA.toPA

/-- Under `System.PA.IsConsistent`, a computable decider for the case-distinction property on
`WellTypedClosedNAForm` yields a computable decider for `Provable .HA` on the diagonal halting
family `haltingFormulaNA` (`ATrans.tex:700-704`). -/
theorem computablePred_provable_haltingNA_HA_of_consistent (hcon : System.PA.IsConsistent)
    (hdec : ComputablePred fun A : WellTypedClosedNAForm ↦
      Provable .MA (.imp (.imp A.1 .bot) (.imp (.imp A.1.neg .bot) .bot))) :
    ComputablePred fun e : ℕ ↦ Provable .HA (haltingFormulaNA e).1 := by
  let q : WellTypedClosedNAForm → Prop := fun A ↦
    Provable .MA (.imp (.imp A.1 .bot) (.imp (.imp A.1.neg .bot) .bot))
  let hw : ℕ → WellTypedClosedNAForm := fun e ↦
    ⟨(haltingFormulaNA e).1, (haltingFormulaNA e).2.1, (haltingFormulaNA e).2.2,
      haltingFormulaNA_wt e, haltingFormulaNA_bwt e⟩
  have hval : Primrec (fun e : ℕ ↦ (haltingFormulaNA e).1) :=
    primrec_closedNAForm_val.comp primrec_haltingFormulaNA
  have hhw : Primrec hw := primrec_wellTypedClosedNAForm_mk hval fun e ↦ (hw e).2
  have hP_re : REPred fun e : ℕ ↦ Provable .HA (haltingFormulaNA e).1 :=
    REPred.of_manyOneReducible (ManyOneReducible.mk (Provable .HA) hval.to_comp)
      (rePred_provable .HA)
  have hOr_comp : ComputablePred fun e : ℕ ↦
      Provable .HA (.or (haltingFormulaNA e).1 (haltingFormulaNA e).1.neg) :=
    (ComputablePred.computable_of_manyOneReducible (ManyOneReducible.mk q hhw.to_comp) hdec).of_eq
      fun e ↦ casesProp_iff_provable_HA_or_neg (haltingFormulaNA e).2.1
        (haltingFormulaNA e).2.2 (haltingFormulaNA_bwt e) (haltingFormulaNA_wt e)
  have hQ_re : REPred fun e : ℕ ↦ Provable .HA (haltingFormulaNA e).1.neg :=
    REPred.of_manyOneReducible
      (ManyOneReducible.mk (Provable .HA) (primrec_formula_neg.comp hval).to_comp)
      (rePred_provable .HA)
  have hNotP_re : REPred fun e : ℕ ↦ ¬ Provable .HA (haltingFormulaNA e).1 :=
    ((hOr_comp.not.to_re).or hQ_re).of_eq fun e ↦
      (not_provable_HA_iff_not_or_or_neg hcon (haltingFormulaNA e).2.1 (haltingFormulaNA e).2.2
        (haltingFormulaNA_bwt e) (haltingFormulaNA_wt e)).symm
  exact ComputablePred.computable_iff_re_compl_re'.mpr ⟨hP_re, hNotP_re⟩

/-- **Proposition 3.3 (`prop:casesUndecidable`)**, conditional on `System.PA.IsConsistent`:
there is no recursive algorithm deciding whether a closed well-typed
$\mathsf{NA}^\omega$-formula $A$ satisfies
$\mathsf{MA}^\omega \vdash (A \to \bot) \to (\neg A \to \bot) \to \bot$. -/
theorem not_computablePred_casesUndecidable_of_consistent (hcon : System.PA.IsConsistent) :
    ¬ ComputablePred fun A : WellTypedClosedNAForm ↦
      Provable .MA (.imp (.imp A.1 .bot) (.imp (.imp A.1.neg .bot) .bot)) := by
  intro hdec
  have hcomp := (computablePred_provable_haltingNA_HA_of_consistent hcon hdec).of_eq fun e ↦
    (mem_diagonalHaltingSet_iff_provable_HA_of_NA e).symm
  exact Nat.Partrec.isOneOneComplete_diagonalHaltingSet.isManyOneComplete.not_computablePred hcomp

/-- **Proposition 3.3 (`prop:casesUndecidable`)**, unconditional on `WellTypedClosedNAForm`:
there is no recursive algorithm deciding whether a closed well-typed
$\mathsf{NA}^\omega$-formula $A$ satisfies
$\mathsf{MA}^\omega \vdash (A \to \bot) \to (\neg A \to \bot) \to \bot$. -/
theorem not_computablePred_casesUndecidable :
    ¬ ComputablePred fun A : WellTypedClosedNAForm ↦
      Provable .MA (.imp (.imp A.1 .bot) (.imp (.imp A.1.neg .bot) .bot)) :=
  not_computablePred_casesUndecidable_of_consistent paOmega_isConsistent

/-- **Proposition 3.3 (`prop:casesUndecidable`)** lifted to `ClosedNAForm`. -/
theorem not_computablePred_casesUndecidable_closedNAForm :
    ¬ ComputablePred fun A : ClosedNAForm ↦
      Provable .MA (.imp (.imp A.1 .bot) (.imp (.imp A.1.neg .bot) .bot)) := by
  intro h
  have hf : Primrec fun A : WellTypedClosedNAForm ↦ (⟨A.1, A.2.1, A.2.2.1⟩ : ClosedNAForm) :=
    primrec_closedNAForm_mk primrec_wellTypedClosedNAForm_val fun A ↦ ⟨A.2.1, A.2.2.1⟩
  exact not_computablePred_casesUndecidable
    (ComputablePred.computable_of_manyOneReducible
      (ManyOneReducible.mk (fun A : ClosedNAForm ↦
        Provable .MA (.imp (.imp A.1 .bot) (.imp (.imp A.1.neg .bot) .bot))) hf.to_comp) h)

/-- **Proposition 3.3 (`prop:casesUndecidable`)** lifted to `WellTypedClosedMAForm`. -/
theorem not_computablePred_casesUndecidable_wellTypedClosedMAForm :
    ¬ ComputablePred fun A : WellTypedClosedMAForm ↦
      Provable .MA (.imp (.imp A.1 .bot) (.imp (.imp A.1.neg .bot) .bot)) := by
  intro h
  have hf : Primrec fun A : WellTypedClosedNAForm ↦
      (⟨A.1, Formula.isNAForm_imp_isMAForm A.2.1, A.2.2⟩ : WellTypedClosedMAForm) :=
    primrec_wellTypedClosedMAForm_mk primrec_wellTypedClosedNAForm_val
      fun A ↦ ⟨Formula.isNAForm_imp_isMAForm A.2.1, A.2.2⟩
  exact not_computablePred_casesUndecidable
    (ComputablePred.computable_of_manyOneReducible
      (ManyOneReducible.mk (fun A : WellTypedClosedMAForm ↦
        Provable .MA (.imp (.imp A.1 .bot) (.imp (.imp A.1.neg .bot) .bot))) hf.to_comp) h)

/-- **Proposition 3.3 (`prop:casesUndecidable`)** lifted to `ClosedMAForm`. -/
theorem not_computablePred_casesUndecidable_closedMAForm :
    ¬ ComputablePred fun A : ClosedMAForm ↦
      Provable .MA (.imp (.imp A.1 .bot) (.imp (.imp A.1.neg .bot) .bot)) := by
  intro h
  have hf : Primrec fun A : WellTypedClosedNAForm ↦
      (⟨A.1, Formula.isNAForm_imp_isMAForm A.2.1, A.2.2.1⟩ : ClosedMAForm) :=
    primrec_closedMAForm_mk primrec_wellTypedClosedNAForm_val
      fun A ↦ ⟨Formula.isNAForm_imp_isMAForm A.2.1, A.2.2.1⟩
  exact not_computablePred_casesUndecidable
    (ComputablePred.computable_of_manyOneReducible
      (ManyOneReducible.mk (fun A : ClosedMAForm ↦
        Provable .MA (.imp (.imp A.1 .bot) (.imp (.imp A.1.neg .bot) .bot))) hf.to_comp) h)

/-- **Proposition 3.3 (`prop:casesUndecidable`)** lifted to ambient `Formula`. -/
theorem not_computablePred_casesUndecidable_formula :
    ¬ ComputablePred fun A : Formula ↦
      Provable .MA (.imp (.imp A .bot) (.imp (.imp A.neg .bot) .bot)) :=
  fun h ↦ not_computablePred_casesUndecidable
    (ComputablePred.computable_of_manyOneReducible
      (ManyOneReducible.mk (fun A : Formula ↦
        Provable .MA (.imp (.imp A .bot) (.imp (.imp A.neg .bot) .bot)))
        primrec_wellTypedClosedNAForm_val.to_comp) h)

/-! ### Undecidability of the Four Formula-Class Properties (Proposition 3.7, `prop:SetsUndec`) -/

/-- **Proposition 3.7(1) reduction equivalence**: for $D := \bot \to A$ with $A \in
\mathsf{Form}_{\mathsf{NA}^\omega}$ locally closed and well-typed,
$\mathsf{MA}^\omega \vdash D^{\mathbf{F}} \to D$ iff $\mathsf{NA}^\omega \vdash A$. -/
theorem definiteTarget_imp_bot_iff {A : Formula} (hAna : A.isNAForm = true)
    (hAnl : A.noLooseBVar 0 = true) (hAwt : A.WellTyped = true) :
    Provable .MA (.imp ((Formula.imp .bot A).substBot .falsehood) (.imp .bot A)) ↔
      Provable .NA A := by
  have vA_NA := validNA hAna hAnl hAwt
  have vA_MA := validMA_of_NA vA_NA
  rw [Formula.substBot_imp, Formula.substBot_bot, Formula.substBot_of_isNAForm _ hAna]
  constructor
  · intro hMA
    have hImpBot : Provable .MA (.imp .bot A) := (provable_iff _ _).mpr (.impElim
      ((provable_iff _ _).mp hMA) (Derives.efq vA_MA.has hAnl hAwt))
    have hSub := theorem_substBot (sys := .NA) (S := .top) (by simp) (by simp [Formula.top_def])
      (by simp) (by simpa using vA_MA.has) hImpBot
    simp only [Formula.substBot_imp, Formula.substBot_bot, Formula.substBot_of_isNAForm _ hAna]
      at hSub
    exact (provable_iff _ _).mpr (.impElim ((provable_iff _ _).mp hSub) .truth)
  · intro hNA
    have hMA := derives_na_to_ma ((provable_iff _ _).mp hNA)
    exact (provable_iff _ _).mpr ((ValidSys.ff.imp vA_MA).impIntro
      (validMA_bot.impIntro (Derives.dWeak hMA)))

/-- **Proposition 3.7(2) syntactic identity**: for $G := A \to \bot$ with $A \in
\mathsf{Form}_{\mathsf{NA}^\omega}$, $G \to (G^{\mathbf{F}} \to \bot) \to \bot$ equals
$(A \to \bot) \to (\neg A \to \bot) \to \bot$. -/
lemma goalTarget_imp_bot_eq {A : Formula} (hAna : A.isNAForm = true) :
    Formula.imp (.imp A .bot)
        (.imp (.imp ((Formula.imp A .bot).substBot .falsehood) .bot) .bot) =
      .imp (.imp A .bot) (.imp (.imp A.neg .bot) .bot) := by
  simp only [Formula.substBot_imp, Formula.substBot_bot, Formula.substBot_of_isNAForm _ hAna,
    Formula.neg_def]

/-- **Proposition 3.7(2) reduction equivalence**: for $G := A \to \bot$ with closed, well-typed
$A \in \mathsf{Form}_{\mathsf{NA}^\omega}$,
$\mathsf{MA}^\omega \vdash G \to (G^{\mathbf{F}} \to \bot) \to \bot$ iff
$\mathsf{HA}^\omega \vdash A \vee \neg A$. -/
theorem goalTarget_imp_bot_iff_provable_HA {A : Formula} (hAna : A.isNAForm = true)
    (hAcl : A.isClosed = true) (hAbwt : A.bvarWellTyped = true) (hAwt : A.WellTyped = true) :
    Provable .MA (.imp (.imp A .bot)
        (.imp (.imp ((Formula.imp A .bot).substBot .falsehood) .bot) .bot)) ↔
      Provable .HA (.or A A.neg) := by
  rw [goalTarget_imp_bot_eq hAna]
  exact casesProp_iff_provable_HA_or_neg hAna hAcl hAbwt hAwt

/-- **Proposition 3.7(3) reduction equivalence**: for $R := A$ with locally closed, well-typed
$A \in \mathsf{Form}_{\mathsf{NA}^\omega}$,
$\mathsf{MA}^\omega \vdash (\neg R^{\mathbf{F}} \to \bot) \to R$ iff
$\mathsf{NA}^\omega \vdash A$. -/
theorem relevantTarget_iff_of_isNAForm {A : Formula} (hAna : A.isNAForm = true)
    (hAnl : A.noLooseBVar 0 = true) (hAwt : A.WellTyped = true) :
    Provable .MA (.imp (.imp (.neg (A.substBot .falsehood)) .bot) A) ↔ Provable .NA A := by
  have vA_NA := validNA hAna hAnl hAwt
  have vA_MA := validMA_of_NA vA_NA
  rw [Formula.substBot_of_isNAForm _ hAna]
  constructor
  · intro hMA
    have hSub := theorem_substBot (sys := .NA) (S := .top) (by simp) (by simp [Formula.top_def])
      (by simp) (by simpa [Formula.neg_def, Formula.falsehood_def] using vA_MA.has) hMA
    simp only [Formula.substBot_imp, Formula.substBot_bot, Formula.substBot_neg,
      Formula.substBot_of_isNAForm _ hAna] at hSub
    exact (provable_iff _ _).mpr (.impElim ((provable_iff _ _).mp hSub)
      (vA_NA.neg.impIntro .truth))
  · intro hNA
    have hMA := derives_na_to_ma ((provable_iff _ _).mp hNA)
    exact (provable_iff _ _).mpr ((vA_MA.neg.imp validMA_bot).impIntro (Derives.dWeak hMA))

/-- **Proposition 3.7(4) auxiliary reduction**: for $I := A \to \bot$ with locally closed,
well-typed $A \in \mathsf{Form}_{\mathsf{NA}^\omega}$,
$\mathsf{MA}^\omega \vdash I \to I^{\mathbf{F}}$ iff $\mathsf{NA}^\omega \vdash \neg A$. -/
theorem irrelevantTarget_imp_bot_iff_of_isNAForm {A : Formula} (hAna : A.isNAForm = true)
    (hAnl : A.noLooseBVar 0 = true) (hAwt : A.WellTyped = true) :
    Provable .MA (.imp (.imp A .bot) ((Formula.imp A .bot).substBot .falsehood)) ↔
      Provable .NA A.neg := by
  have vA_NA := validNA hAna hAnl hAwt
  have vA_MA := validMA_of_NA vA_NA
  rw [Formula.substBot_imp, Formula.substBot_bot, Formula.substBot_of_isNAForm _ hAna,
    ← Formula.neg_def]
  constructor
  · intro hMA
    have hSub := theorem_substBot (sys := .NA) (S := .top) (by simp) (by simp [Formula.top_def])
      (by simp) (by simpa [Formula.neg_def, Formula.falsehood_def] using vA_MA.has) hMA
    simp only [Formula.substBot_imp, Formula.substBot_bot, Formula.substBot_neg,
      Formula.substBot_of_isNAForm _ hAna] at hSub
    exact (provable_iff _ _).mpr (.impElim ((provable_iff _ _).mp hSub) (vA_NA.impIntro .truth))
  · intro hNA
    have hMA := derives_na_to_ma ((provable_iff _ _).mp hNA)
    exact (provable_iff _ _).mpr ((vA_MA.imp validMA_bot).impIntro (Derives.dWeak hMA))

private lemma provable_PA_neg_neg_iff {H : Formula} (hHha : H.isHAForm = true)
    (hHnl : H.noLooseBVar 0 = true) (hHwt : H.WellTyped = true) :
    Provable .PA H.neg.neg ↔ Provable .PA H := by
  have vH : ValidSys .PA H := ⟨by simpa using hHha, hHnl, hHwt⟩
  constructor
  · intro hnn
    rw [provable_iff] at hnn ⊢
    refine .orElim (.inr rfl) (.lem rfl vH.has hHnl hHwt) (vH.impIntro vH.assume) ?_
    refine vH.neg.impIntro (.impElim (Derives.efq vH.has hHnl hHwt) ?_)
    rw [Formula.neg_def] at hnn
    exact .impElim (Derives.dWeak hnn) vH.neg.assume
  · intro hH
    rw [provable_iff] at hH ⊢
    rw [Formula.neg_def]
    exact vH.neg.impIntro (.impElim
      (show Derives .PA [H.neg] (.imp H .falsehood) from by
        rw [← Formula.neg_def]; exact vH.neg.assume)
      (Derives.dWeak hH))

/-- **Proposition 3.7(4) full reduction**: for locally closed, well-typed
$H \in \mathsf{Form}_{\mathsf{HA}^\omega}$ and $I := \neg H^{\neg\neg} \to \bot$,
$\mathsf{MA}^\omega \vdash I \to I^{\mathbf{F}}$ iff $\mathsf{PA}^\omega \vdash H$. -/
theorem irrelevantTarget_imp_gg_neg_bot_iff {H : Formula} (hHha : H.isHAForm = true)
    (hHnl : H.noLooseBVar 0 = true) (hHwt : H.WellTyped = true) :
    Provable .MA (.imp (.imp H.gg.neg .bot) ((Formula.imp H.gg.neg .bot).substBot .falsehood)) ↔
      Provable .PA H := by
  have hGgNa : H.gg.isNAForm = true := Formula.isNAForm_gg hHha
  have hGgNl : H.gg.noLooseBVar 0 = true := noLooseBVar_gg hHnl
  have hGgWt : H.gg.WellTyped = true := wellTyped_gg hHwt
  have hNegNa : H.gg.neg.isNAForm = true := by
    simpa [Formula.neg_def, Formula.falsehood_def] using hGgNa
  have hNegNl : H.gg.neg.noLooseBVar 0 = true := by
    simpa [Formula.neg_def, Formula.falsehood_def] using hGgNl
  have hNegWt : H.gg.neg.WellTyped = true := by simpa using hGgWt
  refine (irrelevantTarget_imp_bot_iff_of_isNAForm hNegNa hNegNl hNegWt).trans ?_
  have hggEq : H.gg.neg.neg = H.neg.neg.gg := by simp [Formula.gg_neg]
  have hHnn_ha : H.neg.neg.isHAForm = true := by
    simpa [Formula.neg_def, Formula.falsehood_def] using hHha
  have hHnn_nl : H.neg.neg.noLooseBVar 0 = true := by
    simpa [Formula.neg_def, Formula.falsehood_def] using hHnl
  have hHnn_wt : H.neg.neg.WellTyped = true := by simpa using hHwt
  rw [hggEq, ← goedel_gentzen hHnn_ha hHnn_nl hHnn_wt]
  exact provable_PA_neg_neg_iff hHha hHnl hHwt

/-- **Proposition 3.7(4) negative-formula reduction**: for locally closed, well-typed
$A \in \mathsf{Form}_{\mathsf{NA}^\omega}$ and $I := \neg A \to \bot$,
$\mathsf{MA}^\omega \vdash I \to I^{\mathbf{F}}$ iff $\mathsf{NA}^\omega \vdash A$. -/
theorem irrelevantTarget_imp_neg_bot_iff_of_isNAForm {A : Formula} (hAna : A.isNAForm = true)
    (hAnl : A.noLooseBVar 0 = true) (hAwt : A.WellTyped = true) :
    Provable .MA (.imp (.imp A.neg .bot) ((Formula.imp A.neg .bot).substBot .falsehood)) ↔
      Provable .NA A := by
  have hNegNa : A.neg.isNAForm = true := by
    simpa [Formula.neg_def, Formula.falsehood_def] using hAna
  have hNegNl : A.neg.noLooseBVar 0 = true := by
    simpa [Formula.neg_def, Formula.falsehood_def] using hAnl
  have hNegWt : A.neg.WellTyped = true := by simpa using hAwt
  refine (irrelevantTarget_imp_bot_iff_of_isNAForm hNegNa hNegNl hNegWt).trans ?_
  have hAnn_na : A.neg.neg.isNAForm = true := by
    simpa [Formula.neg_def, Formula.falsehood_def] using hNegNa
  have hAnn_nl : A.neg.neg.noLooseBVar 0 = true := by
    simpa [Formula.neg_def, Formula.falsehood_def] using hNegNl
  have hAnn_wt : A.neg.neg.WellTyped = true := by simpa using hNegWt
  have h1 : Provable .NA A.neg.neg ↔ Provable .NA A.neg.neg.gg := by
    have heq := theorem_gg_iff_of_isNAForm hAnn_na hAnn_nl hAnn_wt
    simp only [provable_iff] at heq ⊢
    exact ⟨fun h ↦ .impElim (Derives.iff_mp heq) h, fun h ↦ .impElim (Derives.iff_mpr heq) h⟩
  have h2 : Provable .NA A.gg ↔ Provable .NA A := by
    have heq := theorem_gg_iff_of_isNAForm hAna hAnl hAwt
    simp only [provable_iff] at heq ⊢
    exact ⟨fun h ↦ .impElim (Derives.iff_mpr heq) h, fun h ↦ .impElim (Derives.iff_mp heq) h⟩
  exact h1.trans <|
    (goedel_gentzen (Formula.isNAForm_imp_isHAForm hAnn_na) hAnn_nl hAnn_wt).symm.trans <|
    (provable_PA_neg_neg_iff (Formula.isNAForm_imp_isHAForm hAna) hAnl hAwt).trans <|
    (goedel_gentzen (Formula.isNAForm_imp_isHAForm hAna) hAnl hAwt).trans h2

private lemma wellTypedClosedMAForm_not_computablePred_to_wellTypedMAForm
    {q : WellTypedMAForm → Prop}
    (h : ¬ ComputablePred fun A : WellTypedClosedMAForm ↦
      q ⟨A.1, A.2.1, Formula.isClosed_imp_noLooseBVar A.2.2.1, A.2.2.2⟩) :
    ¬ ComputablePred q := by
  intro hq
  have hf : Primrec fun A : WellTypedClosedMAForm ↦
      (⟨A.1, A.2.1, Formula.isClosed_imp_noLooseBVar A.2.2.1, A.2.2.2⟩ : WellTypedMAForm) :=
    primrec_wellTypedMAForm_mk primrec_wellTypedClosedMAForm_val
      fun A ↦ ⟨A.2.1, Formula.isClosed_imp_noLooseBVar A.2.2.1, A.2.2.2⟩
  exact h (ComputablePred.computable_of_manyOneReducible (ManyOneReducible.mk q hf.to_comp) hq)

private lemma wellTypedClosedMAForm_not_computablePred_to_closedMAForm {q : ClosedMAForm → Prop}
    (h : ¬ ComputablePred fun A : WellTypedClosedMAForm ↦ q ⟨A.1, A.2.1, A.2.2.1⟩) :
    ¬ ComputablePred q := by
  intro hq
  have hf : Primrec fun A : WellTypedClosedMAForm ↦ (⟨A.1, A.2.1, A.2.2.1⟩ : ClosedMAForm) :=
    primrec_closedMAForm_mk primrec_wellTypedClosedMAForm_val fun A ↦ ⟨A.2.1, A.2.2.1⟩
  exact h (ComputablePred.computable_of_manyOneReducible (ManyOneReducible.mk q hf.to_comp) hq)

private lemma wellTypedMAForm_not_computablePred_to_maForm {q : MAForm → Prop}
    (h : ¬ ComputablePred fun A : WellTypedMAForm ↦ q ⟨A.1, A.2.1⟩) : ¬ ComputablePred q := by
  intro hq
  have hf : Primrec fun A : WellTypedMAForm ↦ (⟨A.1, A.2.1⟩ : MAForm) :=
    primrec_maForm_mk primrec_wellTypedMAForm_val fun A ↦ A.2.1
  exact h (ComputablePred.computable_of_manyOneReducible (ManyOneReducible.mk q hf.to_comp) hq)

private lemma maForm_not_computablePred_to_formula {q : Formula → Prop}
    (h : ¬ ComputablePred fun A : MAForm ↦ q A.1) : ¬ ComputablePred q :=
  fun hq ↦ h (ComputablePred.computable_of_manyOneReducible
    (ManyOneReducible.mk q primrec_maForm_val.to_comp) hq)

/-- **Proposition 3.7(1) (`prop:SetsUndec`)** on `WellTypedClosedMAForm`: there is no recursive
algorithm deciding whether $\mathsf{MA}^\omega \vdash D^{\mathbf{F}} \to D$. -/
theorem not_computablePred_definiteTarget_wellTypedClosedMAForm :
    ¬ ComputablePred fun D : WellTypedClosedMAForm ↦
      Provable .MA (.imp (D.1.substBot .falsehood) D.1) := by
  let f : ℕ → WellTypedClosedMAForm := fun e ↦
    ⟨.imp .bot (haltingFormulaNA e).1,
      by simp [Formula.isNAForm_imp_isMAForm (haltingFormulaNA e).2.1],
      by rw [Formula.isClosed_def, Formula.isClosedAt_imp, Bool.and_eq_true]
         exact ⟨by simp, Formula.isClosed_def _ ▸ (haltingFormulaNA e).2.2⟩,
      by simp [haltingFormulaNA_wt e],
      by simp [haltingFormulaNA_bwt e]⟩
  have hf : Primrec f := primrec_wellTypedClosedMAForm_mk
    (primrec_formula_imp.comp (Primrec.const Formula.bot)
      (primrec_closedNAForm_val.comp primrec_haltingFormulaNA))
    fun e ↦ (f e).2
  exact not_computablePred_of_halting_reduction hf fun e ↦
    (mem_diagonalHaltingSet_iff_provable_NA e).trans
      (definiteTarget_imp_bot_iff (haltingFormulaNA e).2.1
        (haltingFormulaNA_nl0 e) (haltingFormulaNA_wt e)).symm

/-- **Proposition 3.7(1) (`prop:SetsUndec`)** on `WellTypedMAForm`: there is no recursive
algorithm deciding whether $\mathsf{MA}^\omega \vdash D^{\mathbf{F}} \to D$. -/
theorem not_computablePred_definiteTarget_wellTypedMAForm :
    ¬ ComputablePred fun D : WellTypedMAForm ↦
      Provable .MA (.imp (D.1.substBot .falsehood) D.1) :=
  wellTypedClosedMAForm_not_computablePred_to_wellTypedMAForm
    not_computablePred_definiteTarget_wellTypedClosedMAForm

/-- **Proposition 3.7(1) (`prop:SetsUndec`)** on `ClosedMAForm`: there is no recursive algorithm
deciding whether $\mathsf{MA}^\omega \vdash D^{\mathbf{F}} \to D$. -/
theorem not_computablePred_definiteTarget_closedMAForm :
    ¬ ComputablePred fun D : ClosedMAForm ↦ Provable .MA (.imp (D.1.substBot .falsehood) D.1) :=
  wellTypedClosedMAForm_not_computablePred_to_closedMAForm
    not_computablePred_definiteTarget_wellTypedClosedMAForm

/-- **Proposition 3.7(1) (`prop:SetsUndec`)** on `MAForm`: there is no recursive algorithm
deciding whether $\mathsf{MA}^\omega \vdash D^{\mathbf{F}} \to D$. -/
theorem not_computablePred_definiteTarget_maForm :
    ¬ ComputablePred fun D : MAForm ↦ Provable .MA (.imp (D.1.substBot .falsehood) D.1) :=
  wellTypedMAForm_not_computablePred_to_maForm not_computablePred_definiteTarget_wellTypedMAForm

/-- **Proposition 3.7(1) (`prop:SetsUndec`)** on `Formula`: there is no recursive algorithm
deciding whether $\mathsf{MA}^\omega \vdash D^{\mathbf{F}} \to D$. -/
theorem not_computablePred_definiteTarget :
    ¬ ComputablePred fun D : Formula ↦ Provable .MA (.imp (D.substBot .falsehood) D) :=
  maForm_not_computablePred_to_formula not_computablePred_definiteTarget_maForm

/-- **Proposition 3.7(2) (`prop:SetsUndec`)** on `WellTypedClosedMAForm`, conditional on
`System.PA.IsConsistent`: there is no recursive algorithm deciding whether
$\mathsf{MA}^\omega \vdash G \to (G^{\mathbf{F}} \to \bot) \to \bot$. -/
theorem not_computablePred_goalTarget_wellTypedClosedMAForm_of_consistent
    (hcon : System.PA.IsConsistent) :
    ¬ ComputablePred fun G : WellTypedClosedMAForm ↦
      Provable .MA (.imp G.1 (.imp (.imp (G.1.substBot .falsehood) .bot) .bot)) := by
  intro hdec
  let g : WellTypedClosedNAForm → WellTypedClosedMAForm := fun A ↦
    ⟨.imp A.1 .bot,
      by simp [Formula.isNAForm_imp_isMAForm A.2.1],
      by rw [Formula.isClosed_def, Formula.isClosedAt_imp, Bool.and_eq_true]
         exact ⟨Formula.isClosed_def _ ▸ A.2.2.1, by simp⟩,
      by simp [A.2.2.2.1],
      by simp [A.2.2.2.2]⟩
  have hg : Primrec g := primrec_wellTypedClosedMAForm_mk
    (primrec_formula_imp.comp primrec_wellTypedClosedNAForm_val (Primrec.const Formula.bot))
    fun A ↦ (g A).2
  have hcomp := (ComputablePred.computable_of_manyOneReducible
    (ManyOneReducible.mk (fun G : WellTypedClosedMAForm ↦
      Provable .MA (.imp G.1 (.imp (.imp (G.1.substBot .falsehood) .bot) .bot)))
      hg.to_comp) hdec).of_eq fun A ↦ by
    dsimp [g]
    rw [goalTarget_imp_bot_eq A.2.1]
  exact not_computablePred_casesUndecidable_of_consistent hcon hcomp

/-- **Proposition 3.7(2) (`prop:SetsUndec`)** on `WellTypedClosedMAForm`: there is no recursive
algorithm deciding whether $\mathsf{MA}^\omega \vdash G \to (G^{\mathbf{F}} \to \bot) \to \bot$. -/
theorem not_computablePred_goalTarget_wellTypedClosedMAForm :
    ¬ ComputablePred fun G : WellTypedClosedMAForm ↦
      Provable .MA (.imp G.1 (.imp (.imp (G.1.substBot .falsehood) .bot) .bot)) :=
  not_computablePred_goalTarget_wellTypedClosedMAForm_of_consistent paOmega_isConsistent

/-- **Proposition 3.7(2) (`prop:SetsUndec`)** on `WellTypedMAForm`, conditional on
`System.PA.IsConsistent`. -/
theorem not_computablePred_goalTarget_wellTypedMAForm_of_consistent
    (hcon : System.PA.IsConsistent) :
    ¬ ComputablePred fun G : WellTypedMAForm ↦
      Provable .MA (.imp G.1 (.imp (.imp (G.1.substBot .falsehood) .bot) .bot)) :=
  wellTypedClosedMAForm_not_computablePred_to_wellTypedMAForm
    (not_computablePred_goalTarget_wellTypedClosedMAForm_of_consistent hcon)

/-- **Proposition 3.7(2) (`prop:SetsUndec`)** on `WellTypedMAForm`. -/
theorem not_computablePred_goalTarget_wellTypedMAForm :
    ¬ ComputablePred fun G : WellTypedMAForm ↦
      Provable .MA (.imp G.1 (.imp (.imp (G.1.substBot .falsehood) .bot) .bot)) :=
  not_computablePred_goalTarget_wellTypedMAForm_of_consistent paOmega_isConsistent

/-- **Proposition 3.7(2) (`prop:SetsUndec`)** on `ClosedMAForm`, conditional on
`System.PA.IsConsistent`. -/
theorem not_computablePred_goalTarget_closedMAForm_of_consistent (hcon : System.PA.IsConsistent) :
    ¬ ComputablePred fun G : ClosedMAForm ↦
      Provable .MA (.imp G.1 (.imp (.imp (G.1.substBot .falsehood) .bot) .bot)) :=
  wellTypedClosedMAForm_not_computablePred_to_closedMAForm
    (not_computablePred_goalTarget_wellTypedClosedMAForm_of_consistent hcon)

/-- **Proposition 3.7(2) (`prop:SetsUndec`)** on `ClosedMAForm`: there is no recursive algorithm
deciding whether $\mathsf{MA}^\omega \vdash G \to (G^{\mathbf{F}} \to \bot) \to \bot$. -/
theorem not_computablePred_goalTarget_closedMAForm :
    ¬ ComputablePred fun G : ClosedMAForm ↦
      Provable .MA (.imp G.1 (.imp (.imp (G.1.substBot .falsehood) .bot) .bot)) :=
  not_computablePred_goalTarget_closedMAForm_of_consistent paOmega_isConsistent

/-- **Proposition 3.7(2) (`prop:SetsUndec`)** on `MAForm`, conditional on
`System.PA.IsConsistent`. -/
theorem not_computablePred_goalTarget_maForm_of_consistent (hcon : System.PA.IsConsistent) :
    ¬ ComputablePred fun G : MAForm ↦
      Provable .MA (.imp G.1 (.imp (.imp (G.1.substBot .falsehood) .bot) .bot)) :=
  wellTypedMAForm_not_computablePred_to_maForm
    (not_computablePred_goalTarget_wellTypedMAForm_of_consistent hcon)

/-- **Proposition 3.7(2) (`prop:SetsUndec`)** on `MAForm`. -/
theorem not_computablePred_goalTarget_maForm :
    ¬ ComputablePred fun G : MAForm ↦
      Provable .MA (.imp G.1 (.imp (.imp (G.1.substBot .falsehood) .bot) .bot)) :=
  not_computablePred_goalTarget_maForm_of_consistent paOmega_isConsistent

/-- **Proposition 3.7(2) (`prop:SetsUndec`)** on `Formula`, conditional on
`System.PA.IsConsistent`. -/
theorem not_computablePred_goalTarget_of_consistent (hcon : System.PA.IsConsistent) :
    ¬ ComputablePred fun G : Formula ↦
      Provable .MA (.imp G (.imp (.imp (G.substBot .falsehood) .bot) .bot)) :=
  maForm_not_computablePred_to_formula (not_computablePred_goalTarget_maForm_of_consistent hcon)

/-- **Proposition 3.7(2) (`prop:SetsUndec`)** on `Formula`. -/
theorem not_computablePred_goalTarget :
    ¬ ComputablePred fun G : Formula ↦
      Provable .MA (.imp G (.imp (.imp (G.substBot .falsehood) .bot) .bot)) :=
  not_computablePred_goalTarget_of_consistent paOmega_isConsistent

/-- **Proposition 3.7(3) (`prop:SetsUndec`)** on `WellTypedClosedMAForm`: there is no recursive
algorithm deciding whether $\mathsf{MA}^\omega \vdash (\neg R^{\mathbf{F}} \to \bot) \to R$. -/
theorem not_computablePred_relevantTarget_wellTypedClosedMAForm :
    ¬ ComputablePred fun R : WellTypedClosedMAForm ↦
      Provable .MA (.imp (.imp (.neg (R.1.substBot .falsehood)) .bot) R.1) := by
  let f : ℕ → WellTypedClosedMAForm := fun e ↦
    ⟨(haltingFormulaNA e).1, Formula.isNAForm_imp_isMAForm (haltingFormulaNA e).2.1,
      (haltingFormulaNA e).2.2, haltingFormulaNA_wt e, haltingFormulaNA_bwt e⟩
  have hf : Primrec f := primrec_wellTypedClosedMAForm_mk
    (primrec_closedNAForm_val.comp primrec_haltingFormulaNA) fun e ↦ (f e).2
  exact not_computablePred_of_halting_reduction hf fun e ↦
    (mem_diagonalHaltingSet_iff_provable_NA e).trans
      (relevantTarget_iff_of_isNAForm (haltingFormulaNA e).2.1
        (haltingFormulaNA_nl0 e) (haltingFormulaNA_wt e)).symm

/-- **Proposition 3.7(3) (`prop:SetsUndec`)** on `WellTypedMAForm`: there is no recursive
algorithm deciding whether $\mathsf{MA}^\omega \vdash (\neg R^{\mathbf{F}} \to \bot) \to R$. -/
theorem not_computablePred_relevantTarget_wellTypedMAForm :
    ¬ ComputablePred fun R : WellTypedMAForm ↦
      Provable .MA (.imp (.imp (.neg (R.1.substBot .falsehood)) .bot) R.1) :=
  wellTypedClosedMAForm_not_computablePred_to_wellTypedMAForm
    not_computablePred_relevantTarget_wellTypedClosedMAForm

/-- **Proposition 3.7(3) (`prop:SetsUndec`)** on `ClosedMAForm`: there is no recursive algorithm
deciding whether $\mathsf{MA}^\omega \vdash (\neg R^{\mathbf{F}} \to \bot) \to R$. -/
theorem not_computablePred_relevantTarget_closedMAForm :
    ¬ ComputablePred fun R : ClosedMAForm ↦
      Provable .MA (.imp (.imp (.neg (R.1.substBot .falsehood)) .bot) R.1) :=
  wellTypedClosedMAForm_not_computablePred_to_closedMAForm
    not_computablePred_relevantTarget_wellTypedClosedMAForm

/-- **Proposition 3.7(3) (`prop:SetsUndec`)** on `MAForm`: there is no recursive algorithm
deciding whether $\mathsf{MA}^\omega \vdash (\neg R^{\mathbf{F}} \to \bot) \to R$. -/
theorem not_computablePred_relevantTarget_maForm :
    ¬ ComputablePred fun R : MAForm ↦
      Provable .MA (.imp (.imp (.neg (R.1.substBot .falsehood)) .bot) R.1) :=
  wellTypedMAForm_not_computablePred_to_maForm not_computablePred_relevantTarget_wellTypedMAForm

/-- **Proposition 3.7(3) (`prop:SetsUndec`)** on `Formula`: there is no recursive algorithm
deciding whether $\mathsf{MA}^\omega \vdash (\neg R^{\mathbf{F}} \to \bot) \to R$. -/
theorem not_computablePred_relevantTarget :
    ¬ ComputablePred fun R : Formula ↦
      Provable .MA (.imp (.imp (.neg (R.substBot .falsehood)) .bot) R) :=
  maForm_not_computablePred_to_formula not_computablePred_relevantTarget_maForm

/-- **Proposition 3.7(4) (`prop:SetsUndec`)** on `WellTypedClosedMAForm`: there is no recursive
algorithm deciding whether $\mathsf{MA}^\omega \vdash I \to I^{\mathbf{F}}$. -/
theorem not_computablePred_irrelevantTarget_wellTypedClosedMAForm :
    ¬ ComputablePred fun I : WellTypedClosedMAForm ↦
      Provable .MA (.imp I.1 (I.1.substBot .falsehood)) := by
  let f : ℕ → WellTypedClosedMAForm := fun e ↦
    ⟨.imp (haltingFormulaNA e).1.neg .bot,
      by simp [Formula.neg_def, Formula.falsehood_def,
           Formula.isNAForm_imp_isMAForm (haltingFormulaNA e).2.1],
      by rw [Formula.isClosed_def, Formula.isClosedAt_imp, Bool.and_eq_true]
         refine ⟨?_, by simp⟩
         rw [Formula.neg_def, Formula.falsehood_def, Formula.isClosedAt_imp, Bool.and_eq_true]
         exact ⟨Formula.isClosed_def _ ▸ (haltingFormulaNA e).2.2, by simp⟩,
      by simp [Formula.neg_def, Formula.falsehood_def, haltingFormulaNA_wt e],
      by simp [Formula.neg_def, Formula.falsehood_def, haltingFormulaNA_bwt e]⟩
  have hf : Primrec f := primrec_wellTypedClosedMAForm_mk
    (primrec_formula_imp.comp
      (primrec_formula_neg.comp (primrec_closedNAForm_val.comp primrec_haltingFormulaNA))
      (Primrec.const Formula.bot))
    fun e ↦ (f e).2
  exact not_computablePred_of_halting_reduction hf fun e ↦
    (mem_diagonalHaltingSet_iff_provable_NA e).trans
      (irrelevantTarget_imp_neg_bot_iff_of_isNAForm (haltingFormulaNA e).2.1
        (haltingFormulaNA_nl0 e) (haltingFormulaNA_wt e)).symm

/-- **Proposition 3.7(4) (`prop:SetsUndec`)** on `WellTypedMAForm`: there is no recursive
algorithm deciding whether $\mathsf{MA}^\omega \vdash I \to I^{\mathbf{F}}$. -/
theorem not_computablePred_irrelevantTarget_wellTypedMAForm :
    ¬ ComputablePred fun I : WellTypedMAForm ↦
      Provable .MA (.imp I.1 (I.1.substBot .falsehood)) :=
  wellTypedClosedMAForm_not_computablePred_to_wellTypedMAForm
    not_computablePred_irrelevantTarget_wellTypedClosedMAForm

/-- **Proposition 3.7(4) (`prop:SetsUndec`)** on `ClosedMAForm`: there is no recursive algorithm
deciding whether $\mathsf{MA}^\omega \vdash I \to I^{\mathbf{F}}$. -/
theorem not_computablePred_irrelevantTarget_closedMAForm :
    ¬ ComputablePred fun I : ClosedMAForm ↦
      Provable .MA (.imp I.1 (I.1.substBot .falsehood)) :=
  wellTypedClosedMAForm_not_computablePred_to_closedMAForm
    not_computablePred_irrelevantTarget_wellTypedClosedMAForm

/-- **Proposition 3.7(4) (`prop:SetsUndec`)** on `MAForm`: there is no recursive algorithm
deciding whether $\mathsf{MA}^\omega \vdash I \to I^{\mathbf{F}}$. -/
theorem not_computablePred_irrelevantTarget_maForm :
    ¬ ComputablePred fun I : MAForm ↦
      Provable .MA (.imp I.1 (I.1.substBot .falsehood)) :=
  wellTypedMAForm_not_computablePred_to_maForm not_computablePred_irrelevantTarget_wellTypedMAForm

/-- **Proposition 3.7(4) (`prop:SetsUndec`)** on `Formula`: there is no recursive algorithm
deciding whether $\mathsf{MA}^\omega \vdash I \to I^{\mathbf{F}}$. -/
theorem not_computablePred_irrelevantTarget :
    ¬ ComputablePred fun I : Formula ↦ Provable .MA (.imp I (I.substBot .falsehood)) :=
  maForm_not_computablePred_to_formula not_computablePred_irrelevantTarget_maForm

/-- **Proposition 3.7 (`prop:SetsUndec`)**, conditional on `System.PA.IsConsistent`, over
`WellTypedClosedMAForm`: none of the four $\mathsf{MA}^\omega$-derivability properties from
Lemma 3.5 (`lem:set_props`) is recursively decidable on closed well-typed
$\mathsf{MA}^\omega$-formulas. -/
theorem proposition_setsUndecidable_of_consistent (hcon : System.PA.IsConsistent) :
    (¬ ComputablePred fun D : WellTypedClosedMAForm ↦
      Provable .MA (.imp (D.1.substBot .falsehood) D.1)) ∧
    (¬ ComputablePred fun G : WellTypedClosedMAForm ↦
      Provable .MA (.imp G.1 (.imp (.imp (G.1.substBot .falsehood) .bot) .bot))) ∧
    (¬ ComputablePred fun R : WellTypedClosedMAForm ↦
      Provable .MA (.imp (.imp (.neg (R.1.substBot .falsehood)) .bot) R.1)) ∧
    (¬ ComputablePred fun I : WellTypedClosedMAForm ↦
      Provable .MA (.imp I.1 (I.1.substBot .falsehood))) :=
  ⟨not_computablePred_definiteTarget_wellTypedClosedMAForm,
    not_computablePred_goalTarget_wellTypedClosedMAForm_of_consistent hcon,
    not_computablePred_relevantTarget_wellTypedClosedMAForm,
    not_computablePred_irrelevantTarget_wellTypedClosedMAForm⟩

/-- **Proposition 3.7 (`prop:SetsUndec`)** over `WellTypedClosedMAForm`: none of the four
$\mathsf{MA}^\omega$-derivability properties from Lemma 3.5 (`lem:set_props`) is recursively
decidable on closed well-typed $\mathsf{MA}^\omega$-formulas. -/
theorem proposition_setsUndecidable :
    (¬ ComputablePred fun D : WellTypedClosedMAForm ↦
      Provable .MA (.imp (D.1.substBot .falsehood) D.1)) ∧
    (¬ ComputablePred fun G : WellTypedClosedMAForm ↦
      Provable .MA (.imp G.1 (.imp (.imp (G.1.substBot .falsehood) .bot) .bot))) ∧
    (¬ ComputablePred fun R : WellTypedClosedMAForm ↦
      Provable .MA (.imp (.imp (.neg (R.1.substBot .falsehood)) .bot) R.1)) ∧
    (¬ ComputablePred fun I : WellTypedClosedMAForm ↦
      Provable .MA (.imp I.1 (I.1.substBot .falsehood))) :=
  proposition_setsUndecidable_of_consistent paOmega_isConsistent

/-- **Proposition 3.7 (`prop:SetsUndec`)** over `WellTypedMAForm`. -/
theorem proposition_setsUndecidable_wellTypedMAForm :
    (¬ ComputablePred fun D : WellTypedMAForm ↦
      Provable .MA (.imp (D.1.substBot .falsehood) D.1)) ∧
    (¬ ComputablePred fun G : WellTypedMAForm ↦
      Provable .MA (.imp G.1 (.imp (.imp (G.1.substBot .falsehood) .bot) .bot))) ∧
    (¬ ComputablePred fun R : WellTypedMAForm ↦
      Provable .MA (.imp (.imp (.neg (R.1.substBot .falsehood)) .bot) R.1)) ∧
    (¬ ComputablePred fun I : WellTypedMAForm ↦
      Provable .MA (.imp I.1 (I.1.substBot .falsehood))) :=
  ⟨not_computablePred_definiteTarget_wellTypedMAForm,
    not_computablePred_goalTarget_wellTypedMAForm,
    not_computablePred_relevantTarget_wellTypedMAForm,
    not_computablePred_irrelevantTarget_wellTypedMAForm⟩

/-- **Proposition 3.7 (`prop:SetsUndec`)** over `MAForm`. -/
theorem proposition_setsUndecidable_maForm :
    (¬ ComputablePred fun D : MAForm ↦ Provable .MA (.imp (D.1.substBot .falsehood) D.1)) ∧
    (¬ ComputablePred fun G : MAForm ↦
      Provable .MA (.imp G.1 (.imp (.imp (G.1.substBot .falsehood) .bot) .bot))) ∧
    (¬ ComputablePred fun R : MAForm ↦
      Provable .MA (.imp (.imp (.neg (R.1.substBot .falsehood)) .bot) R.1)) ∧
    (¬ ComputablePred fun I : MAForm ↦ Provable .MA (.imp I.1 (I.1.substBot .falsehood))) :=
  ⟨not_computablePred_definiteTarget_maForm, not_computablePred_goalTarget_maForm,
    not_computablePred_relevantTarget_maForm, not_computablePred_irrelevantTarget_maForm⟩

end Papers.arxiv_2605_20452
