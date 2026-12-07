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

public import Papers.arxiv_2605_20452.FormulaClasses
public import Papers.arxiv_2605_20452.ProofTerms

/-!
# Refined $A$-Translation and Combined Decision-and-Proof Extractors

Theorem 4.1 (`Thm:ATrans`), Corollary 4.2 (`cor:ATrans`), Remark 4.3 generalized multi-formula
form using `Formula.multiImp` and `Formula.multiAnd`, and combined `Option ProofTerm`
extractors implementing Definition 3.4 and Lemma 3.5 in one specification (Section 5.1.2).

## Main declarations

- `Papers.arxiv_2605_20452.derives_refined_a_translation`,
  `Papers.arxiv_2605_20452.refined_a_translation`: Theorem 4.1 (`Thm:ATrans`).
- `Papers.arxiv_2605_20452.corollary_refined_a_translation`: Corollary 4.2 (`cor:ATrans`) for
  $D \in \mathcal{D}$ and $G \in \mathcal{G}$.
- `Papers.arxiv_2605_20452.remark_refined_a_translation_multi`: Remark 4.3 generalized form
  using `Formula.multiImp` and `Formula.multiAnd`.
- `Papers.arxiv_2605_20452.extractDGRI`, `extractDefinite`, `extractGoal`, `extractRelevant`,
  `extractIrrelevant`: Section 5.1.2 `Option ProofTerm` combined decision-and-proof extractors,
  with completeness (`extractDGRI_isSome_iff`) and soundness (`extractDGRI_sound`).

## Source correspondence

- `ATrans.tex` (`arXiv:2605.20452v3`, Section 4.1, Theorem 4.1,
  Corollary 4.2, Remark 4.3; Section 5.1.2).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_20452

/-! ### Refined $A$-Translation (Theorem 4.1, Corollary 4.2, Remark 4.3) -/

private lemma noLooseBVar_substBot0 {S A : Formula}
    (hS : S.noLooseBVar 0 = true) {k : ℕ} (hA : A.noLooseBVar k = true) :
    (A.substBot S).noLooseBVar k = true := by
  induction A generalizing k with
  | bot => simp only [Formula.substBot_bot]; exact Formula.noLooseBVar_mono (Nat.zero_le k) S hS
  | _ => simp_all

private lemma wellTyped_substBot0 {S A : Formula}
    (hSnl : S.noLooseBVar 0 = true) (hSwt : S.WellTyped = true) (hA : A.WellTyped = true) :
    (A.substBot S).WellTyped = true := by
  induction A with
  | bot => simp [hSwt]
  | all _ _ ih | ex _ _ ih =>
    simp only [Formula.wellTyped_all, Formula.wellTyped_ex, Bool.and_eq_true] at hA
    simp [Formula.bvarHasType_substBot
      (fun _ ↦ formula_bvarHasType_of_noLooseBVar (Nat.zero_le _) hSnl) hA.1, ih hA.2]
  | _ => simp_all

private lemma bvarHasType_substBot0 {S A : Formula} (hSnl : S.noLooseBVar 0 = true)
    {k : ℕ} {τ : Ty} (hA : A.bvarHasType k τ = true) :
    (A.substBot S).bvarHasType k τ = true :=
  Formula.bvarHasType_substBot (fun _ ↦ formula_bvarHasType_of_noLooseBVar (Nat.zero_le _) hSnl) hA

private lemma isNAForm_substBot_ff {A : Formula} (hA : A.isMAForm = true) :
    (A.substBot .falsehood).isNAForm = true :=
  Formula.isNAForm_substBot (Formula.isNAForm_falsehood) hA

private lemma substBot_of_isNAForm (S : Formula) {A : Formula} (hA : A.isNAForm = true) :
    A.substBot S = A := by
  induction A with
  | bot => simp at hA
  | atom _ => simp
  | imp _ _ ih1 ih2 =>
    simp only [Formula.isNAForm_imp, Bool.and_eq_true] at hA
    simp [ih1 hA.1, ih2 hA.2]
  | and _ _ ih1 ih2 =>
    simp only [Formula.isNAForm_and, Bool.and_eq_true] at hA
    simp [ih1 hA.1, ih2 hA.2]
  | all _ _ ih =>
    simp only [Formula.isNAForm_all] at hA
    simp [ih hA]
  | or _ _ => simp at hA
  | ex _ _ => simp at hA

private lemma validMA_open0 {τ : Ty} {A : Formula} {u : Term} (hu : u.typeOf = some τ)
    (hunl : u.noLooseBVar 0 = true) (hMA : A.isMAForm = true)
    (hbv : A.bvarHasType 0 τ = true) (hnl : A.noLooseBVar 1 = true) (hwt : A.WellTyped = true) :
    ValidSys .MA (A.openFormula 0 u) :=
  ⟨System.hasFormula_openFormula hu hbv (by simpa using hMA),
    noLooseBVar_openFormula hunl hnl, wellTyped_openFormula hunl hwt⟩

private lemma ma_bot_goal_of_thm_hyps {Γ : List Formula} {τ : Ty} {D G : Formula}
    (hDF_imp_D : Derives .MA Γ (.imp (D.substBot .falsehood) D))
    (hG_prop : Derives .MA Γ (.all τ (.imp G (.imp (.imp (G.substBot .falsehood) .bot) .bot))))
    (hMain : Derives .MA Γ (.imp D (.imp (.all τ (.imp G .bot)) .bot))) :
    Derives .MA Γ (.imp (D.substBot .falsehood)
      (.imp (.all τ (.imp (G.substBot .falsehood) .bot)) .bot)) := by
  obtain ⟨vDF, _⟩ := valid_imp_iff.mp (Derives.valid_of_derives hDF_imp_D)
  obtain ⟨_, vAllImpBot⟩ := valid_imp_iff.mp (Derives.valid_of_derives hMain)
  obtain ⟨vAllGbot, vBot⟩ := valid_imp_iff.mp vAllImpBot
  have hGbv : G.bvarHasType 0 τ = true := by
    have hw := (Derives.valid_of_derives hG_prop).wt
    simp only [Formula.wellTyped_all, Formula.wellTyped_imp, Formula.bvarHasType_imp,
      Bool.and_eq_true] at hw
    exact hw.1.1
  have hGnl : G.noLooseBVar 1 = true := by
    have hn := (Derives.valid_of_derives hG_prop).nl
    simp only [Formula.noLooseBVar_all, Formula.noLooseBVar_imp, Bool.and_eq_true] at hn
    exact hn.1
  have hGwt : G.WellTyped = true := by
    have hw := (Derives.valid_of_derives hG_prop).wt
    simp only [Formula.wellTyped_all, Formula.wellTyped_imp, Bool.and_eq_true] at hw
    exact hw.2.1
  have hGma : G.isMAForm = true := by
    have hh := (Derives.valid_of_derives hG_prop).has
    simp only [System.hasFormula_MA, Formula.isMAForm_all, Formula.isMAForm_imp,
      Bool.and_eq_true] at hh
    exact hh.1
  have hGFma := System.hasFormula_substBot (sys := .MA) ValidSys.ff.has hGma
  have hGFbv : (G.substBot .falsehood).bvarHasType 0 τ = true :=
    bvarHasType_substBot0 (ValidSys.ff (sys := .MA)).nl hGbv
  have hGFnl := noLooseBVar_substBot0 (ValidSys.ff (sys := .MA)).nl hGnl
  have hGFwt := wellTyped_substBot0 (ValidSys.ff (sys := .MA)).nl
    (ValidSys.ff (sys := .MA)).wt hGwt
  have vAllGFbot : ValidSys .MA (.all τ (.imp (G.substBot .falsehood) .bot)) :=
    ValidSys.all (hasFormula_imp_iff.mpr ⟨hGFma, vBot.has⟩)
      (by simp [hGFbv]) (by simp [hGFnl]) (by simp [hGFwt])
  let Δ := (.all τ (.imp (G.substBot .falsehood) .bot)) :: (D.substBot .falsehood) :: Γ
  refine vDF.impIntro (vAllGFbot.impIntro (.impElim (.impElim (Derives.dWeak hMain)
    (.impElim (Derives.dWeak hDF_imp_D) vDF.assume)) ?_))
  refine vAllGbot.allI (freshVar_spec List.mem_cons_self τ)
    (fun _ hC ↦ freshVar_spec (List.mem_cons_of_mem _ hC) τ) ?_
  let x := freshVar ((.imp G .bot) :: Δ)
  have vGx : ValidSys .MA (G.openFormula 0 (.fvar x τ)) :=
    validMA_open0 (u := .fvar x τ) (by simp) (by simp) hGma hGbv hGnl hGwt
  rw [Formula.openFormula_imp, Formula.openFormula_bot]
  refine vGx.impIntro ?_
  have hGx_prop := dAllE (t := .fvar x τ) (Derives.dWeak hG_prop
    (Γ := Γ) (Δ := (G.openFormula 0 (.fvar x τ)) :: Δ)
    (fun _ h ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))))
  simp only [Formula.openFormula_imp, Formula.openFormula_bot] at hGx_prop
  have hAllGF_x := dAllE (t := .fvar x τ) (vAllGFbot.assume
    (Γ := (G.openFormula 0 (.fvar x τ)) :: Δ) (hmem := List.mem_cons_of_mem _ List.mem_cons_self))
  simp only [Formula.openFormula_imp, Formula.openFormula_bot] at hAllGF_x
  exact .impElim (.impElim hGx_prop vGx.assume) hAllGF_x

/-- Context-generalized **Theorem 4.1 (`Thm:ATrans`)**: refined $A$-translation from
$\mathsf{MA}^\omega$ into $\mathsf{HA}^\omega$. -/
theorem derives_refined_a_translation {Γ : List Formula} {τ : Ty} {D G : Formula}
    (hDF_imp_D : Derives .MA Γ (.imp (D.substBot .falsehood) D))
    (hG_prop : Derives .MA Γ (.all τ (.imp G (.imp (.imp (G.substBot .falsehood) .bot) .bot))))
    (hMain : Derives .MA Γ (.imp D (.imp (.all τ (.imp G .bot)) .bot)))
    (hDma : D.isMAForm = true) :
    Derives .HA (Γ.map (·.substBot (.ex τ (G.substBot .falsehood))))
      (.imp (D.substBot .falsehood) (.ex τ (G.substBot .falsehood))) := by
  have hMA_goal := ma_bot_goal_of_thm_hyps hDF_imp_D hG_prop hMain
  have hGma : G.isMAForm = true := by
    have hh := (Derives.valid_of_derives hG_prop).has
    simp only [System.hasFormula_MA, Formula.isMAForm_all, Formula.isMAForm_imp,
      Bool.and_eq_true] at hh
    exact hh.1
  have hGbv : G.bvarHasType 0 τ = true := by
    have hw := (Derives.valid_of_derives hG_prop).wt
    simp only [Formula.wellTyped_all, Formula.wellTyped_imp, Formula.bvarHasType_imp,
      Bool.and_eq_true] at hw
    exact hw.1.1
  have hGnl : G.noLooseBVar 1 = true := by
    have hn := (Derives.valid_of_derives hG_prop).nl
    simp only [Formula.noLooseBVar_all, Formula.noLooseBVar_imp, Bool.and_eq_true] at hn
    exact hn.1
  have hGwt : G.WellTyped = true := by
    have hw := (Derives.valid_of_derives hG_prop).wt
    simp only [Formula.wellTyped_all, Formula.wellTyped_imp, Bool.and_eq_true] at hw
    exact hw.2.1
  have hGFna : (G.substBot .falsehood).isNAForm = true := isNAForm_substBot_ff hGma
  have hGFha : System.HA.HasFormula (G.substBot .falsehood) = true := by
    simpa using Formula.isNAForm_imp_isHAForm hGFna
  have hGFbv : (G.substBot .falsehood).bvarHasType 0 τ = true :=
    bvarHasType_substBot0 (ValidSys.ff (sys := .MA)).nl hGbv
  have hGFnl := noLooseBVar_substBot0 (ValidSys.ff (sys := .MA)).nl hGnl
  have hGFwt := wellTyped_substBot0 (ValidSys.ff (sys := .MA)).nl
    (ValidSys.ff (sys := .MA)).wt hGwt
  let S : Formula := .ex τ (G.substBot .falsehood)
  have hSha : System.HA.HasFormula S = true := by simpa [S] using hGFha
  have hSnl : S.noLooseBVar 0 = true := by simpa [S] using hGFnl
  have hSwt : S.WellTyped = true := by simpa [S, hGFbv] using hGFwt
  have hGoalMA : (Formula.imp (D.substBot .falsehood)
      (.imp (.all τ (.imp (G.substBot .falsehood) .bot)) .bot)).isMAForm = true := by
    simpa [Formula.isMAForm_imp, Formula.isMAForm_all] using
      ⟨Formula.isMAForm_substBot Formula.isMAForm_falsehood hDma,
        Formula.isMAForm_substBot Formula.isMAForm_falsehood hGma⟩
  have hSubst := substBot (sys := .HA) (S := S) hSha hSnl hSwt hGoalMA hMA_goal
  have hDF_fix : (D.substBot .falsehood).substBot S = D.substBot .falsehood :=
    substBot_of_isNAForm S (isNAForm_substBot_ff hDma)
  have hGF_fix : (G.substBot .falsehood).substBot S = G.substBot .falsehood :=
    substBot_of_isNAForm S hGFna
  simp only [Formula.substBot_imp, Formula.substBot_all, Formula.substBot_bot, hDF_fix, hGF_fix]
    at hSubst
  have hDFnl : (D.substBot .falsehood).noLooseBVar 0 = true :=
    (valid_imp_iff.mp (Derives.valid_of_derives hMA_goal)).1.nl
  have hDFwt : (D.substBot .falsehood).WellTyped = true :=
    (valid_imp_iff.mp (Derives.valid_of_derives hMA_goal)).1.wt
  have hDFha : System.HA.HasFormula (D.substBot .falsehood) = true := by
    simpa using Formula.isNAForm_imp_isHAForm (isNAForm_substBot_ff hDma)
  have hAllEx : Derives .HA (Γ.map (·.substBot S)) (.all τ (.imp (G.substBot .falsehood) S)) := by
    let Δ := Γ.map (·.substBot S)
    have hGFimpS_ha : System.HA.HasFormula (.imp (G.substBot .falsehood) S) = true :=
      hasFormula_imp_iff.mpr ⟨hGFha, hSha⟩
    have hGFimpS_bv : (Formula.imp (G.substBot .falsehood) S).bvarHasType 0 τ = true := by
      simp [hGFbv, formula_bvarHasType_of_noLooseBVar (Nat.le_refl _) hSnl]
    have hGFimpS_nl : (Formula.imp (G.substBot .falsehood) S).noLooseBVar 1 = true := by
      simp [hGFnl, Formula.noLooseBVar_mono (Nat.zero_le 1) S hSnl]
    have hGFimpS_wt : (Formula.imp (G.substBot .falsehood) S).WellTyped = true := by
      simp [hGFwt, hSwt]
    let x := freshVar ((.imp (G.substBot .falsehood) S) :: Δ)
    refine .allIntro hGFimpS_ha hGFimpS_bv hGFimpS_nl hGFimpS_wt
      (freshVar_spec List.mem_cons_self τ)
      (fun _ hC ↦ freshVar_spec (List.mem_cons_of_mem _ hC) τ) ?_
    rw [Formula.openFormula_imp, Formula.openFormula_of_noLooseBVar hSnl]
    have vGFx : ValidSys .HA ((G.substBot .falsehood).openFormula 0 (.fvar x τ)) :=
      ⟨System.hasFormula_openFormula (sys := .HA) (u := .fvar x τ) (by simp) hGFbv hGFha,
        noLooseBVar_openFormula (by simp) hGFnl, wellTyped_openFormula (by simp) hGFwt⟩
    exact vGFx.impIntro (.existsIntro (Or.inl rfl) (t := .fvar x τ) (by simp) (by simp)
      hGFha hGFbv hGFnl hGFwt vGFx.assume)
  have vDFha : ValidSys .HA (D.substBot .falsehood) := ⟨hDFha, hDFnl, hDFwt⟩
  exact vDFha.impIntro (.impElim (.impElim
    (Derives.dWeak hSubst (fun B hB ↦ List.mem_cons_of_mem _ (by simpa [S] using hB)))
    vDFha.assume) (Derives.dWeak hAllEx (fun B hB ↦ List.mem_cons_of_mem _
      (by simpa [S] using hB))))

/-- **Theorem 4.1 (`Thm:ATrans`)**: For any formulas $D, G \in \mathsf{Form}_{\mathsf{MA}^\omega}$
with $\mathsf{MA}^\omega \vdash D^{\mathbf{F}} \to D$, $\mathsf{MA}^\omega \vdash \forall_x
(G \to (G^{\mathbf{F}} \to \bot) \to \bot)$, and $\mathsf{MA}^\omega \vdash D \to
\forall_x (G \to \bot) \to \bot$, we have $\mathsf{HA}^\omega \vdash D^{\mathbf{F}} \to
\exists_x G^{\mathbf{F}}$. -/
theorem refined_a_translation {τ : Ty} {D G : Formula}
    (hDma : D.isMAForm = true)
    (hDF_imp_D : Provable .MA (.imp (D.substBot .falsehood) D))
    (hG_prop : Provable .MA (.all τ (.imp G (.imp (.imp (G.substBot .falsehood) .bot) .bot))))
    (hMain : Provable .MA (.imp D (.imp (.all τ (.imp G .bot)) .bot))) :
    Provable .HA (.imp (D.substBot .falsehood) (.ex τ (G.substBot .falsehood))) :=
  (provable_iff _ _).mpr (by
    simpa using derives_refined_a_translation ((provable_iff _ _).mp hDF_imp_D)
      ((provable_iff _ _).mp hG_prop) ((provable_iff _ _).mp hMain) hDma)

/-- **Corollary 4.2 (`cor:ATrans`, Refined $A$-Translation)**: If $D \in \mathcal{D}$ is closed and
well-typed, $G \in \mathcal{G}$ is well-typed with at most bound variable `0 : τ`, and
$\mathsf{MA}^\omega \vdash D \to \forall_x (G \to \bot) \to \bot$, then
$\mathsf{HA}^\omega \vdash D^{\mathbf{F}} \to \exists_x G^{\mathbf{F}}$. -/
theorem corollary_refined_a_translation {τ : Ty} {D G : Formula}
    (hD : D.isDefinite = true) (hDnl : D.noLooseBVar 0 = true) (hDwt : D.WellTyped = true)
    (hG : G.isGoal = true) (hGbv : G.bvarHasType 0 τ = true)
    (hGnl : G.noLooseBVar 1 = true) (hGwt : G.WellTyped = true)
    (hMain : Provable .MA (.imp D (.imp (.all τ (.imp G .bot)) .bot))) :
    Provable .HA (.imp (D.substBot .falsehood) (.ex τ (G.substBot .falsehood))) := by
  have hDma := Formula.isDefinite_imp_isMAForm hD
  have hGma := Formula.isGoal_imp_isMAForm hG
  have hDF_imp_D : Provable .MA (.imp (D.substBot .falsehood) D) :=
    provable_definite_prop hD hDnl hDwt
  let x := freshVar [G]
  have hxG : G.hasFVar x τ = false := freshVar_spec List.mem_cons_self τ
  have hGx_goal : (G.openFormula 0 (.fvar x τ)).isGoal = true := by
    rw [← Formula.inDGRI_goal, Formula.inDGRI_openFormula_fvar .goal hGbv, Formula.inDGRI_goal]
    exact hG
  have hGx_prop : Derives .MA []
      ((Formula.imp G (.imp (.imp (G.substBot .falsehood) .bot) .bot)).openFormula 0
        (.fvar x τ)) := by
    simp only [Formula.openFormula_imp, Formula.openFormula_bot]
    rw [← Formula.openFormula_substBot (by simp [Formula.falsehood_def] :
      Formula.falsehood.isClosedAt 0 = true)]
    exact derives_goal_prop hGx_goal (noLooseBVar_openFormula (by simp) hGnl)
      (wellTyped_openFormula (by simp) hGwt)
  have hGprop : Provable .MA (.all τ (.imp G (.imp (.imp (G.substBot .falsehood) .bot) .bot))) :=
    (provable_iff _ _).mpr <| by
      have hxGF : (G.substBot .falsehood).hasFVar x τ = false :=
        Formula.substBot_of_isMAForm_hasFVar hxG (by simp [Formula.falsehood_def])
      refine .allIntro (hasFormula_imp_iff.mpr ⟨by simpa using hGma,
        hasFormula_imp_iff.mpr ⟨hasFormula_imp_iff.mpr
          ⟨System.hasFormula_substBot (sys := .MA) ValidSys.ff.has hGma, by simp⟩, by simp⟩⟩)
        (by simp [hGbv, bvarHasType_substBot0 (ValidSys.ff (sys := .MA)).nl hGbv])
        (by simp [hGnl, noLooseBVar_substBot0 (ValidSys.ff (sys := .MA)).nl hGnl])
        (by simp [hGwt, wellTyped_substBot0 (ValidSys.ff (sys := .MA)).nl
          (ValidSys.ff (sys := .MA)).wt hGwt])
        (by simp [hxG, hxGF]) (fun _ hC ↦ by cases hC) hGx_prop
  exact refined_a_translation hDma hDF_imp_D hGprop hMain

/-! ### Generalized Multi-Formula Form (Remark 4.3) -/

private lemma isDefinite_multiAnd {Ds : List Formula}
    (hDs : ∀ D ∈ Ds, D.isDefinite = true) : (Formula.multiAnd Ds).isDefinite = true := by
  induction Ds with
  | nil => simp
  | cons D Ds ih =>
    cases Ds with
    | nil => simpa using hDs D List.mem_cons_self
    | cons D' Ds' =>
      simp only [Formula.multiAnd_cons_cons, Formula.isDefinite_and, Bool.and_eq_true]
      exact ⟨hDs D List.mem_cons_self, ih fun E hE ↦ hDs E (List.mem_cons_of_mem _ hE)⟩

private lemma isGoal_multiAnd {Gs : List Formula}
    (hGs : ∀ G ∈ Gs, G.isGoal = true) : (Formula.multiAnd Gs).isGoal = true := by
  induction Gs with
  | nil => simp
  | cons G Gs ih =>
    cases Gs with
    | nil => simpa using hGs G List.mem_cons_self
    | cons G' Gs' =>
      simp only [Formula.multiAnd_cons_cons, Formula.isGoal_and, Bool.and_eq_true]
      exact ⟨hGs G List.mem_cons_self, ih fun E hE ↦ hGs E (List.mem_cons_of_mem _ hE)⟩

private lemma noLooseBVar_multiAnd {k : ℕ} {As : List Formula}
    (hAs : ∀ A ∈ As, A.noLooseBVar k = true) : (Formula.multiAnd As).noLooseBVar k = true := by
  induction As with
  | nil => simp [Formula.top_def]
  | cons A As ih =>
    cases As with
    | nil => simpa using hAs A List.mem_cons_self
    | cons A' As' =>
      simp only [Formula.multiAnd_cons_cons, Formula.noLooseBVar_and, Bool.and_eq_true]
      exact ⟨hAs A List.mem_cons_self, ih fun E hE ↦ hAs E (List.mem_cons_of_mem _ hE)⟩

private lemma wellTyped_multiAnd {As : List Formula}
    (hAs : ∀ A ∈ As, A.WellTyped = true) : (Formula.multiAnd As).WellTyped = true := by
  induction As with
  | nil => simp [Formula.top_def]
  | cons A As ih =>
    cases As with
    | nil => simpa using hAs A List.mem_cons_self
    | cons A' As' =>
      simp only [Formula.multiAnd_cons_cons, Formula.wellTyped_and, Bool.and_eq_true]
      exact ⟨hAs A List.mem_cons_self, ih fun E hE ↦ hAs E (List.mem_cons_of_mem _ hE)⟩

private lemma bvarHasType_multiAnd {k : ℕ} {τ : Ty} {As : List Formula}
    (hAs : ∀ A ∈ As, A.bvarHasType k τ = true) :
    (Formula.multiAnd As).bvarHasType k τ = true := by
  induction As with
  | nil => simp [Formula.top_def]
  | cons A As ih =>
    cases As with
    | nil => simpa using hAs A List.mem_cons_self
    | cons A' As' =>
      simp only [Formula.multiAnd_cons_cons, Formula.bvarHasType_and, Bool.and_eq_true]
      exact ⟨hAs A List.mem_cons_self, ih fun E hE ↦ hAs E (List.mem_cons_of_mem _ hE)⟩

private lemma substBot_multiAnd (S : Formula) : ∀ As : List Formula,
    (Formula.multiAnd As).substBot S = Formula.multiAnd (As.map (·.substBot S))
  | [] => by simp [Formula.top_def]
  | [_] => by simp
  | A :: B :: As => by
    simp only [Formula.multiAnd_cons_cons, Formula.substBot_and, List.map_cons]
    exact congrArg (Formula.and (A.substBot S)) (substBot_multiAnd S (B :: As))

private lemma derives_multiImp_elim {sys : System} {Γ : List Formula} (Ds : List Formula)
    (C : Formula) (h : Derives sys Γ (Formula.multiImp Ds C))
    (hDs : ∀ D ∈ Ds, Derives sys Γ D) : Derives sys Γ C := by
  induction Ds generalizing C with
  | nil => simpa using h
  | cons D Ds ih =>
    exact ih C (.impElim (by simpa using h) (hDs D List.mem_cons_self))
      fun E hE ↦ hDs E (List.mem_cons_of_mem _ hE)

private lemma derives_multiImp_intro {sys : System} {Γ : List Formula} (Ds : List Formula)
    {C : Formula} (hDs : ∀ D ∈ Ds, ValidSys sys D) (h : Derives sys (Ds.reverse ++ Γ) C) :
    Derives sys Γ (Formula.multiImp Ds C) := by
  induction Ds generalizing Γ with
  | nil => simpa using h
  | cons D Ds ih =>
    simp only [Formula.multiImp_cons]
    refine (hDs D List.mem_cons_self).impIntro
      (ih (fun E hE ↦ hDs E (List.mem_cons_of_mem _ hE)) ?_)
    simpa [List.reverse_cons, List.append_assoc] using h

private lemma derives_multiAnd_elim {sys : System} {Γ : List Formula} (As : List Formula)
    (h : Derives sys Γ (Formula.multiAnd As)) : ∀ A ∈ As, Derives sys Γ A := by
  induction As with
  | nil => intro _ hmem; cases hmem
  | cons A As ih =>
    cases As with
    | nil =>
      intro B hmem; simp only [List.mem_singleton] at hmem; subst hmem; simpa using h
    | cons A' As' =>
      intro B hmem; rcases List.mem_cons.mp hmem with rfl | hmem'
      · exact .andElim0 (by simpa using h)
      · exact ih (.andElim1 (by simpa using h)) B hmem'

private lemma derives_multiAnd_intro {sys : System} {Γ : List Formula} (As : List Formula)
    (hAs : ∀ A ∈ As, Derives sys Γ A) : Derives sys Γ (Formula.multiAnd As) := by
  induction As with
  | nil => rw [Formula.multiAnd_nil]; exact .truth
  | cons A As ih =>
    cases As with
    | nil => rw [Formula.multiAnd_singleton]; exact hAs A List.mem_cons_self
    | cons A' As' =>
      rw [Formula.multiAnd_cons_cons]
      exact .andIntro (hAs A List.mem_cons_self) (ih fun E hE ↦ hAs E (List.mem_cons_of_mem _ hE))

private lemma openFormula_multiAnd (k : ℕ) (u : Term) : ∀ As : List Formula,
    (Formula.multiAnd As).openFormula k u = Formula.multiAnd (As.map (·.openFormula k u))
  | [] => by simp [Formula.top_def]
  | [_] => by simp
  | A :: B :: As => by
    simp only [Formula.multiAnd_cons_cons, Formula.openFormula_and, List.map_cons]
    exact congrArg (Formula.and (A.openFormula k u)) (openFormula_multiAnd k u (B :: As))

private lemma openFormula_multiImp (k : ℕ) (u : Term) (Gs : List Formula) (C : Formula) :
    (Formula.multiImp Gs C).openFormula k u =
      Formula.multiImp (Gs.map (·.openFormula k u)) (C.openFormula k u) := by
  induction Gs with
  | nil => simp
  | cons G Gs ih => simp [ih]

private lemma valid_multiImp_bot_MA {τ : Ty} {Gs : List Formula}
    (hGs : ∀ G ∈ Gs, G.isGoal = true) (hGbv : ∀ G ∈ Gs, G.bvarHasType 0 τ = true)
    (hGnl : ∀ G ∈ Gs, G.noLooseBVar 1 = true) (hGwt : ∀ G ∈ Gs, G.WellTyped = true) :
    System.MA.HasFormula (Formula.multiImp Gs .bot) = true ∧
      (Formula.multiImp Gs .bot).bvarHasType 0 τ = true ∧
      (Formula.multiImp Gs .bot).noLooseBVar 1 = true ∧
      (Formula.multiImp Gs .bot).WellTyped = true := by
  induction Gs with
  | nil => simp
  | cons g gs ih =>
    have ih' := ih (fun e he ↦ hGs e (List.mem_cons_of_mem _ he))
      (fun e he ↦ hGbv e (List.mem_cons_of_mem _ he))
      (fun e he ↦ hGnl e (List.mem_cons_of_mem _ he))
      (fun e he ↦ hGwt e (List.mem_cons_of_mem _ he))
    simp only [Formula.multiImp_cons, Formula.bvarHasType_imp, Formula.noLooseBVar_imp,
      Formula.wellTyped_imp, Bool.and_eq_true]
    exact ⟨hasFormula_imp_iff.mpr
        ⟨by simpa using Formula.isGoal_imp_isMAForm (hGs g List.mem_cons_self), ih'.1⟩,
      ⟨hGbv g List.mem_cons_self, ih'.2.1⟩, ⟨hGnl g List.mem_cons_self, ih'.2.2.1⟩,
      ⟨hGwt g List.mem_cons_self, ih'.2.2.2⟩⟩

/-- **Remark 4.3**: Generalized multi-formula refined $A$-translation using `Formula.multiImp`
and `Formula.multiAnd`: from $\mathsf{MA}^\omega \vdash D_0 \to \dots \to D_{n-1} \to
\forall_x (G_0 \to \dots \to G_{m-1} \to \bot) \to \bot$ with $D_i \in \mathcal{D}$ and
$G_j \in \mathcal{G}$, deduce $\mathsf{HA}^\omega \vdash D_0^{\mathbf{F}} \to \dots \to
D_{n-1}^{\mathbf{F}} \to \exists_x (G_0^{\mathbf{F}} \wedge \dots \wedge G_{m-1}^{\mathbf{F}})$.
-/
theorem remark_refined_a_translation_multi {τ : Ty} {Ds Gs : List Formula}
    (hDs : ∀ D ∈ Ds, D.isDefinite = true) (hDnl : ∀ D ∈ Ds, D.noLooseBVar 0 = true)
    (hDwt : ∀ D ∈ Ds, D.WellTyped = true)
    (hGs : ∀ G ∈ Gs, G.isGoal = true) (hGbv : ∀ G ∈ Gs, G.bvarHasType 0 τ = true)
    (hGnl : ∀ G ∈ Gs, G.noLooseBVar 1 = true) (hGwt : ∀ G ∈ Gs, G.WellTyped = true)
    (hMain : Provable .MA (Formula.multiImp Ds (.imp (.all τ (Formula.multiImp Gs .bot)) .bot))) :
    Provable .HA (Formula.multiImp (Ds.map (·.substBot .falsehood))
      (.ex τ (Formula.multiAnd (Gs.map (·.substBot .falsehood))))) := by
  let D : Formula := Formula.multiAnd Ds
  let G : Formula := Formula.multiAnd Gs
  have hD : D.isDefinite = true := isDefinite_multiAnd hDs
  have hDnl' : D.noLooseBVar 0 = true := noLooseBVar_multiAnd hDnl
  have hDwt' : D.WellTyped = true := wellTyped_multiAnd hDwt
  have hG : G.isGoal = true := isGoal_multiAnd hGs
  have hGbv' : G.bvarHasType 0 τ = true := bvarHasType_multiAnd hGbv
  have hGnl' : G.noLooseBVar 1 = true := noLooseBVar_multiAnd hGnl
  have hGwt' : G.WellTyped = true := wellTyped_multiAnd hGwt
  have vD : ValidSys .MA D := ⟨by simpa using Formula.isDefinite_imp_isMAForm hD, hDnl', hDwt'⟩
  have hGma : G.isMAForm = true := Formula.isGoal_imp_isMAForm hG
  have hGimpBot_ma : System.MA.HasFormula (.imp G .bot) = true :=
    hasFormula_imp_iff.mpr ⟨by simpa using hGma, by simp⟩
  have vAllGbot : ValidSys .MA (.all τ (.imp G .bot)) :=
    ValidSys.all hGimpBot_ma (by simp [hGbv']) (by simp [hGnl']) (by simp [hGwt'])
  have hMain1 : Provable .MA (.imp D (.imp (.all τ (.imp G .bot)) .bot)) := by
    rw [provable_iff] at hMain ⊢
    refine vD.impIntro (vAllGbot.impIntro ?_)
    refine .impElim (derives_multiImp_elim Ds (.imp (.all τ (Formula.multiImp Gs .bot)) .bot)
      (Derives.dWeak hMain) fun E hE ↦ derives_multiAnd_elim Ds vD.assume E hE) ?_
    obtain ⟨hGsMa, hGsBv, hGsNl, hGsWt⟩ := valid_multiImp_bot_MA hGs hGbv hGnl hGwt
    refine (ValidSys.all hGsMa hGsBv hGsNl hGsWt).allI
      (freshVar_spec List.mem_cons_self τ)
      (fun _ hC ↦ freshVar_spec (List.mem_cons_of_mem _ hC) τ) ?_
    let x := freshVar ((Formula.multiImp Gs .bot) :: [.all τ (.imp G .bot), D])
    rw [openFormula_multiImp, Formula.openFormula_bot]
    refine derives_multiImp_intro (Gs.map (·.openFormula 0 (.fvar x τ))) (fun E hE ↦ ?_) ?_
    · rcases List.mem_map.mp hE with ⟨g, hg, rfl⟩
      exact validMA_open0 (u := .fvar x τ) (by simp) (by simp)
        (Formula.isGoal_imp_isMAForm (hGs g hg)) (hGbv g hg) (hGnl g hg) (hGwt g hg)
    · have hAllx := dAllE (t := .fvar x τ) (vAllGbot.assume (Γ :=
        (Gs.map (·.openFormula 0 (.fvar x τ))).reverse ++ [.all τ (.imp G .bot), D])
        (hmem := by simp))
      rw [Formula.openFormula_imp, Formula.openFormula_bot] at hAllx
      refine .impElim hAllx ?_
      rw [show G.openFormula 0 (.fvar x τ) = Formula.multiAnd (Gs.map (·.openFormula 0 (.fvar x τ)))
        from openFormula_multiAnd 0 (.fvar x τ) Gs]
      exact derives_multiAnd_intro _ fun E hE ↦ by
        rcases List.mem_map.mp hE with ⟨g, hg, rfl⟩
        have vgx := validMA_open0 (u := .fvar x τ) (by simp) (by simp)
          (Formula.isGoal_imp_isMAForm (hGs g hg)) (hGbv g hg) (hGnl g hg) (hGwt g hg)
        exact vgx.assume (hmem := List.mem_append_left _
          (List.mem_reverse.mpr (List.mem_map_of_mem hg)))
  have hCor := corollary_refined_a_translation hD hDnl' hDwt' hG hGbv' hGnl' hGwt' hMain1
  rw [provable_iff] at hCor ⊢
  rw [substBot_multiAnd .falsehood Gs, substBot_multiAnd .falsehood Ds] at hCor
  refine derives_multiImp_intro (Ds.map (·.substBot .falsehood)) (fun E hE ↦ ?_) ?_
  · rcases List.mem_map.mp hE with ⟨d, hd, rfl⟩
    have hdna := isNAForm_substBot_ff (Formula.isDefinite_imp_isMAForm (hDs d hd))
    exact ⟨by simpa using Formula.isNAForm_imp_isHAForm hdna,
      noLooseBVar_substBot0 (ValidSys.ff (sys := .HA)).nl (hDnl d hd),
      wellTyped_substBot0 (ValidSys.ff (sys := .HA)).nl (ValidSys.ff (sys := .HA)).wt (hDwt d hd)⟩
  · refine .impElim (Derives.dWeak hCor) (derives_multiAnd_intro _ fun E hE ↦ ?_)
    rcases List.mem_map.mp hE with ⟨d, hd, rfl⟩
    have hdna := isNAForm_substBot_ff (Formula.isDefinite_imp_isMAForm (hDs d hd))
    have vdf : ValidSys .HA (d.substBot .falsehood) :=
      ⟨by simpa using Formula.isNAForm_imp_isHAForm hdna,
        noLooseBVar_substBot0 (ValidSys.ff (sys := .HA)).nl (hDnl d hd),
        wellTyped_substBot0 (ValidSys.ff (sys := .HA)).nl (ValidSys.ff (sys := .HA)).wt (hDwt d hd)⟩
    exact vdf.assume (hmem := List.mem_append_left _
      (List.mem_reverse.mpr (List.mem_map_of_mem hd)))

/-! ### Section 5.1.2 `Option ProofTerm` Combined Decision-and-Proof Extractors -/

/-- Target $\mathsf{MA}^\omega$-formula of Lemma 3.5 (`lem:set_props`) indexed by `DGRIKind`. -/
def dgriTarget : DGRIKind → Formula → Formula
  | .definite, D => .imp (D.substBot .falsehood) D
  | .goal, G => .imp G (.imp (.imp (G.substBot .falsehood) .bot) .bot)
  | .relevant, R => .imp (.imp (.neg (R.substBot .falsehood)) .bot) R
  | .irrelevant, I => .imp I (I.substBot .falsehood)

private def depthOf : Formula → ℕ
  | .bot | .atom _ => 0 | .all _ A | .ex _ A => depthOf A + 1
  | .imp A B | .and A B | .or A B => max (depthOf A) (depthOf B) + 1
private lemma depthOf_open (k : ℕ) (u : Term) (A : Formula) :
    depthOf (A.openFormula k u) = depthOf A := by induction A generalizing k <;> simp_all [depthOf]
private lemma term_hasFVar_openTerm_closed {k x : ℕ} {τ : Ty} {u t : Term}
    (hu : u.hasFVar x τ = false) (ht : t.hasFVar x τ = false) :
    (t.openTerm k u).hasFVar x τ = false := by
  induction t generalizing k <;> simp_all [Term.openTerm_bvar]
  split <;> simp [hu]
private lemma formula_hasFVar_openFormula_closed {k x : ℕ} {τ : Ty} {u : Term} {A : Formula}
    (hu : u.hasFVar x τ = false) (hA : A.hasFVar x τ = false) :
    (A.openFormula k u).hasFVar x τ = false := by
  induction A generalizing k <;> simp_all [term_hasFVar_openTerm_closed]
private lemma validMA_pair {A : Formula} (hMA : A.isMAForm = true)
    (hnl : A.noLooseBVar 0 = true) (hwt : A.WellTyped = true) :
    ValidSys .MA A ∧ ValidSys .MA (A.substBot .falsehood) :=
  ⟨⟨by simpa using hMA, hnl, hwt⟩,
    ⟨System.hasFormula_substBot (sys := .MA) ValidSys.ff.has hMA,
      noLooseBVar_substBot0 (ValidSys.ff (sys := .MA)).nl hnl,
      wellTyped_substBot0 (ValidSys.ff (sys := .MA)).nl (ValidSys.ff (sys := .MA)).wt hwt⟩⟩
private lemma validMA_bot : ValidSys .MA .bot := ⟨by simp, by simp, by simp⟩
private lemma validMA_top : ValidSys .MA .top :=
  ⟨by simp [Formula.top_def], by simp [Formula.top_def], by simp [Formula.top_def]⟩
private lemma isNAForm_openFormula_iff {k : ℕ} {u : Term} {τ : Ty} (hu : u.typeOf = some τ)
    {A : Formula} (hbv : A.bvarHasType k τ = true) :
    (A.openFormula k u).isNAForm = A.isNAForm := by
  induction A generalizing k <;> simp_all [Term.typeOf_openTerm]
private lemma isMAForm_openFormula_iff {k : ℕ} {u : Term} {τ : Ty} (hu : u.typeOf = some τ)
    {A : Formula} (hbv : A.bvarHasType k τ = true) :
    (A.openFormula k u).isMAForm = A.isMAForm := by
  induction A generalizing k <;> simp_all [Term.typeOf_openTerm]
private lemma negIntro {Γ : List (ℕ × Formula)} {u : ℕ} {A : Formula} {M : ProofTerm}
    (vA : ValidSys .MA A) (h : M.Derives .MA ((u, A) :: Γ) .falsehood) :
    (ProofTerm.impIntro u A M).Derives .MA Γ (.neg A) := by
  rw [Formula.neg_def]; exact .impIntro vA h
private lemma negElim {Γ : List (ℕ × Formula)} {M N : ProofTerm} {A : Formula}
    (hM : M.Derives .MA Γ (.neg A)) (hN : N.Derives .MA Γ A) :
    (ProofTerm.impElim M N).Derives .MA Γ .falsehood := by
  rw [Formula.neg_def] at hM; exact .impElim hM hN

private lemma pt0 {Γ : List (ℕ × Formula)} {u : ℕ} {A : Formula} (vA : ValidSys .MA A) :
    ProofTerm.Derives .MA ((u, A) :: Γ) (.avar u A) A := .avar vA List.mem_cons_self
private lemma pt1 {Γ : List (ℕ × Formula)} {p0 : ℕ × Formula} {u : ℕ} {A : Formula}
    (vA : ValidSys .MA A) : ProofTerm.Derives .MA (p0 :: (u, A) :: Γ) (.avar u A) A :=
  .avar vA (List.mem_cons_of_mem _ List.mem_cons_self)
private lemma pt2 {Γ : List (ℕ × Formula)} {p0 p1 : ℕ × Formula} {u : ℕ} {A : Formula}
    (vA : ValidSys .MA A) : ProofTerm.Derives .MA (p0 :: p1 :: (u, A) :: Γ) (.avar u A) A :=
  .avar vA (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
private lemma pt3 {Γ : List (ℕ × Formula)} {p0 p1 p2 : ℕ × Formula} {u : ℕ} {A : Formula}
    (vA : ValidSys .MA A) : ProofTerm.Derives .MA (p0 :: p1 :: p2 :: (u, A) :: Γ) (.avar u A) A :=
  .avar vA (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    List.mem_cons_self)))
private lemma pt4 {Γ : List (ℕ × Formula)} {p0 p1 p2 p3 : ℕ × Formula} {u : ℕ} {A : Formula}
    (vA : ValidSys .MA A) :
    ProofTerm.Derives .MA (p0 :: p1 :: p2 :: p3 :: (u, A) :: Γ) (.avar u A) A :=
  .avar vA (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ List.mem_cons_self))))

private def qpropAndCombine (B C S : Formula) (h1 h2 : ProofTerm) : ProofTerm :=
  .impIntro 0 (.imp (.and B C) S) (.impIntro 1 (.imp (.neg (.and B C)) S)
    (.impElim (.impElim h2 (.impElim (.impElim h1
      (.impIntro 3 B (.impIntro 4 C (.impElim (.avar 0 (.imp (.and B C) S))
        (.pair (.avar 3 B) (.avar 4 C))))))
      (.impIntro 3 (.neg B) (.impIntro 4 C (.impElim (.avar 1 (.imp (.neg (.and B C)) S))
        (.impIntro 5 (.and B C) (.impElim (.avar 3 (.neg B))
          (.proj0 (.avar 5 (.and B C))))))))))
    (.impIntro 2 (.neg C) (.impElim (.avar 1 (.imp (.neg (.and B C)) S))
      (.impIntro 3 (.and B C) (.impElim (.avar 2 (.neg C)) (.proj1 (.avar 3 (.and B C)))))))))

private lemma qpropAndCombine_proves {B C S : Formula} {h1 h2 : ProofTerm}
    (vB : ValidSys .MA B) (vC : ValidSys .MA C) (vS : ValidSys .MA S)
    (hh1 : h1.Proves .MA (.imp (.imp B (.imp C S)) (.imp (.imp (.neg B) (.imp C S)) (.imp C S))))
    (hh2 : h2.Proves .MA (.imp (.imp C S) (.imp (.imp (.neg C) S) S))) :
    (qpropAndCombine B C S h1 h2).Proves .MA
      (.imp (.imp (.and B C) S) (.imp (.imp (.neg (.and B C)) S) S)) := by
  rw [qpropAndCombine, ProofTerm.proves_iff]
  have vBC := vB.and vC
  refine .impIntro (vBC.imp vS) (.impIntro (vBC.neg.imp vS) (.impElim (.impElim hh2.weakening
    (.impElim (.impElim hh1.weakening
      (.impIntro vB (.impIntro vC (.impElim (pt3 (vBC.imp vS)) (.pair (pt1 vB) (pt0 vC))))))
      (.impIntro vB.neg (.impIntro vC (.impElim (pt2 (vBC.neg.imp vS))
        (negIntro vBC (negElim (pt2 vB.neg) (.proj0 (pt0 vBC)))))))))
    (.impIntro vC.neg (.impElim (pt1 (vBC.neg.imp vS))
      (negIntro vBC (negElim (pt1 vC.neg) (.proj1 (pt0 vBC))))))))

private def qpropProofTerm : Formula → Formula → ProofTerm
  | .atom t, S =>
    let ab : Formula := .atom (.bvar 0 .bool)
    let P : Formula := .imp (.imp ab S) (.imp (.imp (.neg ab) S) S)
    let mTt : ProofTerm :=
      .impIntro 0 (.imp .top S) (.impIntro 1 (.imp (.neg .top) S)
        (.impElim (.avar 0 (.imp .top S)) .truth))
    let mFf : ProofTerm :=
      .impIntro 0 (.imp .falsehood S) (.impIntro 1 (.imp (.neg .falsehood) S)
        (.impElim (.avar 1 (.imp (.neg .falsehood) S))
          (.impIntro 2 .falsehood (.avar 2 .falsehood))))
    .impElim (.impElim ((ProofTerm.boolCases P).allElim t) mTt) mFf
  | .imp B C, S =>
    let h1 := qpropProofTerm C S
    let h2 := qpropProofTerm B (.imp (.neg C) S)
    let mEfq := efqProofTermMA C
    .impIntro 0 (.imp (.imp B C) S) (.impIntro 1 (.imp (.neg (.imp B C)) S)
      (.impElim (.impElim h1
        (.impIntro 2 C (.impElim (.avar 0 (.imp (.imp B C) S)) (.impIntro 3 B (.avar 2 C)))))
        (.impIntro 2 (.neg C) (.impElim (ProofTerm.impElim (.impElim h2
          (.impIntro 3 B (.impIntro 4 (.neg C) (.impElim (.avar 1 (.imp (.neg (.imp B C)) S))
            (.impIntro 5 (.imp B C) (.impElim (.avar 4 (.neg C))
              (.impElim (.avar 5 (.imp B C)) (.avar 3 B))))))))
          (.impIntro 3 (.neg B) (.impIntro 4 (.neg C) (.impElim (.avar 0 (.imp (.imp B C) S))
            (.impIntro 5 B (.impElim mEfq (.impElim (.avar 3 (.neg B)) (.avar 5 B))))))))
          (.avar 2 (.neg C))))))
  | .and B C, S =>
    qpropAndCombine B C S (qpropProofTerm B (.imp C S)) (qpropProofTerm C S)
  | .all _ B, S =>
    let Btt := B.openFormula 0 .tt
    let Bff := B.openFormula 0 .ff
    let x := B.maxFVar
    let hAnd := qpropAndCombine Btt Bff S (qpropProofTerm Btt (.imp Bff S)) (qpropProofTerm Bff S)
    let hMp : ProofTerm :=
      .impIntro 2 (.all .bool B) (.pair
        ((ProofTerm.avar 2 (.all .bool B)).allElim .tt)
        ((ProofTerm.avar 2 (.all .bool B)).allElim .ff))
    let hMpr : ProofTerm :=
      .impIntro 2 (.and Btt Bff) (.allIntro .bool x (.impElim (.impElim
        ((ProofTerm.boolCases B).allElim (.fvar x .bool))
        (.proj0 (ProofTerm.avar 2 (.and Btt Bff)))) (.proj1 (ProofTerm.avar 2 (.and Btt Bff)))))
    .impIntro 0 (.imp (.all .bool B) S) (.impIntro 1 (.imp (.neg (.all .bool B)) S)
      (.impElim (.impElim hAnd
        (.impIntro 2 (.and Btt Bff) (.impElim (.avar 0 (.imp (.all .bool B) S))
          (.impElim hMpr (.avar 2 (.and Btt Bff))))))
        (.impIntro 2 (.neg (.and Btt Bff)) (.impElim (.avar 1 (.imp (.neg (.all .bool B)) S))
          (.impIntro 3 (.all .bool B) (.impElim (.avar 2 (.neg (.and Btt Bff)))
            (.impElim hMp (.avar 3 (.all .bool B)))))))))
  | _, _ => .truth
termination_by A _ => depthOf A
decreasing_by
  all_goals solve
    | (rw [depthOf_open]; simp [depthOf])
    | (simp [depthOf]; omega)

private lemma qpropProofTerm_proves (n : ℕ) :
    ∀ {A S : Formula}, depthOf A ≤ n → A.isQClass = true →
      A.noLooseBVar 0 = true → A.WellTyped = true → ValidSys .MA S →
      (qpropProofTerm A S).Proves .MA (.imp (.imp A S) (.imp (.imp (.neg A) S) S)) := by
  induction n with
  | zero =>
    intro A S hsz hA hAnl _ vS
    cases A with
    | bot => simp at hA
    | atom t =>
      have ht : t.typeOf = some .bool := by simpa using hA
      let ab : Formula := .atom (.bvar 0 .bool)
      let P : Formula := .imp (.imp ab S) (.imp (.imp (.neg ab) S) S)
      have hbf : System.MA.HasFormula ab = true := by simp [ab]
      have hP : System.MA.HasFormula P = true := by
        simp only [P, Formula.neg_def, hasFormula_imp_iff]
        exact ⟨⟨hbf, vS.has⟩, ⟨⟨⟨hbf, ValidSys.ff.has⟩, vS.has⟩, vS.has⟩⟩
      have hPbv : P.bvarHasType 0 .bool = true := by
        simp [P, ab, Formula.neg_def, Formula.falsehood_def,
          formula_bvarHasType_of_noLooseBVar (Nat.le_refl 0) vS.nl]
      have hPnl : P.noLooseBVar 1 = true := by
        simp [P, ab, Formula.neg_def, Formula.falsehood_def,
          Formula.noLooseBVar_mono (Nat.zero_le 1) S vS.nl]
      have hPwt : P.WellTyped = true := by simp [P, ab, vS.wt]
      have hbc : ((ProofTerm.boolCases P).allElim t).Derives .MA []
          ((Formula.imp (P.openFormula 0 .tt)
            (.imp (P.openFormula 0 .ff) P)).openFormula 0 t) :=
        ProofTerm.Derives.allE (.boolCases hP hPbv hPnl hPwt) ht (by simpa using hAnl)
      have v0 : ValidSys .MA .top := validMA_top
      have v1 : ValidSys .MA .falsehood := ValidSys.ff
      simp only [P, ab, Formula.openFormula_imp, Formula.openFormula_neg, Formula.openFormula_atom,
        Term.openTerm_tt, Term.openTerm_ff, Term.openTerm_bvar, ↓reduceIte,
        Formula.openFormula_of_noLooseBVar vS.nl] at hbc
      rw [← Formula.top_def, ← Formula.falsehood_def] at hbc
      rw [qpropProofTerm, ProofTerm.proves_iff]
      refine .impElim (.impElim hbc ?_) ?_
      · exact .impIntro (v0.imp vS) (.impIntro (v0.neg.imp vS)
          (.impElim (pt1 (v0.imp vS)) .truth))
      · exact .impIntro (v1.imp vS) (.impIntro (v1.neg.imp vS)
          (.impElim (pt0 (v1.neg.imp vS)) (negIntro v1 (pt0 v1))))
    | _ => simp [depthOf] at hsz
  | succ n ih =>
    intro A S hsz hA hAnl hAwt vS
    cases A with
    | atom _ => exact ih (Nat.zero_le _) hA hAnl hAwt vS
    | imp B C =>
      simp only [Formula.isQClass_imp, Formula.noLooseBVar_imp, Formula.wellTyped_imp,
        Bool.and_eq_true] at hA hAnl hAwt
      have vB : ValidSys .MA B :=
        ⟨by simpa using Formula.isQClass_imp_isNAForm hA.1 |> Formula.isNAForm_imp_isMAForm,
         hAnl.1, hAwt.1⟩
      have vC : ValidSys .MA C :=
        ⟨by simpa using Formula.isQClass_imp_isNAForm hA.2 |> Formula.isNAForm_imp_isMAForm,
         hAnl.2, hAwt.2⟩
      have h1 := ih (by simp [depthOf] at hsz; omega) hA.2 hAnl.2 hAwt.2 vS
      have h2 := ih (by simp [depthOf] at hsz; omega) hA.1 hAnl.1 hAwt.1 (vC.neg.imp vS)
      have mEfq := efqProofTermMA_proves (by simpa using vC.has) vC.nl vC.wt
      rw [qpropProofTerm, ProofTerm.proves_iff]
      refine .impIntro ((vB.imp vC).imp vS) (.impIntro ((vB.imp vC).neg.imp vS) (.impElim (.impElim
        h1.weakening (.impIntro vC (.impElim (pt2 ((vB.imp vC).imp vS))
          (.impIntro vB (pt1 vC)))))
        (.impIntro vC.neg (.impElim (.impElim (.impElim h2.weakening
          (.impIntro vB (.impIntro vC.neg (.impElim (pt3 ((vB.imp vC).neg.imp vS))
            (negIntro (vB.imp vC) (negElim (pt1 vC.neg)
              (.impElim (pt0 (vB.imp vC)) (pt2 vB))))))))
          (.impIntro vB.neg (.impIntro vC.neg (.impElim (pt4 ((vB.imp vC).imp vS))
            (.impIntro vB (.impElim mEfq.weakening
              (negElim (pt2 vB.neg) (pt0 vB))))))))
          (pt0 vC.neg)))))
    | and B C =>
      simp only [Formula.isQClass_and, Formula.noLooseBVar_and, Formula.wellTyped_and,
        Bool.and_eq_true] at hA hAnl hAwt
      have vB : ValidSys .MA B :=
        ⟨by simpa using Formula.isQClass_imp_isNAForm hA.1 |> Formula.isNAForm_imp_isMAForm,
         hAnl.1, hAwt.1⟩
      have vC : ValidSys .MA C :=
        ⟨by simpa using Formula.isQClass_imp_isNAForm hA.2 |> Formula.isNAForm_imp_isMAForm,
         hAnl.2, hAwt.2⟩
      rw [qpropProofTerm]
      exact qpropAndCombine_proves vB vC vS
        (ih (by simp [depthOf] at hsz; omega) hA.1 hAnl.1 hAwt.1 (vC.imp vS))
        (ih (by simp [depthOf] at hsz; omega) hA.2 hAnl.2 hAwt.2 vS)
    | all τ B =>
      simp only [Formula.isQClass_all, Formula.noLooseBVar_all, Formula.wellTyped_all,
        Bool.and_eq_true, decide_eq_true_eq] at hA hAnl hAwt
      rcases hA with ⟨⟨⟨rfl, hbv⟩, hqtt⟩, hqff⟩
      have hBna := Formula.isQClass_imp_isNAForm hqtt
      rw [isNAForm_openFormula_iff (u := .tt) (τ := .bool) (by simp) hbv] at hBna
      have hBma : B.isMAForm = true := Formula.isNAForm_imp_isMAForm hBna
      have hB : System.MA.HasFormula B = true := by simpa using hBma
      let Btt := B.openFormula 0 .tt
      let Bff := B.openFormula 0 .ff
      have vTt : ValidSys .MA Btt :=
        ⟨System.hasFormula_openFormula (by simp) hbv hB,
          noLooseBVar_openFormula (by simp) hAnl, wellTyped_openFormula (by simp) hAwt.2⟩
      have vFf : ValidSys .MA Bff :=
        ⟨System.hasFormula_openFormula (by simp) hbv hB,
          noLooseBVar_openFormula (by simp) hAnl, wellTyped_openFormula (by simp) hAwt.2⟩
      have vAll : ValidSys .MA (.all .bool B) := ValidSys.all hB hbv hAnl hAwt.2
      have h1 := ih (by rw [depthOf_open]; simp [depthOf] at hsz; omega)
        hqtt vTt.nl vTt.wt (vFf.imp vS)
      have h2 := ih (by rw [depthOf_open]; simp [depthOf] at hsz; omega) hqff vFf.nl vFf.wt vS
      have hAnd := qpropAndCombine_proves vTt vFf vS h1 h2
      let x := B.maxFVar
      have hxB : B.hasFVar x .bool = false := Formula.hasFVar_of_maxFVar_le (Nat.le_refl _)
      have hxAnd : (Btt.and Bff).hasFVar x .bool = false := by
        simp [Btt, Bff, formula_hasFVar_openFormula_closed (u := .tt) (by simp) hxB,
          formula_hasFVar_openFormula_closed (u := .ff) (by simp) hxB]
      let Γ0 : List (ℕ × Formula) :=
        [(1, .imp (.neg (.all .bool B)) S), (0, .imp (.all .bool B) S)]
      have hMp : (ProofTerm.impIntro 2 (.all .bool B)
          (.pair ((ProofTerm.avar 2 (.all .bool B)).allElim .tt)
            ((ProofTerm.avar 2 (.all .bool B)).allElim .ff))).Derives .MA Γ0
          (.imp (.all .bool B) (Btt.and Bff)) :=
        .impIntro vAll (.pair (ProofTerm.Derives.allE (pt0 vAll) (by simp) (by simp))
          (ProofTerm.Derives.allE (pt0 vAll) (by simp) (by simp)))
      have hMpr : (ProofTerm.impIntro 2 (.and Btt Bff) (.allIntro .bool x
          (.impElim (.impElim ((ProofTerm.boolCases B).allElim (.fvar x .bool))
            (.proj0 (ProofTerm.avar 2 (.and Btt Bff))))
            (.proj1 (ProofTerm.avar 2 (.and Btt Bff)))))).Derives .MA Γ0
          (.imp (Btt.and Bff) (.all .bool B)) := by
        refine .impIntro (vTt.and vFf) (ProofTerm.Derives.allI vAll hxB (fun p hp ↦ ?_) ?_)
        · simp only [ProofTerm.freeAssms_impElim, ProofTerm.freeAssms_allElim,
            ProofTerm.freeAssms_boolCases, ProofTerm.freeAssms_proj0, ProofTerm.freeAssms_proj1,
            ProofTerm.freeAssms_avar, List.nil_append, List.mem_append, List.mem_singleton] at hp
          rcases hp with rfl | rfl <;> exact hxAnd
        · have hbc := ProofTerm.Derives.allE (ProofTerm.Derives.boolCases
            (Γ := (2, Btt.and Bff) :: Γ0) hB hbv hAnl hAwt.2) (t := .fvar x .bool)
            (by simp) (by simp)
          simp only [Formula.openFormula_imp] at hbc
          rw [Formula.openFormula_of_noLooseBVar vTt.nl,
            Formula.openFormula_of_noLooseBVar vFf.nl] at hbc
          exact .impElim (.impElim hbc (.proj0 (pt0 (vTt.and vFf))))
            (.proj1 (pt0 (vTt.and vFf)))
      rw [qpropProofTerm, ProofTerm.proves_iff]
      refine .impIntro (vAll.imp vS) (.impIntro (vAll.neg.imp vS) (.impElim (.impElim
        hAnd.weakening (.impIntro (vTt.and vFf) (.impElim (pt2 (vAll.imp vS))
          (.impElim (hMpr.weakening fun _ hp ↦ List.mem_cons_of_mem _ hp)
            (pt0 (vTt.and vFf))))))
        (.impIntro (vTt.and vFf).neg (.impElim (pt1 (vAll.neg.imp vS))
          (negIntro vAll (negElim (pt1 (vTt.and vFf).neg)
            (.impElim (hMp.weakening fun _ hp ↦
              List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp)) (pt0 vAll))))))))
    | _ => simp at hA

private lemma qpropProofTerm_proves' {A S : Formula} (hA : A.isQClass = true)
    (hAnl : A.noLooseBVar 0 = true) (hAwt : A.WellTyped = true) (vS : ValidSys .MA S) :
    (qpropProofTerm A S).Proves .MA (.imp (.imp A S) (.imp (.imp (.neg A) S) S)) :=
  qpropProofTerm_proves (depthOf A) (Nat.le_refl _) hA hAnl hAwt vS

private def optOr {α : Type*} : Option α → Option α → Option α
  | some x, _ => some x
  | none, y => y
private lemma isSome_optOr {α : Type*} (a b : Option α) :
    (optOr a b).isSome = (a.isSome || b.isSome) := by cases a <;> simp [optOr]
private lemma optOr_eq_some {α : Type*} {a b : Option α} {x : α} (h : optOr a b = some x) :
    a = some x ∨ b = some x := by cases a with | some _ => exact .inl h | none => exact .inr h
private def optMap2 {α β γ : Type*} (f : α → β → γ) : Option α → Option β → Option γ
  | some a, some b => some (f a b)
  | _, _ => none
private lemma isSome_optMap2 {α β γ : Type*} (f : α → β → γ) (a : Option α) (b : Option β) :
    (optMap2 f a b).isSome = (a.isSome && b.isSome) := by cases a <;> cases b <;> simp [optMap2]
private lemma optMap2_eq_some {α β γ : Type*} {f : α → β → γ} {a : Option α} {b : Option β}
    {z : γ} (h : optMap2 f a b = some z) : ∃ x y, a = some x ∧ b = some y ∧ z = f x y := by
  cases a <;> cases b <;> simp only [optMap2, reduceCtorEq, Option.some.injEq] at h
  exact ⟨_, _, rfl, rfl, h.symm⟩
private def optGuard {α : Type*} (b : Bool) (o : Option α) : Option α := if b then o else none
private lemma isSome_optGuard {α : Type*} (b : Bool) (o : Option α) :
    (optGuard b o).isSome = (b && o.isSome) := by cases b <;> simp [optGuard]
private lemma optGuard_eq_some {α : Type*} {b : Bool} {o : Option α} {x : α}
    (h : optGuard b o = some x) : b = true ∧ o = some x := by cases b <;> simp_all [optGuard]

private def extractDGRIAux : DGRIKind → Formula → Option ProofTerm
  | .definite, .bot => some .botPlus
  | .goal, .bot => some (.impIntro 0 .bot (.impIntro 1 (.imp .falsehood .bot) (.avar 0 .bot)))
  | .relevant, .bot =>
    some (.impIntro 0 (.imp (.neg .falsehood) .bot)
      (.impElim (.avar 0 (.imp (.neg .falsehood) .bot))
        (.impIntro 1 .falsehood (.avar 1 .falsehood))))
  | .irrelevant, .bot | _, .or _ _ | _, .ex _ _ => none
  | .relevant, .atom t =>
    if t == .tt then some (.impIntro 0 (.imp (.neg .top) .bot) .truth) else none
  | .definite, .atom t | .irrelevant, .atom t =>
    if t.typeOf == some .bool then some (.impIntro 0 (.atom t) (.avar 0 (.atom t))) else none
  | .goal, .atom t =>
    if t.typeOf == some .bool then
      some (.impIntro 0 (.atom t) (.impIntro 1 (.imp (.atom t) .bot)
        (.impElim (.avar 1 (.imp (.atom t) .bot)) (.avar 0 (.atom t)))))
    else none
  | .definite, .imp B C =>
    let BF := B.substBot .falsehood
    let CF := C.substBot .falsehood
    optOr
      (optMap2 (fun mB mC ↦ .impIntro 0 (.imp BF CF) (.impIntro 1 B
        (.impElim mC (.impElim (.avar 0 (.imp BF CF)) (.impElim mB (.avar 1 B))))))
        (extractDGRIAux .irrelevant B) (extractDGRIAux .definite C))
      (optMap2 (fun mB mC ↦ .impIntro 0 (.imp BF CF) (.impIntro 1 B (.impElim mC
        (.impIntro 2 (.neg CF) (.impElim (.impElim mB (.avar 1 B)) (.impIntro 3 BF
          (.impElim .botPlus (.impElim (.avar 2 (.neg CF))
            (.impElim (.avar 0 (.imp BF CF)) (.avar 3 BF))))))))))
        (extractDGRIAux .goal B) (extractDGRIAux .relevant C))
  | .goal, .imp B C =>
    let BF := B.substBot .falsehood
    let CF := C.substBot .falsehood
    let tBC := Formula.imp B C
    let tBFCF := Formula.imp BF CF
    let mCb := ProofTerm.impIntro 4 CF
      (.impElim (.avar 1 (.imp tBFCF .bot)) (.impIntro 5 BF (.avar 4 CF)))
    let mBnb := ProofTerm.impIntro 2 (.neg BF)
      (.impElim (.avar 1 (.imp tBFCF .bot)) (.impIntro 3 BF
        (.impElim (efqProofTermMA CF) (.impElim (.avar 2 (.neg BF)) (.avar 3 BF)))))
    optOr
      (optOr
        (optMap2 (fun mB mC ↦ .impIntro 0 tBC (.impIntro 1 (.imp tBFCF .bot)
          (.impElim (.impElim mC (.impElim (.avar 0 tBC) (.impElim mB mBnb))) mCb)))
          (extractDGRIAux .relevant B) (extractDGRIAux .goal C))
        (optGuard B.isQFClass
          (optMap2 (fun mB mC ↦ .impIntro 0 tBC (.impIntro 1 (.imp tBFCF .bot)
            (.impElim (.impElim (qpropProofTerm BF .bot)
              (.impIntro 2 BF (.impElim (.impElim mC
                (.impElim (.avar 0 tBC) (.impElim mB (.avar 2 BF)))) mCb))) mBnb)))
            (extractDGRIAux .definite B) (extractDGRIAux .goal C))))
      (optMap2 (fun mB mC ↦ .impIntro 0 tBC (.impIntro 1 (.imp tBFCF .bot)
        (.impElim (.avar 1 (.imp tBFCF .bot)) (.impIntro 2 BF
          (.impElim mC (.impElim (.avar 0 tBC) (.impElim mB (.avar 2 BF))))))))
        (extractDGRIAux .definite B) (extractDGRIAux .irrelevant C))
  | .relevant, .imp B C =>
    let BF := B.substBot .falsehood
    let CF := C.substBot .falsehood
    let tBFCF := Formula.imp BF CF
    optMap2 (fun mB mC ↦ .impIntro 0 (.imp (.neg tBFCF) .bot) (.impIntro 1 B (.impElim mC
      (.impIntro 2 (.neg CF) (.impElim (.impElim mB (.avar 1 B)) (.impIntro 3 BF
        (.impElim (.avar 0 (.imp (.neg tBFCF) .bot)) (.impIntro 4 tBFCF
          (.impElim (.avar 2 (.neg CF)) (.impElim (.avar 4 tBFCF) (.avar 3 BF)))))))))))
      (extractDGRIAux .goal B) (extractDGRIAux .relevant C)
  | .irrelevant, .imp B C =>
    let BF := B.substBot .falsehood
    optMap2 (fun mB mC ↦ .impIntro 0 (.imp B C) (.impIntro 1 BF
      (.impElim mC (.impElim (.avar 0 (.imp B C)) (.impElim mB (.avar 1 BF))))))
      (extractDGRIAux .definite B) (extractDGRIAux .irrelevant C)
  | .definite, .and B C =>
    let BF := B.substBot .falsehood
    let CF := C.substBot .falsehood
    optMap2 (fun mB mC ↦ .impIntro 0 (.and BF CF) (.pair
      (.impElim mB (.proj0 (.avar 0 (.and BF CF))))
      (.impElim mC (.proj1 (.avar 0 (.and BF CF))))))
      (extractDGRIAux .definite B) (extractDGRIAux .definite C)
  | .goal, .and B C =>
    let BF := B.substBot .falsehood
    let CF := C.substBot .falsehood
    optMap2 (fun mB mC ↦ .impIntro 0 (.and B C) (.impIntro 1 (.imp (.and BF CF) .bot)
      (.impElim (.impElim mB (.proj0 (.avar 0 (.and B C)))) (.impIntro 2 BF
        (.impElim (.impElim mC (.proj1 (.avar 0 (.and B C)))) (.impIntro 3 CF
          (.impElim (.avar 1 (.imp (.and BF CF) .bot))
            (.pair (.avar 2 BF) (.avar 3 CF)))))))))
      (extractDGRIAux .goal B) (extractDGRIAux .goal C)
  | .relevant, .and B C =>
    let BF := B.substBot .falsehood
    let CF := C.substBot .falsehood
    optMap2 (fun mB mC ↦ .impIntro 0 (.imp (.neg (.and BF CF)) .bot) (.pair
      (.impElim mB (.impIntro 1 (.neg BF) (.impElim (.avar 0 (.imp (.neg (.and BF CF)) .bot))
        (.impIntro 2 (.and BF CF) (.impElim (.avar 1 (.neg BF))
          (.proj0 (.avar 2 (.and BF CF))))))))
      (.impElim mC (.impIntro 1 (.neg CF) (.impElim (.avar 0 (.imp (.neg (.and BF CF)) .bot))
        (.impIntro 2 (.and BF CF) (.impElim (.avar 1 (.neg CF))
          (.proj1 (.avar 2 (.and BF CF))))))))))
      (extractDGRIAux .relevant B) (extractDGRIAux .relevant C)
  | .irrelevant, .and B C =>
    optMap2 (fun mB mC ↦ .impIntro 0 (.and B C) (.pair
      (.impElim mB (.proj0 (.avar 0 (.and B C))))
      (.impElim mC (.proj1 (.avar 0 (.and B C))))))
      (extractDGRIAux .irrelevant B) (extractDGRIAux .irrelevant C)
  | .definite, .all τ B =>
    let x := B.maxFVar
    let Bx := B.openFormula 0 (.fvar x τ)
    let BF := B.substBot .falsehood
    let BxF := Bx.substBot .falsehood
    optOr
      ((extractDGRIAux .definite Bx).map fun mBx ↦ .impIntro 0 (.all τ BF) (.allIntro τ x
        (.impElim mBx ((ProofTerm.avar 0 (.all τ BF)).allElim (.fvar x τ)))))
      ((extractDGRIAux .relevant Bx).map fun mBx ↦ .impIntro 0 (.all τ BF) (.allIntro τ x
        (.impElim mBx (.impIntro 1 (.neg BxF) (.impElim .botPlus
          (.impElim (.avar 1 (.neg BxF))
            ((ProofTerm.avar 0 (.all τ BF)).allElim (.fvar x τ))))))))
  | .goal, .all τ B =>
    let x := B.maxFVar
    let Bx := B.openFormula 0 (.fvar x τ)
    let BF := B.substBot .falsehood
    let Btt := B.openFormula 0 .tt
    let Bff := B.openFormula 0 .ff
    let BttF := Btt.substBot .falsehood
    let BffF := Bff.substBot .falsehood
    optOr
      ((extractDGRIAux .irrelevant Bx).map fun mBx ↦
        .impIntro 0 (.all τ B) (.impIntro 1 (.imp (.all τ BF) .bot)
          (.impElim (.avar 1 (.imp (.all τ BF) .bot)) (.allIntro τ x
            (.impElim mBx ((ProofTerm.avar 0 (.all τ B)).allElim (.fvar x τ)))))))
      (optGuard (decide (τ = .bool) && B.bvarHasType 0 .bool)
        (optMap2 (fun mTt mFf ↦
          .impIntro 0 (.all .bool B) (.impIntro 1 (.imp (.all .bool BF) .bot)
            (.impElim (.impElim mTt ((ProofTerm.avar 0 (.all .bool B)).allElim .tt))
              (.impIntro 2 BttF (.impElim (.impElim mFf
                ((ProofTerm.avar 0 (.all .bool B)).allElim .ff))
                (.impIntro 3 BffF (.impElim (.avar 1 (.imp (.all .bool BF) .bot))
                  (.allIntro .bool x (.impElim (.impElim
                    ((ProofTerm.boolCases BF).allElim (.fvar x .bool))
                    (.avar 2 BttF)) (.avar 3 BffF))))))))))
          (extractDGRIAux .goal Btt) (extractDGRIAux .goal Bff)))
  | .relevant, .all τ B =>
    let x := B.maxFVar
    let Bx := B.openFormula 0 (.fvar x τ)
    let BF := B.substBot .falsehood
    let BxF := Bx.substBot .falsehood
    (extractDGRIAux .relevant Bx).map fun mBx ↦
      .impIntro 0 (.imp (.neg (.all τ BF)) .bot) (.allIntro τ x
        (.impElim mBx (.impIntro 1 (.neg BxF) (.impElim (.avar 0 (.imp (.neg (.all τ BF)) .bot))
          (.impIntro 2 (.all τ BF) (.impElim (.avar 1 (.neg BxF))
            ((ProofTerm.avar 2 (.all τ BF)).allElim (.fvar x τ))))))))
  | .irrelevant, .all τ B =>
    let x := B.maxFVar
    let Bx := B.openFormula 0 (.fvar x τ)
    (extractDGRIAux .irrelevant Bx).map fun mBx ↦
      .impIntro 0 (.all τ B) (.allIntro τ x
        (.impElim mBx ((ProofTerm.avar 0 (.all τ B)).allElim (.fvar x τ))))
termination_by _ A => depthOf A
decreasing_by
  all_goals solve
    | (rw [depthOf_open]; simp [depthOf])
    | (simp [depthOf]; omega)

private lemma extractDGRIAux_isSome_iff (n : ℕ) :
    ∀ (k : DGRIKind) {A : Formula}, depthOf A ≤ n → A.WellTyped = true →
      ((extractDGRIAux k A).isSome = true ↔ A.inDGRI k = true) := by
  induction n with
  | zero =>
    intro k A hsz _
    cases A with
    | bot => cases k <;> simp [extractDGRIAux]
    | atom t =>
      cases k with
      | relevant => by_cases htt : t = .tt <;> simp [extractDGRIAux, htt]
      | definite | goal | irrelevant =>
        by_cases ht : t.typeOf = some .bool <;> simp [extractDGRIAux, ht]
    | _ => simp [depthOf] at hsz
  | succ n ih =>
    intro k A hsz hwt
    cases A with
    | bot => exact ih k (Nat.zero_le _) hwt
    | atom _ => exact ih k (Nat.zero_le _) hwt
    | or _ _ | ex _ _ => cases k <;> simp [extractDGRIAux, Formula.inDGRI_or, Formula.inDGRI_ex]
    | imp B C =>
      simp only [Formula.wellTyped_imp, Bool.and_eq_true] at hwt
      have dB : depthOf B ≤ n := by simp [depthOf] at hsz; omega
      have dC : depthOf C ≤ n := by simp [depthOf] at hsz; omega
      cases k <;> simp only [extractDGRIAux, isSome_optOr, isSome_optMap2, isSome_optGuard,
        Formula.inDGRI_definite, Formula.inDGRI_goal, Formula.inDGRI_relevant,
        Formula.inDGRI_irrelevant, Formula.isDefinite_imp, Formula.isGoal_imp,
        Formula.isRelevant_imp, Formula.isIrrelevant_imp, Bool.or_eq_true, Bool.and_eq_true,
        ih _ dB hwt.1, ih _ dC hwt.2]
      · exact ⟨fun h ↦ by rcases h with (⟨_, _⟩ | ⟨_, _, _⟩) | ⟨_, _⟩ <;> simp_all,
          fun h ↦ by rcases h with ⟨_ | ⟨_, _⟩, _⟩ | ⟨_, _⟩ <;> simp_all⟩
    | and B C =>
      simp only [Formula.wellTyped_and, Bool.and_eq_true] at hwt
      have dB : depthOf B ≤ n := by simp [depthOf] at hsz; omega
      have dC : depthOf C ≤ n := by simp [depthOf] at hsz; omega
      cases k <;> simp [extractDGRIAux, isSome_optMap2, Formula.inDGRI_and,
        ih _ dB hwt.1, ih _ dC hwt.2]
    | all τ B =>
      simp only [Formula.wellTyped_all, Bool.and_eq_true] at hwt
      have dB : depthOf B ≤ n := by simp [depthOf] at hsz; omega
      have ihFv (d) : (extractDGRIAux d (B.openFormula 0 (.fvar B.maxFVar τ))).isSome = true ↔
          B.inDGRI d = true := by
        rw [ih d (by rw [depthOf_open]; exact dB) (wellTyped_openFormula (by simp) hwt.2),
          Formula.inDGRI_openFormula_fvar d hwt.1]
      cases k with
      | definite =>
        simp [extractDGRIAux, isSome_optOr, Option.isSome_map, ihFv .definite, ihFv .relevant]
      | goal =>
        have ihTt : (extractDGRIAux .goal (B.openFormula 0 .tt)).isSome = true ↔
            (B.openFormula 0 .tt).isGoal = true := by
          simpa using ih .goal (by rw [depthOf_open]; exact dB)
            (wellTyped_openFormula (by simp) hwt.2)
        have ihFf : (extractDGRIAux .goal (B.openFormula 0 .ff)).isSome = true ↔
            (B.openFormula 0 .ff).isGoal = true := by
          simpa using ih .goal (by rw [depthOf_open]; exact dB)
            (wellTyped_openFormula (by simp) hwt.2)
        simp [extractDGRIAux, isSome_optOr, isSome_optGuard, isSome_optMap2,
          Option.isSome_map, Formula.inDGRI_goal, Formula.isGoal_all, Bool.or_eq_true,
          Bool.and_eq_true, ihFv .irrelevant, ihTt, ihFf, Formula.inDGRI_irrelevant, and_assoc]
      | relevant =>
        simpa [extractDGRIAux, Option.isSome_map, Formula.inDGRI_relevant,
          Formula.isRelevant_all] using ihFv .relevant
      | irrelevant =>
        simpa [extractDGRIAux, Option.isSome_map, Formula.inDGRI_irrelevant,
          Formula.isIrrelevant_all] using ihFv .irrelevant

private lemma extractDGRIAux_proves (n : ℕ) :
    ∀ (k : DGRIKind) {A : Formula} {M : ProofTerm}, depthOf A ≤ n →
      A.noLooseBVar 0 = true → A.WellTyped = true → extractDGRIAux k A = some M →
      M.Proves .MA (dgriTarget k A) := by
  induction n with
  | zero =>
    intro k A M hsz hnl _ hM
    cases A with
    | bot =>
      cases k <;> simp only [extractDGRIAux, Option.some.injEq, reduceCtorEq] at hM <;>
        subst hM <;> simp only [dgriTarget, Formula.substBot_bot, ProofTerm.proves_iff]
      · exact .botPlus rfl
      · exact .impIntro validMA_bot (.impIntro (ValidSys.ff.imp validMA_bot) (pt1 validMA_bot))
      · exact .impIntro (ValidSys.ff.neg.imp validMA_bot) (.impElim
          (pt0 (ValidSys.ff.neg.imp validMA_bot)) (negIntro ValidSys.ff (pt0 ValidSys.ff)))
    | atom t =>
      cases k with
      | relevant =>
        simp only [extractDGRIAux, beq_iff_eq] at hM
        split at hM
        · next htt =>
          subst htt; cases hM
          rw [dgriTarget, Formula.substBot_atom, ← Formula.top_def, ProofTerm.proves_iff]
          exact .impIntro (validMA_top.neg.imp validMA_bot) .truth
        · cases hM
      | definite =>
        simp only [extractDGRIAux, beq_iff_eq] at hM; split at hM
        · next ht =>
          cases hM; have vAt : ValidSys .MA (.atom t) := ⟨by simp [ht], hnl, by simp⟩
          simp only [dgriTarget, Formula.substBot_atom, ProofTerm.proves_iff]
          exact .impIntro vAt (pt0 vAt)
        · cases hM
      | goal =>
        simp only [extractDGRIAux, beq_iff_eq] at hM; split at hM
        · next ht =>
          cases hM; have vAt : ValidSys .MA (.atom t) := ⟨by simp [ht], hnl, by simp⟩
          simp only [dgriTarget, Formula.substBot_atom, ProofTerm.proves_iff]
          exact .impIntro vAt (.impIntro (vAt.imp validMA_bot)
            (.impElim (pt0 (vAt.imp validMA_bot)) (pt1 vAt)))
        · cases hM
      | irrelevant =>
        simp only [extractDGRIAux, beq_iff_eq] at hM; split at hM
        · next ht =>
          cases hM; have vAt : ValidSys .MA (.atom t) := ⟨by simp [ht], hnl, by simp⟩
          simp only [dgriTarget, Formula.substBot_atom, ProofTerm.proves_iff]
          exact .impIntro vAt (pt0 vAt)
        · cases hM
    | _ => simp [depthOf] at hsz
  | succ n ih =>
    intro k A M hsz hnl hwt hM
    have isD {d : DGRIKind} {X : Formula} {m : ProofTerm} (hXd : depthOf X ≤ n)
        (hXwt : X.WellTyped = true) (hm : extractDGRIAux d X = some m) : X.inDGRI d = true :=
      (extractDGRIAux_isSome_iff n d hXd hXwt).mp (by simp [hm])
    have mkV {d : DGRIKind} {X : Formula} {m : ProofTerm} (hXd : depthOf X ≤ n)
        (hXnl : X.noLooseBVar 0 = true) (hXwt : X.WellTyped = true)
        (hm : extractDGRIAux d X = some m) :
        ValidSys .MA X ∧ ValidSys .MA (X.substBot .falsehood) :=
      validMA_pair (Formula.inDGRI_imp_isMAForm (isD hXd hXwt hm)) hXnl hXwt
    cases A with
    | bot => exact ih k (Nat.zero_le _) hnl hwt hM
    | atom _ => exact ih k (Nat.zero_le _) hnl hwt hM
    | or _ _ | ex _ _ => cases k <;> simp [extractDGRIAux] at hM
    | imp B C =>
      simp only [Formula.noLooseBVar_imp, Formula.wellTyped_imp, Bool.and_eq_true] at hnl hwt
      have dB : depthOf B ≤ n := by simp [depthOf] at hsz; omega
      have dC : depthOf C ≤ n := by simp [depthOf] at hsz; omega
      cases k with
      | definite =>
        simp only [extractDGRIAux] at hM
        rcases optOr_eq_some hM with h1 | h2
        · rcases optMap2_eq_some h1 with ⟨mB, mC, hmB, hmC, rfl⟩
          obtain ⟨vB, vBF⟩ := mkV dB hnl.1 hwt.1 hmB
          obtain ⟨vC, vCF⟩ := mkV dC hnl.2 hwt.2 hmC
          have pB := ih .irrelevant dB hnl.1 hwt.1 hmB
          have pC := ih .definite dC hnl.2 hwt.2 hmC
          simp only [dgriTarget, Formula.substBot_imp, ProofTerm.proves_iff]
          exact .impIntro (vBF.imp vCF) (.impIntro vB (.impElim pC.weakening
            (.impElim (pt1 (vBF.imp vCF)) (.impElim pB.weakening (pt0 vB)))))
        · rcases optMap2_eq_some h2 with ⟨mB, mC, hmB, hmC, rfl⟩
          obtain ⟨vB, vBF⟩ := mkV dB hnl.1 hwt.1 hmB
          obtain ⟨vC, vCF⟩ := mkV dC hnl.2 hwt.2 hmC
          have pB := ih .goal dB hnl.1 hwt.1 hmB
          have pC := ih .relevant dC hnl.2 hwt.2 hmC
          simp only [dgriTarget, Formula.substBot_imp, ProofTerm.proves_iff]
          exact .impIntro (vBF.imp vCF) (.impIntro vB (.impElim pC.weakening
            (.impIntro vCF.neg (.impElim (.impElim pB.weakening (pt1 vB))
              (.impIntro vBF (.impElim (.botPlus rfl) (negElim (pt1 vCF.neg)
                (.impElim (pt3 (vBF.imp vCF)) (pt0 vBF)))))))))
      | goal =>
        simp only [extractDGRIAux] at hM
        rcases optOr_eq_some hM with h12 | h3
        · rcases optOr_eq_some h12 with h1 | h2
          · rcases optMap2_eq_some h1 with ⟨mB, mC, hmB, hmC, rfl⟩
            obtain ⟨vB, vBF⟩ := mkV dB hnl.1 hwt.1 hmB
            obtain ⟨vC, vCF⟩ := mkV dC hnl.2 hwt.2 hmC
            have pB := ih .relevant dB hnl.1 hwt.1 hmB
            have pC := ih .goal dC hnl.2 hwt.2 hmC
            have pEfq := efqProofTermMA_proves (by simpa using vCF.has) vCF.nl vCF.wt
            simp only [dgriTarget, Formula.substBot_imp, ProofTerm.proves_iff]
            refine .impIntro (vB.imp vC) (.impIntro ((vBF.imp vCF).imp validMA_bot) (.impElim
              (.impElim pC.weakening (.impElim (pt1 (vB.imp vC))
                (.impElim pB.weakening (.impIntro vBF.neg (.impElim
                  (pt1 ((vBF.imp vCF).imp validMA_bot)) (.impIntro vBF (.impElim
                    pEfq.weakening (negElim (pt1 vBF.neg) (pt0 vBF)))))))))
              (.impIntro vCF (.impElim (pt1 ((vBF.imp vCF).imp validMA_bot))
                (.impIntro vBF (pt1 vCF))))))
          · obtain ⟨hqf, h2'⟩ := optGuard_eq_some h2
            rcases optMap2_eq_some h2' with ⟨mB, mC, hmB, hmC, rfl⟩
            obtain ⟨vB, vBF⟩ := mkV dB hnl.1 hwt.1 hmB
            obtain ⟨vC, vCF⟩ := mkV dC hnl.2 hwt.2 hmC
            have pB := ih .definite dB hnl.1 hwt.1 hmB
            have pC := ih .goal dC hnl.2 hwt.2 hmC
            have hBq : (B.substBot .falsehood).isQClass = true := by
              rw [Formula.isQFClass_def, Bool.and_eq_true] at hqf; exact hqf.2
            have pQ := qpropProofTerm_proves' hBq vBF.nl vBF.wt validMA_bot
            have pEfq := efqProofTermMA_proves (by simpa using vCF.has) vCF.nl vCF.wt
            simp only [dgriTarget, Formula.substBot_imp, ProofTerm.proves_iff]
            refine .impIntro (vB.imp vC) (.impIntro ((vBF.imp vCF).imp validMA_bot) (.impElim
              (.impElim pQ.weakening (.impIntro vBF (.impElim (.impElim
                pC.weakening (.impElim (pt2 (vB.imp vC))
                  (.impElim pB.weakening (pt0 vBF))))
                (.impIntro vCF (.impElim (pt2 ((vBF.imp vCF).imp validMA_bot))
                  (.impIntro vBF (pt1 vCF)))))))
              (.impIntro vBF.neg (.impElim (pt1 ((vBF.imp vCF).imp validMA_bot))
                (.impIntro vBF (.impElim pEfq.weakening
                  (negElim (pt1 vBF.neg) (pt0 vBF))))))))
        · rcases optMap2_eq_some h3 with ⟨mB, mC, hmB, hmC, rfl⟩
          obtain ⟨vB, vBF⟩ := mkV dB hnl.1 hwt.1 hmB
          obtain ⟨vC, vCF⟩ := mkV dC hnl.2 hwt.2 hmC
          have pB := ih .definite dB hnl.1 hwt.1 hmB
          have pC := ih .irrelevant dC hnl.2 hwt.2 hmC
          simp only [dgriTarget, Formula.substBot_imp, ProofTerm.proves_iff]
          exact .impIntro (vB.imp vC) (.impIntro ((vBF.imp vCF).imp validMA_bot) (.impElim
            (pt0 ((vBF.imp vCF).imp validMA_bot)) (.impIntro vBF (.impElim
              pC.weakening (.impElim (pt2 (vB.imp vC))
                (.impElim pB.weakening (pt0 vBF)))))))
      | relevant =>
        simp only [extractDGRIAux] at hM
        rcases optMap2_eq_some hM with ⟨mB, mC, hmB, hmC, rfl⟩
        obtain ⟨vB, vBF⟩ := mkV dB hnl.1 hwt.1 hmB
        obtain ⟨vC, vCF⟩ := mkV dC hnl.2 hwt.2 hmC
        have pB := ih .goal dB hnl.1 hwt.1 hmB
        have pC := ih .relevant dC hnl.2 hwt.2 hmC
        simp only [dgriTarget, Formula.substBot_imp, ProofTerm.proves_iff]
        exact .impIntro ((vBF.imp vCF).neg.imp validMA_bot) (.impIntro vB (.impElim
          pC.weakening (.impIntro vCF.neg (.impElim (.impElim
            pB.weakening (pt1 vB)) (.impIntro vBF (.impElim
            (pt3 ((vBF.imp vCF).neg.imp validMA_bot))
            (negIntro (vBF.imp vCF) (negElim (pt2 vCF.neg)
              (.impElim (pt0 (vBF.imp vCF)) (pt1 vBF))))))))))
      | irrelevant =>
        simp only [extractDGRIAux] at hM
        rcases optMap2_eq_some hM with ⟨mB, mC, hmB, hmC, rfl⟩
        obtain ⟨vB, vBF⟩ := mkV dB hnl.1 hwt.1 hmB
        obtain ⟨vC, vCF⟩ := mkV dC hnl.2 hwt.2 hmC
        have pB := ih .definite dB hnl.1 hwt.1 hmB
        have pC := ih .irrelevant dC hnl.2 hwt.2 hmC
        simp only [dgriTarget, Formula.substBot_imp, ProofTerm.proves_iff]
        exact .impIntro (vB.imp vC) (.impIntro vBF (.impElim pC.weakening
          (.impElim (pt1 (vB.imp vC)) (.impElim pB.weakening (pt0 vBF)))))
    | and B C =>
      simp only [Formula.noLooseBVar_and, Formula.wellTyped_and, Bool.and_eq_true] at hnl hwt
      have dB : depthOf B ≤ n := by simp [depthOf] at hsz; omega
      have dC : depthOf C ≤ n := by simp [depthOf] at hsz; omega
      cases k <;> simp only [extractDGRIAux] at hM <;>
        rcases optMap2_eq_some hM with ⟨mB, mC, hmB, hmC, rfl⟩ <;>
        obtain ⟨vB, vBF⟩ := mkV dB hnl.1 hwt.1 hmB <;>
        obtain ⟨vC, vCF⟩ := mkV dC hnl.2 hwt.2 hmC <;>
        have pB := ih _ dB hnl.1 hwt.1 hmB <;>
        have pC := ih _ dC hnl.2 hwt.2 hmC <;>
        simp only [dgriTarget, Formula.substBot_and, ProofTerm.proves_iff]
      · exact .impIntro (vBF.and vCF) (.pair
          (.impElim pB.weakening (.proj0 (pt0 (vBF.and vCF))))
          (.impElim pC.weakening (.proj1 (pt0 (vBF.and vCF)))))
      · exact .impIntro (vB.and vC) (.impIntro ((vBF.and vCF).imp validMA_bot) (.impElim (.impElim
          pB.weakening (.proj0 (pt1 (vB.and vC)))) (.impIntro vBF (.impElim
          (.impElim pC.weakening (.proj1 (pt2 (vB.and vC))))
          (.impIntro vCF (.impElim (pt2 ((vBF.and vCF).imp validMA_bot))
            (.pair (pt1 vBF) (pt0 vCF))))))))
      · exact .impIntro ((vBF.and vCF).neg.imp validMA_bot) (.pair
          (.impElim pB.weakening (.impIntro vBF.neg (.impElim
            (pt1 ((vBF.and vCF).neg.imp validMA_bot)) (negIntro (vBF.and vCF)
              (negElim (pt1 vBF.neg) (.proj0 (pt0 (vBF.and vCF))))))))
          (.impElim pC.weakening (.impIntro vCF.neg (.impElim
            (pt1 ((vBF.and vCF).neg.imp validMA_bot)) (negIntro (vBF.and vCF)
              (negElim (pt1 vCF.neg) (.proj1 (pt0 (vBF.and vCF)))))))))
      · exact .impIntro (vB.and vC) (.pair
          (.impElim pB.weakening (.proj0 (pt0 (vB.and vC))))
          (.impElim pC.weakening (.proj1 (pt0 (vB.and vC)))))
    | all τ B =>
      simp only [Formula.noLooseBVar_all] at hnl
      simp only [Formula.wellTyped_all, Bool.and_eq_true] at hwt
      have dB : depthOf B ≤ n := by simp [depthOf] at hsz; omega
      let x := B.maxFVar
      let Bx := B.openFormula 0 (.fvar x τ)
      have dBx : depthOf Bx ≤ n := by rw [depthOf_open]; exact dB
      have hxnl : Bx.noLooseBVar 0 = true := noLooseBVar_openFormula (by simp) hnl
      have hxwt : Bx.WellTyped = true := wellTyped_openFormula (by simp) hwt.2
      have mkI (u : Term) : (B.openFormula 0 u).substBot .falsehood =
          (B.substBot .falsehood).openFormula 0 u :=
        Formula.openFormula_substBot (by simp [Formula.falsehood_def] :
          Formula.falsehood.isClosedAt 0 = true) B
      have hxB : B.hasFVar x τ = false := Formula.hasFVar_of_maxFVar_le (Nat.le_refl _)
      have hxBF : (B.substBot .falsehood).hasFVar x τ = false :=
        Formula.substBot_of_isMAForm_hasFVar hxB (by simp [Formula.falsehood_def])
      dsimp only [x] at hxB hxBF
      have mkBma {d : DGRIKind} {m : ProofTerm} {u : Term} (hu : u.typeOf = some τ)
          (hunl : u.noLooseBVar 0 = true) (hbv : B.bvarHasType 0 τ = true)
          (hm : extractDGRIAux d (B.openFormula 0 u) = some m) : B.isMAForm = true := by
        have hma := Formula.inDGRI_imp_isMAForm
          (isD (by rw [depthOf_open]; exact dB) (wellTyped_openFormula hunl hwt.2) hm)
        rwa [isMAForm_openFormula_iff hu hbv] at hma
      have mkAllV (hBma : B.isMAForm = true) :
          ValidSys .MA (.all τ B) ∧ ValidSys .MA (.all τ (B.substBot .falsehood)) := by
        have hBFma := System.hasFormula_substBot (sys := .MA) ValidSys.ff.has hBma
        have hBFbv := bvarHasType_substBot0 (ValidSys.ff (sys := .MA)).nl hwt.1
        have hBFnl := noLooseBVar_substBot0 (ValidSys.ff (sys := .MA)).nl hnl
        have hBFwt := wellTyped_substBot0 (ValidSys.ff (sys := .MA)).nl
          (ValidSys.ff (sys := .MA)).wt hwt.2
        exact ⟨ValidSys.all (by simpa using hBma) hwt.1 hnl hwt.2,
          ValidSys.all hBFma hBFbv hBFnl hBFwt⟩
      cases k with
      | definite =>
        simp only [extractDGRIAux] at hM
        rcases optOr_eq_some hM with h1 | h2
        · simp only [Option.map_eq_some_iff] at h1
          rcases h1 with ⟨mBx, hmBx, rfl⟩
          obtain ⟨vAll, vAllF⟩ := mkAllV (mkBma (by simp) (by simp) hwt.1 hmBx)
          have pBx := ih .definite dBx hxnl hxwt hmBx
          have pNil : mBx.freeAssms = [] := ProofTerm.Proves.freeAssms_eq_nil pBx
          simp only [dgriTarget, Formula.substBot_all, ProofTerm.proves_iff]
          refine .impIntro vAllF (ProofTerm.Derives.allI vAll hxB (fun p hp ↦ ?_) ?_)
          · simp only [ProofTerm.freeAssms_impElim, ProofTerm.freeAssms_allElim,
              ProofTerm.freeAssms_avar, pNil, List.nil_append, List.mem_singleton] at hp
            subst hp; simp [hxBF]
          · exact .impElim pBx.weakening (mkI (.fvar x τ) ▸
              ProofTerm.Derives.allE (pt0 vAllF) (by simp) (by simp))
        · simp only [Option.map_eq_some_iff] at h2
          rcases h2 with ⟨mBx, hmBx, rfl⟩
          obtain ⟨vAll, vAllF⟩ := mkAllV (mkBma (by simp) (by simp) hwt.1 hmBx)
          obtain ⟨_, vBxF⟩ := mkV dBx hxnl hxwt hmBx
          have pBx := ih .relevant dBx hxnl hxwt hmBx
          have pNil : mBx.freeAssms = [] := ProofTerm.Proves.freeAssms_eq_nil pBx
          simp only [dgriTarget, Formula.substBot_all, ProofTerm.proves_iff]
          refine .impIntro vAllF (ProofTerm.Derives.allI vAll hxB (fun p hp ↦ ?_) ?_)
          · simp only [ProofTerm.freeAssms_impElim, ProofTerm.freeAssms_impIntro,
              ProofTerm.freeAssms_botPlus, ProofTerm.freeAssms_allElim, ProofTerm.freeAssms_avar,
              pNil, List.nil_append, List.mem_filter, List.mem_append, List.mem_singleton,
              decide_eq_true_eq] at hp
            rcases hp with ⟨rfl | rfl, hne⟩
            · contradiction
            · simp [hxBF]
          · exact .impElim pBx.weakening (.impIntro vBxF.neg (.impElim (.botPlus rfl)
              (negElim (pt0 vBxF.neg)
                (mkI (.fvar x τ) ▸ ProofTerm.Derives.allE (pt1 vAllF) (by simp) (by simp)))))
      | goal =>
        simp only [extractDGRIAux] at hM
        rcases optOr_eq_some hM with h1 | h2
        · simp only [Option.map_eq_some_iff] at h1
          rcases h1 with ⟨mBx, hmBx, rfl⟩
          obtain ⟨vAll, vAllF⟩ := mkAllV (mkBma (by simp) (by simp) hwt.1 hmBx)
          have pBx := ih .irrelevant dBx hxnl hxwt hmBx
          have pNil : mBx.freeAssms = [] := ProofTerm.Proves.freeAssms_eq_nil pBx
          simp only [dgriTarget, Formula.substBot_all, ProofTerm.proves_iff]
          refine .impIntro vAll (.impIntro (vAllF.imp validMA_bot) (.impElim
            (pt0 (vAllF.imp validMA_bot)) (ProofTerm.Derives.allI vAllF hxBF (fun p hp ↦ ?_) ?_)))
          · simp only [ProofTerm.freeAssms_impElim, ProofTerm.freeAssms_allElim,
              ProofTerm.freeAssms_avar, pNil, List.nil_append, List.mem_singleton] at hp
            subst hp; simp [hxB]
          · rw [← mkI (.fvar x τ)]
            exact .impElim pBx.weakening
              (ProofTerm.Derives.allE (pt1 vAll) (t := .fvar x τ) (by simp) (by simp))
        · obtain ⟨hb, h2'⟩ := optGuard_eq_some h2
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
          rcases hb with ⟨rfl, hbv⟩
          rcases optMap2_eq_some h2' with ⟨mTt, mFf, hmTt, hmFf, rfl⟩
          let Btt := B.openFormula 0 .tt
          let Bff := B.openFormula 0 .ff
          have dTt : depthOf Btt ≤ n := by rw [depthOf_open]; exact dB
          have dFf : depthOf Bff ≤ n := by rw [depthOf_open]; exact dB
          have hTtnl : Btt.noLooseBVar 0 = true := noLooseBVar_openFormula (by simp) hnl
          have hFfnl : Bff.noLooseBVar 0 = true := noLooseBVar_openFormula (by simp) hnl
          have hTtwt : Btt.WellTyped = true := wellTyped_openFormula (by simp) hwt.2
          have hFfwt : Bff.WellTyped = true := wellTyped_openFormula (by simp) hwt.2
          have hBma : B.isMAForm = true := mkBma (u := .tt) (by simp) (by simp) hbv hmTt
          obtain ⟨vAll, vAllF⟩ := mkAllV hBma
          obtain ⟨_, vTtF⟩ := mkV dTt hTtnl hTtwt hmTt
          obtain ⟨_, vFfF⟩ := mkV dFf hFfnl hFfwt hmFf
          have pTt := ih .goal dTt hTtnl hTtwt hmTt
          have pFf := ih .goal dFf hFfnl hFfwt hmFf
          have hxTtF : (Btt.substBot .falsehood).hasFVar x .bool = false :=
            Formula.substBot_of_isMAForm_hasFVar
              (formula_hasFVar_openFormula_closed (by simp) hxB) (by simp [Formula.falsehood_def])
          have hxFfF : (Bff.substBot .falsehood).hasFVar x .bool = false :=
            Formula.substBot_of_isMAForm_hasFVar
              (formula_hasFVar_openFormula_closed (by simp) hxB) (by simp [Formula.falsehood_def])
          have hBFbv := bvarHasType_substBot0 (ValidSys.ff (sys := .MA)).nl hbv
          have hBFnl := noLooseBVar_substBot0 (ValidSys.ff (sys := .MA)).nl hnl
          have hBFwt := wellTyped_substBot0 (ValidSys.ff (sys := .MA)).nl
            (ValidSys.ff (sys := .MA)).wt hwt.2
          have hBFma := System.hasFormula_substBot (sys := .MA) ValidSys.ff.has hBma
          simp only [dgriTarget, Formula.substBot_all, ProofTerm.proves_iff]
          refine .impIntro vAll (.impIntro (vAllF.imp validMA_bot) (.impElim (.impElim
            pTt.weakening (ProofTerm.Derives.allE (pt1 vAll)
              (t := .tt) (by simp) (by simp))) (.impIntro vTtF (.impElim (.impElim
            pFf.weakening (ProofTerm.Derives.allE (pt2 vAll)
              (t := .ff) (by simp) (by simp))) (.impIntro vFfF (.impElim
            (pt2 (vAllF.imp validMA_bot)) (ProofTerm.Derives.allI vAllF hxBF (fun p hp ↦ ?_)
              ?_)))))))
          · simp only [ProofTerm.freeAssms_impElim, ProofTerm.freeAssms_allElim,
              ProofTerm.freeAssms_boolCases, ProofTerm.freeAssms_avar, List.nil_append,
              List.mem_append, List.mem_singleton] at hp
            rcases hp with rfl | rfl
            · simpa [Btt] using hxTtF
            · simpa [Bff] using hxFfF
          · have hbc := ProofTerm.Derives.allE (ProofTerm.Derives.boolCases
              (Γ := [(3, Bff.substBot .falsehood), (2, Btt.substBot .falsehood),
                (1, Formula.imp (.all .bool (B.substBot .falsehood)) .bot), (0, .all .bool B)])
              hBFma hBFbv hBFnl hBFwt) (t := .fvar x .bool) (by simp) (by simp)
            simp only [Formula.openFormula_imp, ← mkI .tt, ← mkI .ff] at hbc
            rw [Formula.openFormula_of_noLooseBVar vTtF.nl,
              Formula.openFormula_of_noLooseBVar vFfF.nl] at hbc
            exact .impElim (.impElim hbc (pt1 vTtF)) (pt0 vFfF)
      | relevant =>
        simp only [extractDGRIAux, Option.map_eq_some_iff] at hM
        rcases hM with ⟨mBx, hmBx, rfl⟩
        obtain ⟨vAll, vAllF⟩ := mkAllV (mkBma (by simp) (by simp) hwt.1 hmBx)
        obtain ⟨_, vBxF⟩ := mkV dBx hxnl hxwt hmBx
        have pBx := ih .relevant dBx hxnl hxwt hmBx
        have pNil : mBx.freeAssms = [] := ProofTerm.Proves.freeAssms_eq_nil pBx
        simp only [dgriTarget, Formula.substBot_all, ProofTerm.proves_iff]
        refine .impIntro (vAllF.neg.imp validMA_bot)
          (ProofTerm.Derives.allI vAll hxB (fun p hp ↦ ?_) ?_)
        · simp only [ProofTerm.freeAssms_impElim, ProofTerm.freeAssms_impIntro,
            ProofTerm.freeAssms_allElim, ProofTerm.freeAssms_avar, pNil, List.nil_append,
            List.mem_filter, List.mem_append, List.mem_singleton, decide_eq_true_eq] at hp
          rcases hp with ⟨rfl | ⟨rfl | rfl, _⟩, _⟩ <;>
            first | contradiction | (simp [Formula.neg_def, hxBF]; simp [Formula.falsehood_def])
        · exact .impElim pBx.weakening (.impIntro vBxF.neg (.impElim
            (pt1 (vAllF.neg.imp validMA_bot)) (negIntro vAllF (negElim (pt1 vBxF.neg)
              (mkI (.fvar x τ) ▸ ProofTerm.Derives.allE (pt0 vAllF) (by simp) (by simp))))))
      | irrelevant =>
        simp only [extractDGRIAux, Option.map_eq_some_iff] at hM
        rcases hM with ⟨mBx, hmBx, rfl⟩
        obtain ⟨vAll, vAllF⟩ := mkAllV (mkBma (by simp) (by simp) hwt.1 hmBx)
        have pBx := ih .irrelevant dBx hxnl hxwt hmBx
        have pNil : mBx.freeAssms = [] := ProofTerm.Proves.freeAssms_eq_nil pBx
        simp only [dgriTarget, Formula.substBot_all, ProofTerm.proves_iff]
        refine .impIntro vAll (ProofTerm.Derives.allI vAllF hxBF (fun p hp ↦ ?_) ?_)
        · simp only [ProofTerm.freeAssms_impElim, ProofTerm.freeAssms_allElim,
            ProofTerm.freeAssms_avar, pNil, List.nil_append, List.mem_singleton] at hp
          subst hp; simp [hxB]
        · rw [← mkI (.fvar x τ)]
          exact .impElim pBx.weakening
            (ProofTerm.Derives.allE (pt0 vAll) (t := .fvar x τ) (by simp) (by simp))

/-- Combined decision-and-proof extractor for $\mathcal{D}, \mathcal{G}, \mathcal{R}, \mathcal{I}$
(Section 5.1.2): computably decides `A.inDGRI k` (when `A` is locally closed and well-typed) and
synthesizes a closed $\mathsf{MA}^\omega$-proof term `M : ProofTerm` proving the corresponding
property from Lemma 3.5 (`lem:set_props`). -/
def extractDGRI (k : DGRIKind) (A : Formula) : Option ProofTerm :=
  if A.noLooseBVar 0 && A.WellTyped then extractDGRIAux k A else none

/-- Decision-and-proof extractor for definite formulas $\mathcal{D}$ ($D^{\mathbf{F}} \to D$). -/
def extractDefinite (D : Formula) : Option ProofTerm := extractDGRI .definite D
/-- Decision-and-proof extractor for goal formulas $\mathcal{G}$
($G \to (G^{\mathbf{F}} \to \bot) \to \bot$). -/
def extractGoal (G : Formula) : Option ProofTerm := extractDGRI .goal G
/-- Decision-and-proof extractor for relevant formulas $\mathcal{R}$
($(\neg R^{\mathbf{F}} \to \bot) \to R$). -/
def extractRelevant (R : Formula) : Option ProofTerm := extractDGRI .relevant R
/-- Decision-and-proof extractor for irrelevant formulas $\mathcal{I}$ ($I \to I^{\mathbf{F}}$). -/
def extractIrrelevant (I : Formula) : Option ProofTerm := extractDGRI .irrelevant I

/-- Completeness of `extractDGRI`: it returns `some M` if and only if `A.inDGRI k = true` (and `A`
is locally closed and well-typed). -/
theorem extractDGRI_isSome_iff (k : DGRIKind) {A : Formula}
    (hnl : A.noLooseBVar 0 = true) (hwt : A.WellTyped = true) :
    (extractDGRI k A).isSome = true ↔ A.inDGRI k = true := by
  simp only [extractDGRI, hnl, hwt, Bool.and_self, ↓reduceIte]
  exact extractDGRIAux_isSome_iff (depthOf A) k (Nat.le_refl _) hwt

/-- Soundness of `extractDGRI`: whenever `extractDGRI k A = some M`, `M` is a closed
$\mathsf{MA}^\omega$-proof term deriving the Lemma 3.5 formula for `(k, A)`. -/
theorem extractDGRI_sound (k : DGRIKind) {A : Formula} {M : ProofTerm}
    (h : extractDGRI k A = some M) :
    M.Proves .MA (dgriTarget k A) ∧ A.inDGRI k = true := by
  rw [extractDGRI] at h
  split at h
  · next hok =>
    simp only [Bool.and_eq_true] at hok
    exact ⟨extractDGRIAux_proves (depthOf A) k (Nat.le_refl _) hok.1 hok.2 h,
      (extractDGRIAux_isSome_iff (depthOf A) k (Nat.le_refl _) hok.2).mp (by simp [h])⟩
  · cases h

/-- Soundness of `extractDefinite`: returning `some M` certifies $D \in \mathcal{D}$ and
`M.Proves .MA (D^F → D)`. -/
theorem extractDefinite_sound {D : Formula} {M : ProofTerm} (h : extractDefinite D = some M) :
    M.Proves .MA (.imp (D.substBot .falsehood) D) ∧ D.isDefinite = true := by
  simpa [extractDefinite, dgriTarget] using extractDGRI_sound .definite h
/-- Soundness of `extractGoal`: returning `some M` certifies $G \in \mathcal{G}$ and
`M.Proves .MA (G → (G^F → ⊥) → ⊥)`. -/
theorem extractGoal_sound {G : Formula} {M : ProofTerm} (h : extractGoal G = some M) :
    M.Proves .MA (.imp G (.imp (.imp (G.substBot .falsehood) .bot) .bot)) ∧ G.isGoal = true := by
  simpa [extractGoal, dgriTarget] using extractDGRI_sound .goal h
/-- Soundness of `extractRelevant`: returning `some M` certifies $R \in \mathcal{R}$ and
`M.Proves .MA ((¬R^F → ⊥) → R)`. -/
theorem extractRelevant_sound {R : Formula} {M : ProofTerm} (h : extractRelevant R = some M) :
    M.Proves .MA (.imp (.imp (.neg (R.substBot .falsehood)) .bot) R) ∧ R.isRelevant = true := by
  simpa [extractRelevant, dgriTarget] using extractDGRI_sound .relevant h
/-- Soundness of `extractIrrelevant`: returning `some M` certifies $I \in \mathcal{I}$ and
`M.Proves .MA (I → I^F)`. -/
theorem extractIrrelevant_sound {I : Formula} {M : ProofTerm} (h : extractIrrelevant I = some M) :
    M.Proves .MA (.imp I (I.substBot .falsehood)) ∧ I.isIrrelevant = true := by
  simpa [extractIrrelevant, dgriTarget] using extractDGRI_sound .irrelevant h

example : extractDefinite .bot = some .botPlus := by
  simp [extractDefinite, extractDGRI, extractDGRIAux]
example : (extractGoal (.all .bool (.imp (.atom (.bvar 0 .bool)) .bot))).isSome = true := by
  rw [extractGoal, extractDGRI_isSome_iff _ (by simp) (by simp)]
  simp [Formula.inDGRI_goal, Formula.isGoal_all, Formula.isGoal_imp]
example : (extractDefinite ((counterexampleS .nat (.atom (.bvar 0 .nat))).imp
    (counterexampleT .nat (.atom (.bvar 0 .nat))))).isSome = false := by
  have hc := remark_addST_not_definite (t := .bvar 0 .nat) (τ := .nat) (by simp) (by simp)
  rw [extractDefinite, Bool.eq_false_iff, ne_eq, extractDGRI_isSome_iff _
    (by simp [counterexampleS_def, counterexampleT_def, Formula.neg_def, Formula.falsehood_def])
    (by simp [counterexampleS_def, counterexampleT_def, Formula.neg_def, Formula.falsehood_def])]
  simpa [Formula.inDGRI_definite] using hc

end Papers.arxiv_2605_20452
