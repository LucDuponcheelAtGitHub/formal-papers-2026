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

public import Papers.arxiv_2605_20452.Deduction

/-!
# $\bot$-Substitution, Gödel--Gentzen Translation, and Conservativity

Ex-falso quodlibet (Lemma 2.9), $\bot$-substitution invariance (Lemma 2.10), Gödel--Gentzen
negative translation adequacy (Theorem 2.12), negative-formula equivalence (Lemma 2.13), and
$\mathsf{HA}^\omega \to \mathsf{NA}^\omega$ conservativity (Corollary 2.14).

## Main declarations

- `Papers.arxiv_2605_20452.Derives.efq`, `Papers.arxiv_2605_20452.efq`: ex-falso quodlibet
  $\mathsf{XA}^\omega \vdash \mathbf{F} \to A$ (Lemma 2.9).
- `Papers.arxiv_2605_20452.substBot`, `Papers.arxiv_2605_20452.theorem_substBot`:
  $\bot$-substitution invariance (Lemma 2.10).
- `Papers.arxiv_2605_20452.Derives.gg`, `Papers.arxiv_2605_20452.goedel_gentzen`:
  Gödel--Gentzen adequacy $\mathsf{PA}^\omega \vdash A \iff \mathsf{NA}^\omega \vdash
  A^{\neg\neg}$ (Theorem 2.12).
- `Papers.arxiv_2605_20452.gg_iff_of_isNAForm`,
  `Papers.arxiv_2605_20452.theorem_gg_iff_of_isNAForm`: equivalence
  $\mathsf{NA}^\omega \vdash A \leftrightarrow A^{\neg\neg}$ (Lemma 2.13).
- `Papers.arxiv_2605_20452.theorem_NA_of_theorem_HA`: conservativity of $\mathsf{HA}^\omega$
  over $\mathsf{NA}^\omega$ on negative formulas (Corollary 2.14).

## Source correspondence

- `ATrans.tex` (`arXiv:2605.20452v3`, Section 2.2, Lemmas 2.9 and
  2.10; Section 2.3, Definition 2.11, Theorem 2.12, Lemma 2.13, Corollary 2.14).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_20452

/-! ### Ex-Falso Quodlibet and $\bot$-Substitution (Lemmas 2.9 and 2.10) -/

private lemma wellTyped_gg {A : Formula} (hA : A.WellTyped = true) : A.gg.WellTyped = true := by
  induction A with
  | bot => simp
  | atom t =>
    by_cases ht : t = .ff
    · subst ht; rw [← Formula.falsehood_def, Formula.gg_falsehood]
      exact Formula.wellTyped_falsehood
    · rw [Formula.gg_atom_of_ne_ff ht]; simp
  | imp _ _ ihA ihB =>
    simp only [Formula.wellTyped_imp, Bool.and_eq_true] at hA
    simp [ihA hA.1, ihB hA.2]
  | and _ _ ihA ihB =>
    simp only [Formula.wellTyped_and, Bool.and_eq_true] at hA
    simp [ihA hA.1, ihB hA.2]
  | all _ _ ih =>
    simp only [Formula.wellTyped_all, Bool.and_eq_true] at hA
    simp [Formula.bvarHasType_gg hA.1, ih hA.2]
  | or _ _ ihA ihB =>
    simp only [Formula.wellTyped_or, Bool.and_eq_true] at hA
    simp [Formula.weakOr_def, Formula.neg_def, Formula.falsehood_def, ihA hA.1, ihB hA.2]
  | ex _ _ ih =>
    simp only [Formula.wellTyped_ex, Bool.and_eq_true] at hA
    simp [Formula.weakEx_def, Formula.neg_def, Formula.falsehood_def, Formula.bvarHasType_gg hA.1,
      ih hA.2]
private def formulaDepth : Formula → ℕ
  | .bot | .atom _ => 0
  | .imp A B | .and A B | .or A B => max (formulaDepth A) (formulaDepth B) + 1
  | .all _ A | .ex _ A => formulaDepth A + 1
private lemma formulaDepth_openFormula (k : ℕ) (u : Term) (A : Formula) :
    formulaDepth (A.openFormula k u) = formulaDepth A := by
  induction A generalizing k <;> simp_all [formulaDepth]
private lemma dEfq {sys : System} {Γ : List Formula} {A : Formula}
    (h : Derives sys Γ (.imp .falsehood A)) : Derives sys (.falsehood :: Γ) A :=
  .impElim (Derives.dWeak h) ValidSys.ff.assume

/-- **Lemma 2.9 (`lem:efq`)**: Ex-falso quodlibet
$\Gamma \vdash_{\mathsf{XA}^\omega} \mathbf{F} \to A$ holds for every locally closed, well-typed
formula $A$. -/
theorem Derives.efq {sys : System} {Γ : List Formula} {A : Formula}
    (hA : sys.HasFormula A = true) (hnl : A.noLooseBVar 0 = true) (hwt : A.WellTyped = true) :
    Derives sys Γ (.imp .falsehood A) := by
  suffices h : ∀ n : ℕ, ∀ (Γ : List Formula) (A : Formula), formulaDepth A ≤ n →
      sys.HasFormula A = true → A.noLooseBVar 0 = true → A.WellTyped = true →
      Derives sys Γ (.imp .falsehood A) from h (formulaDepth A) Γ A (Nat.le_refl _) hA hnl hwt
  intro n; induction n with
  | zero => intro Γ A hsz hA hnl _; cases A with
    | bot =>
      cases sys with
      | MA => exact .botPlus rfl
      | NA | HA | PA => simp at hA
    | atom t =>
      have ht : t.typeOf = some .bool := by
        cases sys <;> simp only [System.hasFormula_NA, System.hasFormula_MA, System.hasFormula_HA,
          System.hasFormula_PA, Formula.isNAForm_atom, Formula.isMAForm_atom, Formula.isHAForm_atom,
          decide_eq_true_eq] at hA <;> exact hA
      let P : Formula := .imp .falsehood (.atom (.bvar 0 .bool))
      have hP : sys.HasFormula P = true := by
        dsimp only [P]
        have hff : sys.HasFormula .falsehood = true := by cases sys <;> simp
        exact hasFormula_imp_iff.mpr ⟨hff, by cases sys <;> simp⟩
      have hPbv : P.bvarHasType 0 .bool = true := by simp [P, Formula.falsehood_def]
      have hPnl : P.noLooseBVar 1 = true := by simp [P, Formula.falsehood_def]
      have hPwt : P.WellTyped = true := by simp [P]
      have hfx : P.hasFVar (freshVar Γ) .bool = false := by simp [P, Formula.falsehood_def]
      have res := dAllE (.allIntro (A := P) (x := freshVar Γ) hP hPbv hPnl hPwt hfx
        (fun B hB ↦ freshVar_spec hB .bool) (by
          have h1 := dAllE (t := .fvar (freshVar Γ) .bool)
            (Derives.boolCases (sys := sys) (Γ := Γ) (A := P) hP hPbv hPnl hPwt)
            (by simp) (by simp)
          simp only [P, Formula.openFormula_imp, Formula.openFormula_atom, Formula.falsehood_def,
            Term.openTerm_ff, Term.openTerm_tt, Term.openTerm_bvar, ↓reduceIte] at h1 ⊢
          rw [← Formula.falsehood_def, ← Formula.top_def] at h1
          rw [← Formula.falsehood_def]
          exact .impElim (.impElim h1 (ValidSys.ff.impIntro .truth))
            (ValidSys.ff.impIntro (ValidSys.ff.assume (hmem := List.mem_cons_self)))))
        ht (by simpa using hnl)
      simpa only [P, Formula.openFormula_imp, Formula.openFormula_atom, Formula.falsehood_def,
        Term.openTerm_ff, Term.openTerm_bvar, ↓reduceIte] using res
    | _ => simp [formulaDepth] at hsz
  | succ n ih => intro Γ A hsz hA hnl hwt; cases A with
    | bot => exact ih Γ _ (Nat.zero_le _) hA hnl hwt
    | atom _ => exact ih Γ _ (Nat.zero_le _) hA hnl hwt
    | imp B C =>
      simp only [Formula.noLooseBVar_imp, Formula.wellTyped_imp, Bool.and_eq_true] at hnl hwt
      obtain ⟨hB, hC⟩ := hasFormula_imp_iff.mp hA
      exact ValidSys.ff.impIntro (.impIntro hB hnl.1 hwt.1
        (Derives.dWeak (dEfq (ih (B :: Γ) C (by simp [formulaDepth] at hsz; omega) hC hnl.2 hwt.2))
          (fun _ h ↦ by simp_all [or_left_comm])))
    | and B C =>
      simp only [Formula.noLooseBVar_and, Formula.wellTyped_and, Bool.and_eq_true] at hnl hwt
      obtain ⟨hB, hC⟩ := hasFormula_and_iff.mp hA
      exact ValidSys.ff.impIntro (.andIntro
        (dEfq (ih Γ B (by simp [formulaDepth] at hsz; omega) hB hnl.1 hwt.1))
        (dEfq (ih Γ C (by simp [formulaDepth] at hsz; omega) hC hnl.2 hwt.2)))
    | all τ B =>
      simp only [Formula.wellTyped_all, Bool.and_eq_true] at hwt
      simp only [Formula.noLooseBVar_all] at hnl
      have hB := hasFormula_all_iff.mp hA; let x := freshVar (B :: .falsehood :: Γ)
      exact ValidSys.ff.impIntro (.allIntro hB hwt.1 hnl hwt.2 (freshVar_spec List.mem_cons_self τ)
        (fun D hD ↦ freshVar_spec (List.mem_cons_of_mem _ hD) τ) (dEfq (ih Γ _
          (by rw [formulaDepth_openFormula]; simp [formulaDepth] at hsz; omega)
          (System.hasFormula_openFormula (u := .fvar x τ) (by simp) hwt.1 hB)
          (noLooseBVar_openFormula (by simp) hnl) (wellTyped_openFormula (by simp) hwt.2))))
    | or B C =>
      have hsys : sys = .HA ∨ sys = .PA := by
        cases sys <;> simp_all [System.hasFormula_NA, System.hasFormula_MA]
      simp only [Formula.noLooseBVar_or, Formula.wellTyped_or, Bool.and_eq_true] at hnl hwt
      have hBC : sys.HasFormula B = true ∧ sys.HasFormula C = true := by
        rcases hsys with rfl | rfl <;>
          simp only [System.hasFormula_HA, System.hasFormula_PA, Formula.isHAForm_or,
            Bool.and_eq_true] at hA <;> simpa using hA
      exact ValidSys.ff.impIntro (.orIntro0 hsys hBC.2 hnl.2 hwt.2
        (dEfq (ih Γ B (by simp [formulaDepth] at hsz; omega) hBC.1 hnl.1 hwt.1)))
    | ex τ B =>
      have hsys : sys = .HA ∨ sys = .PA := by
        cases sys <;> simp_all [System.hasFormula_NA, System.hasFormula_MA]
      simp only [Formula.wellTyped_ex, Bool.and_eq_true] at hwt
      simp only [Formula.noLooseBVar_ex] at hnl
      have hB : sys.HasFormula B = true := by
        rcases hsys with rfl | rfl <;>
          simpa only [System.hasFormula_HA, System.hasFormula_PA, Formula.isHAForm_ex] using hA
      exact ValidSys.ff.impIntro (.existsIntro hsys (t := .fvar 0 τ) (by simp) (by simp) hB hwt.1
        hnl hwt.2 (dEfq (ih Γ _
          (by rw [formulaDepth_openFormula]; simp [formulaDepth] at hsz; omega)
          (System.hasFormula_openFormula (u := .fvar 0 τ) (by simp) hwt.1 hB)
          (noLooseBVar_openFormula (by simp) hnl) (wellTyped_openFormula (by simp) hwt.2))))

/-- Closed theorem form of **Lemma 2.9 (`lem:efq`)**:
$\mathsf{XA}^\omega \vdash \mathbf{F} \to A$. -/
theorem efq {sys : System} {A : Formula} (hA : sys.HasFormula A = true)
    (hnl : A.noLooseBVar 0 = true) (hwt : A.WellTyped = true) :
    Provable sys (.imp .falsehood A) := (provable_iff _ _).mpr (Derives.efq hA hnl hwt)

private lemma formula_hasFVar_substFormula_ne {x y : ℕ} {τ : Ty} (hxy : x ≠ y) (S : Formula) :
    (S.substFormula x τ (.fvar y τ)).hasFVar x τ = false := by
  suffices ht : ∀ t : Term, (t.substTerm x τ (.fvar y τ)).hasFVar x τ = false by
    induction S <;> simp_all
  intro t; induction t with
  | fvar _ _ =>
    simp only [Term.substTerm_fvar]; split
    · simp [hxy]
    · next h => simp only [Term.hasFVar_fvar, decide_eq_false_iff_not]; exact h
  | _ => simp_all
private lemma formula_substFormula_swap_back {x y : ℕ} {τ : Ty} {S : Formula}
    (hy : S.hasFVar y τ = false) :
    (S.substFormula x τ (.fvar y τ)).substFormula y τ (.fvar x τ) = S := by
  suffices ht : ∀ t : Term, t.hasFVar y τ = false →
      (t.substTerm x τ (.fvar y τ)).substTerm y τ (.fvar x τ) = t by
    induction S <;> simp_all
  intro t hy; induction t with
  | fvar _ _ =>
    simp only [Term.hasFVar_fvar, decide_eq_false_iff_not] at hy; simp only [Term.substTerm_fvar]
    split
    · next h => rcases h with ⟨rfl, rfl⟩; simp
    · next h => simp [hy]
  | _ => simp_all
private lemma formula_substBot_substFormula_of_hasFVar {x : ℕ} {τ : Ty} {u : Term} {S A : Formula}
    (hA : A.hasFVar x τ = false) :
    (A.substBot S).substFormula x τ u = A.substBot (S.substFormula x τ u) := by
  induction A with
  | bot => simp
  | atom t =>
    simp only [Formula.hasFVar_atom] at hA
    simp only [Formula.substBot_atom, Formula.substFormula_atom, Formula.atom.injEq]
    rw [← Term.substEnv_single]
    refine (Term.substEnv_congr fun z σ hz ↦ ?_).trans (Term.substEnv_fvar_eq t)
    have hne : ¬ (x = z ∧ τ = σ) := by rintro ⟨rfl, rfl⟩; rw [hA] at hz; cases hz
    simp [hne]
  | _ => simp_all
private lemma noLooseBVar_substBot {k : ℕ} {S A : Formula}
    (hS : S.noLooseBVar 0 = true) (hA : A.noLooseBVar k = true) :
    (A.substBot S).noLooseBVar k = true := by
  induction A generalizing k with
  | bot => simp only [Formula.substBot_bot]; exact Formula.noLooseBVar_mono (Nat.zero_le k) S hS
  | _ => simp_all
private lemma wellTyped_substBot {S A : Formula}
    (hSnl : S.noLooseBVar 0 = true) (hSwt : S.WellTyped = true) (hA : A.WellTyped = true) :
    (A.substBot S).WellTyped = true := by
  induction A with
  | bot => simp [hSwt]
  | all _ _ ih =>
    simp only [Formula.wellTyped_all, Bool.and_eq_true] at hA
    simp [Formula.bvarHasType_substBot
      (fun _ ↦ formula_bvarHasType_of_noLooseBVar (Nat.zero_le _) hSnl) hA.1, ih hA.2]
  | ex _ _ ih =>
    simp only [Formula.wellTyped_ex, Bool.and_eq_true] at hA
    simp [Formula.bvarHasType_substBot
      (fun _ ↦ formula_bvarHasType_of_noLooseBVar (Nat.zero_le _) hSnl) hA.1, ih hA.2]
  | _ => simp_all

/-- **Lemma 2.10 (`lem:substbot`)**: Substituting any locally closed well-typed formula $S$ in the
language of $\mathsf{XA}^\omega$ for $\bot$ transforms every $\mathsf{MA}^\omega$-derivation of an
$\mathsf{MA}^\omega$-formula $A$ into a valid $\mathsf{XA}^\omega$-derivation. -/
theorem substBot {sys : System} {S : Formula} {Γ : List Formula} {A : Formula}
    (hS : sys.HasFormula S = true) (hSnl : S.noLooseBVar 0 = true)
    (hSwt : S.WellTyped = true) (hA : A.isMAForm = true) (h : Derives .MA Γ A) :
    Derives sys (Γ.map (·.substBot S)) (A.substBot S) := by
  induction h generalizing S with
  | assume _ hnl hwt hmem =>
    exact Derives.assume (System.hasFormula_substBot hS hA)
      (noLooseBVar_substBot hSnl hnl) (wellTyped_substBot hSnl hSwt hwt)
      (List.mem_map_of_mem hmem)
  | truth =>
    simp only [Formula.top_def, Formula.substBot_atom]
    exact Formula.top_def ▸ .truth
  | conv hs hsnl hconv h₁ ih =>
    simp only [Formula.substBot_atom]
    exact .conv hs hsnl hconv (by simpa using ih hS hSnl hSwt (by simpa using h₁.hasFormula))
  | boolCases hA' hbv hnl hwt | natInd hA' hbv hnl hwt | listInd _ hA' hbv hnl hwt =>
    have h1 := System.hasFormula_substBot hS (by simpa using hA')
    have h2 := Formula.bvarHasType_substBot
      (fun _ ↦ formula_bvarHasType_of_noLooseBVar (Nat.zero_le _) hSnl) hbv
    have h3 := noLooseBVar_substBot hSnl hnl; have h4 := wellTyped_substBot hSnl hSwt hwt
    simp only [Formula.substBot_all, Formula.substBot_imp,
      Formula.openFormula_substBot_of_noLooseBVar hSnl,
      Formula.substBVar_substBot 0 _ hSnl]
    first | exact .boolCases h1 h2 h3 h4 | exact .natInd h1 h2 h3 h4 | exact .listInd _ h1 h2 h3 h4
  | andIntro _ _ ihA ihB =>
    simp only [Formula.isMAForm_and, Bool.and_eq_true] at hA
    simp only [Formula.substBot_and]
    exact .andIntro (ihA hS hSnl hSwt hA.1) (ihB hS hSnl hSwt hA.2)
  | andElim0 h₁ ih | andElim1 h₁ ih =>
    have h1 := h₁.hasFormula
    simp only [System.hasFormula_MA, Formula.isMAForm_and, Bool.and_eq_true] at h1
    first | exact .andElim0 (by simpa using ih hS hSnl hSwt (by simp [h1]))
          | exact .andElim1 (by simpa using ih hS hSnl hSwt (by simp [h1]))
  | impIntro hA' hnl hwt _ ihB =>
    simp only [Formula.isMAForm_imp, Bool.and_eq_true] at hA
    simp only [Formula.substBot_imp]
    exact .impIntro (System.hasFormula_substBot hS (by simpa using hA'))
      (noLooseBVar_substBot hSnl hnl) (wellTyped_substBot hSnl hSwt hwt) (ihB hS hSnl hSwt hA.2)
  | impElim h₁ _ ihAB ihA =>
    have h1 := h₁.hasFormula
    simp only [System.hasFormula_MA, Formula.isMAForm_imp, Bool.and_eq_true] at h1
    exact .impElim (by simpa using ihAB hS hSnl hSwt (by simp [h1])) (ihA hS hSnl hSwt h1.1)
  | @allIntro Γ' τ x A' hA' hbv hnl hwt hxA hxΓ _ ih =>
    let y := max x (freshVar (A' :: S :: Γ')) + 1
    have hxy : x ≠ y := by omega
    have hy_ge : freshVar (A' :: S :: Γ') ≤ y := by omega
    have hyA' : A'.hasFVar y τ = false :=
      Formula.hasFVar_of_maxFVar_le (Nat.le_trans (maxFVar_le_freshVar List.mem_cons_self) hy_ge)
    have hyS : S.hasFVar y τ = false := Formula.hasFVar_of_maxFVar_le
      (Nat.le_trans (maxFVar_le_freshVar (List.mem_cons_of_mem _ List.mem_cons_self)) hy_ge)
    have hyΓ : ∀ B ∈ Γ', B.hasFVar y τ = false := fun B hB ↦ Formula.hasFVar_of_maxFVar_le
      (Nat.le_trans (maxFVar_le_freshVar
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hB))) hy_ge)
    let S' := S.substFormula x τ (.fvar y τ)
    have hS'nl : S'.noLooseBVar 0 = true := by
      dsimp only [S']; rw [← Formula.substEnv_single]
      exact Derives.noLooseBVar_substEnv_formula (fun _ _ ↦ by split <;> simp) hSnl
    have hS'wt : S'.WellTyped = true := by
      dsimp only [S']; rw [← Formula.substEnv_single]
      exact Derives.wellTyped_substEnv_formula (fun _ _ ↦ by split <;> simp) hSwt
    have hbodyS' := ih (System.hasFormula_substFormula (by simp) hS) hS'nl hS'wt
      (by simpa using System.hasFormula_openFormula (sys := .MA) (u := .fvar x τ) (by simp) hbv hA')
    rw [Formula.openFormula_substBot_of_noLooseBVar hS'nl] at hbodyS'
    have dall : Derives sys (Γ'.map (·.substBot S')) ((Formula.all τ A').substBot S') := by
      rw [Formula.substBot_all]
      exact .allIntro (System.hasFormula_substBot (System.hasFormula_substFormula (by simp) hS)
          (by simpa using hA'))
        (Formula.bvarHasType_substBot
          (fun _ ↦ formula_bvarHasType_of_noLooseBVar (Nat.zero_le _) hS'nl) hbv)
        (noLooseBVar_substBot hS'nl hnl) (wellTyped_substBot hS'nl hS'wt hwt)
        (Formula.substBot_of_isMAForm_hasFVar hxA (formula_hasFVar_substFormula_ne hxy S))
        (fun B hB ↦ by rcases List.mem_map.mp hB with ⟨C, hC, rfl⟩
                       exact Formula.substBot_of_isMAForm_hasFVar (hxΓ C hC)
                         (formula_hasFVar_substFormula_ne hxy S)) hbodyS'
    have dsub := Derives.substFormula (x := y) (τ := τ) (u := .fvar x τ) (by simp) (by simp) dall
    have hback : S'.substFormula y τ (.fvar x τ) = S := formula_substFormula_swap_back hyS
    have hconcl : ((Formula.all τ A').substBot S').substFormula y τ (.fvar x τ) =
        (Formula.all τ A').substBot S := by
      simp only [Formula.substBot_all, Formula.substFormula_all,
        formula_substBot_substFormula_of_hasFVar hyA', hback]
    have hctx : (Γ'.map (·.substBot S')).map (·.substFormula y τ (.fvar x τ)) =
        Γ'.map (·.substBot S) := by
      rw [List.map_map]; refine List.map_congr_left fun B hB ↦ ?_; simp only [Function.comp_apply]
      rw [formula_substBot_substFormula_of_hasFVar (hyΓ B hB), hback]
    rwa [hconcl, hctx] at dsub
  | @allElim _ τ t A ht htnl _ hall ih =>
    have ih' := ih hS hSnl hSwt (by simpa using hall.hasFormula)
    simp only [Formula.substBot_all] at ih'
    rw [Formula.openFormula_substBot_of_noLooseBVar hSnl]; exact dAllE ih' ht htnl
  | botPlus =>
    simp only [Formula.substBot_imp, Formula.falsehood_def, Formula.substBot_atom,
      Formula.substBot_bot]
    exact Formula.falsehood_def ▸ Derives.efq hS hSnl hSwt
  | orIntro0 h | orIntro1 h | orElim h | existsIntro h | existsElim h =>
    rcases h with h | h <;> cases h
  | lem h => cases h

/-- Closed theorem form of **Lemma 2.10 (`lem:substbot`)**. -/
theorem theorem_substBot {sys : System} {S A : Formula}
    (hS : sys.HasFormula S = true) (hSnl : S.noLooseBVar 0 = true)
    (hSwt : S.WellTyped = true) (hA : A.isMAForm = true) (h : Provable .MA A) :
    Provable sys (A.substBot S) :=
  (provable_iff _ _).mpr (substBot hS hSnl hSwt hA ((provable_iff _ _).mp h))

/-! ### Gödel--Gentzen Translation and Conservativity (Theorem 2.12, Lemma 2.13, Corollary 2.14) -/

private lemma noLooseBVar_gg {k : ℕ} {A : Formula} (hA : A.noLooseBVar k = true) :
    A.gg.noLooseBVar k = true := by
  induction A generalizing k with
  | bot => simp
  | atom t =>
    by_cases ht : t = .ff
    · subst ht; rw [← Formula.falsehood_def, Formula.gg_falsehood]; simp [Formula.falsehood_def]
    · rw [Formula.gg_atom_of_ne_ff ht]; simpa [Formula.neg_def, Formula.falsehood_def] using hA
  | imp _ _ ihA ihB =>
    simp only [Formula.noLooseBVar_imp, Bool.and_eq_true] at hA
    simp [ihA hA.1, ihB hA.2]
  | and _ _ ihA ihB =>
    simp only [Formula.noLooseBVar_and, Bool.and_eq_true] at hA
    simp [ihA hA.1, ihB hA.2]
  | all _ _ ih => simp only [Formula.noLooseBVar_all, Formula.gg_all] at hA ⊢; exact ih hA
  | or _ _ ihA ihB =>
    simp only [Formula.noLooseBVar_or, Bool.and_eq_true] at hA
    simp [Formula.weakOr_def, Formula.neg_def, Formula.falsehood_def, ihA hA.1, ihB hA.2]
  | ex _ _ ih =>
    simp only [Formula.noLooseBVar_ex, Formula.gg_ex] at hA ⊢
    simp [Formula.weakEx_def, Formula.neg_def, Formula.falsehood_def, ih hA]
private lemma ValidSys.of_gg {A : Formula} (hA : A.isHAForm = true) (hnl : A.noLooseBVar 0 = true)
    (hwt : A.WellTyped = true) : ValidSys .NA A.gg :=
  ⟨by simpa using Formula.isNAForm_gg hA, noLooseBVar_gg hnl, wellTyped_gg hwt⟩
private lemma ValidSys.of_open0 {sys : System} {u : Term} {τ : Ty} {A : Formula}
    (hu : u.typeOf = some τ) (hunl : u.noLooseBVar 0 = true) (hbv : A.bvarHasType 0 τ = true)
    (hA : sys.HasFormula A = true) (hnl : A.noLooseBVar 1 = true) (hwt : A.WellTyped = true) :
    ValidSys sys (A.openFormula 0 u) :=
  ⟨System.hasFormula_openFormula hu hbv hA, noLooseBVar_openFormula hunl hnl,
    wellTyped_openFormula hunl hwt⟩
private lemma ValidSys.all_neg {sys : System} {τ : Ty} {A : Formula} (hA : sys.HasFormula A = true)
    (hbv : A.bvarHasType 0 τ = true) (hnl : A.noLooseBVar 1 = true) (hwt : A.WellTyped = true) :
    ValidSys sys (.all τ (.neg A)) := by
  have hneg : sys.HasFormula A.neg = true := by
    rw [Formula.neg_def]; exact hasFormula_imp_iff.mpr ⟨hA, by cases sys <;> simp⟩
  exact ValidSys.all hneg
    (by simp [Formula.neg_def, Formula.falsehood_def, hbv])
    (by simp [Formula.neg_def, Formula.falsehood_def, hnl])
    (by simp [Formula.neg_def, Formula.falsehood_def, hwt])
private lemma ValidSys.allIntro_fresh {sys : System} {Γ : List Formula} {τ : Ty} {A : Formula}
    (hA : sys.HasFormula A = true) (hbv : A.bvarHasType 0 τ = true) (hnl : A.noLooseBVar 1 = true)
    (hwt : A.WellTyped = true)
    (h : ∀ x : ℕ, x = freshVar (A :: Γ) → Derives sys Γ (A.openFormula 0 (.fvar x τ))) :
    Derives sys Γ (.all τ A) :=
  let x := freshVar (A :: Γ)
  .allIntro hA hbv hnl hwt (freshVar_spec List.mem_cons_self τ)
    (fun _ hD ↦ freshVar_spec (List.mem_cons_of_mem _ hD) τ) (h x rfl)
private lemma ValidSys.neg_impIntro {sys : System} {Γ : List Formula} {P : Formula}
    (vP : ValidSys sys P) (h : Derives sys (P :: Γ) .falsehood) : Derives sys Γ (.neg P) := by
  rw [Formula.neg_def]; exact vP.impIntro h
private lemma ValidSys.neg_elim {sys : System} {Γ : List Formula} {P : Formula}
    (h1 : Derives sys Γ (.neg P)) (h2 : Derives sys Γ P) : Derives sys Γ .falsehood := by
  rw [Formula.neg_def] at h1; exact .impElim h1 h2
private lemma ValidSys.imp_neg_neg {sys : System} {Γ : List Formula} {P : Formula}
    (vP : ValidSys sys P) : Derives sys Γ (.imp P (.neg (.neg P))) :=
  vP.impIntro (vP.neg.neg_impIntro (ValidSys.neg_elim (vP.neg.assume (hmem := List.mem_cons_self))
    (vP.assume (hmem := List.mem_cons_of_mem _ List.mem_cons_self))))
private lemma ValidSys.ff_dne {sys : System} {Γ : List Formula} :
    Derives sys Γ (.imp (.neg (.neg .falsehood)) .falsehood) :=
  ValidSys.ff.neg.neg.impIntro (ValidSys.neg_elim
    (ValidSys.ff.neg.neg.assume (hmem := List.mem_cons_self))
    (ValidSys.ff.neg_impIntro (ValidSys.ff.assume (hmem := List.mem_cons_self))))
private lemma triple_neg_elim {sys : System} {Γ : List Formula} {P : Formula}
    (vP : ValidSys sys P) : Derives sys Γ (.imp (.neg (.neg (.neg P))) (.neg P)) :=
  vP.neg.neg.neg.impIntro (vP.neg_impIntro (ValidSys.neg_elim
    (vP.neg.neg.neg.assume (hmem := List.mem_cons_of_mem _ List.mem_cons_self))
    (vP.neg.neg_impIntro (ValidSys.neg_elim (vP.neg.assume (hmem := List.mem_cons_self))
      (vP.assume (hmem := List.mem_cons_of_mem _ List.mem_cons_self))))))
private lemma dNegNeg_elim_of {sys : System} {Γ : List Formula} {P Q : Formula}
    (vP : ValidSys sys P) (vQ : ValidSys sys Q)
    (hdne : Derives sys (P.neg.neg :: Γ) (.imp (.neg (.neg Q)) Q))
    (hPQ : Derives sys (P :: Q.neg :: P.neg.neg :: Γ) Q) :
    Derives sys Γ (.imp (.neg (.neg P)) Q) :=
  vP.neg.neg.impIntro (.impElim hdne (vQ.neg.neg_impIntro (ValidSys.neg_elim
    (vP.neg.neg.assume (hmem := List.mem_cons_of_mem _ List.mem_cons_self))
    (vP.neg_impIntro (ValidSys.neg_elim
      (vQ.neg.assume (hmem := List.mem_cons_of_mem _ List.mem_cons_self)) hPQ)))))
private lemma gg_dne {Γ : List Formula} {A : Formula}
    (hA : A.isHAForm = true) (hnl : A.noLooseBVar 0 = true) (hwt : A.WellTyped = true) :
    Derives .NA Γ (.imp (.neg (.neg A.gg)) A.gg) := by
  suffices h : ∀ n : ℕ, ∀ (Γ : List Formula) (A : Formula), formulaDepth A ≤ n →
      A.isHAForm = true → A.noLooseBVar 0 = true → A.WellTyped = true →
      Derives .NA Γ (.imp (.neg (.neg A.gg)) A.gg) from
    h (formulaDepth A) Γ A (Nat.le_refl _) hA hnl hwt
  intro n; induction n with
  | zero => intro Γ A hsz hA hnl _; cases A with
    | bot => simp at hA
    | atom t =>
      by_cases ht : t = .ff
      · subst ht; rw [← Formula.falsehood_def, Formula.gg_falsehood]; exact ValidSys.ff_dne
      · rw [Formula.gg_atom_of_ne_ff ht]
        exact triple_neg_elim (⟨by simpa using hA, hnl, by simp⟩ : ValidSys .NA (.atom t)).neg
    | _ => simp [formulaDepth] at hsz
  | succ n ih => intro Γ A hsz hA hnl hwt; cases A with
    | bot => exact ih Γ _ (Nat.zero_le _) hA hnl hwt
    | atom _ => exact ih Γ _ (Nat.zero_le _) hA hnl hwt
    | imp B C =>
      simp only [Formula.isHAForm_imp, Formula.noLooseBVar_imp, Formula.wellTyped_imp,
        Bool.and_eq_true] at hA hnl hwt
      have vB := ValidSys.of_gg hA.1 hnl.1 hwt.1; have vC := ValidSys.of_gg hA.2 hnl.2 hwt.2
      rw [Formula.gg_imp]
      exact (vB.imp vC).neg.neg.impIntro (vB.impIntro (.impElim (dNegNeg_elim_of (vB.imp vC) vC
        (ih _ C (by simp [formulaDepth] at hsz; omega) hA.2 hnl.2 hwt.2)
        (.impElim ((vB.imp vC).assume (hmem := by simp)) (vB.assume (hmem := by simp))))
        ((vB.imp vC).neg.neg.assume (hmem := by simp))))
    | and B C =>
      simp only [Formula.isHAForm_and, Formula.noLooseBVar_and, Formula.wellTyped_and,
        Bool.and_eq_true] at hA hnl hwt
      have vB := ValidSys.of_gg hA.1 hnl.1 hwt.1; have vC := ValidSys.of_gg hA.2 hnl.2 hwt.2
      rw [Formula.gg_and]
      exact (vB.and vC).neg.neg.impIntro (.andIntro
        (.impElim (dNegNeg_elim_of (vB.and vC) vB
          (ih _ B (by simp [formulaDepth] at hsz; omega) hA.1 hnl.1 hwt.1)
          (.andElim0 ((vB.and vC).assume (hmem := by simp))))
          ((vB.and vC).neg.neg.assume (hmem := by simp)))
        (.impElim (dNegNeg_elim_of (vB.and vC) vC
          (ih _ C (by simp [formulaDepth] at hsz; omega) hA.2 hnl.2 hwt.2)
          (.andElim1 ((vB.and vC).assume (hmem := by simp))))
          ((vB.and vC).neg.neg.assume (hmem := by simp))))
    | all τ B =>
      simp only [Formula.isHAForm_all, Formula.noLooseBVar_all, Formula.wellTyped_all,
        Bool.and_eq_true] at hA hnl hwt
      have hBg : System.NA.HasFormula B.gg = true := by simpa using Formula.isNAForm_gg hA
      have hbv' := Formula.bvarHasType_gg hwt.1
      have hBnl := noLooseBVar_gg (k := 1) hnl; have hBwt := wellTyped_gg hwt.2
      have vAll := ValidSys.all (sys := .NA) hBg hbv' hBnl hBwt
      rw [Formula.gg_all]
      refine vAll.neg.neg.impIntro (ValidSys.allIntro_fresh hBg hbv' hBnl hBwt fun x _ ↦ ?_)
      have hBx : (B.openFormula 0 (.fvar x τ)).isHAForm = true := by
        simpa using System.hasFormula_openFormula (sys := .HA) (u := .fvar x τ) (by simp)
          hwt.1 (by simpa using hA)
      have ihx := ih ((Formula.all τ B.gg).neg.neg :: Γ) (B.openFormula 0 (.fvar x τ))
        (by rw [formulaDepth_openFormula]; simp [formulaDepth] at hsz; omega)
        hBx (noLooseBVar_openFormula (by simp) hnl)
        (wellTyped_openFormula (u := .fvar x τ) (by simp) hwt.2)
      rw [Formula.openFormula_fvar_gg] at ihx
      exact .impElim (dNegNeg_elim_of vAll
        (ValidSys.of_open0 (sys := .NA) (u := .fvar x τ) (by simp) (by simp) hbv' hBg hBnl hBwt)
        (Derives.dWeak ihx) (dAllE (t := .fvar x τ) (vAll.assume (hmem := by simp))))
        vAll.neg.neg.assume
    | or B C =>
      simp only [Formula.isHAForm_or, Formula.noLooseBVar_or, Formula.wellTyped_or,
        Bool.and_eq_true] at hA hnl hwt
      rw [Formula.gg_or, Formula.weakOr_def]
      exact triple_neg_elim
        ((ValidSys.of_gg hA.1 hnl.1 hwt.1).neg.and (ValidSys.of_gg hA.2 hnl.2 hwt.2).neg)
    | ex τ B =>
      simp only [Formula.isHAForm_ex, Formula.noLooseBVar_ex, Formula.wellTyped_ex,
        Bool.and_eq_true] at hA hnl hwt
      rw [Formula.gg_ex, Formula.weakEx_def]
      exact triple_neg_elim (ValidSys.all_neg (by simpa using Formula.isNAForm_gg hA)
        (Formula.bvarHasType_gg hwt.1) (noLooseBVar_gg (k := 1) hnl) (wellTyped_gg hwt.2))
private lemma hasFVar_substFormula_of_false {x y : ℕ} {τ σ : Ty} {u : Term} {A : Formula}
    (hA : A.hasFVar y σ = false) (hu : u.hasFVar y σ = false) :
    (A.substFormula x τ u).hasFVar y σ = false := by
  suffices ht : ∀ t : Term, t.hasFVar y σ = false → (t.substTerm x τ u).hasFVar y σ = false by
    induction A <;> simp_all
  intro t ht; induction t with
  | fvar _ _ =>
    simp only [Term.substTerm_fvar]; split
    · exact hu
    · exact ht
  | _ => simp_all
private lemma openFormula0_substFormula_comm {x y : ℕ} {τ σ : Ty} {u : Term}
    (hunl : u.noLooseBVar 0 = true) (hxy : y ≠ x) (A : Formula) :
    (A.substFormula x τ u).openFormula 0 (.fvar y σ) =
      (A.openFormula 0 (.fvar y σ)).substFormula x τ u := by
  let env : ℕ → Ty → Term := fun z ρ ↦ if x = z ∧ τ = ρ then u else .fvar z ρ
  have heq : (Term.fvar y σ).substEnv env = .fvar y σ := by simp [env, hxy.symm]
  rw [← Formula.substBVar_eq_openFormula (by simp), ← Formula.substBVar_eq_openFormula (by simp),
    ← Formula.substEnv_single, ← Formula.substEnv_single,
    Formula.substEnv_substBVar (fun _ _ ↦ by
      change Term.noLooseBVar 0 (if _ then u else Term.fvar _ _) = true
      split
      · exact hunl
      · simp),
    heq]
private lemma substFormula_gg_iff {Γ : List Formula} {x : ℕ} {τ : Ty} {u : Term}
    (hu : u.typeOf = some τ) (hunl : u.noLooseBVar 0 = true)
    {A : Formula} (hA : A.isHAForm = true) (hnl : A.noLooseBVar 0 = true)
    (hwt : A.WellTyped = true) :
    Derives .NA Γ (.iff (A.substFormula x τ u).gg (A.gg.substFormula x τ u)) := by
  suffices h : ∀ n : ℕ, ∀ {Γ' A}, formulaDepth A ≤ n → A.isHAForm = true →
      A.noLooseBVar 0 = true → A.WellTyped = true →
      Derives .NA Γ' (.iff (A.substFormula x τ u).gg (A.gg.substFormula x τ u)) from
    h (formulaDepth A) (Nat.le_refl _) hA hnl hwt
  intro n; induction n with
  | zero => intro Γ' A hsz hA hnl _; cases A with
    | bot => simp at hA
    | atom t =>
      have ht : t.typeOf = some .bool := by simpa using hA
      have hnl_t : t.noLooseBVar 0 = true := by simpa using hnl
      let env : ℕ → Ty → Term := fun y σ ↦ if x = y ∧ τ = σ then u else .fvar y σ
      have htu : (t.substTerm x τ u).typeOf = some .bool := by
        have hty : ∀ y σ, (env y σ).typeOf = some σ := fun y σ ↦ by
          simp only [env]; split
          · next heq => exact heq.2 ▸ hu
          · simp
        rw [← Term.substEnv_single, Term.typeOf_substEnv hty t, ht]
      have htunl : (t.substTerm x τ u).noLooseBVar 0 = true := by
        have hne : ∀ y σ, (env y σ).noLooseBVar 0 = true := fun y σ ↦ by
          simp only [env]; split
          · exact hunl
          · simp
        rw [← Term.substEnv_single]
        exact Term.noLooseBVar_substEnv hne hnl_t
      by_cases h1 : t = .ff
      · subst h1
        rw [← Formula.falsehood_def, Formula.gg_falsehood]
        simp only [Formula.falsehood_def, Formula.substFormula_atom, Term.substTerm_ff]
        rw [← Formula.falsehood_def, Formula.gg_falsehood]
        exact ValidSys.ff.iff_refl
      · rw [Formula.gg_atom_of_ne_ff h1]
        by_cases h2 : t.substTerm x τ u = .ff
        · simp only [Formula.substFormula_atom, h2]
          rw [← Formula.falsehood_def, Formula.gg_falsehood]
          simp only [Formula.neg_def, Formula.falsehood_def, Formula.substFormula_imp,
            Formula.substFormula_atom, Term.substTerm_ff, h2]
          rw [← Formula.falsehood_def]
          have hdne := ValidSys.ff_dne (sys := .NA) (Γ := Γ')
          rw [Formula.neg_def, Formula.neg_def] at hdne
          have himp := ValidSys.ff.imp_neg_neg (sys := .NA) (Γ := Γ')
          rw [Formula.neg_def, Formula.neg_def] at himp
          exact Derives.iff_intro himp hdne
        · rw [Formula.substFormula_atom, Formula.gg_atom_of_ne_ff h2]
          simp only [Formula.neg_def, Formula.falsehood_def, Formula.substFormula_imp,
            Formula.substFormula_atom, Term.substTerm_ff]
          have hrefl := (⟨by simp [htu], by simpa using htunl, by simp⟩ :
            ValidSys .NA (.atom (t.substTerm x τ u))).neg.neg.iff_refl (Γ := Γ')
          simpa only [Formula.neg_def, Formula.falsehood_def] using hrefl
    | _ => simp [formulaDepth] at hsz
  | succ n ih => intro Γ' A hsz hA hnl hwt; cases A with
    | bot => exact ih (Nat.zero_le _) hA hnl hwt
    | atom _ => exact ih (Nat.zero_le _) hA hnl hwt
    | imp B C =>
      simp only [Formula.isHAForm_imp, Formula.noLooseBVar_imp, Formula.wellTyped_imp,
        Bool.and_eq_true] at hA hnl hwt
      have hB := ih (Γ' := Γ') (by simp [formulaDepth] at hsz; omega) hA.1 hnl.1 hwt.1
      have hC := ih (Γ' := Γ') (by simp [formulaDepth] at hsz; omega) hA.2 hnl.2 hwt.2
      simp only [Formula.substFormula_imp, Formula.gg_imp]
      exact Derives.imp_cong hB hC
    | and B C =>
      simp only [Formula.isHAForm_and, Formula.noLooseBVar_and, Formula.wellTyped_and,
        Bool.and_eq_true] at hA hnl hwt
      have hB := ih (Γ' := Γ') (by simp [formulaDepth] at hsz; omega) hA.1 hnl.1 hwt.1
      have hC := ih (Γ' := Γ') (by simp [formulaDepth] at hsz; omega) hA.2 hnl.2 hwt.2
      simp only [Formula.substFormula_and, Formula.gg_and]
      exact Derives.and_cong hB hC
    | or B C =>
      simp only [Formula.isHAForm_or, Formula.noLooseBVar_or, Formula.wellTyped_or,
        Bool.and_eq_true] at hA hnl hwt
      have hB := ih (Γ' := Γ') (by simp [formulaDepth] at hsz; omega) hA.1 hnl.1 hwt.1
      have hC := ih (Γ' := Γ') (by simp [formulaDepth] at hsz; omega) hA.2 hnl.2 hwt.2
      simp only [Formula.substFormula_or, Formula.gg_or, Formula.weakOr_def, Formula.neg_def,
        Formula.falsehood_def, Formula.substFormula_imp, Formula.substFormula_and,
        Formula.substFormula_atom, Term.substTerm_ff]
      have hff := ValidSys.ff.iff_refl (sys := .NA) (Γ := Γ')
      rw [Formula.falsehood_def] at hff
      exact Derives.imp_cong (Derives.and_cong (Derives.imp_cong hB hff)
        (Derives.imp_cong hC hff)) hff
    | all σ B | ex σ B =>
      simp only [Formula.isHAForm_all, Formula.isHAForm_ex, Formula.noLooseBVar_all,
        Formula.noLooseBVar_ex, Formula.wellTyped_all, Formula.wellTyped_ex,
        Bool.and_eq_true] at hA hnl hwt
      let y := max x (freshVar (B :: .atom u :: Γ')) + 1
      have hxy : y ≠ x := by omega
      have hy_ge : freshVar (B :: .atom u :: Γ') ≤ y := by omega
      have hyB : B.hasFVar y σ = false := Formula.hasFVar_of_maxFVar_le
        (Nat.le_trans (maxFVar_le_freshVar List.mem_cons_self) hy_ge)
      have hyu : u.hasFVar y σ = false := by
        simpa only [Formula.hasFVar_atom] using (Formula.hasFVar_of_maxFVar_le
          (Nat.le_trans (maxFVar_le_freshVar (List.mem_cons_of_mem _ List.mem_cons_self)) hy_ge) :
          (Formula.atom u).hasFVar y σ = false)
      have hyΓ : ∀ C ∈ Γ', C.hasFVar y σ = false := fun C hC ↦ Formula.hasFVar_of_maxFVar_le
        (Nat.le_trans (maxFVar_le_freshVar (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hC)))
          hy_ge)
      have hByHA : (B.openFormula 0 (.fvar y σ)).isHAForm = true := by
        simpa using System.hasFormula_openFormula (sys := .HA) (u := .fvar y σ) (by simp) hwt.1
          (by simpa using hA)
      have ihy := ih (Γ' := Γ') (A := B.openFormula 0 (.fvar y σ))
        (by rw [formulaDepth_openFormula]; simp [formulaDepth] at hsz; omega)
        hByHA (noLooseBVar_openFormula (by simp) hnl)
        (wellTyped_openFormula (u := .fvar y σ) (by simp) hwt.2)
      have ihy' : Derives .NA Γ'
          (.iff ((B.substFormula x τ u).gg.openFormula 0 (.fvar y σ))
            ((B.gg.substFormula x τ u).openFormula 0 (.fvar y σ))) := by
        rw [← Formula.openFormula_fvar_gg, openFormula0_substFormula_comm hunl hxy B,
          openFormula0_substFormula_comm hunl hxy B.gg, ← Formula.openFormula_fvar_gg]
        exact ihy
      have hs1 : System.NA.HasFormula (B.substFormula x τ u).gg = true := by
        simpa using Formula.isNAForm_gg (Formula.isHAForm_substFormula hu hA)
      have hs2 : System.NA.HasFormula (B.gg.substFormula x τ u) = true := by
        simpa using Formula.isNAForm_substFormula hu (Formula.isNAForm_gg hA)
      have hbv1 : (B.substFormula x τ u).gg.bvarHasType 0 σ = true := Formula.bvarHasType_gg (by
        rw [← Formula.substEnv_single]
        exact bvarHasType_substEnv_formula (fun _ _ ↦ by split <;> simp [hunl]) hwt.1)
      have hbv2 : (B.gg.substFormula x τ u).bvarHasType 0 σ = true := by
        rw [← Formula.substEnv_single]
        exact bvarHasType_substEnv_formula (fun _ _ ↦ by split <;> simp [hunl])
          (Formula.bvarHasType_gg hwt.1)
      have hnl1 : (B.substFormula x τ u).gg.noLooseBVar 1 = true := noLooseBVar_gg (k := 1) (by
        rw [← Formula.substEnv_single]
        exact Derives.noLooseBVar_substEnv_formula (fun _ _ ↦ by split <;> simp [hunl]) hnl)
      have hnl2 : (B.gg.substFormula x τ u).noLooseBVar 1 = true := by
        rw [← Formula.substEnv_single]
        exact Derives.noLooseBVar_substEnv_formula
          (fun _ _ ↦ by split <;> simp [hunl]) (noLooseBVar_gg (k := 1) hnl)
      have hwt1 : (B.substFormula x τ u).gg.WellTyped = true := wellTyped_gg (by
        rw [← Formula.substEnv_single]
        exact Derives.wellTyped_substEnv_formula (fun _ _ ↦ by split <;> simp [hunl]) hwt.2)
      have hwt2 : (B.gg.substFormula x τ u).WellTyped = true := by
        rw [← Formula.substEnv_single]
        exact Derives.wellTyped_substEnv_formula
          (fun _ _ ↦ by split <;> simp [hunl]) (wellTyped_gg hwt.2)
      have hfv1 : (B.substFormula x τ u).gg.hasFVar y σ = false := by
        rw [Formula.hasFVar_gg]; exact hasFVar_substFormula_of_false hyB hyu
      have hfv2 : (B.gg.substFormula x τ u).hasFVar y σ = false :=
        hasFVar_substFormula_of_false (by rwa [Formula.hasFVar_gg]) hyu
      first
      | exact by
          simp only [Formula.substFormula_all, Formula.gg_all]
          exact Derives.all_cong hs1 hs2 hbv1 hbv2 hnl1 hnl2 hwt1 hwt2 hfv1 hfv2 hyΓ ihy'
      | exact by
          have hff := ValidSys.ff.iff_refl (sys := .NA) (Γ := Γ')
          rw [Formula.falsehood_def] at hff
          simp only [Formula.substFormula_ex, Formula.gg_ex, Formula.weakEx_def, Formula.neg_def,
            Formula.falsehood_def, Formula.substFormula_imp, Formula.substFormula_all,
            Formula.substFormula_atom, Term.substTerm_ff]
          refine Derives.imp_cong (Derives.all_cong
            (hasFormula_imp_iff.mpr ⟨hs1, by simp⟩)
            (hasFormula_imp_iff.mpr ⟨hs2, by simp⟩)
            (by simpa [Formula.neg_def] using hbv1)
            (by simpa [Formula.neg_def] using hbv2)
            (by simpa [Formula.neg_def] using hnl1)
            (by simpa [Formula.neg_def] using hnl2)
            (by simpa [Formula.neg_def] using hwt1)
            (by simpa [Formula.neg_def] using hwt2)
            (by simpa [Formula.neg_def] using hfv1)
            (by simpa [Formula.neg_def] using hfv2)
            hyΓ ?_) hff
          simp only [Formula.openFormula_imp, Formula.openFormula_atom, Term.openTerm_ff]
          exact Derives.imp_cong ihy' hff
private lemma openFormula0_gg_iff {Γ : List Formula} {u : Term} {τu : Ty} {A : Formula}
    (hu : u.typeOf = some τu) (hunl : u.noLooseBVar 0 = true)
    (hbv : A.bvarHasType 0 τu = true) (hA : A.isHAForm = true)
    (hnl : A.noLooseBVar 1 = true) (hwt : A.WellTyped = true) :
    Derives .NA Γ (.iff (A.openFormula 0 u).gg (A.gg.openFormula 0 u)) := by
  let x := freshVar (A :: Γ)
  have hxA : A.hasFVar x τu = false := freshVar_spec List.mem_cons_self τu
  have hopen : ∀ {B : Formula}, B.hasFVar x τu = false →
      (B.openFormula 0 (.fvar x τu)).substFormula x τu u = B.openFormula 0 u := fun hxB ↦ by
    have heq : (fun y σ ↦ if x = y ∧ τu = σ then u else Term.fvar y σ) =
        (fun y σ ↦ if y = x ∧ σ = τu then u else Term.fvar y σ) :=
      funext fun y ↦ funext fun σ ↦ by simp [eq_comm]
    rw [← Formula.substEnv_single, heq,
      Formula.substEnv_openFormula_fvar (env := Term.fvar) (fun _ _ ↦ by simp) hxB,
      Formula.substEnv_fvar_eq]
  have hAxHA : (A.openFormula 0 (.fvar x τu)).isHAForm = true := by
    simpa using System.hasFormula_openFormula (sys := .HA) (u := .fvar x τu) (by simp) hbv
      (by simpa using hA)
  have hsub := substFormula_gg_iff (Γ := Γ) (x := x) (τ := τu) hu hunl hAxHA
    (noLooseBVar_openFormula (by simp) hnl) (wellTyped_openFormula (u := .fvar x τu) (by simp) hwt)
  rwa [Formula.openFormula_fvar_gg, hopen hxA,
    hopen (by rw [Formula.hasFVar_gg]; exact hxA)] at hsub
private lemma gg_ind_step {Γ : List Formula} {τ : Ty} {B0 B0' Step Step' A : Formula}
    (vB0 : ValidSys .NA B0) (vStep : ValidSys .NA Step) (hAg : System.NA.HasFormula A = true)
    (hbv : A.bvarHasType 0 τ = true) (hAnl : A.noLooseBVar 1 = true) (hAwt : A.WellTyped = true)
    (hB0' : B0'.noLooseBVar 0 = true) (hStep' : Step'.noLooseBVar 0 = true)
    (h0 : Derives .NA Γ (.imp B0 B0')) (h1 : Derives .NA Γ (.imp Step Step'))
    (hind : Derives .NA Γ (.all τ (.imp B0' (.imp Step' A)))) :
    Derives .NA Γ (.all τ (B0.imp (Step.imp A))) := by
  refine ValidSys.allIntro_fresh
    (hasFormula_imp_iff.mpr ⟨vB0.has, hasFormula_imp_iff.mpr ⟨vStep.has, hAg⟩⟩)
    (by simp [formula_bvarHasType_of_noLooseBVar (Nat.le_refl _) vB0.nl,
          formula_bvarHasType_of_noLooseBVar (Nat.le_refl _) vStep.nl, hbv])
    (by simp [Formula.noLooseBVar_mono (Nat.zero_le 1) _ vB0.nl,
          Formula.noLooseBVar_mono (Nat.zero_le 1) _ vStep.nl, hAnl])
    (by simp [vB0.wt, vStep.wt, hAwt]) fun x _ ↦ ?_
  rw [Formula.openFormula_imp, Formula.openFormula_imp,
    Formula.openFormula_of_noLooseBVar vB0.nl, Formula.openFormula_of_noLooseBVar vStep.nl]
  have hall := dAllE (t := .fvar x τ) hind
  rw [Formula.openFormula_imp, Formula.openFormula_imp,
    Formula.openFormula_of_noLooseBVar hB0', Formula.openFormula_of_noLooseBVar hStep'] at hall
  exact vB0.impIntro (vStep.impIntro (.impElim (.impElim (Derives.dWeak hall)
    (.impElim (Derives.dWeak h0) vB0.assume)) (.impElim (Derives.dWeak h1) vStep.assume)))

/-- **Theorem 2.12 (`thm:goedelgentzen`, forward direction)**: Every $\mathsf{PA}^\omega$-derivation
translates under the Gödel--Gentzen negative translation to an $\mathsf{NA}^\omega$-derivation. -/
theorem Derives.gg {Γ : List Formula} {A : Formula} (h : Derives .PA Γ A) :
    Derives .NA (Γ.map Formula.gg) A.gg := by
  induction h with
  | assume hA hnl hwt hmem =>
    exact Derives.assume (sys := .NA) (by simpa using Formula.isNAForm_gg (by simpa using hA))
      (noLooseBVar_gg hnl) (wellTyped_gg hwt) (List.mem_map_of_mem hmem)
  | truth =>
    have vt : ValidSys .NA .top := ⟨by simp, by simp [Formula.top_def], by simp⟩
    simp only [Formula.gg_top]
    exact vt.neg.neg_impIntro
      (ValidSys.neg_elim (vt.neg.assume (hmem := List.mem_cons_self)) .truth)
  | @conv _ t s hs hsnl hconv h₁ ih =>
    have htnl := h₁.noLooseBVar; by_cases ht : t = .ff
    · rw [ht] at ih; simp only [Formula.gg_atom_ff] at ih
      exact .impElim (Derives.efq (by simpa using Formula.isNAForm_gg (by simp [hs]))
        (noLooseBVar_gg (by simpa using hsnl)) (wellTyped_gg (by simp))) ih
    · rw [Formula.gg_atom_of_ne_ff ht] at ih
      have vt : ValidSys .NA (.atom t) := ⟨by simpa using h₁.hasFormula, htnl, by simp⟩
      by_cases hsff : s = .ff
      · rw [hsff] at hconv ⊢; simp only [Formula.gg_atom_ff]
        exact .impElim (dNegNeg_elim_of vt ValidSys.ff ValidSys.ff_dne (by
          rw [Formula.falsehood_def]
          exact .conv (t := t) (s := .ff) (by simp) (by simp) hconv
            (vt.assume (hmem := List.mem_cons_self)))) ih
      · rw [Formula.gg_atom_of_ne_ff hsff]
        have vs : ValidSys .NA (.atom s) := ⟨by simp [hs], by simpa using hsnl, by simp⟩
        exact .impElim (dNegNeg_elim_of vt vs.neg.neg (triple_neg_elim vs.neg)
          (.impElim vs.imp_neg_neg (.conv (t := t) (s := s) hs hsnl hconv
            (vt.assume (hmem := List.mem_cons_self))))) ih
  | @boolCases Γ' A hA hbv hnl hwt =>
    have hAg : System.NA.HasFormula A.gg = true := by
      simpa using Formula.isNAForm_gg (by simpa using hA)
    have hbv' := Formula.bvarHasType_gg hbv
    have hAnl := noLooseBVar_gg (k := 1) hnl; have hAwt := wellTyped_gg hwt
    have hAtt : (A.openFormula 0 .tt).isHAForm = true := by
      simpa using System.hasFormula_openFormula (sys := .PA) (u := .tt) (by simp) hbv hA
    have hAff : (A.openFormula 0 .ff).isHAForm = true := by
      simpa using System.hasFormula_openFormula (sys := .PA) (u := .ff) (by simp) hbv hA
    have vB0 := ValidSys.of_gg hAtt (noLooseBVar_openFormula (by simp) hnl)
      (wellTyped_openFormula (by simp) hwt)
    have vB1 := ValidSys.of_gg hAff (noLooseBVar_openFormula (by simp) hnl)
      (wellTyped_openFormula (by simp) hwt)
    rw [Formula.gg_all, Formula.gg_imp, Formula.gg_imp]
    exact gg_ind_step vB0 vB1 hAg hbv' hAnl hAwt
      (noLooseBVar_openFormula (by simp) hAnl) (noLooseBVar_openFormula (by simp) hAnl)
      (Derives.iff_mp (openFormula0_gg_iff (u := .tt) (τu := .bool) (by simp) (by simp)
        hbv (by simpa using hA) hnl hwt))
      (Derives.iff_mp (openFormula0_gg_iff (u := .ff) (τu := .bool) (by simp) (by simp)
        hbv (by simpa using hA) hnl hwt))
      (Derives.boolCases (sys := .NA) hAg hbv' hAnl hAwt)
  | @natInd Γ' A hA hbv hnl hwt =>
    have hAg : System.NA.HasFormula A.gg = true := by
      simpa using Formula.isNAForm_gg (by simpa using hA)
    have hbv' := Formula.bvarHasType_gg hbv
    have hAnl := noLooseBVar_gg (k := 1) hnl; have hAwt := wellTyped_gg hwt
    let uS : Term := .app .succ (.bvar 0 .nat)
    have hA0 : (A.openFormula 0 .zero).isHAForm = true := by
      simpa using System.hasFormula_openFormula (sys := .PA) (u := .zero) (by simp) hbv hA
    have vB0 := ValidSys.of_gg hA0 (noLooseBVar_openFormula (by simp) hnl)
      (wellTyped_openFormula (by simp) hwt)
    let StepHA := Formula.all .nat (.imp A (A.substBVar 0 uS))
    have hStepS := System.hasFormula_substBVar (sys := .PA) (u := uS) (by simp [uS]) hbv hA
    have vStep := ValidSys.of_gg (A := StepHA)
      (by dsimp only [StepHA]; simp only [Formula.isHAForm_all, Formula.isHAForm_imp,
            Bool.and_eq_true]
          exact ⟨by simpa using hA, by simpa using hStepS⟩)
      (by dsimp only [StepHA]; simp only [Formula.noLooseBVar_all, Formula.noLooseBVar_imp,
            Bool.and_eq_true]
          exact ⟨hnl, noLooseBVar_substBVar (k := 0) (m := 1) (u := uS) (by simp [uS]) hnl⟩)
      (by simp [StepHA, uS, hbv, hwt, wellTyped_substBVar0 hwt,
            bvarHasType_substBVar0 (u := uS) (σ := .nat) (by simp [uS]) hbv])
    have hStepEq : StepHA.gg = Formula.all .nat (.imp A.gg (A.gg.substBVar 0 uS)) := by
      simp [StepHA, Formula.substBVar_gg (k := 0) (u := uS) (by simp [uS])]
    rw [Formula.gg_all, Formula.gg_imp, Formula.gg_imp]
    exact gg_ind_step vB0 vStep hAg hbv' hAnl hAwt
      (noLooseBVar_openFormula (by simp) hAnl) (hStepEq ▸ vStep.nl)
      (Derives.iff_mp (openFormula0_gg_iff (u := .zero) (τu := .nat) (by simp) (by simp)
        hbv (by simpa using hA) hnl hwt))
      (hStepEq ▸ vStep.impIntro (vStep.assume (hmem := List.mem_cons_self)))
      (Derives.natInd (sys := .NA) hAg hbv' hAnl hAwt)
  | @listInd Γ' ρ A hA hbv hnl hwt =>
    have hAg : System.NA.HasFormula A.gg = true := by
      simpa using Formula.isNAForm_gg (by simpa using hA)
    have hbv' := Formula.bvarHasType_gg hbv
    have hAnl := noLooseBVar_gg (k := 1) hnl; have hAwt := wellTyped_gg hwt
    let uC : Term := .app (.app (.cons ρ) (.bvar 1 ρ)) (.bvar 0 (.list ρ))
    have hAnil : (A.openFormula 0 (.nil ρ)).isHAForm = true := by
      simpa using System.hasFormula_openFormula (sys := .PA) (u := .nil ρ) (by simp) hbv hA
    have vB0 := ValidSys.of_gg hAnil (noLooseBVar_openFormula (by simp) hnl)
      (wellTyped_openFormula (by simp) hwt)
    let StepHA := Formula.all ρ (.all (.list ρ) (.imp A (A.substBVar 0 uC)))
    have hStepL := System.hasFormula_substBVar (sys := .PA) (u := uC) (by simp [uC]) hbv hA
    have vStep := ValidSys.of_gg (A := StepHA)
      (by dsimp only [StepHA]; simp only [Formula.isHAForm_all, Formula.isHAForm_imp,
            Bool.and_eq_true]
          exact ⟨by simpa using hA, by simpa using hStepL⟩)
      (by dsimp only [StepHA]; simp only [Formula.noLooseBVar_all, Formula.noLooseBVar_imp,
            Bool.and_eq_true]
          exact ⟨Formula.noLooseBVar_mono (Nat.le_succ 1) A hnl,
            noLooseBVar_substBVar (k := 0) (m := 2) (u := uC) (by simp [uC]) hnl⟩)
      (by simp [StepHA, uC, hbv, hwt, wellTyped_substBVar0 hwt,
            formula_bvarHasType_of_noLooseBVar (Nat.le_refl 1) hnl,
            bvarHasType_substBVar0_of_noLooseBVar1 (u := uC) (m := 1) (σ := ρ) (by simp [uC]) hnl,
            bvarHasType_substBVar0 (u := uC) (σ := .list ρ) (by simp [uC]) hbv])
    have hStepEq :
        StepHA.gg = Formula.all ρ (.all (.list ρ) (.imp A.gg (A.gg.substBVar 0 uC))) := by
      simp [StepHA, Formula.substBVar_gg (k := 0) (u := uC) (by simp [uC])]
    rw [Formula.gg_all, Formula.gg_imp, Formula.gg_imp]
    exact gg_ind_step vB0 vStep hAg hbv' hAnl hAwt
      (noLooseBVar_openFormula (by simp) hAnl) (hStepEq ▸ vStep.nl)
      (Derives.iff_mp (openFormula0_gg_iff (u := .nil ρ) (τu := .list ρ) (by simp) (by simp)
        hbv (by simpa using hA) hnl hwt))
      (hStepEq ▸ vStep.impIntro (vStep.assume (hmem := List.mem_cons_self)))
      (Derives.listInd (sys := .NA) ρ hAg hbv' hAnl hAwt)
  | andIntro _ _ ihA ihB => rw [Formula.gg_and]; exact .andIntro ihA ihB
  | andElim0 _ ih => rw [Formula.gg_and] at ih; exact .andElim0 ih
  | andElim1 _ ih => rw [Formula.gg_and] at ih; exact .andElim1 ih
  | impIntro hA hnl hwt _ ihB =>
    rw [Formula.gg_imp]
    exact .impIntro (by simpa using Formula.isNAForm_gg (by simpa using hA))
      (noLooseBVar_gg hnl) (wellTyped_gg hwt) ihB
  | impElim _ _ ihAB ihA => rw [Formula.gg_imp] at ihAB; exact .impElim ihAB ihA
  | @allIntro Γ' τ x A hA hbv hnl hwt hxA hxΓ _ ih =>
    rw [Formula.openFormula_fvar_gg] at ih; rw [Formula.gg_all]
    refine .allIntro (by simpa using Formula.isNAForm_gg (by simpa using hA))
      (Formula.bvarHasType_gg hbv) (noLooseBVar_gg (k := 1) hnl) (wellTyped_gg hwt)
      (by rwa [Formula.hasFVar_gg]) (fun D hD ↦ ?_) ih
    rcases List.mem_map.mp hD with ⟨C, hC, rfl⟩; rw [Formula.hasFVar_gg]; exact hxΓ C hC
  | @allElim _ τ t A ht htnl _ hall ih =>
    have hA := hasFormula_all_iff.mp hall.hasFormula
    have hwt := hall.wellTyped; simp only [Formula.wellTyped_all, Bool.and_eq_true] at hwt
    have hnl1 : A.noLooseBVar 1 = true := by simpa using hall.noLooseBVar
    rw [Formula.gg_all] at ih
    exact .impElim (Derives.iff_mpr (openFormula0_gg_iff ht htnl hwt.1 (by simpa using hA) hnl1
      hwt.2)) (dAllE ih ht htnl)
  | botPlus hsys => cases hsys
  | orIntro0 _ hB hBnl hBwt _ ihA =>
    have vA := valid_of_derives ihA; have vB := ValidSys.of_gg (by simpa using hB) hBnl hBwt
    simp only [Formula.gg_or, Formula.weakOr_def]
    exact (vA.neg.and vB.neg).neg_impIntro (ValidSys.neg_elim
      (.andElim0 ((vA.neg.and vB.neg).assume (hmem := List.mem_cons_self)))
      (dWeak ihA (fun C hC ↦ List.mem_cons_of_mem _ hC)))
  | orIntro1 _ hA hAnl hAwt _ ihB =>
    have vA := ValidSys.of_gg (by simpa using hA) hAnl hAwt; have vB := valid_of_derives ihB
    simp only [Formula.gg_or, Formula.weakOr_def]
    exact (vA.neg.and vB.neg).neg_impIntro (ValidSys.neg_elim
      (.andElim1 ((vA.neg.and vB.neg).assume (hmem := List.mem_cons_self)))
      (dWeak ihB (fun C hC ↦ List.mem_cons_of_mem _ hC)))
  | @orElim Γ' B C D _ _ hBD _ ihOr ihBD ihCD =>
    have vD0 := (valid_imp_iff.mp (valid_of_derives hBD)).2
    rw [Formula.gg_imp] at ihBD ihCD
    have vB := (valid_imp_iff.mp (valid_of_derives ihBD)).1
    have vC := (valid_imp_iff.mp (valid_of_derives ihCD)).1
    have vD := ValidSys.of_gg (by simpa using vD0.has) vD0.nl vD0.wt
    simp only [Formula.gg_or, Formula.weakOr_def] at ihOr
    exact .impElim (gg_dne (by simpa using vD0.has) vD0.nl vD0.wt)
      (vD.neg.neg_impIntro (ValidSys.neg_elim (dWeak ihOr (fun E hE ↦ List.mem_cons_of_mem _ hE))
        (.andIntro
          (vB.neg_impIntro (ValidSys.neg_elim
            (vD.neg.assume (hmem := List.mem_cons_of_mem _ List.mem_cons_self))
            (.impElim (dWeak ihBD (fun E hE ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hE)))
              (vB.assume (hmem := List.mem_cons_self)))))
          (vC.neg_impIntro (ValidSys.neg_elim
            (vD.neg.assume (hmem := List.mem_cons_of_mem _ List.mem_cons_self))
            (.impElim (dWeak ihCD (fun E hE ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hE)))
              (vC.assume (hmem := List.mem_cons_self))))))))
  | @existsIntro Γ' τ t A _ ht htnl hA hbv hnl hwt _ ih =>
    have hAg : Formula.isHAForm A = true := by simpa using hA
    have vAll := ValidSys.all_neg (sys := .NA) (by simpa using Formula.isNAForm_gg hAg)
      (Formula.bvarHasType_gg hbv) (noLooseBVar_gg (k := 1) hnl) (wellTyped_gg hwt)
    simp only [Formula.gg_ex, Formula.weakEx_def]
    exact vAll.neg_impIntro (ValidSys.neg_elim (by
        have h1 := dAllE (t := t)
          (vAll.assume (Γ := Formula.all τ A.gg.neg :: List.map Formula.gg Γ')
            (hmem := List.mem_cons_self)) ht htnl
        rwa [Formula.openFormula_neg] at h1)
      (.impElim (Derives.iff_mp (openFormula0_gg_iff ht htnl hbv hAg hnl hwt))
        (dWeak ih (fun C hC ↦ List.mem_cons_of_mem _ hC))))
  | @existsElim Γ' τ x A C _ hxA hxC hxΓ hex hbody ihEx ihBody =>
    have hwt := hex.wellTyped; simp only [Formula.wellTyped_ex, Bool.and_eq_true] at hwt
    have hAg : System.NA.HasFormula A.gg = true := by
      simpa using Formula.isNAForm_gg (by simpa using hex.hasFormula)
    have hbv' := Formula.bvarHasType_gg hwt.1
    have hAnl : A.gg.noLooseBVar 1 = true :=
      noLooseBVar_gg (k := 1) (by simpa using hex.noLooseBVar)
    have hAwt' := wellTyped_gg hwt.2
    have vC := ValidSys.of_gg (by simpa using hbody.hasFormula) hbody.noLooseBVar hbody.wellTyped
    have vAx := ValidSys.of_open0 (sys := .NA) (u := .fvar x τ) (by simp) (by simp) hbv' hAg hAnl
      hAwt'
    have vAll := ValidSys.all_neg hAg hbv' hAnl hAwt'
    simp only [List.map_cons, Formula.openFormula_fvar_gg] at ihBody
    simp only [Formula.gg_ex, Formula.weakEx_def] at ihEx
    refine .impElim (gg_dne (by simpa using hbody.hasFormula) hbody.noLooseBVar hbody.wellTyped)
      (vC.neg.neg_impIntro (ValidSys.neg_elim (dWeak ihEx (fun E hE ↦ List.mem_cons_of_mem _ hE))
        (vAll.allI (x := x)
          (by simpa only [Formula.neg_def, Formula.falsehood_def, Formula.hasFVar_imp,
                Formula.hasFVar_atom, Term.hasFVar_ff, Bool.or_false, Formula.hasFVar_gg] using hxA)
          (fun D hD ↦ by
            rcases List.mem_cons.mp hD with rfl | hm
            · simpa only [Formula.neg_def, Formula.falsehood_def, Formula.hasFVar_imp,
                Formula.hasFVar_atom, Term.hasFVar_ff, Bool.or_false, Formula.hasFVar_gg] using hxC
            · rcases List.mem_map.mp hm with ⟨E, hE, rfl⟩; rw [Formula.hasFVar_gg]; exact hxΓ E hE)
          (by
            rw [Formula.openFormula_neg]
            exact vAx.neg_impIntro (ValidSys.neg_elim
              (vC.neg.assume (hmem := List.mem_cons_of_mem _ List.mem_cons_self))
              (dWeak ihBody fun F hF ↦ by
                rcases List.mem_cons.mp hF with rfl | hm; { exact List.mem_cons_self }
                · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)))))))
  | lem _ hA hnl hwt =>
    have vA := ValidSys.of_gg (by simpa using hA) hnl hwt
    simp only [Formula.gg_or, Formula.weakOr_def, Formula.gg_neg]
    exact (vA.neg.and vA.neg.neg).neg_impIntro (ValidSys.neg_elim
      (.andElim1 ((vA.neg.and vA.neg.neg).assume (hmem := List.mem_cons_self)))
      (.andElim0 ((vA.neg.and vA.neg.neg).assume (hmem := List.mem_cons_self))))
private lemma gg_iff_common {sys : System} (hsys : sys = .NA ∨ sys = .PA)
    (hatom : ∀ {Γ' t}, t.typeOf = some .bool → t.noLooseBVar 0 = true →
      Derives sys Γ' (.iff (.atom t) (.neg (.neg (.atom t)))))
    (hor : ∀ {Γ' B C}, (∀ {Γ'' F}, formulaDepth F < formulaDepth (Formula.or B C) →
      sys.HasFormula F = true → F.noLooseBVar 0 = true → F.WellTyped = true →
      Derives sys Γ'' (.iff F F.gg)) →
      sys.HasFormula (Formula.or B C) = true → (Formula.or B C).noLooseBVar 0 = true →
      (Formula.or B C).WellTyped = true →
      Derives sys Γ' (.iff (Formula.or B C) (Formula.or B C).gg))
    (hex : ∀ {Γ' τ B}, (∀ {Γ'' F}, formulaDepth F < formulaDepth (Formula.ex τ B) →
      sys.HasFormula F = true → F.noLooseBVar 0 = true → F.WellTyped = true →
      Derives sys Γ'' (.iff F F.gg)) →
      sys.HasFormula (Formula.ex τ B) = true → (Formula.ex τ B).noLooseBVar 0 = true →
      (Formula.ex τ B).WellTyped = true →
      Derives sys Γ' (.iff (Formula.ex τ B) (Formula.ex τ B).gg))
    {Γ : List Formula} {A : Formula}
    (hA : sys.HasFormula A = true) (hnl : A.noLooseBVar 0 = true) (hwt : A.WellTyped = true) :
    Derives sys Γ (.iff A A.gg) := by
  suffices h : ∀ n : ℕ, ∀ {Γ' F}, formulaDepth F ≤ n →
      sys.HasFormula F = true → F.noLooseBVar 0 = true → F.WellTyped = true →
      Derives sys Γ' (.iff F F.gg) from h (formulaDepth A) (Nat.le_refl _) hA hnl hwt
  intro n; induction n with
  | zero => intro Γ' F hsz hF hnl _; cases F with
    | bot => rcases hsys with rfl | rfl <;> simp at hF
    | atom t =>
      by_cases ht : t = .ff
      · subst ht; rw [← Formula.falsehood_def, Formula.gg_falsehood]
        exact ValidSys.ff.iff_refl
      · rw [Formula.gg_atom_of_ne_ff ht]
        exact hatom (by rcases hsys with rfl | rfl <;> simpa using hF) (by simpa using hnl)
    | _ => simp [formulaDepth] at hsz
  | succ n ih => intro Γ' F hsz hF hnl hwt; cases F with
    | bot => exact ih (Nat.zero_le _) hF hnl hwt
    | atom _ => exact ih (Nat.zero_le _) hF hnl hwt
    | imp B C =>
      have ⟨hFB, hFC⟩ : sys.HasFormula B = true ∧ sys.HasFormula C = true := by
        rcases hsys with rfl | rfl <;>
          simp only [System.hasFormula_NA, System.hasFormula_PA, Formula.isNAForm_imp,
            Formula.isHAForm_imp, Bool.and_eq_true] at hF <;> simpa using hF
      simp only [Formula.noLooseBVar_imp, Formula.wellTyped_imp, Bool.and_eq_true] at hnl hwt
      have hB := ih (Γ' := Γ') (by simp [formulaDepth] at hsz; omega) hFB hnl.1 hwt.1
      have hC := ih (Γ' := Γ') (by simp [formulaDepth] at hsz; omega) hFC hnl.2 hwt.2
      rw [Formula.gg_imp]
      exact Derives.imp_cong hB hC
    | and B C =>
      have ⟨hFB, hFC⟩ : sys.HasFormula B = true ∧ sys.HasFormula C = true := by
        rcases hsys with rfl | rfl <;>
          simp only [System.hasFormula_NA, System.hasFormula_PA, Formula.isNAForm_and,
            Formula.isHAForm_and, Bool.and_eq_true] at hF <;> simpa using hF
      simp only [Formula.noLooseBVar_and, Formula.wellTyped_and, Bool.and_eq_true] at hnl hwt
      have hB := ih (Γ' := Γ') (by simp [formulaDepth] at hsz; omega) hFB hnl.1 hwt.1
      have hC := ih (Γ' := Γ') (by simp [formulaDepth] at hsz; omega) hFC hnl.2 hwt.2
      rw [Formula.gg_and]
      exact Derives.and_cong hB hC
    | all τ B =>
      have hFB : sys.HasFormula B = true := by
        rcases hsys with rfl | rfl <;>
          simpa only [System.hasFormula_NA, System.hasFormula_PA, Formula.isNAForm_all,
            Formula.isHAForm_all] using hF
      have hFg : sys.HasFormula B.gg = true := by
        rcases hsys with rfl | rfl
        · simpa using Formula.isNAForm_gg (Formula.isNAForm_imp_isHAForm (by simpa using hFB))
        · simpa using Formula.isNAForm_imp_isHAForm (Formula.isNAForm_gg (by simpa using hFB))
      simp only [Formula.wellTyped_all, Bool.and_eq_true] at hwt
      simp only [Formula.noLooseBVar_all] at hnl
      rw [Formula.gg_all]
      refine Derives.all_cong_fresh hFB hFg hwt.1 (Formula.bvarHasType_gg hwt.1)
        hnl (noLooseBVar_gg (k := 1) hnl) hwt.2 (wellTyped_gg hwt.2) fun x ↦ ?_
      rw [← Formula.openFormula_fvar_gg]
      exact ih (by rw [formulaDepth_openFormula]; simp [formulaDepth] at hsz; omega)
        (System.hasFormula_openFormula (u := .fvar x τ) (by simp) hwt.1 hFB)
        (noLooseBVar_openFormula (by simp) hnl)
        (wellTyped_openFormula (u := .fvar x τ) (by simp) hwt.2)
    | or B C => exact hor (fun hlt ↦ ih (by simp [formulaDepth] at hlt hsz; omega)) hF hnl hwt
    | ex τ B => exact hex (fun hlt ↦ ih (by simp [formulaDepth] at hlt hsz; omega)) hF hnl hwt
private lemma ValidSys.neg_cong {sys : System} {Γ : List Formula} {A B : Formula}
    (h : Derives sys Γ (.iff A B)) : Derives sys Γ (.iff (.neg A) (.neg B)) := by
  rw [Formula.neg_def, Formula.neg_def]; exact Derives.imp_cong h ValidSys.ff.iff_refl
private lemma pa_dne {Γ : List Formula} {A : Formula}
    (hA : A.isHAForm = true) (hnl : A.noLooseBVar 0 = true) (hwt : A.WellTyped = true) :
    Derives .PA Γ (.imp (.neg (.neg A)) A) :=
  let vA : ValidSys .PA A := ⟨by simpa using hA, hnl, hwt⟩
  vA.neg.neg.impIntro (.orElim (Or.inr rfl) (.lem rfl vA.has hnl hwt)
    (vA.impIntro (vA.assume (hmem := List.mem_cons_self)))
    (vA.neg.impIntro (.impElim (Derives.efq vA.has hnl hwt) (ValidSys.neg_elim
      (vA.neg.neg.assume (hmem := List.mem_cons_of_mem _ List.mem_cons_self))
      (vA.neg.assume (hmem := List.mem_cons_self))))))
private lemma pa_iff_gg {Γ : List Formula} {A : Formula}
    (hA : A.isHAForm = true) (hnl : A.noLooseBVar 0 = true) (hwt : A.WellTyped = true) :
    Derives .PA Γ (.iff A A.gg) := by
  refine gg_iff_common (Or.inr rfl)
    (fun ht hnl' ↦ Derives.iff_intro
      (⟨by simpa using ht, by simpa using hnl', by simp⟩ : ValidSys .PA (.atom _)).imp_neg_neg
      (pa_dne (by simpa using ht) (by simpa using hnl') (by simp)))
    (fun {Γ' B C} ih hF hnl' hwt' ↦ ?_) (fun {Γ' τ B} ih hF hnl' hwt' ↦ ?_)
    (by simpa using hA) hnl hwt
  · simp only [System.hasFormula_PA, Formula.isHAForm_or, Formula.noLooseBVar_or,
      Formula.wellTyped_or, Bool.and_eq_true] at hF hnl' hwt'
    have vB : ValidSys .PA B := ⟨by simpa using hF.1, hnl'.1, hwt'.1⟩
    have vC : ValidSys .PA C := ⟨by simpa using hF.2, hnl'.2, hwt'.2⟩
    have hdm : Derives .PA Γ' (.iff (.or B C) (.neg (.and B.neg C.neg))) := Derives.iff_intro
      ((vB.or (Or.inr rfl) vC).impIntro ((vB.neg.and vC.neg).neg_impIntro (.orElim (Or.inr rfl)
        ((vB.or (Or.inr rfl) vC).assume (hmem := List.mem_cons_of_mem _ List.mem_cons_self))
        (vB.impIntro (ValidSys.neg_elim
          (.andElim0 ((vB.neg.and vC.neg).assume
            (hmem := List.mem_cons_of_mem _ List.mem_cons_self)))
          (vB.assume (hmem := List.mem_cons_self))))
        (vC.impIntro (ValidSys.neg_elim
          (.andElim1 ((vB.neg.and vC.neg).assume
            (hmem := List.mem_cons_of_mem _ List.mem_cons_self)))
          (vC.assume (hmem := List.mem_cons_self)))))))
      ((vB.neg.and vC.neg).neg.impIntro (.orElim (Or.inr rfl) (.lem rfl vB.has hnl'.1 hwt'.1)
        (vB.impIntro (vC.orI0 (Or.inr rfl) (vB.assume (hmem := List.mem_cons_self))))
        (vB.neg.impIntro (.orElim (Or.inr rfl) (.lem rfl vC.has hnl'.2 hwt'.2)
          (vC.impIntro (vB.orI1 (Or.inr rfl) (vC.assume (hmem := List.mem_cons_self))))
          (vC.neg.impIntro (.impElim (Derives.efq (vB.or (Or.inr rfl) vC).has
              (vB.or (Or.inr rfl) vC).nl (vB.or (Or.inr rfl) vC).wt)
            (ValidSys.neg_elim
              ((vB.neg.and vC.neg).neg.assume
                (hmem := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
              (.andIntro (vB.neg.assume (hmem := List.mem_cons_of_mem _ List.mem_cons_self))
                (vC.neg.assume (hmem := List.mem_cons_self))))))))))
    simp only [Formula.gg_or, Formula.weakOr_def]
    exact Derives.iff_trans hdm (ValidSys.neg_cong (Derives.and_cong
      (ValidSys.neg_cong (ih (by simp [formulaDepth]; omega) vB.has hnl'.1 hwt'.1))
      (ValidSys.neg_cong (ih (by simp [formulaDepth]; omega) vC.has hnl'.2 hwt'.2))))
  · simp only [System.hasFormula_PA, Formula.isHAForm_ex, Formula.noLooseBVar_ex,
      Formula.wellTyped_ex, Bool.and_eq_true] at hF hnl' hwt'
    have vEx := ValidSys.ex (sys := .PA) (Or.inr rfl) (by simpa using hF) hwt'.1 hnl' hwt'.2
    have vAll := ValidSys.all_neg (sys := .PA) (τ := τ) (by simpa using hF) hwt'.1 hnl' hwt'.2
    have hdm : Derives .PA Γ' (.iff (.ex τ B) (.neg (.all τ B.neg))) := by
      refine Derives.iff_intro (vEx.impIntro (vAll.neg_impIntro ?_))
        (vAll.neg.impIntro (.impElim (pa_dne (by simpa using vEx.has) vEx.nl vEx.wt)
          (vEx.neg.neg_impIntro (ValidSys.neg_elim
            (vAll.neg.assume (hmem := List.mem_cons_of_mem _ List.mem_cons_self)) ?_))))
      · let x := freshVar (B :: (.ex τ B) :: Γ')
        have vBx := ValidSys.of_open0 (sys := .PA) (u := .fvar x τ) (by simp) (by simp)
          hwt'.1 (by simpa using hF) hnl' hwt'.2
        refine .existsElim (Or.inr rfl) (freshVar_spec List.mem_cons_self τ)
          (by simp [Formula.falsehood_def]) (fun D hD ↦ ?_)
          (vEx.assume (hmem := List.mem_cons_of_mem _ List.mem_cons_self))
          (ValidSys.neg_elim (by
              have h1 := dAllE (t := .fvar x τ)
                (vAll.assume (Γ := B.openFormula 0 (.fvar x τ) :: Formula.all τ B.neg ::
                  Formula.ex τ B :: Γ') (hmem := List.mem_cons_of_mem _ List.mem_cons_self))
              rwa [Formula.openFormula_neg] at h1)
            (vBx.assume (hmem := List.mem_cons_self)))
        rcases List.mem_cons.mp hD with rfl | hm
        · simpa [Formula.neg_def, Formula.falsehood_def] using
            (freshVar_spec (List.mem_cons_of_mem _ List.mem_cons_self) τ :
              (Formula.ex τ B).hasFVar x τ = false)
        · rcases List.mem_cons.mp hm with rfl | hm2
          · exact freshVar_spec (List.mem_cons_of_mem _ List.mem_cons_self) τ
          · exact freshVar_spec (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm2)) τ
      · refine ValidSys.allIntro_fresh (hasFormula_all_iff.mp vAll.has)
          (by simp [Formula.neg_def, Formula.falsehood_def, hwt'.1])
          (by simpa [Formula.neg_def, Formula.falsehood_def] using hnl')
          (by simp [Formula.neg_def, Formula.falsehood_def, hwt'.2]) fun x _ ↦ ?_
        have vBx := ValidSys.of_open0 (sys := .PA) (u := .fvar x τ) (by simp) (by simp)
          hwt'.1 (by simpa using hF) hnl' hwt'.2
        rw [Formula.openFormula_neg]
        exact vBx.neg_impIntro (ValidSys.neg_elim
          (vEx.neg.assume (hmem := List.mem_cons_of_mem _ List.mem_cons_self))
          (vEx.exI (Or.inr rfl) (t := .fvar x τ) (by simp) (by simp)
            (vBx.assume (hmem := List.mem_cons_self))))
    have vAllGg := ValidSys.all_neg (sys := .PA) (τ := τ)
      (by simpa using Formula.isNAForm_imp_isHAForm (Formula.isNAForm_gg hF))
      (Formula.bvarHasType_gg hwt'.1) (noLooseBVar_gg (k := 1) hnl') (wellTyped_gg hwt'.2)
    have hw1 := vAll.wt; have hw2 := vAllGg.wt
    simp only [Formula.wellTyped_all, Bool.and_eq_true] at hw1 hw2
    have hv1nl : B.neg.noLooseBVar 1 = true := by simpa using vAll.nl
    have hv2nl : B.gg.neg.noLooseBVar 1 = true := by simpa using vAllGg.nl
    have hallc := Derives.all_cong_fresh
      (hasFormula_all_iff.mp vAll.has) (hasFormula_all_iff.mp vAllGg.has)
      hw1.1 hw2.1 hv1nl hv2nl hw1.2 hw2.2 fun x ↦ by
        rw [Formula.openFormula_neg, Formula.openFormula_neg, ← Formula.openFormula_fvar_gg]
        exact ValidSys.neg_cong
          (ih (Γ'' := Γ') (by rw [formulaDepth_openFormula]; simp [formulaDepth])
            (System.hasFormula_openFormula (sys := .PA) (u := .fvar x τ) (by simp) hwt'.1
              (by simpa using hF))
            (noLooseBVar_openFormula (by simp) hnl')
            (wellTyped_openFormula (u := .fvar x τ) (by simp) hwt'.2))
    simp only [Formula.gg_ex, Formula.weakEx_def]
    exact Derives.iff_trans hdm (ValidSys.neg_cong hallc)

/-- **Theorem 2.12 (`thm:goedelgentzen`)**: For every closed, well-typed
$\mathsf{HA}^\omega$-formula $A$,
$\mathsf{PA}^\omega \vdash A \iff \mathsf{NA}^\omega \vdash A^{\neg\neg}$. -/
theorem goedel_gentzen {A : Formula} (hA : A.isHAForm = true)
    (hnl : A.noLooseBVar 0 = true) (hwt : A.WellTyped = true) :
    Provable .PA A ↔ Provable .NA A.gg where
  mp h := (provable_iff _ _).mpr (by simpa using ((provable_iff _ _).mp h).gg)
  mpr h := (provable_iff _ _).mpr (.impElim (Derives.iff_mpr (pa_iff_gg hA hnl hwt))
    ((provable_iff _ _).mp h).na_to_pa)

private lemma na_atom_dne {Γ : List Formula} {t : Term} (ht : t.typeOf = some .bool)
    (hnl : t.noLooseBVar 0 = true) : Derives .NA Γ (.imp (.neg (.neg (.atom t))) (.atom t)) := by
  let B : Formula := .imp (.neg (.neg (.atom (.bvar 0 .bool)))) (.atom (.bvar 0 .bool))
  have hB : System.NA.HasFormula B = true := by simp [B, Formula.neg_def, Formula.falsehood_def]
  have hBbv : B.bvarHasType 0 .bool = true := by simp [B, Formula.neg_def, Formula.falsehood_def]
  have hBnl : B.noLooseBVar 1 = true := by simp [B, Formula.neg_def, Formula.falsehood_def]
  have hBwt : B.WellTyped = true := by simp [B]
  have res := dAllE (ValidSys.allIntro_fresh hB hBbv hBnl hBwt fun x _ ↦ by
    have h1 := dAllE (t := .fvar x .bool)
      (Derives.boolCases (sys := .NA) (Γ := Γ) (A := B) hB hBbv hBnl hBwt)
      (by simp) (by simp)
    simp only [B, Formula.openFormula_imp, Formula.openFormula_neg, Formula.openFormula_atom,
      Term.openTerm_tt, Term.openTerm_ff, Term.openTerm_bvar, ↓reduceIte] at h1 ⊢
    have vtt : ValidSys .NA (.atom .tt) := ⟨by simp, by simp, by simp⟩
    have vff : ValidSys .NA (.atom .ff) := ⟨by simp, by simp, by simp⟩
    refine .impElim (.impElim h1 (vtt.neg.neg.impIntro (Formula.top_def ▸ Derives.truth))) ?_
    rw [← Formula.falsehood_def]
    exact ValidSys.ff_dne
    ) ht (by simpa using hnl)
  simpa only [B, Formula.openFormula_imp, Formula.openFormula_neg, Formula.openFormula_atom,
    Term.openTerm_bvar, ↓reduceIte] using res

/-- **Lemma 2.13 (`lem:GGequioverNA`)**: Every negative formula $A$ is provably equivalent in
$\mathsf{NA}^\omega$ to its Gödel--Gentzen translation $A^{\neg\neg}$. -/
theorem gg_iff_of_isNAForm {Γ : List Formula} {A : Formula}
    (hA : A.isNAForm = true) (hnl : A.noLooseBVar 0 = true) (hwt : A.WellTyped = true) :
    Derives .NA Γ (.iff A A.gg) :=
  gg_iff_common (Or.inl rfl)
    (fun ht hnl' ↦ Derives.iff_intro
      (⟨by simpa using ht, by simpa using hnl', by simp⟩ : ValidSys .NA (.atom _)).imp_neg_neg
      (na_atom_dne ht hnl'))
    (fun _ hF ↦ by simp at hF) (fun _ hF ↦ by simp at hF) (by simpa using hA) hnl hwt

/-- Closed theorem form of **Lemma 2.13 (`lem:GGequioverNA`)**. -/
theorem theorem_gg_iff_of_isNAForm {A : Formula}
    (hA : A.isNAForm = true) (hnl : A.noLooseBVar 0 = true) (hwt : A.WellTyped = true) :
    Provable .NA (.iff A A.gg) := (provable_iff _ _).mpr (gg_iff_of_isNAForm hA hnl hwt)

/-- **Corollary 2.14 (`coro:DerivHAToDerivNA`)**: $\mathsf{HA}^\omega$ is conservative over
$\mathsf{NA}^\omega$ for negative formulas. -/
theorem theorem_NA_of_theorem_HA {A : Formula} (hA : A.isNAForm = true) (h : Provable .HA A) :
    Provable .NA A := by
  have h' : Derives .HA [] A := (provable_iff _ _).mp h
  have hgg := (goedel_gentzen (Formula.isNAForm_imp_isHAForm hA) h'.noLooseBVar h'.wellTyped).mp
    ((provable_iff _ _).mpr h'.toPA)
  exact (provable_iff _ _).mpr (.impElim (Derives.iff_mpr
    (gg_iff_of_isNAForm hA h'.noLooseBVar h'.wellTyped)) ((provable_iff _ _).mp hgg))


end Papers.arxiv_2605_20452
