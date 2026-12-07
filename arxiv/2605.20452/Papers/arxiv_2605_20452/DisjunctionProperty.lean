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

public import Papers.arxiv_2605_20452.TermSanitization

/-!
# Kleene--Aczel Slash, Disjunction Property, and Existence Property for $\mathsf{HA}^\omega$

Kleene--Aczel slash interpretation `Slash` and proof-theoretic disjunction and existence
properties for closed, well-typed formulas of Heyting arithmetic $\mathsf{HA}^\omega$ (with all
$\lambda$-abstraction binders well-typed via `Formula.bvarWellTyped`).

Sanitized derivations from `TermSanitization.lean` preserve derivations while guaranteeing
`Term.bvarWellTyped` on all terms, yielding both open-variable existence properties and closed
existence/disjunction properties for $\mathsf{HA}^\omega$.

## Main declarations

- `Papers.arxiv_2605_20452.Slash`: Kleene--Aczel slash relation on $\mathsf{HA}^\omega$
  formulas.
- `Papers.arxiv_2605_20452.Slash.derives`, `Slash.provable`: soundness projection into
  `Derives .HA []` and `Provable .HA`.
- `Papers.arxiv_2605_20452.provable_HA_disjunctionProperty`: closed disjunction property
  $\mathsf{HA}^\omega \vdash A \vee B \implies \mathsf{HA}^\omega \vdash A \vee
  \mathsf{HA}^\omega \vdash B$ (for closed, $\lambda$-well-typed $A, B$).
- `Papers.arxiv_2605_20452.provable_HA_existenceProperty_open`,
  `provable_HA_existenceProperty`, `provable_HA_existenceProperty_nat`,
  `provable_HA_existenceProperty_bool`: existence properties for $\mathsf{HA}^\omega$.

## Source correspondence

- `ATrans.tex` (`arXiv:2605.20452v3`, Section 3.1, Proposition 3.3,
  lines 695--703).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_20452

/-! ### Syntactic Bi-Implication Under $\beta\iota$-Conversion -/

private lemma ValidBetaIotaConv.substEnv_pointwise {env₁ env₂ : ℕ → Ty → Term}
    (h : ∀ x τ, ValidBetaIotaConv (env₁ x τ) (env₂ x τ)) (t : Term) :
    ValidBetaIotaConv (t.substEnv env₁) (t.substEnv env₂) := by
  induction t with
  | fvar x τ => simpa using h x τ
  | pair _ _ ih₁ ih₂ => simp only [Term.substEnv_pair]; exact .pair ih₁ ih₂
  | app _ _ ih₁ ih₂ => simp only [Term.substEnv_app]; exact .app ih₁ ih₂
  | lam _ _ ih => simp only [Term.substEnv_lam]; exact .lam ih
  | bvar _ _ | tt | ff | zero | succ | nil _ | cons _ | split _ _ _ | cases _ | recNat _
  | recList _ _ => simp [ValidBetaIotaConv.refl]

private def formulaDepthDP : Formula → ℕ
  | .bot | .atom _ => 0
  | .imp A B | .and A B | .or A B => max (formulaDepthDP A) (formulaDepthDP B) + 1
  | .all _ A | .ex _ A => formulaDepthDP A + 1

private lemma formulaDepthDP_open (k : ℕ) (u : Term) (A : Formula) :
    formulaDepthDP (A.openFormula k u) = formulaDepthDP A := by
  induction A generalizing k <;> simp_all [formulaDepthDP]

private lemma derives_substEnv_conv_iff_aux (n : ℕ) :
    ∀ {Γ : List Formula} {env₁ env₂ : ℕ → Ty → Term} {A : Formula},
      formulaDepthDP A ≤ n → System.HA.HasFormula A = true →
      A.noLooseBVar 0 = true → A.WellTyped = true →
      (∀ x σ, (env₁ x σ).typeOf = some σ) → (∀ x σ, (env₁ x σ).noLooseBVar 0 = true) →
      (∀ x σ, (env₂ x σ).typeOf = some σ) → (∀ x σ, (env₂ x σ).noLooseBVar 0 = true) →
      (∀ x σ, ValidBetaIotaConv (env₁ x σ) (env₂ x σ)) →
      Derives .HA Γ (.iff (A.substEnv env₁) (A.substEnv env₂)) := by
  induction n with
  | zero =>
    intro Γ env₁ env₂ A hsz hA hnl _ hty₁ hnl₁ hty₂ hnl₂ hconv
    cases A with
    | bot => simp at hA
    | atom t =>
      simp only [System.hasFormula_HA, Formula.isHAForm_atom, decide_eq_true_eq] at hA
      have htu : (t.substEnv env₁).typeOf = some .bool := by rw [Term.typeOf_substEnv hty₁, hA]
      have htv : (t.substEnv env₂).typeOf = some .bool := by rw [Term.typeOf_substEnv hty₂, hA]
      have htnl₁ : (t.substEnv env₁).noLooseBVar 0 = true :=
        Term.noLooseBVar_substEnv hnl₁ (by simpa using hnl)
      have htnl₂ : (t.substEnv env₂).noLooseBVar 0 = true :=
        Term.noLooseBVar_substEnv hnl₂ (by simpa using hnl)
      have v₁ : ValidSys .HA (.atom (t.substEnv env₁)) := ⟨by simp [htu], by simpa, by simp⟩
      have v₂ : ValidSys .HA (.atom (t.substEnv env₂)) := ⟨by simp [htv], by simpa, by simp⟩
      have hc := ValidBetaIotaConv.substEnv_pointwise hconv t
      simp only [Formula.substEnv_atom]
      exact Derives.iff_intro
        (v₁.impIntro (.conv htv htnl₂ hc v₁.assume))
        (v₂.impIntro (.conv htu htnl₁ hc.symm v₂.assume))
    | _ => simp [formulaDepthDP] at hsz
  | succ n ih =>
    intro Γ env₁ env₂ A hsz hA hnl hwt hty₁ hnl₁ hty₂ hnl₂ hconv
    cases A with
    | bot | atom _ =>
      exact ih (Nat.zero_le _) hA hnl hwt hty₁ hnl₁ hty₂ hnl₂ hconv
    | imp B C =>
      simp only [System.hasFormula_HA, Formula.isHAForm_imp, Formula.noLooseBVar_imp,
        Formula.wellTyped_imp, Bool.and_eq_true] at hA hnl hwt
      simp only [Formula.substEnv_imp]
      exact Derives.imp_cong
        (ih (by simp [formulaDepthDP] at hsz; omega) (by simpa using hA.1) hnl.1 hwt.1
          hty₁ hnl₁ hty₂ hnl₂ hconv)
        (ih (by simp [formulaDepthDP] at hsz; omega) (by simpa using hA.2) hnl.2 hwt.2
          hty₁ hnl₁ hty₂ hnl₂ hconv)
    | and B C =>
      simp only [System.hasFormula_HA, Formula.isHAForm_and, Formula.noLooseBVar_and,
        Formula.wellTyped_and, Bool.and_eq_true] at hA hnl hwt
      simp only [Formula.substEnv_and]
      exact Derives.and_cong
        (ih (by simp [formulaDepthDP] at hsz; omega) (by simpa using hA.1) hnl.1 hwt.1
          hty₁ hnl₁ hty₂ hnl₂ hconv)
        (ih (by simp [formulaDepthDP] at hsz; omega) (by simpa using hA.2) hnl.2 hwt.2
          hty₁ hnl₁ hty₂ hnl₂ hconv)
    | or B C =>
      simp only [System.hasFormula_HA, Formula.isHAForm_or, Formula.noLooseBVar_or,
        Formula.wellTyped_or, Bool.and_eq_true] at hA hnl hwt
      simp only [Formula.substEnv_or]
      exact Derives.or_cong (Or.inl rfl)
        (ih (by simp [formulaDepthDP] at hsz; omega) (by simpa using hA.1) hnl.1 hwt.1
          hty₁ hnl₁ hty₂ hnl₂ hconv)
        (ih (by simp [formulaDepthDP] at hsz; omega) (by simpa using hA.2) hnl.2 hwt.2
          hty₁ hnl₁ hty₂ hnl₂ hconv)
    | all σ B | ex σ B =>
      simp only [System.hasFormula_HA, Formula.isHAForm_all, Formula.isHAForm_ex,
        Formula.noLooseBVar_all, Formula.noLooseBVar_ex, Formula.wellTyped_all,
        Formula.wellTyped_ex, Bool.and_eq_true] at hA hnl hwt
      let z := freshVar ((B.substEnv env₁) :: (B.substEnv env₂) :: B :: Γ)
      have hz₁ : (B.substEnv env₁).hasFVar z σ = false := freshVar_spec List.mem_cons_self σ
      have hz₂ : (B.substEnv env₂).hasFVar z σ = false :=
        freshVar_spec (List.mem_cons_of_mem _ List.mem_cons_self) σ
      have hzB : B.hasFVar z σ = false :=
        freshVar_spec (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) σ
      have hzΓ : ∀ C ∈ Γ, C.hasFVar z σ = false := fun C hC ↦
        freshVar_spec (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ hC))) σ
      let env₁' : ℕ → Ty → Term := fun y α ↦ if y = z ∧ α = σ then .fvar z σ else env₁ y α
      let env₂' : ℕ → Ty → Term := fun y α ↦ if y = z ∧ α = σ then .fvar z σ else env₂ y α
      have hih := ih (Γ := Γ) (env₁ := env₁') (env₂ := env₂')
        (A := B.openFormula 0 (.fvar z σ))
        (by rw [formulaDepthDP_open]; simp [formulaDepthDP] at hsz; omega)
        (System.hasFormula_openFormula (sys := .HA) (by simp) hwt.1 (by simpa using hA))
        (noLooseBVar_openFormula (by simp) hnl) (wellTyped_openFormula (by simp) hwt.2)
        (fun y α ↦ by by_cases h : y = z ∧ α = σ <;> simp [env₁', h, hty₁])
        (fun y α ↦ by by_cases h : y = z ∧ α = σ <;> simp [env₁', h, hnl₁])
        (fun y α ↦ by by_cases h : y = z ∧ α = σ <;> simp [env₂', h, hty₂])
        (fun y α ↦ by by_cases h : y = z ∧ α = σ <;> simp [env₂', h, hnl₂])
        (fun y α ↦ by
          by_cases h : y = z ∧ α = σ
          · simp [env₁', env₂', h, ValidBetaIotaConv.refl]
          · simp [env₁', env₂', h, hconv])
      rw [Formula.substEnv_openFormula_fvar hnl₁ hzB,
        Formula.substEnv_openFormula_fvar hnl₂ hzB] at hih
      have hB₁ := System.hasFormula_substEnv (sys := .HA) hty₁ (by simpa using hA)
      have hB₂ := System.hasFormula_substEnv (sys := .HA) hty₂ (by simpa using hA)
      have hbv₁ := bvarHasType_substEnv_formula hnl₁ hwt.1
      have hbv₂ := bvarHasType_substEnv_formula hnl₂ hwt.1
      have hnlB₁ := Derives.noLooseBVar_substEnv_formula hnl₁ hnl
      have hnlB₂ := Derives.noLooseBVar_substEnv_formula hnl₂ hnl
      have hwt₁ := Derives.wellTyped_substEnv_formula hnl₁ hwt.2
      have hwt₂ := Derives.wellTyped_substEnv_formula hnl₂ hwt.2
      first
      | exact (Formula.substEnv_all σ B env₁).symm ▸ (Formula.substEnv_all σ B env₂).symm ▸
          Derives.all_cong hB₁ hB₂ hbv₁ hbv₂ hnlB₁ hnlB₂ hwt₁ hwt₂ hz₁ hz₂ hzΓ hih
      | exact (Formula.substEnv_ex σ B env₁).symm ▸ (Formula.substEnv_ex σ B env₂).symm ▸
          Derives.ex_cong (Or.inl rfl) hB₁ hB₂ hbv₁ hbv₂ hnlB₁ hnlB₂ hwt₁ hwt₂ hz₁ hz₂ hzΓ hih

private lemma derives_substEnv_conv_iff {Γ : List Formula} {env₁ env₂ : ℕ → Ty → Term}
    {A : Formula} (hA : System.HA.HasFormula A = true) (hnl : A.noLooseBVar 0 = true)
    (hwt : A.WellTyped = true)
    (hty₁ : ∀ x σ, (env₁ x σ).typeOf = some σ) (hnl₁ : ∀ x σ, (env₁ x σ).noLooseBVar 0 = true)
    (hty₂ : ∀ x σ, (env₂ x σ).typeOf = some σ) (hnl₂ : ∀ x σ, (env₂ x σ).noLooseBVar 0 = true)
    (hconv : ∀ x σ, ValidBetaIotaConv (env₁ x σ) (env₂ x σ)) :
    Derives .HA Γ (.iff (A.substEnv env₁) (A.substEnv env₂)) :=
  derives_substEnv_conv_iff_aux (formulaDepthDP A) (Nat.le_refl _) hA hnl hwt hty₁ hnl₁ hty₂ hnl₂
    hconv

private lemma derives_openFormula_conv_iff {Γ : List Formula} {τ : Ty} {u v : Term} {A : Formula}
    (hA : System.HA.HasFormula A = true) (hbv : A.bvarHasType 0 τ = true)
    (hnl : A.noLooseBVar 1 = true) (hwt : A.WellTyped = true)
    (hu : u.typeOf = some τ) (hunl : u.noLooseBVar 0 = true)
    (hv : v.typeOf = some τ) (hvnl : v.noLooseBVar 0 = true) (hconv : ValidBetaIotaConv u v) :
    Derives .HA Γ (.iff (A.openFormula 0 u) (A.openFormula 0 v)) := by
  let z := A.maxFVar
  have hz : A.hasFVar z τ = false := Formula.hasFVar_of_maxFVar_le (Nat.le_refl _)
  let env₁ : ℕ → Ty → Term := fun y σ ↦ if y = z ∧ σ = τ then u else .fvar y σ
  let env₂ : ℕ → Ty → Term := fun y σ ↦ if y = z ∧ σ = τ then v else .fvar y σ
  have h := derives_substEnv_conv_iff (Γ := Γ) (env₁ := env₁) (env₂ := env₂)
    (A := A.openFormula 0 (.fvar z τ))
    (System.hasFormula_openFormula (sys := .HA) (by simp) hbv hA)
    (noLooseBVar_openFormula (by simp) hnl) (wellTyped_openFormula (by simp) hwt)
    (fun y σ ↦ by by_cases h : y = z ∧ σ = τ <;> simp [env₁, h, hu])
    (fun y σ ↦ by by_cases h : y = z ∧ σ = τ <;> simp [env₁, h, hunl])
    (fun y σ ↦ by by_cases h : y = z ∧ σ = τ <;> simp [env₂, h, hv])
    (fun y σ ↦ by by_cases h : y = z ∧ σ = τ <;> simp [env₂, h, hvnl])
    (fun y σ ↦ by
      by_cases h : y = z ∧ σ = τ
      · simp [env₁, env₂, h, hconv]
      · simp [env₁, env₂, h, ValidBetaIotaConv.refl])
  rw [Formula.substEnv_openFormula_fvar (fun _ _ ↦ by simp) hz,
    Formula.substEnv_openFormula_fvar (fun _ _ ↦ by simp) hz, Formula.substEnv_fvar_eq] at h
  exact h

/-! ### Kleene--Aczel Slash Interpretation and Soundness Projection -/

private lemma valid_or_iff {sys : System} (hsys : sys = .HA ∨ sys = .PA) {A B : Formula} :
    ValidSys sys (.or A B) ↔ ValidSys sys A ∧ ValidSys sys B where
  mp h := by
    have hhas := h.has; have hnl := h.nl; have hwt := h.wt
    simp only [Formula.noLooseBVar_or, Formula.wellTyped_or, Bool.and_eq_true] at hnl hwt
    rcases hsys with rfl | rfl <;>
      simp only [System.hasFormula_HA, System.hasFormula_PA, Formula.isHAForm_or,
        Bool.and_eq_true] at hhas <;>
      exact ⟨⟨by simp_all, hnl.1, hwt.1⟩, ⟨by simp_all, hnl.2, hwt.2⟩⟩
  mpr h := h.1.or hsys h.2

/-- Kleene--Aczel slash relation $A \mid_{\mathrm{KA}}$ on $\mathsf{HA}^\omega$ formulas:
bundles well-formedness `ValidSys .HA A`, syntactic derivability `Derives .HA [] A`,
and constructive witness/implication data. -/
def Slash : Formula → Prop
  | .bot => False
  | .atom t => ValidSys .HA (.atom t) ∧ Derives .HA [] (.atom t)
  | .imp A B => ValidSys .HA (.imp A B) ∧ Derives .HA [] (.imp A B) ∧ (Slash A → Slash B)
  | .and A B => Slash A ∧ Slash B
  | .all τ A => ValidSys .HA (.all τ A) ∧ Derives .HA [] (.all τ A) ∧
      ∀ t : Term, RelComp τ t → Slash (A.openFormula 0 t)
  | .or A B => ValidSys .HA (.or A B) ∧ (Slash A ∨ Slash B)
  | .ex τ A => ValidSys .HA (.ex τ A) ∧
      ∃ t : Term, RelComp τ t ∧ Slash (A.openFormula 0 t)
termination_by A => formulaDepthDP A
decreasing_by
  all_goals simp [formulaDepthDP, formulaDepthDP_open]
  all_goals omega

@[simp] lemma slash_bot_iff : Slash .bot ↔ False := by simp [Slash]
@[simp] lemma slash_atom_iff (t : Term) :
    Slash (.atom t) ↔ ValidSys .HA (.atom t) ∧ Derives .HA [] (.atom t) := by
  simp [Slash]
@[simp] lemma slash_imp_iff (A B : Formula) :
    Slash (.imp A B) ↔
      ValidSys .HA (.imp A B) ∧ Derives .HA [] (.imp A B) ∧ (Slash A → Slash B) := by
  rw [Slash]
@[simp] lemma slash_and_iff (A B : Formula) : Slash (.and A B) ↔ Slash A ∧ Slash B := by rw [Slash]
@[simp] lemma slash_all_iff (τ : Ty) (A : Formula) :
    Slash (.all τ A) ↔ ValidSys .HA (.all τ A) ∧ Derives .HA [] (.all τ A) ∧
      ∀ t : Term, RelComp τ t → Slash (A.openFormula 0 t) := by
  rw [Slash]
@[simp] lemma slash_or_iff (A B : Formula) :
    Slash (.or A B) ↔ ValidSys .HA (.or A B) ∧ (Slash A ∨ Slash B) := by
  rw [Slash]
@[simp] lemma slash_ex_iff (τ : Ty) (A : Formula) :
    Slash (.ex τ A) ↔ ValidSys .HA (.ex τ A) ∧
      ∃ t : Term, RelComp τ t ∧ Slash (A.openFormula 0 t) := by
  rw [Slash]

/-- Every slashed formula is well-formed in $\mathsf{HA}^\omega$. -/
lemma Slash.valid {A : Formula} (h : Slash A) : ValidSys .HA A := by
  induction A using Slash.induct with
  | case1 => simp at h
  | case2 t => exact (slash_atom_iff t).mp h |>.1
  | case3 A B _ _ => exact (slash_imp_iff A B).mp h |>.1
  | case4 A B ihA ihB =>
    have h' := (slash_and_iff A B).mp h; exact (ihA h'.1).and (ihB h'.2)
  | case5 τ A _ => exact (slash_all_iff τ A).mp h |>.1
  | case6 A B _ _ => exact (slash_or_iff A B).mp h |>.1
  | case7 τ A _ => exact (slash_ex_iff τ A).mp h |>.1

/-- Every slashed formula is derivable in empty context in $\mathsf{HA}^\omega$. -/
lemma Slash.derives {A : Formula} (h : Slash A) : Derives .HA [] A := by
  induction A using Slash.induct with
  | case1 => simp at h
  | case2 t => exact (slash_atom_iff t).mp h |>.2
  | case3 A B _ _ => exact (slash_imp_iff A B).mp h |>.2.1
  | case4 A B ihA ihB =>
    have h' := (slash_and_iff A B).mp h; exact .andIntro (ihA h'.1) (ihB h'.2)
  | case5 τ A _ => exact (slash_all_iff τ A).mp h |>.2.1
  | case6 A B ihA ihB =>
    obtain ⟨vAB, hAB⟩ := (slash_or_iff A B).mp h
    obtain ⟨vA, vB⟩ := (valid_or_iff (Or.inl rfl)).mp vAB
    rcases hAB with hA | hB
    · exact .orIntro0 (Or.inl rfl) vB.has vB.nl vB.wt (ihA hA)
    · exact .orIntro1 (Or.inl rfl) vA.has vA.nl vA.wt (ihB hB)
  | case7 τ A ihA =>
    obtain ⟨vEx, t, ht, hAt⟩ := (slash_ex_iff τ A).mp h
    have hh := vEx.has; have hn := vEx.nl; have hw := vEx.wt
    simp only [System.hasFormula_HA, Formula.isHAForm_ex] at hh
    simp only [Formula.noLooseBVar_ex] at hn
    simp only [Formula.wellTyped_ex, Bool.and_eq_true] at hw
    exact .existsIntro (Or.inl rfl) ht.ty ht.nl (by simpa using hh) hw.1 hn hw.2 (ihA t hAt)

/-- Every slashed formula is provable in $\mathsf{HA}^\omega$. -/
theorem Slash.provable {A : Formula} (h : Slash A) : Provable .HA A :=
  (provable_iff _ _).mpr h.derives

/-! ### Conversion Invariance of `Slash` -/

private lemma slash_substEnv_conv_aux (n : ℕ) :
    ∀ {env₁ env₂ : ℕ → Ty → Term} {A : Formula},
      formulaDepthDP A ≤ n → System.HA.HasFormula A = true →
      A.noLooseBVar 0 = true → A.WellTyped = true →
      (∀ x σ, (env₁ x σ).typeOf = some σ) → (∀ x σ, (env₁ x σ).noLooseBVar 0 = true) →
      (∀ x σ, (env₂ x σ).typeOf = some σ) → (∀ x σ, (env₂ x σ).noLooseBVar 0 = true) →
      (∀ x σ, ValidBetaIotaConv (env₁ x σ) (env₂ x σ)) →
      Slash (A.substEnv env₁) → Slash (A.substEnv env₂) := by
  induction n with
  | zero =>
    intro env₁ env₂ A hsz hA hnl _ hty₁ hnl₁ hty₂ hnl₂ hconv hS₁
    cases A with
    | bot => simp at hS₁
    | atom t =>
      simp only [System.hasFormula_HA, Formula.isHAForm_atom, decide_eq_true_eq] at hA
      simp only [Formula.substEnv_atom, slash_atom_iff] at hS₁ ⊢
      have htv : (t.substEnv env₂).typeOf = some .bool := by rw [Term.typeOf_substEnv hty₂, hA]
      have htnl : (t.substEnv env₂).noLooseBVar 0 = true :=
        Term.noLooseBVar_substEnv hnl₂ (by simpa using hnl)
      exact ⟨⟨by simp [htv], by simpa, by simp⟩,
        .conv htv htnl (ValidBetaIotaConv.substEnv_pointwise hconv t) hS₁.2⟩
    | _ => simp [formulaDepthDP] at hsz
  | succ n ih =>
    intro env₁ env₂ A hsz hA hnl hwt hty₁ hnl₁ hty₂ hnl₂ hconv hS₁
    cases A with
    | bot | atom _ =>
      exact ih (Nat.zero_le _) hA hnl hwt hty₁ hnl₁ hty₂ hnl₂ hconv hS₁
    | imp B C =>
      simp only [System.hasFormula_HA, Formula.isHAForm_imp, Formula.noLooseBVar_imp,
        Formula.wellTyped_imp, Bool.and_eq_true] at hA hnl hwt
      simp only [Formula.substEnv_imp, slash_imp_iff] at hS₁ ⊢
      have hszB : formulaDepthDP B ≤ n := by simp [formulaDepthDP] at hsz; omega
      have hszC : formulaDepthDP C ≤ n := by simp [formulaDepthDP] at hsz; omega
      have vB₂ : ValidSys .HA (B.substEnv env₂) :=
        ⟨System.hasFormula_substEnv hty₂ (by simpa using hA.1),
          Derives.noLooseBVar_substEnv_formula hnl₂ hnl.1,
          Derives.wellTyped_substEnv_formula hnl₂ hwt.1⟩
      have vC₂ : ValidSys .HA (C.substEnv env₂) :=
        ⟨System.hasFormula_substEnv hty₂ (by simpa using hA.2),
          Derives.noLooseBVar_substEnv_formula hnl₂ hnl.2,
          Derives.wellTyped_substEnv_formula hnl₂ hwt.2⟩
      have hIff := derives_substEnv_conv_iff (Γ := []) (A := .imp B C)
        (by simp [hA.1, hA.2]) (by simp [hnl.1, hnl.2]) (by simp [hwt.1, hwt.2])
        hty₁ hnl₁ hty₂ hnl₂ hconv
      simp only [Formula.substEnv_imp] at hIff
      refine ⟨vB₂.imp vC₂, .impElim (Derives.iff_mp hIff) hS₁.2.1, fun hSB₂ ↦ ?_⟩
      exact ih hszC (by simpa using hA.2) hnl.2 hwt.2 hty₁ hnl₁ hty₂ hnl₂ hconv
        (hS₁.2.2 (ih hszB (by simpa using hA.1) hnl.1 hwt.1 hty₂ hnl₂ hty₁ hnl₁
          (fun x σ ↦ (hconv x σ).symm) hSB₂))
    | and B C =>
      simp only [System.hasFormula_HA, Formula.isHAForm_and, Formula.noLooseBVar_and,
        Formula.wellTyped_and, Bool.and_eq_true] at hA hnl hwt
      simp only [Formula.substEnv_and, slash_and_iff] at hS₁ ⊢
      exact ⟨ih (by simp [formulaDepthDP] at hsz; omega) (by simpa using hA.1) hnl.1 hwt.1
          hty₁ hnl₁ hty₂ hnl₂ hconv hS₁.1,
        ih (by simp [formulaDepthDP] at hsz; omega) (by simpa using hA.2) hnl.2 hwt.2
          hty₁ hnl₁ hty₂ hnl₂ hconv hS₁.2⟩
    | or B C =>
      simp only [System.hasFormula_HA, Formula.isHAForm_or, Formula.noLooseBVar_or,
        Formula.wellTyped_or, Bool.and_eq_true] at hA hnl hwt
      simp only [Formula.substEnv_or, slash_or_iff] at hS₁ ⊢
      have vB₂ : ValidSys .HA (B.substEnv env₂) :=
        ⟨System.hasFormula_substEnv hty₂ (by simpa using hA.1),
          Derives.noLooseBVar_substEnv_formula hnl₂ hnl.1,
          Derives.wellTyped_substEnv_formula hnl₂ hwt.1⟩
      have vC₂ : ValidSys .HA (C.substEnv env₂) :=
        ⟨System.hasFormula_substEnv hty₂ (by simpa using hA.2),
          Derives.noLooseBVar_substEnv_formula hnl₂ hnl.2,
          Derives.wellTyped_substEnv_formula hnl₂ hwt.2⟩
      exact ⟨vB₂.or (Or.inl rfl) vC₂, hS₁.2.imp
        (ih (by simp [formulaDepthDP] at hsz; omega) (by simpa using hA.1) hnl.1 hwt.1
          hty₁ hnl₁ hty₂ hnl₂ hconv)
        (ih (by simp [formulaDepthDP] at hsz; omega) (by simpa using hA.2) hnl.2 hwt.2
          hty₁ hnl₁ hty₂ hnl₂ hconv)⟩
    | all σ B =>
      simp only [System.hasFormula_HA, Formula.isHAForm_all, Formula.noLooseBVar_all,
        Formula.wellTyped_all, Bool.and_eq_true] at hA hnl hwt
      simp only [Formula.substEnv_all, slash_all_iff] at hS₁ ⊢
      have vAll₂ := ValidSys.all (sys := .HA)
        (System.hasFormula_substEnv hty₂ (by simpa using hA))
        (bvarHasType_substEnv_formula hnl₂ hwt.1)
        (Derives.noLooseBVar_substEnv_formula hnl₂ hnl)
        (Derives.wellTyped_substEnv_formula hnl₂ hwt.2)
      have hIff := derives_substEnv_conv_iff (Γ := []) (A := .all σ B) (by simpa using hA)
        (by simpa using hnl) (by simp [hwt.1, hwt.2]) hty₁ hnl₁ hty₂ hnl₂ hconv
      simp only [Formula.substEnv_all] at hIff
      refine ⟨vAll₂, .impElim (Derives.iff_mp hIff) hS₁.2.1, fun w hw ↦ ?_⟩
      let z := B.maxFVar
      have hz : B.hasFVar z σ = false := Formula.hasFVar_of_maxFVar_le (Nat.le_refl _)
      let env₁' : ℕ → Ty → Term := fun y α ↦ if y = z ∧ α = σ then w else env₁ y α
      let env₂' : ℕ → Ty → Term := fun y α ↦ if y = z ∧ α = σ then w else env₂ y α
      have hSw := hS₁.2.2 w hw
      rw [← Formula.substEnv_openFormula_fvar hnl₁ hz] at hSw
      rw [← Formula.substEnv_openFormula_fvar hnl₂ hz]
      exact ih (by rw [formulaDepthDP_open]; simp [formulaDepthDP] at hsz; omega)
        (System.hasFormula_openFormula (sys := .HA) (by simp) hwt.1 (by simpa using hA))
        (noLooseBVar_openFormula (by simp) hnl) (wellTyped_openFormula (by simp) hwt.2)
        (fun y α ↦ by by_cases h : y = z ∧ α = σ <;> simp [h, hw.ty, hty₁])
        (fun y α ↦ by by_cases h : y = z ∧ α = σ <;> simp [h, hw.nl, hnl₁])
        (fun y α ↦ by by_cases h : y = z ∧ α = σ <;> simp [h, hw.ty, hty₂])
        (fun y α ↦ by by_cases h : y = z ∧ α = σ <;> simp [h, hw.nl, hnl₂])
        (fun y α ↦ by by_cases h : y = z ∧ α = σ <;> simp [h, ValidBetaIotaConv.refl, hconv])
        hSw
    | ex σ B =>
      simp only [System.hasFormula_HA, Formula.isHAForm_ex, Formula.noLooseBVar_ex,
        Formula.wellTyped_ex, Bool.and_eq_true] at hA hnl hwt
      simp only [Formula.substEnv_ex, slash_ex_iff] at hS₁ ⊢
      have vEx₂ := ValidSys.ex (sys := .HA) (Or.inl rfl)
        (System.hasFormula_substEnv hty₂ (by simpa using hA))
        (bvarHasType_substEnv_formula hnl₂ hwt.1)
        (Derives.noLooseBVar_substEnv_formula hnl₂ hnl)
        (Derives.wellTyped_substEnv_formula hnl₂ hwt.2)
      obtain ⟨w, hw, hSw⟩ := hS₁.2
      refine ⟨vEx₂, w, hw, ?_⟩
      let z := B.maxFVar
      have hz : B.hasFVar z σ = false := Formula.hasFVar_of_maxFVar_le (Nat.le_refl _)
      let env₁' : ℕ → Ty → Term := fun y α ↦ if y = z ∧ α = σ then w else env₁ y α
      let env₂' : ℕ → Ty → Term := fun y α ↦ if y = z ∧ α = σ then w else env₂ y α
      rw [← Formula.substEnv_openFormula_fvar hnl₁ hz] at hSw
      rw [← Formula.substEnv_openFormula_fvar hnl₂ hz]
      exact ih (by rw [formulaDepthDP_open]; simp [formulaDepthDP] at hsz; omega)
        (System.hasFormula_openFormula (sys := .HA) (by simp) hwt.1 (by simpa using hA))
        (noLooseBVar_openFormula (by simp) hnl) (wellTyped_openFormula (by simp) hwt.2)
        (fun y α ↦ by by_cases h : y = z ∧ α = σ <;> simp [h, hw.ty, hty₁])
        (fun y α ↦ by by_cases h : y = z ∧ α = σ <;> simp [h, hw.nl, hnl₁])
        (fun y α ↦ by by_cases h : y = z ∧ α = σ <;> simp [h, hw.ty, hty₂])
        (fun y α ↦ by by_cases h : y = z ∧ α = σ <;> simp [h, hw.nl, hnl₂])
        (fun y α ↦ by by_cases h : y = z ∧ α = σ <;> simp [h, ValidBetaIotaConv.refl, hconv])
        hSw

private lemma slash_open_conv {τ : Ty} {A : Formula} (hA : System.HA.HasFormula A = true)
    (hbv : A.bvarHasType 0 τ = true) (hnl : A.noLooseBVar 1 = true) (hwt : A.WellTyped = true)
    {u v : Term} (hu : u.typeOf = some τ) (hunl : u.noLooseBVar 0 = true)
    (hv : v.typeOf = some τ) (hvnl : v.noLooseBVar 0 = true) (hconv : ValidBetaIotaConv u v) :
    Slash (A.openFormula 0 u) → Slash (A.openFormula 0 v) := by
  let z := A.maxFVar
  have hz : A.hasFVar z τ = false := Formula.hasFVar_of_maxFVar_le (Nat.le_refl _)
  let env₁ : ℕ → Ty → Term := fun y σ ↦ if y = z ∧ σ = τ then u else .fvar y σ
  let env₂ : ℕ → Ty → Term := fun y σ ↦ if y = z ∧ σ = τ then v else .fvar y σ
  intro hSu
  rw [← Formula.substEnv_fvar_eq A,
    ← Formula.substEnv_openFormula_fvar (env := Term.fvar) (fun _ _ ↦ by simp) hz] at hSu
  rw [← Formula.substEnv_fvar_eq A,
    ← Formula.substEnv_openFormula_fvar (env := Term.fvar) (fun _ _ ↦ by simp) hz]
  exact slash_substEnv_conv_aux (formulaDepthDP (A.openFormula 0 (.fvar z τ))) (Nat.le_refl _)
    (System.hasFormula_openFormula (sys := .HA) (by simp) hbv hA)
    (noLooseBVar_openFormula (by simp) hnl) (wellTyped_openFormula (by simp) hwt)
    (fun y σ ↦ by by_cases h : y = z ∧ σ = τ <;> simp [h, hu])
    (fun y σ ↦ by by_cases h : y = z ∧ σ = τ <;> simp [h, hunl])
    (fun y σ ↦ by by_cases h : y = z ∧ σ = τ <;> simp [h, hv])
    (fun y σ ↦ by by_cases h : y = z ∧ σ = τ <;> simp [h, hvnl])
    (fun y σ ↦ by by_cases h : y = z ∧ σ = τ <;> simp [h, hconv, ValidBetaIotaConv.refl])
    hSu

/-! ### Simultaneous Substitution and Cut Discharge for `Derives .HA` -/

private def substEnvExtendHA (z : ℕ) (σ : Ty) (y : ℕ) (env : ℕ → Ty → Term) : ℕ → Ty → Term :=
  fun x τ ↦ if x = z ∧ τ = σ then .fvar y σ else env x τ

private lemma substEnvExtendHA_eq {z : ℕ} {σ : Ty} {y : ℕ} {env : ℕ → Ty → Term} {B : Formula}
    (hz : B.hasFVar z σ = false) :
    B.substEnv (substEnvExtendHA z σ y env) = B.substEnv env :=
  Formula.substEnv_congr fun x τ hx ↦ by
    have hne : ¬ (x = z ∧ τ = σ) := by rintro ⟨rfl, rfl⟩; rw [hz] at hx; cases hx
    simp [substEnvExtendHA, hne]

private lemma derives_ha_substEnv_weakening {Γ : List Formula} {A : Formula}
    (h : Derives .HA Γ A) : ∀ {env : ℕ → Ty → Term} {Δ : List Formula},
      (∀ x τ, (env x τ).typeOf = some τ) → (∀ x τ, (env x τ).noLooseBVar 0 = true) →
      (∀ B ∈ Γ, B.substEnv env ∈ Δ) → Derives .HA Δ (A.substEnv env) := by
  have mkV : ∀ {env : ℕ → Ty → Term} {B : Formula}, (∀ x τ, (env x τ).typeOf = some τ) →
      (∀ x τ, (env x τ).noLooseBVar 0 = true) → System.HA.HasFormula B = true →
      B.noLooseBVar 0 = true → B.WellTyped = true → ValidSys .HA (B.substEnv env) :=
    fun hty hnl hB hBnl hBwt ↦ ⟨System.hasFormula_substEnv hty hB,
      Derives.noLooseBVar_substEnv_formula hnl hBnl, Derives.wellTyped_substEnv_formula hnl hBwt⟩
  induction h with
  | assume hA hnl hwt hmem => exact fun hty hnl_e hΔ ↦ (mkV hty hnl_e hA hnl hwt).assume (hΔ _ hmem)
  | truth =>
    exact fun _ _ _ ↦ by
      simp only [Formula.top_def, Formula.substEnv_atom, Term.substEnv_tt]
      exact Formula.top_def ▸ .truth
  | conv hs hsnl hconv _ ih =>
    exact fun hty hnl hΔ ↦ by
      simp only [Formula.substEnv_atom]
      exact .conv (by rw [Term.typeOf_substEnv hty, hs]) (Term.noLooseBVar_substEnv hnl hsnl)
        (hconv.substEnv _ hty hnl) (by simpa using ih hty hnl hΔ)
  | boolCases hA hbv hnl hwt | natInd hA hbv hnl hwt | listInd _ hA hbv hnl hwt =>
    intro env Δ hty hnl_e _
    simp only [Formula.substEnv_all, Formula.substEnv_imp, Formula.substEnv_openFormula hnl_e,
      Formula.substEnv_substBVar hnl_e, Term.substEnv_tt, Term.substEnv_ff, Term.substEnv_zero,
      Term.substEnv_app, Term.substEnv_succ, Term.substEnv_bvar, Term.substEnv_nil,
      Term.substEnv_cons]
    have h1 := System.hasFormula_substEnv hty hA
    have h2 := bvarHasType_substEnv_formula hnl_e hbv
    have h3 := Derives.noLooseBVar_substEnv_formula hnl_e hnl
    have h4 := Derives.wellTyped_substEnv_formula hnl_e hwt
    first | exact .boolCases h1 h2 h3 h4 | exact .natInd h1 h2 h3 h4 | exact .listInd _ h1 h2 h3 h4
  | andIntro _ _ ihA ihB =>
    exact fun hty hnl hΔ ↦ by
      simp only [Formula.substEnv_and]; exact .andIntro (ihA hty hnl hΔ) (ihB hty hnl hΔ)
  | andElim0 _ ih => exact fun hty hnl hΔ ↦ .andElim0 (by simpa using ih hty hnl hΔ)
  | andElim1 _ ih => exact fun hty hnl hΔ ↦ .andElim1 (by simpa using ih hty hnl hΔ)
  | impIntro hA hnl hwt _ ihB =>
    intro env Δ hty hnl_e hΔ; simp only [Formula.substEnv_imp]
    refine (mkV hty hnl_e hA hnl hwt).impIntro (ihB hty hnl_e fun C hC ↦ ?_)
    rcases List.mem_cons.mp hC with rfl | hmem
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hΔ C hmem)
  | impElim _ _ ihAB ihA =>
    exact fun hty hnl hΔ ↦ .impElim (by simpa using ihAB hty hnl hΔ) (ihA hty hnl hΔ)
  | @allIntro _ σ z A' hA hbv hnl hwt hzA hzΓ _ ih =>
    intro env Δ hty hnl_e hΔ; let y := freshVar ((A'.substEnv env) :: Δ)
    have hsub := ih (env := substEnvExtendHA z σ y env) (Δ := Δ)
      (fun x τ ↦ by by_cases h : x = z ∧ τ = σ <;> simp [substEnvExtendHA, h, hty])
      (fun x τ ↦ by by_cases h : x = z ∧ τ = σ <;> simp [substEnvExtendHA, h, hnl_e])
      fun B hB ↦ by rw [substEnvExtendHA_eq (hzΓ B hB)]; exact hΔ B hB
    have hfn : substEnvExtendHA z σ y env =
        fun x τ ↦ if x = z ∧ τ = σ then .fvar y σ else env x τ :=
      funext fun x ↦ funext fun τ ↦ by simp [substEnvExtendHA, eq_comm]
    rw [hfn, Formula.substEnv_openFormula_fvar hnl_e hzA] at hsub
    simp only [Formula.substEnv_all]
    exact .allIntro (System.hasFormula_substEnv hty hA) (bvarHasType_substEnv_formula hnl_e hbv)
      (Derives.noLooseBVar_substEnv_formula hnl_e hnl)
      (Derives.wellTyped_substEnv_formula hnl_e hwt)
      (freshVar_spec List.mem_cons_self σ)
      (fun B hB ↦ freshVar_spec (List.mem_cons_of_mem _ hB) σ) hsub
  | @allElim _ τ t A ht htnl _ _ ih =>
    intro env Δ hty hnl hΔ; have hsub := ih hty hnl hΔ; simp only [Formula.substEnv_all] at hsub
    rw [Formula.substEnv_openFormula hnl]
    exact dAllE hsub (by rw [Term.typeOf_substEnv hty, ht]) (Term.noLooseBVar_substEnv hnl htnl)
  | botPlus hsys => cases hsys
  | orIntro0 hsys hB hBnl hBwt _ ihA =>
    exact fun hty hnl hΔ ↦ by
      simp only [Formula.substEnv_or]
      exact (mkV hty hnl hB hBnl hBwt).orI0 hsys (ihA hty hnl hΔ)
  | orIntro1 hsys hA hAnl hAwt _ ihB =>
    exact fun hty hnl hΔ ↦ by
      simp only [Formula.substEnv_or]
      exact (mkV hty hnl hA hAnl hAwt).orI1 hsys (ihB hty hnl hΔ)
  | orElim hsys _ _ _ ih1 ih2 ih3 =>
    exact fun hty hnl hΔ ↦ .orElim hsys (by simpa using ih1 hty hnl hΔ)
      (by simpa using ih2 hty hnl hΔ) (by simpa using ih3 hty hnl hΔ)
  | @existsIntro _ τ t A hsys ht htnl hA hbv hnl hwt _ ih =>
    intro env Δ hty hnl_e hΔ; have hsub := ih hty hnl_e hΔ
    rw [Formula.substEnv_openFormula hnl_e] at hsub; simp only [Formula.substEnv_ex]
    exact .existsIntro hsys (by rw [Term.typeOf_substEnv hty, ht])
      (Term.noLooseBVar_substEnv hnl_e htnl) (System.hasFormula_substEnv hty hA)
      (bvarHasType_substEnv_formula hnl_e hbv) (Derives.noLooseBVar_substEnv_formula hnl_e hnl)
      (Derives.wellTyped_substEnv_formula hnl_e hwt) hsub
  | @existsElim _ σ z A' C' hsys hzA hzC hzΓ _ _ ih1 ih2 =>
    intro env Δ hty hnl_e hΔ; let y := freshVar ((A'.substEnv env) :: (C'.substEnv env) :: Δ)
    have hfn :
        substEnvExtendHA z σ y env = fun x τ ↦ if x = z ∧ τ = σ then .fvar y σ else env x τ :=
      funext fun x ↦ funext fun τ ↦ by simp [substEnvExtendHA, eq_comm]
    have hsub2 := ih2 (env := substEnvExtendHA z σ y env)
      (Δ := (A'.substEnv env).openFormula 0 (.fvar y σ) :: Δ)
      (fun x τ ↦ by by_cases h : x = z ∧ τ = σ <;> simp [substEnvExtendHA, h, hty])
      (fun x τ ↦ by by_cases h : x = z ∧ τ = σ <;> simp [substEnvExtendHA, h, hnl_e])
      fun B hB ↦ by
        rcases List.mem_cons.mp hB with rfl | hmem
        · rw [hfn, Formula.substEnv_openFormula_fvar hnl_e hzA]; exact List.mem_cons_self
        · rw [substEnvExtendHA_eq (hzΓ B hmem)]; exact List.mem_cons_of_mem _ (hΔ B hmem)
    rw [substEnvExtendHA_eq hzC] at hsub2
    exact .existsElim hsys (freshVar_spec List.mem_cons_self σ)
      (freshVar_spec (List.mem_cons_of_mem _ List.mem_cons_self) σ)
      (fun B hB ↦ freshVar_spec (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hB)) σ)
      (by simpa using ih1 hty hnl_e hΔ) hsub2
  | lem hsys => cases hsys

private lemma derives_cut_list {sys : System} {Γ Δ : List Formula} {A : Formula}
    (hΓ : ∀ B ∈ Γ, Derives sys [] B) (h : Derives sys (Γ ++ Δ) A) : Derives sys Δ A := by
  induction Γ generalizing Δ with
  | nil => exact h
  | cons B Bs ih =>
    have hB : Derives sys (Bs ++ Δ) B := Derives.dWeak (hΓ B List.mem_cons_self) (fun _ hm ↦ by
      cases hm)
    exact ih (fun C hC ↦ hΓ C (List.mem_cons_of_mem _ hC)) (Derives.cut hB h)

private lemma derives_san_subst_empty {b : Bool} {nDef : Term} (hn_cl : nDef.isClosed = true)
    (hn_ty : nDef.typeOf = some .nat) {Γ : List Formula} {A : Formula} (h : Derives .HA Γ A)
    {env : ℕ → Ty → Term} (henv : ∀ x σ, RelComp σ (env x σ))
    (hΓ : ∀ B ∈ Γ, Slash ((sanFormula b nDef [] B).substEnv env)) :
    Derives .HA [] ((sanFormula b nDef [] A).substEnv env) := by
  have h1 := sanDerives b hn_cl hn_ty h
  have h2 := derives_ha_substEnv_weakening h1 (env := env)
    (Δ := (Γ.map (sanFormula b nDef [])).map (·.substEnv env))
    (fun x σ ↦ (henv x σ).ty) (fun x σ ↦ (henv x σ).nl)
    (fun B hB ↦ List.mem_map_of_mem hB)
  have hcut : ∀ B ∈ (Γ.map (sanFormula b nDef [])).map (·.substEnv env), Derives .HA [] B := by
    intro B hB
    rcases List.mem_map.mp hB with ⟨C, hC, rfl⟩
    rcases List.mem_map.mp hC with ⟨D, hD, rfl⟩
    exact (hΓ D hD).derives
  exact derives_cut_list hcut (by simpa using h2)

/-! ### Sanitized Kleene--Aczel Adequacy -/

private lemma openTerm_substBVar_nat {s : Term} (hs : s.noLooseBVar 0 = true) :
    ∀ (t : Term) (m : ℕ), t.noLooseBVar (m + 1) = true →
      (t.substBVar m (.app .succ (.bvar 0 .nat))).openTerm m s = t.openTerm m (.app .succ s)
  | .bvar i _, m, ht => by
    simp only [Term.noLooseBVar_bvar, decide_eq_true_eq] at ht
    by_cases him : i = m
    · subst him; simp
    · simp [him]
  | .pair t₁ t₂, m, ht => by
    simp only [Term.noLooseBVar_pair, Bool.and_eq_true] at ht
    simp [openTerm_substBVar_nat hs t₁ m ht.1, openTerm_substBVar_nat hs t₂ m ht.2]
  | .app t₁ t₂, m, ht => by
    simp only [Term.noLooseBVar_app, Bool.and_eq_true] at ht
    simp [openTerm_substBVar_nat hs t₁ m ht.1, openTerm_substBVar_nat hs t₂ m ht.2]
  | .lam σ body, m, ht => by
    simp only [Term.noLooseBVar_lam] at ht
    simp [openTerm_substBVar_nat hs body (m + 1) ht]
  | .fvar _ _, _, _ | .tt, _, _ | .ff, _, _ | .zero, _, _ | .succ, _, _ | .nil _, _, _
  | .cons _, _, _ | .split _ _ _, _, _ | .cases _, _, _ | .recNat _, _, _ | .recList _ _, _, _ =>
    by simp

private lemma openFormula_substBVar_nat {s : Term} (hs : s.noLooseBVar 0 = true)
    {A : Formula} (hA : A.noLooseBVar 1 = true) :
    (A.substBVar 0 (.app .succ (.bvar 0 .nat))).openFormula 0 s =
      A.openFormula 0 (.app .succ s) := by
  suffices h : ∀ (A : Formula) (m : ℕ), A.noLooseBVar (m + 1) = true →
      (A.substBVar m (.app .succ (.bvar 0 .nat))).openFormula m s =
        A.openFormula m (.app .succ s) from h A 0 hA
  intro A; induction A with
  | atom t => intro m ht; simpa using openTerm_substBVar_nat hs t m (by simpa using ht)
  | all _ _ ih | ex _ _ ih =>
    intro m hA; simp only [Formula.noLooseBVar_all, Formula.noLooseBVar_ex] at hA
    simp [ih (m + 1) hA]
  | _ => simp_all

private lemma openTerm_substBVar_cons (ρ : Ty) {a l : Term} (ha : a.noLooseBVar 0 = true)
    (hl : l.noLooseBVar 0 = true) : ∀ (t : Term) (m : ℕ), t.noLooseBVar (m + 1) = true →
      ((t.substBVar m (.app (.app (.cons ρ) (.bvar 1 ρ)) (.bvar 0 (.list ρ)))).openTerm
        (m + 1) a).openTerm m l = t.openTerm m (.app (.app (.cons ρ) a) l)
  | .bvar i _, m, ht => by
    simp only [Term.noLooseBVar_bvar, decide_eq_true_eq] at ht
    by_cases him : i = m
    · subst him
      simp only [Term.substBVar_bvar, ↓reduceIte, Term.liftBVar_app, Term.liftBVar_cons,
        Term.liftBVar_bvar, Nat.zero_le, ↓reduceIte, Term.openTerm_app, Term.openTerm_cons,
        Term.openTerm_bvar]
      simp [show 1 + i = i + 1 by omega,
        Term.openTerm_of_noLooseBVar (Term.noLooseBVar_mono (Nat.zero_le i) _ ha)]
    · have hne : i ≠ m + 1 := by omega
      simp [him, hne]
  | .pair t₁ t₂, m, ht => by
    simp only [Term.noLooseBVar_pair, Bool.and_eq_true] at ht
    simp [openTerm_substBVar_cons ρ ha hl t₁ m ht.1, openTerm_substBVar_cons ρ ha hl t₂ m ht.2]
  | .app t₁ t₂, m, ht => by
    simp only [Term.noLooseBVar_app, Bool.and_eq_true] at ht
    simp [openTerm_substBVar_cons ρ ha hl t₁ m ht.1, openTerm_substBVar_cons ρ ha hl t₂ m ht.2]
  | .lam σ body, m, ht => by
    simp only [Term.noLooseBVar_lam] at ht
    simp [openTerm_substBVar_cons ρ ha hl body (m + 1) ht]
  | .fvar _ _, _, _ | .tt, _, _ | .ff, _, _ | .zero, _, _ | .succ, _, _ | .nil _, _, _
  | .cons _, _, _ | .split _ _ _, _, _ | .cases _, _, _ | .recNat _, _, _ | .recList _ _, _, _ =>
    by simp

private lemma openFormula_substBVar_cons (ρ : Ty) {a l : Term} (ha : a.noLooseBVar 0 = true)
    (hl : l.noLooseBVar 0 = true) {A : Formula} (hA : A.noLooseBVar 1 = true) :
    ((A.substBVar 0 (.app (.app (.cons ρ) (.bvar 1 ρ)) (.bvar 0 (.list ρ)))).openFormula 1 a
      ).openFormula 0 l = A.openFormula 0 (.app (.app (.cons ρ) a) l) := by
  suffices h : ∀ (A : Formula) (m : ℕ), A.noLooseBVar (m + 1) = true →
      ((A.substBVar m (.app (.app (.cons ρ) (.bvar 1 ρ)) (.bvar 0 (.list ρ)))).openFormula
        (m + 1) a).openFormula m l = A.openFormula m (.app (.app (.cons ρ) a) l) from h A 0 hA
  intro A; induction A with
  | atom t => intro m ht; simpa using openTerm_substBVar_cons ρ ha hl t m (by simpa using ht)
  | all _ _ ih | ex _ _ ih =>
    intro m hA; simp only [Formula.noLooseBVar_all, Formula.noLooseBVar_ex] at hA
    simp [ih (m + 1) hA]
  | _ => simp_all

private lemma derives_san_slash (b : Bool) {nDef : Term} (hn_cl : nDef.isClosed = true)
    (hn_wt : nDef.bvarWellTyped = true) (hn_ty : nDef.typeOf = some .nat)
    (_hn_rc : RelComp .nat nDef) {Γ : List Formula} {A : Formula} (h : Derives .HA Γ A) :
    ∀ env : ℕ → Ty → Term, (∀ x σ, RelComp σ (env x σ)) →
      (∀ B ∈ Γ, Slash ((sanFormula b nDef [] B).substEnv env)) →
      Slash ((sanFormula b nDef [] A).substEnv env) := by
  induction h with
  | assume _ _ _ hmem => exact fun _ _ hΓ ↦ hΓ _ hmem
  | truth =>
    intro env henv _
    have hd := derives_san_subst_empty (b := b) hn_cl hn_ty (.truth (sys := .HA) (Γ := [])) henv
      (fun _ hm ↦ by cases hm)
    simp only [Formula.top_def, sanFormula_atom, sanTerm_tt, Formula.substEnv_atom,
      Term.substEnv_tt] at hd ⊢
    exact (slash_atom_iff .tt).mpr ⟨hd.valid_of_derives, hd⟩
  | conv hs hsnl hconv h1 =>
    intro env henv hΓ
    have hd := derives_san_subst_empty hn_cl hn_ty (.conv hs hsnl hconv h1) henv hΓ
    simp only [sanFormula_atom, Formula.substEnv_atom] at hd ⊢
    exact (slash_atom_iff _).mpr ⟨hd.valid_of_derives, hd⟩
  | @boolCases Γ' A₀ hA₀ hbv hnl hwt =>
    intro env henv hΓ
    have h1 := Derives.boolCases (sys := .HA) (Γ := Γ') hA₀ hbv hnl hwt
    have hd := derives_san_subst_empty (b := b) hn_cl hn_ty h1 henv hΓ
    have hstt := sanFormula_openFormula (b := b) (nDef := nDef) hn_cl hnl hbv
      (by simp : Term.tt.noLooseBVar 0 = true)
    have hsff := sanFormula_openFormula (b := b) (nDef := nDef) hn_cl hnl hbv
      (by simp : Term.ff.noLooseBVar 0 = true)
    have heqtt := sanFormula_eq_of_nl (b := b) (nDef := nDef) (env := []) (env' := [.bool])
      (noLooseBVar_openFormula (Term.noLooseBVar_tt 0) hnl)
    have heqff := sanFormula_eq_of_nl (b := b) (nDef := nDef) (env := []) (env' := [.bool])
      (noLooseBVar_openFormula (Term.noLooseBVar_ff 0) hnl)
    simp only [List.length_nil, List.nil_append] at heqtt heqff
    let B' := (sanFormula b nDef [.bool] A₀).substEnv env
    have hBv : System.HA.HasFormula B' = true := System.hasFormula_substEnv
      (fun x σ ↦ (henv x σ).ty) (sanFormula_hasFormula hn_ty hA₀)
    have hBbv : B'.bvarHasType 0 .bool = true := bvarHasType_substEnv_formula
      (fun x σ ↦ (henv x σ).nl)
      (by simpa only [mapTy_bool] using sanFormula_bv_lt hn_cl (m := 0) (env := [.bool]) rfl A₀)
    have hBnl : B'.noLooseBVar 1 = true := Derives.noLooseBVar_substEnv_formula
      (fun x σ ↦ (henv x σ).nl) (sanFormula_nl hn_cl hnl)
    have hBwt : B'.WellTyped = true := Derives.wellTyped_substEnv_formula
      (fun x σ ↦ (henv x σ).nl) (sanFormula_wt hn_cl [.bool] A₀)
    have hAllEq : (sanFormula b nDef [] (.all .bool (.imp (A₀.openFormula 0 .tt)
          (.imp (A₀.openFormula 0 .ff) A₀)))).substEnv env =
        .all .bool (.imp (B'.openFormula 0 .tt) (.imp (B'.openFormula 0 .ff) B')) := by
      simp only [sanFormula_all, sanFormula_imp, mapTy_bool, heqtt, heqff, hstt, hsff,
        sanTerm_tt, sanTerm_ff, Formula.substEnv_all, Formula.substEnv_imp]
      rw [Formula.substEnv_openFormula (fun x σ ↦ (henv x σ).nl),
        Formula.substEnv_openFormula (fun x σ ↦ (henv x σ).nl), Term.substEnv_tt, Term.substEnv_ff]
    rw [hAllEq] at hd ⊢
    refine (slash_all_iff .bool _).mpr ⟨hd.valid_of_derives, hd, fun t ht ↦ ?_⟩
    have hn0 : (B'.openFormula 0 .tt).noLooseBVar 0 = true := noLooseBVar_openFormula (by simp) hBnl
    have hn1 : (B'.openFormula 0 .ff).noLooseBVar 0 = true := noLooseBVar_openFormula (by simp) hBnl
    have ht1 : Derives .HA [] (.imp (B'.openFormula 0 .tt) (.imp (B'.openFormula 0 .ff)
        (B'.openFormula 0 t))) := by
      have d := dAllE hd ht.ty ht.nl
      rwa [Formula.openFormula_imp, Formula.openFormula_imp,
        Formula.openFormula_of_noLooseBVar hn0, Formula.openFormula_of_noLooseBVar hn1] at d
    obtain ⟨_, v12⟩ := valid_imp_iff.mp ht1.valid_of_derives
    rw [Formula.openFormula_imp, Formula.openFormula_imp,
      Formula.openFormula_of_noLooseBVar hn0, Formula.openFormula_of_noLooseBVar hn1]
    simp only [slash_imp_iff]
    refine ⟨ht1.valid_of_derives, ht1, fun hStt ↦ ⟨v12, .impElim ht1 hStt.derives, fun hSff ↦ ?_⟩⟩
    rcases (relComp_bool_iff.mp ht).2 with htt | hff
    · exact slash_open_conv hBv hBbv hBnl hBwt (by simp) (by simp) ht.ty ht.nl htt.symm hStt
    · exact slash_open_conv hBv hBbv hBnl hBwt (by simp) (by simp) ht.ty ht.nl hff.symm hSff
  | @natInd Γ' A₀ hA₀ hbv hnl hwt =>
    intro env henv hΓ
    have h1 := Derives.natInd (sys := .HA) (Γ := Γ') hA₀ hbv hnl hwt
    have hd := derives_san_subst_empty (b := b) hn_cl hn_ty h1 henv hΓ
    let uS : Term := .app .succ (.bvar 0 .nat)
    have hsu : (A₀.substBVar 0 uS).noLooseBVar 1 = true := by
      simpa using noLooseBVar_substBVar (k := 0) (m := 1) (u := uS) (by simp [uS]) hnl
    have heq0 := sanFormula_eq_of_nl (b := b) (nDef := nDef) (env := []) (env' := [.nat])
      (noLooseBVar_openFormula (Term.noLooseBVar_zero 0) hnl)
    have heqA := sanFormula_eq_of_nl (b := b) (nDef := nDef) (env := [.nat]) (env' := [.nat]) hnl
    have heqS := sanFormula_eq_of_nl (b := b) (nDef := nDef) (env := [.nat]) (env' := [.nat]) hsu
    have h0 := sanFormula_openFormula (b := b) (nDef := nDef) hn_cl hnl hbv
      (by simp : Term.zero.noLooseBVar 0 = true)
    have hs := sanFormula_substBVar (b := b) (nDef := nDef) hn_cl (pEnv := []) (env' := [.nat])
      (u := uS) hnl hbv fun qEnv ↦ by simp [uS, Term.liftBVar_bvar]
    simp only [List.length_nil, List.nil_append, List.singleton_append] at heq0 heqA heqS hs
    simp only [uS, sanTerm_app, sanTerm_succ, sanTerm_bvar, List.getElem?_cons_zero, ↓reduceIte,
      mapTy_nat] at hs
    let B' := (sanFormula b nDef [.nat] A₀).substEnv env
    have hBv : System.HA.HasFormula B' = true := System.hasFormula_substEnv
      (fun x σ ↦ (henv x σ).ty) (sanFormula_hasFormula hn_ty hA₀)
    have hBbv : B'.bvarHasType 0 .nat = true := bvarHasType_substEnv_formula
      (fun x σ ↦ (henv x σ).nl)
      (by simpa only [mapTy_nat] using sanFormula_bv_lt hn_cl (m := 0) (env := [.nat]) rfl A₀)
    have hBnl : B'.noLooseBVar 1 = true := Derives.noLooseBVar_substEnv_formula
      (fun x σ ↦ (henv x σ).nl) (sanFormula_nl hn_cl hnl)
    have hBwt : B'.WellTyped = true := Derives.wellTyped_substEnv_formula
      (fun x σ ↦ (henv x σ).nl) (sanFormula_wt hn_cl [.nat] A₀)
    have hStepEq :
        (sanFormula b nDef [.nat] (.all .nat (.imp A₀ (A₀.substBVar 0 uS)))).substEnv env =
        .all .nat (.imp B' (B'.substBVar 0 uS)) := by
      simp only [uS, sanFormula_all, sanFormula_imp, mapTy_nat, heqA, heqS, hs,
        Formula.substEnv_all, Formula.substEnv_imp]
      rw [Formula.substEnv_substBVar (fun x σ ↦ (henv x σ).nl)]
      simp [B']
    have hAllEq : (sanFormula b nDef [] (.all .nat (.imp (A₀.openFormula 0 .zero)
          (.imp (.all .nat (.imp A₀ (A₀.substBVar 0 uS))) A₀)))).substEnv env =
        .all .nat (.imp (B'.openFormula 0 .zero)
          (.imp (.all .nat (.imp B' (B'.substBVar 0 uS))) B')) := by
      simp only [sanFormula_all, sanFormula_imp, mapTy_nat, heq0, h0, sanTerm_zero,
        Formula.substEnv_all, Formula.substEnv_imp]
      rw [Formula.substEnv_openFormula (fun x σ ↦ (henv x σ).nl), Term.substEnv_zero]
      simp only [Formula.all.injEq, Formula.imp.injEq, true_and]
      exact ⟨rfl, by simpa [B', uS] using hStepEq, rfl⟩
    rw [hAllEq] at hd ⊢
    refine (slash_all_iff .nat _).mpr ⟨hd.valid_of_derives, hd, fun t ht ↦ ?_⟩
    have hn0 : (B'.openFormula 0 .zero).noLooseBVar 0 = true :=
      noLooseBVar_openFormula (by simp) hBnl
    have hnStep : (Formula.all .nat (.imp B' (B'.substBVar 0 uS))).noLooseBVar 0 = true := by
      simp [hBnl, noLooseBVar_substBVar (k := 0) (m := 1) (u := uS) (by simp [uS]) hBnl]
    have ht1 : Derives .HA [] (.imp (B'.openFormula 0 .zero)
        (.imp (.all .nat (.imp B' (B'.substBVar 0 uS))) (B'.openFormula 0 t))) := by
      have d := dAllE hd ht.ty ht.nl
      rwa [Formula.openFormula_imp, Formula.openFormula_imp,
        Formula.openFormula_of_noLooseBVar hn0, Formula.openFormula_of_noLooseBVar hnStep] at d
    obtain ⟨_, v12⟩ := valid_imp_iff.mp ht1.valid_of_derives
    rw [Formula.openFormula_imp, Formula.openFormula_imp,
      Formula.openFormula_of_noLooseBVar hn0, Formula.openFormula_of_noLooseBVar hnStep]
    simp only [slash_imp_iff]
    refine ⟨ht1.valid_of_derives, ht1, fun hS0 ↦
      ⟨v12, .impElim ht1 hS0.derives, fun hSStep ↦ ?_⟩⟩
    obtain ⟨k, hk⟩ := (relComp_nat_iff.mp ht).2
    have hSk : ∀ n : ℕ, Slash (B'.openFormula 0 (.numeral n)) := by
      intro n; induction n with
      | zero => simpa [Term.numeral_zero] using hS0
      | succ m ihm =>
        have hSm := ((slash_all_iff .nat _).mp hSStep).2.2 (.numeral m) (relComp_numeral m)
        simp only [Formula.openFormula_imp, slash_imp_iff, uS,
          openFormula_substBVar_nat (Term.isClosed_imp_noLooseBVar (Term.isClosed_numeral m))
            hBnl] at hSm
        simpa [Term.numeral_succ] using hSm.2.2 ihm
    exact slash_open_conv hBv hBbv hBnl hBwt (Term.typeOf_numeral k)
      (Term.isClosed_imp_noLooseBVar (Term.isClosed_numeral k)) ht.ty ht.nl hk.symm (hSk k)
  | @listInd Γ' ρ A₀ hA₀ hbv hnl hwt =>
    intro env henv hΓ
    have h1 := Derives.listInd (sys := .HA) (Γ := Γ') ρ hA₀ hbv hnl hwt
    have hd := derives_san_subst_empty (b := b) hn_cl hn_ty h1 henv hΓ
    let uC : Term := .app (.app (.cons ρ) (.bvar 1 ρ)) (.bvar 0 (.list ρ))
    have hsu : (A₀.substBVar 0 uC).noLooseBVar 2 = true := by
      simpa using noLooseBVar_substBVar (k := 0) (m := 2) (u := uC) (by simp [uC]) hnl
    have heqn := sanFormula_eq_of_nl (b := b) (nDef := nDef) (env := []) (env' := [.list ρ])
      (noLooseBVar_openFormula (Term.noLooseBVar_nil 0 ρ) hnl)
    have heqA := sanFormula_eq_of_nl (b := b) (nDef := nDef) (env := [.list ρ])
      (env' := [ρ, .list ρ]) hnl
    have heqS2 := sanFormula_eq_of_nl (b := b) (nDef := nDef) (env := [.list ρ, ρ])
      (env' := [.list ρ]) hsu
    have hn := sanFormula_openFormula (b := b) (nDef := nDef) hn_cl hnl hbv
      (by simp : (Term.nil ρ).noLooseBVar 0 = true)
    have hs := sanFormula_substBVar (b := b) (nDef := nDef) hn_cl (pEnv := [])
      (env' := [.list ρ, ρ]) (u := uC) hnl hbv fun qEnv ↦ by
        simp only [uC, sanTerm_app, sanTerm_cons, sanTerm_bvar, Term.liftBVar_app,
          Term.liftBVar_cons, Term.liftBVar_bvar, Nat.zero_le, ↓reduceIte]
        rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
        simp
    simp only [List.length_nil, List.nil_append] at heqn hs
    simp only [List.singleton_append] at heqA
    simp only [List.cons_append, List.nil_append] at heqS2
    simp only [uC, sanTerm_app, sanTerm_cons, sanTerm_bvar, List.getElem?_cons_zero,
      List.getElem?_cons_succ, ↓reduceIte, mapTy_list] at hs
    let B' := (sanFormula b nDef [.list ρ] A₀).substEnv env
    let ρ' := mapTy b ρ
    let uC' : Term := .app (.app (.cons ρ') (.bvar 1 ρ')) (.bvar 0 (.list ρ'))
    have hBv : System.HA.HasFormula B' = true := System.hasFormula_substEnv
      (fun x σ ↦ (henv x σ).ty) (sanFormula_hasFormula hn_ty hA₀)
    have hBbv : B'.bvarHasType 0 (.list ρ') = true := bvarHasType_substEnv_formula
      (fun x σ ↦ (henv x σ).nl)
      (by simpa only [mapTy_list] using sanFormula_bv_lt hn_cl (m := 0) (env := [.list ρ]) rfl A₀)
    have hBnl : B'.noLooseBVar 1 = true := Derives.noLooseBVar_substEnv_formula
      (fun x σ ↦ (henv x σ).nl) (sanFormula_nl hn_cl hnl)
    have hBwt : B'.WellTyped = true := Derives.wellTyped_substEnv_formula
      (fun x σ ↦ (henv x σ).nl) (sanFormula_wt hn_cl [.list ρ] A₀)
    have hStepEq :
        (sanFormula b nDef [.list ρ]
          (.all ρ (.all (.list ρ) (.imp A₀ (A₀.substBVar 0 uC))))).substEnv env =
        .all ρ' (.all (.list ρ') (.imp B' (B'.substBVar 0 uC'))) := by
      simp only [uC, uC', ρ', sanFormula_all, sanFormula_imp, mapTy_list, heqA, heqS2, hs,
        Formula.substEnv_all, Formula.substEnv_imp]
      rw [Formula.substEnv_substBVar (fun x σ ↦ (henv x σ).nl)]
      simp [B']
    have hAllEq : (sanFormula b nDef [] (.all (.list ρ) (.imp (A₀.openFormula 0 (.nil ρ))
          (.imp (.all ρ (.all (.list ρ) (.imp A₀ (A₀.substBVar 0 uC)))) A₀)))).substEnv env =
        .all (.list ρ') (.imp (B'.openFormula 0 (.nil ρ'))
          (.imp (.all ρ' (.all (.list ρ') (.imp B' (B'.substBVar 0 uC')))) B')) := by
      simp only [sanFormula_all, sanFormula_imp, mapTy_list, heqn, hn, sanTerm_nil, ρ',
        Formula.substEnv_all, Formula.substEnv_imp]
      rw [Formula.substEnv_openFormula (fun x σ ↦ (henv x σ).nl), Term.substEnv_nil]
      simp only [Formula.all.injEq, Formula.imp.injEq, true_and]
      exact ⟨rfl, by simpa [B', uC', ρ'] using hStepEq, rfl⟩
    rw [hAllEq] at hd ⊢
    refine (slash_all_iff (.list ρ') _).mpr ⟨hd.valid_of_derives, hd, fun t ht ↦ ?_⟩
    have hn0 : (B'.openFormula 0 (.nil ρ')).noLooseBVar 0 = true :=
      noLooseBVar_openFormula (by simp) hBnl
    have hBnl2 : B'.noLooseBVar 2 = true := Formula.noLooseBVar_mono (by decide) B' hBnl
    have hnStep :
        (Formula.all ρ' (.all (.list ρ') (.imp B' (B'.substBVar 0 uC')))).noLooseBVar 0 = true := by
      have hsub := noLooseBVar_substBVar (k := 0) (m := 2) (u := uC') (by simp [uC']) hBnl
      simp only [Nat.zero_add] at hsub
      simp [hBnl2, hsub]
    have ht1 : Derives .HA [] (.imp (B'.openFormula 0 (.nil ρ'))
        (.imp (.all ρ' (.all (.list ρ') (.imp B' (B'.substBVar 0 uC'))))
          (B'.openFormula 0 t))) := by
      have d := dAllE hd ht.ty ht.nl
      rwa [Formula.openFormula_imp, Formula.openFormula_imp,
        Formula.openFormula_of_noLooseBVar hn0, Formula.openFormula_of_noLooseBVar hnStep] at d
    obtain ⟨_, v12⟩ := valid_imp_iff.mp ht1.valid_of_derives
    rw [Formula.openFormula_imp, Formula.openFormula_imp,
      Formula.openFormula_of_noLooseBVar hn0, Formula.openFormula_of_noLooseBVar hnStep]
    simp only [slash_imp_iff]
    refine ⟨ht1.valid_of_derives, ht1, fun hSnil ↦
      ⟨v12, .impElim ht1 hSnil.derives, fun hSStep ↦ ?_⟩⟩
    obtain ⟨ts, hts, htl⟩ := (relComp_list_iff.mp ht).2
    have hSts : ∀ ls : List Term, (∀ a ∈ ls, RelComp ρ' a) →
        Slash (B'.openFormula 0 (.termList ρ' ls)) := by
      intro ls hls; induction ls with
      | nil => simpa using hSnil
      | cons x xs ihxs =>
        have hx := hls x List.mem_cons_self
        have hxs : ∀ a ∈ xs, RelComp ρ' a := fun a ha ↦ hls a (List.mem_cons_of_mem _ ha)
        have htl_xs := relComp_termList hxs
        have hS1 := ((slash_all_iff ρ' _).mp hSStep).2.2 x hx
        simp only [Formula.openFormula_all, slash_all_iff] at hS1
        have hS2 := hS1.2.2 (.termList ρ' xs) htl_xs
        simp only [Nat.zero_add, Formula.openFormula_imp, Formula.openFormula_of_noLooseBVar hBnl,
          uC'] at hS2
        rw [openFormula_substBVar_cons ρ' hx.nl htl_xs.nl hBnl] at hS2
        simp only [slash_imp_iff] at hS2
        simpa [Term.termList_cons] using hS2.2.2 (ihxs hxs)
    exact slash_open_conv hBv hBbv hBnl hBwt (Term.typeOf_termList fun a ha ↦ (hts a ha).ty)
      (relComp_termList hts).nl ht.ty ht.nl htl.symm (hSts ts hts)
  | andIntro _ _ ihA ihB =>
    intro env henv hΓ
    simpa only [sanFormula_and, Formula.substEnv_and, slash_and_iff] using
      ⟨ihA env henv hΓ, ihB env henv hΓ⟩
  | andElim0 _ ih =>
    intro env henv hΓ
    have h1 := ih env henv hΓ
    simp only [sanFormula_and, Formula.substEnv_and, slash_and_iff] at h1
    exact h1.1
  | andElim1 _ ih =>
    intro env henv hΓ
    have h1 := ih env henv hΓ
    simp only [sanFormula_and, Formula.substEnv_and, slash_and_iff] at h1
    exact h1.2
  | @impIntro Γ' A₀ B₀ hA₀ hnl hwt hB₀ ihB =>
    intro env henv hΓ
    have hd := derives_san_subst_empty (b := b) hn_cl hn_ty (.impIntro hA₀ hnl hwt hB₀) henv hΓ
    simp only [sanFormula_imp, Formula.substEnv_imp] at hd ⊢
    exact (slash_imp_iff _ _).mpr ⟨hd.valid_of_derives, hd, fun hSA ↦
      ihB env henv fun C hC ↦ (List.mem_cons.mp hC).elim (· ▸ hSA) (hΓ C)⟩
  | impElim _ _ ihAB ihA =>
    intro env henv hΓ
    have h1 := ihAB env henv hΓ
    simp only [sanFormula_imp, Formula.substEnv_imp, slash_imp_iff] at h1
    exact h1.2.2 (ihA env henv hΓ)
  | @allIntro Γ' τ x A₀ hA₀ hbv hnl hwt hxA₀ hxΓ' h1 ih =>
    intro env henv hΓ
    have hd := derives_san_subst_empty (b := b) hn_cl hn_ty
      (.allIntro hA₀ hbv hnl hwt hxA₀ hxΓ' h1) henv hΓ
    simp only [sanFormula_all, Formula.substEnv_all] at hd ⊢
    refine (slash_all_iff (mapTy b τ) _).mpr ⟨hd.valid_of_derives, hd, fun t ht ↦ ?_⟩
    let env' : ℕ → Ty → Term := fun y σ ↦
      if y = mapVar b x τ ∧ σ = mapTy b τ then t else env y σ
    have hΓ' : ∀ B ∈ Γ', Slash ((sanFormula b nDef [] B).substEnv env') := fun B hB ↦ by
      have hfx := sanFormula_hasFVar_false (b := b) (nDef := nDef) hn_cl (x := x) (σ := τ)
        (env := []) (hxΓ' B hB)
      rw [Formula.substEnv_congr (env₂ := env) fun y σ hy ↦ by
        have hne : ¬ (y = mapVar b x τ ∧ σ = mapTy b τ) := by
          rintro ⟨rfl, rfl⟩; rw [hfx] at hy; cases hy
        simp [env', hne]]
      exact hΓ B hB
    have hih := ih env' (fun y σ ↦ by
      by_cases h : y = mapVar b x τ ∧ σ = mapTy b τ
      · rcases h with ⟨rfl, rfl⟩; simpa [env'] using ht
      · simp [env', h, henv]) hΓ'
    rw [sanFormula_openFormula hn_cl hnl hbv (by simp : (Term.fvar x τ).noLooseBVar 0 = true)]
      at hih
    simp only [sanTerm_fvar] at hih
    rwa [Formula.substEnv_openFormula_fvar (fun y σ ↦ (henv y σ).nl)
      (sanFormula_hasFVar_false hn_cl hxA₀)] at hih
  | @allElim Γ' τ t A₀ ht htnl hAt hall ih =>
    intro env henv hΓ
    have hbv : A₀.bvarHasType 0 τ = true := by
      have hw := hall.wellTyped
      simp only [Formula.wellTyped_all, Bool.and_eq_true] at hw; exact hw.1
    have hnl : A₀.noLooseBVar 1 = true := by
      have hn := hall.noLooseBVar; simp only [Formula.noLooseBVar_all] at hn; exact hn
    have hSall := ih env henv hΓ
    simp only [sanFormula_all, Formula.substEnv_all, slash_all_iff] at hSall
    have hrc : RelComp (mapTy b τ) ((sanTerm b nDef [] t).substEnv env) := relComp_substEnv
      (fun y σ _ ↦ henv y σ) (sanTerm_nl hn_cl htnl) (sanTerm_bwt hn_cl hn_wt [] t)
      (sanTerm_typeOf hn_ty ht)
    have hSw := hSall.2.2 _ hrc
    rwa [← Formula.substEnv_openFormula (fun y σ ↦ (henv y σ).nl),
      ← sanFormula_openFormula hn_cl hnl hbv htnl] at hSw
  | botPlus hsys => cases hsys
  | orIntro0 hsys hB hBnl hBwt hA ihA =>
    intro env henv hΓ
    have hd := derives_san_subst_empty (b := b) hn_cl hn_ty
      (.orIntro0 hsys hB hBnl hBwt hA) henv hΓ
    simp only [sanFormula_or, Formula.substEnv_or] at hd ⊢
    exact (slash_or_iff _ _).mpr ⟨hd.valid_of_derives, .inl (ihA env henv hΓ)⟩
  | orIntro1 hsys hA hAnl hAwt hB ihB =>
    intro env henv hΓ
    have hd := derives_san_subst_empty (b := b) hn_cl hn_ty
      (.orIntro1 hsys hA hAnl hAwt hB) henv hΓ
    simp only [sanFormula_or, Formula.substEnv_or] at hd ⊢
    exact (slash_or_iff _ _).mpr ⟨hd.valid_of_derives, .inr (ihB env henv hΓ)⟩
  | orElim _ _ _ _ ih1 ih2 ih3 =>
    intro env henv hΓ
    have h1 := ih1 env henv hΓ; have h2 := ih2 env henv hΓ; have h3 := ih3 env henv hΓ
    simp only [sanFormula_or, sanFormula_imp, Formula.substEnv_or, Formula.substEnv_imp,
      slash_or_iff, slash_imp_iff] at h1 h2 h3
    exact h1.2.elim h2.2.2 h3.2.2
  | @existsIntro Γ' τ t A₀ hsys ht htnl hA₀ hbv hnl hwt h1 ih =>
    intro env henv hΓ
    have hd := derives_san_subst_empty (b := b) hn_cl hn_ty
      (.existsIntro hsys ht htnl hA₀ hbv hnl hwt h1) henv hΓ
    have hrc : RelComp (mapTy b τ) ((sanTerm b nDef [] t).substEnv env) := relComp_substEnv
      (fun y σ _ ↦ henv y σ) (sanTerm_nl hn_cl htnl) (sanTerm_bwt hn_cl hn_wt [] t)
      (sanTerm_typeOf hn_ty ht)
    have hSw := ih env henv hΓ
    rw [sanFormula_openFormula hn_cl hnl hbv htnl,
      Formula.substEnv_openFormula (fun y σ ↦ (henv y σ).nl)] at hSw
    simp only [sanFormula_ex, Formula.substEnv_ex] at hd ⊢
    exact (slash_ex_iff (mapTy b τ) _).mpr ⟨hd.valid_of_derives, _, hrc, hSw⟩
  | @existsElim Γ' τ x A₀ C hsys hxA₀ hxC hxΓ' hex hbody ihEx ihBody =>
    intro env henv hΓ
    have hbv : A₀.bvarHasType 0 τ = true := by
      have hw := hex.wellTyped; simp only [Formula.wellTyped_ex, Bool.and_eq_true] at hw; exact hw.1
    have hnl : A₀.noLooseBVar 1 = true := by
      have hn := hex.noLooseBVar; simp only [Formula.noLooseBVar_ex] at hn; exact hn
    have hSex := ihEx env henv hΓ
    simp only [sanFormula_ex, Formula.substEnv_ex, slash_ex_iff] at hSex
    obtain ⟨_, w, hw, hSw⟩ := hSex
    let env' : ℕ → Ty → Term := fun y σ ↦ if y = mapVar b x τ ∧ σ = mapTy b τ then w else env y σ
    have hΓ' : ∀ B ∈ A₀.openFormula 0 (.fvar x τ) :: Γ',
        Slash ((sanFormula b nDef [] B).substEnv env') := by
      intro B hB; rcases List.mem_cons.mp hB with rfl | hmem
      · rw [sanFormula_openFormula hn_cl hnl hbv (by simp : (Term.fvar x τ).noLooseBVar 0 = true)]
        simp only [sanTerm_fvar]
        rwa [Formula.substEnv_openFormula_fvar (fun y σ ↦ (henv y σ).nl)
          (sanFormula_hasFVar_false hn_cl hxA₀)]
      · have hfx := sanFormula_hasFVar_false (b := b) (nDef := nDef) hn_cl (x := x) (σ := τ)
          (env := []) (hxΓ' B hmem)
        rw [Formula.substEnv_congr (env₂ := env) fun y σ hy ↦ by
          have hne : ¬ (y = mapVar b x τ ∧ σ = mapTy b τ) := by
            rintro ⟨rfl, rfl⟩; rw [hfx] at hy; cases hy
          simp [env', hne]]
        exact hΓ B hmem
    have hC := ihBody env' (fun y σ ↦ by
      by_cases h : y = mapVar b x τ ∧ σ = mapTy b τ
      · rcases h with ⟨rfl, rfl⟩; simpa [env'] using hw
      · simp [env', h, henv]) hΓ'
    have hfxC := sanFormula_hasFVar_false (b := b) (nDef := nDef) hn_cl (x := x) (σ := τ)
      (env := []) hxC
    rwa [Formula.substEnv_congr (env₂ := env) fun y σ hy ↦ by
      have hne : ¬ (y = mapVar b x τ ∧ σ = mapTy b τ) := by
        rintro ⟨rfl, rfl⟩; rw [hfxC] at hy; cases hy
      simp [env', hne]] at hC
  | lem hsys => cases hsys

/-! ### Closed Disjunction and Existence Properties for $\mathsf{HA}^\omega$ -/

private lemma slash_closed_of_provable {A : Formula} (h : Provable .HA A)
    (hcl : A.isClosed = true) (hwt : A.bvarWellTyped = true) : Slash A := by
  have hd := (provable_iff _ _).mp h
  let env : ℕ → Ty → Term := fun _ σ ↦ canonTerm false (Term.numeral 0) σ
  have hs := derives_san_slash false (Term.isClosed_numeral 0) (Term.bvarWellTyped_numeral 0)
    (Term.typeOf_numeral 0) (relComp_numeral 0) hd env
    (fun _ σ ↦ by
      have hrc := relComp_canonTerm (b := false) (Term.isClosed_numeral 0)
        (Term.bvarWellTyped_numeral 0) (Term.typeOf_numeral 0) (relComp_numeral 0) σ
      simpa only [mapTy_false] using hrc)
    (fun _ hm ↦ by cases hm)
  have hsan := sanFormula_eq_self (b := false) (nDef := Term.numeral 0) (env := [])
    (Formula.isClosed_imp_noLooseBVar hcl) (Formula.isClosed_imp_hasFVar_false hcl) hwt
    hd.wellTyped (fun m _ hm ↦ by simp at hm) (.inl rfl)
  rw [hsan, Formula.isClosed_imp_substEnv_eq hcl] at hs
  exact hs

/-- **Closed Disjunction Property for $\mathsf{HA}^\omega$** (used in Proposition 3.3,
`ATrans.tex:695`): if $\mathsf{HA}^\omega \vdash A \vee B$ for closed, $\lambda$-well-typed
formulas $A$ and $B$, then $\mathsf{HA}^\omega \vdash A$ or $\mathsf{HA}^\omega \vdash B$. -/
theorem provable_HA_disjunctionProperty {A B : Formula} (h : Provable .HA (.or A B))
    (hAcl : A.isClosed = true) (hBcl : B.isClosed = true)
    (hAwt : A.bvarWellTyped = true) (hBwt : B.bvarWellTyped = true) :
    Provable .HA A ∨ Provable .HA B := by
  have hcl : (Formula.or A B).isClosed = true := by
    rw [Formula.isClosed_def, Formula.isClosedAt_or, Bool.and_eq_true]
    exact ⟨Formula.isClosed_def A ▸ hAcl, Formula.isClosed_def B ▸ hBcl⟩
  have hs := slash_closed_of_provable h hcl (by simp [hAwt, hBwt])
  exact ((slash_or_iff A B).mp hs).2.imp Slash.provable Slash.provable

/-- **Open-Variable Existence Property for $\mathsf{HA}^\omega$**: if
$\mathsf{HA}^\omega \vdash \exists_{x:\tau} A(x)$ for a locally closed, $\lambda$-well-typed
formula $\exists_{x:\tau} A(x)$, then there exists a term $t : \tau$ with only base type-variable
free variables and well-typed $\lambda$-binders such that $\mathsf{HA}^\omega \vdash A(t)$. -/
theorem provable_HA_existenceProperty_open {τ : Ty} {A : Formula} (h : Provable .HA (.ex τ A))
    (hAcl : A.isClosedAt 1 = true) (hAwt : A.bvarWellTyped = true) :
    ∃ t : Term, t.typeOf = some τ ∧ t.noLooseBVar 0 = true ∧ t.onlyVarFVars = true ∧
      t.bvarWellTyped = true ∧ Provable .HA (A.openFormula 0 t) := by
  have hcl : (Formula.ex τ A).isClosed = true := by
    rw [Formula.isClosed_def, Formula.isClosedAt_ex]; exact hAcl
  obtain ⟨_, t, ht, hAt⟩ := (slash_ex_iff τ A).mp (slash_closed_of_provable h hcl (by simp [hAwt]))
  exact ⟨t, ht.ty, ht.nl, ht.ov, ht.bwt, hAt.provable⟩

private lemma sanTerm_true_onlyVarFVars_bool {t : Term} (ht : t.onlyVarFVars = true) (x : ℕ)
    (σ : Ty) : (sanTerm true (Term.numeral 0) [] t).hasFVar x σ = true → σ = .bool := by
  suffices h : ∀ (env : List Ty) (t : Term), t.onlyVarFVars = true →
      (sanTerm true (Term.numeral 0) env t).hasFVar x σ = true → σ = .bool from h [] t ht
  intro env t ht hfv; induction t generalizing env with
  | fvar y α =>
    cases α <;> simp only [Term.onlyVarFVars_fvar] at ht <;> cases ht
    simp only [sanTerm_fvar, mapTy_var, ↓reduceIte, Term.hasFVar_fvar, decide_eq_true_eq] at hfv
    exact hfv.2
  | bvar i α =>
    simp only [sanTerm_bvar] at hfv; cases hget : env[i]? with
    | none => simp [hget] at hfv
    | some ρ =>
      by_cases hρ : ρ = α <;> simp only [hget, hρ, ↓reduceIte, Term.hasFVar_bvar] at hfv
      · cases hfv
      · exact absurd hfv (by
          simpa using Term.isClosed_imp_hasFVar_false
            (canonTerm_isClosed (Term.isClosed_numeral 0) α) x σ)
  | pair t₁ t₂ ih₁ ih₂ | app t₁ t₂ ih₁ ih₂ =>
    simp only [Term.onlyVarFVars_pair, Term.onlyVarFVars_app, Bool.and_eq_true] at ht
    simp only [sanTerm_pair, sanTerm_app, Term.hasFVar_pair, Term.hasFVar_app,
      Bool.or_eq_true] at hfv
    exact hfv.elim (ih₁ env ht.1) (ih₂ env ht.2)
  | lam α body ih =>
    simp only [Term.onlyVarFVars_lam] at ht
    simp only [sanTerm_lam, Term.hasFVar_lam] at hfv
    exact ih (α :: env) ht hfv
  | _ => simp at hfv

private lemma isClosed_substEnv_close {t : Term} (hnl : t.noLooseBVar 0 = true)
    (honly : ∀ x σ, t.hasFVar x σ = true → σ = .bool) :
    (t.substEnv (fun x σ ↦ match σ with | .bool => .ff | _ => .fvar x σ)).isClosed = true := by
  let env : ℕ → Ty → Term := fun x σ ↦ match σ with | .bool => .ff | _ => .fvar x σ
  rw [Term.isClosed_def, Term.isClosedAt_iff_noLooseBVar_and_hasFVar]
  refine ⟨Term.noLooseBVar_substEnv (fun _ σ ↦ by cases σ <;> simp) hnl, fun y α ↦ ?_⟩
  suffices aux : ∀ s : Term, (∀ x σ, s.hasFVar x σ = true → σ = .bool) →
      (s.substEnv env).hasFVar y α = false from aux t honly
  intro s hs; induction s with
  | fvar x σ => obtain rfl := hs x σ (by simp); simp [env]
  | pair _ _ ih₁ ih₂ | app _ _ ih₁ ih₂ =>
    simp [ih₁ (fun x σ h ↦ hs x σ (by simp [h])), ih₂ (fun x σ h ↦ hs x σ (by simp [h]))]
  | lam α body ih =>
    simp only [Term.substEnv_lam, Term.hasFVar_lam]
    exact ih fun x σ h ↦ hs x σ (by simp [h])
  | _ => simp

private lemma bvarWellTyped_substEnv {env : ℕ → Ty → Term}
    (hnl : ∀ x σ, (env x σ).noLooseBVar 0 = true)
    (hbwt : ∀ x σ, (env x σ).bvarWellTyped = true) {t : Term} (ht : t.bvarWellTyped = true) :
    (t.substEnv env).bvarWellTyped = true := by
  induction t with
  | fvar x σ => simp [hbwt x σ]
  | pair _ _ ih₁ ih₂ | app _ _ ih₁ ih₂ =>
    simp only [Term.bvarWellTyped_pair, Term.bvarWellTyped_app, Bool.and_eq_true] at ht
    simp [ih₁ ht.1, ih₂ ht.2]
  | lam σ body ih =>
    simp only [Term.bvarWellTyped_lam, Bool.and_eq_true] at ht
    simp [bvarHasType_substEnv hnl ht.1, ih ht.2]
  | _ => simp [ht]

/-- **Closed Existence Property for $\mathsf{HA}^\omega$**: if
$\mathsf{HA}^\omega \vdash \exists_{x:\tau} A(x)$ for a closed formula with no base type variables
$\tau, A$, then there exists a closed, $\lambda$-well-typed term $t : \tau$ such that
$\mathsf{HA}^\omega \vdash A(t)$. -/
theorem provable_HA_existenceProperty {τ : Ty} {A : Formula} (h : Provable .HA (.ex τ A))
    (hAcl : A.isClosedAt 1 = true) (hAwt : A.bvarWellTyped = true)
    (hτnv : τ.noTyVar = true) (hAnv : A.noTyVar = true) :
    ∃ t : Term, t.isClosed = true ∧ t.bvarWellTyped = true ∧ t.typeOf = some τ ∧
      Provable .HA (A.openFormula 0 t) := by
  obtain ⟨t₀, ht₀ty, ht₀nl, ht₀ov, _, hAt₀⟩ := provable_HA_existenceProperty_open h hAcl hAwt
  have hd0 := (provable_iff _ _).mp hAt₀
  have hsd := sanDerives true (Term.isClosed_numeral 0) (Term.typeOf_numeral 0) hd0
  have hd_ex := (provable_iff _ _).mp h
  have hwt_ex := hd_ex.wellTyped
  simp only [Formula.wellTyped_ex, Bool.and_eq_true] at hwt_ex
  rw [sanFormula_openFormula (Term.isClosed_numeral 0)
    (Formula.isClosedAt_imp_noLooseBVar hAcl) hwt_ex.1 ht₀nl] at hsd
  have hsanA : sanFormula true (Term.numeral 0) [τ] A = A :=
    sanFormula_eq_self (b := true) (nDef := Term.numeral 0) (env := [τ])
      (Formula.isClosedAt_imp_noLooseBVar hAcl)
      (fun x σ ↦ (Formula.isClosedAt_iff_noLooseBVar_and_hasFVar.mp hAcl).2 x σ)
      hAwt hwt_ex.2 (fun m α hm ↦ by cases m with | zero => simp_all | succ _ => simp at hm)
      (.inr hAnv)
  rw [hsanA] at hsd
  let envClose : ℕ → Ty → Term := fun x σ ↦ match σ with | .bool => .ff | _ => .fvar x σ
  have hdClose := derives_ha_substEnv_weakening hsd (env := envClose) (Δ := [])
    (fun _ σ ↦ by cases σ <;> simp [envClose]) (fun _ σ ↦ by cases σ <;> simp [envClose])
    (fun _ hm ↦ by cases hm)
  rw [Formula.substEnv_openFormula (fun _ σ ↦ by cases σ <;> simp [envClose]),
    Formula.substEnv_congr (env₂ := Term.fvar) (fun x σ hfv ↦
      absurd hfv (by simp [(Formula.isClosedAt_iff_noLooseBVar_and_hasFVar.mp hAcl).2 x σ])),
    Formula.substEnv_fvar_eq] at hdClose
  let t₁ := sanTerm true (Term.numeral 0) [] t₀
  let t₂ := t₁.substEnv envClose
  refine ⟨t₂, isClosed_substEnv_close (sanTerm_nl (Term.isClosed_numeral 0) ht₀nl)
      (sanTerm_true_onlyVarFVars_bool ht₀ov),
    bvarWellTyped_substEnv (fun _ σ ↦ by cases σ <;> simp [envClose])
      (fun _ σ ↦ by cases σ <;> simp [envClose])
      (sanTerm_bwt (Term.isClosed_numeral 0) (Term.bvarWellTyped_numeral 0) [] t₀),
    ?_, (provable_iff _ _).mpr hdClose⟩
  rw [Term.typeOf_substEnv (fun _ σ ↦ by cases σ <;> simp [envClose]),
    sanTerm_typeOf (Term.typeOf_numeral 0) ht₀ty, mapTy_eq_self (.inr hτnv)]

/-- **Numeral Existence Property for $\mathsf{HA}^\omega$**: if
$\mathsf{HA}^\omega \vdash \exists_{x:\mathbb{N}} A(x)$ for a closed, $\lambda$-well-typed formula
containing no base type variables, then $\mathsf{HA}^\omega \vdash A(\overline{n})$ for some
natural number $n$. -/
theorem provable_HA_existenceProperty_nat {A : Formula} (h : Provable .HA (.ex .nat A))
    (hAcl : A.isClosedAt 1 = true) (hAwt : A.bvarWellTyped = true) (hAnv : A.noTyVar = true) :
    ∃ n : ℕ, Provable .HA (A.openFormula 0 (.numeral n)) := by
  obtain ⟨t, htcl, htwt, htty, hAt⟩ :=
    provable_HA_existenceProperty h hAcl hAwt (by simp) hAnv
  obtain ⟨n, hn⟩ := nat_closed_conv_numeral htcl htwt htty
  have hd := (provable_iff _ _).mp h
  have hwt := hd.wellTyped; simp only [Formula.wellTyped_ex, Bool.and_eq_true] at hwt
  have hhas : System.HA.HasFormula A = true := by simpa using hd.hasFormula
  have hiff := derives_openFormula_conv_iff (Γ := []) hhas hwt.1
    (Formula.isClosedAt_imp_noLooseBVar hAcl) hwt.2 htty (Term.isClosed_imp_noLooseBVar htcl)
    (Term.typeOf_numeral n) (Term.isClosed_imp_noLooseBVar (Term.isClosed_numeral n)) hn
  exact ⟨n, (provable_iff _ _).mpr (.impElim (Derives.iff_mp hiff) ((provable_iff _ _).mp hAt))⟩

/-- **Boolean Existence Property for $\mathsf{HA}^\omega$**: if
$\mathsf{HA}^\omega \vdash \exists_{x:\mathbb{B}} A(x)$ for a closed, $\lambda$-well-typed formula
containing no base type variables, then $\mathsf{HA}^\omega \vdash A(\mathtt{tt})$ or
$\mathsf{HA}^\omega \vdash A(\mathtt{ff})$. -/
theorem provable_HA_existenceProperty_bool {A : Formula} (h : Provable .HA (.ex .bool A))
    (hAcl : A.isClosedAt 1 = true) (hAwt : A.bvarWellTyped = true) (hAnv : A.noTyVar = true) :
    Provable .HA (A.openFormula 0 .tt) ∨ Provable .HA (A.openFormula 0 .ff) := by
  obtain ⟨t, htcl, htwt, htty, hAt⟩ :=
    provable_HA_existenceProperty h hAcl hAwt (by simp) hAnv
  have hd := (provable_iff _ _).mp h
  have hwt := hd.wellTyped; simp only [Formula.wellTyped_ex, Bool.and_eq_true] at hwt
  have hhas : System.HA.HasFormula A = true := by simpa using hd.hasFormula
  rcases bool_closed_conv_tt_or_ff htcl htwt htty with htt | hff
  · have hiff := derives_openFormula_conv_iff (Γ := []) hhas hwt.1
      (Formula.isClosedAt_imp_noLooseBVar hAcl) hwt.2 htty (Term.isClosed_imp_noLooseBVar htcl)
      (by simp) (by simp) htt
    exact .inl ((provable_iff _ _).mpr (.impElim (Derives.iff_mp hiff) ((provable_iff _ _).mp hAt)))
  · have hiff := derives_openFormula_conv_iff (Γ := []) hhas hwt.1
      (Formula.isClosedAt_imp_noLooseBVar hAcl) hwt.2 htty (Term.isClosed_imp_noLooseBVar htcl)
      (by simp) (by simp) hff
    exact .inr ((provable_iff _ _).mpr (.impElim (Derives.iff_mp hiff) ((provable_iff _ _).mp hAt)))

end Papers.arxiv_2605_20452
