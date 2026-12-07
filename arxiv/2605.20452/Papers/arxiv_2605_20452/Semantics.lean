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
# Standard Finite-Type Set-Theoretic Model, Soundness, and Consistency

Set-theoretic semantics for finite types `Ty`, System T terms `Term`, and formulas `Formula`,
soundness of $\mathsf{PA}^\omega$ (and hence $\mathsf{NA}^\omega, \mathsf{MA}^\omega,
\mathsf{HA}^\omega$), and unconditional consistency `paOmega_isConsistent`.

## Main declarations

- `Papers.arxiv_2605_20452.Val`, `evalTerm`, `evalTermAs`, `evalFormula`, `ModelsStd`:
  standard set-theoretic finite-type interpretation.
- `Papers.arxiv_2605_20452.Derives.sound`, `Papers.arxiv_2605_20452.Provable.sound`:
  soundness of natural deduction in the standard model.
- `Papers.arxiv_2605_20452.paOmega_isConsistent`,
  `Papers.arxiv_2605_20452.exists_of_provable_PA_ex_nat_atom`: unconditional consistency
  $\mathsf{PA}^\omega \nvdash \mathbf{F}$ and standard-model witness extraction.

## Source correspondence

- `ATrans.tex` (`arXiv:2605.20452v3`, Section 3.1, Proposition 3.3;
  Section 3.2, Proposition 3.7).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_20452

/-! ### Standard Finite-Type Set-Theoretic Model and Consistency of $\mathsf{PA}^\omega$ -/

/-- Standard set-theoretic interpretation of finite types `Ty`. -/
@[expose] def Val : Ty → Type
  | .var _ => PUnit | .bool => Bool | .nat => ℕ | .list τ => List (Val τ)
  | .arrow τ ρ => Val τ → Val ρ | .prod τ ρ => Val τ × Val ρ

/-- Canonical inhabitant of every finite type `Val τ` (ensuring nonemptiness of every type). -/
@[expose] def Val.default : ∀ τ : Ty, Val τ
  | .var _ => ⟨⟩ | .bool => false | .nat => (0 : ℕ) | .list _ => []
  | .arrow _ ρ => fun _ ↦ Val.default ρ | .prod τ ρ => (Val.default τ, Val.default ρ)

/-- Looks up bound variable `i` at expected type `τ` in `benv`, defaulting to `Val.default τ`. -/
@[expose] def lookupBVar (benv : List (Σ τ : Ty, Val τ)) (i : ℕ) (τ : Ty) : Val τ :=
  match benv[i]? with
  | some ⟨σ, v⟩ => if h : σ = τ then h ▸ v else Val.default τ
  | none => Val.default τ

/-- Primitive recursion on `ℕ` in the standard set-theoretic model. -/
@[expose] def evalRecNat {α : Type} (b : α) (s : ℕ → α → α) : ℕ → α
  | 0 => b | n + 1 => s n (evalRecNat b s n)

/-- Structural recursion on `List α` in the standard set-theoretic model. -/
@[expose] def evalRecList {α β : Type} (b : β) (s : α → List α → β → β) : List α → β
  | [] => b | x :: xs => s x xs (evalRecList b s xs)

/-- Semantic application of two evaluated terms in the full type hierarchy. -/
@[expose] def evalAppVal : Sigma Val → Sigma Val → Sigma Val
  | ⟨.arrow τ ρ, f⟩, ⟨τ', a⟩ => if h : τ' = τ then ⟨ρ, f (h ▸ a)⟩ else ⟨ρ, Val.default ρ⟩
  | _, _ => ⟨.var 0, ⟨⟩⟩

/-- Evaluates a System T term in free-variable environment `fenv` and bound-variable stack
`benv`. -/
@[expose] def evalTerm (fenv : ℕ → ∀ τ : Ty, Val τ) (benv : List (Σ τ : Ty, Val τ)) :
    Term → Sigma Val
  | .fvar x τ => ⟨τ, fenv x τ⟩ | .bvar i τ => ⟨τ, lookupBVar benv i τ⟩
  | .pair t s =>
    let ⟨τ, vt⟩ := evalTerm fenv benv t; let ⟨ρ, vs⟩ := evalTerm fenv benv s; ⟨.prod τ ρ, (vt, vs)⟩
  | .tt => ⟨.bool, true⟩ | .ff => ⟨.bool, false⟩ | .zero => ⟨.nat, (0 : ℕ)⟩
  | .succ => ⟨.arrow .nat .nat, Nat.succ⟩ | .nil τ => ⟨.list τ, []⟩
  | .cons τ => ⟨.arrow τ (.arrow (.list τ) (.list τ)), fun x xs ↦ x :: xs⟩
  | .split ρ σ τ => ⟨.arrow (.prod ρ σ) (.arrow (.arrow ρ (.arrow σ τ)) τ), fun p f ↦ f p.1 p.2⟩
  | .cases τ => ⟨.arrow .bool (.arrow τ (.arrow τ τ)), fun b t s ↦ cond b t s⟩
  | .recNat τ =>
    ⟨.arrow .nat (.arrow τ (.arrow (.arrow .nat (.arrow τ τ)) τ)), fun n b s ↦ evalRecNat b s n⟩
  | .recList ρ τ =>
    ⟨.arrow (.list ρ) (.arrow τ (.arrow (.arrow ρ (.arrow (.list ρ) (.arrow τ τ))) τ)),
      fun l b s ↦ evalRecList b s l⟩
  | .app t s => evalAppVal (evalTerm fenv benv t) (evalTerm fenv benv s)
  | .lam τ body =>
    let ρ := (evalTerm fenv (⟨τ, Val.default τ⟩ :: benv) body).1
    ⟨.arrow τ ρ, fun a ↦
      let r := evalTerm fenv (⟨τ, a⟩ :: benv) body; if h : r.1 = ρ then h ▸ r.2 else Val.default ρ⟩

/-- Projects the semantic value of term `t` at expected type `τ`. -/
@[expose] def evalTermAs (fenv : ℕ → ∀ τ : Ty, Val τ) (benv : List (Σ τ : Ty, Val τ))
    (t : Term) (τ : Ty) : Val τ :=
  let r := evalTerm fenv benv t; if h : r.1 = τ then h ▸ r.2 else Val.default τ

private lemma evalAppVal_arrow {σ τ : Ty} (f : Val σ → Val τ) (a : Val σ) :
    evalAppVal ⟨.arrow σ τ, f⟩ ⟨σ, a⟩ = ⟨τ, f a⟩ := by simp [evalAppVal]
private lemma evalTerm_fst {fenv : ℕ → ∀ τ : Ty, Val τ} {benv : List (Σ τ : Ty, Val τ)}
    {t : Term} {τ : Ty} (ht : t.typeOf = some τ) : (evalTerm fenv benv t).1 = τ := by
  induction t generalizing benv τ with
  | pair t s _ _ =>
    simp only [Term.typeOf_pair] at ht
    cases h1 : t.typeOf <;> cases h2 : s.typeOf <;> simp_all [evalTerm]
  | app t s iht ihs =>
    simp only [Term.typeOf_app] at ht
    rcases h1 : t.typeOf with _ | (_ | _ | _ | _ | ⟨_, _⟩ | _) <;> simp only [h1] at ht
    all_goals try cases ht
    rcases h2 : s.typeOf with _ | _ <;> simp only [h2] at ht; · cases ht
    split at ht
    · next heq =>
      cases ht; subst heq; have e1 := iht (benv := benv) h1; have e2 := ihs (benv := benv) h2
      simp only [evalTerm, evalAppVal]
      generalize evalTerm fenv benv t = r1 at e1 ⊢; generalize evalTerm fenv benv s = r2 at e2 ⊢
      obtain ⟨_, _⟩ := r1; obtain ⟨_, _⟩ := r2; dsimp at e1 e2; subst e1 e2; simp
    · cases ht
  | lam _ body _ =>
    simp only [Term.typeOf_lam] at ht; cases h1 : body.typeOf <;> simp_all [evalTerm]
  | _ =>
    simp only [Term.typeOf_fvar, Term.typeOf_bvar, Term.typeOf_tt, Term.typeOf_ff,
      Term.typeOf_zero, Term.typeOf_succ, Term.typeOf_nil, Term.typeOf_cons, Term.typeOf_split,
      Term.typeOf_cases, Term.typeOf_recNat, Term.typeOf_recList, Option.some.injEq] at ht
    subst ht; rfl
private lemma evalTerm_eq_mk {fenv : ℕ → ∀ τ : Ty, Val τ} {benv : List (Σ τ : Ty, Val τ)}
    {t : Term} {τ : Ty} (ht : t.typeOf = some τ) :
    evalTerm fenv benv t = ⟨τ, evalTermAs fenv benv t τ⟩ := by
  have h1 := evalTerm_fst (fenv := fenv) (benv := benv) ht; simp only [evalTermAs, h1, ↓reduceDIte]
  generalize evalTerm fenv benv t = r at h1 ⊢; obtain ⟨_, _⟩ := r; dsimp at h1; subst h1; rfl
private lemma evalLam_congr {σ : Ty} {f g : Val σ → Sigma Val} (h : ∀ a, f a = g a) :
    (⟨Ty.arrow σ (f (Val.default σ)).1, fun a ↦
      if h1 : (f a).1 = (f (Val.default σ)).1 then h1 ▸ (f a).2
      else Val.default (f (Val.default σ)).1⟩ : Sigma Val) =
    ⟨.arrow σ (g (Val.default σ)).1, fun a ↦
      if h2 : (g a).1 = (g (Val.default σ)).1 then h2 ▸ (g a).2
      else Val.default (g (Val.default σ)).1⟩ := by
  have hfg : f = g := funext h; subst hfg; rfl
private lemma evalTermAs_eq {fenv₁ fenv₂ : ℕ → ∀ τ : Ty, Val τ}
    {benv₁ benv₂ : List (Σ τ : Ty, Val τ)} {t₁ t₂ : Term}
    (h : evalTerm fenv₁ benv₁ t₁ = evalTerm fenv₂ benv₂ t₂) (τ : Ty) :
    evalTermAs fenv₁ benv₁ t₁ τ = evalTermAs fenv₂ benv₂ t₂ τ := by
  simp only [evalTermAs]; generalize evalTerm fenv₁ benv₁ t₁ = r₁ at h ⊢; subst h; rfl
private lemma evalTerm_env_congr {fenv₁ fenv₂ : ℕ → ∀ τ : Ty, Val τ} {k : ℕ}
    {benv₁ benv₂ : List (Σ τ : Ty, Val τ)} {t : Term}
    (hf : ∀ x τ, t.hasFVar x τ = true → fenv₁ x τ = fenv₂ x τ)
    (hb : ∀ i < k, benv₁[i]? = benv₂[i]?) (ht : benv₁ = benv₂ ∨ t.noLooseBVar k = true) :
    evalTerm fenv₁ benv₁ t = evalTerm fenv₂ benv₂ t := by
  induction t generalizing k benv₁ benv₂ with
  | fvar x τ => simp [evalTerm, hf x τ (by simp)]
  | bvar i _ =>
    have hbi := ht.elim (· ▸ rfl) fun h ↦ hb i (by simpa using h)
    simp only [evalTerm, lookupBVar, hbi]
  | pair t s iht ihs | app t s iht ihs =>
    have hf1 : ∀ x τ, t.hasFVar x τ = true → fenv₁ x τ = fenv₂ x τ :=
      fun x τ h ↦ hf x τ (by simp [h])
    have hf2 : ∀ x τ, s.hasFVar x τ = true → fenv₁ x τ = fenv₂ x τ :=
      fun x τ h ↦ hf x τ (by simp [h])
    have ht1 : benv₁ = benv₂ ∨ t.noLooseBVar k = true :=
      ht.imp_right fun h ↦ by simp only [Term.noLooseBVar_pair, Term.noLooseBVar_app,
        Bool.and_eq_true] at h; exact h.1
    have ht2 : benv₁ = benv₂ ∨ s.noLooseBVar k = true :=
      ht.imp_right fun h ↦ by simp only [Term.noLooseBVar_pair, Term.noLooseBVar_app,
        Bool.and_eq_true] at h; exact h.2
    simp only [evalTerm]; rw [iht hf1 hb ht1, ihs hf2 hb ht2]
  | lam σ b ih =>
    have hf' : ∀ x τ, b.hasFVar x τ = true → fenv₁ x τ = fenv₂ x τ :=
      fun x τ h ↦ hf x τ (by simp [h])
    have ht' : ∀ a : Val σ, ⟨σ, a⟩ :: benv₁ = ⟨σ, a⟩ :: benv₂ ∨ b.noLooseBVar (k + 1) = true :=
      fun a ↦ ht.imp (fun h ↦ by subst h; rfl) fun h ↦ by
        simp only [Term.noLooseBVar_lam] at h; exact h
    exact evalLam_congr fun a ↦ ih (benv₁ := ⟨σ, a⟩ :: benv₁) (benv₂ := ⟨σ, a⟩ :: benv₂) hf'
      (fun i hi ↦ by cases i with | zero => rfl | succ j => exact hb j (Nat.lt_of_succ_lt_succ hi))
      (ht' a)
  | _ => rfl
private lemma evalTerm_liftBVar_gen {fenv : ℕ → ∀ τ : Ty, Val τ}
    (b₀ b₁ b₂ : List (Σ τ : Ty, Val τ)) (t : Term) :
    evalTerm fenv (b₀ ++ b₁ ++ b₂) (t.liftBVar b₁.length b₀.length) =
      evalTerm fenv (b₀ ++ b₂) t := by
  induction t generalizing b₀ with
  | bvar i _ =>
    simp only [Term.liftBVar_bvar]; split
    · next h =>
      have h1 : (b₀ ++ b₁ ++ b₂)[i + b₁.length]? = b₂[i - b₀.length]? := by
        rw [List.getElem?_append_right (by rw [List.length_append]; omega)]
        simp [List.length_append, Nat.add_sub_add_right]
      simp only [evalTerm, lookupBVar, h1, List.getElem?_append_right h]
    · next h =>
      have h1 : (b₀ ++ b₁ ++ b₂)[i]? = b₀[i]? := by
        rw [List.getElem?_append_left (by rw [List.length_append]; omega)]
        exact List.getElem?_append_left (Nat.lt_of_not_le h)
      simp only [evalTerm, lookupBVar, h1, List.getElem?_append_left (Nat.lt_of_not_le h)]
  | pair _ _ iht ihs | app _ _ iht ihs =>
    simp only [Term.liftBVar_pair, Term.liftBVar_app, evalTerm]; rw [iht b₀, ihs b₀]
  | lam σ _ ih =>
    simp only [Term.liftBVar_lam]; exact evalLam_congr fun a ↦ ih (⟨σ, a⟩ :: b₀)
  | _ => simp [evalTerm]
private lemma evalTerm_substBVar {fenv : ℕ → ∀ τ : Ty, Val τ}
    {u : Term} {τu : Ty} (hu : u.typeOf = some τu) (b₁ b₂ : List (Σ τ : Ty, Val τ)) {t : Term}
    (hbv : t.bvarHasType b₁.length τu = true) (hnl : t.noLooseBVar (b₁.length + 1) = true) :
    evalTerm fenv (b₁ ++ b₂) (t.substBVar b₁.length u) =
      evalTerm fenv (b₁ ++ ⟨τu, evalTermAs fenv b₂ u τu⟩ :: b₂) t := by
  induction t generalizing b₁ with
  | bvar i _ =>
    by_cases hi : i = b₁.length
    · subst hi; simp only [Term.bvarHasType_bvar, decide_eq_true_eq] at hbv
      rcases hbv with hne | rfl; · exact absurd rfl hne
      simp only [Term.substBVar_bvar, ↓reduceIte, evalTerm, lookupBVar,
        List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
        ↓reduceDIte]
      have hlift : evalTerm fenv (b₁ ++ b₂) (u.liftBVar b₁.length 0) = evalTerm fenv b₂ u := by
        simpa using evalTerm_liftBVar_gen (fenv := fenv) [] b₁ b₂ u
      rw [hlift, evalTerm_eq_mk hu]
    · simp only [Term.noLooseBVar_bvar, decide_eq_true_eq] at hnl
      simp only [Term.substBVar_bvar, hi, ↓reduceIte, evalTerm, lookupBVar]
      congr 1; simp [List.getElem?_append_left (by omega : i < b₁.length)]
  | pair _ _ iht ihs | app _ _ iht ihs =>
    simp only [Term.bvarHasType_pair, Term.bvarHasType_app, Term.noLooseBVar_pair,
      Term.noLooseBVar_app, Bool.and_eq_true] at hbv hnl
    simp only [Term.substBVar_pair, Term.substBVar_app, evalTerm]
    rw [iht (b₁ := b₁) hbv.1 hnl.1, ihs (b₁ := b₁) hbv.2 hnl.2]
  | lam σ _ ih =>
    simp only [Term.bvarHasType_lam, Term.noLooseBVar_lam] at hbv hnl
    simp only [Term.substBVar_lam]
    exact evalLam_congr fun a ↦ by simpa using ih (⟨σ, a⟩ :: b₁) hbv hnl
  | _ => simp [evalTerm]
private lemma evalTerm_step {fenv : ℕ → ∀ τ : Ty, Val τ} {benv : List (Σ τ : Ty, Val τ)}
    {t s : Term} (h : ValidBetaIotaStep t s) {τ : Ty} (ht : t.typeOf = some τ) :
    evalTerm fenv benv t = evalTerm fenv benv s := by
  induction h generalizing benv τ with
  | @beta σ body u hu hunl hbv hbody =>
    simp only [Term.typeOf_app, Term.typeOf_lam, hu] at ht
    rcases h1 : body.typeOf with _ | τb <;> simp only [h1, ↓reduceIte, Option.some.injEq] at ht
    · cases ht
    subst ht; have hev := evalTerm_substBVar (fenv := fenv) hu [] benv hbv hbody
    simp only [List.nil_append, List.length_nil] at hev; rw [← Term.substBVar_eq_openTerm hunl, hev]
    have hρ : (evalTerm fenv (⟨σ, evalTermAs fenv benv u σ⟩ :: benv) body).1 =
        (evalTerm fenv (⟨σ, Val.default σ⟩ :: benv) body).1 :=
      (evalTerm_fst h1).trans (evalTerm_fst h1).symm
    simp only [evalTerm, evalAppVal, evalTerm_eq_mk hu, ↓reduceDIte, hρ]
    generalize evalTerm fenv (⟨σ, evalTermAs fenv benv u σ⟩ :: benv) body = r at hρ ⊢
    obtain ⟨_, _⟩ := r; dsimp at hρ; subst hρ; rfl
  | @splitPair _ _ _ a b f ha hb hf =>
    have e1 := evalTerm_fst (fenv := fenv) (benv := benv) ha
    have e2 := evalTerm_fst (fenv := fenv) (benv := benv) hb
    have e3 := evalTerm_fst (fenv := fenv) (benv := benv) hf
    simp only [evalTerm, evalAppVal]; generalize evalTerm fenv benv a = ra at e1 ⊢
    generalize evalTerm fenv benv b = rb at e2 ⊢; generalize evalTerm fenv benv f = rf at e3 ⊢
    obtain ⟨_, _⟩ := ra; obtain ⟨_, _⟩ := rb; obtain ⟨_, _⟩ := rf
    dsimp at e1 e2 e3; subst e1 e2 e3; simp
  | casesTrue h1 h2 | casesFalse h1 h2 | recNatZero h1 h2 | recListNil h1 h2 =>
    simp [evalTerm, evalAppVal, evalTerm_eq_mk h1, evalTerm_eq_mk h2, evalRecNat, evalRecList]
  | recNatSucc h1 h2 h3 =>
    simp [evalTerm, evalAppVal, evalTerm_eq_mk h1, evalTerm_eq_mk h2, evalTerm_eq_mk h3, evalRecNat]
  | recListCons h1 h2 h3 h4 =>
    simp [evalTerm, evalAppVal, evalTerm_eq_mk h1, evalTerm_eq_mk h2, evalTerm_eq_mk h3,
      evalTerm_eq_mk h4, evalRecList]
  | @pairLeft t1 _ s1 _ ih | @pairRight t1 s1 _ _ ih =>
    simp only [Term.typeOf_pair] at ht
    cases h1 : t1.typeOf <;> cases h2 : s1.typeOf <;> simp only [h1, h2, reduceCtorEq] at ht
    simp only [evalTerm]; first | rw [ih h1] | rw [ih h2]
  | @appLeft t1 _ s1 _ ih | @appRight t1 s1 _ _ ih =>
    simp only [Term.typeOf_app] at ht
    rcases h1 : t1.typeOf with _ | (_ | _ | _ | _ | ⟨_, _⟩ | _) <;>
      cases h2 : s1.typeOf <;> simp only [h1, h2, reduceCtorEq] at ht
    simp only [evalTerm]; first | rw [ih h1] | rw [ih h2]
  | @lamBody σ body1 _ _ ih =>
    simp only [Term.typeOf_lam] at ht
    cases h1 : body1.typeOf <;> simp only [h1, reduceCtorEq] at ht
    exact evalLam_congr fun a ↦ ih (benv := ⟨σ, a⟩ :: benv) h1
private lemma evalTerm_conv {fenv : ℕ → ∀ τ : Ty, Val τ} {t s : Term}
    (h : ValidBetaIotaConv t s) {τ : Ty} (ht : t.typeOf = some τ) :
    evalTerm fenv [] t = evalTerm fenv [] s := by
  suffices key : ∀ {a b : Term}, ValidBetaIotaConv a b → a.typeOf = b.typeOf ∧
      ∀ {σ : Ty}, a.typeOf = some σ → evalTerm fenv [] a = evalTerm fenv [] b from
    (key h).2 ht
  intro a b hab; induction hab with
  | rel _ _ hstep =>
    refine ⟨?_, fun ha ↦ evalTerm_step hstep ha⟩
    induction hstep with
    | @beta _ body u hu _ hbv _ =>
      cases h1 : body.typeOf <;> simp [h1, hu, Term.typeOf_openTerm hu hbv]
    | pairLeft _ ih | pairRight _ ih | appLeft _ ih | appRight _ ih | lamBody _ ih =>
      simp [ih]
    | _ => simp_all
  | refl _ => exact ⟨rfl, fun _ ↦ rfl⟩
  | symm _ _ _ ih => exact ⟨ih.1.symm, fun ha ↦ (ih.2 (ih.1.trans ha)).symm⟩
  | trans _ _ _ _ _ ih₁ ih₂ =>
    exact ⟨ih₁.1.trans ih₂.1, fun ha ↦ (ih₁.2 ha).trans (ih₂.2 (ih₁.1 ▸ ha))⟩

/-- Tarski satisfaction of a formula `A` in the standard finite-type set-theoretic model. -/
@[expose] def evalFormula (fenv : ℕ → ∀ τ : Ty, Val τ) : List (Σ τ : Ty, Val τ) → Formula → Prop
  | _, .bot => False | benv, .atom t => evalTermAs fenv benv t .bool = true
  | benv, .imp A B => evalFormula fenv benv A → evalFormula fenv benv B
  | benv, .and A B => evalFormula fenv benv A ∧ evalFormula fenv benv B
  | benv, .all τ A => ∀ v : Val τ, evalFormula fenv (⟨τ, v⟩ :: benv) A
  | benv, .or A B => evalFormula fenv benv A ∨ evalFormula fenv benv B
  | benv, .ex τ A => ∃ v : Val τ, evalFormula fenv (⟨τ, v⟩ :: benv) A

/-- Validity of a closed formula `A` in the standard finite-type set-theoretic model. -/
@[expose] def ModelsStd (A : Formula) : Prop :=
  ∀ fenv : ℕ → ∀ τ : Ty, Val τ, evalFormula fenv [] A

private def updateFEnv (fenv : ℕ → ∀ τ : Ty, Val τ) (x : ℕ) (τ : Ty) (v : Val τ) :
    ℕ → ∀ σ : Ty, Val σ := fun y σ ↦ if h : x = y ∧ τ = σ then h.2 ▸ v else fenv y σ
private lemma evalTermAs_updateFEnv_self (fenv : ℕ → ∀ τ : Ty, Val τ) (x : ℕ) (τ : Ty) (v : Val τ) :
    evalTermAs (updateFEnv fenv x τ v) [] (.fvar x τ) τ = v := by
  simp [evalTermAs, evalTerm, updateFEnv]
private lemma evalFormula_env_congr {fenv₁ fenv₂ : ℕ → ∀ τ : Ty, Val τ} {k : ℕ}
    {benv₁ benv₂ : List (Σ τ : Ty, Val τ)} {A : Formula}
    (hf : ∀ x τ, A.hasFVar x τ = true → fenv₁ x τ = fenv₂ x τ)
    (hb : ∀ i < k, benv₁[i]? = benv₂[i]?) (hA : benv₁ = benv₂ ∨ A.noLooseBVar k = true) :
    evalFormula fenv₁ benv₁ A ↔ evalFormula fenv₂ benv₂ A := by
  induction A generalizing k benv₁ benv₂ with
  | bot => exact Iff.rfl
  | atom t =>
    have hf' : ∀ x τ, t.hasFVar x τ = true → fenv₁ x τ = fenv₂ x τ :=
      fun x τ h ↦ hf x τ (by simp [h])
    have ht' : benv₁ = benv₂ ∨ t.noLooseBVar k = true :=
      hA.imp_right fun h ↦ by simpa using h
    simp only [evalFormula]; rw [evalTermAs_eq (evalTerm_env_congr hf' hb ht') .bool]
  | imp A B ihA ihB | and A B ihA ihB | or A B ihA ihB =>
    have hf1 : ∀ x τ, A.hasFVar x τ = true → fenv₁ x τ = fenv₂ x τ :=
      fun x τ h ↦ hf x τ (by simp [h])
    have hf2 : ∀ x τ, B.hasFVar x τ = true → fenv₁ x τ = fenv₂ x τ :=
      fun x τ h ↦ hf x τ (by simp [h])
    have hA1 : benv₁ = benv₂ ∨ A.noLooseBVar k = true :=
      hA.imp_right fun h ↦ by simp only [Formula.noLooseBVar_imp, Formula.noLooseBVar_and,
        Formula.noLooseBVar_or, Bool.and_eq_true] at h; exact h.1
    have hA2 : benv₁ = benv₂ ∨ B.noLooseBVar k = true :=
      hA.imp_right fun h ↦ by simp only [Formula.noLooseBVar_imp, Formula.noLooseBVar_and,
        Formula.noLooseBVar_or, Bool.and_eq_true] at h; exact h.2
    simp only [evalFormula]; rw [ihA hf1 hb hA1, ihB hf2 hb hA2]
  | all σ B ih | ex σ B ih =>
    have hf' : ∀ x τ, B.hasFVar x τ = true → fenv₁ x τ = fenv₂ x τ :=
      fun x τ h ↦ hf x τ (by simp [h])
    have hcons : ∀ a : Val σ, ∀ i < k + 1, (⟨σ, a⟩ :: benv₁)[i]? = (⟨σ, a⟩ :: benv₂)[i]? :=
      fun a i hi ↦ by cases i with | zero => rfl | succ j => exact hb j (Nat.lt_of_succ_lt_succ hi)
    have hB' : ∀ a : Val σ, ⟨σ, a⟩ :: benv₁ = ⟨σ, a⟩ :: benv₂ ∨ B.noLooseBVar (k + 1) = true :=
      fun a ↦ hA.imp (fun h ↦ by subst h; rfl) fun h ↦ by
        simp only [Formula.noLooseBVar_all, Formula.noLooseBVar_ex] at h; exact h
    simp only [evalFormula]
    first | exact forall_congr' fun a ↦ ih hf' (hcons a) (hB' a)
          | exact exists_congr fun a ↦ ih hf' (hcons a) (hB' a)
private lemma evalFormula_updateFEnv {fenv : ℕ → ∀ τ : Ty, Val τ} {x : ℕ} {τ : Ty} {v : Val τ}
    {benv : List (Σ τ : Ty, Val τ)} {A : Formula} (hx : A.hasFVar x τ = false) :
    evalFormula (updateFEnv fenv x τ v) benv A ↔ evalFormula fenv benv A :=
  evalFormula_env_congr (k := 0) (fun y σ hy ↦ by
    have hne : ¬ (x = y ∧ τ = σ) := by rintro ⟨rfl, rfl⟩; rw [hx] at hy; cases hy
    simp [updateFEnv, hne]) (fun _ _ ↦ rfl) (.inl rfl)
private lemma evalFormula_benv_head {fenv : ℕ → ∀ τ : Ty, Val τ} {A : Formula}
    (hnl : A.noLooseBVar 1 = true) {x : Σ τ : Ty, Val τ} {xs : List (Σ τ : Ty, Val τ)} :
    evalFormula fenv (x :: xs) A ↔ evalFormula fenv [x] A :=
  evalFormula_env_congr (k := 1) (fun _ _ _ ↦ rfl)
    (fun i hi ↦ by cases i with | zero => rfl | succ _ => omega) (.inr hnl)
private lemma evalFormula_benv_nil_irrel {fenv : ℕ → ∀ τ : Ty, Val τ} {A : Formula}
    (hnl : A.noLooseBVar 0 = true) (b₁ b₂ : List (Σ τ : Ty, Val τ)) :
    evalFormula fenv b₁ A ↔ evalFormula fenv b₂ A :=
  evalFormula_env_congr (k := 0) (fun _ _ _ ↦ rfl) (fun _ h ↦ absurd h (Nat.not_lt_zero _))
    (.inr hnl)
private lemma evalFormula_substBVar0 {fenv : ℕ → ∀ τ : Ty, Val τ}
    {u : Term} {τu : Ty} (hu : u.typeOf = some τu) (benv : List (Σ τ : Ty, Val τ)) {A : Formula}
    (hbv : A.bvarHasType 0 τu = true) (hnl : A.noLooseBVar 1 = true) :
    evalFormula fenv benv (A.substBVar 0 u) ↔
      evalFormula fenv (⟨τu, evalTermAs fenv benv u τu⟩ :: benv) A := by
  suffices h : ∀ (b₁ b₂ : List (Σ τ : Ty, Val τ)) (A : Formula),
      A.bvarHasType b₁.length τu = true → A.noLooseBVar (b₁.length + 1) = true →
      (evalFormula fenv (b₁ ++ b₂) (A.substBVar b₁.length u) ↔
        evalFormula fenv (b₁ ++ ⟨τu, evalTermAs fenv b₂ u τu⟩ :: b₂) A) by
    simpa using h [] benv A hbv hnl
  intro b₁ b₂ A hbv hnl; induction A generalizing b₁ with
  | bot => simp [evalFormula]
  | atom _ =>
    simp only [Formula.substBVar_atom, Formula.bvarHasType_atom,
      Formula.noLooseBVar_atom] at hbv hnl ⊢
    simp only [evalFormula]
    rw [evalTermAs_eq (evalTerm_substBVar hu b₁ b₂ hbv hnl) .bool]
  | imp _ _ ihA ihB | and _ _ ihA ihB | or _ _ ihA ihB =>
    simp only [Formula.bvarHasType_imp, Formula.bvarHasType_and, Formula.bvarHasType_or,
      Formula.noLooseBVar_imp, Formula.noLooseBVar_and, Formula.noLooseBVar_or,
      Bool.and_eq_true] at hbv hnl
    simp only [Formula.substBVar_imp, Formula.substBVar_and, Formula.substBVar_or, evalFormula,
      ihA b₁ hbv.1 hnl.1, ihB b₁ hbv.2 hnl.2]
  | all σ _ ih | ex σ _ ih =>
    simp only [Formula.bvarHasType_all, Formula.bvarHasType_ex, Formula.noLooseBVar_all,
      Formula.noLooseBVar_ex] at hbv hnl
    simp only [Formula.substBVar_all, Formula.substBVar_ex, evalFormula]
    first | exact forall_congr' fun a ↦ ih (⟨σ, a⟩ :: b₁) hbv hnl
          | exact exists_congr fun a ↦ ih (⟨σ, a⟩ :: b₁) hbv hnl
private lemma evalFormula_open0 {fenv : ℕ → ∀ τ : Ty, Val τ}
    {u : Term} {τu : Ty} (hu : u.typeOf = some τu) (hunl : u.noLooseBVar 0 = true)
    (benv : List (Σ τ : Ty, Val τ)) {A : Formula}
    (hbv : A.bvarHasType 0 τu = true) (hnl : A.noLooseBVar 1 = true) :
    evalFormula fenv benv (A.openFormula 0 u) ↔
      evalFormula fenv (⟨τu, evalTermAs fenv benv u τu⟩ :: benv) A := by
  rw [← Formula.substBVar_eq_openFormula hunl]; exact evalFormula_substBVar0 hu benv hbv hnl
private lemma evalFormula_open0_benv {fenv : ℕ → ∀ τ : Ty, Val τ} {u : Term} {τ : Ty}
    (hu : u.typeOf = some τ) (hunl : u.noLooseBVar 0 = true) {A : Formula}
    (hbv : A.bvarHasType 0 τ = true) (hnl : A.noLooseBVar 1 = true) (v : Val τ) :
    evalFormula fenv [⟨τ, v⟩] (A.openFormula 0 u) ↔
      evalFormula fenv [⟨τ, evalTermAs fenv [⟨τ, v⟩] u τ⟩] A := by
  rw [evalFormula_open0 hu hunl [⟨τ, v⟩] hbv hnl]; exact evalFormula_benv_head hnl

/-- **Soundness** of natural deduction derivations in the standard finite-type set-theoretic
model. -/
theorem Derives.sound {sys : System} {Γ : List Formula} {A : Formula} (h : Derives sys Γ A) :
    ∀ fenv : ℕ → ∀ τ : Ty, Val τ, (∀ B ∈ Γ, evalFormula fenv [] B) → evalFormula fenv [] A := by
  induction h with
  | assume _ _ _ hmem => exact fun _ hΓ ↦ hΓ _ hmem
  | truth =>
    exact fun _ _ ↦ by simp [Formula.top_def, evalFormula, evalTermAs, evalTerm, ↓reduceDIte]; rfl
  | @conv _ t _ _ _ hconv h₁ ih =>
    intro fenv hΓ; have ht : t.typeOf = some .bool := by
      have h1 := h₁.hasFormula
      cases sys <;> simp only [System.hasFormula_NA, System.hasFormula_MA, System.hasFormula_HA,
        System.hasFormula_PA, Formula.isNAForm_atom, Formula.isMAForm_atom, Formula.isHAForm_atom,
        decide_eq_true_eq] at h1 <;> exact h1
    have hsat := ih fenv hΓ; simp only [evalFormula] at hsat ⊢
    rwa [← evalTermAs_eq (evalTerm_conv (fenv := fenv) hconv ht) .bool]
  | @boolCases _ A _ hbv hnl _ =>
    intro fenv _ b h0 h1
    rw [evalFormula_open0_benv (by simp) (by simp) hbv hnl b] at h0 h1
    have hev0 : evalTermAs fenv [⟨.bool, b⟩] .tt .bool = true := by
      simp [evalTermAs, evalTerm, ↓reduceDIte]; rfl
    have hev1 : evalTermAs fenv [⟨.bool, b⟩] .ff .bool = false := by
      simp [evalTermAs, evalTerm, ↓reduceDIte]; rfl
    rw [hev0] at h0; rw [hev1] at h1
    cases b <;> assumption
  | @natInd _ A _ hbv hnl _ =>
    intro fenv _ n h0 hs
    rw [evalFormula_open0_benv (by simp) (by simp) hbv hnl n] at h0
    have h0' : evalFormula fenv [⟨.nat, (0 : ℕ)⟩] A := by simpa [evalTermAs, evalTerm] using h0
    clear h0; induction n with
    | zero => exact h0'
    | succ m ihn =>
      have hsm := hs m; simp only [evalFormula] at hsm
      rw [evalFormula_substBVar0 (u := .app .succ (.bvar 0 .nat)) (by simp)
        [⟨.nat, m⟩, ⟨.nat, m.succ⟩] hbv hnl] at hsm
      have hev : evalTermAs fenv [⟨.nat, m⟩, ⟨.nat, m.succ⟩] (.app .succ (.bvar 0 .nat)) .nat =
          m.succ := by
        have h1 : lookupBVar [⟨.nat, m⟩, ⟨.nat, m.succ⟩] 0 .nat = m := by
          simp [lookupBVar]; rfl
        have h2 : evalTerm fenv [⟨.nat, m⟩, ⟨.nat, m.succ⟩] (.app .succ (.bvar 0 .nat)) =
            ⟨.nat, m.succ⟩ := by
          dsimp only [evalTerm]; rw [h1]
          exact evalAppVal_arrow (σ := .nat) (τ := .nat) Nat.succ m
        dsimp only [evalTermAs]; rw [h2]; simp only [↓reduceDIte]; rfl
      rw [hev] at hsm
      have hsm' := (evalFormula_benv_nil_irrel (by simp [
        noLooseBVar_substBVar (k := 0) (m := 1) (u := .app .succ (.bvar 0 .nat))
          (by simp) hnl, hnl]) [⟨.nat, m.succ⟩] [⟨.nat, m⟩]).mp hs
      exact (evalFormula_benv_head hnl).mp (hsm ((evalFormula_benv_head hnl).mpr (ihn hsm')))
  | @listInd _ ρ A _ hbv hnl _ =>
    intro fenv _ l h0 hs
    rw [evalFormula_open0_benv (by simp) (by simp) hbv hnl l] at h0
    have h0' : evalFormula fenv [⟨.list ρ, ([] : List (Val ρ))⟩] A := by
      simpa [evalTermAs, evalTerm] using h0
    clear h0; induction l with
    | nil => exact h0'
    | cons x xs ihl =>
      have hsx := hs x xs; simp only [evalFormula] at hsx
      rw [evalFormula_substBVar0 (u := .app (.app (.cons ρ) (.bvar 1 ρ)) (.bvar 0 (.list ρ)))
        (by simp) [⟨.list ρ, xs⟩, ⟨ρ, x⟩, ⟨.list ρ, x :: xs⟩] hbv hnl] at hsx
      have hcons : evalTerm fenv [⟨.list ρ, xs⟩, ⟨ρ, x⟩, ⟨.list ρ, x :: xs⟩]
          (.app (.app (.cons ρ) (.bvar 1 ρ)) (.bvar 0 (.list ρ))) = ⟨.list ρ, x :: xs⟩ := by
        simp only [evalTerm, lookupBVar, List.getElem?_cons_succ, List.getElem?_cons_zero]
        simp only [↓reduceDIte]
        exact (congrArg (fun v ↦ evalAppVal v ⟨.list ρ, xs⟩)
          (evalAppVal_arrow (σ := ρ) (τ := ρ.list.arrow ρ.list) _ x)).trans
          (evalAppVal_arrow (σ := ρ.list) (τ := ρ.list) _ xs)
      have hev : evalTermAs fenv [⟨.list ρ, xs⟩, ⟨ρ, x⟩, ⟨.list ρ, x :: xs⟩]
          (.app (.app (.cons ρ) (.bvar 1 ρ)) (.bvar 0 (.list ρ))) (.list ρ) = x :: xs := by
        dsimp only [evalTermAs]; rw [hcons]; simp only [↓reduceDIte]; rfl
      rw [hev] at hsx
      have hsx' := (evalFormula_benv_nil_irrel (by simp [
        noLooseBVar_substBVar (k := 0) (m := 2)
          (u := .app (.app (.cons ρ) (.bvar 1 ρ)) (.bvar 0 (.list ρ)))
          (by simp) hnl, Formula.noLooseBVar_mono (Nat.le_succ 1) A hnl])
        [⟨.list ρ, x :: xs⟩] [⟨.list ρ, xs⟩]).mp hs
      exact (evalFormula_benv_head hnl).mp (hsx ((evalFormula_benv_head hnl).mpr (ihl hsx')))
  | andIntro _ _ ihA ihB => exact fun fenv hΓ ↦ ⟨ihA fenv hΓ, ihB fenv hΓ⟩
  | andElim0 _ ih => exact fun fenv hΓ ↦ (ih fenv hΓ).1
  | andElim1 _ ih => exact fun fenv hΓ ↦ (ih fenv hΓ).2
  | impIntro _ _ _ _ ihB =>
    exact fun fenv hΓ hA ↦ ihB fenv fun B hB ↦ by
      rcases List.mem_cons.mp hB with rfl | hm; { exact hA }; { exact hΓ B hm }
  | impElim _ _ ihAB ihA => exact fun fenv hΓ ↦ ihAB fenv hΓ (ihA fenv hΓ)
  | @allIntro _ τ x A _ hbv hnl _ hxA hxΓ _ ih =>
    intro fenv hΓ v
    have hsat := ih (updateFEnv fenv x τ v) fun B hB ↦
      (evalFormula_updateFEnv (hxΓ B hB)).mpr (hΓ B hB)
    rw [evalFormula_open0 (u := .fvar x τ) (τu := τ) (by simp) (by simp) [] hbv hnl,
      evalTermAs_updateFEnv_self] at hsat
    exact (evalFormula_updateFEnv hxA).mp hsat
  | @allElim _ τ t A ht htnl _ h1 ih =>
    intro fenv hΓ
    have hbv : A.bvarHasType 0 τ = true := by
      have hw := h1.wellTyped; simp only [Formula.wellTyped_all, Bool.and_eq_true] at hw; exact hw.1
    have hnl : A.noLooseBVar 1 = true := by
      have hn := h1.noLooseBVar; simp only [Formula.noLooseBVar_all] at hn; exact hn
    rw [evalFormula_open0 ht htnl [] hbv hnl]; exact ih fenv hΓ (evalTermAs fenv [] t τ)
  | botPlus _ =>
    exact fun _ _ hf ↦ False.elim
      (by simp [evalFormula, Formula.falsehood_def, evalTermAs, evalTerm] at hf)
  | orIntro0 _ _ _ _ _ ihA => exact fun fenv hΓ ↦ Or.inl (ihA fenv hΓ)
  | orIntro1 _ _ _ _ _ ihB => exact fun fenv hΓ ↦ Or.inr (ihB fenv hΓ)
  | @orElim _ A' B' _ _ _ _ _ ih1 ih2 ih3 =>
    intro fenv hΓ
    rcases (show evalFormula fenv [] A' ∨ evalFormula fenv [] B' from ih1 fenv hΓ) with h | h
    · exact ih2 fenv hΓ h
    · exact ih3 fenv hΓ h
  | @existsIntro _ τ t A _ ht htnl _ hbv hnl _ _ ih =>
    intro fenv hΓ; have hsat := ih fenv hΓ
    rw [evalFormula_open0 ht htnl [] hbv hnl] at hsat; exact ⟨evalTermAs fenv [] t τ, hsat⟩
  | @existsElim _ τ x A C _ hxA hxC hxΓ h1 _ ih1 ih2 =>
    intro fenv hΓ; obtain ⟨v, hv⟩ := ih1 fenv hΓ; let fenv' := updateFEnv fenv x τ v
    have hvx : evalFormula fenv' [] (A.openFormula 0 (.fvar x τ)) := by
      have hbv : A.bvarHasType 0 τ = true := by
        have hw := h1.wellTyped
        simp only [Formula.wellTyped_ex, Bool.and_eq_true] at hw; exact hw.1
      have hnl : A.noLooseBVar 1 = true := by
        have hn := h1.noLooseBVar; simp only [Formula.noLooseBVar_ex] at hn; exact hn
      rw [evalFormula_open0 (u := .fvar x τ) (τu := τ) (by simp) (by simp) [] hbv hnl,
        evalTermAs_updateFEnv_self]
      exact (evalFormula_updateFEnv hxA).mpr hv
    exact (evalFormula_updateFEnv hxC).mp (ih2 fenv' fun B hB ↦ by
      rcases List.mem_cons.mp hB with rfl | hm; { exact hvx }
      · exact (evalFormula_updateFEnv (hxΓ B hm)).mpr (hΓ B hm))
  | lem _ =>
    intro fenv _
    simpa [evalFormula, Formula.neg_def, Formula.falsehood_def, evalTermAs, evalTerm] using
      Classical.em (evalFormula fenv [] _)

/-- Every theorem of $\mathsf{PA}^\omega$ is valid in the standard finite-type set-theoretic
model. -/
theorem Provable.sound {A : Formula} (h : Provable .PA A) : ModelsStd A := by
  rw [provable_def] at h
  exact fun fenv ↦ Derives.sound h fenv (by simp)

/-- Unconditional consistency of $\mathsf{PA}^\omega$: $\mathsf{PA}^\omega \nvdash \mathbf{F}$. -/
theorem paOmega_isConsistent : System.PA.IsConsistent := by
  rw [System.isConsistent_iff]; intro h
  have hfalse := Provable.sound h (fun _ τ ↦ Val.default τ)
  simp [evalFormula, Formula.falsehood_def, evalTermAs, evalTerm] at hfalse

private lemma noLooseBVar_numeral (w : ℕ) : (Term.numeral w).noLooseBVar 0 = true := by
  induction w with
  | zero => simp [Term.numeral_zero]
  | succ k ih => simp [Term.numeral_succ, ih]

private lemma evalTermAs_numeral (fenv : ℕ → ∀ τ : Ty, Val τ)
    (benv : List (Σ τ : Ty, Val τ)) (n : ℕ) : evalTermAs fenv benv (.numeral n) .nat = n := by
  induction n with
  | zero => rw [Term.numeral_zero]; simp [evalTermAs, evalTerm]; rfl
  | succ k ih =>
    rw [Term.numeral_succ]
    have h1 := evalTerm_eq_mk (fenv := fenv) (benv := benv) (Term.typeOf_numeral k)
    have h2 : evalTerm fenv benv (.app .succ (.numeral k)) = ⟨.nat, k + 1⟩ := by
      dsimp only [evalTerm]; rw [h1, ih]; simp [evalAppVal]
    simp only [evalTermAs]
    generalize evalTerm fenv benv (.app .succ (.numeral k)) = r at h2 ⊢
    subst h2; simp only [↓reduceDIte]; rfl

/-- Standard-model witness extraction for $\exists_{x:\mathbb{N}} \mathsf{at}(t(x))$ provable in
$\mathsf{PA}^\omega$: if $t(\overline{w})$ $\beta\iota$-converts to $\mathsf{tt}$ or
$\mathsf{ff}$ according to `p w`, then some `w : ℕ` satisfies `p w = true`. -/
theorem exists_of_provable_PA_ex_nat_atom {t : Term} {p : ℕ → Bool}
    (hbv : t.bvarHasType 0 .nat = true) (hnl : t.noLooseBVar 1 = true)
    (ht : t.typeOf = some .bool)
    (hconv : ∀ w : ℕ, ValidBetaIotaConv (t.openTerm 0 (.numeral w))
      (if p w = true then .tt else .ff))
    (hpa : Provable .PA (.ex .nat (.atom t))) : ∃ w : ℕ, p w = true := by
  let fenv₀ : ℕ → ∀ τ : Ty, Val τ := fun _ τ ↦ Val.default τ
  have hsat := Provable.sound hpa fenv₀
  simp only [evalFormula] at hsat
  obtain ⟨w, hw⟩ := hsat
  dsimp only [Val] at w
  have hsub := evalFormula_open0 (fenv := fenv₀) (u := .numeral w) (τu := .nat)
    (Term.typeOf_numeral w) (noLooseBVar_numeral w) [] (A := .atom t)
    (by simpa using hbv) (by simpa using hnl)
  rw [evalTermAs_numeral fenv₀ [] w] at hsub
  have hw_open : evalTermAs fenv₀ [] (t.openTerm 0 (.numeral w)) .bool = true := by
    simpa [evalFormula] using hsub.mpr hw
  have hop_ty : (t.openTerm 0 (.numeral w)).typeOf = some .bool := by
    rw [Term.typeOf_openTerm (Term.typeOf_numeral w) hbv, ht]
  have hev : evalTerm fenv₀ [] (t.openTerm 0 (.numeral w)) =
      evalTerm fenv₀ [] (if p w = true then .tt else .ff) :=
    evalTerm_conv (hconv w) hop_ty
  rw [evalTermAs_eq hev .bool] at hw_open
  by_cases hpv : p w = true
  · exact ⟨w, hpv⟩
  · rw [show (if p w = true then Term.tt else .ff) = .ff by simp [hpv]] at hw_open
    exact absurd hw_open (by simp [evalTermAs, evalTerm])

end Papers.arxiv_2605_20452
