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

public import Papers.arxiv_2605_20452.Semantics

/-!
# Tait Strong Computability and System T Normalization

Tait strong computability `TaitComp` on closed well-typed System T terms, congruence and
type preservation for `ValidBetaIotaConv`, $\lambda$-binder well-typedness `Term.bvarWellTyped`,
closing instantiation `instTerm`, fundamental theorem `taitComp_instTerm`, and closed
normalization theorems (`ATrans.tex` Section 3.1, `prop:casesUndecidable`, lines 695--703).

## Main declarations

- `Papers.arxiv_2605_20452.Term.bvarWellTyped`, `ValidBetaIotaConv.{openTerm,substTerm,typeOf_eq}`
- `Papers.arxiv_2605_20452.TaitComp`, `instTerm`, `taitComp_instTerm`, `taitComp_of_isClosed`
- `Papers.arxiv_2605_20452.bool_closed_conv_tt_or_ff`, `nat_closed_conv_numeral`,
  `list_closed_conv_termList`, `prod_closed_conv_pair`, `bool_conv_tt_iff_evalTermAs`,
  `not_validBetaIotaConv_tt_ff`
- `Papers.arxiv_2605_20452.Formula.isClosed_imp_noLooseBVar`, `Formula.isClosed_imp_substEnv_eq`

## Source correspondence

- `ATrans.tex` (`arXiv:2605.20452v3`, Section 3.1, lines 695--703).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_20452

/-! ### Closedness, List Typing, and $\lambda$-Binder Well-Typedness -/

namespace Term

/-- Characterizes `Term.isClosedAt k` via absence of free variables and loose bound variables. -/
theorem isClosedAt_iff_noLooseBVar_and_hasFVar {k : ℕ} {t : Term} :
    t.isClosedAt k = true ↔ t.noLooseBVar k = true ∧ ∀ x σ, t.hasFVar x σ = false := by
  induction t generalizing k with
  | fvar y σ =>
    simp only [isClosedAt_fvar, Bool.false_eq_true, noLooseBVar_fvar, true_and, false_iff]
    exact fun h ↦ by simpa using h y σ
  | bvar _ _ => simp
  | pair t s iht ihs | app t s iht ihs =>
    simp only [isClosedAt_pair, isClosedAt_app, noLooseBVar_pair, noLooseBVar_app, hasFVar_pair,
      hasFVar_app, Bool.and_eq_true, Bool.or_eq_false_iff, iht, ihs]
    exact ⟨fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨⟨h1, h3⟩, fun x σ ↦ ⟨h2 x σ, h4 x σ⟩⟩,
      fun ⟨⟨h1, h3⟩, h24⟩ ↦ ⟨⟨h1, fun x σ ↦ (h24 x σ).1⟩, ⟨h3, fun x σ ↦ (h24 x σ).2⟩⟩⟩
  | lam _ _ ih => simp [ih]
  | _ => simp

lemma isClosedAt_imp_noLooseBVar {k : ℕ} {t : Term} (ht : t.isClosedAt k = true) :
    t.noLooseBVar k = true := (isClosedAt_iff_noLooseBVar_and_hasFVar.mp ht).1
lemma isClosed_imp_noLooseBVar {t : Term} (ht : t.isClosed = true) :
    t.noLooseBVar 0 = true := isClosedAt_imp_noLooseBVar (by rwa [← isClosed_def])
lemma isClosed_imp_hasFVar_false {t : Term} (ht : t.isClosed = true) (x : ℕ) (σ : Ty) :
    t.hasFVar x σ = false :=
  (isClosedAt_iff_noLooseBVar_and_hasFVar.mp (by rwa [← isClosed_def])).2 x σ
lemma isClosed_imp_bvarHasType {t : Term} (ht : t.isClosed = true) (k : ℕ) (σ : Ty) :
    t.bvarHasType k σ = true :=
  bvarHasType_of_noLooseBVar (Nat.zero_le k) (isClosed_imp_noLooseBVar ht)
lemma isClosed_imp_openTerm {t : Term} (ht : t.isClosed = true) (k : ℕ) (u : Term) :
    t.openTerm k u = t :=
  openTerm_of_isClosedAt (isClosedAt_mono (Nat.zero_le k) t (by rwa [← isClosed_def]))

private lemma isClosed_app {t s : Term} (ht : t.isClosed = true) (hs : s.isClosed = true) :
    (app t s).isClosed = true := by
  rw [isClosed_def, isClosedAt_app, Bool.and_eq_true]
  exact ⟨by rwa [← isClosed_def], by rwa [← isClosed_def]⟩

/-- Every list term `termList τ ts` has type `Ty.list τ` when all elements have type `τ`. -/
theorem typeOf_termList {τ : Ty} {ts : List Term} (hts : ∀ a ∈ ts, a.typeOf = some τ) :
    (termList τ ts).typeOf = some (.list τ) := by
  induction ts with
  | nil => simp
  | cons a as ih =>
    simp only [termList_cons, typeOf_app, typeOf_cons, hts a List.mem_cons_self,
      ih fun b hb ↦ hts b (List.mem_cons_of_mem _ hb), ↓reduceIte]

/-- Every list term `termList τ ts` is closed at depth `k` when all elements are. -/
theorem isClosedAt_termList {k : ℕ} {τ : Ty} {ts : List Term}
    (hts : ∀ a ∈ ts, a.isClosedAt k = true) : (termList τ ts).isClosedAt k = true := by
  induction ts with
  | nil => simp
  | cons a as ih =>
    simp [hts a List.mem_cons_self, ih fun b hb ↦ hts b (List.mem_cons_of_mem _ hb)]

/-- Every list term `termList τ ts` is closed when all elements are closed. -/
theorem isClosed_termList {τ : Ty} {ts : List Term} (hts : ∀ a ∈ ts, a.isClosed = true) :
    (termList τ ts).isClosed = true := by
  rw [isClosed_def]
  exact isClosedAt_termList fun a ha ↦ by rw [← isClosed_def]; exact hts a ha

/-- Checks that every $\lambda$-abstraction inside `t` assigns its declared domain type `τ`
to all occurrences of bound variable `0` in its body. -/
def bvarWellTyped : Term → Bool
  | pair t s | app t s => t.bvarWellTyped && s.bvarWellTyped
  | lam τ body => body.bvarHasType 0 τ && body.bvarWellTyped
  | _ => true

@[simp] lemma bvarWellTyped_fvar (x τ) : (fvar x τ).bvarWellTyped = true := by rfl
@[simp] lemma bvarWellTyped_bvar (i τ) : (bvar i τ).bvarWellTyped = true := by rfl
@[simp] lemma bvarWellTyped_pair (t s) :
    (pair t s).bvarWellTyped = (t.bvarWellTyped && s.bvarWellTyped) := by rfl
@[simp] lemma bvarWellTyped_tt : tt.bvarWellTyped = true := by rfl
@[simp] lemma bvarWellTyped_ff : ff.bvarWellTyped = true := by rfl
@[simp] lemma bvarWellTyped_zero : zero.bvarWellTyped = true := by rfl
@[simp] lemma bvarWellTyped_succ : succ.bvarWellTyped = true := by rfl
@[simp] lemma bvarWellTyped_nil (τ) : (nil τ).bvarWellTyped = true := by rfl
@[simp] lemma bvarWellTyped_cons (τ) : (cons τ).bvarWellTyped = true := by rfl
@[simp] lemma bvarWellTyped_split (ρ σ τ) : (split ρ σ τ).bvarWellTyped = true := by rfl
@[simp] lemma bvarWellTyped_cases (τ) : (cases τ).bvarWellTyped = true := by rfl
@[simp] lemma bvarWellTyped_recNat (τ) : (recNat τ).bvarWellTyped = true := by rfl
@[simp] lemma bvarWellTyped_recList (ρ τ) : (recList ρ τ).bvarWellTyped = true := by rfl
@[simp] lemma bvarWellTyped_app (t s) :
    (app t s).bvarWellTyped = (t.bvarWellTyped && s.bvarWellTyped) := by rfl
@[simp] lemma bvarWellTyped_lam (τ body) :
    (lam τ body).bvarWellTyped = (body.bvarHasType 0 τ && body.bvarWellTyped) := by rfl
@[simp] lemma bvarWellTyped_numeral : ∀ n : ℕ, (numeral n).bvarWellTyped = true
  | 0 => by simp
  | n + 1 => by simp [bvarWellTyped_numeral n]
lemma bvarWellTyped_termList {τ : Ty} {ts : List Term}
    (hts : ∀ a ∈ ts, a.bvarWellTyped = true) : (termList τ ts).bvarWellTyped = true := by
  induction ts with
  | nil => simp
  | cons a as ih => simp [hts a List.mem_cons_self, ih fun b hb ↦ hts b (List.mem_cons_of_mem _ hb)]

end Term

namespace Formula

/-- Characterizes `Formula.isClosedAt k` via absence of free variables and loose bound
variables. -/
theorem isClosedAt_iff_noLooseBVar_and_hasFVar {k : ℕ} {A : Formula} :
    A.isClosedAt k = true ↔ A.noLooseBVar k = true ∧ ∀ x σ, A.hasFVar x σ = false := by
  induction A generalizing k with
  | bot => simp
  | atom _ => simpa using Term.isClosedAt_iff_noLooseBVar_and_hasFVar
  | imp _ _ ihA ihB | and _ _ ihA ihB | or _ _ ihA ihB =>
    simp only [isClosedAt_imp, isClosedAt_and, isClosedAt_or, noLooseBVar_imp, noLooseBVar_and,
      noLooseBVar_or, hasFVar_imp, hasFVar_and, hasFVar_or, Bool.and_eq_true, Bool.or_eq_false_iff,
      ihA, ihB]
    exact ⟨fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨⟨h1, h3⟩, fun x σ ↦ ⟨h2 x σ, h4 x σ⟩⟩,
      fun ⟨⟨h1, h3⟩, h24⟩ ↦ ⟨⟨h1, fun x σ ↦ (h24 x σ).1⟩, ⟨h3, fun x σ ↦ (h24 x σ).2⟩⟩⟩
  | all _ _ ih | ex _ _ ih => simp [ih]

lemma isClosedAt_imp_noLooseBVar {k : ℕ} {A : Formula} (hA : A.isClosedAt k = true) :
    A.noLooseBVar k = true := (isClosedAt_iff_noLooseBVar_and_hasFVar.mp hA).1
lemma isClosed_imp_noLooseBVar {A : Formula} (hA : A.isClosed = true) :
    A.noLooseBVar 0 = true := isClosedAt_imp_noLooseBVar (by rwa [← isClosed_def])
lemma isClosed_imp_hasFVar_false {A : Formula} (hA : A.isClosed = true) (x : ℕ) (σ : Ty) :
    A.hasFVar x σ = false :=
  (isClosedAt_iff_noLooseBVar_and_hasFVar.mp (by rwa [← isClosed_def])).2 x σ

/-- Environment substitution has no effect on a closed formula. -/
theorem isClosed_imp_substEnv_eq {A : Formula} (hA : A.isClosed = true) (env : ℕ → Ty → Term) :
    A.substEnv env = A := by
  rw [substEnv_congr (env₂ := Term.fvar) fun x σ hfv ↦
    absurd hfv (by simp [isClosed_imp_hasFVar_false hA x σ]), substEnv_fvar_eq]

end Formula

/-! ### Congruence, Type Preservation, and Conversion Rules -/

namespace ValidBetaIotaConv

private lemma eqvGen_map {R : Term → Term → Prop} (f : Term → Term)
    (hstep : ∀ a b, R a b → R (f a) (f b)) {a b : Term} (h : Relation.EqvGen R a b) :
    Relation.EqvGen R (f a) (f b) := by
  induction h with
  | rel _ _ hr => exact .rel _ _ (hstep _ _ hr)
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

/-- Reflexivity of well-typed $\beta\iota$-conversion. -/
theorem refl (t : Term) : ValidBetaIotaConv t t := Relation.EqvGen.refl t
/-- Symmetry of well-typed $\beta\iota$-conversion. -/
theorem symm {t s : Term} (h : ValidBetaIotaConv t s) : ValidBetaIotaConv s t :=
  Relation.EqvGen.symm _ _ h
/-- Transitivity of well-typed $\beta\iota$-conversion. -/
theorem trans {t s u : Term} (h₁ : ValidBetaIotaConv t s) (h₂ : ValidBetaIotaConv s u) :
    ValidBetaIotaConv t u := Relation.EqvGen.trans _ _ _ h₁ h₂
/-- Single-step embedding into well-typed $\beta\iota$-conversion. -/
theorem step {t s : Term} (h : ValidBetaIotaStep t s) : ValidBetaIotaConv t s :=
  Relation.EqvGen.rel _ _ h
/-- Left congruence of well-typed $\beta\iota$-conversion under application. -/
theorem app_left {t t' s : Term} (h : ValidBetaIotaConv t t') :
    ValidBetaIotaConv (.app t s) (.app t' s) := eqvGen_map (·.app s) (fun _ _ ↦ .appLeft) h
/-- Right congruence of well-typed $\beta\iota$-conversion under application. -/
theorem app_right {t s s' : Term} (h : ValidBetaIotaConv s s') :
    ValidBetaIotaConv (.app t s) (.app t s') := eqvGen_map (t.app ·) (fun _ _ ↦ .appRight) h
/-- Congruence of well-typed $\beta\iota$-conversion under binary application. -/
theorem app {t t' s s' : Term} (ht : ValidBetaIotaConv t t') (hs : ValidBetaIotaConv s s') :
    ValidBetaIotaConv (.app t s) (.app t' s') := trans (app_left ht) (app_right hs)
/-- Left congruence of well-typed $\beta\iota$-conversion under pairing. -/
theorem pair_left {t t' s : Term} (h : ValidBetaIotaConv t t') :
    ValidBetaIotaConv (.pair t s) (.pair t' s) := eqvGen_map (·.pair s) (fun _ _ ↦ .pairLeft) h
/-- Right congruence of well-typed $\beta\iota$-conversion under pairing. -/
theorem pair_right {t s s' : Term} (h : ValidBetaIotaConv s s') :
    ValidBetaIotaConv (.pair t s) (.pair t s') := eqvGen_map (t.pair ·) (fun _ _ ↦ .pairRight) h
/-- Congruence of well-typed $\beta\iota$-conversion under pairing. -/
theorem pair {t t' s s' : Term} (ht : ValidBetaIotaConv t t') (hs : ValidBetaIotaConv s s') :
    ValidBetaIotaConv (.pair t s) (.pair t' s') := trans (pair_left ht) (pair_right hs)
/-- Congruence of well-typed $\beta\iota$-conversion under $\lambda$-abstraction. -/
theorem lam {τ : Ty} {body body' : Term} (h : ValidBetaIotaConv body body') :
    ValidBetaIotaConv (.lam τ body) (.lam τ body') := eqvGen_map (.lam τ) (fun _ _ ↦ .lamBody) h

/-- Congruence of well-typed $\beta\iota$-conversion under opening at index `k`. -/
theorem openTerm {u v : Term} (h : ValidBetaIotaConv u v) (t : Term) (k : ℕ) :
    ValidBetaIotaConv (t.openTerm k u) (t.openTerm k v) := by
  induction t generalizing k with
  | bvar i _ => by_cases hik : i = k <;> simp [hik, h, refl]
  | pair _ _ iht ihs => simp only [Term.openTerm_pair]; exact pair (iht k) (ihs k)
  | app _ _ iht ihs => simp only [Term.openTerm_app]; exact app (iht k) (ihs k)
  | lam _ _ ih => simp only [Term.openTerm_lam]; exact lam (ih (k + 1))
  | _ => simp [refl]

/-- Congruence of well-typed $\beta\iota$-conversion under free-variable substitution. -/
theorem substTerm {x : ℕ} {τ : Ty} {u v : Term} (h : ValidBetaIotaConv u v) (t : Term) :
    ValidBetaIotaConv (t.substTerm x τ u) (t.substTerm x τ v) := by
  induction t with
  | fvar _ _ =>
    simp only [Term.substTerm_fvar]
    split
    · exact h
    · exact refl _
  | pair _ _ iht ihs => simp only [Term.substTerm_pair]; exact pair iht ihs
  | app _ _ iht ihs => simp only [Term.substTerm_app]; exact app iht ihs
  | lam _ _ ih => simp only [Term.substTerm_lam]; exact lam ih
  | _ => simp [refl]

/-- Single-step well-typed $\beta\iota$-reduction preserves inferred term types. -/
theorem step_typeOf_eq {t s : Term} (h : ValidBetaIotaStep t s) : t.typeOf = s.typeOf := by
  induction h with
  | @beta _ body u hu _ hbv _ =>
    cases h1 : body.typeOf <;> simp [h1, hu, Term.typeOf_openTerm hu hbv]
  | pairLeft _ ih | pairRight _ ih | appLeft _ ih | appRight _ ih | lamBody _ ih => simp [ih]
  | _ => simp_all

/-- Well-typed $\beta\iota$-conversion preserves inferred term types. -/
theorem typeOf_eq {t s : Term} (h : ValidBetaIotaConv t s) : t.typeOf = s.typeOf := by
  induction h with
  | rel _ _ hs => exact step_typeOf_eq hs
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end ValidBetaIotaConv

/-- Truth and falsity are not $\beta\iota$-convertible, by soundness and consistency of
$\mathsf{PA}^\omega$. -/
theorem not_validBetaIotaConv_tt_ff : ¬ ValidBetaIotaConv .tt .ff := fun h ↦
  (System.isConsistent_iff .PA).mp paOmega_isConsistent
    ((provable_iff _ _).mpr (Formula.falsehood_def ▸
      (.conv (by simp) (by simp) h (Formula.top_def ▸ Derives.truth))))

/-! ### Tait Strong Computability and Closing Instantiation -/

/-- Tait strong computability predicate on closed System T terms of finite type `τ`. -/
def TaitComp : Ty → Term → Prop
  | .var k, t => t.isClosed = true ∧ t.typeOf = some (.var k)
  | .bool, t => t.isClosed = true ∧ t.typeOf = some .bool ∧
      (ValidBetaIotaConv t .tt ∨ ValidBetaIotaConv t .ff)
  | .nat, t => t.isClosed = true ∧ t.typeOf = some .nat ∧
      ∃ n : ℕ, ValidBetaIotaConv t (.numeral n)
  | .list ρ, t => t.isClosed = true ∧ t.typeOf = some (.list ρ) ∧
      ∃ ts : List Term, (∀ a ∈ ts, TaitComp ρ a) ∧ ValidBetaIotaConv t (.termList ρ ts)
  | .prod τ ρ, t => t.isClosed = true ∧ t.typeOf = some (.prod τ ρ) ∧
      ∃ a b : Term, TaitComp τ a ∧ TaitComp ρ b ∧ ValidBetaIotaConv t (.pair a b)
  | .arrow τ ρ, t => t.isClosed = true ∧ t.typeOf = some (.arrow τ ρ) ∧
      ∀ a : Term, TaitComp τ a → TaitComp ρ (.app t a)

lemma taitComp_var_iff (k : ℕ) (t : Term) :
    TaitComp (.var k) t ↔ t.isClosed = true ∧ t.typeOf = some (.var k) := by simp [TaitComp]
lemma taitComp_bool_iff (t : Term) : TaitComp .bool t ↔ t.isClosed = true ∧
    t.typeOf = some .bool ∧ (ValidBetaIotaConv t .tt ∨ ValidBetaIotaConv t .ff) := by
  simp [TaitComp]
lemma taitComp_nat_iff (t : Term) : TaitComp .nat t ↔ t.isClosed = true ∧
    t.typeOf = some .nat ∧ ∃ n : ℕ, ValidBetaIotaConv t (.numeral n) := by simp [TaitComp]
lemma taitComp_list_iff (ρ : Ty) (t : Term) : TaitComp (.list ρ) t ↔ t.isClosed = true ∧
    t.typeOf = some (.list ρ) ∧ ∃ ts : List Term, (∀ a ∈ ts, TaitComp ρ a) ∧
    ValidBetaIotaConv t (.termList ρ ts) := by simp [TaitComp]
lemma taitComp_prod_iff (τ ρ : Ty) (t : Term) : TaitComp (.prod τ ρ) t ↔ t.isClosed = true ∧
    t.typeOf = some (.prod τ ρ) ∧ ∃ a b : Term, TaitComp τ a ∧ TaitComp ρ b ∧
    ValidBetaIotaConv t (.pair a b) := by simp [TaitComp]
lemma taitComp_arrow_iff (τ ρ : Ty) (t : Term) : TaitComp (.arrow τ ρ) t ↔ t.isClosed = true ∧
    t.typeOf = some (.arrow τ ρ) ∧ ∀ a : Term, TaitComp τ a → TaitComp ρ (.app t a) := by
  simp [TaitComp]

/-- Every strongly computable term is closed. -/
theorem TaitComp.isClosed {τ : Ty} {t : Term} (ht : TaitComp τ t) : t.isClosed = true := by
  cases τ <;> exact ht.1
/-- Every strongly computable term has no loose bound variables. -/
theorem TaitComp.noLooseBVar {τ : Ty} {t : Term} (ht : TaitComp τ t) : t.noLooseBVar 0 = true :=
  Term.isClosed_imp_noLooseBVar ht.isClosed
/-- Every strongly computable term of type `τ` infers type `τ`. -/
theorem TaitComp.typeOf {τ : Ty} {t : Term} (ht : TaitComp τ t) : t.typeOf = some τ := by
  cases τ with | var _ => exact ht.2 | _ => exact ht.2.1

/-- Tait computability is invariant backward along well-typed $\beta\iota$-conversion between
closed terms. -/
theorem TaitComp.of_conv {τ : Ty} {s t : Term} (hs : s.isClosed = true)
    (hconv : ValidBetaIotaConv s t) (ht : TaitComp τ t) : TaitComp τ s := by
  induction τ generalizing s t with
  | var _ => exact ⟨hs, hconv.typeOf_eq.trans ht.typeOf⟩
  | bool => exact ⟨hs, hconv.typeOf_eq.trans ht.typeOf,
      ((taitComp_bool_iff t).mp ht).2.2.imp (hconv.trans ·) (hconv.trans ·)⟩
  | nat =>
    obtain ⟨n, hn⟩ := ((taitComp_nat_iff t).mp ht).2.2
    exact ⟨hs, hconv.typeOf_eq.trans ht.typeOf, n, hconv.trans hn⟩
  | list ρ =>
    obtain ⟨ts, hts, hl⟩ := ((taitComp_list_iff ρ t).mp ht).2.2
    exact ⟨hs, hconv.typeOf_eq.trans ht.typeOf, ts, hts, hconv.trans hl⟩
  | prod τ ρ =>
    obtain ⟨a, b, ha, hb, hp⟩ := ((taitComp_prod_iff τ ρ t).mp ht).2.2
    exact ⟨hs, hconv.typeOf_eq.trans ht.typeOf, a, b, ha, hb, hconv.trans hp⟩
  | arrow τ ρ _ ihρ =>
    exact ⟨hs, hconv.typeOf_eq.trans ht.typeOf, fun a ha ↦ ihρ (Term.isClosed_app hs ha.isClosed)
      (.app_left hconv) (((taitComp_arrow_iff τ ρ t).mp ht).2.2 a ha)⟩

/-- Tait computability is invariant forward along well-typed $\beta\iota$-conversion between
closed terms. -/
theorem TaitComp.conv {τ : Ty} {s t : Term} (ht : t.isClosed = true)
    (hconv : ValidBetaIotaConv s t) (hs : TaitComp τ s) : TaitComp τ t :=
  TaitComp.of_conv ht hconv.symm hs

private lemma taitComp_numeral (n : ℕ) : TaitComp .nat (.numeral n) :=
  ⟨Term.isClosed_numeral n, Term.typeOf_numeral n, n, .refl _⟩

private lemma taitComp_termList {ρ : Ty} {ts : List Term} (hts : ∀ a ∈ ts, TaitComp ρ a) :
    TaitComp (.list ρ) (.termList ρ ts) :=
  ⟨Term.isClosed_termList fun a ha ↦ (hts a ha).isClosed,
    Term.typeOf_termList fun a ha ↦ (hts a ha).typeOf, ts, hts, .refl _⟩

/-- Simultaneous closing instantiation replacing free variables `(x, σ)` via `fenv` and bound
variables `bvar i σ` with `i ≥ k` via `benv[i - k]` when the declared type matches. -/
def instTerm (fenv : ℕ → Ty → Term) (benv : List (Ty × Term)) : ℕ → Term → Term
  | _, .fvar x σ => fenv x σ
  | k, .bvar i σ =>
    if i < k then .bvar i σ
    else match benv[i - k]? with
      | some (τ, u) => if τ = σ then u else .bvar i σ
      | none => .bvar i σ
  | k, .pair t s => .pair (instTerm fenv benv k t) (instTerm fenv benv k s)
  | k, .app t s => .app (instTerm fenv benv k t) (instTerm fenv benv k s)
  | k, .lam τ body => .lam τ (instTerm fenv benv (k + 1) body)
  | _, t => t

@[simp] lemma instTerm_fvar (fenv benv k x σ) :
    instTerm fenv benv k (.fvar x σ) = fenv x σ := by rfl
@[simp] lemma instTerm_bvar (fenv benv k i σ) : instTerm fenv benv k (.bvar i σ) =
    if i < k then .bvar i σ
    else match benv[i - k]? with
      | some (τ, u) => if τ = σ then u else .bvar i σ
      | none => .bvar i σ := by rfl
@[simp] lemma instTerm_pair (fenv benv k t s) : instTerm fenv benv k (.pair t s) =
    .pair (instTerm fenv benv k t) (instTerm fenv benv k s) := by rfl
@[simp] lemma instTerm_tt (fenv benv k) : instTerm fenv benv k .tt = .tt := by rfl
@[simp] lemma instTerm_ff (fenv benv k) : instTerm fenv benv k .ff = .ff := by rfl
@[simp] lemma instTerm_zero (fenv benv k) : instTerm fenv benv k .zero = .zero := by rfl
@[simp] lemma instTerm_succ (fenv benv k) : instTerm fenv benv k .succ = .succ := by rfl
@[simp] lemma instTerm_nil (fenv benv k τ) : instTerm fenv benv k (.nil τ) = .nil τ := by rfl
@[simp] lemma instTerm_cons (fenv benv k τ) : instTerm fenv benv k (.cons τ) = .cons τ := by rfl
@[simp] lemma instTerm_split (fenv benv k ρ σ τ) :
    instTerm fenv benv k (.split ρ σ τ) = .split ρ σ τ := by rfl
@[simp] lemma instTerm_cases (fenv benv k τ) : instTerm fenv benv k (.cases τ) = .cases τ := by rfl
@[simp] lemma instTerm_recNat (fenv benv k τ) :
    instTerm fenv benv k (.recNat τ) = .recNat τ := by rfl
@[simp] lemma instTerm_recList (fenv benv k ρ τ) :
    instTerm fenv benv k (.recList ρ τ) = .recList ρ τ := by rfl
@[simp] lemma instTerm_app (fenv benv k t s) : instTerm fenv benv k (.app t s) =
    .app (instTerm fenv benv k t) (instTerm fenv benv k s) := by rfl
@[simp] lemma instTerm_lam (fenv benv k τ body) : instTerm fenv benv k (.lam τ body) =
    .lam τ (instTerm fenv benv (k + 1) body) := by rfl

/-- Closing instantiation acts as the identity on locally closed terms. -/
theorem instTerm_eq_self {fenv : ℕ → Ty → Term} {benv : List (Ty × Term)} {k : ℕ} {t : Term}
    (ht : t.isClosedAt k = true) : instTerm fenv benv k t = t := by
  induction t generalizing k with
  | fvar _ _ => simp at ht
  | bvar _ _ => simp only [Term.isClosedAt_bvar, decide_eq_true_eq] at ht; simp [ht]
  | pair _ _ iht ihs | app _ _ iht ihs =>
    simp only [Term.isClosedAt_pair, Term.isClosedAt_app, Bool.and_eq_true] at ht
    simp [iht ht.1, ihs ht.2]
  | lam _ _ ih => simp only [Term.isClosedAt_lam] at ht; simp [ih ht]
  | _ => simp

private lemma bv_lam {ρ : Ty} {body : Term} {k j : ℕ} {τ : Ty}
    (h : (Term.lam ρ body).bvarHasType (k + j) τ = true) :
    body.bvarHasType ((k + 1) + j) τ = true := by
  simp only [Term.bvarHasType_lam] at h; rwa [Nat.add_right_comm k j 1] at h

private lemma bvar_ty_eq {i k : ℕ} {σ τ : Ty} (hik : i = k)
    (h : (Term.bvar i σ).bvarHasType k τ = true) : τ = σ := by
  simp only [Term.bvarHasType_bvar, decide_eq_true_eq] at h
  exact h.elim (fun hne ↦ absurd hik hne) Eq.symm

/-- Closing instantiation produces a locally closed term at depth `k` when `fenv` and `benv` are
closed and bound-variable types match. -/
theorem isClosedAt_instTerm {fenv : ℕ → Ty → Term} {benv : List (Ty × Term)} {k : ℕ} {t : Term}
    (hf : ∀ x σ, t.hasFVar x σ = true → (fenv x σ).isClosed = true)
    (hb : ∀ p ∈ benv, p.2.isClosed = true)
    (hbv : ∀ j p, benv[j]? = some p → t.bvarHasType (k + j) p.1 = true)
    (hnl : t.noLooseBVar (k + benv.length) = true) :
    (instTerm fenv benv k t).isClosedAt k = true := by
  induction t generalizing k with
  | fvar x σ =>
    exact Term.isClosedAt_mono (Nat.zero_le k) _ (Term.isClosed_def _ ▸ hf x σ (by simp))
  | bvar i σ =>
    simp only [instTerm_bvar]; split
    · next hik => simp [hik]
    · simp only [Term.noLooseBVar_bvar, decide_eq_true_eq] at hnl
      have hidx : i - k < benv.length := by omega
      have hget := List.getElem?_eq_getElem hidx
      obtain rfl := bvar_ty_eq (by omega) (hbv (i - k) benv[i - k] hget)
      simp only [hget, ↓reduceIte]
      exact Term.isClosedAt_mono (Nat.zero_le k) _
        (Term.isClosed_def _ ▸ hb _ (List.getElem_mem hidx))
  | pair t s iht ihs | app t s iht ihs =>
    simp only [Term.noLooseBVar_pair, Term.noLooseBVar_app, Term.isClosedAt_pair,
      Term.isClosedAt_app, instTerm_pair, instTerm_app, Bool.and_eq_true] at hnl ⊢
    have hbv' : ∀ j p, benv[j]? = some p →
        t.bvarHasType (k + j) p.1 = true ∧ s.bvarHasType (k + j) p.1 = true :=
      fun j p hp ↦ by simpa [Bool.and_eq_true] using hbv j p hp
    exact ⟨iht (fun x σ h ↦ hf x σ (by simp [h])) (fun j p hp ↦ (hbv' j p hp).1) hnl.1,
      ihs (fun x σ h ↦ hf x σ (by simp [h])) (fun j p hp ↦ (hbv' j p hp).2) hnl.2⟩
  | lam τ body ih =>
    simp only [instTerm_lam, Term.isClosedAt_lam]
    refine ih (fun x σ h ↦ hf x σ (by simp [h])) (fun j p hp ↦ bv_lam (hbv j p hp)) ?_
    simp only [Term.noLooseBVar_lam] at hnl; rwa [Nat.add_right_comm k benv.length 1] at hnl
  | _ => simp

/-- Closing instantiation preserves `Term.typeOf` when `fenv` and `benv` respect variable
types. -/
theorem typeOf_instTerm {fenv : ℕ → Ty → Term} {benv : List (Ty × Term)} {k : ℕ} {t : Term}
    (hf : ∀ x σ, t.hasFVar x σ = true → (fenv x σ).typeOf = some σ)
    (hb : ∀ p ∈ benv, p.2.typeOf = some p.1)
    (hbv : ∀ j p, benv[j]? = some p → t.bvarHasType (k + j) p.1 = true) :
    (instTerm fenv benv k t).typeOf = t.typeOf := by
  induction t generalizing k with
  | fvar x σ => simp [hf x σ (by simp)]
  | bvar i σ =>
    simp only [instTerm_bvar]; split; · rfl
    cases hget : benv[i - k]? with
    | none => rfl
    | some p =>
      obtain rfl := bvar_ty_eq (by omega) (hbv (i - k) p hget)
      simpa using hb p (List.mem_of_getElem? hget)
  | pair t s iht ihs | app t s iht ihs =>
    simp only [instTerm_pair, instTerm_app, Term.typeOf_pair, Term.typeOf_app]
    have hbv' : ∀ j p, benv[j]? = some p →
        t.bvarHasType (k + j) p.1 = true ∧ s.bvarHasType (k + j) p.1 = true :=
      fun j p hp ↦ by simpa [Bool.and_eq_true] using hbv j p hp
    rw [iht (fun x σ h ↦ hf x σ (by simp [h])) (fun j p hp ↦ (hbv' j p hp).1),
      ihs (fun x σ h ↦ hf x σ (by simp [h])) (fun j p hp ↦ (hbv' j p hp).2)]
  | lam τ body ih =>
    simp only [instTerm_lam, Term.typeOf_lam]
    rw [ih (fun x σ h ↦ hf x σ (by simp [h])) (fun j p hp ↦ bv_lam (hbv j p hp))]
  | _ => rfl

private lemma bvarHasType_instTerm_of_lt {fenv : ℕ → Ty → Term} {benv : List (Ty × Term)}
    {k m : ℕ} {τ : Ty} {t : Term} (hm : m < k)
    (hf : ∀ x σ, t.hasFVar x σ = true → (fenv x σ).noLooseBVar 0 = true)
    (hb : ∀ p ∈ benv, p.2.noLooseBVar 0 = true) (ht : t.bvarHasType m τ = true) :
    (instTerm fenv benv k t).bvarHasType m τ = true := by
  induction t generalizing k m with
  | fvar x σ => exact bvarHasType_of_noLooseBVar (Nat.zero_le m) (hf x σ (by simp))
  | bvar i σ =>
    simp only [instTerm_bvar]; split; · exact ht
    cases hget : benv[i - k]? with
    | none => exact ht
    | some p =>
      by_cases hρ : p.1 = σ
      · simp only [hρ, ↓reduceIte]
        exact bvarHasType_of_noLooseBVar (Nat.zero_le m) (hb p (List.mem_of_getElem? hget))
      · simp only [hρ, ↓reduceIte, Term.bvarHasType_bvar, decide_eq_true_eq]; left; omega
  | pair t s iht ihs | app t s iht ihs =>
    simp only [instTerm_pair, instTerm_app, Term.bvarHasType_pair, Term.bvarHasType_app,
      Bool.and_eq_true] at ht ⊢
    exact ⟨iht hm (fun x σ h ↦ hf x σ (by simp [h])) ht.1,
      ihs hm (fun x σ h ↦ hf x σ (by simp [h])) ht.2⟩
  | lam ρ body ih =>
    simp only [instTerm_lam, Term.bvarHasType_lam] at ht ⊢
    exact ih (Nat.add_lt_add_right hm 1) (fun x σ h ↦ hf x σ (by simp [h])) ht
  | _ => simp

/-- Opening an instantiated $\lambda$-body at index `k` with `a` coincides with prepending
`(τ, a)` to the bound-variable stack `benv`. -/
theorem openTerm_instTerm {fenv : ℕ → Ty → Term} {benv : List (Ty × Term)} {k : ℕ} {τ : Ty}
    {a body : Term} (hf : ∀ x σ, body.hasFVar x σ = true → (fenv x σ).isClosed = true)
    (hb : ∀ p ∈ benv, p.2.isClosed = true) (hbv : body.bvarHasType k τ = true) :
    (instTerm fenv benv (k + 1) body).openTerm k a = instTerm fenv ((τ, a) :: benv) k body := by
  induction body generalizing k with
  | fvar x σ => exact Term.isClosed_imp_openTerm (hf x σ (by simp)) k a
  | bvar i σ =>
    simp only [instTerm_bvar]
    rcases Nat.lt_trichotomy i k with hik | rfl | hki
    · simp [hik, Nat.lt_succ_of_lt hik, Nat.ne_of_lt hik]
    · obtain rfl := bvar_ty_eq rfl hbv; simp
    · have h1 : ¬ i < k := by omega
      have h2 : ¬ i < k + 1 := by omega
      have hsub : i - k = (i - (k + 1)) + 1 := by omega
      simp only [h1, h2, ↓reduceIte, hsub, List.getElem?_cons_succ]
      cases hget : benv[i - (k + 1)]? with
      | none => simp [Nat.ne_of_gt hki]
      | some p =>
        by_cases hρ : p.1 = σ
        · simp [hρ, Term.isClosed_imp_openTerm (hb p (List.mem_of_getElem? hget)) k a]
        · simp [hρ, Nat.ne_of_gt hki]
  | pair t s iht ihs | app t s iht ihs =>
    simp only [Term.bvarHasType_pair, Term.bvarHasType_app, Bool.and_eq_true] at hbv
    simp [iht (fun x σ h ↦ hf x σ (by simp [h])) hbv.1,
      ihs (fun x σ h ↦ hf x σ (by simp [h])) hbv.2]
  | lam ρ b ih =>
    simp only [Term.bvarHasType_lam] at hbv; simp [ih (fun x σ h ↦ hf x σ (by simp [h])) hbv]
  | _ => simp

private lemma isClosed_of_at0 (t : Term) (h : t.isClosedAt 0 = true := by simp) :
    t.isClosed = true := by rw [Term.isClosed_def]; exact h
private lemma isClosed_pair {a b : Term} (ha : a.isClosed = true) (hb : b.isClosed = true) :
    (Term.pair a b).isClosed = true := by
  rw [Term.isClosed_def, Term.isClosedAt_pair, Bool.and_eq_true]
  exact ⟨Term.isClosed_def a ▸ ha, Term.isClosed_def b ▸ hb⟩
private lemma isClosed_app2 {f a b : Term} (hf : f.isClosed = true) (ha : a.isClosed = true)
    (hb : b.isClosed = true) : ((f.app a).app b).isClosed = true :=
  Term.isClosed_app (Term.isClosed_app hf ha) hb
private lemma isClosed_app3 {f a b c : Term} (hf : f.isClosed = true) (ha : a.isClosed = true)
    (hb : b.isClosed = true) (hc : c.isClosed = true) :
    (((f.app a).app b).app c).isClosed = true :=
  Term.isClosed_app (isClosed_app2 hf ha hb) hc

private lemma taitComp_recNat_numeral {τ : Ty} {b s : Term}
    (hb : TaitComp τ b) (hs : TaitComp (.arrow .nat (.arrow τ τ)) s) :
    ∀ k : ℕ, TaitComp τ (.app (.app (.app (.recNat τ) (.numeral k)) b) s)
  | 0 => by
    rw [Term.numeral_zero]
    exact TaitComp.of_conv
      (isClosed_app3 (isClosed_of_at0 (.recNat τ)) (isClosed_of_at0 .zero) hb.isClosed hs.isClosed)
      (.step (.recNatZero hb.typeOf hs.typeOf)) hb
  | k + 1 => by
    have ih := taitComp_recNat_numeral hb hs k
    have hs1 := ((taitComp_arrow_iff _ _ _).mp hs).2.2 (.numeral k) (taitComp_numeral k)
    rw [Term.numeral_succ]
    exact TaitComp.of_conv (isClosed_app3 (isClosed_of_at0 (.recNat τ))
        (Term.isClosed_app (isClosed_of_at0 .succ) (Term.isClosed_numeral k))
        hb.isClosed hs.isClosed) (.step (.recNatSucc (Term.typeOf_numeral k) hb.typeOf hs.typeOf))
      (((taitComp_arrow_iff _ _ _).mp hs1).2.2 _ ih)

private lemma taitComp_recList_termList {ρ τ : Ty} {b s : Term}
    (hb : TaitComp τ b) (hs : TaitComp (.arrow ρ (.arrow (.list ρ) (.arrow τ τ))) s) :
    ∀ ts : List Term, (∀ a ∈ ts, TaitComp ρ a) →
      TaitComp τ (.app (.app (.app (.recList ρ τ) (.termList ρ ts)) b) s)
  | [], _ => by
    rw [Term.termList_nil]
    exact TaitComp.of_conv (isClosed_app3 (isClosed_of_at0 (.recList ρ τ))
        (isClosed_of_at0 (.nil ρ)) hb.isClosed hs.isClosed)
      (.step (.recListNil hb.typeOf hs.typeOf)) hb
  | x :: xs, hts => by
    have hx := hts x List.mem_cons_self
    have hxs : ∀ a ∈ xs, TaitComp ρ a := fun a ha ↦ hts a (List.mem_cons_of_mem _ ha)
    have hl : TaitComp (.list ρ) (.termList ρ xs) := taitComp_termList hxs
    have hs1 := ((taitComp_arrow_iff _ _ _).mp hs).2.2 x hx
    have hs2 := ((taitComp_arrow_iff _ _ _).mp hs1).2.2 (.termList ρ xs) hl
    rw [Term.termList_cons]
    exact TaitComp.of_conv (isClosed_app3 (isClosed_of_at0 (.recList ρ τ))
        (isClosed_app2 (isClosed_of_at0 (.cons ρ)) hx.isClosed hl.isClosed)
        hb.isClosed hs.isClosed) (.step (.recListCons hx.typeOf hl.typeOf hb.typeOf hs.typeOf))
      (((taitComp_arrow_iff _ _ _).mp hs2).2.2 _ (taitComp_recList_termList hb hs xs hxs))

/-- **Fundamental theorem of Tait computability**: every closing instantiation of a well-typed
term with well-typed $\lambda$-binders is strongly computable. -/
theorem taitComp_instTerm {fenv : ℕ → Ty → Term} {benv : List (Ty × Term)} {t : Term} {τ : Ty}
    (hf : ∀ x σ, t.hasFVar x σ = true → TaitComp σ (fenv x σ))
    (hb : ∀ p ∈ benv, TaitComp p.1 p.2)
    (hbv : ∀ j p, benv[j]? = some p → t.bvarHasType j p.1 = true)
    (hnl : t.noLooseBVar benv.length = true)
    (hwt : t.bvarWellTyped = true) (ht : t.typeOf = some τ) :
    TaitComp τ (instTerm fenv benv 0 t) := by
  induction t generalizing benv τ with
  | fvar x σ =>
    simp only [Term.typeOf_fvar, Option.some.injEq] at ht; subst ht; exact hf x σ (by simp)
  | bvar i σ =>
    simp only [Term.typeOf_bvar, Option.some.injEq] at ht; subst ht
    simp only [Term.noLooseBVar_bvar, decide_eq_true_eq] at hnl
    have hget := List.getElem?_eq_getElem hnl
    obtain rfl := bvar_ty_eq rfl (hbv i benv[i] hget)
    simpa [instTerm_bvar, hget] using hb benv[i] (List.getElem_mem hnl)
  | pair t₁ t₂ ih₁ ih₂ =>
    simp only [Term.typeOf_pair] at ht
    rcases ht₁ : t₁.typeOf with _ | τ₁ <;> rcases ht₂ : t₂.typeOf with _ | τ₂ <;>
      simp only [ht₁, ht₂] at ht <;> cases ht
    simp only [Term.noLooseBVar_pair, Term.bvarWellTyped_pair, Bool.and_eq_true] at hnl hwt
    have hbv' : ∀ j p, benv[j]? = some p →
        t₁.bvarHasType j p.1 = true ∧ t₂.bvarHasType j p.1 = true :=
      fun j p hp ↦ by simpa [Bool.and_eq_true] using hbv j p hp
    have ht1 := ih₁ (fun x σ h ↦ hf x σ (by simp [h])) hb (fun j p hp ↦ (hbv' j p hp).1)
      hnl.1 hwt.1 ht₁
    have ht2 := ih₂ (fun x σ h ↦ hf x σ (by simp [h])) hb (fun j p hp ↦ (hbv' j p hp).2)
      hnl.2 hwt.2 ht₂
    exact (taitComp_prod_iff _ _ _).mpr ⟨isClosed_pair ht1.isClosed ht2.isClosed,
      by simp [ht1.typeOf, ht2.typeOf], _, _, ht1, ht2, .refl _⟩
  | tt =>
    simp only [Term.typeOf_tt, Option.some.injEq] at ht; subst ht
    exact ⟨isClosed_of_at0 .tt, by simp, .inl (.refl _)⟩
  | ff =>
    simp only [Term.typeOf_ff, Option.some.injEq] at ht; subst ht
    exact ⟨isClosed_of_at0 .ff, by simp, .inr (.refl _)⟩
  | zero =>
    simp only [Term.typeOf_zero, Option.some.injEq] at ht; subst ht
    exact ⟨isClosed_of_at0 .zero, by simp, 0, by simp [Term.numeral_zero, ValidBetaIotaConv.refl]⟩
  | succ =>
    simp only [Term.typeOf_succ, Option.some.injEq] at ht; subst ht
    refine ⟨isClosed_of_at0 .succ, by simp, fun a ha ↦ ?_⟩
    obtain ⟨n, hn⟩ := ((taitComp_nat_iff _).mp ha).2.2
    exact ⟨Term.isClosed_app (isClosed_of_at0 .succ) ha.isClosed, by simp [ha.typeOf],
      n + 1, by simpa [Term.numeral_succ] using ValidBetaIotaConv.app_right (t := .succ) hn⟩
  | nil ρ =>
    simp only [Term.typeOf_nil, Option.some.injEq] at ht; subst ht
    exact ⟨isClosed_of_at0 (.nil ρ), by simp, [], by simp,
      by simp [Term.termList_nil, ValidBetaIotaConv.refl]⟩
  | cons ρ =>
    simp only [Term.typeOf_cons, Option.some.injEq] at ht; subst ht
    refine ⟨isClosed_of_at0 (.cons ρ), by simp, fun x hx ↦
      ⟨Term.isClosed_app (isClosed_of_at0 (.cons ρ)) hx.isClosed, by simp [hx.typeOf],
        fun l hl ↦ ?_⟩⟩
    obtain ⟨ts, hts, htl⟩ := ((taitComp_list_iff ρ l).mp hl).2.2
    exact ⟨isClosed_app2 (isClosed_of_at0 (.cons ρ)) hx.isClosed hl.isClosed,
      by simp [hx.typeOf, hl.typeOf], x :: ts,
        fun a ha ↦ (List.mem_cons.mp ha).elim (fun h ↦ h ▸ hx) (hts a),
      by simpa [Term.termList_cons] using ValidBetaIotaConv.app_right (t := .app (.cons ρ) x) htl⟩
  | split ρ σ τ' =>
    simp only [Term.typeOf_split, Option.some.injEq] at ht; subst ht
    refine ⟨isClosed_of_at0 (.split ρ σ τ'), by simp, fun p hp ↦
      ⟨Term.isClosed_app (isClosed_of_at0 (.split ρ σ τ')) hp.isClosed, by simp [hp.typeOf],
        fun f hf' ↦ ?_⟩⟩
    obtain ⟨a, b, ha, hb', hpair⟩ := ((taitComp_prod_iff ρ σ p).mp hp).2.2
    exact TaitComp.of_conv
      (isClosed_app2 (isClosed_of_at0 (.split ρ σ τ')) hp.isClosed hf'.isClosed)
      (.trans (.app_left (.app_right hpair)) (.step (.splitPair ha.typeOf hb'.typeOf hf'.typeOf)))
      (((taitComp_arrow_iff _ _ _).mp (((taitComp_arrow_iff _ _ _).mp hf').2.2 a ha)).2.2 b hb')
  | cases τ' =>
    simp only [Term.typeOf_cases, Option.some.injEq] at ht; subst ht
    refine ⟨isClosed_of_at0 (.cases τ'), by simp, fun c hc ↦
      ⟨Term.isClosed_app (isClosed_of_at0 (.cases τ')) hc.isClosed, by simp [hc.typeOf],
        fun u hu ↦ ⟨isClosed_app2 (isClosed_of_at0 (.cases τ')) hc.isClosed hu.isClosed,
          by simp [hc.typeOf, hu.typeOf], fun v hv ↦ ?_⟩⟩⟩
    have hcl := isClosed_app3 (isClosed_of_at0 (.cases τ')) hc.isClosed hu.isClosed hv.isClosed
    rcases ((taitComp_bool_iff c).mp hc).2.2 with htt | hff
    · exact TaitComp.of_conv hcl (.trans (.app_left (.app_left (.app_right htt)))
        (.step (.casesTrue hu.typeOf hv.typeOf))) hu
    · exact TaitComp.of_conv hcl (.trans (.app_left (.app_left (.app_right hff)))
        (.step (.casesFalse hu.typeOf hv.typeOf))) hv
  | recNat τ' =>
    simp only [Term.typeOf_recNat, Option.some.injEq] at ht; subst ht
    refine ⟨isClosed_of_at0 (.recNat τ'), by simp, fun n hn ↦
      ⟨Term.isClosed_app (isClosed_of_at0 (.recNat τ')) hn.isClosed, by simp [hn.typeOf],
        fun b hb' ↦ ⟨isClosed_app2 (isClosed_of_at0 (.recNat τ')) hn.isClosed hb'.isClosed,
          by simp [hn.typeOf, hb'.typeOf], fun s hs' ↦ ?_⟩⟩⟩
    obtain ⟨k, hk⟩ := ((taitComp_nat_iff n).mp hn).2.2
    exact TaitComp.of_conv
      (isClosed_app3 (isClosed_of_at0 (.recNat τ')) hn.isClosed hb'.isClosed hs'.isClosed)
      (.app_left (.app_left (.app_right hk))) (taitComp_recNat_numeral hb' hs' k)
  | recList ρ τ' =>
    simp only [Term.typeOf_recList, Option.some.injEq] at ht; subst ht
    refine ⟨isClosed_of_at0 (.recList ρ τ'), by simp, fun l hl ↦
      ⟨Term.isClosed_app (isClosed_of_at0 (.recList ρ τ')) hl.isClosed, by simp [hl.typeOf],
        fun b hb' ↦ ⟨isClosed_app2 (isClosed_of_at0 (.recList ρ τ')) hl.isClosed hb'.isClosed,
          by simp [hl.typeOf, hb'.typeOf], fun s hs' ↦ ?_⟩⟩⟩
    obtain ⟨ts, hts, htl⟩ := ((taitComp_list_iff ρ l).mp hl).2.2
    exact TaitComp.of_conv
      (isClosed_app3 (isClosed_of_at0 (.recList ρ τ')) hl.isClosed hb'.isClosed hs'.isClosed)
      (.app_left (.app_left (.app_right htl))) (taitComp_recList_termList hb' hs' ts hts)
  | app t₁ t₂ ih₁ ih₂ =>
    simp only [Term.typeOf_app] at ht
    rcases ht₁ : t₁.typeOf with _ | (_ | _ | _ | _ | ⟨σ, τ'⟩ | _) <;>
      rcases ht₂ : t₂.typeOf with _ | σ' <;> simp only [ht₁, ht₂] at ht
    all_goals try cases ht
    split at ht
    · next hσ =>
      subst hσ; cases ht
      simp only [Term.noLooseBVar_app, Term.bvarWellTyped_app, Bool.and_eq_true] at hnl hwt
      have hbv' : ∀ j p, benv[j]? = some p →
          t₁.bvarHasType j p.1 = true ∧ t₂.bvarHasType j p.1 = true :=
        fun j p hp ↦ by simpa [Bool.and_eq_true] using hbv j p hp
      have hc1 := ih₁ (fun x α h ↦ hf x α (by simp [h])) hb (fun j p hp ↦ (hbv' j p hp).1)
        hnl.1 hwt.1 ht₁
      have hc2 := ih₂ (fun x α h ↦ hf x α (by simp [h])) hb (fun j p hp ↦ (hbv' j p hp).2)
        hnl.2 hwt.2 ht₂
      exact ((taitComp_arrow_iff _ _ _).mp hc1).2.2 _ hc2
    · cases ht
  | lam σ body ih =>
    simp only [Term.typeOf_lam] at ht
    rcases hbody : body.typeOf with _ | ρ <;> simp only [hbody] at ht <;> cases ht
    simp only [Term.noLooseBVar_lam, Term.bvarWellTyped_lam, Bool.and_eq_true] at hnl hwt
    let body' := instTerm fenv benv 1 body
    have hbv1 : ∀ j p, benv[j]? = some p → body.bvarHasType (1 + j) p.1 = true := fun j p hp ↦ by
      have h1 := hbv j p hp; simp only [Term.bvarHasType_lam] at h1; rwa [Nat.add_comm 1 j]
    have hbody'_cl : body'.isClosedAt 1 = true := isClosedAt_instTerm
      (fun x α h ↦ (hf x α (by simp [h])).isClosed) (fun p hp ↦ (hb p hp).isClosed)
      hbv1 (by rwa [Nat.add_comm 1 benv.length])
    have hlam_cl : (Term.lam σ body').isClosed = true := by
      rw [Term.isClosed_def, Term.isClosedAt_lam]; exact hbody'_cl
    have hlam_ty : (Term.lam σ body').typeOf = some (.arrow σ ρ) := by
      rw [Term.typeOf_lam, typeOf_instTerm (fun x α h ↦ (hf x α (by simp [h])).typeOf)
        (fun p hp ↦ (hb p hp).typeOf) hbv1, hbody]
    refine ⟨hlam_cl, hlam_ty, fun a ha ↦ ?_⟩
    have hbv0 : body'.bvarHasType 0 σ = true := bvarHasType_instTerm_of_lt (Nat.zero_lt_one)
      (fun x α h ↦ (hf x α (by simp [h])).noLooseBVar) (fun p hp ↦ (hb p hp).noLooseBVar) hwt.1
    have hih : TaitComp ρ (body'.openTerm 0 a) := by
      rw [openTerm_instTerm (fun x α h ↦ (hf x α (by simp [h])).isClosed)
        (fun p hp ↦ (hb p hp).isClosed) hwt.1]
      refine ih (benv := (σ, a) :: benv) (fun x α h ↦ hf x α (by simp [h]))
        (fun p hp ↦ (List.mem_cons.mp hp).elim (fun h ↦ h ▸ ha) (hb p))
        (fun j p hp ↦ by
          cases j with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hp; subst hp; exact hwt.1
          | succ j => simp only [List.getElem?_cons_succ] at hp; simpa using hbv j p hp)
        (by simpa using hnl) hwt.2 hbody
    exact TaitComp.of_conv (Term.isClosed_app hlam_cl ha.isClosed)
      (.step (.beta ha.typeOf ha.noLooseBVar hbv0 (Term.isClosedAt_imp_noLooseBVar hbody'_cl))) hih

/-! ### Closed Normalization Theorems -/

/-- Every closed, $\lambda$-well-typed System T term of type `τ` is Tait-computable. -/
theorem taitComp_of_isClosed {t : Term} {τ : Ty} (hc : t.isClosed = true)
    (hwt : t.bvarWellTyped = true) (ht : t.typeOf = some τ) : TaitComp τ t := by
  have heq : instTerm Term.fvar [] 0 t = t := instTerm_eq_self (by rwa [← Term.isClosed_def])
  rw [← heq]
  exact taitComp_instTerm (fenv := Term.fvar) (benv := [])
    (fun x σ hfv ↦ absurd hfv (by simp [Term.isClosed_imp_hasFVar_false hc x σ]))
    (fun _ hp ↦ by cases hp) (fun _ _ hp ↦ by cases hp)
    (by simpa using Term.isClosed_imp_noLooseBVar hc) hwt ht

/-- Every closed, $\lambda$-well-typed boolean term is $\beta\iota$-convertible to `.tt` or
`.ff`. -/
theorem bool_closed_conv_tt_or_ff {t : Term} (hc : t.isClosed = true)
    (hwt : t.bvarWellTyped = true) (ht : t.typeOf = some .bool) :
    ValidBetaIotaConv t .tt ∨ ValidBetaIotaConv t .ff :=
  ((taitComp_bool_iff t).mp (taitComp_of_isClosed hc hwt ht)).2.2

/-- Every closed, $\lambda$-well-typed natural-number term is $\beta\iota$-convertible to a
standard numeral `Term.numeral n`. -/
theorem nat_closed_conv_numeral {t : Term} (hc : t.isClosed = true)
    (hwt : t.bvarWellTyped = true) (ht : t.typeOf = some .nat) :
    ∃ n : ℕ, ValidBetaIotaConv t (.numeral n) :=
  ((taitComp_nat_iff t).mp (taitComp_of_isClosed hc hwt ht)).2.2

/-- Every closed, $\lambda$-well-typed list term of type `Ty.list ρ` is $\beta\iota$-convertible
to `Term.termList ρ ts` for a list of closed terms of type `ρ`. -/
theorem list_closed_conv_termList {ρ : Ty} {t : Term} (hc : t.isClosed = true)
    (hwt : t.bvarWellTyped = true) (ht : t.typeOf = some (.list ρ)) :
    ∃ ts : List Term, (∀ a ∈ ts, TaitComp ρ a) ∧ ValidBetaIotaConv t (.termList ρ ts) :=
  ((taitComp_list_iff ρ t).mp (taitComp_of_isClosed hc hwt ht)).2.2

/-- Every closed, $\lambda$-well-typed product term of type `Ty.prod τ ρ` is
$\beta\iota$-convertible to a pair `Term.pair a b` of computable components. -/
theorem prod_closed_conv_pair {τ ρ : Ty} {t : Term} (hc : t.isClosed = true)
    (hwt : t.bvarWellTyped = true) (ht : t.typeOf = some (.prod τ ρ)) :
    ∃ a b : Term, TaitComp τ a ∧ TaitComp ρ b ∧ ValidBetaIotaConv t (.pair a b) :=
  ((taitComp_prod_iff τ ρ t).mp (taitComp_of_isClosed hc hwt ht)).2.2

/-- A closed, $\lambda$-well-typed boolean term is $\beta\iota$-convertible to `.tt` if and only
if it evaluates to `true` in the standard set-theoretic model. -/
theorem bool_conv_tt_iff_evalTermAs (fenv : ℕ → ∀ τ : Ty, Val τ) {t : Term}
    (hc : t.isClosed = true) (hwt : t.bvarWellTyped = true) (ht : t.typeOf = some .bool) :
    ValidBetaIotaConv t .tt ↔ evalTermAs fenv [] t .bool = true := by
  have htnl : t.noLooseBVar 0 = true := Term.isClosed_imp_noLooseBVar hc
  constructor
  · intro hconv; exact Provable.sound
      ((provable_iff _ _).mpr (.conv ht htnl hconv.symm (Formula.top_def ▸ Derives.truth))) fenv
  · intro heval
    rcases bool_closed_conv_tt_or_ff hc hwt ht with htt | hff
    · exact htt
    · have hd : Derives .PA [.atom t] .falsehood := Formula.falsehood_def ▸ .conv (by simp)
        (by simp) hff (.assume (by simp [ht]) (by simpa using htnl) (by simp) List.mem_cons_self)
      have hfalse : (if h : Ty.bool = .bool then h ▸ false else Val.default .bool) = true := by
        have h' := Derives.sound hd fenv fun B hB ↦
          (List.mem_cons.mp hB).elim (fun h ↦ h ▸ heval) (fun hmem ↦ by cases hmem)
        rwa [Formula.falsehood_def] at h'
      split at hfalse
      · exact absurd hfalse Bool.false_ne_true
      · next h => exact absurd rfl h

end Papers.arxiv_2605_20452
