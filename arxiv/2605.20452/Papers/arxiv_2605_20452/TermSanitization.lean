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

public import Papers.arxiv_2605_20452.TaitComputability
import Mathlib.Data.Nat.Pairing

/-!
# Term Sanitization and Open Relational Computability for $\mathsf{HA}^\omega$

Syntactic variable-hygiene predicates, relational computability `RelComp` for open System T
terms whose free variables all carry base type variables `.var k`, type-variable substitution
`mapTy`, and derivation sanitization `sanTerm`, `sanFormula`, and `sanDerives` removing ill-typed
bound variables and optionally instantiating base type variables with $\mathbb{B}$.

## Main declarations

- `Papers.arxiv_2605_20452.Ty.noTyVar`, `Term.onlyVarFVars`, `Term.noTyVar`,
  `Formula.bvarWellTyped`, `Formula.noTyVar`: syntactic hygiene predicates.
- `Papers.arxiv_2605_20452.IsRelBase`, `RelComp`: relational computability on open
  base-type-variable terms.
- `Papers.arxiv_2605_20452.mapTy`, `mapVar`, `canonTerm`, `sanTerm`, `sanFormula`, `sanDerives`:
  type-variable/binder sanitization and derivation preservation.

## Source correspondence

- `ATrans.tex` (`arXiv:2605.20452v3`, Section 3.1,
  `prop:casesUndecidable`, lines 695--703).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_20452

/-! ### Syntactic Variable-Hygiene Predicates -/

namespace Ty

/-- Checks whether finite type `τ` contains no base type variables `Ty.var k`. -/
def noTyVar : Ty → Bool
  | var _ => false | bool | nat => true | list ρ => ρ.noTyVar
  | arrow τ ρ | prod τ ρ => τ.noTyVar && ρ.noTyVar

@[simp] lemma noTyVar_var (k) : (var k).noTyVar = false := by rfl
@[simp] lemma noTyVar_bool : bool.noTyVar = true := by rfl
@[simp] lemma noTyVar_nat : nat.noTyVar = true := by rfl
@[simp] lemma noTyVar_list (ρ) : (list ρ).noTyVar = ρ.noTyVar := by rfl
@[simp] lemma noTyVar_arrow (τ ρ) : (arrow τ ρ).noTyVar = (τ.noTyVar && ρ.noTyVar) := by rfl
@[simp] lemma noTyVar_prod (τ ρ) : (prod τ ρ).noTyVar = (τ.noTyVar && ρ.noTyVar) := by rfl

end Ty

namespace Term

/-- Checks whether every free variable in `t` has a base type variable `Ty.var k`. -/
def onlyVarFVars : Term → Bool
  | fvar _ (.var _) => true | fvar _ _ => false
  | pair t s | app t s => t.onlyVarFVars && s.onlyVarFVars
  | lam _ body => body.onlyVarFVars | _ => true

@[simp] lemma onlyVarFVars_fvar (x σ) :
    (fvar x σ).onlyVarFVars = match σ with | .var _ => true | _ => false := by cases σ <;> rfl
@[simp] lemma onlyVarFVars_bvar (i τ) : (bvar i τ).onlyVarFVars = true := by rfl
@[simp] lemma onlyVarFVars_pair (t s) :
    (pair t s).onlyVarFVars = (t.onlyVarFVars && s.onlyVarFVars) := by rfl
@[simp] lemma onlyVarFVars_app (t s) :
    (app t s).onlyVarFVars = (t.onlyVarFVars && s.onlyVarFVars) := by rfl
@[simp] lemma onlyVarFVars_lam (τ body) : (lam τ body).onlyVarFVars = body.onlyVarFVars := by rfl
@[simp] lemma onlyVarFVars_tt : tt.onlyVarFVars = true := by rfl
@[simp] lemma onlyVarFVars_ff : ff.onlyVarFVars = true := by rfl
@[simp] lemma onlyVarFVars_zero : zero.onlyVarFVars = true := by rfl
@[simp] lemma onlyVarFVars_succ : succ.onlyVarFVars = true := by rfl
@[simp] lemma onlyVarFVars_nil (ρ) : (nil ρ).onlyVarFVars = true := by rfl
@[simp] lemma onlyVarFVars_cons (ρ) : (cons ρ).onlyVarFVars = true := by rfl
@[simp] lemma onlyVarFVars_split (ρ σ τ) : (split ρ σ τ).onlyVarFVars = true := by rfl
@[simp] lemma onlyVarFVars_cases (τ) : (cases τ).onlyVarFVars = true := by rfl
@[simp] lemma onlyVarFVars_recNat (τ) : (recNat τ).onlyVarFVars = true := by rfl
@[simp] lemma onlyVarFVars_recList (ρ τ) : (recList ρ τ).onlyVarFVars = true := by rfl
@[simp] lemma onlyVarFVars_numeral : ∀ n : ℕ, (numeral n).onlyVarFVars = true
  | 0 => by simp
  | n + 1 => by simp [onlyVarFVars, onlyVarFVars_numeral n]

lemma onlyVarFVars_termList {ρ : Ty} {ts : List Term}
    (hts : ∀ a ∈ ts, a.onlyVarFVars = true) : (termList ρ ts).onlyVarFVars = true := by
  induction ts with
  | nil => simp
  | cons a _ ih =>
    simp [hts a List.mem_cons_self, ih fun b hb ↦ hts b (List.mem_cons_of_mem _ hb)]

lemma isClosedAt_imp_onlyVarFVars {k : ℕ} {t : Term} (ht : t.isClosedAt k = true) :
    t.onlyVarFVars = true := by
  induction t generalizing k with
  | fvar _ _ => simp at ht
  | pair _ _ iht ihs | app _ _ iht ihs =>
    simp only [isClosedAt_pair, isClosedAt_app, Bool.and_eq_true] at ht
    simp [iht ht.1, ihs ht.2]
  | lam _ _ ih => simp only [isClosedAt_lam] at ht; exact ih ht
  | _ => simp

lemma isClosed_imp_onlyVarFVars {t : Term} (ht : t.isClosed = true) : t.onlyVarFVars = true :=
  isClosedAt_imp_onlyVarFVars (isClosed_def t ▸ ht)

/-- Checks whether every type annotation and variable inside `t` contains no `Ty.var k`. -/
def noTyVar : Term → Bool
  | fvar _ τ | bvar _ τ | nil τ | cons τ | cases τ | recNat τ => τ.noTyVar
  | split ρ σ τ => ρ.noTyVar && σ.noTyVar && τ.noTyVar
  | recList ρ τ => ρ.noTyVar && τ.noTyVar
  | pair t s | app t s => t.noTyVar && s.noTyVar
  | lam τ body => τ.noTyVar && body.noTyVar | _ => true

@[simp] lemma noTyVar_fvar (x τ) : (fvar x τ).noTyVar = τ.noTyVar := by rfl
@[simp] lemma noTyVar_bvar (i τ) : (bvar i τ).noTyVar = τ.noTyVar := by rfl
@[simp] lemma noTyVar_pair (t s) : (pair t s).noTyVar = (t.noTyVar && s.noTyVar) := by rfl
@[simp] lemma noTyVar_app (t s) : (app t s).noTyVar = (t.noTyVar && s.noTyVar) := by rfl
@[simp] lemma noTyVar_lam (τ b) : (lam τ b).noTyVar = (τ.noTyVar && b.noTyVar) := by rfl

lemma isClosed_of_onlyVarFVars_noTyVar {t : Term} (hnl : t.noLooseBVar 0 = true)
    (hov : t.onlyVarFVars = true) (hnv : t.noTyVar = true) : t.isClosed = true := by
  have aux : ∀ k (s : Term), s.noLooseBVar k = true → s.onlyVarFVars = true →
      s.noTyVar = true → s.isClosedAt k = true := by
    intro k s; induction s generalizing k with
    | fvar _ σ => intro _ h1 h2; cases σ <;> simp at h1 h2
    | bvar _ _ => intro h _ _; simpa using h
    | pair _ _ iht ihs | app _ _ iht ihs =>
      intro h1 h2 h3; simp only [noLooseBVar_pair, noLooseBVar_app, onlyVarFVars_pair,
        onlyVarFVars_app, noTyVar_pair, noTyVar_app, Bool.and_eq_true] at h1 h2 h3
      simp [iht k h1.1 h2.1 h3.1, ihs k h1.2 h2.2 h3.2]
    | lam _ _ ih =>
      intro h1 h2 h3; simp only [noLooseBVar_lam, onlyVarFVars_lam, noTyVar_lam,
        Bool.and_eq_true] at h1 h2 h3
      simpa using ih (k + 1) h1 h2 h3.2
    | _ => intro _ _ _; simp
  rw [isClosed_def]; exact aux 0 t hnl hov hnv

end Term

namespace Formula

/-- Checks whether every term inside `A` satisfies `Term.bvarWellTyped`. -/
def bvarWellTyped : Formula → Bool
  | bot => true | atom t => t.bvarWellTyped
  | imp A B | and A B | or A B => A.bvarWellTyped && B.bvarWellTyped
  | all _ A | ex _ A => A.bvarWellTyped

@[simp] lemma bvarWellTyped_bot : bot.bvarWellTyped = true := by rfl
@[simp] lemma bvarWellTyped_atom (t) : (atom t).bvarWellTyped = t.bvarWellTyped := by rfl
@[simp] lemma bvarWellTyped_imp (A B) :
    (imp A B).bvarWellTyped = (A.bvarWellTyped && B.bvarWellTyped) := by rfl
@[simp] lemma bvarWellTyped_and (A B) :
    (and A B).bvarWellTyped = (A.bvarWellTyped && B.bvarWellTyped) := by rfl
@[simp] lemma bvarWellTyped_all (τ A) : (all τ A).bvarWellTyped = A.bvarWellTyped := by rfl
@[simp] lemma bvarWellTyped_or (A B) :
    (or A B).bvarWellTyped = (A.bvarWellTyped && B.bvarWellTyped) := by rfl
@[simp] lemma bvarWellTyped_ex (τ A) : (ex τ A).bvarWellTyped = A.bvarWellTyped := by rfl

/-- Checks whether every type annotation and term inside `A` contains no `Ty.var k`. -/
def noTyVar : Formula → Bool
  | bot => true | atom t => t.noTyVar
  | imp A B | and A B | or A B => A.noTyVar && B.noTyVar
  | all τ A | ex τ A => τ.noTyVar && A.noTyVar

@[simp] lemma noTyVar_bot : bot.noTyVar = true := by rfl
@[simp] lemma noTyVar_atom (t) : (atom t).noTyVar = t.noTyVar := by rfl
@[simp] lemma noTyVar_imp (A B) : (imp A B).noTyVar = (A.noTyVar && B.noTyVar) := by rfl
@[simp] lemma noTyVar_and (A B) : (and A B).noTyVar = (A.noTyVar && B.noTyVar) := by rfl
@[simp] lemma noTyVar_all (τ A) : (all τ A).noTyVar = (τ.noTyVar && A.noTyVar) := by rfl
@[simp] lemma noTyVar_or (A B) : (or A B).noTyVar = (A.noTyVar && B.noTyVar) := by rfl
@[simp] lemma noTyVar_ex (τ A) : (ex τ A).noTyVar = (τ.noTyVar && A.noTyVar) := by rfl

end Formula

private lemma hasFVar_noTyVar {t : Term} {x : ℕ} {σ : Ty} (ht : t.noTyVar = true)
    (hf : t.hasFVar x σ = true) : σ.noTyVar = true := by
  induction t with
  | fvar _ _ =>
    simp only [Term.hasFVar_fvar, decide_eq_true_eq] at hf; rcases hf with ⟨_, rfl⟩; simpa using ht
  | pair _ _ ih1 ih2 | app _ _ ih1 ih2 =>
    simp only [Term.hasFVar_pair, Term.hasFVar_app, Bool.or_eq_true] at hf
    simp only [Term.noTyVar_pair, Term.noTyVar_app, Bool.and_eq_true] at ht
    exact hf.elim (ih1 ht.1) (ih2 ht.2)
  | lam _ _ ih =>
    simp only [Term.hasFVar_lam] at hf
    simp only [Term.noTyVar_lam, Bool.and_eq_true] at ht
    exact ih ht.2 hf
  | _ => simp at hf

/-! ### Relational Computability for Open Base-Type-Variable Terms (`RelComp`) -/

/-- Base well-typedness and variable-hygiene conditions for `RelComp`. -/
def IsRelBase (τ : Ty) (t : Term) : Prop :=
  t.noLooseBVar 0 = true ∧ t.onlyVarFVars = true ∧ t.bvarWellTyped = true ∧ t.typeOf = some τ

lemma IsRelBase.app {τ ρ : Ty} {t s : Term} (ht : IsRelBase (.arrow τ ρ) t)
    (hs : IsRelBase τ s) : IsRelBase ρ (.app t s) :=
  ⟨by simp [ht.1, hs.1], by simp [ht.2.1, hs.2.1], by simp [ht.2.2.1, hs.2.2.1],
    by simp [ht.2.2.2, hs.2.2.2]⟩

/-- Open relational Tait computability predicate for terms whose free variables carry type
variables `Ty.var k`. -/
def RelComp : Ty → Term → Prop
  | .var k, t => IsRelBase (.var k) t
  | .bool, t => IsRelBase .bool t ∧ (ValidBetaIotaConv t .tt ∨ ValidBetaIotaConv t .ff)
  | .nat, t => IsRelBase .nat t ∧ ∃ n : ℕ, ValidBetaIotaConv t (.numeral n)
  | .list ρ, t => IsRelBase (.list ρ) t ∧
      ∃ ts : List Term, (∀ a ∈ ts, RelComp ρ a) ∧ ValidBetaIotaConv t (.termList ρ ts)
  | .prod τ ρ, t => IsRelBase (.prod τ ρ) t ∧
      ∃ a b : Term, RelComp τ a ∧ RelComp ρ b ∧ ValidBetaIotaConv t (.pair a b)
  | .arrow τ ρ, t => IsRelBase (.arrow τ ρ) t ∧ ∀ a : Term, RelComp τ a → RelComp ρ (.app t a)

lemma RelComp.base {τ : Ty} {t : Term} (h : RelComp τ t) : IsRelBase τ t := by
  cases τ <;> first | exact h | exact h.1
lemma RelComp.nl {τ : Ty} {t : Term} (h : RelComp τ t) : t.noLooseBVar 0 = true :=
  h.base.1
lemma RelComp.ov {τ : Ty} {t : Term} (h : RelComp τ t) : t.onlyVarFVars = true :=
  h.base.2.1
lemma RelComp.bwt {τ : Ty} {t : Term} (h : RelComp τ t) : t.bvarWellTyped = true :=
  h.base.2.2.1
lemma RelComp.ty {τ : Ty} {t : Term} (h : RelComp τ t) : t.typeOf = some τ :=
  h.base.2.2.2

lemma relComp_bool_iff {t : Term} :
    RelComp .bool t ↔ IsRelBase .bool t ∧ (ValidBetaIotaConv t .tt ∨ ValidBetaIotaConv t .ff) :=
  Iff.rfl
lemma relComp_nat_iff {t : Term} :
    RelComp .nat t ↔ IsRelBase .nat t ∧ ∃ n : ℕ, ValidBetaIotaConv t (.numeral n) := Iff.rfl
lemma relComp_list_iff {ρ : Ty} {t : Term} : RelComp (.list ρ) t ↔ IsRelBase (.list ρ) t ∧
    ∃ ts : List Term, (∀ a ∈ ts, RelComp ρ a) ∧ ValidBetaIotaConv t (.termList ρ ts) := Iff.rfl

lemma RelComp.of_conv {τ : Ty} {s t : Term} (hs : IsRelBase τ s)
    (hconv : ValidBetaIotaConv s t) (ht : RelComp τ t) : RelComp τ s := by
  induction τ generalizing s t with
  | var _ => exact hs
  | bool => exact ⟨hs, ht.2.imp (hconv.trans ·) (hconv.trans ·)⟩
  | nat => obtain ⟨n, hn⟩ := ht.2; exact ⟨hs, n, hconv.trans hn⟩
  | list _ => obtain ⟨ts, hts, hl⟩ := ht.2; exact ⟨hs, ts, hts, hconv.trans hl⟩
  | prod _ _ => obtain ⟨a, b, ha, hb, hp⟩ := ht.2; exact ⟨hs, a, b, ha, hb, hconv.trans hp⟩
  | arrow _ _ _ ihρ => exact ⟨hs, fun a ha ↦ ihρ (hs.app ha.base) (.app_left hconv) (ht.2 a ha)⟩

lemma bvar_ty_eq {i k : ℕ} {σ τ : Ty} (hik : i = k)
    (h : (Term.bvar i σ).bvarHasType k τ = true) : τ = σ := by
  simp only [Term.bvarHasType_bvar, decide_eq_true_eq] at h
  exact h.elim (fun hne ↦ absurd hik hne) Eq.symm

private lemma bv_lam {ρ : Ty} {body : Term} {k j : ℕ} {τ : Ty}
    (h : (Term.lam ρ body).bvarHasType (k + j) τ = true) :
    body.bvarHasType ((k + 1) + j) τ = true := by
  simp only [Term.bvarHasType_lam] at h; rwa [Nat.add_right_comm k j 1] at h

private lemma noLooseBVar_instTerm {fenv : ℕ → Ty → Term} {benv : List (Ty × Term)} {k : ℕ}
    {t : Term} (hf : ∀ x σ, t.hasFVar x σ = true → (fenv x σ).noLooseBVar 0 = true)
    (hb : ∀ p ∈ benv, p.2.noLooseBVar 0 = true)
    (hbv : ∀ j p, benv[j]? = some p → t.bvarHasType (k + j) p.1 = true)
    (hnl : t.noLooseBVar (k + benv.length) = true) :
    (instTerm fenv benv k t).noLooseBVar k = true := by
  induction t generalizing k with
  | fvar x σ => simpa using Term.noLooseBVar_mono (Nat.zero_le k) _ (hf x σ (by simp))
  | bvar i _ =>
    simp only [instTerm_bvar]; split
    · next h => simp [h]
    · simp only [Term.noLooseBVar_bvar, decide_eq_true_eq] at hnl
      have hidx : i - k < benv.length := by omega
      have hget := List.getElem?_eq_getElem hidx
      obtain rfl := bvar_ty_eq (by omega) (hbv (i - k) benv[i - k] hget)
      simp only [hget, ↓reduceIte]
      exact Term.noLooseBVar_mono (Nat.zero_le k) _ (hb _ (List.getElem_mem hidx))
  | pair t₁ t₂ iht ihs | app t₁ t₂ iht ihs =>
    simp only [Term.noLooseBVar_pair, Term.noLooseBVar_app, instTerm_pair, instTerm_app,
      Bool.and_eq_true] at hnl ⊢
    have hbv' : ∀ j p, benv[j]? = some p →
        t₁.bvarHasType (k + j) p.1 = true ∧ t₂.bvarHasType (k + j) p.1 = true :=
      fun j p hp ↦ by simpa [Bool.and_eq_true] using hbv j p hp
    exact ⟨iht (fun x σ h ↦ hf x σ (by simp [h])) (fun j p hp ↦ (hbv' j p hp).1) hnl.1,
      ihs (fun x σ h ↦ hf x σ (by simp [h])) (fun j p hp ↦ (hbv' j p hp).2) hnl.2⟩
  | lam _ _ ih =>
    simp only [instTerm_lam, Term.noLooseBVar_lam] at hnl ⊢
    exact ih (fun x σ h ↦ hf x σ (by simp [h])) (fun j p hp ↦ bv_lam (hbv j p hp))
      (by rwa [Nat.add_right_comm k benv.length 1] at hnl)
  | _ => simp

private lemma onlyVarFVars_instTerm {fenv : ℕ → Ty → Term} {benv : List (Ty × Term)} {k : ℕ}
    {t : Term} (hf : ∀ x σ, t.hasFVar x σ = true → (fenv x σ).onlyVarFVars = true)
    (hb : ∀ p ∈ benv, p.2.onlyVarFVars = true) :
    (instTerm fenv benv k t).onlyVarFVars = true := by
  induction t generalizing k with
  | fvar x σ => simpa using hf x σ (by simp)
  | bvar i σ =>
    simp only [instTerm_bvar]; split
    · simp
    · rcases hget : benv[i - k]? with _ | ⟨τ, u⟩
      · simp
      · by_cases hρ : τ = σ <;> simp [hρ, hb ⟨τ, u⟩ (List.mem_of_getElem? hget)]
  | pair _ _ iht ihs | app _ _ iht ihs =>
    simp [iht fun x σ h ↦ hf x σ (by simp [h]), ihs fun x σ h ↦ hf x σ (by simp [h])]
  | lam _ _ ih => simpa using ih fun x σ h ↦ hf x σ (by simp [h])
  | _ => simp

private lemma bvarHasType_instTerm_lt {fenv : ℕ → Ty → Term} {benv : List (Ty × Term)}
    {k m : ℕ} {τ : Ty} {t : Term} (hm : m < k)
    (hf : ∀ x σ, t.hasFVar x σ = true → (fenv x σ).noLooseBVar 0 = true)
    (hb : ∀ p ∈ benv, p.2.noLooseBVar 0 = true) (ht : t.bvarHasType m τ = true) :
    (instTerm fenv benv k t).bvarHasType m τ = true := by
  induction t generalizing k m with
  | fvar x σ => simpa using bvarHasType_of_noLooseBVar (Nat.zero_le m) (hf x σ (by simp))
  | bvar i σ =>
    simp only [instTerm_bvar]; split
    · exact ht
    · cases hget : benv[i - k]? with
      | none => exact ht
      | some p =>
        by_cases hρ : p.1 = σ
        · simp only [hρ, ↓reduceIte]
          exact bvarHasType_of_noLooseBVar (Nat.zero_le m) (hb p (List.mem_of_getElem? hget))
        · simp only [hρ, ↓reduceIte, Term.bvarHasType_bvar, decide_eq_true_eq]; left; omega
  | pair _ _ iht ihs | app _ _ iht ihs =>
    simp only [instTerm_pair, instTerm_app, Term.bvarHasType_pair, Term.bvarHasType_app,
      Bool.and_eq_true] at ht ⊢
    exact ⟨iht hm (fun x σ h ↦ hf x σ (by simp [h])) ht.1,
      ihs hm (fun x σ h ↦ hf x σ (by simp [h])) ht.2⟩
  | lam _ _ ih =>
    simp only [instTerm_lam, Term.bvarHasType_lam] at ht ⊢
    exact ih (Nat.add_lt_add_right hm 1) (fun x σ h ↦ hf x σ (by simp [h])) ht
  | _ => simp

private lemma bvarWellTyped_instTerm {fenv : ℕ → Ty → Term} {benv : List (Ty × Term)} {k : ℕ}
    {t : Term} (hf1 : ∀ x σ, t.hasFVar x σ = true → (fenv x σ).noLooseBVar 0 = true)
    (hf2 : ∀ x σ, t.hasFVar x σ = true → (fenv x σ).bvarWellTyped = true)
    (hb1 : ∀ p ∈ benv, p.2.noLooseBVar 0 = true) (hb2 : ∀ p ∈ benv, p.2.bvarWellTyped = true)
    (ht : t.bvarWellTyped = true) : (instTerm fenv benv k t).bvarWellTyped = true := by
  induction t generalizing k with
  | fvar x σ => simpa using hf2 x σ (by simp)
  | bvar i σ =>
    simp only [instTerm_bvar]; split
    · simp
    · rcases hget : benv[i - k]? with _ | ⟨τ, u⟩
      · simp
      · by_cases hρ : τ = σ <;> simp [hρ, hb2 ⟨τ, u⟩ (List.mem_of_getElem? hget)]
  | pair _ _ iht ihs | app _ _ iht ihs =>
    simp only [Term.bvarWellTyped_pair, Term.bvarWellTyped_app, instTerm_pair, instTerm_app,
      Bool.and_eq_true] at ht ⊢
    exact ⟨iht (fun x σ h ↦ hf1 x σ (by simp [h])) (fun x σ h ↦ hf2 x σ (by simp [h])) ht.1,
      ihs (fun x σ h ↦ hf1 x σ (by simp [h])) (fun x σ h ↦ hf2 x σ (by simp [h])) ht.2⟩
  | lam _ _ ih =>
    simp only [Term.bvarWellTyped_lam, instTerm_lam, Bool.and_eq_true] at ht ⊢
    exact ⟨bvarHasType_instTerm_lt (k := k + 1) (m := 0) (Nat.zero_lt_succ k)
        (fun x σ h ↦ hf1 x σ (by simp [h])) hb1 ht.1,
      ih (fun x σ h ↦ hf1 x σ (by simp [h])) (fun x σ h ↦ hf2 x σ (by simp [h])) ht.2⟩
  | _ => simp

private lemma openTerm_instTerm_nl {fenv : ℕ → Ty → Term} {benv : List (Ty × Term)} {k : ℕ}
    {τ : Ty} {a body : Term}
    (hf : ∀ x σ, body.hasFVar x σ = true → (fenv x σ).noLooseBVar 0 = true)
    (hb : ∀ p ∈ benv, p.2.noLooseBVar 0 = true) (hbv : body.bvarHasType k τ = true) :
    (instTerm fenv benv (k + 1) body).openTerm k a = instTerm fenv ((τ, a) :: benv) k body := by
  induction body generalizing k with
  | fvar x σ =>
    simpa using Term.openTerm_of_noLooseBVar
      (Term.noLooseBVar_mono (Nat.zero_le k) _ (hf x σ (by simp)))
  | bvar i σ =>
    simp only [instTerm_bvar]; rcases Nat.lt_trichotomy i k with hik | rfl | hki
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
        · simp [hρ, Term.openTerm_of_noLooseBVar
            (Term.noLooseBVar_mono (Nat.zero_le k) _ (hb p (List.mem_of_getElem? hget)))]
        · simp [hρ, Nat.ne_of_gt hki]
  | pair _ _ iht ihs | app _ _ iht ihs =>
    simp only [Term.bvarHasType_pair, Term.bvarHasType_app, Bool.and_eq_true] at hbv
    simp [iht (fun x σ h ↦ hf x σ (by simp [h])) hbv.1,
      ihs (fun x σ h ↦ hf x σ (by simp [h])) hbv.2]
  | lam _ _ ih =>
    simp only [Term.bvarHasType_lam] at hbv; simp [ih (fun x σ h ↦ hf x σ (by simp [h])) hbv]
  | _ => simp

private lemma irb_succ : IsRelBase (.arrow .nat .nat) .succ := ⟨by simp, by simp, by simp, by simp⟩
private lemma irb_cons (ρ) : IsRelBase (.arrow ρ (.arrow (.list ρ) (.list ρ))) (.cons ρ) :=
  ⟨by simp, by simp, by simp, by simp⟩
private lemma irb_split (ρ σ τ) :
    IsRelBase (.arrow (.prod ρ σ) (.arrow (.arrow ρ (.arrow σ τ)) τ)) (.split ρ σ τ) :=
  ⟨by simp, by simp, by simp, by simp⟩
private lemma irb_cases (τ) : IsRelBase (.arrow .bool (.arrow τ (.arrow τ τ))) (.cases τ) :=
  ⟨by simp, by simp, by simp, by simp⟩
private lemma irb_recNat (τ) :
    IsRelBase (.arrow .nat (.arrow τ (.arrow (.arrow .nat (.arrow τ τ)) τ))) (.recNat τ) :=
  ⟨by simp, by simp, by simp, by simp⟩
private lemma irb_recList (ρ τ) :
    IsRelBase (.arrow (.list ρ) (.arrow τ (.arrow (.arrow ρ (.arrow (.list ρ) (.arrow τ τ))) τ)))
      (.recList ρ τ) :=
  ⟨by simp, by simp, by simp, by simp⟩

lemma relComp_numeral (n : ℕ) : RelComp .nat (.numeral n) :=
  ⟨⟨Term.isClosed_imp_noLooseBVar (Term.isClosed_numeral n), by simp, by simp,
    Term.typeOf_numeral n⟩, n, .refl _⟩

lemma relComp_termList {ρ : Ty} {ts : List Term} (hts : ∀ a ∈ ts, RelComp ρ a) :
    RelComp (.list ρ) (.termList ρ ts) := by
  refine ⟨⟨?_, Term.onlyVarFVars_termList fun a ha ↦ (hts a ha).ov,
    Term.bvarWellTyped_termList fun a ha ↦ (hts a ha).bwt,
    Term.typeOf_termList fun a ha ↦ (hts a ha).ty⟩, ts, hts, .refl _⟩
  induction ts with
  | nil => simp
  | cons a _ ih =>
    simp [(hts a List.mem_cons_self).nl, ih fun b hb ↦ hts b (List.mem_cons_of_mem _ hb)]

private lemma relComp_recNat_numeral {τ : Ty} {b s : Term}
    (hb : RelComp τ b) (hs : RelComp (.arrow .nat (.arrow τ τ)) s) :
    ∀ k : ℕ, RelComp τ (.app (.app (.app (.recNat τ) (.numeral k)) b) s)
  | 0 => by
    rw [Term.numeral_zero]
    exact RelComp.of_conv
      (((irb_recNat τ).app ⟨by simp, by simp, by simp, by simp⟩).app hb.base |>.app hs.base)
      (.step (.recNatZero hb.ty hs.ty)) hb
  | k + 1 => by
    have ih := relComp_recNat_numeral hb hs k
    have hs1 := hs.2 (.numeral k) (relComp_numeral k)
    rw [Term.numeral_succ]
    exact RelComp.of_conv
      (((irb_recNat τ).app (irb_succ.app (relComp_numeral k).base)).app hb.base |>.app hs.base)
      (.step (.recNatSucc (Term.typeOf_numeral k) hb.ty hs.ty)) (hs1.2 _ ih)

private lemma relComp_recList_termList {ρ τ : Ty} {b s : Term}
    (hb : RelComp τ b) (hs : RelComp (.arrow ρ (.arrow (.list ρ) (.arrow τ τ))) s) :
    ∀ ts : List Term, (∀ a ∈ ts, RelComp ρ a) →
      RelComp τ (.app (.app (.app (.recList ρ τ) (.termList ρ ts)) b) s)
  | [], _ => by
    rw [Term.termList_nil]
    exact RelComp.of_conv
      (((irb_recList ρ τ).app ⟨by simp, by simp, by simp, by simp⟩).app hb.base |>.app hs.base)
      (.step (.recListNil hb.ty hs.ty)) hb
  | x :: xs, hts => by
    have hx := hts x List.mem_cons_self
    have hxs : ∀ a ∈ xs, RelComp ρ a := fun a ha ↦ hts a (List.mem_cons_of_mem _ ha)
    have hl := relComp_termList hxs
    have hs2 := (hs.2 x hx).2 (.termList ρ xs) hl
    rw [Term.termList_cons]
    exact RelComp.of_conv
      (((irb_recList ρ τ).app (((irb_cons ρ).app hx.base).app hl.base)).app hb.base |>.app
        hs.base)
      (.step (.recListCons hx.ty hl.ty hb.ty hs.ty))
      (hs2.2 _ (relComp_recList_termList hb hs xs hxs))

private lemma relComp_instTerm {fenv : ℕ → Ty → Term} {benv : List (Ty × Term)} {t : Term} {τ : Ty}
    (hf : ∀ x σ, t.hasFVar x σ = true → RelComp σ (fenv x σ)) (hb : ∀ p ∈ benv, RelComp p.1 p.2)
    (hbv : ∀ j p, benv[j]? = some p → t.bvarHasType j p.1 = true)
    (hnl : t.noLooseBVar benv.length = true) (hwt : t.bvarWellTyped = true)
    (ht : t.typeOf = some τ) : RelComp τ (instTerm fenv benv 0 t) := by
  induction t generalizing benv τ with
  | fvar x σ =>
    simp only [Term.typeOf_fvar, Option.some.injEq] at ht; subst ht; simpa using hf x σ (by simp)
  | bvar i _ =>
    simp only [Term.typeOf_bvar, Option.some.injEq] at ht; subst ht
    simp only [Term.noLooseBVar_bvar, decide_eq_true_eq] at hnl
    have hget := List.getElem?_eq_getElem hnl
    obtain rfl := bvar_ty_eq rfl (hbv i benv[i] hget)
    simpa [instTerm_bvar, hget] using hb benv[i] (List.getElem_mem hnl)
  | pair t₁ t₂ ih₁ ih₂ =>
    simp only [instTerm_pair]; simp only [Term.typeOf_pair] at ht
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
    exact ⟨⟨by simp [ht1.nl, ht2.nl], by simp [ht1.ov, ht2.ov], by simp [ht1.bwt, ht2.bwt],
      by simp [ht1.ty, ht2.ty]⟩, _, _, ht1, ht2, .refl _⟩
  | tt =>
    simp only [instTerm_tt]; simp only [Term.typeOf_tt, Option.some.injEq] at ht; subst ht
    exact ⟨⟨by simp, by simp, by simp, by simp⟩, .inl (.refl _)⟩
  | ff =>
    simp only [instTerm_ff]; simp only [Term.typeOf_ff, Option.some.injEq] at ht; subst ht
    exact ⟨⟨by simp, by simp, by simp, by simp⟩, .inr (.refl _)⟩
  | zero =>
    simp only [instTerm_zero]; simp only [Term.typeOf_zero, Option.some.injEq] at ht; subst ht
    exact ⟨⟨by simp, by simp, by simp, by simp⟩, 0, by simp [ValidBetaIotaConv.refl]⟩
  | succ =>
    simp only [instTerm_succ]; simp only [Term.typeOf_succ, Option.some.injEq] at ht; subst ht
    refine ⟨irb_succ, fun a ha ↦ ?_⟩
    obtain ⟨n, hn⟩ := ha.2
    exact ⟨irb_succ.app ha.base, n + 1,
      by simpa [Term.numeral_succ] using ValidBetaIotaConv.app_right (t := .succ) hn⟩
  | nil ρ =>
    simp only [instTerm_nil]; simp only [Term.typeOf_nil, Option.some.injEq] at ht; subst ht
    exact ⟨⟨by simp, by simp, by simp, by simp⟩, [], by simp, by simp [ValidBetaIotaConv.refl]⟩
  | cons ρ =>
    simp only [instTerm_cons]; simp only [Term.typeOf_cons, Option.some.injEq] at ht; subst ht
    refine ⟨irb_cons ρ, fun x hx ↦ ⟨(irb_cons ρ).app hx.base, fun l hl ↦ ?_⟩⟩
    obtain ⟨ts, hts, htl⟩ := hl.2
    exact ⟨((irb_cons ρ).app hx.base).app hl.base, x :: ts,
      fun a ha ↦ (List.mem_cons.mp ha).elim (fun h ↦ h ▸ hx) (hts a),
      by simpa [Term.termList_cons] using ValidBetaIotaConv.app_right (t := .app (.cons ρ) x) htl⟩
  | split ρ σ τ' =>
    simp only [instTerm_split]; simp only [Term.typeOf_split, Option.some.injEq] at ht; subst ht
    refine ⟨irb_split ρ σ τ', fun p hp ↦ ⟨(irb_split ρ σ τ').app hp.base, fun f hf' ↦ ?_⟩⟩
    obtain ⟨a, b, ha, hb', hpair⟩ := hp.2
    exact RelComp.of_conv (((irb_split ρ σ τ').app hp.base).app hf'.base)
      (.trans (.app_left (.app_right hpair)) (.step (.splitPair ha.ty hb'.ty hf'.ty)))
      ((hf'.2 a ha).2 b hb')
  | cases τ' =>
    simp only [instTerm_cases]; simp only [Term.typeOf_cases, Option.some.injEq] at ht; subst ht
    refine ⟨irb_cases τ', fun c hc ↦ ⟨(irb_cases τ').app hc.base, fun u hu ↦
      ⟨((irb_cases τ').app hc.base).app hu.base, fun v hv ↦ ?_⟩⟩⟩
    have hb0 := (((irb_cases τ').app hc.base).app hu.base).app hv.base
    rcases hc.2 with htt | hff
    · exact RelComp.of_conv hb0
        (.trans (.app_left (.app_left (.app_right htt))) (.step (.casesTrue hu.ty hv.ty))) hu
    · exact RelComp.of_conv hb0
        (.trans (.app_left (.app_left (.app_right hff))) (.step (.casesFalse hu.ty hv.ty))) hv
  | recNat τ' =>
    simp only [instTerm_recNat]; simp only [Term.typeOf_recNat, Option.some.injEq] at ht; subst ht
    refine ⟨irb_recNat τ', fun n hn ↦ ⟨(irb_recNat τ').app hn.base, fun b hb' ↦
      ⟨((irb_recNat τ').app hn.base).app hb'.base, fun s hs' ↦ ?_⟩⟩⟩
    obtain ⟨k, hk⟩ := hn.2
    exact RelComp.of_conv ((((irb_recNat τ').app hn.base).app hb'.base).app hs'.base)
      (.app_left (.app_left (.app_right hk))) (relComp_recNat_numeral hb' hs' k)
  | recList ρ τ' =>
    simp only [instTerm_recList]; simp only [Term.typeOf_recList, Option.some.injEq] at ht
    subst ht
    refine ⟨irb_recList ρ τ', fun l hl ↦ ⟨(irb_recList ρ τ').app hl.base, fun b hb' ↦
      ⟨((irb_recList ρ τ').app hl.base).app hb'.base, fun s hs' ↦ ?_⟩⟩⟩
    obtain ⟨ts, hts, htl⟩ := hl.2
    exact RelComp.of_conv ((((irb_recList ρ τ').app hl.base).app hb'.base).app hs'.base)
      (.app_left (.app_left (.app_right htl))) (relComp_recList_termList hb' hs' ts hts)
  | app t₁ t₂ ih₁ ih₂ =>
    simp only [instTerm_app]; simp only [Term.typeOf_app] at ht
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
      exact (ih₁ (fun x α h ↦ hf x α (by simp [h])) hb (fun j p hp ↦ (hbv' j p hp).1)
        hnl.1 hwt.1 ht₁).2 _
        (ih₂ (fun x α h ↦ hf x α (by simp [h])) hb (fun j p hp ↦ (hbv' j p hp).2)
          hnl.2 hwt.2 ht₂)
    · cases ht
  | lam σ body ih =>
    simp only [instTerm_lam]; simp only [Term.typeOf_lam] at ht
    rcases hbody : body.typeOf with _ | ρ <;> simp only [hbody] at ht <;> cases ht
    simp only [Term.noLooseBVar_lam, Term.bvarWellTyped_lam, Bool.and_eq_true] at hnl hwt
    let body' := instTerm fenv benv 1 body
    have hbv1 : ∀ j p, benv[j]? = some p → body.bvarHasType (1 + j) p.1 = true := fun j p hp ↦ by
      have h1 := hbv j p hp; simp only [Term.bvarHasType_lam] at h1; rwa [Nat.add_comm 1 j]
    have hfnl : ∀ x α, body.hasFVar x α = true → (fenv x α).noLooseBVar 0 = true :=
      fun x α h ↦ (hf x α (by simp [h])).nl
    have hbody'_nl : body'.noLooseBVar 1 = true := noLooseBVar_instTerm hfnl
      (fun p hp ↦ (hb p hp).nl) hbv1 (by rwa [Nat.add_comm 1 benv.length])
    have hbv0 : body'.bvarHasType 0 σ = true := bvarHasType_instTerm_lt (k := 1) (m := 0)
      Nat.zero_lt_one hfnl (fun p hp ↦ (hb p hp).nl) hwt.1
    have hlam_base : IsRelBase (.arrow σ ρ) (.lam σ body') :=
      ⟨by simpa using hbody'_nl,
        by rw [Term.onlyVarFVars_lam]
           exact onlyVarFVars_instTerm (fun x α h ↦ (hf x α (by simp [h])).ov)
             (fun p hp ↦ (hb p hp).ov),
        by simp only [Term.bvarWellTyped_lam, Bool.and_eq_true]
           exact ⟨hbv0, bvarWellTyped_instTerm hfnl (fun x α h ↦ (hf x α (by simp [h])).bwt)
             (fun p hp ↦ (hb p hp).nl) (fun p hp ↦ (hb p hp).bwt) hwt.2⟩,
        by rw [Term.typeOf_lam, typeOf_instTerm (fun x α h ↦ (hf x α (by simp [h])).ty)
             (fun p hp ↦ (hb p hp).ty) hbv1, hbody]⟩
    refine ⟨hlam_base, fun a ha ↦ ?_⟩
    have hih : RelComp ρ (body'.openTerm 0 a) := by
      rw [openTerm_instTerm_nl hfnl (fun p hp ↦ (hb p hp).nl) hwt.1]
      refine ih (benv := (σ, a) :: benv) (fun x α h ↦ hf x α (by simp [h]))
        (fun p hp ↦ (List.mem_cons.mp hp).elim (fun h ↦ h ▸ ha) (hb p))
        (fun j p hp ↦ by
          cases j with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hp; subst hp; exact hwt.1
          | succ j => simp only [List.getElem?_cons_succ] at hp; simpa using hbv j p hp)
        (by simpa using hnl) hwt.2 hbody
    exact RelComp.of_conv (hlam_base.app ha.base)
      (.step (.beta ha.ty ha.nl hbv0 hbody'_nl)) hih

private lemma instTerm_nil_eq_substEnv (fenv : ℕ → Ty → Term) (t : Term) :
    instTerm fenv [] 0 t = t.substEnv fenv := by
  have h : ∀ k (benv : List (Ty × Term)), benv = [] → instTerm fenv benv k t = t.substEnv fenv := by
    intro k benv hb; subst hb
    induction t generalizing k with
    | bvar i _ => by_cases hik : i < k <;> simp [hik]
    | _ => simp_all
  exact h 0 [] rfl

lemma relComp_substEnv {env : ℕ → Ty → Term} {t : Term} {τ : Ty}
    (henv : ∀ x σ, t.hasFVar x σ = true → RelComp σ (env x σ))
    (hnl : t.noLooseBVar 0 = true) (hwt : t.bvarWellTyped = true) (ht : t.typeOf = some τ) :
    RelComp τ (t.substEnv env) := by
  rw [← instTerm_nil_eq_substEnv]
  exact relComp_instTerm henv (fun _ h ↦ by cases h) (fun _ _ h ↦ by cases h) hnl hwt ht

/-! ### Type Substitution and Binder/Variable Sanitization -/

/-- Optionally instantiates base type variables `Ty.var k` to `Ty.bool` when `b = true`. -/
def mapTy (b : Bool) : Ty → Ty
  | .var k => if b then .bool else .var k
  | .bool => .bool | .nat => .nat
  | .list ρ => .list (mapTy b ρ)
  | .arrow τ ρ => .arrow (mapTy b τ) (mapTy b ρ)
  | .prod τ ρ => .prod (mapTy b τ) (mapTy b ρ)

@[simp] lemma mapTy_false (τ : Ty) : mapTy false τ = τ := by
  induction τ <;> simp_all [mapTy]
@[simp] lemma mapTy_bool (b : Bool) : mapTy b .bool = .bool := by rfl
@[simp] lemma mapTy_nat (b : Bool) : mapTy b .nat = .nat := by rfl
lemma mapTy_eq_self {b : Bool} {τ : Ty} (hb : b = false ∨ τ.noTyVar = true) :
    mapTy b τ = τ := by
  rcases hb with rfl | h; · simp
  induction τ <;> simp_all [mapTy]

private def tyCode : Ty → ℕ
  | .var k => 6 * k | .bool => 1 | .nat => 2
  | .list ρ => 6 * tyCode ρ + 3
  | .arrow τ ρ => 6 * Nat.pair (tyCode τ) (tyCode ρ) + 4
  | .prod τ ρ => 6 * Nat.pair (tyCode τ) (tyCode ρ) + 5

private lemma tyCode_inj {τ σ : Ty} (h : tyCode τ = tyCode σ) : τ = σ := by
  induction τ generalizing σ with
  | var k =>
    cases σ <;> simp only [tyCode] at h <;> first | omega | exact congrArg Ty.var (by omega)
  | bool => cases σ <;> simp only [tyCode] at h <;> first | rfl | omega
  | nat => cases σ <;> simp only [tyCode] at h <;> first | rfl | omega
  | list ρ ih =>
    cases σ with
    | list ρ' => simp only [tyCode] at h; exact congrArg Ty.list (ih (by omega))
    | _ => simp only [tyCode] at h; omega
  | arrow τ ρ ih₁ ih₂ =>
    cases σ with
    | arrow τ' ρ' =>
      simp only [tyCode] at h
      have hp := Nat.pair_eq_pair.mp
        (by omega : Nat.pair (tyCode τ) (tyCode ρ) = Nat.pair (tyCode τ') (tyCode ρ'))
      exact congrArg₂ Ty.arrow (ih₁ hp.1) (ih₂ hp.2)
    | _ => simp only [tyCode] at h; omega
  | prod τ ρ ih₁ ih₂ =>
    cases σ with
    | prod τ' ρ' =>
      simp only [tyCode] at h
      have hp := Nat.pair_eq_pair.mp
        (by omega : Nat.pair (tyCode τ) (tyCode ρ) = Nat.pair (tyCode τ') (tyCode ρ'))
      exact congrArg₂ Ty.prod (ih₁ hp.1) (ih₂ hp.2)
    | _ => simp only [tyCode] at h; omega

/-- Collision-free free-variable index remapping during type-variable sanitization. -/
def mapVar (b : Bool) (x : ℕ) (τ : Ty) : ℕ :=
  if b then Nat.pair x (tyCode τ) else x + 1

private lemma mapVar_pair_inj {b : Bool} {x y : ℕ} {τ σ : Ty}
    (h1 : mapVar b x τ = mapVar b y σ) (h2 : mapTy b τ = mapTy b σ) : x = y ∧ τ = σ := by
  cases b
  · simp only [mapVar, Bool.false_eq_true, ↓reduceIte, mapTy_false] at h1 h2; exact ⟨by omega, h2⟩
  · simp only [mapVar, ↓reduceIte] at h1
    obtain ⟨hx, hc⟩ := Nat.pair_eq_pair.mp h1; exact ⟨hx, tyCode_inj hc⟩

/-- Canonical inhabitant of type `mapTy b τ` parameterized by closed base term `nDef : ℕ`. -/
def canonTerm (b : Bool) (nDef : Term) : Ty → Term
  | .var k => if b then .ff else .fvar 0 (.var k)
  | .bool => .ff | .nat => nDef | .list ρ => .nil (mapTy b ρ)
  | .prod τ ρ => .pair (canonTerm b nDef τ) (canonTerm b nDef ρ)
  | .arrow τ ρ => .lam (mapTy b τ) (canonTerm b nDef ρ)

private lemma canonTerm_nl {b : Bool} {nDef : Term} (hn_cl : nDef.isClosed = true) (τ : Ty) :
    (canonTerm b nDef τ).noLooseBVar 0 = true := by
  induction τ <;> cases b <;>
    simp_all [canonTerm, Term.isClosed_imp_noLooseBVar, Term.noLooseBVar_mono (Nat.zero_le 1)]

private lemma canonTerm_ov {nDef : Term} (hn_cl : nDef.isClosed = true) (τ : Ty) :
    (canonTerm false nDef τ).onlyVarFVars = true := by
  induction τ <;> simp_all [canonTerm, Term.isClosed_imp_onlyVarFVars]

lemma canonTerm_isClosed {nDef : Term} (hn_cl : nDef.isClosed = true) (τ : Ty) :
    (canonTerm true nDef τ).isClosed = true := by
  rw [Term.isClosed_def] at hn_cl ⊢; induction τ with
  | arrow _ _ _ ih =>
    simp only [canonTerm, Term.isClosedAt_lam]; exact Term.isClosedAt_mono (Nat.zero_le 1) _ ih
  | _ => simp_all [canonTerm]

private lemma canonTerm_bwt {b : Bool} {nDef : Term} (hn_cl : nDef.isClosed = true)
    (hn_wt : nDef.bvarWellTyped = true) (τ : Ty) :
    (canonTerm b nDef τ).bvarWellTyped = true := by
  induction τ with
  | var _ => cases b <;> simp [canonTerm]
  | arrow _ ρ _ ih =>
    simp only [canonTerm, Term.bvarWellTyped_lam, Bool.and_eq_true]
    exact ⟨bvarHasType_of_noLooseBVar (Nat.le_refl 0) (canonTerm_nl hn_cl ρ), ih⟩
  | _ => simp_all [canonTerm]

private lemma canonTerm_typeOf {b : Bool} {nDef : Term} (hn_ty : nDef.typeOf = some .nat) (τ : Ty) :
    (canonTerm b nDef τ).typeOf = some (mapTy b τ) := by
  induction τ <;> cases b <;> simp_all [canonTerm, mapTy]

lemma canonTerm_hasFVar_false {b : Bool} {nDef : Term} (hn_cl : nDef.isClosed = true)
    (x : ℕ) (σ α : Ty) (τ : Ty) : (canonTerm b nDef τ).hasFVar (mapVar b x σ) α = false := by
  induction τ <;> cases b <;> simp_all [canonTerm, mapVar, Term.isClosed_imp_hasFVar_false]

lemma relComp_canonTerm {b : Bool} {nDef : Term} (hn_cl : nDef.isClosed = true)
    (hn_wt : nDef.bvarWellTyped = true) (hn_ty : nDef.typeOf = some .nat)
    (hn_rc : RelComp .nat nDef) : ∀ τ : Ty, RelComp (mapTy b τ) (canonTerm b nDef τ)
  | .var k => by
    cases b
    · simp only [canonTerm, mapTy]
      exact ⟨by simp [Term.noLooseBVar_fvar], by simp, by simp, by simp⟩
    · simp only [canonTerm, mapTy]
      exact ⟨⟨by simp, by simp, by simp, by simp⟩, .inr (.refl _)⟩
  | .bool =>
    ⟨⟨by simp [canonTerm, Term.noLooseBVar_ff], by simp [canonTerm],
      by simp [canonTerm], by simp [canonTerm]⟩, .inr (.refl _)⟩
  | .nat => hn_rc
  | .list ρ =>
    ⟨⟨by simp [canonTerm], by simp [canonTerm], by simp [canonTerm], by simp [canonTerm]⟩,
      ⟨[], by simp, by simp [canonTerm, Term.termList_nil, ValidBetaIotaConv.refl]⟩⟩
  | .prod τ ρ =>
    have h1 := relComp_canonTerm hn_cl hn_wt hn_ty hn_rc τ
    have h2 := relComp_canonTerm hn_cl hn_wt hn_ty hn_rc ρ
    ⟨⟨by simp [canonTerm, h1.nl, h2.nl], by simp [canonTerm, h1.ov, h2.ov],
      by simp [canonTerm, h1.bwt, h2.bwt], by simp [canonTerm, h1.ty, h2.ty]⟩,
      _, _, h1, h2, .refl _⟩
  | .arrow τ ρ =>
    have hρ := relComp_canonTerm hn_cl hn_wt hn_ty hn_rc ρ
    have hov : (Term.lam (mapTy b τ) (canonTerm b nDef ρ)).onlyVarFVars = true := by
      cases b
      · exact canonTerm_ov hn_cl (.arrow τ ρ)
      · exact Term.isClosed_imp_onlyVarFVars (canonTerm_isClosed hn_cl (.arrow τ ρ))
    have hbase : IsRelBase (.arrow (mapTy b τ) (mapTy b ρ))
        (.lam (mapTy b τ) (canonTerm b nDef ρ)) :=
      ⟨by simpa using Term.noLooseBVar_mono (Nat.zero_le 1) _ hρ.nl, hov,
        by simp only [Term.bvarWellTyped_lam, Bool.and_eq_true]
           exact ⟨bvarHasType_of_noLooseBVar (Nat.le_refl 0) hρ.nl, hρ.bwt⟩,
        by simp [hρ.ty]⟩
    ⟨hbase, fun a ha ↦ RelComp.of_conv (hbase.app ha.base)
      (.step (.beta ha.ty ha.nl (bvarHasType_of_noLooseBVar (Nat.le_refl 0) hρ.nl)
        (Term.noLooseBVar_mono (Nat.zero_le 1) _ hρ.nl)))
      (by rwa [Term.openTerm_of_noLooseBVar hρ.nl])⟩

/-- Sanitizes ill-typed bound variables under `env` and optionally collapses `Ty.var k` to
`Ty.bool` in term `t`. -/
def sanTerm (b : Bool) (nDef : Term) : List Ty → Term → Term
  | _, .fvar x τ => .fvar (mapVar b x τ) (mapTy b τ)
  | env, .bvar i τ =>
    match env[i]? with
    | some σ => if σ = τ then .bvar i (mapTy b τ) else canonTerm b nDef τ
    | none => .bvar i (mapTy b τ)
  | env, .pair t s => .pair (sanTerm b nDef env t) (sanTerm b nDef env s)
  | _, .tt => .tt | _, .ff => .ff | _, .zero => .zero | _, .succ => .succ
  | _, .nil ρ => .nil (mapTy b ρ) | _, .cons ρ => .cons (mapTy b ρ)
  | _, .split ρ σ τ => .split (mapTy b ρ) (mapTy b σ) (mapTy b τ)
  | _, .cases τ => .cases (mapTy b τ) | _, .recNat τ => .recNat (mapTy b τ)
  | _, .recList ρ τ => .recList (mapTy b ρ) (mapTy b τ)
  | env, .app t s => .app (sanTerm b nDef env t) (sanTerm b nDef env s)
  | env, .lam τ body => .lam (mapTy b τ) (sanTerm b nDef (τ :: env) body)

/-- Sanitizes ill-typed bound variables under `env` and optionally collapses `Ty.var k` to
`Ty.bool` in formula `A`. -/
def sanFormula (b : Bool) (nDef : Term) : List Ty → Formula → Formula
  | _, .bot => .bot
  | env, .atom t => .atom (sanTerm b nDef env t)
  | env, .imp A B => .imp (sanFormula b nDef env A) (sanFormula b nDef env B)
  | env, .and A B => .and (sanFormula b nDef env A) (sanFormula b nDef env B)
  | env, .all τ A => .all (mapTy b τ) (sanFormula b nDef (τ :: env) A)
  | env, .or A B => .or (sanFormula b nDef env A) (sanFormula b nDef env B)
  | env, .ex τ A => .ex (mapTy b τ) (sanFormula b nDef (τ :: env) A)

@[simp] lemma mapTy_var (b k) : mapTy b (.var k) = if b then .bool else .var k := by simp [mapTy]
@[simp] lemma mapTy_list (b ρ) : mapTy b (.list ρ) = .list (mapTy b ρ) := by simp [mapTy]
@[simp] lemma mapTy_arrow (b τ ρ) :
    mapTy b (.arrow τ ρ) = .arrow (mapTy b τ) (mapTy b ρ) := by simp [mapTy]
@[simp] lemma mapTy_prod (b τ ρ) :
    mapTy b (.prod τ ρ) = .prod (mapTy b τ) (mapTy b ρ) := by simp [mapTy]
@[simp] lemma sanTerm_fvar (b n e x τ) :
    sanTerm b n e (.fvar x τ) = .fvar (mapVar b x τ) (mapTy b τ) := by simp [sanTerm]
@[simp] lemma sanTerm_bvar (b n e i τ) : sanTerm b n e (.bvar i τ) = match e[i]? with
  | some σ => if σ = τ then .bvar i (mapTy b τ) else canonTerm b n τ
  | none => .bvar i (mapTy b τ) := by simp [sanTerm]; cases e[i]? <;> rfl
@[simp] lemma sanTerm_pair (b n e t s) :
    sanTerm b n e (.pair t s) = .pair (sanTerm b n e t) (sanTerm b n e s) := by simp [sanTerm]
@[simp] lemma sanTerm_tt (b n e) : sanTerm b n e .tt = .tt := by simp [sanTerm]
@[simp] lemma sanTerm_ff (b n e) : sanTerm b n e .ff = .ff := by simp [sanTerm]
@[simp] lemma sanTerm_zero (b n e) : sanTerm b n e .zero = .zero := by simp [sanTerm]
@[simp] lemma sanTerm_succ (b n e) : sanTerm b n e .succ = .succ := by simp [sanTerm]
@[simp] lemma sanTerm_nil (b n e ρ) : sanTerm b n e (.nil ρ) = .nil (mapTy b ρ) := by
  simp [sanTerm]
@[simp] lemma sanTerm_cons (b n e ρ) : sanTerm b n e (.cons ρ) = .cons (mapTy b ρ) := by
  simp [sanTerm]
@[simp] lemma sanTerm_split (b n e ρ σ τ) :
    sanTerm b n e (.split ρ σ τ) = .split (mapTy b ρ) (mapTy b σ) (mapTy b τ) := by
  simp [sanTerm]
@[simp] lemma sanTerm_cases (b n e τ) : sanTerm b n e (.cases τ) = .cases (mapTy b τ) := by
  simp [sanTerm]
@[simp] lemma sanTerm_recNat (b n e τ) : sanTerm b n e (.recNat τ) = .recNat (mapTy b τ) := by
  simp [sanTerm]
@[simp] lemma sanTerm_recList (b n e ρ τ) :
    sanTerm b n e (.recList ρ τ) = .recList (mapTy b ρ) (mapTy b τ) := by simp [sanTerm]
@[simp] lemma sanTerm_app (b n e t s) :
    sanTerm b n e (.app t s) = .app (sanTerm b n e t) (sanTerm b n e s) := by simp [sanTerm]
@[simp] lemma sanTerm_lam (b n e τ t) :
    sanTerm b n e (.lam τ t) = .lam (mapTy b τ) (sanTerm b n (τ :: e) t) := by simp [sanTerm]
@[simp] lemma sanFormula_bot (b n e) : sanFormula b n e .bot = .bot := by simp [sanFormula]
@[simp] lemma sanFormula_atom (b n e t) :
    sanFormula b n e (.atom t) = .atom (sanTerm b n e t) := by simp [sanFormula]
@[simp] lemma sanFormula_imp (b n e A B) :
    sanFormula b n e (.imp A B) = .imp (sanFormula b n e A) (sanFormula b n e B) := by
  simp [sanFormula]
@[simp] lemma sanFormula_and (b n e A B) :
    sanFormula b n e (.and A B) = .and (sanFormula b n e A) (sanFormula b n e B) := by
  simp [sanFormula]
@[simp] lemma sanFormula_all (b n e τ A) :
    sanFormula b n e (.all τ A) = .all (mapTy b τ) (sanFormula b n (τ :: e) A) := by
  simp [sanFormula]
@[simp] lemma sanFormula_or (b n e A B) :
    sanFormula b n e (.or A B) = .or (sanFormula b n e A) (sanFormula b n e B) := by
  simp [sanFormula]
@[simp] lemma sanFormula_ex (b n e τ A) :
    sanFormula b n e (.ex τ A) = .ex (mapTy b τ) (sanFormula b n (τ :: e) A) := by
  simp [sanFormula]

lemma sanTerm_nl {b : Bool} {nDef : Term} (hn_cl : nDef.isClosed = true)
    {k : ℕ} {env : List Ty} {t : Term} (ht : t.noLooseBVar k = true) :
    (sanTerm b nDef env t).noLooseBVar k = true := by
  induction t generalizing k env with
  | bvar i τ =>
    simp only [sanTerm]
    cases hget : env[i]? with
    | none => simpa using ht
    | some σ =>
      by_cases hσ : σ = τ
      · simp only [hσ, ↓reduceIte, Term.noLooseBVar_bvar]; simpa using ht
      · simp only [hσ, ↓reduceIte]
        exact Term.noLooseBVar_mono (Nat.zero_le k) _ (canonTerm_nl hn_cl τ)
  | pair _ _ ih1 ih2 | app _ _ ih1 ih2 =>
    simp only [Term.noLooseBVar_pair, Term.noLooseBVar_app, Bool.and_eq_true] at ht
    simp [sanTerm, ih1 ht.1, ih2 ht.2]
  | lam _ _ ih => simp only [Term.noLooseBVar_lam] at ht; simp [sanTerm, ih ht]
  | _ => simp [sanTerm]

lemma sanFormula_nl {b : Bool} {nDef : Term} (hn_cl : nDef.isClosed = true)
    {k : ℕ} {env : List Ty} {A : Formula} (hA : A.noLooseBVar k = true) :
    (sanFormula b nDef env A).noLooseBVar k = true := by
  induction A generalizing k env with
  | atom _ => simp only [sanFormula, Formula.noLooseBVar_atom] at hA ⊢; exact sanTerm_nl hn_cl hA
  | all _ _ ih | ex _ _ ih =>
    simp only [Formula.noLooseBVar_all, Formula.noLooseBVar_ex] at hA; simp [sanFormula, ih hA]
  | _ => simp_all [sanFormula]

lemma sanTerm_bv_lt {b : Bool} {nDef : Term} (hn_cl : nDef.isClosed = true)
    {m : ℕ} {env : List Ty} {α : Ty} (hm : env[m]? = some α) (t : Term) :
    (sanTerm b nDef env t).bvarHasType m (mapTy b α) = true := by
  induction t generalizing m env with
  | bvar i τ =>
    by_cases him : i = m
    · subst i; by_cases hα : α = τ <;> simp [sanTerm, hm, hα,
        bvarHasType_of_noLooseBVar (Nat.zero_le m) (canonTerm_nl hn_cl τ)]
    · rcases hget : env[i]? with _ | σ
      · simp [sanTerm, hget, him]
      · by_cases hσ : σ = τ <;> simp [sanTerm, hget, him, hσ,
          bvarHasType_of_noLooseBVar (Nat.zero_le m) (canonTerm_nl hn_cl τ)]
  | pair _ _ ih1 ih2 | app _ _ ih1 ih2 => simp [sanTerm, ih1 hm, ih2 hm]
  | lam σ _ ih =>
    have hih := ih (m := m + 1) (env := σ :: env) (by simpa using hm)
    simpa [sanTerm] using hih
  | _ => simp [sanTerm]

lemma sanFormula_bv_lt {b : Bool} {nDef : Term} (hn_cl : nDef.isClosed = true)
    {m : ℕ} {env : List Ty} {α : Ty} (hm : env[m]? = some α) (A : Formula) :
    (sanFormula b nDef env A).bvarHasType m (mapTy b α) = true := by
  induction A generalizing m env with
  | atom t => simpa [sanFormula] using sanTerm_bv_lt hn_cl hm t
  | all σ _ ih | ex σ _ ih =>
    have hih := ih (m := m + 1) (env := σ :: env) (by simpa using hm)
    simpa [sanFormula] using hih
  | _ => simp_all [sanFormula]

lemma sanTerm_bv_eq {b : Bool} {nDef : Term} (hn_cl : nDef.isClosed = true)
    {env : List Ty} {σ : Ty} {t : Term} (ht : t.bvarHasType env.length σ = true) :
    (sanTerm b nDef env t).bvarHasType env.length (mapTy b σ) = true := by
  induction t generalizing env with
  | bvar i τ =>
    simp only [Term.bvarHasType_bvar, decide_eq_true_eq] at ht
    rcases hget : env[i]? with _ | α
    · rcases ht with hne | rfl
      · simp [sanTerm, hget, hne]
      · simp [sanTerm, hget]
    · have hi : i < env.length := (List.getElem?_eq_some_iff.mp hget).1
      by_cases hα : α = τ <;> simp [sanTerm, hget, hα, Nat.ne_of_lt hi,
        bvarHasType_of_noLooseBVar (Nat.zero_le env.length) (canonTerm_nl hn_cl τ)]
  | pair _ _ ih1 ih2 | app _ _ ih1 ih2 =>
    simp only [Term.bvarHasType_pair, Term.bvarHasType_app, Bool.and_eq_true] at ht
    simp [sanTerm, ih1 ht.1, ih2 ht.2]
  | lam ρ _ ih =>
    simp only [Term.bvarHasType_lam] at ht
    have hih := ih (env := ρ :: env) ht
    simpa [sanTerm] using hih
  | _ => simp [sanTerm]

lemma sanFormula_bv_eq {b : Bool} {nDef : Term} (hn_cl : nDef.isClosed = true)
    {env : List Ty} {σ : Ty} {A : Formula} (hA : A.bvarHasType env.length σ = true) :
    (sanFormula b nDef env A).bvarHasType env.length (mapTy b σ) = true := by
  induction A generalizing env with
  | atom t =>
    simp only [Formula.bvarHasType_atom] at hA
    simpa [sanFormula] using sanTerm_bv_eq hn_cl hA
  | all τ _ ih | ex τ _ ih =>
    simp only [Formula.bvarHasType_all, Formula.bvarHasType_ex] at hA
    have hih := ih (env := τ :: env) hA
    simpa [sanFormula] using hih
  | _ => simp_all [sanFormula]

lemma sanTerm_bwt {b : Bool} {nDef : Term} (hn_cl : nDef.isClosed = true)
    (hn_wt : nDef.bvarWellTyped = true) :
    ∀ (env : List Ty) (t : Term), (sanTerm b nDef env t).bvarWellTyped = true
  | env, .pair t s => by
    simp [sanTerm, sanTerm_bwt hn_cl hn_wt env t, sanTerm_bwt hn_cl hn_wt env s]
  | env, .app t s => by
    simp [sanTerm, sanTerm_bwt hn_cl hn_wt env t, sanTerm_bwt hn_cl hn_wt env s]
  | env, .lam τ body => by
    simp only [sanTerm, Term.bvarWellTyped_lam, Bool.and_eq_true]
    exact ⟨sanTerm_bv_lt hn_cl (m := 0) (env := τ :: env) rfl body,
      sanTerm_bwt hn_cl hn_wt (τ :: env) body⟩
  | env, .bvar i τ => by
    simp only [sanTerm]
    cases h : env[i]? with
    | none => simp
    | some σ => by_cases hσ : σ = τ <;> simp [hσ, canonTerm_bwt hn_cl hn_wt]
  | _, .fvar _ _ | _, .tt | _, .ff | _, .zero | _, .succ | _, .nil _ | _, .cons _
  | _, .split _ _ _ | _, .cases _ | _, .recNat _ | _, .recList _ _ => by simp [sanTerm]

lemma sanFormula_bwt {b : Bool} {nDef : Term} (hn_cl : nDef.isClosed = true)
    (hn_wt : nDef.bvarWellTyped = true) (env : List Ty) (A : Formula) :
    (sanFormula b nDef env A).bvarWellTyped = true := by
  induction A generalizing env <;> simp_all [sanFormula, sanTerm_bwt hn_cl hn_wt]

lemma sanFormula_wt {b : Bool} {nDef : Term} (hn_cl : nDef.isClosed = true)
    (env : List Ty) (A : Formula) : (sanFormula b nDef env A).WellTyped = true := by
  induction A generalizing env with
  | all τ _ ih | ex τ _ ih =>
    simp [sanFormula, sanFormula_bv_lt hn_cl (m := 0) (env := τ :: env) rfl, ih]
  | _ => simp_all [sanFormula]

lemma sanTerm_typeOf {b : Bool} {nDef : Term} (hn_ty : nDef.typeOf = some .nat)
    {env : List Ty} {t : Term} {τ : Ty} (ht : t.typeOf = some τ) :
    (sanTerm b nDef env t).typeOf = some (mapTy b τ) := by
  induction t generalizing env τ with
  | fvar _ _ => simp only [Term.typeOf_fvar, Option.some.injEq] at ht; subst ht; simp [sanTerm]
  | bvar i σ =>
    simp only [Term.typeOf_bvar, Option.some.injEq] at ht; subst ht; simp only [sanTerm]
    rcases env[i]? with _ | α
    · simp
    · by_cases hα : α = σ <;> simp [hα, canonTerm_typeOf hn_ty]
  | pair t₁ t₂ ih₁ ih₂ =>
    simp only [Term.typeOf_pair] at ht
    rcases h1 : t₁.typeOf with _ | τ₁ <;> rcases h2 : t₂.typeOf with _ | τ₂ <;>
      simp only [h1, h2] at ht <;> cases ht
    simp [sanTerm, mapTy, ih₁ h1, ih₂ h2]
  | app t₁ t₂ ih₁ ih₂ =>
    simp only [Term.typeOf_app] at ht
    rcases h1 : t₁.typeOf with _ | (_ | _ | _ | _ | ⟨σ, τ'⟩ | _) <;>
      rcases h2 : t₂.typeOf with _ | σ' <;> simp only [h1, h2] at ht
    all_goals try cases ht
    by_cases hσ : σ = σ'
    · subst hσ; simp only [↓reduceIte, Option.some.injEq] at ht; subst ht
      simp [sanTerm, mapTy, ih₁ h1, ih₂ h2]
    · simp [hσ] at ht
  | lam σ body ih =>
    simp only [Term.typeOf_lam] at ht
    rcases hb : body.typeOf with _ | ρ <;> simp only [hb] at ht <;> cases ht
    simp [sanTerm, mapTy, ih hb]
  | _ =>
    simp only [Term.typeOf_tt, Term.typeOf_ff, Term.typeOf_zero, Term.typeOf_succ,
      Term.typeOf_nil, Term.typeOf_cons, Term.typeOf_split, Term.typeOf_cases,
      Term.typeOf_recNat, Term.typeOf_recList, Option.some.injEq] at ht
    subst ht; simp [sanTerm, mapTy]

lemma sanFormula_hasFormula {b : Bool} {nDef : Term} (hn_ty : nDef.typeOf = some .nat)
    {sys : System} {env : List Ty} {A : Formula} (hA : sys.HasFormula A = true) :
    sys.HasFormula (sanFormula b nDef env A) = true := by
  induction A generalizing env with
  | bot => simpa [sanFormula] using hA
  | atom t =>
    cases sys <;> simp only [System.hasFormula_NA, System.hasFormula_MA, System.hasFormula_HA,
      System.hasFormula_PA, Formula.isNAForm_atom, Formula.isMAForm_atom, Formula.isHAForm_atom,
      sanFormula, decide_eq_true_eq] at hA ⊢ <;> exact sanTerm_typeOf hn_ty hA
  | imp _ _ ihA ihB | and _ _ ihA ihB => cases sys <;> simp_all [sanFormula]
  | or _ _ ihA ihB => cases sys <;> simp_all [sanFormula]
  | all _ _ ih | ex _ _ ih => cases sys <;> simp_all [sanFormula]

lemma sanTerm_hasFVar_false {b : Bool} {nDef : Term} (hn_cl : nDef.isClosed = true)
    {x : ℕ} {σ : Ty} {env : List Ty} {t : Term} (ht : t.hasFVar x σ = false) :
    (sanTerm b nDef env t).hasFVar (mapVar b x σ) (mapTy b σ) = false := by
  induction t generalizing env with
  | fvar y α =>
    simp only [sanTerm, Term.hasFVar_fvar, decide_eq_false_iff_not] at ht ⊢
    exact fun ⟨h1, h2⟩ ↦ ht (mapVar_pair_inj h1.symm h2.symm |>.imp Eq.symm Eq.symm)
  | bvar i α =>
    simp only [sanTerm]
    cases env[i]? with
    | none => simp
    | some τ => by_cases hτ : τ = α <;> simp [hτ, canonTerm_hasFVar_false hn_cl]
  | pair _ _ ih1 ih2 | app _ _ ih1 ih2 =>
    simp only [Term.hasFVar_pair, Term.hasFVar_app, Bool.or_eq_false_iff] at ht
    simp [sanTerm, ih1 ht.1, ih2 ht.2]
  | lam _ _ ih => simp only [Term.hasFVar_lam] at ht; simp [sanTerm, ih ht]
  | _ => simp [sanTerm]

lemma sanFormula_hasFVar_false {b : Bool} {nDef : Term} (hn_cl : nDef.isClosed = true)
    {x : ℕ} {σ : Ty} {env : List Ty} {A : Formula} (hA : A.hasFVar x σ = false) :
    (sanFormula b nDef env A).hasFVar (mapVar b x σ) (mapTy b σ) = false := by
  induction A generalizing env with
  | atom t =>
    simp only [Formula.hasFVar_atom] at hA
    simpa [sanFormula] using sanTerm_hasFVar_false hn_cl hA
  | _ => simp_all [sanFormula]

private lemma sanTerm_eq_of_nl {b : Bool} {nDef : Term} {env env' : List Ty} {t : Term}
    (ht : t.noLooseBVar env.length = true) :
    sanTerm b nDef (env ++ env') t = sanTerm b nDef env t := by
  induction t generalizing env with
  | bvar i τ =>
    simp only [Term.noLooseBVar_bvar, decide_eq_true_eq] at ht
    simp [sanTerm, List.getElem?_append_left ht]
  | pair _ _ ih1 ih2 | app _ _ ih1 ih2 =>
    simp only [Term.noLooseBVar_pair, Term.noLooseBVar_app, Bool.and_eq_true] at ht
    simp [sanTerm, ih1 ht.1, ih2 ht.2]
  | lam σ _ ih =>
    simp only [Term.noLooseBVar_lam] at ht
    have hih := ih (env := σ :: env) ht
    simpa [sanTerm] using hih
  | _ => simp [sanTerm]

lemma sanFormula_eq_of_nl {b : Bool} {nDef : Term} {env env' : List Ty} {A : Formula}
    (hA : A.noLooseBVar env.length = true) :
    sanFormula b nDef (env ++ env') A = sanFormula b nDef env A := by
  induction A generalizing env with
  | atom t =>
    simp only [Formula.noLooseBVar_atom] at hA
    simpa [sanFormula] using sanTerm_eq_of_nl (env := env) (env' := env') hA
  | all τ _ ih | ex τ _ ih =>
    simp only [Formula.noLooseBVar_all, Formula.noLooseBVar_ex] at hA
    simpa [sanFormula] using ih (env := τ :: env) hA
  | _ => simp_all [sanFormula]

private lemma sanTerm_substBVar {b : Bool} {nDef : Term} (hn_cl : nDef.isClosed = true)
    {pEnv env' : List Ty} {τ : Ty} {u t : Term}
    (hnl : t.noLooseBVar (pEnv.length + 1) = true) (hbv : t.bvarHasType pEnv.length τ = true)
    (hlift : ∀ qEnv : List Ty, sanTerm b nDef (qEnv ++ env') (u.liftBVar qEnv.length 0) =
      (sanTerm b nDef env' u).liftBVar qEnv.length 0) :
    sanTerm b nDef (pEnv ++ env') (t.substBVar pEnv.length u) =
      (sanTerm b nDef (pEnv ++ [τ]) t).substBVar pEnv.length (sanTerm b nDef env' u) := by
  induction t generalizing pEnv with
  | bvar i σ =>
    simp only [Term.noLooseBVar_bvar, decide_eq_true_eq] at hnl
    by_cases hi : i = pEnv.length
    · subst hi; obtain rfl := bvar_ty_eq rfl hbv
      simpa [sanTerm, List.getElem?_append_right (Nat.le_refl _)] using hlift pEnv
    · have hlt : i < pEnv.length := by omega
      simp only [Term.substBVar_bvar, hi, ↓reduceIte, sanTerm, List.getElem?_append_left hlt]
      rcases pEnv[i]? with _ | α
      · simp [hi]
      · by_cases hα : α = σ <;> simp [hα, hi, Term.substBVar_of_noLooseBVar
          (Term.noLooseBVar_mono (Nat.zero_le _) _ (canonTerm_nl hn_cl σ))]
  | pair _ _ ih1 ih2 | app _ _ ih1 ih2 =>
    simp only [Term.noLooseBVar_pair, Term.noLooseBVar_app, Term.bvarHasType_pair,
      Term.bvarHasType_app, Bool.and_eq_true] at hnl hbv
    simp [sanTerm, ih1 hnl.1 hbv.1, ih2 hnl.2 hbv.2]
  | lam σ _ ih =>
    simp only [Term.noLooseBVar_lam, Term.bvarHasType_lam] at hnl hbv
    simpa [sanTerm] using ih (pEnv := σ :: pEnv) hnl hbv
  | _ => simp [sanTerm]

lemma sanFormula_substBVar {b : Bool} {nDef : Term} (hn_cl : nDef.isClosed = true)
    {pEnv env' : List Ty} {τ : Ty} {u : Term} {A : Formula}
    (hnl : A.noLooseBVar (pEnv.length + 1) = true) (hbv : A.bvarHasType pEnv.length τ = true)
    (hlift : ∀ qEnv : List Ty, sanTerm b nDef (qEnv ++ env') (u.liftBVar qEnv.length 0) =
      (sanTerm b nDef env' u).liftBVar qEnv.length 0) :
    sanFormula b nDef (pEnv ++ env') (A.substBVar pEnv.length u) =
      (sanFormula b nDef (pEnv ++ [τ]) A).substBVar pEnv.length (sanTerm b nDef env' u) := by
  induction A generalizing pEnv with
  | atom _ =>
    simpa [sanFormula] using sanTerm_substBVar hn_cl (by simpa using hnl) (by simpa using hbv) hlift
  | all σ _ ih | ex σ _ ih =>
    simp only [Formula.noLooseBVar_all, Formula.noLooseBVar_ex, Formula.bvarHasType_all,
      Formula.bvarHasType_ex] at hnl hbv
    simpa [sanFormula] using ih (pEnv := σ :: pEnv) hnl hbv
  | _ => simp_all [sanFormula]

lemma sanTerm_openTerm {b : Bool} {nDef : Term} (hn_cl : nDef.isClosed = true)
    {pEnv : List Ty} {τ : Ty} {s t : Term} (hnl : t.noLooseBVar (pEnv.length + 1) = true)
    (hbv : t.bvarHasType pEnv.length τ = true) (hsnl : s.noLooseBVar 0 = true) :
    sanTerm b nDef pEnv (t.openTerm pEnv.length s) =
      (sanTerm b nDef (pEnv ++ [τ]) t).openTerm pEnv.length (sanTerm b nDef [] s) := by
  rw [← Term.substBVar_eq_openTerm hsnl, ← Term.substBVar_eq_openTerm (sanTerm_nl hn_cl hsnl)]
  simpa using sanTerm_substBVar hn_cl (env' := []) hnl hbv fun qEnv ↦ by
    rw [Term.liftBVar_of_noLooseBVar (Term.noLooseBVar_mono (Nat.zero_le _) _ hsnl),
      Term.liftBVar_of_noLooseBVar (Term.noLooseBVar_mono (Nat.zero_le _) _
        (sanTerm_nl hn_cl hsnl)),
      List.append_nil]
    exact sanTerm_eq_of_nl (env := []) (env' := qEnv) hsnl

lemma sanFormula_openFormula {b : Bool} {nDef : Term} (hn_cl : nDef.isClosed = true)
    {τ : Ty} {s : Term} {A : Formula} (hnl : A.noLooseBVar 1 = true)
    (hbv : A.bvarHasType 0 τ = true) (hsnl : s.noLooseBVar 0 = true) :
    sanFormula b nDef [] (A.openFormula 0 s) =
      (sanFormula b nDef [τ] A).openFormula 0 (sanTerm b nDef [] s) := by
  rw [← Formula.substBVar_eq_openFormula hsnl,
    ← Formula.substBVar_eq_openFormula (sanTerm_nl hn_cl hsnl)]
  simpa using sanFormula_substBVar hn_cl (pEnv := []) (env' := []) hnl hbv fun qEnv ↦ by
    rw [Term.liftBVar_of_noLooseBVar (Term.noLooseBVar_mono (Nat.zero_le _) _ hsnl),
      Term.liftBVar_of_noLooseBVar (Term.noLooseBVar_mono (Nat.zero_le _) _
        (sanTerm_nl hn_cl hsnl)),
      List.append_nil]
    exact sanTerm_eq_of_nl (env := []) (env' := qEnv) hsnl

private lemma sanTerm_step {b : Bool} {nDef : Term} (hn_cl : nDef.isClosed = true)
    (hn_ty : nDef.typeOf = some .nat) {t s : Term} (hs : ValidBetaIotaStep t s) :
    ∀ env : List Ty, ValidBetaIotaStep (sanTerm b nDef env t) (sanTerm b nDef env s) := by
  induction hs with
  | @beta τ body u hu hunl hbv hbody =>
    intro env
    have hsub := sanTerm_substBVar (b := b) (nDef := nDef) hn_cl (pEnv := []) (env' := env)
      hbody hbv fun qEnv ↦ by
        rw [Term.liftBVar_of_noLooseBVar (Term.noLooseBVar_mono (Nat.zero_le _) _ hunl),
          Term.liftBVar_of_noLooseBVar (Term.noLooseBVar_mono (Nat.zero_le _) _
            (sanTerm_nl hn_cl hunl))]
        have h1 := sanTerm_eq_of_nl (b := b) (nDef := nDef) (env := []) (env' := qEnv) hunl
        have h2 := sanTerm_eq_of_nl (b := b) (nDef := nDef) (env := []) (env' := env) hunl
        have h3 := sanTerm_eq_of_nl (b := b) (nDef := nDef) (env := qEnv) (env' := env)
          (Term.noLooseBVar_mono (Nat.zero_le qEnv.length) _ hunl)
        rw [List.nil_append] at h1 h2
        exact h3.trans (h1.trans h2.symm)
    rw [List.length_nil, List.nil_append, Term.substBVar_eq_openTerm hunl,
      Term.substBVar_eq_openTerm (sanTerm_nl hn_cl hunl)] at hsub
    have heq := sanTerm_eq_of_nl (b := b) (nDef := nDef) (env := [τ]) (env' := env) hbody
    simp only [List.singleton_append] at heq
    simp only [sanTerm]; rw [hsub, heq]
    exact .beta (sanTerm_typeOf hn_ty hu) (sanTerm_nl hn_cl hunl)
      (sanTerm_bv_lt hn_cl (m := 0) (env := [τ]) rfl body) (sanTerm_nl hn_cl hbody)
  | splitPair ha hb hf =>
    intro env; simpa [sanTerm] using ValidBetaIotaStep.splitPair (sanTerm_typeOf hn_ty ha)
      (sanTerm_typeOf hn_ty hb) (sanTerm_typeOf hn_ty hf)
  | casesTrue ht hs =>
    intro env; simpa [sanTerm] using ValidBetaIotaStep.casesTrue (sanTerm_typeOf hn_ty ht)
      (sanTerm_typeOf hn_ty hs)
  | casesFalse ht hs =>
    intro env; simpa [sanTerm] using ValidBetaIotaStep.casesFalse (sanTerm_typeOf hn_ty ht)
      (sanTerm_typeOf hn_ty hs)
  | recNatZero hb hs =>
    intro env; simpa [sanTerm] using ValidBetaIotaStep.recNatZero (sanTerm_typeOf hn_ty hb)
      (sanTerm_typeOf hn_ty hs)
  | recNatSucc hn hb hs =>
    intro env; simpa [sanTerm] using ValidBetaIotaStep.recNatSucc (sanTerm_typeOf hn_ty hn)
      (sanTerm_typeOf hn_ty hb) (sanTerm_typeOf hn_ty hs)
  | recListNil hb hs =>
    intro env; simpa [sanTerm] using ValidBetaIotaStep.recListNil (sanTerm_typeOf hn_ty hb)
      (sanTerm_typeOf hn_ty hs)
  | recListCons hx hl hb hs =>
    intro env; simpa [sanTerm] using ValidBetaIotaStep.recListCons (sanTerm_typeOf hn_ty hx)
      (sanTerm_typeOf hn_ty hl) (sanTerm_typeOf hn_ty hb) (sanTerm_typeOf hn_ty hs)
  | pairLeft _ ih => intro env; simpa [sanTerm] using ValidBetaIotaStep.pairLeft (ih env)
  | pairRight _ ih => intro env; simpa [sanTerm] using ValidBetaIotaStep.pairRight (ih env)
  | appLeft _ ih => intro env; simpa [sanTerm] using ValidBetaIotaStep.appLeft (ih env)
  | appRight _ ih => intro env; simpa [sanTerm] using ValidBetaIotaStep.appRight (ih env)
  | lamBody _ ih => intro env; simpa [sanTerm] using ValidBetaIotaStep.lamBody (ih (_ :: env))

private lemma sanTerm_conv {b : Bool} {nDef : Term} (hn_cl : nDef.isClosed = true)
    (hn_ty : nDef.typeOf = some .nat) {env : List Ty} {t s : Term} (h : ValidBetaIotaConv t s) :
    ValidBetaIotaConv (sanTerm b nDef env t) (sanTerm b nDef env s) := by
  induction h with
  | refl _ => exact .refl _ | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | rel _ _ hs => exact .step (sanTerm_step hn_cl hn_ty hs env)

lemma sanTerm_eq_self {b : Bool} {nDef : Term} {env : List Ty} {t : Term}
    (hnl : t.noLooseBVar env.length = true) (hfv : ∀ x σ, t.hasFVar x σ = false)
    (hbwt : t.bvarWellTyped = true) (hbv : ∀ m α, env[m]? = some α → t.bvarHasType m α = true)
    (hnv : b = false ∨ t.noTyVar = true) : sanTerm b nDef env t = t := by
  induction t generalizing env with
  | fvar x σ => exact absurd (hfv x σ) (by simp)
  | bvar i τ =>
    simp only [Term.noLooseBVar_bvar, decide_eq_true_eq] at hnl
    have hget := List.getElem?_eq_getElem hnl
    obtain rfl := bvar_ty_eq rfl (hbv i env[i] hget)
    simp [sanTerm, hget, mapTy_eq_self (hnv.imp id fun h ↦ by simpa using h)]
  | pair t₁ t₂ ih1 ih2 | app t₁ t₂ ih1 ih2 =>
    simp only [Term.noLooseBVar_pair, Term.noLooseBVar_app, Term.bvarWellTyped_pair,
      Term.bvarWellTyped_app, Term.noTyVar_pair, Term.noTyVar_app, Bool.and_eq_true] at hnl hbwt hnv
    have hfv1 (x σ) : t₁.hasFVar x σ = false := by
      have h := hfv x σ; simp only [Term.hasFVar_pair, Term.hasFVar_app, Bool.or_eq_false_iff] at h
      exact h.1
    have hfv2 (x σ) : t₂.hasFVar x σ = false := by
      have h := hfv x σ; simp only [Term.hasFVar_pair, Term.hasFVar_app, Bool.or_eq_false_iff] at h
      exact h.2
    have hbv1 (m α) (h : env[m]? = some α) : t₁.bvarHasType m α = true := by
      have h' := hbv m α h
      simp only [Term.bvarHasType_pair, Term.bvarHasType_app, Bool.and_eq_true] at h'; exact h'.1
    have hbv2 (m α) (h : env[m]? = some α) : t₂.bvarHasType m α = true := by
      have h' := hbv m α h
      simp only [Term.bvarHasType_pair, Term.bvarHasType_app, Bool.and_eq_true] at h'; exact h'.2
    simp [sanTerm, ih1 hnl.1 hfv1 hbwt.1 hbv1 (hnv.imp id (·.1)),
      ih2 hnl.2 hfv2 hbwt.2 hbv2 (hnv.imp id (·.2))]
  | lam τ body ih =>
    simp only [Term.noLooseBVar_lam, Term.bvarWellTyped_lam, Term.noTyVar_lam,
      Bool.and_eq_true] at hnl hbwt hnv
    have hbv' (m α) (hm : (τ :: env)[m]? = some α) : body.bvarHasType m α = true := by
      cases m with
      | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hm; exact hm ▸ hbwt.1
      | succ k =>
        simp only [List.getElem?_cons_succ] at hm; simpa [Term.bvarHasType_lam] using hbv k α hm
    have h1 := ih (env := τ :: env) hnl (fun x σ ↦ by simpa using hfv x σ) hbwt.2 hbv'
      (hnv.imp id (·.2))
    simp [sanTerm, mapTy_eq_self (hnv.imp id (·.1)), h1]
  | nil τ => simp only [Term.noTyVar] at hnv; simp [sanTerm, mapTy_eq_self hnv]
  | cons τ => simp only [Term.noTyVar] at hnv; simp [sanTerm, mapTy_eq_self hnv]
  | split τ σ ρ =>
    simp only [Term.noTyVar, Bool.and_eq_true] at hnv
    simp [sanTerm, mapTy_eq_self (hnv.imp id (·.1.1)),
      mapTy_eq_self (hnv.imp id (·.1.2)), mapTy_eq_self (hnv.imp id (·.2))]
  | cases τ => simp only [Term.noTyVar] at hnv; simp [sanTerm, mapTy_eq_self hnv]
  | recNat τ => simp only [Term.noTyVar] at hnv; simp [sanTerm, mapTy_eq_self hnv]
  | recList ρ τ =>
    simp only [Term.noTyVar, Bool.and_eq_true] at hnv
    simp [sanTerm, mapTy_eq_self (hnv.imp id (·.1)), mapTy_eq_self (hnv.imp id (·.2))]
  | tt | ff | zero | succ => simp [sanTerm]

lemma sanFormula_eq_self {b : Bool} {nDef : Term} {env : List Ty} {A : Formula}
    (hnl : A.noLooseBVar env.length = true) (hfv : ∀ x σ, A.hasFVar x σ = false)
    (hbwt : A.bvarWellTyped = true) (hwt : A.WellTyped = true)
    (hbv : ∀ m α, env[m]? = some α → A.bvarHasType m α = true)
    (hnv : b = false ∨ A.noTyVar = true) : sanFormula b nDef env A = A := by
  induction A generalizing env with
  | bot => simp [sanFormula]
  | atom t =>
    simp only [Formula.noLooseBVar_atom] at hnl; simp only [Formula.bvarWellTyped_atom] at hbwt
    simp only [Formula.noTyVar_atom] at hnv
    exact congrArg Formula.atom (sanTerm_eq_self hnl (fun x σ ↦ by simpa using hfv x σ) hbwt
      (fun m α h ↦ by simpa using hbv m α h) hnv)
  | imp A₁ A₂ ihA ihB | and A₁ A₂ ihA ihB | or A₁ A₂ ihA ihB =>
    simp only [Formula.noLooseBVar_imp, Formula.noLooseBVar_and, Formula.noLooseBVar_or,
      Formula.bvarWellTyped_imp, Formula.bvarWellTyped_and, Formula.bvarWellTyped_or,
      Formula.wellTyped_imp, Formula.wellTyped_and, Formula.wellTyped_or,
      Formula.noTyVar_imp, Formula.noTyVar_and, Formula.noTyVar_or,
      Bool.and_eq_true] at hnl hbwt hwt hnv
    have hfv1 (x σ) : A₁.hasFVar x σ = false := by
      have h := hfv x σ
      simp only [Formula.hasFVar_imp, Formula.hasFVar_and, Formula.hasFVar_or,
        Bool.or_eq_false_iff] at h; exact h.1
    have hfv2 (x σ) : A₂.hasFVar x σ = false := by
      have h := hfv x σ
      simp only [Formula.hasFVar_imp, Formula.hasFVar_and, Formula.hasFVar_or,
        Bool.or_eq_false_iff] at h; exact h.2
    have hbv1 (m α) (h : env[m]? = some α) : A₁.bvarHasType m α = true := by
      have h' := hbv m α h
      simp only [Formula.bvarHasType_imp, Formula.bvarHasType_and, Formula.bvarHasType_or,
        Bool.and_eq_true] at h'; exact h'.1
    have hbv2 (m α) (h : env[m]? = some α) : A₂.bvarHasType m α = true := by
      have h' := hbv m α h
      simp only [Formula.bvarHasType_imp, Formula.bvarHasType_and, Formula.bvarHasType_or,
        Bool.and_eq_true] at h'; exact h'.2
    simp [sanFormula, ihA hnl.1 hfv1 hbwt.1 hwt.1 hbv1 (hnv.imp id (·.1)),
      ihB hnl.2 hfv2 hbwt.2 hwt.2 hbv2 (hnv.imp id (·.2))]
  | all τ body ih | ex τ body ih =>
    simp only [Formula.noLooseBVar_all, Formula.noLooseBVar_ex, Formula.bvarWellTyped_all,
      Formula.bvarWellTyped_ex, Formula.wellTyped_all, Formula.wellTyped_ex,
      Formula.noTyVar_all, Formula.noTyVar_ex, Bool.and_eq_true] at hnl hbwt hwt hnv
    have hbv' (m α) (hm : (τ :: env)[m]? = some α) : body.bvarHasType m α = true := by
      cases m with
      | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hm; exact hm ▸ hwt.1
      | succ k =>
        simp only [List.getElem?_cons_succ] at hm
        simpa [Formula.bvarHasType_all, Formula.bvarHasType_ex] using hbv k α hm
    have h1 := ih (env := τ :: env) hnl (fun x σ ↦ by simpa using hfv x σ) hbwt hwt.2 hbv'
      (hnv.imp id (·.2))
    simp [sanFormula, mapTy_eq_self (hnv.imp id (·.1)), h1]

lemma noLooseBVar_liftBVar_add_term {d c k : ℕ} {u : Term}
    (hu : u.noLooseBVar k = true) : (u.liftBVar d c).noLooseBVar (k + d) = true := by
  induction u generalizing c k with
  | bvar i _ =>
    simp only [Term.noLooseBVar_bvar, Term.liftBVar_bvar, decide_eq_true_eq] at hu ⊢
    split <;> simp <;> omega
  | lam _ _ ih =>
    simp only [Term.noLooseBVar_lam, Term.liftBVar_lam] at hu ⊢
    rw [Nat.add_right_comm]; exact ih hu
  | _ => simp_all

lemma noLooseBVar_substBVar_term {k m : ℕ} {u t : Term} (hm : k < m)
    (ht : t.noLooseBVar m = true) (hu : u.noLooseBVar (m - k) = true) :
    (t.substBVar k u).noLooseBVar m = true := by
  induction t generalizing k m with
  | bvar i _ =>
    simp only [Term.noLooseBVar_bvar, Term.substBVar_bvar, decide_eq_true_eq] at ht ⊢
    split
    · subst k
      simpa [Nat.sub_add_cancel hm.le] using noLooseBVar_liftBVar_add_term (d := i) (c := 0) hu
    · simp [ht]
  | lam _ _ ih =>
    simp only [Term.noLooseBVar_lam, Term.substBVar_lam] at ht ⊢
    exact ih (by omega) ht (by simpa [Nat.succ_sub_succ] using hu)
  | _ => simp_all

lemma noLooseBVar_substBVar_formula {k m : ℕ} {u : Term} {A : Formula} (hm : k < m)
    (hA : A.noLooseBVar m = true) (hu : u.noLooseBVar (m - k) = true) :
    (A.substBVar k u).noLooseBVar m = true := by
  induction A generalizing k m with
  | atom t =>
    simp only [Formula.noLooseBVar_atom, Formula.substBVar_atom] at hA ⊢
    exact noLooseBVar_substBVar_term hm hA hu
  | all _ _ ih | ex _ _ ih =>
    simp only [Formula.noLooseBVar_all, Formula.noLooseBVar_ex,
      Formula.substBVar_all, Formula.substBVar_ex] at hA ⊢
    exact ih (by omega) hA (by simpa [Nat.succ_sub_succ] using hu)
  | _ => simp_all

lemma sanDerives (b : Bool) {nDef : Term} (hn_cl : nDef.isClosed = true)
    (hn_ty : nDef.typeOf = some .nat) {sys : System} {Γ : List Formula} {A : Formula}
    (h : Derives sys Γ A) :
    Derives sys (Γ.map (sanFormula b nDef [])) (sanFormula b nDef [] A) := by
  induction h with
  | assume hA hnl _ hmem =>
    exact .assume (sanFormula_hasFormula hn_ty hA) (sanFormula_nl hn_cl hnl)
      (sanFormula_wt hn_cl [] _) (List.mem_map_of_mem hmem)
  | truth =>
    simpa [Formula.top_def, sanFormula, sanTerm] using (Derives.truth (sys := sys)
      (Γ := _))
  | conv hs hsnl hconv _ ih =>
    exact .conv (sanTerm_typeOf hn_ty hs) (sanTerm_nl hn_cl hsnl)
      (sanTerm_conv hn_cl hn_ty hconv) ih
  | @boolCases Γ' A hA hbv hnl _ =>
    have h1 := Derives.boolCases (sys := sys) (Γ := Γ'.map (sanFormula b nDef []))
      (A := sanFormula b nDef [.bool] A)
      (sanFormula_hasFormula hn_ty hA) (sanFormula_bv_lt hn_cl (m := 0) (env := [.bool]) rfl A)
      (sanFormula_nl hn_cl hnl) (sanFormula_wt hn_cl [.bool] A)
    have hstt := sanFormula_openFormula (b := b) (nDef := nDef) hn_cl hnl hbv
      (by simp : Term.tt.noLooseBVar 0 = true)
    have hsff := sanFormula_openFormula (b := b) (nDef := nDef) hn_cl hnl hbv
      (by simp : Term.ff.noLooseBVar 0 = true)
    have heqtt := sanFormula_eq_of_nl (b := b) (nDef := nDef) (env := []) (env' := [.bool])
      (noLooseBVar_openFormula (Term.noLooseBVar_tt 0) hnl)
    have heqff := sanFormula_eq_of_nl (b := b) (nDef := nDef) (env := []) (env' := [.bool])
      (noLooseBVar_openFormula (Term.noLooseBVar_ff 0) hnl)
    simp only [List.length_nil, List.nil_append] at heqtt heqff
    simp only [sanFormula, sanTerm, mapTy] at hstt hsff ⊢
    rw [heqtt, heqff, hstt, hsff]; exact h1
  | @natInd Γ' A hA hbv hnl _ =>
    have hs := sanFormula_substBVar (b := b) (nDef := nDef) hn_cl (pEnv := []) (env' := [.nat])
      (u := .app .succ (.bvar 0 .nat)) hnl hbv fun qEnv ↦ by
        simp [sanTerm, Term.liftBVar_bvar]
    have h1 := Derives.natInd (sys := sys) (Γ := Γ'.map (sanFormula b nDef []))
      (A := sanFormula b nDef [.nat] A)
      (sanFormula_hasFormula hn_ty hA) (sanFormula_bv_lt hn_cl (m := 0) (env := [.nat]) rfl A)
      (sanFormula_nl hn_cl hnl) (sanFormula_wt hn_cl [.nat] A)
    have heq0 := sanFormula_eq_of_nl (b := b) (nDef := nDef) (env := []) (env' := [.nat])
      (noLooseBVar_openFormula (Term.noLooseBVar_zero 0) hnl)
    have heqA := sanFormula_eq_of_nl (b := b) (nDef := nDef) (env := [.nat]) (env' := [.nat]) hnl
    have heqS := sanFormula_eq_of_nl (b := b) (nDef := nDef) (env := [.nat]) (env' := [.nat])
      (noLooseBVar_substBVar_formula (u := .app .succ (.bvar 0 .nat)) Nat.zero_lt_one hnl
        (by simp))
    have h0 := sanFormula_openFormula (b := b) (nDef := nDef) hn_cl hnl hbv
      (by simp : Term.zero.noLooseBVar 0 = true)
    simp only [List.length_nil, List.nil_append] at heq0 hs
    simp only [List.singleton_append] at heqA heqS
    simp only [sanFormula, sanTerm, mapTy] at hs h0 ⊢
    simp only [List.getElem?_cons_zero, ↓reduceIte] at hs
    rw [heq0, heqA, heqS, h0, hs]; exact h1
  | @listInd Γ' ρ A hA hbv hnl _ =>
    have hs := sanFormula_substBVar (b := b) (nDef := nDef) hn_cl (pEnv := [])
      (env' := [.list ρ, ρ])
      (u := .app (.app (.cons ρ) (.bvar 1 ρ)) (.bvar 0 (.list ρ))) hnl hbv fun qEnv ↦ by
        simp only [sanTerm, Term.liftBVar_app, Term.liftBVar_cons, Term.liftBVar_bvar,
          Nat.zero_le, ↓reduceIte]
        rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
        simp
    have h1 := Derives.listInd (sys := sys) (Γ := Γ'.map (sanFormula b nDef [])) (mapTy b ρ)
      (A := sanFormula b nDef [.list ρ] A)
      (sanFormula_hasFormula hn_ty hA) (sanFormula_bv_lt hn_cl (m := 0) (env := [.list ρ]) rfl A)
      (sanFormula_nl hn_cl hnl) (sanFormula_wt hn_cl [.list ρ] A)
    have heqn := sanFormula_eq_of_nl (b := b) (nDef := nDef) (env := []) (env' := [.list ρ])
      (noLooseBVar_openFormula (Term.noLooseBVar_nil 0 ρ) hnl)
    have heqA := sanFormula_eq_of_nl (b := b) (nDef := nDef) (env := [.list ρ])
      (env' := [ρ, .list ρ]) hnl
    have heqS2 := sanFormula_eq_of_nl (b := b) (nDef := nDef) (env := [.list ρ, ρ])
      (env' := [.list ρ]) (Formula.noLooseBVar_mono (Nat.le_refl 2) _
        (noLooseBVar_substBVar_formula
          (u := .app (.app (.cons ρ) (.bvar 1 ρ)) (.bvar 0 (.list ρ))) (k := 0) (m := 2)
          (by decide) (Formula.noLooseBVar_mono (by decide) _ hnl) (by simp)))
    have hn := sanFormula_openFormula (b := b) (nDef := nDef) hn_cl hnl hbv
      (by simp : (Term.nil ρ).noLooseBVar 0 = true)
    have heqA' : sanFormula b nDef [ρ.list, ρ, ρ.list] A = sanFormula b nDef [ρ.list] A := by
      simpa [List.cons_append] using heqA
    have heqS' : sanFormula b nDef [ρ.list, ρ, ρ.list]
          (A.substBVar 0 (.app (.app (.cons ρ) (.bvar 1 ρ)) (.bvar 0 (.list ρ)))) =
        sanFormula b nDef [ρ.list, ρ]
          (A.substBVar 0 (.app (.app (.cons ρ) (.bvar 1 ρ)) (.bvar 0 (.list ρ)))) := by
      simpa [List.cons_append] using heqS2
    simp only [List.length_nil, List.nil_append] at heqn hs
    simp only [sanFormula, sanTerm, mapTy] at hs hn ⊢
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, ↓reduceIte] at hs
    rw [heqn, heqA', heqS', hn, hs]; exact h1
  | andIntro _ _ ihA ihB => exact .andIntro ihA ihB
  | andElim0 _ ih => exact .andElim0 ih | andElim1 _ ih => exact .andElim1 ih
  | impIntro hA hnl _ _ ihB =>
    exact .impIntro (sanFormula_hasFormula hn_ty hA) (sanFormula_nl hn_cl hnl)
      (sanFormula_wt hn_cl [] _) ihB
  | impElim _ _ ihAB ihA => exact .impElim ihAB ihA
  | @allIntro Γ' τ x A hA hbv hnl _ hxA hxΓ _ ih =>
    rw [sanFormula_openFormula hn_cl hnl hbv
      (by simp : (Term.fvar x τ).noLooseBVar 0 = true)] at ih
    refine .allIntro (sanFormula_hasFormula hn_ty hA)
      (sanFormula_bv_lt hn_cl (m := 0) (env := [τ]) rfl A)
      (sanFormula_nl hn_cl hnl) (sanFormula_wt hn_cl [τ] A) (sanFormula_hasFVar_false hn_cl hxA)
      (fun B hB ↦ ?_) ih
    rcases List.mem_map.mp hB with ⟨B₀, hB₀, rfl⟩
    exact sanFormula_hasFVar_false hn_cl (hxΓ B₀ hB₀)
  | @allElim Γ' τ t A ht htnl hAt h1 ih =>
    have hbv : A.bvarHasType 0 τ = true := by
      have hw := h1.wellTyped; simp only [Formula.wellTyped_all, Bool.and_eq_true] at hw; exact hw.1
    have hnl : A.noLooseBVar 1 = true := by
      have hn := h1.noLooseBVar; simp only [Formula.noLooseBVar_all] at hn; exact hn
    rw [sanFormula_openFormula hn_cl hnl hbv htnl]
    refine .allElim (sanTerm_typeOf hn_ty ht) (sanTerm_nl hn_cl htnl) ?_ ih
    rw [← sanFormula_openFormula hn_cl hnl hbv htnl]; exact sanFormula_hasFormula hn_ty hAt
  | botPlus hsys =>
    simpa [Formula.falsehood_def, sanFormula, sanTerm] using Derives.botPlus hsys
  | orIntro0 hsys hB hBnl _ _ ihA =>
    exact .orIntro0 hsys (sanFormula_hasFormula hn_ty hB) (sanFormula_nl hn_cl hBnl)
      (sanFormula_wt hn_cl [] _) ihA
  | orIntro1 hsys hA hAnl _ _ ihB =>
    exact .orIntro1 hsys (sanFormula_hasFormula hn_ty hA) (sanFormula_nl hn_cl hAnl)
      (sanFormula_wt hn_cl [] _) ihB
  | orElim hsys _ _ _ ih1 ih2 ih3 => exact .orElim hsys ih1 ih2 ih3
  | @existsIntro Γ' τ t A hsys ht htnl hA hbv hnl _ _ ih =>
    rw [sanFormula_openFormula hn_cl hnl hbv htnl] at ih
    exact .existsIntro hsys (sanTerm_typeOf hn_ty ht) (sanTerm_nl hn_cl htnl)
      (sanFormula_hasFormula hn_ty hA) (sanFormula_bv_lt hn_cl (m := 0) (env := [τ]) rfl A)
      (sanFormula_nl hn_cl hnl) (sanFormula_wt hn_cl [τ] A) ih
  | @existsElim Γ' τ x A C hsys hxA hxC hxΓ h1 _ ih1 ih2 =>
    have hbv : A.bvarHasType 0 τ = true := by
      have hw := h1.wellTyped; simp only [Formula.wellTyped_ex, Bool.and_eq_true] at hw; exact hw.1
    have hnl : A.noLooseBVar 1 = true := by
      have hn := h1.noLooseBVar; simp only [Formula.noLooseBVar_ex] at hn; exact hn
    have hof := sanFormula_openFormula (b := b) (nDef := nDef) hn_cl hnl hbv
      (by simp : (Term.fvar x τ).noLooseBVar 0 = true)
    simp only [List.map_cons, hof] at ih2
    refine .existsElim hsys (sanFormula_hasFVar_false hn_cl hxA)
      (sanFormula_hasFVar_false hn_cl hxC) (fun B hB ↦ ?_) ih1 ih2
    rcases List.mem_map.mp hB with ⟨B₀, hB₀, rfl⟩
    exact sanFormula_hasFVar_false hn_cl (hxΓ B₀ hB₀)
  | lem hsys hA hnl _ =>
    simpa [Formula.neg_def, Formula.falsehood_def, sanFormula, sanTerm] using
      Derives.lem hsys (sanFormula_hasFormula hn_ty hA) (sanFormula_nl hn_cl hnl)
        (sanFormula_wt hn_cl [] _)

end Papers.arxiv_2605_20452
