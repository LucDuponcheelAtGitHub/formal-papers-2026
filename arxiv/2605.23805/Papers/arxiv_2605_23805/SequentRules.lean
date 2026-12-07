module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melissa Antonelli, Arnaud Durand, Rui Li,
   "Recursion and proof theoretical characterizations of small circuit classes with modulo
   counting via discrete differential equations (long version)", arXiv:2605.23805v1,
   https://arxiv.org/abs/2605.23805v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2605_23805.FormulaSubst
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Derived Sequent Rules, Substitution, and `esb-PIND` (`arXiv:2605.23805`, Sec. 4)

This module provides syntactic substitution lemmas on locally-nameless `FirstOrder.Language`
formulas, derived classical `LK` sequent rules, closure of `Derives` and `IsEsb` under
simultaneous term substitution, and the syntactic derivation of `esb-PIND` from `esb-LIND`.

## Main results

* `Derives.subst1`, `Derives.subst`: closure of sequent derivability under term substitution.
* `IsEsb.subst`, `IsEsb.subst1`: closure of `esb`-formulas under term substitution.
* `Derives.esbPIND`: syntactic derivation of `esb-PIND` from `esb-LIND`.
-/

namespace Papers.arxiv_2605_23805

open FirstOrder FirstOrder.Language

public section

private theorem exists_perm_cons_of_mem {α : Type*} {a : α} {l : List α} (h : a ∈ l) :
    ∃ l', l.Perm (a :: l') := by
  induction l with
  | nil => cases h
  | cons b l ih =>
    rcases List.mem_cons.mp h with rfl | hl
    · exact ⟨l, List.Perm.refl _⟩
    · obtain ⟨l', hl'⟩ := ih hl
      exact ⟨b :: l', (List.Perm.cons b hl').trans (List.Perm.swap a b l')⟩

private theorem freeVarFinset_inf {L : FirstOrder.Language} {k : ℕ}
    (φ ψ : L.BoundedFormula ℕ k) :
    (φ ⊓ ψ).freeVarFinset = φ.freeVarFinset ∪ ψ.freeVarFinset := by
  change ((φ.imp ψ.not).not).freeVarFinset = _
  simp [BoundedFormula.freeVarFinset]

private theorem term_relabel_inl_subst {L : FirstOrder.Language} (t : L.Term ℕ)
    (τ : ℕ → L.Term ℕ) :
    (t.relabel (Sum.inl : ℕ → ℕ ⊕ Fin 0)).subst
      (Sum.elim (Term.relabel Sum.inl ∘ τ) (Term.var ∘ Sum.inr)) =
    (t.subst τ).relabel Sum.inl := by
  induction t with
  | var y => rfl
  | func f ts ih => simp only [Term.relabel, Term.subst]; congr 1; funext i; exact ih i

private theorem subst_eqF_local {b : Bool} (t₁ t₂ : (tacLang b).Term ℕ)
    (τ : ℕ → (tacLang b).Term ℕ) :
    (eqF t₁ t₂).subst τ = eqF (t₁.subst τ) (t₂.subst τ) := by
  change BoundedFormula.equal _ _ = BoundedFormula.equal _ _
  dsimp only
  rw [term_relabel_inl_subst, term_relabel_inl_subst]

private theorem subst_leF_local {b : Bool} (t₁ t₂ : (tacLang b).Term ℕ)
    (τ : ℕ → (tacLang b).Term ℕ) :
    (leF t₁ t₂).subst τ = leF (t₁.subst τ) (t₂.subst τ) := by
  change BoundedFormula.rel _ _ = BoundedFormula.rel _ _
  congr 1; funext i; fin_cases i <;> exact term_relabel_inl_subst _ τ

private theorem subst_imp_local {L : FirstOrder.Language} (φ ψ : L.Formula ℕ)
    (τ : ℕ → L.Term ℕ) :
    (φ.imp ψ).subst τ = (φ.subst τ).imp (ψ.subst τ) := rfl

private theorem subst_inf_local {L : FirstOrder.Language} (φ ψ : L.Formula ℕ)
    (τ : ℕ → L.Term ℕ) :
    (φ ⊓ ψ).subst τ = φ.subst τ ⊓ ψ.subst τ := rfl

private theorem subst_zeroT_local {b : Bool} (τ : ℕ → (tacLang b).Term ℕ) :
    (zeroT (b := b)).subst τ = zeroT := by
  simp only [zeroT_eq_func, Term.subst]; congr 1; funext i; exact Fin.elim0 i

private theorem subst_oneT_local {b : Bool} (τ : ℕ → (tacLang b).Term ℕ) :
    (oneT (b := b)).subst τ = oneT := by
  simp only [oneT_eq_func, Term.subst]; congr 1; funext i; exact Fin.elim0 i

private theorem subst_addT_local {b : Bool} (t₁ t₂ : (tacLang b).Term ℕ)
    (τ : ℕ → (tacLang b).Term ℕ) :
    (addT t₁ t₂).subst τ = addT (t₁.subst τ) (t₂.subst τ) := by
  simp only [addT_eq_func, Term.subst]; congr 1; funext i; fin_cases i <;> rfl

private theorem subst_subT_local {b : Bool} (t₁ t₂ : (tacLang b).Term ℕ)
    (τ : ℕ → (tacLang b).Term ℕ) :
    (subT t₁ t₂).subst τ = subT (t₁.subst τ) (t₂.subst τ) := by
  simp only [subT_eq_func, Term.subst]; congr 1; funext i; fin_cases i <;> rfl

private theorem subst_div2T_local {b : Bool} (t : (tacLang b).Term ℕ)
    (τ : ℕ → (tacLang b).Term ℕ) :
    (div2T t).subst τ = div2T (t.subst τ) := by
  simp only [div2T_eq_func, Term.subst]; congr 1; funext i; fin_cases i; rfl

private theorem subst_lenT_local {b : Bool} (t : (tacLang b).Term ℕ)
    (τ : ℕ → (tacLang b).Term ℕ) :
    (lenT t).subst τ = lenT (t.subst τ) := by
  simp only [lenT_eq_func, Term.subst]; congr 1; funext i; fin_cases i; rfl

private theorem subst_mspT_local {b : Bool} (t₁ t₂ : (tacLang b).Term ℕ)
    (τ : ℕ → (tacLang b).Term ℕ) :
    (mspT t₁ t₂).subst τ = mspT (t₁.subst τ) (t₂.subst τ) := by
  simp only [mspT_eq_func, Term.subst]; congr 1; funext i; fin_cases i <;> rfl

namespace Derives

variable {T : TheorySpec}

theorem weakL_list {Γ Δ} (Γ' : List ((tacLang T.hasCmod).Formula ℕ))
    (h : Derives T Γ Δ) : Derives T (Γ' ++ Γ) Δ := by
  induction Γ' with
  | nil => exact h
  | cons φ Γ' ih => exact .weakL φ ih

theorem weakR_list {Γ Δ} (Δ' : List ((tacLang T.hasCmod).Formula ℕ))
    (h : Derives T Γ Δ) : Derives T Γ (Δ' ++ Δ) := by
  induction Δ' with
  | nil => exact h
  | cons φ Δ' ih => exact .weakR φ ih

private theorem weakL_subset_aux {Γ₁ Γ₀ Γ₂ Δ} (hsub : ∀ φ ∈ Γ₁, φ ∈ Γ₂)
    (h : Derives T (Γ₁ ++ Γ₀) Δ) : Derives T (Γ₂ ++ Γ₀) Δ := by
  induction Γ₁ generalizing Γ₀ with
  | nil => exact weakL_list Γ₂ h
  | cons φ Γ₁ ih =>
    have hφ : φ ∈ Γ₂ := hsub φ List.mem_cons_self
    obtain ⟨Γ₂', hperm⟩ := exists_perm_cons_of_mem hφ
    have h1 : Derives T (Γ₁ ++ (φ :: Γ₀)) Δ :=
      .permL List.perm_middle.symm h
    have h2 : Derives T (Γ₂ ++ (φ :: Γ₀)) Δ :=
      ih (fun ψ hψ => hsub ψ (List.mem_cons_of_mem _ hψ)) h1
    have h3 : Derives T (φ :: φ :: (Γ₂' ++ Γ₀)) Δ := by
      have hp1 : (Γ₂ ++ φ :: Γ₀).Perm (φ :: (Γ₂' ++ φ :: Γ₀)) :=
        hperm.append_right (φ :: Γ₀)
      have hp2 : (Γ₂' ++ φ :: Γ₀).Perm (φ :: (Γ₂' ++ Γ₀)) := List.perm_middle
      exact .permL (hp1.trans (List.Perm.cons φ hp2)) h2
    exact .permL (hperm.symm.append_right Γ₀) (.contrL φ h3)

theorem weakL_subset {Γ₁ Γ₂ Δ} (hsub : ∀ φ ∈ Γ₁, φ ∈ Γ₂) (h : Derives T Γ₁ Δ) :
    Derives T Γ₂ Δ := by
  simpa using weakL_subset_aux (Γ₀ := []) hsub (by simpa using h)

private theorem weakR_subset_aux {Γ Δ₁ Δ₀ Δ₂} (hsub : ∀ φ ∈ Δ₁, φ ∈ Δ₂)
    (h : Derives T Γ (Δ₁ ++ Δ₀)) : Derives T Γ (Δ₂ ++ Δ₀) := by
  induction Δ₁ generalizing Δ₀ with
  | nil => exact weakR_list Δ₂ h
  | cons φ Δ₁ ih =>
    have hφ : φ ∈ Δ₂ := hsub φ List.mem_cons_self
    obtain ⟨Δ₂', hperm⟩ := exists_perm_cons_of_mem hφ
    have h1 : Derives T Γ (Δ₁ ++ (φ :: Δ₀)) :=
      .permR List.perm_middle.symm h
    have h2 : Derives T Γ (Δ₂ ++ (φ :: Δ₀)) :=
      ih (fun ψ hψ => hsub ψ (List.mem_cons_of_mem _ hψ)) h1
    have h3 : Derives T Γ (φ :: φ :: (Δ₂' ++ Δ₀)) := by
      have hp1 : (Δ₂ ++ φ :: Δ₀).Perm (φ :: (Δ₂' ++ φ :: Δ₀)) :=
        hperm.append_right (φ :: Δ₀)
      have hp2 : (Δ₂' ++ φ :: Δ₀).Perm (φ :: (Δ₂' ++ Δ₀)) := List.perm_middle
      exact .permR (hp1.trans (List.Perm.cons φ hp2)) h2
    exact .permR (hperm.symm.append_right Δ₀) (.contrR φ h3)

theorem weakR_subset {Γ Δ₁ Δ₂} (hsub : ∀ φ ∈ Δ₁, φ ∈ Δ₂) (h : Derives T Γ Δ₁) :
    Derives T Γ Δ₂ := by
  simpa using weakR_subset_aux (Δ₀ := []) hsub (by simpa using h)

theorem of_mem {Γ Δ} {φ} (hL : φ ∈ Γ) (hR : φ ∈ Δ) : Derives T Γ Δ :=
  (Derives.id φ).weakL_subset (by simp [hL]) |>.weakR_subset (by simp [hR])

theorem botL_gen {Γ Δ} (h : (⊥ : (tacLang T.hasCmod).Formula ℕ) ∈ Γ) : Derives T Γ Δ :=
  Derives.botL.weakL_subset (by simp [h]) |>.weakR_subset (by simp)

theorem topR {Γ Δ} : Derives T Γ ((⊤ : (tacLang T.hasCmod).Formula ℕ) :: Δ) :=
  .impR ⊥ ⊥ (botL_gen List.mem_cons_self)

theorem notL {Γ Δ} {φ} (h : Derives T Γ (φ :: Δ)) : Derives T (φ.not :: Γ) Δ :=
  .impL φ ⊥ h (botL_gen List.mem_cons_self)

theorem notR {Γ Δ} {φ} (h : Derives T (φ :: Γ) Δ) : Derives T Γ (φ.not :: Δ) :=
  .impR φ ⊥ (.weakR ⊥ h)

theorem dne {Γ Δ} {φ} (h : Derives T Γ (φ.not.not :: Δ)) : Derives T Γ (φ :: Δ) :=
  .cut φ.not.not (h.weakR_subset (by intro ψ hψ; simp at hψ ⊢; tauto))
    (notL (notR (of_mem List.mem_cons_self List.mem_cons_self)))

theorem andL {Γ Δ} {φ ψ} (h : Derives T (φ :: ψ :: Γ) Δ) : Derives T (φ ⊓ ψ :: Γ) Δ :=
  notL (.impR φ ψ.not (notR (.permL (List.Perm.swap ψ φ Γ) h)))

theorem andR {Γ Δ} {φ ψ} (h1 : Derives T Γ (φ :: Δ)) (h2 : Derives T Γ (ψ :: Δ)) :
    Derives T Γ (φ ⊓ ψ :: Δ) :=
  notR (.impL φ ψ.not h1 (notL h2))

theorem orL {Γ Δ} {φ ψ} (h1 : Derives T (φ :: Γ) Δ) (h2 : Derives T (ψ :: Γ) Δ) :
    Derives T (φ ⊔ ψ :: Γ) Δ :=
  .impL φ.not ψ (notR h1) h2

theorem orR {Γ Δ} {φ ψ} (h : Derives T Γ (φ :: ψ :: Δ)) : Derives T Γ (φ ⊔ ψ :: Δ) :=
  .impR φ.not ψ (notL h)

theorem orR1 {Γ Δ} {φ ψ} (h : Derives T Γ (φ :: Δ)) : Derives T Γ (φ ⊔ ψ :: Δ) :=
  orR (.permR (List.Perm.swap φ ψ Δ) (.weakR ψ h))

theorem orR2 {Γ Δ} {φ ψ} (h : Derives T Γ (ψ :: Δ)) : Derives T Γ (φ ⊔ ψ :: Δ) :=
  orR (.weakR φ h)

theorem iffL1 {Γ Δ} {φ ψ} (h1 : Derives T Γ (φ :: Δ)) (h2 : Derives T (ψ :: Γ) Δ) :
    Derives T (φ.iff ψ :: Γ) Δ :=
  andL (.permL (List.Perm.swap (φ.imp ψ) (ψ.imp φ) Γ)
    (.weakL (ψ.imp φ) (.impL φ ψ h1 h2)))

theorem iffL2 {Γ Δ} {φ ψ} (h1 : Derives T Γ (ψ :: Δ)) (h2 : Derives T (φ :: Γ) Δ) :
    Derives T (φ.iff ψ :: Γ) Δ :=
  andL (.weakL (φ.imp ψ) (.impL ψ φ h1 h2))

theorem iffR {Γ Δ} {φ ψ} (h1 : Derives T (φ :: Γ) (ψ :: Δ)) (h2 : Derives T (ψ :: Γ) (φ :: Δ)) :
    Derives T Γ (φ.iff ψ :: Δ) :=
  andR (.impR φ ψ h1) (.impR ψ φ h2)

theorem exR {Γ Δ} (x : ℕ) (t : (tacLang T.hasCmod).Term ℕ) (φ : (tacLang T.hasCmod).Formula ℕ)
    (h : Derives T Γ (subst1 x t φ :: Δ)) : Derives T Γ (exVar x φ :: Δ) := by
  have heq : exVar x φ = (allVar x φ.not).not := rfl
  rw [heq]
  exact notR (.allL x t φ.not (notL h))

theorem exL {Γ Δ} (x a : ℕ) (φ : (tacLang T.hasCmod).Formula ℕ)
    (hΓ : FreshForList a Γ) (hΔ : FreshForList a Δ) (hφ : a ∉ (exVar x φ).freeVarFinset)
    (h : Derives T (subst1 x (varT a) φ :: Γ) Δ) : Derives T (exVar x φ :: Γ) Δ := by
  have heq : exVar x φ = (allVar x φ.not).not := rfl
  have hφ' : a ∉ (allVar x φ.not).freeVarFinset := by
    simpa [exVar_eq_ex, allVar_eq_all, BoundedFormula.ex, BoundedFormula.not,
      BoundedFormula.freeVarFinset,
      bindVar_eq_relabel, BoundedFormula.relabel_imp, BoundedFormula.relabel,
        BoundedFormula.mapTermRel]
      using hφ
  rw [heq]
  exact notL (.allR x a φ.not hΓ hΔ hφ' (notR h))

theorem cut_ax {Γ Δ} {φ} (hax : Derives T [] [φ]) (h : Derives T (φ :: Γ) Δ) : Derives T Γ Δ :=
  .cut φ (hax.weakL_subset (by simp) |>.weakR_subset (by simp)) h

theorem mp {Γ Δ} {φ ψ} (himp : Derives T Γ (φ.imp ψ :: Δ)) (hφ : Derives T Γ (φ :: Δ)) :
    Derives T Γ (ψ :: Δ) :=
  .cut (φ.imp ψ) (himp.weakR_subset (by intro x hx; simp at hx ⊢; tauto))
    (.impL φ ψ (hφ.weakR_subset (by intro x hx; simp at hx ⊢; tauto))
      (of_mem List.mem_cons_self List.mem_cons_self))

theorem eqSymm {Γ Δ} (t₁ t₂ : (tacLang T.hasCmod).Term ℕ) :
    Derives T (eqF t₁ t₂ :: Γ) (eqF t₂ t₁ :: Δ) := by
  let x := max (t₁.varFinset.sup _root_.id + 1) (t₂.varFinset.sup _root_.id + 1)
  have hx1 : x ∉ t₁.varFinset := fun h => by
    have hle : x ≤ t₁.varFinset.sup _root_.id := Finset.le_sup (f := _root_.id) h
    omega
  have ht1_fix : ∀ s : (tacLang T.hasCmod).Term ℕ,
      t₁.subst (fun y => if y = x then s else Term.var y) = t₁ := fun s => by
    have h' := term_subst_congr (t := t₁) (σ₁ := fun y => if y = x then s else Term.var y)
      (σ₂ := Term.var) (fun y hy => by have hyx : y ≠ x := fun h => hx1 (h ▸ hy); simp [hyx])
    rw [h']; clear h' hx1
    induction t₁ with
    | var _ => rfl
    | func _ _ ih => simp only [Term.subst]; congr 1; funext i; exact ih i
  have hsub1 : subst1 x t₁ (eqF (varT x) t₁) = eqF t₁ t₁ := by
    change (eqF (varT x) t₁).subst _ = _
    rw [subst_eqF_local, ht1_fix]; simp [Term.subst]
  have hsub2 : subst1 x t₂ (eqF (varT x) t₁) = eqF t₂ t₁ := by
    change (eqF (varT x) t₁).subst _ = _
    rw [subst_eqF_local, ht1_fix]; simp [Term.subst]
  have heq := Derives.eqSubst (T := T) x t₁ t₂ (eqF (varT x) t₁)
  rw [hsub1, hsub2] at heq
  exact cut_ax (Derives.eqRefl t₁)
    (heq.weakL_subset (by intro ψ hψ; simp at hψ ⊢; tauto)
      |>.weakR_subset (by intro ψ hψ; simp at hψ ⊢; tauto))

theorem finOrR {Γ Δ} {k : ℕ} {f : Fin k → (tacLang T.hasCmod).Formula ℕ} (i : Fin k)
    (h : Derives T Γ (f i :: Δ)) :
    Derives T Γ (Papers.arxiv_2605_23805.finOr k f :: Δ) := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i h
    · intro hlast; exact orR2 hlast
    · intro hj; exact orR1 (ih j hj)

theorem finOrL {Γ Δ} {k : ℕ} {f : Fin k → (tacLang T.hasCmod).Formula ℕ}
    (h : ∀ i : Fin k, Derives T (f i :: Γ) Δ) :
    Derives T (Papers.arxiv_2605_23805.finOr k f :: Γ) Δ := by
  induction k with
  | zero => exact botL_gen List.mem_cons_self
  | succ k ih => exact orL (ih fun i => h i.castSucc) (h (Fin.last k))

/-- Conjunction of a list of formulas. -/
def listAnd {L : FirstOrder.Language} : List (L.Formula ℕ) → L.Formula ℕ
  | [] => ⊤
  | φ :: Γ => φ ⊓ listAnd Γ

/-- Disjunction of a list of formulas. -/
def listOr {L : FirstOrder.Language} : List (L.Formula ℕ) → L.Formula ℕ
  | [] => ⊥
  | φ :: Δ => φ ⊔ listOr Δ

private theorem listAnd_subst {L : FirstOrder.Language} (Γ : List (L.Formula ℕ))
    (σ : ℕ → L.Term ℕ) : (listAnd Γ).subst σ = listAnd (Γ.map (·.subst σ)) := by
  induction Γ with
  | nil => rfl
  | cons φ Γ ih =>
    change φ.subst σ ⊓ (listAnd Γ).subst σ = φ.subst σ ⊓ listAnd (Γ.map (·.subst σ))
    rw [ih]

private theorem listOr_subst {L : FirstOrder.Language} (Δ : List (L.Formula ℕ))
    (σ : ℕ → L.Term ℕ) : (listOr Δ).subst σ = listOr (Δ.map (·.subst σ)) := by
  induction Δ with
  | nil => rfl
  | cons φ Δ ih =>
    change φ.subst σ ⊔ (listOr Δ).subst σ = φ.subst σ ⊔ listOr (Δ.map (·.subst σ))
    rw [ih]

private theorem derives_listAnd_left {Γ' Γ₀ Δ : List ((tacLang T.hasCmod).Formula ℕ)}
    (h : Derives T (Γ' ++ Γ₀) Δ) : Derives T (listAnd Γ' :: Γ₀) Δ := by
  induction Γ' generalizing Γ₀ with
  | nil => exact .weakL ⊤ h
  | cons φ Γ' ih =>
    exact andL (.permL (List.Perm.swap φ (listAnd Γ') Γ₀)
      (ih (.permL List.perm_middle.symm h)))

private theorem derives_listOr_right {Δ' Γ Δ₀ : List ((tacLang T.hasCmod).Formula ℕ)}
    (h : Derives T Γ (Δ' ++ Δ₀)) : Derives T Γ (listOr Δ' :: Δ₀) := by
  induction Δ' generalizing Δ₀ with
  | nil => exact .weakR ⊥ h
  | cons φ Δ' ih =>
    exact orR (.permR (List.Perm.swap φ (listOr Δ') Δ₀)
      (ih (.permR List.perm_middle.symm h)))

private theorem derives_listAnd_self (Γ : List ((tacLang T.hasCmod).Formula ℕ)) :
    Derives T Γ [listAnd Γ] := by
  induction Γ with
  | nil => exact topR
  | cons φ Γ ih =>
    exact andR (of_mem List.mem_cons_self List.mem_cons_self) (.weakL φ ih)

private theorem derives_listOr_self (Δ : List ((tacLang T.hasCmod).Formula ℕ)) :
    Derives T [listOr Δ] Δ := by
  induction Δ with
  | nil => exact botL
  | cons φ Δ ih =>
    exact orL (of_mem List.mem_cons_self List.mem_cons_self) (.weakR φ ih)

theorem derives_listAnd_imp_listOr {Γ Δ : List ((tacLang T.hasCmod).Formula ℕ)}
    (h : Derives T Γ Δ) : Derives T [] [(listAnd Γ).imp (listOr Δ)] := by
  have h1 : Derives T Γ [listOr Δ] := by
    simpa using derives_listOr_right (Δ₀ := []) (by simpa using h)
  exact .impR _ _ (by simpa using derives_listAnd_left (Γ₀ := []) (by simpa using h1))

theorem derives_of_listAnd_imp_listOr {Γ Δ : List ((tacLang T.hasCmod).Formula ℕ)}
    (h : Derives T [] [(listAnd Γ).imp (listOr Δ)]) : Derives T Γ Δ :=
  .cut (listOr Δ)
    (mp (φ := listAnd Γ)
      (h.weakL_subset (Γ₂ := Γ) (by simp) |>.weakR_subset (by simp))
      ((derives_listAnd_self Γ).weakR_subset (by simp)))
    ((derives_listOr_self Δ).weakL_subset (Γ₂ := listOr Δ :: Γ) (by simp))

/-- Single-variable term substitution is admissible in `LK` via `∀R`, `∀L`, and `cut`. -/
theorem subst1 {Γ Δ : List ((tacLang T.hasCmod).Formula ℕ)} (x : ℕ)
    (s : (tacLang T.hasCmod).Term ℕ) (h : Derives T Γ Δ) :
    Derives T (Γ.map (Papers.arxiv_2605_23805.subst1 x s))
      (Δ.map (Papers.arxiv_2605_23805.subst1 x s)) := by
  let ψ := (listAnd Γ).imp (listOr Δ)
  have h1 : Derives T [] [ψ] := derives_listAnd_imp_listOr h
  have hself : Papers.arxiv_2605_23805.subst1 x (varT x) ψ = ψ := by
    change ψ.subst (fun y => if y = x then Term.var x else Term.var y) = ψ
    have hfn : (fun y => if y = x then (Term.var x : (tacLang T.hasCmod).Term ℕ) else Term.var y) =
        Term.var := by
      funext y; by_cases hy : y = x <;> simp [hy]
    rw [hfn, formula_subst_var]
  have h2 : Derives T [] [allVar x ψ] :=
    .allR x x ψ (fun _ hm => nomatch hm) (fun _ hm => nomatch hm)
      (not_mem_freeVarFinset_allVar x ψ) (by rwa [hself])
  have h3 : Derives T [] [Papers.arxiv_2605_23805.subst1 x s ψ] :=
    .cut (allVar x ψ) (h2.weakR_subset (by simp)) (.allL x s ψ (.id _))
  have h4 : Papers.arxiv_2605_23805.subst1 x s ψ =
      (listAnd (Γ.map (Papers.arxiv_2605_23805.subst1 x s))).imp
        (listOr (Δ.map (Papers.arxiv_2605_23805.subst1 x s))) := by
    change ((listAnd Γ).subst _).imp ((listOr Δ).subst _) = _
    rw [listAnd_subst, listOr_subst]; rfl
  rw [h4] at h3
  exact derives_of_listAnd_imp_listOr h3

/-- Simultaneous term substitution is admissible in `Derives T` via two-pass `subst1`. -/
theorem subst {Γ Δ : List ((tacLang T.hasCmod).Formula ℕ)}
    (σ : ℕ → (tacLang T.hasCmod).Term ℕ) (h : Derives T Γ Δ) :
    Derives T (Γ.map (·.subst σ)) (Δ.map (·.subst σ)) := by
  let fvList : List ((tacLang T.hasCmod).Formula ℕ) → Finset ℕ :=
    List.foldr (fun φ acc => φ.freeVarFinset ∪ acc) ∅
  have hfv_mem : ∀ (L : List ((tacLang T.hasCmod).Formula ℕ)) (φ : (tacLang T.hasCmod).Formula ℕ),
      φ ∈ L → φ.freeVarFinset ⊆ fvList L := by
    intro L φ hφ v hv
    induction L with
    | nil => cases hφ
    | cons hd tl ih =>
      rcases List.mem_cons.mp hφ with rfl | htl
      · exact Finset.mem_union_left _ hv
      · exact Finset.mem_union_right _ (ih htl)
  let S : Finset ℕ := fvList Γ ∪ fvList Δ
  have hmemΓ : ∀ φ ∈ Γ, φ.freeVarFinset ⊆ S := fun φ hφ =>
    (hfv_mem Γ φ hφ).trans Finset.subset_union_left
  have hmemΔ : ∀ φ ∈ Δ, φ.freeVarFinset ⊆ S := fun φ hφ =>
    (hfv_mem Δ φ hφ).trans Finset.subset_union_right
  let base : ℕ := (S ∪ S.biUnion (fun v => (σ v).varFinset)).sup _root_.id + 1
  have hbase_gt_S : ∀ v ∈ S, v < base := fun v hv => by
    have : v ≤ (S ∪ S.biUnion (fun w => (σ w).varFinset)).sup _root_.id :=
      Finset.le_sup (f := _root_.id) (Finset.mem_union_left _ hv)
    omega
  have hbase_gt_σ : ∀ v ∈ S, ∀ u ∈ (σ v).varFinset, u < base := fun v hv u hu => by
    have : u ≤ (S ∪ S.biUnion (fun w => (σ w).varFinset)).sup _root_.id :=
      Finset.le_sup (f := _root_.id) (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨v, hv, hu⟩))
    omega
  -- Apply a list of single substitutions sequentially.
  have applyList : ∀ (pairs : List (ℕ × (tacLang T.hasCmod).Term ℕ)) {Γ₀ Δ₀},
      Derives T Γ₀ Δ₀ →
      Derives T (pairs.foldl (fun acc p => acc.map (Papers.arxiv_2605_23805.subst1 p.1 p.2)) Γ₀)
        (pairs.foldl (fun acc p => acc.map (Papers.arxiv_2605_23805.subst1 p.1 p.2)) Δ₀) := by
    intro pairs
    induction pairs with
    | nil => intro _ _ hd; exact hd
    | cons p ps ih => intro _ _ hd; exact ih (Derives.subst1 p.1 p.2 hd)
  -- Track the action of `foldl subst1` on a single formula.
  have foldl_map : ∀ (pairs : List (ℕ × (tacLang T.hasCmod).Term ℕ))
      (L₀ : List ((tacLang T.hasCmod).Formula ℕ)),
      pairs.foldl (fun acc p => acc.map (Papers.arxiv_2605_23805.subst1 p.1 p.2)) L₀ =
      L₀.map (fun φ => pairs.foldl (fun ψ p => Papers.arxiv_2605_23805.subst1 p.1 p.2 ψ) φ) := by
    intro pairs
    induction pairs with
    | nil => intro L₀; simp
    | cons p ps ih => intro L₀; simp only [List.foldl_cons, ih, List.map_map]; rfl
  -- Pass 1: rename every `v ∈ S.toList` to `base + v`; Pass 2: replace `base + v` with `σ v`.
  let vs := S.toList
  let pass1 : List (ℕ × (tacLang T.hasCmod).Term ℕ) := vs.map (fun v => (v, varT (base + v)))
  let pass2 : List (ℕ × (tacLang T.hasCmod).Term ℕ) := vs.map (fun v => (base + v, σ v))
  have hpass1_term : ∀ (l : List ℕ) (x : ℕ), l.Nodup → (∀ v ∈ l, v < base) →
      (l.map (fun v => (v, (varT (base + v) : (tacLang T.hasCmod).Term ℕ)))).foldl
        (fun (t : (tacLang T.hasCmod).Term ℕ) p => substTerm1 p.1 p.2 t) (varT x) =
      if x ∈ l then varT (base + x) else varT x := by
    intro l
    induction l with
    | nil => intro x _ _; simp
    | cons v vs ih =>
      intro x hnd hlt
      rw [List.nodup_cons] at hnd
      rw [List.map_cons, List.foldl_cons]
      have hst : substTerm1 v (varT (base + v) : (tacLang T.hasCmod).Term ℕ) (varT x) =
          if x = v then varT (base + v) else varT x := by simp [substTerm1_eq_subst, Term.subst]
      rw [hst]
      by_cases hxv : x = v
      · subst hxv
        have hgt : ∀ w ∈ vs, w ≠ base + x := fun w hw => by
          have := hlt w (List.mem_cons_of_mem _ hw); omega
        have hstay : ∀ (l' : List ℕ), (∀ w ∈ l', w ≠ base + x) →
            (l'.map (fun w => (w, (varT (base + w) : (tacLang T.hasCmod).Term ℕ)))).foldl
              (fun (t : (tacLang T.hasCmod).Term ℕ) p => substTerm1 p.1 p.2 t) (varT (base + x)) =
            varT (base + x) := by
          intro l' hl'
          induction l' with
          | nil => rfl
          | cons w ws ihw =>
            rw [List.map_cons, List.foldl_cons]
            have hne : base + x ≠ w := (hl' w List.mem_cons_self).symm
            have h1 : substTerm1 w (varT (base + w) : (tacLang T.hasCmod).Term ℕ)
                (varT (base + x)) = varT (base + x) := by
                  simp [substTerm1_eq_subst, Term.subst, hne]
            rw [h1]
            exact ihw fun u hu => hl' u (List.mem_cons_of_mem _ hu)
        rw [ite_eq_left rfl, hstay vs hgt, ite_eq_left List.mem_cons_self]
      · rw [ite_eq_right hxv,
          ih x hnd.2 (fun w hw => hlt w (List.mem_cons_of_mem _ hw))]
        simp [hxv]
  have hpass2_term : ∀ (l : List ℕ) (x : ℕ), l.Nodup →
      (∀ w ∈ l, ∀ u ∈ (σ w).varFinset, u < base) →
      (l.map (fun v => (base + v, σ v))).foldl
        (fun (t : (tacLang T.hasCmod).Term ℕ) p => substTerm1 p.1 p.2 t) (varT (base + x)) =
      if x ∈ l then σ x else varT (base + x) := by
    intro l
    induction l with
    | nil => intro x _ _; simp
    | cons v vs ih =>
      intro x hnd hlt
      rw [List.nodup_cons] at hnd
      rw [List.map_cons, List.foldl_cons]
      have hst : substTerm1 (base + v) (σ v) (varT (base + x)) =
          if base + x = base + v then σ v else varT (base + x) := by
            simp [substTerm1_eq_subst, Term.subst]
      rw [hst]
      by_cases hxv : x = v
      · subst hxv
        have hstay : ∀ (l' : List ℕ) (u : (tacLang T.hasCmod).Term ℕ),
            (∀ z ∈ u.varFinset, z < base) →
            (l'.map (fun w => (base + w, σ w))).foldl
              (fun (t : (tacLang T.hasCmod).Term ℕ) p => substTerm1 p.1 p.2 t) u = u := by
          intro l'
          induction l' with
          | nil => intro u _; rfl
          | cons w ws ihw =>
            intro u hu
            rw [List.map_cons, List.foldl_cons]
            have h1 : substTerm1 (base + w) (σ w) u = u := by
              rw [substTerm1_eq_subst]
              have h2 := term_subst_congr (t := u)
                (σ₁ := fun y => if y = base + w then σ w else Term.var y)
                (σ₂ := Term.var) (fun z hz => by
                  have := hu z hz
                  have hne : z ≠ base + w := by omega
                  simp [hne])
              rw [h2]
              clear h2 hu
              induction u with
              | var y => rfl
              | func f ts ihu => simp only [Term.subst]; congr 1; funext i; exact ihu i
            rw [h1]; exact ihw u hu
        rw [ite_eq_left rfl,
          hstay vs (σ x) (hlt x List.mem_cons_self),
          ite_eq_left List.mem_cons_self]
      · have hne : base + x ≠ base + v := by omega
        rw [ite_eq_right hne,
          ih x hnd.2 (fun w hw => hlt w (List.mem_cons_of_mem _ hw))]
        simp [hxv]
  have foldl_formula : ∀ (pairs : List (ℕ × (tacLang T.hasCmod).Term ℕ))
      (φ : (tacLang T.hasCmod).Formula ℕ),
      pairs.foldl (fun ψ p => Papers.arxiv_2605_23805.subst1 p.1 p.2 ψ) φ =
      φ.subst (fun x => pairs.foldl (fun t p => substTerm1 p.1 p.2 t) (varT x)) := by
    intro pairs
    induction pairs using List.reverseRecOn with
    | nil => intro φ; simpa using (formula_subst_var φ).symm
    | append_singleton ps p ih =>
      intro φ
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
      change (φ.subst _).subst _ = _
      rw [formula_subst_subst]; rfl
  have hboth : ∀ (φ : (tacLang T.hasCmod).Formula ℕ), φ.freeVarFinset ⊆ S →
      (pass1 ++ pass2).foldl (fun ψ p => Papers.arxiv_2605_23805.subst1 p.1 p.2 ψ) φ =
      φ.subst σ := by
    intro φ hφ
    rw [foldl_formula]
    refine formula_subst_congr fun x hx => ?_
    have hxS : x ∈ S := hφ hx
    have hxvs : x ∈ vs := Finset.mem_toList.mpr hxS
    rw [List.foldl_append, hpass1_term vs x (Finset.nodup_toList S)
      (fun v hv => hbase_gt_S v (Finset.mem_toList.mp hv)),
      ite_eq_left hxvs,
      hpass2_term vs x (Finset.nodup_toList S)
        (fun w hw => hbase_gt_σ w (Finset.mem_toList.mp hw)),
      ite_eq_left hxvs]
  have hder := applyList (pass1 ++ pass2) h
  rw [foldl_map, foldl_map] at hder
  have hΓeq : Γ.map (fun φ => (pass1 ++ pass2).foldl
      (fun ψ p => Papers.arxiv_2605_23805.subst1 p.1 p.2 ψ) φ) = Γ.map (·.subst σ) :=
    List.map_congr_left fun φ hφ => hboth φ (hmemΓ φ hφ)
  have hΔeq : Δ.map (fun φ => (pass1 ++ pass2).foldl
      (fun ψ p => Papers.arxiv_2605_23805.subst1 p.1 p.2 ψ) φ) = Δ.map (·.subst σ) :=
    List.map_congr_left fun φ hφ => hboth φ (hmemΔ φ hφ)
  rwa [hΓeq, hΔeq] at hder

end Derives

/-- Simultaneous term substitution preserves `IsEsb T`. -/
theorem IsEsb.subst {T : TheorySpec} {φ : (tacLang T.hasCmod).Formula ℕ}
    (h : IsEsb T φ) (σ : ℕ → (tacLang T.hasCmod).Term ℕ) : IsEsb T (φ.subst σ) := by
  have exists_fresh : ∀ (S : Finset ℕ) (τ : ℕ → (tacLang T.hasCmod).Term ℕ),
      ∃ w : ℕ, (∀ y ∈ S, w ∉ (τ y).varFinset) ∧ w ∉ S := fun S τ => by
    let U : Finset ℕ := S ∪ S.biUnion (fun y => (τ y).varFinset)
    refine ⟨U.sup _root_.id + 1, fun y hy hmem => ?_, fun hmem => ?_⟩
    · have hle : U.sup _root_.id + 1 ≤ U.sup _root_.id := Finset.le_sup (f := _root_.id)
        (Finset.mem_union_right S
          (Finset.mem_biUnion (s := S) (t := fun y => (τ y).varFinset).mpr ⟨y, hy, hmem⟩))
      omega
    · have hle : U.sup _root_.id + 1 ≤ U.sup _root_.id :=
        Finset.le_sup (f := _root_.id) (Finset.mem_union_left _ hmem)
      omega
  have hsub_u : ∀ (u : (tacLang T.hasCmod).Term ℕ),
      (u.relabel (Sum.inl : ℕ → ℕ ⊕ Fin 0)).varFinsetLeft ⊆ u.varFinset := by
    intro u
    induction u with
    | var v => simp [Term.relabel, Term.varFinsetLeft, Term.varFinset]
    | func f us ih =>
      intro v hv
      simp only [Term.relabel, Term.varFinsetLeft, Term.varFinset, Finset.mem_biUnion,
        Finset.mem_univ, true_and] at hv ⊢
      obtain ⟨i, hi⟩ := hv; exact ⟨i, ih i hi⟩
  have hsub_eq := subst_eqF_local (b := T.hasCmod)
  have hsub_le := subst_leF_local (b := T.hasCmod)
  have hsub_lenT := subst_lenT_local (b := T.hasCmod)
  have hvar_lenT : ∀ (t : (tacLang T.hasCmod).Term ℕ), (lenT t).varFinset = t.varFinset :=
    fun t => by ext z; simp [Term.varFinset]
  have hsub_bdEx : ∀ (x x' : ℕ) (s : (tacLang T.hasCmod).Term ℕ)
      (ψ : (tacLang T.hasCmod).Formula ℕ) (τ : ℕ → (tacLang T.hasCmod).Term ℕ),
      x ∉ s.varFinset →
      (∀ y ∈ s.varFinset, x' ∉ (τ y).varFinset) →
      (∀ y ∈ ψ.freeVarFinset.erase x, x' ∉ (τ y).varFinset) →
      (bdEx x s ψ).subst τ =
        bdEx x' (s.subst τ) (ψ.subst (Function.update τ x (varT x'))) := by
    intro x x' s ψ τ hxs hxs' hxψ'
    have hfv : ∀ y ∈ (leF (varT x) s ⊓ ψ).freeVarFinset.erase x, x' ∉ (τ y).varFinset := by
      intro y hy
      rw [Finset.mem_erase, freeVarFinset_inf, Finset.mem_union] at hy
      rcases hy.2 with hle | hψm
      · simp only [leF_eq_rel, Relations.formula, Relations.boundedFormula,
        BoundedFormula.freeVarFinset,
          Finset.mem_biUnion, Finset.mem_univ, true_and] at hle
        obtain ⟨i, hi⟩ := hle
        fin_cases i
        · change y ∈ (Term.relabel Sum.inl (varT x)).varFinsetLeft at hi
          simp only [Term.relabel, Term.varFinsetLeft, Finset.mem_singleton] at hi
          exact absurd hi hy.1
        · exact hxs' y (hsub_u s hi)
      · exact hxψ' y (Finset.mem_erase.mpr ⟨hy.1, hψm⟩)
    rw [bdEx_eq_exVar, exVar_subst x x' _ τ hfv]
    change exVar x' ((leF (varT x) s).subst (Function.update τ x (varT x')) ⊓
      ψ.subst (Function.update τ x (varT x'))) = _
    rw [hsub_le]
    have hvar : (varT x).subst (Function.update τ x (varT x')) = varT x' := by
      simp [Term.subst, Function.update]
    have hs_eq : s.subst (Function.update τ x (varT x')) = s.subst τ :=
      term_subst_congr fun y hy => by
        have hyx : y ≠ x := fun h => hxs (h ▸ hy)
        simp [Function.update, hyx]
    rw [hvar, hs_eq]; rfl
  have hsub_bdAll : ∀ (x x' : ℕ) (s : (tacLang T.hasCmod).Term ℕ)
      (ψ : (tacLang T.hasCmod).Formula ℕ) (τ : ℕ → (tacLang T.hasCmod).Term ℕ),
      x ∉ s.varFinset →
      (∀ y ∈ s.varFinset, x' ∉ (τ y).varFinset) →
      (∀ y ∈ ψ.freeVarFinset.erase x, x' ∉ (τ y).varFinset) →
      (bdAll x s ψ).subst τ =
        bdAll x' (s.subst τ) (ψ.subst (Function.update τ x (varT x'))) := by
    intro x x' s ψ τ hxs hxs' hxψ'
    have hfv : ∀ y ∈ ((leF (varT x) s).imp ψ).freeVarFinset.erase x, x' ∉ (τ y).varFinset := by
      intro y hy
      rw [Finset.mem_erase] at hy
      have h2 := hy.2
      simp only [BoundedFormula.freeVarFinset, Finset.mem_union] at h2
      rcases h2 with hle | hψm
      · simp only [leF_eq_rel, Relations.formula, Relations.boundedFormula,
        BoundedFormula.freeVarFinset,
          Finset.mem_biUnion, Finset.mem_univ, true_and] at hle
        obtain ⟨i, hi⟩ := hle
        fin_cases i
        · change y ∈ (Term.relabel Sum.inl (varT x)).varFinsetLeft at hi
          simp only [Term.relabel, Term.varFinsetLeft, Finset.mem_singleton] at hi
          exact absurd hi hy.1
        · exact hxs' y (hsub_u s hi)
      · exact hxψ' y (Finset.mem_erase.mpr ⟨hy.1, hψm⟩)
    rw [bdAll_eq_allVar, allVar_subst x x' _ τ hfv]
    change allVar x' (((leF (varT x) s).subst (Function.update τ x (varT x'))).imp
      (ψ.subst (Function.update τ x (varT x')))) = _
    rw [hsub_le]
    have hvar : (varT x).subst (Function.update τ x (varT x')) = varT x' := by
      simp [Term.subst, Function.update]
    have hs_eq : s.subst (Function.update τ x (varT x')) = s.subst τ :=
      term_subst_congr fun y hy => by
        have hyx : y ≠ x := fun h => hxs (h ▸ hy)
        simp [Function.update, hyx]
    rw [hvar, hs_eq]; rfl
  have hsub_bdExUnique : ∀ (x x' : ℕ) (s : (tacLang T.hasCmod).Term ℕ)
      (A : (tacLang T.hasCmod).Formula ℕ) (τ : ℕ → (tacLang T.hasCmod).Term ℕ),
      x ∉ s.varFinset →
      (∀ y ∈ s.varFinset, x' ∉ (τ y).varFinset) →
      (∀ y ∈ A.freeVarFinset.erase x, x' ∉ (τ y).varFinset) →
      (bdExUnique x s A).subst τ =
        bdExUnique x' (s.subst τ) (A.subst (Function.update τ x (varT x'))) := by
    intro x x' s A τ hxs hxs' hxA'
    set A' := A.subst (Function.update τ x (varT x'))
    set s' := s.subst τ
    set z := freshVar x s A
    set z' := freshVar x' s' A'
    have hzx : z ≠ x := (freshVar_gt_var x s A).ne'
    have hzs : z ∉ s.varFinset := freshVar_not_mem_term x s A
    have hzA : z ∉ A.freeVarFinset := freshVar_not_mem_formula x s A
    have hz'x' : z' ≠ x' := (freshVar_gt_var x' s' A').ne'
    have hz's' : z' ∉ s'.varFinset := freshVar_not_mem_term x' s' A'
    have hz'A' : z' ∉ A'.freeVarFinset := freshVar_not_mem_formula x' s' A'
    have h1 : (bdEx x s A).subst τ = bdEx x' s' A' := hsub_bdEx x x' s A τ hxs hxs' hxA'
    let body := ((leF (varT x) s ⊓ A) ⊓ (leF (varT z) s ⊓ subst1 x (varT z) A)).imp
      (eqF (varT x) (varT z))
    let body' := ((leF (varT x') s' ⊓ A') ⊓ (leF (varT z') s' ⊓ subst1 x' (varT z') A')).imp
      (eqF (varT x') (varT z'))
    have hfv_body : ∀ y ∈ body.freeVarFinset, y = x ∨ y = z ∨ y ∈ s.varFinset ∨
        y ∈ A.freeVarFinset := by
      intro y hy
      simp only [body, BoundedFormula.freeVarFinset, freeVarFinset_inf, Finset.mem_union] at hy
      have hle_fv : ∀ (u v : (tacLang T.hasCmod).Term ℕ),
          y ∈ (leF u v).freeVarFinset → y ∈ u.varFinset ∨ y ∈ v.varFinset := by
        intro u v h
        simp only [leF_eq_rel, Relations.formula, Relations.boundedFormula,
          BoundedFormula.freeVarFinset,
          Finset.mem_biUnion, Finset.mem_univ, true_and] at h
        obtain ⟨i, hi⟩ := h
        fin_cases i
        · exact Or.inl (hsub_u u hi)
        · exact Or.inr (hsub_u v hi)
      rcases hy with (((h | h) | (h | h)) | h)
      · rcases hle_fv _ _ h with hu | hv
        · simp only [Term.varFinset, Finset.mem_singleton] at hu; exact Or.inl hu
        · exact Or.inr (Or.inr (Or.inl hv))
      · exact Or.inr (Or.inr (Or.inr h))
      · rcases hle_fv _ _ h with hu | hv
        · simp only [Term.varFinset, Finset.mem_singleton] at hu; exact Or.inr (Or.inl hu)
        · exact Or.inr (Or.inr (Or.inl hv))
      · obtain ⟨w, hw, hwy⟩ := Finset.mem_biUnion.mp (freeVarFinset_subst_subset A _ h)
        by_cases hwx : w = x
        · subst hwx; simp only [↓reduceIte, Term.varFinset, Finset.mem_singleton] at hwy
          exact Or.inr (Or.inl hwy)
        · simp only [hwx, ↓reduceIte, Term.varFinset, Finset.mem_singleton] at hwy
          subst hwy; exact Or.inr (Or.inr (Or.inr hw))
      · change y ∈ (Term.relabel Sum.inl (varT x)).varFinsetLeft ∪
            (Term.relabel Sum.inl (varT z)).varFinsetLeft at h
        rw [Finset.mem_union] at h
        rcases h with h1 | h2
        · have h1' := hsub_u (varT x) h1
          simp only [Term.varFinset, Finset.mem_singleton] at h1'; exact Or.inl h1'
        · have h2' := hsub_u (varT z) h2
          simp only [Term.varFinset, Finset.mem_singleton] at h2'; exact Or.inr (Or.inl h2')
    have hfv_outer : ∀ y ∈ (allVar z body).freeVarFinset.erase x, x' ∉ (τ y).varFinset := by
      intro y hy
      rw [Finset.mem_erase] at hy
      have hz_erase := freeVarFinset_allVar_subset z body hy.2
      rw [Finset.mem_erase] at hz_erase
      rcases hfv_body y hz_erase.2 with rfl | rfl | hs | hA
      · exact absurd rfl hy.1
      · exact absurd rfl hz_erase.1
      · exact hxs' y hs
      · exact hxA' y (Finset.mem_erase.mpr ⟨hy.1, hA⟩)
    let τ1 := Function.update τ x (varT x')
    have hfv_inner : ∀ y ∈ body.freeVarFinset.erase z, z' ∉ (τ1 y).varFinset := by
      intro y hy
      rw [Finset.mem_erase] at hy
      rcases hfv_body y hy.2 with rfl | rfl | hs | hA
      · simp only [τ1, Function.update_self, Term.varFinset, Finset.mem_singleton]
        exact hz'x'
      · exact absurd rfl hy.1
      · have hyx : y ≠ x := fun h => hxs (h ▸ hs)
        simp only [τ1, Function.update_of_ne hyx]
        intro hmem
        have hmem_sub : ∀ (u : (tacLang T.hasCmod).Term ℕ),
            y ∈ u.varFinset → z' ∈ (u.subst τ).varFinset := by
          intro u
          induction u with
          | var v =>
            intro hv
            simp only [Term.varFinset, Finset.mem_singleton] at hv
            subst hv; exact hmem
          | func f ts ih =>
            intro hv
            simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and] at hv
            obtain ⟨i, hi⟩ := hv
            simp only [Term.subst, Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]
            exact ⟨i, ih i hi⟩
        exact hz's' (hmem_sub s hs)
      · intro hmem
        have hgen_fv : ∀ {k : ℕ} (ψ : (tacLang T.hasCmod).BoundedFormula ℕ k),
            y ∈ ψ.freeVarFinset → z' ∈ (ψ.subst τ1).freeVarFinset := by
          intro k ψ
          have ht_fv : ∀ {k : ℕ} (u : (tacLang T.hasCmod).Term (ℕ ⊕ Fin k)),
              y ∈ u.varFinsetLeft →
              z' ∈ (u.subst (Sum.elim (Term.relabel Sum.inl ∘ τ1)
                (Term.var ∘ Sum.inr))).varFinsetLeft := by
            intro k u
            have hrel_fv : ∀ (w : (tacLang T.hasCmod).Term ℕ),
                z' ∈ w.varFinset → z' ∈ (w.relabel (Sum.inl : ℕ → ℕ ⊕ Fin k)).varFinsetLeft := by
              intro w
              induction w with
              | var v => simp [Term.varFinset, Term.relabel, Term.varFinsetLeft]
              | func f ws ih =>
                intro hv
                simp only [Term.varFinset, Term.relabel, Term.varFinsetLeft, Finset.mem_biUnion,
                  Finset.mem_univ, true_and] at hv ⊢
                obtain ⟨i, hi⟩ := hv; exact ⟨i, ih i hi⟩
            induction u with
            | var v =>
              cases v with
              | inl w =>
                intro hw
                simp only [Term.varFinsetLeft, Finset.mem_singleton] at hw
                subst hw
                exact hrel_fv (τ1 y) hmem
              | inr j => simp [Term.varFinsetLeft]
            | func f us ih =>
              intro hu
              simp only [Term.varFinsetLeft, Term.subst, Finset.mem_biUnion, Finset.mem_univ,
                true_and] at hu ⊢
              obtain ⟨i, hi⟩ := hu; exact ⟨i, ih i hi⟩
          induction ψ with
          | falsum => simp
          | equal u₁ u₂ =>
            intro hu
            simp only [BoundedFormula.freeVarFinset, BoundedFormula.subst,
              BoundedFormula.mapTermRel, Finset.mem_union] at hu ⊢
            exact hu.imp (ht_fv u₁) (ht_fv u₂)
          | rel R us =>
            intro hu
            simp only [BoundedFormula.freeVarFinset, BoundedFormula.subst,
              BoundedFormula.mapTermRel, Finset.mem_biUnion, Finset.mem_univ, true_and] at hu ⊢
            obtain ⟨i, hi⟩ := hu; exact ⟨i, ht_fv (us i) hi⟩
          | imp ψ₁ ψ₂ ih1 ih2 =>
            intro hu
            simp only [BoundedFormula.freeVarFinset, BoundedFormula.subst,
              BoundedFormula.mapTermRel, Finset.mem_union] at hu ⊢
            exact hu.imp ih1 ih2
          | all ψ ih =>
            simpa only [BoundedFormula.freeVarFinset, BoundedFormula.subst,
              BoundedFormula.mapTermRel, id_eq] using ih
        exact hz'A' (hgen_fv A hA)
    have hall_eq : (allVar x (allVar z body)).subst τ = allVar x' (allVar z' body') := by
      rw [allVar_subst x x' _ τ hfv_outer, allVar_subst z z' body τ1 hfv_inner]
      congr 2
      let τ2 := Function.update τ1 z (varT z')
      have hs2 : s.subst τ2 = s' := term_subst_congr fun y hy => by
        have hyz : y ≠ z := fun h => hzs (h ▸ hy)
        have hyx : y ≠ x := fun h => hxs (h ▸ hy)
        simp [τ2, τ1, Function.update, hyz, hyx]
      have hA2 : A.subst τ2 = A' := by
        change A.subst τ2 = A.subst τ1
        exact formula_subst_congr fun y hy => by
          have hyz : y ≠ z := fun h => hzA (h ▸ hy)
          simp [τ2, hyz]
      have hAz2 : (subst1 x (varT z) A).subst τ2 = subst1 x' (varT z') A' := by
        simp only [subst1, A', formula_subst_subst]
        refine formula_subst_congr fun y hy => ?_
        by_cases hyx : y = x
        · subst hyx; simp [τ2, τ1, Term.subst, Function.update]
        · have hyz : y ≠ z := fun h => hzA (h ▸ hy)
          simp only [ite_eq_right hyx, Term.subst, τ2, τ1,
            Function.update_of_ne hyz, Function.update_of_ne hyx]
          symm
          have hτx' : x' ∉ (τ y).varFinset := hxA' y (Finset.mem_erase.mpr ⟨hyx, hy⟩)
          have hid : (τ y).subst (fun w => if w = x' then varT z' else Term.var w) =
              (τ y).subst Term.var := term_subst_congr fun w hw => by
            have hwx : w ≠ x' := fun h => hτx' (h ▸ hw)
            simp [hwx]
          rw [hid]
          clear hid hτx'
          induction τ y with
          | var v => rfl
          | func f ts ih => simp only [Term.subst]; congr 1; funext i; exact ih i
      change (((leF (varT x) s).subst τ2 ⊓ A.subst τ2) ⊓
        ((leF (varT z) s).subst τ2 ⊓ (subst1 x (varT z) A).subst τ2)).imp
          ((eqF (varT x) (varT z)).subst τ2) = body'
      rw [hsub_le, hsub_le, hsub_eq, hs2, hA2, hAz2]
      have hvx : (varT x).subst τ2 = varT x' := by
        simp [τ2, τ1, Term.subst, Function.update, hzx.symm]
      have hvz : (varT z).subst τ2 = varT z' := by
        simp [τ2, Term.subst]
      rw [hvx, hvz]
    change (bdEx x s A).subst τ ⊓ (allVar x (allVar z body)).subst τ = _
    rw [h1, hall_eq]; rfl
  match h with
  | .falsum => exact .falsum
  | .equal t₁ t₂ => rw [hsub_eq]; exact .equal _ _
  | .le t₁ t₂ => rw [hsub_le]; exact .le _ _
  | .imp h1 h2 => exact .imp (IsEsb.subst h1 σ) (IsEsb.subst h2 σ)
  | @IsEsb.sbdEx _ x t ψ hx hψ =>
    let S := t.varFinset ∪ ψ.freeVarFinset.erase x
    obtain ⟨x', hx', _⟩ := exists_fresh S σ
    have hxt : ∀ y ∈ t.varFinset, x' ∉ (σ y).varFinset := fun y hy =>
      hx' y (Finset.mem_union_left _ hy)
    have hxψ : ∀ y ∈ ψ.freeVarFinset.erase x, x' ∉ (σ y).varFinset := fun y hy =>
      hx' y (Finset.mem_union_right _ hy)
    rw [sbdEx_eq_bdEx, hsub_bdEx x x' (lenT t) ψ σ (by rwa [hvar_lenT])
      (by simpa [hvar_lenT] using hxt) hxψ, hsub_lenT]
    have hx't : x' ∉ (t.subst σ).varFinset := fun h => by
      obtain ⟨y, hy, hm⟩ := Finset.mem_biUnion.mp (varFinset_subst_subset t σ h)
      exact hxt y hy hm
    exact .sbdEx hx't (IsEsb.subst hψ _)
  | @IsEsb.sbdAll _ x t ψ hx hψ =>
    let S := t.varFinset ∪ ψ.freeVarFinset.erase x
    obtain ⟨x', hx', _⟩ := exists_fresh S σ
    have hxt : ∀ y ∈ t.varFinset, x' ∉ (σ y).varFinset := fun y hy =>
      hx' y (Finset.mem_union_left _ hy)
    have hxψ : ∀ y ∈ ψ.freeVarFinset.erase x, x' ∉ (σ y).varFinset := fun y hy =>
      hx' y (Finset.mem_union_right _ hy)
    rw [sbdAll_eq_bdAll, hsub_bdAll x x' (lenT t) ψ σ (by rwa [hvar_lenT])
      (by simpa [hvar_lenT] using hxt) hxψ, hsub_lenT]
    have hx't : x' ∉ (t.subst σ).varFinset := fun h => by
      obtain ⟨y, hy, hm⟩ := Finset.mem_biUnion.mp (varFinset_subst_subset t σ h)
      exact hxt y hy hm
    exact .sbdAll hx't (IsEsb.subst hψ _)
  | @IsEsb.exUniqueEx _ x s A B hx hA hB huniq =>
    let S := s.varFinset ∪ A.freeVarFinset.erase x ∪ B.freeVarFinset.erase x
    obtain ⟨x', hx', _⟩ := exists_fresh S σ
    have hxs : ∀ y ∈ s.varFinset, x' ∉ (σ y).varFinset := fun y hy =>
      hx' y (Finset.mem_union_left _ (Finset.mem_union_left _ hy))
    have hxA : ∀ y ∈ A.freeVarFinset.erase x, x' ∉ (σ y).varFinset := fun y hy =>
      hx' y (Finset.mem_union_left _ (Finset.mem_union_right _ hy))
    have hxB : ∀ y ∈ B.freeVarFinset.erase x, x' ∉ (σ y).varFinset := fun y hy =>
      hx' y (Finset.mem_union_right _ hy)
    have hfvAB : ∀ y ∈ (A ⊓ B).freeVarFinset.erase x, x' ∉ (σ y).varFinset := fun y hy => by
      rw [Finset.mem_erase, freeVarFinset_inf, Finset.mem_union] at hy
      rcases hy.2 with hA' | hB'
      · exact hxA y (Finset.mem_erase.mpr ⟨hy.1, hA'⟩)
      · exact hxB y (Finset.mem_erase.mpr ⟨hy.1, hB'⟩)
    rw [hsub_bdEx x x' s (A ⊓ B) σ hx hxs hfvAB]
    have hx's : x' ∉ (s.subst σ).varFinset := fun h => by
      obtain ⟨y, hy, hm⟩ := Finset.mem_biUnion.mp (varFinset_subst_subset s σ h)
      exact hxs y hy hm
    have huniq' : Derives T [] [bdExUnique x' (s.subst σ)
        (A.subst (Function.update σ x (varT x')))] := by
      have hd := Derives.subst σ huniq
      rw [List.map_nil, List.map_cons, List.map_nil,
        hsub_bdExUnique x x' s A σ hx hxs hxA] at hd
      exact hd
    exact .exUniqueEx hx's (IsEsb.subst hA _) (IsEsb.subst hB _) huniq'
  | @IsEsb.exUniqueAll _ x s A B hx hA hB huniq =>
    let S := s.varFinset ∪ A.freeVarFinset.erase x ∪ B.freeVarFinset.erase x
    obtain ⟨x', hx', _⟩ := exists_fresh S σ
    have hxs : ∀ y ∈ s.varFinset, x' ∉ (σ y).varFinset := fun y hy =>
      hx' y (Finset.mem_union_left _ (Finset.mem_union_left _ hy))
    have hxA : ∀ y ∈ A.freeVarFinset.erase x, x' ∉ (σ y).varFinset := fun y hy =>
      hx' y (Finset.mem_union_left _ (Finset.mem_union_right _ hy))
    have hxB : ∀ y ∈ B.freeVarFinset.erase x, x' ∉ (σ y).varFinset := fun y hy =>
      hx' y (Finset.mem_union_right _ hy)
    have hfvAB : ∀ y ∈ (A.imp B).freeVarFinset.erase x, x' ∉ (σ y).varFinset := fun y hy => by
      rw [Finset.mem_erase] at hy
      simp only [BoundedFormula.freeVarFinset, Finset.mem_union] at hy
      rcases hy.2 with hA' | hB'
      · exact hxA y (Finset.mem_erase.mpr ⟨hy.1, hA'⟩)
      · exact hxB y (Finset.mem_erase.mpr ⟨hy.1, hB'⟩)
    rw [hsub_bdAll x x' s (A.imp B) σ hx hxs hfvAB]
    have hx's : x' ∉ (s.subst σ).varFinset := fun h => by
      obtain ⟨y, hy, hm⟩ := Finset.mem_biUnion.mp (varFinset_subst_subset s σ h)
      exact hxs y hy hm
    have huniq' : Derives T [] [bdExUnique x' (s.subst σ)
        (A.subst (Function.update σ x (varT x')))] := by
      have hd := Derives.subst σ huniq
      rw [List.map_nil, List.map_cons, List.map_nil,
        hsub_bdExUnique x x' s A σ hx hxs hxA] at hd
      exact hd
    exact .exUniqueAll hx's (IsEsb.subst hA _) (IsEsb.subst hB _) huniq'

theorem IsEsb.subst1 {T : TheorySpec} {φ : (tacLang T.hasCmod).Formula ℕ}
    (x : ℕ) (s : (tacLang T.hasCmod).Term ℕ) (h : IsEsb T φ) : IsEsb T (subst1 x s φ) :=
  h.subst _

/-! ### Syntactic Derivation of `esb-PIND` from `esb-LIND` (Clote–Takeuti Prop. 9.1) -/

namespace Derives

variable {T : TheorySpec}

/-- Convenience wrapper for applying equality rewriting on the right of a sequent. -/
theorem eqRewriteR {Γ Δ} (x : ℕ) (t₁ t₂ : (tacLang T.hasCmod).Term ℕ)
    (φ : (tacLang T.hasCmod).Formula ℕ)
    (heq : Derives T Γ (eqF t₁ t₂ :: Δ))
    (hφ : Derives T Γ (Papers.arxiv_2605_23805.subst1 x t₁ φ :: Δ)) :
    Derives T Γ (Papers.arxiv_2605_23805.subst1 x t₂ φ :: Δ) := by
  have h1 := (Derives.eqSubst (T := T) x t₁ t₂ φ).weakL_subset
    (Γ₂ := eqF t₁ t₂ :: Papers.arxiv_2605_23805.subst1 x t₁ φ :: Γ)
    (by intro ψ hψ; simp at hψ ⊢; tauto)
    |>.weakR_subset (Δ₂ := Papers.arxiv_2605_23805.subst1 x t₂ φ :: Δ)
    (by intro ψ hψ; simp at hψ ⊢; tauto)
  exact .cut (eqF t₁ t₂) (heq.weakR_subset (by intro ψ hψ; simp at hψ ⊢; tauto))
    (.cut (Papers.arxiv_2605_23805.subst1 x t₁ φ)
      (hφ.weakL_subset (by intro ψ hψ; simp at hψ ⊢; tauto)
        |>.weakR_subset (by intro ψ hψ; simp at hψ ⊢; tauto))
      (.permL (List.Perm.swap _ _ _) h1))

/-- Convenience wrapper for applying equality rewriting on the left of a sequent. -/
theorem eqRewriteL {Γ Δ} (x : ℕ) (t₁ t₂ : (tacLang T.hasCmod).Term ℕ)
    (φ : (tacLang T.hasCmod).Formula ℕ)
    (heq : Derives T Γ (eqF t₁ t₂ :: Δ))
    (hφ : Derives T (Papers.arxiv_2605_23805.subst1 x t₂ φ :: Γ) Δ) :
    Derives T (Papers.arxiv_2605_23805.subst1 x t₁ φ :: Γ) Δ := by
  have h1 := (Derives.eqSubst (T := T) x t₁ t₂ φ).weakL_subset
    (Γ₂ := eqF t₁ t₂ :: Papers.arxiv_2605_23805.subst1 x t₁ φ :: Γ)
    (by intro ψ hψ; simp at hψ ⊢; tauto)
    |>.weakR_subset (Δ₂ := Papers.arxiv_2605_23805.subst1 x t₂ φ :: Δ)
    (by intro ψ hψ; simp at hψ ⊢; tauto)
  exact .cut (eqF t₁ t₂) (heq.weakL_subset (by intro ψ hψ; simp at hψ ⊢; tauto))
    (.cut (Papers.arxiv_2605_23805.subst1 x t₂ φ) h1
      (hφ.weakL_subset (by intro ψ hψ; simp at hψ ⊢; tauto)))

/-- Transitivity of equality in `LK`. -/
theorem eqTrans {Γ Δ} (t₁ t₂ t₃ : (tacLang T.hasCmod).Term ℕ)
    (h1 : Derives T Γ (eqF t₁ t₂ :: Δ)) (h2 : Derives T Γ (eqF t₂ t₃ :: Δ)) :
    Derives T Γ (eqF t₁ t₃ :: Δ) := by
  let x := max (t₁.varFinset.sup _root_.id + 1)
    (max (t₂.varFinset.sup _root_.id + 1) (t₃.varFinset.sup _root_.id + 1))
  have hx1 : x ∉ t₁.varFinset := fun h => by
    have hle : x ≤ t₁.varFinset.sup _root_.id := Finset.le_sup (f := _root_.id) h; omega
  have hsub : ∀ s : (tacLang T.hasCmod).Term ℕ,
      Papers.arxiv_2605_23805.subst1 x s (eqF t₁ (varT x)) = eqF t₁ s := fun s => by
    change (eqF t₁ (varT x)).subst _ = _
    rw [subst_eqF_local]
    have ht1 : t₁.subst (fun y => if y = x then s else Term.var y) = t₁ := by
      have h' := term_subst_congr (t := t₁) (σ₁ := fun y => if y = x then s else Term.var y)
        (σ₂ := Term.var) (fun y hy => by have hyx : y ≠ x := fun h => hx1 (h ▸ hy); simp [hyx])
      rw [h']
      clear h' hx1 h1 h2
      induction t₁ with
      | var y => rfl
      | func f ts ih => simp only [Term.subst]; congr 1; funext i; exact ih i
    rw [ht1]; simp [Term.subst]
  have hrw := eqRewriteR x t₂ t₃ (eqF t₁ (varT x)) h2 (by rwa [hsub t₂])
  rwa [hsub t₃] at hrw

/-- Instantiate a `BASIC` axiom by substituting variables `0 ↦ t₀`, `1 ↦ t₁`, `2 ↦ t₂`, `3 ↦ t₃`. -/
private theorem basicInst {Γ Δ} (φ : (tacLang T.hasCmod).Formula ℕ)
    (hφ : φ ∈ basicAxiomList T.hasCmod) (t₀ t₁ t₂ t₃ : (tacLang T.hasCmod).Term ℕ) :
    Derives T Γ
      ([φ.subst (fun | 0 => t₀ | 1 => t₁ | 2 => t₂ | 3 => t₃ | k => varT k)] ++ Δ) := by
  exact ((Derives.basicAx φ hφ
    (fun | 0 => t₀ | 1 => t₁ | 2 => t₂ | 3 => t₃ | k => varT k)).weakL_subset
    (by simp)).weakR_subset (by simp)

/-- Helper: substituting `i ↦ s` into `subst1 a (mspT t (subT (lenT t) (varT i))) A` when `i` is
fresh for `a`, `t`, and `A`. -/
private theorem subst1_nested_fresh {b : Bool} (a i : ℕ) (t s : (tacLang b).Term ℕ)
    (A : (tacLang b).Formula ℕ) (hia : i ≠ a) (hit : i ∉ t.varFinset)
    (hiA : i ∉ A.freeVarFinset) :
    Papers.arxiv_2605_23805.subst1 i s
      (Papers.arxiv_2605_23805.subst1 a (mspT t (subT (lenT t) (varT i))) A) =
    Papers.arxiv_2605_23805.subst1 a (mspT t (subT (lenT t) s)) A := by
  simp only [subst1_eq_subst, formula_subst_subst]
  refine formula_subst_congr fun y hy => ?_
  have htsub : ∀ (u : (tacLang b).Term ℕ), i ∉ u.varFinset →
      u.subst (fun w => if w = i then s else Term.var w) = u := by
    intro u hu
    have h' := term_subst_congr (t := u) (σ₁ := fun w => if w = i then s else Term.var w)
      (σ₂ := Term.var) (fun w hw => by have hwi : w ≠ i := fun h => hu (h ▸ hw); simp [hwi])
    rw [h']
    clear h' hu
    induction u with
    | var v => rfl
    | func f ts ih => simp only [Term.subst]; congr 1; funext j; exact ih j
  by_cases hya : y = a
  · subst hya
    simp only [↓reduceIte, subst_mspT_local, subst_subT_local, subst_lenT_local, htsub t hit]
    simp [Term.subst]
  · have hyi : y ≠ i := fun h => hiA (h ▸ hy)
    simp [hya, Term.subst, hyi]

/-- Syntactic derivation of `esb-PIND` from `esb-LIND` in any `TAC⁰`-family theory `T`
(Clote–Takeuti Prop. 9.1, cited at `ArXiv_ICALP.tex:2708`):
from `Γ, A(⌊a/2⌋) ⇒ Δ, A(a)` (with `A` `esb` and `a` fresh for `Γ, Δ`),
derive `Γ, A(0) ⇒ Δ, A(t)`. -/
theorem esbPIND {Γ Δ : List ((tacLang T.hasCmod).Formula ℕ)}
    (a : ℕ) (t : (tacLang T.hasCmod).Term ℕ) (A : (tacLang T.hasCmod).Formula ℕ)
    (hA : IsEsb T A) (hΓ : FreshForList a Γ) (hΔ : FreshForList a Δ)
    (hstep : Derives T (Papers.arxiv_2605_23805.subst1 a (div2T (varT a)) A :: Γ) (A :: Δ)) :
    Derives T (Papers.arxiv_2605_23805.subst1 a zeroT A :: Γ)
      (Papers.arxiv_2605_23805.subst1 a t A :: Δ) := by
  let fvList : List ((tacLang T.hasCmod).Formula ℕ) → Finset ℕ :=
    List.foldr (fun φ acc => φ.freeVarFinset ∪ acc) ∅
  have hfv_mem : ∀ (L : List ((tacLang T.hasCmod).Formula ℕ)) (φ : (tacLang T.hasCmod).Formula ℕ),
      φ ∈ L → φ.freeVarFinset ⊆ fvList L := by
    intro L φ hφ v hv
    induction L with
    | nil => cases hφ
    | cons hd tl ih =>
      rcases List.mem_cons.mp hφ with rfl | htl
      · exact Finset.mem_union_left _ hv
      · exact Finset.mem_union_right _ (ih htl)
  let i := max (a + 1) (max (t.varFinset.sup _root_.id + 1)
    (max (A.freeVarFinset.sup _root_.id + 1)
      (max ((fvList Γ).sup _root_.id + 1) ((fvList Δ).sup _root_.id + 1))))
  have hia : i ≠ a := by omega
  have hit : i ∉ t.varFinset := fun h => by
    have hle : i ≤ t.varFinset.sup _root_.id := Finset.le_sup (f := _root_.id) h; omega
  have hiA : i ∉ A.freeVarFinset := fun h => by
    have hle : i ≤ A.freeVarFinset.sup _root_.id := Finset.le_sup (f := _root_.id) h; omega
  have hiΓ : FreshForList i Γ := fun φ hφ hmem => by
    have hle : i ≤ (fvList Γ).sup _root_.id :=
      Finset.le_sup (f := _root_.id) (hfv_mem Γ φ hφ hmem)
    omega
  have hiΔ : FreshForList i Δ := fun φ hφ hmem => by
    have hle : i ≤ (fvList Δ).sup _root_.id :=
      Finset.le_sup (f := _root_.id) (hfv_mem Δ φ hφ hmem)
    omega
  -- Helper: `leF` and `eqF` substitution with `i ∉ t.varFinset`.
  have hsub_le_i : ∀ (s : (tacLang T.hasCmod).Term ℕ),
      Papers.arxiv_2605_23805.subst1 i s (leF (varT i) (lenT t)) = leF s (lenT t) := fun s => by
    change (leF (varT i) (lenT t)).subst _ = _
    rw [subst_leF_local, subst_lenT_local]
    have ht_fix : t.subst (fun y => if y = i then s else Term.var y) = t := by
      have h' := term_subst_congr (t := t) (σ₁ := fun y => if y = i then s else Term.var y)
        (σ₂ := Term.var) (fun y hy => by have hyi : y ≠ i := fun h => hit (h ▸ hy); simp [hyi])
      rw [h']; clear h' hit hia hiA hiΓ hiΔ hstep hA hΓ hΔ hfv_mem
      induction t with
      | var _ => rfl
      | func _ _ ih => simp only [Term.subst]; congr 1; funext j; exact ih j
    rw [ht_fix]; simp [Term.subst]
  -- `A'(i) := (i ≤ |t|) → A[a ↦ msp(t, |t| - i)]`.
  let A' : (tacLang T.hasCmod).Formula ℕ :=
    (leF (varT i) (lenT t)).imp
      (Papers.arxiv_2605_23805.subst1 a (mspT t (subT (lenT t) (varT i))) A)
  have hA' : IsEsb T A' := .imp (.le _ _) (hA.subst1 a _)
  have hA'_sub : ∀ s, Papers.arxiv_2605_23805.subst1 i s A' =
      (leF s (lenT t)).imp (Papers.arxiv_2605_23805.subst1 a (mspT t (subT (lenT t) s)) A) :=
    fun s => by
      change (Papers.arxiv_2605_23805.subst1 i s (leF (varT i) (lenT t))).imp
        (Papers.arxiv_2605_23805.subst1 i s _) = _
      rw [hsub_le_i s, subst1_nested_fresh a i t s A hia hit hiA]
  -- Helper: instantiate specific `BASIC` axioms cleanly.
  have hax_sub_zero : ∀ u, Derives T [] [eqF (subT u zeroT) u] := fun u => by
    have hmem : eqF (subT (varT 0) zeroT) (varT 0) ∈ basicAxiomList T.hasCmod := by
      simp [basicAxiomList_eq_axioms]
    have h0 := Derives.basicAx (T := T) _ hmem (fun | 0 => u | k => varT k)
    rw [subst_eqF_local, subst_subT_local, subst_zeroT_local] at h0
    exact h0
  have hax_msp_len : ∀ u, Derives T [] [eqF (mspT u (lenT u)) zeroT] := fun u => by
    have hmem : eqF (mspT (varT 0) (lenT (varT 0))) zeroT ∈ basicAxiomList T.hasCmod := by
      simp [basicAxiomList_eq_axioms]
    have h0 := Derives.basicAx (T := T) _ hmem (fun | 0 => u | k => varT k)
    rw [subst_eqF_local, subst_mspT_local, subst_lenT_local, subst_zeroT_local] at h0
    exact h0
  have hax_le_refl : ∀ u, Derives T [] [leF u u] := fun u => by
    have hmem : leF (varT 0) (varT 0) ∈ basicAxiomList T.hasCmod := by
      simp [basicAxiomList_eq_axioms]
    have h0 := Derives.basicAx (T := T) _ hmem (fun | 0 => u | k => varT k)
    rw [subst_leF_local] at h0
    exact h0
  have hax_sub_self : ∀ u, Derives T [] [eqF (subT u u) zeroT] := fun u => by
    have hmem : (leF (varT 0) (varT 1)).imp (eqF (subT (varT 0) (varT 1)) zeroT) ∈
        basicAxiomList T.hasCmod := by simp [basicAxiomList_eq_axioms]
    have h0 := Derives.basicAx (T := T) _ hmem (fun | 0 => u | 1 => u | k => varT k)
    have h1 : Derives T [] [(leF u u).imp (eqF (subT u u) zeroT)] := by
      rw [subst_imp_local, subst_leF_local, subst_eqF_local, subst_subT_local,
        subst_zeroT_local] at h0
      exact h0
    exact mp h1 (hax_le_refl u)
  have hax_msp_zero : ∀ u, Derives T [] [eqF (mspT u zeroT) u] := fun u => by
    have hmem : eqF (mspT (varT 0) zeroT) (varT 0) ∈ basicAxiomList T.hasCmod := by
      simp [basicAxiomList_eq_axioms]
    have h0 := Derives.basicAx (T := T) _ hmem (fun | 0 => u | k => varT k)
    rw [subst_eqF_local, subst_mspT_local, subst_zeroT_local] at h0
    exact h0
  have hax_msp_succ : ∀ u v, Derives T [] [eqF (mspT u (addT v oneT)) (div2T (mspT u v))] :=
    fun u v => by
      have hmem : eqF (mspT (varT 0) (addT (varT 1) oneT)) (div2T (mspT (varT 0) (varT 1))) ∈
          basicAxiomList T.hasCmod := by simp [basicAxiomList_eq_axioms]
      have h0 := Derives.basicAx (T := T) _ hmem (fun | 0 => u | 1 => v | k => varT k)
      rw [subst_eqF_local, subst_mspT_local, subst_addT_local, subst_oneT_local,
        subst_div2T_local, subst_mspT_local] at h0
      exact h0
  have hax_le_add : ∀ u v, Derives T [] [leF u (addT u v)] := fun u v => by
    have hmem : leF (varT 0) (addT (varT 0) (varT 1)) ∈ basicAxiomList T.hasCmod := by
      simp [basicAxiomList_eq_axioms]
    have h0 := Derives.basicAx (T := T) _ hmem (fun | 0 => u | 1 => v | k => varT k)
    rw [subst_leF_local, subst_addT_local] at h0
    exact h0
  have hax_le_trans : ∀ u v w,
      Derives T [] [(leF u v ⊓ leF v w).imp (leF u w)] := fun u v w => by
    have hmem : (leF (varT 0) (varT 1) ⊓ leF (varT 1) (varT 2)).imp (leF (varT 0) (varT 2)) ∈
        basicAxiomList T.hasCmod := by simp [basicAxiomList_eq_axioms]
    have h0 := Derives.basicAx (T := T) _ hmem (fun | 0 => u | 1 => v | 2 => w | k => varT k)
    rw [subst_imp_local, subst_inf_local, subst_leF_local, subst_leF_local, subst_leF_local] at h0
    exact h0
  have hax_sub_succ : ∀ u v,
      Derives T [] [(leF (addT v oneT) u).imp
        (eqF (addT (subT u (addT v oneT)) oneT) (subT u v))] := fun u v => by
    have hmem : (leF (addT (varT 1) oneT) (varT 0)).imp
        (eqF (addT (subT (varT 0) (addT (varT 1) oneT)) oneT) (subT (varT 0) (varT 1))) ∈
        basicAxiomList T.hasCmod := by simp [basicAxiomList_eq_axioms]
    have h0 := Derives.basicAx (T := T) _ hmem (fun | 0 => u | 1 => v | k => varT k)
    rw [subst_imp_local, subst_leF_local, subst_addT_local, subst_oneT_local,
      subst_eqF_local, subst_addT_local, subst_subT_local, subst_addT_local, subst_oneT_local,
      subst_subT_local] at h0
    exact h0
  -- 1. Induction step: `A' :: Γ ⇒ subst1 i (i + 1) A' :: Δ`.
  let s_cur := mspT t (subT (lenT t) (varT i))
  let s_nxt := mspT t (subT (lenT t) (addT (varT i) oneT))
  have h_ind_step : Derives T (A' :: Γ)
      (Papers.arxiv_2605_23805.subst1 i (addT (varT i) oneT) A' :: Δ) := by
    rw [hA'_sub]
    refine .impR _ _ ?_
    let Γ₁ := leF (addT (varT i) oneT) (lenT t) :: A' :: Γ
    have hle_i : Derives T Γ₁ (leF (varT i) (lenT t) :: Δ) :=
      mp (φ := leF (varT i) (addT (varT i) oneT) ⊓ leF (addT (varT i) oneT) (lenT t))
        ((hax_le_trans (varT i) (addT (varT i) oneT) (lenT t)).weakL_subset (by simp)
          |>.weakR_subset (by simp))
        (andR ((hax_le_add (varT i) oneT).weakL_subset (by simp) |>.weakR_subset (by simp))
          (of_mem List.mem_cons_self List.mem_cons_self))
    have hA_cur : Derives T Γ₁ (Papers.arxiv_2605_23805.subst1 a s_cur A :: Δ) :=
      mp (of_mem (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self) hle_i
    have hsub_eq : Derives T Γ₁
        (eqF (addT (subT (lenT t) (addT (varT i) oneT)) oneT) (subT (lenT t) (varT i)) :: Δ) :=
      mp ((hax_sub_succ (lenT t) (varT i)).weakL_subset (by simp) |>.weakR_subset (by simp))
        (of_mem List.mem_cons_self List.mem_cons_self)
    -- Rewrite `msp(t, (|t| - (i+1)) + 1) = div2(s_nxt)` into `s_cur = div2(s_nxt)`.
    let w := max (t.varFinset.sup _root_.id + 1) (i + 1)
    have hwt : w ∉ t.varFinset := fun h => by
      have hle : w ≤ t.varFinset.sup _root_.id := Finset.le_sup (f := _root_.id) h; omega
    have hwi : w ≠ i := by omega
    have hsub_msp_eq : ∀ u,
        Papers.arxiv_2605_23805.subst1 w u (eqF (mspT t (varT w)) (div2T s_nxt)) =
        eqF (mspT t u) (div2T s_nxt) := fun u => by
      have hts : ∀ (v : (tacLang T.hasCmod).Term ℕ), w ∉ v.varFinset →
          v.subst (fun y => if y = w then u else Term.var y) = v := by
        intro v hv
        have h' := term_subst_congr (t := v) (σ₁ := fun y => if y = w then u else Term.var y)
          (σ₂ := Term.var) (fun y hy => by have hyw : y ≠ w := fun h => hv (h ▸ hy); simp [hyw])
        rw [h']; clear h' hv
        induction v with
        | var _ => rfl
        | func _ _ ih => simp only [Term.subst]; congr 1; funext j; exact ih j
      have hws : w ∉ (div2T s_nxt).varFinset := fun h => by
        have hvf2 : ∀ (u₁ u₂ : (tacLang T.hasCmod).Term ℕ) (f : TacFunc T.hasCmod 2),
            (Term.func f ![u₁, u₂]).varFinset = u₁.varFinset ∪ u₂.varFinset := fun u₁ u₂ f => by
          ext z; simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and,
            Finset.mem_union]
          exact ⟨fun ⟨k, hk⟩ => by fin_cases k <;> [exact Or.inl hk; exact Or.inr hk],
            fun hz => hz.elim (fun h1 => ⟨0, h1⟩) (fun h2 => ⟨1, h2⟩)⟩
        have hvf1 : ∀ (u : (tacLang T.hasCmod).Term ℕ) (f : TacFunc T.hasCmod 1),
            (Term.func f ![u]).varFinset = u.varFinset := fun u f => by
          ext z; simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]
          exact ⟨fun ⟨k, hk⟩ => by fin_cases k; exact hk, fun hz => ⟨0, hz⟩⟩
        have hvf0 : ∀ (f : TacFunc T.hasCmod 0),
            (Term.func (L := tacLang T.hasCmod) f
              (Fin.elim0 : Fin 0 → (tacLang T.hasCmod).Term ℕ)).varFinset = ∅ :=
          fun f => by ext z; simp [Term.varFinset]
        simp only [s_nxt, div2T_eq_func, mspT_eq_func, subT_eq_func, lenT_eq_func, addT_eq_func,
          oneT_eq_func] at h
        rw [hvf1, hvf2, hvf2, hvf1, hvf2, hvf0, Finset.union_empty] at h
        simp only [Finset.mem_union, Term.varFinset, Finset.mem_singleton] at h
        rcases h with h1 | h2 | h3
        · exact hwt h1
        · exact hwt h2
        · exact hwi h3
      change (eqF (mspT t (varT w)) (div2T s_nxt)).subst _ = _
      rw [subst_eqF_local, subst_mspT_local, hts t hwt, hts (div2T s_nxt) hws]
      simp [Term.subst]
    have hcur_eq_div2 : Derives T Γ₁ (eqF s_cur (div2T s_nxt) :: Δ) := by
      have hm1 : Derives T Γ₁
          (eqF (mspT t (addT (subT (lenT t) (addT (varT i) oneT)) oneT)) (div2T s_nxt) :: Δ) :=
        (hax_msp_succ t (subT (lenT t) (addT (varT i) oneT))).weakL_subset
          (by simp) |>.weakR_subset (by simp [s_nxt])
      have hrw := eqRewriteR w (addT (subT (lenT t) (addT (varT i) oneT)) oneT)
        (subT (lenT t) (varT i)) (eqF (mspT t (varT w)) (div2T s_nxt)) hsub_eq
        (by rwa [hsub_msp_eq])
      rwa [hsub_msp_eq] at hrw
    -- Instantiate `hstep` at `a ↦ s_nxt`.
    have hstep' : Derives T (Papers.arxiv_2605_23805.subst1 a (div2T s_nxt) A :: Γ)
        (Papers.arxiv_2605_23805.subst1 a s_nxt A :: Δ) := by
      have hs := Derives.subst1 a s_nxt hstep
      have hΓs : Γ.map (Papers.arxiv_2605_23805.subst1 a s_nxt) = Γ := by
        conv_rhs => rw [← List.map_id Γ]
        refine List.map_congr_left fun φ hφ => ?_
        have h' := formula_subst_congr (φ := φ)
          (σ₁ := fun y => if y = a then s_nxt else Term.var y) (σ₂ := Term.var)
          (fun y hy => by have hya : y ≠ a := fun h => hΓ φ hφ (h ▸ hy); simp [hya])
        exact h'.trans (formula_subst_var φ)
      have hΔs : Δ.map (Papers.arxiv_2605_23805.subst1 a s_nxt) = Δ := by
        conv_rhs => rw [← List.map_id Δ]
        refine List.map_congr_left fun φ hφ => ?_
        have h' := formula_subst_congr (φ := φ)
          (σ₁ := fun y => if y = a then s_nxt else Term.var y) (σ₂ := Term.var)
          (fun y hy => by have hya : y ≠ a := fun h => hΔ φ hφ (h ▸ hy); simp [hya])
        exact h'.trans (formula_subst_var φ)
      have hsub_div : Papers.arxiv_2605_23805.subst1 a s_nxt
          (Papers.arxiv_2605_23805.subst1 a (div2T (varT a)) A) =
          Papers.arxiv_2605_23805.subst1 a (div2T s_nxt) A := by
        simp only [subst1_eq_subst, formula_subst_subst]
        refine formula_subst_congr fun y _ => ?_
        by_cases hya : y = a
        · subst hya
          simp only [↓reduceIte, subst_div2T_local]
          simp [Term.subst]
        · simp [hya, Term.subst]
      simpa only [List.map_cons, hΓs, hΔs, hsub_div] using hs
    have hA_div : Derives T Γ₁ (Papers.arxiv_2605_23805.subst1 a (div2T s_nxt) A :: Δ) :=
      eqRewriteR a s_cur (div2T s_nxt) A hcur_eq_div2 hA_cur
    exact .cut (Papers.arxiv_2605_23805.subst1 a (div2T s_nxt) A)
      (hA_div.weakR_subset (by intro ψ hψ; simp at hψ ⊢; tauto))
      (hstep'.weakL_subset (by intro ψ hψ; simp at hψ ⊢; tauto))
  -- 2. Apply `esb-LIND` to `A'` up to `|t|`.
  have hlind := Derives.esbLIND i t A' hA' hiΓ hiΔ h_ind_step
  rw [hA'_sub zeroT, hA'_sub (lenT t)] at hlind
  -- 3. Connect `A[a ↦ 0]` to `A'[i ↦ 0]` and `A'[i ↦ |t|]` to `A[a ↦ t]`.
  let w := t.varFinset.sup _root_.id + 1
  have hwt : w ∉ t.varFinset := fun h => by
    have hle : w ≤ t.varFinset.sup _root_.id := Finset.le_sup (f := _root_.id) h; omega
  have hsub_msp_const : ∀ (u c : (tacLang T.hasCmod).Term ℕ), w ∉ c.varFinset →
      Papers.arxiv_2605_23805.subst1 w u (eqF (mspT t (varT w)) c) = eqF (mspT t u) c := by
    intro u c hwc
    have hts : ∀ (v : (tacLang T.hasCmod).Term ℕ), w ∉ v.varFinset →
        v.subst (fun y => if y = w then u else Term.var y) = v := by
      intro v hv
      have h' := term_subst_congr (t := v) (σ₁ := fun y => if y = w then u else Term.var y)
        (σ₂ := Term.var) (fun y hy => by have hyw : y ≠ w := fun h => hv (h ▸ hy); simp [hyw])
      rw [h']; clear h' hv
      induction v with
      | var _ => rfl
      | func _ _ ih => simp only [Term.subst]; congr 1; funext j; exact ih j
    change (eqF (mspT t (varT w)) c).subst _ = _
    rw [subst_eqF_local, subst_mspT_local, hts t hwt, hts c hwc]
    simp [Term.subst]
  have h0_eq : Derives T [] [eqF zeroT (mspT t (subT (lenT t) zeroT))] := by
    have h1 : Derives T [] [eqF (mspT t (subT (lenT t) zeroT)) zeroT] := by
      have hsym : Derives T [] [eqF (lenT t) (subT (lenT t) zeroT)] :=
        .cut (eqF (subT (lenT t) zeroT) (lenT t))
          ((hax_sub_zero (lenT t)).weakR_subset (by simp)) (eqSymm _ _)
      have hrw := eqRewriteR w (lenT t) (subT (lenT t) zeroT) (eqF (mspT t (varT w)) zeroT)
        hsym (by rw [hsub_msp_const (lenT t) zeroT (by simp [Term.varFinset])]; exact hax_msp_len t)
      rwa [hsub_msp_const (subT (lenT t) zeroT) zeroT (by simp [Term.varFinset])] at hrw
    exact .cut _ (h1.weakR_subset (by simp)) (eqSymm _ _)
  have ht_eq : Derives T [] [eqF (mspT t (subT (lenT t) (lenT t))) t] := by
    have hsym : Derives T [] [eqF zeroT (subT (lenT t) (lenT t))] :=
      .cut _ ((hax_sub_self (lenT t)).weakR_subset (by simp)) (eqSymm _ _)
    have hrw := eqRewriteR w zeroT (subT (lenT t) (lenT t)) (eqF (mspT t (varT w)) t)
      hsym (by rw [hsub_msp_const zeroT t hwt]; exact hax_msp_zero t)
    rwa [hsub_msp_const (subT (lenT t) (lenT t)) t hwt] at hrw
  have hbase : Derives T (Papers.arxiv_2605_23805.subst1 a zeroT A :: Γ)
      (((leF zeroT (lenT t)).imp
        (Papers.arxiv_2605_23805.subst1 a (mspT t (subT (lenT t) zeroT)) A)) :: Δ) :=
    .impR _ _ (eqRewriteR a zeroT (mspT t (subT (lenT t) zeroT)) A
      (h0_eq.weakL_subset (by simp) |>.weakR_subset (by simp))
      (of_mem (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self))
  have hend : Derives T (((leF (lenT t) (lenT t)).imp
      (Papers.arxiv_2605_23805.subst1 a (mspT t (subT (lenT t) (lenT t))) A)) :: Γ)
      (Papers.arxiv_2605_23805.subst1 a t A :: Δ) :=
    eqRewriteR a (mspT t (subT (lenT t) (lenT t))) t A
      (ht_eq.weakL_subset (by simp) |>.weakR_subset (by simp))
      (mp (of_mem List.mem_cons_self List.mem_cons_self)
        ((hax_le_refl (lenT t)).weakL_subset (by simp) |>.weakR_subset (by simp)))
  exact .cut ((leF zeroT (lenT t)).imp
      (Papers.arxiv_2605_23805.subst1 a (mspT t (subT (lenT t) zeroT)) A))
    (hbase.weakR_subset (by intro ψ hψ; simp at hψ ⊢; tauto))
    (.cut ((leF (lenT t) (lenT t)).imp
        (Papers.arxiv_2605_23805.subst1 a (mspT t (subT (lenT t) (lenT t))) A))
      (hlind.weakL_subset (by intro ψ hψ; simp at hψ ⊢; tauto)
        |>.weakR_subset (by intro ψ hψ; simp at hψ ⊢; tauto))
      (hend.weakL_subset (by intro ψ hψ; simp at hψ ⊢; tauto)))

end Derives

end

end Papers.arxiv_2605_23805
