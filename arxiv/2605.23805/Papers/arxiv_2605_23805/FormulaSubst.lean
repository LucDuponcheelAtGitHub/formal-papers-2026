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


public import Papers.arxiv_2605_23805.BoundedArith

/-!
# Locally-Nameless Formula Substitution Lemmas (`arXiv:2605.23805`, Sec. 4)

Syntactic congruence, composition, free-variable bounds, and alpha-equivalence lemmas for
`FirstOrder.Language.Formula ℕ` quantifiers and substitutions used by `SequentRules`.
-/

namespace Papers.arxiv_2605_23805

open FirstOrder FirstOrder.Language

public section

section SubstLemmas

variable {L : FirstOrder.Language}

theorem term_subst_congr {t : L.Term ℕ} {σ₁ σ₂ : ℕ → L.Term ℕ}
    (h : ∀ x ∈ t.varFinset, σ₁ x = σ₂ x) : t.subst σ₁ = t.subst σ₂ := by
  induction t with
  | var x => exact h x (by simp [Term.varFinset])
  | func f ts ih =>
    simp only [Term.subst]; congr 1; funext i
    exact ih i fun x hx => h x (by
      simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨i, hx⟩)

private theorem term_subst_sum_congr {k : ℕ} (t : L.Term (ℕ ⊕ Fin k))
    {σ₁ σ₂ : ℕ → L.Term ℕ} (h : ∀ x ∈ t.varFinsetLeft, σ₁ x = σ₂ x) :
    t.subst (Sum.elim (Term.relabel Sum.inl ∘ σ₁) (Term.var ∘ Sum.inr)) =
    t.subst (Sum.elim (Term.relabel Sum.inl ∘ σ₂) (Term.var ∘ Sum.inr)) := by
  induction t with
  | var v =>
    cases v with
    | inl x =>
      simp only [Term.subst, Sum.elim_inl, Function.comp_apply]
      rw [h x (by simp [Term.varFinsetLeft])]
    | inr i => rfl
  | func f ts ih =>
    simp only [Term.subst]; congr 1; funext i
    exact ih i fun x hx => h x (by
      simp only [Term.varFinsetLeft, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨i, hx⟩)

private theorem bform_subst_congr :
    ∀ {k : ℕ} {φ : L.BoundedFormula ℕ k} {σ₁ σ₂ : ℕ → L.Term ℕ},
      (∀ x ∈ φ.freeVarFinset, σ₁ x = σ₂ x) → φ.subst σ₁ = φ.subst σ₂
  | _, .falsum, _, _, _ => rfl
  | _, .equal t₁ t₂, _, _, h => by
    simp only [BoundedFormula.subst, BoundedFormula.mapTermRel]
    rw [term_subst_sum_congr t₁ (fun x hx => h x (Finset.mem_union_left _ hx)),
      term_subst_sum_congr t₂ (fun x hx => h x (Finset.mem_union_right _ hx))]
  | _, .rel R ts, _, _, h => by
    simp only [BoundedFormula.subst, BoundedFormula.mapTermRel]
    congr 1; funext i
    exact term_subst_sum_congr (ts i) fun x hx => h x (by
      simp only [BoundedFormula.freeVarFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨i, hx⟩)
  | _, .imp φ₁ φ₂, σ₁, σ₂, h => by
    change (φ₁.subst σ₁).imp (φ₂.subst σ₁) = (φ₁.subst σ₂).imp (φ₂.subst σ₂)
    rw [bform_subst_congr (fun x hx => h x (Finset.mem_union_left _ hx)),
      bform_subst_congr (fun x hx => h x (Finset.mem_union_right _ hx))]
  | _, .all φ, σ₁, σ₂, h => by
    change (φ.subst σ₁).all = (φ.subst σ₂).all
    exact congrArg BoundedFormula.all (bform_subst_congr h)

theorem formula_subst_congr {φ : L.Formula ℕ} {σ₁ σ₂ : ℕ → L.Term ℕ}
    (h : ∀ x ∈ φ.freeVarFinset, σ₁ x = σ₂ x) : φ.subst σ₁ = φ.subst σ₂ :=
  bform_subst_congr h

theorem term_subst_subst {t : L.Term ℕ} (σ₁ σ₂ : ℕ → L.Term ℕ) :
    (t.subst σ₁).subst σ₂ = t.subst (fun x => (σ₁ x).subst σ₂) := by
  induction t with
  | var x => rfl
  | func f ts ih => simp only [Term.subst]; congr 1; funext i; exact ih i

private theorem bform_subst_subst :
    ∀ {k : ℕ} (φ : L.BoundedFormula ℕ k) (σ₁ σ₂ : ℕ → L.Term ℕ),
      (φ.subst σ₁).subst σ₂ = φ.subst (fun x => (σ₁ x).subst σ₂)
  | _, .falsum, _, _ => rfl
  | _, .equal t₁ t₂, σ₁, σ₂ => by
    simp only [BoundedFormula.subst, BoundedFormula.mapTermRel]
    have ht : ∀ {k} (t : L.Term (ℕ ⊕ Fin k)),
        (t.subst (Sum.elim (Term.relabel Sum.inl ∘ σ₁) (Term.var ∘ Sum.inr))).subst
          (Sum.elim (Term.relabel Sum.inl ∘ σ₂) (Term.var ∘ Sum.inr)) =
        t.subst (Sum.elim (Term.relabel Sum.inl ∘ fun x => (σ₁ x).subst σ₂)
          (Term.var ∘ Sum.inr)) := by
      intro k t
      induction t with
      | var v =>
        cases v with
        | inl x =>
          simp only [Term.subst, Sum.elim_inl, Function.comp_apply]
          induction σ₁ x with
          | var y => rfl
          | func f ts ih => simp only [Term.relabel, Term.subst]; congr 1; funext i; exact ih i
        | inr i => rfl
      | func f ts ih => simp only [Term.subst]; congr 1; funext i; exact ih i
    rw [ht t₁, ht t₂]
  | _, .rel R ts, σ₁, σ₂ => by
    simp only [BoundedFormula.subst, BoundedFormula.mapTermRel]
    congr 1; funext i
    induction ts i with
    | var v =>
      cases v with
      | inl x =>
        simp only [Term.subst, Sum.elim_inl, Function.comp_apply]
        induction σ₁ x with
        | var y => rfl
        | func f us ih => simp only [Term.relabel, Term.subst]; congr 1; funext j; exact ih j
      | inr j => rfl
    | func f us ih => simp only [Term.subst]; congr 1; funext j; exact ih j
  | _, .imp φ₁ φ₂, σ₁, σ₂ => by
    change ((φ₁.subst σ₁).subst σ₂).imp ((φ₂.subst σ₁).subst σ₂) =
      (φ₁.subst (fun x => (σ₁ x).subst σ₂)).imp (φ₂.subst (fun x => (σ₁ x).subst σ₂))
    rw [bform_subst_subst φ₁, bform_subst_subst φ₂]
  | _, .all φ, σ₁, σ₂ => by
    change ((φ.subst σ₁).subst σ₂).all = (φ.subst (fun x => (σ₁ x).subst σ₂)).all
    exact congrArg BoundedFormula.all (bform_subst_subst φ σ₁ σ₂)

theorem formula_subst_subst (φ : L.Formula ℕ) (σ₁ σ₂ : ℕ → L.Term ℕ) :
    (φ.subst σ₁).subst σ₂ = φ.subst (fun x => (σ₁ x).subst σ₂) :=
  bform_subst_subst φ σ₁ σ₂

theorem formula_subst_var (φ : L.Formula ℕ) : φ.subst Term.var = φ := by
  have hgen : ∀ {k : ℕ} (ψ : L.BoundedFormula ℕ k), ψ.subst Term.var = ψ := by
    intro k ψ
    have ht : ∀ {k : ℕ} (t : L.Term (ℕ ⊕ Fin k)),
        t.subst (Sum.elim (Term.relabel Sum.inl ∘ Term.var) (Term.var ∘ Sum.inr)) = t := by
      intro k t
      induction t with
      | var v => cases v <;> rfl
      | func f ts ih => simp only [Term.subst]; congr 1; funext i; exact ih i
    induction ψ with
    | falsum => rfl
    | equal t₁ t₂ => simp only [BoundedFormula.subst, BoundedFormula.mapTermRel, ht]
    | rel R ts =>
      simp only [BoundedFormula.subst, BoundedFormula.mapTermRel]
      congr 1; funext i; exact ht (ts i)
    | imp ψ₁ ψ₂ ih1 ih2 =>
      change (ψ₁.subst Term.var).imp (ψ₂.subst Term.var) = ψ₁.imp ψ₂
      rw [ih1, ih2]
    | all ψ ih =>
      change (ψ.subst Term.var).all = ψ.all
      exact congrArg BoundedFormula.all ih
  exact hgen φ


theorem freeVarFinset_bindVar_subset (x : ℕ) (φ : L.Formula ℕ) :
    (bindVar x φ).freeVarFinset ⊆ φ.freeVarFinset.erase x := by
  have hterm : ∀ {k : ℕ} (t : L.Term (ℕ ⊕ Fin k)),
      (t.relabel (BoundedFormula.relabelAux
        (fun y => if y = x then Sum.inr (0 : Fin 1) else Sum.inl y) k)).varFinsetLeft ⊆
      t.varFinsetLeft.erase x := by
    intro k t
    induction t with
    | var v =>
      cases v with
      | inl y =>
        by_cases hy : y = x
        · subst hy; simp [BoundedFormula.relabelAux, Term.varFinsetLeft]
        · intro z hz
          have h1 : (Term.var (Sum.inl y) : L.Term (ℕ ⊕ Fin k)).relabel
              (BoundedFormula.relabelAux
                (fun y => if y = x then Sum.inr (0 : Fin 1) else Sum.inl y) k) =
              Term.var (Sum.inl y) := by
            simp [Term.relabel, BoundedFormula.relabelAux, hy]
          rw [h1] at hz
          simp only [Term.varFinsetLeft, Finset.mem_singleton] at hz
          subst hz; simp [Term.varFinsetLeft, hy]
      | inr i => simp [BoundedFormula.relabelAux, Term.varFinsetLeft]
    | func f ts ih =>
      intro z hz
      simp only [Term.relabel, Term.varFinsetLeft, Finset.mem_biUnion, Finset.mem_univ,
        true_and] at hz
      obtain ⟨i, hi⟩ := hz
      have hmem := ih i hi
      rw [Finset.mem_erase] at hmem ⊢
      refine ⟨hmem.1, ?_⟩
      simp only [Term.varFinsetLeft, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨i, hmem.2⟩
  have hgen : ∀ {k : ℕ} (ψ : L.BoundedFormula ℕ k),
      (BoundedFormula.relabel
        (fun y => if y = x then Sum.inr (0 : Fin 1) else Sum.inl y) ψ).freeVarFinset ⊆
      ψ.freeVarFinset.erase x := by
    intro k ψ
    induction ψ with
    | falsum => simp [BoundedFormula.relabel, BoundedFormula.mapTermRel]
    | equal t₁ t₂ =>
      intro z hz
      simp only [BoundedFormula.relabel, BoundedFormula.mapTermRel,
        BoundedFormula.freeVarFinset, Finset.mem_union] at hz
      rw [Finset.mem_erase, BoundedFormula.freeVarFinset, Finset.mem_union]
      rcases hz with h1 | h2
      · have := hterm t₁ h1; rw [Finset.mem_erase] at this; exact ⟨this.1, Or.inl this.2⟩
      · have := hterm t₂ h2; rw [Finset.mem_erase] at this; exact ⟨this.1, Or.inr this.2⟩
    | rel R ts =>
      intro z hz
      simp only [BoundedFormula.relabel, BoundedFormula.mapTermRel,
        BoundedFormula.freeVarFinset, Finset.mem_biUnion, Finset.mem_univ, true_and] at hz
      obtain ⟨i, hi⟩ := hz
      have := hterm (ts i) hi; rw [Finset.mem_erase] at this
      rw [Finset.mem_erase]; refine ⟨this.1, ?_⟩
      simp only [BoundedFormula.freeVarFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨i, this.2⟩
    | imp ψ₁ ψ₂ ih1 ih2 =>
      intro z hz
      simp only [BoundedFormula.relabel_imp, BoundedFormula.freeVarFinset, Finset.mem_union] at hz
      rw [Finset.mem_erase, BoundedFormula.freeVarFinset, Finset.mem_union]
      rcases hz with h1 | h2
      · have := ih1 h1; rw [Finset.mem_erase] at this; exact ⟨this.1, Or.inl this.2⟩
      · have := ih2 h2; rw [Finset.mem_erase] at this; exact ⟨this.1, Or.inr this.2⟩
    | all ψ ih =>
      simpa only [BoundedFormula.relabel_all, BoundedFormula.freeVarFinset] using ih
  exact hgen φ

theorem freeVarFinset_allVar_subset (x : ℕ) (φ : L.Formula ℕ) :
    (allVar x φ).freeVarFinset ⊆ φ.freeVarFinset.erase x :=
  freeVarFinset_bindVar_subset x φ

theorem freeVarFinset_exVar_subset (x : ℕ) (φ : L.Formula ℕ) :
    (exVar x φ).freeVarFinset ⊆ φ.freeVarFinset.erase x := by
  simpa [exVar_eq_ex, BoundedFormula.ex, BoundedFormula.not, BoundedFormula.freeVarFinset] using
    freeVarFinset_bindVar_subset x φ

theorem not_mem_freeVarFinset_allVar (x : ℕ) (φ : L.Formula ℕ) :
    x ∉ (allVar x φ).freeVarFinset := fun h =>
  (Finset.mem_erase.mp (freeVarFinset_allVar_subset x φ h)).1 rfl

theorem not_mem_freeVarFinset_exVar (x : ℕ) (φ : L.Formula ℕ) :
    x ∉ (exVar x φ).freeVarFinset := fun h =>
  (Finset.mem_erase.mp (freeVarFinset_exVar_subset x φ h)).1 rfl

theorem varFinset_subst_subset (t : L.Term ℕ) (σ : ℕ → L.Term ℕ) :
    (t.subst σ).varFinset ⊆ t.varFinset.biUnion (fun y => (σ y).varFinset) := by
  induction t with
  | var y => simp [Term.subst, Term.varFinset]
  | func f ts ih =>
    intro z hz
    simp only [Term.subst, Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and] at hz ⊢
    obtain ⟨i, hi⟩ := hz
    obtain ⟨y, hy, hzy⟩ := Finset.mem_biUnion.mp (ih i hi)
    exact ⟨y, ⟨i, hy⟩, hzy⟩

theorem freeVarFinset_subst_subset (φ : L.Formula ℕ) (σ : ℕ → L.Term ℕ) :
    (φ.subst σ).freeVarFinset ⊆ φ.freeVarFinset.biUnion (fun y => (σ y).varFinset) := by
  have hgen : ∀ {k : ℕ} (ψ : L.BoundedFormula ℕ k),
      (ψ.subst σ).freeVarFinset ⊆ ψ.freeVarFinset.biUnion (fun y => (σ y).varFinset) := by
    intro k ψ
    have ht : ∀ {k : ℕ} (t : L.Term (ℕ ⊕ Fin k)),
        (t.subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr))).varFinsetLeft ⊆
        t.varFinsetLeft.biUnion (fun y => (σ y).varFinset) := by
      intro k t
      have hrel : ∀ (u : L.Term ℕ), (u.relabel (Sum.inl : ℕ → ℕ ⊕ Fin k)).varFinsetLeft ⊆
          u.varFinset := by
        intro u
        induction u with
        | var y => simp [Term.relabel, Term.varFinsetLeft, Term.varFinset]
        | func f us ih =>
          intro z hz
          simp only [Term.relabel, Term.varFinsetLeft, Term.varFinset, Finset.mem_biUnion,
            Finset.mem_univ, true_and] at hz ⊢
          obtain ⟨i, hi⟩ := hz; exact ⟨i, ih i hi⟩
      induction t with
      | var v =>
        cases v with
        | inl y =>
          intro z hz
          simp only [Term.subst, Sum.elim_inl, Function.comp_apply] at hz
          simp only [Term.varFinsetLeft, Finset.singleton_biUnion]
          exact hrel (σ y) hz
        | inr i => simp [Term.subst, Term.varFinsetLeft]
      | func f ts ih =>
        intro z hz
        simp only [Term.subst, Term.varFinsetLeft, Finset.mem_biUnion, Finset.mem_univ,
          true_and] at hz ⊢
        obtain ⟨i, hi⟩ := hz
        obtain ⟨y, hy, hzy⟩ := Finset.mem_biUnion.mp (ih i hi)
        exact ⟨y, ⟨i, hy⟩, hzy⟩
    induction ψ with
    | falsum => simp [BoundedFormula.subst, BoundedFormula.mapTermRel]
    | equal t₁ t₂ =>
      intro z hz
      simp only [BoundedFormula.subst, BoundedFormula.mapTermRel, BoundedFormula.freeVarFinset,
        Finset.mem_union] at hz
      rw [BoundedFormula.freeVarFinset, Finset.union_biUnion, Finset.mem_union]
      rcases hz with h1 | h2
      · exact Or.inl (ht t₁ h1)
      · exact Or.inr (ht t₂ h2)
    | rel R ts =>
      intro z hz
      simp only [BoundedFormula.subst, BoundedFormula.mapTermRel, BoundedFormula.freeVarFinset,
        Finset.mem_biUnion, Finset.mem_univ, true_and] at hz ⊢
      obtain ⟨i, hi⟩ := hz
      obtain ⟨y, hy, hzy⟩ := Finset.mem_biUnion.mp (ht (ts i) hi)
      exact ⟨y, ⟨i, hy⟩, hzy⟩
    | imp ψ₁ ψ₂ ih1 ih2 =>
      intro z hz
      simp only [BoundedFormula.subst, BoundedFormula.mapTermRel, BoundedFormula.freeVarFinset,
        Finset.mem_union] at hz
      rw [BoundedFormula.freeVarFinset, Finset.union_biUnion, Finset.mem_union]
      rcases hz with h1 | h2
      · exact Or.inl (ih1 h1)
      · exact Or.inr (ih2 h2)
    | all ψ ih =>
      simpa only [BoundedFormula.subst, BoundedFormula.mapTermRel, BoundedFormula.freeVarFinset,
        id_eq] using ih
  exact hgen φ

/-- Substituting `σ` into `bindVar x φ` equals `bindVar x'` of `φ` substituted by
`Function.update σ x (var x')`, for any `x'` fresh for `{σ y | y ∈ φ.freeVarFinset.erase x}`. -/
theorem bindVar_subst (x x' : ℕ) (φ : L.Formula ℕ) (σ : ℕ → L.Term ℕ)
    (hx' : ∀ y ∈ φ.freeVarFinset.erase x, x' ∉ (σ y).varFinset) :
    (bindVar x φ).subst σ = bindVar x' (φ.subst (Function.update σ x (Term.var x'))) := by
  have hgen : ∀ {k : ℕ} (ψ : L.BoundedFormula ℕ k),
      (∀ y ∈ ψ.freeVarFinset.erase x, x' ∉ (σ y).varFinset) →
      (BoundedFormula.relabel
        (fun y => if y = x then Sum.inr (0 : Fin 1) else Sum.inl y) ψ).subst σ =
      BoundedFormula.relabel (fun y => if y = x' then Sum.inr (0 : Fin 1) else Sum.inl y)
        (ψ.subst (Function.update σ x (Term.var x'))) := by
    intro k ψ hψ
    have ht : ∀ {k : ℕ} (t : L.Term (ℕ ⊕ Fin k)),
        (∀ y ∈ t.varFinsetLeft.erase x, x' ∉ (σ y).varFinset) →
        (t.relabel (BoundedFormula.relabelAux
          (fun y => if y = x then Sum.inr (0 : Fin 1) else Sum.inl y) k)).subst
            (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr)) =
        (t.subst (Sum.elim (Term.relabel Sum.inl ∘ Function.update σ x (Term.var x'))
          (Term.var ∘ Sum.inr))).relabel
            (BoundedFormula.relabelAux
              (fun y => if y = x' then Sum.inr (0 : Fin 1) else Sum.inl y) k) := by
      intro k t ht
      have hrel_u : ∀ (u : L.Term ℕ), x' ∉ u.varFinset →
          u.relabel (Sum.inl : ℕ → ℕ ⊕ Fin (1 + k)) =
          (u.relabel (Sum.inl : ℕ → ℕ ⊕ Fin k)).relabel
            (BoundedFormula.relabelAux
              (fun y => if y = x' then Sum.inr (0 : Fin 1) else Sum.inl y) k) := by
        intro u hu
        induction u with
        | var z =>
          have hzx : z ≠ x' := fun h => hu (by subst h; simp [Term.varFinset])
          simp [Term.relabel, BoundedFormula.relabelAux, hzx]
        | func f us ih =>
          simp only [Term.relabel]; congr 1; funext i
          exact ih i fun h => hu (by
            simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]
            exact ⟨i, h⟩)
      induction t with
      | var v =>
        cases v with
        | inl y =>
          by_cases hy : y = x
          · subst hy
            simp [Term.relabel, Term.subst, BoundedFormula.relabelAux, Function.update]
          · have hmem : y ∈ (Term.var (Sum.inl y) : L.Term (ℕ ⊕ Fin k)).varFinsetLeft.erase x := by
              simp [Term.varFinsetLeft, hy]
            have hny : x' ∉ (σ y).varFinset := ht y hmem
            simp only [Term.relabel, Term.subst, BoundedFormula.relabelAux, Sum.elim_inl,
              ite_eq_right hy, Sum.map_inl, Function.comp_apply, Function.update_of_ne hy]
            exact hrel_u (σ y) hny
        | inr j =>
          simp [Term.relabel, Term.subst, BoundedFormula.relabelAux]
      | func f ts ih =>
        simp only [Term.relabel, Term.subst]; congr 1; funext i
        exact ih i fun y hy => ht y (by
          rw [Finset.mem_erase] at hy ⊢
          refine ⟨hy.1, ?_⟩
          simp only [Term.varFinsetLeft, Finset.mem_biUnion, Finset.mem_univ, true_and]
          exact ⟨i, hy.2⟩)
    induction ψ with
    | falsum => rfl
    | equal t₁ t₂ =>
      simp only [BoundedFormula.relabel, BoundedFormula.subst, BoundedFormula.mapTermRel]
      rw [ht t₁ (fun y hy => hψ y (by
          rw [Finset.mem_erase] at hy ⊢; exact ⟨hy.1, Finset.mem_union_left _ hy.2⟩)),
        ht t₂ (fun y hy => hψ y (by
          rw [Finset.mem_erase] at hy ⊢; exact ⟨hy.1, Finset.mem_union_right _ hy.2⟩))]
    | rel R ts =>
      simp only [BoundedFormula.relabel, BoundedFormula.subst, BoundedFormula.mapTermRel]
      congr 1; funext i
      exact ht (ts i) fun y hy => hψ y (by
        rw [Finset.mem_erase] at hy ⊢
        refine ⟨hy.1, ?_⟩
        simp only [BoundedFormula.freeVarFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]
        exact ⟨i, hy.2⟩)
    | imp ψ₁ ψ₂ ih1 ih2 =>
      change ((BoundedFormula.relabel _ ψ₁).subst σ).imp
          ((BoundedFormula.relabel _ ψ₂).subst σ) =
        (BoundedFormula.relabel _ (ψ₁.subst _)).imp (BoundedFormula.relabel _ (ψ₂.subst _))
      rw [ih1 (fun y hy => hψ y (by
          rw [Finset.mem_erase] at hy ⊢; exact ⟨hy.1, Finset.mem_union_left _ hy.2⟩)),
        ih2 (fun y hy => hψ y (by
          rw [Finset.mem_erase] at hy ⊢; exact ⟨hy.1, Finset.mem_union_right _ hy.2⟩))]
    | all ψ ih =>
      rw [BoundedFormula.relabel_all,
        show ((∀' ψ).subst (Function.update σ x (Term.var x'))) =
          ∀' (ψ.subst (Function.update σ x (Term.var x'))) from rfl,
        BoundedFormula.relabel_all]
      exact congrArg BoundedFormula.all (ih hψ)
  exact hgen φ hx'

theorem allVar_subst (x x' : ℕ) (φ : L.Formula ℕ) (σ : ℕ → L.Term ℕ)
    (hx' : ∀ y ∈ φ.freeVarFinset.erase x, x' ∉ (σ y).varFinset) :
    (allVar x φ).subst σ = allVar x' (φ.subst (Function.update σ x (Term.var x'))) := by
  change ((bindVar x φ).subst σ).all = (bindVar x' (φ.subst _)).all
  exact congrArg BoundedFormula.all (bindVar_subst x x' φ σ hx')

theorem exVar_subst (x x' : ℕ) (φ : L.Formula ℕ) (σ : ℕ → L.Term ℕ)
    (hx' : ∀ y ∈ φ.freeVarFinset.erase x, x' ∉ (σ y).varFinset) :
    (exVar x φ).subst σ = exVar x' (φ.subst (Function.update σ x (Term.var x'))) := by
  change ((((bindVar x φ).subst σ).not).all).not =
    (((bindVar x' (φ.subst _)).not).all).not
  rw [bindVar_subst x x' φ σ hx']

theorem allVar_alpha (x x' : ℕ) (φ : L.Formula ℕ) (hx' : x' ∉ φ.freeVarFinset.erase x) :
    allVar x φ = allVar x' (subst1 x (Term.var x') φ) := by
  have h := allVar_subst x x' φ Term.var (fun y hy => by
    simp only [Term.varFinset, Finset.mem_singleton]
    intro heq; subst heq; exact hx' hy)
  rw [formula_subst_var] at h
  rw [h]; congr 1
  refine formula_subst_congr fun y _ => ?_
  by_cases hy : y = x
  · subst hy; simp [Function.update]
  · simp [Function.update, hy]


end SubstLemmas

end

end Papers.arxiv_2605_23805
