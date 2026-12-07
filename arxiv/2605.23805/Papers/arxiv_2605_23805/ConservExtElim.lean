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

public import Papers.arxiv_2605_23805.ConservExtGraph2
import Mathlib.Tactic.FinCases

/-!
# Formula Elimination Translation for Conservative Extensions (`arXiv:2605.23805`, Sec. 4)

This module defines the formula elimination map `elimF E : (extTacLang k E.ar).Formula ℕ →
L_TAC0.Formula ℕ` eliminating all extended function symbols via their `TAC⁰`-`esb` term graphs,
and proves:
- `elimF_freeVarFinset`: `(elimF E φ).freeVarFinset ⊆ φ.freeVarFinset`.
- `elimF_subst_iff`: under `termGraph E r w`, `elimF E (subst1 x r φ) ↔ subst1 x w (elimF E φ)`.
- `elimF_allVar_iff`, `elimF_exVar_iff`: quantifier commutation of `elimF` in `TAC⁰`.
- `elimF_embed_iff`: for base formulas `φ`, `elimF E (embedF φ) ↔ φ` in `TAC⁰`.
- `ext_elimF_iff`: for extended formulas `φ`, `embedF (elimF E φ) ↔ φ` in `ExtDerives pm E`.
-/

namespace Papers.arxiv_2605_23805

open FirstOrder FirstOrder.Language

public section

private theorem cast_head_ce {Γ : List (L_TAC0.Formula ℕ)} {φ ψ : L_TAC0.Formula ℕ}
    (h : φ = ψ) (d : Derives tac0Spec Γ [φ]) : Derives tac0Spec Γ [ψ] := h ▸ d

private theorem cast_l0_ce {Γ Δ : List (L_TAC0.Formula ℕ)} {φ ψ : L_TAC0.Formula ℕ}
    (h : φ = ψ) (d : Derives tac0Spec (φ :: Γ) Δ) : Derives tac0Spec (ψ :: Γ) Δ := h ▸ d

private theorem weakL_sub_ce {Γ₁ Γ₂ Δ : List (L_TAC0.Formula ℕ)} (h : ∀ φ ∈ Γ₁, φ ∈ Γ₂)
    (d : Derives tac0Spec Γ₁ Δ) : Derives tac0Spec Γ₂ Δ := d.weakL_subset h

private theorem cut1_ce {Γ Δ : List (L_TAC0.Formula ℕ)} (φ : L_TAC0.Formula ℕ)
    (d1 : Derives tac0Spec Γ [φ]) (d2 : Derives tac0Spec (φ :: Γ) Δ) :
    Derives tac0Spec Γ Δ :=
  Derives.cut (T := tac0Spec) φ
    (d1.weakR_subset (fun _ hx => (List.mem_singleton.mp hx) ▸ List.mem_cons_self)) d2

private theorem exL_ce {Γ Δ : List (L_TAC0.Formula ℕ)} (x a : ℕ) (φ : L_TAC0.Formula ℕ)
    (hΓ : FreshForList a Γ) (hΔ : FreshForList a Δ) (hφ : a ∉ (exVar x φ).freeVarFinset)
    (d : Derives tac0Spec (subst1 x (varT a) φ :: Γ) Δ) :
    Derives tac0Spec (exVar x φ :: Γ) Δ :=
  Derives.exL (T := tac0Spec) x a φ hΓ hΔ hφ d

private theorem subst_notMem_ce {L : FirstOrder.Language} {x : ℕ} {t s : L.Term ℕ}
    (hx : x ∉ t.varFinset) : t.subst (fun v => if v = x then s else Term.var v) = t :=
  substTerm1_of_notMem hx

private theorem fv_not_ce {L : FirstOrder.Language} (φ : L.Formula ℕ) :
    φ.not.freeVarFinset = φ.freeVarFinset := by
  change (φ.imp ⊥).freeVarFinset = _; simp [BoundedFormula.freeVarFinset]

private theorem fv_inf_ce {L : FirstOrder.Language} (φ ψ : L.Formula ℕ) :
    (φ ⊓ ψ).freeVarFinset = φ.freeVarFinset ∪ ψ.freeVarFinset := by
  change (φ.imp ψ.not).not.freeVarFinset = _
  rw [fv_not_ce]; simp only [BoundedFormula.freeVarFinset, Finset.union_empty]

private theorem fv_eqF_ce {b : Bool} {s t : (tacLang b).Term ℕ} {v : ℕ}
    (h : v ∈ (eqF s t).freeVarFinset) : v ∈ s.varFinset ∨ v ∈ t.varFinset := by
  change v ∈ (BoundedFormula.equal (s.relabel Sum.inl) (t.relabel Sum.inl)).freeVarFinset at h
  simp only [BoundedFormula.freeVarFinset, Finset.mem_union] at h
  exact h.imp (fun hm => relabel_varFinsetLeft_subset _ hm)
    (fun hm => relabel_varFinsetLeft_subset _ hm)

private theorem fv_leF_ce {b : Bool} {s t : (tacLang b).Term ℕ} {v : ℕ}
    (h : v ∈ (leF s t).freeVarFinset) : v ∈ s.varFinset ∨ v ∈ t.varFinset := by
  simp only [leF_eq_rel, Relations.formula, Relations.boundedFormula, BoundedFormula.freeVarFinset,
    Finset.mem_biUnion, Finset.mem_univ, true_and] at h
  obtain ⟨l, hl⟩ := h; fin_cases l
  · exact Or.inl (relabel_varFinsetLeft_subset _ hl)
  · exact Or.inr (relabel_varFinsetLeft_subset _ hl)

private theorem exVar_alpha_ce (x x' : ℕ) (φ : L_TAC0.Formula ℕ)
    (hx' : x' ∉ φ.freeVarFinset.erase x) :
    exVar x φ = exVar x' (subst1 x (varT x') φ) := by
  change (allVar x φ.not).not = (allVar x' (subst1 x (varT x') φ).not).not
  congr 1; exact allVar_alpha x x' φ.not (by rwa [fv_not_ce])

/-! ### Unlifting Terms in `ℕ ⊕ Fin 0` and Depth Preservation -/

/-- Drop the empty `Fin 0` summand from a `Term (ℕ ⊕ Fin 0)`. -/
@[expose] def unliftTerm {L : FirstOrder.Language} (t : L.Term (ℕ ⊕ Fin 0)) : L.Term ℕ :=
  t.relabel (Sum.elim id Fin.elim0)

theorem unliftTerm_relabel_inl {L : FirstOrder.Language} (t : L.Term ℕ) :
    unliftTerm (t.relabel (Sum.inl : ℕ → ℕ ⊕ Fin 0)) = t := by
  induction t with
  | var x => rfl
  | func f ts ih => simp only [unliftTerm, Term.relabel]; congr 1; funext i; exact ih i

theorem relabel_inl_unliftTerm {L : FirstOrder.Language} (t : L.Term (ℕ ⊕ Fin 0)) :
    (unliftTerm t).relabel (Sum.inl : ℕ → ℕ ⊕ Fin 0) = t := by
  induction t with
  | var v =>
    cases v with
    | inl x => rfl
    | inr i => exact Fin.elim0 i
  | func f ts ih => simp only [unliftTerm, Term.relabel]; congr 1; funext i; exact ih i

theorem unliftTerm_varFinset {L : FirstOrder.Language} (t : L.Term (ℕ ⊕ Fin 0)) :
    (unliftTerm t).varFinset = t.varFinsetLeft := by
  induction t with
  | var v =>
    cases v with
    | inl x => simp [unliftTerm, Term.relabel, Term.varFinset, Term.varFinsetLeft]
    | inr i => exact Fin.elim0 i
  | func f ts ih =>
    simp only [unliftTerm, Term.relabel, Term.varFinset, Term.varFinsetLeft]
    congr 1; funext i; exact ih i

theorem unliftTerm_subst {L : FirstOrder.Language} (t : L.Term (ℕ ⊕ Fin 0)) (σ : ℕ → L.Term ℕ) :
    unliftTerm (t.subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr))) =
      (unliftTerm t).subst σ := by
  induction t with
  | var v =>
    cases v with
    | inl x =>
      simp only [Term.subst, Sum.elim_inl, Function.comp_apply, unliftTerm_relabel_inl]
      rfl
    | inr i => exact Fin.elim0 i
  | func f ts ih =>
    simp only [unliftTerm, Term.relabel, Term.subst]; congr 1; funext i; exact ih i

theorem unliftTerm_embed {k : ℕ} {ar : Fin k → ℕ} (t : L_TAC0.Term (ℕ ⊕ Fin 0)) :
    unliftTerm (embedExtLang (ar := ar).onTerm t) = embedT (unliftTerm t) := by
  induction t with
  | var v =>
    cases v with
    | inl x => rfl
    | inr i => exact Fin.elim0 i
  | func f ts ih =>
    simp only [unliftTerm, Term.relabel, embedT_eq_onTerm,
      LHom.onTerm]; congr 1; funext i; exact ih i

theorem bfDepth_subst {L : FirstOrder.Language} :
    ∀ {m : ℕ} (φ : L.BoundedFormula ℕ m) (σ : ℕ → L.Term ℕ), bfDepth (φ.subst σ) = bfDepth φ
  | _, .falsum, _ => rfl
  | _, .equal _ _, _ => rfl
  | _, .rel _ _, _ => rfl
  | _, .imp φ ψ, σ => by
    change max (bfDepth (φ.subst σ)) (bfDepth (ψ.subst σ)) + 1 = _
    rw [bfDepth_subst φ σ, bfDepth_subst ψ σ]; rfl
  | _, .all φ, σ => by
    change bfDepth (φ.subst σ) + 1 = _
    rw [bfDepth_subst φ σ]; rfl

theorem bfDepth_embed {k : ℕ} {ar : Fin k → ℕ} :
    ∀ {m : ℕ} (φ : L_TAC0.BoundedFormula ℕ m),
      bfDepth (embedExtLang (ar := ar).onBoundedFormula φ) = bfDepth φ
  | _, .falsum => rfl
  | _, .equal _ _ => rfl
  | _, .rel _ _ => rfl
  | _, .imp φ ψ => by
    change max (bfDepth (embedExtLang.onBoundedFormula φ))
      (bfDepth (embedExtLang.onBoundedFormula ψ)) + 1 = _
    rw [bfDepth_embed φ, bfDepth_embed ψ]; rfl
  | _, .all φ => by
    change bfDepth (embedExtLang.onBoundedFormula φ) + 1 = _
    rw [bfDepth_embed φ]; rfl

theorem openAt_embed {k : ℕ} {ar : Fin k → ℕ} (x : ℕ) :
    ∀ {m : ℕ} (φ : L_TAC0.BoundedFormula ℕ (1 + m)),
      openAt x (embedExtLang (ar := ar).onBoundedFormula φ) =
        embedExtLang.onBoundedFormula (openAt x φ)
  | _, .falsum => by simp [LHom.onBoundedFormula]
  | m, .equal t₁ t₂ => by
    have hr : ∀ {n : ℕ} (t : L_TAC0.Term (ℕ ⊕ Fin (1 + n))),
        (embedExtLang (ar := ar).onTerm t).relabel (openMap x) =
          embedExtLang.onTerm (t.relabel (openMap x)) := by
      intro n t; induction t with
      | var _ => rfl
      | func f ts ih => simp only [Term.relabel, LHom.onTerm]; congr 1; funext i; exact ih i
    simp only [LHom.onBoundedFormula, Term.bdEqual, openAt_equal, hr]
  | m, .rel R ts => by
    have hr : ∀ {n : ℕ} (t : L_TAC0.Term (ℕ ⊕ Fin (1 + n))),
        (embedExtLang (ar := ar).onTerm t).relabel (openMap x) =
          embedExtLang.onTerm (t.relabel (openMap x)) := by
      intro n t; induction t with
      | var _ => rfl
      | func f ts ih => simp only [Term.relabel, LHom.onTerm]; congr 1; funext i; exact ih i
    simp only [LHom.onBoundedFormula, Relations.boundedFormula, openAt_rel]
    congr 1; funext i; exact hr (ts i)
  | _, .imp φ ψ => by
    simp only [LHom.onBoundedFormula, openAt_imp]
    congr 1
    · exact openAt_embed x φ
    · exact openAt_embed x ψ
  | m, .all φ => by
    simp only [LHom.onBoundedFormula, openAt_all]
    congr 1; exact openAt_embed x (m := m + 1) φ

theorem subst1_openAt_eq {L : FirstOrder.Language} (x y : ℕ) (ψ : L.BoundedFormula ℕ 1)
    (hx : x ∉ ψ.freeVarFinset) : subst1 x (Term.var y) (openAt x ψ) = openAt y ψ := by
  rw [← openAt_bindVar_eq_subst1 x y (openAt x ψ), bindVar_openAt_eq x ψ hx]

/-! ### Formula Elimination Translation `elimF` -/

/-- Eliminate extended function symbols from a formula `φ : (extTacLang k E.ar).Formula ℕ` into
`L_TAC0.Formula ℕ` using `termGraph E`. -/
@[expose] def elimF {pm : Option ℕ} {k : ℕ} (E : ExtDefSpec pm k)
    (φ : (extTacLang k E.ar).Formula ℕ) : L_TAC0.Formula ℕ :=
  match φ with
  | .falsum => ⊥
  | .equal t₁ t₂ =>
      let u₁ := unliftTerm t₁
      let u₂ := unliftTerm t₂
      let w₁ := max (u₁.varFinset.sup id) (u₂.varFinset.sup id) + 1
      let w₂ := w₁ + 1
      bdEx w₁ (boundTerm E u₁) (termGraph E u₁ (varT w₁) ⊓
        bdEx w₂ (boundTerm E u₂) (termGraph E u₂ (varT w₂) ⊓ eqF (varT w₁) (varT w₂)))
  | .rel .le ts =>
      let u₁ := unliftTerm (ts 0)
      let u₂ := unliftTerm (ts 1)
      let w₁ := max (u₁.varFinset.sup id) (u₂.varFinset.sup id) + 1
      let w₂ := w₁ + 1
      bdEx w₁ (boundTerm E u₁) (termGraph E u₁ (varT w₁) ⊓
        bdEx w₂ (boundTerm E u₂) (termGraph E u₂ (varT w₂) ⊓ leF (varT w₁) (varT w₂)))
  | .imp φ₁ φ₂ => (elimF E φ₁).imp (elimF E φ₂)
  | .all ψ =>
      let x := ψ.freeVarFinset.sup id + 1
      allVar x (elimF E (openAt x ψ))
termination_by bfDepth φ
decreasing_by
  · simp only [bfDepth_imp]; omega
  · simp only [bfDepth_imp]; omega
  · simp [bfDepth_openAt]

theorem elimF_falsum {pm : Option ℕ} {k : ℕ} (E : ExtDefSpec pm k) :
    elimF E (⊥ : (extTacLang k E.ar).Formula ℕ) = ⊥ := by
  change elimF E BoundedFormula.falsum = ⊥; rw [elimF]

theorem elimF_imp {pm : Option ℕ} {k : ℕ} (E : ExtDefSpec pm k)
    (φ₁ φ₂ : (extTacLang k E.ar).Formula ℕ) :
    elimF E (φ₁.imp φ₂) = (elimF E φ₁).imp (elimF E φ₂) := by
  rw [elimF]

theorem elimF_not {pm : Option ℕ} {k : ℕ} (E : ExtDefSpec pm k)
    (φ : (extTacLang k E.ar).Formula ℕ) :
    elimF E φ.not = (elimF E φ).not := by
  change elimF E (φ.imp ⊥) = (elimF E φ).imp ⊥
  rw [elimF_imp, elimF_falsum]

theorem elimF_and {pm : Option ℕ} {k : ℕ} (E : ExtDefSpec pm k)
    (φ₁ φ₂ : (extTacLang k E.ar).Formula ℕ) :
    elimF E (φ₁ ⊓ φ₂) = elimF E φ₁ ⊓ elimF E φ₂ := by
  change elimF E (φ₁.imp φ₂.not).not = ((elimF E φ₁).imp (elimF E φ₂).not).not
  rw [elimF_not, elimF_imp, elimF_not]

theorem elimF_or {pm : Option ℕ} {k : ℕ} (E : ExtDefSpec pm k)
    (φ₁ φ₂ : (extTacLang k E.ar).Formula ℕ) :
    elimF E (φ₁ ⊔ φ₂) = elimF E φ₁ ⊔ elimF E φ₂ := by
  change elimF E (φ₁.not.imp φ₂) = (elimF E φ₁).not.imp (elimF E φ₂)
  rw [elimF_imp, elimF_not]

theorem elimF_iff {pm : Option ℕ} {k : ℕ} (E : ExtDefSpec pm k)
    (φ₁ φ₂ : (extTacLang k E.ar).Formula ℕ) :
    elimF E (φ₁.iff φ₂) = (elimF E φ₁).iff (elimF E φ₂) := by
  change elimF E ((φ₁.imp φ₂) ⊓ (φ₂.imp φ₁)) = _
  rw [elimF_and, elimF_imp, elimF_imp]; rfl

theorem elimF_eqF {pm : Option ℕ} {k : ℕ} (E : ExtDefSpec pm k)
    (t₁ t₂ : (extTacLang k E.ar).Term ℕ) :
    let w₁ := max (t₁.varFinset.sup id) (t₂.varFinset.sup id) + 1
    let w₂ := w₁ + 1
    elimF E (eEqF t₁ t₂) =
      bdEx w₁ (boundTerm E t₁) (termGraph E t₁ (varT w₁) ⊓
        bdEx w₂ (boundTerm E t₂) (termGraph E t₂ (varT w₂) ⊓ eqF (varT w₁) (varT w₂))) := by
  simp only [Term.equal, Term.bdEqual]
  rw [elimF]
  simp only [unliftTerm_relabel_inl]; rfl

theorem elimF_leF {pm : Option ℕ} {k : ℕ} (E : ExtDefSpec pm k)
    (t₁ t₂ : (extTacLang k E.ar).Term ℕ) :
    let w₁ := max (t₁.varFinset.sup id) (t₂.varFinset.sup id) + 1
    let w₂ := w₁ + 1
    elimF E (eLeF t₁ t₂) =
      bdEx w₁ (boundTerm E t₁) (termGraph E t₁ (varT w₁) ⊓
        bdEx w₂ (boundTerm E t₂) (termGraph E t₂ (varT w₂) ⊓ leF (varT w₁) (varT w₂))) := by
  simp only [Relations.formula, Relations.boundedFormula]
  rw [elimF]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    unliftTerm_relabel_inl]; rfl

theorem elimF_all {pm : Option ℕ} {k : ℕ} (E : ExtDefSpec pm k)
    (ψ : (extTacLang k E.ar).BoundedFormula ℕ 1) :
    let x := ψ.freeVarFinset.sup id + 1
    elimF E ψ.all = allVar x (elimF E (openAt x ψ)) := by
  rw [elimF]

/-- Helper: `elimF E (eEqF t₁ t₂)` and `elimF E (eLeF t₁ t₂)` are `IsEsb tac0Spec`. -/
theorem elimF_eqF_isEsb {pm : Option ℕ} {k : ℕ} (E : ExtDefSpec pm k)
    (t₁ t₂ : (extTacLang k E.ar).Term ℕ) : IsEsb tac0Spec (elimF E (eEqF t₁ t₂)) := by
  rw [elimF_eqF]
  set w₁ := max (t₁.varFinset.sup id) (t₂.varFinset.sup id) + 1
  set w₂ := w₁ + 1
  have hw1 : w₁ ∉ t₁.varFinset := fun h => by
    have hle : w₁ ≤ t₁.varFinset.sup id := Finset.le_sup (f := id) h; omega
  have hw2 : w₂ ∉ t₂.varFinset := fun h => by
    have hle : w₂ ≤ t₂.varFinset.sup id := Finset.le_sup (f := id) h; omega
  exact IsEsb.exUniqueEx (T := tac0Spec) (fun h => hw1 (boundTerm_varFinset E t₁ h))
    (termGraph_isEsb E t₁ _)
    (IsEsb.exUniqueEx (T := tac0Spec) (fun h => hw2 (boundTerm_varFinset E t₂ h))
      (termGraph_isEsb E t₂ _) (IsEsb.equal _ _) (termGraph_exUnique E t₂ w₂ hw2))
    (termGraph_exUnique E t₁ w₁ hw1)

theorem elimF_leF_isEsb {pm : Option ℕ} {k : ℕ} (E : ExtDefSpec pm k)
    (t₁ t₂ : (extTacLang k E.ar).Term ℕ) : IsEsb tac0Spec (elimF E (eLeF t₁ t₂)) := by
  rw [elimF_leF]
  set w₁ := max (t₁.varFinset.sup id) (t₂.varFinset.sup id) + 1
  set w₂ := w₁ + 1
  have hw1 : w₁ ∉ t₁.varFinset := fun h => by
    have hle : w₁ ≤ t₁.varFinset.sup id := Finset.le_sup (f := id) h; omega
  have hw2 : w₂ ∉ t₂.varFinset := fun h => by
    have hle : w₂ ≤ t₂.varFinset.sup id := Finset.le_sup (f := id) h; omega
  exact IsEsb.exUniqueEx (T := tac0Spec) (fun h => hw1 (boundTerm_varFinset E t₁ h))
    (termGraph_isEsb E t₁ _)
    (IsEsb.exUniqueEx (T := tac0Spec) (fun h => hw2 (boundTerm_varFinset E t₂ h))
      (termGraph_isEsb E t₂ _) (IsEsb.le _ _) (termGraph_exUnique E t₂ w₂ hw2))
    (termGraph_exUnique E t₁ w₁ hw1)

/-- `elimF` never introduces new free variables. -/
theorem elimF_freeVarFinset {pm : Option ℕ} {k : ℕ} (E : ExtDefSpec pm k) :
    ∀ (φ : (extTacLang k E.ar).Formula ℕ), (elimF E φ).freeVarFinset ⊆ φ.freeVarFinset := by
  intro φ
  generalize hn : bfDepth φ = d
  induction d using Nat.strong_induction_on generalizing φ with
  | _ d ih =>
    cases φ with
    | falsum =>
      change (elimF E (⊥ : (extTacLang k E.ar).Formula ℕ)).freeVarFinset ⊆ _
      rw [elimF_falsum]; simp
    | equal t₁ t₂ =>
      have heq : BoundedFormula.equal t₁ t₂ = eEqF (unliftTerm t₁) (unliftTerm t₂) := by
        simp [Term.equal, Term.bdEqual, relabel_inl_unliftTerm]
      rw [heq, elimF_eqF]
      intro v hv
      set u₁ := unliftTerm t₁
      set u₂ := unliftTerm t₂
      set w₁ := max (u₁.varFinset.sup id) (u₂.varFinset.sup id) + 1
      set w₂ := w₁ + 1
      have hs1 := Finset.mem_erase.mp (freeVarFinset_exVar_subset w₁ _ hv)
      rw [fv_inf_ce, fv_inf_ce, Finset.mem_union, Finset.mem_union] at hs1
      have htarget : (eEqF u₁ u₂).freeVarFinset = u₁.varFinset ∪ u₂.varFinset := by
        ext z
        change z ∈ (BoundedFormula.equal (u₁.relabel Sum.inl)
          (u₂.relabel Sum.inl)).freeVarFinset ↔ _
        simp [BoundedFormula.freeVarFinset, ← unliftTerm_varFinset, unliftTerm_relabel_inl]
      rw [htarget, Finset.mem_union]
      rcases hs1.2 with hle1 | (hg1 | hrest)
      · rcases fv_leF_ce hle1 with h1 | h2
        · simp only [Term.varFinset, Finset.mem_singleton] at h1; exact absurd h1 hs1.1
        · exact Or.inl (boundTerm_varFinset E u₁ h2)
      · rcases Finset.mem_union.mp (termGraph_freeVarFinset E u₁ (varT w₁) hg1) with hw | hu
        · simp only [Term.varFinset, Finset.mem_singleton] at hw; exact absurd hw hs1.1
        · exact Or.inl hu
      · have hs2 := Finset.mem_erase.mp (freeVarFinset_exVar_subset w₂ _ hrest)
        rw [fv_inf_ce, fv_inf_ce, Finset.mem_union, Finset.mem_union] at hs2
        rcases hs2.2 with hle2 | (hg2 | heq12)
        · rcases fv_leF_ce hle2 with h1 | h2
          · simp only [Term.varFinset, Finset.mem_singleton] at h1; exact absurd h1 hs2.1
          · exact Or.inr (boundTerm_varFinset E u₂ h2)
        · rcases Finset.mem_union.mp (termGraph_freeVarFinset E u₂ (varT w₂) hg2) with hw | hu
          · simp only [Term.varFinset, Finset.mem_singleton] at hw; exact absurd hw hs2.1
          · exact Or.inr hu
        · rcases fv_eqF_ce heq12 with h1 | h2
          · simp only [Term.varFinset, Finset.mem_singleton] at h1; exact absurd h1 hs1.1
          · simp only [Term.varFinset, Finset.mem_singleton] at h2; exact absurd h2 hs2.1
    | rel R ts =>
      cases R
      have hle : BoundedFormula.rel TacRel.le ts =
          eLeF (unliftTerm (ts 0)) (unliftTerm (ts 1)) := by
        simp only [Relations.formula, Relations.boundedFormula]
        congr 1; funext i; fin_cases i <;> simp [relabel_inl_unliftTerm]
      rw [hle, elimF_leF]
      intro v hv
      set u₁ := unliftTerm (ts 0)
      set u₂ := unliftTerm (ts 1)
      set w₁ := max (u₁.varFinset.sup id) (u₂.varFinset.sup id) + 1
      set w₂ := w₁ + 1
      have hs1 := Finset.mem_erase.mp (freeVarFinset_exVar_subset w₁ _ hv)
      rw [fv_inf_ce, fv_inf_ce, Finset.mem_union, Finset.mem_union] at hs1
      have htarget : (eLeF u₁ u₂).freeVarFinset = u₁.varFinset ∪ u₂.varFinset := by
        ext z
        simp only [Relations.formula, Relations.boundedFormula, BoundedFormula.freeVarFinset,
          Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
        constructor
        · rintro ⟨l, hl⟩; fin_cases l
          · exact Or.inl (by simpa [← unliftTerm_varFinset, unliftTerm_relabel_inl] using hl)
          · exact Or.inr (by simpa [← unliftTerm_varFinset, unliftTerm_relabel_inl] using hl)
        · rintro (h | h)
          · exact ⟨0, by simpa [← unliftTerm_varFinset, unliftTerm_relabel_inl] using h⟩
          · exact ⟨1, by simpa [← unliftTerm_varFinset, unliftTerm_relabel_inl] using h⟩
      rw [htarget, Finset.mem_union]
      rcases hs1.2 with hle1 | (hg1 | hrest)
      · rcases fv_leF_ce hle1 with h1 | h2
        · simp only [Term.varFinset, Finset.mem_singleton] at h1; exact absurd h1 hs1.1
        · exact Or.inl (boundTerm_varFinset E u₁ h2)
      · rcases Finset.mem_union.mp (termGraph_freeVarFinset E u₁ (varT w₁) hg1) with hw | hu
        · simp only [Term.varFinset, Finset.mem_singleton] at hw; exact absurd hw hs1.1
        · exact Or.inl hu
      · have hs2 := Finset.mem_erase.mp (freeVarFinset_exVar_subset w₂ _ hrest)
        rw [fv_inf_ce, fv_inf_ce, Finset.mem_union, Finset.mem_union] at hs2
        rcases hs2.2 with hle2 | (hg2 | hle12)
        · rcases fv_leF_ce hle2 with h1 | h2
          · simp only [Term.varFinset, Finset.mem_singleton] at h1; exact absurd h1 hs2.1
          · exact Or.inr (boundTerm_varFinset E u₂ h2)
        · rcases Finset.mem_union.mp (termGraph_freeVarFinset E u₂ (varT w₂) hg2) with hw | hu
          · simp only [Term.varFinset, Finset.mem_singleton] at hw; exact absurd hw hs2.1
          · exact Or.inr hu
        · rcases fv_leF_ce hle12 with h1 | h2
          · simp only [Term.varFinset, Finset.mem_singleton] at h1; exact absurd h1 hs1.1
          · simp only [Term.varFinset, Finset.mem_singleton] at h2; exact absurd h2 hs2.1
    | imp φ₁ φ₂ =>
      rw [elimF_imp]
      have hd1 : bfDepth φ₁ < d := by simp at hn; omega
      have hd2 : bfDepth φ₂ < d := by simp at hn; omega
      exact Finset.union_subset_union (ih _ hd1 φ₁ rfl) (ih _ hd2 φ₂ rfl)
    | all ψ =>
      rw [elimF_all]
      set x := ψ.freeVarFinset.sup id + 1
      have hd : bfDepth (openAt (m := 0) x ψ) < d := by
        simp [bfDepth_openAt (m := 0)] at hn ⊢; omega
      intro v hv
      have hs := Finset.mem_erase.mp (freeVarFinset_allVar_subset x _ hv)
      have hm := openAt_freeVarFinset_subset (m := 0) x ψ (ih _ hd (openAt (m := 0) x ψ) rfl hs.2)
      rcases Finset.mem_insert.mp hm with rfl | hψ
      · exact absurd rfl hs.1
      · exact hψ

/-! ### Atomic Intro/Elim Helpers for `elimF E (eEqF t₁ t₂)` and `elimF E (eLeF t₁ t₂)` -/

private theorem fresh_pair_ce {k : ℕ} {ar : Fin k → ℕ} (t₁ t₂ : (extTacLang k ar).Term ℕ) :
    let w₁ := max (t₁.varFinset.sup id) (t₂.varFinset.sup id) + 1
    w₁ ∉ t₁.varFinset ∧ w₁ ∉ t₂.varFinset ∧ w₁ + 1 ∉ t₂.varFinset := by
  intro w₁
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have hle : w₁ ≤ t₁.varFinset.sup id := Finset.le_sup (f := id) h; omega
  · have hle : w₁ ≤ t₂.varFinset.sup id := Finset.le_sup (f := id) h; omega
  · have hle : w₁ + 1 ≤ t₂.varFinset.sup id := Finset.le_sup (f := id) h; omega

theorem derives_elimF_eqF_intro {pm : Option ℕ} {k : ℕ} (E : ExtDefSpec pm k)
    {Γ : List (L_TAC0.Formula ℕ)} (t₁ t₂ : (extTacLang k E.ar).Term ℕ) (s₁ s₂ : L_TAC0.Term ℕ)
    (hg1 : Derives tac0Spec Γ [termGraph E t₁ s₁])
    (hg2 : Derives tac0Spec Γ [termGraph E t₂ s₂])
    (heq : Derives tac0Spec Γ [eqF s₁ s₂]) :
    Derives tac0Spec Γ [elimF E (eEqF t₁ t₂)] := by
  set w₁ := max (t₁.varFinset.sup id) (t₂.varFinset.sup id) + 1
  set w₂ := w₁ + 1
  obtain ⟨hw1_t1, hw1_t2, hw2_t2⟩ := fresh_pair_ce t₁ t₂
  have hle1 : Derives tac0Spec Γ [leF s₁ (boundTerm E t₁)] :=
    cut1_ce _ hg1 (weakL_sub_ce (Γ₁ := [termGraph E t₁ s₁])
      (fun _ hφ => by rcases List.mem_singleton.mp hφ with rfl; exact List.mem_cons_self)
      (termGraph_le_bound E t₁ s₁))
  have hle2 : Derives tac0Spec Γ [leF s₂ (boundTerm E t₂)] :=
    cut1_ce _ hg2 (weakL_sub_ce (Γ₁ := [termGraph E t₂ s₂])
      (fun _ hφ => by rcases List.mem_singleton.mp hφ with rfl; exact List.mem_cons_self)
      (termGraph_le_bound E t₂ s₂))
  let u := max w₂ (max (s₁.varFinset.sup id) (s₂.varFinset.sup id)) + 1
  have hu_t2 : u ∉ t₂.varFinset := fun h => by
    have hle : u ≤ t₂.varFinset.sup id := Finset.le_sup (f := id) h; omega
  have halpha : bdEx w₂ (boundTerm E t₂) (termGraph E t₂ (varT w₂) ⊓ eqF (varT w₁) (varT w₂)) =
      bdEx u (boundTerm E t₂) (termGraph E t₂ (varT u) ⊓ eqF (varT w₁) (varT u)) := by
    rw [bdEx_eq_exVar, bdEx_eq_exVar, exVar_alpha_ce w₂ u _ (fun hm => by
      have hs := Finset.mem_erase.mp hm
      rw [fv_inf_ce, fv_inf_ce, Finset.mem_union, Finset.mem_union] at hs
      rcases hs.2 with hle | (hg | heq')
      · rcases fv_leF_ce hle with h1 | h2
        · simp only [Term.varFinset, Finset.mem_singleton] at h1; exact absurd h1 hs.1
        · exact hu_t2 (boundTerm_varFinset E t₂ h2)
      · rcases Finset.mem_union.mp (termGraph_freeVarFinset E t₂ (varT w₂) hg) with h | h
        · simp only [Term.varFinset, Finset.mem_singleton] at h; exact absurd h hs.1
        · exact hu_t2 h
      · rcases fv_eqF_ce heq' with h1 | h2
        · simp only [Term.varFinset, Finset.mem_singleton] at h1; omega
        · simp only [Term.varFinset, Finset.mem_singleton] at h2; exact absurd h2 hs.1)]
    congr 1
    change (leF _ _).subst _ ⊓
      (subst1 w₂ (varT u) (termGraph E t₂ (varT w₂)) ⊓ (eqF _ _).subst _) = _
    rw [subst_leF]; simp only [Term.subst, ↓reduceIte]
    rw [subst_notMem_ce (fun h => hw2_t2 (boundTerm_varFinset E t₂ h)),
      termGraph_subst1_out E t₂ w₂ (varT u) hw2_t2, subst_eqF]
    have hne : w₁ ≠ w₂ := by omega
    simp [Term.subst, hne]
  have hbody1 : subst1 w₁ s₁ (leF (varT w₁) (boundTerm E t₁) ⊓
      (termGraph E t₁ (varT w₁) ⊓
        bdEx u (boundTerm E t₂) (termGraph E t₂ (varT u) ⊓ eqF (varT w₁) (varT u)))) =
      leF s₁ (boundTerm E t₁) ⊓ (termGraph E t₁ s₁ ⊓
        exVar u (leF (varT u) (boundTerm E t₂) ⊓
          (termGraph E t₂ (varT u) ⊓ eqF s₁ (varT u)))) := by
    change (leF _ _).subst _ ⊓ (subst1 w₁ s₁ (termGraph E t₁ (varT w₁)) ⊓ (bdEx u _ _).subst _) = _
    rw [subst_leF]; simp only [Term.subst, ↓reduceIte]
    rw [subst_notMem_ce (fun h => hw1_t1 (boundTerm_varFinset E t₁ h)),
      termGraph_subst1_out E t₁ w₁ s₁ hw1_t1, bdEx_eq_exVar,
      exVar_subst u u _ (fun v => if v = w₁ then s₁ else varT v) (fun y hy => by
        have hyu : y ≠ u := (Finset.mem_erase.mp hy).1
        by_cases hyw : y = w₁
        · subst hyw; simp only [↓reduceIte]; intro h
          have hle : u ≤ s₁.varFinset.sup id := Finset.le_sup (f := id) h; omega
        · simp only [hyw, ↓reduceIte, Term.varFinset, Finset.mem_singleton]; exact hyu.symm)]
    have hupd : Function.update (fun v => if v = w₁ then s₁ else varT v) u (varT u) =
        fun v => if v = w₁ then s₁ else varT v := by
      funext v; by_cases hv : v = u
      · subst hv; have hne : u ≠ w₁ := (by omega); simp [Function.update, hne]
      · simp [Function.update, hv]
    rw [hupd]; congr 3
    change (leF _ _).subst _ ⊓ ((termGraph _ _ _).subst _ ⊓ (eqF _ _).subst _) = _
    rw [subst_leF, subst_notMem_ce (fun h => hw1_t2 (boundTerm_varFinset E t₂ h)),
      formula_subst_congr (φ := termGraph E t₂ (varT u)) (σ₂ := Term.var) (fun v hv => by
        have hne : v ≠ w₁ := by
          rcases Finset.mem_union.mp (termGraph_freeVarFinset E t₂ (varT u) hv) with h1 | h2
          · simp only [Term.varFinset, Finset.mem_singleton] at h1; omega
          · intro h; subst h; exact hw1_t2 h2
        simp [hne]), formula_subst_var, subst_eqF]
    have hne_uw : u ≠ w₁ := by omega
    simp [Term.subst, hne_uw]
  have hbody2 : subst1 u s₂ (leF (varT u) (boundTerm E t₂) ⊓
      (termGraph E t₂ (varT u) ⊓ eqF s₁ (varT u))) =
      leF s₂ (boundTerm E t₂) ⊓ (termGraph E t₂ s₂ ⊓ eqF s₁ s₂) := by
    change (leF _ _).subst _ ⊓ (subst1 u s₂ (termGraph E t₂ (varT u)) ⊓ (eqF _ _).subst _) = _
    rw [subst_leF]; simp only [Term.subst, ↓reduceIte]
    rw [subst_notMem_ce (fun h => hu_t2 (boundTerm_varFinset E t₂ h)),
      termGraph_subst1_out E t₂ u s₂ hu_t2, subst_eqF,
      subst_notMem_ce (fun h => by
        have hle : u ≤ s₁.varFinset.sup id := Finset.le_sup (f := id) h; omega)]
    simp [Term.subst]
  have heq' : elimF E (eEqF t₁ t₂) = bdEx w₁ (boundTerm E t₁) (termGraph E t₁ (varT w₁) ⊓
      bdEx u (boundTerm E t₂) (termGraph E t₂ (varT u) ⊓ eqF (varT w₁) (varT u))) := by
    rw [elimF_eqF, halpha]
  refine cast_head_ce heq'.symm
    (Derives.exR (T := tac0Spec) w₁ s₁ _ (cast_head_ce hbody1.symm
      (Derives.andR hle1 (Derives.andR hg1
        (Derives.exR (T := tac0Spec) u s₂ _ (cast_head_ce hbody2.symm
          (Derives.andR hle2 (Derives.andR hg2 heq))))))))

theorem derives_elimF_leF_intro {pm : Option ℕ} {k : ℕ} (E : ExtDefSpec pm k)
    {Γ : List (L_TAC0.Formula ℕ)} (t₁ t₂ : (extTacLang k E.ar).Term ℕ) (s₁ s₂ : L_TAC0.Term ℕ)
    (hg1 : Derives tac0Spec Γ [termGraph E t₁ s₁])
    (hg2 : Derives tac0Spec Γ [termGraph E t₂ s₂])
    (hle : Derives tac0Spec Γ [leF s₁ s₂]) :
    Derives tac0Spec Γ [elimF E (eLeF t₁ t₂)] := by
  set w₁ := max (t₁.varFinset.sup id) (t₂.varFinset.sup id) + 1
  set w₂ := w₁ + 1
  have hw1_t1 : w₁ ∉ t₁.varFinset := fun h => by
    have hle' : w₁ ≤ t₁.varFinset.sup id := Finset.le_sup (f := id) h; omega
  have hw1_t2 : w₁ ∉ t₂.varFinset := fun h => by
    have hle' : w₁ ≤ t₂.varFinset.sup id := Finset.le_sup (f := id) h; omega
  have hw2_t2 : w₂ ∉ t₂.varFinset := fun h => by
    have hle' : w₂ ≤ t₂.varFinset.sup id := Finset.le_sup (f := id) h; omega
  have hle1 : Derives tac0Spec Γ [leF s₁ (boundTerm E t₁)] :=
    cut1_ce _ hg1 (weakL_sub_ce (Γ₁ := [termGraph E t₁ s₁])
      (fun _ hφ => by rcases List.mem_singleton.mp hφ with rfl; exact List.mem_cons_self)
      (termGraph_le_bound E t₁ s₁))
  have hle2 : Derives tac0Spec Γ [leF s₂ (boundTerm E t₂)] :=
    cut1_ce _ hg2 (weakL_sub_ce (Γ₁ := [termGraph E t₂ s₂])
      (fun _ hφ => by rcases List.mem_singleton.mp hφ with rfl; exact List.mem_cons_self)
      (termGraph_le_bound E t₂ s₂))
  let u := max w₂ (max (s₁.varFinset.sup id) (s₂.varFinset.sup id)) + 1
  have hu_t2 : u ∉ t₂.varFinset := fun h => by
    have hle' : u ≤ t₂.varFinset.sup id := Finset.le_sup (f := id) h; omega
  have halpha : bdEx w₂ (boundTerm E t₂) (termGraph E t₂ (varT w₂) ⊓ leF (varT w₁) (varT w₂)) =
      bdEx u (boundTerm E t₂) (termGraph E t₂ (varT u) ⊓ leF (varT w₁) (varT u)) := by
    rw [bdEx_eq_exVar, bdEx_eq_exVar, exVar_alpha_ce w₂ u _ (fun hm => by
      have hs := Finset.mem_erase.mp hm
      rw [fv_inf_ce, fv_inf_ce, Finset.mem_union, Finset.mem_union] at hs
      rcases hs.2 with hle' | (hg | hle12)
      · rcases fv_leF_ce hle' with h1 | h2
        · simp only [Term.varFinset, Finset.mem_singleton] at h1; exact absurd h1 hs.1
        · exact hu_t2 (boundTerm_varFinset E t₂ h2)
      · rcases Finset.mem_union.mp (termGraph_freeVarFinset E t₂ (varT w₂) hg) with h | h
        · simp only [Term.varFinset, Finset.mem_singleton] at h; exact absurd h hs.1
        · exact hu_t2 h
      · rcases fv_leF_ce hle12 with h1 | h2
        · simp only [Term.varFinset, Finset.mem_singleton] at h1; omega
        · simp only [Term.varFinset, Finset.mem_singleton] at h2; exact absurd h2 hs.1)]
    congr 1
    change (leF _ _).subst _ ⊓
      (subst1 w₂ (varT u) (termGraph E t₂ (varT w₂)) ⊓ (leF _ _).subst _) = _
    rw [subst_leF]; simp only [Term.subst, ↓reduceIte]
    rw [subst_notMem_ce (fun h => hw2_t2 (boundTerm_varFinset E t₂ h)),
      termGraph_subst1_out E t₂ w₂ (varT u) hw2_t2, subst_leF]
    have hne : w₁ ≠ w₂ := by omega
    simp [Term.subst, hne]
  have hbody1 : subst1 w₁ s₁ (leF (varT w₁) (boundTerm E t₁) ⊓
      (termGraph E t₁ (varT w₁) ⊓
        bdEx u (boundTerm E t₂) (termGraph E t₂ (varT u) ⊓ leF (varT w₁) (varT u)))) =
      leF s₁ (boundTerm E t₁) ⊓ (termGraph E t₁ s₁ ⊓
        exVar u (leF (varT u) (boundTerm E t₂) ⊓
          (termGraph E t₂ (varT u) ⊓ leF s₁ (varT u)))) := by
    change (leF _ _).subst _ ⊓ (subst1 w₁ s₁ (termGraph E t₁ (varT w₁)) ⊓ (bdEx u _ _).subst _) = _
    rw [subst_leF]; simp only [Term.subst, ↓reduceIte]
    rw [subst_notMem_ce (fun h => hw1_t1 (boundTerm_varFinset E t₁ h)),
      termGraph_subst1_out E t₁ w₁ s₁ hw1_t1, bdEx_eq_exVar,
      exVar_subst u u _ (fun v => if v = w₁ then s₁ else varT v) (fun y hy => by
        have hyu : y ≠ u := (Finset.mem_erase.mp hy).1
        by_cases hyw : y = w₁
        · subst hyw; simp only [↓reduceIte]; intro h
          have hle' : u ≤ s₁.varFinset.sup id := Finset.le_sup (f := id) h; omega
        · simp only [hyw, ↓reduceIte, Term.varFinset, Finset.mem_singleton]; exact hyu.symm)]
    have hupd : Function.update (fun v => if v = w₁ then s₁ else varT v) u (varT u) =
        fun v => if v = w₁ then s₁ else varT v := by
      funext v; by_cases hv : v = u
      · subst hv; have hne : u ≠ w₁ := (by omega); simp [Function.update, hne]
      · simp [Function.update, hv]
    rw [hupd]; congr 3
    change (leF _ _).subst _ ⊓ ((termGraph _ _ _).subst _ ⊓ (leF _ _).subst _) = _
    rw [subst_leF, subst_notMem_ce (fun h => hw1_t2 (boundTerm_varFinset E t₂ h)),
      formula_subst_congr (φ := termGraph E t₂ (varT u)) (σ₂ := Term.var) (fun v hv => by
        have hne : v ≠ w₁ := by
          rcases Finset.mem_union.mp (termGraph_freeVarFinset E t₂ (varT u) hv) with h1 | h2
          · simp only [Term.varFinset, Finset.mem_singleton] at h1; omega
          · intro h; subst h; exact hw1_t2 h2
        simp [hne]), formula_subst_var, subst_leF]
    have hne_uw : u ≠ w₁ := by omega
    simp [Term.subst, hne_uw]
  have hbody2 : subst1 u s₂ (leF (varT u) (boundTerm E t₂) ⊓
      (termGraph E t₂ (varT u) ⊓ leF s₁ (varT u))) =
      leF s₂ (boundTerm E t₂) ⊓ (termGraph E t₂ s₂ ⊓ leF s₁ s₂) := by
    change (leF _ _).subst _ ⊓ (subst1 u s₂ (termGraph E t₂ (varT u)) ⊓ (leF _ _).subst _) = _
    rw [subst_leF]; simp only [Term.subst, ↓reduceIte]
    rw [subst_notMem_ce (fun h => hu_t2 (boundTerm_varFinset E t₂ h)),
      termGraph_subst1_out E t₂ u s₂ hu_t2, subst_leF,
      subst_notMem_ce (fun h => by
        have hle' : u ≤ s₁.varFinset.sup id := Finset.le_sup (f := id) h; omega)]
    simp [Term.subst]
  have heq' : elimF E (eLeF t₁ t₂) = bdEx w₁ (boundTerm E t₁) (termGraph E t₁ (varT w₁) ⊓
      bdEx u (boundTerm E t₂) (termGraph E t₂ (varT u) ⊓ leF (varT w₁) (varT u))) := by
    rw [elimF_leF, halpha]
  refine cast_head_ce heq'.symm
    (Derives.exR (T := tac0Spec) w₁ s₁ _ (cast_head_ce hbody1.symm
      (Derives.andR hle1 (Derives.andR hg1
        (Derives.exR (T := tac0Spec) u s₂ _ (cast_head_ce hbody2.symm
          (Derives.andR hle2 (Derives.andR hg2 hle))))))))

theorem derives_elimF_eqF_elim {pm : Option ℕ} {k : ℕ} (E : ExtDefSpec pm k)
    {Γ Δ : List (L_TAC0.Formula ℕ)} (t₁ t₂ : (extTacLang k E.ar).Term ℕ)
    (u₁ u₂ : ℕ) (hne : u₁ ≠ u₂)
    (hu1_t1 : u₁ ∉ t₁.varFinset) (hu1_t2 : u₁ ∉ t₂.varFinset)
    (hu2_t1 : u₂ ∉ t₁.varFinset) (hu2_t2 : u₂ ∉ t₂.varFinset)
    (hu1_Γ : FreshForList u₁ Γ) (hu1_Δ : FreshForList u₁ Δ)
    (hu2_Γ : FreshForList u₂ Γ) (hu2_Δ : FreshForList u₂ Δ)
    (hbody : Derives tac0Spec (termGraph E t₁ (varT u₁) :: termGraph E t₂ (varT u₂) ::
      eqF (varT u₁) (varT u₂) :: Γ) Δ) :
    Derives tac0Spec (elimF E (eEqF t₁ t₂) :: Γ) Δ := by
  set w₁ := max (t₁.varFinset.sup id) (t₂.varFinset.sup id) + 1
  set w₂ := w₁ + 1
  obtain ⟨hw1_t1, hw1_t2, hw2_t2⟩ := fresh_pair_ce t₁ t₂
  let v2 := max w₂ (max u₁ u₂) + 1
  have hv2_t2 : v2 ∉ t₂.varFinset := fun h => by
    have hle : v2 ≤ t₂.varFinset.sup id := Finset.le_sup (f := id) h; omega
  have halpha : bdEx w₂ (boundTerm E t₂) (termGraph E t₂ (varT w₂) ⊓ eqF (varT w₁) (varT w₂)) =
      bdEx v2 (boundTerm E t₂) (termGraph E t₂ (varT v2) ⊓ eqF (varT w₁) (varT v2)) := by
    rw [bdEx_eq_exVar, bdEx_eq_exVar, exVar_alpha_ce w₂ v2 _ (fun hm => by
      have hs := Finset.mem_erase.mp hm
      rw [fv_inf_ce, fv_inf_ce, Finset.mem_union, Finset.mem_union] at hs
      rcases hs.2 with hle | (hg | heq')
      · rcases fv_leF_ce hle with h1 | h2
        · simp only [Term.varFinset, Finset.mem_singleton] at h1; exact absurd h1 hs.1
        · exact hv2_t2 (boundTerm_varFinset E t₂ h2)
      · rcases Finset.mem_union.mp (termGraph_freeVarFinset E t₂ (varT w₂) hg) with h | h
        · simp only [Term.varFinset, Finset.mem_singleton] at h; exact absurd h hs.1
        · exact hv2_t2 h
      · rcases fv_eqF_ce heq' with h1 | h2
        · simp only [Term.varFinset, Finset.mem_singleton] at h1; omega
        · simp only [Term.varFinset, Finset.mem_singleton] at h2; exact absurd h2 hs.1)]
    congr 1
    change (leF _ _).subst _ ⊓
      (subst1 w₂ (varT v2) (termGraph E t₂ (varT w₂)) ⊓ (eqF _ _).subst _) = _
    rw [subst_leF]; simp only [Term.subst, ↓reduceIte]
    rw [subst_notMem_ce (fun h => hw2_t2 (boundTerm_varFinset E t₂ h)),
      termGraph_subst1_out E t₂ w₂ (varT v2) hw2_t2, subst_eqF]
    have hne' : w₁ ≠ w₂ := by omega
    simp [Term.subst, hne']
  have heq' : elimF E (eEqF t₁ t₂) = bdEx w₁ (boundTerm E t₁) (termGraph E t₁ (varT w₁) ⊓
      bdEx v2 (boundTerm E t₂) (termGraph E t₂ (varT v2) ⊓ eqF (varT w₁) (varT v2))) := by
    rw [elimF_eqF, halpha]
  refine cast_l0_ce heq'.symm ?_
  refine exL_ce w₁ u₁ _ hu1_Γ hu1_Δ (fun hm => by
    have hs := Finset.mem_erase.mp (freeVarFinset_exVar_subset w₁ _ hm)
    rw [fv_inf_ce, fv_inf_ce, Finset.mem_union, Finset.mem_union] at hs
    rcases hs.2 with hle1 | (hg1 | hrest)
    · rcases fv_leF_ce hle1 with h1 | h2
      · simp only [Term.varFinset, Finset.mem_singleton] at h1; exact absurd h1 hs.1
      · exact hu1_t1 (boundTerm_varFinset E t₁ h2)
    · rcases Finset.mem_union.mp (termGraph_freeVarFinset E t₁ (varT w₁) hg1) with h | h
      · simp only [Term.varFinset, Finset.mem_singleton] at h; exact absurd h hs.1
      · exact hu1_t1 h
    · have hs2 := Finset.mem_erase.mp (freeVarFinset_exVar_subset v2 _ hrest)
      rw [fv_inf_ce, fv_inf_ce, Finset.mem_union, Finset.mem_union] at hs2
      rcases hs2.2 with hle2 | (hg2 | heq12)
      · rcases fv_leF_ce hle2 with h1 | h2
        · simp only [Term.varFinset, Finset.mem_singleton] at h1; exact absurd h1 hs2.1
        · exact hu1_t2 (boundTerm_varFinset E t₂ h2)
      · rcases Finset.mem_union.mp (termGraph_freeVarFinset E t₂ (varT v2) hg2) with h | h
        · simp only [Term.varFinset, Finset.mem_singleton] at h; exact absurd h hs2.1
        · exact hu1_t2 h
      · rcases fv_eqF_ce heq12 with h1 | h2
        · simp only [Term.varFinset, Finset.mem_singleton] at h1; exact absurd h1 hs.1
        · simp only [Term.varFinset, Finset.mem_singleton] at h2; exact absurd h2 hs2.1) ?_
  have hbody1 : subst1 w₁ (varT u₁) (leF (varT w₁) (boundTerm E t₁) ⊓
      (termGraph E t₁ (varT w₁) ⊓
        bdEx v2 (boundTerm E t₂) (termGraph E t₂ (varT v2) ⊓ eqF (varT w₁) (varT v2)))) =
      leF (varT u₁) (boundTerm E t₁) ⊓ (termGraph E t₁ (varT u₁) ⊓
        exVar v2 (leF (varT v2) (boundTerm E t₂) ⊓
          (termGraph E t₂ (varT v2) ⊓ eqF (varT u₁) (varT v2)))) := by
    change (leF _ _).subst _ ⊓
      (subst1 w₁ (varT u₁) (termGraph E t₁ (varT w₁)) ⊓ (bdEx v2 _ _).subst _) = _
    rw [subst_leF]; simp only [Term.subst, ↓reduceIte]
    rw [subst_notMem_ce (fun h => hw1_t1 (boundTerm_varFinset E t₁ h)),
      termGraph_subst1_out E t₁ w₁ (varT u₁) hw1_t1, bdEx_eq_exVar,
      exVar_subst v2 v2 _ (fun v => if v = w₁ then varT u₁ else varT v) (fun y hy => by
        have hyv : y ≠ v2 := (Finset.mem_erase.mp hy).1
        by_cases hyw : y = w₁
        · subst hyw; simp only [↓reduceIte, Term.varFinset, Finset.mem_singleton]; omega
        · simp only [hyw, ↓reduceIte, Term.varFinset, Finset.mem_singleton]; exact hyv.symm)]
    have hupd : Function.update (fun v => if v = w₁ then (varT u₁ : L_TAC0.Term ℕ) else varT v)
        v2 (varT v2) = fun v => if v = w₁ then varT u₁ else varT v := by
      funext v; by_cases hv : v = v2
      · subst hv; have hne' : v2 ≠ w₁ := (by omega); simp [Function.update, hne']
      · simp [Function.update, hv]
    rw [hupd]; congr 3
    change (leF _ _).subst _ ⊓ ((termGraph _ _ _).subst _ ⊓ (eqF _ _).subst _) = _
    rw [subst_leF, subst_notMem_ce (fun h => hw1_t2 (boundTerm_varFinset E t₂ h)),
      formula_subst_congr (φ := termGraph E t₂ (varT v2)) (σ₂ := Term.var) (fun v hv => by
        have hne' : v ≠ w₁ := by
          rcases Finset.mem_union.mp (termGraph_freeVarFinset E t₂ (varT v2) hv) with h1 | h2
          · simp only [Term.varFinset, Finset.mem_singleton] at h1; omega
          · intro h; subst h; exact hw1_t2 h2
        simp [hne']), formula_subst_var, subst_eqF]
    have hne_vw : v2 ≠ w₁ := by omega
    simp [Term.subst, hne_vw]
  refine cast_l0_ce hbody1.symm (Derives.andL (.permL (List.Perm.swap _ _ _) (Derives.andL
    (.permL (List.Perm.swap _ _ _) ?_))))
  refine exL_ce v2 u₂ _ (fun φ hφ hm => by
      rcases List.mem_cons.mp hφ with rfl | hφ'
      · rcases Finset.mem_union.mp (termGraph_freeVarFinset E t₁ (varT u₁) hm) with h1 | h2
        · simp only [Term.varFinset, Finset.mem_singleton] at h1; exact hne h1.symm
        · exact hu2_t1 h2
      · rcases List.mem_cons.mp hφ' with rfl | hΓ
        · rcases fv_leF_ce hm with h1 | h2
          · simp only [Term.varFinset, Finset.mem_singleton] at h1; exact hne h1.symm
          · exact hu2_t1 (boundTerm_varFinset E t₁ h2)
        · exact hu2_Γ φ hΓ hm)
    hu2_Δ (fun hm => by
      have hs := Finset.mem_erase.mp (freeVarFinset_exVar_subset v2 _ hm)
      rw [fv_inf_ce, fv_inf_ce, Finset.mem_union, Finset.mem_union] at hs
      rcases hs.2 with hle2 | (hg2 | heq12)
      · rcases fv_leF_ce hle2 with h1 | h2
        · simp only [Term.varFinset, Finset.mem_singleton] at h1; exact absurd h1 hs.1
        · exact hu2_t2 (boundTerm_varFinset E t₂ h2)
      · rcases Finset.mem_union.mp (termGraph_freeVarFinset E t₂ (varT v2) hg2) with h1 | h2
        · simp only [Term.varFinset, Finset.mem_singleton] at h1; exact absurd h1 hs.1
        · exact hu2_t2 h2
      · rcases fv_eqF_ce heq12 with h1 | h2
        · simp only [Term.varFinset, Finset.mem_singleton] at h1; exact hne h1.symm
        · simp only [Term.varFinset, Finset.mem_singleton] at h2; exact absurd h2 hs.1) ?_
  have hbody2 : subst1 v2 (varT u₂) (leF (varT v2) (boundTerm E t₂) ⊓
      (termGraph E t₂ (varT v2) ⊓ eqF (varT u₁) (varT v2))) =
      leF (varT u₂) (boundTerm E t₂) ⊓ (termGraph E t₂ (varT u₂) ⊓ eqF (varT u₁) (varT u₂)) := by
    change (leF _ _).subst _ ⊓
      (subst1 v2 (varT u₂) (termGraph E t₂ (varT v2)) ⊓ (eqF _ _).subst _) = _
    rw [subst_leF]; simp only [Term.subst, ↓reduceIte]
    rw [subst_notMem_ce (fun h => hv2_t2 (boundTerm_varFinset E t₂ h)),
      termGraph_subst1_out E t₂ v2 (varT u₂) hv2_t2, subst_eqF]
    have hne_u1v : u₁ ≠ v2 := by omega
    simp [Term.subst, hne_u1v]
  refine cast_l0_ce hbody2.symm
    (Derives.andL (.permL (List.Perm.swap _ _ _) (Derives.andL ?_)))
  exact weakL_sub_ce
    (Γ₁ := termGraph E t₁ (varT u₁) :: termGraph E t₂ (varT u₂) :: eqF (varT u₁) (varT u₂) :: Γ)
    (fun _ hφ => by
      rcases List.mem_cons.mp hφ with rfl | h1
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          List.mem_cons_self))
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact List.mem_cons_self
        · rcases List.mem_cons.mp h2 with rfl | h3
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h3)))))
    hbody

theorem derives_elimF_leF_elim {pm : Option ℕ} {k : ℕ} (E : ExtDefSpec pm k)
    {Γ Δ : List (L_TAC0.Formula ℕ)} (t₁ t₂ : (extTacLang k E.ar).Term ℕ)
    (u₁ u₂ : ℕ) (hne : u₁ ≠ u₂)
    (hu1_t1 : u₁ ∉ t₁.varFinset) (hu1_t2 : u₁ ∉ t₂.varFinset)
    (hu2_t1 : u₂ ∉ t₁.varFinset) (hu2_t2 : u₂ ∉ t₂.varFinset)
    (hu1_Γ : FreshForList u₁ Γ) (hu1_Δ : FreshForList u₁ Δ)
    (hu2_Γ : FreshForList u₂ Γ) (hu2_Δ : FreshForList u₂ Δ)
    (hbody : Derives tac0Spec (termGraph E t₁ (varT u₁) :: termGraph E t₂ (varT u₂) ::
      leF (varT u₁) (varT u₂) :: Γ) Δ) :
    Derives tac0Spec (elimF E (eLeF t₁ t₂) :: Γ) Δ := by
  set w₁ := max (t₁.varFinset.sup id) (t₂.varFinset.sup id) + 1
  set w₂ := w₁ + 1
  obtain ⟨hw1_t1, hw1_t2, hw2_t2⟩ := fresh_pair_ce t₁ t₂
  let v2 := max w₂ (max u₁ u₂) + 1
  have hv2_t2 : v2 ∉ t₂.varFinset := fun h => by
    have hle : v2 ≤ t₂.varFinset.sup id := Finset.le_sup (f := id) h; omega
  have halpha : bdEx w₂ (boundTerm E t₂) (termGraph E t₂ (varT w₂) ⊓ leF (varT w₁) (varT w₂)) =
      bdEx v2 (boundTerm E t₂) (termGraph E t₂ (varT v2) ⊓ leF (varT w₁) (varT v2)) := by
    rw [bdEx_eq_exVar, bdEx_eq_exVar, exVar_alpha_ce w₂ v2 _ (fun hm => by
      have hs := Finset.mem_erase.mp hm
      rw [fv_inf_ce, fv_inf_ce, Finset.mem_union, Finset.mem_union] at hs
      rcases hs.2 with hle | (hg | hle12)
      · rcases fv_leF_ce hle with h1 | h2
        · simp only [Term.varFinset, Finset.mem_singleton] at h1; exact absurd h1 hs.1
        · exact hv2_t2 (boundTerm_varFinset E t₂ h2)
      · rcases Finset.mem_union.mp (termGraph_freeVarFinset E t₂ (varT w₂) hg) with h | h
        · simp only [Term.varFinset, Finset.mem_singleton] at h; exact absurd h hs.1
        · exact hv2_t2 h
      · rcases fv_leF_ce hle12 with h1 | h2
        · simp only [Term.varFinset, Finset.mem_singleton] at h1; omega
        · simp only [Term.varFinset, Finset.mem_singleton] at h2; exact absurd h2 hs.1)]
    congr 1
    change (leF _ _).subst _ ⊓
      (subst1 w₂ (varT v2) (termGraph E t₂ (varT w₂)) ⊓ (leF _ _).subst _) = _
    rw [subst_leF]; simp only [Term.subst, ↓reduceIte]
    rw [subst_notMem_ce (fun h => hw2_t2 (boundTerm_varFinset E t₂ h)),
      termGraph_subst1_out E t₂ w₂ (varT v2) hw2_t2, subst_leF]
    have hne' : w₁ ≠ w₂ := by omega
    simp [Term.subst, hne']
  have heq' : elimF E (eLeF t₁ t₂) = bdEx w₁ (boundTerm E t₁) (termGraph E t₁ (varT w₁) ⊓
      bdEx v2 (boundTerm E t₂) (termGraph E t₂ (varT v2) ⊓ leF (varT w₁) (varT v2))) := by
    rw [elimF_leF, halpha]
  refine cast_l0_ce heq'.symm ?_
  refine exL_ce w₁ u₁ _ hu1_Γ hu1_Δ (fun hm => by
    have hs := Finset.mem_erase.mp (freeVarFinset_exVar_subset w₁ _ hm)
    rw [fv_inf_ce, fv_inf_ce, Finset.mem_union, Finset.mem_union] at hs
    rcases hs.2 with hle1 | (hg1 | hrest)
    · rcases fv_leF_ce hle1 with h1 | h2
      · simp only [Term.varFinset, Finset.mem_singleton] at h1; exact absurd h1 hs.1
      · exact hu1_t1 (boundTerm_varFinset E t₁ h2)
    · rcases Finset.mem_union.mp (termGraph_freeVarFinset E t₁ (varT w₁) hg1) with h | h
      · simp only [Term.varFinset, Finset.mem_singleton] at h; exact absurd h hs.1
      · exact hu1_t1 h
    · have hs2 := Finset.mem_erase.mp (freeVarFinset_exVar_subset v2 _ hrest)
      rw [fv_inf_ce, fv_inf_ce, Finset.mem_union, Finset.mem_union] at hs2
      rcases hs2.2 with hle2 | (hg2 | hle12)
      · rcases fv_leF_ce hle2 with h1 | h2
        · simp only [Term.varFinset, Finset.mem_singleton] at h1; exact absurd h1 hs2.1
        · exact hu1_t2 (boundTerm_varFinset E t₂ h2)
      · rcases Finset.mem_union.mp (termGraph_freeVarFinset E t₂ (varT v2) hg2) with h | h
        · simp only [Term.varFinset, Finset.mem_singleton] at h; exact absurd h hs2.1
        · exact hu1_t2 h
      · rcases fv_leF_ce hle12 with h1 | h2
        · simp only [Term.varFinset, Finset.mem_singleton] at h1; exact absurd h1 hs.1
        · simp only [Term.varFinset, Finset.mem_singleton] at h2; exact absurd h2 hs2.1) ?_
  have hbody1 : subst1 w₁ (varT u₁) (leF (varT w₁) (boundTerm E t₁) ⊓
      (termGraph E t₁ (varT w₁) ⊓
        bdEx v2 (boundTerm E t₂) (termGraph E t₂ (varT v2) ⊓ leF (varT w₁) (varT v2)))) =
      leF (varT u₁) (boundTerm E t₁) ⊓ (termGraph E t₁ (varT u₁) ⊓
        exVar v2 (leF (varT v2) (boundTerm E t₂) ⊓
          (termGraph E t₂ (varT v2) ⊓ leF (varT u₁) (varT v2)))) := by
    change (leF _ _).subst _ ⊓
      (subst1 w₁ (varT u₁) (termGraph E t₁ (varT w₁)) ⊓ (bdEx v2 _ _).subst _) = _
    rw [subst_leF]; simp only [Term.subst, ↓reduceIte]
    rw [subst_notMem_ce (fun h => hw1_t1 (boundTerm_varFinset E t₁ h)),
      termGraph_subst1_out E t₁ w₁ (varT u₁) hw1_t1, bdEx_eq_exVar,
      exVar_subst v2 v2 _ (fun v => if v = w₁ then varT u₁ else varT v) (fun y hy => by
        have hyv : y ≠ v2 := (Finset.mem_erase.mp hy).1
        by_cases hyw : y = w₁
        · subst hyw; simp only [↓reduceIte, Term.varFinset, Finset.mem_singleton]; omega
        · simp only [hyw, ↓reduceIte, Term.varFinset, Finset.mem_singleton]; exact hyv.symm)]
    have hupd : Function.update (fun v => if v = w₁ then (varT u₁ : L_TAC0.Term ℕ) else varT v)
        v2 (varT v2) = fun v => if v = w₁ then varT u₁ else varT v := by
      funext v; by_cases hv : v = v2
      · subst hv; have hne' : v2 ≠ w₁ := (by omega); simp [Function.update, hne']
      · simp [Function.update, hv]
    rw [hupd]; congr 3
    change (leF _ _).subst _ ⊓ ((termGraph _ _ _).subst _ ⊓ (leF _ _).subst _) = _
    rw [subst_leF, subst_notMem_ce (fun h => hw1_t2 (boundTerm_varFinset E t₂ h)),
      formula_subst_congr (φ := termGraph E t₂ (varT v2)) (σ₂ := Term.var) (fun v hv => by
        have hne' : v ≠ w₁ := by
          rcases Finset.mem_union.mp (termGraph_freeVarFinset E t₂ (varT v2) hv) with h1 | h2
          · simp only [Term.varFinset, Finset.mem_singleton] at h1; omega
          · intro h; subst h; exact hw1_t2 h2
        simp [hne']), formula_subst_var, subst_leF]
    have hne_vw : v2 ≠ w₁ := by omega
    simp [Term.subst, hne_vw]
  refine cast_l0_ce hbody1.symm (Derives.andL (.permL (List.Perm.swap _ _ _) (Derives.andL
    (.permL (List.Perm.swap _ _ _) ?_))))
  refine exL_ce v2 u₂ _ (fun φ hφ hm => by
      rcases List.mem_cons.mp hφ with rfl | hφ'
      · rcases Finset.mem_union.mp (termGraph_freeVarFinset E t₁ (varT u₁) hm) with h1 | h2
        · simp only [Term.varFinset, Finset.mem_singleton] at h1; exact hne h1.symm
        · exact hu2_t1 h2
      · rcases List.mem_cons.mp hφ' with rfl | hΓ
        · rcases fv_leF_ce hm with h1 | h2
          · simp only [Term.varFinset, Finset.mem_singleton] at h1; exact hne h1.symm
          · exact hu2_t1 (boundTerm_varFinset E t₁ h2)
        · exact hu2_Γ φ hΓ hm)
    hu2_Δ (fun hm => by
      have hs := Finset.mem_erase.mp (freeVarFinset_exVar_subset v2 _ hm)
      rw [fv_inf_ce, fv_inf_ce, Finset.mem_union, Finset.mem_union] at hs
      rcases hs.2 with hle2 | (hg2 | hle12)
      · rcases fv_leF_ce hle2 with h1 | h2
        · simp only [Term.varFinset, Finset.mem_singleton] at h1; exact absurd h1 hs.1
        · exact hu2_t2 (boundTerm_varFinset E t₂ h2)
      · rcases Finset.mem_union.mp (termGraph_freeVarFinset E t₂ (varT v2) hg2) with h1 | h2
        · simp only [Term.varFinset, Finset.mem_singleton] at h1; exact absurd h1 hs.1
        · exact hu2_t2 h2
      · rcases fv_leF_ce hle12 with h1 | h2
        · simp only [Term.varFinset, Finset.mem_singleton] at h1; exact hne h1.symm
        · simp only [Term.varFinset, Finset.mem_singleton] at h2; exact absurd h2 hs.1) ?_
  have hbody2 : subst1 v2 (varT u₂) (leF (varT v2) (boundTerm E t₂) ⊓
      (termGraph E t₂ (varT v2) ⊓ leF (varT u₁) (varT v2))) =
      leF (varT u₂) (boundTerm E t₂) ⊓ (termGraph E t₂ (varT u₂) ⊓ leF (varT u₁) (varT u₂)) := by
    change (leF _ _).subst _ ⊓
      (subst1 v2 (varT u₂) (termGraph E t₂ (varT v2)) ⊓ (leF _ _).subst _) = _
    rw [subst_leF]; simp only [Term.subst, ↓reduceIte]
    rw [subst_notMem_ce (fun h => hv2_t2 (boundTerm_varFinset E t₂ h)),
      termGraph_subst1_out E t₂ v2 (varT u₂) hv2_t2, subst_leF]
    have hne_u1v : u₁ ≠ v2 := by omega
    simp [Term.subst, hne_u1v]
  refine cast_l0_ce hbody2.symm
    (Derives.andL (.permL (List.Perm.swap _ _ _) (Derives.andL ?_)))
  exact weakL_sub_ce
    (Γ₁ := termGraph E t₁ (varT u₁) :: termGraph E t₂ (varT u₂) :: leF (varT u₁) (varT u₂) :: Γ)
    (fun _ hφ => by
      rcases List.mem_cons.mp hφ with rfl | h1
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          List.mem_cons_self))
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact List.mem_cons_self
        · rcases List.mem_cons.mp h2 with rfl | h3
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h3)))))
    hbody


end

end Papers.arxiv_2605_23805
