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

public import Papers.arxiv_2605_23805.ConservExtGraph
import Mathlib.Tactic.FinCases

/-!
# Embedding and Substitution Equivalence of Term Graphs (`arXiv:2605.23805`, Sec. 4)

This module proves the remaining term-graph equivalence theorems needed for formula elimination:
- `termGraph_embed_mp`, `termGraph_embed_mpr`: for base `t`, `termGraph E (embedT t) s ↔ s = t`
  in `TAC⁰`.
- `ext_termGraph_mp`, `ext_termGraph_mpr`: for every extended term `t`,
  `embedF (termGraph E t s) ↔ embedT s = t` in `ExtDerives pm E`.
- `termGraph_subst_mp`, `termGraph_subst_mpr`: substitution invariance of `termGraph` under a
  term-graph hypothesis `termGraph E r w`.
-/

namespace Papers.arxiv_2605_23805

open FirstOrder FirstOrder.Language

public section

private theorem subst_notMem_cg2 {L : Language} {x : ℕ} {t s : L.Term ℕ} (hx : x ∉ t.varFinset) :
    t.subst (fun v => if v = x then s else Term.var v) = t := substTerm1_of_notMem hx

private theorem cut1_cg2 {Γ Δ : List (L_TAC0.Formula ℕ)} (φ : L_TAC0.Formula ℕ)
    (h1 : Derives tac0Spec Γ [φ]) (h2 : Derives tac0Spec (φ :: Γ) Δ) : Derives tac0Spec Γ Δ :=
  Derives.cut (T := tac0Spec) φ
    (h1.weakR_subset fun _ h => by rcases List.mem_singleton.mp h with rfl; exact .head _) h2

private theorem cast_head_cg2 {Γ : List (L_TAC0.Formula ℕ)} {φ ψ : L_TAC0.Formula ℕ}
    (h : φ = ψ) (d : Derives tac0Spec Γ [φ]) : Derives tac0Spec Γ [ψ] := h ▸ d

private theorem cast_l0_cg2 {Γ Δ : List (L_TAC0.Formula ℕ)} {φ ψ : L_TAC0.Formula ℕ}
    (h : φ = ψ) (d : Derives tac0Spec (φ :: Γ) Δ) : Derives tac0Spec (ψ :: Γ) Δ := h ▸ d

private theorem cast_seq_cg2 {Γ₁ Γ₂ Δ₁ Δ₂ : List (L_TAC0.Formula ℕ)}
    (hΓ : Γ₁ = Γ₂) (hΔ : Δ₁ = Δ₂) (d : Derives tac0Spec Γ₁ Δ₁) :
    Derives tac0Spec Γ₂ Δ₂ := hΓ ▸ hΔ ▸ d

private theorem subst_eEqF_cg2 {k : ℕ} {ar : Fin k → ℕ}
    (t₁ t₂ : (extTacLang k ar).Term ℕ) (σ : ℕ → (extTacLang k ar).Term ℕ) :
    (eEqF t₁ t₂).subst σ = eEqF (t₁.subst σ) (t₂.subst σ) := by
  have ht : ∀ t : (extTacLang k ar).Term ℕ,
      (t.relabel (Sum.inl : ℕ → ℕ ⊕ Fin 0)).subst
        (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr)) =
      (t.subst σ).relabel Sum.inl := by
    intro t; induction t with
    | var v => rfl
    | func f ts ih => simp only [Term.relabel, Term.subst]; congr 1; funext j; exact ih j
  change BoundedFormula.equal _ _ = BoundedFormula.equal _ _; dsimp only; rw [ht, ht]

private theorem ext_cut1_cg2 {pm : Option ℕ} {k : ℕ} {E : ExtDefSpec pm k}
    {Γ Δ : List ((extTacLang k E.ar).Formula ℕ)} (φ : (extTacLang k E.ar).Formula ℕ)
    (h1 : ExtDerives pm E Γ [φ]) (h2 : ExtDerives pm E (φ :: Γ) Δ) : ExtDerives pm E Γ Δ :=
  ExtDerives.cut φ
    (h1.weakR_subset fun _ h => by rcases List.mem_singleton.mp h with rfl; exact .head _) h2

private theorem weakL0_cg2 {Γ Δ : List (L_TAC0.Formula ℕ)} (h : Derives tac0Spec [] Δ) :
    Derives tac0Spec Γ Δ := h.weakL_subset fun _ hφ => by simp at hφ

private theorem weakL_sub_cg2 {Γ Γ' Δ : List (L_TAC0.Formula ℕ)}
    (hsub : ∀ φ ∈ Γ, φ ∈ Γ') (h : Derives tac0Spec Γ Δ) : Derives tac0Spec Γ' Δ :=
  h.weakL_subset hsub

private theorem of_mem_cg2 {Γ Δ : List (L_TAC0.Formula ℕ)} {φ : L_TAC0.Formula ℕ}
    (h1 : φ ∈ Γ) (h2 : φ ∈ Δ) : Derives tac0Spec Γ Δ := Derives.of_mem (T := tac0Spec) h1 h2

private theorem exL_cg2 {Γ Δ : List (L_TAC0.Formula ℕ)} (x y : ℕ) (φ : L_TAC0.Formula ℕ)
    (hΓ : FreshForList y Γ) (hΔ : FreshForList y Δ) (hφ : y ∉ (exVar x φ).freeVarFinset)
    (h : Derives tac0Spec (subst1 x (varT y) φ :: Γ) Δ) : Derives tac0Spec (exVar x φ :: Γ) Δ :=
  Derives.exL (T := tac0Spec) x y φ hΓ hΔ hφ h

private theorem subst_d_cg2 {Γ Δ : List (L_TAC0.Formula ℕ)}
    (σ : ℕ → L_TAC0.Term ℕ) (h : Derives tac0Spec Γ Δ) :
    Derives tac0Spec (Γ.map (fun φ : L_TAC0.Formula ℕ => (φ.subst σ : L_TAC0.Formula ℕ)))
      (Δ.map (fun φ : L_TAC0.Formula ℕ => (φ.subst σ : L_TAC0.Formula ℕ))) :=
  Derives.subst (T := tac0Spec) σ h

private theorem eqRw1_cg2 {Γ : List (L_TAC0.Formula ℕ)} (x : ℕ) (s t : L_TAC0.Term ℕ)
    (φ : L_TAC0.Formula ℕ) (h1 : Derives tac0Spec Γ [eqF s t])
    (h2 : Derives tac0Spec Γ [subst1 x s φ]) : Derives tac0Spec Γ [subst1 x t φ] :=
  Derives.eqRewriteR (T := tac0Spec) x s t φ h1 h2

private theorem ext_weakL0_cg2 {pm : Option ℕ} {k : ℕ} {E : ExtDefSpec pm k}
    {Γ Δ : List ((extTacLang k E.ar).Formula ℕ)} (h : ExtDerives pm E [] Δ) :
    ExtDerives pm E Γ Δ := h.weakL_subset fun _ hφ => by simp at hφ

/-! ### Base-Term Graph Equivalence (`termGraph_embed_mp` / `termGraph_embed_mpr`) -/

/-- Every base term `t` satisfies its own graph `termGraph E (embedT t) t` in `TAC⁰`. -/
theorem termGraph_embed_self {pm : Option ℕ} {k : ℕ} (E : ExtDefSpec pm k) (t : L_TAC0.Term ℕ) :
    Derives tac0Spec [] [termGraph E (embedT t) t] := by
  induction t with
  | var v =>
    rw [embedT_var, termGraph_var]; exact .eqRefl (T := tac0Spec) (varT v)
  | @func m f ts ih =>
    have hfun : embedT (ar := E.ar) (Term.func f ts) =
        Term.func (ExtTacFunc.base f) (fun j => embedT (ts j)) := rfl
    rw [hfun]
    let out0 := (Term.func (ExtTacFunc.base f) (fun j => embedT (ts j)) :
      (extTacLang k E.ar).Term ℕ).varFinset.sup id + 1
    let baseIdx := out0 + 1
    have hts_lt : ∀ j : Fin m, ∀ v ∈ (ts j).varFinset, v < out0 := fun j v hv => by
      have hm : v ∈ (Term.func (ExtTacFunc.base f)
          fun j => embedT (ar := E.ar) (ts j)).varFinset := by
        simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and, embedT_varFinset]
        exact ⟨j, hv⟩
      have hle : v ≤ (Term.func (ExtTacFunc.base f)
          fun j => embedT (ar := E.ar) (ts j)).varFinset.sup id := Finset.le_sup (f := id) hm
      omega
    rw [termGraph_func_eq E (ExtTacFunc.base f) (fun j => embedT (ts j)) (Term.func f ts)
      (fun j hm => by
        simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and] at hm
        obtain ⟨j', hj'⟩ := hm
        have := hts_lt j' _ hj'
        simp only [out0, Term.varFinset] at this; omega)]
    let gs : Fin m → ℕ × L_TAC0.Term ℕ × L_TAC0.Formula ℕ := fun j =>
      (baseIdx + j.val, boundTerm E (embedT (ts j)),
        termGraph E (embedT (ts j)) (varT (baseIdx + j.val)))
    have hdist_gs : Function.Injective (fun j => (gs j).1) := fun j₁ j₂ h => by
      simp only [gs] at h; exact Fin.ext (by omega)
    refine derives_foldBdEx_intro gs _ ts hdist_gs
      (fun j₁ j₂ hm => by
        have hmem := boundTerm_varFinset E (embedT (ts j₂)) hm
        rw [embedT_varFinset] at hmem
        have := hts_lt j₂ _ hmem; simp only [gs, baseIdx] at *; omega)
      (fun j₁ j₂ hne hm => by
        rcases Finset.mem_union.mp (termGraph_freeVarFinset E (embedT (ts j₂)) _ hm) with hv | ht
        · simp only [gs, Term.varFinset, Finset.mem_singleton] at hv
          exact hne (Fin.ext (by omega))
        · rw [embedT_varFinset] at ht
          have := hts_lt j₂ _ ht; simp only [gs, baseIdx] at *; omega)
      (fun j₁ j₂ hm => by
        have := hts_lt j₂ _ hm; simp only [gs, baseIdx] at *; omega)
      (fun j => derives_le_boundTerm_embed E (ts j))
      (fun j => cast_head_cg2
        (termGraph_subst1_out E (embedT (ts j)) (baseIdx + j.val) (ts j) (fun hm => by
          rw [embedT_varFinset] at hm; have := hts_lt j _ hm; simp only [baseIdx] at *; omega)).symm
        (ih j)) ?_
    have hinner : (eqF (Term.func f ts) (Term.func f fun j => varT (baseIdx + j.val))).subst
        (finSubst (fun j => (gs j).1) ts) = eqF (Term.func f ts) (Term.func f ts) := by
      rw [subst_eqF]
      have hl : (Term.func f ts).subst (finSubst (fun j => (gs j).1) ts) = Term.func f ts := by
        refine (term_subst_congr (σ₂ := Term.var) fun v hv => ?_).trans (term_subst_var _)
        simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and] at hv
        obtain ⟨j', hj'⟩ := hv
        refine finSubst_apply_ne fun j heq => by
          have := hts_lt j' _ hj'; simp only [gs, baseIdx] at *; omega
      have hr : (Term.func f fun j => varT (baseIdx + j.val)).subst
          (finSubst (fun j => (gs j).1) ts) = Term.func f ts := by
        simp only [Term.subst]; congr 1; funext j; exact finSubst_apply_eq hdist_gs j
      rw [hl, hr]
    exact cast_head_cg2 hinner.symm (.eqRefl (T := tac0Spec) (Term.func f ts))

theorem termGraph_embed_mp {pm : Option ℕ} {k : ℕ} (E : ExtDefSpec pm k)
    (t s : L_TAC0.Term ℕ) :
    Derives tac0Spec [termGraph E (embedT t) s] [eqF s t] :=
  cut1_cg2 (termGraph E (embedT t) t) (weakL0_cg2 (termGraph_embed_self E t))
    (weakL_sub_cg2 (Γ := [termGraph E (embedT t) s, termGraph E (embedT t) t])
      (fun _ hφ => by
        rcases List.mem_cons.mp hφ with rfl | hφ'
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rcases List.mem_singleton.mp hφ' with rfl; exact List.mem_cons_self)
      (termGraph_uniq E (embedT t) s t))

theorem termGraph_embed_mpr {pm : Option ℕ} {k : ℕ} (E : ExtDefSpec pm k)
    (t s : L_TAC0.Term ℕ) :
    Derives tac0Spec [eqF s t] [termGraph E (embedT t) s] := by
  let u := max (t.varFinset.sup id) (s.varFinset.sup id) + 1
  have hu_t : u ∉ (embedT (ar := E.ar) t).varFinset := by
    rw [embedT_varFinset]; intro h
    have hle : u ≤ t.varFinset.sup id := Finset.le_sup (f := id) h; omega
  have hsym : Derives tac0Spec [eqF s t] [eqF t s] := Derives.eqSymm (T := tac0Spec) s t
  have hself : Derives tac0Spec [eqF s t] [subst1 u t (termGraph E (embedT t) (varT u))] :=
    cast_head_cg2 (termGraph_subst1_out E (embedT t) u t hu_t).symm
      (weakL0_cg2 (termGraph_embed_self E t))
  exact cast_head_cg2 (termGraph_subst1_out E (embedT t) u s hu_t)
    (eqRw1_cg2 u t s (termGraph E (embedT t) (varT u)) hsym hself)

/-! ### Extended-Theory Graph Equivalence (`ext_termGraph_mp` / `ext_termGraph_mpr`) -/

/-- Eliminate an embedded `foldBdEx` on the left in `ExtDerives pm E`. -/
theorem ext_foldBdEx_elim {pm : Option ℕ} {k : ℕ} {E : ExtDefSpec pm k}
    {Γ Δ : List ((extTacLang k E.ar).Formula ℕ)} {m : ℕ}
    (gs : Fin m → ℕ × L_TAC0.Term ℕ × L_TAC0.Formula ℕ) (inner : L_TAC0.Formula ℕ)
    (us : Fin m → ℕ)
    (hdist_g : Function.Injective (fun j => (gs j).1))
    (hdist_u : Function.Injective us)
    (hb_fresh : ∀ j₁ j₂ : Fin m, (gs j₁).1 ∉ (gs j₂).2.1.varFinset)
    (hg_fresh : ∀ j₁ j₂ : Fin m, j₁ ≠ j₂ → (gs j₁).1 ∉ (gs j₂).2.2.freeVarFinset)
    (hu_ne_g : ∀ j₁ j₂ : Fin m, us j₁ ≠ (gs j₂).1)
    (hu_b : ∀ j₁ j₂ : Fin m, us j₁ ∉ (gs j₂).2.1.varFinset)
    (hu_g : ∀ j₁ j₂ : Fin m, us j₁ ∉ (gs j₂).2.2.freeVarFinset)
    (hu_in : ∀ j : Fin m, us j ∉ inner.freeVarFinset)
    (hu_Γ : ∀ j : Fin m, FreshForList (us j) Γ)
    (hu_Δ : ∀ j : Fin m, FreshForList (us j) Δ)
    (hbody : ExtDerives pm E
      ((List.ofFn fun j => eLeF (eVarT (us j)) (embedT (gs j).2.1)) ++
        (List.ofFn fun j => embedF (subst1 (gs j).1 (varT (us j)) (gs j).2.2)) ++
        embedF (inner.subst (finSubst (fun j => (gs j).1) (fun j => varT (us j)))) :: Γ) Δ) :
    ExtDerives pm E (embedF (foldBdEx m gs inner) :: Γ) Δ := by
  induction m generalizing Γ inner with
  | zero =>
    have hfn : finSubst (L := L_TAC0) (fun j : Fin 0 => (gs j).1) (fun j => varT (us j)) =
        Term.var := by funext v; exact finSubst_apply_ne (fun j => Fin.elim0 j)
    simp only [foldBdEx_zero, List.ofFn_zero, List.nil_append, hfn, formula_subst_var] at hbody ⊢
    exact hbody
  | succ m ih =>
    simp only [foldBdEx_succ]
    set w := (gs (Fin.last m)).1
    set b := (gs (Fin.last m)).2.1
    set g := (gs (Fin.last m)).2.2
    set u := us (Fin.last m)
    rw [embedF_bdEx]
    refine ExtDerives.exL w u _ (hu_Γ (Fin.last m)) (hu_Δ (Fin.last m)) (fun hm => by
      change u ∈ (eBdEx w (embedT b)
        (embedF (g ⊓ foldBdEx m (fun j => gs j.castSucc) inner))).freeVarFinset at hm
      rw [← embedF_bdEx, embedF_freeVarFinset] at hm
      rcases foldBdEx_freeVarFinset gs inner hm with ⟨hin, _⟩ | ⟨j, _, hb | hg'⟩
      · exact hu_in (Fin.last m) hin
      · exact hu_b (Fin.last m) j hb
      · exact hu_g (Fin.last m) j hg') ?_
    have hrew : subst1 w (eVarT (ar := E.ar) u) (eLeF (eVarT w) (embedT b) ⊓
        embedF (g ⊓ foldBdEx m (fun j => gs j.castSucc) inner)) =
        eLeF (eVarT u) (embedT b) ⊓
          (embedF (subst1 w (varT u) g) ⊓
            embedF (foldBdEx m (fun j => gs j.castSucc) (subst1 w (varT u) inner))) := by
      rw [← embedF_varT (ar := E.ar) u, ← embedF_varT (ar := E.ar) w, ← embedF_leF, ← embedF_leF]
      change subst1 w (embedT (varT u))
        (embedF (leF (varT w) b ⊓ (g ⊓ foldBdEx m (fun j => gs j.castSucc) inner))) = _
      rw [← embedF_subst1]
      change embedF ((leF (varT w) b).subst _ ⊓ (subst1 w (varT u) g ⊓
        subst1 w (varT u) (foldBdEx m (fun j => gs j.castSucc) inner))) = _
      rw [subst_leF]; simp only [Term.subst, ↓reduceIte]
      rw [subst_notMem_cg2 (hb_fresh (Fin.last m) (Fin.last m))]
      rw [foldBdEx_subst1 (fun j => gs j.castSucc) inner w (varT u)
        (fun j heq => Fin.castSucc_ne_last j (hdist_g heq))
        (fun j hm => by
          simp only [Term.varFinset, Finset.mem_singleton] at hm
          exact hu_ne_g (Fin.last m) j.castSucc hm.symm)
        (fun j => hb_fresh (Fin.last m) j.castSucc)
        (fun j => hg_fresh (Fin.last m) j.castSucc (Fin.castSucc_ne_last j).symm)]
      change embedF (leF (varT u) b) ⊓ (embedF (subst1 w (varT u) g) ⊓
        embedF (foldBdEx m (fun j => gs j.castSucc) (subst1 w (varT u) inner))) = _
      rw [embedF_leF]
    rw [hrew]
    refine ExtDerives.andL (.permL (List.Perm.swap _ _ _) (ExtDerives.andL ?_))
    have hstep := ih (Γ := eLeF (eVarT u) (embedT b) :: embedF (subst1 w (varT u) g) :: Γ)
      (fun j => gs j.castSucc) (subst1 w (varT u) inner) (fun j => us j.castSucc)
      (fun j₁ j₂ h => Fin.castSucc_injective m (hdist_g h))
      (fun j₁ j₂ h => Fin.castSucc_injective m (hdist_u h))
      (fun j₁ j₂ => hb_fresh j₁.castSucc j₂.castSucc)
      (fun j₁ j₂ h =>
        hg_fresh j₁.castSucc j₂.castSucc (fun heq => h (Fin.castSucc_injective m heq)))
      (fun j₁ j₂ => hu_ne_g j₁.castSucc j₂.castSucc)
      (fun j₁ j₂ => hu_b j₁.castSucc j₂.castSucc)
      (fun j₁ j₂ => hu_g j₁.castSucc j₂.castSucc)
      (fun j hm => by
        obtain ⟨v, hv, hvu⟩ := Finset.mem_biUnion.mp (freeVarFinset_subst_subset _ _ hm)
        by_cases hvw : v = w
        · subst hvw; simp only [↓reduceIte, Term.varFinset, Finset.mem_singleton] at hvu
          exact Fin.castSucc_ne_last j (hdist_u hvu)
        · simp only [hvw, ↓reduceIte, Term.varFinset, Finset.mem_singleton] at hvu
          exact hu_in j.castSucc (hvu ▸ hv))
      (fun j φ hφ hm => by
        rcases List.mem_cons.mp hφ with rfl | hφ'
        · rw [← embedF_varT, ← embedF_leF, embedF_freeVarFinset] at hm
          simp only [leF_eq_rel, Relations.formula, Relations.boundedFormula,
            BoundedFormula.freeVarFinset,
            Finset.mem_biUnion, Finset.mem_univ, true_and] at hm
          obtain ⟨l, hl⟩ := hm; fin_cases l
          · have h' : us j.castSucc ∈ (varT u).varFinset := relabel_varFinsetLeft_subset _ hl
            simp only [Term.varFinset, Finset.mem_singleton] at h'
            exact Fin.castSucc_ne_last j (hdist_u h')
          · exact hu_b j.castSucc (Fin.last m) (relabel_varFinsetLeft_subset _ hl)
        · rcases List.mem_cons.mp hφ' with rfl | hφ''
          · rw [embedF_freeVarFinset] at hm
            obtain ⟨v, hv, hvu⟩ := Finset.mem_biUnion.mp (freeVarFinset_subst_subset _ _ hm)
            by_cases hvw : v = w
            · subst hvw; simp only [↓reduceIte, Term.varFinset, Finset.mem_singleton] at hvu
              exact Fin.castSucc_ne_last j (hdist_u hvu)
            · simp only [hvw, ↓reduceIte, Term.varFinset, Finset.mem_singleton] at hvu
              exact hu_g j.castSucc (Fin.last m) (hvu ▸ hv)
          · exact hu_Γ j.castSucc φ hφ'' hm)
      (fun j => hu_Δ j.castSucc) ?_
    · refine hstep.weakL_subset ?_; intro φ hφ; simp only [List.mem_cons] at hφ ⊢; tauto
    · have hcomp : (subst1 w (varT u) inner).subst
          (finSubst (fun j : Fin m => (gs j.castSucc).1) (fun j => varT (us j.castSucc))) =
          inner.subst (finSubst (fun j => (gs j).1) (fun j => varT (us j))) := by
        rw [subst1, formula_subst_subst]
        refine formula_subst_congr fun v _ => ?_
        by_cases hvw : v = w
        · subst hvw
          simp only [↓reduceIte, w, u, finSubst_apply_eq hdist_g (Fin.last m), Term.subst]
          exact finSubst_apply_ne fun j heq => hu_ne_g (Fin.last m) j.castSucc heq
        · simp only [hvw, ↓reduceIte, Term.subst]
          by_cases hex : ∃ j : Fin m, v = (gs j.castSucc).1
          · obtain ⟨j, rfl⟩ := hex
            rw [finSubst_apply_eq (fun j₁ j₂ h => Fin.castSucc_injective m (hdist_g h)) j,
              finSubst_apply_eq hdist_g j.castSucc]
          · rw [finSubst_apply_ne (fun j hj => hex ⟨j, hj⟩),
              finSubst_apply_ne (fun j => Fin.lastCases hvw (fun j' hj' => hex ⟨j', hj'⟩) j)]
      rw [hcomp]
      refine hbody.weakL_subset ?_
      intro φ hφ
      simp only [List.mem_append, List.mem_cons, List.mem_ofFn] at hφ ⊢
      rcases hφ with (⟨j, rfl⟩ | ⟨j, rfl⟩) | rfl | hΓ
      · refine Fin.lastCases (Or.inr (Or.inr (Or.inl rfl))) (fun j' => Or.inl (Or.inl ⟨j', rfl⟩)) j
      · refine Fin.lastCases (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
          (fun j' => Or.inl (Or.inr ⟨j', rfl⟩)) j
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr hΓ)))

/-- Simultaneous equality rewriting for a `Fin m` vector of term equalities in `ExtDerives pm E`. -/
theorem ext_subst_congr_fin {pm : Option ℕ} {k : ℕ} {E : ExtDefSpec pm k}
    {Γ : List ((extTacLang k E.ar).Formula ℕ)} {m : ℕ}
    (φ : (extTacLang k E.ar).Formula ℕ) (σ₁ σ₂ : ℕ → (extTacLang k E.ar).Term ℕ)
    (hagree : ∀ v ∈ φ.freeVarFinset, v < m ∨ σ₁ v = σ₂ v)
    (heq : ∀ j : Fin m, ExtDerives pm E Γ [eEqF (σ₁ j.val) (σ₂ j.val)])
    (hφ : ExtDerives pm E Γ [φ.subst σ₁]) : ExtDerives pm E Γ [φ.subst σ₂] := by
  induction m generalizing σ₁ with
  | zero =>
    rw [formula_subst_congr (σ₁ := σ₁) (σ₂ := σ₂) fun v hv => by
      rcases hagree v hv with hlt | heq'
      · omega
      · exact heq'] at hφ
    exact hφ
  | succ m ih =>
    let σ' : ℕ → (extTacLang k E.ar).Term ℕ := fun v => if v = m then σ₂ m else σ₁ v
    have hstep : ExtDerives pm E Γ [φ.subst σ'] := by
      let w := max (φ.freeVarFinset.sup id)
        (max (φ.freeVarFinset.biUnion (fun v => (σ₁ v).varFinset) |>.sup id)
          (φ.freeVarFinset.biUnion (fun v => (σ₂ v).varFinset) |>.sup id)) + 1
      let ψ := φ.subst (fun v => if v = m then eVarT w else σ₁ v)
      have hsub1 : subst1 w (σ₁ m) ψ = φ.subst σ₁ := by
        simp only [ψ, subst1, formula_subst_subst]
        refine formula_subst_congr fun v hv => ?_
        by_cases hvm : v = m
        · subst hvm; simp [Term.subst]
        · simp only [hvm, ↓reduceIte]
          refine subst_notMem_cg2 fun hw => ?_
          have hm : w ∈ φ.freeVarFinset.biUnion (fun u => (σ₁ u).varFinset) :=
            Finset.mem_biUnion.mpr ⟨v, hv, hw⟩
          have hle : w ≤ (φ.freeVarFinset.biUnion (fun u => (σ₁ u).varFinset)).sup id :=
            Finset.le_sup (f := id) hm
          omega
      have hsub2 : subst1 w (σ₂ m) ψ = φ.subst σ' := by
        simp only [ψ, σ', subst1, formula_subst_subst]
        refine formula_subst_congr fun v hv => ?_
        by_cases hvm : v = m
        · subst hvm; simp [Term.subst]
        · simp only [hvm, ↓reduceIte]
          refine subst_notMem_cg2 fun hw => ?_
          have hm : w ∈ φ.freeVarFinset.biUnion (fun u => (σ₁ u).varFinset) :=
            Finset.mem_biUnion.mpr ⟨v, hv, hw⟩
          have hle : w ≤ (φ.freeVarFinset.biUnion (fun u => (σ₁ u).varFinset)).sup id :=
            Finset.le_sup (f := id) hm
          omega
      have hr := ExtDerives.eqRewriteR w (σ₁ m) (σ₂ m) ψ (heq (Fin.last m)) (by rwa [hsub1])
      rwa [hsub2] at hr
    refine ih σ' (fun v hv => by
      by_cases hvm : v = m
      · subst hvm; exact Or.inr (by simp [σ'])
      · rcases hagree v hv with hlt | h
        · exact Or.inl (by omega)
        · exact Or.inr (by simp [σ', hvm, h]))
      (fun j => by
        have hne : j.val ≠ m := j.isLt.ne
        simpa [σ', hne] using heq j.castSucc) hstep

/-- Congruence of `ExtTacFunc.base fb` in `ExtDerives pm E` over a `Fin m` vector. -/
theorem ext_func_congr {pm : Option ℕ} {k : ℕ} {E : ExtDefSpec pm k}
    {Γ : List ((extTacLang k E.ar).Formula ℕ)} {m : ℕ} (f : ExtTacFunc k E.ar m)
    (ts₁ ts₂ : Fin m → (extTacLang k E.ar).Term ℕ)
    (heq : ∀ j, ExtDerives pm E Γ [eEqF (ts₁ j) (ts₂ j)]) :
    ExtDerives pm E Γ [eEqF (Term.func f ts₁) (Term.func f ts₂)] := by
  let φ : (extTacLang k E.ar).Formula ℕ := eEqF (Term.func f ts₁) (Term.func f fun j => eVarT j.val)
  let σ₁ : ℕ → (extTacLang k E.ar).Term ℕ := fun v => if h : v < m then ts₁ ⟨v, h⟩ else eVarT v
  let σ₂ : ℕ → (extTacLang k E.ar).Term ℕ := fun v => if h : v < m then ts₂ ⟨v, h⟩ else eVarT v
  -- Use fresh variables `u0 + j` so `ts₁` is untouched by `σ₁`/`σ₂`.
  let u0 := max m ((Finset.univ.biUnion fun j : Fin m => (ts₁ j).varFinset).sup id + 1)
  let ψ : (extTacLang k E.ar).Formula ℕ :=
    eEqF (Term.func f ts₁) (Term.func f fun j => eVarT (u0 + j.val))
  let τ₁ : ℕ → (extTacLang k E.ar).Term ℕ :=
    fun v => if h : u0 ≤ v ∧ v < u0 + m then ts₁ ⟨v - u0, by omega⟩ else eVarT v
  let τ₂ : ℕ → (extTacLang k E.ar).Term ℕ :=
    fun v => if h : u0 ≤ v ∧ v < u0 + m then ts₂ ⟨v - u0, by omega⟩ else eVarT v
  have hts1_unchanged : ∀ (τ : ℕ → (extTacLang k E.ar).Term ℕ),
      (∀ v < u0, τ v = eVarT v) → (Term.func f ts₁).subst τ = Term.func f ts₁ := by
    intro τ hτ
    refine (term_subst_congr (σ₂ := Term.var) fun v hv => ?_).trans (term_subst_var _)
    simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and] at hv
    obtain ⟨j, hj⟩ := hv
    have hm : v ∈ Finset.univ.biUnion fun j : Fin m => (ts₁ j).varFinset :=
      Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hj⟩
    have hle : v ≤ (Finset.univ.biUnion fun j : Fin m => (ts₁ j).varFinset).sup id :=
      Finset.le_sup (f := id) hm
    exact hτ v (by simp only [u0]; omega)
  have hψ1 : ψ.subst τ₁ = eEqF (Term.func f ts₁) (Term.func f ts₁) := by
    change (eEqF _ _).subst τ₁ = _
    rw [subst_eEqF_cg2, hts1_unchanged τ₁ (fun v hv => by
      simp [τ₁, show ¬ (u0 ≤ v ∧ v < u0 + m) by omega])]
    congr 1; simp only [Term.subst]; congr 1; funext j
    have hcond : u0 ≤ u0 + j.val ∧ u0 + j.val < u0 + m := ⟨Nat.le_add_right _ _, by omega⟩
    simp only [τ₁, hcond.1, hcond.2, and_self, ↓reduceDIte]
    congr 1; exact Fin.ext (by dsimp; omega)
  have hψ2 : ψ.subst τ₂ = eEqF (Term.func f ts₁) (Term.func f ts₂) := by
    change (eEqF _ _).subst τ₂ = _
    rw [subst_eEqF_cg2, hts1_unchanged τ₂ (fun v hv => by
      simp [τ₂, show ¬ (u0 ≤ v ∧ v < u0 + m) by omega])]
    congr 1; simp only [Term.subst]; congr 1; funext j
    have hcond : u0 ≤ u0 + j.val ∧ u0 + j.val < u0 + m := ⟨Nat.le_add_right _ _, by omega⟩
    simp only [τ₂, hcond.1, hcond.2, and_self, ↓reduceDIte]
    congr 1; exact Fin.ext (by dsimp; omega)
  -- Rewrite variables `u0, ..., u0 + m - 1` one by one using `ext_subst_congr_fin (m := u0 + m)`.
  rw [← hψ2]
  refine ext_subst_congr_fin (m := u0 + m) ψ τ₁ τ₂
    (fun v hv => by
      simp only [ψ, Term.equal, Term.bdEqual, BoundedFormula.freeVarFinset,
        Finset.mem_union] at hv
      rcases hv with h1 | h2
      · have h1' := relabel_varFinsetLeft_subset _ h1
        simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and] at h1'
        obtain ⟨j, hj⟩ := h1'
        have hm : v ∈ Finset.univ.biUnion fun j : Fin m => (ts₁ j).varFinset :=
          Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hj⟩
        have hle : v ≤ (Finset.univ.biUnion fun j : Fin m => (ts₁ j).varFinset).sup id :=
          Finset.le_sup (f := id) hm
        exact Or.inl (by simp only [u0]; omega)
      · have h2' := relabel_varFinsetLeft_subset _ h2
        simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and,
          Finset.mem_singleton] at h2'
        obtain ⟨j, rfl⟩ := h2'; exact Or.inl (by omega))
    (fun j => by
      by_cases hge : u0 ≤ j.val
      · have hlt : j.val < u0 + m := j.isLt
        simpa only [τ₁, τ₂, hge, hlt, and_self, ↓reduceDIte] using heq ⟨j.val - u0, by omega⟩
      · have hnot : ¬ (u0 ≤ j.val ∧ j.val < u0 + m) := by omega
        simp only [τ₁, τ₂, hnot, ↓reduceDIte]; exact ext_weakL0_cg2 (.eqRefl _))
    (by rw [hψ1]; exact ext_weakL0_cg2 (.eqRefl _))

/-- Instantiate `E.uniqF i` inside `ExtDerives pm E` for arbitrary extended terms `ts, s₁, s₂`. -/
theorem ext_uniq_inst {pm : Option ℕ} {k : ℕ} (E : ExtDefSpec pm k) (i : Fin k)
    (ts : Fin (E.ar i) → (extTacLang k E.ar).Term ℕ) (s₁ s₂ : (extTacLang k E.ar).Term ℕ) :
    let σ₁ : ℕ → (extTacLang k E.ar).Term ℕ :=
      fun v => if h : v < E.ar i then ts ⟨v, h⟩ else if v = E.ar i then s₁ else eVarT v
    let σ₂ : ℕ → (extTacLang k E.ar).Term ℕ :=
      fun v => if h : v < E.ar i then ts ⟨v, h⟩ else if v = E.ar i then s₂ else eVarT v
    ExtDerives pm E [(embedF (E.defF i)).subst σ₁, (embedF (E.defF i)).subst σ₂] [eEqF s₁ s₂] := by
  intro σ₁ σ₂
  let m := E.ar i
  let A := E.defF i
  let u0 := max (m + 2) (max (A.freeVarFinset.sup id + 1)
    (max ((Finset.univ.biUnion fun j : Fin m => (ts j).varFinset).sup id + 1)
      (max (s₁.varFinset.sup id + 1) (s₂.varFinset.sup id + 1))))
  have hbase := derives_ext_uniq E i (fun j => varT (u0 + j.val)) (varT (u0 + m)) (varT (u0 + m +
    1))
  let impF : L_TAC0.Formula ℕ :=
    (A.subst (fun v => if h : v < m then varT (u0 + v) else if v = m then varT (u0 + m)
        else varT v) ⊓
      A.subst (fun v => if h : v < m then varT (u0 + v) else if v = m then varT (u0 + m + 1)
        else varT v)).imp
      (eqF (varT (u0 + m)) (varT (u0 + m + 1)))
  have himp : Derives tac0Spec [] [impF] := .impR _ _ (Derives.andL hbase)
  -- Close `u0, ..., u0 + m + 1` in `tac0Spec` via `allR`, embed, and instantiate via
  -- `ExtDerives.allL`!
  have hclose : ∀ (n : ℕ) (ψ : L_TAC0.Formula ℕ) (vs : Fin n → (extTacLang k E.ar).Term ℕ),
      (∀ a b : Fin n, u0 + a.val ∉ (vs b).varFinset) →
      Derives tac0Spec [] [ψ] →
      ExtDerives pm E [] [(embedF ψ).subst
        (fun v => if h : u0 ≤ v ∧ v < u0 + n then vs ⟨v - u0, by omega⟩ else eVarT v)] := by
    intro n
    induction n with
    | zero =>
      intro ψ vs _ hψ
      have hfn : (fun v : ℕ => if h : u0 ≤ v ∧ v < u0 + 0 then vs ⟨v - u0, by omega⟩ else
          (eVarT v : (extTacLang k E.ar).Term ℕ)) = Term.var := by
        funext v; simp
      rw [hfn, formula_subst_var]
      exact ExtDerives.of_base (pm := pm) (E := E) (tac0Family_derives_of_tac0 hψ)
    | succ n ihn =>
      intro ψ vs hfr hψ
      have hall : Derives tac0Spec [] [allVar (u0 + n) ψ] := by
        refine .allR (T := tac0Spec) (u0 + n) (u0 + n) ψ
          (fun _ h => by simp at h) (fun _ h => by simp at h)
          (not_mem_freeVarFinset_allVar _ _) ?_
        have hsf : subst1 (u0 + n) (varT (u0 + n)) ψ = ψ := by
          have hfn : (fun y => if y = u0 + n then (varT (u0 + n) : L_TAC0.Term ℕ) else varT y) =
              Term.var := by funext y; by_cases hy : y = u0 + n <;> simp [hy]
          change BoundedFormula.subst _ _ = _; rw [hfn, formula_subst_var]
        exact cast_head_cg2 hsf.symm hψ
      let vs' : Fin n → (extTacLang k E.ar).Term ℕ := fun j => vs j.castSucc
      have hmid := ihn (allVar (u0 + n) ψ) vs' (fun a b => hfr a.castSucc b.castSucc) hall
      rw [embedF_allVar] at hmid
      have hpush : (allVar (u0 + n) (embedF ψ)).subst
          (fun v => if h : u0 ≤ v ∧ v < u0 + n then vs' ⟨v - u0, by omega⟩ else eVarT v) =
          allVar (u0 + n) ((embedF ψ).subst
            (fun v => if h : u0 ≤ v ∧ v < u0 + n then vs' ⟨v - u0, by omega⟩ else eVarT v)) := by
        rw [allVar_subst (u0 + n) (u0 + n) _ _ (fun y hy => by
          have hyne : y ≠ u0 + n := (Finset.mem_erase.mp hy).1
          by_cases hcond : u0 ≤ y ∧ y < u0 + n
          · simp only [hcond.1, hcond.2, and_self, ↓reduceDIte]
            exact hfr (Fin.last n) ⟨y - u0, by omega⟩
          · simp only [hcond, ↓reduceDIte, Term.varFinset, Finset.mem_singleton]
            exact hyne.symm)]
        have hupd : Function.update (fun v => if h : u0 ≤ v ∧ v < u0 + n then
            vs' ⟨v - u0, by omega⟩ else eVarT v) (u0 + n) (eVarT (u0 + n)) =
            fun v => if h : u0 ≤ v ∧ v < u0 + n then vs' ⟨v - u0, by omega⟩ else eVarT v := by
          funext v; by_cases hv : v = u0 + n
          · subst hv; simp [Function.update]
          · simp [Function.update, hv]
        rw [hupd]
      rw [hpush] at hmid
      have hinst : ExtDerives pm E [] [subst1 (u0 + n) (vs (Fin.last n)) ((embedF ψ).subst
          (fun v => if h : u0 ≤ v ∧ v < u0 + n then vs' ⟨v - u0, by omega⟩ else eVarT v))] :=
        ext_cut1_cg2 _ hmid (.allL (u0 + n) (vs (Fin.last n)) _
          (ExtDerives.of_mem List.mem_cons_self List.mem_cons_self))
      rw [subst1, formula_subst_subst] at hinst
      have hcomp : (embedF ψ).subst (fun v =>
          (if h : u0 ≤ v ∧ v < u0 + n then vs' ⟨v - u0, by omega⟩ else eVarT v).subst
            (fun y => if y = u0 + n then vs (Fin.last n) else eVarT y)) =
          (embedF ψ).subst
            (fun v => if h : u0 ≤ v ∧
              v < u0 + (n + 1) then vs ⟨v - u0, by omega⟩ else eVarT v) := by
        refine formula_subst_congr fun v _ => ?_
        by_cases h1 : u0 ≤ v ∧ v < u0 + n
        · have h2 : u0 ≤ v ∧ v < u0 + (n + 1) := ⟨h1.1, by omega⟩
          simp only [h1.1, h1.2, h2.2, and_self, ↓reduceDIte, vs']
          exact subst_notMem_cg2 (hfr (Fin.last n) ⟨v - u0, by omega⟩)
        · by_cases heq : v = u0 + n
          · subst heq
            have h2 : u0 ≤ u0 + n ∧ u0 + n < u0 + (n + 1) := ⟨Nat.le_add_right _ _, by omega⟩
            simp only [h1, ↓reduceDIte, Term.subst, ↓reduceIte]
            simp only [h2.1, h2.2, and_self, ↓reduceDIte]
            congr 1; exact Fin.ext (by dsimp; omega)
          · have h2 : ¬ (u0 ≤ v ∧ v < u0 + (n + 1)) := by omega
            simp [h1, h2, heq, Term.subst]
      rwa [hcomp] at hinst
  let vs : Fin (m + 2) → (extTacLang k E.ar).Term ℕ := fun j =>
    if h1 : j.val < m then ts ⟨j.val, h1⟩
    else if j.val = m then s₁ else s₂
  have hvs_fr : ∀ a b : Fin (m + 2), u0 + a.val ∉ (vs b).varFinset := fun a b hm => by
    by_cases h1 : b.val < m
    · simp only [vs, h1, ↓reduceDIte] at hm
      have hmem : u0 + a.val ∈ Finset.univ.biUnion fun j : Fin m => (ts j).varFinset :=
        Finset.mem_biUnion.mpr ⟨⟨b.val, h1⟩, Finset.mem_univ _, hm⟩
      have hle : u0 + a.val ≤ (Finset.univ.biUnion fun j : Fin m => (ts j).varFinset).sup id :=
        Finset.le_sup (f := id) hmem
      simp only [u0] at *; omega
    · simp only [vs, h1, ↓reduceDIte] at hm
      by_cases h2 : b.val = m
      · simp only [h2, ↓reduceIte] at hm
        have hle : u0 + a.val ≤ s₁.varFinset.sup id := Finset.le_sup (f := id) hm
        simp only [u0] at *; omega
      · simp only [h2, ↓reduceIte] at hm
        have hle : u0 + a.val ≤ s₂.varFinset.sup id := Finset.le_sup (f := id) hm
        simp only [u0] at *; omega
  have hres := hclose (m + 2) impF vs hvs_fr himp
  have hres_eq : (embedF impF).subst (fun v =>
      if h : u0 ≤ v ∧ v < u0 + (m + 2) then vs ⟨v - u0, by omega⟩ else eVarT v) =
      ((embedF A).subst σ₁ ⊓ (embedF A).subst σ₂).imp (eEqF s₁ s₂) := by
    change ((embedF _).subst _ ⊓ (embedF _).subst _).imp ((embedF (eqF _ _)).subst _) = _
    rw [embedF_subst, embedF_subst, embedF_eqF, subst_eEqF_cg2, formula_subst_subst,
      formula_subst_subst]
    refine congrArg₂ BoundedFormula.imp (congrArg₂ (· ⊓ ·) ?_ ?_) (congrArg₂ eEqF ?_ ?_)
    · refine formula_subst_congr fun v hv => ?_
      rw [embedF_freeVarFinset] at hv
      have hle := E.fvF i v hv
      by_cases hlt : v < m
      · have hcond : u0 ≤ u0 + v ∧ u0 + v < u0 + (m + 2) := ⟨Nat.le_add_right _ _, by omega⟩
        have hlt' : u0 + v - u0 < m := by omega
        simp only [Function.comp_apply, hlt, ↓reduceDIte, embedT_var, Term.subst,
          hcond.1, hcond.2, and_self, vs, σ₁, m]
        have hlt'' : u0 + v - u0 < E.ar i := hlt'
        simp only [hlt'', ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp; omega)
      · have heq : v = m := by omega
        subst heq
        have hcond : u0 ≤ u0 + m ∧ u0 + m < u0 + (m + 2) := ⟨Nat.le_add_right _ _, by omega⟩
        simp only [Function.comp_apply, lt_irrefl, ↓reduceDIte, ↓reduceIte, embedT_var, Term.subst,
          hcond.1, hcond.2, and_self, vs, σ₁, m]
        have hsub : u0 + E.ar i - u0 = E.ar i := by omega
        simp [hsub]
    · refine formula_subst_congr fun v hv => ?_
      rw [embedF_freeVarFinset] at hv
      have hle := E.fvF i v hv
      by_cases hlt : v < m
      · have hcond : u0 ≤ u0 + v ∧ u0 + v < u0 + (m + 2) := ⟨Nat.le_add_right _ _, by omega⟩
        have hlt' : u0 + v - u0 < m := by omega
        simp only [Function.comp_apply, hlt, ↓reduceDIte, embedT_var, Term.subst,
          hcond.1, hcond.2, and_self, vs, σ₂, m]
        have hlt'' : u0 + v - u0 < E.ar i := hlt'
        simp only [hlt'', ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp; omega)
      · have heq : v = m := by omega
        subst heq
        have hcond : u0 ≤ u0 + m + 1 ∧ u0 + m + 1 < u0 + (m + 2) := ⟨by omega, by omega⟩
        simp only [Function.comp_apply, lt_irrefl, ↓reduceDIte, ↓reduceIte, embedT_var, Term.subst,
          hcond.1, hcond.2, and_self, vs, σ₂, m]
        have hsub1 : ¬ (u0 + E.ar i + 1 - u0 < E.ar i) := by omega
        have hsub2 : u0 + E.ar i + 1 - u0 ≠ E.ar i := by omega
        simp [hsub1, hsub2]
    · have hcond : u0 ≤ u0 + m ∧ u0 + m < u0 + (m + 2) := ⟨Nat.le_add_right _ _, by omega⟩
      simp only [embedT_var, Term.subst, hcond.1, hcond.2, and_self, ↓reduceDIte, vs]
      have hsub : u0 + m - u0 = m := by omega
      simp [hsub]
    · have hcond : u0 ≤ u0 + m + 1 ∧ u0 + m + 1 < u0 + (m + 2) := ⟨by omega, by omega⟩
      simp only [embedT_var, Term.subst, hcond.1, hcond.2, and_self, ↓reduceDIte, vs]
      have hsub1 : ¬ (u0 + m + 1 - u0 < m) := by omega
      have hsub2 : u0 + m + 1 - u0 ≠ m := by omega
      simp [hsub1, hsub2]
  rw [hres_eq] at hres
  exact ExtDerives.mp (ext_weakL0_cg2 hres)
    (ExtDerives.andR (ExtDerives.of_mem List.mem_cons_self List.mem_cons_self)
      (ExtDerives.of_mem (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self))

/-- In `ExtDerives pm E`, `embedF (termGraph E t s)` proves `embedT s = t`. -/
theorem ext_termGraph_mp {pm : Option ℕ} {k : ℕ} (E : ExtDefSpec pm k)
    (t : (extTacLang k E.ar).Term ℕ) :
    ∀ s : L_TAC0.Term ℕ, ExtDerives pm E [embedF (termGraph E t s)] [eEqF (embedT s) t] := by
  induction t with
  | var v =>
    intro s; rw [termGraph_var, embedF_eqF, embedT_var]
    exact ExtDerives.of_mem List.mem_cons_self List.mem_cons_self
  | @func m f ts ih =>
    let out0 := (Term.func f ts).varFinset.sup id + 1
    let baseIdx := out0 + 1
    have hts_lt : ∀ j : Fin m, ∀ v ∈ (ts j).varFinset, v < out0 := fun j v hv => by
      have hm : v ∈ (Term.func f ts).varFinset := by
        simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]; exact ⟨j, hv⟩
      have hle : v ≤ (Term.func f ts).varFinset.sup id := Finset.le_sup (f := id) hm; omega
    -- First prove for a single fresh variable `p = baseIdx + m`.
    let p := baseIdx + m
    have hp_mp : ExtDerives pm E [embedF (termGraph E (Term.func f ts) (varT p))]
        [eEqF (eVarT p) (Term.func f ts)] := by
      rw [termGraph_func_eq E f ts (varT p) (fun j hm => by
        simp only [Term.varFinset, Finset.mem_singleton, p, baseIdx, out0] at hm
        have := j.isLt; omega)]
      let gs : Fin m → ℕ × L_TAC0.Term ℕ × L_TAC0.Formula ℕ := fun j =>
        (baseIdx + j.val, boundTerm E (ts j), termGraph E (ts j) (varT (baseIdx + j.val)))
      have hdist_gs : Function.Injective (fun j => (gs j).1) := fun j₁ j₂ h => by
        simp only [gs] at h; exact Fin.ext (by omega)
      let us : Fin m → ℕ := fun j => p + 1 + j.val
      have hdist_us : Function.Injective us := fun j₁ j₂ h => by
        simp only [us] at h; exact Fin.ext (by omega)
      refine ext_foldBdEx_elim gs _ us hdist_gs hdist_us
        (fun j₁ j₂ hm => by
          have := hts_lt j₂ _ (boundTerm_varFinset E (ts j₂) hm)
          simp only [gs, baseIdx] at *; omega)
        (fun j₁ j₂ hne hm => by
          rcases Finset.mem_union.mp (termGraph_freeVarFinset E (ts j₂) _ hm) with hv | ht
          · simp only [gs, Term.varFinset, Finset.mem_singleton] at hv
            exact hne (Fin.ext (by omega))
          · have := hts_lt j₂ _ ht; simp only [gs, baseIdx] at *; omega)
        (fun j₁ j₂ h => by simp only [us, gs, p] at h; have := j₂.isLt; omega)
        (fun j₁ j₂ hm => by
          have := hts_lt j₂ _ (boundTerm_varFinset E (ts j₂) hm)
          simp only [us, p, baseIdx] at *; omega)
        (fun j₁ j₂ hm => by
          rcases Finset.mem_union.mp (termGraph_freeVarFinset E (ts j₂) _ hm) with hv | ht
          · simp only [us, p, Term.varFinset, Finset.mem_singleton] at hv
            have := j₂.isLt; omega
          · have := hts_lt j₂ _ ht; simp only [us, p, baseIdx] at *; omega)
        (fun j hm => by
          cases f with
          | base fb =>
            simp only [eqF_eq_equal, Term.equal, Term.bdEqual, BoundedFormula.freeVarFinset,
              Finset.mem_union] at hm
            rcases hm with h1 | h2
            · simp [Term.relabel, Term.varFinsetLeft, us, p] at h1; omega
            · have h2' := relabel_varFinsetLeft_subset _ h2
              simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and,
                Finset.mem_singleton] at h2'
              obtain ⟨j', hj'⟩ := h2'
              simp only [us, p, baseIdx, out0, Term.varFinset] at hj'
              have := j'.isLt; omega
          | ext i =>
            obtain ⟨w, hw, hvw⟩ := Finset.mem_biUnion.mp (freeVarFinset_subst_subset _ _ hm)
            have hle := E.fvF i w hw
            by_cases hlt : w < E.ar i
            · simp only [hlt, ↓reduceDIte, Term.varFinset, Finset.mem_singleton, us, p, baseIdx,
                out0] at hvw
              omega
            · have heq : w = E.ar i := by omega
              subst heq
              simp only [lt_irrefl, ↓reduceDIte, ↓reduceIte, Term.varFinset, Finset.mem_singleton,
                us, p] at hvw
              omega)
        (fun _ _ h => nomatch h)
        (fun j φ hφ hm => by
          rcases List.mem_singleton.mp hφ with rfl
          simp only [Term.equal, Term.bdEqual, BoundedFormula.freeVarFinset,
            Finset.mem_union] at hm
          rcases hm with h1 | h2
          · simp [Term.relabel, Term.varFinsetLeft, us, p] at h1; omega
          · have h2' := relabel_varFinsetLeft_subset _ h2
            have hle : us j ≤ (Term.func f ts).varFinset.sup id := Finset.le_sup (f := id) h2'
            simp only [us, p, baseIdx, out0] at *; omega) ?_
      set Γ := (List.ofFn fun j => eLeF (eVarT (us j)) (embedT (gs j).2.1)) ++
        (List.ofFn fun j => embedF (subst1 (gs j).1 (varT (us j)) (gs j).2.2)) ++
        [embedF ((match f with
          | .base fb => eqF (varT p) (Term.func fb fun j => varT (baseIdx + j.val))
          | .ext i => (E.defF i).subst fun w =>
              if h : w < E.ar i then varT (baseIdx + w)
              else if w = E.ar i then varT p else varT w).subst
          (finSubst (fun j => (gs j).1) (fun j => varT (us j))))]
      have hu_eq : ∀ j : Fin m, ExtDerives pm E Γ [eEqF (eVarT (us j)) (ts j)] := fun j => by
        have hgr : ExtDerives pm E Γ [embedF (termGraph E (ts j) (varT (us j)))] := by
          rw [← termGraph_subst1_out E (ts j) (baseIdx + j.val) (varT (us j)) (fun h => by
            have := hts_lt j _ h; simp only [baseIdx] at *; omega)]
          refine ExtDerives.of_mem ?_ List.mem_cons_self
          simp only [Γ, List.mem_append, List.mem_ofFn]; exact Or.inl (Or.inr ⟨j, rfl⟩)
        exact ext_cut1_cg2 _ hgr ((ih j (varT (us j))).weakL_subset fun _ hφ => by
          simp only [List.mem_singleton] at hφ; subst hφ; exact List.mem_cons_self)
      cases f with
      | base fb =>
        have heq_p : ExtDerives pm E Γ
            [eEqF (eVarT p) (Term.func (ExtTacFunc.base fb) fun j => eVarT (us j))] := by
          have hrew : embedF (ar := E.ar)
              ((eqF (varT p) (Term.func fb fun j => varT (baseIdx + j.val))).subst
              (finSubst (fun j => (gs j).1) (fun j => varT (us j)))) =
              eEqF (eVarT p) (Term.func (ExtTacFunc.base fb) fun j => eVarT (us j)) := by
            rw [subst_eqF, embedF_eqF]; congr 1
            · simp only [Term.subst]
              rw [finSubst_apply_ne fun j h => by simp only [gs, p] at h; have := j.isLt; omega]
              rfl
            · simp only [Term.subst, embedT_eq_onTerm, LHom.onTerm]; congr 1; funext j
              rw [finSubst_apply_eq hdist_gs j]; rfl
          rw [← hrew]
          exact ExtDerives.of_mem (by simp [Γ]) List.mem_cons_self
        exact ExtDerives.eqTrans _ (Term.func (ExtTacFunc.base fb) fun j => eVarT (us j)) _ heq_p
          (ext_func_congr (ExtTacFunc.base fb) _ _ hu_eq)
      | ext i =>
        let σ₁ : ℕ → (extTacLang k E.ar).Term ℕ := fun w =>
          if h : w < E.ar i then eVarT (us ⟨w, h⟩) else if w = E.ar i then eVarT p else eVarT w
        let σ₂ : ℕ → (extTacLang k E.ar).Term ℕ := fun w =>
          if h : w < E.ar i then ts ⟨w, h⟩ else if w = E.ar i then eVarT p else eVarT w
        let σ₃ : ℕ → (extTacLang k E.ar).Term ℕ := fun w =>
          if h : w < E.ar i then ts ⟨w, h⟩
          else if w = E.ar i then Term.func (ExtTacFunc.ext i) ts else eVarT w
        have hA1 : ExtDerives pm E Γ [(embedF (E.defF i)).subst σ₁] := by
          have hrew : embedF (((E.defF i).subst fun w =>
              if h : w < E.ar i then varT (baseIdx + w)
              else if w = E.ar i then varT p else varT w).subst
              (finSubst (fun j => (gs j).1) (fun j => varT (us j)))) =
              (embedF (E.defF i)).subst σ₁ := by
            rw [formula_subst_subst, embedF_subst]
            refine formula_subst_congr fun w hw => ?_
            rw [embedF_freeVarFinset] at hw
            have hle := E.fvF i w hw
            by_cases hlt : w < E.ar i
            · simp only [Function.comp_apply, hlt, ↓reduceDIte, Term.subst, σ₁]
              rw [finSubst_apply_eq hdist_gs ⟨w, hlt⟩]; rfl
            · have heq : w = E.ar i := by omega
              subst heq
              simp only [Function.comp_apply, lt_irrefl, ↓reduceDIte, ↓reduceIte, Term.subst, σ₁]
              rw [finSubst_apply_ne fun j h => by simp only [gs, p] at h; have := j.isLt; omega]
              rfl
          rw [← hrew]
          exact ExtDerives.of_mem (by simp [Γ]) List.mem_cons_self
        have hA2 : ExtDerives pm E Γ [(embedF (E.defF i)).subst σ₂] :=
          ext_subst_congr_fin (embedF (E.defF i)) σ₁ σ₂
            (fun w hw => by
              by_cases hlt : w < E.ar i
              · exact Or.inl hlt
              · exact Or.inr (by simp [σ₁, σ₂, hlt]))
            (fun j => by simpa [σ₁, σ₂, j.isLt] using hu_eq j) hA1
        have hA3 : ExtDerives pm E Γ [(embedF (E.defF i)).subst σ₃] := by
          have hax : ExtDerives pm E []
              [(embedF (E.defF i)).subst (fun v => if h : v < E.ar i then ts ⟨v, h⟩
                else if v = E.ar i then Term.func (ExtTacFunc.ext i) ts else eVarT v)] := by
            have hraw := ExtDerives.extDefAx (pm := pm) (E := E) i
              (fun v => if h : v < E.ar i then ts ⟨v, h⟩ else eVarT v)
            rw [extDefAxiom_eq_subst, subst1, formula_subst_subst] at hraw
            have hcomp : (embedF (E.defF i)).subst (fun v =>
                (if v = E.ar i then Term.func (ExtTacFunc.ext i) fun j => eVarT j.val
                  else eVarT v).subst
                  (fun y => if h : y < E.ar i then ts ⟨y, h⟩ else eVarT y)) =
                (embedF (E.defF i)).subst σ₃ := by
              refine formula_subst_congr fun v hv => ?_
              rw [embedF_freeVarFinset] at hv
              have hle := E.fvF i v hv
              by_cases hlt : v < E.ar i
              · simp [hlt.ne, hlt, Term.subst, σ₃]
              · have heq : v = E.ar i := by omega
                subst heq
                simp only [↓reduceIte, lt_irrefl, ↓reduceDIte, Term.subst, σ₃]
                congr 1; funext j; simp [j.isLt]
            rwa [hcomp] at hraw
          exact ext_weakL0_cg2 hax
        exact ext_cut1_cg2 ((embedF (E.defF i)).subst σ₂) hA2
          (ext_cut1_cg2 ((embedF (E.defF i)).subst σ₃)
            (hA3.weakL_subset fun _ hφ => List.mem_cons_of_mem _ hφ)
            ((ext_uniq_inst E i ts (eVarT p) (Term.func (ExtTacFunc.ext i) ts)).weakL_subset
              (by intro φ hφ; simp only [List.mem_cons] at hφ ⊢; tauto)))
    -- Lift from `varT p` to arbitrary `s : L_TAC0.Term ℕ`.
    intro s
    let u := max p (s.varFinset.sup id + 1)
    have hu_t : u ∉ (Term.func f ts).varFinset := fun hm => by
      have hle : u ≤ (Term.func f ts).varFinset.sup id := Finset.le_sup (f := id) hm
      simp only [u, p, baseIdx, out0] at *; omega
    have hu_s : u ∉ s.varFinset := fun hm => by
      have hle : u ≤ s.varFinset.sup id := Finset.le_sup (f := id) hm
      simp only [u] at *; omega
    have hp_t : p ∉ (Term.func f ts).varFinset := fun hm => by
      have hle : p ≤ (Term.func f ts).varFinset.sup id := Finset.le_sup (f := id) hm
      simp only [p, baseIdx, out0] at *; omega
    have hex_p : ExtDerives pm E [embedF (termGraph E (Term.func f ts) s)]
        [eBdEx p (embedT (boundTerm E (Term.func f ts)))
          (embedF (termGraph E (Term.func f ts) (varT p)))] := by
      have h0 : ExtDerives pm E []
          [embedF (bdEx p (boundTerm E (Term.func f ts))
            (termGraph E (Term.func f ts) (varT p)))] :=
        ExtDerives.of_base (pm := pm) (E := E)
          (tac0Family_derives_of_tac0 (termGraph_ex E (Term.func f ts) p hp_t))
      rw [embedF_bdEx] at h0
      exact ext_weakL0_cg2 h0
    refine ext_cut1_cg2 _ hex_p ?_
    refine ExtDerives.exL p u _
      (fun φ hφ hm => by
        rcases List.mem_singleton.mp hφ with rfl
        rw [embedF_freeVarFinset] at hm
        rcases Finset.mem_union.mp (termGraph_freeVarFinset E (Term.func f ts) s hm) with hs | ht
        · exact hu_s hs
        · exact hu_t ht)
      (fun φ hφ hm => by
        rcases List.mem_singleton.mp hφ with rfl
        simp only [Term.equal, Term.bdEqual, BoundedFormula.freeVarFinset,
          Finset.mem_union] at hm
        rcases hm with h1 | h2
        · have h1' := relabel_varFinsetLeft_subset _ h1
          rw [embedT_varFinset] at h1'; exact hu_s h1'
        · exact hu_t (relabel_varFinsetLeft_subset _ h2))
      (fun hm => by
        change u ∈ (eBdEx p (embedT (boundTerm E (Term.func f ts)))
          (embedF (termGraph E (Term.func f ts) (varT p)))).freeVarFinset at hm
        rw [← embedF_bdEx, embedF_freeVarFinset] at hm
        rcases Finset.mem_erase.mp (freeVarFinset_exVar_subset p _ hm) with ⟨hne, hs⟩
        change u ∈ ((leF (varT p) (boundTerm E (Term.func f ts))).imp
          (termGraph E (Term.func f ts) (varT p)).not).not.freeVarFinset at hs
        simp only [BoundedFormula.freeVarFinset, Finset.union_empty,
          Finset.mem_union] at hs
        rcases hs with hle | hg
        · simp only [leF_eq_rel, Relations.formula, Relations.boundedFormula,
          BoundedFormula.freeVarFinset,
            Finset.mem_biUnion, Finset.mem_univ, true_and] at hle
          obtain ⟨l, hl⟩ := hle; fin_cases l
          · have h' : u ∈ (varT p).varFinset := relabel_varFinsetLeft_subset _ hl
            simp only [Term.varFinset, Finset.mem_singleton] at h'
            exact absurd h' hne
          · exact hu_t (boundTerm_varFinset E (Term.func f ts) (relabel_varFinsetLeft_subset _ hl))
        · rcases Finset.mem_union.mp (termGraph_freeVarFinset E (Term.func f ts) (varT p) hg) with
              hpv | ht
          · simp only [Term.varFinset, Finset.mem_singleton] at hpv; exact absurd hpv hne
          · exact hu_t ht) ?_
    have hrew : subst1 p (eVarT (ar := E.ar) u)
        (eLeF (eVarT p) (embedT (boundTerm E (Term.func f ts))) ⊓
        embedF (termGraph E (Term.func f ts) (varT p))) =
        eLeF (eVarT u) (embedT (boundTerm E (Term.func f ts))) ⊓
          embedF (termGraph E (Term.func f ts) (varT u)) := by
      rw [← embedF_varT (ar := E.ar) u, ← embedF_varT (ar := E.ar) p, ← embedF_leF, ← embedF_leF]
      change subst1 p (embedT (varT u)) (embedF (leF (varT p) (boundTerm E (Term.func f ts)) ⊓
        termGraph E (Term.func f ts) (varT p))) = _
      rw [← embedF_subst1]
      change embedF ((leF (varT p) (boundTerm E (Term.func f ts))).subst _ ⊓
        subst1 p (varT u) (termGraph E (Term.func f ts) (varT p))) = _
      rw [subst_leF]; simp only [Term.subst, ↓reduceIte]
      rw [subst_notMem_cg2 (fun hm => hp_t (boundTerm_varFinset E _ hm)),
        termGraph_subst1_out E (Term.func f ts) p (varT u) hp_t]
      change embedF (leF (varT u) (boundTerm E (Term.func f ts))) ⊓ _ = _
      rw [embedF_leF]; rfl
    rw [hrew]
    refine ExtDerives.andL ?_
    have hsu : ExtDerives pm E [eLeF (eVarT u) (embedT (boundTerm E (Term.func f ts))),
        embedF (termGraph E (Term.func f ts) (varT u)),
        embedF (termGraph E (Term.func f ts) s)] [eEqF (embedT s) (eVarT u)] := by
      have huniq : ExtDerives pm E
          [embedF (termGraph E (Term.func f ts) s),
            embedF (termGraph E (Term.func f ts) (varT u))]
          [embedF (eqF s (varT u))] :=
        ExtDerives.of_base (pm := pm) (E := E)
          (tac0Family_derives_of_tac0 (termGraph_uniq E (Term.func f ts) s (varT u)))
      rw [embedF_eqF, embedT_var] at huniq
      exact huniq.weakL_subset (by intro φ hφ; simp only [List.mem_cons] at hφ ⊢; tauto)
    -- Derive `eEqF (eVarT u) (Term.func f ts)` from `hp_mp` by closing `p` via `allR` and
    -- instantiating `u`!
    have hu_mp : ExtDerives pm E [embedF (termGraph E (Term.func f ts) (varT u))]
        [eEqF (eVarT u) (Term.func f ts)] := by
      have hall : ExtDerives pm E []
          [allVar p ((embedF (termGraph E (Term.func f ts) (varT p))).imp
            (eEqF (eVarT p) (Term.func f ts)))] := by
        refine .allR p p _ (fun _ h => by simp at h) (fun _ h => by simp at h)
          (not_mem_freeVarFinset_allVar _ _) ?_
        have hfn : (fun y => if y = p then (eVarT p : (extTacLang k E.ar).Term ℕ) else eVarT y) =
            Term.var := by funext y; by_cases hy : y = p <;> simp [hy]
        change ExtDerives pm E [] [BoundedFormula.subst _ _]; rw [hfn, formula_subst_var]
        exact .impR _ _ hp_mp
      have hinst : ExtDerives pm E []
          [subst1 p (eVarT u) ((embedF (termGraph E (Term.func f ts) (varT p))).imp
            (eEqF (eVarT p) (Term.func f ts)))] :=
        ext_cut1_cg2 _ hall
          (.allL p (eVarT u) _ (ExtDerives.of_mem List.mem_cons_self List.mem_cons_self))
      have hsub_imp : subst1 p (eVarT u) ((embedF (termGraph E (Term.func f ts) (varT p))).imp
          (eEqF (eVarT p) (Term.func f ts))) =
          (embedF (termGraph E (Term.func f ts) (varT u))).imp
            (eEqF (eVarT u) (Term.func f ts)) := by
        change (subst1 p (embedT (varT u))
          (embedF (termGraph E (Term.func f ts) (varT p)))).imp
          ((eEqF (eVarT p) (Term.func f ts)).subst _) = _
        rw [← embedF_subst1, termGraph_subst1_out E (Term.func f ts) p (varT u) hp_t,
          subst_eEqF_cg2, subst_notMem_cg2 hp_t]
        simp only [Term.subst, ↓reduceIte]
      rw [hsub_imp] at hinst
      exact ExtDerives.mp (ext_weakL0_cg2 hinst)
        (ExtDerives.of_mem List.mem_cons_self List.mem_cons_self)
    exact ExtDerives.eqTrans _ (eVarT u) _ hsu
      (hu_mp.weakL_subset (by intro φ hφ; simp only [List.mem_cons] at hφ ⊢; tauto))

/-- In `ExtDerives pm E`, `embedT s = t` proves `embedF (termGraph E t s)`. -/
theorem ext_termGraph_mpr {pm : Option ℕ} {k : ℕ} (E : ExtDefSpec pm k)
    (t : (extTacLang k E.ar).Term ℕ) (s : L_TAC0.Term ℕ) :
    ExtDerives pm E [eEqF (embedT s) t] [embedF (termGraph E t s)] := by
  let u := max (t.varFinset.sup id) (s.varFinset.sup id) + 1
  have hu_t : u ∉ t.varFinset := fun hm => by
    have hle : u ≤ t.varFinset.sup id := Finset.le_sup (f := id) hm; omega
  have hu_s : u ∉ s.varFinset := fun hm => by
    have hle : u ≤ s.varFinset.sup id := Finset.le_sup (f := id) hm; omega
  have hex : ExtDerives pm E [eEqF (embedT s) t]
      [eBdEx u (embedT (boundTerm E t)) (embedF (termGraph E t (varT u)))] := by
    have h0 : ExtDerives pm E [] [embedF (bdEx u (boundTerm E t) (termGraph E t (varT u)))] :=
      ExtDerives.of_base (pm := pm) (E := E)
        (tac0Family_derives_of_tac0 (termGraph_ex E t u hu_t))
    rw [embedF_bdEx] at h0
    exact ext_weakL0_cg2 h0
  refine ext_cut1_cg2 _ hex ?_
  refine ExtDerives.exL u u _
    (fun φ hφ hm => by
      rcases List.mem_singleton.mp hφ with rfl
      simp only [Term.equal, Term.bdEqual, BoundedFormula.freeVarFinset,
        Finset.mem_union] at hm
      rcases hm with h1 | h2
      · have h1' := relabel_varFinsetLeft_subset _ h1; rw [embedT_varFinset] at h1'; exact hu_s h1'
      · exact hu_t (relabel_varFinsetLeft_subset _ h2))
    (fun φ hφ hm => by
      rcases List.mem_singleton.mp hφ with rfl
      rw [embedF_freeVarFinset] at hm
      rcases Finset.mem_union.mp (termGraph_freeVarFinset E t s hm) with hs | ht
      · exact hu_s hs
      · exact hu_t ht)
    (not_mem_freeVarFinset_exVar u _) ?_
  have hsf : subst1 u (eVarT (ar := E.ar) u) (eLeF (eVarT u) (embedT (boundTerm E t)) ⊓
      embedF (termGraph E t (varT u))) =
      eLeF (eVarT u) (embedT (boundTerm E t)) ⊓ embedF (termGraph E t (varT u)) := by
    have hfn : (fun y => if y = u then (eVarT u : (extTacLang k E.ar).Term ℕ) else eVarT y) =
        Term.var := by funext y; by_cases hy : y = u <;> simp [hy]
    change BoundedFormula.subst _ _ = _; rw [hfn, formula_subst_var]
  rw [hsf]
  refine ExtDerives.andL ?_
  have hut : ExtDerives pm E [eLeF (eVarT u) (embedT (boundTerm E t)),
      embedF (termGraph E t (varT u)), eEqF (embedT s) t] [eEqF (eVarT u) t] :=
    (ext_termGraph_mp E t (varT u)).weakL_subset (by intro φ hφ; simp at hφ ⊢; tauto)
  have hts : ExtDerives pm E [eLeF (eVarT u) (embedT (boundTerm E t)),
      embedF (termGraph E t (varT u)), eEqF (embedT s) t] [eEqF t (embedT s)] :=
    (ExtDerives.eqSymm (Γ := []) (Δ := []) (embedT s) t).weakL_subset fun _ hφ => by
      simp only [List.mem_singleton] at hφ; subst hφ
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hus : ExtDerives pm E [eLeF (eVarT u) (embedT (boundTerm E t)),
      embedF (termGraph E t (varT u)), eEqF (embedT s) t] [eEqF (eVarT u) (embedT s)] :=
    ExtDerives.eqTrans _ t _ hut hts
  have hrew : ExtDerives pm E
      [eLeF (eVarT u) (embedT (boundTerm E t)), embedF (termGraph E t (varT u)), eEqF (embedT s) t]
      [subst1 u (embedT s) (embedF (termGraph E t (varT u)))] :=
    ExtDerives.eqRewriteR u (eVarT u) (embedT s) (embedF (termGraph E t (varT u))) hus
      (by
        have h1 : subst1 u (eVarT (ar := E.ar) u) (embedF (termGraph E t (varT u))) =
            embedF (termGraph E t (varT u)) := by
          rw [← embedF_varT, ← embedF_subst1, termGraph_subst1_out E t u (varT u) hu_t]
        rw [h1]
        exact ExtDerives.of_mem (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self)
  rw [← embedF_subst1, termGraph_subst1_out E t u s hu_t] at hrew
  exact hrew

/-! ### Substitution Invariance of `termGraph` under Graph Hypotheses -/

/-- Under `termGraph E r w`, `termGraph E (substTerm1 x r t) s` implies
`subst1 x w (termGraph E t s)` whenever `x ∉ s.varFinset`. -/
theorem termGraph_subst_mp {pm : Option ℕ} {k : ℕ} (E : ExtDefSpec pm k)
    (t r : (extTacLang k E.ar).Term ℕ) (x : ℕ) :
    ∀ (w s : L_TAC0.Term ℕ), x ∉ s.varFinset →
      Derives tac0Spec [termGraph E r w, termGraph E (substTerm1 x r t) s]
        [subst1 x w (termGraph E t s)] := by
  induction t with
  | var v =>
    intro w s hxs
    by_cases hvx : v = x
    · subst hvx
      have hsub1 : substTerm1 v r (eVarT v) = r := by simp [substTerm1_eq_subst, Term.subst]
      rw [hsub1, termGraph_var]
      have hsub2 : subst1 v w (eqF s (varT v)) = eqF s w := by
        rw [subst1, subst_eqF]; simp only [Term.subst, ↓reduceIte]; rw [subst_notMem_cg2 hxs]
      exact cast_head_cg2 hsub2.symm (cut1_cg2 (termGraph E r s)
        (of_mem_cg2 (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self)
        (cut1_cg2 (termGraph E r w)
          (of_mem_cg2 (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self)
          (weakL_sub_cg2 (Γ := [termGraph E r s, termGraph E r w])
            (fun _ hφ => by
              rcases List.mem_cons.mp hφ with rfl | hφ'
              · exact List.mem_cons_of_mem _ List.mem_cons_self
              · rcases List.mem_singleton.mp hφ' with rfl; exact List.mem_cons_self)
            (termGraph_uniq E r s w))))
    · have hsub1 : substTerm1 x r (eVarT v) = eVarT v := by
        simp [substTerm1_eq_subst, Term.subst, hvx]
      rw [hsub1, termGraph_var]
      have hsub2 : subst1 x w (eqF s (varT v)) = eqF s (varT v) := by
        rw [subst1, subst_eqF]; simp only [Term.subst, hvx, ↓reduceIte]; rw [subst_notMem_cg2 hxs]
      exact cast_head_cg2 hsub2.symm
        (of_mem_cg2 (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self)
  | @func m f ts ih =>
    intro w s hxs
    let t := (Term.func f ts : (extTacLang k E.ar).Term ℕ)
    let ts' : Fin m → (extTacLang k E.ar).Term ℕ := fun j => substTerm1 x r (ts j)
    have hst : substTerm1 x r t = Term.func f ts' := rfl
    -- Prove for completely fresh variables `uw, us` above everything in `t`, `r`, `x`, `m`, then
    -- lift!
    let bound0 := max (max (t.varFinset.sup id) ((Term.func f ts').varFinset.sup id))
      (max (r.varFinset.sup id) x) + m + 5
    let uw := bound0
    let us := bound0 + 1
    have hfresh : Derives tac0Spec [termGraph E r (varT uw),
        termGraph E (Term.func f ts') (varT us)]
        [subst1 x (varT uw) (termGraph E t (varT us))] := by
      let out0 := t.varFinset.sup id + 1
      let baseIdx := out0 + 1
      let out0' := (Term.func f ts').varFinset.sup id + 1
      let baseIdx' := out0' + 1
      have hts_lt : ∀ j : Fin m, ∀ v ∈ (ts j).varFinset, v < out0 := fun j v hv => by
        have hm : v ∈ t.varFinset := by
          simp only [t, Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]
          exact ⟨j, hv⟩
        have hle : v ≤ t.varFinset.sup id := Finset.le_sup (f := id) hm; omega
      have hts'_lt : ∀ j : Fin m, ∀ v ∈ (ts' j).varFinset, v < out0' := fun j v hv => by
        have hm : v ∈ (Term.func f ts').varFinset := by
          simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]
          exact ⟨j, hv⟩
        have hle : v ≤ (Term.func f ts').varFinset.sup id := Finset.le_sup (f := id) hm; omega
      by_cases hxt : x ∈ t.varFinset
      · rw [termGraph_func_eq E f ts' (varT us) (fun j hm => by
            simp only [Term.varFinset, Finset.mem_singleton, us, bound0, t] at hm
            have := j.isLt; omega),
          termGraph_func_eq E f ts (varT us) (fun j hm => by
            simp only [Term.varFinset, Finset.mem_singleton, us, bound0, t] at hm
            have := j.isLt; omega)]
        let gs : Fin m → ℕ × L_TAC0.Term ℕ × L_TAC0.Formula ℕ := fun j =>
          (baseIdx + j.val, boundTerm E (ts j), termGraph E (ts j) (varT (baseIdx + j.val)))
        let gs' : Fin m → ℕ × L_TAC0.Term ℕ × L_TAC0.Formula ℕ := fun j =>
          (baseIdx' + j.val, boundTerm E (ts' j), termGraph E (ts' j) (varT (baseIdx' + j.val)))
        have hdist_gs : Function.Injective (fun j => (gs j).1) := fun a b h =>
          Fin.ext (by simp only [gs] at h; omega)
        have hdist_gs' : Function.Injective (fun j => (gs' j).1) := fun a b h =>
          Fin.ext (by simp only [gs'] at h; omega)
        have hx_lt_out0 : x < out0 := by
          have hle : x ≤ t.varFinset.sup id := Finset.le_sup (f := id) hxt; omega
        refine cast_head_cg2 (foldBdEx_subst1_all gs _ x (varT uw)
          (fun j => by simp only [gs, baseIdx]; omega)
          (fun j hm => by
            simp only [gs, Term.varFinset, Finset.mem_singleton, uw, bound0, baseIdx, out0] at hm
            have := j.isLt; omega)).symm ?_
        -- Eliminate `foldBdEx m gs'` on the left with fresh `vs j := us + 1 + j.val`!
        let vs : Fin m → ℕ := fun j => us + 1 + j.val
        have hdist_vs : Function.Injective vs :=
          fun a b h => Fin.ext (by simp only [vs] at h; omega)
        refine .permL (List.Perm.swap _ _ _) ?_
        refine derives_foldBdEx_elim gs' _ vs hdist_gs' hdist_vs
          (fun j₁ j₂ hm => by
            have := hts'_lt j₂ _ (boundTerm_varFinset E (ts' j₂) hm)
            simp only [gs', baseIdx'] at *; omega)
          (fun j₁ j₂ hne hm => by
            rcases Finset.mem_union.mp (termGraph_freeVarFinset E (ts' j₂) _ hm) with hv | ht
            · simp only [gs', Term.varFinset, Finset.mem_singleton] at hv
              exact hne (Fin.ext (by omega))
            · have := hts'_lt j₂ _ ht; simp only [gs', baseIdx'] at *; omega)
          (fun j₁ j₂ h => by
            simp only [vs, gs', us, bound0, baseIdx', out0'] at h; have := j₂.isLt; omega)
          (fun j₁ j₂ hm => by
            have := hts'_lt j₂ _ (boundTerm_varFinset E (ts' j₂) hm)
            simp only [vs, us, bound0, out0'] at *; omega)
          (fun j₁ j₂ hm => by
            rcases Finset.mem_union.mp (termGraph_freeVarFinset E (ts' j₂) _ hm) with hv | ht
            · simp only [vs, us, bound0, baseIdx', out0', Term.varFinset,
                Finset.mem_singleton] at hv
              have := j₂.isLt; omega
            · have := hts'_lt j₂ _ ht; simp only [vs, us, bound0, out0'] at *; omega)
          (fun j hm => by
            cases f with
            | base fb =>
              simp only [eqF_eq_equal, Term.equal, Term.bdEqual, BoundedFormula.freeVarFinset,
                Finset.mem_union] at hm
              rcases hm with h1 | h2
              · simp [Term.relabel, Term.varFinsetLeft, vs, us] at h1; omega
              · have h2' := relabel_varFinsetLeft_subset _ h2
                simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and,
                  Finset.mem_singleton] at h2'
                obtain ⟨j', hj'⟩ := h2'
                simp only [vs, us, bound0, Term.varFinset] at hj'; have := j'.isLt; omega
            | ext i =>
              obtain ⟨v, hv, hvv⟩ := Finset.mem_biUnion.mp (freeVarFinset_subst_subset _ _ hm)
              have hle := E.fvF i v hv
              by_cases hlt : v < E.ar i
              · simp only [hlt, ↓reduceDIte, Term.varFinset, Finset.mem_singleton, vs, us,
                  bound0] at hvv; omega
              · have heq : v = E.ar i := by omega
                subst heq
                simp only [lt_irrefl, ↓reduceDIte, ↓reduceIte, Term.varFinset, Finset.mem_singleton,
                  vs, us] at hvv; omega)
          (fun j φ hφ hm => by
            rcases List.mem_singleton.mp hφ with rfl
            rcases Finset.mem_union.mp (termGraph_freeVarFinset E r (varT uw) hm) with h1 | h2
            · simp only [Term.varFinset, Finset.mem_singleton, vs, us, uw] at h1; omega
            · have hle : vs j ≤ r.varFinset.sup id := Finset.le_sup (f := id) h2
              simp only [vs, us, bound0] at *; omega)
          (fun j φ hφ hm => by
            rcases List.mem_singleton.mp hφ with rfl
            rcases foldBdEx_freeVarFinset _ _ hm with ⟨hin, _⟩ | ⟨j', _, hb | hg⟩
            · obtain ⟨v, hv, hvv⟩ := Finset.mem_biUnion.mp (freeVarFinset_subst_subset _ _ hin)
              by_cases hvx : v = x
              · subst hvx; simp only [↓reduceIte, Term.varFinset, Finset.mem_singleton,
                  vs, us, uw] at hvv; omega
              · simp only [hvx, ↓reduceIte, Term.varFinset, Finset.mem_singleton] at hvv
                subst hvv
                cases f with
                | base fb =>
                  simp only [eqF_eq_equal, Term.equal, Term.bdEqual, BoundedFormula.freeVarFinset,
                    Finset.mem_union] at hv
                  rcases hv with h1 | h2
                  · simp only [Term.relabel, Term.varFinsetLeft, Finset.mem_singleton,
                      vs, us] at h1; omega
                  · have h2' := relabel_varFinsetLeft_subset _ h2
                    simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and,
                      Finset.mem_singleton] at h2'
                    obtain ⟨j'', hj''⟩ := h2'
                    simp only [vs, us, bound0, t, Term.varFinset] at hj''; have := j''.isLt; omega
                | ext i =>
                  obtain ⟨w', hw', hvw'⟩ :=
                    Finset.mem_biUnion.mp (freeVarFinset_subst_subset _ _ hv)
                  have hle := E.fvF i w' hw'
                  by_cases hlt : w' < E.ar i
                  · simp only [hlt, ↓reduceDIte, Term.varFinset, Finset.mem_singleton, vs, us,
                      bound0, t] at hvw'; omega
                  · have heq : w' = E.ar i := by omega
                    subst heq
                    simp only [lt_irrefl, ↓reduceDIte, ↓reduceIte, Term.varFinset,
                      Finset.mem_singleton, vs, us] at hvw'; omega
            · obtain ⟨v, hv, hvv⟩ := Finset.mem_biUnion.mp (varFinset_subst_subset _ _ hb)
              by_cases hvx : v = x
              · subst hvx; simp only [↓reduceIte, Term.varFinset, Finset.mem_singleton,
                  vs, us, uw] at hvv; omega
              · simp only [hvx, ↓reduceIte, Term.varFinset, Finset.mem_singleton] at hvv
                subst hvv; have := hts_lt j' _ (boundTerm_varFinset E (ts j') hv)
                simp only [vs, us, bound0, out0] at *; omega
            · obtain ⟨v, hv, hvv⟩ := Finset.mem_biUnion.mp (freeVarFinset_subst_subset _ _ hg)
              by_cases hvx : v = x
              · subst hvx; simp only [↓reduceIte, Term.varFinset, Finset.mem_singleton,
                  vs, us, uw] at hvv; omega
              · simp only [hvx, ↓reduceIte, Term.varFinset, Finset.mem_singleton] at hvv
                subst hvv
                rcases Finset.mem_union.mp (termGraph_freeVarFinset E (ts j') _ hv) with h1 | h2
                · simp only [Term.varFinset, Finset.mem_singleton, vs, us, bound0, baseIdx,
                    out0] at h1; have := j'.isLt; omega
                · have := hts_lt j' _ h2; simp only [vs, us, bound0, out0] at *; omega) ?_
        let Γ' : List (L_TAC0.Formula ℕ) := (List.ofFn fun j => leF (varT (vs j)) (gs' j).2.1) ++
          (List.ofFn fun j => subst1 (gs' j).1 (varT (vs j)) (gs' j).2.2) ++
          (match f with
            | .base fb => eqF (varT us) (Term.func fb fun j => varT (baseIdx' + j.val))
            | .ext i => (E.defF i).subst fun v =>
                if h : v < E.ar i then varT (baseIdx' + v)
                else if v = E.ar i then varT us else varT v).subst
            (finSubst (fun j => (gs' j).1) (fun j => varT (vs j))) :: [termGraph E r (varT uw)]
        refine cast_seq_cg2 (Γ₁ := Γ') (by cases f <;> rfl) rfl ?_
        have hgr_vs : ∀ j : Fin m,
            Derives tac0Spec Γ' [subst1 x (varT uw) (termGraph E (ts j) (varT (vs j)))] := by
          intro j
          have hr_mem : Derives tac0Spec Γ' [termGraph E r (varT uw)] :=
            of_mem_cg2 (by simp [Γ']) List.mem_cons_self
          have hts'_mem : Derives tac0Spec Γ' [termGraph E (ts' j) (varT (vs j))] :=
            cast_head_cg2
              (termGraph_subst1_out E (ts' j) (baseIdx' + j.val) (varT (vs j)) (fun hm => by
                have := hts'_lt j _ hm; simp only [baseIdx'] at *; omega))
              (of_mem_cg2
                (by simp only [Γ', List.mem_append, List.mem_ofFn]; exact Or.inl (Or.inr ⟨j, rfl⟩))
                List.mem_cons_self)
          have hstep := ih j (varT uw) (varT (vs j)) (fun hm => by
            simp only [Term.varFinset, Finset.mem_singleton, vs, us, bound0] at hm; omega)
          exact cut1_cg2 _ hr_mem
            (cut1_cg2 _ (weakL_sub_cg2 (fun _ hφ => List.mem_cons_of_mem _ hφ) hts'_mem)
              (weakL_sub_cg2
                (Γ := [termGraph E r (varT uw), termGraph E (ts' j) (varT (vs j))])
                (fun _ hφ => by
                  rcases List.mem_cons.mp hφ with rfl | hφ'
                  · exact List.mem_cons_of_mem _ List.mem_cons_self
                  · rcases List.mem_singleton.mp hφ' with rfl; exact List.mem_cons_self)
                hstep))
        have hle_vs : ∀ j : Fin m,
            Derives tac0Spec Γ' [leF (varT (vs j)) (substTerm1 x (varT uw) (boundTerm E (ts j)))]
              := by
          intro j
          have hbd : Derives tac0Spec
              [subst1 x (varT uw) (termGraph E (ts j) (varT (vs j)))]
              [(leF (varT (vs j)) (boundTerm E (ts j))).subst
                (fun v => if v = x then varT uw else varT v)] :=
            subst_d_cg2 (fun v => if v = x then varT uw else varT v)
              (termGraph_le_bound E (ts j) (varT (vs j)))
          have hle_sub : (leF (varT (vs j)) (boundTerm E (ts j))).subst
              (fun v => if v = x then varT uw else varT v) =
              leF (varT (vs j)) (substTerm1 x (varT uw) (boundTerm E (ts j))) := by
            rw [subst_leF]; have hne : vs j ≠ x := by simp only [vs, us, bound0]; omega
            simp [Term.subst, hne, substTerm1_eq_subst]
          have hbd' := cast_head_cg2 hle_sub hbd
          exact cut1_cg2 _ (hgr_vs j)
            (weakL_sub_cg2 (Γ := [subst1 x (varT uw) (termGraph E (ts j) (varT (vs j)))])
              (fun _ hφ => by rcases List.mem_singleton.mp hφ with rfl; exact List.mem_cons_self)
              hbd')
        refine derives_foldBdEx_intro
          (fun j => ((gs j).1, substTerm1 x (varT uw) (gs j).2.1, subst1 x (varT uw) (gs j).2.2))
          _ (fun j => varT (vs j)) hdist_gs
          (fun j₁ j₂ hm => by
            obtain ⟨v, hv, hvv⟩ := Finset.mem_biUnion.mp (varFinset_subst_subset _ _ hm)
            by_cases hvx : v = x
            · subst hvx; simp only [↓reduceIte, Term.varFinset, Finset.mem_singleton, gs, uw,
                bound0, baseIdx, out0] at hvv; have := j₁.isLt; omega
            · simp only [hvx, ↓reduceIte, Term.varFinset, Finset.mem_singleton] at hvv
              subst hvv; have := hts_lt j₂ _ (boundTerm_varFinset E (ts j₂) hv)
              simp only [gs, baseIdx] at *; omega)
          (fun j₁ j₂ hne hm => by
            obtain ⟨v, hv, hvv⟩ := Finset.mem_biUnion.mp (freeVarFinset_subst_subset _ _ hm)
            by_cases hvx : v = x
            · subst hvx; simp only [↓reduceIte, Term.varFinset, Finset.mem_singleton, gs, uw,
                bound0, baseIdx, out0] at hvv; have := j₁.isLt; omega
            · simp only [hvx, ↓reduceIte, Term.varFinset, Finset.mem_singleton] at hvv
              subst hvv
              rcases Finset.mem_union.mp (termGraph_freeVarFinset E (ts j₂) _ hv) with h1 | h2
              · simp only [gs, Term.varFinset, Finset.mem_singleton] at h1
                exact hne (Fin.ext (by omega))
              · have := hts_lt j₂ _ h2; simp only [gs, baseIdx] at *; omega)
          (fun j₁ j₂ hm => by
            simp only [gs, vs, us, bound0, baseIdx, out0, Term.varFinset,
              Finset.mem_singleton] at hm
            have := j₁.isLt; omega)
          hle_vs
          (fun j => by
            have hcomm : subst1 (baseIdx + j.val) (varT (vs j))
                (subst1 x (varT uw) (termGraph E (ts j) (varT (baseIdx + j.val)))) =
                subst1 x (varT uw) (termGraph E (ts j) (varT (vs j))) := by
              rw [← termGraph_subst1_out E (ts j) (baseIdx + j.val) (varT (vs j)) (fun hm => by
                have := hts_lt j _ hm; simp only [baseIdx] at *; omega)]
              simp only [subst1, formula_subst_subst]
              refine formula_subst_congr fun v hv => ?_
              rcases Finset.mem_union.mp (termGraph_freeVarFinset E (ts j) _ hv) with h1 | h2
              · simp only [Term.varFinset, Finset.mem_singleton] at h1; subst h1
                have hne1 : baseIdx + j.val ≠ x := by simp only [baseIdx]; omega
                have hne2 : vs j ≠ x := by simp only [vs, us, bound0]; omega
                simp [hne1, hne2, Term.subst]
              · have hne1 : v ≠ baseIdx + j.val := by
                  have := hts_lt j _ h2; simp only [baseIdx]; omega
                by_cases hvx : v = x
                · subst hvx
                  have hne2 : uw ≠ baseIdx + j.val := by
                    simp only [uw, bound0, baseIdx, out0]; have := j.isLt; omega
                  simp [hne1, hne2, Term.subst]
                · simp [hne1, hvx, Term.subst]
            exact cast_head_cg2 hcomm.symm (hgr_vs j)) ?_
        -- Inner formula is IDENTICAL to the one already in `Γ'`!
        have hinner_eq : (subst1 x (varT uw) (match f with
            | .base fb => eqF (varT us) (Term.func fb fun j => varT (baseIdx + j.val))
            | .ext i => (E.defF i).subst fun v =>
                if h : v < E.ar i then varT (baseIdx + v)
                else if v = E.ar i then varT us else varT v)).subst
            (finSubst (fun j => (gs j).1) (fun j => varT (vs j))) =
            (match f with
            | .base fb => eqF (varT us) (Term.func fb fun j => varT (baseIdx' + j.val))
            | .ext i => (E.defF i).subst fun v =>
                if h : v < E.ar i then varT (baseIdx' + v)
                else if v = E.ar i then varT us else varT v).subst
            (finSubst (fun j => (gs' j).1) (fun j => varT (vs j))) := by
          cases f with
          | base fb =>
            rw [subst1, subst_eqF, subst_eqF, subst_eqF]
            have h1 : us ≠ x := by simp only [us, bound0]; omega
            congr 1
            · simp only [Term.subst, h1, ↓reduceIte]
              rw [finSubst_apply_ne (fun j h => by
                  simp only [gs, us, bound0, baseIdx, out0] at h; have := j.isLt; omega),
                finSubst_apply_ne (fun j h => by
                  simp only [gs', us, bound0, baseIdx', out0'] at h; have := j.isLt; omega)]
            · simp only [Term.subst]; congr 1; funext j
              have hne : baseIdx + j.val ≠ x := by simp only [baseIdx]; omega
              simp only [hne, ↓reduceIte, Term.subst]
              rw [finSubst_apply_eq hdist_gs j, finSubst_apply_eq hdist_gs' j]
          | ext i =>
            simp only [subst1, formula_subst_subst]
            refine formula_subst_congr fun v hv => ?_
            have hle := E.fvF i v hv
            by_cases hlt : v < E.ar i
            · have hne : baseIdx + v ≠ x := by simp only [baseIdx]; omega
              simp only [hlt, ↓reduceDIte, Term.subst, hne, ↓reduceIte]
              rw [finSubst_apply_eq hdist_gs ⟨v, hlt⟩, finSubst_apply_eq hdist_gs' ⟨v, hlt⟩]
            · have heq : v = E.ar i := by omega
              subst heq
              have hne : us ≠ x := by simp only [us, bound0]; omega
              simp only [lt_irrefl, ↓reduceDIte, ↓reduceIte, Term.subst, hne]
              rw [finSubst_apply_ne (fun j h => by
                  simp only [gs, us, bound0, baseIdx, out0] at h; have := j.isLt; omega),
                finSubst_apply_ne (fun j h => by
                  simp only [gs', us, bound0, baseIdx', out0'] at h; have := j.isLt; omega)]
        exact cast_head_cg2 (hinner_eq.symm.trans (by cases f <;> rfl))
          (of_mem_cg2 (by simp [Γ']) List.mem_cons_self)
      · -- `x ∉ t.varFinset`: substitution is a no-op on both sides!
        have hts'_eq : ts' = ts := funext fun j => subst_notMem_cg2 fun h =>
          hxt (by
            simp only [t, Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]
            exact ⟨j, h⟩)
        have hx_not_tg : x ∉ (termGraph E t (varT us)).freeVarFinset := fun hm => by
          rcases Finset.mem_union.mp (termGraph_freeVarFinset E t (varT us) hm) with h1 | h2
          · simp only [Term.varFinset, Finset.mem_singleton, us, bound0] at h1; omega
          · exact hxt h2
        have hsub_id : subst1 x (varT uw) (termGraph E t (varT us)) =
            termGraph E t (varT us) :=
          (formula_subst_congr (σ₂ := Term.var) fun v hv => by
            have hne : v ≠ x := fun h => hx_not_tg (h ▸ hv); simp [hne]).trans (formula_subst_var _)
        exact cast_seq_cg2
          (Γ₁ := [termGraph E r (varT uw), termGraph E t (varT us)])
          (Δ₁ := [termGraph E t (varT us)])
          (congrArg (fun x => [termGraph E r (varT uw), termGraph E (Term.func f x) (varT us)])
            hts'_eq.symm)
          (congrArg (fun x : L_TAC0.Formula ℕ => [x]) hsub_id.symm)
          (of_mem_cg2 (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self)
    -- Lift `hfresh` from `(uw, us)` to arbitrary `(w, s)` using `Derives.subst`.
    let σ : ℕ → L_TAC0.Term ℕ := fun v => if v = uw then w else if v = us then s else varT v
    have hlift : Derives tac0Spec
        [(termGraph E r (varT uw)).subst σ, (termGraph E (Term.func f ts') (varT us)).subst σ]
        [(subst1 x (varT uw) (termGraph E t (varT us))).subst σ] :=
      subst_d_cg2 σ hfresh
    have h1 : (termGraph E r (varT uw)).subst σ = termGraph E r w := by
      simp only [termGraph_eq_core, subst1, formula_subst_subst]
      refine formula_subst_congr fun v hv => ?_
      rcases Finset.mem_insert.mp (termGraphCore_freeVarFinset E r hv) with rfl | ht
      · simp [σ, Term.subst]
      · have hle : v ≤ r.varFinset.sup id := Finset.le_sup (f := id) ht
        have hne1 : v ≠ r.varFinset.sup id + 1 := by omega
        have hne2 : v ≠ uw := by simp only [uw, bound0]; omega
        have hne3 : v ≠ us := by simp only [us, bound0]; omega
        simp [σ, hne1, hne2, hne3, Term.subst]
    have h2 : (termGraph E (Term.func f ts') (varT us)).subst σ =
        termGraph E (substTerm1 x r t) s := by
      rw [hst]
      let t' : (extTacLang k E.ar).Term ℕ := Term.func f ts'
      change (termGraph E t' (varT us)).subst σ = termGraph E t' s
      simp only [termGraph_eq_core, subst1, formula_subst_subst]
      refine formula_subst_congr fun v hv => ?_
      rcases Finset.mem_insert.mp (termGraphCore_freeVarFinset E t' hv) with rfl | ht
      · have hne : us ≠ uw := by simp only [us, uw]; omega
        simp [σ, hne, Term.subst]
      · have hle : v ≤ t'.varFinset.sup id := Finset.le_sup (f := id) ht
        have hne1 : v ≠ t'.varFinset.sup id + 1 := by omega
        have hle' : v ≤ (Term.func f ts').varFinset.sup id := hle
        have hne2 : v ≠ uw := by simp only [uw, bound0]; omega
        have hne3 : v ≠ us := by simp only [us, bound0]; omega
        simp [σ, hne1, hne2, hne3, Term.subst]
    have h3 : (subst1 x (varT uw) (termGraph E t (varT us))).subst σ =
        subst1 x w (termGraph E t s) := by
      simp only [termGraph_eq_core, subst1, formula_subst_subst]
      refine formula_subst_congr fun v hv => ?_
      rcases Finset.mem_insert.mp (termGraphCore_freeVarFinset E t hv) with rfl | ht
      · have hne1 : us ≠ x := by simp only [us, bound0]; omega
        have hne2 : us ≠ uw := by simp only [us, uw]; omega
        simp only [↓reduceIte, Term.subst, hne1, hne2, σ]
        exact (subst_notMem_cg2 hxs).symm
      · have hle : v ≤ t.varFinset.sup id := Finset.le_sup (f := id) ht
        have hne1 : v ≠ t.varFinset.sup id + 1 := by omega
        by_cases hvx : v = x
        · subst hvx; simp [hne1, σ, Term.subst]
        · have hne2 : v ≠ uw := by simp only [uw, bound0]; omega
          have hne3 : v ≠ us := by simp only [us, bound0]; omega
          simp [hne1, hvx, hne2, hne3, σ, Term.subst]
    exact cast_seq_cg2
      (congrArg₂ (fun a b : L_TAC0.Formula ℕ => [a, b]) h1 h2)
      (congrArg (fun a : L_TAC0.Formula ℕ => [a]) h3) hlift

/-- Converse direction of substitution invariance: under `termGraph E r w`,
`subst1 x w (termGraph E t s)` implies `termGraph E (substTerm1 x r t) s` when `x ∉ s.varFinset`. -/
theorem termGraph_subst_mpr {pm : Option ℕ} {k : ℕ} (E : ExtDefSpec pm k)
    (t r : (extTacLang k E.ar).Term ℕ) (x : ℕ) (w s : L_TAC0.Term ℕ) (hxs : x ∉ s.varFinset) :
    Derives tac0Spec [termGraph E r w, subst1 x w (termGraph E t s)]
      [termGraph E (substTerm1 x r t) s] := by
  let u := max (max (t.varFinset.sup id) (r.varFinset.sup id))
    (max (max (w.varFinset.sup id) (s.varFinset.sup id)) x) + 1
  have hu_t : u ∉ t.varFinset := fun h => by
    have hle : u ≤ t.varFinset.sup id := Finset.le_sup (f := id) h; omega
  have hu_r : u ∉ r.varFinset := fun h => by
    have hle : u ≤ r.varFinset.sup id := Finset.le_sup (f := id) h; omega
  have hu_w : u ∉ w.varFinset := fun h => by
    have hle : u ≤ w.varFinset.sup id := Finset.le_sup (f := id) h; omega
  have hu_s : u ∉ s.varFinset := fun h => by
    have hle : u ≤ s.varFinset.sup id := Finset.le_sup (f := id) h; omega
  have hu_x : u ≠ x := by omega
  have hu_st : u ∉ (substTerm1 x r t).varFinset := fun h => by
    obtain ⟨v, hv, hvu⟩ := Finset.mem_biUnion.mp (varFinset_subst_subset _ _ h)
    by_cases hvx : v = x
    · subst hvx; simp only [↓reduceIte] at hvu; exact hu_r hvu
    · simp only [hvx, ↓reduceIte, Term.varFinset, Finset.mem_singleton] at hvu
      exact hu_t (hvu ▸ hv)
  refine cut1_cg2 _ (weakL0_cg2 (termGraph_ex E (substTerm1 x r t) u hu_st)) ?_
  refine exL_cg2 u u _
    (fun φ hφ hm => by
      rcases List.mem_cons.mp hφ with rfl | hφ'
      · rcases Finset.mem_union.mp (termGraph_freeVarFinset E r w hm) with h1 | h2
        · exact hu_w h1
        · exact hu_r h2
      · rcases List.mem_singleton.mp hφ' with rfl
        obtain ⟨v, hv, hvu⟩ := Finset.mem_biUnion.mp (freeVarFinset_subst_subset _ _ hm)
        by_cases hvx : v = x
        · subst hvx; simp only [↓reduceIte] at hvu; exact hu_w hvu
        · simp only [hvx, ↓reduceIte, Term.varFinset, Finset.mem_singleton] at hvu
          subst hvu
          rcases Finset.mem_union.mp (termGraph_freeVarFinset E t s hv) with h1 | h2
          · exact hu_s h1
          · exact hu_t h2)
    (fun φ hφ hm => by
      rcases List.mem_singleton.mp hφ with rfl
      rcases Finset.mem_union.mp (termGraph_freeVarFinset E (substTerm1 x r t) s hm) with h1 | h2
      · exact hu_s h1
      · exact hu_st h2)
    (not_mem_freeVarFinset_exVar u _) ?_
  have hsf : subst1 u (varT u) (leF (varT u) (boundTerm E (substTerm1 x r t)) ⊓
      termGraph E (substTerm1 x r t) (varT u)) =
      leF (varT u) (boundTerm E (substTerm1 x r t)) ⊓ termGraph E (substTerm1 x r t) (varT u) := by
    have hfn : (fun v => if v = u then (varT u : L_TAC0.Term ℕ) else varT v) = Term.var := by
      funext v; by_cases hv : v = u <;> simp [hv]
    change BoundedFormula.subst _ _ = _; rw [hfn, formula_subst_var]
  refine cast_l0_cg2 hsf.symm (Derives.andL ?_)
  set Γ := [leF (varT u) (boundTerm E (substTerm1 x r t)),
    termGraph E (substTerm1 x r t) (varT u), termGraph E r w, subst1 x w (termGraph E t s)]
  have h1 : Derives tac0Spec Γ [subst1 x w (termGraph E t (varT u))] :=
    weakL_sub_cg2 (Γ := [termGraph E r w, termGraph E (substTerm1 x r t) (varT u)])
      (fun _ hφ => by
        rcases List.mem_cons.mp hφ with rfl | hφ'
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
        · rcases List.mem_singleton.mp hφ' with rfl
          exact List.mem_cons_of_mem _ List.mem_cons_self)
      (termGraph_subst_mp E t r x w (varT u) (fun h => by
        simp only [Term.varFinset, Finset.mem_singleton] at h; exact hu_x h.symm))
  have huniq_sub : Derives tac0Spec
      [subst1 x w (termGraph E t (varT u)), subst1 x w (termGraph E t s)] [eqF (varT u) s] := by
    have h0 : Derives tac0Spec
        [subst1 x w (termGraph E t (varT u)), subst1 x w (termGraph E t s)]
        [(eqF (varT u) s).subst (fun v => if v = x then w else varT v)] :=
      subst_d_cg2 (fun v => if v = x then w else varT v)
        (termGraph_uniq E t (varT u) s)
    have heq_sub : (eqF (varT u) s).subst (fun v => if v = x then w else varT v) =
        eqF (varT u) s := by
      rw [subst_eqF]; simp only [Term.subst, hu_x, ↓reduceIte]; rw [subst_notMem_cg2 hxs]
    exact cast_head_cg2 heq_sub h0
  have hus : Derives tac0Spec Γ [eqF (varT u) s] :=
    cut1_cg2 _ h1 (weakL_sub_cg2
      (Γ := [subst1 x w (termGraph E t (varT u)), subst1 x w (termGraph E t s)])
      (fun _ hφ => by
        rcases List.mem_cons.mp hφ with rfl | hφ'
        · exact List.mem_cons_self
        · rcases List.mem_singleton.mp hφ' with rfl
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ List.mem_cons_self))) )
      huniq_sub)
  have hrew := eqRw1_cg2 u (varT u) s (termGraph E (substTerm1 x r t) (varT u)) hus
    (cast_head_cg2 (termGraph_subst1_out E (substTerm1 x r t) u (varT u) hu_st).symm
      (of_mem_cg2 (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self))
  exact cast_head_cg2 (termGraph_subst1_out E (substTerm1 x r t) u s hu_st) hrew

end

end Papers.arxiv_2605_23805
