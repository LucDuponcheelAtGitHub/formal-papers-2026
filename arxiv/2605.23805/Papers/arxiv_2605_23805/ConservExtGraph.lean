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

public import Papers.arxiv_2605_23805.ConservExtBase
import Mathlib.Tactic.FinCases

/-!
# Term-Graph Elimination Properties for Conservative Extensions (`arXiv:2605.23805`, Sec. 4)

This module proves the core syntactic properties of `termGraph E t out`:
- `termGraph_isEsb`, `termGraph_ex`, `termGraph_uniq`, `termGraph_exUnique`: every extended term
  graph is `esb` in `TAC⁰` and provably defines a unique bounded value.
- `termGraph_embed_iff`: for base terms `s`, `termGraph E (embedT s) out ↔ out = s` in `TAC⁰`.
- `ext_termGraph_iff`: for every extended term `t`, `embedF (termGraph E t out) ↔ out = t` in
  `ExtDerives pm E`.
- `termGraph_subst_in_ctx`: substitution invariance of `termGraph` under graph assumptions in `Γ`.
-/

namespace Papers.arxiv_2605_23805

open FirstOrder FirstOrder.Language

public section

private theorem cast_head_cg {Γ : List (L_TAC0.Formula ℕ)} {φ ψ : L_TAC0.Formula ℕ}
    (h : φ = ψ) (d : Derives tac0Spec Γ [φ]) : Derives tac0Spec Γ [ψ] := h ▸ d

private theorem cast_l0_cg {Γ Δ : List (L_TAC0.Formula ℕ)} {φ ψ : L_TAC0.Formula ℕ}
    (h : φ = ψ) (d : Derives tac0Spec (φ :: Γ) Δ) : Derives tac0Spec (ψ :: Γ) Δ := h ▸ d

private theorem cast_Γ_cg {Γ₁ Γ₂ Δ : List (L_TAC0.Formula ℕ)} (h : Γ₁ = Γ₂)
    (d : Derives tac0Spec Γ₁ Δ) : Derives tac0Spec Γ₂ Δ := h ▸ d

private theorem weakL0_cg {Γ Δ : List (L_TAC0.Formula ℕ)} (d : Derives tac0Spec [] Δ) :
    Derives tac0Spec Γ Δ := d.weakL_subset (fun _ h => by simp at h)

private theorem weakL_sub_cg {Γ₁ Γ₂ Δ : List (L_TAC0.Formula ℕ)} (h : ∀ φ ∈ Γ₁, φ ∈ Γ₂)
    (d : Derives tac0Spec Γ₁ Δ) : Derives tac0Spec Γ₂ Δ := d.weakL_subset h

private theorem cut1_cg {Γ Δ : List (L_TAC0.Formula ℕ)} (φ : L_TAC0.Formula ℕ)
    (d1 : Derives tac0Spec Γ [φ]) (d2 : Derives tac0Spec (φ :: Γ) Δ) :
    Derives tac0Spec Γ Δ :=
  Derives.cut (T := tac0Spec) φ
    (d1.weakR_subset (fun _ hx => (List.mem_singleton.mp hx) ▸ List.mem_cons_self)) d2

private theorem of_mem_cg {Γ Δ : List (L_TAC0.Formula ℕ)} {φ : L_TAC0.Formula ℕ}
    (h1 : φ ∈ Γ) (h2 : φ ∈ Δ) : Derives tac0Spec Γ Δ := Derives.of_mem h1 h2

private theorem exL_cg {Γ Δ : List (L_TAC0.Formula ℕ)} (x a : ℕ) (φ : L_TAC0.Formula ℕ)
    (hΓ : FreshForList a Γ) (hΔ : FreshForList a Δ) (hφ : a ∉ (exVar x φ).freeVarFinset)
    (d : Derives tac0Spec (subst1 x (varT a) φ :: Γ) Δ) :
    Derives tac0Spec (exVar x φ :: Γ) Δ :=
  Derives.exL (T := tac0Spec) x a φ hΓ hΔ hφ d

private theorem subst_d_cg {Γ Δ : List (L_TAC0.Formula ℕ)} (σ : ℕ → L_TAC0.Term ℕ)
    (d : Derives tac0Spec Γ Δ) :
    Derives tac0Spec (Γ.map (·.subst σ)) (Δ.map (·.subst σ)) := Derives.subst (T := tac0Spec) σ d

private theorem eqRw1_cg {Γ : List (L_TAC0.Formula ℕ)} (x : ℕ) (t₁ t₂ : L_TAC0.Term ℕ)
    (φ : L_TAC0.Formula ℕ) (heq : Derives tac0Spec Γ [eqF t₁ t₂])
    (hφ : Derives tac0Spec Γ [subst1 x t₁ φ]) : Derives tac0Spec Γ [subst1 x t₂ φ] :=
  Derives.eqRewriteR (T := tac0Spec) x t₁ t₂ φ heq hφ

private theorem subst_notMem_cg {L : FirstOrder.Language} {x : ℕ} {t s : L.Term ℕ}
    (hx : x ∉ t.varFinset) : t.subst (fun v => if v = x then s else Term.var v) = t :=
  substTerm1_of_notMem hx

private theorem fv_not_cg {L : FirstOrder.Language} (φ : L.Formula ℕ) :
    φ.not.freeVarFinset = φ.freeVarFinset := by
  change (φ.imp ⊥).freeVarFinset = _; simp [BoundedFormula.freeVarFinset]

private theorem fv_inf_cg {L : FirstOrder.Language} (φ ψ : L.Formula ℕ) :
    (φ ⊓ ψ).freeVarFinset = φ.freeVarFinset ∪ ψ.freeVarFinset := by
  change (φ.imp ψ.not).not.freeVarFinset = _
  rw [fv_not_cg]; simp only [BoundedFormula.freeVarFinset, Finset.union_empty]

private theorem fv_eqF_cg {b : Bool} {s t : (tacLang b).Term ℕ} {v : ℕ}
    (h : v ∈ (eqF s t).freeVarFinset) : v ∈ s.varFinset ∨ v ∈ t.varFinset := by
  change v ∈ (BoundedFormula.equal (s.relabel Sum.inl) (t.relabel Sum.inl)).freeVarFinset at h
  simp only [BoundedFormula.freeVarFinset, Finset.mem_union] at h
  exact h.imp (fun hx => relabel_varFinsetLeft_subset _ hx)
    (fun hx => relabel_varFinsetLeft_subset _ hx)

private theorem fv_leF_cg {b : Bool} {s t : (tacLang b).Term ℕ} {v : ℕ}
    (h : v ∈ (leF s t).freeVarFinset) : v ∈ s.varFinset ∨ v ∈ t.varFinset := by
  simp only [leF_eq_rel, Relations.formula, Relations.boundedFormula, BoundedFormula.freeVarFinset,
    Finset.mem_biUnion, Finset.mem_univ, true_and] at h
  obtain ⟨l, hl⟩ := h; fin_cases l
  · exact Or.inl (relabel_varFinsetLeft_subset _ hl)
  · exact Or.inr (relabel_varFinsetLeft_subset _ hl)

private theorem exVar_alpha_cg (x x' : ℕ) (φ : L_TAC0.Formula ℕ)
    (hx' : x' ∉ φ.freeVarFinset.erase x) :
    exVar x φ = exVar x' (subst1 x (varT x') φ) := by
  change (allVar x φ.not).not = (allVar x' (subst1 x (varT x') φ).not).not
  congr 1; exact allVar_alpha x x' φ.not (by rwa [fv_not_cg])

/-! ### Generic `foldBdEx` Introduction, Elimination, and Substitution Helpers -/

/-- Substitution replacing `(gs j).1 ↦ ws j` (for pairwise distinct `(gs j).1`). -/
@[expose] noncomputable def finSubst {L : FirstOrder.Language} {m : ℕ}
    (vs : Fin m → ℕ) (ws : Fin m → L.Term ℕ) :
    ℕ → L.Term ℕ :=
  fun v => if h : ∃ j : Fin m, v = vs j then ws (Classical.choose h) else Term.var v

theorem finSubst_apply_eq {L : FirstOrder.Language} {m : ℕ} {vs : Fin m → ℕ}
    {ws : Fin m → L.Term ℕ} (hdist : Function.Injective vs) (j : Fin m) :
    finSubst vs ws (vs j) = ws j := by
  have hex : ∃ i : Fin m, vs j = vs i := ⟨j, rfl⟩
  simp only [finSubst, hex, ↓reduceDIte]
  have heq : Classical.choose hex = j := hdist (Classical.choose_spec hex).symm
  rw [heq]

theorem finSubst_apply_ne {L : FirstOrder.Language} {m : ℕ} {vs : Fin m → ℕ}
    {ws : Fin m → L.Term ℕ} {v : ℕ} (hne : ∀ j : Fin m, v ≠ vs j) :
    finSubst vs ws v = Term.var v := by
  have hnot : ¬ ∃ j : Fin m, v = vs j := by rintro ⟨j, hj⟩; exact hne j hj
  simp [finSubst, hnot]

/-- Substitute a single variable `x ↦ s` into `foldBdEx` when `x` is fresh for all bound vars and
their bounds/graphs. -/
theorem foldBdEx_subst1 {m : ℕ} (gs : Fin m → ℕ × L_TAC0.Term ℕ × L_TAC0.Formula ℕ)
    (inner : L_TAC0.Formula ℕ) (x : ℕ) (s : L_TAC0.Term ℕ)
    (hx_ne : ∀ j, (gs j).1 ≠ x) (hx_s : ∀ j, (gs j).1 ∉ s.varFinset)
    (hx_b : ∀ j, x ∉ (gs j).2.1.varFinset) (hx_g : ∀ j, x ∉ (gs j).2.2.freeVarFinset) :
    subst1 x s (foldBdEx m gs inner) = foldBdEx m gs (subst1 x s inner) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [foldBdEx_succ, bdEx_eq_exVar, subst1_eq_subst]
    set w := (gs (Fin.last m)).1
    set b := (gs (Fin.last m)).2.1
    set g := (gs (Fin.last m)).2.2
    have hwx : w ≠ x := hx_ne (Fin.last m)
    have hws : w ∉ s.varFinset := hx_s (Fin.last m)
    have hxb : x ∉ b.varFinset := hx_b (Fin.last m)
    have hxg : x ∉ g.freeVarFinset := hx_g (Fin.last m)
    rw [exVar_subst w w _ (fun v => if v = x then s else varT v) (fun y hy => by
      have hyw : y ≠ w := (Finset.mem_erase.mp hy).1
      by_cases hyx : y = x
      · subst hyx; simp only [↓reduceIte]; exact hws
      · simp only [hyx, ↓reduceIte, Term.varFinset, Finset.mem_singleton]; exact hyw.symm)]
    congr 1
    have hupd : Function.update (fun v => if v = x then s else varT v) w (varT w) =
        fun v => if v = x then s else varT v := by
      funext v; by_cases hv : v = w
      · subst hv; simp [Function.update, hwx]
      · simp [Function.update, hv]
    rw [hupd]
    change (leF (varT w) b).subst _ ⊓ (g.subst _ ⊓ (foldBdEx m _ inner).subst _) = _
    rw [subst_leF, subst_notMem_cg hxb,
      formula_subst_congr (φ := g) (σ₂ := Term.var) (fun v hv => by
        have hvx : v ≠ x := fun h => hxg (h ▸ hv); simp [hvx]),
      formula_subst_var]
    simp only [hwx, ↓reduceIte, Term.subst]
    congr 2
    exact ih (fun j => gs j.castSucc) (fun j => hx_ne j.castSucc) (fun j => hx_s j.castSucc)
      (fun j => hx_b j.castSucc) (fun j => hx_g j.castSucc)

theorem derives_foldBdEx_intro {Γ : List (L_TAC0.Formula ℕ)} {m : ℕ}
    (gs : Fin m → ℕ × L_TAC0.Term ℕ × L_TAC0.Formula ℕ) (inner : L_TAC0.Formula ℕ)
    (ws : Fin m → L_TAC0.Term ℕ)
    (hdist : Function.Injective (fun j => (gs j).1))
    (hb_fresh : ∀ j₁ j₂ : Fin m, (gs j₁).1 ∉ (gs j₂).2.1.varFinset)
    (hg_fresh : ∀ j₁ j₂ : Fin m, j₁ ≠ j₂ → (gs j₁).1 ∉ (gs j₂).2.2.freeVarFinset)
    (hw_fresh : ∀ j₁ j₂ : Fin m, (gs j₁).1 ∉ (ws j₂).varFinset)
    (hle : ∀ j, Derives tac0Spec Γ [leF (ws j) (gs j).2.1])
    (hgr : ∀ j, Derives tac0Spec Γ [subst1 (gs j).1 (ws j) (gs j).2.2])
    (hin : Derives tac0Spec Γ [inner.subst (finSubst (fun j => (gs j).1) ws)]) :
    Derives tac0Spec Γ [foldBdEx m gs inner] := by
  induction m generalizing inner with
  | zero =>
    have hfn : finSubst (L := L_TAC0) (fun j : Fin 0 => (gs j).1) ws = Term.var := by
      funext v; exact finSubst_apply_ne (fun j => Fin.elim0 j)
    exact cast_head_cg (by rw [hfn, formula_subst_var]; rfl) hin
  | succ m ih =>
    set w := (gs (Fin.last m)).1
    set b := (gs (Fin.last m)).2.1
    set g := (gs (Fin.last m)).2.2
    have hfold : subst1 w (ws (Fin.last m)) (foldBdEx m (fun j => gs j.castSucc) inner) =
        foldBdEx m (fun j => gs j.castSucc) (subst1 w (ws (Fin.last m)) inner) :=
      foldBdEx_subst1 (fun j => gs j.castSucc) inner w (ws (Fin.last m))
        (fun j heq => Fin.castSucc_ne_last j (hdist heq))
        (fun j => hw_fresh j.castSucc (Fin.last m))
        (fun j => hb_fresh (Fin.last m) j.castSucc)
        (fun j => hg_fresh (Fin.last m) j.castSucc (Fin.castSucc_ne_last j).symm)
    have hbody_eq : subst1 w (ws (Fin.last m))
        (leF (varT w) b ⊓ (g ⊓ foldBdEx m (fun j => gs j.castSucc) inner)) =
        leF (ws (Fin.last m)) b ⊓ (subst1 w (ws (Fin.last m)) g ⊓
          foldBdEx m (fun j => gs j.castSucc) (subst1 w (ws (Fin.last m)) inner)) := by
      change (leF (varT w) b).subst _ ⊓ (g.subst _ ⊓ (foldBdEx m _ inner).subst _) = _
      rw [subst_leF, subst_notMem_cg (hb_fresh (Fin.last m) (Fin.last m))]
      simp only [Term.subst, ↓reduceIte]; exact congrArg _ (congrArg _ hfold)
    refine Derives.exR (T := tac0Spec) w (ws (Fin.last m)) _ (cast_head_cg hbody_eq.symm ?_)
    refine Derives.andR (hle (Fin.last m)) (Derives.andR (hgr (Fin.last m)) ?_)
    refine ih (fun j => gs j.castSucc) (subst1 w (ws (Fin.last m)) inner)
      (fun j => ws j.castSucc)
      (fun j₁ j₂ h => Fin.castSucc_injective m (hdist h))
      (fun j₁ j₂ => hb_fresh j₁.castSucc j₂.castSucc)
      (fun j₁ j₂ h =>
        hg_fresh j₁.castSucc j₂.castSucc (fun heq => h (Fin.castSucc_injective m heq)))
      (fun j₁ j₂ => hw_fresh j₁.castSucc j₂.castSucc)
      (fun j => hle j.castSucc) (fun j => hgr j.castSucc) ?_
    have hcomp : (subst1 w (ws (Fin.last m)) inner).subst
        (finSubst (fun j : Fin m => (gs j.castSucc).1) (fun j => ws j.castSucc)) =
        inner.subst (finSubst (fun j => (gs j).1) ws) := by
      rw [subst1, formula_subst_subst]
      refine formula_subst_congr fun v _ => ?_
      by_cases hvw : v = w
      · subst hvw
        simp only [↓reduceIte]
        rw [show finSubst (fun j => (gs j).1) ws w = ws (Fin.last m) from
          finSubst_apply_eq hdist (Fin.last m)]
        rw [term_subst_congr (σ₂ := Term.var) fun u hu => by
          refine finSubst_apply_ne fun j heq => hw_fresh j.castSucc (Fin.last m) (heq ▸ hu),
          term_subst_var]
      · simp only [hvw, ↓reduceIte, Term.subst]
        by_cases hex : ∃ j : Fin m, v = (gs j.castSucc).1
        · obtain ⟨j, rfl⟩ := hex
          rw [finSubst_apply_eq (fun j₁ j₂ h => Fin.castSucc_injective m (hdist h)) j,
            finSubst_apply_eq hdist j.castSucc]
        · rw [finSubst_apply_ne (fun j hj => hex ⟨j, hj⟩),
            finSubst_apply_ne (fun j => Fin.lastCases hvw (fun j' hj' => hex ⟨j', hj'⟩) j)]
    exact cast_head_cg hcomp.symm hin

theorem derives_foldBdEx_elim {Γ Δ : List (L_TAC0.Formula ℕ)} {m : ℕ}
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
    (hbody : Derives tac0Spec
      ((List.ofFn fun j => leF (varT (us j)) (gs j).2.1) ++
        (List.ofFn fun j => subst1 (gs j).1 (varT (us j)) (gs j).2.2) ++
        inner.subst (finSubst (fun j => (gs j).1) (fun j => varT (us j))) :: Γ) Δ) :
    Derives tac0Spec (foldBdEx m gs inner :: Γ) Δ := by
  induction m generalizing Γ inner with
  | zero =>
    have hfn : finSubst (L := L_TAC0) (fun j : Fin 0 => (gs j).1) (fun j => varT (us j)) =
        Term.var := by funext v; exact finSubst_apply_ne (fun j => Fin.elim0 j)
    exact cast_Γ_cg (by simp only [foldBdEx, List.ofFn_zero, List.nil_append, hfn,
      formula_subst_var]; rfl) hbody
  | succ m ih =>
    set w := (gs (Fin.last m)).1
    set b := (gs (Fin.last m)).2.1
    set g := (gs (Fin.last m)).2.2
    set u := us (Fin.last m)
    refine exL_cg w u _ (hu_Γ (Fin.last m)) (hu_Δ (Fin.last m)) (fun hm => by
      have hsub := Finset.mem_erase.mp (freeVarFinset_exVar_subset w _ hm)
      rw [fv_inf_cg, fv_inf_cg, Finset.mem_union, Finset.mem_union] at hsub
      rcases hsub.2 with hle | (hg | hrest)
      · rcases fv_leF_cg hle with h1 | h2
        · simp only [Term.varFinset, Finset.mem_singleton] at h1
          exact hu_ne_g (Fin.last m) (Fin.last m) h1
        · exact hu_b (Fin.last m) (Fin.last m) h2
      · exact hu_g (Fin.last m) (Fin.last m) hg
      · rcases foldBdEx_freeVarFinset _ _ hrest with ⟨hin, _⟩ | ⟨j, _, hb | hg'⟩
        · exact hu_in (Fin.last m) hin
        · exact hu_b (Fin.last m) j.castSucc hb
        · exact hu_g (Fin.last m) j.castSucc hg') ?_
    have hfold : subst1 w (varT u) (foldBdEx m (fun j => gs j.castSucc) inner) =
        foldBdEx m (fun j => gs j.castSucc) (subst1 w (varT u) inner) :=
      foldBdEx_subst1 (fun j => gs j.castSucc) inner w (varT u)
        (fun j heq => Fin.castSucc_ne_last j (hdist_g heq))
        (fun j hm => by
          simp only [Term.varFinset, Finset.mem_singleton] at hm
          exact hu_ne_g (Fin.last m) j.castSucc hm.symm)
        (fun j => hb_fresh (Fin.last m) j.castSucc)
        (fun j => hg_fresh (Fin.last m) j.castSucc (Fin.castSucc_ne_last j).symm)
    have hbody_eq : subst1 w (varT u)
        (leF (varT w) b ⊓ (g ⊓ foldBdEx m (fun j => gs j.castSucc) inner)) =
        leF (varT u) b ⊓ (subst1 w (varT u) g ⊓
          foldBdEx m (fun j => gs j.castSucc) (subst1 w (varT u) inner)) := by
      change (leF (varT w) b).subst _ ⊓ (g.subst _ ⊓ (foldBdEx m _ inner).subst _) = _
      rw [subst_leF, subst_notMem_cg (hb_fresh (Fin.last m) (Fin.last m))]
      simp only [Term.subst, ↓reduceIte]; exact congrArg _ (congrArg _ hfold)
    refine cast_l0_cg hbody_eq.symm
      (Derives.andL (.permL (List.Perm.swap _ _ _) (Derives.andL ?_)))
    have hstep := ih (Γ := leF (varT u) b :: subst1 w (varT u) g :: Γ)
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
        · rcases fv_leF_cg hm with h1 | h2
          · simp only [Term.varFinset, Finset.mem_singleton] at h1
            exact Fin.castSucc_ne_last j (hdist_u h1)
          · exact hu_b j.castSucc (Fin.last m) h2
        · rcases List.mem_cons.mp hφ' with rfl | hφ''
          · obtain ⟨v, hv, hvu⟩ := Finset.mem_biUnion.mp (freeVarFinset_subst_subset _ _ hm)
            by_cases hvw : v = w
            · subst hvw; simp only [↓reduceIte, Term.varFinset, Finset.mem_singleton] at hvu
              exact Fin.castSucc_ne_last j (hdist_u hvu)
            · simp only [hvw, ↓reduceIte, Term.varFinset, Finset.mem_singleton] at hvu
              exact hu_g j.castSucc (Fin.last m) (hvu ▸ hv)
          · exact hu_Γ j.castSucc φ hφ'' hm)
      (fun j => hu_Δ j.castSucc) ?_
    · refine weakL_sub_cg ?_ hstep
      intro φ hφ
      rcases List.mem_cons.mp hφ with rfl | hφ
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · rcases List.mem_cons.mp hφ with rfl | hφ
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
        · rcases List.mem_cons.mp hφ with rfl | hφ
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hφ))
    · have hcomp : (subst1 w (varT u) inner).subst
          (finSubst (fun j : Fin m => (gs j.castSucc).1) (fun j => varT (us j.castSucc))) =
          inner.subst (finSubst (fun j => (gs j).1) (fun j => varT (us j))) := by
        rw [subst1, formula_subst_subst]
        refine formula_subst_congr fun v _ => ?_
        by_cases hvw : v = w
        · subst hvw
          simp only [↓reduceIte, Term.subst]
          rw [show finSubst (fun j => (gs j).1) (fun j => varT (us j)) w = varT u from
            finSubst_apply_eq hdist_g (Fin.last m)]
          exact finSubst_apply_ne fun j heq => hu_ne_g (Fin.last m) j.castSucc heq
        · simp only [hvw, ↓reduceIte, Term.subst]
          by_cases hex : ∃ j : Fin m, v = (gs j.castSucc).1
          · obtain ⟨j, rfl⟩ := hex
            rw [finSubst_apply_eq (fun j₁ j₂ h => Fin.castSucc_injective m (hdist_g h)) j,
              finSubst_apply_eq hdist_g j.castSucc]
          · rw [finSubst_apply_ne (fun j hj => hex ⟨j, hj⟩),
              finSubst_apply_ne (fun j => Fin.lastCases hvw (fun j' hj' => hex ⟨j', hj'⟩) j)]
      refine cast_Γ_cg (by rw [hcomp]) (weakL_sub_cg ?_ hbody)
      intro φ hφ
      simp only [List.mem_append, List.mem_cons, List.mem_ofFn] at hφ ⊢
      rcases hφ with (⟨j, rfl⟩ | ⟨j, rfl⟩) | rfl | hΓ
      · refine Fin.lastCases (Or.inr (Or.inr (Or.inl rfl))) (fun j' => Or.inl (Or.inl ⟨j', rfl⟩)) j
      · refine Fin.lastCases (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
          (fun j' => Or.inl (Or.inr ⟨j', rfl⟩)) j
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr hΓ)))

theorem derives_foldBdEx_witness {Γ Δ : List (L_TAC0.Formula ℕ)} {m : ℕ}
    (gs : Fin m → ℕ × L_TAC0.Term ℕ × L_TAC0.Formula ℕ) (us : Fin m → ℕ)
    (hdist_u : Function.Injective us)
    (hb_fresh : ∀ j : Fin m, (gs j).1 ∉ (gs j).2.1.varFinset)
    (hu_b : ∀ j₁ j₂ : Fin m, us j₁ ∉ (gs j₂).2.1.varFinset)
    (hu_g : ∀ j₁ j₂ : Fin m, us j₁ ∉ (gs j₂).2.2.freeVarFinset)
    (hu_Γ : ∀ j : Fin m, FreshForList (us j) Γ)
    (hu_Δ : ∀ j : Fin m, FreshForList (us j) Δ)
    (hex : ∀ j : Fin m, Derives tac0Spec Γ [bdEx (gs j).1 (gs j).2.1 (gs j).2.2])
    (hbody : Derives tac0Spec
      ((List.ofFn fun j => leF (varT (us j)) (gs j).2.1) ++
        (List.ofFn fun j => subst1 (gs j).1 (varT (us j)) (gs j).2.2) ++ Γ) Δ) :
    Derives tac0Spec Γ Δ := by
  induction m generalizing Γ with
  | zero => exact cast_Γ_cg (by simp) hbody
  | succ m ih =>
    set w := (gs (Fin.last m)).1
    set b := (gs (Fin.last m)).2.1
    set g := (gs (Fin.last m)).2.2
    set u := us (Fin.last m)
    refine cut1_cg (bdEx w b g) (hex (Fin.last m)) ?_
    refine exL_cg w u _ (hu_Γ (Fin.last m)) (hu_Δ (Fin.last m)) (fun hm => by
      have hsub := Finset.mem_erase.mp (freeVarFinset_exVar_subset w _ hm)
      rw [fv_inf_cg, Finset.mem_union] at hsub
      rcases hsub.2 with hle | hg
      · rcases fv_leF_cg hle with h1 | h2
        · simp only [Term.varFinset, Finset.mem_singleton] at h1; exact absurd h1 hsub.1
        · exact hu_b (Fin.last m) (Fin.last m) h2
      · exact hu_g (Fin.last m) (Fin.last m) hg) ?_
    have hbody_eq : subst1 w (varT u) (leF (varT w) b ⊓ g) =
        leF (varT u) b ⊓ subst1 w (varT u) g := by
      change (leF (varT w) b).subst _ ⊓ g.subst _ = _
      rw [subst_leF, subst_notMem_cg (hb_fresh (Fin.last m))]
      simp only [Term.subst, ↓reduceIte]; rfl
    refine cast_l0_cg hbody_eq.symm (Derives.andL ?_)
    refine ih (Γ := leF (varT u) b :: subst1 w (varT u) g :: Γ)
      (fun j => gs j.castSucc) (fun j => us j.castSucc)
      (fun j₁ j₂ h => Fin.castSucc_injective m (hdist_u h))
      (fun j => hb_fresh j.castSucc)
      (fun j₁ j₂ => hu_b j₁.castSucc j₂.castSucc)
      (fun j₁ j₂ => hu_g j₁.castSucc j₂.castSucc)
      (fun j φ hφ hm => by
        rcases List.mem_cons.mp hφ with rfl | hφ'
        · rcases fv_leF_cg hm with h1 | h2
          · simp only [Term.varFinset, Finset.mem_singleton] at h1
            exact Fin.castSucc_ne_last j (hdist_u h1)
          · exact hu_b j.castSucc (Fin.last m) h2
        · rcases List.mem_cons.mp hφ' with rfl | hφ''
          · obtain ⟨v, hv, hvu⟩ := Finset.mem_biUnion.mp (freeVarFinset_subst_subset _ _ hm)
            by_cases hvw : v = w
            · subst hvw; simp only [↓reduceIte, Term.varFinset, Finset.mem_singleton] at hvu
              exact Fin.castSucc_ne_last j (hdist_u hvu)
            · simp only [hvw, ↓reduceIte, Term.varFinset, Finset.mem_singleton] at hvu
              exact hu_g j.castSucc (Fin.last m) (hvu ▸ hv)
          · exact hu_Γ j.castSucc φ hφ'' hm)
      (fun j => hu_Δ j.castSucc)
      (fun j => weakL_sub_cg (fun _ hφ => by simp [hφ]) (hex j.castSucc)) ?_
    refine weakL_sub_cg ?_ hbody
    intro φ hφ
    simp only [List.mem_append, List.mem_cons, List.mem_ofFn] at hφ ⊢
    rcases hφ with (⟨j, rfl⟩ | ⟨j, rfl⟩) | hΓ
    · refine Fin.lastCases (Or.inr (Or.inl rfl)) (fun j' => Or.inl (Or.inl ⟨j', rfl⟩)) j
    · refine Fin.lastCases (Or.inr (Or.inr (Or.inl rfl))) (fun j' => Or.inl (Or.inr ⟨j', rfl⟩)) j
    · exact Or.inr (Or.inr (Or.inr hΓ))

/-- Helper: congruence of `TacFunc false` application in `tac0Spec` over a `Fin m` vector. -/
theorem derives_tacFunc_congr {Γ : List (L_TAC0.Formula ℕ)} {m : ℕ} (f : TacFunc false m)
    (ts₁ ts₂ : Fin m → L_TAC0.Term ℕ) (heq : ∀ j, Derives tac0Spec Γ [eqF (ts₁ j) (ts₂ j)]) :
    Derives tac0Spec Γ [eqF (Term.func f ts₁) (Term.func f ts₂)] := by
  cases f with
  | zero =>
    have h : ts₁ = ts₂ := funext fun j => Fin.elim0 j
    exact cast_head_cg (by rw [h]; rfl)
      (weakL0_cg (.eqRefl (T := tac0Spec) (Term.func TacFunc.zero ts₂)))
  | one =>
    have h : ts₁ = ts₂ := funext fun j => Fin.elim0 j
    exact cast_head_cg (by rw [h]; rfl)
      (weakL0_cg (.eqRefl (T := tac0Spec) (Term.func TacFunc.one ts₂)))
  | add =>
    have h1 : Term.func TacFunc.add ts₁ = addT (ts₁ 0) (ts₁ 1) := by
      congr 1; funext i; fin_cases i <;> rfl
    have h2 : Term.func TacFunc.add ts₂ = addT (ts₂ 0) (ts₂ 1) := by
      congr 1; funext i; fin_cases i <;> rfl
    exact cast_head_cg (congrArg₂ eqF h1.symm h2.symm) (derives_add_congr _ _ _ _ (heq 0) (heq 1))
  | sub =>
    have h1 : Term.func TacFunc.sub ts₁ = subT (ts₁ 0) (ts₁ 1) := by
      congr 1; funext i; fin_cases i <;> rfl
    have h2 : Term.func TacFunc.sub ts₂ = subT (ts₂ 0) (ts₂ 1) := by
      congr 1; funext i; fin_cases i <;> rfl
    exact cast_head_cg (congrArg₂ eqF h1.symm h2.symm)
      (derives_bin_congr .sub _ _ _ _ (heq 0) (heq 1))
  | div2 =>
    have h1 : Term.func TacFunc.div2 ts₁ = div2T (ts₁ 0) := by congr 1; funext i; fin_cases i; rfl
    have h2 : Term.func TacFunc.div2 ts₂ = div2T (ts₂ 0) := by congr 1; funext i; fin_cases i; rfl
    exact cast_head_cg (congrArg₂ eqF h1.symm h2.symm) (derives_unary_congr .div2 _ _ (heq 0))
  | len =>
    have h1 : Term.func TacFunc.len ts₁ = lenT (ts₁ 0) := by congr 1; funext i; fin_cases i; rfl
    have h2 : Term.func TacFunc.len ts₂ = lenT (ts₂ 0) := by congr 1; funext i; fin_cases i; rfl
    exact cast_head_cg (congrArg₂ eqF h1.symm h2.symm) (derives_unary_congr .len _ _ (heq 0))
  | msp =>
    have h1 : Term.func TacFunc.msp ts₁ = mspT (ts₁ 0) (ts₁ 1) := by
      congr 1; funext i; fin_cases i <;> rfl
    have h2 : Term.func TacFunc.msp ts₂ = mspT (ts₂ 0) (ts₂ 1) := by
      congr 1; funext i; fin_cases i <;> rfl
    exact cast_head_cg (congrArg₂ eqF h1.symm h2.symm)
      (derives_bin_congr .msp _ _ _ _ (heq 0) (heq 1))
  | pad =>
    have h1 : Term.func TacFunc.pad ts₁ = padT (ts₁ 0) (ts₁ 1) := by
      congr 1; funext i; fin_cases i <;> rfl
    have h2 : Term.func TacFunc.pad ts₂ = padT (ts₂ 0) (ts₂ 1) := by
      congr 1; funext i; fin_cases i <;> rfl
    exact cast_head_cg (congrArg₂ eqF h1.symm h2.symm)
      (derives_bin_congr .pad _ _ _ _ (heq 0) (heq 1))
  | smash =>
    have h1 : Term.func TacFunc.smash ts₁ = smashT (ts₁ 0) (ts₁ 1) := by
      congr 1; funext i; fin_cases i <;> rfl
    have h2 : Term.func TacFunc.smash ts₂ = smashT (ts₂ 0) (ts₂ 1) := by
      congr 1; funext i; fin_cases i <;> rfl
    exact cast_head_cg (congrArg₂ eqF h1.symm h2.symm)
      (derives_bin_congr .smash _ _ _ _ (heq 0) (heq 1))
  | cmod h => nomatch h

/-- Simultaneous equality rewriting for a `Fin m` vector of term equalities inside a formula. -/
theorem derives_subst_congr_fin {T : TheorySpec} {Γ : List ((tacLang T.hasCmod).Formula ℕ)}
    {m : ℕ} (φ : (tacLang T.hasCmod).Formula ℕ) (σ₁ σ₂ : ℕ → (tacLang T.hasCmod).Term ℕ)
    (hagree : ∀ v ∈ φ.freeVarFinset, v < m ∨ σ₁ v = σ₂ v)
    (heq : ∀ j : Fin m, Derives T Γ [eqF (σ₁ j.val) (σ₂ j.val)])
    (hφ : Derives T Γ [φ.subst σ₁]) : Derives T Γ [φ.subst σ₂] := by
  induction m generalizing σ₁ with
  | zero =>
    rw [formula_subst_congr (σ₁ := σ₁) (σ₂ := σ₂) fun v hv => by
      rcases hagree v hv with hlt | heq'
      · omega
      · exact heq'] at hφ
    exact hφ
  | succ m ih =>
    let σ' : ℕ → (tacLang T.hasCmod).Term ℕ := fun v => if v = m then σ₂ m else σ₁ v
    have hstep : Derives T Γ [φ.subst σ'] := by
      let w := max (φ.freeVarFinset.sup id)
        (max (φ.freeVarFinset.biUnion (fun v => (σ₁ v).varFinset) |>.sup id)
          (φ.freeVarFinset.biUnion (fun v => (σ₂ v).varFinset) |>.sup id)) + 1
      let ψ := φ.subst (fun v => if v = m then varT w else σ₁ v)
      have hsub1 : subst1 w (σ₁ m) ψ = φ.subst σ₁ := by
        simp only [ψ, subst1, formula_subst_subst]
        refine formula_subst_congr fun v hv => ?_
        by_cases hvm : v = m
        · subst hvm; simp [Term.subst]
        · simp only [hvm, ↓reduceIte]
          refine subst_notMem_cg fun hw => ?_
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
          refine subst_notMem_cg fun hw => ?_
          have hm : w ∈ φ.freeVarFinset.biUnion (fun u => (σ₁ u).varFinset) :=
            Finset.mem_biUnion.mpr ⟨v, hv, hw⟩
          have hle : w ≤ (φ.freeVarFinset.biUnion (fun u => (σ₁ u).varFinset)).sup id :=
            Finset.le_sup (f := id) hm
          omega
      have hr := Derives.eqRewriteR w (σ₁ m) (σ₂ m) ψ (heq (Fin.last m)) (by rwa [hsub1])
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

/-! ### Core `termGraph` Theorems: `IsEsb`, `bdExUnique`, Unbounded Uniqueness -/

/-- Helper: build `bdExUnique` from `bdEx` and unbounded uniqueness. -/
theorem derives_bdExUnique_of_uniq {out : ℕ} {b : L_TAC0.Term ℕ} {g : L_TAC0.Formula ℕ}
    (hex : Derives tac0Spec [] [bdEx out b g])
    (huniq : ∀ z : ℕ, z ≠ out → z ∉ b.varFinset → z ∉ g.freeVarFinset →
      Derives tac0Spec [g, subst1 out (varT z) g] [eqF (varT out) (varT z)]) :
    Derives tac0Spec [] [bdExUnique out b g] := by
  refine Derives.andR hex ?_
  set z := freshVar out b g
  have hzo : z ≠ out := (freshVar_gt_var out b g).ne'
  have hzb : z ∉ b.varFinset := freshVar_not_mem_term out b g
  have hzg : z ∉ g.freeVarFinset := freshVar_not_mem_formula out b g
  refine .allR out out _ (fun _ h => nomatch h) (fun _ h => nomatch h)
    (not_mem_freeVarFinset_allVar _ _) ?_
  have hsf1 : subst1 out (varT out)
      (allVar z (((leF (varT out) b ⊓ g) ⊓ (leF (varT z) b ⊓ subst1 out (varT z) g)).imp
        (eqF (varT out) (varT z)))) =
      allVar z (((leF (varT out) b ⊓ g) ⊓ (leF (varT z) b ⊓ subst1 out (varT z) g)).imp
        (eqF (varT out) (varT z))) := by
    have hfn : (fun y => if y = out then (varT out : L_TAC0.Term ℕ) else varT y) = Term.var := by
      funext y; by_cases hy : y = out <;> simp [hy]
    change BoundedFormula.subst _ _ = _; rw [hfn, formula_subst_var]
  refine cast_head_cg hsf1.symm ?_
  refine .allR z z _ (fun _ h => nomatch h) (fun _ h => nomatch h)
    (not_mem_freeVarFinset_allVar _ _) ?_
  have hsf2 : subst1 z (varT z)
      (((leF (varT out) b ⊓ g) ⊓ (leF (varT z) b ⊓ subst1 out (varT z) g)).imp
        (eqF (varT out) (varT z))) =
      ((leF (varT out) b ⊓ g) ⊓ (leF (varT z) b ⊓ subst1 out (varT z) g)).imp
        (eqF (varT out) (varT z)) := by
    have hfn : (fun y => if y = z then (varT z : L_TAC0.Term ℕ) else varT y) = Term.var := by
      funext y; by_cases hy : y = z <;> simp [hy]
    change BoundedFormula.subst _ _ = _; rw [hfn, formula_subst_var]
  refine cast_head_cg hsf2.symm (.impR _ _ (Derives.andL (Derives.andL
    (.permL (List.Perm.swap _ _ _ |>.trans (List.Perm.cons _ (List.Perm.swap _ _ _)))
      (Derives.andL ?_)))))
  change Derives tac0Spec [leF (varT z) b, subst1 out (varT z) g, leF (varT out) b, g]
    [eqF (varT out) (varT z)]
  exact weakL_sub_cg (fun _ hψ => by
    rcases List.mem_cons.mp hψ with rfl | hψ
    · exact List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    · rcases List.mem_singleton.mp hψ with rfl
      exact List.mem_cons_of_mem _ List.mem_cons_self) (huniq z hzo hzb hzg)

/-- Substitute `out0 ↦ s` into `termGraphCore E (func f ts)` to pass straight into `inner`. -/
theorem termGraph_func_eq {pm : Option ℕ} {k : ℕ} (E : ExtDefSpec pm k)
    {m : ℕ} (f : ExtTacFunc k E.ar m) (ts : Fin m → (extTacLang k E.ar).Term ℕ)
    (s : L_TAC0.Term ℕ)
    (hs_fresh : ∀ j : Fin m, (Term.func f ts).varFinset.sup id + 2 + j.val ∉ s.varFinset) :
    let out0 := (Term.func f ts).varFinset.sup id + 1
    let baseIdx := out0 + 1
    let gs : Fin m → ℕ × L_TAC0.Term ℕ × L_TAC0.Formula ℕ := fun j =>
      (baseIdx + j.val, boundTerm E (ts j), termGraph E (ts j) (varT (baseIdx + j.val)))
    let inner : L_TAC0.Formula ℕ := match f with
      | .base fb => eqF s (Term.func fb (fun j => varT (baseIdx + j.val)))
      | .ext i => (E.defF i).subst (fun v =>
          if _ : v < E.ar i then varT (baseIdx + v)
          else if v = E.ar i then s else varT v)
    termGraph E (Term.func f ts) s = foldBdEx m gs inner := by
  intro out0 baseIdx gs inner
  have hts_lt : ∀ j : Fin m, ∀ v ∈ (ts j).varFinset, v < out0 := fun j v hv => by
    have hm : v ∈ (Term.func f ts).varFinset := by
      simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]; exact ⟨j, hv⟩
    have hle : v ≤ (Term.func f ts).varFinset.sup id := Finset.le_sup (f := id) hm; omega
  change subst1 out0 s (foldBdEx m gs _) = foldBdEx m gs inner
  rw [foldBdEx_subst1 gs _ out0 s
    (fun j => by simp [gs, baseIdx]; omega)
    (fun j => by simpa [gs, baseIdx, out0] using hs_fresh j)
    (fun j hm => by have := hts_lt j out0 (boundTerm_varFinset E (ts j) hm); omega)
    (fun j hm => by
      have hsub := termGraph_freeVarFinset E (ts j) (varT (baseIdx + j.val)) hm
      rcases Finset.mem_union.mp hsub with hv | ht
      · simp [Term.varFinset, baseIdx] at hv; omega
      · have := hts_lt j out0 ht; omega)]
  congr 1
  cases f with
  | base fb =>
    change (eqF (varT out0) (Term.func fb fun j => varT (baseIdx + j.val))).subst _ = _
    rw [subst_eqF]
    have hrhs : (Term.func fb fun j => varT (baseIdx + j.val)).subst
        (fun v => if v = out0 then s else varT v) =
        Term.func fb fun j => varT (baseIdx + j.val) := by
      simp only [Term.subst]; congr 1; funext j
      have hne : baseIdx + j.val ≠ out0 := by simp [baseIdx]; omega
      simp [hne]
    rw [hrhs]; simp [inner, Term.subst]
  | ext i =>
    simp only [subst1, formula_subst_subst, inner]
    refine formula_subst_congr fun v hv => ?_
    have hui := E.fvF i v hv
    by_cases hlt : v < E.ar i
    · have hne : baseIdx + v ≠ out0 := by simp [baseIdx]; omega
      simp only [hlt, ↓reduceDIte]
      change (if baseIdx + v = out0 then s else varT (baseIdx + v)) = varT (baseIdx + v)
      simp [hne]
    · have heq : v = E.ar i := by omega
      subst heq; simp only [lt_irrefl, ↓reduceDIte, ↓reduceIte]
      change (if out0 = out0 then s else varT out0) = s
      simp

/-- Substitute `x ↦ s` into every bound, graph, and inner formula of `foldBdEx` when `x` and `s`
avoid all bound variables `(gs j).1`. -/
theorem foldBdEx_subst1_all {m : ℕ} (gs : Fin m → ℕ × L_TAC0.Term ℕ × L_TAC0.Formula ℕ)
    (inner : L_TAC0.Formula ℕ) (x : ℕ) (s : L_TAC0.Term ℕ)
    (hx_ne : ∀ j, (gs j).1 ≠ x) (hx_s : ∀ j, (gs j).1 ∉ s.varFinset) :
    subst1 x s (foldBdEx m gs inner) =
      foldBdEx m (fun j => ((gs j).1, substTerm1 x s (gs j).2.1, subst1 x s (gs j).2.2))
        (subst1 x s inner) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [foldBdEx_succ, bdEx_eq_exVar, subst1_eq_subst]
    set w := (gs (Fin.last m)).1
    set b := (gs (Fin.last m)).2.1
    set g := (gs (Fin.last m)).2.2
    have hwx : w ≠ x := hx_ne (Fin.last m)
    have hws : w ∉ s.varFinset := hx_s (Fin.last m)
    rw [exVar_subst w w _ (fun v => if v = x then s else varT v) (fun y hy => by
      have hyw : y ≠ w := (Finset.mem_erase.mp hy).1
      by_cases hyx : y = x
      · subst hyx; simp only [↓reduceIte]; exact hws
      · simp only [hyx, ↓reduceIte, Term.varFinset, Finset.mem_singleton]; exact hyw.symm)]
    congr 1
    have hupd : Function.update (fun v => if v = x then s else varT v) w (varT w) =
        fun v => if v = x then s else varT v := by
      funext v; by_cases hv : v = w
      · subst hv; simp [Function.update, hwx]
      · simp [Function.update, hv]
    rw [hupd]
    change (leF (varT w) b).subst _ ⊓ (g.subst _ ⊓ (foldBdEx m _ inner).subst _) = _
    rw [subst_leF]
    simp only [hwx, ↓reduceIte, Term.subst]
    congr 2
    exact ih (fun j => gs j.castSucc) (fun j => hx_ne j.castSucc) (fun j => hx_s j.castSucc)

/-- Instantiate `E.uniq i` with `ts : Fin (E.ar i) → Term ℕ` and outputs `s₁, s₂`. -/
theorem derives_ext_uniq {pm : Option ℕ} {k : ℕ} (E : ExtDefSpec pm k) (i : Fin k)
    (ts : Fin (E.ar i) → L_TAC0.Term ℕ) (s₁ s₂ : L_TAC0.Term ℕ) :
    let σ₁ : ℕ → L_TAC0.Term ℕ :=
      fun v => if h : v < E.ar i then ts ⟨v, h⟩ else if v = E.ar i then s₁ else varT v
    let σ₂ : ℕ → L_TAC0.Term ℕ :=
      fun v => if h : v < E.ar i then ts ⟨v, h⟩ else if v = E.ar i then s₂ else varT v
    Derives tac0Spec [(E.defF i).subst σ₁, (E.defF i).subst σ₂] [eqF s₁ s₂] := by
  intro σ₁ σ₂
  let m := E.ar i
  let A := E.defF i
  have h0 : Derives tac0Spec [] [allVar m (allVar (m + 1)
      ((A ⊓ subst1 m (varT (m + 1)) A).imp (eqF (varT m) (varT (m + 1)))))] :=
    (tac0Family_derives_iff pm).mp (E.uniq i)
  have h1 : Derives tac0Spec [] [allVar (m + 1)
      ((A ⊓ subst1 m (varT (m + 1)) A).imp (eqF (varT m) (varT (m + 1))))] := by
    refine cut1_cg _ h0 (.allL m (varT m) _ ?_)
    have hsf : subst1 m (varT m) (allVar (m + 1)
        ((A ⊓ subst1 m (varT (m + 1)) A).imp (eqF (varT m) (varT (m + 1))))) =
        allVar (m + 1) ((A ⊓ subst1 m (varT (m + 1)) A).imp (eqF (varT m) (varT (m + 1)))) := by
      have hfn : (fun y => if y = m then (varT m : L_TAC0.Term ℕ) else varT y) = Term.var := by
        funext y; by_cases hy : y = m <;> simp [hy]
      change BoundedFormula.subst _ _ = _; rw [hfn, formula_subst_var]
    exact cast_l0_cg hsf.symm (.id _)
  have h2 : Derives tac0Spec []
      [(A ⊓ subst1 m (varT (m + 1)) A).imp (eqF (varT m) (varT (m + 1)))] := by
    refine cut1_cg _ h1 (.allL (m + 1) (varT (m + 1)) _ ?_)
    have hsf : subst1 (m + 1) (varT (m + 1))
        ((A ⊓ subst1 m (varT (m + 1)) A).imp (eqF (varT m) (varT (m + 1)))) =
        (A ⊓ subst1 m (varT (m + 1)) A).imp (eqF (varT m) (varT (m + 1))) := by
      have hfn : (fun y => if y = m + 1 then (varT (m + 1) : L_TAC0.Term ℕ) else varT y) =
          Term.var := by funext y; by_cases hy : y = m + 1 <;> simp [hy]
      change BoundedFormula.subst _ _ = _; rw [hfn, formula_subst_var]
    exact cast_l0_cg hsf.symm (.id _)
  let τ : ℕ → L_TAC0.Term ℕ := fun v =>
    if h : v < m then ts ⟨v, h⟩
    else if v = m then s₁
    else if v = m + 1 then s₂
    else varT v
  have h3 : Derives tac0Spec []
      [((A ⊓ subst1 m (varT (m + 1)) A).imp (eqF (varT m) (varT (m + 1)))).subst τ] :=
    subst_d_cg τ h2
  have hsimp : ((A ⊓ subst1 m (varT (m + 1)) A).imp (eqF (varT m) (varT (m + 1)))).subst τ =
      (A.subst σ₁ ⊓ A.subst σ₂).imp (eqF s₁ s₂) := by
    change ((A.subst τ ⊓ (subst1 m (varT (m + 1)) A).subst τ).imp
      ((eqF (varT m) (varT (m + 1))).subst τ)) = _
    have hA1 : A.subst τ = A.subst σ₁ := by
      refine formula_subst_congr fun v hv => ?_
      have hle := E.fvF i v hv
      by_cases hlt : v < m
      · simp [τ, σ₁, m, hlt]
      · have heq : v = m := by omega
        subst heq; simp [τ, σ₁, m]
    have hA2 : (subst1 m (varT (m + 1)) A).subst τ = A.subst σ₂ := by
      rw [subst1, formula_subst_subst]
      refine formula_subst_congr fun v hv => ?_
      have hle := E.fvF i v hv
      by_cases hlt : v < m
      · simp [hlt.ne, hlt, Term.subst, τ, σ₂, m]
      · have heq : v = m := by omega
        subst heq
        have hnot1 : ¬ m + 1 < m := by omega
        simp [Term.subst, τ, hnot1, σ₂, m]
    have heqF : (eqF (varT m) (varT (m + 1))).subst τ = eqF s₁ s₂ := by
      rw [subst_eqF]
      have hnot1 : ¬ m + 1 < m := by omega
      simp [Term.subst, τ, hnot1]
    rw [hA1, hA2, heqF]
  exact Derives.mp (weakL0_cg (cast_head_cg hsimp h3))
    (Derives.andR (of_mem_cg List.mem_cons_self List.mem_cons_self)
      (of_mem_cg (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self))

/-- Helper: lift uniqueness of `termGraph` from two fresh variables to any two base terms. -/
theorem derives_termGraph_uniq_of_fresh {pm : Option ℕ} {k : ℕ} (E : ExtDefSpec pm k)
    (t : (extTacLang k E.ar).Term ℕ) (p₁ p₂ : ℕ) (hp : p₁ ≠ p₂)
    (hp1 : p₁ ∉ t.varFinset) (hp2 : p₂ ∉ t.varFinset)
    (h : Derives tac0Spec [termGraph E t (varT p₁), termGraph E t (varT p₂)]
      [eqF (varT p₁) (varT p₂)]) (s₁ s₂ : L_TAC0.Term ℕ) :
    Derives tac0Spec [termGraph E t s₁, termGraph E t s₂] [eqF s₁ s₂] := by
  let σ : ℕ → L_TAC0.Term ℕ := fun v => if v = p₁ then s₁ else if v = p₂ then s₂ else varT v
  have hs : Derives tac0Spec
      [(termGraph E t (varT p₁)).subst σ, (termGraph E t (varT p₂)).subst σ]
      [(eqF (varT p₁) (varT p₂)).subst σ] := subst_d_cg σ h
  have hg1 : (termGraph E t (varT p₁)).subst σ = termGraph E t s₁ := by
    simp only [termGraph_eq_core, subst1, formula_subst_subst]
    refine formula_subst_congr fun v hv => ?_
    rcases Finset.mem_insert.mp (termGraphCore_freeVarFinset E t hv) with rfl | ht
    · simp [σ, Term.subst]
    · have hle : v ≤ t.varFinset.sup id := Finset.le_sup (f := id) ht
      have h1 : v ≠ t.varFinset.sup id + 1 := by omega
      have h2 : v ≠ p₁ := fun h' => hp1 (h' ▸ ht)
      have h3 : v ≠ p₂ := fun h' => hp2 (h' ▸ ht)
      simp [σ, h1, h2, h3, Term.subst]
  have hg2 : (termGraph E t (varT p₂)).subst σ = termGraph E t s₂ := by
    simp only [termGraph_eq_core, subst1, formula_subst_subst]
    refine formula_subst_congr fun v hv => ?_
    rcases Finset.mem_insert.mp (termGraphCore_freeVarFinset E t hv) with rfl | ht
    · simp [σ, hp.symm, Term.subst]
    · have hle : v ≤ t.varFinset.sup id := Finset.le_sup (f := id) ht
      have h1 : v ≠ t.varFinset.sup id + 1 := by omega
      have h2 : v ≠ p₁ := fun h' => hp1 (h' ▸ ht)
      have h3 : v ≠ p₂ := fun h' => hp2 (h' ▸ ht)
      simp [σ, h1, h2, h3, Term.subst]
  have heq : (eqF (varT p₁) (varT p₂)).subst σ = eqF s₁ s₂ := by
    rw [subst_eqF]; simp [σ, hp.symm, Term.subst]
  exact cast_Γ_cg (by rw [hg1, hg2]) (cast_head_cg heq hs)

/-- Simultaneous structural induction proving `IsEsb`, bounded existence, and unbounded uniqueness
for `termGraphCore E t` and `termGraph E t`. -/
theorem termGraph_props {pm : Option ℕ} {k : ℕ} (E : ExtDefSpec pm k)
    (t : (extTacLang k E.ar).Term ℕ) :
    IsEsb tac0Spec (termGraphCore E t) ∧
    Derives tac0Spec [] [bdEx (t.varFinset.sup id + 1) (boundTerm E t) (termGraphCore E t)] ∧
    (∀ s₁ s₂ : L_TAC0.Term ℕ,
      Derives tac0Spec [termGraph E t s₁, termGraph E t s₂] [eqF s₁ s₂]) := by
  induction t with
  | var v =>
    refine ⟨IsEsb.equal _ _, ?_, fun s₁ s₂ => ?_⟩
    · have hsup : (eVarT v : (extTacLang k E.ar).Term ℕ).varFinset.sup id + 1 = v + 1 := by
        simp [Term.varFinset]
      have hbody : subst1 (v + 1) (varT v)
          (leF (varT (v + 1)) (boundTerm E (eVarT v)) ⊓ eqF (varT (v + 1)) (varT v)) =
          leF (varT v) (varT v) ⊓ eqF (varT v) (varT v) := by
        change (leF _ _).subst _ ⊓ (eqF _ _).subst _ = _
        rw [subst_leF, subst_eqF]
        have hne : v ≠ v + 1 := by omega
        simp only [Term.subst, ↓reduceIte, hne, boundTerm_var]
      refine cast_head_cg (by rw [termGraphCore_var, hsup]; rfl)
        (Derives.exR (T := tac0Spec) (v + 1) (varT v) _
          (cast_head_cg hbody.symm (Derives.andR (derives_leRefl (varT v))
            (.eqRefl (T := tac0Spec) (varT v)))))
    · exact cast_Γ_cg (Γ₁ := [eqF s₁ (varT v), eqF s₂ (varT v)])
        (by rw [termGraph_var, termGraph_var]; rfl)
        (Derives.eqTrans _ (varT v) _
          (of_mem_cg List.mem_cons_self List.mem_cons_self)
          (.permL (List.Perm.swap _ _ _) (Derives.eqSymm (T := tac0Spec) s₂ (varT v))))
  | @func m f ts ih =>
    let out0 := (Term.func f ts).varFinset.sup id + 1
    let baseIdx := out0 + 1
    have hts_lt : ∀ j : Fin m, ∀ v ∈ (ts j).varFinset, v < out0 := fun j v hv => by
      have hm : v ∈ (Term.func f ts).varFinset := by
        simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]; exact ⟨j, hv⟩
      have hle : v ≤ (Term.func f ts).varFinset.sup id := Finset.le_sup (f := id) hm; omega
    have hts_ex : ∀ j : Fin m, ∀ out ∉ (ts j).varFinset,
        Derives tac0Spec [] [bdEx out (boundTerm E (ts j)) (termGraph E (ts j) (varT out))] := by
      intro j out hout
      have hcore := (ih j).2.1
      set o0 := (ts j).varFinset.sup id + 1
      have hsub : subst1 o0 (varT out) (leF (varT o0) (boundTerm E (ts j)) ⊓
          termGraphCore E (ts j)) =
          leF (varT out) (boundTerm E (ts j)) ⊓ termGraph E (ts j) (varT out) := by
        change (leF _ _).subst _ ⊓ _ = _
        rw [subst_leF]; simp only [Term.subst, ↓reduceIte]
        rw [subst_notMem_cg (fun h => by
          have hle : o0 ≤ (ts j).varFinset.sup id := Finset.le_sup (f := id)
            (boundTerm_varFinset E (ts j) h); omega)]
        rfl
      have hout_not : out ∉ (leF (varT o0) (boundTerm E (ts j)) ⊓
          termGraphCore E (ts j)).freeVarFinset.erase o0 := fun hm => by
        have hs := Finset.mem_erase.mp hm
        rw [fv_inf_cg, Finset.mem_union] at hs
        rcases hs.2 with hle | hc
        · rcases fv_leF_cg hle with h1 | h2
          · simp only [Term.varFinset, Finset.mem_singleton] at h1; exact absurd h1 hs.1
          · exact hout (boundTerm_varFinset E (ts j) h2)
        · rcases Finset.mem_insert.mp (termGraphCore_freeVarFinset E (ts j) hc) with rfl | ht
          · exact absurd rfl hs.1
          · exact hout ht
      have halpha : bdEx o0 (boundTerm E (ts j)) (termGraphCore E (ts j)) =
          bdEx out (boundTerm E (ts j)) (termGraph E (ts j) (varT out)) := by
        rw [bdEx_eq_exVar, bdEx_eq_exVar, ← hsub]; exact exVar_alpha_cg o0 out _ hout_not
      exact cast_head_cg halpha hcore
    have hts_exU : ∀ j : Fin m, ∀ out ∉ (ts j).varFinset,
        Derives tac0Spec []
          [bdExUnique out (boundTerm E (ts j)) (termGraph E (ts j) (varT out))] := by
      intro j out hout
      refine derives_bdExUnique_of_uniq (hts_ex j out hout) fun z _ _ _ => ?_
      exact cast_Γ_cg (by rw [← termGraph_subst1_out E (ts j) out (varT z) hout]; rfl)
        ((ih j).2.2 (varT out) (varT z))
    let gs : Fin m → ℕ × L_TAC0.Term ℕ × L_TAC0.Formula ℕ := fun j =>
      (baseIdx + j.val, boundTerm E (ts j), termGraph E (ts j) (varT (baseIdx + j.val)))
    have hdist_gs : Function.Injective (fun j => (gs j).1) := fun j₁ j₂ h => by
      simp only [gs] at h; exact Fin.ext (by omega)
    have hgs_b : ∀ j₁ j₂ : Fin m, (gs j₁).1 ∉ (gs j₂).2.1.varFinset := fun j₁ j₂ hm => by
      have := hts_lt j₂ _ (boundTerm_varFinset E (ts j₂) hm); simp only [gs, baseIdx] at *; omega
    have hgs_g : ∀ j₁ j₂ : Fin m, j₁ ≠ j₂ → (gs j₁).1 ∉ (gs j₂).2.2.freeVarFinset := by
      intro j₁ j₂ hne hm
      rcases Finset.mem_union.mp (termGraph_freeVarFinset E (ts j₂) _ hm) with hv | ht
      · simp only [gs, Term.varFinset, Finset.mem_singleton] at hv
        exact hne (Fin.ext (by omega))
      · have := hts_lt j₂ _ ht; simp only [gs, baseIdx] at *; omega
    refine ⟨?_, ?_, ?_⟩
    · -- Part 1: `IsEsb tac0Spec (termGraphCore E (Term.func f ts))`
      refine foldBdEx_isEsb gs _ (fun j => hgs_b j j)
        (fun j => IsEsb.subst1 _ _ (ih j).1)
        (fun j => hts_exU j (baseIdx + j.val) fun hm => by
          have := hts_lt j _ hm; simp only [baseIdx] at *; omega) ?_
      cases f with
      | base fb => exact IsEsb.equal _ _
      | ext i => exact ((tac0Family_esb_iff pm).mp (E.isEsb i)).subst _
    · -- Part 2: `Derives tac0Spec [] [bdEx out0 (boundTerm E _) (termGraphCore _)]`
      let us : Fin m → ℕ := fun j => baseIdx + m + 1 + j.val
      have hdist_us : Function.Injective us := fun j₁ j₂ h => by
        simp only [us] at h; exact Fin.ext (by omega)
      refine derives_foldBdEx_witness gs us hdist_us (fun j => hgs_b j j)
        (fun j₁ j₂ hm => by
          have := hts_lt j₂ _ (boundTerm_varFinset E (ts j₂) hm)
          simp only [us, baseIdx] at *; omega)
        (fun j₁ j₂ hm => by
          rcases Finset.mem_union.mp (termGraph_freeVarFinset E (ts j₂) _ hm) with hv | ht
          · simp only [us, Term.varFinset, Finset.mem_singleton] at hv
            have := j₂.isLt; omega
          · have := hts_lt j₂ _ ht; simp only [us, baseIdx] at *; omega)
        (fun _ _ h => nomatch h)
        (fun j φ hφ hm => by
          rcases List.mem_singleton.mp hφ with rfl
          have hs := Finset.mem_erase.mp (freeVarFinset_exVar_subset out0 _ hm)
          have hinf : us j ∈ (leF (varT out0) (boundTerm E (Term.func f ts))).freeVarFinset ∪
              (termGraphCore E (Term.func f ts)).freeVarFinset := by
            rw [← fv_inf_cg]; exact hs.2
          rcases Finset.mem_union.mp hinf with hle | hc
          · rcases fv_leF_cg hle with h1 | h2
            · simp only [Term.varFinset, Finset.mem_singleton] at h1; exact absurd h1 hs.1
            · have hmem := boundTerm_varFinset E (Term.func f ts) h2
              have hle' : us j ≤ (Term.func f ts).varFinset.sup id := Finset.le_sup (f := id) hmem
              simp only [us, baseIdx, out0] at *; omega
          · rcases Finset.mem_insert.mp (termGraphCore_freeVarFinset E (Term.func f ts) hc) with
                heq | ht
            · exact absurd heq hs.1
            · have hle' : us j ≤ (Term.func f ts).varFinset.sup id := Finset.le_sup (f := id) ht
              simp only [us, baseIdx, out0] at *; omega)
        (fun j => hts_ex j (baseIdx + j.val) fun hm => by
          have := hts_lt j _ hm; simp only [baseIdx] at *; omega) ?_
      set Γ : List (L_TAC0.Formula ℕ) := (List.ofFn fun j => leF (varT (us j)) (gs j).2.1) ++
        (List.ofFn fun j => subst1 (gs j).1 (varT (us j)) (gs j).2.2) ++ []
      have hle_us : ∀ j : Fin m, Derives tac0Spec Γ [leF (varT (us j)) (boundTerm E (ts j))] :=
        fun j => of_mem_cg
          (List.mem_append_left _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨j, rfl⟩)))
          List.mem_cons_self
      have hgr_us : ∀ j : Fin m, Derives tac0Spec Γ [subst1 (gs j).1 (varT (us j)) (gs j).2.2] :=
        fun j => of_mem_cg
          (List.mem_append_left _ (List.mem_append_right _ (List.mem_ofFn.mpr ⟨j, rfl⟩)))
          List.mem_cons_self
      cases f with
      | base fb =>
        let w : L_TAC0.Term ℕ := Term.func fb (fun j => varT (us j))
        have hw_le : Derives tac0Spec Γ
            [leF w (boundTerm E (Term.func (ExtTacFunc.base fb) ts))] := by
          let t0 : L_TAC0.Term ℕ := Term.func fb (fun j => varT j.val)
          let σ₁ : ℕ → L_TAC0.Term ℕ := fun v => if h : v < m then varT (us ⟨v, h⟩) else zeroT
          let σ₂ : ℕ → L_TAC0.Term ℕ :=
            fun v => if h : v < m then boundTerm E (ts ⟨v, h⟩) else zeroT
          have h1 : t0.subst σ₁ = w := by
            simp only [t0, w, Term.subst]; congr 1; funext j; simp [σ₁, j.isLt]
          have h2 : boundBaseTerm t0 σ₂ = boundTerm E (Term.func (ExtTacFunc.base fb) ts) := by
            cases fb with
            | cmod h => nomatch h
            | _ => simp [t0, σ₂, boundBaseTerm_func, boundBaseTerm_var, boundTerm_func_base]
          refine cast_head_cg (by rw [h1, h2]) (derives_boundBaseTerm_mono t0 σ₁ σ₂ fun v hv => ?_)
          simp only [t0, Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and,
            Finset.mem_singleton] at hv
          obtain ⟨j, rfl⟩ := hv
          exact cast_head_cg (by simp [σ₁, σ₂, j.isLt]; rfl) (hle_us j)
        have hbody_b : subst1 out0 w
            (leF (varT out0) (boundTerm E (Term.func (ExtTacFunc.base fb) ts)) ⊓
            termGraphCore E (Term.func (ExtTacFunc.base fb) ts)) =
            leF w (boundTerm E (Term.func (ExtTacFunc.base fb) ts)) ⊓
              termGraph E (Term.func (ExtTacFunc.base fb) ts) w := by
          change (leF _ _).subst _ ⊓ termGraph E (Term.func (ExtTacFunc.base fb) ts) w = _
          rw [subst_leF]; simp only [Term.subst, ↓reduceIte]
          rw [subst_notMem_cg (fun h => by
            have hle' : out0 ≤ (Term.func (ExtTacFunc.base fb) ts).varFinset.sup id :=
              Finset.le_sup (f := id) (boundTerm_varFinset E (Term.func (ExtTacFunc.base fb) ts) h)
            simp only [out0] at *; omega)]
        refine Derives.exR (T := tac0Spec) out0 w _
          (cast_head_cg hbody_b.symm (Derives.andR hw_le ?_))
        have htg_eq := termGraph_func_eq E (ExtTacFunc.base fb) ts w (fun j hm => by
          have hw_fv : w.varFinset = Finset.univ.biUnion (fun i : Fin m => {us i}) := by
            simp [w, Term.varFinset]
          rw [hw_fv, Finset.mem_biUnion] at hm
          obtain ⟨j', _, hj'⟩ := hm
          rw [Finset.mem_singleton] at hj'
          have := j.isLt; dsimp only [us, baseIdx, out0] at hj'; omega)
        refine cast_head_cg htg_eq.symm (derives_foldBdEx_intro gs _ (fun j => varT (us j))
          hdist_gs hgs_b hgs_g (fun j₁ j₂ hm => by
            simp only [gs, us, baseIdx, Term.varFinset, Finset.mem_singleton] at hm
            have := j₁.isLt; omega) hle_us hgr_us ?_)
        have hl : w.subst (finSubst (fun j => (gs j).1) (fun j => varT (us j))) = w := by
          refine (term_subst_congr (σ₂ := Term.var) fun v hv => ?_).trans (term_subst_var w)
          simp only [w, Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and,
            Finset.mem_singleton] at hv
          obtain ⟨j', rfl⟩ := hv
          refine finSubst_apply_ne fun j heq => by
            simp only [gs, us, baseIdx] at heq; have := j.isLt; omega
        have hr : (Term.func fb (fun j => varT (baseIdx + j.val))).subst
            (finSubst (fun j => (gs j).1) (fun j => varT (us j))) = w := by
          simp only [w, Term.subst]; congr 1; funext j
          exact finSubst_apply_eq hdist_gs j
        exact cast_head_cg (by rw [subst_eqF, hl, hr]; rfl) (weakL0_cg (.eqRefl (T := tac0Spec) w))
      | ext i =>
        let wOut := baseIdx + 2 * E.ar i + 2
        let σ₁ : ℕ → L_TAC0.Term ℕ := fun v => if h : v < E.ar i then varT (us ⟨v, h⟩) else varT v
        let σ₂ : ℕ → L_TAC0.Term ℕ :=
          fun v => if h : v < E.ar i then boundTerm E (ts ⟨v, h⟩) else zeroT
        have hex0 : Derives tac0Spec [] [(bdEx (E.ar i) (E.defB i) (E.defF i)).subst σ₁] := by
          have hex_raw : Derives tac0Spec [] [bdEx (E.ar i) (E.defB i) (E.defF i)] :=
            cut1_cg _ ((tac0Family_derives_iff pm).mp (E.exUnique i))
              (Derives.andL (of_mem_cg List.mem_cons_self List.mem_cons_self))
          exact subst_d_cg σ₁ hex_raw
        have hbd_sub : (bdEx (E.ar i) (E.defB i) (E.defF i)).subst σ₁ =
            bdEx (E.ar i) ((E.defB i).subst σ₁)
              ((E.defF i).subst (Function.update σ₁ (E.ar i) (varT (E.ar i)))) := by
          simp only [bdEx_eq_exVar]
          rw [exVar_subst (E.ar i) (E.ar i) _ σ₁ (fun y hy => by
            have hyne : y ≠ E.ar i := (Finset.mem_erase.mp hy).1
            by_cases hlt : y < E.ar i
            · simp only [σ₁, hlt, ↓reduceDIte, Term.varFinset, Finset.mem_singleton]
              simp only [us, baseIdx, out0]; omega
            · simp [σ₁, hlt, Term.varFinset, hyne.symm])]
          congr 1
          change (leF (varT (E.ar i)) (E.defB i)).subst _ ⊓ _ = _
          rw [subst_leF]
          have hbe : (E.defB i).subst (Function.update σ₁ (E.ar i) (varT (E.ar i))) =
              (E.defB i).subst σ₁ :=
            term_subst_congr fun v hv => by
              have hlt : v < E.ar i := E.fvB i v hv
              simp [Function.update, hlt.ne]
          simp only [Term.subst, Function.update_self, hbe]; rfl
        refine cut1_cg _ (weakL0_cg (cast_head_cg hbd_sub hex0)) ?_
        have hwOut_Γ : FreshForList wOut Γ := fun φ hφ hm => by
          simp only [Γ, List.append_nil, List.mem_append, List.mem_ofFn] at hφ
          rcases hφ with ⟨j, rfl⟩ | ⟨j, rfl⟩
          · rcases fv_leF_cg hm with h1 | h2
            · simp [Term.varFinset, wOut, us] at h1; have := j.isLt; omega
            · have := hts_lt j _ (boundTerm_varFinset E (ts j) h2)
              simp only [wOut, baseIdx] at *; omega
          · rw [termGraph_subst1_out E (ts j) (baseIdx + j.val) (varT (us j)) (fun h => by
              have := hts_lt j _ h; simp only [baseIdx] at *; omega)] at hm
            rcases Finset.mem_union.mp (termGraph_freeVarFinset E (ts j) _ hm) with hv | ht
            · simp [Term.varFinset, wOut, us] at hv; have := j.isLt; omega
            · have := hts_lt j _ ht; simp only [wOut, baseIdx] at *; omega
        have hwOut_Δ : FreshForList wOut [bdEx out0 (boundTerm E (Term.func (ExtTacFunc.ext i) ts))
            (termGraphCore E (Term.func (ExtTacFunc.ext i) ts))] := fun φ hφ hm => by
          rcases List.mem_singleton.mp hφ with rfl
          have hs := Finset.mem_erase.mp (freeVarFinset_exVar_subset out0 _ hm)
          rw [fv_inf_cg, Finset.mem_union] at hs
          rcases hs.2 with hle | hc
          · rcases fv_leF_cg hle with h1 | h2
            · simp only [Term.varFinset, Finset.mem_singleton] at h1; exact absurd h1 hs.1
            · have hle' : wOut ≤ (Term.func (ExtTacFunc.ext i) ts).varFinset.sup id :=
                Finset.le_sup (f := id)
                  (boundTerm_varFinset E (Term.func (ExtTacFunc.ext i) ts) h2)
              simp only [wOut, baseIdx, out0] at *; omega
          · rcases Finset.mem_insert.mp
                (termGraphCore_freeVarFinset E (Term.func (ExtTacFunc.ext i) ts) hc) with heq | ht
            · exact absurd heq hs.1
            · have hle' : wOut ≤ (Term.func (ExtTacFunc.ext i) ts).varFinset.sup id :=
                Finset.le_sup (f := id) ht
              simp only [wOut, baseIdx, out0] at *; omega
        have hwOut_ex : wOut ∉ (bdEx (E.ar i) ((E.defB i).subst σ₁)
            ((E.defF i).subst
              (Function.update σ₁ (E.ar i) (varT (E.ar i))))).freeVarFinset := fun hm => by
          have hs := Finset.mem_erase.mp (freeVarFinset_exVar_subset (E.ar i) _ hm)
          rw [fv_inf_cg, Finset.mem_union] at hs
          rcases hs.2 with hle | hf
          · rcases fv_leF_cg hle with h1 | h2
            · simp only [Term.varFinset, Finset.mem_singleton] at h1; exact absurd h1 hs.1
            · obtain ⟨v, hv, hvw⟩ := Finset.mem_biUnion.mp (varFinset_subst_subset _ _ h2)
              have hlt := E.fvB i v hv
              simp only [σ₁, hlt, ↓reduceDIte, Term.varFinset, Finset.mem_singleton] at hvw
              simp only [wOut, us] at hvw; omega
          · obtain ⟨v, hv, hvw⟩ := Finset.mem_biUnion.mp (freeVarFinset_subst_subset _ _ hf)
            have hle := E.fvF i v hv
            by_cases hlt : v < E.ar i
            · rw [Function.update_of_ne hlt.ne] at hvw
              simp only [σ₁, hlt, ↓reduceDIte, Term.varFinset, Finset.mem_singleton] at hvw
              simp only [wOut, us] at hvw; omega
            · have heq : v = E.ar i := by omega
              subst heq; rw [Function.update_self] at hvw
              simp only [Term.varFinset, Finset.mem_singleton] at hvw
              exact absurd hvw hs.1
        refine exL_cg (E.ar i) wOut _ hwOut_Γ hwOut_Δ hwOut_ex ?_
        have hbody_e : subst1 (E.ar i) (varT wOut)
            (leF (varT (E.ar i)) ((E.defB i).subst σ₁) ⊓
              (E.defF i).subst (Function.update σ₁ (E.ar i) (varT (E.ar i)))) =
            leF (varT wOut) ((E.defB i).subst σ₁) ⊓
              subst1 (E.ar i) (varT wOut)
                ((E.defF i).subst (Function.update σ₁ (E.ar i) (varT (E.ar i)))) := by
          change (leF (varT (E.ar i)) ((E.defB i).subst σ₁)).subst _ ⊓ _ = _
          rw [subst_leF]; simp only [Term.subst, ↓reduceIte]
          rw [subst_notMem_cg (fun hm => by
            obtain ⟨v, hv, hv_ar⟩ := Finset.mem_biUnion.mp (varFinset_subst_subset _ _ hm)
            have hlt := E.fvB i v hv
            simp only [σ₁, hlt, ↓reduceDIte, Term.varFinset, Finset.mem_singleton] at hv_ar
            simp only [us, baseIdx, out0] at hv_ar; omega)]
          rfl
        refine cast_l0_cg hbody_e.symm (Derives.andL ?_)
        set Γ' : List (L_TAC0.Formula ℕ) := leF (varT wOut) ((E.defB i).subst σ₁) ::
          subst1 (E.ar i) (varT wOut)
            ((E.defF i).subst (Function.update σ₁ (E.ar i) (varT (E.ar i)))) :: Γ
        have hle_b : Derives tac0Spec Γ'
            [leF (varT wOut) (boundTerm E (Term.func (ExtTacFunc.ext i) ts))] := by
          refine derives_leTrans _ ((E.defB i).subst σ₁) _
            (of_mem_cg List.mem_cons_self List.mem_cons_self) ?_
          refine derives_boundBaseTerm_mono (E.defB i) σ₁ σ₂ fun v hv => ?_
          have hlt := E.fvB i v hv
          exact cast_head_cg (by simp [σ₁, σ₂, hlt]; rfl)
            (weakL_sub_cg (fun _ hφ => by simp [Γ', hφ]) (hle_us ⟨v, hlt⟩))
        have hdef_w : Derives tac0Spec Γ' [(E.defF i).subst (fun v =>
            if h : v < E.ar i then varT (us ⟨v, h⟩)
            else if v = E.ar i then varT wOut else varT v)] := by
          have hrew : subst1 (E.ar i) (varT wOut)
              ((E.defF i).subst (Function.update σ₁ (E.ar i) (varT (E.ar i)))) =
              (E.defF i).subst (fun v => if h : v < E.ar i then varT (us ⟨v, h⟩)
                else if v = E.ar i then varT wOut else varT v) := by
            simp only [subst1, formula_subst_subst]
            refine formula_subst_congr fun v hv => ?_
            have hle := E.fvF i v hv
            by_cases hlt : v < E.ar i
            · have hne : us ⟨v, hlt⟩ ≠ E.ar i := by simp only [us, baseIdx, out0]; omega
              simp [Function.update, hlt.ne, σ₁, hlt, Term.subst, hne]
            · have heq : v = E.ar i := by omega
              subst heq; simp [Function.update, Term.subst]
          exact cast_head_cg hrew
            (of_mem_cg (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self)
        have hbody_e2 : subst1 out0 (varT wOut)
            (leF (varT out0) (boundTerm E (Term.func (ExtTacFunc.ext i) ts)) ⊓
              termGraphCore E (Term.func (ExtTacFunc.ext i) ts)) =
            leF (varT wOut) (boundTerm E (Term.func (ExtTacFunc.ext i) ts)) ⊓
              termGraph E (Term.func (ExtTacFunc.ext i) ts) (varT wOut) := by
          change (leF _ _).subst _ ⊓ termGraph E (Term.func (ExtTacFunc.ext i) ts) (varT wOut) = _
          rw [subst_leF]; simp only [Term.subst, ↓reduceIte]
          rw [subst_notMem_cg (fun h => by
            have hle' : out0 ≤ (Term.func (ExtTacFunc.ext i) ts).varFinset.sup id :=
              Finset.le_sup (f := id) (boundTerm_varFinset E (Term.func (ExtTacFunc.ext i) ts) h)
            simp only [out0] at *; omega)]
        refine Derives.exR (T := tac0Spec) out0 (varT wOut) _
          (cast_head_cg hbody_e2.symm (Derives.andR hle_b ?_))
        have htg_e := termGraph_func_eq E (ExtTacFunc.ext i) ts (varT wOut) (fun j hm => by
          simp only [Term.varFinset, Finset.mem_singleton, wOut, baseIdx, out0] at hm
          have := j.isLt; omega)
        refine cast_head_cg htg_e.symm (derives_foldBdEx_intro gs _ (fun j => varT (us j))
          hdist_gs hgs_b hgs_g (fun j₁ j₂ hm => by
            simp only [gs, us, baseIdx, Term.varFinset, Finset.mem_singleton] at hm
            have := j₁.isLt; omega)
          (fun j => weakL_sub_cg (fun _ hφ => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hφ))
            (hle_us j))
          (fun j => weakL_sub_cg (fun _ hφ => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hφ))
            (hgr_us j)) ?_)
        have hcomp : ((E.defF i).subst fun v =>
            if h : v < E.ar i then varT (baseIdx + v)
            else if v = E.ar i then varT wOut else varT v).subst
            (finSubst (fun j => (gs j).1) (fun j => varT (us j))) =
            (E.defF i).subst (fun v =>
              if h : v < E.ar i then varT (us ⟨v, h⟩)
              else if v = E.ar i then varT wOut else varT v) := by
          rw [formula_subst_subst]
          refine formula_subst_congr fun v hv => ?_
          have hle := E.fvF i v hv
          by_cases hlt : v < E.ar i
          · simp only [hlt, ↓reduceDIte, Term.subst]
            exact finSubst_apply_eq hdist_gs ⟨v, hlt⟩
          · have heq : v = E.ar i := by omega
            subst heq
            simp only [lt_irrefl, ↓reduceDIte, ↓reduceIte, Term.subst]
            exact finSubst_apply_ne fun j h => by
              simp only [gs, wOut, baseIdx] at h; have := j.isLt; omega
        exact cast_head_cg hcomp.symm hdef_w
    · -- Part 3: Unbounded uniqueness
      let p₁ := baseIdx + m
      let p₂ := baseIdx + m + 1
      refine derives_termGraph_uniq_of_fresh E (Term.func f ts) p₁ p₂ (by omega)
        (fun hm => by
          have hle' : p₁ ≤ (Term.func f ts).varFinset.sup id := Finset.le_sup (f := id) hm
          simp only [p₁, baseIdx, out0] at *; omega)
        (fun hm => by
          have hle' : p₂ ≤ (Term.func f ts).varFinset.sup id := Finset.le_sup (f := id) hm
          simp only [p₂, baseIdx, out0] at *; omega) ?_
      have htg1 := termGraph_func_eq E f ts (varT p₁) (fun j hm => by
        simp only [Term.varFinset, Finset.mem_singleton, p₁, baseIdx, out0] at hm
        have := j.isLt; omega)
      have htg2 := termGraph_func_eq E f ts (varT p₂) (fun j hm => by
        simp only [Term.varFinset, Finset.mem_singleton, p₂, baseIdx, out0] at hm
        have := j.isLt; omega)
      refine cast_Γ_cg (Γ₁ := [foldBdEx m gs (match f with
          | .base fb => eqF (varT p₁) (Term.func fb fun j => varT (baseIdx + j.val))
          | .ext i => (E.defF i).subst fun w =>
              if h : w < E.ar i then varT (baseIdx + w)
              else if w = E.ar i then varT p₁ else varT w),
        foldBdEx m gs (match f with
          | .base fb => eqF (varT p₂) (Term.func fb fun j => varT (baseIdx + j.val))
          | .ext i => (E.defF i).subst fun w =>
              if h : w < E.ar i then varT (baseIdx + w)
              else if w = E.ar i then varT p₂ else varT w)])
        (by rw [htg1, htg2]; cases f <;> rfl) ?_
      let u₁ : Fin m → ℕ := fun j => baseIdx + m + 2 + j.val
      let u₂ : Fin m → ℕ := fun j => baseIdx + 2 * m + 2 + j.val
      have hu₁_inj : Function.Injective u₁ := fun a b h => Fin.ext (by simp only [u₁] at h; omega)
      have hu₂_inj : Function.Injective u₂ := fun a b h => Fin.ext (by simp only [u₂] at h; omega)
      have hinner_fv : ∀ (p : ℕ) (hp : p = p₁ ∨ p = p₂) (v : ℕ),
          v ∈ (match f with
            | .base fb => eqF (varT p) (Term.func fb fun j => varT (baseIdx + j.val))
            | .ext i => (E.defF i).subst fun w =>
                if h : w < E.ar i then varT (baseIdx + w)
                else if w = E.ar i then varT p else varT w).freeVarFinset →
          v < baseIdx + m + 2 := by
        intro p hp v hv
        cases f with
        | base fb =>
          rcases fv_eqF_cg hv with h1 | h2
          · simp only [Term.varFinset, Finset.mem_singleton] at h1; subst h1
            rcases hp with rfl | rfl <;> simp only [p₁, p₂] <;> omega
          · simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and,
              Finset.mem_singleton] at h2
            obtain ⟨j, rfl⟩ := h2; have := j.isLt; omega
        | ext i =>
          obtain ⟨w, hw, hvw⟩ := Finset.mem_biUnion.mp (freeVarFinset_subst_subset _ _ hv)
          have hle := E.fvF i w hw
          by_cases hlt : w < E.ar i
          · simp only [hlt, ↓reduceDIte, Term.varFinset, Finset.mem_singleton] at hvw
            subst hvw; omega
          · have heq : w = E.ar i := by omega
            subst heq
            simp only [lt_irrefl, ↓reduceDIte, ↓reduceIte, Term.varFinset,
              Finset.mem_singleton] at hvw
            subst hvw; rcases hp with rfl | rfl <;> simp only [p₁, p₂] <;> omega
      refine derives_foldBdEx_elim gs _ u₁ hdist_gs hu₁_inj hgs_b hgs_g
        (fun j₁ j₂ h => by simp only [u₁, gs] at h; have := j₂.isLt; omega)
        (fun j₁ j₂ hm => by
          have := hts_lt j₂ _ (boundTerm_varFinset E (ts j₂) hm)
          simp only [u₁, gs, baseIdx] at *; omega)
        (fun j₁ j₂ hm => by
          rcases Finset.mem_union.mp (termGraph_freeVarFinset E (ts j₂) _ hm) with hv | ht
          · simp only [u₁, Term.varFinset, Finset.mem_singleton] at hv
            have := j₂.isLt; omega
          · have := hts_lt j₂ _ ht; simp only [u₁, baseIdx] at *; omega)
        (fun j hm => by have := hinner_fv p₁ (Or.inl rfl) _ hm; simp only [u₁] at *; omega)
        (fun j φ hφ hm => by
          rcases List.mem_singleton.mp hφ with rfl
          rcases foldBdEx_freeVarFinset _ _ hm with ⟨hin, _⟩ | ⟨j', _, hb | hg⟩
          · have := hinner_fv p₂ (Or.inr rfl) _ hin; simp only [u₁] at *; omega
          · have := hts_lt j' _ (boundTerm_varFinset E (ts j') hb)
            simp only [u₁, gs, baseIdx] at *; omega
          · rcases Finset.mem_union.mp (termGraph_freeVarFinset E (ts j') _ hg) with hv | ht
            · simp only [u₁, Term.varFinset, Finset.mem_singleton] at hv
              have := j'.isLt; omega
            · have := hts_lt j' _ ht; simp only [u₁, baseIdx] at *; omega)
        (fun j φ hφ hm => by
          rcases List.mem_singleton.mp hφ with rfl
          rcases fv_eqF_cg hm with h | h <;>
            (simp only [Term.varFinset, Finset.mem_singleton, u₁, p₁, p₂] at h; omega)) ?_
      -- Bring the second `foldBdEx` to the head and eliminate with `u₂`.
      refine weakL_sub_cg (Γ₁ := foldBdEx m gs (match f with
            | .base fb => eqF (varT p₂) (Term.func fb fun j => varT (baseIdx + j.val))
            | .ext i => (E.defF i).subst fun w =>
                if h : w < E.ar i then varT (baseIdx + w)
                else if w = E.ar i then varT p₂ else varT w) ::
          ((List.ofFn fun j => leF (varT (u₁ j)) (gs j).2.1) ++
            (List.ofFn fun j => subst1 (gs j).1 (varT (u₁ j)) (gs j).2.2) ++
            [(match f with
              | .base fb => eqF (varT p₁) (Term.func fb fun j => varT (baseIdx + j.val))
              | .ext i => (E.defF i).subst fun w =>
                  if h : w < E.ar i then varT (baseIdx + w)
                  else if w = E.ar i then varT p₁ else varT w).subst
              (finSubst (fun j => (gs j).1) (fun j => varT (u₁ j)))]))
        (fun φ hφ => by simp only [List.mem_append, List.mem_cons] at hφ ⊢; tauto) ?_
      refine derives_foldBdEx_elim gs _ u₂ hdist_gs hu₂_inj hgs_b hgs_g
        (fun j₁ j₂ h => by simp only [u₂, gs] at h; have := j₂.isLt; omega)
        (fun j₁ j₂ hm => by
          have := hts_lt j₂ _ (boundTerm_varFinset E (ts j₂) hm)
          simp only [u₂, gs, baseIdx] at *; omega)
        (fun j₁ j₂ hm => by
          rcases Finset.mem_union.mp (termGraph_freeVarFinset E (ts j₂) _ hm) with hv | ht
          · simp only [u₂, Term.varFinset, Finset.mem_singleton] at hv
            have := j₂.isLt; omega
          · have := hts_lt j₂ _ ht; simp only [u₂, baseIdx] at *; omega)
        (fun j hm => by have := hinner_fv p₂ (Or.inr rfl) _ hm; simp only [u₂] at *; omega)
        (fun j φ hφ hm => by
          simp only [List.mem_append, List.mem_cons, List.mem_ofFn] at hφ
          rcases hφ with (⟨j', rfl⟩ | ⟨j', rfl⟩) | rfl | hnil
          · rcases fv_leF_cg hm with h1 | h2
            · simp only [Term.varFinset, Finset.mem_singleton, u₂, u₁] at h1
              have := j'.isLt; omega
            · have := hts_lt j' _ (boundTerm_varFinset E (ts j') h2)
              simp only [u₂, baseIdx] at *; omega
          · rw [termGraph_subst1_out E (ts j') (baseIdx + j'.val) (varT (u₁ j')) (fun h => by
              have := hts_lt j' _ h; simp only [baseIdx] at *; omega)] at hm
            rcases Finset.mem_union.mp (termGraph_freeVarFinset E (ts j') _ hm) with hv | ht
            · simp only [Term.varFinset, Finset.mem_singleton, u₂, u₁] at hv
              have := j'.isLt; omega
            · have := hts_lt j' _ ht; simp only [u₂, baseIdx] at *; omega
          · obtain ⟨v, hv, hvu⟩ := Finset.mem_biUnion.mp (freeVarFinset_subst_subset _ _ hm)
            have hvlt := hinner_fv p₁ (Or.inl rfl) v hv
            by_cases hex : ∃ j' : Fin m, v = (gs j').1
            · obtain ⟨j', rfl⟩ := hex
              rw [finSubst_apply_eq hdist_gs j'] at hvu
              simp only [Term.varFinset, Finset.mem_singleton, u₂, u₁] at hvu
              have := j'.isLt; omega
            · rw [finSubst_apply_ne (fun j' h => hex ⟨j', h⟩)] at hvu
              simp only [Term.varFinset, Finset.mem_singleton, u₂] at hvu; omega
          · exact nomatch hnil)
        (fun j φ hφ hm => by
          rcases List.mem_singleton.mp hφ with rfl
          rcases fv_eqF_cg hm with h | h <;>
            (simp only [Term.varFinset, Finset.mem_singleton, u₂, p₁, p₂] at h; omega)) ?_
      set Γ' : List (L_TAC0.Formula ℕ) := ((List.ofFn fun j => leF (varT (u₂ j)) (gs j).2.1) ++
          (List.ofFn fun j => subst1 (gs j).1 (varT (u₂ j)) (gs j).2.2) ++
          (match f with
            | .base fb => eqF (varT p₂) (Term.func fb fun j => varT (baseIdx + j.val))
            | .ext i => (E.defF i).subst fun w =>
                if h : w < E.ar i then varT (baseIdx + w)
                else if w = E.ar i then varT p₂ else varT w).subst
            (finSubst (fun j => (gs j).1) (fun j => varT (u₂ j))) ::
          ((List.ofFn fun j => leF (varT (u₁ j)) (gs j).2.1) ++
            (List.ofFn fun j => subst1 (gs j).1 (varT (u₁ j)) (gs j).2.2) ++
            [(match f with
              | .base fb => eqF (varT p₁) (Term.func fb fun j => varT (baseIdx + j.val))
              | .ext i => (E.defF i).subst fun w =>
                  if h : w < E.ar i then varT (baseIdx + w)
                  else if w = E.ar i then varT p₁ else varT w).subst
              (finSubst (fun j => (gs j).1) (fun j => varT (u₁ j)))]))
      have hu_eq : ∀ j : Fin m, Derives tac0Spec Γ' [eqF (varT (u₁ j)) (varT (u₂ j))] := fun j => by
        have h1 : Derives tac0Spec Γ' [termGraph E (ts j) (varT (u₁ j))] :=
          cast_head_cg (termGraph_subst1_out E (ts j) (baseIdx + j.val) (varT (u₁ j))
            (fun h => by have := hts_lt j _ h; simp only [baseIdx] at *; omega))
            (of_mem_cg (List.mem_append_right _ (List.mem_cons_of_mem _
              (List.mem_append_left _ (List.mem_append_right _ (List.mem_ofFn.mpr ⟨j, rfl⟩)))))
              List.mem_cons_self)
        have h2 : Derives tac0Spec Γ' [termGraph E (ts j) (varT (u₂ j))] :=
          cast_head_cg (termGraph_subst1_out E (ts j) (baseIdx + j.val) (varT (u₂ j))
            (fun h => by have := hts_lt j _ h; simp only [baseIdx] at *; omega))
            (of_mem_cg (List.mem_append_left _
              (List.mem_append_right _ (List.mem_ofFn.mpr ⟨j, rfl⟩))) List.mem_cons_self)
        exact cut1_cg (termGraph E (ts j) (varT (u₁ j))) h1
          (cut1_cg (termGraph E (ts j) (varT (u₂ j)))
            (weakL_sub_cg (fun _ hφ => List.mem_cons_of_mem _ hφ) h2)
            (weakL_sub_cg (fun _ hφ => by
              rcases List.mem_cons.mp hφ with rfl | hφ
              · exact List.mem_cons_of_mem _ List.mem_cons_self
              · rcases List.mem_singleton.mp hφ with rfl; exact List.mem_cons_self)
              ((ih j).2.2 (varT (u₁ j)) (varT (u₂ j)))))
      cases f with
      | base fb =>
        have heq1 : Derives tac0Spec Γ' [eqF (varT p₁) (Term.func fb fun j => varT (u₁ j))] := by
          have hrew : (eqF (varT p₁) (Term.func fb fun j => varT (baseIdx + j.val))).subst
              (finSubst (fun j => (gs j).1) (fun j => varT (u₁ j))) =
              eqF (varT p₁) (Term.func fb fun j => varT (u₁ j)) := by
            rw [subst_eqF]; congr 1
            · exact finSubst_apply_ne fun j h => by simp only [gs, p₁] at h; have := j.isLt; omega
            · simp only [Term.subst]; congr 1; funext j; exact finSubst_apply_eq hdist_gs j
          exact cast_head_cg hrew (of_mem_cg (List.mem_append_right _ (List.mem_cons_of_mem _
            (List.mem_append_right _ List.mem_cons_self))) List.mem_cons_self)
        have heq2 : Derives tac0Spec Γ' [eqF (varT p₂) (Term.func fb fun j => varT (u₂ j))] := by
          have hrew : (eqF (varT p₂) (Term.func fb fun j => varT (baseIdx + j.val))).subst
              (finSubst (fun j => (gs j).1) (fun j => varT (u₂ j))) =
              eqF (varT p₂) (Term.func fb fun j => varT (u₂ j)) := by
            rw [subst_eqF]; congr 1
            · exact finSubst_apply_ne fun j h => by simp only [gs, p₂] at h; have := j.isLt; omega
            · simp only [Term.subst]; congr 1; funext j; exact finSubst_apply_eq hdist_gs j
          exact cast_head_cg hrew (of_mem_cg (List.mem_append_right _ List.mem_cons_self)
            List.mem_cons_self)
        exact Derives.eqTrans _ (Term.func fb fun j => varT (u₁ j)) _ heq1
          (Derives.eqTrans _ (Term.func fb fun j => varT (u₂ j)) _
            (derives_tacFunc_congr fb _ _ hu_eq)
            (cut1_cg _ heq2 (Derives.eqSymm (T := tac0Spec) (varT p₂) _)))
      | ext i =>
        let σ₁ : ℕ → L_TAC0.Term ℕ := fun w =>
          if h : w < E.ar i then varT (u₁ ⟨w, h⟩) else if w = E.ar i then varT p₁ else varT w
        let σ₂ : ℕ → L_TAC0.Term ℕ := fun w =>
          if h : w < E.ar i then varT (u₂ ⟨w, h⟩) else if w = E.ar i then varT p₂ else varT w
        let σ₁' : ℕ → L_TAC0.Term ℕ := fun w =>
          if h : w < E.ar i then varT (u₂ ⟨w, h⟩) else if w = E.ar i then varT p₁ else varT w
        have hA1 : Derives tac0Spec Γ' [(E.defF i).subst σ₁] := by
          have hrew : ((E.defF i).subst fun w =>
              if h : w < E.ar i then varT (baseIdx + w)
              else if w = E.ar i then varT p₁ else varT w).subst
              (finSubst (fun j => (gs j).1) (fun j => varT (u₁ j))) =
              (E.defF i).subst σ₁ := by
            rw [formula_subst_subst]
            refine formula_subst_congr fun w hw => ?_
            have hle := E.fvF i w hw
            by_cases hlt : w < E.ar i
            · simp only [hlt, ↓reduceDIte, Term.subst, σ₁]
              exact finSubst_apply_eq hdist_gs ⟨w, hlt⟩
            · have heq : w = E.ar i := by omega
              subst heq; simp only [lt_irrefl, ↓reduceDIte, ↓reduceIte, Term.subst, σ₁]
              exact finSubst_apply_ne fun j h => by simp only [gs, p₁] at h; have := j.isLt; omega
          exact cast_head_cg hrew (of_mem_cg (List.mem_append_right _ (List.mem_cons_of_mem _
            (List.mem_append_right _ List.mem_cons_self))) List.mem_cons_self)
        have hA2 : Derives tac0Spec Γ' [(E.defF i).subst σ₂] := by
          have hrew : ((E.defF i).subst fun w =>
              if h : w < E.ar i then varT (baseIdx + w)
              else if w = E.ar i then varT p₂ else varT w).subst
              (finSubst (fun j => (gs j).1) (fun j => varT (u₂ j))) =
              (E.defF i).subst σ₂ := by
            rw [formula_subst_subst]
            refine formula_subst_congr fun w hw => ?_
            have hle := E.fvF i w hw
            by_cases hlt : w < E.ar i
            · simp only [hlt, ↓reduceDIte, Term.subst, σ₂]
              exact finSubst_apply_eq hdist_gs ⟨w, hlt⟩
            · have heq : w = E.ar i := by omega
              subst heq; simp only [lt_irrefl, ↓reduceDIte, ↓reduceIte, Term.subst, σ₂]
              exact finSubst_apply_ne fun j h => by simp only [gs, p₂] at h; have := j.isLt; omega
          exact cast_head_cg hrew (of_mem_cg (List.mem_append_right _ List.mem_cons_self)
            List.mem_cons_self)
        have hA1' : Derives tac0Spec Γ' [(E.defF i).subst σ₁'] :=
          derives_subst_congr_fin (E.defF i) σ₁ σ₁'
            (fun w _ => by
              by_cases hlt : w < E.ar i
              · exact Or.inl hlt
              · exact Or.inr (by simp only [σ₁, σ₁', hlt, ↓reduceDIte]; rfl))
            (fun j => cast_head_cg (by simp [σ₁, σ₁', j.isLt]; rfl) (hu_eq j)) hA1
        exact cut1_cg ((E.defF i).subst σ₁') hA1'
          (cut1_cg ((E.defF i).subst σ₂)
            (weakL_sub_cg (fun _ hφ => List.mem_cons_of_mem _ hφ) hA2)
            (weakL_sub_cg (fun _ hφ => by
              rcases List.mem_cons.mp hφ with rfl | hφ
              · exact List.mem_cons_of_mem _ List.mem_cons_self
              · rcases List.mem_singleton.mp hφ with rfl; exact List.mem_cons_self)
              (derives_ext_uniq E i (fun j => varT (u₂ j)) (varT p₁) (varT p₂))))

/-! ### Public `termGraph` API: `IsEsb`, Existence, Uniqueness, Bound, Embedding, Substitution -/

theorem termGraph_isEsb {pm : Option ℕ} {k : ℕ} (E : ExtDefSpec pm k)
    (t : (extTacLang k E.ar).Term ℕ) (s : L_TAC0.Term ℕ) :
    IsEsb tac0Spec (termGraph E t s) :=
  IsEsb.subst1 (T := tac0Spec) (t.varFinset.sup id + 1) s (termGraph_props E t).1

theorem termGraph_ex {pm : Option ℕ} {k : ℕ} (E : ExtDefSpec pm k)
    (t : (extTacLang k E.ar).Term ℕ) (out : ℕ) (hout : out ∉ t.varFinset) :
    Derives tac0Spec [] [bdEx out (boundTerm E t) (termGraph E t (varT out))] := by
  have hcore := (termGraph_props E t).2.1
  set o0 := t.varFinset.sup id + 1
  have hsub : subst1 o0 (varT out) (leF (varT o0) (boundTerm E t) ⊓ termGraphCore E t) =
      leF (varT out) (boundTerm E t) ⊓ termGraph E t (varT out) := by
    change (leF _ _).subst _ ⊓ _ = _
    rw [subst_leF]; simp only [Term.subst, ↓reduceIte]
    rw [subst_notMem_cg (fun h => by
      have hle' : o0 ≤ t.varFinset.sup id := Finset.le_sup (f := id) (boundTerm_varFinset E t h)
      omega)]
    rfl
  have hout_not : out ∉ (leF (varT o0) (boundTerm E t) ⊓
      termGraphCore E t).freeVarFinset.erase o0 := fun hm => by
    have hs := Finset.mem_erase.mp hm
    rw [fv_inf_cg, Finset.mem_union] at hs
    rcases hs.2 with hle | hc
    · rcases fv_leF_cg hle with h1 | h2
      · simp only [Term.varFinset, Finset.mem_singleton] at h1; exact absurd h1 hs.1
      · exact hout (boundTerm_varFinset E t h2)
    · rcases Finset.mem_insert.mp (termGraphCore_freeVarFinset E t hc) with rfl | ht
      · exact absurd rfl hs.1
      · exact hout ht
  have halpha : bdEx o0 (boundTerm E t) (termGraphCore E t) =
      bdEx out (boundTerm E t) (termGraph E t (varT out)) := by
    rw [bdEx_eq_exVar, bdEx_eq_exVar, ← hsub]; exact exVar_alpha_cg o0 out _ hout_not
  exact cast_head_cg halpha hcore

theorem termGraph_uniq {pm : Option ℕ} {k : ℕ} (E : ExtDefSpec pm k)
    (t : (extTacLang k E.ar).Term ℕ) (s₁ s₂ : L_TAC0.Term ℕ) :
    Derives tac0Spec [termGraph E t s₁, termGraph E t s₂] [eqF s₁ s₂] :=
  (termGraph_props E t).2.2 s₁ s₂

theorem termGraph_exUnique {pm : Option ℕ} {k : ℕ} (E : ExtDefSpec pm k)
    (t : (extTacLang k E.ar).Term ℕ) (out : ℕ) (hout : out ∉ t.varFinset) :
    Derives tac0Spec [] [bdExUnique out (boundTerm E t) (termGraph E t (varT out))] := by
  refine derives_bdExUnique_of_uniq (termGraph_ex E t out hout) fun z _ _ _ => ?_
  exact cast_Γ_cg (by rw [← termGraph_subst1_out E t out (varT z) hout]; rfl)
    (termGraph_uniq E t (varT out) (varT z))

theorem termGraph_le_bound {pm : Option ℕ} {k : ℕ} (E : ExtDefSpec pm k)
    (t : (extTacLang k E.ar).Term ℕ) (s : L_TAC0.Term ℕ) :
    Derives tac0Spec [termGraph E t s] [leF s (boundTerm E t)] := by
  let u := max (t.varFinset.sup id) (s.varFinset.sup id) + 1
  have hu_t : u ∉ t.varFinset := fun h => by
    have hle : u ≤ t.varFinset.sup id := Finset.le_sup (f := id) h; omega
  have hu_s : u ∉ s.varFinset := fun h => by
    have hle : u ≤ s.varFinset.sup id := Finset.le_sup (f := id) h; omega
  have hu_b : u ∉ (boundTerm E t).varFinset := fun h => hu_t (boundTerm_varFinset E t h)
  refine cut1_cg _ (weakL0_cg (termGraph_ex E t u hu_t)) ?_
  refine exL_cg u u _
    (fun φ hφ hm => by
      rcases List.mem_singleton.mp hφ with rfl
      rcases Finset.mem_union.mp (termGraph_freeVarFinset E t s hm) with hs | ht
      · exact hu_s hs
      · exact hu_t ht)
    (fun φ hφ hm => by
      rcases List.mem_singleton.mp hφ with rfl
      rcases fv_leF_cg hm with h1 | h2
      · exact hu_s h1
      · exact hu_b h2)
    (not_mem_freeVarFinset_exVar u _) ?_
  have hsf : subst1 u (varT u) (leF (varT u) (boundTerm E t) ⊓ termGraph E t (varT u)) =
      leF (varT u) (boundTerm E t) ⊓ termGraph E t (varT u) := by
    have hfn : (fun v => if v = u then (varT u : L_TAC0.Term ℕ) else varT v) = Term.var := by
      funext v; by_cases hv : v = u <;> simp [hv]
    change BoundedFormula.subst _ _ = _; rw [hfn, formula_subst_var]
  refine cast_l0_cg hsf.symm (Derives.andL ?_)
  have heq : Derives tac0Spec [leF (varT u) (boundTerm E t), termGraph E t (varT u),
      termGraph E t s] [eqF (varT u) s] :=
    weakL_sub_cg (fun _ hφ => List.mem_cons_of_mem _ hφ) (termGraph_uniq E t (varT u) s)
  have hfn : subst1 u (varT u) (leF (varT u) (boundTerm E t)) = leF (varT u) (boundTerm E t) := by
    rw [subst1, subst_leF]; simp only [Term.subst, ↓reduceIte]; rw [subst_notMem_cg hu_b]
  have hle : Derives tac0Spec [leF (varT u) (boundTerm E t), termGraph E t (varT u),
      termGraph E t s] [subst1 u (varT u) (leF (varT u) (boundTerm E t))] :=
    cast_head_cg hfn.symm (of_mem_cg List.mem_cons_self List.mem_cons_self)
  have hsub : subst1 u s (leF (varT u) (boundTerm E t)) = leF s (boundTerm E t) := by
    rw [subst1, subst_leF]; simp only [Term.subst, ↓reduceIte]; rw [subst_notMem_cg hu_b]
  exact cast_head_cg hsub (eqRw1_cg u (varT u) s (leF (varT u) (boundTerm E t)) heq hle)

end

end Papers.arxiv_2605_23805
