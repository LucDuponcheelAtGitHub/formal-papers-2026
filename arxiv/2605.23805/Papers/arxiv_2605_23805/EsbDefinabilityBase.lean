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


public import Papers.arxiv_2605_23805.SequentRules
public import Papers.arxiv_2605_23805.Witnessing
public import Papers.arxiv_2605_23805.Algebras
import Mathlib.Tactic.Linarith

/-!
# Base Lemmas for `esb`-Definability and `prop:sbf` (`arXiv:2605.23805`, Sec. 4.1)
-/

namespace Papers.arxiv_2605_23805

open FirstOrder FirstOrder.Language

public section

/-! ### Compatibility of `TAC⁰` with `ACDL` and Proposition `prop:sbf` -/

/-- `TAC⁰` is compatible with the discrete-ODE algebra `ACDL` (`ExtraSchema.none`). -/
theorem tac0Compat : TheoryCompat tac0Spec 0 .none where
  cmod_mem h := nomatch h
  cmod_mod _ h := nomatch h
  no_pind := rfl
  extra_valid _ h := nomatch h

/-- Proposition `prop:sbf` (`ArXiv_ICALP.tex:2268`): for any sharply bounded formula `F` with free
variables `< p`, there is a `{0, 1}`-valued function `f ∈ InACDL` such that `ℕ ⊨ F[x]` iff
`f x = 1`. -/
theorem prop_sbf {p : ℕ} {F : L_TAC0.Formula ℕ} (hF : IsSbf false F)
    (hp : ∀ v ∈ F.freeVarFinset, v < p) :
    ∃ f : (Fin p → ℕ) → ℕ, InACDL f ∧ (∀ x, f x ≤ 1) ∧
      ∀ x : Fin p → ℕ,
        (let _ := tac0NatStruct; F.Realize (fun v => if h : v < p then x ⟨v, h⟩ else 0)) ↔
        f x = 1 := by
  obtain ⟨f, hf, h01, hrep⟩ := esb_repr_universal tac0Compat hF.isEsb p hp
  refine ⟨f, hf, h01, fun x => ?_⟩
  let _ := algNatStruct .none
  have : ℕ ⊨ universalTheory .none := nat_models_universalTheory .none
  have hM := hrep ℕ (fun v => if h : v < p then x ⟨v, h⟩ else 0)
  have hvec : (fun i : Fin p => if h : i.val < p then x ⟨i.val, h⟩ else 0) = x := by
    funext i; simp [i.isLt]
  have hred : @LHom.reduct _ _ (embedTacLang false 0 tac0Compat.cmod_mem) ℕ (algNatStruct .none) =
      (tac0NatStruct : L_TAC0.Structure ℕ) := by
    let _ := algNatStruct .none
    change FirstOrder.Language.Structure.mk _ _ = FirstOrder.Language.Structure.mk _ _
    congr 1
    · funext k f x; cases f <;> rfl
    · funext k r x; cases r; rfl
  rw [hvec] at hM
  change @Formula.Realize L_TAC0 ℕ tac0NatStruct ℕ F _ ↔ _
  rw [← hred]
  exact hM

/-! ### General `esb`-Definability Closure Lemmas for `TAC⁰`-Family Theories -/

section GeneralClosures

variable {T : TheorySpec} {nMod : ℕ}

/-- Helper: universally introduce `allVars p` from a derivation `[] ⇒ [φ]`. -/
theorem derives_allVars {φ : (tacLang T.hasCmod).Formula ℕ} (p : ℕ) (h : Derives T [] [φ]) :
    Derives T [] [allVars p φ] := by
  induction p with
  | zero => exact h
  | succ p ih =>
    have hself : subst1 p (varT p) (allVars p φ) = allVars p φ := by
      have hfn : (fun y => if y =
        p then (Term.var p : (tacLang T.hasCmod).Term ℕ) else Term.var y) =
          Term.var := by funext y; by_cases hy : y = p <;> simp [hy]
      change (allVars p φ).subst _ = _; rw [hfn, formula_subst_var]
    exact .allR p p (allVars p φ) (fun _ hm => nomatch hm) (fun _ hm => nomatch hm)
      (not_mem_freeVarFinset_allVar p _) (by rwa [hself])

/-- Helper: eliminate `allVars p` by instantiating variables `0..p-1` with terms `ts`. -/
theorem derives_elim_allVars {φ : (tacLang T.hasCmod).Formula ℕ} {p : ℕ}
    (h : Derives T [] [allVars p φ]) (ts : Fin p → (tacLang T.hasCmod).Term ℕ) :
    Derives T [] [φ.subst (fun v => if hv : v < p then ts ⟨v, hv⟩ else varT v)] := by
  have hstrip : ∀ (k : ℕ) (ψ : (tacLang T.hasCmod).Formula ℕ),
      Derives T [] [allVars k ψ] → Derives T [] [ψ] := by
    intro k
    induction k with
    | zero => intro ψ hψ; exact hψ
    | succ k ih =>
      intro ψ hψ
      have hself : subst1 k (varT k) (allVars k ψ) = allVars k ψ := by
        have hfn : (fun y => if y =
          k then (Term.var k : (tacLang T.hasCmod).Term ℕ) else Term.var y) =
            Term.var := by funext y; by_cases hy : y = k <;> simp [hy]
        change (allVars k ψ).subst _ = _; rw [hfn, formula_subst_var]
      exact ih ψ (.cut (allVar k (allVars k ψ)) (hψ.weakR_subset (by simp [allVars_succ]))
        (.allL k (varT k) (allVars k ψ) (by rw [hself]; exact .id _)))
  have hraw := hstrip p φ h
  have hs := Derives.subst (fun v => if hv : v < p then ts ⟨v, hv⟩ else varT v) hraw
  simpa using hs

/-- Helper: substitution of `eqF` on `Formula ℕ`. -/
theorem subst_eqF {b : Bool} (t₁ t₂ : (tacLang b).Term ℕ) (σ : ℕ → (tacLang b).Term ℕ) :
    (eqF t₁ t₂).subst σ = eqF (t₁.subst σ) (t₂.subst σ) := by
  simp only [eqF_eq_equal, Term.equal, Term.bdEqual, BoundedFormula.subst,
    BoundedFormula.mapTermRel]
  have ht : ∀ (t : (tacLang b).Term ℕ),
      (t.relabel (Sum.inl : ℕ → ℕ ⊕ Fin 0)).subst
        (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr)) =
      (t.subst σ).relabel Sum.inl := by
    intro t
    induction t with
    | var y => rfl
    | func f ts ih => simp only [Term.relabel, Term.subst]; congr 1; funext i; exact ih i
  rw [ht t₁, ht t₂]

/-- Helper: substitution of `leF` on `Formula ℕ`. -/
theorem subst_leF {b : Bool} (t₁ t₂ : (tacLang b).Term ℕ) (σ : ℕ → (tacLang b).Term ℕ) :
    (leF t₁ t₂).subst σ = leF (t₁.subst σ) (t₂.subst σ) := by
  simp only [leF_eq_rel, Relations.formula, Relations.boundedFormula, BoundedFormula.subst,
    BoundedFormula.mapTermRel]
  congr 1; funext i
  have ht : ∀ (t : (tacLang b).Term ℕ),
      (t.relabel (Sum.inl : ℕ → ℕ ⊕ Fin 0)).subst
        (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr)) =
      (t.subst σ).relabel Sum.inl := by
    intro t
    induction t with
    | var y => rfl
    | func f ts ih => simp only [Term.relabel, Term.subst]; congr 1; funext j; exact ih j
  fin_cases i <;> exact ht _

/-- Helper: substitution commutes with `imp`, `inf`, `iff`, `not` on `Formula ℕ`. -/
theorem subst_imp {L : FirstOrder.Language} (φ ψ : L.Formula ℕ) (σ : ℕ → L.Term ℕ) :
    (φ.imp ψ).subst σ = (φ.subst σ).imp (ψ.subst σ) := rfl

theorem subst_inf {L : FirstOrder.Language} (φ ψ : L.Formula ℕ) (σ : ℕ → L.Term ℕ) :
    (φ ⊓ ψ).subst σ = (φ.subst σ) ⊓ (ψ.subst σ) := rfl

theorem subst_iff {L : FirstOrder.Language} (φ ψ : L.Formula ℕ) (σ : ℕ → L.Term ℕ) :
    (φ.iff ψ).subst σ = (φ.subst σ).iff (ψ.subst σ) := rfl

theorem subst_not {L : FirstOrder.Language} (φ : L.Formula ℕ) (σ : ℕ → L.Term ℕ) :
    φ.not.subst σ = (φ.subst σ).not := rfl

theorem subst_varT {b : Bool} (k : ℕ) (σ : ℕ → (tacLang b).Term ℕ) :
    (varT k).subst σ = σ k := rfl

theorem subst_lenT {b : Bool} (u : (tacLang b).Term ℕ) (σ : ℕ → (tacLang b).Term ℕ) :
    (lenT u).subst σ = lenT (u.subst σ) := by
  simp only [lenT_eq_func, Term.subst]; congr 1; funext i; fin_cases i; rfl

theorem subst_div2T {b : Bool} (u : (tacLang b).Term ℕ) (σ : ℕ → (tacLang b).Term ℕ) :
    (div2T u).subst σ = div2T (u.subst σ) := by
  simp only [div2T_eq_func, Term.subst]; congr 1; funext i; fin_cases i; rfl

theorem subst_addT {b : Bool} (u v : (tacLang b).Term ℕ) (σ : ℕ → (tacLang b).Term ℕ) :
    (addT u v).subst σ = addT (u.subst σ) (v.subst σ) := by
  simp only [addT_eq_func, Term.subst]; congr 1; funext i; fin_cases i <;> rfl

theorem subst_subT {b : Bool} (u v : (tacLang b).Term ℕ) (σ : ℕ → (tacLang b).Term ℕ) :
    (subT u v).subst σ = subT (u.subst σ) (v.subst σ) := by
  simp only [subT_eq_func, Term.subst]; congr 1; funext i; fin_cases i <;> rfl

theorem subst_smashT {b : Bool} (u v : (tacLang b).Term ℕ) (σ : ℕ → (tacLang b).Term ℕ) :
    (smashT u v).subst σ = smashT (u.subst σ) (v.subst σ) := by
  simp only [smashT_eq_func, Term.subst]; congr 1; funext i; fin_cases i <;> rfl

theorem subst_padT {b : Bool} (u v : (tacLang b).Term ℕ) (σ : ℕ → (tacLang b).Term ℕ) :
    (padT u v).subst σ = padT (u.subst σ) (v.subst σ) := by
  simp only [padT_eq_func, Term.subst]; congr 1; funext i; fin_cases i <;> rfl

theorem subst_mspT {b : Bool} (u v : (tacLang b).Term ℕ) (σ : ℕ → (tacLang b).Term ℕ) :
    (mspT u v).subst σ = mspT (u.subst σ) (v.subst σ) := by
  simp only [mspT_eq_func, Term.subst]; congr 1; funext i; fin_cases i <;> rfl

/-- Helper: any `BASIC` axiom instance `leF u u` is derivable in `T`. -/
theorem derives_leRefl (u : (tacLang T.hasCmod).Term ℕ) : Derives T [] [leF u u] := by
  have hmem : leF (varT 0) (varT 0) ∈ basicAxiomList T.hasCmod := by simp [basicAxiomList_eq_axioms]
  have h0 := Derives.basicAx (T := T) _ hmem (fun | 0 => u | k => varT k)
  simpa [subst_leF, Term.subst] using h0

/-- Helper: transitivity of `≤` in `T`. -/
theorem derives_leTrans {Γ Δ} (u v w : (tacLang T.hasCmod).Term ℕ)
    (h1 : Derives T Γ (leF u v :: Δ)) (h2 : Derives T Γ (leF v w :: Δ)) :
    Derives T Γ (leF u w :: Δ) := by
  have hmem : (leF (varT 0) (varT 1) ⊓ leF (varT 1) (varT 2)).imp (leF (varT 0) (varT 2)) ∈
      basicAxiomList T.hasCmod := by simp [basicAxiomList_eq_axioms]
  have h0 := Derives.basicAx (T := T) _ hmem (fun | 0 => u | 1 => v | 2 => w | k => varT k)
  have hax : Derives T [] [(leF u v ⊓ leF v w).imp (leF u w)] := by
    simpa [subst_imp, subst_inf, subst_leF, Term.subst] using h0
  exact Derives.mp (hax.weakL_subset (by simp) |>.weakR_subset (by simp)) (Derives.andR h1 h2)

/-- Helper: `term_subst_var` for any language. -/
theorem term_subst_var {L : FirstOrder.Language} (t : L.Term ℕ) : t.subst Term.var = t := by
  induction t with
  | var _ => rfl
  | func _ _ ih => simp only [Term.subst]; congr 1; funext i; exact ih i

/-- Helper: if `x ∉ t.varFinset`, then `substTerm1 x s t = t`. -/
theorem substTerm1_of_notMem {L : FirstOrder.Language} {x : ℕ} {s t : L.Term ℕ}
    (hx : x ∉ t.varFinset) : substTerm1 x s t = t := by
  rw [substTerm1_eq_subst, term_subst_congr (σ₂ := Term.var) fun y hy => by
    have hyx : y ≠ x := fun h => hx (h ▸ hy); simp [hyx], term_subst_var]

/-- Helper: if `x ∉ φ.freeVarFinset`, then `subst1 x s φ = φ`. -/
theorem subst1_of_notMem {L : FirstOrder.Language} {x : ℕ} {s : L.Term ℕ} {φ : L.Formula ℕ}
    (hx : x ∉ φ.freeVarFinset) : subst1 x s φ = φ := by
  rw [subst1, formula_subst_congr (σ₂ := Term.var) fun y hy => by
    have hyx : y ≠ x := fun h => hx (h ▸ hy); simp [hyx], formula_subst_var]

/-- Every function represented directly by a `tacLang T.hasCmod` term `τ` with variables `< p`
is `esb`-definable in `T`. -/
theorem esbDefinable_of_term {p : ℕ} {f : (Fin p → ℕ) → ℕ}
    (τ : (tacLang T.hasCmod).Term ℕ) (hτv : ∀ v ∈ τ.varFinset, v < p)
    (hτnat : ∀ x : Fin p → ℕ,
      let _ := tacNatStruct T.hasCmod nMod
      τ.realize (fun v => if h : v < p then x ⟨v, h⟩ else 0) = f x) :
    IsEsbDefinable T nMod f := by
  let A : (tacLang T.hasCmod).Formula ℕ := eqF (varT p) τ
  have hrel : ∀ (u : (tacLang T.hasCmod).Term ℕ),
      (u.relabel (Sum.inl : ℕ → ℕ ⊕ Fin 0)).varFinsetLeft ⊆ u.varFinset := by
    intro u
    induction u with
    | var z => simp [Term.relabel, Term.varFinsetLeft, Term.varFinset]
    | func g us ih =>
      intro z hz
      simp only [Term.relabel, Term.varFinsetLeft, Term.varFinset, Finset.mem_biUnion,
        Finset.mem_univ, true_and] at hz ⊢
      obtain ⟨i, hi⟩ := hz; exact ⟨i, ih i hi⟩
  have hAfv : ∀ v ∈ A.freeVarFinset, v ≤ p := fun v hv => by
    simp only [A, Term.equal, Term.bdEqual, BoundedFormula.freeVarFinset,
      Finset.mem_union] at hv
    rcases hv with h1 | h2
    · have := hrel (varT p) h1; simp [Term.varFinset] at this; omega
    · exact (hτv v (hrel τ h2)).le
  have hpτ : p ∉ τ.varFinset := fun h => by have := hτv p h; omega
  refine ⟨A, τ, .equal _ _, hAfv, hτv, ?_, ?_, ?_⟩
  · -- (i) `T ⊢ ∀ x̄, ∃ y ≤ τ, y = τ`
    refine derives_allVars p (Derives.exR p τ (leF (varT p) τ ⊓ A) ?_)
    have hsub : subst1 p τ (leF (varT p) τ ⊓ A) = (leF τ τ ⊓ eqF τ τ) := by
      change (leF (varT p) τ).subst _ ⊓ (eqF (varT p) τ).subst _ = _
      rw [subst_leF, subst_eqF]
      have hτs : τ.subst (fun y => if y = p then τ else Term.var y) = τ := substTerm1_of_notMem hpτ
      simp [Term.subst, hτs]
    rw [hsub]
    exact Derives.andR (derives_leRefl τ) (.eqRefl τ)
  · -- (ii) `T ⊢ ∀ x̄ ∀ y ∀ z, y = τ ∧ z = τ → y = z`
    refine derives_allVars p ?_
    have hbody : Derives T [] [(A ⊓ subst1 p (varT (p + 1)) A).imp (eqF (varT p) (varT (p +
      1)))] := by
      have hsub : subst1 p (varT (p + 1)) A = eqF (varT (p + 1)) τ := by
        change (eqF (varT p) τ).subst _ = _
        rw [subst_eqF]
        have hτs : τ.subst (fun y => if y = p then varT (p + 1) else Term.var y) = τ :=
          substTerm1_of_notMem hpτ
        simp [Term.subst, hτs]
      rw [hsub]
      refine .impR _ _ (Derives.andL ?_)
      have h1 : Derives T [eqF (varT p) τ, eqF (varT (p + 1)) τ] [eqF (varT p) τ] :=
        Derives.of_mem List.mem_cons_self List.mem_cons_self
      have h2 : Derives T [eqF (varT p) τ, eqF (varT (p + 1)) τ] [eqF τ (varT (p + 1))] :=
        (Derives.eqSymm (Γ := []) (Δ := []) (varT (p + 1)) τ).weakL_subset (by simp)
          |>.weakR_subset (by simp)
      exact Derives.eqTrans (varT p) τ (varT (p + 1)) h1 h2
    have hall1 : Derives T [] [allVar (p + 1)
        ((A ⊓ subst1 p (varT (p + 1)) A).imp (eqF (varT p) (varT (p + 1))))] := by
      have hself : subst1 (p + 1) (varT (p + 1))
          ((A ⊓ subst1 p (varT (p + 1)) A).imp (eqF (varT p) (varT (p + 1)))) =
          ((A ⊓ subst1 p (varT (p + 1)) A).imp (eqF (varT p) (varT (p + 1)))) := by
        have hfn : (fun y => if y = p + 1 then (Term.var (p + 1) : (tacLang T.hasCmod).Term ℕ)
            else Term.var y) = Term.var := by funext y; by_cases hy : y = p + 1 <;> simp [hy]
        change BoundedFormula.subst _ _ = _; rw [hfn, formula_subst_var]
      exact .allR (p + 1) (p + 1) _ (fun _ h => nomatch h) (fun _ h => nomatch h)
        (not_mem_freeVarFinset_allVar _ _) (by rwa [hself])
    have hself2 : subst1 p (varT p) (allVar (p + 1)
        ((A ⊓ subst1 p (varT (p + 1)) A).imp (eqF (varT p) (varT (p + 1))))) =
        allVar (p + 1) ((A ⊓ subst1 p (varT (p + 1)) A).imp (eqF (varT p) (varT (p + 1)))) := by
      have hfn : (fun y => if y =
        p then (Term.var p : (tacLang T.hasCmod).Term ℕ) else Term.var y) =
          Term.var := by funext y; by_cases hy : y = p <;> simp [hy]
      change BoundedFormula.subst _ _ = _; rw [hfn, formula_subst_var]
    exact .allR p p _ (fun _ h => nomatch h) (fun _ h => nomatch h)
      (not_mem_freeVarFinset_allVar _ _) (by rwa [hself2])
  · -- (iii) Standard `ℕ` satisfaction
    intro x
    let _ := tacNatStruct T.hasCmod nMod
    simp only [A, eqF_eq_equal, Formula.realize_equal, Term.realize_var]
    have hlt : ¬ p < p := Nat.lt_irrefl p
    simp only [hlt, ↓reduceDIte, ↓reduceIte]
    symm
    have hc : τ.realize (fun v => if h : v < p then x ⟨v, h⟩ else if v = p then f x else 0) =
        τ.realize (fun v => if h : v < p then x ⟨v, h⟩ else 0) :=
      term_realize_congr fun v hv => by have hvp := hτv v hv; simp [hvp]
    rw [hc, hτnat x]

/-- Every term `t` with variables `< q`, shifted to variables `base + i` (`i < q`), is provably
bounded in `T` by a monotone bounding term `M` with variables `< p`, given `varT (base + i) ≤ s i`
and a constant bound on `cmod` when `T.hasCmod = true`. -/
theorem term_mono_bound {p q : ℕ} (base : ℕ)
    (hcmodBound : ∀ (hb : T.hasCmod = true), ∃ B : (tacLang T.hasCmod).Term ℕ, B.varFinset = ∅ ∧
      ∀ u : (tacLang T.hasCmod).Term ℕ, Derives T [] [leF (Term.func (TacFunc.cmod hb) ![u]) B])
    (s : Fin q → (tacLang T.hasCmod).Term ℕ) (hsv : ∀ i, ∀ v ∈ (s i).varFinset, v < p)
    (t : (tacLang T.hasCmod).Term ℕ) (htv : ∀ v ∈ t.varFinset, v < q) :
    ∃ M : (tacLang T.hasCmod).Term ℕ, (∀ v ∈ M.varFinset, v < p) ∧
      Derives T (List.ofFn fun i : Fin q => leF (varT (base + i.val)) (s i))
        [leF (t.subst fun v => varT (base + v)) M] := by
  let Γ := List.ofFn fun i : Fin q => leF (varT (base + i.val)) (s i)
  have hbasic : ∀ φ ∈ basicAxiomList T.hasCmod, ∀ σ, Derives T Γ [φ.subst σ] := fun φ hφ σ =>
    (Derives.basicAx φ hφ σ).weakL_subset (by simp)
  induction t with
  | var v =>
    have hv : v < q := htv v (by simp [Term.varFinset])
    refine ⟨s ⟨v, hv⟩, hsv ⟨v, hv⟩, Derives.of_mem ?_ List.mem_cons_self⟩
    rw [List.mem_ofFn]; exact ⟨⟨v, hv⟩, rfl⟩
  | func f ts ih =>
    have hti : ∀ i, ∀ v ∈ (ts i).varFinset, v < q := fun i v hv =>
      htv v (by
        simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]
        exact ⟨i, hv⟩)
    let ts' : Fin _ → (tacLang T.hasCmod).Term ℕ := fun i => (ts i).subst fun v => varT (base + v)
    change ∃ M, (∀ v ∈ M.varFinset, v < p) ∧ Derives T Γ [leF (Term.func f ts') M]
    cases f with
    | zero =>
      have h0 : Term.func TacFunc.zero ts' = zeroT := by
        congr 1; funext i; exact Fin.elim0 i
      rw [h0]
      exact ⟨zeroT, fun _ h => by simp [Term.varFinset] at h,
        (derives_leRefl zeroT).weakL_subset (by simp)⟩
    | one =>
      have h1 : Term.func TacFunc.one ts' = oneT := by
        congr 1; funext i; exact Fin.elim0 i
      rw [h1]
      exact ⟨oneT, fun _ h => by simp [Term.varFinset] at h,
        (derives_leRefl oneT).weakL_subset (by simp)⟩
    | len =>
      obtain ⟨M₀, hM₀v, hM₀⟩ := ih 0 (hti 0)
      refine ⟨lenT M₀, fun v hv => hM₀v v (by simpa [lenT_eq_func, Term.varFinset] using hv), ?_⟩
      have hmem : (leF (varT 0) (varT 1)).imp (leF (lenT (varT 0)) (lenT (varT 1))) ∈
          basicAxiomList T.hasCmod := by simp [basicAxiomList_eq_axioms]
      have hax : Derives T Γ [(leF (ts' 0) M₀).imp (leF (lenT (ts' 0)) (lenT M₀))] := by
        have h0 := hbasic _ hmem (fun | 0 => ts' 0 | 1 => M₀ | k => varT k)
        simp only [subst_imp, subst_leF, subst_lenT, subst_varT] at h0; exact h0
      have hvec : (Term.func TacFunc.len ts') = lenT (ts' 0) := by
        congr 1; funext i; fin_cases i; rfl
      rw [hvec]; exact Derives.mp hax hM₀
    | div2 =>
      obtain ⟨M₀, hM₀v, hM₀⟩ := ih 0 (hti 0)
      refine ⟨M₀, hM₀v, ?_⟩
      have hmem : leF (div2T (varT 0)) (varT 0) ∈ basicAxiomList T.hasCmod := by
        simp [basicAxiomList_eq_axioms]
      have hax : Derives T Γ [leF (div2T (ts' 0)) (ts' 0)] := by
        have h0 := hbasic _ hmem (fun | 0 => ts' 0 | k => varT k)
        simp only [subst_leF, subst_div2T, subst_varT] at h0; exact h0
      have hvec : (Term.func TacFunc.div2 ts') = div2T (ts' 0) := by
        congr 1; funext i; fin_cases i; rfl
      rw [hvec]; exact derives_leTrans _ _ _ hax hM₀
    | cmod hb =>
      obtain ⟨B, hBv, hBd⟩ := hcmodBound hb
      have hvec : Term.func (TacFunc.cmod hb) ts' = Term.func (TacFunc.cmod hb) ![ts' 0] := by
        congr 1; funext i; fin_cases i; rfl
      rw [hvec]
      exact ⟨B, fun v hv => by simp [hBv] at hv, (hBd (ts' 0)).weakL_subset (by simp)⟩
    | add =>
      obtain ⟨M₀, hM₀v, hM₀⟩ := ih 0 (hti 0)
      obtain ⟨M₁, hM₁v, hM₁⟩ := ih 1 (hti 1)
      have hMaddv : ∀ v ∈ (addT M₀ M₁).varFinset, v < p := fun v hv => by
        simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and] at hv
        obtain ⟨k, hk⟩ := hv; fin_cases k
        · exact hM₀v v hk
        · exact hM₁v v hk
      refine ⟨addT M₀ M₁, hMaddv, ?_⟩
      have hmem25 : (leF (addT (varT 0) (varT 1)) (addT (varT 0) (varT 2))).iff
          (leF (varT 1) (varT 2)) ∈ basicAxiomList T.hasCmod := by simp [basicAxiomList_eq_axioms]
      have hmem21 : eqF (addT (varT 0) (varT 1)) (addT (varT 1) (varT 0)) ∈
          basicAxiomList T.hasCmod := by simp [basicAxiomList_eq_axioms]
      have haddL : ∀ u v w : (tacLang T.hasCmod).Term ℕ,
          Derives T Γ [leF v w] → Derives T Γ [leF (addT u v) (addT u w)] := fun u v w hvw => by
        have h25 : Derives T Γ [(leF (addT u v) (addT u w)).iff (leF v w)] := by
          have h0 := hbasic _ hmem25 (fun | 0 => u | 1 => v | 2 => w | k => varT k)
          simp only [subst_iff, subst_leF, subst_addT, subst_varT] at h0; exact h0
        exact .cut ((leF (addT u v) (addT u w)).iff (leF v w)) (h25.weakR_subset (by simp))
          (Derives.iffL2 (hvw.weakR_subset (by simp))
            (Derives.of_mem List.mem_cons_self List.mem_cons_self))
      have hstep1 : Derives T Γ [leF (addT (ts' 1) (ts' 0)) (addT (ts' 1) M₀)] := haddL _ _ _ hM₀
      have hcomm1 : Derives T Γ [eqF (addT (ts' 1) (ts' 0)) (addT (ts' 0) (ts' 1))] := by
        have h0 := hbasic _ hmem21 (fun | 0 => ts' 1 | 1 => ts' 0 | k => varT k)
        simp only [subst_eqF, subst_addT, subst_varT] at h0; exact h0
      have hcomm2 : Derives T Γ [eqF (addT (ts' 1) M₀) (addT M₀ (ts' 1))] := by
        have h0 := hbasic _ hmem21 (fun | 0 => ts' 1 | 1 => M₀ | k => varT k)
        simp only [subst_eqF, subst_addT, subst_varT] at h0; exact h0
      let w := max ((ts' 0).varFinset.sup id + 1)
        (max ((ts' 1).varFinset.sup id + 1) (M₀.varFinset.sup id + 1))
      have hw0 : w ∉ (ts' 0).varFinset := fun h => by
        have := Finset.le_sup (f := id) h; dsimp only [id] at this; omega
      have hw1 : w ∉ (ts' 1).varFinset := fun h => by
        have := Finset.le_sup (f := id) h; dsimp only [id] at this; omega
      have hwM : w ∉ M₀.varFinset := fun h => by
        have := Finset.le_sup (f := id) h; dsimp only [id] at this; omega
      have hstep1' : Derives T Γ [leF (addT (ts' 0) (ts' 1)) (addT (ts' 1) M₀)] := by
        have hsub : ∀ u, subst1 w u (leF (varT w) (addT (ts' 1) M₀)) = leF u (addT (ts' 1) M₀) := by
          intro u; change (leF (varT w) (addT (ts' 1) M₀)).subst _ = _
          rw [subst_leF]
          have hno : w ∉ (addT (ts' 1) M₀).varFinset := fun h => by
            simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and] at h
            obtain ⟨k, hk⟩ := h; fin_cases k
            · exact hw1 hk
            · exact hwM hk
          have hadd : (addT (ts' 1) M₀).subst (fun y => if y = w then u else Term.var y) =
              addT (ts' 1) M₀ := substTerm1_of_notMem hno
          rw [hadd]; simp [Term.subst]
        have hrw := Derives.eqRewriteR w _ _ (leF (varT w) (addT (ts' 1) M₀)) hcomm1
          (by rwa [hsub])
        rwa [hsub] at hrw
      have hstep1'' : Derives T Γ [leF (addT (ts' 0) (ts' 1)) (addT M₀ (ts' 1))] := by
        have hsub : ∀ u, subst1 w u (leF (addT (ts' 0) (ts' 1)) (varT w)) =
            leF (addT (ts' 0) (ts' 1)) u := by
          intro u; change (leF (addT (ts' 0) (ts' 1)) (varT w)).subst _ = _
          rw [subst_leF]
          have hno : w ∉ (addT (ts' 0) (ts' 1)).varFinset := fun h => by
            simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and] at h
            obtain ⟨k, hk⟩ := h; fin_cases k
            · exact hw0 hk
            · exact hw1 hk
          have hadd : (addT (ts' 0) (ts' 1)).subst (fun y => if y = w then u else Term.var y) =
              addT (ts' 0) (ts' 1) := substTerm1_of_notMem hno
          rw [hadd]; simp [Term.subst]
        have hrw := Derives.eqRewriteR w _ _ (leF (addT (ts' 0) (ts' 1)) (varT w)) hcomm2
          (by rwa [hsub])
        rwa [hsub] at hrw
      have hstep2 : Derives T Γ [leF (addT M₀ (ts' 1)) (addT M₀ M₁)] := haddL _ _ _ hM₁
      have hvec : (Term.func TacFunc.add ts') = addT (ts' 0) (ts' 1) := by
        congr 1; funext i; fin_cases i <;> rfl
      rw [hvec]; exact derives_leTrans _ _ _ hstep1'' hstep2
    | sub =>
      obtain ⟨M₀, hM₀v, hM₀⟩ := ih 0 (hti 0)
      refine ⟨M₀, hM₀v, ?_⟩
      have hmem : leF (subT (varT 0) (varT 1)) (varT 0) ∈ basicAxiomList T.hasCmod := by
        simp [basicAxiomList_eq_axioms]
      have hax : Derives T Γ [leF (subT (ts' 0) (ts' 1)) (ts' 0)] := by
        have h0 := hbasic _ hmem (fun | 0 => ts' 0 | 1 => ts' 1 | k => varT k)
        simp only [subst_leF, subst_subT, subst_varT] at h0; exact h0
      have hvec : (Term.func TacFunc.sub ts') = subT (ts' 0) (ts' 1) := by
        congr 1; funext i; fin_cases i <;> rfl
      rw [hvec]; exact derives_leTrans _ _ _ hax hM₀
    | smash =>
      obtain ⟨M₀, hM₀v, hM₀⟩ := ih 0 (hti 0)
      obtain ⟨M₁, hM₁v, hM₁⟩ := ih 1 (hti 1)
      have hMv : ∀ v ∈ (smashT M₀ M₁).varFinset, v < p := fun v hv => by
        simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and] at hv
        obtain ⟨k, hk⟩ := hv; fin_cases k
        · exact hM₀v v hk
        · exact hM₁v v hk
      refine ⟨smashT M₀ M₁, hMv, ?_⟩
      have hmem12 : (leF (varT 0) (varT 1)).imp (leF (lenT (varT 0)) (lenT (varT 1))) ∈
          basicAxiomList T.hasCmod := by simp [basicAxiomList_eq_axioms]
      have hlen0 : Derives T Γ [leF (lenT (ts' 0)) (lenT M₀)] :=
        Derives.mp (by
          have h0 := hbasic _ hmem12 (fun | 0 => ts' 0 | 1 => M₀ | k => varT k)
          simp only [subst_imp, subst_leF, subst_lenT, subst_varT] at h0; exact h0) hM₀
      have hlen1 : Derives T Γ [leF (lenT (ts' 1)) (lenT M₁)] :=
        Derives.mp (by
          have h0 := hbasic _ hmem12 (fun | 0 => ts' 1 | 1 => M₁ | k => varT k)
          simp only [subst_imp, subst_leF, subst_lenT, subst_varT] at h0; exact h0) hM₁
      have hmems : (leF (lenT (varT 0)) (lenT (varT 2)) ⊓ leF (lenT (varT 1)) (lenT (varT 3))).imp
          (leF (smashT (varT 0) (varT 1)) (smashT (varT 2) (varT 3))) ∈
          basicAxiomList T.hasCmod := by simp [basicAxiomList_eq_axioms]
      have hax : Derives T Γ [(leF (lenT (ts' 0)) (lenT M₀) ⊓ leF (lenT (ts' 1)) (lenT M₁)).imp
          (leF (smashT (ts' 0) (ts' 1)) (smashT M₀ M₁))] := by
        have h0 := hbasic _ hmems (fun | 0 => ts' 0 | 1 => ts' 1 | 2 => M₀ | 3 => M₁ | k => varT k)
        simp only [subst_imp, subst_inf, subst_leF, subst_lenT, subst_smashT, subst_varT] at h0
        exact h0
      have hvec : (Term.func TacFunc.smash ts') = smashT (ts' 0) (ts' 1) := by
        congr 1; funext i; fin_cases i <;> rfl
      rw [hvec]; exact Derives.mp hax (Derives.andR hlen0 hlen1)
    | pad =>
      obtain ⟨M₀, hM₀v, hM₀⟩ := ih 0 (hti 0)
      obtain ⟨M₁, hM₁v, hM₁⟩ := ih 1 (hti 1)
      have hMv : ∀ v ∈ (padT M₀ M₁).varFinset, v < p := fun v hv => by
        simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and] at hv
        obtain ⟨k, hk⟩ := hv; fin_cases k
        · exact hM₀v v hk
        · exact hM₁v v hk
      refine ⟨padT M₀ M₁, hMv, ?_⟩
      have hmem12 : (leF (varT 0) (varT 1)).imp (leF (lenT (varT 0)) (lenT (varT 1))) ∈
          basicAxiomList T.hasCmod := by simp [basicAxiomList_eq_axioms]
      have hlen1 : Derives T Γ [leF (lenT (ts' 1)) (lenT M₁)] :=
        Derives.mp (by
          have h0 := hbasic _ hmem12 (fun | 0 => ts' 1 | 1 => M₁ | k => varT k)
          simp only [subst_imp, subst_leF, subst_lenT, subst_varT] at h0; exact h0) hM₁
      have hmemp : (leF (varT 0) (varT 1) ⊓ leF (lenT (varT 2)) (lenT (varT 3))).imp
          (leF (padT (varT 0) (varT 2)) (padT (varT 1) (varT 3))) ∈
          basicAxiomList T.hasCmod := by simp [basicAxiomList_eq_axioms]
      have hax : Derives T Γ [(leF (ts' 0) M₀ ⊓ leF (lenT (ts' 1)) (lenT M₁)).imp
          (leF (padT (ts' 0) (ts' 1)) (padT M₀ M₁))] := by
        have h0 := hbasic _ hmemp (fun | 0 => ts' 0 | 1 => M₀ | 2 => ts' 1 | 3 => M₁ | k => varT k)
        simp only [subst_imp, subst_inf, subst_leF, subst_lenT, subst_padT, subst_varT] at h0
        exact h0
      have hvec : (Term.func TacFunc.pad ts') = padT (ts' 0) (ts' 1) := by
        congr 1; funext i; fin_cases i <;> rfl
      rw [hvec]; exact Derives.mp hax (Derives.andR hM₀ hlen1)
    | msp =>
      obtain ⟨M₀, hM₀v, hM₀⟩ := ih 0 (hti 0)
      refine ⟨M₀, hM₀v, ?_⟩
      have hmem : leF (mspT (varT 0) (varT 1)) (varT 0) ∈ basicAxiomList T.hasCmod := by
        simp [basicAxiomList_eq_axioms]
      have hax : Derives T Γ [leF (mspT (ts' 0) (ts' 1)) (ts' 0)] := by
        have h0 := hbasic _ hmem (fun | 0 => ts' 0 | 1 => ts' 1 | k => varT k)
        simp only [subst_leF, subst_mspT, subst_varT] at h0; exact h0
      have hvec : (Term.func TacFunc.msp ts') = mspT (ts' 0) (ts' 1) := by
        congr 1; funext i; fin_cases i <;> rfl
      rw [hvec]; exact derives_leTrans _ _ _ hax hM₀

/-- Helper: extract `T ⊢ bdExUnique x t A` from the two defining derivations of `IsEsbDefinable`. -/
theorem derives_bdExUnique_of_esbDefinable {p : ℕ}
    {A : (tacLang T.hasCmod).Formula ℕ} {t : (tacLang T.hasCmod).Term ℕ}
    (hAfv : ∀ v ∈ A.freeVarFinset, v ≤ p) (htfv : ∀ v ∈ t.varFinset, v < p)
    (hex : Derives T [] [allVars p (bdEx p t A)])
    (huniq : Derives T [] [allVars p (allVar p (allVar (p + 1)
      ((A ⊓ subst1 p (varT (p + 1)) A).imp (eqF (varT p) (varT (p + 1))))))]) :
    Derives T [] [bdExUnique p t A] := by
  have hex0 : Derives T [] [bdEx p t A] := by
    have h := derives_elim_allVars hex (fun i : Fin p => varT i.val)
    have hfn : (fun v => if hv : v < p then (varT (⟨v,
      hv⟩ : Fin p).val : (tacLang T.hasCmod).Term ℕ)
        else varT v) = Term.var := by funext v; by_cases hv : v < p <;> simp [hv]
    simpa [hfn, formula_subst_var] using h
  have hu0 : Derives T [] [allVar p (allVar (p + 1)
      ((A ⊓ subst1 p (varT (p + 1)) A).imp (eqF (varT p) (varT (p + 1)))))] := by
    have h := derives_elim_allVars huniq (fun i : Fin p => varT i.val)
    have hfn : (fun v => if hv : v < p then (varT (⟨v,
      hv⟩ : Fin p).val : (tacLang T.hasCmod).Term ℕ)
        else varT v) = Term.var := by funext v; by_cases hv : v < p <;> simp [hv]
    simpa [hfn, formula_subst_var] using h
  -- Instantiate `allVar p` with `varT p` and `allVar (p + 1)` with `varT z` (`z = freshVar p t A`).
  let z := freshVar p t A
  have hzp : z ≠ p := (freshVar_gt_var p t A).ne'
  have hzA : z ∉ A.freeVarFinset := freshVar_not_mem_formula p t A
  have hp1_notA : p + 1 ∉ A.freeVarFinset := fun h => by have := hAfv (p + 1) h; omega
  have hu_step1 : Derives T [] [allVar (p + 1)
      ((A ⊓ subst1 p (varT (p + 1)) A).imp (eqF (varT p) (varT (p + 1))))] := by
    have hself : subst1 p (varT p) (allVar (p + 1)
        ((A ⊓ subst1 p (varT (p + 1)) A).imp (eqF (varT p) (varT (p + 1))))) =
        allVar (p + 1) ((A ⊓ subst1 p (varT (p + 1)) A).imp (eqF (varT p) (varT (p + 1)))) := by
      have hfn : (fun y => if y =
        p then (Term.var p : (tacLang T.hasCmod).Term ℕ) else Term.var y) =
          Term.var := by funext y; by_cases hy : y = p <;> simp [hy]
      change BoundedFormula.subst _ _ = _; rw [hfn, formula_subst_var]
    exact .cut (allVar p (allVar (p + 1)
        ((A ⊓ subst1 p (varT (p + 1)) A).imp (eqF (varT p) (varT (p + 1))))))
      (hu0.weakR_subset (by simp)) (.allL p (varT p) _ (by rw [hself]; exact .id _))
  have hu_inst : Derives T [] [(A ⊓ subst1 p (varT z) A).imp (eqF (varT p) (varT z))] := by
    have hsub : subst1 (p + 1) (varT z)
        ((A ⊓ subst1 p (varT (p + 1)) A).imp (eqF (varT p) (varT (p + 1)))) =
        (A ⊓ subst1 p (varT z) A).imp (eqF (varT p) (varT z)) := by
      change (subst1 (p + 1) (varT z) A ⊓ subst1 (p + 1) (varT z) (subst1 p (varT (p + 1)) A)).imp
        (subst1 (p + 1) (varT z) (eqF (varT p) (varT (p + 1)))) = _
      have h1 : subst1 (p + 1) (varT z) A = A := subst1_of_notMem hp1_notA
      have h2 : subst1 (p + 1) (varT z) (subst1 p (varT (p + 1)) A) = subst1 p (varT z) A := by
        simp only [subst1, formula_subst_subst]
        refine formula_subst_congr fun y hy => ?_
        by_cases hyp : y = p
        · subst hyp; simp [Term.subst]
        · have hyp1 : y ≠ p + 1 := fun h => hp1_notA (h ▸ hy)
          simp [hyp, Term.subst, hyp1]
      have h3 : subst1 (p + 1) (varT (b := T.hasCmod) z) (eqF (varT p) (varT (p + 1))) =
          eqF (varT p) (varT z) := by
        change (eqF (varT p) (varT (p + 1))).subst _ = _
        rw [subst_eqF]; simp
      rw [h1, h2, h3]
    exact .cut (allVar (p + 1) ((A ⊓ subst1 p (varT (p + 1)) A).imp (eqF (varT p) (varT (p + 1)))))
      (hu_step1.weakR_subset (by simp))
      (.allL (p + 1) (varT z) _ (by rw [hsub]; exact .id _))
  have hu_bd : Derives T [] [(((leF (varT p) t ⊓ A) ⊓
      (leF (varT z) t ⊓ subst1 p (varT z) A)).imp (eqF (varT p) (varT z)))] := by
    refine .impR _ _ (Derives.andL (Derives.andL ?_))
    have hperm : [leF (varT z) t ⊓ subst1 p (varT z) A, leF (varT p) t, A].Perm
        [leF (varT p) t, A, leF (varT z) t ⊓ subst1 p (varT z) A] :=
      (List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.swap _ _ _))
    refine .permL hperm (Derives.andL ?_)
    exact Derives.mp (hu_inst.weakL_subset (by simp))
      (Derives.andR (Derives.of_mem (by simp) List.mem_cons_self)
        (Derives.of_mem (by simp) List.mem_cons_self))
  have hall_z : Derives T [] [allVar z (((leF (varT p) t ⊓ A) ⊓
      (leF (varT z) t ⊓ subst1 p (varT z) A)).imp (eqF (varT p) (varT z)))] := by
    have hself : subst1 z (varT z) (((leF (varT p) t ⊓ A) ⊓
        (leF (varT z) t ⊓ subst1 p (varT z) A)).imp (eqF (varT p) (varT z))) =
        (((leF (varT p) t ⊓ A) ⊓
        (leF (varT z) t ⊓ subst1 p (varT z) A)).imp (eqF (varT p) (varT z))) := by
      have hfn : (fun y => if y =
        z then (Term.var z : (tacLang T.hasCmod).Term ℕ) else Term.var y) =
          Term.var := by funext y; by_cases hy : y = z <;> simp [hy]
      change BoundedFormula.subst _ _ = _; rw [hfn, formula_subst_var]
    exact .allR z z _ (fun _ h => nomatch h) (fun _ h => nomatch h)
      (not_mem_freeVarFinset_allVar _ _) (by rwa [hself])
  have hall_pz : Derives T [] [allVar p (allVar z (((leF (varT p) t ⊓ A) ⊓
      (leF (varT z) t ⊓ subst1 p (varT z) A)).imp (eqF (varT p) (varT z))))] := by
    have hself : subst1 p (varT p) (allVar z (((leF (varT p) t ⊓ A) ⊓
        (leF (varT z) t ⊓ subst1 p (varT z) A)).imp (eqF (varT p) (varT z)))) =
        allVar z (((leF (varT p) t ⊓ A) ⊓
        (leF (varT z) t ⊓ subst1 p (varT z) A)).imp (eqF (varT p) (varT z))) := by
      have hfn : (fun y => if y =
        p then (Term.var p : (tacLang T.hasCmod).Term ℕ) else Term.var y) =
          Term.var := by funext y; by_cases hy : y = p <;> simp [hy]
      change BoundedFormula.subst _ _ = _; rw [hfn, formula_subst_var]
    exact .allR p p _ (fun _ h => nomatch h) (fun _ h => nomatch h)
      (not_mem_freeVarFinset_allVar _ _) (by rwa [hself])
  exact Derives.andR hex0 hall_pz

end GeneralClosures

end

end Papers.arxiv_2605_23805
