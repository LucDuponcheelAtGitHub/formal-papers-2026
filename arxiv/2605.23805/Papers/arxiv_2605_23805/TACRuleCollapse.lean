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

public import Papers.arxiv_2605_23805.CircuitBounds
public import Papers.arxiv_2605_23805.TACn
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Collapse of `TAC⁰[n]` into `TAC⁰`, Soundness, and Refutations (`arXiv:2605.23805`, §4.3)

This module proves that the rule-extended theory `TAC⁰[n] = TAC⁰ + n-PIND` (`ArXiv_ICALP.tex:3009`)
collapses syntactically into `TAC⁰` for every `n : ℕ` (`tac0Rule_derives_iff_tac0_derives`,
`tac0Rule_esb_iff_tac0_esb`), because `C(x) := ⋁_{i < n} B(x, i)` is already `esb` in `TAC⁰` and
satisfies `esb-PIND` once `A(a, b, z)` is projected away.

From this collapse and Razborov–Smolensky (`cmodn_not_inFAC0`), we establish:
* `lemma_witness` (`witness`, `ArXiv_ICALP.tex:3078`): every function `esb`-definable in `TAC⁰[n]`
  lies in `FAC⁰[n]` (in fact in `FAC⁰`).
* `not_completeness` (refutation of Theorem `completeness`, `ArXiv_ICALP.tex:3017-3019`):
  for every `n > 1`, `TAC⁰[n]` does NOT `esb`-define all of `FAC⁰[n]` (`cmodn n` is a witness).
* `not_precompleteness` (refutation of Lemma `precompleteness`, `ArXiv_ICALP.tex:3290-3292`):
  for every `n > 1`, `esb`-definability in `TAC⁰[n]` is NOT closed under `ℓ-nODE`.
* `tac0Rule_nonvacuous`: unconditional consistency and non-vacuity witnesses on standard Lean
  axioms.
* Compiling witnesses for source-paper typographical notes documented in `README.md`.
-/

namespace Papers.arxiv_2605_23805

open FirstOrder FirstOrder.Language

private theorem cut1_rc {T : TheorySpec} {Γ Δ : List ((tacLang T.hasCmod).Formula ℕ)}
    (φ : (tacLang T.hasCmod).Formula ℕ) (h1 : Derives T Γ [φ]) (h2 : Derives T (φ :: Γ) Δ) :
    Derives T Γ Δ :=
  .cut φ (h1.weakR_subset (by simp)) h2

private theorem subst_imp_rc {b : Bool} (φ ψ : (tacLang b).Formula ℕ)
    (σ : ℕ → (tacLang b).Term ℕ) : (φ.imp ψ).subst σ = (φ.subst σ).imp (ψ.subst σ) := rfl

private theorem subst_not_rc {b : Bool} (φ : (tacLang b).Formula ℕ)
    (σ : ℕ → (tacLang b).Term ℕ) : φ.not.subst σ = (φ.subst σ).not := rfl

private theorem subst_inf_rc {b : Bool} (φ ψ : (tacLang b).Formula ℕ)
    (σ : ℕ → (tacLang b).Term ℕ) : (φ ⊓ ψ).subst σ = φ.subst σ ⊓ ψ.subst σ := rfl

private theorem subst_sup_rc {b : Bool} (φ ψ : (tacLang b).Formula ℕ)
    (σ : ℕ → (tacLang b).Term ℕ) : (φ ⊔ ψ).subst σ = φ.subst σ ⊔ ψ.subst σ := rfl

private theorem subst_iff_rc {b : Bool} (φ ψ : (tacLang b).Formula ℕ)
    (σ : ℕ → (tacLang b).Term ℕ) : (φ.iff ψ).subst σ = (φ.subst σ).iff (ψ.subst σ) := rfl

private theorem subst_neF_rc {b : Bool} (t u : (tacLang b).Term ℕ)
    (σ : ℕ → (tacLang b).Term ℕ) : (neF t u).subst σ = neF (t.subst σ) (u.subst σ) := by
  change (eqF t u).not.subst σ = _; rw [subst_not_rc, subst_eqF]

private theorem subst_varT_rc {b : Bool} (k : ℕ) (σ : ℕ → (tacLang b).Term ℕ) :
    (varT k : (tacLang b).Term ℕ).subst σ = σ k := rfl

private theorem subst_zeroT_rc {b : Bool} (σ : ℕ → (tacLang b).Term ℕ) :
    (zeroT : (tacLang b).Term ℕ).subst σ = zeroT := by
  simp only [zeroT, Term.subst]; congr 1; funext i; exact Fin.elim0 i

private theorem subst_oneT_rc {b : Bool} (σ : ℕ → (tacLang b).Term ℕ) :
    (oneT : (tacLang b).Term ℕ).subst σ = oneT := by
  simp only [oneT, Term.subst]; congr 1; funext i; exact Fin.elim0 i

private theorem subst_addT_rc {b : Bool} (t u : (tacLang b).Term ℕ) (σ : ℕ → (tacLang b).Term ℕ) :
    (addT t u).subst σ = addT (t.subst σ) (u.subst σ) := by
  simp only [addT_eq_func, Term.subst]; congr 1; funext i; fin_cases i <;> rfl

private theorem term_relabel_inl_fv_rc {b : Bool} (t : (tacLang b).Term ℕ) :
    (t.relabel (Sum.inl : ℕ → ℕ ⊕ Fin 0)).varFinsetLeft ⊆ t.varFinset := by
  induction t with
  | var x => simp [Term.relabel, Term.varFinsetLeft, Term.varFinset]
  | func f ts ih =>
    intro x hx
    simp only [Term.relabel, Term.varFinsetLeft, Term.varFinset, Finset.mem_biUnion,
      Finset.mem_univ, true_and] at hx ⊢
    obtain ⟨i, hi⟩ := hx; exact ⟨i, ih i hi⟩

private theorem fv_not_rc {b : Bool} (φ : (tacLang b).Formula ℕ) :
    φ.not.freeVarFinset = φ.freeVarFinset := by
  change (φ.imp ⊥).freeVarFinset = _
  simp [BoundedFormula.freeVarFinset]

private theorem fv_imp_rc {b : Bool} (φ ψ : (tacLang b).Formula ℕ) :
    (φ.imp ψ).freeVarFinset = φ.freeVarFinset ∪ ψ.freeVarFinset := rfl

private theorem fv_inf_rc {b : Bool} (φ ψ : (tacLang b).Formula ℕ) :
    (φ ⊓ ψ).freeVarFinset = φ.freeVarFinset ∪ ψ.freeVarFinset := by
  change (φ.imp ψ.not).not.freeVarFinset = _
  rw [fv_not_rc, fv_imp_rc, fv_not_rc]

private theorem fv_sup_rc {b : Bool} (φ ψ : (tacLang b).Formula ℕ) :
    (φ ⊔ ψ).freeVarFinset = φ.freeVarFinset ∪ ψ.freeVarFinset := by
  change (φ.not.imp ψ).freeVarFinset = _
  rw [fv_imp_rc, fv_not_rc]

private theorem fv_leF_rc {b : Bool} (t u : (tacLang b).Term ℕ) :
    (leF t u).freeVarFinset ⊆ t.varFinset ∪ u.varFinset := by
  intro v hv
  simp only [leF_eq_rel, Relations.formula, Relations.boundedFormula, BoundedFormula.freeVarFinset,
    Finset.mem_biUnion, Finset.mem_univ, true_and] at hv
  obtain ⟨i, hi⟩ := hv; rw [Finset.mem_union]
  fin_cases i
  · exact Or.inl (term_relabel_inl_fv_rc t hi)
  · exact Or.inr (term_relabel_inl_fv_rc u hi)

private theorem fv_eqF_rc {b : Bool} (t u : (tacLang b).Term ℕ) :
    (eqF t u).freeVarFinset ⊆ t.varFinset ∪ u.varFinset := by
  intro v hv
  simp only [eqF_eq_equal, Term.equal, Term.bdEqual, BoundedFormula.freeVarFinset,
    Finset.mem_union] at hv
  rw [Finset.mem_union]
  rcases hv with h1 | h2
  · exact Or.inl (term_relabel_inl_fv_rc t h1)
  · exact Or.inr (term_relabel_inl_fv_rc u h2)

private theorem fv_neF_rc {b : Bool} (t u : (tacLang b).Term ℕ) :
    (neF t u).freeVarFinset ⊆ t.varFinset ∪ u.varFinset := by
  change (eqF t u).not.freeVarFinset ⊆ _; rw [fv_not_rc]; exact fv_eqF_rc t u

private theorem fv_ltF_rc {b : Bool} (t u : (tacLang b).Term ℕ) :
    (ltF t u).freeVarFinset ⊆ t.varFinset ∪ u.varFinset := by
  change (leF t u ⊓ neF t u).freeVarFinset ⊆ _; rw [fv_inf_rc]
  exact Finset.union_subset (fv_leF_rc t u) (fv_neF_rc t u)

public section

/-! ### Numeral order and finite-disjunction helpers in `TAC⁰` -/

private theorem derives_numeral_le_rule {T : TheorySpec} {k m : ℕ} (hkm : k ≤ m) :
    Derives T [] [leF (numeral k) (numeral m)] := by
  induction m with
  | zero =>
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hkm
    subst hk0; exact derives_leRefl zeroT
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le hkm with rfl | hlt
    · exact derives_leRefl (numeral (m + 1))
    · have ih' := ih (Nat.le_of_lt_succ hlt)
      cases m with
      | zero =>
        have hk0 : k = 0 := by omega
        subst hk0
        have hmem0 : leF zeroT (varT 0) ∈ basicAxiomList T.hasCmod := by
          simp [basicAxiomList_eq_axioms]
        have h0 := Derives.basicAx (T := T) _ hmem0 (fun | 0 => oneT | k' => varT k')
        simp only [subst_leF, subst_zeroT_rc, subst_varT_rc] at h0
        exact h0
      | succ m =>
        have hmem1 : (leF (varT 0) (varT 1)).imp (leF (varT 0) (addT (varT 1) oneT)) ∈
            basicAxiomList T.hasCmod := by simp [basicAxiomList_eq_axioms]
        have h1 : Derives T [] [(leF (numeral k) (numeral (m + 1))).imp
            (leF (numeral k) (addT (numeral (m + 1)) oneT))] := by
          have h0 := Derives.basicAx (T := T) _ hmem1
            (fun | 0 => numeral k | 1 => numeral (m + 1) | k' => varT k')
          simp only [subst_imp_rc, subst_leF, subst_addT_rc, subst_oneT_rc, subst_varT_rc] at h0
          exact h0
        exact Derives.mp h1 ih'

private theorem derives_numeral_add_one_rule {T : TheorySpec} (k : ℕ) :
    Derives T [] [eqF (addT (numeral k) oneT) (numeral (k + 1))] := by
  cases k with
  | zero =>
    have hmem21 : eqF (addT (varT 0) (varT 1)) (addT (varT 1) (varT 0)) ∈
        basicAxiomList T.hasCmod := by simp [basicAxiomList_eq_axioms]
    have hmem22 : eqF (addT (varT 0) zeroT) (varT 0) ∈ basicAxiomList T.hasCmod := by
      simp [basicAxiomList_eq_axioms]
    have hcomm : Derives T [] [eqF (addT zeroT oneT) (addT oneT zeroT)] := by
      have h0 := Derives.basicAx (T := T) _ hmem21 (fun | 0 => zeroT | 1 => oneT | k' => varT k')
      simp only [subst_eqF, subst_addT_rc, subst_varT_rc] at h0; exact h0
    have hadd0 : Derives T [] [eqF (addT oneT zeroT) oneT] := by
      have h0 := Derives.basicAx (T := T) _ hmem22 (fun | 0 => oneT | k' => varT k')
      simp only [subst_eqF, subst_addT_rc, subst_zeroT_rc, subst_varT_rc] at h0; exact h0
    exact Derives.eqTrans _ _ _ hcomm hadd0
  | succ k => exact .eqRefl _

/-- In any `TAC⁰`-family theory `T`, `k < n` implies `T ⊢ numeral k < numeral n`. -/
theorem derives_numeral_lt {T : TheorySpec} {k n : ℕ} (hkn : k < n) :
    Derives T [] [ltF (numeral k) (numeral n)] := by
  have hle : Derives T [] [leF (numeral (k + 1)) (numeral n)] :=
    derives_numeral_le_rule (Nat.succ_le_of_lt hkn)
  have hsym : Derives T [] [eqF (numeral (k + 1)) (addT (numeral k) oneT)] :=
    cut1_rc _ (derives_numeral_add_one_rule k) (Derives.eqSymm _ _)
  have hsub : ∀ s : (tacLang T.hasCmod).Term ℕ,
      subst1 0 s (leF (varT 0) (numeral n)) = leF s (numeral n) := fun s => by
    change (leF (varT 0) (numeral n)).subst _ = _
    simp only [subst_leF, numeral_subst, subst_varT_rc, ite_true]
  have hadd_le : Derives T [] [leF (addT (numeral k) oneT) (numeral n)] := by
    have hr := Derives.eqRewriteR 0 (numeral (k + 1)) (addT (numeral k) oneT)
      (leF (varT 0) (numeral n)) hsym (by rwa [hsub])
    rwa [hsub] at hr
  have hmem4 : (leF (varT 0) (varT 1) ⊓ neF (varT 0) (varT 1)).iff
      (leF (addT (varT 0) oneT) (varT 1)) ∈ basicAxiomList T.hasCmod := by
        simp [basicAxiomList_eq_axioms]
  have h4 : Derives T [] [(ltF (numeral k) (numeral n)).iff
      (leF (addT (numeral k) oneT) (numeral n))] := by
    have h0 := Derives.basicAx (T := T) _ hmem4
      (fun | 0 => numeral k | 1 => numeral n | k' => varT k')
    simp only [subst_iff_rc, subst_inf_rc, subst_leF, subst_neF_rc, subst_addT_rc,
      subst_oneT_rc, subst_varT_rc] at h0
    exact h0
  exact cut1_rc _ h4 (Derives.iffL2 (hadd_le.weakR_subset (by simp))
    (Derives.of_mem List.mem_cons_self List.mem_cons_self))

/-- In any `TAC⁰`-family theory `T`, `u < numeral n ⇒ ⋁_{i < n} (u = numeral i)`. -/
theorem derives_lt_numeral_finOr {T : TheorySpec} (n : ℕ) (u : (tacLang T.hasCmod).Term ℕ) :
    Derives T [ltF u (numeral n)] [finOr n (fun i : Fin n => eqF u (numeral i.val))] := by
  induction n with
  | zero =>
    have hmem0 : leF zeroT (varT 0) ∈ basicAxiomList T.hasCmod := by simp [basicAxiomList_eq_axioms]
    have h0le : Derives T [ltF u zeroT] [leF zeroT u] := by
      have h0 := (Derives.basicAx (T := T) _ hmem0
        (fun | 0 => u | k' => varT k')).weakL_subset (Γ₂ := [ltF u zeroT]) (by simp)
      simp only [subst_leF, subst_zeroT_rc, subst_varT_rc] at h0; exact h0
    have hmem7 : (leF (varT 0) (varT 1) ⊓ leF (varT 1) (varT 0)).imp (eqF (varT 0) (varT 1)) ∈
        basicAxiomList T.hasCmod := by simp [basicAxiomList_eq_axioms]
    have h7 : Derives T [ltF u zeroT] [(leF u zeroT ⊓ leF zeroT u).imp (eqF u zeroT)] := by
      have h0 := (Derives.basicAx (T := T) _ hmem7
        (fun | 0 => u | 1 => zeroT | k' => varT k')).weakL_subset (Γ₂ := [ltF u zeroT]) (by simp)
      simp only [subst_imp_rc, subst_inf_rc, subst_leF, subst_eqF, subst_varT_rc] at h0; exact h0
    have hule : Derives T [ltF u zeroT] [leF u zeroT] :=
      Derives.andL (Derives.of_mem List.mem_cons_self List.mem_cons_self)
    have hune : Derives T [ltF u zeroT] [neF u zeroT] :=
      Derives.andL (Derives.of_mem (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self)
    have heq : Derives T [ltF u zeroT] [eqF u zeroT] := Derives.mp h7 (Derives.andR hule h0le)
    exact cut1_rc _ hune (Derives.notL (heq.weakR_subset (by simp)))
  | succ k ih =>
    -- Case split on `u = numeral k` vs `u ≠ numeral k`.
    refine cut1_rc (eqF u (numeral k) ⊔ neF u (numeral k))
      (Derives.orR (Derives.permR (List.Perm.swap _ _ _)
        (Derives.notR (Derives.of_mem List.mem_cons_self List.mem_cons_self))))
      (Derives.orL ?_ ?_)
    · -- `u = numeral k`: inject into `Fin.last k`.
      exact Derives.orR2 (Derives.of_mem List.mem_cons_self List.mem_cons_self)
    · -- `u ≠ numeral k`: show `u < numeral k` (ruling out `numeral k ≤ u` via `ax4` + `ax7`).
      refine Derives.orR1 ?_
      let Γ : List ((tacLang T.hasCmod).Formula ℕ) :=
        [neF u (numeral k), ltF u (numeral (k + 1))]
      have hmem6 : leF (varT 0) (varT 1) ⊔ leF (varT 1) (varT 0) ∈
          basicAxiomList T.hasCmod := by simp [basicAxiomList_eq_axioms]
      have h6 : Derives T Γ [leF u (numeral k) ⊔ leF (numeral k) u] := by
        have h0 := (Derives.basicAx (T := T) _ hmem6
          (fun | 0 => u | 1 => numeral k | k' => varT k')).weakL_subset (Γ₂ := Γ) (by simp)
        simp only [subst_sup_rc, subst_leF, subst_varT_rc] at h0; exact h0
      refine cut1_rc _ h6 (Derives.orL ?_ ?_)
      · have hlt : Derives T (leF u (numeral k) :: Γ) [ltF u (numeral k)] :=
          Derives.andR (Derives.of_mem List.mem_cons_self List.mem_cons_self)
            (Derives.of_mem (by simp [Γ]) List.mem_cons_self)
        exact cut1_rc _ hlt (ih.weakL_subset (by intro ψ hψ; simp at hψ ⊢; tauto))
      · -- `numeral k ≤ u` and `u ≠ numeral k` → `numeral k < u` → `numeral (k + 1) ≤ u` → `⊥`.
        let Γ' : List ((tacLang T.hasCmod).Formula ℕ) := leF (numeral k) u :: Γ
        have hkne : Derives T Γ' [neF (numeral k) u] :=
          Derives.notR (cut1_rc (neF u (numeral k))
            (Derives.of_mem (by simp [Γ', Γ]) List.mem_cons_self)
            (Derives.notL (cut1_rc _ (Derives.of_mem List.mem_cons_self List.mem_cons_self)
              (Derives.eqSymm _ _))))
        have hklt : Derives T Γ' [ltF (numeral k) u] :=
          Derives.andR (Derives.of_mem List.mem_cons_self List.mem_cons_self) hkne
        have hmem4 : (leF (varT 0) (varT 1) ⊓ neF (varT 0) (varT 1)).iff
            (leF (addT (varT 0) oneT) (varT 1)) ∈ basicAxiomList T.hasCmod := by
          simp [basicAxiomList_eq_axioms]
        have h4 : Derives T Γ' [(ltF (numeral k) u).iff (leF (addT (numeral k) oneT) u)] := by
          have h0 := (Derives.basicAx (T := T) _ hmem4
            (fun | 0 => numeral k | 1 => u | k' => varT k')).weakL_subset (Γ₂ := Γ') (by simp)
          simp only [subst_iff_rc, subst_inf_rc, subst_leF, subst_neF_rc, subst_addT_rc,
            subst_oneT_rc, subst_varT_rc] at h0
          exact h0
        have hadd_le : Derives T Γ' [leF (addT (numeral k) oneT) u] :=
          cut1_rc _ h4 (Derives.iffL1 (hklt.weakR_subset (by simp))
            (Derives.of_mem List.mem_cons_self List.mem_cons_self))
        let w := u.varFinset.sup id + 1
        have hwu : w ∉ u.varFinset := fun h => by
          have hle : w ≤ u.varFinset.sup id := Finset.le_sup (f := id) h; omega
        have hsub : ∀ s : (tacLang T.hasCmod).Term ℕ,
            subst1 w s (leF (varT w) u) = leF s u := fun s => by
          change (leF (varT w) u).subst _ = _
          have hu : u.subst (fun y => if y = w then s else Term.var y) = u := by
            rw [term_subst_congr (σ₂ := Term.var) fun y hy => by
              have : y ≠ w := fun heq => hwu (heq ▸ hy); simp [this], term_subst_var]
          simp only [subst_leF, subst_varT_rc, ite_true, hu]
        have hk1_le : Derives T Γ' [leF (numeral (k + 1)) u] := by
          have hr := Derives.eqRewriteR w (addT (numeral k) oneT) (numeral (k + 1))
            (leF (varT w) u) ((derives_numeral_add_one_rule k).weakL_subset (by simp))
            (by rwa [hsub])
          rwa [hsub] at hr
        have hule : Derives T Γ' [leF u (numeral (k + 1))] :=
          cut1_rc (ltF u (numeral (k + 1))) (Derives.of_mem (by simp [Γ', Γ]) List.mem_cons_self)
            (Derives.andL (Derives.of_mem List.mem_cons_self List.mem_cons_self))
        have hune : Derives T Γ' [neF u (numeral (k + 1))] :=
          cut1_rc (ltF u (numeral (k + 1))) (Derives.of_mem (by simp [Γ', Γ]) List.mem_cons_self)
            (Derives.andL (Derives.of_mem
              (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self))
        have hmem7 : (leF (varT 0) (varT 1) ⊓ leF (varT 1) (varT 0)).imp (eqF (varT 0) (varT 1)) ∈
            basicAxiomList T.hasCmod := by simp [basicAxiomList_eq_axioms]
        have h7 : Derives T Γ' [(leF u (numeral (k + 1)) ⊓ leF (numeral (k + 1)) u).imp
            (eqF u (numeral (k + 1)))] := by
          have h0 := (Derives.basicAx (T := T) _ hmem7
            (fun | 0 => u | 1 => numeral (k + 1) | k' => varT k')).weakL_subset (Γ₂ := Γ') (by simp)
          simp only [subst_imp_rc, subst_inf_rc, subst_leF, subst_eqF, subst_varT_rc] at h0
          exact h0
        have heq : Derives T Γ' [eqF u (numeral (k + 1))] :=
          Derives.mp h7 (Derives.andR hule hk1_le)
        exact cut1_rc _ hune (Derives.notL (heq.weakR_subset (by simp)))

/-- Substitution commutes with `finOr`. -/
private theorem finOr_subst {L : FirstOrder.Language} (n : ℕ) (f : Fin n → L.Formula ℕ)
    (σ : ℕ → L.Term ℕ) :
    (finOr n f).subst σ = finOr n (fun i => (f i).subst σ) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change ((finOr k (fun i => f i.castSucc)).subst σ) ⊔ (f (Fin.last k)).subst σ = _
    rw [ih]; rfl

/-! ### Exact Syntactic Collapse `TAC⁰[n] = TAC⁰` -/

mutual

/-- Forward direction: every derivation of `TAC⁰` transfers to `TAC⁰[n]`. -/
private theorem tac0_to_tac0Rule_der (n : ℕ) :
    ∀ {Γ Δ : List (L_TAC0.Formula ℕ)}, Derives tac0Spec Γ Δ → Derives (tac0RuleSpec n) Γ Δ
  | _, _, .id φ => .id (T := tac0RuleSpec n) φ
  | _, _, .weakL φ h => .weakL (T := tac0RuleSpec n) φ (tac0_to_tac0Rule_der n h)
  | _, _, .weakR φ h => .weakR (T := tac0RuleSpec n) φ (tac0_to_tac0Rule_der n h)
  | _, _, .contrL φ h => .contrL (T := tac0RuleSpec n) φ (tac0_to_tac0Rule_der n h)
  | _, _, .contrR φ h => .contrR (T := tac0RuleSpec n) φ (tac0_to_tac0Rule_der n h)
  | _, _, .permL hp h => .permL (T := tac0RuleSpec n) hp (tac0_to_tac0Rule_der n h)
  | _, _, .permR hp h => .permR (T := tac0RuleSpec n) hp (tac0_to_tac0Rule_der n h)
  | _, _, .cut φ h1 h2 =>
    .cut (T := tac0RuleSpec n) φ (tac0_to_tac0Rule_der n h1) (tac0_to_tac0Rule_der n h2)
  | _, _, .botL => .botL (T := tac0RuleSpec n)
  | _, _, .impL φ ψ h1 h2 =>
    .impL (T := tac0RuleSpec n) φ ψ (tac0_to_tac0Rule_der n h1) (tac0_to_tac0Rule_der n h2)
  | _, _, .impR φ ψ h => .impR (T := tac0RuleSpec n) φ ψ (tac0_to_tac0Rule_der n h)
  | _, _, .allL x t φ h => .allL (T := tac0RuleSpec n) x t φ (tac0_to_tac0Rule_der n h)
  | _, _, .allR x a φ hΓ hΔ ha h =>
    .allR (T := tac0RuleSpec n) x a φ hΓ hΔ ha (tac0_to_tac0Rule_der n h)
  | _, _, .eqRefl t => .eqRefl (T := tac0RuleSpec n) t
  | _, _, .eqSubst x t₁ t₂ φ => .eqSubst (T := tac0RuleSpec n) x t₁ t₂ φ
  | _, _, .basicAx φ hφ σ => .basicAx (T := tac0RuleSpec n) φ hφ σ
  | _, _, .bitExt σ => .bitExt (T := tac0RuleSpec n) σ
  | _, _, .bitComp y i s A h1 h2 h3 h4 hA =>
    .bitComp (T := tac0RuleSpec n) y i s A h1 h2 h3 h4 (tac0_to_tac0Rule_esb n hA)
  | _, _, .cmodAx hT .. => nomatch hT
  | _, _, .extraAx _ hφ _ => nomatch hφ
  | _, _, .esbLIND a t A hA hΓ hΔ h =>
    .esbLIND (T := tac0RuleSpec n) a t A (tac0_to_tac0Rule_esb n hA) hΓ hΔ
      (tac0_to_tac0Rule_der n h)
  | _, _, .nPIND _ _ hn .. => nomatch hn

/-- Forward direction: every `esb`-formula of `TAC⁰` transfers to `TAC⁰[n]`. -/
private theorem tac0_to_tac0Rule_esb (n : ℕ) :
    ∀ {φ : L_TAC0.Formula ℕ}, IsEsb tac0Spec φ → IsEsb (tac0RuleSpec n) φ
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .equal (T := tac0RuleSpec n) t₁ t₂
  | _, .le t₁ t₂ => .le (T := tac0RuleSpec n) t₁ t₂
  | _, .imp h1 h2 => .imp (tac0_to_tac0Rule_esb n h1) (tac0_to_tac0Rule_esb n h2)
  | _, .sbdEx hx h => .sbdEx (T := tac0RuleSpec n) hx (tac0_to_tac0Rule_esb n h)
  | _, .sbdAll hx h => .sbdAll (T := tac0RuleSpec n) hx (tac0_to_tac0Rule_esb n h)
  | _, .exUniqueEx hx hA hB hu =>
    .exUniqueEx (T := tac0RuleSpec n) hx (tac0_to_tac0Rule_esb n hA) (tac0_to_tac0Rule_esb n hB)
      (tac0_to_tac0Rule_der n hu)
  | _, .exUniqueAll hx hA hB hu =>
    .exUniqueAll (T := tac0RuleSpec n) hx (tac0_to_tac0Rule_esb n hA) (tac0_to_tac0Rule_esb n hB)
      (tac0_to_tac0Rule_der n hu)

end

/-- Admissibility of `n-PIND` in `TAC⁰` via the finite disjunction `C(x) := ⋁_{i < n} B(x, i)`
and `esb-PIND`. -/
private theorem derives_nPIND_admissible_tac0 {n : ℕ}
    {Γ Δ : List ((tacLang tac0Spec.hasCmod).Formula ℕ)}
    {a b y z : ℕ} {t : (tacLang tac0Spec.hasCmod).Term ℕ}
    {B P : (tacLang tac0Spec.hasCmod).Formula ℕ}
    (hab : a ≠ b) (hya : y ≠ a) (hyt : y ∉ t.varFinset)
    (hyB : y = b ∨ y ∉ B.freeVarFinset)
    (hzb : z ≠ b) (hzB : z ∉ B.freeVarFinset)
    (hB0 : IsEsb tac0Spec B)
    (hΓa : FreshForList a Γ) (hΔa : FreshForList a Δ)
    (hΓb : FreshForList b Γ) (hΔb : FreshForList b Δ)
    (ih1 : Derives tac0Spec
      (ltF (varT b) (numeral n) :: subst1 a (div2T (varT a)) B :: Γ)
      (bdExLt z (numeral n) (subst1 b (varT z) B ⊓ P) :: Δ)) :
    Derives tac0Spec (ltF (varT b) (numeral n) :: subst1 a zeroT B :: Γ)
      (exVar y (subst1 a t (subst1 b (varT y) B)) :: Δ) := by
  let C : (tacLang tac0Spec.hasCmod).Formula ℕ :=
    finOr n (fun i : Fin n => subst1 b (numeral i.val) B)
  have hC_esb : IsEsb tac0Spec C :=
    IsEsb.finOr fun i => hB0.subst1 b (numeral i.val)
  have hC_sub : ∀ s : (tacLang tac0Spec.hasCmod).Term ℕ,
      subst1 a s C = finOr n (fun i : Fin n => subst1 a s (subst1 b (numeral i.val) B)) :=
    fun s => finOr_subst n _ _
  have hcomm_sub : ∀ (s : (tacLang tac0Spec.hasCmod).Term ℕ) (i : ℕ), b ∉ s.varFinset →
      subst1 a s (subst1 b (numeral i) B) = subst1 b (numeral i) (subst1 a s B) := by
    intro s i hbs
    simp only [subst1, formula_subst_subst]
    refine formula_subst_congr fun v _ => ?_
    by_cases hvb : v = b
    · subst hvb
      simp only [ite_true, ite_eq_right hab.symm, Term.subst, numeral_subst]
    · by_cases hva : v = a
      · subst hva
        simp only [ite_eq_right hvb, ite_true, Term.subst]
        exact (substTerm1_of_notMem hbs).symm
      · simp [hvb, hva, Term.subst]
  -- Step 1: Derive `subst1 a (div2T (varT a)) C :: Γ ⇒ C :: Δ` in `TAC⁰`.
  have hstep : Derives tac0Spec (subst1 a (div2T (varT a)) C :: Γ) (C :: Δ) := by
    rw [hC_sub]
    refine Derives.finOrL fun i => ?_
    have hba : b ∉ (div2T (varT a) : (tacLang tac0Spec.hasCmod).Term ℕ).varFinset := by
      simpa [Term.varFinset] using hab.symm
    rw [hcomm_sub (div2T (varT a)) i.val hba]
    have hinst := Derives.subst1 b (numeral i.val) ih1
    have hΓs : Γ.map (subst1 b (numeral i.val)) = Γ := by
      conv_rhs => rw [← List.map_id Γ]
      exact List.map_congr_left fun φ hφ => subst1_of_notMem (hΓb φ hφ)
    have hΔs : Δ.map (subst1 b (numeral i.val)) = Δ := by
      conv_rhs => rw [← List.map_id Δ]
      exact List.map_congr_left fun φ hφ => subst1_of_notMem (hΔb φ hφ)
    have hlt_sub : subst1 b (numeral (b := tac0Spec.hasCmod) i.val) (ltF (varT b) (numeral n)) =
        ltF (numeral i.val) (numeral n) := by
      change (leF (varT b) (numeral n)).subst _ ⊓
        ((eqF (varT b) (numeral n)).subst _).not = _
      simp only [subst_leF, subst_eqF, numeral_subst, subst_varT_rc, ite_true]
    have hrhs_sub : subst1 b (numeral i.val)
        (bdExLt z (numeral n) (subst1 b (varT z) B ⊓ P)) =
        bdExLt z (numeral n)
          (subst1 b (varT z) B ⊓ subst1 b (numeral i.val) P) := by
      rw [bdExLt_eq_bdEx, bdEx_eq_exVar, subst1, exVar_subst z z _ _ (fun v hv => by
        rw [Finset.mem_erase] at hv
        by_cases hvb : v = b
        · subst hvb; simp [numeral_varFinset]
        · simpa [hvb, Term.varFinset] using hv.1.symm)]
      congr 1
      change (leF (varT z) (numeral n)).subst _ ⊓
        (((eqF (varT z) (numeral n)).subst _).not ⊓
          ((subst1 b (varT z) B).subst _ ⊓ P.subst _)) = _
      rw [subst_leF, subst_eqF, numeral_subst]
      have hBz_stay : (subst1 b (varT z) B).subst
          (Function.update (fun v => if v = b then numeral i.val else varT v) z (varT z)) =
          subst1 b (varT z) B := by
        rw [formula_subst_congr (σ₂ := Term.var) fun v hv => ?_, formula_subst_var]
        have hvb : v ≠ b := by
          intro h; subst v
          obtain ⟨u, _, hbu⟩ := Finset.mem_biUnion.mp (freeVarFinset_subst_subset B _ hv)
          by_cases hub : u = b
          · subst u; simp [Term.varFinset] at hbu; exact hzb hbu.symm
          · simp [hub, Term.varFinset] at hbu; exact hub hbu.symm
        by_cases hvz : v = z <;> simp [Function.update, hvz, hvb]
      have hP_stay : P.subst
          (Function.update (fun v => if v = b then numeral i.val else varT v) z (varT z)) =
          subst1 b (numeral i.val) P :=
        formula_subst_congr fun v _ => by
          by_cases hvz : v = z
          · subst hvz; simp [Function.update, hzb]
          · simp [Function.update, hvz]
      rw [hBz_stay, hP_stay]; simp [Term.subst, Function.update]
    simp only [List.map_cons, hΓs, hΔs, hlt_sub, hrhs_sub] at hinst
    have hinst' : Derives tac0Spec (subst1 b (numeral i.val) (subst1 a (div2T (varT a)) B) :: Γ)
        (bdExLt z (numeral n)
          (subst1 b (varT z) B ⊓ subst1 b (numeral i.val) P) :: Δ) :=
      .cut (ltF (numeral i.val) (numeral n))
        ((derives_numeral_lt i.isLt).weakL_subset (by simp) |>.weakR_subset (by simp))
        hinst
    let fvAll := B.freeVarFinset ∪ P.freeVarFinset ∪
      (Γ.foldr (fun φ s => φ.freeVarFinset ∪ s) ∅) ∪
      (Δ.foldr (fun φ s => φ.freeVarFinset ∪ s) ∅)
    let w := max (max (max a b) z) (fvAll.sup id) + 1
    have hwa : w ≠ a := by omega
    have hwz : w ≠ z := by omega
    have hwB : w ∉ B.freeVarFinset := fun h => by
      have hle : w ≤ fvAll.sup id := Finset.le_sup (f := id)
        (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
      omega
    have hwP : w ∉ P.freeVarFinset := fun h => by
      have hle : w ≤ fvAll.sup id := Finset.le_sup (f := id)
        (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
      omega
    have hfold : ∀ (L : List ((tacLang tac0Spec.hasCmod).Formula ℕ)) (φ) (v : ℕ),
        φ ∈ L → v ∈ φ.freeVarFinset → v ∈ L.foldr (fun ψ s => ψ.freeVarFinset ∪ s) ∅ := by
      intro L φ v hφ hm
      induction L with
      | nil => cases hφ
      | cons ψ tl ih =>
        simp only [List.foldr_cons, Finset.mem_union]
        rcases List.mem_cons.mp hφ with rfl | htl
        · exact Or.inl hm
        · exact Or.inr (ih htl)
    have hwΓ : FreshForList w Γ := fun φ hφ hm => by
      have hle : w ≤ fvAll.sup id := Finset.le_sup (f := id)
        (Finset.mem_union_left _ (Finset.mem_union_right _ (hfold Γ φ w hφ hm)))
      omega
    have hwΔ : FreshForList w Δ := fun φ hφ hm => by
      have hle : w ≤ fvAll.sup id := Finset.le_sup (f := id)
        (Finset.mem_union_right _ (hfold Δ φ w hφ hm))
      omega
    have hwC : w ∉ C.freeVarFinset := fun hm => by
      have hfin : ∀ (m : ℕ) (f : Fin m → (tacLang tac0Spec.hasCmod).Formula ℕ),
          w ∈ (finOr m f).freeVarFinset → ∃ j : Fin m, w ∈ (f j).freeVarFinset := by
        intro m f
        induction m with
        | zero => simp [finOr, BoundedFormula.freeVarFinset]
        | succ k ihk =>
          intro h
          change w ∈ (finOr k (fun j => f j.castSucc) ⊔ f (Fin.last k)).freeVarFinset at h
          rw [fv_sup_rc, Finset.mem_union] at h
          rcases h with h1 | h2
          · obtain ⟨j, hj⟩ := ihk (fun j => f j.castSucc) h1; exact ⟨j.castSucc, hj⟩
          · exact ⟨Fin.last k, h2⟩
      obtain ⟨j, hj⟩ := hfin n _ hm
      obtain ⟨u, hu, hwu⟩ := Finset.mem_biUnion.mp (freeVarFinset_subst_subset B _ hj)
      by_cases hub : u = b
      · subst hub; simp [numeral_varFinset] at hwu
      · exact hwB ((by simpa [hub, Term.varFinset] using hwu : w = u) ▸ hu)
    have hw_ant :
        w ∉ (subst1 b (numeral i.val) (subst1 a (div2T (varT a)) B)).freeVarFinset := by
      intro hm
      obtain ⟨u, hu, hwu⟩ := Finset.mem_biUnion.mp (freeVarFinset_subst_subset _ _ hm)
      by_cases hub : u = b
      · subst hub; simp [numeral_varFinset] at hwu
      · simp only [ite_eq_right hub, Term.varFinset, Finset.mem_singleton] at hwu
        subst hwu
        obtain ⟨v, hv, hvu⟩ := Finset.mem_biUnion.mp (freeVarFinset_subst_subset B _ hu)
        by_cases hva : v = a
        · subst hva; exact hwa (by simpa [Term.varFinset] using hvu)
        · exact hwB ((by simpa [hva, Term.varFinset] using hvu : w = v) ▸ hv)
    have hw_ex : w ∉ (bdExLt z (numeral n)
        (subst1 b (varT z) B ⊓ subst1 b (numeral i.val) P)).freeVarFinset := by
      intro hm
      have hsub := Finset.mem_erase.mp (freeVarFinset_exVar_subset z _ hm)
      have h2 := hsub.2
      rw [fv_inf_rc, fv_inf_rc, fv_inf_rc, Finset.mem_union, Finset.mem_union,
        Finset.mem_union] at h2
      rcases h2 with hle | (hne | (hBz | hP))
      · rcases Finset.mem_union.mp (fv_leF_rc _ _ hle) with h | h
        · exact hwz (by simpa [Term.varFinset] using h)
        · simp [numeral_varFinset] at h
      · rcases Finset.mem_union.mp (fv_neF_rc _ _ hne) with h | h
        · exact hwz (by simpa [Term.varFinset] using h)
        · simp [numeral_varFinset] at h
      · obtain ⟨u, hu, hwu⟩ := Finset.mem_biUnion.mp (freeVarFinset_subst_subset B _ hBz)
        by_cases hub : u = b
        · subst hub; exact hwz (by simpa [Term.varFinset] using hwu)
        · exact hwB ((by simpa [hub, Term.varFinset] using hwu : w = u) ▸ hu)
      · obtain ⟨u, hu, hwu⟩ := Finset.mem_biUnion.mp (freeVarFinset_subst_subset P _ hP)
        by_cases hub : u = b
        · subst hub; simp [numeral_varFinset] at hwu
        · simp only [ite_eq_right hub, Term.varFinset, Finset.mem_singleton] at hwu
          subst hwu; exact hwP hu
    refine .cut _ (Derives.permR (List.Perm.swap _ _ _) (Derives.weakR C hinst'))
      (Derives.exL z w _
        (fun φ hφ => by
          rcases List.mem_cons.mp hφ with rfl | htl
          · exact hw_ant
          · exact hwΓ φ htl)
        (fun φ hφ => by
          rcases List.mem_cons.mp hφ with rfl | htl
          · exact hwC
          · exact hwΔ φ htl)
        hw_ex ?_)
    have hsub_body : subst1 z (varT w) (leF (varT z) (numeral n) ⊓
        (neF (varT z) (numeral n) ⊓
          (subst1 b (varT z) B ⊓ subst1 b (numeral i.val) P))) =
        leF (varT w) (numeral n) ⊓ (neF (varT w) (numeral n) ⊓
          (subst1 b (varT w) B ⊓
            subst1 z (varT w) (subst1 b (numeral i.val) P))) := by
      change (leF (varT z) (numeral n)).subst _ ⊓
        (((eqF (varT z) (numeral n)).subst _).not ⊓
          ((subst1 b (varT z) B).subst _ ⊓ (subst1 b (numeral i.val) P).subst _)) = _
      rw [subst_leF, subst_eqF, numeral_subst]
      have hBw : (subst1 b (varT z) B).subst
          (fun v => if v = z then varT w else varT v) = subst1 b (varT w) B := by
        simp only [subst1, formula_subst_subst]
        refine formula_subst_congr fun v hv => ?_
        by_cases hvb : v = b
        · subst hvb; simp [Term.subst]
        · have hvz : v ≠ z := fun h => hzB (h ▸ hv)
          simp [hvb, hvz, Term.subst]
      rw [hBw]
      simp only [subst_varT_rc, ite_true]
      rfl
    rw [hsub_body]
    refine Derives.andL (Derives.permL (List.Perm.swap _ _ _)
      (Derives.andL (Derives.permL (List.Perm.swap _ _ _) (Derives.andL ?_))))
    have hlt_w : Derives tac0Spec
        (subst1 b (varT w) B ::
          subst1 z (varT w) (subst1 b (numeral i.val) P) ::
          neF (varT w) (numeral n) :: leF (varT w) (numeral n) ::
          subst1 b (numeral i.val) (subst1 a (div2T (varT a)) B) :: Γ)
        [ltF (varT w) (numeral n)] :=
      Derives.andR (Derives.of_mem (by simp) List.mem_cons_self)
        (Derives.of_mem (by simp) List.mem_cons_self)
    have hor_w : Derives tac0Spec
        (subst1 b (varT w) B ::
          subst1 z (varT w) (subst1 b (numeral i.val) P) ::
          neF (varT w) (numeral n) :: leF (varT w) (numeral n) ::
          subst1 b (numeral i.val) (subst1 a (div2T (varT a)) B) :: Γ)
        [finOr n (fun j : Fin n => eqF (varT w) (numeral j.val))] :=
      cut1_rc _ hlt_w
        ((derives_lt_numeral_finOr n (varT w)).weakL_subset
          (fun _ hψ => by rw [List.mem_singleton.mp hψ]; exact List.mem_cons_self))
    refine cut1_rc _ hor_w (Derives.finOrL fun j => ?_)
    refine Derives.finOrR j ?_
    have hsub_Bw : ∀ s : (tacLang tac0Spec.hasCmod).Term ℕ,
        subst1 w s (subst1 b (varT w) B) = subst1 b s B := fun s => by
      simp only [subst1, formula_subst_subst]
      refine formula_subst_congr fun v hv => ?_
      by_cases hvb : v = b
      · subst hvb; simp [Term.subst]
      · have hvw : v ≠ w := fun h => hwB (h ▸ hv)
        simp [hvb, hvw, Term.subst]
    rw [← hsub_Bw (numeral j.val)]
    exact Derives.eqRewriteR w (varT w) (numeral j.val) (subst1 b (varT w) B)
      (Derives.of_mem List.mem_cons_self List.mem_cons_self)
      (by
        rw [hsub_Bw]
        exact Derives.of_mem (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self)
  -- Step 2: Apply `esb-PIND` to `C`.
  have hpind := Derives.esbPIND (T := tac0Spec) a t C hC_esb hΓa hΔa hstep
  -- Step 3: Connect antecedent to `subst1 a zeroT C`.
  have hant : Derives tac0Spec (ltF (varT b) (numeral n) :: subst1 a zeroT B :: Γ)
      (subst1 a zeroT C :: Δ) := by
    rw [hC_sub]
    have hor_b : Derives tac0Spec (ltF (varT b) (numeral n) :: subst1 a zeroT B :: Γ)
        (finOr n (fun i : Fin n => eqF (varT b) (numeral i.val)) ::
          finOr n (fun i : Fin n => subst1 a zeroT (subst1 b (numeral i.val) B)) :: Δ) :=
      (derives_lt_numeral_finOr n (varT b)).weakL_subset (by simp) |>.weakR_subset (by simp)
    refine .cut _ hor_b (Derives.finOrL fun i => ?_)
    refine Derives.finOrR i ?_
    have hb0 : b ∉ (zeroT : (tacLang tac0Spec.hasCmod).Term ℕ).varFinset := by
      simp [Term.varFinset]
    rw [hcomm_sub zeroT i.val hb0]
    exact Derives.eqRewriteR b (varT b) (numeral i.val) (subst1 a zeroT B)
      (Derives.of_mem List.mem_cons_self List.mem_cons_self)
      (by
        have hself : subst1 b (varT b) (subst1 a zeroT B) = subst1 a zeroT B := by
          have hfn : (fun v => if v = b then (varT b : (tacLang tac0Spec.hasCmod).Term ℕ)
              else varT v) = Term.var := by
            funext v; by_cases hv : v = b <;> simp [hv]
          change BoundedFormula.subst _ _ = _; rw [hfn, formula_subst_var]
        rw [hself]
        exact Derives.of_mem (by simp) List.mem_cons_self)
  -- Step 4: Connect succedent `subst1 a t C` to `exVar y (subst1 a t (subst1 b (varT y) B))`.
  have hsucc : Derives tac0Spec (subst1 a t C :: Γ)
      (exVar y (subst1 a t (subst1 b (varT y) B)) :: Δ) := by
    rw [hC_sub]
    refine Derives.finOrL fun i => ?_
    refine Derives.exR y (numeral i.val) _ ?_
    have heq_sub : subst1 y (numeral i.val) (subst1 a t (subst1 b (varT y) B)) =
        subst1 a t (subst1 b (numeral i.val) B) := by
      simp only [subst1, formula_subst_subst]
      refine formula_subst_congr fun v hv => ?_
      by_cases hvb : v = b
      · subst hvb
        simp only [ite_true, Term.subst, ite_eq_right hya, numeral_subst]
      · by_cases hva : v = a
        · subst hva
          simp only [ite_eq_right hvb, Term.subst, ite_true]
          exact substTerm1_of_notMem hyt
        · have hvy : v ≠ y := by
            rcases hyB with rfl | hyB'
            · exact hvb
            · exact fun h => hyB' (h ▸ hv)
          simp [hvb, hva, hvy, Term.subst]
    rw [heq_sub]
    exact Derives.of_mem List.mem_cons_self List.mem_cons_self
  exact .cut (subst1 a zeroT C)
    (Derives.permR (List.Perm.swap _ _ _) (Derives.weakR _ hant))
    (.cut (subst1 a t C)
      ((Derives.permR (List.Perm.swap _ _ _) (Derives.weakR _ hpind)).weakL_subset
        (fun _ hψ => by
          rcases List.mem_cons.mp hψ with rfl | h
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))))
      (hsucc.weakL_subset (fun _ hψ => by
        rcases List.mem_cons.mp hψ with rfl | h
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))))))

private theorem derives_nPIND_admissible_tac0_cast {n₀ n : ℕ}
    (hT : (tac0RuleSpec n₀).hasCmod = false)
    {Γ Δ : List ((tacLang (tac0RuleSpec n₀).hasCmod).Formula ℕ)}
    {a b y z z' : ℕ} {t : L_TAC0.Term ℕ} {B Bk : L_TAC0.Formula ℕ}
    (hab : a ≠ b) (hya : y ≠ a) (hyt : y ∉ t.varFinset)
    (hyB : y = b ∨ y ∉ B.freeVarFinset)
    (hzb : z ≠ b) (hzB : z ∉ B.freeVarFinset)
    (hB0 : IsEsb tac0Spec (hT ▸ B))
    (hΓa : FreshForList a Γ) (hΔa : FreshForList a Δ)
    (hΓb : FreshForList b Γ) (hΔb : FreshForList b Δ)
    (ih1 : Derives tac0Spec
      (hT ▸ ltF (varT b) (numeral n) :: hT ▸ subst1 a (div2T (varT a)) B :: Γ)
      (hT ▸ bdExLt z (numeral n) (subst1 b (varT z) B ⊓ pindStepA n Bk z' b z) :: Δ)) :
    Derives tac0Spec (hT ▸ ltF (varT b) (numeral n) :: hT ▸ subst1 a zeroT B :: Γ)
      (hT ▸ exVar y (subst1 a t (subst1 b (varT y) B)) :: Δ) := by
  obtain rfl : hT = rfl := rfl
  exact derives_nPIND_admissible_tac0 (P := pindStepA n Bk z' b z)
    hab hya hyt hyB hzb hzB hB0 hΓa hΔa hΓb hΔb ih1

mutual

/-- Backward collapse: every derivation of `TAC⁰[n]` is already derivable in `TAC⁰`, because
`n-PIND(B)` is admissible in `TAC⁰` via `C(x) := ⋁_{i < n} B(x, i)` and `esb-PIND`. -/
private theorem tac0Rule_to_tac0_der (n : ℕ)
    {Γ Δ : List ((tacLang (tac0RuleSpec n).hasCmod).Formula ℕ)}
    (hd : Derives (tac0RuleSpec n) Γ Δ) : Derives tac0Spec Γ Δ :=
  match hd with
  | .id φ => .id (T := tac0Spec) φ
  | .weakL φ h => .weakL (T := tac0Spec) φ (tac0Rule_to_tac0_der n h)
  | .weakR φ h => .weakR (T := tac0Spec) φ (tac0Rule_to_tac0_der n h)
  | .contrL φ h => .contrL (T := tac0Spec) φ (tac0Rule_to_tac0_der n h)
  | .contrR φ h => .contrR (T := tac0Spec) φ (tac0Rule_to_tac0_der n h)
  | .permL hp h => .permL (T := tac0Spec) hp (tac0Rule_to_tac0_der n h)
  | .permR hp h => .permR (T := tac0Spec) hp (tac0Rule_to_tac0_der n h)
  | .cut φ h1 h2 =>
    .cut (T := tac0Spec) φ (tac0Rule_to_tac0_der n h1) (tac0Rule_to_tac0_der n h2)
  | .botL => .botL (T := tac0Spec)
  | .impL φ ψ h1 h2 =>
    .impL (T := tac0Spec) φ ψ (tac0Rule_to_tac0_der n h1) (tac0Rule_to_tac0_der n h2)
  | .impR φ ψ h => .impR (T := tac0Spec) φ ψ (tac0Rule_to_tac0_der n h)
  | .allL x t φ h => .allL (T := tac0Spec) x t φ (tac0Rule_to_tac0_der n h)
  | .allR x a φ hΓ hΔ ha h =>
    .allR (T := tac0Spec) x a φ hΓ hΔ ha (tac0Rule_to_tac0_der n h)
  | .eqRefl t => .eqRefl (T := tac0Spec) t
  | .eqSubst x t₁ t₂ φ => .eqSubst (T := tac0Spec) x t₁ t₂ φ
  | .basicAx φ hφ σ => .basicAx (T := tac0Spec) φ hφ σ
  | .bitExt σ => .bitExt (T := tac0Spec) σ
  | .bitComp y i s A h1 h2 h3 h4 hA =>
    .bitComp (T := tac0Spec) y i s A h1 h2 h3 h4 (tac0Rule_to_tac0_esb n hA)
  | .cmodAx hT .. => nomatch hT
  | .extraAx _ hφ _ => nomatch hφ
  | .esbLIND a t A hA hΓ hΔ h =>
    .esbLIND (T := tac0Spec) a t A (tac0Rule_to_tac0_esb n hA) hΓ hΔ (tac0Rule_to_tac0_der n h)
  | .nPIND hT _n' _hn _a _b _y _z _z' _t _B _Bk hab hya hyt hyB _hza hzb _hz'a _hz'b _hz'z
      _hbBk _hzBk hzB hB _hBk hΓa hΔa hΓb hΔb h1 _h2 =>
    derives_nPIND_admissible_tac0_cast hT hab hya hyt hyB hzb hzB (tac0Rule_to_tac0_esb n hB)
      hΓa hΔa hΓb hΔb (tac0Rule_to_tac0_der n h1)
termination_by structural hd

/-- Backward collapse: every `esb`-formula of `TAC⁰[n]` is already `esb` in `TAC⁰`. -/
private theorem tac0Rule_to_tac0_esb (n : ℕ) {φ : (tacLang (tac0RuleSpec n).hasCmod).Formula ℕ}
    (he : IsEsb (tac0RuleSpec n) φ) : IsEsb tac0Spec φ :=
  match he with
  | .falsum => .falsum
  | .equal t₁ t₂ => .equal (T := tac0Spec) t₁ t₂
  | .le t₁ t₂ => .le (T := tac0Spec) t₁ t₂
  | .imp h1 h2 => .imp (tac0Rule_to_tac0_esb n h1) (tac0Rule_to_tac0_esb n h2)
  | .sbdEx hx h => .sbdEx (T := tac0Spec) hx (tac0Rule_to_tac0_esb n h)
  | .sbdAll hx h => .sbdAll (T := tac0Spec) hx (tac0Rule_to_tac0_esb n h)
  | .exUniqueEx hx hA hB hu =>
    .exUniqueEx (T := tac0Spec) hx (tac0Rule_to_tac0_esb n hA) (tac0Rule_to_tac0_esb n hB)
      (tac0Rule_to_tac0_der n hu)
  | .exUniqueAll hx hA hB hu =>
    .exUniqueAll (T := tac0Spec) hx (tac0Rule_to_tac0_esb n hA) (tac0Rule_to_tac0_esb n hB)
      (tac0Rule_to_tac0_der n hu)
termination_by structural he

end

/-- Exact derivability collapse: for every `n : ℕ`, `TAC⁰[n]` proves the exact same sequents as
`TAC⁰`. -/
theorem tac0Rule_derives_iff_tac0_derives (n : ℕ) {Γ Δ : List (L_TAC0.Formula ℕ)} :
    Derives (tac0RuleSpec n) Γ Δ ↔ Derives tac0Spec Γ Δ :=
  ⟨tac0Rule_to_tac0_der n, tac0_to_tac0Rule_der n⟩

/-- Exact `esb`-formula collapse: for every `n : ℕ`, `TAC⁰[n]` has the exact same `esb`-formulas as
`TAC⁰`. -/
theorem tac0Rule_esb_iff_tac0_esb (n : ℕ) {φ : L_TAC0.Formula ℕ} :
    IsEsb (tac0RuleSpec n) φ ↔ IsEsb tac0Spec φ :=
  ⟨tac0Rule_to_tac0_esb n, tac0_to_tac0Rule_esb n⟩

/-- Exact `esb`-definability collapse: `TAC⁰[n]` `esb`-defines the exact same functions as `TAC⁰`
(namely `FAC⁰`). -/
theorem tac0Rule_esbDefinable_iff (n : ℕ) {p : ℕ} {f : (Fin p → ℕ) → ℕ} :
    IsEsbDefinable (tac0RuleSpec n) 0 f ↔ IsEsbDefinable tac0Spec 0 f := by
  constructor
  · rintro ⟨A, t, hEsb, hAfv, htfv, hEx, hUniq, hNat⟩
    exact ⟨A, t, (tac0Rule_esb_iff_tac0_esb n).mp hEsb, hAfv, htfv,
      (tac0Rule_derives_iff_tac0_derives n).mp hEx,
      (tac0Rule_derives_iff_tac0_derives n).mp hUniq, hNat⟩
  · rintro ⟨A, t, hEsb, hAfv, htfv, hEx, hUniq, hNat⟩
    exact ⟨A, t, (tac0Rule_esb_iff_tac0_esb n).mpr hEsb, hAfv, htfv,
      (tac0Rule_derives_iff_tac0_derives n).mpr hEx,
      (tac0Rule_derives_iff_tac0_derives n).mpr hUniq, hNat⟩

/-! ### Soundness (`lemma:witness`) and Refutations (`completeness`, `precompleteness`) -/

/-- Lemma `witness` (`ArXiv_ICALP.tex:3078`): every function `esb`-definable in `TAC⁰[n]` belongs
to `FAC⁰[n]` (in fact, to `FAC⁰`). -/
theorem lemma_witness {n p : ℕ} (_hn : 1 < n) {f : (Fin p → ℕ) → ℕ}
    (hf : IsEsbDefinable (tac0RuleSpec n) 0 f) : InFAC0Mod n f :=
  InUniformClass.of_inFAC0 (lemma_TACFAC_i ((tac0Rule_esbDefinable_iff n).mp hf))

/-- **Refutation of Theorem `completeness` (`ArXiv_ICALP.tex:3017-3019`,
`arXiv:2605.23805`)**: for every `n > 1`, `FAC⁰[n]` is NOT equal to the class of functions
`esb`-definable in `TAC⁰[n]`, since `cmodn n ∈ FAC⁰[n]` is not `esb`-definable in `TAC⁰[n] = TAC⁰`
(`cmodn_not_inFAC0`). -/
theorem not_completeness {n : ℕ} (hn : 1 < n) :
    ¬ (∀ f : (Fin 1 → ℕ) → ℕ, InFAC0Mod n f ↔ IsEsbDefinable (tac0RuleSpec n) 0 f) := by
  intro hall
  have hmem : InFAC0Mod n (fun x : Fin 1 → ℕ => cmodn n (x 0) (x 0)) :=
    (th_FACCn hn).mpr (cmodn_diag_inAlgNODE hn)
  have hdef : IsEsbDefinable (tac0RuleSpec n) 0 (fun x : Fin 1 → ℕ => cmodn n (x 0) (x 0)) :=
    (hall _).mp hmem
  have hfac : InFAC0 (fun x : Fin 1 → ℕ => cmodn n (x 0) (x 0)) :=
    lemma_TACFAC_i ((tac0Rule_esbDefinable_iff n).mp hdef)
  exact cmodn_not_inFAC0 hn hfac

/-- **Refutation of Lemma `precompleteness` (`ArXiv_ICALP.tex:3290-3292`,
`arXiv:2605.23805`)**: for every `n > 1`, `esb`-definability in `TAC⁰[n]` is NOT closed under
`ℓ-nODE` from `b = 0` and an `esb`-definable `{0, 1}`-valued `k`. -/
theorem not_precompleteness {n : ℕ} (hn : 1 < n) :
    ¬ (∀ (k f : (Fin 2 → ℕ) → ℕ),
      IsEsbDefinable (tac0RuleSpec n) 0 k →
      IsLengthNODE n f (fun _ => 0) k →
      IsEsbDefinable (tac0RuleSpec n) 0 f) := by
  intro hpre
  let k : (Fin 2 → ℕ) → ℕ := fun a => bit (len (a 0)) (a 1)
  let f : (Fin 2 → ℕ) → ℕ := fun a => cmodn n (a 0) (a 1)
  have hk_acdl : InACDL k := (InODEAlg.proj 0).len.bit (.proj 1)
  have hk_def : IsEsbDefinable (tac0RuleSpec n) 0 k :=
    (tac0Rule_esbDefinable_iff n).mpr (lemma_FACTAC (inFAC0_iff_inACDL.mpr hk_acdl))
  have hf_def : IsEsbDefinable (tac0RuleSpec n) 0 f :=
    hpre k f hk_def (isLengthNODE_cmodn hn)
  have hf_acdl : InACDL f :=
    inFAC0_iff_inACDL.mp (lemma_TACFAC_i ((tac0Rule_esbDefinable_iff n).mp hf_def))
  have hdiag_acdl : InACDL (fun x : Fin 1 → ℕ => cmodn n (x 0) (x 0)) := by
    have hc := InODEAlg.comp hf_acdl
      (hs := fun _ : Fin 2 => fun x : Fin 1 → ℕ => x 0) (fun _ => .proj 0)
    simpa [f] using hc
  exact cmodn_not_inFAC0 hn (inFAC0_iff_inACDL.mpr hdiag_acdl)

/-- Unconditional non-vacuity and consistency witness for `TAC⁰`, `TAC⁰[n]`, and `TACn⁰`:
all three theories are consistent (`⊬ ⊥`), and for every `n > 1` the counterexample pair
`(k(x, y) = bit(|x|, y), cmodn n)` satisfies every hypothesis of `completeness` /
`precompleteness` while failing `IsEsbDefinable (tac0RuleSpec n) 0`. -/
theorem tac0Rule_nonvacuous {n : ℕ} (hn : 1 < n) :
    (¬ Derives tac0Spec [] [⊥]) ∧
    (¬ Derives (tac0RuleSpec n) [] [⊥]) ∧
    (¬ Derives (tacNSpec n) [] [⊥]) ∧
    (InFAC0Mod n (fun x : Fin 1 → ℕ => cmodn n (x 0) (x 0)) ∧
      ¬ IsEsbDefinable (tac0RuleSpec n) 0 (fun x : Fin 1 → ℕ => cmodn n (x 0) (x 0))) := by
  refine ⟨?_, ?_, ?_, (th_FACCn hn).mpr (cmodn_diag_inAlgNODE hn), ?_⟩
  · intro h
    obtain ⟨_, hm, hr⟩ := tac0_nat_sound h (fun _ => 0) (fun _ h0 => nomatch h0)
    rw [List.mem_singleton.mp hm] at hr; exact hr
  · intro h
    obtain ⟨_, hm, hr⟩ :=
      tac0_nat_sound ((tac0Rule_derives_iff_tac0_derives n).mp h) (fun _ => 0)
        (fun _ h0 => nomatch h0)
    rw [List.mem_singleton.mp hm] at hr; exact hr
  · intro h
    obtain ⟨_, hm, hr⟩ := tacN_nat_sound hn h (fun _ => 0) (fun _ h0 => nomatch h0)
    rw [List.mem_singleton.mp hm] at hr; exact hr
  · intro hdef
    exact cmodn_not_inFAC0 hn (lemma_TACFAC_i ((tac0Rule_esbDefinable_iff n).mp hdef))

/-! ### Compiling Witnesses for `Formalization Notes` -/

/-- Source note (`ArXiv_ICALP.tex:243`): the text writes `x # y = 2^{ℓ(y)} · x + y` instead of
Buss's smash `2^{ℓ(x) · ℓ(y)}`; the former is neither commutative nor satisfies
`ℓ(x # y) = ℓ(x) · ℓ(y) + 1` (axiom `ax13`, `ArXiv_ICALP.tex:2184`). -/
theorem smash_typo_noncomm_and_length :
    let typoSmash : ℕ → ℕ → ℕ := fun x y => 2 ^ len y * x + y
    typoSmash 2 1 ≠ typoSmash 1 2 ∧ len (typoSmash 2 2) ≠ len 2 * len 2 + 1 := by
  decide

/-- Source note (`ArXiv_ICALP.tex:2188`): the literal axiom `ax17` (`|a| = |b| → a # b = b # c`)
is false in `ℕ` at `(a, b, c) = (1, 1, 0)`; the intended congruence is `|a| = |b| →
  a # c = b # c`. -/
theorem ax17_literal_false_in_nat :
    ¬ (∀ a b c : ℕ, len a = len b → smash a b = smash b c) := by
  intro h
  have h1 := h 1 1 0 rfl
  have h2 : smash 1 1 = 2 := by decide
  have h3 : smash 1 0 = 1 := by decide
  omega

/-- Source note (`ArXiv_ICALP.tex:1713`, Remark `remark:nonstrict`): allowing arbitrary `ℕ`-valued
`k : ℕ^{p+1} → ℕ` (rather than `{0, 1}`-valued `k`) causes the non-strict recurrence
`f(x+1) = f(x) + (ℓ(x+1) - ℓ(x)) · (-n · sg(f(x) - (n - 2)) · k(x) + k(x))` to take negative
values at `n = 3, g = 0, k = 2, x = 2`, disagreeing with `(0 + 2 + 2) % 3 = 1`. -/
theorem remark_nonstrict_unbounded_k_false :
    let n : ℤ := 3
    let c : ℤ := n - 2
    let step : ℤ → ℤ := fun v => v + (-n * sg (v - c) * 2 + 2)
    step (step 0) = -2 ∧ step (step 0) ≠ ((0 + 2 + 2) % 3 : ℤ) := by
  decide

/-- Source note (`ArXiv_ICALP.tex:712`, Remark `remark:minimisation`): for `R(i) ↔ i = 1` at
`x = 1`, the literal `∃ i ≤ ℓ(x + 1)` guard yields `ℓ(1) - ℓ(f_μ(1)) = 0 ≠ 1`, whereas replacing
`ℓ(x + 1)` by `ℓ(x)` recovers the exact least witness `1`. -/
theorem mu_off_by_one_and_repair :
    let R : ℕ → Bool := fun i => decide (i = 1)
    let fTypo : ℕ → ℕ := Nat.rec 0 fun x prev =>
      prev + (len (x + 1) - len x) * (prev + if ∃ i ≤ len (x + 1), R i = true then 1 else 0)
    let fFixed : ℕ → ℕ := Nat.rec 0 fun x prev =>
      prev + (len (x + 1) - len x) * (prev + if ∃ i ≤ len x, R i = true then 1 else 0)
    len 1 - len (fTypo 1) = 0 ∧ len 1 - len (fFixed 1) = 1 := by
  decide

end

end Papers.arxiv_2605_23805
