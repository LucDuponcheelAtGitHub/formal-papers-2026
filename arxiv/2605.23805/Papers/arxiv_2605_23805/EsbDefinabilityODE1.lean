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


public import Papers.arxiv_2605_23805.EsbDefinabilityComp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Bit-Extensionality and Bit-Vector Helpers for `ℓ-ODE₁` (`arXiv:2605.23805`, Sec. 4.1)

This module proves bit-extensionality below `pad(1, x)` (`derives_bitExt_below_pad`) and
`esb`-definability of bit-vectors constructed via Bit Comprehension `(BC)` (`esbDefinable_zLow`).

## Main results

* `derives_bitExt_below_pad`: uniqueness of numbers `< pad(1, x)` from agreeing bits `< |x|`.
* `esbDefinable_zLow`: `esb`-definability of `∑_{u < |x|} 2^{|x| - 1 - u} · k(α(u), ȳ)` for
  `{0, 1}`-valued `esb`-definable `k`.
-/

namespace Papers.arxiv_2605_23805

open FirstOrder FirstOrder.Language

private theorem subst_zeroT {b : Bool} (σ : ℕ → (tacLang b).Term ℕ) :
    (zeroT (b := b)).subst σ = zeroT := by
  simp only [zeroT_eq_func, Term.subst]; congr 1; funext i; exact Fin.elim0 i

private theorem subst_oneT {b : Bool} (σ : ℕ → (tacLang b).Term ℕ) :
    (oneT (b := b)).subst σ = oneT := by
  simp only [oneT_eq_func, Term.subst]; congr 1; funext i; exact Fin.elim0 i

private theorem subst_bitT {b : Bool} (i a : (tacLang b).Term ℕ) (σ : ℕ → (tacLang b).Term ℕ) :
    (bitT i a).subst σ = bitT (i.subst σ) (a.subst σ) := by
  simp only [mod2T_eq_sub, twoMulT_eq_add, subst_subT, subst_addT, subst_div2T,
    subst_mspT]

private theorem subst_neF {b : Bool} (t₁ t₂ : (tacLang b).Term ℕ) (σ : ℕ → (tacLang b).Term ℕ) :
    (neF t₁ t₂).subst σ = neF (t₁.subst σ) (t₂.subst σ) := by
  change ((eqF t₁ t₂).not).subst σ = _; rw [subst_not, subst_eqF]

private theorem subst_ltF {b : Bool} (t₁ t₂ : (tacLang b).Term ℕ) (σ : ℕ → (tacLang b).Term ℕ) :
    (ltF t₁ t₂).subst σ = ltF (t₁.subst σ) (t₂.subst σ) := by
  change (leF t₁ t₂ ⊓ neF t₁ t₂).subst σ = _; rw [subst_inf, subst_leF, subst_neF]

private theorem subst_sup {L : FirstOrder.Language} (φ ψ : L.Formula ℕ) (σ : ℕ → L.Term ℕ) :
    (φ ⊔ ψ).subst σ = φ.subst σ ⊔ ψ.subst σ := rfl

private theorem term_relabel_inl_varFinsetLeft_sub' {L : FirstOrder.Language} (u : L.Term ℕ) :
    (u.relabel (Sum.inl : ℕ → ℕ ⊕ Fin 0)).varFinsetLeft ⊆ u.varFinset := by
  induction u with
  | var z => simp [Term.relabel, Term.varFinsetLeft, Term.varFinset]
  | func _ us ih =>
    intro z hz
    simp only [Term.relabel, Term.varFinsetLeft, Term.varFinset,
      Finset.mem_biUnion, Finset.mem_univ, true_and] at hz ⊢
    obtain ⟨k, hk⟩ := hz
    exact ⟨k, ih k hk⟩

private theorem fv_inf {L : FirstOrder.Language} (φ ψ : L.Formula ℕ) :
    (φ ⊓ ψ).freeVarFinset = φ.freeVarFinset ∪ ψ.freeVarFinset := by
  change ((φ.imp ψ.not).not).freeVarFinset = _
  simp [BoundedFormula.freeVarFinset]

private theorem fv_imp {L : FirstOrder.Language} (φ ψ : L.Formula ℕ) :
    (φ.imp ψ).freeVarFinset = φ.freeVarFinset ∪ ψ.freeVarFinset := rfl

private theorem fv_not {L : FirstOrder.Language} (φ : L.Formula ℕ) :
    φ.not.freeVarFinset = φ.freeVarFinset := by
  change (φ.imp ⊥).freeVarFinset = _
  simp [BoundedFormula.freeVarFinset]

private theorem fv_iff {L : FirstOrder.Language} (φ ψ : L.Formula ℕ) :
    (φ.iff ψ).freeVarFinset = φ.freeVarFinset ∪ ψ.freeVarFinset := by
  change ((φ.imp ψ) ⊓ (ψ.imp φ)).freeVarFinset = _
  rw [fv_inf, fv_imp, fv_imp]
  ext v; simp

private theorem fv_leF {b : Bool} (t u : (tacLang b).Term ℕ) :
    (leF t u).freeVarFinset ⊆ t.varFinset ∪ u.varFinset := by
  intro v hv
  simp only [leF_eq_rel, Relations.formula, Relations.boundedFormula, BoundedFormula.freeVarFinset,
    Finset.mem_biUnion, Finset.mem_univ, true_and] at hv
  obtain ⟨j, hj⟩ := hv
  rw [Finset.mem_union]
  fin_cases j
  · exact Or.inl (term_relabel_inl_varFinsetLeft_sub' t hj)
  · exact Or.inr (term_relabel_inl_varFinsetLeft_sub' u hj)

private theorem fv_eqF {b : Bool} (t u : (tacLang b).Term ℕ) :
    (eqF t u).freeVarFinset ⊆ t.varFinset ∪ u.varFinset := by
  intro v hv
  simp only [eqF_eq_equal, Term.equal, Term.bdEqual, BoundedFormula.freeVarFinset,
    Finset.mem_union] at hv
  rw [Finset.mem_union]
  rcases hv with h1 | h2
  · exact Or.inl (term_relabel_inl_varFinsetLeft_sub' t h1)
  · exact Or.inr (term_relabel_inl_varFinsetLeft_sub' u h2)

private theorem fv_neF {b : Bool} (t u : (tacLang b).Term ℕ) :
    (neF t u).freeVarFinset ⊆ t.varFinset ∪ u.varFinset := by
  change (eqF t u).not.freeVarFinset ⊆ _; rw [fv_not]; exact fv_eqF t u

private theorem fv_ltF {b : Bool} (t u : (tacLang b).Term ℕ) :
    (ltF t u).freeVarFinset ⊆ t.varFinset ∪ u.varFinset := by
  change (leF t u ⊓ neF t u).freeVarFinset ⊆ _; rw [fv_inf]
  exact Finset.union_subset (fv_leF t u) (fv_neF t u)

private theorem term_subst_ite_notMem {b : Bool} {x : ℕ} {t s : (tacLang b).Term ℕ}
    (h : x ∉ t.varFinset) : t.subst (fun y => if y = x then s else Term.var y) = t := by
  rw [term_subst_congr (σ₂ := Term.var) fun y hy => by
    have : y ≠ x := fun heq => h (heq ▸ hy); simp [this], term_subst_var]

private theorem subst1_self' {b : Bool} (x : ℕ) (φ : (tacLang b).Formula ℕ) :
    subst1 x (varT x) φ = φ := by
  have hfn : (fun y => if y = x then (Term.var x : (tacLang b).Term ℕ) else Term.var y) =
      Term.var := by funext y; by_cases hy : y = x <;> simp [hy]
  change φ.subst _ = _; rw [hfn, formula_subst_var]

private theorem derives_allVar' {T : TheorySpec} (x : ℕ) (φ : (tacLang T.hasCmod).Formula ℕ)
    (h : Derives T [] [φ]) : Derives T [] [allVar x φ] :=
  .allR x x φ (fun _ hm => nomatch hm) (fun _ hm => nomatch hm)
    (not_mem_freeVarFinset_allVar x φ) (by rwa [subst1_self'])

private theorem cut1 {T : TheorySpec} {Γ Δ : List ((tacLang T.hasCmod).Formula ℕ)}
    (φ : (tacLang T.hasCmod).Formula ℕ) (h1 : Derives T Γ [φ]) (h2 : Derives T (φ :: Γ) Δ) :
    Derives T Γ Δ :=
  .cut φ (h1.weakR_subset (by simp)) h2

private theorem cutHead {T : TheorySpec} {Γ Δ : List ((tacLang T.hasCmod).Formula ℕ)}
    {φ : (tacLang T.hasCmod).Formula ℕ} (h1 : Derives T Γ (φ :: Δ)) (h2 : Derives T (φ :: Γ) Δ) :
    Derives T Γ Δ :=
  .cut φ h1 h2

private theorem bitT_varFinset_eq {b : Bool} (i a : ℕ) :
    (bitT (b := b) (varT i) (varT a)).varFinset = {a, i} := by
  ext v; simp [div2T_eq_func, mspT_eq_func, addT_eq_func, Term.varFinset]

private theorem fv_lt_pad {b : Bool} {j z x : ℕ} (hz : z < j) (hx : x < j) :
    j ∉ (ltF (b := b) (varT z) (padT oneT (varT x))).freeVarFinset := fun hmem => by
  rcases Finset.mem_union.mp (fv_ltF _ _ hmem) with h1 | h2
  · simp [Term.varFinset] at h1; omega
  · simp [oneT_eq_func, Term.varFinset] at h2; omega

private theorem fv_bdAllLt_bit_iff {b : Bool} {j iVar x a c : ℕ}
    (hx : x < j) (ha : a < j) (hc : c < j) :
    j ∉ (bdAllLt (b := b) iVar (lenT (varT x))
      ((eqF (bitT (varT iVar) (varT a)) oneT).iff
        (eqF (bitT (varT iVar) (varT c)) oneT))).freeVarFinset := fun hmem => by
  have hsub := Finset.mem_erase.mp (freeVarFinset_allVar_subset iVar _ hmem)
  have h2 := hsub.2
  rw [fv_imp, fv_imp, fv_iff, Finset.mem_union, Finset.mem_union, Finset.mem_union] at h2
  rcases h2 with hle | hne | (he1 | he2)
  · rcases Finset.mem_union.mp (fv_leF _ _ hle) with h | h
    · simp only [Term.varFinset, Finset.mem_singleton] at h; exact absurd h hsub.1
    · simp [Term.varFinset] at h; omega
  · rcases Finset.mem_union.mp (fv_neF _ _ hne) with h | h
    · simp only [Term.varFinset, Finset.mem_singleton] at h; exact absurd h hsub.1
    · simp [Term.varFinset] at h; omega
  · rcases Finset.mem_union.mp (fv_eqF _ _ he1) with h | h
    · rw [bitT_varFinset_eq, Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | h'
      · omega
      · exact absurd h' hsub.1
    · simp [Term.varFinset] at h
  · rcases Finset.mem_union.mp (fv_eqF _ _ he2) with h | h
    · rw [bitT_varFinset_eq, Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | h'
      · omega
      · exact absurd h' hsub.1
    · simp [Term.varFinset] at h

private theorem derives_basic {T : TheorySpec} {φ : (tacLang T.hasCmod).Formula ℕ}
    (hφ : φ ∈ basicAxiomList T.hasCmod) (σ : ℕ → (tacLang T.hasCmod).Term ℕ)
    {Γ' Δ' : List ((tacLang T.hasCmod).Formula ℕ)} : Derives T Γ' (φ.subst σ :: Δ') :=
  (Derives.basicAx φ hφ σ).weakL_subset (by simp) |>.weakR_subset (by simp)

private theorem derives_len_le_of_lt_pad {T : TheorySpec} {x : ℕ}
    (u : (tacLang T.hasCmod).Term ℕ) {Γ' Δ' : List ((tacLang T.hasCmod).Formula ℕ)}
    (hlt : Derives T Γ' (ltF u (padT oneT (varT x)) :: Δ')) :
    Derives T Γ' (leF (lenT u) (lenT (varT x)) :: Δ') := by
  have hmem : (ltF (varT 0) (padT oneT (varT 1))).iff (leF (lenT (varT 0)) (lenT (varT 1))) ∈
      basicAxiomList T.hasCmod := by simp [basicAxiomList_eq_axioms]
  have hax : Derives T Γ' ((ltF u (padT oneT (varT x))).iff (leF (lenT u) (lenT (varT x))) ::
      leF (lenT u) (lenT (varT x)) :: Δ') := by
    have h0 := derives_basic hmem (fun | 0 => u | 1 => varT x | k => varT k)
      (Γ' := Γ') (Δ' := leF (lenT u) (lenT (varT x)) :: Δ')
    simp only [subst_iff, subst_ltF, subst_leF, subst_padT, subst_oneT, subst_lenT,
      subst_varT] at h0
    exact h0
  exact cutHead hax (Derives.iffL1 (hlt.weakR_subset (by intro ψ hψ; simp at hψ ⊢; tauto))
    (Derives.of_mem List.mem_cons_self List.mem_cons_self))

private theorem derives_zero_ne_one {T : TheorySpec}
    {Γ' Δ' : List ((tacLang T.hasCmod).Formula ℕ)} :
    Derives T (eqF zeroT oneT :: Γ') Δ' := by
  have hmem2 : neF (varT 0) (addT (varT 0) oneT) ∈ basicAxiomList T.hasCmod := by
    simp [basicAxiomList_eq_axioms]
  have hmem21 : eqF (addT (varT 0) (varT 1)) (addT (varT 1) (varT 0)) ∈
      basicAxiomList T.hasCmod := by simp [basicAxiomList_eq_axioms]
  have hmem22 : eqF (addT (varT 0) zeroT) (varT 0) ∈ basicAxiomList T.hasCmod := by
    simp [basicAxiomList_eq_axioms]
  have hne : Derives T (eqF zeroT oneT :: Γ') (neF zeroT (addT zeroT oneT) :: Δ') := by
    have h0 := derives_basic hmem2 (fun | 0 => zeroT | k => varT k)
      (Γ' := eqF zeroT oneT :: Γ') (Δ' := Δ')
    simp only [subst_neF, subst_addT, subst_oneT, subst_varT] at h0; exact h0
  have hcomm : Derives T (eqF zeroT oneT :: Γ') (eqF (addT zeroT oneT) (addT oneT zeroT) :: Δ')
    := by
    have h0 := derives_basic hmem21 (fun | 0 => zeroT | 1 => oneT | k => varT k)
      (Γ' := eqF zeroT oneT :: Γ') (Δ' := Δ')
    simp only [subst_eqF, subst_addT, subst_varT] at h0; exact h0
  have hadd0 : Derives T (eqF zeroT oneT :: Γ') (eqF (addT oneT zeroT) oneT :: Δ') := by
    have h0 := derives_basic hmem22 (fun | 0 => oneT | k => varT k)
      (Γ' := eqF zeroT oneT :: Γ') (Δ' := Δ')
    simp only [subst_eqF, subst_addT, subst_zeroT, subst_varT] at h0; exact h0
  have h1eq : Derives T (eqF zeroT oneT :: Γ') (eqF oneT (addT zeroT oneT) :: Δ') :=
    .cut (eqF (addT zeroT oneT) oneT)
      ((Derives.eqTrans (addT zeroT oneT) (addT oneT zeroT) oneT hcomm hadd0).weakR_subset
        (by intro ψ hψ; simp at hψ ⊢; tauto))
      (Derives.eqSymm _ _)
  have h0eq : Derives T (eqF zeroT oneT :: Γ') (eqF zeroT (addT zeroT oneT) :: Δ') :=
    Derives.eqTrans zeroT oneT (addT zeroT oneT)
      (Derives.of_mem List.mem_cons_self List.mem_cons_self) h1eq
  exact cutHead hne (Derives.notL (h0eq.weakR_subset (by intro ψ hψ; simp at hψ ⊢; tauto)))

private theorem derives_bit_eq_of_iff {T : TheorySpec} (u a b : (tacLang T.hasCmod).Term ℕ)
    {Γ' Δ' : List ((tacLang T.hasCmod).Formula ℕ)}
    (hiff : Derives T Γ' (((eqF (bitT u a) oneT).iff (eqF (bitT u b) oneT)) :: Δ')) :
    Derives T Γ' (eqF (bitT u a) (bitT u b) :: Δ') := by
  have hmem : eqF (bitT (varT 1) (varT 0)) zeroT ⊔ eqF (bitT (varT 1) (varT 0)) oneT ∈
      basicAxiomList T.hasCmod := by simp [basicAxiomList_eq_axioms]
  have hba : Derives T Γ' ((eqF (bitT u a) zeroT ⊔ eqF (bitT u a) oneT) :: Δ') := by
    have h0 := derives_basic hmem (fun | 0 => a | 1 => u | k => varT k) (Γ' := Γ') (Δ' := Δ')
    simp only [subst_sup, subst_eqF, subst_bitT, subst_zeroT, subst_oneT, subst_varT] at h0
    exact h0
  have hbb : Derives T Γ' ((eqF (bitT u b) zeroT ⊔ eqF (bitT u b) oneT) :: Δ') := by
    have h0 := derives_basic hmem (fun | 0 => b | 1 => u | k => varT k) (Γ' := Γ') (Δ' := Δ')
    simp only [subst_sup, subst_eqF, subst_bitT, subst_zeroT, subst_oneT, subst_varT] at h0
    exact h0
  refine .cut (eqF (bitT u a) zeroT ⊔ eqF (bitT u a) oneT)
    (hba.weakR_subset (by intro ψ hψ; simp at hψ ⊢; tauto)) (Derives.orL ?_ ?_)
  · refine .cut (eqF (bitT u b) zeroT ⊔ eqF (bitT u b) oneT)
      ((Derives.weakL _ hbb).weakR_subset (by intro ψ hψ; simp at hψ ⊢; tauto))
      (Derives.orL ?_ ?_)
    · exact Derives.eqTrans (bitT u a) zeroT (bitT u b)
        (Derives.of_mem (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self)
        (.cut (eqF (bitT u b) zeroT) (Derives.of_mem List.mem_cons_self List.mem_cons_self)
          (Derives.eqSymm _ _))
    · have ha1 : Derives T (eqF (bitT u b) oneT :: eqF (bitT u a) zeroT :: Γ')
          (eqF (bitT u a) oneT :: eqF (bitT u a) (bitT u b) :: Δ') :=
        .cut ((eqF (bitT u a) oneT).iff (eqF (bitT u b) oneT))
          ((Derives.weakL _ (Derives.weakL _ hiff)).weakR_subset
            (by intro ψ hψ; simp at hψ ⊢; tauto))
          (Derives.iffL2 (Derives.of_mem List.mem_cons_self List.mem_cons_self)
            (Derives.of_mem List.mem_cons_self List.mem_cons_self))
      have h01 : Derives T (eqF (bitT u b) oneT :: eqF (bitT u a) zeroT :: Γ')
          (eqF zeroT oneT :: eqF (bitT u a) (bitT u b) :: Δ') :=
        Derives.eqTrans zeroT (bitT u a) oneT
          (.cut (eqF (bitT u a) zeroT)
            (Derives.of_mem (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self)
            (Derives.eqSymm _ _)) ha1
      exact cutHead h01 derives_zero_ne_one
  · have hb1 : Derives T (eqF (bitT u a) oneT :: Γ')
        (eqF (bitT u b) oneT :: eqF oneT (bitT u b) :: Δ') :=
      .cut ((eqF (bitT u a) oneT).iff (eqF (bitT u b) oneT))
        ((Derives.weakL _ hiff).weakR_subset (by intro ψ hψ; simp at hψ ⊢; tauto))
        (Derives.iffL1 (Derives.of_mem List.mem_cons_self List.mem_cons_self)
          (Derives.of_mem List.mem_cons_self List.mem_cons_self))
    exact Derives.eqTrans (bitT u a) oneT (bitT u b)
      (Derives.of_mem List.mem_cons_self List.mem_cons_self)
      (.cut (eqF (bitT u b) oneT) hb1 (Derives.eqSymm _ _))

private theorem derives_not_lt_len {T : TheorySpec} {x iVar a b : ℕ}
    (hix : iVar ≠ x) (hia : iVar ≠ a) (hib : iVar ≠ b) :
    Derives T
      [ltF (lenT (varT a)) (lenT (varT b)),
       ltF (varT a) (padT oneT (varT x)),
       ltF (varT b) (padT oneT (varT x)),
       bdAllLt iVar (lenT (varT x))
         ((eqF (bitT (varT iVar) (varT a)) oneT).iff (eqF (bitT (varT iVar) (varT b)) oneT))]
      [] := by
  let Γ' : List ((tacLang T.hasCmod).Formula ℕ) :=
    [ltF (lenT (varT a)) (lenT (varT b)),
     ltF (varT a) (padT oneT (varT x)),
     ltF (varT b) (padT oneT (varT x)),
     bdAllLt iVar (lenT (varT x))
       ((eqF (bitT (varT iVar) (varT a)) oneT).iff (eqF (bitT (varT iVar) (varT b)) oneT))]
  have hlb_le_x : Derives T Γ' [leF (lenT (varT b)) (lenT (varT x))] :=
    derives_len_le_of_lt_pad (varT b) (Derives.of_mem (by simp [Γ']) List.mem_cons_self)
  have hmem4 : (leF (varT 0) (varT 1) ⊓ neF (varT 0) (varT 1)).iff
      (leF (addT (varT 0) oneT) (varT 1)) ∈ basicAxiomList T.hasCmod := by
        simp [basicAxiomList_eq_axioms]
  have hla1_le_lb : Derives T Γ' [leF (addT (lenT (varT a)) oneT) (lenT (varT b))] := by
    have h4 : Derives T Γ' [(ltF (lenT (varT a)) (lenT (varT b))).iff
        (leF (addT (lenT (varT a)) oneT) (lenT (varT b)))] := by
      have h0 := derives_basic hmem4 (fun | 0 => lenT (varT a) | 1 => lenT (varT b) | k => varT k)
        (Γ' := Γ') (Δ' := [])
      simp only [subst_iff, subst_inf, subst_leF, subst_neF, subst_addT, subst_oneT,
        subst_varT] at h0
      exact h0
    exact cut1 _ h4 (Derives.iffL1 (Derives.of_mem (by simp [Γ']) List.mem_cons_self)
      (Derives.of_mem List.mem_cons_self List.mem_cons_self))
  have hmem0le : leF zeroT (varT 0) ∈ basicAxiomList T.hasCmod := by simp [basicAxiomList_eq_axioms]
  have hmem25 : (leF (addT (varT 0) (varT 1)) (addT (varT 0) (varT 2))).iff
      (leF (varT 1) (varT 2)) ∈ basicAxiomList T.hasCmod := by simp [basicAxiomList_eq_axioms]
  have hmem21 : eqF (addT (varT 0) (varT 1)) (addT (varT 1) (varT 0)) ∈
      basicAxiomList T.hasCmod := by simp [basicAxiomList_eq_axioms]
  have hmem_sub_add : (leF (varT 1) (varT 0)).imp
      (eqF (addT (subT (varT 0) (varT 1)) (varT 1)) (varT 0)) ∈
      basicAxiomList T.hasCmod := by simp [basicAxiomList_eq_axioms]
  have h1_le_lb : Derives T Γ' [leF oneT (lenT (varT b))] := by
    have hmem19 : leF (varT 0) (addT (varT 0) (varT 1)) ∈ basicAxiomList T.hasCmod := by
      simp [basicAxiomList_eq_axioms]
    have h19 : Derives T Γ' [leF oneT (addT oneT (lenT (varT a)))] := by
      have h0 := derives_basic hmem19 (fun | 0 => oneT | 1 => lenT (varT a) | k => varT k)
        (Γ' := Γ') (Δ' := [])
      simp only [subst_leF, subst_addT, subst_varT] at h0; exact h0
    have hcomm : Derives T Γ' [eqF (addT oneT (lenT (varT a))) (addT (lenT (varT a)) oneT)] := by
      have h0 := derives_basic hmem21 (fun | 0 => oneT | 1 => lenT (varT a) | k => varT k)
        (Γ' := Γ') (Δ' := [])
      simp only [subst_eqF, subst_addT, subst_varT] at h0; exact h0
    let w := max (a + 1) (b + 1)
    have hsub : ∀ u : (tacLang T.hasCmod).Term ℕ, subst1 w u (leF oneT (varT w)) = leF oneT u :=
      fun u => by
        change (leF oneT (varT w)).subst _ = _
        rw [subst_leF, subst_oneT, subst_varT]; simp
    have h1_le_a1 : Derives T Γ' [leF oneT (addT (lenT (varT a)) oneT)] := by
      have hr := Derives.eqRewriteR w _ _ (leF oneT (varT w)) hcomm (by rwa [hsub])
      rwa [hsub] at hr
    exact derives_leTrans _ _ _ h1_le_a1 hla1_le_lb
  let m : (tacLang T.hasCmod).Term ℕ := subT (lenT (varT b)) oneT
  have hm1_eq_lb : Derives T Γ' [eqF (addT m oneT) (lenT (varT b))] := by
    have hax : Derives T Γ' [(leF oneT (lenT (varT b))).imp (eqF (addT m oneT) (lenT (varT b)))]
      := by
      have h0 := derives_basic hmem_sub_add (fun | 0 => lenT (varT b) | 1 => oneT | k => varT k)
        (Γ' := Γ') (Δ' := [])
      simp only [subst_imp, subst_leF, subst_eqF, subst_addT, subst_subT, subst_varT] at h0
      exact h0
    exact Derives.mp hax h1_le_lb
  have hb_ne_0 : Derives T Γ' [neF (varT b) zeroT] := by
    refine Derives.notR ?_
    have hmem9 : eqF (lenT zeroT) zeroT ∈ basicAxiomList T.hasCmod := by
      simp [basicAxiomList_eq_axioms]
    have h9 : Derives T (eqF (varT b) zeroT :: Γ') [eqF (lenT zeroT) zeroT] := by
      have h0 := derives_basic hmem9 (fun k => varT k) (Γ' := eqF (varT b) zeroT :: Γ') (Δ' := [])
      simp only [subst_eqF, subst_lenT, subst_zeroT] at h0; exact h0
    let w := b + 1
    have hsub_len : ∀ u : (tacLang T.hasCmod).Term ℕ,
        subst1 w u (eqF (lenT (varT b)) (lenT (varT w))) = eqF (lenT (varT b)) (lenT u) :=
      fun u => by
        change (eqF (lenT (varT b)) (lenT (varT w))).subst _ = _
        rw [subst_eqF, subst_lenT, subst_lenT, subst_varT, subst_varT]
        simp [show b ≠ w by omega]
    have hlb0 : Derives T (eqF (varT b) zeroT :: Γ') [eqF (lenT (varT b)) zeroT] :=
      Derives.eqTrans (lenT (varT b)) (lenT zeroT) zeroT
        (by
          have hr : Derives T (eqF (varT b) zeroT :: Γ')
              [subst1 w zeroT (eqF (lenT (varT b)) (lenT (varT w)))] :=
            Derives.eqRewriteR w (varT b) zeroT (eqF (lenT (varT b)) (lenT (varT w)))
              (Derives.of_mem List.mem_cons_self List.mem_cons_self)
              (by rw [hsub_len]; exact (Derives.eqRefl _).weakL_subset (by simp))
          rwa [hsub_len] at hr) h9
    have h1_le_0 : Derives T (eqF (varT b) zeroT :: Γ') [leF oneT zeroT] := by
      have hsub : ∀ u : (tacLang T.hasCmod).Term ℕ,
          subst1 w u (leF oneT (varT w)) = leF oneT u := fun u => by
        change (leF oneT (varT w)).subst _ = _
        rw [subst_leF, subst_oneT, subst_varT]; simp
      have hr := Derives.eqRewriteR w (lenT (varT b)) zeroT (leF oneT (varT w)) hlb0
        (by rw [hsub]; exact .weakL _ h1_le_lb)
      rwa [hsub] at hr
    have h0_le_1 : Derives T (eqF (varT b) zeroT :: Γ') [leF zeroT oneT] := by
      have h0 := derives_basic hmem0le (fun | 0 => oneT | k => varT k)
        (Γ' := eqF (varT b) zeroT :: Γ') (Δ' := [])
      simp only [subst_leF, subst_zeroT, subst_varT] at h0; exact h0
    have hmem7 : (leF (varT 0) (varT 1) ⊓ leF (varT 1) (varT 0)).imp (eqF (varT 0) (varT 1)) ∈
        basicAxiomList T.hasCmod := by simp [basicAxiomList_eq_axioms]
    have h01 : Derives T (eqF (varT b) zeroT :: Γ') [eqF zeroT oneT] :=
      Derives.mp (by
        have h0 := derives_basic hmem7 (fun | 0 => zeroT | 1 => oneT | k => varT k)
          (Γ' := eqF (varT b) zeroT :: Γ') (Δ' := [])
        simp only [subst_imp, subst_inf, subst_leF, subst_eqF, subst_varT] at h0; exact h0)
        (Derives.andR h0_le_1 h1_le_0)
    exact cut1 _ h01 derives_zero_ne_one
  have hbm_eq_1 : Derives T Γ' [eqF (bitT m (varT b)) oneT] := by
    have hmem_msb : (neF (varT 0) zeroT).imp
        (eqF (bitT (subT (lenT (varT 0)) oneT) (varT 0)) oneT) ∈
        basicAxiomList T.hasCmod := by simp [basicAxiomList_eq_axioms]
    have hax : Derives T Γ' [(neF (varT b) zeroT).imp (eqF (bitT m (varT b)) oneT)] := by
      have h0 := derives_basic hmem_msb (fun | 0 => varT b | k => varT k) (Γ' := Γ') (Δ' := [])
      simp only [subst_imp, subst_neF, subst_eqF, subst_bitT] at h0
      simp only [subst_subT, subst_lenT, subst_zeroT, subst_oneT, subst_varT] at h0
      exact h0
    exact Derives.mp hax hb_ne_0
  have hla_le_m : Derives T Γ' [leF (lenT (varT a)) m] := by
    let w := max (a + 1) (b + 1)
    have hsub_r : ∀ u : (tacLang T.hasCmod).Term ℕ,
        subst1 w u (leF (addT (lenT (varT a)) oneT) (varT w)) =
          leF (addT (lenT (varT a)) oneT) u := fun u => by
      change (leF (addT (lenT (varT a)) oneT) (varT w)).subst _ = _
      rw [subst_leF, subst_addT, subst_lenT, subst_oneT, subst_varT, subst_varT]
      simp [show a ≠ w by omega]
    have hla1_le_m1 : Derives T Γ' [leF (addT (lenT (varT a)) oneT) (addT m oneT)] := by
      have hsym : Derives T Γ' [eqF (lenT (varT b)) (addT m oneT)] :=
        cut1 _ hm1_eq_lb (Derives.eqSymm _ _)
      have hr := Derives.eqRewriteR w _ _ (leF (addT (lenT (varT a)) oneT) (varT w)) hsym
        (by rwa [hsub_r])
      rwa [hsub_r] at hr
    have hcomm1 : Derives T Γ' [eqF (addT (lenT (varT a)) oneT) (addT oneT (lenT (varT a)))] := by
      have h0 := derives_basic hmem21 (fun | 0 => lenT (varT a) | 1 => oneT | k => varT k)
        (Γ' := Γ') (Δ' := [])
      simp only [subst_eqF, subst_addT, subst_varT] at h0; exact h0
    have hcomm2 : Derives T Γ' [eqF (addT m oneT) (addT oneT m)] := by
      have h0 := derives_basic hmem21 (fun | 0 => m | 1 => oneT | k => varT k)
        (Γ' := Γ') (Δ' := [])
      simp only [subst_eqF, subst_addT, subst_varT] at h0; exact h0
    have h1a_le_m1 : Derives T Γ' [leF (addT oneT (lenT (varT a))) (addT m oneT)] := by
      have hsub : ∀ u : (tacLang T.hasCmod).Term ℕ,
          subst1 w u (leF (varT w) (addT m oneT)) = leF u (addT m oneT) := fun u => by
        change (leF (varT w) (addT m oneT)).subst _ = _
        rw [subst_leF, subst_addT, subst_subT, subst_lenT, subst_oneT, subst_varT, subst_varT]
        simp [show b ≠ w by omega]; rfl
      have hr := Derives.eqRewriteR w _ _ (leF (varT w) (addT m oneT)) hcomm1 (by rwa [hsub])
      rwa [hsub] at hr
    have h1a_le_1m : Derives T Γ' [leF (addT oneT (lenT (varT a))) (addT oneT m)] := by
      have hsub : ∀ u : (tacLang T.hasCmod).Term ℕ,
          subst1 w u (leF (addT oneT (lenT (varT a))) (varT w)) =
            leF (addT oneT (lenT (varT a))) u := fun u => by
        change (leF (addT oneT (lenT (varT a))) (varT w)).subst _ = _
        rw [subst_leF, subst_addT, subst_oneT, subst_lenT, subst_varT, subst_varT]
        simp [show a ≠ w by omega]
      have hr := Derives.eqRewriteR w _ _ (leF (addT oneT (lenT (varT a))) (varT w)) hcomm2
        (by rwa [hsub])
      rwa [hsub] at hr
    have h25 : Derives T Γ' [(leF (addT oneT (lenT (varT a))) (addT oneT m)).iff
        (leF (lenT (varT a)) m)] := by
      have h0 := derives_basic hmem25 (fun | 0 => oneT | 1 => lenT (varT a) | 2 => m | k => varT k)
        (Γ' := Γ') (Δ' := [])
      simp only [subst_iff, subst_leF, subst_addT, subst_varT] at h0; exact h0
    exact cut1 _ h25 (Derives.iffL1 (h1a_le_1m.weakR_subset (by simp))
      (Derives.of_mem List.mem_cons_self List.mem_cons_self))
  have ham_eq_0 : Derives T Γ' [eqF (bitT m (varT a)) zeroT] := by
    have hmem_ge : (leF (lenT (varT 0)) (varT 1)).imp (eqF (bitT (varT 1) (varT 0)) zeroT) ∈
        basicAxiomList T.hasCmod := by simp [basicAxiomList_eq_axioms]
    have hax : Derives T Γ' [(leF (lenT (varT a)) m).imp (eqF (bitT m (varT a)) zeroT)] := by
      have h0 := derives_basic hmem_ge (fun | 0 => varT a | 1 => m | k => varT k)
        (Γ' := Γ') (Δ' := [])
      simp only [subst_imp, subst_leF, subst_eqF, subst_lenT, subst_bitT, subst_zeroT,
        subst_varT] at h0
      exact h0
    exact Derives.mp hax hla_le_m
  have hm_lt_x : Derives T Γ' [ltF m (lenT (varT x))] := by
    let w := max (b + 1) (x + 1)
    have hsub : ∀ u : (tacLang T.hasCmod).Term ℕ,
        subst1 w u (leF (varT w) (lenT (varT x))) = leF u (lenT (varT x)) := fun u => by
      change (leF (varT w) (lenT (varT x))).subst _ = _
      rw [subst_leF, subst_lenT, subst_varT, subst_varT]
      simp [show x ≠ w by omega]
    have hm1_le_x : Derives T Γ' [leF (addT m oneT) (lenT (varT x))] := by
      have hsym : Derives T Γ' [eqF (lenT (varT b)) (addT m oneT)] :=
        cut1 _ hm1_eq_lb (Derives.eqSymm _ _)
      have hr := Derives.eqRewriteR w _ _ (leF (varT w) (lenT (varT x))) hsym (by rwa [hsub])
      rwa [hsub] at hr
    have h4 : Derives T Γ' [(ltF m (lenT (varT x))).iff (leF (addT m oneT) (lenT (varT x)))] := by
      have h0 := derives_basic hmem4 (fun | 0 => m | 1 => lenT (varT x) | k => varT k)
        (Γ' := Γ') (Δ' := [])
      simp only [subst_iff, subst_inf, subst_leF, subst_neF, subst_addT, subst_oneT,
        subst_varT] at h0
      exact h0
    exact cut1 _ h4 (Derives.iffL2 (hm1_le_x.weakR_subset (by simp))
      (Derives.of_mem List.mem_cons_self List.mem_cons_self))
  have hiff_m : Derives T Γ' [(eqF (bitT m (varT a)) oneT).iff (eqF (bitT m (varT b)) oneT)] := by
    have hall : Derives T Γ' [bdAllLt iVar (lenT (varT x))
        ((eqF (bitT (varT iVar) (varT a)) oneT).iff (eqF (bitT (varT iVar) (varT b)) oneT))] :=
      Derives.of_mem (by simp [Γ']) List.mem_cons_self
    have hsub : subst1 iVar m ((leF (varT iVar) (lenT (varT x))).imp
        ((neF (varT iVar) (lenT (varT x))).imp
          ((eqF (bitT (varT iVar) (varT a)) oneT).iff
            (eqF (bitT (varT iVar) (varT b)) oneT)))) =
        (leF m (lenT (varT x))).imp ((neF m (lenT (varT x))).imp
          ((eqF (bitT m (varT a)) oneT).iff (eqF (bitT m (varT b)) oneT))) := by
      change ((leF (varT iVar) (lenT (varT x))).imp
        ((neF (varT iVar) (lenT (varT x))).imp
          ((eqF (bitT (varT iVar) (varT a)) oneT).iff
            (eqF (bitT (varT iVar) (varT b)) oneT)))).subst _ = _
      simp only [subst_imp, subst_leF, subst_neF, subst_iff, subst_eqF, subst_lenT, subst_bitT,
        subst_oneT, subst_varT, ite_true, ite_eq_right hix.symm, ite_eq_right hia.symm,
        ite_eq_right hib.symm]
    have hinst : Derives T Γ' [(leF m (lenT (varT x))).imp ((neF m (lenT (varT x))).imp
        ((eqF (bitT m (varT a)) oneT).iff (eqF (bitT m (varT b)) oneT)))] :=
      cut1 _ hall (.allL iVar m _ (by
        rw [hsub]; exact Derives.of_mem List.mem_cons_self List.mem_cons_self))
    have hle : Derives T Γ' [leF m (lenT (varT x))] :=
      cut1 _ hm_lt_x (Derives.andL (Derives.of_mem List.mem_cons_self List.mem_cons_self))
    have hne : Derives T Γ' [neF m (lenT (varT x))] :=
      cut1 _ hm_lt_x (Derives.andL (Derives.of_mem
        (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self))
    exact Derives.mp (Derives.mp hinst hle) hne
  have ham_eq_1 : Derives T Γ' [eqF (bitT m (varT a)) oneT] :=
    cut1 _ hiff_m (Derives.iffL2 (hbm_eq_1.weakR_subset (by simp))
      (Derives.of_mem List.mem_cons_self List.mem_cons_self))
  have h01 : Derives T Γ' [eqF zeroT oneT] :=
    Derives.eqTrans zeroT (bitT m (varT a)) oneT (cut1 _ ham_eq_0 (Derives.eqSymm _ _)) ham_eq_1
  exact cut1 _ h01 derives_zero_ne_one

public section

section GeneralODE1

variable {T : TheorySpec} {nMod : ℕ}

/-- Helper: bit-extensionality for numbers `< pad(1, x)`: in any `TAC⁰`-family theory `T`,
if `z₁ < pad(1, x)`, `z₂ < pad(1, x)`, and `∀ i < |x|, bit(i, z₁) = 1 ↔ bit(i, z₂) = 1`, then
`z₁ = z₂`. -/
theorem derives_bitExt_below_pad {z₁ z₂ x iVar : ℕ}
    (_hz12 : z₁ ≠ z₂) (_hz1x : z₁ ≠ x) (_hz2x : z₂ ≠ x)
    (hi1 : iVar ≠ z₁) (hi2 : iVar ≠ z₂) (hix : iVar ≠ x) :
    Derives T
      [ltF (varT z₁) (padT oneT (varT x)),
       ltF (varT z₂) (padT oneT (varT x)),
       bdAllLt iVar (lenT (varT x))
         ((eqF (bitT (varT iVar) (varT z₁)) oneT).iff (eqF (bitT (varT iVar) (varT z₂)) oneT))]
      [eqF (varT z₁) (varT z₂)] := by
  let Γ : List ((tacLang T.hasCmod).Formula ℕ) :=
    [ltF (varT z₁) (padT oneT (varT x)),
     ltF (varT z₂) (padT oneT (varT x)),
     bdAllLt iVar (lenT (varT x))
       ((eqF (bitT (varT iVar) (varT z₁)) oneT).iff (eqF (bitT (varT iVar) (varT z₂)) oneT))]
  have hbit_iff_u : ∀ (u : (tacLang T.hasCmod).Term ℕ) {Γ' Δ'},
      (bdAllLt iVar (lenT (varT x))
        ((eqF (bitT (varT iVar) (varT z₁)) oneT).iff
          (eqF (bitT (varT iVar) (varT z₂)) oneT))) ∈ Γ' →
      Derives T Γ' (ltF u (lenT (varT x)) :: Δ') →
      Derives T Γ' (((eqF (bitT u (varT z₁)) oneT).iff (eqF (bitT u (varT z₂)) oneT)) :: Δ') := by
    intro u Γ' Δ' hmemΓ hlt
    have hsub : subst1 iVar u ((leF (varT iVar) (lenT (varT x))).imp
        ((neF (varT iVar) (lenT (varT x))).imp
          ((eqF (bitT (varT iVar) (varT z₁)) oneT).iff
            (eqF (bitT (varT iVar) (varT z₂)) oneT)))) =
        (leF u (lenT (varT x))).imp ((neF u (lenT (varT x))).imp
          ((eqF (bitT u (varT z₁)) oneT).iff (eqF (bitT u (varT z₂)) oneT))) := by
      change ((leF (varT iVar) (lenT (varT x))).imp
        ((neF (varT iVar) (lenT (varT x))).imp
          ((eqF (bitT (varT iVar) (varT z₁)) oneT).iff
            (eqF (bitT (varT iVar) (varT z₂)) oneT)))).subst _ = _
      simp only [subst_imp, subst_leF, subst_neF, subst_iff, subst_eqF, subst_lenT, subst_bitT,
        subst_oneT, subst_varT, ite_true, ite_eq_right hix.symm, ite_eq_right hi1.symm,
        ite_eq_right hi2.symm]
    have hinst : Derives T Γ' (((leF u (lenT (varT x))).imp ((neF u (lenT (varT x))).imp
        ((eqF (bitT u (varT z₁)) oneT).iff (eqF (bitT u (varT z₂)) oneT)))) :: Δ') :=
      .cut (bdAllLt iVar (lenT (varT x))
        ((eqF (bitT (varT iVar) (varT z₁)) oneT).iff (eqF (bitT (varT iVar) (varT z₂)) oneT)))
        (Derives.of_mem hmemΓ List.mem_cons_self)
        (.allL iVar u _ (by
          rw [hsub]; exact Derives.of_mem List.mem_cons_self List.mem_cons_self))
    have hle : Derives T Γ' (leF u (lenT (varT x)) :: Δ') :=
      .cut (ltF u (lenT (varT x))) (hlt.weakR_subset (by intro ψ hψ; simp at hψ ⊢; tauto))
        (Derives.andL (Derives.of_mem List.mem_cons_self List.mem_cons_self))
    have hne : Derives T Γ' (neF u (lenT (varT x)) :: Δ') :=
      .cut (ltF u (lenT (varT x))) (hlt.weakR_subset (by intro ψ hψ; simp at hψ ⊢; tauto))
        (Derives.andL (Derives.of_mem
          (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self))
    exact Derives.mp (Derives.mp hinst hle) hne
  have hlen_eq : Derives T Γ [eqF (lenT (varT z₁)) (lenT (varT z₂))] := by
    have hmem6 : leF (varT 0) (varT 1) ⊔ leF (varT 1) (varT 0) ∈ basicAxiomList T.hasCmod := by
      simp [basicAxiomList_eq_axioms]
    have h6 : Derives T Γ [leF (lenT (varT z₁)) (lenT (varT z₂)) ⊔
        leF (lenT (varT z₂)) (lenT (varT z₁))] := by
      have h0 := derives_basic hmem6 (fun | 0 => lenT (varT z₁) | 1 => lenT (varT z₂) | k => varT k)
        (Γ' := Γ) (Δ' := [])
      simp only [subst_sup, subst_leF, subst_varT] at h0; exact h0
    refine cut1 _ h6 (Derives.orL ?_ ?_)
    · refine Derives.dne (Derives.notR ?_)
      have hlt : Derives T (neF (lenT (varT z₁)) (lenT (varT z₂)) ::
          leF (lenT (varT z₁)) (lenT (varT z₂)) :: Γ) [ltF (lenT (varT z₁)) (lenT (varT z₂))] :=
        Derives.andR (Derives.of_mem
            (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self)
          (Derives.of_mem List.mem_cons_self List.mem_cons_self)
      exact cut1 _ hlt ((derives_not_lt_len (T := T) hix hi1 hi2).weakL_subset (fun ψ hψ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
        rcases hψ with rfl | rfl | rfl | rfl
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            List.mem_cons_self))
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ List.mem_cons_self)))
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
        |>.weakR_subset (by simp))
    · refine Derives.dne (Derives.notR ?_)
      have hlt : Derives T (neF (lenT (varT z₁)) (lenT (varT z₂)) ::
          leF (lenT (varT z₂)) (lenT (varT z₁)) :: Γ) [ltF (lenT (varT z₂)) (lenT (varT z₁))] :=
        Derives.andR (Derives.of_mem
            (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self)
          (Derives.notR (cut1 (eqF (lenT (varT z₁)) (lenT (varT z₂)))
            (Derives.eqSymm (lenT (varT z₂)) (lenT (varT z₁)))
            ((Derives.notL (Γ := [eqF (lenT (varT z₁)) (lenT (varT z₂))])
              (Derives.of_mem List.mem_cons_self List.mem_cons_self)).weakL_subset
              (fun ψ hψ => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
                rcases hψ with rfl | rfl
                · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
                · exact List.mem_cons_self))))
      have hflip : Derives T Γ [bdAllLt iVar (lenT (varT x))
          ((eqF (bitT (varT iVar) (varT z₂)) oneT).iff (eqF (bitT (varT iVar) (varT z₁)) oneT))]
            := by
        let j := max (z₁ + 1) (max (z₂ + 1) (max (x + 1) (iVar + 1)))
        refine .allR iVar j _ (fun φ hφ hmem => by
          simp only [Γ, List.mem_cons, List.not_mem_nil, or_false] at hφ
          rcases hφ with rfl | rfl | rfl
          · exact fv_lt_pad (by omega) (by omega) hmem
          · exact fv_lt_pad (by omega) (by omega) hmem
          · exact fv_bdAllLt_bit_iff (by omega) (by omega) (by omega) hmem)
          (fun _ h => nomatch h) (fv_bdAllLt_bit_iff (by omega) (by omega) (by omega)) ?_
        have hsub : subst1 iVar (varT (b := T.hasCmod) j)
            ((leF (varT iVar) (lenT (varT x))).imp
              ((neF (varT iVar) (lenT (varT x))).imp
                ((eqF (bitT (varT iVar) (varT z₂)) oneT).iff
                  (eqF (bitT (varT iVar) (varT z₁)) oneT)))) =
            (leF (varT j) (lenT (varT x))).imp ((neF (varT j) (lenT (varT x))).imp
              ((eqF (bitT (varT j) (varT z₂)) oneT).iff
                (eqF (bitT (varT j) (varT z₁)) oneT))) := by
          change ((leF (varT iVar) (lenT (varT x))).imp
            ((neF (varT iVar) (lenT (varT x))).imp
              ((eqF (bitT (varT iVar) (varT z₂)) oneT).iff
                (eqF (bitT (varT iVar) (varT z₁)) oneT)))).subst _ = _
          simp only [subst_imp, subst_leF, subst_neF, subst_iff, subst_eqF, subst_lenT, subst_bitT,
            subst_oneT, subst_varT, ite_true, ite_eq_right hix.symm, ite_eq_right hi2.symm,
            ite_eq_right hi1.symm]
        rw [hsub]
        refine .impR _ _ (.impR _ _ ?_)
        have hlt_j : Derives T (neF (varT j) (lenT (varT x)) :: leF (varT j) (lenT (varT x)) :: Γ)
            [ltF (varT j) (lenT (varT x))] :=
          Derives.andR (Derives.of_mem
            (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self)
            (Derives.of_mem List.mem_cons_self List.mem_cons_self)
        have hiff_j := hbit_iff_u (varT j) (by simp [Γ]) hlt_j
        exact cut1 _ hiff_j (Derives.andL (Derives.andR
          (Derives.of_mem (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self)
          (Derives.of_mem List.mem_cons_self List.mem_cons_self)))
      exact cut1 _ hlt (cut1 _ (Derives.weakL _ (Derives.weakL _ (Derives.weakL _ hflip)))
        ((derives_not_lt_len (T := T) hix hi2 hi1).weakL_subset (fun ψ hψ => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
          rcases hψ with rfl | rfl | rfl | rfl
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ List.mem_cons_self)))
          · exact List.mem_cons_self) |>.weakR_subset (by simp)))
  let j := max (z₁ + 1) (max (z₂ + 1) (max (x + 1) (iVar + 1)))
  have hbe_raw := Derives.bitExt (T := T) (fun | 0 => varT z₁ | 1 => varT z₂ | k => varT k)
  have hbe_eq : (bitExtAxiom T.hasCmod).subst (fun | 0 => varT z₁ | 1 => varT z₂ | k => varT k) =
      (eqF (lenT (varT z₁)) (lenT (varT z₂)) ⊓
        bdAllLt j (lenT (varT z₁)) (eqF (bitT (varT j) (varT z₁)) (bitT (varT j) (varT z₂)))).imp
        (eqF (varT z₁) (varT z₂)) := by
    change ((eqF (lenT (varT 0)) (lenT (varT 1))).subst _ ⊓
      (bdAllLt 2 (lenT (varT 0))
        (eqF (bitT (varT 2) (varT 0)) (bitT (varT 2) (varT 1)))).subst _).imp
      ((eqF (varT 0) (varT 1)).subst _) = _
    rw [subst_eqF, subst_eqF]
    have hbd : (bdAllLt (b := T.hasCmod) 2 (lenT (varT 0))
        (eqF (bitT (varT 2) (varT 0)) (bitT (varT 2) (varT 1)))).subst
        (fun | 0 => varT z₁ | 1 => varT z₂ | k => varT k) =
        bdAllLt j (lenT (varT z₁)) (eqF (bitT (varT j) (varT z₁)) (bitT (varT j) (varT z₂))) := by
      rw [bdAllLt_eq_bdAll, bdAll_eq_allVar, allVar_subst 2 j _ _ (fun y hy => by
        rw [Finset.mem_erase] at hy
        have h2 := hy.2
        rw [fv_imp, fv_imp, Finset.mem_union, Finset.mem_union] at h2
        have hy_le : y ≤ 2 := by
          rcases h2 with hle | hne | heq
          · rcases Finset.mem_union.mp (fv_leF _ _ hle) with h | h <;>
              simp [Term.varFinset] at h <;> omega
          · rcases Finset.mem_union.mp (fv_neF _ _ hne) with h | h <;>
              simp [Term.varFinset] at h <;> omega
          · rcases Finset.mem_union.mp (fv_eqF _ _ heq) with h | h <;>
              simp [div2T_eq_func, mspT_eq_func, addT_eq_func,
                Term.varFinset] at h <;> omega
        have hlt2 : y < 2 := by have := hy.1; omega
        interval_cases y <;> simp [Term.varFinset] <;> omega)]
      congr 1
      change ((leF (varT 2) (lenT (varT 0))).imp
        ((neF (varT 2) (lenT (varT 0))).imp
          (eqF (bitT (varT 2) (varT 0)) (bitT (varT 2) (varT 1))))).subst _ = _
      simp only [subst_imp, subst_leF, subst_neF, subst_eqF, subst_lenT, subst_bitT, subst_varT,
        Function.update_self, Function.update_of_ne (by decide : (0 : ℕ) ≠ 2),
        Function.update_of_ne (by decide : (1 : ℕ) ≠ 2)]
    rw [hbd]
    simp only [subst_lenT, subst_varT]
  rw [hbe_eq] at hbe_raw
  have hall_bits : Derives T Γ
      [bdAllLt j (lenT (varT z₁)) (eqF (bitT (varT j) (varT z₁)) (bitT (varT j) (varT z₂)))] := by
    refine .allR j j _ (fun φ hφ hmem => by
      simp only [Γ, List.mem_cons, List.not_mem_nil, or_false] at hφ
      rcases hφ with rfl | rfl | rfl
      · exact fv_lt_pad (by omega) (by omega) hmem
      · exact fv_lt_pad (by omega) (by omega) hmem
      · exact fv_bdAllLt_bit_iff (by omega) (by omega) (by omega) hmem)
      (fun _ h => nomatch h) (not_mem_freeVarFinset_allVar _ _) ?_
    rw [subst1_self']
    refine .impR _ _ (.impR _ _ ?_)
    have hlj_le_x : Derives T (neF (varT j) (lenT (varT z₁)) :: leF (varT j) (lenT (varT z₁)) :: Γ)
        [leF (varT j) (lenT (varT x))] :=
      derives_leTrans (varT j) (lenT (varT z₁)) (lenT (varT x))
        (Derives.of_mem (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self)
        (derives_len_le_of_lt_pad (varT z₁) (Derives.of_mem (by simp [Γ]) List.mem_cons_self))
    have hlj_ne_x : Derives T (neF (varT j) (lenT (varT z₁)) :: leF (varT j) (lenT (varT z₁)) :: Γ)
        [neF (varT j) (lenT (varT x))] := by
      refine Derives.notR ?_
      have hlz_le_j : Derives T (eqF (varT j) (lenT (varT x)) :: neF (varT j) (lenT (varT z₁)) ::
          leF (varT j) (lenT (varT z₁)) :: Γ) [leF (lenT (varT z₁)) (varT j)] := by
        let w := j + 1
        have hsub : ∀ u : (tacLang T.hasCmod).Term ℕ,
            subst1 w u (leF (lenT (varT z₁)) (varT w)) = leF (lenT (varT z₁)) u := fun u => by
          change (leF (lenT (varT z₁)) (varT w)).subst _ = _
          rw [subst_leF, subst_lenT, subst_varT, subst_varT]
          simp [show z₁ ≠ w by omega]
        have hsym : Derives T (eqF (varT j) (lenT (varT x)) :: neF (varT j) (lenT (varT z₁)) ::
            leF (varT j) (lenT (varT z₁)) :: Γ) [eqF (lenT (varT x)) (varT j)] :=
          cut1 _ (Derives.of_mem List.mem_cons_self List.mem_cons_self) (Derives.eqSymm _ _)
        have hr := Derives.eqRewriteR w _ _ (leF (lenT (varT z₁)) (varT w)) hsym (by
          rw [hsub]
          exact derives_len_le_of_lt_pad (varT z₁)
            (Derives.of_mem (by simp [Γ]) List.mem_cons_self))
        rwa [hsub] at hr
      have hmem7 : (leF (varT 0) (varT 1) ⊓ leF (varT 1) (varT 0)).imp (eqF (varT 0) (varT 1)) ∈
          basicAxiomList T.hasCmod := by simp [basicAxiomList_eq_axioms]
      have heq_jz : Derives T (eqF (varT j) (lenT (varT x)) :: neF (varT j) (lenT (varT z₁)) ::
          leF (varT j) (lenT (varT z₁)) :: Γ) [eqF (varT j) (lenT (varT z₁))] :=
        Derives.mp (by
          have h0 := derives_basic hmem7 (fun | 0 => varT j | 1 => lenT (varT z₁) | k => varT k)
            (Γ' := eqF (varT j) (lenT (varT x)) :: neF (varT j) (lenT (varT z₁)) ::
              leF (varT j) (lenT (varT z₁)) :: Γ) (Δ' := [])
          simp only [subst_imp, subst_inf, subst_leF, subst_eqF, subst_varT] at h0; exact h0)
          (Derives.andR (Derives.of_mem (by simp) List.mem_cons_self) hlz_le_j)
      exact cut1 (neF (varT j) (lenT (varT z₁)))
        (Derives.of_mem (by simp) List.mem_cons_self)
        (Derives.notL heq_jz)
    have hiff_j := hbit_iff_u (varT j) (by simp [Γ]) (Derives.andR hlj_le_x hlj_ne_x)
    exact derives_bit_eq_of_iff (varT j) (varT z₁) (varT z₂) hiff_j
  exact Derives.mp (hbe_raw.weakL_subset (by simp)) (Derives.andR hlen_eq hall_bits)

/-- Bit-vector construction via `(BC)` and `(BE)`: if `k : (Fin (p + 1) → ℕ) → ℕ` is `{0, 1}`-valued
and `esb`-definable in `T`, then `zLow(x, ȳ) = ∑_{u < |x|} 2^{|x| - 1 - u} · k(α(u), ȳ)` is
`esb`-definable in `T`. -/
theorem esbDefinable_zLow {p : ℕ} {k : (Fin (p + 1) → ℕ) → ℕ}
    (hNatSound : ∀ {Γ Δ}, Derives T Γ Δ → ∀ ρ : ℕ → ℕ,
      let _ := tacNatStruct T.hasCmod nMod
      (∀ φ ∈ Γ, φ.Realize ρ) → ∃ ψ ∈ Δ, ψ.Realize ρ)
    (hk01 : ∀ args, k args ≤ 1) (hk : IsEsbDefinable T nMod k) :
    IsEsbDefinable T nMod (fun args : Fin (p + 1) → ℕ =>
      ∑ u ∈ Finset.range (len (args 0)),
        2 ^ (len (args 0) - 1 - u) * k (consArg (alpha u) (fun i => args i.succ))) := by
  obtain ⟨Ak, tk, hAk_esb, hAk_fv, htk_fv, hAk_ex, hAk_uniq, hAk_nat⟩ := hk
  let zVar := p + 1
  let iVar := p + 3
  let vVar := p + 4
  let alphaT : (tacLang T.hasCmod).Term ℕ :=
    subT (mspT (padT oneT (varT 0)) (addT (varT iVar) oneT)) oneT
  let σk : ℕ → (tacLang T.hasCmod).Term ℕ := fun u =>
    if u = 0 then alphaT else if u = p + 1 then varT vVar else varT u
  let AkS : (tacLang T.hasCmod).Formula ℕ := Ak.subst σk
  let tkS : (tacLang T.hasCmod).Term ℕ := tk.subst σk
  have hAkS_esb : IsEsb T AkS := hAk_esb.subst σk
  have hvk_not : vVar ∉ tkS.varFinset := fun h => by
    obtain ⟨w, hw, hvw⟩ := Finset.mem_biUnion.mp (varFinset_subst_subset tk σk h)
    have hwp := htk_fv w hw
    by_cases hw0 : w = 0
    · subst hw0; simp [σk, alphaT, subT_eq_func, mspT_eq_func, padT_eq_func, oneT_eq_func,
      addT_eq_func, Term.varFinset] at hvw; omega
    · simp [σk, hw0, show w ≠ p + 1 by omega, Term.varFinset] at hvw; omega
  have huniq_k : Derives T [] [bdExUnique vVar tkS AkS] := by
    have hu0 := derives_bdExUnique_of_esbDefinable hAk_fv htk_fv hAk_ex hAk_uniq
    have huS := Derives.subst σk hu0
    have hbd_eq : (bdExUnique (p + 1) tk Ak).subst σk = bdExUnique vVar tkS AkS := by
      have h1 : (bdEx (p + 1) tk Ak).subst σk = bdEx vVar tkS AkS := by
        rw [bdEx_eq_exVar, exVar_subst (p + 1) vVar _ σk (fun y hy => by
          rw [Finset.mem_erase] at hy
          have hylt : y ≤ p := by
            have hmem := hy.2
            rw [fv_inf, Finset.mem_union] at hmem
            rcases hmem with hle | hA
            · rcases Finset.mem_union.mp (fv_leF _ _ hle) with hvar | htk
              · simp only [Term.varFinset, Finset.mem_singleton] at hvar
                exact absurd hvar hy.1
              · have := htk_fv y htk; omega
            · have := hAk_fv y hA; omega
          by_cases hy0 : y = 0
          · subst hy0; simp [σk, alphaT, subT_eq_func, mspT_eq_func, padT_eq_func, oneT_eq_func,
            addT_eq_func, Term.varFinset]; omega
          · simp [σk, hy0, show y ≠ p + 1 by omega, Term.varFinset]; omega)]
        congr 1
        change (leF (varT (p + 1)) tk).subst _ ⊓ Ak.subst _ = _
        rw [subst_leF]
        have hteq : tk.subst (Function.update σk (p + 1) (varT vVar)) = tkS :=
          term_subst_congr fun y hy => by
            have hne : y ≠ p + 1 := by have := htk_fv y hy; omega
            simp [Function.update, hne]
        have hAeq : Ak.subst (Function.update σk (p + 1) (varT vVar)) = AkS :=
          formula_subst_congr fun y _ => by
            by_cases hy : y = p + 1 <;> simp [σk, Function.update, hy]
        simp [Term.subst, Function.update, hteq, hAeq]
      set z0 := freshVar (p + 1) tk Ak
      set z1 := freshVar vVar tkS AkS
      have hz0_gt : p + 1 < z0 := freshVar_gt_var (p + 1) tk Ak
      have hz1_gt : vVar < z1 := freshVar_gt_var vVar tkS AkS
      have h2 : (allVar (p + 1) (allVar z0 (((leF (varT (p + 1)) tk ⊓ Ak) ⊓
          (leF (varT z0) tk ⊓ subst1 (p + 1) (varT z0) Ak)).imp
            (eqF (varT (p + 1)) (varT z0))))).subst σk =
          allVar vVar (allVar z1 (((leF (varT vVar) tkS ⊓ AkS) ⊓
            (leF (varT z1) tkS ⊓ subst1 vVar (varT z1) AkS)).imp
              (eqF (varT vVar) (varT z1)))) := by
        have hfv_b : ∀ y ∈ (((leF (varT (p + 1)) tk ⊓ Ak) ⊓
            (leF (varT z0) tk ⊓ subst1 (p + 1) (varT z0) Ak)).imp
              (eqF (varT (p + 1)) (varT z0))).freeVarFinset,
            y ≤ p + 1 ∨ y = z0 := by
          intro y hy
          rw [fv_imp, fv_inf, fv_inf, fv_inf, Finset.mem_union, Finset.mem_union,
            Finset.mem_union, Finset.mem_union] at hy
          rcases hy with (((h | h) | (h | h)) | h)
          · rcases Finset.mem_union.mp (fv_leF _ _ h) with h1 | h2
            · simp [Term.varFinset] at h1; omega
            · exact Or.inl (htk_fv y h2).le
          · exact Or.inl (hAk_fv y h)
          · rcases Finset.mem_union.mp (fv_leF _ _ h) with h1 | h2
            · simp only [Term.varFinset, Finset.mem_singleton] at h1; exact Or.inr h1
            · exact Or.inl (htk_fv y h2).le
          · obtain ⟨w, hw, hyw⟩ := Finset.mem_biUnion.mp (freeVarFinset_subst_subset Ak _ h)
            by_cases hwp : w = p + 1
            · subst hwp
              simp only [ite_true, Term.varFinset, Finset.mem_singleton] at hyw
              exact Or.inr hyw
            · simp only [ite_eq_right hwp, Term.varFinset, Finset.mem_singleton] at hyw
              subst hyw; exact Or.inl (hAk_fv y hw)
          · rcases Finset.mem_union.mp (fv_eqF _ _ h) with ha | hb
            · simp [Term.varFinset] at ha; omega
            · simp only [Term.varFinset, Finset.mem_singleton] at hb; exact Or.inr hb
        rw [allVar_subst (p + 1) vVar _ σk (fun y hy => by
          rw [Finset.mem_erase] at hy
          have hzi := Finset.mem_erase.mp (freeVarFinset_allVar_subset z0 _ hy.2)
          have hyle : y ≤ p := by
            rcases hfv_b y hzi.2 with h1 | h2
            · omega
            · exact absurd h2 hzi.1
          by_cases hy0 : y = 0
          · subst hy0; simp [σk, alphaT, subT_eq_func, mspT_eq_func, padT_eq_func, oneT_eq_func,
            addT_eq_func, Term.varFinset]; omega
          · simp [σk, hy0, show y ≠ p + 1 by omega, Term.varFinset]; omega)]
        rw [allVar_subst z0 z1 _ (Function.update σk (p + 1) (varT vVar)) (fun y hy => by
          rw [Finset.mem_erase] at hy
          have hyle : y ≤ p + 1 := by
            rcases hfv_b y hy.2 with h1 | h2
            · exact h1
            · exact absurd h2 hy.1
          by_cases hyp : y = p + 1
          · subst hyp; simp [Function.update, Term.varFinset]; omega
          · by_cases hy0 : y = 0
            · subst hy0; simp only [Function.update_of_ne hyp, σk]
              intro hm; simp [alphaT, subT_eq_func, mspT_eq_func, padT_eq_func, oneT_eq_func,
                addT_eq_func, Term.varFinset] at hm; omega
            · simp [σk, hy0, hyp, Term.varFinset]; omega)]
        congr 2
        let σ2 := Function.update (Function.update σk (p + 1) (varT vVar)) z0 (varT z1)
        change (((leF (varT (p + 1)) tk).subst σ2 ⊓ Ak.subst σ2) ⊓
          ((leF (varT z0) tk).subst σ2 ⊓ (subst1 (p + 1) (varT z0) Ak).subst σ2)).imp
          ((eqF (varT (p + 1)) (varT z0)).subst σ2) = _
        rw [subst_leF, subst_leF, subst_eqF]
        have htk2 : tk.subst σ2 = tkS := term_subst_congr fun y hy => by
          have := htk_fv y hy
          simp [σ2, Function.update, show y ≠ z0 by omega, show y ≠ p + 1 by omega]
        have hAk2 : Ak.subst σ2 = AkS := formula_subst_congr fun y hy => by
          have := hAk_fv y hy
          by_cases hyp : y = p + 1
          · subst hyp; simp [σ2, σk, Function.update, show p + 1 ≠ z0 by omega]
          · simp [σ2, Function.update, show y ≠ z0 by omega, hyp]
        have hAk2z : (subst1 (p + 1) (varT z0) Ak).subst σ2 = subst1 vVar (varT z1) AkS := by
          simp only [AkS, subst1, formula_subst_subst]
          refine formula_subst_congr fun y hy => ?_
          have := hAk_fv y hy
          by_cases hyp : y = p + 1
          · subst hyp; simp [σ2, σk, Term.subst, Function.update]
          · simp only [ite_eq_right hyp, Term.subst, σ2,
              Function.update_of_ne (show y ≠ z0 by omega), Function.update_of_ne hyp]
            symm
            refine term_subst_ite_notMem ?_
            by_cases hy0 : y = 0
            · subst hy0; simp [σk, alphaT, subT_eq_func, mspT_eq_func, padT_eq_func, oneT_eq_func,
              addT_eq_func, Term.varFinset]; omega
            · simp [σk, hy0, hyp, Term.varFinset]; omega
        rw [htk2, hAk2, hAk2z]
        simp [σ2, Term.subst, Function.update, show p + 1 ≠ z0 by omega]
      change (bdEx (p + 1) tk Ak).subst σk ⊓
        (allVar (p + 1) (allVar z0 (((leF (varT (p + 1)) tk ⊓ Ak) ⊓
          (leF (varT z0) tk ⊓ subst1 (p + 1) (varT z0) Ak)).imp
            (eqF (varT (p + 1)) (varT z0))))).subst σk = _
      rw [h1, h2]; rfl
    simpa [hbd_eq] using huS
  let K : (tacLang T.hasCmod).Formula ℕ := bdEx vVar tkS (AkS ⊓ eqF (varT vVar) oneT)
  have hK_esb : IsEsb T K := .exUniqueEx hvk_not hAkS_esb (.equal _ _) huniq_k
  have halphaT_fv : alphaT.varFinset = {0, iVar} := by
    ext v; simp [alphaT, mspT_eq_func, padT_eq_func, oneT_eq_func, addT_eq_func, Term.varFinset]
  have hK_fv : ∀ v ∈ K.freeVarFinset, v ≤ p ∨ v = iVar := fun v hv => by
    have hsub := Finset.mem_erase.mp (freeVarFinset_exVar_subset vVar _ hv)
    have h2 := hsub.2
    rw [fv_inf, fv_inf, Finset.mem_union, Finset.mem_union] at h2
    rcases h2 with hle | (hA | heq)
    · rcases Finset.mem_union.mp (fv_leF _ _ hle) with hvar | htk
      · simp only [Term.varFinset, Finset.mem_singleton] at hvar; exact absurd hvar hsub.1
      · obtain ⟨w, hw, hvw⟩ := Finset.mem_biUnion.mp (varFinset_subst_subset tk σk htk)
        have hwp := htk_fv w hw
        by_cases hw0 : w = 0
        · subst hw0
          simp only [σk, ite_true, halphaT_fv, Finset.mem_insert, Finset.mem_singleton] at hvw
          rcases hvw with rfl | rfl
          · exact Or.inl (Nat.zero_le p)
          · exact Or.inr rfl
        · simp only [σk, ite_eq_right hw0, ite_eq_right (show w ≠ p + 1 by omega),
            Term.varFinset, Finset.mem_singleton] at hvw
          subst hvw; exact Or.inl (by omega)
    · obtain ⟨w, hw, hvw⟩ := Finset.mem_biUnion.mp (freeVarFinset_subst_subset Ak σk hA)
      have hwp := hAk_fv w hw
      by_cases hw0 : w = 0
      · subst hw0
        simp only [σk, ite_true, halphaT_fv, Finset.mem_insert, Finset.mem_singleton] at hvw
        rcases hvw with rfl | rfl
        · exact Or.inl (Nat.zero_le p)
        · exact Or.inr rfl
      · by_cases hwp1 : w = p + 1
        · subst hwp1
          simp only [σk, ite_eq_right hw0, ite_true, Term.varFinset, Finset.mem_singleton] at hvw
          exact absurd hvw hsub.1
        · simp only [σk, ite_eq_right hw0, ite_eq_right hwp1, Term.varFinset,
            Finset.mem_singleton] at hvw
          subst hvw; exact Or.inl (by omega)
    · rcases Finset.mem_union.mp (fv_eqF _ _ heq) with hvar | h1
      · simp only [Term.varFinset, Finset.mem_singleton] at hvar; exact absurd hvar hsub.1
      · simp [Term.varFinset] at h1
  let Z : (tacLang T.hasCmod).Formula ℕ :=
    ltF (varT zVar) (padT oneT (varT 0)) ⊓
      bdAllLt iVar (lenT (varT 0)) ((eqF (bitT (varT iVar) (varT zVar)) oneT).iff K)
  have hZ_esb : IsEsb T Z :=
    (IsEsb.lt _ _).and (IsEsb.sbdAllLt (by simp [Term.varFinset, iVar])
      ((IsEsb.equal _ _).iff hK_esb))
  have hbit_fv : (bitT (b := T.hasCmod) (varT iVar) (varT zVar)).varFinset = {zVar, iVar} := by
    ext v; simp [div2T_eq_func, mspT_eq_func, addT_eq_func, Term.varFinset]
  have hZ_fv : ∀ v ∈ Z.freeVarFinset, v ≤ p + 1 := fun v hv => by
    dsimp only [Z] at hv
    rw [fv_inf, Finset.mem_union] at hv
    rcases hv with hlt | hall
    · rcases Finset.mem_union.mp (fv_ltF _ _ hlt) with h | h <;>
        simp [oneT_eq_func, Term.varFinset] at h <;> omega
    · have hsub := Finset.mem_erase.mp (freeVarFinset_allVar_subset iVar _ hall)
      have h2 := hsub.2
      rw [fv_imp, fv_imp, fv_iff, Finset.mem_union, Finset.mem_union, Finset.mem_union] at h2
      rcases h2 with h1 | h2 | (h3 | h4)
      · rcases Finset.mem_union.mp (fv_leF _ _ h1) with h | h
        · simp only [Term.varFinset, Finset.mem_singleton] at h; exact absurd h hsub.1
        · simp [Term.varFinset] at h; omega
      · rcases Finset.mem_union.mp (fv_neF _ _ h2) with h | h
        · simp only [Term.varFinset, Finset.mem_singleton] at h; exact absurd h hsub.1
        · simp [Term.varFinset] at h; omega
      · rcases Finset.mem_union.mp (fv_eqF _ _ h3) with h | h
        · rw [hbit_fv, Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with rfl | h'
          · omega
          · exact absurd h' hsub.1
        · simp [Term.varFinset] at h
      · rcases hK_fv v h4 with hle | rfl
        · omega
        · exact absurd rfl hsub.1
  have hEx : Derives T [] [allVars (p + 1) (bdEx zVar (padT oneT (varT 0)) Z)] := by
    have hbc : Derives T [] [bitCompAxiom zVar iVar (varT 0) K] :=
      .bitComp zVar iVar (varT 0) K (by omega) (by simp [Term.varFinset, zVar])
        (by simp [Term.varFinset, iVar])
        (fun h => by rcases hK_fv zVar h with h1 | h2 <;> omega) hK_esb
    let w := p + 5
    have hZ_ex : Derives T [] [bdEx zVar (padT oneT (varT 0)) Z] := by
      refine Derives.cut_ax hbc (Derives.exL zVar w _ (fun _ h => nomatch h)
        (fun φ hφ hmem => by
          rw [List.mem_singleton.mp hφ] at hmem
          have hsub := Finset.mem_erase.mp (freeVarFinset_exVar_subset zVar _ hmem)
          have h2 := hsub.2
          rw [fv_inf, Finset.mem_union] at h2
          rcases h2 with hle | hZ
          · rcases Finset.mem_union.mp (fv_leF _ _ hle) with h | h
            · simp [Term.varFinset] at h; omega
            · simp [oneT_eq_func, Term.varFinset] at h
          · have := hZ_fv w hZ; omega)
        (fun hmem => by
          have hsub := Finset.mem_erase.mp (freeVarFinset_exVar_subset zVar _ hmem)
          have h2 := hsub.2
          rw [fv_inf, fv_inf, Finset.mem_union, Finset.mem_union] at h2
          rcases h2 with hle | hne | hall
          · rcases Finset.mem_union.mp (fv_leF _ _ hle) with h | h
            · simp [Term.varFinset] at h; omega
            · simp [oneT_eq_func, Term.varFinset] at h
          · rcases Finset.mem_union.mp (fv_neF _ _ hne) with h | h
            · simp [Term.varFinset] at h; omega
            · simp [oneT_eq_func, Term.varFinset] at h
          · have hsub2 := Finset.mem_erase.mp (freeVarFinset_allVar_subset iVar _ hall)
            have h3 := hsub2.2
            rw [fv_imp, fv_imp, fv_iff, Finset.mem_union, Finset.mem_union, Finset.mem_union] at h3
            rcases h3 with h1 | h2' | (h3' | h4)
            · rcases Finset.mem_union.mp (fv_leF _ _ h1) with h | h
              · simp [Term.varFinset] at h; omega
              · simp [Term.varFinset] at h
            · rcases Finset.mem_union.mp (fv_neF _ _ h2') with h | h
              · simp [Term.varFinset] at h; omega
              · simp [Term.varFinset] at h
            · rcases Finset.mem_union.mp (fv_eqF _ _ h3') with h | h
              · rw [hbit_fv, Finset.mem_insert, Finset.mem_singleton] at h; omega
              · simp [Term.varFinset] at h
            · rcases hK_fv w h4 with h1 | h2' <;> omega) ?_)
      have h1 : subst1 zVar (varT w) (leF (varT zVar) (padT oneT (varT 0)) ⊓
          (neF (varT zVar) (padT oneT (varT 0)) ⊓
            bdAllLt iVar (lenT (varT 0)) ((eqF (bitT (varT iVar) (varT zVar)) oneT).iff K))) =
          leF (varT w) (padT oneT (varT 0)) ⊓
            (neF (varT w) (padT oneT (varT 0)) ⊓
              subst1 zVar (varT w) (bdAllLt iVar (lenT (varT 0))
                ((eqF (bitT (varT iVar) (varT zVar)) oneT).iff K))) := by
        change (leF (varT zVar) (padT oneT (varT 0))).subst _ ⊓
          ((neF (varT zVar) (padT oneT (varT 0))).subst _ ⊓ _) = _
        simp only [subst_leF, subst_neF, subst_padT, subst_oneT, subst_varT, ite_true,
          ite_eq_right (show (0 : ℕ) ≠ zVar by omega)]
        rfl
      have h2 : subst1 zVar (varT w) (leF (varT zVar) (padT oneT (varT 0)) ⊓ Z) =
          leF (varT w) (padT oneT (varT 0)) ⊓
            ((leF (varT w) (padT oneT (varT 0)) ⊓ neF (varT w) (padT oneT (varT 0))) ⊓
              subst1 zVar (varT w) (bdAllLt iVar (lenT (varT 0))
                ((eqF (bitT (varT iVar) (varT zVar)) oneT).iff K))) := by
        change (leF (varT zVar) (padT oneT (varT 0))).subst _ ⊓
          (((leF (varT zVar) (padT oneT (varT 0))).subst _ ⊓
            (neF (varT zVar) (padT oneT (varT 0))).subst _) ⊓ _) = _
        simp only [subst_leF, subst_neF, subst_padT, subst_oneT, subst_varT, ite_true,
          ite_eq_right (show (0 : ℕ) ≠ zVar by omega)]
        rfl
      rw [h1]
      refine Derives.andL (Derives.permL (List.Perm.swap _ _ _) (Derives.andL
        (Derives.exR zVar (varT w) _ (by
          rw [h2]
          exact Derives.andR (Derives.of_mem (by simp) List.mem_cons_self)
            (Derives.andR (Derives.andR (Derives.of_mem (by simp) List.mem_cons_self)
              (Derives.of_mem List.mem_cons_self List.mem_cons_self))
              (Derives.of_mem (by simp) List.mem_cons_self))))))
    exact derives_allVars (p + 1) hZ_ex
  have hUniq : Derives T [] [allVars (p + 1) (allVar zVar (allVar (p + 2)
      ((Z ⊓ subst1 zVar (varT (p + 2)) Z).imp (eqF (varT zVar) (varT (p + 2))))))] := by
    let z2 := p + 2
    have hsubZ : subst1 zVar (varT z2) Z =
        ltF (varT z2) (padT oneT (varT 0)) ⊓
          bdAllLt iVar (lenT (varT 0)) ((eqF (bitT (varT iVar) (varT z2)) oneT).iff K) := by
      change (ltF (varT zVar) (padT oneT (varT 0))).subst _ ⊓
        (bdAllLt iVar (lenT (varT 0)) ((eqF (bitT (varT iVar) (varT zVar)) oneT).iff K)).subst _ = _
      rw [subst_ltF, bdAllLt_eq_bdAll, bdAll_eq_allVar, allVar_subst iVar iVar _ _ (fun y hy => by
        rw [Finset.mem_erase] at hy
        by_cases hyz : y = zVar
        · subst hyz; simp [Term.varFinset]; omega
        · simp only [ite_eq_right hyz, Term.varFinset, Finset.mem_singleton]; exact hy.1.symm)]
      have hK_stay : K.subst (Function.update (fun y => if y = zVar then varT z2 else Term.var y)
          iVar (varT iVar)) = K := by
        rw [formula_subst_congr (σ₂ := Term.var) fun y hy => by
          rcases hK_fv y hy with hle | rfl
          · simp [Function.update, show y ≠ iVar by omega, show y ≠ zVar by omega]
          · simp [Function.update], formula_subst_var]
      change ltF _ _ ⊓ allVar iVar (((leF (varT iVar) (lenT (varT 0))).subst _).imp
        (((neF (varT iVar) (lenT (varT 0))).subst _).imp
          (((eqF (bitT (varT iVar) (varT zVar)) oneT).subst _).iff (K.subst _)))) = _
      rw [hK_stay]
      simp only [subst_leF, subst_neF, subst_eqF, subst_padT, subst_lenT, subst_bitT, subst_oneT,
        subst_varT, ite_true, ite_eq_right (show (0 : ℕ) ≠ zVar by omega),
        Function.update_self, Function.update_of_ne (show (0 : ℕ) ≠ iVar by omega),
        Function.update_of_ne (show zVar ≠ iVar by omega)]
      rfl
    have hbody : Derives T [] [(Z ⊓ subst1 zVar (varT z2) Z).imp (eqF (varT zVar) (varT z2))] := by
      rw [hsubZ]
      refine .impR _ _ (Derives.andL (Derives.andL ?_))
      let Γ0 : List ((tacLang T.hasCmod).Formula ℕ) :=
        [ltF (varT z2) (padT oneT (varT 0)),
         bdAllLt iVar (lenT (varT 0)) ((eqF (bitT (varT iVar) (varT z2)) oneT).iff K),
         ltF (varT zVar) (padT oneT (varT 0)),
         bdAllLt iVar (lenT (varT 0)) ((eqF (bitT (varT iVar) (varT zVar)) oneT).iff K)]
      suffices h0 : Derives T
          [ltF (varT z2) (padT oneT (varT 0)) ⊓
            bdAllLt iVar (lenT (varT 0)) ((eqF (bitT (varT iVar) (varT z2)) oneT).iff K),
           ltF (varT zVar) (padT oneT (varT 0)),
           bdAllLt iVar (lenT (varT 0)) ((eqF (bitT (varT iVar) (varT zVar)) oneT).iff K)]
          [eqF (varT zVar) (varT z2)] by
        exact h0.weakL_subset (by intro ψ hψ; simp at hψ ⊢; tauto)
      refine Derives.andL ?_
      have hcomb : Derives T Γ0 [bdAllLt iVar (lenT (varT 0))
          ((eqF (bitT (varT iVar) (varT zVar)) oneT).iff (eqF (bitT (varT iVar) (varT z2)) oneT))]
            := by
        refine .allR iVar iVar _ (fun φ hφ hmem => by
          simp only [Γ0, List.mem_cons, List.not_mem_nil, or_false] at hφ
          rcases hφ with rfl | rfl | rfl | rfl
          · exact fv_lt_pad (by omega) (by omega) hmem
          · exact not_mem_freeVarFinset_allVar iVar _ hmem
          · exact fv_lt_pad (by omega) (by omega) hmem
          · exact not_mem_freeVarFinset_allVar iVar _ hmem)
          (fun _ h => nomatch h) (not_mem_freeVarFinset_allVar _ _) ?_
        rw [subst1_self']
        refine .impR _ _ (.impR _ _ ?_)
        have hinst1 : Derives T
            (neF (varT iVar) (lenT (varT 0)) :: leF (varT iVar) (lenT (varT 0)) :: Γ0)
            [(eqF (bitT (varT iVar) (varT zVar)) oneT).iff K] := by
          have hall := Derives.of_mem (Γ := neF (varT iVar) (lenT (varT 0)) ::
              leF (varT iVar) (lenT (varT 0)) :: Γ0)
            (Δ := [bdAllLt iVar (lenT (varT 0)) ((eqF (bitT (varT iVar) (varT zVar)) oneT).iff K)])
            (by simp [Γ0]) List.mem_cons_self
          have hi : Derives T
              (neF (varT iVar) (lenT (varT 0)) :: leF (varT iVar) (lenT (varT 0)) :: Γ0)
              [(leF (varT iVar) (lenT (varT 0))).imp ((neF (varT iVar) (lenT (varT 0))).imp
                ((eqF (bitT (varT iVar) (varT zVar)) oneT).iff K))] :=
            cut1 _ hall (.allL iVar (varT iVar) _ (by
              rw [subst1_self']; exact Derives.of_mem List.mem_cons_self List.mem_cons_self))
          exact Derives.mp (Derives.mp hi (Derives.of_mem (by simp) List.mem_cons_self))
            (Derives.of_mem List.mem_cons_self List.mem_cons_self)
        have hinst2 : Derives T
            (neF (varT iVar) (lenT (varT 0)) :: leF (varT iVar) (lenT (varT 0)) :: Γ0)
            [(eqF (bitT (varT iVar) (varT z2)) oneT).iff K] := by
          have hall := Derives.of_mem (Γ := neF (varT iVar) (lenT (varT 0)) ::
              leF (varT iVar) (lenT (varT 0)) :: Γ0)
            (Δ := [bdAllLt iVar (lenT (varT 0)) ((eqF (bitT (varT iVar) (varT z2)) oneT).iff K)])
            (by simp [Γ0]) List.mem_cons_self
          have hi : Derives T
              (neF (varT iVar) (lenT (varT 0)) :: leF (varT iVar) (lenT (varT 0)) :: Γ0)
              [(leF (varT iVar) (lenT (varT 0))).imp ((neF (varT iVar) (lenT (varT 0))).imp
                ((eqF (bitT (varT iVar) (varT z2)) oneT).iff K))] :=
            cut1 _ hall (.allL iVar (varT iVar) _ (by
              rw [subst1_self']; exact Derives.of_mem List.mem_cons_self List.mem_cons_self))
          exact Derives.mp (Derives.mp hi (Derives.of_mem (by simp) List.mem_cons_self))
            (Derives.of_mem List.mem_cons_self List.mem_cons_self)
        refine Derives.iffR ?_ ?_
        · have hK : Derives T (eqF (bitT (varT iVar) (varT zVar)) oneT ::
              neF (varT iVar) (lenT (varT 0)) :: leF (varT iVar) (lenT (varT 0)) :: Γ0) [K] :=
            cut1 _ (Derives.weakL _ hinst1)
              (Derives.iffL1 (Derives.of_mem (by simp) List.mem_cons_self)
                (Derives.of_mem List.mem_cons_self List.mem_cons_self))
          exact cut1 _ (Derives.weakL _ hinst2)
            (Derives.iffL2 (hK.weakR_subset (by simp))
              (Derives.of_mem List.mem_cons_self List.mem_cons_self))
        · have hK : Derives T (eqF (bitT (varT iVar) (varT z2)) oneT ::
              neF (varT iVar) (lenT (varT 0)) :: leF (varT iVar) (lenT (varT 0)) :: Γ0) [K] :=
            cut1 _ (Derives.weakL _ hinst2)
              (Derives.iffL1 (Derives.of_mem (by simp) List.mem_cons_self)
                (Derives.of_mem List.mem_cons_self List.mem_cons_self))
          exact cut1 _ (Derives.weakL _ hinst1)
            (Derives.iffL2 (hK.weakR_subset (by simp))
              (Derives.of_mem List.mem_cons_self List.mem_cons_self))
      exact cut1 _ hcomb ((derives_bitExt_below_pad (T := T) (z₁ := zVar) (z₂ := z2) (x := 0)
        (iVar := iVar) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega)).weakL_subset (by intro ψ hψ; simp at hψ ⊢; tauto))
    exact derives_allVars (p + 1) (derives_allVar' zVar _ (derives_allVar' z2 _ hbody))
  have hle_k : ∀ args : Fin (p + 1) → ℕ,
      let _ := tacNatStruct T.hasCmod nMod
      k args ≤ tk.realize (fun v => if h : v < p + 1 then args ⟨v, h⟩ else 0) := by
    intro args
    let _ := tacNatStruct T.hasCmod nMod
    obtain ⟨_, hm, hr⟩ := hNatSound hAk_ex (fun _ => 0) (fun _ h => nomatch h)
    rw [List.mem_singleton.mp hm, realize_allVars] at hr
    have hnot : p + 1 ∉ tk.varFinset := fun h => by have := htk_fv (p + 1) h; omega
    obtain ⟨v, hle, hAv⟩ := (realize_bdEx hnot _).mp (hr args)
    obtain ⟨_, hmU, hrU⟩ := hNatSound hAk_uniq (fun _ => 0) (fun _ h => nomatch h)
    rw [List.mem_singleton.mp hmU, realize_allVars] at hrU
    have hu := hrU args
    rw [realize_allVar] at hu
    have hu1 := hu v
    rw [realize_allVar] at hu1
    have hu' := hu1 (k args)
    simp only [Formula.realize_imp, Formula.realize_inf, Formula.realize_equal, realize_subst1,
      Term.realize_var, Function.update_self] at hu'
    have h1 : Ak.Realize (Function.update (Function.update
        (fun u => if h : u < p + 1 then args ⟨u, h⟩ else 0) (p + 1) v) (p + 2) (k args)) :=
      (formula_realize_congr fun u hu => by
        have := hAk_fv u hu; simp [Function.update, show u ≠ p + 2 by omega]).mp hAv
    have h2 : Ak.Realize (Function.update (Function.update (Function.update
        (fun u => if h : u < p + 1 then args ⟨u, h⟩ else 0) (p + 1) v) (p + 2) (k args)) (p + 1)
        (k args)) :=
      (formula_realize_congr fun u hu => by
        have := hAk_fv u hu
        by_cases hlt : u < p + 1
        · simp [Function.update, show u ≠ p + 2 by omega, Nat.ne_of_lt hlt, hlt]
        · have heq : u = p + 1 := by omega
          rw [heq]; simp [Function.update]).mp (hAk_nat args)
    have hveq : v = k args := by
      simpa [Function.update, Nat.ne_of_lt (Nat.lt_succ_self (p + 1))] using hu' ⟨h1, h2⟩
    rw [hveq] at hle
    exact hle
  have hNat : ∀ args : Fin (p + 1) → ℕ,
      let _ := tacNatStruct T.hasCmod nMod
      Z.Realize (fun v => if h : v < p + 1 then args ⟨v, h⟩
        else if v = p + 1 then
          ∑ u ∈ Finset.range (len (args 0)),
            2 ^ (len (args 0) - 1 - u) * k (consArg (alpha u) (fun j => args j.succ))
        else 0) := by
    intro args
    let _ := tacNatStruct T.hasCmod nMod
    let L := len (args 0)
    let S := ∑ u ∈ Finset.range L, 2 ^ (L - 1 - u) * k (consArg (alpha u) (fun j => args j.succ))
    have hS_lt : S < 2 ^ L := by
      have hle : S ≤ ∑ u ∈ Finset.range L, 2 ^ (L - 1 - u) :=
        Finset.sum_le_sum fun u _ =>
          calc 2 ^ (L - 1 - u) * k (consArg (alpha u) (fun j => args j.succ))
              ≤ 2 ^ (L - 1 - u) * 1 := Nat.mul_le_mul_left _ (hk01 _)
            _ = 2 ^ (L - 1 - u) := mul_one _
      have hrev : ∑ u ∈ Finset.range L, 2 ^ (L - 1 - u) = ∑ r ∈ Finset.range L, 2 ^ r := by
        rw [← Finset.sum_range_reflect (fun r => 2 ^ r) L]
      have hgeom : ∑ r ∈ Finset.range L, 2 ^ r + 1 = 2 ^ L := by
        induction L with
        | zero => simp
        | succ m ihm => rw [Finset.sum_range_succ, pow_succ]; omega
      omega
    have hS_bit : ∀ r < L, S.testBit r =
      decide (k (consArg (alpha (L - 1 - r)) (fun j => args j.succ)) = 1) := by
      intro r hr
      have hrev : S = ∑ j ∈ Finset.range L,
          k (consArg (alpha (L - 1 - j)) (fun l => args l.succ)) * 2 ^ j := by
        have h1 := Finset.sum_range_reflect
          (fun j => k (consArg (alpha (L - 1 - j)) (fun l => args l.succ)) * 2 ^ j) L
        rw [← h1]
        refine Finset.sum_congr rfl fun u hu => ?_
        have huL : u < L := Finset.mem_range.mp hu
        have hsub : L - 1 - (L - 1 - u) = u := by omega
        rw [hsub, mul_comm]
      rw [hrev]
      have hgeom : ∀ q, ∑ u ∈ Finset.range q, 2 ^ u + 1 = 2 ^ q := fun q => by
        induction q with
        | zero => simp
        | succ q ihq => rw [Finset.sum_range_succ, pow_succ]; omega
      have hsum_bit : ∀ (m : ℕ) (c : ℕ → ℕ), (∀ u, c u ≤ 1) → ∀ j < m,
          (∑ u ∈ Finset.range m, c u * 2 ^ u).testBit j = decide (c j = 1) := by
        intro m c hc
        induction m with
        | zero => intro _ hj; omega
        | succ m ihm =>
          intro j hj
          rw [Finset.sum_range_succ]
          set s0 := ∑ u ∈ Finset.range m, c u * 2 ^ u
          have hlt_m : s0 < 2 ^ m := by
            have hle : s0 ≤ ∑ u ∈ Finset.range m, 2 ^ u :=
              Finset.sum_le_sum fun u _ =>
                calc c u * 2 ^ u ≤ 1 * 2 ^ u := Nat.mul_le_mul_right _ (hc u)
                  _ = 2 ^ u := one_mul _
            have hg := hgeom m; omega
          by_cases hjm : j < m
          · have hpow : 2 ^ m = (2 * 2 ^ (m - j - 1)) * 2 ^ j := by
              conv_lhs => rw [show m = (m - j - 1) + 1 + j by omega, pow_add, pow_add, pow_one,
                mul_comm (2 ^ (m - j - 1)) 2]
            have ihj := ihm j hjm
            rw [Nat.testBit_eq_decide_div_mod_eq] at ihj ⊢
            rw [hpow, ← mul_assoc, Nat.add_mul_div_right _ _ (Nat.two_pow_pos j),
              mul_left_comm (c m) 2, Nat.add_mul_mod_self_left]
            exact ihj
          · have hjeq : j = m := by omega
            subst hjeq
            rw [Nat.testBit_eq_decide_div_mod_eq, Nat.add_mul_div_right _ _ (Nat.two_pow_pos j),
              Nat.div_eq_of_lt hlt_m, zero_add]
            have := hc j; interval_cases (c j) <;> decide
      exact hsum_bit L (fun j => k (consArg (alpha (L - 1 - j)) (fun l => args l.succ)))
        (fun _ => hk01 _) r hr
    let ρ : ℕ → ℕ := fun v => if h : v < p + 1 then args ⟨v, h⟩ else if v = p + 1 then S else 0
    have hpad_val : (padT oneT (varT 0) : (tacLang T.hasCmod).Term ℕ).realize ρ = 2 ^ L := by
      rw [realize_padT_nat, realize_oneT_nat, Term.realize_var]
      simp [ρ, pad_eq_mul, L]
    have hz_val : (varT zVar : (tacLang T.hasCmod).Term ℕ).realize ρ = S := by
      simp [ρ, zVar]
    change (ltF (varT zVar) (padT oneT (varT 0)) ⊓
      bdAllLt iVar (lenT (varT 0)) ((eqF (bitT (varT iVar) (varT zVar)) oneT).iff K)).Realize ρ
    rw [Formula.realize_inf]
    refine ⟨?_, ?_⟩
    · rw [ltF_eq_inf, Formula.realize_inf]
      refine ⟨?_, ?_⟩
      · change (varT zVar : (tacLang T.hasCmod).Term ℕ).realize ρ ≤
          (padT oneT (varT 0) : (tacLang T.hasCmod).Term ℕ).realize ρ
        rw [hz_val, hpad_val]; exact hS_lt.le
      · rw [neF_eq_not, Formula.realize_not, eqF_eq_equal, Formula.realize_equal, hz_val, hpad_val]
        exact hS_lt.ne
    · rw [realize_bdAllLt (by simp [Term.varFinset, iVar])]
      intro r hr
      have hrL : r < L := by
        simp only [lenT_eq_func, Term.realize_func, Term.realize_var, Matrix.cons_val_fin_one] at hr
        exact lt_of_le_of_ne hr.1 hr.2
      simp only [Formula.realize_iff, Formula.realize_equal, K, realize_bdEx hvk_not,
        Formula.realize_inf, Term.realize_var, Function.update_self, realize_oneT_nat]
      have hbit_val : (bitT (b := T.hasCmod) (varT iVar) (varT zVar)).realize (Function.update
          (fun v => if h : v < p + 1 then args ⟨v, h⟩ else if v = p + 1 then S else 0) iVar r) =
          bit r S := by
        simp only [mod2T_eq_sub, twoMulT_eq_add, realize_subT_nat, realize_addT_nat,
          realize_div2T_nat,
          realize_mspT_nat, Term.realize_var, Function.update_self,
          Function.update_of_ne (show zVar ≠ iVar by omega), zVar, Nat.lt_irrefl, dite_false,
          ite_true]
        rw [bit_eq_div_mod, msp_eq_div]; omega
      have hα_val : alphaT.realize (Function.update
          (fun v => if h : v < p + 1 then args ⟨v, h⟩ else if v = p + 1 then S else 0) iVar r) =
          alpha (L - 1 - r) := by
        simp only [alphaT, realize_subT_nat, realize_mspT_nat, realize_padT_nat, realize_oneT_nat,
          realize_addT_nat, Term.realize_var, Function.update_self,
          Function.update_of_ne (show (0 : ℕ) ≠ iVar by omega), Nat.zero_lt_succ, dite_true,
          Fin.mk_zero, pad_eq_mul, mul_one, msp_eq_div, alpha_eq_pow_sub, L]
        rw [Nat.pow_div (by omega) (by omega)]; congr 2; omega
      let a' : Fin (p + 1) → ℕ := consArg (alpha (L - 1 - r)) (fun j => args j.succ)
      rw [hbit_val, bit_eq_one_iff, hS_bit r hrL, decide_eq_true_iff]
      constructor
      · intro hk1
        refine ⟨1, ?_, ?_, rfl⟩
        · have htk_eq : tkS.realize (Function.update
              (fun v => if h : v < p + 1 then args ⟨v, h⟩ else if v = p + 1 then S else 0) iVar r) =
              tk.realize (fun u => if h : u < p + 1 then a' ⟨u, h⟩ else 0) := by
            simp only [tkS, Term.realize_subst]
            refine term_realize_congr fun u hu => ?_
            have hup := htk_fv u hu
            by_cases hu0 : u = 0
            · subst hu0
              simp only [σk, ite_true, a', consArg_eq_finCons, Fin.mk_zero, Fin.cons_zero]
              exact hα_val
            · simp only [σk, ite_eq_right hu0, ite_eq_right (show u ≠ p + 1 by omega),
                Term.realize_var, Function.update_of_ne (show u ≠ iVar by omega), hup, dite_true]
              have hsucc : (⟨u, hup⟩ : Fin (p + 1)) = (⟨u - 1, by omega⟩ : Fin p).succ := by
                ext; simp; omega
              rw [hsucc]; simp only [a', consArg_eq_finCons, Fin.cons_succ]
          change 1 ≤ tkS.realize _
          rw [htk_eq]
          exact calc 1 = k a' := hk1.symm
            _ ≤ _ := hle_k a'
        · simp only [AkS, Formula.Realize, BoundedFormula.realize_subst]
          refine (formula_realize_congr ?_).mp (hAk_nat a')
          intro u hu
          have hup := hAk_fv u hu
          by_cases hu0 : u = 0
          · subst hu0
            have hα2 : alphaT.realize (Function.update (Function.update
                (fun v => if h : v < p + 1 then args ⟨v, h⟩ else if v = p + 1 then S else 0) iVar r)
                vVar 1) = alpha (L - 1 - r) := by
              rw [← hα_val]
              exact term_realize_congr fun w hw => by
                rw [halphaT_fv, Finset.mem_insert, Finset.mem_singleton] at hw
                rcases hw with rfl | rfl <;>
                  simp [Function.update, show (0 : ℕ) ≠ vVar by omega,
                    show iVar ≠ vVar by omega]
            simp only [σk, ite_true, a', consArg_eq_finCons, Nat.zero_lt_succ, dite_true,
              Fin.mk_zero,
              Fin.cons_zero]
            exact hα2.symm
          · by_cases hup1 : u = p + 1
            · rw [hup1]; simp only [σk, ite_eq_right (show p + 1 ≠ 0 by omega), ite_true,
                Term.realize_var, Function.update_self, Nat.lt_irrefl, dite_false]
              exact hk1
            · have hult : u < p + 1 := by omega
              simp only [σk, ite_eq_right hu0, ite_eq_right hup1, Term.realize_var,
                Function.update_of_ne (show u ≠ vVar by omega),
                Function.update_of_ne (show u ≠ iVar by omega), ρ, hult, dite_true]
              have hsucc : (⟨u, hult⟩ : Fin (p + 1)) = (⟨u - 1, by omega⟩ : Fin p).succ := by
                ext; simp; omega
              rw [hsucc]; simp only [a', consArg_eq_finCons, Fin.cons_succ]
      · rintro ⟨v, _, hAv, rfl⟩
        obtain ⟨_, hmU, hrU⟩ := hNatSound hAk_uniq (fun _ => 0) (fun _ h => nomatch h)
        rw [List.mem_singleton.mp hmU, realize_allVars] at hrU
        have hu := hrU a'
        rw [realize_allVar] at hu
        have hu1 := hu 1
        rw [realize_allVar] at hu1
        have hu' := hu1 (k a')
        simp only [Formula.realize_imp, Formula.realize_inf, Formula.realize_equal, realize_subst1,
          Term.realize_var, Function.update_self] at hu'
        have h1 : Ak.Realize (Function.update (Function.update
            (fun u => if h : u < p + 1 then a' ⟨u, h⟩ else 0) (p + 1) 1) (p + 2) (k a')) := by
          simp only [AkS, Formula.Realize, BoundedFormula.realize_subst] at hAv
          refine (formula_realize_congr ?_).mp hAv
          intro u hu
          have hup := hAk_fv u hu
          by_cases hu0 : u = 0
          · subst hu0
            have hα2 : alphaT.realize (Function.update (Function.update
                (fun v => if h : v < p + 1 then args ⟨v, h⟩ else if v = p + 1 then S else 0) iVar r)
                vVar 1) = alpha (L - 1 - r) := by
              rw [← hα_val]
              exact term_realize_congr fun w hw => by
                rw [halphaT_fv, Finset.mem_insert, Finset.mem_singleton] at hw
                rcases hw with rfl | rfl <;>
                  simp [Function.update, show (0 : ℕ) ≠ vVar by omega,
                    show iVar ≠ vVar by omega]
            simp only [σk, ite_true, a', consArg_eq_finCons,
              Function.update_of_ne (show (0 : ℕ) ≠ p + 2 by omega),
              Function.update_of_ne (show (0 : ℕ) ≠ p + 1 by omega), Nat.zero_lt_succ, dite_true,
              Fin.mk_zero, Fin.cons_zero]
            exact hα2
          · by_cases hup1 : u = p + 1
            · rw [hup1]; simp [σk, Function.update]
            · have hult : u < p + 1 := by omega
              simp only [σk, ite_eq_right hu0, ite_eq_right hup1, Term.realize_var,
                Function.update_of_ne (show u ≠ vVar by omega),
                Function.update_of_ne (show u ≠ iVar by omega),
                Function.update_of_ne (show u ≠ p + 2 by omega),
                Function.update_of_ne hup1, ρ, hult, dite_true]
              have hsucc : (⟨u, hult⟩ : Fin (p + 1)) = (⟨u - 1, by omega⟩ : Fin p).succ := by
                ext; simp; omega
              rw [hsucc]; simp only [a', consArg_eq_finCons, Fin.cons_succ]
        have h2 : Ak.Realize (Function.update (Function.update (Function.update
            (fun u => if h : u < p + 1 then a' ⟨u, h⟩ else 0) (p + 1) 1) (p + 2) (k a')) (p + 1)
            (k a')) :=
          (formula_realize_congr fun u hu => by
            have := hAk_fv u hu
            by_cases hlt : u < p + 1
            · simp [Function.update, show u ≠ p + 2 by omega, Nat.ne_of_lt hlt, hlt]
            · have heq : u = p + 1 := by omega
              rw [heq]; simp [Function.update]).mp (hAk_nat a')
        have h1eq := hu' ⟨h1, h2⟩
        symm; simpa [Function.update, Nat.ne_of_lt (Nat.lt_succ_self (p + 1))] using h1eq
  exact ⟨Z, padT oneT (varT 0), hZ_esb, hZ_fv,
    fun v hv => by simp [oneT_eq_func, Term.varFinset] at hv; omega, hEx, hUniq, hNat⟩

end GeneralODE1

end

end Papers.arxiv_2605_23805
