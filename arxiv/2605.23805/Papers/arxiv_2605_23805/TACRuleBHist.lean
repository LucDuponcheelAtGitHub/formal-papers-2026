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

public import Papers.arxiv_2605_23805.TACRuleBasicHelpers
import Mathlib.Tactic.FinCases

/-!
# History Formula `BHist` and Unprovability of `n-PIND*` (`arXiv:2605.23805`, Sec. 4.3)

This module defines the explicit sharply bounded history formula `BHist n hn` for `cmodn n`,
proves its base case `TAC⁰ ⊢ BHist(0, 0, 0)`, its pairing reduction `BHist → BHistPaired`, and
`BHist_no_conclusion`: the conclusion of `n-PIND*(BHist n hn)` is NOT derivable in `TAC⁰[n]`
(via collapse to `TAC⁰`, `lemma_TACFAC_ii`, and Razborov–Smolensky `cmodn_not_inFAC0`).
-/

namespace Papers.arxiv_2605_23805

open FirstOrder FirstOrder.Language

private theorem subst_termVar_bh (x : ℕ) (σ : ℕ → L_TAC0.Term ℕ) :
    (Term.var x).subst σ = σ x := rfl

private theorem subst_varT_bh (x : ℕ) (σ : ℕ → L_TAC0.Term ℕ) :
    (varT x).subst σ = σ x := rfl

private theorem subst_zeroT_bh (σ : ℕ → L_TAC0.Term ℕ) :
    (zeroT : L_TAC0.Term ℕ).subst σ = zeroT := by
  simp only [zeroT, Term.subst]; congr 1; funext i; exact Fin.elim0 i

private theorem subst_oneT_bh (σ : ℕ → L_TAC0.Term ℕ) :
    (oneT : L_TAC0.Term ℕ).subst σ = oneT := by
  simp only [oneT, Term.subst]; congr 1; funext i; exact Fin.elim0 i

private theorem subst_unary_bh (f : TacFunc false 1) (t : L_TAC0.Term ℕ) (σ : ℕ → L_TAC0.Term ℕ) :
    (Term.func f ![t]).subst σ = Term.func f ![t.subst σ] := by
  simp only [Term.subst]; congr 1; funext i; fin_cases i; rfl

private theorem subst_bin_bh (f : TacFunc false 2) (t u : L_TAC0.Term ℕ) (σ : ℕ → L_TAC0.Term ℕ) :
    (Term.func f ![t, u]).subst σ = Term.func f ![t.subst σ, u.subst σ] := by
  simp only [Term.subst]; congr 1; funext i; fin_cases i <;> rfl

private theorem subst_lenT_bh (t : L_TAC0.Term ℕ) (σ : ℕ → L_TAC0.Term ℕ) :
    (lenT t).subst σ = lenT (t.subst σ) := subst_unary_bh .len t σ

private theorem subst_div2T_bh (t : L_TAC0.Term ℕ) (σ : ℕ → L_TAC0.Term ℕ) :
    (div2T t).subst σ = div2T (t.subst σ) := subst_unary_bh .div2 t σ

private theorem subst_addT_bh (t u : L_TAC0.Term ℕ) (σ : ℕ → L_TAC0.Term ℕ) :
    (addT t u).subst σ = addT (t.subst σ) (u.subst σ) := subst_bin_bh .add t u σ

private theorem subst_subT_bh (t u : L_TAC0.Term ℕ) (σ : ℕ → L_TAC0.Term ℕ) :
    (subT t u).subst σ = subT (t.subst σ) (u.subst σ) := subst_bin_bh .sub t u σ

private theorem subst_padT_bh (t u : L_TAC0.Term ℕ) (σ : ℕ → L_TAC0.Term ℕ) :
    (padT t u).subst σ = padT (t.subst σ) (u.subst σ) := subst_bin_bh .pad t u σ

private theorem subst_mspT_bh (t u : L_TAC0.Term ℕ) (σ : ℕ → L_TAC0.Term ℕ) :
    (mspT t u).subst σ = mspT (t.subst σ) (u.subst σ) := subst_bin_bh .msp t u σ

private theorem subst_imp_bh (φ ψ : L_TAC0.Formula ℕ) (σ : ℕ → L_TAC0.Term ℕ) :
    (φ.imp ψ).subst σ = (φ.subst σ).imp (ψ.subst σ) := rfl

private theorem subst_inf_bh (φ ψ : L_TAC0.Formula ℕ) (σ : ℕ → L_TAC0.Term ℕ) :
    (φ ⊓ ψ).subst σ = φ.subst σ ⊓ ψ.subst σ := rfl

private theorem subst_sup_bh (φ ψ : L_TAC0.Formula ℕ) (σ : ℕ → L_TAC0.Term ℕ) :
    (φ ⊔ ψ).subst σ = φ.subst σ ⊔ ψ.subst σ := rfl

private theorem subst_iff_bh (φ ψ : L_TAC0.Formula ℕ) (σ : ℕ → L_TAC0.Term ℕ) :
    (φ.iff ψ).subst σ = (φ.subst σ).iff (ψ.subst σ) := rfl

private theorem subst_neF_bh (t u : L_TAC0.Term ℕ) (σ : ℕ → L_TAC0.Term ℕ) :
    (neF t u).subst σ = neF (t.subst σ) (u.subst σ) := by
  change ((eqF t u).subst σ).not = _; rw [subst_eqF]

private theorem subst_notMem_bh {t s : L_TAC0.Term ℕ} {w : ℕ} (h : w ∉ t.varFinset) :
    t.subst (fun y => if y = w then s else Term.var y) = t :=
  substTerm1_of_notMem h

private theorem fv_not_bh {L : FirstOrder.Language} (φ : L.Formula ℕ) :
    φ.not.freeVarFinset = φ.freeVarFinset := by
  change (φ.imp ⊥).freeVarFinset = _; simp [BoundedFormula.freeVarFinset]

private theorem fv_imp_bh {L : FirstOrder.Language} (φ ψ : L.Formula ℕ) :
    (φ.imp ψ).freeVarFinset = φ.freeVarFinset ∪ ψ.freeVarFinset := rfl

private theorem fv_inf_bh {L : FirstOrder.Language} (φ ψ : L.Formula ℕ) :
    (φ ⊓ ψ).freeVarFinset = φ.freeVarFinset ∪ ψ.freeVarFinset := by
  change ((φ.imp ψ.not).not).freeVarFinset = _
  rw [fv_not_bh, fv_imp_bh, fv_not_bh]

private theorem fv_sup_bh {L : FirstOrder.Language} (φ ψ : L.Formula ℕ) :
    (φ ⊔ ψ).freeVarFinset = φ.freeVarFinset ∪ ψ.freeVarFinset := by
  change (φ.not.imp ψ).freeVarFinset = _; rw [fv_imp_bh, fv_not_bh]

private theorem fv_eqF_bh (t u : L_TAC0.Term ℕ) :
    (eqF t u).freeVarFinset ⊆ t.varFinset ∪ u.varFinset := by
  intro v hv
  change v ∈ ((t.relabel (Sum.inl : ℕ → ℕ ⊕ Fin 0)).varFinsetLeft ∪
    (u.relabel (Sum.inl : ℕ → ℕ ⊕ Fin 0)).varFinsetLeft) at hv
  rw [Finset.mem_union] at hv ⊢
  rcases hv with h | h
  · exact Or.inl (relabel_varFinsetLeft_subset t h)
  · exact Or.inr (relabel_varFinsetLeft_subset u h)

private theorem fv_leF_bh (t u : L_TAC0.Term ℕ) :
    (leF t u).freeVarFinset ⊆ t.varFinset ∪ u.varFinset := by
  intro v hv
  simp only [leF_eq_rel, Relations.formula, Relations.boundedFormula, BoundedFormula.freeVarFinset,
    Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union] at hv ⊢
  obtain ⟨i, hi⟩ := hv; fin_cases i
  · exact Or.inl (relabel_varFinsetLeft_subset t hi)
  · exact Or.inr (relabel_varFinsetLeft_subset u hi)

private theorem fv_neF_bh (t u : L_TAC0.Term ℕ) :
    (neF t u).freeVarFinset ⊆ t.varFinset ∪ u.varFinset := by
  change (eqF t u).not.freeVarFinset ⊆ _; rw [fv_not_bh]; exact fv_eqF_bh t u

private theorem fv_ltF_bh (t u : L_TAC0.Term ℕ) :
    (ltF t u).freeVarFinset ⊆ t.varFinset ∪ u.varFinset := by
  change (leF t u ⊓ neF t u).freeVarFinset ⊆ _; rw [fv_inf_bh]
  exact Finset.union_subset (fv_leF_bh t u) (fv_neF_bh t u)

private theorem varFinset_bin_bh (f : TacFunc false 2) (t u : L_TAC0.Term ℕ) :
    (Term.func f ![t, u]).varFinset = t.varFinset ∪ u.varFinset := by
  ext v; simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_union]
  constructor
  · rintro ⟨i, hi⟩; fin_cases i
    · exact Or.inl hi
    · exact Or.inr hi
  · rintro (h | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩

private theorem varFinset_addT_bh (t u : L_TAC0.Term ℕ) :
    (addT t u).varFinset = t.varFinset ∪ u.varFinset := varFinset_bin_bh .add t u

private theorem varFinset_subT_bh (t u : L_TAC0.Term ℕ) :
    (subT t u).varFinset = t.varFinset ∪ u.varFinset := varFinset_bin_bh .sub t u

private theorem varFinset_padT_bh (t u : L_TAC0.Term ℕ) :
    (padT t u).varFinset = t.varFinset ∪ u.varFinset := varFinset_bin_bh .pad t u

private theorem varFinset_mspT_bh (t u : L_TAC0.Term ℕ) :
    (mspT t u).varFinset = t.varFinset ∪ u.varFinset := varFinset_bin_bh .msp t u

private theorem varFinset_lenT_bh (t : L_TAC0.Term ℕ) : (lenT t).varFinset = t.varFinset := by
  simp [Term.varFinset]

private theorem varFinset_div2T_bh (t : L_TAC0.Term ℕ) : (div2T t).varFinset = t.varFinset := by
  simp [Term.varFinset]

private theorem varFinset_mod2T_bh (t : L_TAC0.Term ℕ) : (mod2T t).varFinset = t.varFinset := by
  change (subT t (addT (div2T t) (div2T t))).varFinset = _
  rw [varFinset_subT_bh, varFinset_addT_bh, varFinset_div2T_bh]; simp

private theorem cast_head_bh {Γ : List (L_TAC0.Formula ℕ)} {φ ψ : L_TAC0.Formula ℕ}
    (h : φ = ψ) (hd : Derives tac0Spec Γ [φ]) : Derives tac0Spec Γ [ψ] := h ▸ hd

private theorem cut1_bh {Γ : List (L_TAC0.Formula ℕ)} {φ ψ : L_TAC0.Formula ℕ}
    (h1 : Derives tac0Spec Γ [φ]) (h2 : Derives tac0Spec (φ :: Γ) [ψ]) :
    Derives tac0Spec Γ [ψ] :=
  .cut φ (Derives.permR (List.Perm.swap _ _ _) (Derives.weakR ψ h1)) h2

private theorem cut0_bh {Γ : List (L_TAC0.Formula ℕ)} {φ : L_TAC0.Formula ℕ}
    (h1 : Derives tac0Spec Γ [φ]) (h2 : Derives tac0Spec (φ :: Γ) []) :
    Derives tac0Spec Γ [] :=
  .cut φ h1 h2

private theorem weakL0_bh {Γ : List (L_TAC0.Formula ℕ)} {φ : L_TAC0.Formula ℕ}
    (h : Derives tac0Spec [] [φ]) : Derives tac0Spec Γ [φ] :=
  h.weakL_subset (fun _ hx => (List.not_mem_nil hx).elim)

private theorem weakL1_bh {Γ : List (L_TAC0.Formula ℕ)} {φ ψ : L_TAC0.Formula ℕ}
    (h : Derives tac0Spec [φ] [ψ]) : Derives tac0Spec (φ :: Γ) [ψ] :=
  h.weakL_subset (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)

private theorem eqSymm1_bh {Γ : List (L_TAC0.Formula ℕ)} {t₁ t₂ : L_TAC0.Term ℕ}
    (h : Derives tac0Spec Γ [eqF t₁ t₂]) : Derives tac0Spec Γ [eqF t₂ t₁] :=
  cut1_bh h (Derives.eqSymm (T := tac0Spec) t₁ t₂)

private theorem andE1_bh {Γ : List (L_TAC0.Formula ℕ)} {φ ψ : L_TAC0.Formula ℕ}
    (h : Derives tac0Spec Γ [φ ⊓ ψ]) : Derives tac0Spec Γ [φ] :=
  cut1_bh h (Derives.andL (Derives.of_mem List.mem_cons_self List.mem_cons_self))

private theorem andE2_bh {Γ : List (L_TAC0.Formula ℕ)} {φ ψ : L_TAC0.Formula ℕ}
    (h : Derives tac0Spec Γ [φ ⊓ ψ]) : Derives tac0Spec Γ [ψ] :=
  cut1_bh h (Derives.andL (Derives.of_mem (List.mem_cons_of_mem _ List.mem_cons_self)
    List.mem_cons_self))

private theorem iffMP1_bh {Γ : List (L_TAC0.Formula ℕ)} {φ ψ : L_TAC0.Formula ℕ}
    (hiff : Derives tac0Spec Γ [φ.iff ψ]) (hφ : Derives tac0Spec Γ [φ]) :
    Derives tac0Spec Γ [ψ] :=
  cut1_bh hiff (Derives.iffL1 (Derives.permR (List.Perm.swap _ _ _) (Derives.weakR ψ hφ))
    (Derives.of_mem List.mem_cons_self List.mem_cons_self))

private theorem iffMP2_bh {Γ : List (L_TAC0.Formula ℕ)} {φ ψ : L_TAC0.Formula ℕ}
    (hiff : Derives tac0Spec Γ [φ.iff ψ]) (hψ : Derives tac0Spec Γ [ψ]) :
    Derives tac0Spec Γ [φ] :=
  cut1_bh hiff (Derives.iffL2 (Derives.permR (List.Perm.swap _ _ _) (Derives.weakR φ hψ))
    (Derives.of_mem List.mem_cons_self List.mem_cons_self))

private theorem eqRw1_bh {Γ : List (L_TAC0.Formula ℕ)} (x : ℕ) (t₁ t₂ : L_TAC0.Term ℕ)
    (φ ψ₁ ψ₂ : L_TAC0.Formula ℕ)
    (h1 : subst1 x t₁ φ = ψ₁) (h2 : subst1 x t₂ φ = ψ₂)
    (heq : Derives tac0Spec Γ [eqF t₁ t₂]) (hψ₁ : Derives tac0Spec Γ [ψ₁]) :
    Derives tac0Spec Γ [ψ₂] := by
  have h1' : @subst1 (tacLang tac0Spec.hasCmod) x t₁ φ = ψ₁ := h1
  have h2' : @subst1 (tacLang tac0Spec.hasCmod) x t₂ φ = ψ₂ := h2
  have h : Derives tac0Spec Γ [@subst1 (tacLang tac0Spec.hasCmod) x t₁ φ] := h1'.symm ▸ hψ₁
  have hr := Derives.eqRewriteR (T := tac0Spec) (Γ := Γ) (Δ := []) x t₁ t₂ φ heq h
  exact h2' ▸ hr

private theorem basicAx_eq_bh {Γ : List (L_TAC0.Formula ℕ)} {φ ψ : L_TAC0.Formula ℕ}
    (hφ : φ ∈ basicAxiomList false) (σ : ℕ → L_TAC0.Term ℕ) (heq : φ.subst σ = ψ) :
    Derives tac0Spec Γ [ψ] := by
  rw [← heq]; exact basicAx_tac0 φ hφ σ

private theorem allL_self_bh {Γ : List (L_TAC0.Formula ℕ)} (x : ℕ) (φ : L_TAC0.Formula ℕ) :
    Derives tac0Spec (allVar x φ :: Γ) [φ] := by
  have hfn : (fun y => if y = x then (varT x : L_TAC0.Term ℕ) else varT y) = Term.var := by
    funext y; by_cases hy : y = x <;> simp [hy]
  have hself : subst1 x (varT x) φ = φ := by
    change φ.subst _ = _; rw [hfn, formula_subst_var]
  have h1 : Derives tac0Spec (subst1 x (varT x) φ :: Γ) [φ] :=
    hself.symm ▸ (Derives.of_mem List.mem_cons_self List.mem_cons_self :
      Derives tac0Spec (φ :: Γ) [φ])
  exact .allL (T := tac0Spec) x (varT x) φ h1

private theorem exL_self_bh {Γ Δ : List (L_TAC0.Formula ℕ)} (x : ℕ) (φ : L_TAC0.Formula ℕ)
    (hΓ : ∀ ψ ∈ Γ, x ∉ ψ.freeVarFinset) (hΔ : ∀ ψ ∈ Δ, x ∉ ψ.freeVarFinset)
    (hbody : Derives tac0Spec (φ :: Γ) Δ) :
    Derives tac0Spec (exVar x φ :: Γ) Δ := by
  have hfn : (fun y => if y = x then (varT x : L_TAC0.Term ℕ) else varT y) = Term.var := by
    funext y; by_cases hy : y = x <;> simp [hy]
  have hself : subst1 x (varT x) φ = φ := by
    change φ.subst _ = _; rw [hfn, formula_subst_var]
  exact Derives.exL (T := tac0Spec) x x φ hΓ hΔ (not_mem_freeVarFinset_exVar x φ)
    (hself.symm ▸ hbody)

private theorem exVar_alpha_bh (x x' : ℕ) (φ : L_TAC0.Formula ℕ)
    (hx' : x' ∉ φ.freeVarFinset.erase x) :
    exVar x φ = exVar x' (subst1 x (varT x') φ) := by
  change (allVar x φ.not).not = (allVar x' (subst1 x (varT x') φ).not).not
  congr 1
  have hx'' : x' ∉ φ.not.freeVarFinset.erase x := by rwa [fv_not_bh]
  exact allVar_alpha x x' φ.not hx''

private theorem realize_mod2T_bh (t : L_TAC0.Term ℕ) (ρ : ℕ → ℕ) :
    (let _ := tacNatStruct false 0; t.realize ρ % 2) =
      (let _ := tacNatStruct false 0; (mod2T t).realize ρ) := by
  let _ := tacNatStruct false 0
  change t.realize ρ % 2 = (subT t (addT (div2T t) (div2T t))).realize ρ
  rw [realize_subT_nat, realize_addT_nat, realize_div2T_nat]
  omega

public section

/-- Explicit sharply bounded history formula `BHist n hn` (`n > 1`, free vars `0 = a, 1 = y₀,
2 = y₁`) expressing `y₀ = cmodn n a a` and `y₁ = histModSeq n 0 (· % 2) a`. -/
@[expose] def BHist (n : ℕ) (hn : 1 < n) : L_TAC0.Formula ℕ :=
  let d := len n
  let stepRel (mT : L_TAC0.Term ℕ) (cPrev cNext : Fin n) : L_TAC0.Formula ℕ :=
    (eqF mT zeroT ⊓ eqF (numeral cNext.val) (numeral cPrev.val)) ⊔
      (eqF mT oneT ⊓ eqF (numeral cNext.val) (numeral ((cPrev.val + 1) % n)))
  ltF (varT 1) (numeral n) ⊓
    leF (lenT (varT 2)) (natMulTerm d (lenT (varT 0))) ⊓
    ((eqF (varT 0) zeroT).imp (eqF (varT 1) zeroT ⊓ eqF (varT 2) zeroT)) ⊓
    ((neF (varT 0) zeroT).imp
      (slotIs n (varT 2) (subT (lenT (varT 0)) oneT) ⟨0, by omega⟩ ⊓
       finOr n (fun cLast => slotIs n (varT 2) zeroT cLast ⊓
         ((eqF (mod2T (varT 0)) zeroT ⊓ eqF (varT 1) (numeral cLast.val)) ⊔
          (eqF (mod2T (varT 0)) oneT ⊓ eqF (varT 1) (numeral ((cLast.val + 1) % n))))) ⊓
       bdAllLt 3 (lenT (varT 0))
         ((neF (varT 3) zeroT).imp
           (finOr n fun cPrev => finOr n fun cNext =>
             slotIs n (varT 2) (varT 3) cPrev ⊓
               slotIs n (varT 2) (subT (varT 3) oneT) cNext ⊓
               stepRel (mod2T (mspT (varT 0) (varT 3))) cPrev cNext))))

/-- `BHist n hn` is `esb` in `TAC⁰` and `TAC⁰[n]`. -/
theorem BHist_isEsb {n : ℕ} (hn : 1 < n) :
    IsEsb tac0Spec (BHist n hn) ∧ IsEsb (tac0RuleSpec n) (BHist n hn) := by
  have h : IsEsb tac0Spec (BHist n hn) :=
    ((((IsEsb.lt _ _).and (.le _ _)).and
      ((IsEsb.equal _ _).imp ((IsEsb.equal _ _).and (IsEsb.equal _ _)))).and
      ((IsEsb.equal _ _).not.imp
        (((slotIs_isSbf _ _ _ _).isEsb.and
          (IsEsb.finOr fun _ => (slotIs_isSbf _ _ _ _).isEsb.and
            (((IsEsb.equal _ _).and (IsEsb.equal _ _)).or
              ((IsEsb.equal _ _).and (IsEsb.equal _ _))))).and
          (IsEsb.sbdAllLt (by simp [Term.varFinset]) ((IsEsb.equal _ _).not.imp
            (IsEsb.finOr fun _ => IsEsb.finOr fun _ =>
              (((slotIs_isSbf _ _ _ _).isEsb.and (slotIs_isSbf _ _ _ _).isEsb).and
                (((IsEsb.equal _ _).and (IsEsb.equal _ _)).or
                  ((IsEsb.equal _ _).and (IsEsb.equal _ _))))))))))
  exact ⟨h, (tac0Rule_esb_iff_tac0_esb n).mpr h⟩

/-- Every free variable of `BHist n hn` is `≤ 2`. -/
theorem BHist_freeVarFinset {n : ℕ} (hn : 1 < n) {v : ℕ}
    (hv : v ∈ (BHist n hn).freeVarFinset) : v ≤ 2 := by
  simp only [BHist, fv_inf_bh, fv_imp_bh, Finset.mem_union] at hv
  rcases hv with ((((h1a | h1b) | h2) | (h3a | (h3b | h3c))) | (h4 | ((h5 | h6) | h7)))
  · have h := fv_leF_bh _ _ h1a; simp [numeral_varFinset] at h; omega
  · have h := fv_neF_bh _ _ h1b; simp [numeral_varFinset] at h; omega
  · have h := fv_leF_bh _ _ h2
    rw [Finset.mem_union] at h
    rcases h with ha | hb
    · simp at ha; omega
    · have := natMulTerm_varFinset _ _ hb; simp at this; omega
  · have h := fv_eqF_bh _ _ h3a; simp at h; omega
  · have h := fv_eqF_bh _ _ h3b; simp at h; omega
  · have h := fv_eqF_bh _ _ h3c; simp at h; omega
  · have h := fv_neF_bh _ _ h4; simp at h; omega
  · rcases slotIs_freeVarFinset_subset _ _ _ h5 with h | h
    · simp at h; omega
    · simp at h; omega
  · obtain ⟨c, hc⟩ := mem_finOr_freeVarFinset h6
    simp only [fv_inf_bh, fv_sup_bh, Finset.mem_union] at hc
    rcases hc with hs | ((ha | hb) | (hc' | hd))
    · rcases slotIs_freeVarFinset_subset _ _ c hs with h | h
      · simp at h; omega
      · simp at h
    · have h := fv_eqF_bh _ _ ha; simp at h; omega
    · have h := fv_eqF_bh _ _ hb; simp [numeral_varFinset] at h; omega
    · have h := fv_eqF_bh _ _ hc'; simp at h; omega
    · have h := fv_eqF_bh _ _ hd; simp [numeral_varFinset] at h; omega
  · have hsub := Finset.mem_erase.mp (freeVarFinset_allVar_subset 3 _ h7)
    have hne3 : v ≠ 3 := hsub.1
    have h2 := hsub.2
    simp only [fv_imp_bh, Finset.mem_union] at h2
    rcases h2 with h1 | (h2 | (h3 | h4))
    · have h := fv_leF_bh _ _ h1; simp at h; omega
    · have h := fv_neF_bh _ _ h2; simp at h; omega
    · have h := fv_neF_bh _ _ h3; simp at h; omega
    · obtain ⟨c1, hc1⟩ := mem_finOr_freeVarFinset h4
      obtain ⟨c2, hc2⟩ := mem_finOr_freeVarFinset hc1
      simp only [fv_inf_bh, fv_sup_bh, Finset.mem_union] at hc2
      rcases hc2 with (hs1 | hs2) | ((ha | hb) | (hc' | hd))
      · rcases slotIs_freeVarFinset_subset _ _ c1 hs1 with h | h
        · simp at h; omega
        · simp at h; omega
      · rcases slotIs_freeVarFinset_subset _ _ c2 hs2 with h | h
        · simp at h; omega
        · simp at h; omega
      · have h := fv_eqF_bh _ _ ha; simp at h; omega
      · have h := fv_eqF_bh _ _ hb; simp [numeral_varFinset] at h
      · have h := fv_eqF_bh _ _ hc'; simp at h; omega
      · have h := fv_eqF_bh _ _ hd; simp [numeral_varFinset] at h

/-- `pindModFun n 0 (· % 2) x = cmodn n x x` for all `n > 1` and `x : ℕ`. -/
theorem pindModFun_mod2_eq_cmodn {n : ℕ} (_hn : 1 < n) (x : ℕ) :
    pindModFun n 0 (fun m => m % 2) x = cmodn n x x := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    cases x with
    | zero => simp [cmodn_eq_sum_mod, len_zero]
    | succ m =>
      have hlt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (by omega) (by omega)
      rw [pindModFun_succ, stepModN_eq_mod, ih _ hlt, cmodn_eq_sum_mod, cmodn_eq_sum_mod,
        len_eq_len_div_two_add_one (Nat.succ_ne_zero m), Finset.sum_range_succ']
      have h0 : bit 0 (m + 1) = (m + 1) % 2 := by rw [bit_eq_div_mod]; simp
      have hsucc : ∀ u, bit (u + 1) (m + 1) = bit u ((m + 1) / 2) := fun u => by
        simp only [bit, Nat.testBit_succ]
      simp only [h0, hsucc, Nat.mod_add_mod]

/-- Base case: `TAC⁰ ⊢ BHist(0, 0, 0)`. -/
theorem BHist_base {n : ℕ} (hn : 1 < n) :
    Derives tac0Spec [] [subst1 0 zeroT (subst1 1 zeroT (subst1 2 zeroT (BHist n hn)))] := by
  let σ012 : ℕ → L_TAC0.Term ℕ := fun v => if v = 0 ∨ v = 1 ∨ v = 2 then zeroT else varT v
  let tail : L_TAC0.Formula ℕ :=
    slotIs n (varT 2) (subT (lenT (varT 0)) oneT) ⟨0, by omega⟩ ⊓
      finOr n (fun cLast => slotIs n (varT 2) zeroT cLast ⊓
        ((eqF (mod2T (varT 0)) zeroT ⊓ eqF (varT 1) (numeral cLast.val)) ⊔
         (eqF (mod2T (varT 0)) oneT ⊓ eqF (varT 1) (numeral ((cLast.val + 1) % n))))) ⊓
      bdAllLt 3 (lenT (varT 0))
        ((neF (varT 3) zeroT).imp
          (finOr n fun cPrev => finOr n fun cNext =>
            slotIs n (varT 2) (varT 3) cPrev ⊓
              slotIs n (varT 2) (subT (varT 3) oneT) cNext ⊓
              ((eqF (mod2T (mspT (varT 0) (varT 3))) zeroT ⊓
                  eqF (numeral cNext.val) (numeral cPrev.val)) ⊔
               (eqF (mod2T (mspT (varT 0) (varT 3))) oneT ⊓
                  eqF (numeral cNext.val) (numeral ((cPrev.val + 1) % n))))))
  have hsub : subst1 0 zeroT (subst1 1 zeroT (subst1 2 zeroT (BHist n hn))) =
      ltF zeroT (numeral n) ⊓
        leF (lenT zeroT) (natMulTerm (len n) (lenT zeroT)) ⊓
        ((eqF zeroT zeroT).imp (eqF zeroT zeroT ⊓ eqF zeroT zeroT)) ⊓
        ((neF zeroT zeroT).imp (tail.subst σ012)) := by
    have hcomp : subst1 0 zeroT (subst1 1 zeroT (subst1 2 zeroT (BHist n hn))) =
        (BHist n hn).subst σ012 := by
      simp only [subst1, formula_subst_subst]
      refine formula_subst_congr fun v _ => ?_
      by_cases hv2 : v = 2
      · subst hv2; simp only [↓reduceIte, subst_zeroT_bh, σ012, or_true]
      · by_cases hv1 : v = 1
        · subst hv1; simp only [hv2, ↓reduceIte, subst_termVar_bh, subst_zeroT_bh, σ012, true_or,
            or_true]
        · by_cases hv0 : v = 0
          · subst hv0; simp only [hv2, hv1, ↓reduceIte, subst_termVar_bh, σ012, true_or]
          · simp only [hv2, hv1, hv0, ↓reduceIte, subst_termVar_bh, σ012, or_self]
    rw [hcomp]
    change (((leF (varT 1) (numeral n)).subst σ012 ⊓ (neF (varT 1) (numeral n)).subst σ012) ⊓
        (leF (lenT (varT 2)) (natMulTerm (len n) (lenT (varT 0)))).subst σ012) ⊓
      ((eqF (varT 0) zeroT).subst σ012).imp
        ((eqF (varT 1) zeroT).subst σ012 ⊓ (eqF (varT 2) zeroT).subst σ012) ⊓
      ((neF (varT 0) zeroT).subst σ012).imp (tail.subst σ012) = _
    simp only [subst_leF, subst_neF_bh, subst_eqF, subst_lenT_bh, subst_zeroT_bh,
      numeral_subst, natMulTerm_subst, subst_varT_bh, σ012, ↓reduceIte, true_or, or_true]
  refine cast_head_bh hsub.symm ?_
  refine Derives.andR (Derives.andR (Derives.andR
    (derives_numeral_lt (T := tac0Spec) (by omega : 0 < n)) ?_) ?_) ?_
  · have hmem0 : leF zeroT (varT 0) ∈ basicAxiomList false := by simp [basicAxiomList_eq_axioms]
    have h0le : Derives tac0Spec [] [leF zeroT (natMulTerm (len n) (lenT zeroT))] :=
      basicAx_eq_bh hmem0 (fun | 0 => natMulTerm (len n) (lenT zeroT) | k => varT k)
        (by simp only [subst_leF, subst_zeroT_bh, subst_varT_bh]; rfl)
    have hmem9 : eqF (lenT zeroT) zeroT ∈ basicAxiomList false := by simp [basicAxiomList_eq_axioms]
    have h9 : Derives tac0Spec [] [eqF zeroT (lenT zeroT)] :=
      eqSymm1_bh (basicAx_eq_bh hmem9 Term.var
        (by simp only [subst_eqF, subst_lenT_bh, subst_zeroT_bh]; rfl))
    have hsub0 : ∀ s : L_TAC0.Term ℕ,
        subst1 0 s (leF (varT 0) (natMulTerm (len n) (lenT zeroT))) =
          leF s (natMulTerm (len n) (lenT zeroT)) := fun s => by
      change (leF (varT 0) _).subst _ = _
      have h0not : 0 ∉ (natMulTerm (len n) (lenT zeroT)).varFinset := fun h => by
        have := natMulTerm_varFinset (len n) (lenT zeroT) h; simp at this
      rw [subst_leF, subst_notMem_bh h0not, subst_varT_bh]; simp
    exact eqRw1_bh 0 zeroT (lenT zeroT) (leF (varT 0) (natMulTerm (len n) (lenT zeroT))) _ _
      (hsub0 _) (hsub0 _) h9 h0le
  · exact .impR _ _ (Derives.andR (weakL0_bh (.eqRefl (T := tac0Spec) zeroT))
      (weakL0_bh (.eqRefl (T := tac0Spec) zeroT)))
  · exact .impR _ _ (Derives.notL (Derives.permR (List.Perm.swap _ _ _)
      (Derives.weakR _ (.eqRefl (T := tac0Spec) zeroT))))

/-- `d`-fold `pad` of `1` by `x`: satisfies `|padRep d x| = d * |x| + 1` in `TAC⁰`. -/
@[expose] def padRep : ℕ → L_TAC0.Term ℕ → L_TAC0.Term ℕ
  | 0, _ => oneT
  | d + 1, x => padT (padRep d x) x

theorem padRep_varFinset (d : ℕ) (x : L_TAC0.Term ℕ) : (padRep d x).varFinset ⊆ x.varFinset := by
  induction d with
  | zero => simp [padRep]
  | succ d ih =>
    intro v hv
    change v ∈ (padT (padRep d x) x).varFinset at hv
    rw [varFinset_padT_bh, Finset.mem_union] at hv
    rcases hv with h | h
    · exact ih h
    · exact h

private theorem derives_padRep_ne_zero (d : ℕ) (x : L_TAC0.Term ℕ) :
    Derives tac0Spec [] [neF (padRep d x) zeroT] := by
  have h1le : Derives tac0Spec [] [leF oneT (padRep d x)] := by
    induction d with
    | zero => exact derives_leRefl oneT
    | succ d ih =>
      have hmem_p : (leF (varT 0) (varT 1) ⊓ leF (lenT (varT 2)) (lenT (varT 3))).imp
          (leF (padT (varT 0) (varT 2)) (padT (varT 1) (varT 3))) ∈ basicAxiomList false := by
        simp [basicAxiomList_eq_axioms]
      have hmem0 : leF zeroT (varT 0) ∈ basicAxiomList false := by simp [basicAxiomList_eq_axioms]
      have hmem12 : (leF (varT 0) (varT 1)).imp (leF (lenT (varT 0)) (lenT (varT 1))) ∈
          basicAxiomList false := by simp [basicAxiomList_eq_axioms]
      have hlen0 : Derives tac0Spec [] [leF (lenT zeroT) (lenT x)] :=
        Derives.mp
          (basicAx_eq_bh hmem12 (fun | 0 => zeroT | 1 => x | k => varT k)
            (by simp only [subst_imp_bh, subst_leF, subst_lenT_bh, subst_varT_bh]; rfl))
          (basicAx_eq_bh hmem0 (fun | 0 => x | k => varT k)
            (by simp only [subst_leF, subst_zeroT_bh, subst_varT_bh]))
      have hp : Derives tac0Spec [] [leF (padT oneT zeroT) (padT (padRep d x) x)] :=
        Derives.mp
          (basicAx_eq_bh hmem_p
            (fun | 0 => oneT | 1 => padRep d x | 2 => zeroT | 3 => x | k => varT k)
            (by simp only [subst_imp_bh, subst_inf_bh, subst_leF, subst_lenT_bh, subst_padT_bh,
              subst_varT_bh]; rfl))
          (Derives.andR ih hlen0)
      have hmem28 : eqF (padT (varT 0) zeroT) (varT 0) ∈ basicAxiomList false := by
        simp [basicAxiomList_eq_axioms]
      have h28 : Derives tac0Spec [] [eqF (padT oneT zeroT) oneT] :=
        basicAx_eq_bh hmem28 (fun | 0 => oneT | k => varT k)
          (by simp only [subst_eqF, subst_padT_bh, subst_zeroT_bh, subst_varT_bh]; rfl)
      let w := (padRep (d + 1) x).varFinset.sup id + 1
      have hno : w ∉ (padT (padRep d x) x).varFinset := fun h => by
        have hle : w ≤ (padRep (d + 1) x).varFinset.sup id := Finset.le_sup (f := id) h; omega
      have hsub : ∀ s : L_TAC0.Term ℕ,
          subst1 w s (leF (varT w) (padT (padRep d x) x)) = leF s (padT (padRep d x) x) :=
        fun s => by
          change (leF (varT w) _).subst _ = _
          rw [subst_leF, subst_notMem_bh hno, subst_varT_bh]; simp
      exact eqRw1_bh w _ _ (leF (varT w) (padT (padRep d x) x)) _ _ (hsub _) (hsub _) h28 hp
  refine Derives.notR ?_
  have h0lt1 : Derives tac0Spec [eqF (padRep d x) zeroT] [ltF zeroT oneT] :=
    weakL0_bh (derives_numeral_lt (by omega : 0 < 1))
  have h1le0 : Derives tac0Spec [eqF (padRep d x) zeroT] [leF oneT zeroT] := by
    let w := (padRep d x).varFinset.sup id + 1
    have hsub : ∀ s : L_TAC0.Term ℕ, subst1 w s (leF oneT (varT w)) = leF oneT s := fun s => by
      change (leF oneT (varT w)).subst _ = _
      rw [subst_leF, subst_oneT_bh, subst_varT_bh]; simp
    exact eqRw1_bh w _ _ (leF oneT (varT w)) _ _ (hsub _) (hsub _)
      (Derives.of_mem List.mem_cons_self List.mem_cons_self) (weakL0_bh h1le)
  have hmem7 : (leF (varT 0) (varT 1) ⊓ leF (varT 1) (varT 0)).imp (eqF (varT 0) (varT 1)) ∈
      basicAxiomList false := by simp [basicAxiomList_eq_axioms]
  have h01 : Derives tac0Spec [eqF (padRep d x) zeroT] [eqF zeroT oneT] :=
    Derives.mp
      (basicAx_eq_bh hmem7 (fun | 0 => zeroT | 1 => oneT | k => varT k)
        (by simp only [subst_imp_bh, subst_inf_bh, subst_leF, subst_eqF, subst_varT_bh]; rfl))
      (Derives.andR (andE1_bh h0lt1) h1le0)
  exact cut0_bh (andE2_bh h0lt1) (Derives.notL h01)

private theorem derives_len_padRep (d : ℕ) (x : L_TAC0.Term ℕ) :
    Derives tac0Spec [] [leF (natMulTerm d (lenT x)) (lenT (padRep d x))] := by
  have heq : Derives tac0Spec [] [eqF (lenT (padRep d x)) (addT (natMulTerm d (lenT x)) oneT)] := by
    induction d with
    | zero =>
      have hmem10 : eqF (lenT oneT) oneT ∈ basicAxiomList false := by
        simp [basicAxiomList_eq_axioms]
      have h10 : Derives tac0Spec [] [eqF (lenT oneT) oneT] :=
        basicAx_eq_bh hmem10 Term.var (by simp only [subst_eqF, subst_lenT_bh, subst_oneT_bh]; rfl)
      exact Derives.eqTrans _ _ _ h10 (eqSymm1_bh (derives_zero_add oneT))
    | succ d ih =>
      have hmem_lpa : (ltF (varT 0) (padT oneT (varT 1)) ⊓ neF (varT 2) zeroT).imp
          (eqF (lenT (addT (padT (varT 2) (varT 1)) (varT 0)))
            (addT (lenT (varT 2)) (lenT (varT 1)))) ∈ basicAxiomList false := by
        simp [basicAxiomList_eq_axioms]
      have h0lt : Derives tac0Spec [] [ltF zeroT (padT oneT x)] := by
        have hmem0 : leF zeroT (varT 0) ∈ basicAxiomList false := by simp [basicAxiomList_eq_axioms]
        have h0le : Derives tac0Spec [] [leF zeroT (padT oneT x)] :=
          basicAx_eq_bh hmem0 (fun | 0 => padT oneT x | k => varT k)
            (by simp only [subst_leF, subst_zeroT_bh, subst_varT_bh]; rfl)
        have hne : Derives tac0Spec [] [neF zeroT (padT oneT x)] :=
          Derives.notR (cut0_bh (weakL0_bh (derives_padRep_ne_zero 1 x))
            (Derives.notL (Derives.eqSymm (T := tac0Spec) zeroT (padT oneT x))))
        exact Derives.andR h0le hne
      have hlpa : Derives tac0Spec []
          [eqF (lenT (addT (padT (padRep d x) x) zeroT)) (addT (lenT (padRep d x)) (lenT x))] :=
        Derives.mp
          (basicAx_eq_bh hmem_lpa
            (fun | 0 => zeroT | 1 => x | 2 => padRep d x | k => varT k)
            (by simp only [subst_imp_bh, subst_inf_bh, subst_leF, subst_neF_bh, subst_eqF,
              subst_padT_bh, subst_oneT_bh, subst_zeroT_bh, subst_lenT_bh, subst_addT_bh,
              subst_varT_bh]; rfl))
          (Derives.andR h0lt (derives_padRep_ne_zero d x))
      have hstep : Derives tac0Spec []
          [eqF (lenT (padT (padRep d x) x)) (addT (lenT (padRep d x)) (lenT x))] :=
        Derives.eqTrans _ _ _
          (derives_unary_congr .len _ _ (eqSymm1_bh (derives_add_zero _))) hlpa
      have hcomb := Derives.eqTrans _ _ _ hstep
        (derives_add_congr _ _ _ _ ih (.eqRefl (T := tac0Spec) (lenT x)))
      cases d with
      | zero =>
        exact Derives.eqTrans _ _ _ hcomb
          (Derives.eqTrans _ _ _
            (derives_add_congr _ _ _ _ (derives_zero_add oneT) (.eqRefl (T := tac0Spec) (lenT x)))
            (derives_add_comm oneT (lenT x)))
      | succ d =>
        have hr1 := derives_add_assoc (natMulTerm (d + 1) (lenT x)) oneT (lenT x)
        have hr2 := derives_add_congr _ _ _ _
          (.eqRefl (T := tac0Spec) (natMulTerm (d + 1) (lenT x))) (derives_add_comm oneT (lenT x))
        have hr3 := eqSymm1_bh (derives_add_assoc (natMulTerm (d + 1) (lenT x)) (lenT x) oneT)
        exact Derives.eqTrans _ _ _ hcomb
          (Derives.eqTrans _ _ _ hr1 (Derives.eqTrans _ _ _ hr2 hr3))
  have hmem19 : leF (varT 0) (addT (varT 0) (varT 1)) ∈ basicAxiomList false := by
    simp [basicAxiomList_eq_axioms]
  have h19 : Derives tac0Spec []
      [leF (natMulTerm d (lenT x)) (addT (natMulTerm d (lenT x)) oneT)] :=
    basicAx_eq_bh hmem19 (fun | 0 => natMulTerm d (lenT x) | 1 => oneT | k => varT k)
      (by simp only [subst_leF, subst_addT_bh, subst_varT_bh]; rfl)
  let w := (padRep d x).varFinset.sup id + (natMulTerm d (lenT x)).varFinset.sup id + 1
  have hno : w ∉ (natMulTerm d (lenT x)).varFinset := fun h => by
    have hle : w ≤ (natMulTerm d (lenT x)).varFinset.sup id := Finset.le_sup (f := id) h; omega
  have hsub : ∀ s : L_TAC0.Term ℕ,
      subst1 w s (leF (natMulTerm d (lenT x)) (varT w)) = leF (natMulTerm d (lenT x)) s :=
    fun s => by
      change (leF _ (varT w)).subst _ = _
      rw [subst_leF, subst_notMem_bh hno, subst_varT_bh]; simp
  exact eqRw1_bh w _ _ (leF (natMulTerm d (lenT x)) (varT w)) _ _ (hsub _) (hsub _)
    (eqSymm1_bh heq) h19

/-- Paired history formula `BHistPaired n hn` (free vars `0 = x, 1 = z`) encoding `(y₀, y₁)` inside
a single integer `z = pad(y₁, numeral n) + y₀`. -/
@[expose] def BHistPaired (n : ℕ) (hn : 1 < n) : L_TAC0.Formula ℕ :=
  let stepRel (mT : L_TAC0.Term ℕ) (cPrev cNext : Fin n) : L_TAC0.Formula ℕ :=
    (eqF mT zeroT ⊓ eqF (numeral cNext.val) (numeral cPrev.val)) ⊔
      (eqF mT oneT ⊓ eqF (numeral cNext.val) (numeral ((cPrev.val + 1) % n)))
  finOr n fun cy =>
    slotIs n (varT 1) zeroT cy ⊓
      ((eqF (varT 0) zeroT).imp (eqF (numeral cy.val) zeroT)) ⊓
      ((neF (varT 0) zeroT).imp
        (slotIs n (varT 1) (lenT (varT 0)) ⟨0, by omega⟩ ⊓
         finOr n (fun cLast => slotIs n (varT 1) oneT cLast ⊓
           ((eqF (mod2T (varT 0)) zeroT ⊓ eqF (numeral cy.val) (numeral cLast.val)) ⊔
            (eqF (mod2T (varT 0)) oneT ⊓ eqF (numeral cy.val) (numeral ((cLast.val + 1) % n))))) ⊓
         bdAllLt 3 (lenT (varT 0))
           ((neF (varT 3) zeroT).imp
             (finOr n fun cPrev => finOr n fun cNext =>
               slotIs n (varT 1) (addT (varT 3) oneT) cPrev ⊓
                 slotIs n (varT 1) (varT 3) cNext ⊓
                 stepRel (mod2T (mspT (varT 0) (varT 3))) cPrev cNext))))

/-- `BHistPaired n hn` is `esb` in `TAC⁰`. -/
theorem BHistPaired_isEsb {n : ℕ} (hn : 1 < n) : IsEsb tac0Spec (BHistPaired n hn) :=
  IsEsb.finOr fun _ =>
    (((slotIs_isSbf _ _ _ _).isEsb.and ((IsEsb.equal _ _).imp (IsEsb.equal _ _))).and
      ((IsEsb.equal _ _).not.imp
        (((slotIs_isSbf _ _ _ _).isEsb.and
          (IsEsb.finOr fun _ => (slotIs_isSbf _ _ _ _).isEsb.and
            (((IsEsb.equal _ _).and (IsEsb.equal _ _)).or
              ((IsEsb.equal _ _).and (IsEsb.equal _ _))))).and
          (IsEsb.sbdAllLt (by simp [Term.varFinset]) ((IsEsb.equal _ _).not.imp
            (IsEsb.finOr fun _ => IsEsb.finOr fun _ =>
              (((slotIs_isSbf _ _ _ _).isEsb.and (slotIs_isSbf _ _ _ _).isEsb).and
                (((IsEsb.equal _ _).and (IsEsb.equal _ _)).or
                  ((IsEsb.equal _ _).and (IsEsb.equal _ _))))))))))

/-- Every free variable of `BHistPaired n hn` is `≤ 1`. -/
theorem BHistPaired_freeVarFinset {n : ℕ} (hn : 1 < n) {v : ℕ}
    (hv : v ∈ (BHistPaired n hn).freeVarFinset) : v ≤ 1 := by
  obtain ⟨c, hc⟩ := mem_finOr_freeVarFinset hv
  simp only [fv_inf_bh, fv_imp_bh, Finset.mem_union] at hc
  rcases hc with (hs0 | (hz1 | hz2)) | (hne | ((htop | hlast) | hall))
  · rcases slotIs_freeVarFinset_subset _ _ c hs0 with h | h
    · simp at h; omega
    · simp at h
  · have h := fv_eqF_bh _ _ hz1; simp at h; omega
  · have h := fv_eqF_bh _ _ hz2; simp [numeral_varFinset] at h
  · have h := fv_neF_bh _ _ hne; simp at h; omega
  · rcases slotIs_freeVarFinset_subset _ _ _ htop with h | h
    · simp at h; omega
    · simp at h; omega
  · obtain ⟨cL, hcL⟩ := mem_finOr_freeVarFinset hlast
    simp only [fv_inf_bh, fv_sup_bh, Finset.mem_union] at hcL
    rcases hcL with hs | ((ha | hb) | (hc' | hd))
    · rcases slotIs_freeVarFinset_subset _ _ cL hs with h | h
      · simp at h; omega
      · simp at h
    · have h := fv_eqF_bh _ _ ha; simp at h; omega
    · have h := fv_eqF_bh _ _ hb; simp [numeral_varFinset] at h
    · have h := fv_eqF_bh _ _ hc'; simp at h; omega
    · have h := fv_eqF_bh _ _ hd; simp [numeral_varFinset] at h
  · have hsub3 := Finset.mem_erase.mp (freeVarFinset_allVar_subset 3 _ hall)
    have hne3 : v ≠ 3 := hsub3.1
    have h2 := hsub3.2
    simp only [fv_imp_bh, Finset.mem_union] at h2
    rcases h2 with h1 | (h2 | (h3 | h4))
    · have h := fv_leF_bh _ _ h1; simp at h; omega
    · have h := fv_neF_bh _ _ h2; simp at h; omega
    · have h := fv_neF_bh _ _ h3; simp at h; omega
    · obtain ⟨c1, hc1⟩ := mem_finOr_freeVarFinset h4
      obtain ⟨c2, hc2⟩ := mem_finOr_freeVarFinset hc1
      simp only [fv_inf_bh, fv_sup_bh, Finset.mem_union] at hc2
      rcases hc2 with (hs1 | hs2) | ((ha | hb) | (hc' | hd))
      · rcases slotIs_freeVarFinset_subset _ _ c1 hs1 with h | h
        · simp at h; omega
        · simp at h; omega
      · rcases slotIs_freeVarFinset_subset _ _ c2 hs2 with h | h
        · simp at h; omega
        · simp at h; omega
      · have h := fv_eqF_bh _ _ ha; simp at h; omega
      · have h := fv_eqF_bh _ _ hb; simp [numeral_varFinset] at h
      · have h := fv_eqF_bh _ _ hc'; simp at h; omega
      · have h := fv_eqF_bh _ _ hd; simp [numeral_varFinset] at h

/-- In `ℕ`, if `BHistPaired n hn` holds for `(x, z)`, then `z % 2 ^ len n = cmodn n x x`. -/
theorem BHistPaired_realize_nat_slot0 {n : ℕ} (hn : 1 < n) {x z : ℕ}
    (h : let _ := tac0NatStruct
      (BHistPaired n hn).Realize (fun v => if v = 0 then x else if v = 1 then z else 0)) :
    z % 2 ^ len n = cmodn n x x := by
  let _ := tacNatStruct false 0
  change (BHistPaired n hn).Realize (fun v => if v = 0 then x else if v = 1 then z else 0) at h
  have hrel_le : ∀ a c : ℕ,
      @Structure.RelMap (tacLang false) ℕ (tacNatStruct false 0) 2 TacRel.le ![a, c] ↔ a ≤ c :=
    fun _ _ => Iff.rfl
  have hfinOr_nat : ∀ {m} (f : Fin m → L_TAC0.Formula ℕ) (τ : ℕ → ℕ),
      (finOr m f).Realize τ ↔ ∃ i : Fin m, (f i).Realize τ := by
    intro m f τ; induction m with
    | zero => simp [finOr, Formula.Realize]
    | succ k ih =>
      simp only [finOr, Formula.realize_sup, ih]
      exact ⟨fun h => h.elim (fun ⟨i, hi⟩ => ⟨i.castSucc, hi⟩) (fun h => ⟨Fin.last k, h⟩),
        fun ⟨i, hi⟩ => Fin.lastCases (fun h => Or.inr h) (fun j hj => Or.inl ⟨j, hj⟩) i hi⟩
  rw [BHistPaired, hfinOr_nat] at h
  obtain ⟨cy, hcy⟩ := h
  simp only [Formula.realize_inf] at hcy
  obtain ⟨⟨hsl0, hzero⟩, hnonzero⟩ := hcy
  rw [slotIs_realize_nat] at hsl0
  simp only [realize_zeroT_nat, Term.realize_var, zero_mul, pow_zero, Nat.div_one,
    show (1 : ℕ) ≠ 0 by omega, ↓reduceIte] at hsl0
  rw [hsl0, ← pindModFun_mod2_eq_cmodn hn x]
  by_cases hx0 : x = 0
  · simp only [eqF_eq_equal, Formula.realize_imp, Formula.realize_equal, Term.realize_var,
      realize_zeroT_nat, numeral_realize_nat] at hzero
    rw [hzero hx0, hx0, pindModFun_zero]
  · simp only [neF_eq_not, eqF_eq_equal, Formula.realize_imp, Formula.realize_not,
    Formula.realize_equal,
      Formula.realize_inf, Term.realize_var, realize_zeroT_nat] at hnonzero
    obtain ⟨⟨htop, hlast⟩, hall⟩ := hnonzero hx0
    rw [slotIs_realize_nat] at htop
    simp only [realize_lenT_nat, Term.realize_var, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte] at htop
    have h3len : 3 ∉ (lenT (varT 0 : L_TAC0.Term ℕ)).varFinset := by simp
    rw [realize_bdAllLt h3len] at hall
    simp only [realize_lenT_nat, Term.realize_var, hrel_le, ↓reduceIte] at hall
    have hLpos : 0 < len x := len_pos_of_ne_zero hx0
    have hslot : ∀ t < len x,
        (z / 2 ^ ((len x - t) * len n)) % 2 ^ len n =
          pindModFun n 0 (fun m => m % 2) (msp x (len x - t)) := by
      intro t
      induction t with
      | zero =>
        intro _
        have hmsp0 : msp x (len x) = 0 := by
          rw [msp_eq_div]; exact Nat.div_eq_of_lt (lt_two_pow_len _)
        rw [Nat.sub_zero, htop, hmsp0, pindModFun_zero]
      | succ t iht =>
        intro ht
        have hj_pos : 0 < len x - 1 - t := by omega
        have hj_lt : len x - 1 - t < len x := by omega
        have hstep := hall (len x - 1 - t) ⟨hj_lt.le, hj_lt.ne⟩
        simp only [Formula.realize_imp, Formula.realize_not, Formula.realize_equal,
          Term.realize_var, realize_zeroT_nat, Function.update_self] at hstep
        have hstep' := hstep (by omega)
        rw [hfinOr_nat] at hstep'
        obtain ⟨cPrev, hcPrev⟩ := hstep'
        rw [hfinOr_nat] at hcPrev
        obtain ⟨cNext, hcNext⟩ := hcPrev
        rw [Formula.realize_inf, Formula.realize_inf] at hcNext
        obtain ⟨⟨hsPrev, hsNext⟩, hrel⟩ := hcNext
        rw [slotIs_realize_nat] at hsPrev hsNext
        simp only [realize_addT_nat, realize_oneT_nat, Term.realize_var, Function.update_self,
          Function.update_of_ne (show (1 : ℕ) ≠ 3 by omega), show (1 : ℕ) ≠ 0 by omega,
          ↓reduceIte] at hsPrev hsNext
        have hidx1 : len x - 1 - t + 1 = len x - t := by omega
        have hidx2 : len x - 1 - t = len x - (t + 1) := by omega
        rw [hidx1] at hsPrev; rw [hidx2] at hsNext
        have hprev_eq : cPrev.val = pindModFun n 0 (fun m => m % 2) (msp x (len x - t)) := by
          rw [← hsPrev, iht (by omega)]
        simp only [Formula.realize_sup, Formula.realize_inf, Formula.realize_equal,
          ← realize_mod2T_bh, realize_mspT_nat, realize_zeroT_nat, realize_oneT_nat,
          Term.realize_var, Function.update_self,
          Function.update_of_ne (show (0 : ℕ) ≠ 3 by omega), numeral_realize_nat,
          ↓reduceIte] at hrel
        rw [hidx2] at hrel
        have hmsp_pos : 0 < msp x (len x - (t + 1)) := by
          rw [msp_eq_div]
          have hge : 2 ^ (len x - 1) ≤ x := two_pow_len_sub_one_le (Nat.pos_of_ne_zero hx0)
          have hpow : 2 ^ (len x - (t + 1)) ≤ 2 ^ (len x - 1) :=
            Nat.pow_le_pow_right (by omega) (by omega)
          exact Nat.div_pos (hpow.trans hge) (Nat.two_pow_pos _)
        have hmsp_div : msp x (len x - (t + 1)) / 2 = msp x (len x - t) := by
          rw [msp_eq_div, msp_eq_div, Nat.div_div_eq_div_mul, ← pow_succ]; congr 2; omega
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hmsp_pos.ne'
        rw [Nat.succ_eq_add_one] at hm
        rw [hsNext, hm, pindModFun_succ, ← hm, hmsp_div, stepModN_eq_mod, ← hprev_eq]
        rcases hrel with ⟨hk0, hcn⟩ | ⟨hk1, hcn⟩
        · rw [hk0, add_zero, Nat.mod_eq_of_lt cPrev.isLt, hcn]
        · rw [hk1, hcn]
    rw [hfinOr_nat] at hlast
    obtain ⟨cLast, hcLast⟩ := hlast
    rw [Formula.realize_inf] at hcLast
    obtain ⟨hsLast, hfin⟩ := hcLast
    rw [slotIs_realize_nat] at hsLast
    simp only [realize_oneT_nat, Term.realize_var, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte] at hsLast
    have hcLast_eq : cLast.val = pindModFun n 0 (fun m => m % 2) (x / 2) := by
      have h1 := hslot (len x - 1) (by omega)
      have h2 : len x - (len x - 1) = 1 := by omega
      rw [h2, msp_eq_div, pow_one] at h1
      rw [← hsLast, h1]
    simp only [Formula.realize_sup, Formula.realize_inf, Formula.realize_equal,
      ← realize_mod2T_bh, realize_zeroT_nat, realize_oneT_nat, Term.realize_var,
      numeral_realize_nat, ↓reduceIte] at hfin
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hx0
    rw [Nat.succ_eq_add_one] at hm
    rw [hm, pindModFun_succ, ← hm, stepModN_eq_mod, ← hcLast_eq]
    rcases hfin with ⟨hk0, hyc⟩ | ⟨hk1, hyc⟩
    · rw [hk0, add_zero, Nat.mod_eq_of_lt cLast.isLt, hyc]
    · rw [hk1, hyc]

private theorem bdZ_varFinset {n : ℕ} {v : ℕ}
    (hv : v ∈ (addT (padT (padT oneT (padRep (len n) (varT 0))) (numeral n))
      (numeral n)).varFinset) : v = 0 := by
  simp only [varFinset_addT_bh, varFinset_padT_bh, numeral_varFinset, Finset.union_empty,
    Finset.mem_union] at hv
  rcases hv with h1 | h2
  · simp at h1
  · have := padRep_varFinset (len n) (varT 0) h2; simpa using this

/-- In `TAC⁰`, `BHist n hn` implies `∃ z ≤ bdZ, BHistPaired n hn`. -/
private theorem derives_BHist_to_paired {n : ℕ} (hn : 1 < n) :
    Derives tac0Spec [BHist n hn]
      [bdEx 4 (addT (padT (padT oneT (padRep (len n) (varT 0))) (numeral n)) (numeral n))
        (subst1 1 (varT 4) (BHistPaired n hn))] := by
  let d := len n
  let bdZ : L_TAC0.Term ℕ := addT (padT (padT oneT (padRep d (varT 0))) (numeral n)) (numeral n)
  have hlt1 : Derives tac0Spec [BHist n hn] [ltF (varT 1) (numeral n)] :=
    Derives.andL (Derives.andL (Derives.andL
      (Derives.of_mem List.mem_cons_self List.mem_cons_self)))
  have hor_y : Derives tac0Spec [BHist n hn]
      [finOr n (fun cy : Fin n => eqF (varT 1) (numeral cy.val))] :=
    cut1_bh hlt1 (weakL1_bh (derives_lt_numeral_finOr (T := tac0Spec) n (varT 1)))
  refine cut1_bh hor_y (Derives.finOrL fun cy => ?_)
  let zTerm : L_TAC0.Term ℕ := addT (padT (varT 2) (numeral n)) (numeral cy.val)
  refine Derives.exR 4 zTerm _ ?_
  have hsub_ex : subst1 4 zTerm (leF (varT 4) bdZ ⊓ subst1 1 (varT 4) (BHistPaired n hn)) =
      leF zTerm bdZ ⊓ subst1 1 zTerm (BHistPaired n hn) := by
    change (leF (varT 4) bdZ).subst _ ⊓ (subst1 1 (varT 4) (BHistPaired n hn)).subst _ = _
    rw [subst_leF, subst_varT_bh, subst_notMem_bh (fun h => by have := bdZ_varFinset h; omega)]
    have hbp : (subst1 1 (varT 4) (BHistPaired n hn)).subst
        (fun v => if v = 4 then zTerm else varT v) = subst1 1 zTerm (BHistPaired n hn) := by
      simp only [subst1, formula_subst_subst]
      refine formula_subst_congr fun v hv => ?_
      have := BHistPaired_freeVarFinset hn hv
      by_cases hv1 : v = 1
      · subst hv1; simp [Term.subst]
      · simp [hv1, show v ≠ 4 by omega, Term.subst]
    rw [hbp]; simp
  refine cast_head_bh hsub_ex.symm ?_
  let Γ : List (L_TAC0.Formula ℕ) := [eqF (varT 1) (numeral cy.val), BHist n hn]
  have hz_le : Derives tac0Spec Γ [leF zTerm bdZ] := by
    have hlen2 : Derives tac0Spec Γ [leF (lenT (varT 2)) (natMulTerm d (lenT (varT 0)))] :=
      cut1_bh (Derives.of_mem (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self)
        (Derives.andL (Derives.andL (Derives.andL
          (Derives.of_mem (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self))))
    have hlen_pr := derives_leTrans _ _ _ hlen2 (weakL0_bh (derives_len_padRep d (varT 0)))
    have hmem_lp : (ltF (varT 0) (padT oneT (varT 1))).iff (leF (lenT (varT 0)) (lenT (varT 1))) ∈
        basicAxiomList false := by simp [basicAxiomList_eq_axioms]
    have h2lt : Derives tac0Spec Γ [ltF (varT 2) (padT oneT (padRep d (varT 0)))] :=
      iffMP2_bh
        (basicAx_eq_bh hmem_lp (fun | 0 => varT 2 | 1 => padRep d (varT 0) | k => varT k)
          (by simp only [subst_iff_bh, subst_inf_bh, subst_leF, subst_neF_bh, subst_padT_bh,
            subst_oneT_bh, subst_lenT_bh, subst_varT_bh]; rfl))
        hlen_pr
    have h2le : Derives tac0Spec Γ [leF (varT 2) (padT oneT (padRep d (varT 0)))] := andE1_bh h2lt
    have hmem_pm : (leF (varT 0) (varT 1) ⊓ leF (lenT (varT 2)) (lenT (varT 3))).imp
        (leF (padT (varT 0) (varT 2)) (padT (varT 1) (varT 3))) ∈ basicAxiomList false := by
      simp [basicAxiomList_eq_axioms]
    have hpad_le : Derives tac0Spec Γ
        [leF (padT (varT 2) (numeral n)) (padT (padT oneT (padRep d (varT 0))) (numeral n))] :=
      Derives.mp
        (basicAx_eq_bh hmem_pm
          (fun | 0 => varT 2 | 1 => padT oneT (padRep d (varT 0)) | 2 => numeral n
               | 3 => numeral n | k => varT k)
          (by simp only [subst_imp_bh, subst_inf_bh, subst_leF, subst_lenT_bh, subst_padT_bh,
            subst_varT_bh]; rfl))
        (Derives.andR h2le (weakL0_bh (derives_leRefl _)))
    have hcy_le : Derives tac0Spec Γ [leF (numeral cy.val) (numeral n)] :=
      weakL0_bh (andE1_bh (derives_numeral_lt (T := tac0Spec) cy.isLt))
    exact derives_add_le_add _ _ _ _ hpad_le hcy_le
  refine Derives.andR hz_le ?_
  have hfo : ∀ {m} (f : Fin m → L_TAC0.Formula ℕ) (σ : ℕ → L_TAC0.Term ℕ),
      (finOr m f).subst σ = finOr m (fun i => (f i).subst σ) := by
    intro m f σ; induction m with
    | zero => rfl
    | succ k ih => change (finOr k _).subst σ ⊔ _ = _; rw [ih]; rfl
  let σ : ℕ → L_TAC0.Term ℕ := fun v => if v = 1 then zTerm else varT v
  have hbp_sub : subst1 1 zTerm (BHistPaired n hn) = finOr n (fun cy =>
      slotIs n zTerm zeroT cy ⊓
        ((eqF (varT 0) zeroT).imp (eqF (numeral cy.val) zeroT)) ⊓
        ((neF (varT 0) zeroT).imp
          (slotIs n zTerm (lenT (varT 0)) ⟨0, by omega⟩ ⊓
           finOr n (fun cLast => slotIs n zTerm oneT cLast ⊓
             ((eqF (mod2T (varT 0)) zeroT ⊓ eqF (numeral cy.val) (numeral cLast.val)) ⊔
              (eqF (mod2T (varT 0)) oneT ⊓ eqF (numeral cy.val) (numeral ((cLast.val + 1) % n))))) ⊓
           bdAllLt 3 (lenT (varT 0))
             ((neF (varT 3) zeroT).imp
               (finOr n fun cPrev => finOr n fun cNext =>
                 slotIs n zTerm (addT (varT 3) oneT) cPrev ⊓
                   slotIs n zTerm (varT 3) cNext ⊓
                   ((eqF (mod2T (mspT (varT 0) (varT 3))) zeroT ⊓
                       eqF (numeral cNext.val) (numeral cPrev.val)) ⊔
                    (eqF (mod2T (mspT (varT 0) (varT 3))) oneT ⊓
                       eqF (numeral cNext.val) (numeral ((cPrev.val + 1) % n))))))))) := by
    rw [BHistPaired, subst1, hfo]; congr 1; funext c
    change ((slotIs _ _ _ _).subst σ ⊓ ((eqF _ _).subst σ).imp ((eqF _ _).subst σ)) ⊓
      ((neF _ _).subst σ).imp
        (((slotIs _ _ _ _).subst σ ⊓ (finOr n _).subst σ) ⊓ (bdAllLt 3 _ _).subst σ) = _
    rw [slotIs_subst, slotIs_subst, subst_eqF, subst_eqF, subst_neF_bh, hfo]
    have hlast_eq : (fun cLast : Fin n => (slotIs n (varT 1) oneT cLast ⊓
        ((eqF (mod2T (varT 0)) zeroT ⊓ eqF (numeral c.val) (numeral cLast.val)) ⊔
         (eqF (mod2T (varT 0)) oneT ⊓
            eqF (numeral c.val) (numeral ((cLast.val + 1) % n))))).subst σ) =
        fun cLast : Fin n => slotIs n zTerm oneT cLast ⊓
          ((eqF (mod2T (varT 0)) zeroT ⊓ eqF (numeral c.val) (numeral cLast.val)) ⊔
           (eqF (mod2T (varT 0)) oneT ⊓ eqF (numeral c.val) (numeral ((cLast.val + 1) % n)))) := by
      funext cLast
      simp only [subst_inf_bh, subst_sup_bh, slotIs_subst, subst_eqF, subst_subT_bh, subst_addT_bh,
        subst_div2T_bh, subst_zeroT_bh, subst_oneT_bh, numeral_subst, subst_varT_bh, σ,
        show (0 : ℕ) ≠ 1 by omega, ↓reduceIte]
    have hall_eq : (bdAllLt 3 (lenT (varT 0))
        ((neF (varT 3) zeroT).imp
          (finOr n fun cPrev => finOr n fun cNext =>
            slotIs n (varT 1) (addT (varT 3) oneT) cPrev ⊓
              slotIs n (varT 1) (varT 3) cNext ⊓
              ((eqF (mod2T (mspT (varT 0) (varT 3))) zeroT ⊓
                  eqF (numeral cNext.val) (numeral cPrev.val)) ⊔
               (eqF (mod2T (mspT (varT 0) (varT 3))) oneT ⊓
                  eqF (numeral cNext.val) (numeral ((cPrev.val + 1) % n))))))).subst σ =
        bdAllLt 3 (lenT (varT 0))
          ((neF (varT 3) zeroT).imp
            (finOr n fun cPrev => finOr n fun cNext =>
              slotIs n zTerm (addT (varT 3) oneT) cPrev ⊓
                slotIs n zTerm (varT 3) cNext ⊓
                ((eqF (mod2T (mspT (varT 0) (varT 3))) zeroT ⊓
                    eqF (numeral cNext.val) (numeral cPrev.val)) ⊔
                 (eqF (mod2T (mspT (varT 0) (varT 3))) oneT ⊓
                    eqF (numeral cNext.val) (numeral ((cPrev.val + 1) % n)))))) := by
      rw [bdAllLt_eq_bdAll, bdAll_eq_allVar, allVar_subst 3 3 _ σ (fun y hy => by
        rw [Finset.mem_erase] at hy
        by_cases hy1 : y = 1
        · subst hy1
          simp [σ, zTerm, numeral_varFinset]
        · simpa [σ, hy1, Term.varFinset] using hy.1.symm)]
      congr 1
      have hupd : Function.update σ 3 (varT 3) = σ := by
        funext v; by_cases hv : v = 3 <;> simp [Function.update, σ, hv]
      rw [hupd]
      simp only [subst_imp_bh, subst_leF, subst_neF_bh, subst_lenT_bh, subst_zeroT_bh,
        subst_varT_bh, hfo, σ, show (0 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 1 by omega, ↓reduceIte]
      congr 4; funext cPrev; congr 1; funext cNext
      simp only [subst_inf_bh, subst_sup_bh, slotIs_subst, subst_eqF, subst_subT_bh, subst_addT_bh,
        subst_div2T_bh, subst_mspT_bh, subst_zeroT_bh, subst_oneT_bh, numeral_subst, subst_varT_bh,
        show (0 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 1 by omega, ↓reduceIte]
    rw [hlast_eq, hall_eq]
    simp only [subst_lenT_bh, subst_zeroT_bh, numeral_subst, subst_varT_bh, σ,
      show (0 : ℕ) ≠ 1 by omega, ↓reduceIte]
  refine cast_head_bh hbp_sub.symm ?_
  refine Derives.finOrR cy ?_
  refine Derives.andR (Derives.andR (weakL0_bh (derives_slotIs_pad_add_zero (varT 2) cy)) ?_) ?_
  · refine .impR _ _ ?_
    have h1eq0 : Derives tac0Spec (eqF (varT 0) zeroT :: Γ) [eqF (varT 1) zeroT] :=
      andE1_bh (Derives.mp
        (cut1_bh (Derives.of_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          List.mem_cons_self)) List.mem_cons_self)
          (Derives.andL (Derives.andL (Derives.of_mem
            (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self))))
        (Derives.of_mem List.mem_cons_self List.mem_cons_self))
    exact Derives.eqTrans _ (varT 1) _
      (eqSymm1_bh (Derives.of_mem (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self))
      h1eq0
  · refine .impR _ _ ?_
    let Γ' : List (L_TAC0.Formula ℕ) := neF (varT 0) zeroT :: Γ
    have hnz : Derives tac0Spec Γ'
        [slotIs n (varT 2) (subT (lenT (varT 0)) oneT) ⟨0, by omega⟩ ⊓
         finOr n (fun cLast => slotIs n (varT 2) zeroT cLast ⊓
           ((eqF (mod2T (varT 0)) zeroT ⊓ eqF (varT 1) (numeral cLast.val)) ⊔
            (eqF (mod2T (varT 0)) oneT ⊓ eqF (varT 1) (numeral ((cLast.val + 1) % n))))) ⊓
         bdAllLt 3 (lenT (varT 0))
           ((neF (varT 3) zeroT).imp
             (finOr n fun cPrev => finOr n fun cNext =>
               slotIs n (varT 2) (varT 3) cPrev ⊓
                 slotIs n (varT 2) (subT (varT 3) oneT) cNext ⊓
                 ((eqF (mod2T (mspT (varT 0) (varT 3))) zeroT ⊓
                     eqF (numeral cNext.val) (numeral cPrev.val)) ⊔
                  (eqF (mod2T (mspT (varT 0) (varT 3))) oneT ⊓
                     eqF (numeral cNext.val) (numeral ((cPrev.val + 1) % n))))))] :=
      Derives.mp
        (cut1_bh (Derives.of_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          List.mem_cons_self)) List.mem_cons_self)
          (Derives.andL (Derives.of_mem
            (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self)))
        (Derives.of_mem List.mem_cons_self List.mem_cons_self)
    have hlen_sub_add : Derives tac0Spec Γ'
        [eqF (addT (subT (lenT (varT 0)) oneT) oneT) (lenT (varT 0))] := by
      have hmem26 : (neF (varT 0) zeroT).imp
          (eqF (lenT (varT 0)) (addT (lenT (div2T (varT 0))) oneT)) ∈ basicAxiomList false := by
        simp [basicAxiomList_eq_axioms]
      have h26 : Derives tac0Spec Γ'
          [eqF (lenT (varT 0)) (addT (lenT (div2T (varT 0))) oneT)] :=
        Derives.mp
          (basicAx_eq_bh hmem26 Term.var
            (by simp only [subst_imp_bh, subst_neF_bh, subst_eqF, subst_lenT_bh, subst_addT_bh,
              subst_div2T_bh, subst_zeroT_bh, subst_oneT_bh, subst_varT_bh]; rfl))
          (Derives.of_mem List.mem_cons_self List.mem_cons_self)
      have h1le : Derives tac0Spec Γ' [leF oneT (lenT (varT 0))] := by
        have hmem19 : leF (varT 0) (addT (varT 0) (varT 1)) ∈ basicAxiomList false := by
          simp [basicAxiomList_eq_axioms]
        have h19 : Derives tac0Spec Γ' [leF oneT (addT oneT (lenT (div2T (varT 0))))] :=
          basicAx_eq_bh hmem19 (fun | 0 => oneT | 1 => lenT (div2T (varT 0)) | k => varT k)
            (by simp only [subst_leF, subst_addT_bh, subst_varT_bh]; rfl)
        have hcomm : Derives tac0Spec Γ'
            [eqF (addT oneT (lenT (div2T (varT 0)))) (lenT (varT 0))] :=
          Derives.eqTrans _ _ _ (weakL0_bh (derives_add_comm oneT _)) (eqSymm1_bh h26)
        have hsub : ∀ s : L_TAC0.Term ℕ, subst1 5 s (leF oneT (varT 5)) = leF oneT s := fun s => by
          change (leF oneT (varT 5)).subst _ = _
          rw [subst_leF, subst_oneT_bh, subst_varT_bh]; simp
        exact eqRw1_bh 5 _ _ (leF oneT (varT 5)) _ _ (hsub _) (hsub _) hcomm h19
      have hmem_sa : (leF (varT 1) (varT 0)).imp
          (eqF (addT (subT (varT 0) (varT 1)) (varT 1)) (varT 0)) ∈ basicAxiomList false := by
        simp [basicAxiomList_eq_axioms]
      exact Derives.mp
        (basicAx_eq_bh hmem_sa (fun | 0 => lenT (varT 0) | 1 => oneT | k => varT k)
          (by simp only [subst_imp_bh, subst_leF, subst_eqF, subst_addT_bh, subst_subT_bh,
            subst_varT_bh]; rfl)) h1le
    have hslot_rw : ∀ {Γ₀ : List (L_TAC0.Formula ℕ)} (u j₁ j₂ : L_TAC0.Term ℕ) (c : Fin n),
        Derives tac0Spec Γ₀ [eqF j₁ j₂] → Derives tac0Spec Γ₀ [slotIs n u j₁ c] →
        Derives tac0Spec Γ₀ [slotIs n u j₂ c] := by
      intro Γ₀ u j₁ j₂ c hj hs
      refine derives_finAndR fun r => ?_
      have hr0 := cut1_bh hs (weakL1_bh (derives_finAndL_mem r))
      have hnm : Derives tac0Spec Γ₀ [eqF (natMulTerm d j₁) (natMulTerm d j₂)] := by
        clear hr0 hs; induction d with
        | zero => exact weakL0_bh (.eqRefl zeroT)
        | succ m ihm => cases m with
          | zero => exact hj
          | succ m => exact derives_add_congr _ _ _ _ ihm hj
      have hidx := derives_add_congr _ _ _ _ hnm (weakL0_bh (.eqRefl (numeral r.val)))
      have hsym := eqSymm1_bh hidx
      have hm := derives_bin_congr .msp _ _ _ _ (weakL0_bh (.eqRefl u)) hsym
      have hd := derives_unary_congr .div2 _ _ hm
      have hbit := derives_bin_congr .sub _ _ _ _ hm (derives_add_congr _ _ _ _ hd hd)
      exact Derives.eqTrans _ _ _ hbit hr0
    refine Derives.andR (Derives.andR ?_ ?_) ?_
    · have htop_orig : Derives tac0Spec Γ'
          [slotIs n (varT 2) (subT (lenT (varT 0)) oneT) ⟨0, by omega⟩] :=
        andE1_bh (andE1_bh hnz)
      have htop_sh := cut1_bh htop_orig
        (weakL1_bh (derives_slotIs_pad_add_succ (varT 2) (subT (lenT (varT 0)) oneT) cy
          ⟨0, by omega⟩))
      exact hslot_rw zTerm (addT (subT (lenT (varT 0)) oneT) oneT) (lenT (varT 0)) ⟨0, by omega⟩
        hlen_sub_add htop_sh
    · have hlast_orig : Derives tac0Spec Γ'
          [finOr n (fun cLast => slotIs n (varT 2) zeroT cLast ⊓
            ((eqF (mod2T (varT 0)) zeroT ⊓ eqF (varT 1) (numeral cLast.val)) ⊔
             (eqF (mod2T (varT 0)) oneT ⊓ eqF (varT 1) (numeral ((cLast.val + 1) % n)))))] :=
        andE2_bh (andE1_bh hnz)
      refine cut1_bh hlast_orig (Derives.finOrL fun cLast => ?_)
      refine Derives.finOrR cLast (Derives.andL ?_)
      refine Derives.andR ?_ ?_
      · exact hslot_rw zTerm (addT zeroT oneT) oneT cLast (weakL0_bh (derives_zero_add oneT))
          (cut1_bh (Derives.of_mem List.mem_cons_self List.mem_cons_self)
            (weakL1_bh (derives_slotIs_pad_add_succ (varT 2) zeroT cy cLast)))
      · refine cut1_bh (Derives.of_mem (List.mem_cons_of_mem _ List.mem_cons_self)
            List.mem_cons_self)
          (Derives.orL (Derives.andL (Derives.orR1 (Derives.andR
            (Derives.of_mem List.mem_cons_self List.mem_cons_self)
            (Derives.eqTrans _ (varT 1) _
              (eqSymm1_bh (Derives.of_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  List.mem_cons_self))))) List.mem_cons_self))
              (Derives.of_mem (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self)))))
          (Derives.andL (Derives.orR2 (Derives.andR
            (Derives.of_mem List.mem_cons_self List.mem_cons_self)
            (Derives.eqTrans _ (varT 1) _
              (eqSymm1_bh (Derives.of_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  List.mem_cons_self))))) List.mem_cons_self))
              (Derives.of_mem (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self))))))
    · have hall_orig : Derives tac0Spec Γ' [bdAllLt 3 (lenT (varT 0))
          ((neF (varT 3) zeroT).imp
            (finOr n fun cPrev => finOr n fun cNext =>
              slotIs n (varT 2) (varT 3) cPrev ⊓
                slotIs n (varT 2) (subT (varT 3) oneT) cNext ⊓
                ((eqF (mod2T (mspT (varT 0) (varT 3))) zeroT ⊓
                    eqF (numeral cNext.val) (numeral cPrev.val)) ⊔
                 (eqF (mod2T (mspT (varT 0) (varT 3))) oneT ⊓
                    eqF (numeral cNext.val) (numeral ((cPrev.val + 1) % n))))))] :=
        andE2_bh hnz
      refine .allR 3 3 _ (fun φ hφ hm => by
        rcases List.mem_cons.mp hφ with rfl | hφ
        · have h := fv_neF_bh _ _ hm; simp at h
        · rcases List.mem_cons.mp hφ with rfl | hφ
          · have h := fv_eqF_bh _ _ hm
            rw [Finset.mem_union] at h
            rcases h with h | h
            · simp at h
            · change 3 ∈ (numeral (b := false) cy.val).varFinset at h
              rw [numeral_varFinset (b := false)] at h; exact Finset.notMem_empty 3 h
          · rw [List.mem_singleton.mp hφ] at hm; have := BHist_freeVarFinset hn hm; omega)
        (fun _ h => nomatch h) (not_mem_freeVarFinset_allVar _ _) ?_
      have hself3_fn :
          (fun y => if y = 3 then (varT 3 : L_TAC0.Term ℕ) else varT y) = Term.var := by
        funext y; by_cases hy : y = 3 <;> simp [hy]
      have hself3 : ∀ φ : L_TAC0.Formula ℕ, subst1 3 (varT 3) φ = φ := fun φ => by
        change φ.subst _ = _; rw [hself3_fn, formula_subst_var]
      refine cast_head_bh (hself3 _).symm ?_
      refine .impR _ _ (.impR _ _ (.impR _ _ ?_))
      let Γ2 : List (L_TAC0.Formula ℕ) := neF (varT 3) zeroT :: neF (varT 3) (lenT (varT 0)) ::
        leF (varT 3) (lenT (varT 0)) :: Γ'
      have hinst : Derives tac0Spec Γ2 [finOr n fun cPrev => finOr n fun cNext =>
          slotIs n (varT 2) (varT 3) cPrev ⊓
            slotIs n (varT 2) (subT (varT 3) oneT) cNext ⊓
            ((eqF (mod2T (mspT (varT 0) (varT 3))) zeroT ⊓
                eqF (numeral cNext.val) (numeral cPrev.val)) ⊔
             (eqF (mod2T (mspT (varT 0) (varT 3))) oneT ⊓
                eqF (numeral cNext.val) (numeral ((cPrev.val + 1) % n))))] := by
        exact Derives.mp (Derives.mp (Derives.mp
          (cut1_bh (Derives.weakL _ (Derives.weakL _ (Derives.weakL _ hall_orig)))
            (allL_self_bh 3 _))
          (Derives.of_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
            List.mem_cons_self))
          (Derives.of_mem (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self))
          (Derives.of_mem List.mem_cons_self List.mem_cons_self)
      have h3_sub_add : Derives tac0Spec Γ2 [eqF (addT (subT (varT 3) oneT) oneT) (varT 3)] := by
        have hmem0 : leF zeroT (varT 0) ∈ basicAxiomList false := by simp [basicAxiomList_eq_axioms]
        have h0le3 : Derives tac0Spec Γ2 [leF zeroT (varT 3)] :=
          basicAx_eq_bh hmem0 (fun | 0 => varT 3 | k => varT k)
            (by simp only [subst_leF, subst_zeroT_bh, subst_varT_bh]; rfl)
        have h0ne3 : Derives tac0Spec Γ2 [neF zeroT (varT 3)] :=
          Derives.notR (cut0_bh
            (Derives.of_mem (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self)
            (Derives.notL (Derives.eqSymm (T := tac0Spec) zeroT (varT 3))))
        have hmem4 : (leF (varT 0) (varT 1) ⊓ neF (varT 0) (varT 1)).iff
            (leF (addT (varT 0) oneT) (varT 1)) ∈ basicAxiomList false := by
              simp [basicAxiomList_eq_axioms]
        have h01le3 : Derives tac0Spec Γ2 [leF (addT zeroT oneT) (varT 3)] :=
          iffMP1_bh
            (basicAx_eq_bh hmem4 (fun | 0 => zeroT | 1 => varT 3 | k => varT k)
              (by simp only [subst_iff_bh, subst_inf_bh, subst_leF, subst_neF_bh, subst_addT_bh,
                subst_oneT_bh, subst_varT_bh]; rfl))
            (Derives.andR h0le3 h0ne3)
        have h1le3 : Derives tac0Spec Γ2 [leF oneT (varT 3)] := by
          have hsub : ∀ s : L_TAC0.Term ℕ, subst1 5 s (leF (varT 5) (varT 3)) = leF s (varT 3) := by
            intro s; change (leF (varT 5) (varT 3)).subst _ = _
            rw [subst_leF, subst_varT_bh, subst_varT_bh]; simp
          exact eqRw1_bh 5 _ _ (leF (varT 5) (varT 3)) _ _ (hsub _) (hsub _)
            (weakL0_bh (derives_zero_add oneT)) h01le3
        have hmem_sa : (leF (varT 1) (varT 0)).imp
            (eqF (addT (subT (varT 0) (varT 1)) (varT 1)) (varT 0)) ∈ basicAxiomList false := by
          simp [basicAxiomList_eq_axioms]
        exact Derives.mp
          (basicAx_eq_bh hmem_sa (fun | 0 => varT 3 | 1 => oneT | k => varT k)
            (by simp only [subst_imp_bh, subst_leF, subst_eqF, subst_addT_bh, subst_subT_bh,
              subst_varT_bh]; rfl)) h1le3
      refine cut1_bh hinst (Derives.finOrL fun cPrev =>
        Derives.finOrL fun cNext => Derives.finOrR cPrev (Derives.finOrR cNext
          (Derives.andL (Derives.andL ?_))))
      refine Derives.andR (Derives.andR ?_ ?_)
        (Derives.of_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
          List.mem_cons_self)
      · exact cut1_bh (Derives.of_mem List.mem_cons_self List.mem_cons_self)
          (weakL1_bh (derives_slotIs_pad_add_succ (varT 2) (varT 3) cy cPrev))
      · exact hslot_rw zTerm (addT (subT (varT 3) oneT) oneT) (varT 3) cNext
          (Derives.weakL _ (Derives.weakL _ (Derives.weakL _ h3_sub_add)))
          (cut1_bh (Derives.of_mem (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self)
            (weakL1_bh (derives_slotIs_pad_add_succ (varT 2) (subT (varT 3) oneT) cy cNext)))

/-- The conclusion of `n-PIND*(BHist n hn)` (`ArXiv_ICALP.tex:3116`) is NOT derivable in `TAC⁰[n]`
for any `n > 1` (standard Lean axioms, via collapse to `TAC⁰`, `lemma_TACFAC_ii`, and
`cmodn_not_inFAC0`). -/
theorem BHist_no_conclusion {n : ℕ} (hn : 1 < n) :
    ¬ Derives (tac0RuleSpec n)
        [ltF (varT 1) (numeral n), subst1 0 zeroT (BHist n hn)]
        [exVar 1 (exVar 2 (BHist n hn))] := by
  intro hconc
  have h0 : Derives tac0Spec [ltF (varT 1) (numeral n), subst1 0 zeroT (BHist n hn)]
      [exVar 1 (exVar 2 (BHist n hn))] := (tac0Rule_derives_iff_tac0_derives n).mp hconc
  let σ12 : ℕ → L_TAC0.Term ℕ := fun v => if v = 1 ∨ v = 2 then zeroT else varT v
  have h1 := Derives.subst σ12 h0
  have hlt0 : (ltF (varT 1) (numeral n)).subst σ12 = ltF zeroT (numeral n) := by
    change (leF (varT 1) (numeral n)).subst σ12 ⊓ (neF (varT 1) (numeral n)).subst σ12 = _
    rw [subst_leF, subst_neF_bh, numeral_subst, subst_varT_bh]; simp [σ12]
  have hbh0 : (subst1 0 zeroT (BHist n hn)).subst σ12 =
      subst1 0 zeroT (subst1 1 zeroT (subst1 2 zeroT (BHist n hn))) := by
    simp only [subst1, formula_subst_subst]
    refine formula_subst_congr fun v _ => ?_
    by_cases hv0 : v = 0
    · subst hv0
      simp only [show (0 : ℕ) ≠ 2 by omega, show (0 : ℕ) ≠ 1 by omega, ↓reduceIte,
        subst_termVar_bh, subst_zeroT_bh, σ12]
    · by_cases hv1 : v = 1
      · subst hv1
        simp only [hv0, show (1 : ℕ) ≠ 2 by omega, ↓reduceIte, subst_termVar_bh,
          subst_zeroT_bh, σ12, true_or]
      · by_cases hv2 : v = 2
        · subst hv2; simp only [hv0, hv1, ↓reduceIte, subst_termVar_bh, subst_zeroT_bh, σ12,
            or_true]
        · simp only [hv0, hv1, hv2, ↓reduceIte, subst_termVar_bh, σ12, or_self]
  have hrhs_stay : (exVar 1 (exVar 2 (BHist n hn))).subst σ12 =
      exVar 1 (exVar 2 (BHist n hn)) := by
    rw [formula_subst_congr (σ₂ := Term.var) fun v hv => ?_, formula_subst_var]
    have hv1 : v ≠ 1 := (Finset.mem_erase.mp (freeVarFinset_exVar_subset 1 _ hv)).1
    have hv2 : v ≠ 2 := (Finset.mem_erase.mp (freeVarFinset_exVar_subset 2 _
      (Finset.mem_erase.mp (freeVarFinset_exVar_subset 1 _ hv)).2)).1
    simp [σ12, hv1, hv2]
  have h1' : Derives tac0Spec
      [ltF zeroT (numeral n), subst1 0 zeroT (subst1 1 zeroT (subst1 2 zeroT (BHist n hn)))]
      [exVar 1 (exVar 2 (BHist n hn))] := by
    have hL : List.map (fun x => BoundedFormula.subst x σ12)
        [ltF (varT 1) (numeral n), subst1 0 zeroT (BHist n hn)] =
        [ltF zeroT (numeral n), subst1 0 zeroT (subst1 1 zeroT (subst1 2 zeroT (BHist n hn)))] := by
      simp only [List.map_cons, List.map_nil, hlt0, hbh0]
    have hR : List.map (fun x => BoundedFormula.subst x σ12)
        [exVar 1 (exVar 2 (BHist n hn))] = [exVar 1 (exVar 2 (BHist n hn))] := by
      simp only [List.map_cons, List.map_nil, hrhs_stay]
    have hL' : List.map (fun x => BoundedFormula.subst x σ12)
        ([ltF (varT 1) (numeral n), subst1 0 zeroT (BHist n hn)] :
          List ((tacLang tac0Spec.hasCmod).Formula ℕ)) =
        [ltF zeroT (numeral n), subst1 0 zeroT (subst1 1 zeroT (subst1 2 zeroT (BHist n hn)))] := hL
    have hR' : List.map (fun x => BoundedFormula.subst x σ12)
        ([exVar 1 (exVar 2 (BHist n hn))] : List ((tacLang tac0Spec.hasCmod).Formula ℕ)) =
        [exVar 1 (exVar 2 (BHist n hn))] := hR
    exact hL' ▸ hR' ▸ h1
  have hEx : Derives tac0Spec [] [exVar 1 (exVar 2 (BHist n hn))] :=
    cut1_bh (derives_numeral_lt (T := tac0Spec) (by omega : 0 < n))
      (cut1_bh (weakL0_bh (BHist_base hn)) (.permL (List.Perm.swap _ _ _) h1'))
  let d := len n
  let bdZ : L_TAC0.Term ℕ := addT (padT (padT oneT (padRep d (varT 0))) (numeral n)) (numeral n)
  have hpaired_fv : ∀ v ∈ (bdEx 4 bdZ (subst1 1 (varT 4) (BHistPaired n hn))).freeVarFinset,
      v = 0 := fun v hv => by
    have hsub := Finset.mem_erase.mp (freeVarFinset_exVar_subset 4 _ hv)
    have hne4 : v ≠ 4 := hsub.1
    have h2 := hsub.2
    rw [fv_inf_bh, Finset.mem_union] at h2
    rcases h2 with hle | hbp
    · have h := fv_leF_bh _ _ hle
      rw [Finset.mem_union] at h
      rcases h with ha | hb
      · simp at ha; omega
      · exact bdZ_varFinset hb
    · obtain ⟨u, hu, hvu⟩ := Finset.mem_biUnion.mp (freeVarFinset_subst_subset _ _ hbp)
      have := BHistPaired_freeVarFinset hn hu
      by_cases hu1 : u = 1
      · subst hu1; simp at hvu; omega
      · simp [hu1] at hvu; omega
  have hpaired4 : Derives tac0Spec [] [bdEx 4 bdZ (subst1 1 (varT 4) (BHistPaired n hn))] :=
    cut1_bh hEx (exL_self_bh 1 (exVar 2 (BHist n hn)) (fun _ h => nomatch h)
      (fun φ hφ hm => by rw [List.mem_singleton.mp hφ] at hm; have := hpaired_fv 1 hm; omega)
      (exL_self_bh 2 (BHist n hn) (fun _ h => nomatch h)
        (fun φ hφ hm => by rw [List.mem_singleton.mp hφ] at hm; have := hpaired_fv 2 hm; omega)
        (derives_BHist_to_paired hn)))
  have hpaired1 : Derives tac0Spec [] [bdEx 1 bdZ (BHistPaired n hn)] := by
    have h4_not : 4 ∉ (leF (varT 1) bdZ ⊓ BHistPaired n hn).freeVarFinset.erase 1 := fun hm => by
      have hsub := Finset.mem_erase.mp hm
      have h2 := hsub.2
      rw [fv_inf_bh, Finset.mem_union] at h2
      rcases h2 with hle | hbp
      · have h := fv_leF_bh _ _ hle
        rw [Finset.mem_union] at h
        rcases h with ha | hb
        · simp at ha
        · have := bdZ_varFinset hb; omega
      · have := BHistPaired_freeVarFinset hn hbp; omega
    have h14 : subst1 1 (varT 4) (leF (varT 1) bdZ ⊓ BHistPaired n hn) =
        leF (varT 4) bdZ ⊓ subst1 1 (varT 4) (BHistPaired n hn) := by
      rw [subst1, subst_inf_bh, subst_leF, subst_varT_bh,
        subst_notMem_bh (fun h => by have := bdZ_varFinset h; omega)]
      simp only [↓reduceIte]; rfl
    have halpha : bdEx 4 bdZ (subst1 1 (varT 4) (BHistPaired n hn)) =
        bdEx 1 bdZ (BHistPaired n hn) := by
      rw [bdEx_eq_exVar, bdEx_eq_exVar, ← h14]; exact (exVar_alpha_bh 1 4 _ h4_not).symm
    exact cast_head_bh halpha hpaired4
  obtain ⟨w, hw_acdl, hw_sat⟩ := lemma_TACFAC_ii (p := 1) (r := 0) (m := 1)
    (s := Fin.elim0) (A := Fin.elim0) (t := ![bdZ]) (B := ![BHistPaired n hn])
    (fun i => Fin.elim0 i) (fun i => by fin_cases i; exact BHistPaired_isEsb hn)
    (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
    (fun i v hv => by fin_cases i; have := bdZ_varFinset hv; omega)
    (fun i v hv => by fin_cases i; exact BHistPaired_freeVarFinset hn hv)
    (by simp only [List.ofFn_succ, List.ofFn_zero, Fin.isValue, Matrix.cons_val_zero]
        exact hpaired1)
  have hw0 : InACDL (fun a : Fin 1 → ℕ => w 0 (Fin.append a Fin.elim0)) := by
    have hc := InODEAlg.comp (hw_acdl 0)
      (hs := fun i : Fin (1 + 0) => fun a : Fin 1 → ℕ => a ⟨i.val, i.isLt⟩)
      (fun i => .proj ⟨i.val, i.isLt⟩)
    convert hc using 1
    funext a; congr 1; funext i; fin_cases i; rfl
  have hmask : InACDL (fun a : Fin 1 → ℕ => w 0 (Fin.append a Fin.elim0) % 2 ^ d) := by
    let B : (Fin 1 → ℕ) → ℕ := fun _ => 2 ^ d
    have hB : InACDL B := InODEAlg.const 1 (2 ^ d)
    have hP : InACDL (fun args : Fin 2 → ℕ =>
        if (if args 0 < d then 1 else 0) ≠ 0 ∧
            bit (args 0) (w 0 (Fin.append (fun _ => args 1) Fin.elim0)) ≠ 0
        then 1 else 0) := by
      have hwLift : InACDL (fun args : Fin 2 → ℕ =>
          w 0 (Fin.append (fun _ => args 1) Fin.elim0)) := by
        have hc := InODEAlg.comp hw0 (hs := ![fun args : Fin 2 → ℕ => args 1])
          (fun i => by fin_cases i; exact .proj 1)
        convert hc using 1
        funext args; congr 1; funext i; fin_cases i; rfl
      exact (InODEAlg.ltInd (.proj 0) (InODEAlg.const 2 d)).andBool
        ((InODEAlg.proj 0 : InACDL (fun args : Fin 2 → ℕ => args 0)).bit hwLift)
    refine inODEAlg_bitBuild hB hP (fun a => ?_) (fun a r _ => ?_)
    · exact (Nat.mod_lt _ (Nat.two_pow_pos d)).trans_le
        (Nat.pow_le_pow_right (by omega) (by simp [B, len_two_pow]))
    · simp only [Nat.testBit_mod_two_pow, Fin.cons_zero, Fin.cons_one, bit]
      have harg : (fun _ : Fin 1 => a 0) = a := by funext i; fin_cases i; rfl
      rw [harg]
      by_cases hr : r < d
      · simp only [hr, decide_true, Bool.true_and, ↓reduceIte]
        cases (w 0 (Fin.append a Fin.elim0)).testBit r <;> simp
      · simp [hr]
  have hcmod_eq : (fun a : Fin 1 → ℕ => w 0 (Fin.append a Fin.elim0) % 2 ^ d) =
      fun a : Fin 1 → ℕ => cmodn n (a 0) (a 0) := by
    funext a
    obtain ⟨j, _, hBj⟩ := hw_sat a Fin.elim0 (fun i => Fin.elim0 i)
    rw [Subsingleton.elim j 0] at hBj
    simp only [Matrix.cons_val_zero] at hBj
    have hcongr : (let _ := tac0NatStruct
        (BHistPaired n hn).Realize (fun v => if v = 0 then a 0
          else if v = 1 then w 0 (Fin.append a Fin.elim0) else 0)) := by
      let _ := tac0NatStruct
      exact (formula_realize_congr (M := ℕ) fun v hv => by
        have := BHistPaired_freeVarFinset hn hv
        by_cases hv0 : v = 0
        · subst hv0; simp
        · have hv1 : v = 1 := by omega
          subst hv1; simp).mp hBj
    exact BHistPaired_realize_nat_slot0 hn hcongr
  rw [hcmod_eq] at hmask
  exact cmodn_not_inFAC0 hn (inFAC0_iff_inACDL.mpr hmask)

/-- Explicit formula characterization of `BHist n hn`. -/
theorem BHist_eq_formula (n : ℕ) (hn : 1 < n) :
    BHist n hn =
      (let d := len n
       let stepRel (mT : L_TAC0.Term ℕ) (cPrev cNext : Fin n) : L_TAC0.Formula ℕ :=
         (eqF mT zeroT ⊓ eqF (numeral cNext.val) (numeral cPrev.val)) ⊔
           (eqF mT oneT ⊓ eqF (numeral cNext.val) (numeral ((cPrev.val + 1) % n)))
       ltF (varT 1) (numeral n) ⊓
         leF (lenT (varT 2)) (natMulTerm d (lenT (varT 0))) ⊓
         ((eqF (varT 0) zeroT).imp (eqF (varT 1) zeroT ⊓ eqF (varT 2) zeroT)) ⊓
         ((neF (varT 0) zeroT).imp
           (slotIs n (varT 2) (subT (lenT (varT 0)) oneT) ⟨0, by omega⟩ ⊓
            finOr n (fun cLast => slotIs n (varT 2) zeroT cLast ⊓
              ((eqF (mod2T (varT 0)) zeroT ⊓ eqF (varT 1) (numeral cLast.val)) ⊔
               (eqF (mod2T (varT 0)) oneT ⊓ eqF (varT 1) (numeral ((cLast.val + 1) % n))))) ⊓
            bdAllLt 3 (lenT (varT 0))
              ((neF (varT 3) zeroT).imp
                (finOr n fun cPrev => finOr n fun cNext =>
                  slotIs n (varT 2) (varT 3) cPrev ⊓
                    slotIs n (varT 2) (subT (varT 3) oneT) cNext ⊓
                    stepRel (mod2T (mspT (varT 0) (varT 3))) cPrev cNext))))) := rfl

end

end Papers.arxiv_2605_23805
