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

public import Papers.arxiv_2605_23805.TACRuleHistory
import Mathlib.Tactic.FinCases

/-!
# `BASIC` Numeral Arithmetic and `slotIs` Shift Helpers in `TAC⁰` (`arXiv:2605.23805`, Sec. 4.3)

Syntactic arithmetic lemmas in `TAC⁰` (`derives_numeral_add`, `derives_div2_numeral`,
`derives_len_numeral`, `derives_msp_numeral`, `derives_sub_numeral`, `derives_bit_numeral`,
`derives_msp_succ_eq_div2`, `derives_slotIs_pad_add_zero`, `derives_slotIs_pad_add_succ`) and
free-variable bounds for `slotIs`, `finOr`, `finAnd`, used to refute Proposition `p-LIND*`.
-/

namespace Papers.arxiv_2605_23805

open FirstOrder FirstOrder.Language

private theorem subst_varT_b (x : ℕ) (σ : ℕ → L_TAC0.Term ℕ) :
    (varT x).subst σ = σ x := rfl

private theorem subst_zeroT_b (σ : ℕ → L_TAC0.Term ℕ) :
    (zeroT : L_TAC0.Term ℕ).subst σ = zeroT := by
  simp only [zeroT, Term.subst]; congr 1; funext i; exact Fin.elim0 i

private theorem subst_oneT_b (σ : ℕ → L_TAC0.Term ℕ) :
    (oneT : L_TAC0.Term ℕ).subst σ = oneT := by
  simp only [oneT, Term.subst]; congr 1; funext i; exact Fin.elim0 i

private theorem subst_unary_b (f : TacFunc false 1) (t : L_TAC0.Term ℕ) (σ : ℕ → L_TAC0.Term ℕ) :
    (Term.func f ![t]).subst σ = Term.func f ![t.subst σ] := by
  simp only [Term.subst]; congr 1; funext i; fin_cases i; rfl

private theorem subst_bin_b (f : TacFunc false 2) (t u : L_TAC0.Term ℕ) (σ : ℕ → L_TAC0.Term ℕ) :
    (Term.func f ![t, u]).subst σ = Term.func f ![t.subst σ, u.subst σ] := by
  simp only [Term.subst]; congr 1; funext i; fin_cases i <;> rfl

private theorem subst_lenT_b (t : L_TAC0.Term ℕ) (σ : ℕ → L_TAC0.Term ℕ) :
    (lenT t).subst σ = lenT (t.subst σ) := subst_unary_b .len t σ

private theorem subst_div2T_b (t : L_TAC0.Term ℕ) (σ : ℕ → L_TAC0.Term ℕ) :
    (div2T t).subst σ = div2T (t.subst σ) := subst_unary_b .div2 t σ

private theorem subst_addT_b (t u : L_TAC0.Term ℕ) (σ : ℕ → L_TAC0.Term ℕ) :
    (addT t u).subst σ = addT (t.subst σ) (u.subst σ) := subst_bin_b .add t u σ

private theorem subst_subT_b (t u : L_TAC0.Term ℕ) (σ : ℕ → L_TAC0.Term ℕ) :
    (subT t u).subst σ = subT (t.subst σ) (u.subst σ) := subst_bin_b .sub t u σ

private theorem subst_padT_b (t u : L_TAC0.Term ℕ) (σ : ℕ → L_TAC0.Term ℕ) :
    (padT t u).subst σ = padT (t.subst σ) (u.subst σ) := subst_bin_b .pad t u σ

private theorem subst_mspT_b (t u : L_TAC0.Term ℕ) (σ : ℕ → L_TAC0.Term ℕ) :
    (mspT t u).subst σ = mspT (t.subst σ) (u.subst σ) := subst_bin_b .msp t u σ

private theorem subst_twoMulT_b (t : L_TAC0.Term ℕ) (σ : ℕ → L_TAC0.Term ℕ) :
    (twoMulT t).subst σ = twoMulT (t.subst σ) := by
  change (addT t t).subst σ = _; exact subst_addT_b t t σ

private theorem subst_mod2T_b (t : L_TAC0.Term ℕ) (σ : ℕ → L_TAC0.Term ℕ) :
    (mod2T t).subst σ = mod2T (t.subst σ) := by
  change (subT t (twoMulT (div2T t))).subst σ = _
  rw [subst_subT_b, subst_twoMulT_b, subst_div2T_b]

private theorem subst_bitT_b (i a : L_TAC0.Term ℕ) (σ : ℕ → L_TAC0.Term ℕ) :
    (bitT i a).subst σ = bitT (i.subst σ) (a.subst σ) := by
  change (mod2T (mspT a i)).subst σ = _
  rw [subst_mod2T_b, subst_mspT_b]

private theorem subst_imp_b (φ ψ : L_TAC0.Formula ℕ) (σ : ℕ → L_TAC0.Term ℕ) :
    (φ.imp ψ).subst σ = (φ.subst σ).imp (ψ.subst σ) := rfl

private theorem subst_inf_b (φ ψ : L_TAC0.Formula ℕ) (σ : ℕ → L_TAC0.Term ℕ) :
    (φ ⊓ ψ).subst σ = φ.subst σ ⊓ ψ.subst σ := rfl

private theorem subst_sup_b (φ ψ : L_TAC0.Formula ℕ) (σ : ℕ → L_TAC0.Term ℕ) :
    (φ ⊔ ψ).subst σ = φ.subst σ ⊔ ψ.subst σ := rfl

private theorem subst_iff_b (φ ψ : L_TAC0.Formula ℕ) (σ : ℕ → L_TAC0.Term ℕ) :
    (φ.iff ψ).subst σ = (φ.subst σ).iff (ψ.subst σ) := rfl

private theorem subst_neF_b (t u : L_TAC0.Term ℕ) (σ : ℕ → L_TAC0.Term ℕ) :
    (neF t u).subst σ = neF (t.subst σ) (u.subst σ) := by
  change ((eqF t u).subst σ).not = _; rw [subst_eqF]

private theorem subst_ltF_b (t u : L_TAC0.Term ℕ) (σ : ℕ → L_TAC0.Term ℕ) :
    (ltF t u).subst σ = ltF (t.subst σ) (u.subst σ) := by
  change (leF t u).subst σ ⊓ (neF t u).subst σ = _
  rw [subst_leF, subst_neF_b]

private theorem subst_notMem_b {t s : L_TAC0.Term ℕ} {w : ℕ} (h : w ∉ t.varFinset) :
    t.subst (fun y => if y = w then s else Term.var y) = t :=
  substTerm1_of_notMem h

private theorem fv_not_b {L : FirstOrder.Language} (φ : L.Formula ℕ) :
    φ.not.freeVarFinset = φ.freeVarFinset := by
  change (φ.imp ⊥).freeVarFinset = _; simp [BoundedFormula.freeVarFinset]

private theorem fv_imp_b {L : FirstOrder.Language} (φ ψ : L.Formula ℕ) :
    (φ.imp ψ).freeVarFinset = φ.freeVarFinset ∪ ψ.freeVarFinset := rfl

private theorem fv_inf_b {L : FirstOrder.Language} (φ ψ : L.Formula ℕ) :
    (φ ⊓ ψ).freeVarFinset = φ.freeVarFinset ∪ ψ.freeVarFinset := by
  change ((φ.imp ψ.not).not).freeVarFinset = _
  rw [fv_not_b, fv_imp_b, fv_not_b]

private theorem fv_sup_b {L : FirstOrder.Language} (φ ψ : L.Formula ℕ) :
    (φ ⊔ ψ).freeVarFinset = φ.freeVarFinset ∪ ψ.freeVarFinset := by
  change (φ.not.imp ψ).freeVarFinset = _; rw [fv_imp_b, fv_not_b]

private theorem cast_derives_head {Γ : List (L_TAC0.Formula ℕ)} {φ ψ : L_TAC0.Formula ℕ}
    (h : φ = ψ) (hd : Derives tac0Spec Γ [φ]) : Derives tac0Spec Γ [ψ] :=
  h ▸ hd

private theorem allL_self {Γ : List (L_TAC0.Formula ℕ)} (x : ℕ) (φ : L_TAC0.Formula ℕ) :
    Derives tac0Spec (allVar x φ :: Γ) [φ] := by
  have hfn : (fun y => if y = x then (varT x : L_TAC0.Term ℕ) else varT y) = Term.var := by
    funext y; by_cases hy : y = x <;> simp [hy]
  have hself : subst1 x (varT x) φ = φ := by
    change φ.subst _ = _; rw [hfn, formula_subst_var]
  have h1 : Derives tac0Spec (subst1 x (varT x) φ :: Γ) [φ] :=
    hself.symm ▸ (Derives.of_mem List.mem_cons_self List.mem_cons_self :
      Derives tac0Spec (φ :: Γ) [φ])
  exact .allL (T := tac0Spec) x (varT x) φ h1

private theorem allL_subst {Γ : List (L_TAC0.Formula ℕ)} (x : ℕ) (t : L_TAC0.Term ℕ)
    (φ ψ : L_TAC0.Formula ℕ) (h : subst1 x t φ = ψ) :
    Derives tac0Spec (allVar x φ :: Γ) [ψ] := by
  have h1 : Derives tac0Spec (subst1 x t φ :: Γ) [ψ] :=
    h.symm ▸ (Derives.of_mem List.mem_cons_self List.mem_cons_self :
      Derives tac0Spec (ψ :: Γ) [ψ])
  exact .allL (T := tac0Spec) x t φ h1

private theorem varFinset_div2T_b (t : L_TAC0.Term ℕ) : (div2T t).varFinset = t.varFinset := by
  simp [Term.varFinset]

private theorem varFinset_bin_b (f : TacFunc false 2) (t u : L_TAC0.Term ℕ) :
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

private theorem varFinset_addT_b (t u : L_TAC0.Term ℕ) :
    (addT t u).varFinset = t.varFinset ∪ u.varFinset := varFinset_bin_b .add t u

private theorem varFinset_subT_b (t u : L_TAC0.Term ℕ) :
    (subT t u).varFinset = t.varFinset ∪ u.varFinset := varFinset_bin_b .sub t u

private theorem varFinset_mspT_b (t u : L_TAC0.Term ℕ) :
    (mspT t u).varFinset = t.varFinset ∪ u.varFinset := varFinset_bin_b .msp t u

private theorem varFinset_bitT_b (i a : L_TAC0.Term ℕ) :
    (bitT i a).varFinset = a.varFinset ∪ i.varFinset := by
  change (subT (mspT a i) (addT (div2T (mspT a i)) (div2T (mspT a i)))).varFinset = _
  rw [varFinset_subT_b, varFinset_addT_b, varFinset_div2T_b, varFinset_mspT_b]; simp

private theorem subst1_cast_tac0 {x : ℕ} {t : L_TAC0.Term ℕ} {φ ψ : L_TAC0.Formula ℕ}
    (h : subst1 x t φ = ψ) : @subst1 (tacLang tac0Spec.hasCmod) x t φ = ψ := h

private theorem cut1 {Γ : List (L_TAC0.Formula ℕ)} {φ ψ : L_TAC0.Formula ℕ}
    (h1 : Derives tac0Spec Γ [φ]) (h2 : Derives tac0Spec (φ :: Γ) [ψ]) :
    Derives tac0Spec Γ [ψ] :=
  .cut φ (Derives.permR (List.Perm.swap _ _ _) (Derives.weakR ψ h1)) h2

private theorem cut0 {Γ : List (L_TAC0.Formula ℕ)} {φ : L_TAC0.Formula ℕ}
    (h1 : Derives tac0Spec Γ [φ]) (h2 : Derives tac0Spec (φ :: Γ) []) :
    Derives tac0Spec Γ [] :=
  .cut φ h1 h2

private theorem weakL0 {Γ : List (L_TAC0.Formula ℕ)} {φ : L_TAC0.Formula ℕ}
    (h : Derives tac0Spec [] [φ]) : Derives tac0Spec Γ [φ] :=
  h.weakL_subset (fun _ hx => (List.not_mem_nil hx).elim)

private theorem eqSymm1 {Γ : List (L_TAC0.Formula ℕ)} {t₁ t₂ : L_TAC0.Term ℕ}
    (h : Derives tac0Spec Γ [eqF t₁ t₂]) : Derives tac0Spec Γ [eqF t₂ t₁] :=
  cut1 h (Derives.eqSymm (T := tac0Spec) t₁ t₂)

private theorem andE1 {Γ : List (L_TAC0.Formula ℕ)} {φ ψ : L_TAC0.Formula ℕ}
    (h : Derives tac0Spec Γ [φ ⊓ ψ]) : Derives tac0Spec Γ [φ] :=
  cut1 h (Derives.andL (Derives.of_mem List.mem_cons_self List.mem_cons_self))

private theorem andE2 {Γ : List (L_TAC0.Formula ℕ)} {φ ψ : L_TAC0.Formula ℕ}
    (h : Derives tac0Spec Γ [φ ⊓ ψ]) : Derives tac0Spec Γ [ψ] :=
  cut1 h (Derives.andL (Derives.of_mem (List.mem_cons_of_mem _ List.mem_cons_self)
    List.mem_cons_self))

private theorem iffMP1 {Γ : List (L_TAC0.Formula ℕ)} {φ ψ : L_TAC0.Formula ℕ}
    (hiff : Derives tac0Spec Γ [φ.iff ψ]) (hφ : Derives tac0Spec Γ [φ]) :
    Derives tac0Spec Γ [ψ] :=
  cut1 hiff (Derives.iffL1 (Derives.permR (List.Perm.swap _ _ _) (Derives.weakR ψ hφ))
    (Derives.of_mem List.mem_cons_self List.mem_cons_self))

private theorem iffMP2 {Γ : List (L_TAC0.Formula ℕ)} {φ ψ : L_TAC0.Formula ℕ}
    (hiff : Derives tac0Spec Γ [φ.iff ψ]) (hψ : Derives tac0Spec Γ [ψ]) :
    Derives tac0Spec Γ [φ] :=
  cut1 hiff (Derives.iffL2 (Derives.permR (List.Perm.swap _ _ _) (Derives.weakR φ hψ))
    (Derives.of_mem List.mem_cons_self List.mem_cons_self))

private theorem eqRw1 {Γ : List (L_TAC0.Formula ℕ)} (x : ℕ) (t₁ t₂ : L_TAC0.Term ℕ)
    (φ ψ₁ ψ₂ : L_TAC0.Formula ℕ)
    (h1 : subst1 x t₁ φ = ψ₁) (h2 : subst1 x t₂ φ = ψ₂)
    (heq : Derives tac0Spec Γ [eqF t₁ t₂]) (hψ₁ : Derives tac0Spec Γ [ψ₁]) :
    Derives tac0Spec Γ [ψ₂] := by
  have h1' : @subst1 (tacLang tac0Spec.hasCmod) x t₁ φ = ψ₁ := h1
  have h2' : @subst1 (tacLang tac0Spec.hasCmod) x t₂ φ = ψ₂ := h2
  have h : Derives tac0Spec Γ [@subst1 (tacLang tac0Spec.hasCmod) x t₁ φ] := h1'.symm ▸ hψ₁
  have hr := Derives.eqRewriteR (T := tac0Spec) (Γ := Γ) (Δ := []) x t₁ t₂ φ heq h
  exact h2' ▸ hr

public section

theorem basicAx_tac0 {Γ Δ : List (L_TAC0.Formula ℕ)} (φ : L_TAC0.Formula ℕ)
    (hφ : φ ∈ basicAxiomList false) (σ : ℕ → L_TAC0.Term ℕ) :
    Derives tac0Spec Γ (φ.subst σ :: Δ) := by
  have h : Derives tac0Spec [] [φ.subst σ] := Derives.basicAx (T := tac0Spec) φ hφ σ
  exact (h.weakL_subset (fun _ hx => (List.not_mem_nil hx).elim)).weakR_subset (fun x hx => by
    rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)

private theorem basicAx_eq {Γ : List (L_TAC0.Formula ℕ)} {φ ψ : L_TAC0.Formula ℕ}
    (hφ : φ ∈ basicAxiomList false) (σ : ℕ → L_TAC0.Term ℕ) (heq : φ.subst σ = ψ) :
    Derives tac0Spec Γ [ψ] := by
  rw [← heq]; exact basicAx_tac0 φ hφ σ

theorem derives_add_comm (u v : L_TAC0.Term ℕ) :
    Derives tac0Spec [] [eqF (addT u v) (addT v u)] := by
  have hmem : eqF (addT (varT 0) (varT 1)) (addT (varT 1) (varT 0)) ∈ basicAxiomList false := by
    simp [basicAxiomList_eq_axioms]
  exact basicAx_eq hmem (fun | 0 => u | 1 => v | k => varT k)
    (by simp only [subst_eqF, subst_addT_b, subst_varT_b]; rfl)

theorem derives_add_assoc (u v w : L_TAC0.Term ℕ) :
    Derives tac0Spec [] [eqF (addT (addT u v) w) (addT u (addT v w))] := by
  have hmem : eqF (addT (addT (varT 0) (varT 1)) (varT 2))
      (addT (varT 0) (addT (varT 1) (varT 2))) ∈ basicAxiomList false := by
        simp [basicAxiomList_eq_axioms]
  exact basicAx_eq hmem (fun | 0 => u | 1 => v | 2 => w | k => varT k)
    (by simp only [subst_eqF, subst_addT_b, subst_varT_b]; rfl)

theorem derives_add_zero (u : L_TAC0.Term ℕ) :
    Derives tac0Spec [] [eqF (addT u zeroT) u] := by
  have hmem : eqF (addT (varT 0) zeroT) (varT 0) ∈ basicAxiomList false := by
    simp [basicAxiomList_eq_axioms]
  exact basicAx_eq hmem (fun | 0 => u | k => varT k)
    (by simp only [subst_eqF, subst_addT_b, subst_zeroT_b, subst_varT_b]; rfl)

theorem derives_zero_add (u : L_TAC0.Term ℕ) :
    Derives tac0Spec [] [eqF (addT zeroT u) u] :=
  Derives.eqTrans _ _ _ (derives_add_comm zeroT u) (derives_add_zero u)

private theorem notMem_of_sup_lt_bh {w : ℕ} {t : L_TAC0.Term ℕ} (h : t.varFinset.sup id < w) :
    w ∉ t.varFinset := fun hm => by
  have hle : w ≤ t.varFinset.sup id := Finset.le_sup (f := id) hm; omega

theorem derives_add_congr {Γ : List (L_TAC0.Formula ℕ)}
    (u₁ u₂ v₁ v₂ : L_TAC0.Term ℕ)
    (hu : Derives tac0Spec Γ [eqF u₁ u₂]) (hv : Derives tac0Spec Γ [eqF v₁ v₂]) :
    Derives tac0Spec Γ [eqF (addT u₁ v₁) (addT u₂ v₂)] := by
  let w := max (max (u₁.varFinset.sup id) (u₂.varFinset.sup id))
    (max (v₁.varFinset.sup id) (v₂.varFinset.sup id)) + 1
  have hwu1 : w ∉ u₁.varFinset := notMem_of_sup_lt_bh (by omega)
  have hwu2 : w ∉ u₂.varFinset := notMem_of_sup_lt_bh (by omega)
  have hwv1 : w ∉ v₁.varFinset := notMem_of_sup_lt_bh (by omega)
  have hsub1 : ∀ s : L_TAC0.Term ℕ,
      subst1 w s (eqF (addT u₁ v₁) (addT (varT w) v₁)) = eqF (addT u₁ v₁) (addT s v₁) := fun s => by
    change (eqF (addT u₁ v₁) (addT (varT w) v₁)).subst _ = _
    rw [subst_eqF, subst_addT_b, subst_addT_b, subst_notMem_b hwu1, subst_notMem_b hwv1,
      subst_varT_b]; simp
  have hstep1 : Derives tac0Spec Γ [eqF (addT u₁ v₁) (addT u₂ v₁)] :=
    eqRw1 w u₁ u₂ (eqF (addT u₁ v₁) (addT (varT w) v₁)) _ _ (hsub1 u₁) (hsub1 u₂) hu
      (weakL0 (.eqRefl _))
  have hsub2 : ∀ s : L_TAC0.Term ℕ,
      subst1 w s (eqF (addT u₁ v₁) (addT u₂ (varT w))) = eqF (addT u₁ v₁) (addT u₂ s) := fun s => by
    change (eqF (addT u₁ v₁) (addT u₂ (varT w))).subst _ = _
    rw [subst_eqF, subst_addT_b, subst_addT_b, subst_notMem_b hwu1, subst_notMem_b hwu2,
      subst_notMem_b hwv1, subst_varT_b]; simp
  exact eqRw1 w v₁ v₂ (eqF (addT u₁ v₁) (addT u₂ (varT w))) _ _ (hsub2 v₁) (hsub2 v₂) hv hstep1

theorem derives_unary_congr {Γ : List (L_TAC0.Formula ℕ)}
    (f : TacFunc false 1) (u₁ u₂ : L_TAC0.Term ℕ) (hu : Derives tac0Spec Γ [eqF u₁ u₂]) :
    Derives tac0Spec Γ [eqF (Term.func f ![u₁]) (Term.func f ![u₂])] := by
  let w := max (u₁.varFinset.sup id) (u₂.varFinset.sup id) + 1
  have hwu1 : w ∉ u₁.varFinset := fun h => by
    have hle : w ≤ u₁.varFinset.sup id := Finset.le_sup (f := id) h; omega
  have hsub : ∀ s : L_TAC0.Term ℕ,
      subst1 w s (eqF (Term.func f ![u₁]) (Term.func f ![varT w])) =
        eqF (Term.func f ![u₁]) (Term.func f ![s]) := fun s => by
    change (eqF (Term.func f ![u₁]) (Term.func f ![varT w])).subst _ = _
    rw [subst_eqF, subst_unary_b, subst_unary_b, subst_notMem_b hwu1, subst_varT_b]; simp
  exact eqRw1 w u₁ u₂ (eqF (Term.func f ![u₁]) (Term.func f ![varT w])) _ _ (hsub u₁) (hsub u₂) hu
    (weakL0 (.eqRefl _))

theorem derives_bin_congr {Γ : List (L_TAC0.Formula ℕ)}
    (f : TacFunc false 2) (u₁ u₂ v₁ v₂ : L_TAC0.Term ℕ)
    (hu : Derives tac0Spec Γ [eqF u₁ u₂]) (hv : Derives tac0Spec Γ [eqF v₁ v₂]) :
    Derives tac0Spec Γ [eqF (Term.func f ![u₁, v₁]) (Term.func f ![u₂, v₂])] := by
  let w := max (max (u₁.varFinset.sup id) (u₂.varFinset.sup id))
    (max (v₁.varFinset.sup id) (v₂.varFinset.sup id)) + 1
  have hwu1 : w ∉ u₁.varFinset := notMem_of_sup_lt_bh (by omega)
  have hwu2 : w ∉ u₂.varFinset := notMem_of_sup_lt_bh (by omega)
  have hwv1 : w ∉ v₁.varFinset := notMem_of_sup_lt_bh (by omega)
  have hsub1 : ∀ s : L_TAC0.Term ℕ,
      subst1 w s (eqF (Term.func f ![u₁, v₁]) (Term.func f ![varT w, v₁])) =
        eqF (Term.func f ![u₁, v₁]) (Term.func f ![s, v₁]) := fun s => by
    change (eqF (Term.func f ![u₁, v₁]) (Term.func f ![varT w, v₁])).subst _ = _
    rw [subst_eqF, subst_bin_b, subst_bin_b, subst_notMem_b hwu1, subst_notMem_b hwv1,
      subst_varT_b]; simp
  have hstep1 : Derives tac0Spec Γ [eqF (Term.func f ![u₁, v₁]) (Term.func f ![u₂, v₁])] :=
    eqRw1 w u₁ u₂ (eqF (Term.func f ![u₁, v₁]) (Term.func f ![varT w, v₁])) _ _
      (hsub1 u₁) (hsub1 u₂) hu (weakL0 (.eqRefl _))
  have hsub2 : ∀ s : L_TAC0.Term ℕ,
      subst1 w s (eqF (Term.func f ![u₁, v₁]) (Term.func f ![u₂, varT w])) =
        eqF (Term.func f ![u₁, v₁]) (Term.func f ![u₂, s]) := fun s => by
    change (eqF (Term.func f ![u₁, v₁]) (Term.func f ![u₂, varT w])).subst _ = _
    rw [subst_eqF, subst_bin_b, subst_bin_b, subst_notMem_b hwu1, subst_notMem_b hwu2,
      subst_notMem_b hwv1, subst_varT_b]; simp
  exact eqRw1 w v₁ v₂ (eqF (Term.func f ![u₁, v₁]) (Term.func f ![u₂, varT w])) _ _
    (hsub2 v₁) (hsub2 v₂) hv hstep1

theorem derives_numeral_add_one' (k : ℕ) :
    Derives tac0Spec [] [eqF (addT (numeral k) oneT) (numeral (k + 1))] := by
  cases k with
  | zero => exact derives_zero_add oneT
  | succ k => exact .eqRefl _

theorem derives_numeral_add (a b : ℕ) :
    Derives tac0Spec [] [eqF (addT (numeral a) (numeral b)) (numeral (a + b))] := by
  induction b with
  | zero => exact derives_add_zero (numeral a)
  | succ b ih =>
    have h1 : Derives tac0Spec [] [eqF (addT (numeral a) (addT (numeral b) oneT))
        (addT (addT (numeral a) (numeral b)) oneT)] :=
      eqSymm1 (derives_add_assoc (numeral a) (numeral b) oneT)
    have h2 : Derives tac0Spec [] [eqF (addT (addT (numeral a) (numeral b)) oneT)
        (addT (numeral (a + b)) oneT)] :=
      derives_add_congr _ _ _ _ ih (.eqRefl _)
    have h3 : Derives tac0Spec [] [eqF (addT (numeral a) (numeral (b + 1)))
        (addT (numeral a) (addT (numeral b) oneT))] :=
      derives_add_congr _ _ _ _ (.eqRefl _) (eqSymm1 (derives_numeral_add_one' b))
    exact Derives.eqTrans _ _ _ h3
      (Derives.eqTrans _ _ _ h1 (Derives.eqTrans _ _ _ h2 (derives_numeral_add_one' (a + b))))

theorem derives_div2_numeral (k : ℕ) :
    Derives tac0Spec [] [eqF (div2T (numeral k)) (numeral (k / 2))] := by
  have hmem27 : (eqF (varT 0) (div2T (varT 1))).iff
      (eqF (twoMulT (varT 0)) (varT 1) ⊔ eqF (addT (twoMulT (varT 0)) oneT) (varT 1)) ∈
      basicAxiomList false := by simp [basicAxiomList_eq_axioms]
  have h27 : Derives tac0Spec [] [(eqF (numeral (k / 2)) (div2T (numeral k))).iff
      (eqF (twoMulT (numeral (k / 2))) (numeral k) ⊔
        eqF (addT (twoMulT (numeral (k / 2))) oneT) (numeral k))] :=
    basicAx_eq hmem27 (fun | 0 => numeral (k / 2) | 1 => numeral k | m => varT m)
      (by simp only [subst_iff_b, subst_sup_b, subst_eqF, subst_div2T_b,
        subst_addT_b, subst_oneT_b, subst_varT_b]; rfl)
  have hor : Derives tac0Spec [] [eqF (twoMulT (numeral (k / 2))) (numeral k) ⊔
      eqF (addT (twoMulT (numeral (k / 2))) oneT) (numeral k)] := by
    rcases Nat.mod_two_eq_zero_or_one k with hk | hk
    · refine Derives.orR1 ?_
      have heq : k / 2 + k / 2 = k := by omega
      simpa [twoMulT_eq_add, heq] using derives_numeral_add (k / 2) (k / 2)
    · refine Derives.orR2 ?_
      have heq : k / 2 + k / 2 + 1 = k := by omega
      have h1 := derives_add_congr _ _ _ _ (derives_numeral_add (k / 2) (k / 2)) (.eqRefl oneT)
      have h2 := Derives.eqTrans _ _ _ h1 (derives_numeral_add_one' (k / 2 + k / 2))
      simpa [twoMulT_eq_add, heq] using h2
  exact eqSymm1 (iffMP2 h27 hor)

theorem derives_len_numeral (k : ℕ) :
    Derives tac0Spec [] [eqF (lenT (numeral k)) (numeral (len k))] := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero =>
      have hmem : eqF (lenT zeroT) zeroT ∈ basicAxiomList false := by
        simp [basicAxiomList_eq_axioms]
      rw [len_zero]
      exact basicAx_eq hmem Term.var (by simp only [subst_eqF, subst_lenT_b, subst_zeroT_b]; rfl)
    | succ m =>
      have hne : Derives tac0Spec [] [neF (numeral (m + 1)) zeroT] :=
        Derives.notR (cut0
          (weakL0 (andE2 (derives_numeral_lt (T := tac0Spec) (Nat.zero_lt_succ m))))
          (Derives.notL (Derives.eqSymm (T := tac0Spec) (numeral (m + 1)) zeroT)))
      have hmem26 : (neF (varT 0) zeroT).imp
          (eqF (lenT (varT 0)) (addT (lenT (div2T (varT 0))) oneT)) ∈
          basicAxiomList false := by simp [basicAxiomList_eq_axioms]
      have h26 : Derives tac0Spec [] [(neF (numeral (m + 1)) zeroT).imp
          (eqF (lenT (numeral (m + 1))) (addT (lenT (div2T (numeral (m + 1)))) oneT))] :=
        basicAx_eq hmem26 (fun | 0 => numeral (m + 1) | r => varT r)
          (by simp only [subst_imp_b, subst_neF_b, subst_eqF, subst_lenT_b, subst_addT_b,
            subst_div2T_b, subst_zeroT_b, subst_oneT_b, subst_varT_b]; rfl)
      have hstep := Derives.mp h26 hne
      have hlt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (by omega) (by omega)
      have hlen_d : Derives tac0Spec [] [eqF (lenT (div2T (numeral (m + 1))))
          (numeral (len ((m + 1) / 2)))] :=
        Derives.eqTrans _ _ _ (derives_unary_congr .len _ _ (derives_div2_numeral (m + 1)))
          (ih _ hlt)
      have hsum := Derives.eqTrans _ _ _
        (derives_add_congr _ _ _ _ hlen_d (.eqRefl oneT))
        (derives_numeral_add_one' (len ((m + 1) / 2)))
      have hlen_eq : len (m + 1) = len ((m + 1) / 2) + 1 := len_eq_len_div_two_add_one (by omega)
      rw [hlen_eq]
      exact Derives.eqTrans _ _ _ hstep hsum

theorem derives_msp_numeral (c r : ℕ) :
    Derives tac0Spec [] [eqF (mspT (numeral c) (numeral r)) (numeral (msp c r))] := by
  induction r with
  | zero =>
    have hmem : eqF (mspT (varT 0) zeroT) (varT 0) ∈ basicAxiomList false := by
      simp [basicAxiomList_eq_axioms]
    simp only [msp_eq_div, pow_zero, Nat.div_one]
    exact basicAx_eq hmem (fun | 0 => numeral c | k => varT k)
      (by simp only [subst_eqF, subst_mspT_b, subst_zeroT_b, subst_varT_b]; rfl)
  | succ r ih =>
    have hmem : eqF (mspT (varT 0) (addT (varT 1) oneT)) (div2T (mspT (varT 0) (varT 1))) ∈
        basicAxiomList false := by simp [basicAxiomList_eq_axioms]
    have hax : Derives tac0Spec [] [eqF (mspT (numeral c) (addT (numeral r) oneT))
        (div2T (mspT (numeral c) (numeral r)))] :=
      basicAx_eq hmem (fun | 0 => numeral c | 1 => numeral r | k => varT k)
        (by simp only [subst_eqF, subst_mspT_b, subst_addT_b, subst_oneT_b, subst_div2T_b,
          subst_varT_b]; rfl)
    have h1 := derives_bin_congr .msp _ _ _ _ (.eqRefl (numeral c))
      (eqSymm1 (derives_numeral_add_one' r))
    have h2 := derives_unary_congr .div2 _ _ ih
    have h3 := derives_div2_numeral (msp c r)
    rw [msp_succ]
    exact Derives.eqTrans _ _ _ h1 (Derives.eqTrans _ _ _ hax (Derives.eqTrans _ _ _ h2 h3))

theorem derives_sub_numeral (a b : ℕ) :
    Derives tac0Spec [] [eqF (subT (numeral a) (numeral b)) (numeral (a - b))] := by
  by_cases hab : a ≤ b
  · have hmem : (leF (varT 0) (varT 1)).imp (eqF (subT (varT 0) (varT 1)) zeroT) ∈
        basicAxiomList false := by simp [basicAxiomList_eq_axioms]
    have hax : Derives tac0Spec [] [(leF (numeral a) (numeral b)).imp
        (eqF (subT (numeral a) (numeral b)) zeroT)] :=
      basicAx_eq hmem (fun | 0 => numeral a | 1 => numeral b | k => varT k)
        (by simp only [subst_imp_b, subst_leF, subst_eqF, subst_subT_b, subst_zeroT_b,
          subst_varT_b]; rfl)
    have hle : Derives tac0Spec [] [leF (numeral a) (numeral b)] := by
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact derives_leRefl _
      · exact andE1 (derives_numeral_lt (T := tac0Spec) hlt)
    rw [Nat.sub_eq_zero_of_le hab]
    exact Derives.mp hax hle
  · have hmem : eqF (subT (addT (varT 0) (varT 1)) (varT 1)) (varT 0) ∈
        basicAxiomList false := by simp [basicAxiomList_eq_axioms]
    have hax : Derives tac0Spec [] [eqF (subT (addT (numeral (a - b)) (numeral b)) (numeral b))
        (numeral (a - b))] :=
      basicAx_eq hmem (fun | 0 => numeral (a - b) | 1 => numeral b | k => varT k)
        (by simp only [subst_eqF, subst_subT_b, subst_addT_b, subst_varT_b]; rfl)
    have hadd : Derives tac0Spec [] [eqF (numeral a) (addT (numeral (a - b)) (numeral b))] := by
      have heq : a - b + b = a := by omega
      have hna := derives_numeral_add (a - b) b
      rw [heq] at hna
      exact eqSymm1 hna
    exact Derives.eqTrans _ _ _ (derives_bin_congr .sub _ _ _ _ hadd (.eqRefl _)) hax

theorem derives_bit_numeral (r c : ℕ) :
    Derives tac0Spec [] [eqF (bitT (numeral r) (numeral c))
      (if c.testBit r then oneT else zeroT)] := by
  have hm := derives_msp_numeral c r
  have hd := Derives.eqTrans _ _ _ (derives_unary_congr .div2 _ _ hm)
    (derives_div2_numeral (msp c r))
  have h2d := Derives.eqTrans _ _ _ (derives_add_congr _ _ _ _ hd hd)
    (derives_numeral_add (msp c r / 2) (msp c r / 2))
  have hsub := Derives.eqTrans _ _ _ (derives_bin_congr .sub _ _ _ _ hm h2d)
    (derives_sub_numeral (msp c r) (msp c r / 2 + msp c r / 2))
  have hval : msp c r - (msp c r / 2 + msp c r / 2) = bit r c := by
    rw [bit_eq_div_mod, msp_eq_div]; omega
  rw [hval, bit] at hsub
  cases htb : c.testBit r
  · simp only [htb, Bool.false_eq_true, ↓reduceIte] at hsub ⊢
    exact hsub
  · simp only [htb, ↓reduceIte] at hsub ⊢
    exact hsub

theorem derives_natMulTerm_add_one (d : ℕ) (u : L_TAC0.Term ℕ) :
    Derives tac0Spec [] [eqF (natMulTerm d (addT u oneT)) (addT (natMulTerm d u) (numeral d))] := by
  induction d with
  | zero => exact eqSymm1 (derives_add_zero zeroT)
  | succ d ih =>
    cases d with
    | zero => exact .eqRefl _
    | succ d =>
      have h1 := derives_add_congr _ _ _ _ ih (.eqRefl (addT u oneT))
      let A : L_TAC0.Term ℕ := natMulTerm (d + 1) u
      let B : L_TAC0.Term ℕ := numeral (d + 1)
      have hr1 := derives_add_assoc A B (addT u oneT)
      have hr2 := derives_add_congr _ _ _ _ (.eqRefl A)
        (Derives.eqTrans _ _ _ (eqSymm1 (derives_add_assoc B u oneT))
          (Derives.eqTrans _ _ _ (derives_add_congr _ _ _ _ (derives_add_comm B u) (.eqRefl oneT))
            (derives_add_assoc u B oneT)))
      have hr3 := eqSymm1 (derives_add_assoc A u (addT B oneT))
      exact Derives.eqTrans _ _ _ h1 (Derives.eqTrans _ _ _ hr1 (Derives.eqTrans _ _ _ hr2 hr3))

theorem derives_natMulTerm_zero (d : ℕ) :
    Derives tac0Spec [] [eqF (natMulTerm d zeroT) zeroT] := by
  induction d with
  | zero => exact .eqRefl _
  | succ d ih =>
    cases d with
    | zero => exact .eqRefl _
    | succ d =>
      exact Derives.eqTrans _ _ _ (derives_add_congr _ _ _ _ ih (.eqRefl zeroT))
        (derives_add_zero zeroT)

theorem derives_natMulTerm_one (d : ℕ) :
    Derives tac0Spec [] [eqF (natMulTerm d oneT) (numeral d)] := by
  have h1 := derives_natMulTerm_add_one d zeroT
  have h2 := Derives.eqTrans _ _ _
    (derives_add_congr _ _ _ _ (derives_natMulTerm_zero d) (.eqRefl (numeral d)))
    (derives_zero_add (numeral d))
  have h3 : Derives tac0Spec [] [eqF (natMulTerm d oneT) (natMulTerm d (addT zeroT oneT))] := by
    have hz1 : Derives tac0Spec [] [eqF oneT (addT zeroT oneT)] :=
      eqSymm1 (derives_zero_add oneT)
    clear h1 h2
    induction d with
    | zero => exact .eqRefl _
    | succ d ih =>
      cases d with
      | zero => exact hz1
      | succ d => exact derives_add_congr _ _ _ _ ih hz1
  exact Derives.eqTrans _ _ _ h3 (Derives.eqTrans _ _ _ h1 h2)

theorem derives_add_le_add {Γ : List (L_TAC0.Formula ℕ)}
    (u₁ u₂ v₁ v₂ : L_TAC0.Term ℕ)
    (hu : Derives tac0Spec Γ [leF u₁ u₂]) (hv : Derives tac0Spec Γ [leF v₁ v₂]) :
    Derives tac0Spec Γ [leF (addT u₁ v₁) (addT u₂ v₂)] := by
  have hmem25 : (leF (addT (varT 0) (varT 1)) (addT (varT 0) (varT 2))).iff
      (leF (varT 1) (varT 2)) ∈ basicAxiomList false := by simp [basicAxiomList_eq_axioms]
  have haddL : ∀ (a b c : L_TAC0.Term ℕ),
      Derives tac0Spec Γ [leF b c] → Derives tac0Spec Γ [leF (addT a b) (addT a c)] := by
    intro a b c hbc
    have h25 : Derives tac0Spec Γ [(leF (addT a b) (addT a c)).iff (leF b c)] :=
      basicAx_eq hmem25 (fun | 0 => a | 1 => b | 2 => c | k => varT k)
        (by simp only [subst_iff_b, subst_leF, subst_addT_b, subst_varT_b])
    exact iffMP2 h25 hbc
  have h1 := haddL v₁ u₁ u₂ hu
  let w := max (max (u₁.varFinset.sup id) (u₂.varFinset.sup id)) (v₁.varFinset.sup id) + 1
  have hwu1 : w ∉ u₁.varFinset := notMem_of_sup_lt_bh (by omega)
  have hwu2 : w ∉ u₂.varFinset := notMem_of_sup_lt_bh (by omega)
  have hwv1 : w ∉ v₁.varFinset := notMem_of_sup_lt_bh (by omega)
  have h1' : Derives tac0Spec Γ [leF (addT u₁ v₁) (addT v₁ u₂)] := by
    have hsub : ∀ s : L_TAC0.Term ℕ,
        subst1 w s (leF (varT w) (addT v₁ u₂)) = leF s (addT v₁ u₂) := fun s => by
      change (leF (varT w) (addT v₁ u₂)).subst _ = _
      rw [subst_leF, subst_addT_b, subst_notMem_b hwv1, subst_notMem_b hwu2, subst_varT_b]; simp
    exact eqRw1 w _ _ (leF (varT w) (addT v₁ u₂)) _ _ (hsub _) (hsub _)
      (weakL0 (derives_add_comm v₁ u₁)) h1
  have h1'' : Derives tac0Spec Γ [leF (addT u₁ v₁) (addT u₂ v₁)] := by
    have hsub : ∀ s : L_TAC0.Term ℕ,
        subst1 w s (leF (addT u₁ v₁) (varT w)) = leF (addT u₁ v₁) s := fun s => by
      change (leF (addT u₁ v₁) (varT w)).subst _ = _
      rw [subst_leF, subst_addT_b, subst_notMem_b hwu1, subst_notMem_b hwv1, subst_varT_b]; simp
    exact eqRw1 w _ _ (leF (addT u₁ v₁) (varT w)) _ _ (hsub _) (hsub _)
      (weakL0 (derives_add_comm v₁ u₂)) h1'
  exact derives_leTrans _ _ _ h1'' (haddL u₂ v₁ v₂ hv)

theorem derives_natMulTerm_mono {Γ : List (L_TAC0.Formula ℕ)} (d : ℕ)
    (u v : L_TAC0.Term ℕ) (huv : Derives tac0Spec Γ [leF u v]) :
    Derives tac0Spec Γ [leF (natMulTerm d u) (natMulTerm d v)] := by
  induction d with
  | zero => exact weakL0 (derives_leRefl zeroT)
  | succ d ih =>
    cases d with
    | zero => exact huv
    | succ d => exact derives_add_le_add _ _ _ _ ih huv

/-- In `TAC⁰`, `j < |a| ⇒ msp(a, j + 1) = msp(⌊a/2⌋, j)` via `esb-LIND` up to `|a|`. -/
theorem derives_msp_succ_eq_div2 :
    Derives tac0Spec [ltF (varT 3) (lenT (varT 0))]
      [eqF (mspT (varT 0) (addT (varT 3) oneT)) (mspT (div2T (varT 0)) (varT 3))] := by
  let A : L_TAC0.Formula ℕ :=
    bdAllLt 3 (lenT (varT 0)) ((leF (varT 3) (varT 5)).imp
      (eqF (mspT (varT 0) (addT (varT 3) oneT)) (mspT (div2T (varT 0)) (varT 3))))
  have hA_esb : IsEsb tac0Spec A :=
    IsEsb.sbdAllLt (by simp [Term.varFinset]) ((IsEsb.le _ _).imp (IsEsb.equal _ _))
  have hsubA : ∀ s : L_TAC0.Term ℕ, 3 ∉ s.varFinset →
      subst1 5 s A = bdAllLt 3 (lenT (varT 0)) ((leF (varT 3) s).imp
        (eqF (mspT (varT 0) (addT (varT 3) oneT)) (mspT (div2T (varT 0)) (varT 3)))) := by
    intro s h3s
    change (allVar 3 ((leF (varT 3) (lenT (varT 0))).imp ((neF (varT 3) (lenT (varT 0))).imp
      ((leF (varT 3) (varT 5)).imp
        (eqF (mspT (varT 0) (addT (varT 3) oneT)) (mspT (div2T (varT 0)) (varT 3))))))).subst _ = _
    rw [allVar_subst 3 3 _ _ (fun y hy => by
      rw [Finset.mem_erase] at hy
      by_cases hy5 : y = 5
      · subst hy5; simpa using h3s
      · simpa [hy5, Term.varFinset] using hy.1.symm)]
    congr 1
    simp only [subst_imp_b, subst_leF, subst_neF_b, subst_eqF, subst_lenT_b, subst_mspT_b,
      subst_div2T_b, subst_addT_b, subst_oneT_b, subst_varT_b, Function.update_self,
      Function.update_of_ne (show (0 : ℕ) ≠ 3 by omega),
      Function.update_of_ne (show (5 : ℕ) ≠ 3 by omega),
      show (0 : ℕ) ≠ 5 by omega, ↓reduceIte]
  have hself3_fn : (fun y => if y = 3 then (varT 3 : L_TAC0.Term ℕ) else varT y) = Term.var := by
    funext y; by_cases hy : y = 3 <;> simp [hy]
  have hself3_l : ∀ φ : L_TAC0.Formula ℕ, subst1 3 (varT 3) φ = φ := fun φ => by
    change φ.subst _ = _; rw [hself3_fn, formula_subst_var]
  have hbase : Derives tac0Spec [] [subst1 5 zeroT A] := by
    refine cast_derives_head (hsubA zeroT (by simp [Term.varFinset])).symm ?_
    refine .allR 3 3 _ (fun _ h => nomatch h) (fun _ h => nomatch h)
      (not_mem_freeVarFinset_allVar _ _) ?_
    refine cast_derives_head (hself3_l _).symm ?_
    refine .impR _ _ (.impR _ _ (.impR _ _ ?_))
    let Γ0 : List (L_TAC0.Formula ℕ) :=
      [leF (varT 3) zeroT, neF (varT 3) (lenT (varT 0)), leF (varT 3) (lenT (varT 0))]
    have h3eq0 : Derives tac0Spec Γ0 [eqF (varT 3) zeroT] := by
      have hmem0 : leF zeroT (varT 0) ∈ basicAxiomList false := by simp [basicAxiomList_eq_axioms]
      have hmem7 : (leF (varT 0) (varT 1) ⊓ leF (varT 1) (varT 0)).imp (eqF (varT 0) (varT 1)) ∈
          basicAxiomList false := by simp [basicAxiomList_eq_axioms]
      have h0le : Derives tac0Spec Γ0 [leF zeroT (varT 3)] :=
        basicAx_eq hmem0 (fun | 0 => varT 3 | k => varT k)
          (by simp only [subst_leF, subst_zeroT_b, subst_varT_b]; rfl)
      have h7 : Derives tac0Spec Γ0 [(leF (varT 3) zeroT ⊓ leF zeroT (varT 3)).imp
          (eqF (varT 3) zeroT)] :=
        basicAx_eq hmem7 (fun | 0 => varT 3 | 1 => zeroT | k => varT k)
          (by simp only [subst_imp_b, subst_inf_b, subst_leF, subst_eqF, subst_varT_b]; rfl)
      exact Derives.mp h7 (Derives.andR (Derives.of_mem List.mem_cons_self List.mem_cons_self) h0le)
    have hmem30 : eqF (mspT (varT 0) zeroT) (varT 0) ∈ basicAxiomList false := by
      simp [basicAxiomList_eq_axioms]
    have hmem31 : eqF (mspT (varT 0) (addT (varT 1) oneT)) (div2T (mspT (varT 0) (varT 1))) ∈
        basicAxiomList false := by simp [basicAxiomList_eq_axioms]
    have h0eq : Derives tac0Spec Γ0 [eqF (mspT (varT 0) (addT zeroT oneT))
        (mspT (div2T (varT 0)) zeroT)] := by
      have h31 : Derives tac0Spec Γ0 [eqF (mspT (varT 0) (addT zeroT oneT))
          (div2T (mspT (varT 0) zeroT))] :=
        basicAx_eq hmem31 (fun | 0 => varT 0 | 1 => zeroT | k => varT k)
          (by simp only [subst_eqF, subst_mspT_b, subst_addT_b, subst_oneT_b,
            subst_div2T_b, subst_varT_b]; rfl)
      have h30a : Derives tac0Spec Γ0 [eqF (mspT (varT 0) zeroT) (varT 0)] :=
        basicAx_eq hmem30 (fun | 0 => varT 0 | k => varT k)
          (by simp only [subst_eqF, subst_mspT_b, subst_zeroT_b, subst_varT_b]; rfl)
      have h30b : Derives tac0Spec Γ0 [eqF (mspT (div2T (varT 0)) zeroT) (div2T (varT 0))] :=
        basicAx_eq hmem30 (fun | 0 => div2T (varT 0) | k => varT k)
          (by simp only [subst_eqF, subst_mspT_b, subst_zeroT_b, subst_varT_b]; rfl)
      exact Derives.eqTrans _ _ _ h31
        (Derives.eqTrans _ _ _ (derives_unary_congr .div2 _ _ h30a) (eqSymm1 h30b))
    have hsub3 : ∀ s : L_TAC0.Term ℕ,
        subst1 3 s (eqF (mspT (varT 0) (addT (varT 3) oneT)) (mspT (div2T (varT 0)) (varT 3))) =
          eqF (mspT (varT 0) (addT s oneT)) (mspT (div2T (varT 0)) s) := fun s => by
      change (eqF (mspT (varT 0) (addT (varT 3) oneT))
        (mspT (div2T (varT 0)) (varT 3))).subst _ = _
      rw [subst_eqF, subst_mspT_b, subst_mspT_b, subst_addT_b, subst_div2T_b, subst_oneT_b,
        subst_varT_b, subst_varT_b]; simp
    exact eqRw1 3 zeroT (varT 3)
      (eqF (mspT (varT 0) (addT (varT 3) oneT)) (mspT (div2T (varT 0)) (varT 3))) _ _
      (hsub3 zeroT) (hsub3 (varT 3)) (eqSymm1 h3eq0) h0eq
  have hstep : Derives tac0Spec [A] [subst1 5 (addT (varT 5) oneT) A] := by
    refine cast_derives_head (hsubA (addT (varT 5) oneT) (by simp [oneT_eq_func,
      Term.varFinset])).symm ?_
    refine .allR 3 3 _ (fun φ hφ hm => by
      rw [List.mem_singleton.mp hφ] at hm; exact not_mem_freeVarFinset_allVar 3 _ hm)
      (fun _ h => nomatch h) (not_mem_freeVarFinset_allVar _ _) ?_
    refine cast_derives_head (hself3_l _).symm ?_
    refine .impR _ _ (.impR _ _ (.impR _ _ ?_))
    let Γ1 : List (L_TAC0.Formula ℕ) := [leF (varT 3) (addT (varT 5) oneT),
      neF (varT 3) (lenT (varT 0)), leF (varT 3) (lenT (varT 0)), A]
    refine cut1 (φ := eqF (varT 3) (addT (varT 5) oneT) ⊔ neF (varT 3) (addT (varT 5) oneT))
      (Derives.orR (Derives.permR (List.Perm.swap _ _ _)
        (Derives.notR (Derives.of_mem List.mem_cons_self List.mem_cons_self))))
      (Derives.orL ?_ ?_)
    · let Γ2 := eqF (varT 3) (addT (varT 5) oneT) :: Γ1
      have h5ltj : Derives tac0Spec Γ2 [ltF (varT 5) (varT 3)] := by
        have hmem4 : (leF (varT 0) (varT 1) ⊓ neF (varT 0) (varT 1)).iff
            (leF (addT (varT 0) oneT) (varT 1)) ∈ basicAxiomList false := by
              simp [basicAxiomList_eq_axioms]
        have h4 : Derives tac0Spec Γ2 [(ltF (varT 5) (varT 3)).iff
            (leF (addT (varT 5) oneT) (varT 3))] :=
          basicAx_eq hmem4 (fun | 0 => varT 5 | 1 => varT 3 | k => varT k)
            (by simp only [subst_iff_b, subst_inf_b, subst_leF, subst_neF_b, subst_addT_b,
              subst_oneT_b, subst_varT_b]; rfl)
        have hle51 : Derives tac0Spec Γ2 [leF (addT (varT 5) oneT) (varT 3)] := by
          have hsub : ∀ s : L_TAC0.Term ℕ,
              subst1 6 s (leF (varT 6) (varT 3)) = leF s (varT 3) := fun s => by
            change (leF (varT 6) (varT 3)).subst _ = _
            rw [subst_leF, subst_varT_b, subst_varT_b]; simp
          exact eqRw1 6 (varT 3) (addT (varT 5) oneT) (leF (varT 6) (varT 3)) _ _
            (hsub _) (hsub _) (Derives.of_mem List.mem_cons_self List.mem_cons_self)
            (weakL0 (derives_leRefl _))
        exact iffMP2 h4 hle51
      have h5le0 : Derives tac0Spec Γ2 [leF (varT 5) (lenT (varT 0))] :=
        derives_leTrans _ (varT 3) _ (andE1 h5ltj)
          (Derives.of_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ List.mem_cons_self))) List.mem_cons_self)
      have h5ne0 : Derives tac0Spec Γ2 [neF (varT 5) (lenT (varT 0))] := by
        refine Derives.notR ?_
        have hmem7 : (leF (varT 0) (varT 1) ⊓ leF (varT 1) (varT 0)).imp (eqF (varT 0) (varT 1)) ∈
            basicAxiomList false := by simp [basicAxiomList_eq_axioms]
        let Γ3 := eqF (varT 5) (lenT (varT 0)) :: Γ2
        have hj_le_5 : Derives tac0Spec Γ3 [leF (varT 3) (varT 5)] := by
          have hsub : ∀ s : L_TAC0.Term ℕ,
              subst1 6 s (leF (varT 3) (varT 6)) = leF (varT 3) s := fun s => by
            change (leF (varT 3) (varT 6)).subst _ = _
            rw [subst_leF, subst_varT_b, subst_varT_b]; simp
          have hsym := eqSymm1 (Derives.of_mem (Γ := Γ3) (Δ := [eqF (varT 5) (lenT (varT 0))])
            List.mem_cons_self List.mem_cons_self)
          exact eqRw1 6 _ _ (leF (varT 3) (varT 6)) _ _ (hsub _) (hsub _) hsym
            (Derives.of_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
              List.mem_cons_self)
        have h5eq3 : Derives tac0Spec Γ3 [eqF (varT 5) (varT 3)] :=
          Derives.mp (basicAx_eq hmem7 (fun | 0 => varT 5 | 1 => varT 3 | k => varT k)
            (by simp only [subst_imp_b, subst_inf_b, subst_leF, subst_eqF, subst_varT_b]; rfl))
            (Derives.andR (Derives.weakL _ (andE1 h5ltj)) hj_le_5)
        exact cut0 (Derives.weakL _ (andE2 h5ltj)) (Derives.notL h5eq3)
      have hsub35 : subst1 3 (varT 5 : L_TAC0.Term ℕ) ((leF (varT 3) (lenT (varT 0))).imp
          ((neF (varT 3) (lenT (varT 0))).imp ((leF (varT 3) (varT 5)).imp
            (eqF (mspT (varT 0) (addT (varT 3) oneT)) (mspT (div2T (varT 0)) (varT 3)))))) =
          (leF (varT 5) (lenT (varT 0))).imp ((neF (varT 5) (lenT (varT 0))).imp
            ((leF (varT 5) (varT 5)).imp
              (eqF (mspT (varT 0) (addT (varT 5) oneT)) (mspT (div2T (varT 0)) (varT 5))))) := by
        change BoundedFormula.subst _ _ = _
        simp only [subst_imp_b, subst_leF, subst_neF_b, subst_eqF, subst_lenT_b, subst_mspT_b,
          subst_div2T_b, subst_addT_b, subst_oneT_b, subst_varT_b,
          show (0 : ℕ) ≠ 3 by omega, show (5 : ℕ) ≠ 3 by omega, ↓reduceIte]
      have hih5 : Derives tac0Spec Γ2
          [eqF (mspT (varT 0) (addT (varT 5) oneT)) (mspT (div2T (varT 0)) (varT 5))] := by
        have hi := cut1 (Derives.of_mem (Γ := Γ2) (Δ := [A])
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
          List.mem_cons_self)
          (allL_subst 3 (varT 5) _ _ hsub35)
        exact Derives.mp (Derives.mp (Derives.mp hi h5le0) h5ne0) (weakL0 (derives_leRefl _))
      have hmem31 : eqF (mspT (varT 0) (addT (varT 1) oneT)) (div2T (mspT (varT 0) (varT 1))) ∈
          basicAxiomList false := by simp [basicAxiomList_eq_axioms]
      have ha31 : Derives tac0Spec Γ2 [eqF (mspT (varT 0) (addT (addT (varT 5) oneT) oneT))
          (div2T (mspT (varT 0) (addT (varT 5) oneT)))] :=
        basicAx_eq hmem31 (fun | 0 => varT 0 | 1 => addT (varT 5) oneT | k => varT k)
          (by simp only [subst_eqF, subst_mspT_b, subst_addT_b, subst_oneT_b, subst_div2T_b,
            subst_varT_b]; rfl)
      have hb31 : Derives tac0Spec Γ2 [eqF (mspT (div2T (varT 0)) (addT (varT 5) oneT))
          (div2T (mspT (div2T (varT 0)) (varT 5)))] :=
        basicAx_eq hmem31 (fun | 0 => div2T (varT 0) | 1 => varT 5 | k => varT k)
          (by simp only [subst_eqF, subst_mspT_b, subst_addT_b, subst_oneT_b, subst_div2T_b,
            subst_varT_b]; rfl)
      have heq51 : Derives tac0Spec Γ2
          [eqF (mspT (varT 0) (addT (addT (varT 5) oneT) oneT))
            (mspT (div2T (varT 0)) (addT (varT 5) oneT))] :=
        Derives.eqTrans _ _ _ ha31
          (Derives.eqTrans _ _ _ (derives_unary_congr .div2 _ _ hih5) (eqSymm1 hb31))
      have hsub3 : ∀ s : L_TAC0.Term ℕ,
          subst1 6 s (eqF (mspT (varT 0) (addT (varT 6) oneT)) (mspT (div2T (varT 0)) (varT 6))) =
            eqF (mspT (varT 0) (addT s oneT)) (mspT (div2T (varT 0)) s) := fun s => by
        change BoundedFormula.subst _ _ = _
        simp only [subst_eqF, subst_mspT_b, subst_addT_b, subst_div2T_b, subst_oneT_b,
          subst_varT_b, show (0 : ℕ) ≠ 6 by omega, ↓reduceIte]
      have hsym := eqSymm1 (Derives.of_mem (Γ := Γ2) (Δ := [eqF (varT 3) (addT (varT 5) oneT)])
        List.mem_cons_self List.mem_cons_self)
      exact eqRw1 6 _ _
        (eqF (mspT (varT 0) (addT (varT 6) oneT)) (mspT (div2T (varT 0)) (varT 6))) _ _
        (hsub3 _) (hsub3 _) hsym heq51
    · let Γ2 := neF (varT 3) (addT (varT 5) oneT) :: Γ1
      have hmem4 : (leF (varT 0) (varT 1) ⊓ neF (varT 0) (varT 1)).iff
          (leF (addT (varT 0) oneT) (varT 1)) ∈ basicAxiomList false := by
            simp [basicAxiomList_eq_axioms]
      have h4 : Derives tac0Spec Γ2 [(ltF (varT 3) (addT (varT 5) oneT)).iff
          (leF (addT (varT 3) oneT) (addT (varT 5) oneT))] :=
        basicAx_eq hmem4 (fun | 0 => varT 3 | 1 => addT (varT 5) oneT | k => varT k)
          (by simp only [subst_iff_b, subst_inf_b, subst_leF, subst_neF_b, subst_addT_b,
            subst_oneT_b, subst_varT_b]; rfl)
      have hj1_le_51 : Derives tac0Spec Γ2 [leF (addT (varT 3) oneT) (addT (varT 5) oneT)] :=
        iffMP1 h4 (Derives.andR
          (Derives.of_mem (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self)
          (Derives.of_mem List.mem_cons_self List.mem_cons_self))
      have h1j_le_15 : Derives tac0Spec Γ2 [leF (addT oneT (varT 3)) (addT oneT (varT 5))] := by
        have hsub1 : ∀ s : L_TAC0.Term ℕ,
            subst1 6 s (leF (varT 6) (addT (varT 5) oneT)) = leF s (addT (varT 5) oneT) :=
          fun s => by
            change BoundedFormula.subst _ _ = _
            simp only [subst_leF, subst_addT_b, subst_oneT_b, subst_varT_b,
              show (5 : ℕ) ≠ 6 by omega, ↓reduceIte]
        have ha : Derives tac0Spec Γ2 [leF (addT oneT (varT 3)) (addT (varT 5) oneT)] :=
          eqRw1 6 _ _ (leF (varT 6) (addT (varT 5) oneT)) _ _ (hsub1 _) (hsub1 _)
            (weakL0 (derives_add_comm (varT 3) oneT)) hj1_le_51
        have hsub2 : ∀ s : L_TAC0.Term ℕ,
            subst1 6 s (leF (addT oneT (varT 3)) (varT 6)) = leF (addT oneT (varT 3)) s :=
          fun s => by
            change BoundedFormula.subst _ _ = _
            simp only [subst_leF, subst_addT_b, subst_oneT_b, subst_varT_b,
              show (3 : ℕ) ≠ 6 by omega, ↓reduceIte]
        exact eqRw1 6 _ _ (leF (addT oneT (varT 3)) (varT 6)) _ _ (hsub2 _) (hsub2 _)
          (weakL0 (derives_add_comm (varT 5) oneT)) ha
      have hmem25 : (leF (addT (varT 0) (varT 1)) (addT (varT 0) (varT 2))).iff
          (leF (varT 1) (varT 2)) ∈ basicAxiomList false := by simp [basicAxiomList_eq_axioms]
      have h25 : Derives tac0Spec Γ2 [(leF (addT oneT (varT 3)) (addT oneT (varT 5))).iff
          (leF (varT 3) (varT 5))] :=
        basicAx_eq hmem25 (fun | 0 => oneT | 1 => varT 3 | 2 => varT 5 | k => varT k)
          (by simp only [subst_iff_b, subst_leF, subst_addT_b, subst_varT_b]; rfl)
      have hj_le_5 : Derives tac0Spec Γ2 [leF (varT 3) (varT 5)] := iffMP1 h25 h1j_le_15
      have hi := cut1 (Derives.of_mem (Γ := Γ2) (Δ := [A])
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
        List.mem_cons_self)
        (allL_self 3 _)
      exact Derives.mp (Derives.mp (Derives.mp hi
        (Derives.of_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self))) List.mem_cons_self))
        (Derives.of_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
          List.mem_cons_self)) hj_le_5
  have hlind_raw : Derives tac0Spec [] [subst1 5 (lenT (varT 0)) A] :=
    cut1 hbase (.esbLIND (T := tac0Spec) (Γ := []) (Δ := []) 5 (varT 0) A hA_esb
      (fun _ h => nomatch h) (fun _ h => nomatch h) hstep)
  have hlind := cast_derives_head (hsubA (lenT (varT 0)) (by simp [Term.varFinset])) hlind_raw
  have hi := cut1 (weakL0 (Γ := [ltF (varT 3) (lenT (varT 0))]) hlind) (allL_self 3 _)
  have hle : Derives tac0Spec [ltF (varT 3) (lenT (varT 0))] [leF (varT 3) (lenT (varT 0))] :=
    Derives.andL (Derives.of_mem List.mem_cons_self List.mem_cons_self)
  have hne : Derives tac0Spec [ltF (varT 3) (lenT (varT 0))] [neF (varT 3) (lenT (varT 0))] :=
    Derives.andL (Derives.of_mem (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self)
  exact Derives.mp (Derives.mp (Derives.mp hi hle) hne) hle

/-! ### `slotIs` Shift Lemmas for `pad(u, numeral n) + numeral c` in `TAC⁰` -/

theorem derives_lt_pad_one_self (n c : ℕ) (hcn : c < n) :
    Derives tac0Spec [] [ltF (numeral c) (padT oneT (numeral n))] := by
  have hmem_pad : ltF (varT 0) (padT oneT (varT 0)) ∈ basicAxiomList false := by
    simp [basicAxiomList_eq_axioms]
  have hn_lt : Derives tac0Spec [] [ltF (numeral n) (padT oneT (numeral n))] :=
    basicAx_eq hmem_pad (fun | 0 => numeral n | k => varT k)
      (by simp only [subst_ltF_b, subst_padT_b, subst_oneT_b, subst_varT_b]; rfl)
  have hc_lt_n : Derives tac0Spec [] [ltF (numeral c) (numeral n)] := derives_numeral_lt hcn
  have hle : Derives tac0Spec [] [leF (numeral c) (padT oneT (numeral n))] :=
    derives_leTrans _ (numeral n) _ (andE1 hc_lt_n) (andE1 hn_lt)
  have hne : Derives tac0Spec [] [neF (numeral c) (padT oneT (numeral n))] := by
    refine Derives.notR ?_
    have hmem7 : (leF (varT 0) (varT 1) ⊓ leF (varT 1) (varT 0)).imp (eqF (varT 0) (varT 1)) ∈
        basicAxiomList false := by simp [basicAxiomList_eq_axioms]
    have hsub : ∀ s : L_TAC0.Term ℕ,
        subst1 0 s (leF (numeral n) (varT 0)) = leF (numeral n) s := fun s => by
      change (leF (numeral n) (varT 0)).subst _ = _
      rw [subst_leF, numeral_subst, subst_varT_b]; simp
    have hsym := eqSymm1 (Derives.of_mem (Γ := [eqF (numeral c) (padT oneT (numeral n))])
      (Δ := [eqF (numeral c) (padT oneT (numeral n))]) List.mem_cons_self List.mem_cons_self)
    have hn_le_c : Derives tac0Spec [eqF (numeral c) (padT oneT (numeral n))]
        [leF (numeral n) (numeral c)] :=
      eqRw1 0 _ _ (leF (numeral n) (varT 0)) _ _ (hsub _) (hsub _) hsym (weakL0 (andE1 hn_lt))
    have heq_cn : Derives tac0Spec [eqF (numeral c) (padT oneT (numeral n))]
        [eqF (numeral c) (numeral n)] :=
      Derives.mp (basicAx_eq hmem7 (fun | 0 => numeral c | 1 => numeral n | k => varT k)
        (by simp only [subst_imp_b, subst_inf_b, subst_leF, subst_eqF, subst_varT_b]; rfl))
        (Derives.andR (weakL0 (andE1 hc_lt_n)) hn_le_c)
    exact cut0 (weakL0 (andE2 hc_lt_n)) (Derives.notL heq_cn)
  exact Derives.andR hle hne

theorem derives_finAndR {Γ : List (L_TAC0.Formula ℕ)} {m : ℕ}
    {f : Fin m → L_TAC0.Formula ℕ} (h : ∀ r : Fin m, Derives tac0Spec Γ [f r]) :
    Derives tac0Spec Γ [finAnd m f] := by
  induction m with
  | zero => exact Derives.topR
  | succ k ih => exact Derives.andR (ih fun r => h r.castSucc) (h (Fin.last k))

theorem derives_finAndL_mem {m : ℕ} {f : Fin m → L_TAC0.Formula ℕ} (r : Fin m) :
    Derives tac0Spec [finAnd m f] [f r] := by
  induction m with
  | zero => exact Fin.elim0 r
  | succ k ih =>
    refine Fin.lastCases ?_ (fun j => ?_) r
    · exact Derives.andL (Derives.of_mem (List.mem_cons_of_mem _ List.mem_cons_self)
        List.mem_cons_self)
    · exact Derives.andL (Derives.permL (List.Perm.swap _ _ _) (Derives.weakL _ (ih j)))

/-- In `TAC⁰`, slot `0` of `pad(u, numeral n) + numeral c` equals `c` (for `c < n`). -/
theorem derives_slotIs_pad_add_zero {n : ℕ} (u : L_TAC0.Term ℕ) (c : Fin n) :
    Derives tac0Spec [] [slotIs n (addT (padT u (numeral n)) (numeral c.val)) zeroT c] := by
  let d := len n
  refine derives_finAndR fun r => ?_
  have hmem_bpa : (ltF (varT 0) (padT oneT (varT 1))).imp
      (((ltF (varT 2) (lenT (varT 1))).imp
          (eqF (bitT (varT 2) (addT (padT (varT 3) (varT 1)) (varT 0)))
            (bitT (varT 2) (varT 0)))) ⊓
        ((leF (lenT (varT 1)) (varT 2)).imp
          (eqF (bitT (varT 2) (addT (padT (varT 3) (varT 1)) (varT 0)))
            (bitT (subT (varT 2) (lenT (varT 1))) (varT 3))))) ∈ basicAxiomList false := by
    simp [basicAxiomList_eq_axioms]
  let idx := addT (natMulTerm d zeroT) (numeral r.val)
  have hidx_eq : Derives tac0Spec [] [eqF idx (numeral r.val)] :=
    Derives.eqTrans _ _ _
      (derives_add_congr _ _ _ _ (derives_natMulTerm_zero d) (.eqRefl _))
      (derives_zero_add (numeral r.val))
  have hr_lt_len : Derives tac0Spec [] [ltF (numeral r.val) (lenT (numeral n))] := by
    have hlt := derives_numeral_lt (T := tac0Spec) r.isLt
    have hsym := eqSymm1 (derives_len_numeral n)
    have hsub : ∀ s : L_TAC0.Term ℕ,
        subst1 0 s (ltF (numeral r.val) (varT 0)) = ltF (numeral r.val) s := fun s => by
      change (ltF (numeral r.val) (varT 0)).subst _ = _
      rw [subst_ltF_b, numeral_subst, subst_varT_b]; simp
    exact eqRw1 0 (numeral d) (lenT (numeral n))
      (ltF (numeral r.val) (varT 0)) _ _ (hsub _) (hsub _) hsym hlt
  have hax : Derives tac0Spec [] [(ltF (numeral c.val) (padT oneT (numeral n))).imp
      (((ltF (numeral r.val) (lenT (numeral n))).imp
          (eqF (bitT (numeral r.val) (addT (padT u (numeral n)) (numeral c.val)))
            (bitT (numeral r.val) (numeral c.val)))) ⊓
        ((leF (lenT (numeral n)) (numeral r.val)).imp
          (eqF (bitT (numeral r.val) (addT (padT u (numeral n)) (numeral c.val)))
            (bitT (subT (numeral r.val) (lenT (numeral n))) u))))] :=
    basicAx_eq hmem_bpa
      (fun | 0 => numeral c.val | 1 => numeral n | 2 => numeral r.val | 3 => u | k => varT k)
      (by simp only [subst_imp_b, subst_inf_b, subst_leF, subst_neF_b, subst_eqF, subst_padT_b,
        subst_oneT_b, subst_lenT_b, subst_subT_b, subst_addT_b, subst_div2T_b, subst_mspT_b,
        subst_varT_b]; rfl)
  have hpart := Derives.mp hax (derives_lt_pad_one_self n c.val c.isLt)
  have hbit_eq : Derives tac0Spec []
      [eqF (bitT (numeral r.val) (addT (padT u (numeral n)) (numeral c.val)))
        (bitT (numeral r.val) (numeral c.val))] :=
    Derives.mp (andE1 hpart) hr_lt_len
  have hbit_idx : Derives tac0Spec []
      [eqF (bitT idx (addT (padT u (numeral n)) (numeral c.val)))
        (bitT (numeral r.val) (addT (padT u (numeral n)) (numeral c.val)))] := by
    let v := addT (padT u (numeral n)) (numeral c.val)
    have hm := derives_bin_congr .msp _ _ _ _ (.eqRefl v) hidx_eq
    have hd := derives_unary_congr .div2 _ _ hm
    exact derives_bin_congr .sub _ _ _ _ hm (derives_add_congr _ _ _ _ hd hd)
  exact Derives.eqTrans _ _ _ hbit_idx
    (Derives.eqTrans _ _ _ hbit_eq (derives_bit_numeral r.val c.val))

/-- In `TAC⁰`, slot `j + 1` of `pad(u, numeral n) + numeral c` agrees with slot `j` of `u`. -/
theorem derives_slotIs_pad_add_succ {n : ℕ} (u j : L_TAC0.Term ℕ) (c c' : Fin n) :
    Derives tac0Spec [slotIs n u j c']
      [slotIs n (addT (padT u (numeral n)) (numeral c.val)) (addT j oneT) c'] := by
  let d := len n
  refine derives_finAndR fun r => ?_
  have horig : Derives tac0Spec [slotIs n u j c']
      [eqF (bitT (addT (natMulTerm d j) (numeral r.val)) u)
        (if c'.val.testBit r.val then oneT else zeroT)] :=
    derives_finAndL_mem r
  let idx1 := addT (natMulTerm d (addT j oneT)) (numeral r.val)
  let idx0 := addT (natMulTerm d j) (numeral r.val)
  have hidx_eq : Derives tac0Spec [] [eqF idx1 (addT idx0 (numeral d))] := by
    have h1 := derives_add_congr _ _ _ _ (derives_natMulTerm_add_one d j) (.eqRefl (numeral r.val))
    have h2 := derives_add_assoc (natMulTerm d j) (numeral d) (numeral r.val)
    have h3 := derives_add_congr _ _ _ _ (.eqRefl (natMulTerm d j))
      (derives_add_comm (numeral d) (numeral r.val))
    have h4 := eqSymm1 (derives_add_assoc (natMulTerm d j) (numeral r.val) (numeral d))
    exact Derives.eqTrans _ _ _ h1 (Derives.eqTrans _ _ _ h2 (Derives.eqTrans _ _ _ h3 h4))
  have hle_d : Derives tac0Spec [] [leF (lenT (numeral n)) idx1] := by
    have hmem19 : leF (varT 0) (addT (varT 0) (varT 1)) ∈ basicAxiomList false := by
      simp [basicAxiomList_eq_axioms]
    have h19 : Derives tac0Spec [] [leF (numeral d) (addT (numeral d) idx0)] :=
      basicAx_eq hmem19 (fun | 0 => numeral d | 1 => idx0 | k => varT k)
        (by simp only [subst_leF, subst_addT_b, subst_varT_b]; rfl)
    let w := max (j.varFinset.sup id) 1 + 1
    have hw_idx1 : w ∉ idx1.varFinset := fun h => by
      simp only [idx1, Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and] at h
      obtain ⟨k, hk⟩ := h; fin_cases k
      · have hmul := natMulTerm_varFinset d (addT j oneT) hk
        simp only [oneT_eq_func, Term.varFinset, Finset.mem_biUnion, Finset.mem_univ,
          true_and] at hmul
        obtain ⟨l, hl⟩ := hmul; fin_cases l
        · have hle : w ≤ j.varFinset.sup id := Finset.le_sup (f := id) hl; omega
        · simp [Term.varFinset] at hl
      · simp [numeral_varFinset] at hk
    have h1 : Derives tac0Spec [] [leF (numeral d) (addT idx0 (numeral d))] := by
      have hsub : ∀ s : L_TAC0.Term ℕ,
          subst1 w s (leF (numeral d) (varT w)) = leF (numeral d) s := fun s => by
        change (leF (numeral d) (varT w)).subst _ = _
        rw [subst_leF, numeral_subst, subst_varT_b]; simp
      exact eqRw1 w _ _ (leF (numeral d) (varT w)) _ _ (hsub _) (hsub _)
        (derives_add_comm (numeral d) idx0) h19
    have h2 : Derives tac0Spec [] [leF (numeral d) idx1] := by
      have hsub : ∀ s : L_TAC0.Term ℕ,
          subst1 w s (leF (numeral d) (varT w)) = leF (numeral d) s := fun s => by
        change (leF (numeral d) (varT w)).subst _ = _
        rw [subst_leF, numeral_subst, subst_varT_b]; simp
      exact eqRw1 w _ _ (leF (numeral d) (varT w)) _ _ (hsub _) (hsub _) (eqSymm1 hidx_eq) h1
    have hsub2 : ∀ s : L_TAC0.Term ℕ, subst1 w s (leF (varT w) idx1) = leF s idx1 := fun s => by
      change (leF (varT w) idx1).subst _ = _
      rw [subst_leF, subst_notMem_b hw_idx1, subst_varT_b]; simp
    exact eqRw1 w (numeral d) (lenT (numeral n)) (leF (varT w) idx1) _ _ (hsub2 _) (hsub2 _)
      (eqSymm1 (derives_len_numeral n)) h2
  have hsub_eq : Derives tac0Spec [] [eqF (subT idx1 (lenT (numeral n))) idx0] := by
    have hmem_as : eqF (subT (addT (varT 0) (varT 1)) (varT 1)) (varT 0) ∈
        basicAxiomList false := by simp [basicAxiomList_eq_axioms]
    have has : Derives tac0Spec [] [eqF (subT (addT idx0 (numeral d)) (numeral d)) idx0] :=
      basicAx_eq hmem_as (fun | 0 => idx0 | 1 => numeral d | k => varT k)
        (by simp only [subst_eqF, subst_subT_b, subst_addT_b, subst_varT_b]; rfl)
    exact Derives.eqTrans _ _ _
      (derives_bin_congr .sub _ _ _ _ hidx_eq (derives_len_numeral n)) has
  have hmem_bpa : (ltF (varT 0) (padT oneT (varT 1))).imp
      (((ltF (varT 2) (lenT (varT 1))).imp
          (eqF (bitT (varT 2) (addT (padT (varT 3) (varT 1)) (varT 0)))
            (bitT (varT 2) (varT 0)))) ⊓
        ((leF (lenT (varT 1)) (varT 2)).imp
          (eqF (bitT (varT 2) (addT (padT (varT 3) (varT 1)) (varT 0)))
            (bitT (subT (varT 2) (lenT (varT 1))) (varT 3))))) ∈ basicAxiomList false := by
    simp [basicAxiomList_eq_axioms]
  have hax : Derives tac0Spec [] [(ltF (numeral c.val) (padT oneT (numeral n))).imp
      (((ltF idx1 (lenT (numeral n))).imp
          (eqF (bitT idx1 (addT (padT u (numeral n)) (numeral c.val)))
            (bitT idx1 (numeral c.val)))) ⊓
        ((leF (lenT (numeral n)) idx1).imp
          (eqF (bitT idx1 (addT (padT u (numeral n)) (numeral c.val)))
            (bitT (subT idx1 (lenT (numeral n))) u))))] :=
    basicAx_eq hmem_bpa
      (fun | 0 => numeral c.val | 1 => numeral n | 2 => idx1 | 3 => u | k => varT k)
      (by simp only [subst_imp_b, subst_inf_b, subst_leF, subst_neF_b, subst_eqF, subst_padT_b,
        subst_oneT_b, subst_lenT_b, subst_subT_b, subst_addT_b, subst_div2T_b, subst_mspT_b,
        subst_varT_b]; rfl)
  have hpart := Derives.mp hax (derives_lt_pad_one_self n c.val c.isLt)
  have hbit_shift : Derives tac0Spec []
      [eqF (bitT idx1 (addT (padT u (numeral n)) (numeral c.val)))
        (bitT (subT idx1 (lenT (numeral n))) u)] :=
    Derives.mp (andE2 hpart) hle_d
  have hbit_idx0 : Derives tac0Spec []
      [eqF (bitT (subT idx1 (lenT (numeral n))) u) (bitT idx0 u)] := by
    have hm := derives_bin_congr .msp _ _ _ _ (.eqRefl u) hsub_eq
    have hd := derives_unary_congr .div2 _ _ hm
    exact derives_bin_congr .sub _ _ _ _ hm (derives_add_congr _ _ _ _ hd hd)
  exact Derives.eqTrans _ _ _ (weakL0 hbit_shift)
    (Derives.eqTrans _ _ _ (weakL0 hbit_idx0) horig)

/-! ### Free-Variable Helpers for `slotIs`, `finOr`, and `finAnd` -/

theorem relabel_varFinsetLeft_subset {L : FirstOrder.Language} (t : L.Term ℕ) :
    (t.relabel (Sum.inl : ℕ → ℕ ⊕ Fin 0)).varFinsetLeft ⊆ t.varFinset := by
  induction t with
  | var x => simp [Term.relabel, Term.varFinsetLeft, Term.varFinset]
  | func f ts ih =>
    intro x hx
    simp only [Term.relabel, Term.varFinsetLeft, Term.varFinset, Finset.mem_biUnion,
      Finset.mem_univ, true_and] at hx ⊢
    obtain ⟨l, hl⟩ := hx; exact ⟨l, ih l hl⟩

theorem mem_finOr_freeVarFinset {L : FirstOrder.Language} {m : ℕ} {f : Fin m → L.Formula ℕ}
    {v : ℕ} (h : v ∈ (finOr m f).freeVarFinset) : ∃ i : Fin m, v ∈ (f i).freeVarFinset := by
  induction m with
  | zero => simp [finOr, BoundedFormula.freeVarFinset] at h
  | succ k ih =>
    change v ∈ ((finOr k fun i => f i.castSucc) ⊔ f (Fin.last k)).freeVarFinset at h
    rw [fv_sup_b, Finset.mem_union] at h
    rcases h with h1 | h2
    · obtain ⟨i, hi⟩ := ih h1; exact ⟨i.castSucc, hi⟩
    · exact ⟨Fin.last k, h2⟩

theorem mem_finAnd_freeVarFinset {L : FirstOrder.Language} {m : ℕ} {f : Fin m → L.Formula ℕ}
    {v : ℕ} (h : v ∈ (finAnd m f).freeVarFinset) : ∃ i : Fin m, v ∈ (f i).freeVarFinset := by
  induction m with
  | zero => simp [finAnd, BoundedFormula.freeVarFinset] at h
  | succ k ih =>
    change v ∈ ((finAnd k fun i => f i.castSucc) ⊓ f (Fin.last k)).freeVarFinset at h
    rw [fv_inf_b, Finset.mem_union] at h
    rcases h with h1 | h2
    · obtain ⟨i, hi⟩ := ih h1; exact ⟨i.castSucc, hi⟩
    · exact ⟨Fin.last k, h2⟩

theorem slotIs_freeVarFinset_subset {n : ℕ} (u j : L_TAC0.Term ℕ) (c : Fin n) {v : ℕ}
    (hv : v ∈ (slotIs n u j c).freeVarFinset) : v ∈ u.varFinset ∨ v ∈ j.varFinset := by
  obtain ⟨r, hr⟩ := mem_finAnd_freeVarFinset hv
  change v ∈ ((bitT (addT (natMulTerm (len n) j) (numeral r.val)) u).relabel
      (Sum.inl : ℕ → ℕ ⊕ Fin 0)).varFinsetLeft ∪
    ((if c.val.testBit r.val then oneT else zeroT : L_TAC0.Term ℕ).relabel
      (Sum.inl : ℕ → ℕ ⊕ Fin 0)).varFinsetLeft at hr
  rw [Finset.mem_union] at hr
  rcases hr with ha | hb
  · have h := relabel_varFinsetLeft_subset _ ha
    simp only [varFinset_bitT_b, varFinset_addT_b, numeral_varFinset, Finset.union_empty,
      Finset.mem_union] at h
    rcases h with hu | hj
    · exact Or.inl hu
    · exact Or.inr (natMulTerm_varFinset _ _ hj)
  · have h := relabel_varFinsetLeft_subset _ hb
    split_ifs at h <;> simp at h

theorem finAnd_subst {L : FirstOrder.Language} (m : ℕ) (f : Fin m → L.Formula ℕ)
    (σ : ℕ → L.Term ℕ) : (finAnd m f).subst σ = finAnd m (fun i => (f i).subst σ) := by
  induction m with
  | zero => rfl
  | succ k ih => change (finAnd k _).subst σ ⊓ _ = _; rw [ih]; rfl

theorem natMulTerm_subst (d : ℕ) (u : L_TAC0.Term ℕ) (σ : ℕ → L_TAC0.Term ℕ) :
    (natMulTerm d u).subst σ = natMulTerm d (u.subst σ) := by
  induction d with
  | zero => exact subst_zeroT_b σ
  | succ d ih => cases d with
    | zero => rfl
    | succ d =>
      change (addT (natMulTerm (d + 1) u) u).subst σ = _
      rw [subst_addT_b, ih]; rfl

theorem slotIs_subst {n : ℕ} (u j : L_TAC0.Term ℕ) (c : Fin n) (σ : ℕ → L_TAC0.Term ℕ) :
    (slotIs n u j c).subst σ = slotIs n (u.subst σ) (j.subst σ) c := by
  simp only [slotIs_eq_finAnd, finAnd_subst]; congr 1; funext r
  rw [subst_eqF, subst_bitT_b, subst_addT_b, natMulTerm_subst, numeral_subst]
  split_ifs
  · rw [subst_oneT_b]
  · rw [subst_zeroT_b]

end

end Papers.arxiv_2605_23805
