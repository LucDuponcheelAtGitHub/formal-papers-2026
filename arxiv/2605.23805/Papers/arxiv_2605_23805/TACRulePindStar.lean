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

public import Papers.arxiv_2605_23805.TACRuleBHist

/-!
# Refutation of Proposition `p-LIND*` (`arXiv:2605.23805`, Sec. 4.3)

This module proves that for every `n > 1`, the explicit sharply bounded history formula
`BHist n hn` satisfies all three premises `(1)`, `(21)`, and `(22)` of the `n-PIND*` rule
(`ArXiv_ICALP.tex:3113-3116`) in `TAC⁰[n]`:
- `BHist_premise21` — premise `(21)` for `k₀(a) = mod2(a)`.
- `BHist_premise22` — premise `(22)` for `k₁(a, b₀) = b₀ < n`.
- `BHist_premise1` — premise `(1)` (the inductive step from `⌊a/2⌋` to `a`).

Combined with `BHist_no_conclusion` from `TACRuleBHist`, this yields `not_pLIND_star`:
the inference rule `n-PIND*` is NOT derivable or admissible in `TAC⁰[n]` for any `n > 1`,
refuting Proposition `p-LIND*` (`ArXiv_ICALP.tex:3128-3130`) under standard Lean axioms.
-/

namespace Papers.arxiv_2605_23805

open FirstOrder FirstOrder.Language

public section

private theorem cast_head_ps {Γ : List (L_TAC0.Formula ℕ)} {φ ψ : L_TAC0.Formula ℕ}
    (h : φ = ψ) (hd : Derives tac0Spec Γ [φ]) : Derives tac0Spec Γ [ψ] := h ▸ hd
private theorem weakL0_ps {Γ : List (L_TAC0.Formula ℕ)} {φ : L_TAC0.Formula ℕ}
    (h : Derives tac0Spec [] [φ]) : Derives tac0Spec Γ [φ] :=
  Γ.rec h (fun ψ _ ih => Derives.weakL ψ ih)
private theorem weakL1_ps {Γ : List (L_TAC0.Formula ℕ)} {φ ψ : L_TAC0.Formula ℕ}
    (h : Derives tac0Spec [φ] [ψ]) : Derives tac0Spec (φ :: Γ) [ψ] :=
  Γ.rec h (fun χ Γ ih => Derives.permL (List.Perm.swap φ χ Γ) (Derives.weakL χ ih))
private theorem cut1_ps {Γ : List (L_TAC0.Formula ℕ)} {φ ψ : L_TAC0.Formula ℕ}
    (h1 : Derives tac0Spec Γ [φ]) (h2 : Derives tac0Spec (φ :: Γ) [ψ]) : Derives tac0Spec Γ [ψ] :=
  Derives.cut φ (Derives.permR (List.Perm.swap φ ψ []) (Derives.weakR ψ h1)) h2
private theorem andE1_ps {Γ : List (L_TAC0.Formula ℕ)} {φ ψ : L_TAC0.Formula ℕ}
    (h : Derives tac0Spec Γ [φ ⊓ ψ]) : Derives tac0Spec Γ [φ] :=
  cut1_ps h (Derives.andL (Derives.of_mem List.mem_cons_self List.mem_cons_self))
private theorem andE2_ps {Γ : List (L_TAC0.Formula ℕ)} {φ ψ : L_TAC0.Formula ℕ}
    (h : Derives tac0Spec Γ [φ ⊓ ψ]) : Derives tac0Spec Γ [ψ] :=
  cut1_ps h (Derives.andL (Derives.of_mem (List.mem_cons_of_mem _ List.mem_cons_self)
    List.mem_cons_self))
private theorem eqSymm1_ps {Γ : List (L_TAC0.Formula ℕ)} {t₁ t₂ : L_TAC0.Term ℕ}
    (h : Derives tac0Spec Γ [eqF t₁ t₂]) : Derives tac0Spec Γ [eqF t₂ t₁] :=
  cut1_ps h (Derives.eqSymm (T := tac0Spec) t₁ t₂)
private theorem iffMP1_ps {Γ : List (L_TAC0.Formula ℕ)} {φ ψ : L_TAC0.Formula ℕ}
    (hiff : Derives tac0Spec Γ [φ.iff ψ]) (hφ : Derives tac0Spec Γ [φ]) : Derives tac0Spec Γ [ψ] :=
  Derives.mp (andE1_ps hiff) hφ
private theorem iffMP2_ps {Γ : List (L_TAC0.Formula ℕ)} {φ ψ : L_TAC0.Formula ℕ}
    (hiff : Derives tac0Spec Γ [φ.iff ψ]) (hψ : Derives tac0Spec Γ [ψ]) : Derives tac0Spec Γ [φ] :=
  Derives.mp (andE2_ps hiff) hψ
private theorem em_cut_ps {Γ : List (L_TAC0.Formula ℕ)} (φ : L_TAC0.Formula ℕ)
    {χ : L_TAC0.Formula ℕ} (h1 : Derives tac0Spec (φ :: Γ) [χ])
    (h2 : Derives tac0Spec (φ.not :: Γ) [χ]) : Derives tac0Spec Γ [χ] :=
  cut1_ps (weakL0_ps (Derives.orR (Derives.permR (List.Perm.swap _ _ _)
    (Derives.notR (Derives.of_mem List.mem_cons_self List.mem_cons_self))))) (Derives.orL h1 h2)
private theorem basicAx_eq_ps {Γ : List (L_TAC0.Formula ℕ)} {φ ψ : L_TAC0.Formula ℕ}
    (hφ : φ ∈ basicAxiomList false) (σ : ℕ → L_TAC0.Term ℕ) (heq : φ.subst σ = ψ) :
    Derives tac0Spec Γ [ψ] := cast_head_ps heq (basicAx_tac0 (Γ := Γ) φ hφ σ)
private theorem eqRw1_ps {Γ : List (L_TAC0.Formula ℕ)} (x : ℕ) (t₁ t₂ : L_TAC0.Term ℕ)
    (φ ψ₁ ψ₂ : L_TAC0.Formula ℕ) (h1 : subst1 x t₁ φ = ψ₁) (h2 : subst1 x t₂ φ = ψ₂)
    (heq : Derives tac0Spec Γ [eqF t₁ t₂]) (hφ : Derives tac0Spec Γ [ψ₁]) :
    Derives tac0Spec Γ [ψ₂] := by
  have h1' : @subst1 (tacLang tac0Spec.hasCmod) x t₁ φ = ψ₁ := h1
  have h2' : @subst1 (tacLang tac0Spec.hasCmod) x t₂ φ = ψ₂ := h2
  exact h2' ▸ Derives.eqRewriteR (T := tac0Spec) x t₁ t₂ φ heq (h1'.symm ▸ hφ)
private theorem allL_sub_ps {Γ : List (L_TAC0.Formula ℕ)} (x : ℕ) (t : L_TAC0.Term ℕ)
    (φ ψ : L_TAC0.Formula ℕ) (hsub : subst1 x t φ = ψ) :
    Derives tac0Spec (allVar x φ :: Γ) [ψ] := by
  subst hsub
  exact Derives.allL (T := tac0Spec) x t φ (Derives.of_mem List.mem_cons_self List.mem_cons_self)
private theorem subst_notMem_ps {x : ℕ} {t s : L_TAC0.Term ℕ} (hx : x ∉ t.varFinset) :
    t.subst (fun y => if y = x then s else Term.var y) = t := substTerm1_of_notMem hx
private theorem subst_u_ps (f : TacFunc false 1) (t : L_TAC0.Term ℕ) (σ : ℕ → L_TAC0.Term ℕ) :
    (Term.func f ![t]).subst σ = Term.func f ![t.subst σ] := by
  simp only [Term.subst]; congr 1; funext i; fin_cases i; rfl
private theorem subst_b_ps (f : TacFunc false 2) (t u : L_TAC0.Term ℕ) (σ : ℕ → L_TAC0.Term ℕ) :
    (Term.func f ![t, u]).subst σ = Term.func f ![t.subst σ, u.subst σ] := by
  simp only [Term.subst]; congr 1; funext i; fin_cases i <;> rfl
private theorem subst_z_ps (σ : ℕ → L_TAC0.Term ℕ) : (zeroT : L_TAC0.Term ℕ).subst σ = zeroT := by
  simp only [zeroT_eq_func, Term.subst]; congr 1; funext i; exact Fin.elim0 i
private theorem subst_o_ps (σ : ℕ → L_TAC0.Term ℕ) : (oneT : L_TAC0.Term ℕ).subst σ = oneT := by
  simp only [oneT_eq_func, Term.subst]; congr 1; funext i; exact Fin.elim0 i
private theorem fv_eq_ps (s t : L_TAC0.Term ℕ) {v : ℕ}
    (hv : v ∈ (eqF s t).freeVarFinset) : v ∈ s.varFinset ∪ t.varFinset := by
  change v ∈ (s.relabel Sum.inl).varFinsetLeft ∪ (t.relabel Sum.inl).varFinsetLeft at hv
  exact (Finset.mem_union.mp hv).elim
    (fun h => Finset.mem_union_left _ (relabel_varFinsetLeft_subset s h))
    (fun h => Finset.mem_union_right _ (relabel_varFinsetLeft_subset t h))
private theorem fv_le_ps (s t : L_TAC0.Term ℕ) {v : ℕ}
    (hv : v ∈ (leF s t).freeVarFinset) : v ∈ s.varFinset ∪ t.varFinset := by
  change v ∈ Finset.univ.biUnion
      (fun i : Fin 2 => ((![s, t] i).relabel Sum.inl).varFinsetLeft) at hv
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hv; fin_cases i
  · exact Finset.mem_union_left _ (relabel_varFinsetLeft_subset s hi)
  · exact Finset.mem_union_right _ (relabel_varFinsetLeft_subset t hi)

/-- Premise `(21)` of `n-PIND*` (`ArXiv_ICALP.tex:3114`) holds in `TAC⁰[n]` for
`k₀(a) = mod2(a)`. -/
theorem BHist_premise21 {n : ℕ} :
    Derives (tac0RuleSpec n) [] [bdExLt 4 (numeral 2) (eqF (varT 4) (mod2T (varT 0)))] := by
  refine (tac0Rule_derives_iff_tac0_derives n).mpr ?_
  have hmem27 : (eqF (varT 0) (div2T (varT 1))).iff
      (eqF (twoMulT (varT 0)) (varT 1) ⊔ eqF (addT (twoMulT (varT 0)) oneT) (varT 1)) ∈
      basicAxiomList false := by simp [basicAxiomList_eq_axioms]
  have h27 : Derives tac0Spec [] [(eqF (div2T (varT 0)) (div2T (varT 0))).iff
      (eqF (twoMulT (div2T (varT 0))) (varT 0) ⊔
        eqF (addT (twoMulT (div2T (varT 0))) oneT) (varT 0))] :=
    basicAx_eq_ps hmem27 (fun | 0 => div2T (varT 0) | 1 => varT 0 | k => varT k) (by
      change ((eqF _ _).subst _ ⟹ ((eqF _ _).subst _ ⊔ (eqF _ _).subst _)) ⊓
        (((eqF _ _).subst _ ⊔ (eqF _ _).subst _) ⟹ (eqF _ _).subst _) = _
      simp only [subst_eqF, addT_eq_func, div2T_eq_func, subst_u_ps, subst_b_ps,
        subst_o_ps]; rfl)
  have hcases : Derives tac0Spec [] [eqF (twoMulT (div2T (varT 0))) (varT 0) ⊔
      eqF (addT (twoMulT (div2T (varT 0))) oneT) (varT 0)] :=
    iffMP1_ps h27 (.eqRefl (T := tac0Spec) (div2T (varT 0)))
  let q : L_TAC0.Term ℕ := twoMulT (div2T (varT 0))
  have hmod01 : Derives tac0Spec [] [eqF (mod2T (varT 0)) zeroT ⊔ eqF (mod2T (varT 0)) oneT] := by
    refine cut1_ps hcases (Derives.orL ?_ ?_)
    · refine Derives.orR1 ?_
      have hmem_sub : (leF (varT 0) (varT 1)).imp (eqF (subT (varT 0) (varT 1)) zeroT) ∈
          basicAxiomList false := by simp [basicAxiomList_eq_axioms]
      have hqq : Derives tac0Spec [eqF q (varT 0)] [eqF (subT q q) zeroT] :=
        Derives.mp (basicAx_eq_ps hmem_sub (fun | 0 => q | 1 => q | k => varT k) (by
          change (leF _ _).subst _ ⟹ (eqF _ _).subst _ = _
          simp only [subst_leF, subst_eqF, subT_eq_func, subst_b_ps, subst_z_ps]; rfl))
          (weakL0_ps (derives_leRefl q))
      have hsub : ∀ s : L_TAC0.Term ℕ,
          subst1 5 s (eqF (subT (varT 5) q) zeroT) = eqF (subT s q) zeroT := fun s => by
        change (eqF _ _).subst _ = _
        simp only [subst_eqF, q, subT_eq_func, addT_eq_func, div2T_eq_func,
          subst_b_ps, subst_u_ps, subst_z_ps]
        simp [Term.subst]
      exact eqRw1_ps 5 q (varT 0) (eqF (subT (varT 5) q) zeroT) _ _ (hsub _) (hsub _)
        (Derives.of_mem List.mem_cons_self List.mem_cons_self) hqq
    · refine Derives.orR2 ?_
      have hmem_as : eqF (subT (addT (varT 0) (varT 1)) (varT 1)) (varT 0) ∈
          basicAxiomList false := by simp [basicAxiomList_eq_axioms]
      have h1q : Derives tac0Spec [eqF (addT q oneT) (varT 0)] [eqF (addT oneT q) (varT 0)] :=
        Derives.eqTrans _ _ _ (weakL0_ps (derives_add_comm oneT q))
          (Derives.of_mem List.mem_cons_self List.mem_cons_self)
      have hsub1 : Derives tac0Spec [eqF (addT q oneT) (varT 0)]
          [eqF (subT (addT oneT q) q) oneT] :=
        basicAx_eq_ps hmem_as (fun | 0 => oneT | 1 => q | k => varT k) (by
          simp only [subst_eqF, subT_eq_func, addT_eq_func, subst_b_ps]; rfl)
      have hsub : ∀ s : L_TAC0.Term ℕ,
          subst1 5 s (eqF (subT (varT 5) q) oneT) = eqF (subT s q) oneT := fun s => by
        change (eqF _ _).subst _ = _
        simp only [subst_eqF, q, subT_eq_func, addT_eq_func, div2T_eq_func,
          subst_b_ps, subst_u_ps, subst_o_ps]
        simp [Term.subst]
      exact eqRw1_ps 5 (addT oneT q) (varT 0) (eqF (subT (varT 5) q) oneT) _ _ (hsub _) (hsub _)
        h1q hsub1
  refine cut1_ps hmod01 (Derives.orL ?_ ?_)
  · refine Derives.exR 4 zeroT _ ?_
    have hsub : subst1 4 (zeroT : L_TAC0.Term ℕ) (leF (varT 4) (numeral 2) ⊓
        (neF (varT 4) (numeral 2) ⊓ eqF (varT 4) (mod2T (varT 0)))) =
        leF zeroT (numeral 2) ⊓ (neF zeroT (numeral 2) ⊓ eqF zeroT (mod2T (varT 0))) := by
      change (leF _ _).subst _ ⊓ (((eqF _ _).subst _).not ⊓ (eqF _ _).subst _) = _
      simp only [subst_leF, subst_eqF, numeral_subst, div2T_eq_func,
        subT_eq_func, addT_eq_func,
        subst_b_ps, subst_u_ps]
      simp [Term.subst]
    refine cast_head_ps hsub.symm ?_
    have h0lt2 := derives_numeral_lt (T := tac0Spec) (by omega : 0 < 2)
    exact Derives.andR (weakL0_ps (andE1_ps h0lt2))
      (Derives.andR (weakL0_ps (andE2_ps h0lt2))
        (eqSymm1_ps (Derives.of_mem List.mem_cons_self List.mem_cons_self)))
  · refine Derives.exR 4 oneT _ ?_
    have hsub : subst1 4 (oneT : L_TAC0.Term ℕ) (leF (varT 4) (numeral 2) ⊓
        (neF (varT 4) (numeral 2) ⊓ eqF (varT 4) (mod2T (varT 0)))) =
        leF oneT (numeral 2) ⊓ (neF oneT (numeral 2) ⊓ eqF oneT (mod2T (varT 0))) := by
      change (leF _ _).subst _ ⊓ (((eqF _ _).subst _).not ⊓ (eqF _ _).subst _) = _
      simp only [subst_leF, subst_eqF, numeral_subst, div2T_eq_func,
        subT_eq_func, addT_eq_func,
        subst_b_ps, subst_u_ps]
      simp [Term.subst]
    refine cast_head_ps hsub.symm ?_
    have h1lt2 := derives_numeral_lt (T := tac0Spec) (by omega : 1 < 2)
    exact Derives.andR (weakL0_ps (andE1_ps h1lt2))
      (Derives.andR (weakL0_ps (andE2_ps h1lt2))
        (eqSymm1_ps (Derives.of_mem List.mem_cons_self List.mem_cons_self)))

/-- Premise `(22)` of `n-PIND*` (`ArXiv_ICALP.tex:3115`) holds in `TAC⁰[n]` for `k₁(a, b₀) = b₀`
and bound `t = numeral n`. -/
theorem BHist_premise22 {n : ℕ} :
    Derives (tac0RuleSpec n) [ltF (varT 1) (numeral n)]
      [bdExLt 4 (numeral n) (eqF (varT 4) (varT 1))] := by
  refine (tac0Rule_derives_iff_tac0_derives n).mpr ?_
  refine Derives.exR 4 (varT 1) _ ?_
  have hsub : subst1 4 (varT 1 : L_TAC0.Term ℕ) (leF (varT 4) (numeral n) ⊓
      (neF (varT 4) (numeral n) ⊓ eqF (varT 4) (varT 1))) =
      leF (varT 1) (numeral n) ⊓ (neF (varT 1) (numeral n) ⊓ eqF (varT 1) (varT 1)) := by
    change (leF _ _).subst _ ⊓ (((eqF _ _).subst _).not ⊓ (eqF _ _).subst _) = _
    rw [subst_leF, subst_eqF, subst_eqF, numeral_subst]; simp [Term.subst]
  refine cast_head_ps hsub.symm ?_
  exact Derives.andR
    (Derives.andL (Derives.of_mem List.mem_cons_self List.mem_cons_self))
    (Derives.andR
      (Derives.andL (Derives.of_mem (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self))
      (weakL0_ps (.eqRefl (T := tac0Spec) (varT 1))))

private theorem finOr_subst {L : FirstOrder.Language} {m : ℕ}
    (f : Fin m → L.Formula ℕ) (σ : ℕ → L.Term ℕ) :
    (finOr m f).subst σ = finOr m (fun i => (f i).subst σ) := by
  induction m with
  | zero => rfl
  | succ k ih => change (finOr k _).subst σ ⊔ _ = _; rw [ih]; rfl

private theorem BHist_div2_freeVarFinset {n : ℕ} (hn : 1 < n) {v : ℕ}
    (hv : v ∈ (subst1 0 (div2T (varT 0)) (BHist n hn)).freeVarFinset) : v ≤ 2 := by
  obtain ⟨u, hu, hvu⟩ := Finset.mem_biUnion.mp (freeVarFinset_subst_subset _ _ hv)
  have hu2 := BHist_freeVarFinset hn hu
  by_cases hu0 : u = 0
  · subst hu0; simp [div2T_eq_func, Term.varFinset] at hvu; omega
  · simp [hu0, Term.varFinset] at hvu; omega

private theorem derives_sub_one_add_one {Γ : List (L_TAC0.Formula ℕ)} (t : L_TAC0.Term ℕ)
    (hne : Derives tac0Spec Γ [neF t zeroT]) :
    Derives tac0Spec Γ [eqF (addT (subT t oneT) oneT) t] := by
  have hmem0 : leF zeroT (varT 0) ∈ basicAxiomList false := by simp [basicAxiomList_eq_axioms]
  have h0le : Derives tac0Spec Γ [leF zeroT t] :=
    basicAx_eq_ps hmem0 (fun | 0 => t | k => varT k) (by
      simp only [subst_leF, subst_z_ps]; rfl)
  have h0ne : Derives tac0Spec Γ [neF zeroT t] :=
    Derives.notR (Derives.cut (neF t zeroT) (Derives.weakL _ hne)
      (Derives.notL (Derives.eqSymm (T := tac0Spec) zeroT t)))
  have hmem4 : (leF (varT 0) (varT 1) ⊓ neF (varT 0) (varT 1)).iff
      (leF (addT (varT 0) oneT) (varT 1)) ∈ basicAxiomList false := by
        simp [basicAxiomList_eq_axioms]
  have h01le : Derives tac0Spec Γ [leF (addT zeroT oneT) t] :=
    iffMP1_ps (basicAx_eq_ps hmem4 (fun | 0 => zeroT | 1 => t | k => varT k) (by
      change (((leF _ _).subst _ ⊓ ((eqF _ _).subst _).not) ⟹ (leF _ _).subst _) ⊓
        ((leF _ _).subst _ ⟹ ((leF _ _).subst _ ⊓ ((eqF _ _).subst _).not)) = _
      simp only [subst_leF, subst_eqF, addT_eq_func, subst_b_ps, subst_o_ps]; rfl))
      (Derives.andR h0le h0ne)
  let w := t.varFinset.sup id + 1
  have hwt : w ∉ t.varFinset := fun h => by
    have hle : w ≤ t.varFinset.sup id := Finset.le_sup (f := id) h; omega
  have h1le : Derives tac0Spec Γ [leF oneT t] := by
    have hsub : ∀ s : L_TAC0.Term ℕ, subst1 w s (leF (varT w) t) = leF s t := fun s => by
      change (leF _ _).subst _ = _; rw [subst_leF]
      have hnt : t.subst (fun y => if y = w then s else Term.var y) = t :=
        substTerm1_of_notMem hwt
      rw [hnt]; simp [Term.subst]
    exact eqRw1_ps w (addT zeroT oneT) oneT (leF (varT w) t) _ _ (hsub _) (hsub _)
      (weakL0_ps (derives_zero_add oneT)) h01le
  have hmem_sa : (leF (varT 1) (varT 0)).imp
      (eqF (addT (subT (varT 0) (varT 1)) (varT 1)) (varT 0)) ∈ basicAxiomList false := by
    simp [basicAxiomList_eq_axioms]
  exact Derives.mp (basicAx_eq_ps hmem_sa (fun | 0 => t | 1 => oneT | k => varT k) (by
    change (leF _ _).subst _ ⟹ (eqF _ _).subst _ = _
    simp only [subst_leF, subst_eqF, addT_eq_func, subT_eq_func, subst_b_ps]; rfl)) h1le

/-- Premise `(1)` of `n-PIND*(BHist n hn)` (`ArXiv_ICALP.tex:3113`) is derivable in `TAC⁰` (and
hence in `TAC⁰[n]`) for every `n > 1`: from `b₀ < n` and `BHist(⌊a/2⌋, b₀, b₁)`, there exists
`y₀ < n` satisfying `modStepEq n b₀ (mod2 a) y₀` and `BHist(a, y₀, pad(b₁, numeral n) + b₀)`. -/
theorem BHist_premise1 {n : ℕ} (hn : 1 < n) :
    Derives (tac0RuleSpec n)
      [ltF (varT 1) (numeral n), subst1 0 (div2T (varT 0)) (BHist n hn)]
      [bdExLt 4 (numeral n)
        (modStepEq n (varT 1) (mod2T (varT 0)) (varT 4) ⊓
          subst1 2 (addT (padT (varT 2) (numeral n)) (varT 1))
            (subst1 1 (varT 4) (BHist n hn)))] := by
  refine (tac0Rule_derives_iff_tac0_derives n).mpr ?_
  let d := len n
  let Γ0 : List (L_TAC0.Formula ℕ) :=
    [ltF (varT 1) (numeral n), subst1 0 (div2T (varT 0)) (BHist n hn)]
  have hor_b : Derives tac0Spec Γ0 [finOr n (fun c : Fin n => eqF (varT 1) (numeral c.val))] :=
    weakL1_ps (derives_lt_numeral_finOr (T := tac0Spec) n (varT 1))
  refine cut1_ps hor_b (Derives.finOrL fun c => ?_)
  have hmod01 : Derives tac0Spec (eqF (varT 1) (numeral c.val) :: Γ0)
      [eqF (mod2T (varT 0)) zeroT ⊔ eqF (mod2T (varT 0)) oneT] := by
    have h21 := (tac0Rule_derives_iff_tac0_derives n).mp (BHist_premise21 (n := n))
    refine cut1_ps (weakL0_ps h21) (Derives.exL 4 4 _ (fun φ hφ hm => by
      rcases List.mem_cons.mp hφ with rfl | hφ
      · rcases Finset.mem_union.mp (fv_eq_ps _ _ hm) with h | h
        · simp at h
        · change 4 ∈ (numeral (b := false) c.val).varFinset at h
          rw [numeral_varFinset (b := false)] at h; exact Finset.notMem_empty 4 h
      · rcases List.mem_cons.mp hφ with rfl | hφ
        · change 4 ∈ ((leF (varT 1) (numeral n)).imp
            (neF (varT 1) (numeral n)).not).not.freeVarFinset at hm
          simp only [BoundedFormula.freeVarFinset, Finset.union_empty, Finset.mem_union] at hm
          rcases hm with hle | hne
          · rcases Finset.mem_union.mp (fv_le_ps _ _ hle) with h | h
            · simp at h
            · change 4 ∈ (numeral (b := false) n).varFinset at h
              rw [numeral_varFinset (b := false)] at h; exact Finset.notMem_empty 4 h
          · rcases Finset.mem_union.mp (fv_eq_ps _ _ hne) with h | h
            · simp at h
            · change 4 ∈ (numeral (b := false) n).varFinset at h
              rw [numeral_varFinset (b := false)] at h; exact Finset.notMem_empty 4 h
        · rw [List.mem_singleton.mp hφ] at hm; have := BHist_div2_freeVarFinset hn hm; omega)
      (fun φ hφ hm => by
        rw [List.mem_singleton.mp hφ] at hm
        change 4 ∈ ((eqF (mod2T (varT 0)) zeroT).not.imp
          (eqF (mod2T (varT 0)) oneT)).freeVarFinset at hm
        simp only [BoundedFormula.freeVarFinset, Finset.union_empty, Finset.mem_union] at hm
        rcases hm with h | h
        · have := fv_eq_ps _ _ h; simp at this
        · have := fv_eq_ps _ _ h; simp at this)
      (not_mem_freeVarFinset_exVar _ _) ?_)
    have hself4_fn :
        (fun y => if y = 4 then (varT 4 : L_TAC0.Term ℕ) else varT y) = Term.var := by
      funext y; by_cases hy : y = 4 <;> simp [hy]
    have hself4 : subst1 4 (varT 4 : L_TAC0.Term ℕ) (leF (varT 4) (numeral 2) ⊓
        (neF (varT 4) (numeral 2) ⊓ eqF (varT 4) (mod2T (varT 0)))) =
        leF (varT 4) (numeral 2) ⊓
          (neF (varT 4) (numeral 2) ⊓ eqF (varT 4) (mod2T (varT 0))) := by
      change BoundedFormula.subst _ _ = _; rw [hself4_fn, formula_subst_var]
    have hself4' : @subst1 (tacLang tac0Spec.hasCmod) 4 (varT 4) (leF (varT 4) (numeral 2) ⊓
        (neF (varT 4) (numeral 2) ⊓ eqF (varT 4) (mod2T (varT 0)))) =
        leF (varT 4) (numeral 2) ⊓
          (neF (varT 4) (numeral 2) ⊓ eqF (varT 4) (mod2T (varT 0))) := hself4
    refine hself4'.symm ▸ Derives.andL (Derives.permL (List.Perm.swap _ _ _) (Derives.andL ?_))
    have hlt42 : Derives tac0Spec
        (neF (varT 4) (numeral 2) :: eqF (varT 4) (mod2T (varT 0)) ::
          leF (varT 4) (numeral 2) :: eqF (varT 1) (numeral c.val) :: Γ0)
        [ltF (varT 4) (numeral 2)] :=
      Derives.andR (Derives.of_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        List.mem_cons_self)) List.mem_cons_self)
        (Derives.of_mem List.mem_cons_self List.mem_cons_self)
    have hor4 := cut1_ps hlt42 (weakL1_ps (derives_lt_numeral_finOr (T := tac0Spec) 2 (varT 4)))
    refine cut1_ps hor4 (Derives.finOrL fun j => ?_)
    fin_cases j
    · exact Derives.orR1 (Derives.eqTrans _ (varT 4) _
        (eqSymm1_ps (Derives.of_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          List.mem_cons_self)) List.mem_cons_self))
        (Derives.of_mem List.mem_cons_self List.mem_cons_self))
    · exact Derives.orR2 (Derives.eqTrans _ (varT 4) _
        (eqSymm1_ps (Derives.of_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          List.mem_cons_self)) List.mem_cons_self))
        (Derives.of_mem List.mem_cons_self List.mem_cons_self))
  have hbranch : ∀ (m : Fin 2),
      Derives tac0Spec (eqF (mod2T (varT 0)) (numeral m.val) :: eqF (varT 1) (numeral c.val) :: Γ0)
        [bdExLt 4 (numeral n)
          (modStepEq n (varT 1) (mod2T (varT 0)) (varT 4) ⊓
            subst1 2 (addT (padT (varT 2) (numeral n)) (varT 1))
              (subst1 1 (varT 4) (BHist n hn)))] := by
    intro m
    let c' : Fin n := ⟨(c.val + m.val) % n, Nat.mod_lt _ (by omega)⟩
    let Γm : List (L_TAC0.Formula ℕ) :=
      eqF (mod2T (varT 0)) (numeral m.val) :: eqF (varT 1) (numeral c.val) :: Γ0
    refine Derives.exR 4 (numeral c'.val) _ ?_
    have hsub4 : subst1 4 (numeral c'.val : L_TAC0.Term ℕ)
        (leF (varT 4) (numeral n) ⊓ (neF (varT 4) (numeral n) ⊓
          (modStepEq n (varT 1) (mod2T (varT 0)) (varT 4) ⊓
            subst1 2 (addT (padT (varT 2) (numeral n)) (varT 1))
              (subst1 1 (varT 4) (BHist n hn))))) =
        leF (numeral c'.val) (numeral n) ⊓ (neF (numeral c'.val) (numeral n) ⊓
          (modStepEq n (varT 1) (mod2T (varT 0)) (numeral c'.val) ⊓
            subst1 2 (addT (padT (varT 2) (numeral n)) (varT 1))
              (subst1 1 (numeral c'.val) (BHist n hn)))) := by
      have hms : (modStepEq (b := false) n (varT 1) (mod2T (varT 0)) (varT 4)).subst
          (fun v => if v = 4 then numeral c'.val else varT v) =
          modStepEq n (varT 1) (mod2T (varT 0)) (numeral c'.val) := by
        simp only [modStepEq_eq_sup, ltF_eq_inf]
        change ((eqF _ _).subst _ ⊓ (eqF _ _).subst _) ⊔
          ((eqF _ _).subst _ ⊓ ((((leF _ _).subst _ ⊓ ((eqF _ _).subst _).not) ⊓
            (eqF _ _).subst _) ⊔ ((leF _ _).subst _ ⊓ (eqF _ _).subst _))) = _
        simp only [subst_leF, subst_eqF, numeral_subst, div2T_eq_func,
          subT_eq_func, addT_eq_func,
          subst_b_ps, subst_u_ps, subst_z_ps, subst_o_ps]
        simp [Term.subst]
      have hbh : (subst1 2 (addT (padT (varT 2) (numeral n)) (varT 1))
          (subst1 1 (varT 4) (BHist n hn))).subst
          (fun v => if v = 4 then numeral c'.val else varT v) =
          subst1 2 (addT (padT (varT 2) (numeral n)) (varT 1))
            (subst1 1 (numeral c'.val) (BHist n hn)) := by
        simp only [subst1, formula_subst_subst]
        refine formula_subst_congr fun v hv => ?_
        have hv2 := BHist_freeVarFinset hn hv
        by_cases h1 : v = 1
        · subst h1; simp [Term.subst, numeral_subst]
        · by_cases h2 : v = 2
          · subst h2
            simp only [h1, ↓reduceIte]
            rw [Term.subst]; simp only [↓reduceIte]
            rw [addT_eq_func, padT_eq_func, subst_b_ps, subst_b_ps, numeral_subst]
            simp [Term.subst]
          · have h4 : v ≠ 4 := by omega
            simp [h1, h2, h4, Term.subst]
      change (leF _ _).subst _ ⊓ (((eqF _ _).subst _).not ⊓
        ((modStepEq _ _ _ _).subst _ ⊓ (subst1 2 _ (subst1 1 _ _)).subst _)) = _
      exact congrArg₂ (· ⊓ ·) (by rw [subst_leF, numeral_subst]; simp [Term.subst])
        (congrArg₂ (· ⊓ ·) (congrArg BoundedFormula.not
            (by rw [subst_eqF, numeral_subst]; simp [Term.subst]))
          (congrArg₂ (· ⊓ ·) hms hbh))
    refine cast_head_ps hsub4.symm ?_
    have hc'lt := derives_numeral_lt (T := tac0Spec) c'.isLt
    have h1c_m : Derives tac0Spec Γm [eqF (varT 1) (numeral c.val)] :=
      Derives.of_mem (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
    refine Derives.andR (weakL0_ps (andE1_ps hc'lt))
      (Derives.andR (weakL0_ps (andE2_ps hc'lt)) (Derives.andR ?_ ?_))
    · fin_cases m
      · have hc'eq : c'.val = c.val := by simp [c', Nat.mod_eq_of_lt c.isLt]
        refine cast_head_ps (by rw [hc'eq]) ?_
        exact Derives.orR1 (Derives.andR
          (Derives.of_mem List.mem_cons_self List.mem_cons_self) (eqSymm1_ps h1c_m))
      · refine Derives.orR2 (Derives.andR (Derives.of_mem List.mem_cons_self List.mem_cons_self) ?_)
        by_cases hlt : c.val < n - 1
        · refine Derives.orR1 (Derives.andR ?_ ?_)
          · have hsub : ∀ s : L_TAC0.Term ℕ,
                subst1 5 s (ltF (varT 5) (numeral (n - 1))) = ltF s (numeral (n - 1)) := fun s => by
              change (leF _ _).subst _ ⊓ ((eqF _ _).subst _).not = _
              rw [subst_leF, subst_eqF, numeral_subst]; simp [Term.subst]
            exact eqRw1_ps 5 (numeral c.val) (varT 1) (ltF (varT 5) (numeral (n - 1))) _ _
              (hsub _) (hsub _) (eqSymm1_ps h1c_m) (weakL0_ps (derives_numeral_lt hlt))
          · have hc'eq : c'.val = c.val + 1 := by
              simp only [c']; exact Nat.mod_eq_of_lt (by omega)
            refine cast_head_ps (by rw [hc'eq]) ?_
            exact Derives.eqTrans _ _ _
              (weakL0_ps (eqSymm1_ps (derives_numeral_add_one' c.val)))
              (derives_add_congr _ _ _ _ (eqSymm1_ps h1c_m)
                (weakL0_ps (.eqRefl (T := tac0Spec) oneT)))
        · refine Derives.orR2 (Derives.andR ?_ ?_)
          · have hceq : c.val = n - 1 := by omega
            have hsub : ∀ s : L_TAC0.Term ℕ,
                subst1 5 s (leF (numeral (n - 1)) (varT 5)) = leF (numeral (n - 1)) s := fun s => by
              change (leF _ _).subst _ = _; rw [subst_leF, numeral_subst]; simp [Term.subst]
            exact eqRw1_ps 5 (numeral c.val) (varT 1) (leF (numeral (n - 1)) (varT 5)) _ _
              (hsub _) (hsub _) (eqSymm1_ps h1c_m)
              (cast_head_ps (by rw [hceq]; rfl)
                (weakL0_ps (derives_leRefl (numeral (b := false) (n - 1)))))
          · have hc'eq : c'.val = 0 := by
              have hceq : c.val = n - 1 := by omega
              simp only [c', hceq, show n - 1 + 1 = n by omega, Nat.mod_self]
            exact cast_head_ps (by rw [hc'eq]; rfl) (weakL0_ps (.eqRefl (T := tac0Spec) zeroT))
    · let y1' : L_TAC0.Term ℕ := addT (padT (varT 2) (numeral n)) (numeral c.val)
      have hrw_goal : Derives tac0Spec Γm [subst1 2 y1' (subst1 1 (numeral c'.val) (BHist n hn))] →
          Derives tac0Spec Γm [subst1 2 (addT (padT (varT 2) (numeral n)) (varT 1))
            (subst1 1 (numeral c'.val) (BHist n hn))] := by
        intro h
        have hsub : ∀ s : L_TAC0.Term ℕ,
            subst1 5 s (subst1 2 (addT (padT (varT 2) (numeral n)) (varT 5))
              (subst1 1 (numeral c'.val) (BHist n hn))) =
            subst1 2 (addT (padT (varT 2) (numeral n)) s)
              (subst1 1 (numeral c'.val) (BHist n hn)) := by
          intro s
          simp only [subst1, formula_subst_subst]
          refine formula_subst_congr fun v hv => ?_
          have hv2 := BHist_freeVarFinset hn hv
          by_cases h1 : v = 1
          · subst h1; simp [numeral_subst]
          · by_cases h2 : v = 2
            · subst h2
              simp only [h1, ↓reduceIte]
              rw [Term.subst]; simp only [↓reduceIte]
              rw [addT_eq_func, padT_eq_func, subst_b_ps, subst_b_ps, numeral_subst]
              simp [Term.subst]
            · have h5 : v ≠ 5 := by omega
              simp [h1, h2, h5, Term.subst]
        exact eqRw1_ps 5 (numeral c.val) (varT 1)
          (subst1 2 (addT (padT (varT 2) (numeral n)) (varT 5))
            (subst1 1 (numeral c'.val) (BHist n hn)))
          _ _ (hsub _) (hsub _) (eqSymm1_ps h1c_m) h
      refine hrw_goal ?_
      have hcomm_12 : subst1 2 y1' (subst1 1 (numeral c'.val) (BHist n hn)) =
          subst1 1 (numeral c'.val) (subst1 2 y1' (BHist n hn)) := by
        simp only [subst1, formula_subst_subst]
        refine formula_subst_congr fun v hv => ?_
        have hv2 := BHist_freeVarFinset hn hv
        by_cases h1 : v = 1
        · subst h1; simp [Term.subst, numeral_subst]
        · by_cases h2 : v = 2
          · subst h2; simp only [h1, ↓reduceIte, y1', addT_eq_func, padT_eq_func, subst_b_ps,
            numeral_subst]
            simp [Term.subst]
          · simp [h1, h2, Term.subst]
      refine cast_head_ps hcomm_12.symm ?_
      have htarget_eq : subst1 1 (numeral c'.val) (subst1 2 y1' (BHist n hn)) =
          ltF (numeral c'.val) (numeral n) ⊓
            leF (lenT y1') (natMulTerm d (lenT (varT 0))) ⊓
            ((eqF (varT 0) zeroT).imp (eqF (numeral c'.val) zeroT ⊓ eqF y1' zeroT)) ⊓
            ((neF (varT 0) zeroT).imp
              (slotIs n y1' (subT (lenT (varT 0)) oneT) ⟨0, by omega⟩ ⊓
               finOr n (fun cLast => slotIs n y1' zeroT cLast ⊓
                 ((eqF (mod2T (varT 0)) zeroT ⊓ eqF (numeral c'.val) (numeral cLast.val)) ⊔
                  (eqF (mod2T (varT 0)) oneT ⊓
                    eqF (numeral c'.val) (numeral ((cLast.val + 1) % n))))) ⊓
               bdAllLt 3 (lenT (varT 0))
                 ((neF (varT 3) zeroT).imp
                   (finOr n fun cPrev => finOr n fun cNext =>
                     slotIs n y1' (varT 3) cPrev ⊓
                       slotIs n y1' (subT (varT 3) oneT) cNext ⊓
                       ((eqF (mod2T (mspT (varT 0) (varT 3))) zeroT ⊓
                           eqF (numeral cNext.val) (numeral cPrev.val)) ⊔
                        (eqF (mod2T (mspT (varT 0) (varT 3))) oneT ⊓
                           eqF (numeral cNext.val) (numeral ((cPrev.val + 1) % n)))))))) := by
        simp only [BHist_eq_formula, subst1, formula_subst_subst]
        let σ := fun v => (if v = 2 then y1' else varT v).subst
          (fun u => if u = 1 then numeral c'.val else varT u)
        have hσ0 : σ 0 = varT 0 := by simp [σ, Term.subst]
        have hσ1 : σ 1 = numeral c'.val := by simp [σ, Term.subst]
        have hσ2 : σ 2 = y1' := by
          simp only [σ, ↓reduceIte]
          exact subst_notMem_ps (by simp [y1', numeral_varFinset])
        have hσ3 : σ 3 = varT 3 := by simp [σ, Term.subst]
        change ((((leF _ _).subst σ ⊓ ((eqF _ _).subst σ).not) ⊓ (leF _ _).subst σ) ⊓
          ((eqF _ _).subst σ).imp ((eqF _ _).subst σ ⊓ (eqF _ _).subst σ)) ⊓
          (((eqF _ _).subst σ).not).imp
            (((slotIs _ _ _ _).subst σ ⊓ (finOr n _).subst σ) ⊓ (bdAllLt 3 _ _).subst σ) = _
        rw [subst_leF, subst_eqF, subst_leF, subst_eqF, subst_eqF, subst_eqF,
          slotIs_subst, finOr_subst]
        have hlast_eq : (fun cLast : Fin n => (slotIs n (varT 2) zeroT cLast ⊓
            ((eqF (mod2T (varT 0)) zeroT ⊓ eqF (varT 1) (numeral cLast.val)) ⊔
             (eqF (mod2T (varT 0)) oneT ⊓ eqF (varT 1) (numeral ((cLast.val + 1) % n))))).subst σ) =
            fun cLast : Fin n => slotIs n y1' zeroT cLast ⊓
              ((eqF (mod2T (varT 0)) zeroT ⊓ eqF (numeral c'.val) (numeral cLast.val)) ⊔
               (eqF (mod2T (varT 0)) oneT ⊓
                 eqF (numeral c'.val) (numeral ((cLast.val + 1) % n)))) := by
          funext cLast
          change (slotIs _ _ _ _).subst σ ⊓
            (((eqF _ _).subst σ ⊓ (eqF _ _).subst σ) ⊔ ((eqF _ _).subst σ ⊓ (eqF _ _).subst σ)) = _
          rw [slotIs_subst, subst_eqF, subst_eqF, subst_eqF, subst_eqF]
          simp only [div2T_eq_func, subT_eq_func, addT_eq_func,
            subst_b_ps, subst_u_ps, subst_z_ps,
            subst_o_ps, numeral_subst]
          change slotIs n (σ 2) zeroT cLast ⊓ _ = _
          simp only [Term.subst, hσ0, hσ1, hσ2]
        have hall_eq : (bdAllLt 3 (lenT (varT 0))
            ((neF (varT 3) zeroT).imp
              (finOr n fun cPrev => finOr n fun cNext =>
                slotIs n (varT 2) (varT 3) cPrev ⊓
                  slotIs n (varT 2) (subT (varT 3) oneT) cNext ⊓
                  ((eqF (mod2T (mspT (varT 0) (varT 3))) zeroT ⊓
                      eqF (numeral cNext.val) (numeral cPrev.val)) ⊔
                   (eqF (mod2T (mspT (varT 0) (varT 3))) oneT ⊓
                      eqF (numeral cNext.val) (numeral ((cPrev.val + 1) % n))))))).subst σ =
            bdAllLt 3 (lenT (varT 0))
              ((neF (varT 3) zeroT).imp
                (finOr n fun cPrev => finOr n fun cNext =>
                  slotIs n y1' (varT 3) cPrev ⊓
                    slotIs n y1' (subT (varT 3) oneT) cNext ⊓
                    ((eqF (mod2T (mspT (varT 0) (varT 3))) zeroT ⊓
                        eqF (numeral cNext.val) (numeral cPrev.val)) ⊔
                     (eqF (mod2T (mspT (varT 0) (varT 3))) oneT ⊓
                        eqF (numeral cNext.val) (numeral ((cPrev.val + 1) % n)))))) := by
          rw [bdAllLt_eq_bdAll, bdAll_eq_allVar, allVar_subst 3 3 _ σ (fun y hy => by
            rw [Finset.mem_erase] at hy
            by_cases hy2 : y = 2
            · subst hy2; rw [hσ2]; simp [y1', numeral_varFinset]
            · by_cases hy1 : y = 1
              · subst hy1; rw [hσ1]; simp [numeral_varFinset]
              · simp [σ, hy2, hy1, Term.subst, hy.1.symm])]
          congr 1
          have hupd : Function.update σ 3 (varT 3) = σ := by
            funext v; by_cases hv : v = 3
            · subst hv; simp [Function.update, hσ3]
            · simp [Function.update, hv]
          rw [hupd]
          change ((leF _ _).subst σ).imp ((((eqF _ _).subst σ).not).imp
            ((((eqF _ _).subst σ).not).imp ((finOr n _).subst σ))) = _
          rw [subst_leF, subst_eqF, subst_eqF, finOr_subst]
          simp only [lenT_eq_func, subst_u_ps, subst_z_ps]
          simp only [Term.subst, hσ0, hσ3]
          refine congrArg _ (congrArg _ (congrArg _ (congrArg (finOr n) (funext fun cPrev => ?_))))
          rw [finOr_subst]; congr 1; funext cNext
          change ((slotIs _ _ _ _).subst σ ⊓ (slotIs _ _ _ _).subst σ) ⊓
            (((eqF _ _).subst σ ⊓ (eqF _ _).subst σ) ⊔ ((eqF _ _).subst σ ⊓ (eqF _ _).subst σ)) = _
          rw [slotIs_subst, slotIs_subst, subst_eqF, subst_eqF, subst_eqF, subst_eqF]
          simp only [div2T_eq_func, mspT_eq_func, subT_eq_func,
            addT_eq_func, subst_b_ps, subst_u_ps, subst_z_ps,
            subst_o_ps, numeral_subst]
          simp only [Term.subst, hσ0, hσ2, hσ3]
        rw [hlast_eq, hall_eq]
        simp only [lenT_eq_func, subT_eq_func, subst_u_ps, subst_b_ps, subst_z_ps, subst_o_ps,
          natMulTerm_subst,
          numeral_subst]
        simp only [Term.subst, hσ0, hσ1, hσ2]; rfl
      refine cast_head_ps htarget_eq.symm ?_
      have hhyp_eq : subst1 0 (div2T (varT 0)) (BHist n hn) =
          ltF (varT 1) (numeral n) ⊓
            leF (lenT (varT 2)) (natMulTerm d (lenT (div2T (varT 0)))) ⊓
            ((eqF (div2T (varT 0)) zeroT).imp (eqF (varT 1) zeroT ⊓ eqF (varT 2) zeroT)) ⊓
            ((neF (div2T (varT 0)) zeroT).imp
              (slotIs n (varT 2) (subT (lenT (div2T (varT 0))) oneT) ⟨0, by omega⟩ ⊓
               finOr n (fun cLast => slotIs n (varT 2) zeroT cLast ⊓
                 ((eqF (mod2T (div2T (varT 0))) zeroT ⊓ eqF (varT 1) (numeral cLast.val)) ⊔
                  (eqF (mod2T (div2T (varT 0))) oneT ⊓
                    eqF (varT 1) (numeral ((cLast.val + 1) % n))))) ⊓
               bdAllLt 3 (lenT (div2T (varT 0)))
                 ((neF (varT 3) zeroT).imp
                   (finOr n fun cPrev => finOr n fun cNext =>
                     slotIs n (varT 2) (varT 3) cPrev ⊓
                       slotIs n (varT 2) (subT (varT 3) oneT) cNext ⊓
                       ((eqF (mod2T (mspT (div2T (varT 0)) (varT 3))) zeroT ⊓
                           eqF (numeral cNext.val) (numeral cPrev.val)) ⊔
                        (eqF (mod2T (mspT (div2T (varT 0)) (varT 3))) oneT ⊓
                           eqF (numeral cNext.val) (numeral ((cPrev.val + 1) % n)))))))) := by
        let σ := fun v => if v = 0 then div2T (varT 0) else (varT v : L_TAC0.Term ℕ)
        simp only [BHist_eq_formula, subst1]
        change ((((leF _ _).subst σ ⊓ ((eqF _ _).subst σ).not) ⊓ (leF _ _).subst σ) ⊓
          ((eqF _ _).subst σ).imp ((eqF _ _).subst σ ⊓ (eqF _ _).subst σ)) ⊓
          (((eqF _ _).subst σ).not).imp
            (((slotIs _ _ _ _).subst σ ⊓ (finOr n _).subst σ) ⊓ (bdAllLt 3 _ _).subst σ) = _
        rw [subst_leF, subst_eqF, subst_leF, subst_eqF, subst_eqF, subst_eqF,
          slotIs_subst, finOr_subst]
        have hlast : (fun cLast : Fin n => (slotIs n (varT 2) zeroT cLast ⊓
            ((eqF (mod2T (varT 0)) zeroT ⊓ eqF (varT 1) (numeral cLast.val)) ⊔
             (eqF (mod2T (varT 0)) oneT ⊓ eqF (varT 1) (numeral ((cLast.val + 1) % n))))).subst σ) =
            fun cLast : Fin n => slotIs n (varT 2) zeroT cLast ⊓
              ((eqF (mod2T (div2T (varT 0))) zeroT ⊓ eqF (varT 1) (numeral cLast.val)) ⊔
               (eqF (mod2T (div2T (varT 0))) oneT ⊓
                 eqF (varT 1) (numeral ((cLast.val + 1) % n)))) := by
          funext cLast
          change (slotIs _ _ _ _).subst σ ⊓
            (((eqF _ _).subst σ ⊓ (eqF _ _).subst σ) ⊔ ((eqF _ _).subst σ ⊓ (eqF _ _).subst σ)) = _
          rw [slotIs_subst, subst_eqF, subst_eqF, subst_eqF, subst_eqF]
          simp only [div2T_eq_func, subT_eq_func, addT_eq_func,
            subst_b_ps, subst_u_ps, subst_z_ps,
            subst_o_ps, numeral_subst]
          simp [Term.subst, σ]
        have hall : (bdAllLt 3 (lenT (varT 0))
            ((neF (varT 3) zeroT).imp
              (finOr n fun cPrev => finOr n fun cNext =>
                slotIs n (varT 2) (varT 3) cPrev ⊓
                  slotIs n (varT 2) (subT (varT 3) oneT) cNext ⊓
                  ((eqF (mod2T (mspT (varT 0) (varT 3))) zeroT ⊓
                      eqF (numeral cNext.val) (numeral cPrev.val)) ⊔
                   (eqF (mod2T (mspT (varT 0) (varT 3))) oneT ⊓
                      eqF (numeral cNext.val) (numeral ((cPrev.val + 1) % n))))))).subst σ =
            bdAllLt 3 (lenT (div2T (varT 0)))
              ((neF (varT 3) zeroT).imp
                (finOr n fun cPrev => finOr n fun cNext =>
                  slotIs n (varT 2) (varT 3) cPrev ⊓
                    slotIs n (varT 2) (subT (varT 3) oneT) cNext ⊓
                    ((eqF (mod2T (mspT (div2T (varT 0)) (varT 3))) zeroT ⊓
                        eqF (numeral cNext.val) (numeral cPrev.val)) ⊔
                     (eqF (mod2T (mspT (div2T (varT 0)) (varT 3))) oneT ⊓
                        eqF (numeral cNext.val) (numeral ((cPrev.val + 1) % n)))))) := by
          rw [bdAllLt_eq_bdAll, bdAll_eq_allVar, allVar_subst 3 3 _ σ (fun y hy => by
            rw [Finset.mem_erase] at hy
            by_cases hy0 : y = 0
            · subst hy0; simp [σ]
            · simp [σ, hy0, hy.1.symm])]
          congr 1
          have hupd : Function.update σ 3 (varT 3) = σ := by
            funext v; by_cases hv : v = 3 <;> simp [Function.update, σ, hv]
          rw [hupd]
          change ((leF _ _).subst σ).imp ((((eqF _ _).subst σ).not).imp
            ((((eqF _ _).subst σ).not).imp ((finOr n _).subst σ))) = _
          rw [subst_leF, subst_eqF, subst_eqF, finOr_subst]
          simp only [lenT_eq_func, subst_u_ps, subst_z_ps]
          simp only [Term.subst, σ, show (3 : ℕ) ≠ 0 by omega, ↓reduceIte]
          refine congrArg _ (congrArg _ (congrArg _ (congrArg (finOr n) (funext fun cPrev => ?_))))
          rw [finOr_subst]; congr 1; funext cNext
          change ((slotIs _ _ _ _).subst σ ⊓ (slotIs _ _ _ _).subst σ) ⊓
            (((eqF _ _).subst σ ⊓ (eqF _ _).subst σ) ⊔ ((eqF _ _).subst σ ⊓ (eqF _ _).subst σ)) = _
          rw [slotIs_subst, slotIs_subst, subst_eqF, subst_eqF, subst_eqF, subst_eqF]
          simp only [div2T_eq_func, mspT_eq_func, subT_eq_func,
            addT_eq_func, subst_b_ps, subst_u_ps, subst_z_ps,
            subst_o_ps, numeral_subst]
          simp [Term.subst, σ]
        rw [hlast, hall]
        simp only [lenT_eq_func, subT_eq_func, subst_u_ps, subst_b_ps, subst_z_ps, subst_o_ps,
          natMulTerm_subst,
          numeral_subst]
        simp [Term.subst, σ]; rfl
      have hbh_div : Derives tac0Spec Γm
          [ltF (varT 1) (numeral n) ⊓
            leF (lenT (varT 2)) (natMulTerm d (lenT (div2T (varT 0)))) ⊓
            ((eqF (div2T (varT 0)) zeroT).imp (eqF (varT 1) zeroT ⊓ eqF (varT 2) zeroT)) ⊓
            ((neF (div2T (varT 0)) zeroT).imp
              (slotIs n (varT 2) (subT (lenT (div2T (varT 0))) oneT) ⟨0, by omega⟩ ⊓
               finOr n (fun cLast => slotIs n (varT 2) zeroT cLast ⊓
                 ((eqF (mod2T (div2T (varT 0))) zeroT ⊓ eqF (varT 1) (numeral cLast.val)) ⊔
                  (eqF (mod2T (div2T (varT 0))) oneT ⊓
                    eqF (varT 1) (numeral ((cLast.val + 1) % n))))) ⊓
               bdAllLt 3 (lenT (div2T (varT 0)))
                 ((neF (varT 3) zeroT).imp
                   (finOr n fun cPrev => finOr n fun cNext =>
                     slotIs n (varT 2) (varT 3) cPrev ⊓
                       slotIs n (varT 2) (subT (varT 3) oneT) cNext ⊓
                       ((eqF (mod2T (mspT (div2T (varT 0)) (varT 3))) zeroT ⊓
                           eqF (numeral cNext.val) (numeral cPrev.val)) ⊔
                        (eqF (mod2T (mspT (div2T (varT 0)) (varT 3))) oneT ⊓
                           eqF (numeral cNext.val) (numeral ((cPrev.val + 1) % n))))))))] :=
        cast_head_ps hhyp_eq (Derives.of_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self))) List.mem_cons_self)
      have hdiv2_zero : Derives tac0Spec [eqF (varT 0) zeroT] [eqF (div2T (varT 0)) zeroT] := by
        have hmem_d : leF (div2T (varT 0)) (varT 0) ∈ basicAxiomList false := by
          simp [basicAxiomList_eq_axioms]
        have hle1 : Derives tac0Spec [eqF (varT 0) zeroT] [leF (div2T (varT 0)) (varT 0)] :=
          basicAx_eq_ps hmem_d Term.var (by simp only [subst_leF, div2T_eq_func, subst_u_ps]; rfl)
        have hle0 : Derives tac0Spec [eqF (varT 0) zeroT] [leF (div2T (varT 0)) zeroT] := by
          have hsub : ∀ s : L_TAC0.Term ℕ,
              subst1 5 s (leF (div2T (varT 0)) (varT 5)) = leF (div2T (varT 0)) s := fun s => by
            change (leF _ _).subst _ = _
            simp only [subst_leF, div2T_eq_func, subst_u_ps]; simp [Term.subst]
          exact eqRw1_ps 5 (varT 0) zeroT (leF (div2T (varT 0)) (varT 5)) _ _ (hsub _) (hsub _)
            (Derives.of_mem List.mem_cons_self List.mem_cons_self) hle1
        have hmem0 : leF zeroT (varT 0) ∈ basicAxiomList false := by simp [basicAxiomList_eq_axioms]
        have hmem7 : (leF (varT 0) (varT 1) ⊓ leF (varT 1) (varT 0)).imp (eqF (varT 0) (varT 1)) ∈
            basicAxiomList false := by simp [basicAxiomList_eq_axioms]
        exact Derives.mp (basicAx_eq_ps hmem7 (fun | 0 => div2T (varT 0) | 1 => zeroT | k => varT k)
          (by change ((leF _ _).subst _ ⊓ (leF _ _).subst _) ⟹ (eqF _ _).subst _ = _
              rw [subst_leF, subst_leF, subst_eqF]; rfl))
          (Derives.andR hle0 (basicAx_eq_ps hmem0 (fun | 0 => div2T (varT 0) | k => varT k)
            (by simp only [subst_leF, subst_z_ps]; rfl)))
      have hnum_ne0 : ∀ k : ℕ, 0 < k → ∀ {Γ' : List (L_TAC0.Formula ℕ)} {ψ : L_TAC0.Formula ℕ},
          Derives tac0Spec (eqF (numeral k) zeroT :: Γ') [ψ] := by
        intro k hk Γ' ψ
        exact cut1_ps (weakL0_ps (andE2_ps (derives_numeral_lt (T := tac0Spec) hk)))
          (Derives.notL (Derives.permR (List.Perm.swap _ _ _) (Derives.weakR ψ
            (eqSymm1_ps (Derives.of_mem List.mem_cons_self List.mem_cons_self)))))
      have ha0_eq : Derives tac0Spec (eqF (varT 0) zeroT :: Γm)
          [eqF (numeral c'.val) zeroT ⊓ eqF y1' zeroT] := by
        let Γa0 : List (L_TAC0.Formula ℕ) := eqF (varT 0) zeroT :: Γm
        have hd0 : Derives tac0Spec Γa0 [eqF (div2T (varT 0)) zeroT] := weakL1_ps hdiv2_zero
        have h12 : Derives tac0Spec Γa0 [eqF (varT 1) zeroT ⊓ eqF (varT 2) zeroT] :=
          Derives.mp (andE2_ps (andE1_ps (Derives.weakL _ hbh_div))) hd0
        have h10 : Derives tac0Spec Γa0 [eqF (varT 1) zeroT] := andE1_ps h12
        have h20 : Derives tac0Spec Γa0 [eqF (varT 2) zeroT] := andE2_ps h12
        have hc0 : Derives tac0Spec Γa0 [eqF (numeral c.val) zeroT] :=
          Derives.eqTrans _ (varT 1) _ (eqSymm1_ps (Derives.weakL _ h1c_m)) h10
        have hmod0 : Derives tac0Spec Γa0 [eqF (mod2T (varT 0)) zeroT] := by
          have hmem_s0 : eqF (subT zeroT (varT 0)) zeroT ∈ basicAxiomList false := by
            simp [basicAxiomList_eq_axioms]
          have hs0 : Derives tac0Spec Γa0 [eqF (subT zeroT (twoMulT (div2T (varT 0)))) zeroT] :=
            basicAx_eq_ps hmem_s0 (fun | 0 => twoMulT (div2T (varT 0)) | k => varT k)
              (by simp only [subst_eqF, subT_eq_func, subst_b_ps, subst_z_ps]; rfl)
          exact Derives.eqTrans _ _ _
            (derives_bin_congr .sub _ _ _ _ (Derives.of_mem List.mem_cons_self List.mem_cons_self)
              (weakL0_ps (.eqRefl (T := tac0Spec) _))) hs0
        have hm0 : Derives tac0Spec Γa0 [eqF (numeral m.val) zeroT] :=
          Derives.eqTrans _ (mod2T (varT 0)) _
            (eqSymm1_ps (Derives.of_mem (List.mem_cons_of_mem _ List.mem_cons_self)
              List.mem_cons_self)) hmod0
        have hc_eq0 : c.val = 0 ∨ 0 < c.val := by omega
        rcases hc_eq0 with hc0v | hcpos
        · have hm_eq0 : m.val = 0 ∨ 0 < m.val := by omega
          rcases hm_eq0 with hm0v | hmpos
          · have hc'0 : c'.val = 0 := by simp [c', hc0v, hm0v]
            refine Derives.andR (cast_head_ps (by rw [hc'0]; rfl)
              (weakL0_ps (.eqRefl (T := tac0Spec) zeroT))) ?_
            have hmem_p0 : eqF (padT zeroT (varT 1)) zeroT ∈ basicAxiomList false := by
              simp [basicAxiomList_eq_axioms]
            have hp0 : Derives tac0Spec Γa0 [eqF (padT zeroT (numeral n)) zeroT] :=
              basicAx_eq_ps hmem_p0 (fun | 1 => numeral n | k => varT k)
                (by simp only [subst_eqF, padT_eq_func, subst_b_ps, subst_z_ps]; rfl)
            have hp2 : Derives tac0Spec Γa0 [eqF (padT (varT 2) (numeral n)) zeroT] :=
              Derives.eqTrans _ _ _
                (derives_bin_congr .pad _ _ _ _ h20 (weakL0_ps (.eqRefl (T := tac0Spec) _))) hp0
            exact Derives.eqTrans _ _ _
              (derives_add_congr _ _ _ _ hp2
                (cast_head_ps (by rw [hc0v]; rfl) (weakL0_ps (.eqRefl (T := tac0Spec) zeroT))))
              (weakL0_ps (derives_add_zero zeroT))
          · exact cut1_ps hm0 (hnum_ne0 m.val hmpos)
        · exact cut1_ps hc0 (hnum_ne0 c.val hcpos)
      refine Derives.andR (Derives.andR (Derives.andR (weakL0_ps hc'lt) ?_)
        (.impR _ _ ha0_eq)) ?_
      · refine em_cut_ps (eqF (varT 0) zeroT) ?_ ?_
        · have hy10 : Derives tac0Spec (eqF (varT 0) zeroT :: Γm) [eqF y1' zeroT] :=
            andE2_ps ha0_eq
          have hmem9 : eqF (lenT zeroT) zeroT ∈ basicAxiomList false := by
            simp [basicAxiomList_eq_axioms]
          have hly0 : Derives tac0Spec (eqF (varT 0) zeroT :: Γm) [eqF zeroT (lenT y1')] :=
            eqSymm1_ps (Derives.eqTrans _ _ _ (derives_unary_congr .len _ _ hy10)
              (basicAx_eq_ps hmem9 Term.var
                (by simp only [subst_eqF, lenT_eq_func, subst_u_ps, subst_z_ps]; rfl)))
          have hmem0 : leF zeroT (varT 0) ∈ basicAxiomList false := by
            simp [basicAxiomList_eq_axioms]
          have h0le : Derives tac0Spec (eqF (varT 0) zeroT :: Γm)
              [leF zeroT (natMulTerm d (lenT (varT 0)))] :=
            basicAx_eq_ps hmem0 (fun | 0 => natMulTerm d (lenT (varT 0)) | k => varT k)
              (by simp only [subst_leF, subst_z_ps]; rfl)
          have hsub : ∀ s : L_TAC0.Term ℕ,
              subst1 5 s (leF (varT 5) (natMulTerm d (lenT (varT 0)))) =
                leF s (natMulTerm d (lenT (varT 0))) := fun s => by
            change (leF _ _).subst _ = _; rw [subst_leF]
            have h5n : 5 ∉ (natMulTerm d (lenT (varT 0))).varFinset := fun h => by
              have := natMulTerm_varFinset d (lenT (varT 0)) h; simp at this
            rw [subst_notMem_ps h5n]; simp [Term.subst]
          exact eqRw1_ps 5 zeroT (lenT y1')
            (leF (varT 5) (natMulTerm d (lenT (varT 0)))) _ _ (hsub _) (hsub _) hly0 h0le
        · let Γnz : List (L_TAC0.Formula ℕ) := neF (varT 0) zeroT :: Γm
          have hmem26 : (neF (varT 0) zeroT).imp
              (eqF (lenT (varT 0)) (addT (lenT (div2T (varT 0))) oneT)) ∈
              basicAxiomList false := by simp [basicAxiomList_eq_axioms]
          have hlen_a : Derives tac0Spec Γnz
              [eqF (lenT (varT 0)) (addT (lenT (div2T (varT 0))) oneT)] :=
            Derives.mp (basicAx_eq_ps hmem26 Term.var (by
              change ((eqF _ _).subst _).not ⟹ (eqF _ _).subst _ = _
              simp only [subst_eqF, lenT_eq_func, div2T_eq_func, addT_eq_func, subst_u_ps,
                subst_b_ps, subst_z_ps,
                subst_o_ps]; rfl))
              (Derives.of_mem List.mem_cons_self List.mem_cons_self)
          have hdmul_eq : Derives tac0Spec Γnz
              [eqF (addT (natMulTerm d (lenT (div2T (varT 0)))) (numeral d))
                (natMulTerm d (lenT (varT 0)))] := by
            have hnm : Derives tac0Spec Γnz
                [eqF (natMulTerm d (lenT (varT 0)))
                  (natMulTerm d (addT (lenT (div2T (varT 0))) oneT))] := by
              clear * - hlen_a; induction d with
              | zero => exact weakL0_ps (.eqRefl (T := tac0Spec) zeroT)
              | succ k ihk => cases k with
                | zero => exact hlen_a
                | succ k => exact derives_add_congr _ _ _ _ ihk hlen_a
            exact eqSymm1_ps (Derives.eqTrans _ _ _ hnm
              (weakL0_ps (derives_natMulTerm_add_one d _)))
          refine em_cut_ps (eqF (varT 2) zeroT) ?_ ?_
          · let Γz2 : List (L_TAC0.Formula ℕ) := eqF (varT 2) zeroT :: Γnz
            have hmem_p0 : eqF (padT zeroT (varT 1)) zeroT ∈ basicAxiomList false := by
              simp [basicAxiomList_eq_axioms]
            have hy1c : Derives tac0Spec Γz2 [eqF y1' (numeral c.val)] :=
              Derives.eqTrans _ _ _
                (derives_add_congr _ _ _ _
                  (Derives.eqTrans _ _ _
                    (derives_bin_congr .pad _ _ _ _
                      (Derives.of_mem List.mem_cons_self List.mem_cons_self)
                      (weakL0_ps (.eqRefl (T := tac0Spec) _)))
                    (basicAx_eq_ps hmem_p0 (fun | 1 => numeral n | k => varT k)
                      (by simp only [subst_eqF, padT_eq_func, subst_b_ps, subst_z_ps]; rfl)))
                  (weakL0_ps (.eqRefl (T := tac0Spec) _)))
                (weakL0_ps (derives_zero_add (numeral c.val)))
            have hlc_le_d : Derives tac0Spec Γz2 [leF (lenT y1') (numeral d)] := by
              have hlen_y1 : Derives tac0Spec Γz2 [eqF (numeral (len c.val)) (lenT y1')] :=
                eqSymm1_ps (Derives.eqTrans _ _ _ (derives_unary_congr .len _ _ hy1c)
                  (weakL0_ps (derives_len_numeral c.val)))
              have hle_nc : Derives tac0Spec Γz2 [leF (numeral (len c.val)) (numeral d)] := by
                have hcd : len c.val ≤ d := len_mono c.isLt.le
                rcases eq_or_lt_of_le hcd with heq | hlt
                · exact cast_head_ps (by rw [heq]) (weakL0_ps (derives_leRefl (numeral d)))
                · exact weakL0_ps (andE1_ps (derives_numeral_lt (T := tac0Spec) hlt))
              have hsub : ∀ s : L_TAC0.Term ℕ,
                  subst1 5 s (leF (varT 5) (numeral d)) = leF s (numeral d) := fun s => by
                change (leF _ _).subst _ = _; rw [subst_leF, numeral_subst]; simp [Term.subst]
              exact eqRw1_ps 5 _ _ (leF (varT 5) (numeral d)) _ _ (hsub _) (hsub _) hlen_y1 hle_nc
            have hd_le_da : Derives tac0Spec Γz2
                [leF (numeral d) (natMulTerm d (lenT (varT 0)))] := by
              have hmem19 : leF (varT 0) (addT (varT 0) (varT 1)) ∈ basicAxiomList false := by
                simp [basicAxiomList_eq_axioms]
              have h19 : Derives tac0Spec Γz2
                  [leF (numeral d) (addT (numeral d) (natMulTerm d (lenT (div2T (varT 0)))))] :=
                basicAx_eq_ps hmem19
                  (fun | 0 => numeral d | 1 => natMulTerm d (lenT (div2T (varT 0))) | k => varT k)
                  (by simp only [subst_leF, addT_eq_func, subst_b_ps]; rfl)
              have hce : Derives tac0Spec Γz2
                  [eqF (addT (numeral d) (natMulTerm d (lenT (div2T (varT 0)))))
                    (natMulTerm d (lenT (varT 0)))] :=
                Derives.eqTrans _ _ _
                  (weakL0_ps (derives_add_comm (numeral d) _))
                  (Derives.weakL (eqF (varT 2) zeroT) hdmul_eq)
              have hsub : ∀ s : L_TAC0.Term ℕ,
                  subst1 5 s (leF (numeral d) (varT 5)) = leF (numeral d) s := fun s => by
                change (leF _ _).subst _ = _; rw [subst_leF, numeral_subst]; simp [Term.subst]
              exact eqRw1_ps 5 _ _ (leF (numeral d) (varT 5)) _ _ (hsub _) (hsub _) hce h19
            exact derives_leTrans _ _ _ hlc_le_d hd_le_da
          · let Γnz2 : List (L_TAC0.Formula ℕ) := neF (varT 2) zeroT :: Γnz
            have hmem_lpa : (ltF (varT 0) (padT oneT (varT 1)) ⊓ neF (varT 2) zeroT).imp
                (eqF (lenT (addT (padT (varT 2) (varT 1)) (varT 0)))
                  (addT (lenT (varT 2)) (lenT (varT 1)))) ∈ basicAxiomList false := by
              simp [basicAxiomList_eq_axioms]
            have hlpa : Derives tac0Spec Γnz2
                [eqF (lenT y1') (addT (lenT (varT 2)) (lenT (numeral n)))] :=
              Derives.mp (basicAx_eq_ps hmem_lpa
                (fun | 0 => numeral c.val | 1 => numeral n | 2 => varT 2 | k => varT k) (by
                  change (((leF _ _).subst _ ⊓ ((eqF _ _).subst _).not) ⊓
                    ((eqF _ _).subst _).not) ⟹ (eqF _ _).subst _ = _
                  simp only [subst_leF, subst_eqF, padT_eq_func, lenT_eq_func, addT_eq_func,
                    subst_b_ps, subst_u_ps,
                    subst_o_ps, subst_z_ps]; rfl))
                (Derives.andR (weakL0_ps (derives_lt_pad_one_self n c.val c.isLt))
                  (Derives.of_mem List.mem_cons_self List.mem_cons_self))
            have hly1_eq : Derives tac0Spec Γnz2
                [eqF (addT (lenT (varT 2)) (numeral d)) (lenT y1')] :=
              eqSymm1_ps (Derives.eqTrans _ _ _ hlpa
                (derives_add_congr _ _ _ _ (weakL0_ps (.eqRefl (T := tac0Spec) _))
                  (weakL0_ps (derives_len_numeral n))))
            have hl2_le : Derives tac0Spec Γnz2
                [leF (lenT (varT 2)) (natMulTerm d (lenT (div2T (varT 0))))] :=
              andE2_ps (andE1_ps (andE1_ps (Derives.weakL _ (Derives.weakL _ hbh_div))))
            have hsum_le : Derives tac0Spec Γnz2
                [leF (addT (lenT (varT 2)) (numeral d))
                  (addT (natMulTerm d (lenT (div2T (varT 0)))) (numeral d))] :=
              derives_add_le_add _ _ _ _ hl2_le (weakL0_ps (derives_leRefl _))
            have hsub1 : ∀ s : L_TAC0.Term ℕ,
                subst1 5 s (leF (varT 5)
                  (addT (natMulTerm d (lenT (div2T (varT 0)))) (numeral d))) =
                  leF s (addT (natMulTerm d (lenT (div2T (varT 0)))) (numeral d)) := fun s => by
              change (leF _ _).subst _ = _; rw [subst_leF]
              have h5n : 5 ∉ (addT (natMulTerm d (lenT (div2T (varT 0))))
                  (numeral d)).varFinset := by
                intro h; simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ,
                  true_and] at h
                obtain ⟨k, hk⟩ := h; fin_cases k
                · have := natMulTerm_varFinset d _ hk; simp at this
                · simp [numeral_varFinset] at hk
              rw [subst_notMem_ps h5n]; simp [Term.subst]
            have hstep1 : Derives tac0Spec Γnz2
                [leF (lenT y1') (addT (natMulTerm d (lenT (div2T (varT 0)))) (numeral d))] :=
              eqRw1_ps 5 _ _ (leF (varT 5)
                (addT (natMulTerm d (lenT (div2T (varT 0)))) (numeral d))) _ _
                (hsub1 _) (hsub1 _) hly1_eq hsum_le
            have hsub2 : ∀ s : L_TAC0.Term ℕ,
                subst1 5 s (leF (lenT y1') (varT 5)) = leF (lenT y1') s := fun s => by
              change (leF _ _).subst _ = _
              simp only [subst_leF, y1', lenT_eq_func, addT_eq_func, padT_eq_func, subst_u_ps,
                subst_b_ps, numeral_subst]
              simp [Term.subst]
            exact eqRw1_ps 5 _ _ (leF (lenT y1') (varT 5)) _ _ (hsub2 _) (hsub2 _)
              (Derives.weakL _ hdmul_eq) hstep1
      · refine .impR _ _ ?_
        let Γnz : List (L_TAC0.Formula ℕ) := neF (varT 0) zeroT :: Γm
        have hmem26 : (neF (varT 0) zeroT).imp
            (eqF (lenT (varT 0)) (addT (lenT (div2T (varT 0))) oneT)) ∈
            basicAxiomList false := by simp [basicAxiomList_eq_axioms]
        have hlen_a : Derives tac0Spec Γnz
            [eqF (lenT (varT 0)) (addT (lenT (div2T (varT 0))) oneT)] :=
          Derives.mp (basicAx_eq_ps hmem26 Term.var (by
            change ((eqF _ _).subst _).not ⟹ (eqF _ _).subst _ = _
            simp only [subst_eqF, lenT_eq_func, div2T_eq_func, addT_eq_func, subst_u_ps, subst_b_ps,
              subst_z_ps,
              subst_o_ps]; rfl))
            (Derives.of_mem List.mem_cons_self List.mem_cons_self)
        have hlen_sub1 : Derives tac0Spec Γnz
            [eqF (subT (lenT (varT 0)) oneT) (lenT (div2T (varT 0)))] := by
          have hmem_as : eqF (subT (addT (varT 0) (varT 1)) (varT 1)) (varT 0) ∈
              basicAxiomList false := by simp [basicAxiomList_eq_axioms]
          have has : Derives tac0Spec Γnz
              [eqF (subT (addT (lenT (div2T (varT 0))) oneT) oneT) (lenT (div2T (varT 0)))] :=
            basicAx_eq_ps hmem_as (fun | 0 => lenT (div2T (varT 0)) | 1 => oneT | k => varT k)
              (by simp only [subst_eqF, subT_eq_func, addT_eq_func, subst_b_ps]; rfl)
          exact Derives.eqTrans _ _ _
            (derives_bin_congr .sub _ _ _ _ hlen_a (weakL0_ps (.eqRefl (T := tac0Spec) oneT))) has
        have hslot_rw : ∀ {Γ₀ : List (L_TAC0.Formula ℕ)} (j₁ j₂ : L_TAC0.Term ℕ) (c0 : Fin n),
            Derives tac0Spec Γ₀ [eqF j₁ j₂] → Derives tac0Spec Γ₀ [slotIs n y1' j₁ c0] →
            Derives tac0Spec Γ₀ [slotIs n y1' j₂ c0] := by
          intro Γ₀ j₁ j₂ c0 hj hs
          refine derives_finAndR fun r => ?_
          have hr0 := cut1_ps hs (weakL1_ps (derives_finAndL_mem r))
          have hnm : Derives tac0Spec Γ₀ [eqF (natMulTerm d j₁) (natMulTerm d j₂)] := by
            clear hr0 hs; induction d with
            | zero => exact weakL0_ps (.eqRefl (T := tac0Spec) zeroT)
            | succ k ihk => cases k with
              | zero => exact hj
              | succ k => exact derives_add_congr _ _ _ _ ihk hj
          have hidx := derives_add_congr _ _ _ _ hnm
            (weakL0_ps (.eqRefl (T := tac0Spec) (numeral r.val)))
          have hsym := eqSymm1_ps hidx
          have hm := derives_bin_congr .msp _ _ _ _ (weakL0_ps (.eqRefl (T := tac0Spec) y1')) hsym
          have hd := derives_unary_congr .div2 _ _ hm
          have hbit := derives_bin_congr .sub _ _ _ _ hm (derives_add_congr _ _ _ _ hd hd)
          exact Derives.eqTrans _ _ _ hbit hr0
        have hlast_conj : Derives tac0Spec Γnz
            [finOr n (fun cLast => slotIs n y1' zeroT cLast ⊓
              ((eqF (mod2T (varT 0)) zeroT ⊓ eqF (numeral c'.val) (numeral cLast.val)) ⊔
               (eqF (mod2T (varT 0)) oneT ⊓
                 eqF (numeral c'.val) (numeral ((cLast.val + 1) % n)))))] := by
          refine Derives.finOrR c (Derives.andR
            (weakL0_ps (derives_slotIs_pad_add_zero (varT 2) c)) ?_)
          fin_cases m
          · have hc'eq : c'.val = c.val := by simp [c', Nat.mod_eq_of_lt c.isLt]
            exact Derives.orR1 (Derives.andR
              (Derives.of_mem (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self)
              (cast_head_ps (by rw [hc'eq]) (weakL0_ps (.eqRefl (T := tac0Spec) (numeral c.val)))))
          · exact Derives.orR2 (Derives.andR
              (Derives.of_mem (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self)
              (weakL0_ps (.eqRefl (T := tac0Spec) _)))
        have h3_not_Γnz : ∀ φ ∈ Γnz, 3 ∉ φ.freeVarFinset := fun φ hφ hm => by
          rcases List.mem_cons.mp hφ with rfl | hφ
          · have h := fv_eq_ps _ _ (by simpa [BoundedFormula.freeVarFinset] using hm); simp at h
          · rcases List.mem_cons.mp hφ with rfl | hφ
            · rcases Finset.mem_union.mp (fv_eq_ps _ _ hm) with h | h
              · simp at h
              · change 3 ∈ (numeral (b := false) m.val).varFinset at h
                rw [numeral_varFinset (b := false)] at h; exact Finset.notMem_empty 3 h
            · rcases List.mem_cons.mp hφ with rfl | hφ
              · rcases Finset.mem_union.mp (fv_eq_ps _ _ hm) with h | h
                · simp at h
                · change 3 ∈ (numeral (b := false) c.val).varFinset at h
                  rw [numeral_varFinset (b := false)] at h; exact Finset.notMem_empty 3 h
              · rcases List.mem_cons.mp hφ with rfl | hφ
                · change 3 ∈ ((leF (varT 1) (numeral n)).imp
                    (neF (varT 1) (numeral n)).not).not.freeVarFinset at hm
                  simp only [BoundedFormula.freeVarFinset, Finset.union_empty,
                    Finset.mem_union] at hm
                  rcases hm with hle | hne
                  · rcases Finset.mem_union.mp (fv_le_ps _ _ hle) with h | h
                    · simp at h
                    · change 3 ∈ (numeral (b := false) n).varFinset at h
                      rw [numeral_varFinset (b := false)] at h; exact Finset.notMem_empty 3 h
                  · rcases Finset.mem_union.mp (fv_eq_ps _ _ hne) with h | h
                    · simp at h
                    · change 3 ∈ (numeral (b := false) n).varFinset at h
                      rw [numeral_varFinset (b := false)] at h; exact Finset.notMem_empty 3 h
                · rw [List.mem_singleton.mp hφ] at hm
                  have := BHist_div2_freeVarFinset hn hm; omega
        have hself3_fn :
            (fun y => if y = 3 then (varT 3 : L_TAC0.Term ℕ) else varT y) = Term.var := by
          funext y; by_cases hy : y = 3 <;> simp [hy]
        have hself3 : ∀ φ : L_TAC0.Formula ℕ, subst1 3 (varT 3) φ = φ := fun φ => by
          change φ.subst _ = _; rw [hself3_fn, formula_subst_var]
        refine em_cut_ps (eqF (div2T (varT 0)) zeroT) ?_ ?_
        · let Γd0 : List (L_TAC0.Formula ℕ) := eqF (div2T (varT 0)) zeroT :: Γnz
          have h12 : Derives tac0Spec Γd0 [eqF (varT 1) zeroT ⊓ eqF (varT 2) zeroT] :=
            Derives.mp (andE2_ps (andE1_ps (Derives.weakL _ (Derives.weakL _ hbh_div))))
              (Derives.of_mem List.mem_cons_self List.mem_cons_self)
          have h10 : Derives tac0Spec Γd0 [eqF (varT 1) zeroT] := andE1_ps h12
          have hc0 : Derives tac0Spec Γd0 [eqF (numeral c.val) zeroT] :=
            Derives.eqTrans _ (varT 1) _ (eqSymm1_ps (Derives.weakL _ (Derives.weakL _ h1c_m))) h10
          have hc_eq0 : c.val = 0 ∨ 0 < c.val := by omega
          rcases hc_eq0 with hc0v | hcpos
          · have hmem9 : eqF (lenT zeroT) zeroT ∈ basicAxiomList false := by
              simp [basicAxiomList_eq_axioms]
            have hld0 : Derives tac0Spec Γd0 [eqF (lenT (div2T (varT 0))) zeroT] :=
              Derives.eqTrans _ _ _
                (derives_unary_congr .len _ _
                  (Derives.of_mem List.mem_cons_self List.mem_cons_self))
                (basicAx_eq_ps hmem9 Term.var
                  (by simp only [subst_eqF, lenT_eq_func, subst_u_ps, subst_z_ps]; rfl))
            have hsub0 : Derives tac0Spec Γd0 [eqF zeroT (subT (lenT (varT 0)) oneT)] :=
              eqSymm1_ps (Derives.eqTrans _ _ _ (Derives.weakL _ hlen_sub1) hld0)
            have hlen1 : Derives tac0Spec Γd0 [eqF (lenT (varT 0)) oneT] :=
              Derives.eqTrans _ _ _ (Derives.weakL _ hlen_a)
                (Derives.eqTrans _ _ _
                  (derives_add_congr _ _ _ _ hld0 (weakL0_ps (.eqRefl (T := tac0Spec) oneT)))
                  (weakL0_ps (derives_zero_add oneT)))
            refine Derives.andR (Derives.andR ?_ (Derives.weakL _ hlast_conj)) ?_
            · have hcfin : c = ⟨0, by omega⟩ := Fin.ext hc0v
              exact hslot_rw zeroT (subT (lenT (varT 0)) oneT) ⟨0, by omega⟩ hsub0
                (cast_head_ps (congrArg (slotIs n y1' zeroT) hcfin)
                  (weakL0_ps (derives_slotIs_pad_add_zero (varT 2) c)))
            · refine .allR 3 3 _ (fun φ hφ hm => by
                rcases List.mem_cons.mp hφ with rfl | hmem
                · have h := fv_eq_ps _ _ hm; simp at h
                · exact h3_not_Γnz φ hmem hm)
                (fun _ h => nomatch h) (not_mem_freeVarFinset_allVar _ _) ?_
              refine cast_head_ps (hself3 _).symm ?_
              refine .impR _ _ (.impR _ _ (.impR _ _ ?_))
              let Γv : List (L_TAC0.Formula ℕ) := neF (varT 3) zeroT ::
                neF (varT 3) (lenT (varT 0)) :: leF (varT 3) (lenT (varT 0)) :: Γd0
              have h3lt1 : Derives tac0Spec Γv [ltF (varT 3) oneT] := by
                have hsub : ∀ s : L_TAC0.Term ℕ,
                    subst1 5 s (ltF (varT 3) (varT 5)) = ltF (varT 3) s := fun s => by
                  change (leF _ _).subst _ ⊓ ((eqF _ _).subst _).not = _
                  rw [subst_leF, subst_eqF]; simp [Term.subst]
                exact eqRw1_ps 5 (lenT (varT 0)) oneT (ltF (varT 3) (varT 5)) _ _
                  (hsub _) (hsub _) (Derives.weakL _ (Derives.weakL _ (Derives.weakL _ hlen1)))
                  (Derives.andR
                    (Derives.of_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      List.mem_cons_self)) List.mem_cons_self)
                    (Derives.of_mem (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self))
              have h3eq0 : Derives tac0Spec Γv [eqF (varT 3) zeroT] :=
                cut1_ps (cut1_ps h3lt1 (weakL1_ps (derives_lt_numeral_finOr (T := tac0Spec) 1
                  (varT 3))))
                  (Derives.orL (Derives.botL_gen List.mem_cons_self)
                    (Derives.of_mem List.mem_cons_self List.mem_cons_self))
              exact cut1_ps (Derives.of_mem List.mem_cons_self List.mem_cons_self)
                (Derives.notL (Derives.permR (List.Perm.swap _ _ _) (Derives.weakR _ h3eq0)))
          · exact cut1_ps hc0 (hnum_ne0 c.val hcpos)
        · let Γdnz : List (L_TAC0.Formula ℕ) := neF (div2T (varT 0)) zeroT :: Γnz
          have hdiv_nz : Derives tac0Spec Γdnz
              [slotIs n (varT 2) (subT (lenT (div2T (varT 0))) oneT) ⟨0, by omega⟩ ⊓
               finOr n (fun cLast => slotIs n (varT 2) zeroT cLast ⊓
                 ((eqF (mod2T (div2T (varT 0))) zeroT ⊓ eqF (varT 1) (numeral cLast.val)) ⊔
                  (eqF (mod2T (div2T (varT 0))) oneT ⊓
                    eqF (varT 1) (numeral ((cLast.val + 1) % n))))) ⊓
               bdAllLt 3 (lenT (div2T (varT 0)))
                 ((neF (varT 3) zeroT).imp
                   (finOr n fun cPrev => finOr n fun cNext =>
                     slotIs n (varT 2) (varT 3) cPrev ⊓
                       slotIs n (varT 2) (subT (varT 3) oneT) cNext ⊓
                       ((eqF (mod2T (mspT (div2T (varT 0)) (varT 3))) zeroT ⊓
                           eqF (numeral cNext.val) (numeral cPrev.val)) ⊔
                        (eqF (mod2T (mspT (div2T (varT 0)) (varT 3))) oneT ⊓
                           eqF (numeral cNext.val) (numeral ((cPrev.val + 1) % n))))))] :=
            Derives.mp (andE2_ps (Derives.weakL _ (Derives.weakL _ hbh_div)))
              (Derives.of_mem List.mem_cons_self List.mem_cons_self)
          have hld_sa : Derives tac0Spec Γdnz
              [eqF (addT (subT (lenT (div2T (varT 0))) oneT) oneT)
                (subT (lenT (varT 0)) oneT)] := by
            have h26d : Derives tac0Spec Γdnz
                [eqF (lenT (div2T (varT 0))) (addT (lenT (div2T (div2T (varT 0)))) oneT)] :=
              Derives.mp (basicAx_eq_ps hmem26 (fun | 0 => div2T (varT 0) | k => varT k) (by
                change ((eqF _ _).subst _).not ⟹ (eqF _ _).subst _ = _
                simp only [subst_eqF, lenT_eq_func, div2T_eq_func, addT_eq_func, subst_u_ps,
                  subst_b_ps, subst_z_ps,
                  subst_o_ps]; rfl))
                (Derives.of_mem List.mem_cons_self List.mem_cons_self)
            have h1le : Derives tac0Spec Γdnz [leF oneT (lenT (div2T (varT 0)))] := by
              have hmem19 : leF (varT 0) (addT (varT 0) (varT 1)) ∈ basicAxiomList false := by
                simp [basicAxiomList_eq_axioms]
              have h19 : Derives tac0Spec Γdnz
                  [leF oneT (addT oneT (lenT (div2T (div2T (varT 0)))))] :=
                basicAx_eq_ps hmem19
                  (fun | 0 => oneT | 1 => lenT (div2T (div2T (varT 0))) | k => varT k)
                  (by simp only [subst_leF, addT_eq_func, subst_b_ps]; rfl)
              have hcomm := Derives.eqTrans _ _ _
                (weakL0_ps (derives_add_comm oneT _)) (eqSymm1_ps h26d)
              have hsub : ∀ s : L_TAC0.Term ℕ, subst1 5 s (leF oneT (varT 5)) = leF oneT s := by
                intro s; change (leF _ _).subst _ = _; simp only [subst_leF, subst_o_ps]
                simp [Term.subst]
              exact eqRw1_ps 5 _ _ (leF oneT (varT 5)) _ _ (hsub _) (hsub _) hcomm h19
            have hmem_sa : (leF (varT 1) (varT 0)).imp
                (eqF (addT (subT (varT 0) (varT 1)) (varT 1)) (varT 0)) ∈
                basicAxiomList false := by simp [basicAxiomList_eq_axioms]
            have hsa : Derives tac0Spec Γdnz
                [eqF (addT (subT (lenT (div2T (varT 0))) oneT) oneT) (lenT (div2T (varT 0)))] :=
              Derives.mp (basicAx_eq_ps hmem_sa
                (fun | 0 => lenT (div2T (varT 0)) | 1 => oneT | k => varT k) (by
                  change (leF _ _).subst _ ⟹ (eqF _ _).subst _ = _
                  simp only [subst_leF, subst_eqF, addT_eq_func, subT_eq_func,
                    subst_b_ps]; rfl)) h1le
            exact Derives.eqTrans _ _ _ hsa (eqSymm1_ps (Derives.weakL _ hlen_sub1))
          refine Derives.andR (Derives.andR ?_ (Derives.weakL _ hlast_conj)) ?_
          · have htop0 : Derives tac0Spec Γdnz
                [slotIs n (varT 2) (subT (lenT (div2T (varT 0))) oneT) ⟨0, by omega⟩] :=
              andE1_ps (andE1_ps hdiv_nz)
            have htop1 := cut1_ps htop0
              (weakL1_ps (derives_slotIs_pad_add_succ (varT 2) (subT (lenT (div2T (varT 0))) oneT)
                c ⟨0, by omega⟩))
            exact hslot_rw _ _ ⟨0, by omega⟩ hld_sa htop1
          · refine .allR 3 3 _ (fun φ hφ hm => by
              rcases List.mem_cons.mp hφ with rfl | hmem
              · change 3 ∈ (eqF (div2T (varT 0)) zeroT).not.freeVarFinset at hm
                have h := fv_eq_ps (div2T (varT 0)) zeroT
                  (by simpa [BoundedFormula.freeVarFinset, BoundedFormula.not] using hm)
                simp at h
              · exact h3_not_Γnz φ hmem hm)
              (fun _ h => nomatch h) (not_mem_freeVarFinset_allVar _ _) ?_
            refine cast_head_ps (hself3 _).symm ?_
            refine .impR _ _ (.impR _ _ (.impR _ _ ?_))
            let Γj : List (L_TAC0.Formula ℕ) := neF (varT 3) zeroT ::
              neF (varT 3) (lenT (varT 0)) :: leF (varT 3) (lenT (varT 0)) :: Γdnz
            have h3_sa : Derives tac0Spec Γj [eqF (addT (subT (varT 3) oneT) oneT) (varT 3)] :=
              derives_sub_one_add_one (varT 3)
                (Derives.of_mem List.mem_cons_self List.mem_cons_self)
            have h3m1_lt_la : Derives tac0Spec Γj [ltF (subT (varT 3) oneT) (lenT (varT 0))] := by
              have hmem_sl : leF (subT (varT 0) (varT 1)) (varT 0) ∈ basicAxiomList false := by
                simp [basicAxiomList_eq_axioms]
              have hle1 : Derives tac0Spec Γj [leF (subT (varT 3) oneT) (varT 3)] :=
                basicAx_eq_ps hmem_sl (fun | 0 => varT 3 | 1 => oneT | k => varT k)
                  (by simp only [subst_leF, subT_eq_func, subst_b_ps]; rfl)
              have hle_la := derives_leTrans _ (varT 3) _ hle1
                (Derives.of_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
                  List.mem_cons_self)
              have hne_la : Derives tac0Spec Γj [neF (subT (varT 3) oneT) (lenT (varT 0))] := by
                refine Derives.notR ?_
                have hmem4 : (leF (varT 0) (varT 1) ⊓ neF (varT 0) (varT 1)).iff
                    (leF (addT (varT 0) oneT) (varT 1)) ∈ basicAxiomList false := by
                  simp [basicAxiomList_eq_axioms]
                have hla1_eq3 : Derives tac0Spec
                    (eqF (subT (varT 3) oneT) (lenT (varT 0)) :: Γj)
                    [eqF (addT (lenT (varT 0)) oneT) (varT 3)] :=
                  Derives.eqTrans _ _ _
                    (derives_add_congr _ _ _ _
                      (eqSymm1_ps (Derives.of_mem List.mem_cons_self List.mem_cons_self))
                      (weakL0_ps (.eqRefl (T := tac0Spec) oneT)))
                    (Derives.weakL _ h3_sa)
                have hla1_le : Derives tac0Spec (eqF (subT (varT 3) oneT) (lenT (varT 0)) :: Γj)
                    [leF (addT (lenT (varT 0)) oneT) (lenT (varT 0))] := by
                  have hsub : ∀ s : L_TAC0.Term ℕ,
                      subst1 5 s (leF (varT 5) (lenT (varT 0))) =
                        leF s (lenT (varT 0)) := fun s => by
                    change (leF _ _).subst _ = _; simp only [subst_leF, lenT_eq_func, subst_u_ps]
                    simp [Term.subst]
                  exact eqRw1_ps 5 (varT 3) (addT (lenT (varT 0)) oneT)
                    (leF (varT 5) (lenT (varT 0))) _ _ (hsub _) (hsub _)
                    (eqSymm1_ps hla1_eq3)
                    (Derives.of_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ List.mem_cons_self))) List.mem_cons_self)
                have hlt_self : Derives tac0Spec (eqF (subT (varT 3) oneT) (lenT (varT 0)) :: Γj)
                    [ltF (lenT (varT 0)) (lenT (varT 0))] :=
                  iffMP2_ps (basicAx_eq_ps hmem4
                    (fun | 0 => lenT (varT 0) | 1 => lenT (varT 0) | k => varT k) (by
                      change (((leF _ _).subst _ ⊓ ((eqF _ _).subst _).not) ⟹ (leF _ _).subst _) ⊓
                        ((leF _ _).subst _ ⟹ ((leF _ _).subst _ ⊓ ((eqF _ _).subst _).not)) = _
                      simp only [subst_leF, subst_eqF, addT_eq_func, subst_b_ps,
                        subst_o_ps]; rfl)) hla1_le
                exact Derives.cut (neF (lenT (varT 0)) (lenT (varT 0))) (andE2_ps hlt_self)
                  (Derives.notL (weakL0_ps (.eqRefl (T := tac0Spec) _)))
              exact Derives.andR hle_la hne_la
            have hmsp_shift : Derives tac0Spec Γj
                [eqF (mspT (varT 0) (varT 3)) (mspT (div2T (varT 0)) (subT (varT 3) oneT))] := by
              have hinst := Derives.subst1 (T := tac0Spec) 3 (subT (varT 3) oneT)
                derives_msp_succ_eq_div2
              have hsubL : subst1 3 (subT (b := false) (varT 3) oneT)
                  (ltF (varT 3) (lenT (varT 0))) =
                  ltF (subT (varT 3) oneT) (lenT (varT 0)) := by
                change (leF _ _).subst _ ⊓ ((eqF _ _).subst _).not = _
                simp only [subst_leF, subst_eqF, lenT_eq_func, subst_u_ps]; simp [Term.subst]
              have hsubR : subst1 3 (subT (b := false) (varT 3) oneT)
                  (eqF (mspT (varT 0) (addT (varT 3) oneT)) (mspT (div2T (varT 0)) (varT 3))) =
                  eqF (mspT (varT 0) (addT (subT (varT 3) oneT) oneT))
                    (mspT (div2T (varT 0)) (subT (varT 3) oneT)) := by
                change (eqF _ _).subst _ = _
                simp only [subst_eqF, mspT_eq_func, div2T_eq_func, addT_eq_func, subst_b_ps,
                  subst_u_ps, subst_o_ps]
                simp [Term.subst]
              have hL' : List.map (subst1 3 (subT (varT 3) oneT))
                  ([ltF (varT 3) (lenT (varT 0))] : List ((tacLang tac0Spec.hasCmod).Formula ℕ)) =
                  [ltF (subT (varT 3) oneT) (lenT (varT 0))] :=
                congrArg (fun x : L_TAC0.Formula ℕ => [x]) hsubL
              have hR' : List.map (subst1 3 (subT (varT 3) oneT))
                  ([eqF (mspT (varT 0) (addT (varT 3) oneT)) (mspT (div2T (varT 0)) (varT 3))] :
                    List ((tacLang tac0Spec.hasCmod).Formula ℕ)) =
                  [eqF (mspT (varT 0) (addT (subT (varT 3) oneT) oneT))
                    (mspT (div2T (varT 0)) (subT (varT 3) oneT))] :=
                congrArg (fun x : L_TAC0.Formula ℕ => [x]) hsubR
              have hinst' : Derives tac0Spec [ltF (subT (varT 3) oneT) (lenT (varT 0))]
                  [eqF (mspT (varT 0) (addT (subT (varT 3) oneT) oneT))
                    (mspT (div2T (varT 0)) (subT (varT 3) oneT))] := hL' ▸ hR' ▸ hinst
              have h1 := cut1_ps h3m1_lt_la (weakL1_ps hinst')
              exact Derives.eqTrans _ _ _
                (derives_bin_congr .msp _ _ _ _ (weakL0_ps (.eqRefl (T := tac0Spec) _))
                  (eqSymm1_ps h3_sa)) h1
            have hmod_shift : Derives tac0Spec Γj
                [eqF (mod2T (mspT (varT 0) (varT 3)))
                  (mod2T (mspT (div2T (varT 0)) (subT (varT 3) oneT)))] := by
              have hd := derives_unary_congr .div2 _ _ hmsp_shift
              exact derives_bin_congr .sub _ _ _ _ hmsp_shift (derives_add_congr _ _ _ _ hd hd)
            refine em_cut_ps (eqF (subT (varT 3) oneT) zeroT) ?_ ?_
            · let Γj1 : List (L_TAC0.Formula ℕ) := eqF (subT (varT 3) oneT) zeroT :: Γj
              have h3eq1 : Derives tac0Spec Γj1 [eqF oneT (varT 3)] :=
                Derives.eqTrans _ _ _
                  (weakL0_ps (eqSymm1_ps (derives_zero_add oneT)))
                  (Derives.eqTrans _ _ _
                    (derives_add_congr _ _ _ _
                      (eqSymm1_ps (Derives.of_mem List.mem_cons_self List.mem_cons_self))
                      (weakL0_ps (.eqRefl (T := tac0Spec) oneT)))
                    (Derives.weakL _ h3_sa))
              have h3m1_0 : Derives tac0Spec Γj1 [eqF zeroT (subT (varT 3) oneT)] :=
                eqSymm1_ps (Derives.of_mem List.mem_cons_self List.mem_cons_self)
              have hmem30 : eqF (mspT (varT 0) zeroT) (varT 0) ∈ basicAxiomList false := by
                simp [basicAxiomList_eq_axioms]
              have hmsp0 : Derives tac0Spec Γj1
                  [eqF (mspT (varT 0) (varT 3)) (div2T (varT 0))] :=
                Derives.eqTrans _ _ _ (Derives.weakL _ hmsp_shift)
                  (Derives.eqTrans _ _ _
                    (derives_bin_congr .msp _ _ _ _ (weakL0_ps (.eqRefl (T := tac0Spec) _))
                      (Derives.of_mem List.mem_cons_self List.mem_cons_self))
                    (basicAx_eq_ps hmem30 (fun | 0 => div2T (varT 0) | k => varT k)
                      (by simp only [subst_eqF, mspT_eq_func, subst_b_ps, subst_z_ps]; rfl)))
              have hmod_eq : Derives tac0Spec Γj1
                  [eqF (mod2T (mspT (varT 0) (varT 3))) (mod2T (div2T (varT 0)))] := by
                have hd := derives_unary_congr .div2 _ _ hmsp0
                exact derives_bin_congr .sub _ _ _ _ hmsp0 (derives_add_congr _ _ _ _ hd hd)
              have hlast_div : Derives tac0Spec Γj1
                  [finOr n (fun cLast => slotIs n (varT 2) zeroT cLast ⊓
                    ((eqF (mod2T (div2T (varT 0))) zeroT ⊓ eqF (varT 1) (numeral cLast.val)) ⊔
                     (eqF (mod2T (div2T (varT 0))) oneT ⊓
                       eqF (varT 1) (numeral ((cLast.val + 1) % n)))))] :=
                andE2_ps (andE1_ps (Derives.weakL _ (Derives.weakL _ (Derives.weakL _
                  (Derives.weakL _ hdiv_nz)))))
              refine cut1_ps hlast_div (Derives.finOrL fun cLast => ?_)
              refine Derives.finOrR cLast (Derives.finOrR c (Derives.andL ?_))
              refine Derives.andR (Derives.andR ?_ ?_) ?_
              · exact hslot_rw (addT zeroT oneT) (varT 3) cLast
                  (Derives.eqTrans _ oneT _ (weakL0_ps (derives_zero_add oneT))
                    (Derives.weakL _ (Derives.weakL _ h3eq1)))
                  (cut1_ps (Derives.of_mem List.mem_cons_self List.mem_cons_self)
                    (weakL1_ps (derives_slotIs_pad_add_succ (varT 2) zeroT c cLast)))
              · exact hslot_rw zeroT (subT (varT 3) oneT) c
                  (Derives.weakL _ (Derives.weakL _ h3m1_0))
                  (weakL0_ps (derives_slotIs_pad_add_zero (varT 2) c))
              · have h1c_in : Derives tac0Spec
                    (slotIs n (varT 2) zeroT cLast ::
                      ((eqF (mod2T (div2T (varT 0))) zeroT ⊓ eqF (varT 1) (numeral cLast.val)) ⊔
                       (eqF (mod2T (div2T (varT 0))) oneT ⊓
                         eqF (varT 1) (numeral ((cLast.val + 1) % n)))) :: Γj1)
                    [eqF (varT 1) (numeral c.val)] :=
                  Derives.weakL _ (Derives.weakL _ (Derives.weakL _ (Derives.weakL _
                    (Derives.weakL _ (Derives.weakL _ (Derives.weakL _ (Derives.weakL _ h1c_m)))))))
                refine cut1_ps (Derives.of_mem (List.mem_cons_of_mem _ List.mem_cons_self)
                  List.mem_cons_self)
                  (Derives.orL (Derives.andL (Derives.orR1 (Derives.andR
                    (Derives.eqTrans _ _ _ (Derives.weakL _ (Derives.weakL _ (Derives.weakL _
                      (Derives.weakL _ hmod_eq))))
                      (Derives.of_mem List.mem_cons_self List.mem_cons_self))
                    (Derives.eqTrans _ (varT 1) _
                      (eqSymm1_ps (Derives.weakL _ (Derives.weakL _ h1c_in)))
                      (Derives.of_mem (List.mem_cons_of_mem _ List.mem_cons_self)
                        List.mem_cons_self)))))
                  (Derives.andL (Derives.orR2 (Derives.andR
                    (Derives.eqTrans _ _ _ (Derives.weakL _ (Derives.weakL _ (Derives.weakL _
                      (Derives.weakL _ hmod_eq))))
                      (Derives.of_mem List.mem_cons_self List.mem_cons_self))
                    (Derives.eqTrans _ (varT 1) _
                      (eqSymm1_ps (Derives.weakL _ (Derives.weakL _ h1c_in)))
                      (Derives.of_mem (List.mem_cons_of_mem _ List.mem_cons_self)
                        List.mem_cons_self))))))
            · let Γj2 : List (L_TAC0.Formula ℕ) := neF (subT (varT 3) oneT) zeroT :: Γj
              have h3m1_lt_ld : Derives tac0Spec Γj2
                  [ltF (subT (varT 3) oneT) (lenT (div2T (varT 0)))] := by
                have hmem4 : (leF (varT 0) (varT 1) ⊓ neF (varT 0) (varT 1)).iff
                    (leF (addT (varT 0) oneT) (varT 1)) ∈ basicAxiomList false := by
                  simp [basicAxiomList_eq_axioms]
                have hmem25 : (leF (addT (varT 0) (varT 1)) (addT (varT 0) (varT 2))).iff
                    (leF (varT 1) (varT 2)) ∈ basicAxiomList false := by
                      simp [basicAxiomList_eq_axioms]
                have h31_le_la : Derives tac0Spec Γj2
                    [leF (addT (varT 3) oneT) (lenT (varT 0))] :=
                  iffMP1_ps (basicAx_eq_ps hmem4
                    (fun | 0 => varT 3 | 1 => lenT (varT 0) | k => varT k)
                    (by change (((leF _ _).subst _ ⊓ ((eqF _ _).subst _).not) ⟹ (leF _ _).subst _) ⊓
                          ((leF _ _).subst _ ⟹ ((leF _ _).subst _ ⊓ ((eqF _ _).subst _).not)) = _
                        simp only [subst_leF, subst_eqF, addT_eq_func, subst_b_ps,
                          subst_o_ps]; rfl))
                    (Derives.andR
                      (Derives.of_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                        (List.mem_cons_of_mem _ List.mem_cons_self))) List.mem_cons_self)
                      (Derives.of_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                        List.mem_cons_self)) List.mem_cons_self))
                have h31_le_ld1 : Derives tac0Spec Γj2
                    [leF (addT (varT 3) oneT) (addT (lenT (div2T (varT 0))) oneT)] := by
                  have hsub : ∀ s : L_TAC0.Term ℕ,
                      subst1 5 s (leF (addT (varT 3) oneT) (varT 5)) =
                        leF (addT (varT 3) oneT) s := fun s => by
                    change (leF _ _).subst _ = _
                    simp only [subst_leF, addT_eq_func, subst_b_ps, subst_o_ps]; simp [Term.subst]
                  exact eqRw1_ps 5 _ _ (leF (addT (varT 3) oneT) (varT 5)) _ _ (hsub _) (hsub _)
                    (Derives.weakL _ (Derives.weakL _ (Derives.weakL _ (Derives.weakL _
                      (Derives.weakL _ hlen_a))))) h31_le_la
                have h13_le_1ld : Derives tac0Spec Γj2
                    [leF (addT oneT (varT 3)) (addT oneT (lenT (div2T (varT 0))))] := by
                  have hsub1 : ∀ s : L_TAC0.Term ℕ,
                      subst1 5 s (leF (varT 5) (addT (lenT (div2T (varT 0))) oneT)) =
                        leF s (addT (lenT (div2T (varT 0))) oneT) := fun s => by
                    change (leF _ _).subst _ = _
                    simp only [subst_leF, addT_eq_func, lenT_eq_func, div2T_eq_func, subst_b_ps,
                      subst_u_ps, subst_o_ps]
                    simp [Term.subst]
                  have ha : Derives tac0Spec Γj2
                      [leF (addT oneT (varT 3)) (addT (lenT (div2T (varT 0))) oneT)] :=
                    eqRw1_ps 5 _ _ (leF (varT 5) (addT (lenT (div2T (varT 0))) oneT)) _ _
                      (hsub1 _) (hsub1 _) (weakL0_ps (derives_add_comm (varT 3) oneT)) h31_le_ld1
                  have hsub2 : ∀ s : L_TAC0.Term ℕ,
                      subst1 5 s (leF (addT oneT (varT 3)) (varT 5)) =
                        leF (addT oneT (varT 3)) s := fun s => by
                    change (leF _ _).subst _ = _
                    simp only [subst_leF, addT_eq_func, subst_b_ps, subst_o_ps]; simp [Term.subst]
                  exact eqRw1_ps 5 _ _ (leF (addT oneT (varT 3)) (varT 5)) _ _ (hsub2 _) (hsub2 _)
                    (weakL0_ps (derives_add_comm (lenT (div2T (varT 0))) oneT)) ha
                have h3_le_ld : Derives tac0Spec Γj2 [leF (varT 3) (lenT (div2T (varT 0)))] :=
                  iffMP1_ps (basicAx_eq_ps hmem25
                    (fun | 0 => oneT | 1 => varT 3 | 2 => lenT (div2T (varT 0)) | k => varT k)
                    (by change ((leF _ _).subst _ ⟹ (leF _ _).subst _) ⊓
                          ((leF _ _).subst _ ⟹ (leF _ _).subst _) = _
                        simp only [subst_leF, addT_eq_func, subst_b_ps]; rfl)) h13_le_1ld
                have h3sa_le_ld : Derives tac0Spec Γj2
                    [leF (addT (subT (varT 3) oneT) oneT) (lenT (div2T (varT 0)))] := by
                  have hsub : ∀ s : L_TAC0.Term ℕ,
                      subst1 5 s (leF (varT 5) (lenT (div2T (varT 0)))) =
                        leF s (lenT (div2T (varT 0))) := fun s => by
                    change (leF _ _).subst _ = _
                    simp only [subst_leF, lenT_eq_func, div2T_eq_func,
                      subst_u_ps]; simp [Term.subst]
                  exact eqRw1_ps 5 (varT 3) (addT (subT (varT 3) oneT) oneT)
                    (leF (varT 5) (lenT (div2T (varT 0)))) _ _ (hsub _) (hsub _)
                    (eqSymm1_ps (Derives.weakL _ h3_sa)) h3_le_ld
                exact iffMP2_ps (basicAx_eq_ps hmem4
                  (fun | 0 => subT (varT 3) oneT | 1 => lenT (div2T (varT 0)) | k => varT k) (by
                    change (((leF _ _).subst _ ⊓ ((eqF _ _).subst _).not) ⟹ (leF _ _).subst _) ⊓
                      ((leF _ _).subst _ ⟹ ((leF _ _).subst _ ⊓ ((eqF _ _).subst _).not)) = _
                    simp only [subst_leF, subst_eqF, addT_eq_func, subst_b_ps,
                      subst_o_ps]; rfl)) h3sa_le_ld
              have hall_div : Derives tac0Spec Γj2 [bdAllLt 3 (lenT (div2T (varT 0)))
                  ((neF (varT 3) zeroT).imp
                    (finOr n fun cPrev => finOr n fun cNext =>
                      slotIs n (varT 2) (varT 3) cPrev ⊓
                        slotIs n (varT 2) (subT (varT 3) oneT) cNext ⊓
                        ((eqF (mod2T (mspT (div2T (varT 0)) (varT 3))) zeroT ⊓
                            eqF (numeral cNext.val) (numeral cPrev.val)) ⊔
                         (eqF (mod2T (mspT (div2T (varT 0)) (varT 3))) oneT ⊓
                            eqF (numeral cNext.val) (numeral ((cPrev.val + 1) % n))))))] :=
                andE2_ps (Derives.weakL _ (Derives.weakL _ (Derives.weakL _
                  (Derives.weakL _ hdiv_nz))))
              have hinst_j : Derives tac0Spec Γj2 [finOr n fun cPrev => finOr n fun cNext =>
                  slotIs n (varT 2) (subT (varT 3) oneT) cPrev ⊓
                    slotIs n (varT 2) (subT (subT (varT 3) oneT) oneT) cNext ⊓
                    ((eqF (mod2T (mspT (div2T (varT 0)) (subT (varT 3) oneT))) zeroT ⊓
                        eqF (numeral cNext.val) (numeral cPrev.val)) ⊔
                     (eqF (mod2T (mspT (div2T (varT 0)) (subT (varT 3) oneT))) oneT ⊓
                        eqF (numeral cNext.val) (numeral ((cPrev.val + 1) % n))))] := by
                let σ3 := fun v => if v = 3 then subT (varT 3) oneT else (varT v : L_TAC0.Term ℕ)
                have hsub3 : subst1 3 (subT (varT 3) oneT)
                    ((leF (varT 3) (lenT (div2T (varT 0)))).imp
                      ((neF (varT 3) (lenT (div2T (varT 0)))).imp ((neF (varT 3) zeroT).imp
                        (finOr n fun cPrev => finOr n fun cNext =>
                          slotIs n (varT 2) (varT 3) cPrev ⊓
                            slotIs n (varT 2) (subT (varT 3) oneT) cNext ⊓
                            ((eqF (mod2T (mspT (div2T (varT 0)) (varT 3))) zeroT ⊓
                                eqF (numeral cNext.val) (numeral cPrev.val)) ⊔
                             (eqF (mod2T (mspT (div2T (varT 0)) (varT 3))) oneT ⊓
                                eqF (numeral cNext.val) (numeral ((cPrev.val + 1) % n)))))))) =
                    (leF (subT (varT 3) oneT) (lenT (div2T (varT 0)))).imp
                      ((neF (subT (varT 3) oneT) (lenT (div2T (varT 0)))).imp
                        ((neF (subT (varT 3) oneT) zeroT).imp
                          (finOr n fun cPrev => finOr n fun cNext =>
                            slotIs n (varT 2) (subT (varT 3) oneT) cPrev ⊓
                              slotIs n (varT 2) (subT (subT (varT 3) oneT) oneT) cNext ⊓
                              ((eqF (mod2T (mspT (div2T (varT 0)) (subT (varT 3) oneT))) zeroT ⊓
                                  eqF (numeral cNext.val) (numeral cPrev.val)) ⊔
                               (eqF (mod2T (mspT (div2T (varT 0)) (subT (varT 3) oneT))) oneT ⊓
                                  eqF (numeral cNext.val) (numeral ((cPrev.val + 1) % n))))))) := by
                  change ((leF _ _).subst σ3).imp ((((eqF _ _).subst σ3).not).imp
                    ((((eqF _ _).subst σ3).not).imp ((finOr n _).subst σ3))) = _
                  rw [subst_leF, subst_eqF, subst_eqF, finOr_subst]
                  simp only [lenT_eq_func, div2T_eq_func, subst_u_ps, subst_z_ps]
                  simp only [Term.subst, σ3, show (0 : ℕ) ≠ 3 by omega, ↓reduceIte]
                  refine congrArg _ (congrArg _ (congrArg _ (congrArg (finOr n)
                    (funext fun cPrev => ?_))))
                  rw [finOr_subst]; congr 1; funext cNext
                  change ((slotIs _ _ _ _).subst σ3 ⊓ (slotIs _ _ _ _).subst σ3) ⊓
                    (((eqF _ _).subst σ3 ⊓ (eqF _ _).subst σ3) ⊔
                     ((eqF _ _).subst σ3 ⊓ (eqF _ _).subst σ3)) = _
                  rw [slotIs_subst, slotIs_subst, subst_eqF, subst_eqF, subst_eqF, subst_eqF]
                  simp only [div2T_eq_func, mspT_eq_func,
                    subT_eq_func, addT_eq_func, subst_b_ps, subst_u_ps,
                    subst_z_ps, subst_o_ps, numeral_subst]
                  simp [Term.subst, σ3]
                have hi := cut1_ps hall_div (allL_sub_ps 3 (subT (varT 3) oneT) _ _ hsub3)
                exact Derives.mp (Derives.mp (Derives.mp hi (andE1_ps h3m1_lt_ld))
                  (andE2_ps h3m1_lt_ld))
                  (Derives.of_mem List.mem_cons_self List.mem_cons_self)
              have h3m2_sa : Derives tac0Spec Γj2
                  [eqF (addT (subT (subT (varT 3) oneT) oneT) oneT) (subT (varT 3) oneT)] :=
                derives_sub_one_add_one (subT (varT 3) oneT)
                  (Derives.of_mem List.mem_cons_self List.mem_cons_self)
              refine cut1_ps hinst_j (Derives.finOrL fun cPrev =>
                Derives.finOrL fun cNext => Derives.finOrR cPrev (Derives.finOrR cNext
                  (Derives.andL (Derives.andL ?_))))
              refine Derives.andR (Derives.andR ?_ ?_) ?_
              · exact hslot_rw _ _ cPrev
                  (Derives.weakL _ (Derives.weakL _ (Derives.weakL _ (Derives.weakL _ h3_sa))))
                  (cut1_ps (Derives.of_mem List.mem_cons_self List.mem_cons_self)
                    (weakL1_ps (derives_slotIs_pad_add_succ (varT 2) (subT (varT 3) oneT) c cPrev)))
              · exact hslot_rw _ _ cNext
                  (Derives.weakL _ (Derives.weakL _ (Derives.weakL _ h3m2_sa)))
                  (cut1_ps (Derives.of_mem (List.mem_cons_of_mem _ List.mem_cons_self)
                    List.mem_cons_self)
                    (weakL1_ps (derives_slotIs_pad_add_succ (varT 2)
                      (subT (subT (varT 3) oneT) oneT) c cNext)))
              · refine cut1_ps (Derives.of_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  List.mem_cons_self)) List.mem_cons_self)
                  (Derives.orL (Derives.andL (Derives.orR1 (Derives.andR
                    (Derives.eqTrans _ _ _ (Derives.weakL _ (Derives.weakL _ (Derives.weakL _
                      (Derives.weakL _ (Derives.weakL _ (Derives.weakL _ hmod_shift))))))
                      (Derives.of_mem List.mem_cons_self List.mem_cons_self))
                    (Derives.of_mem (List.mem_cons_of_mem _ List.mem_cons_self)
                      List.mem_cons_self))))
                  (Derives.andL (Derives.orR2 (Derives.andR
                    (Derives.eqTrans _ _ _ (Derives.weakL _ (Derives.weakL _ (Derives.weakL _
                      (Derives.weakL _ (Derives.weakL _ (Derives.weakL _ hmod_shift))))))
                      (Derives.of_mem List.mem_cons_self List.mem_cons_self))
                    (Derives.of_mem (List.mem_cons_of_mem _ List.mem_cons_self)
                      List.mem_cons_self)))))
  exact cut1_ps hmod01 (Derives.orL (hbranch 0) (hbranch 1))

/-- **Refutation of Proposition `p-LIND*` (`ArXiv_ICALP.tex:3128-3130`,
`arXiv:2605.23805`)**: for every `n > 1`, the inference rule `n-PIND*` is NOT derivable (nor
admissible) in `TAC⁰[n]`: the explicit sharply bounded `esb`-formula `BHist n hn` satisfies all
three premises `(1)`, `(21)`, and `(22)` of `n-PIND*` in `TAC⁰[n]` (with `k₀(a) = mod2(a)` and
`k₁(a, b₀) = b₀ < n`), yet its claimed conclusion `b₀ < n, BHist(0, b₀, b₁) ⇒ ∃ y₀ ∃ y₁,
BHist(a, y₀, y₁)` is NOT derivable in `TAC⁰[n]`. -/
theorem not_pLIND_star {n : ℕ} (hn : 1 < n) :
    ¬ (∀ B : L_TAC0.Formula ℕ,
      IsEsb (tac0RuleSpec n) B →
      Derives (tac0RuleSpec n)
        [ltF (varT 1) (numeral n), subst1 0 (div2T (varT 0)) B]
        [bdExLt 4 (numeral n)
          (modStepEq n (varT 1) (mod2T (varT 0)) (varT 4) ⊓
            subst1 2 (addT (padT (varT 2) (numeral n)) (varT 1)) (subst1 1 (varT 4) B))] →
      Derives (tac0RuleSpec n) [] [bdExLt 4 (numeral 2) (eqF (varT 4) (mod2T (varT 0)))] →
      Derives (tac0RuleSpec n) [ltF (varT 1) (numeral n)]
        [bdExLt 4 (numeral n) (eqF (varT 4) (varT 1))] →
      Derives (tac0RuleSpec n)
        [ltF (varT 1) (numeral n), subst1 0 zeroT B]
        [exVar 1 (exVar 2 B)]) := by
  intro hall
  exact BHist_no_conclusion hn
    (hall (BHist n hn) (BHist_isEsb hn).2 (BHist_premise1 hn) BHist_premise21 BHist_premise22)

end

end Papers.arxiv_2605_23805
