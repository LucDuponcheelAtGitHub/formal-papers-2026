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

public import Papers.arxiv_2605_23805.TAC0
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Characterization of `FAC⁰[n]` via the Bounded Theories `TACn⁰` (`arXiv:2605.23805`, Sec. 4.2)

This module formalizes Section 4.2 and Appendix B.2 of `arXiv:2605.23805`
(`ArXiv_ICALP.tex:2540-2918`): the family of bounded arithmetic theories `TACn⁰` (`n > 1`)
extending `TAC⁰` with the unary modulo-counting symbol `cmod-n` and axioms `N1`, `N2`.

## Main results

* `tacNCompat`: compatibility of `TACn⁰` with `InAlgNODE n` for every `n > 1`.
* `derives_cmod_le_pred`: `TACn⁰ ⊢ cmod-n(u) ≤ numeral (n - 1)` via `esb-PIND` and `N1`, `N2`
  (`ArXiv_ICALP.tex:2820-2916`).
* `th_TACn` (`th:TACn`, `ArXiv_ICALP.tex:2582`): for every `n > 1`,
  `InFAC0Mod n f ↔ IsEsbDefinable (tacNSpec n) n f`.
* `th_TACt` (`th:TACt`, `ArXiv_ICALP.tex:2670`): `InFAC0Mod 2 f ↔ IsEsbDefinable (tacNSpec 2) 2 f`.
-/

namespace Papers.arxiv_2605_23805

open FirstOrder FirstOrder.Language

public section

/-- `TACn⁰` is compatible with the discrete-ODE algebra `InAlgNODE n` (`ExtraSchema.nODE n`)
for every `n > 1`. -/
theorem tacNCompat {n : ℕ} (hn : 1 < n) : TheoryCompat (tacNSpec n) n (.nODE n) where
  cmod_mem _ := cmodn_diag_inAlgNODE hn
  cmod_mod m hm := by
    simp only [tacNSpec_cmodMod, Option.some.injEq] at hm
    exact ⟨hm.symm, hm ▸ hn⟩
  no_pind := rfl
  extra_valid _ h := nomatch h

/-- `ℕ`-soundness of `TACn⁰` (`n > 1`). -/
theorem tacN_nat_sound {n : ℕ} (hn : 1 < n) {Γ Δ : List (L_TACn.Formula ℕ)}
    (h : Derives (tacNSpec n) Γ Δ) (ρ : ℕ → ℕ) :
    let _ := tacNNatStruct n
    (∀ φ ∈ Γ, φ.Realize ρ) → ∃ ψ ∈ Δ, ψ.Realize ρ := by
  let _ := algNatStruct (.nODE n)
  have : ℕ ⊨ universalTheory (.nODE n) := nat_models_universalTheory (.nODE n)
  have hred : @LHom.reduct _ _ (embedTacLang true n (tacNCompat hn).cmod_mem) ℕ
      (algNatStruct (.nODE n)) = (tacNNatStruct n : L_TACn.Structure ℕ) := by
    change FirstOrder.Language.Structure.mk _ _ = FirstOrder.Language.Structure.mk _ _
    congr 1
    · funext k f x; cases f <;> rfl
    · funext k r x; cases r; rfl
  change (∀ φ ∈ Γ, @Formula.Realize L_TACn ℕ (tacNNatStruct n) ℕ φ ρ) →
    ∃ ψ ∈ Δ, @Formula.Realize L_TACn ℕ (tacNNatStruct n) ℕ ψ ρ
  rw [← hred]
  exact derives_sound_universal (tacNCompat hn) h ℕ ρ

private theorem cut1 {T : TheorySpec} {Γ Δ : List ((tacLang T.hasCmod).Formula ℕ)}
    (φ : (tacLang T.hasCmod).Formula ℕ) (h1 : Derives T Γ [φ]) (h2 : Derives T (φ :: Γ) Δ) :
    Derives T Γ Δ :=
  .cut φ (h1.weakR_subset (by simp)) h2

private theorem subst_imp_t {b : Bool} (φ ψ : (tacLang b).Formula ℕ) (σ : ℕ → (tacLang b).Term ℕ) :
    (φ.imp ψ).subst σ = (φ.subst σ).imp (ψ.subst σ) := rfl

private theorem subst_not_t {b : Bool} (φ : (tacLang b).Formula ℕ) (σ : ℕ → (tacLang b).Term ℕ) :
    φ.not.subst σ = (φ.subst σ).not := rfl

private theorem subst_inf_t {b : Bool} (φ ψ : (tacLang b).Formula ℕ) (σ : ℕ → (tacLang b).Term ℕ) :
    (φ ⊓ ψ).subst σ = φ.subst σ ⊓ ψ.subst σ := rfl

private theorem subst_sup_t {b : Bool} (φ ψ : (tacLang b).Formula ℕ) (σ : ℕ → (tacLang b).Term ℕ) :
    (φ ⊔ ψ).subst σ = φ.subst σ ⊔ ψ.subst σ := rfl

private theorem subst_iff_t {b : Bool} (φ ψ : (tacLang b).Formula ℕ) (σ : ℕ → (tacLang b).Term ℕ) :
    (φ.iff ψ).subst σ = (φ.subst σ).iff (ψ.subst σ) := rfl

private theorem subst_neF_t {b : Bool} (t u : (tacLang b).Term ℕ) (σ : ℕ → (tacLang b).Term ℕ) :
    (neF t u).subst σ = neF (t.subst σ) (u.subst σ) := by
  change (eqF t u).not.subst σ = _; rw [subst_not_t, subst_eqF]

private theorem subst_varT_t {b : Bool} (k : ℕ) (σ : ℕ → (tacLang b).Term ℕ) :
    (varT k : (tacLang b).Term ℕ).subst σ = σ k := rfl

private theorem subst_zeroT_t {b : Bool} (σ : ℕ → (tacLang b).Term ℕ) :
    (zeroT : (tacLang b).Term ℕ).subst σ = zeroT := by
  simp only [zeroT, Term.subst]; congr 1; funext i; exact Fin.elim0 i

private theorem subst_oneT_t {b : Bool} (σ : ℕ → (tacLang b).Term ℕ) :
    (oneT : (tacLang b).Term ℕ).subst σ = oneT := by
  simp only [oneT, Term.subst]; congr 1; funext i; exact Fin.elim0 i

private theorem subst_addT_t {b : Bool} (t u : (tacLang b).Term ℕ) (σ : ℕ → (tacLang b).Term ℕ) :
    (addT t u).subst σ = addT (t.subst σ) (u.subst σ) := by
  simp only [addT_eq_func, Term.subst]; congr 1; funext i; fin_cases i <;> rfl

private theorem subst_subT_t {b : Bool} (t u : (tacLang b).Term ℕ) (σ : ℕ → (tacLang b).Term ℕ) :
    (subT t u).subst σ = subT (t.subst σ) (u.subst σ) := by
  simp only [subT_eq_func, Term.subst]; congr 1; funext i; fin_cases i <;> rfl

private theorem subst_div2T_t {b : Bool} (t : (tacLang b).Term ℕ) (σ : ℕ → (tacLang b).Term ℕ) :
    (div2T t).subst σ = div2T (t.subst σ) := by
  simp only [div2T_eq_func, Term.subst]; congr 1; funext i; fin_cases i; rfl

private theorem subst_cmodT_t (t : L_TACn.Term ℕ) (σ : ℕ → L_TACn.Term ℕ) :
    (cmodT t).subst σ = cmodT (t.subst σ) := by
  simp only [cmodT_eq_func, Term.subst]; congr 1; funext i; fin_cases i; rfl

private theorem term_subst_ite_notMem_t {b : Bool} {x : ℕ} {t s : (tacLang b).Term ℕ}
    (h : x ∉ t.varFinset) : t.subst (fun y => if y = x then s else Term.var y) = t := by
  rw [term_subst_congr (σ₂ := Term.var) fun y hy => by
    have : y ≠ x := fun heq => h (heq ▸ hy); simp [this], term_subst_var]

/-- Helper: `TACn⁰ ⊢ numeral k ≤ numeral m` whenever `k ≤ m`. -/
private theorem derives_numeral_le {T : TheorySpec} {k m : ℕ} (hkm : k ≤ m) :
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
        simp only [subst_leF, subst_zeroT_t, subst_varT_t] at h0
        exact h0
      | succ m =>
        have hmem1 : (leF (varT 0) (varT 1)).imp (leF (varT 0) (addT (varT 1) oneT)) ∈
            basicAxiomList T.hasCmod := by simp [basicAxiomList_eq_axioms]
        have h1 : Derives T [] [(leF (numeral k) (numeral (m + 1))).imp
            (leF (numeral k) (addT (numeral (m + 1)) oneT))] := by
          have h0 := Derives.basicAx (T := T) _ hmem1
            (fun | 0 => numeral k | 1 => numeral (m + 1) | k' => varT k')
          simp only [subst_imp_t, subst_leF, subst_addT_t, subst_oneT_t, subst_varT_t] at h0
          exact h0
        exact Derives.mp h1 ih'

/-- Helper: `TACn⁰ ⊢ mod2T u = 0 ∨ mod2T u = 1` for every term `u` (from `ax27` + subtraction). -/
private theorem derives_mod2_zero_or_one {T : TheorySpec} (u : (tacLang T.hasCmod).Term ℕ) :
    Derives T [] [eqF (mod2T u) zeroT ⊔ eqF (mod2T u) oneT] := by
  have hmem27 : (eqF (varT 0) (div2T (varT 1))).iff
      (eqF (twoMulT (varT 0)) (varT 1) ⊔ eqF (addT (twoMulT (varT 0)) oneT) (varT 1)) ∈
      basicAxiomList T.hasCmod := by simp [basicAxiomList_eq_axioms]
  have h27 : Derives T [] [(eqF (div2T u) (div2T u)).iff
      (eqF (twoMulT (div2T u)) u ⊔ eqF (addT (twoMulT (div2T u)) oneT) u)] := by
    have h0 := Derives.basicAx (T := T) _ hmem27 (fun | 0 => div2T u | 1 => u | k' => varT k')
    simp only [subst_iff_t, subst_sup_t, subst_eqF, subst_div2T_t, subst_addT_t,
      subst_oneT_t, subst_varT_t] at h0
    exact h0
  have hcases : Derives T [] [eqF (twoMulT (div2T u)) u ⊔ eqF (addT (twoMulT (div2T u)) oneT) u] :=
    cut1 _ h27 (Derives.iffL1 ((Derives.eqRefl (div2T u)).weakR_subset (by simp))
      (Derives.of_mem List.mem_cons_self List.mem_cons_self))
  let q := twoMulT (div2T u)
  let w := u.varFinset.sup id + 1
  have hwu : w ∉ u.varFinset := fun h => by
    have hle : w ≤ u.varFinset.sup id := Finset.le_sup (f := id) h; omega
  have hwq : w ∉ q.varFinset := fun h => hwu (by simpa [q, div2T_eq_func, Term.varFinset] using h)
  have hsub_mod : ∀ (s c : (tacLang T.hasCmod).Term ℕ), w ∉ c.varFinset →
      subst1 w s (eqF (subT (varT w) q) c) = eqF (subT s q) c := fun s c hwc => by
    change (eqF (subT (varT w) q) c).subst _ = _
    simp only [subst_eqF, subst_subT_t, subst_varT_t, ite_true,
      term_subst_ite_notMem_t hwq, term_subst_ite_notMem_t hwc]
  refine cut1 _ hcases (Derives.orL ?_ ?_)
  · -- `2*(u÷2) = u` → `u - 2*(u÷2) = 0`
    refine Derives.orR1 ?_
    have hmem_sub : (leF (varT 0) (varT 1)).imp (eqF (subT (varT 0) (varT 1)) zeroT) ∈
        basicAxiomList T.hasCmod := by simp [basicAxiomList_eq_axioms]
    have hq0 : Derives T [eqF q u] [eqF (subT q q) zeroT] :=
      Derives.mp (by
        have h0 := (Derives.basicAx (T := T) _ hmem_sub
          (fun | 0 => q | 1 => q | k' => varT k')).weakL_subset (Γ₂ := [eqF q u]) (by simp)
        simp only [subst_imp_t, subst_leF, subst_eqF, subst_subT_t, subst_zeroT_t,
          subst_varT_t] at h0
        exact h0)
        ((derives_leRefl q).weakL_subset (by simp))
    have hr := Derives.eqRewriteR w q u (eqF (subT (varT w) q) zeroT)
      (Derives.of_mem List.mem_cons_self List.mem_cons_self)
      (by rwa [hsub_mod q zeroT (by simp [Term.varFinset])])
    rwa [hsub_mod u zeroT (by simp [Term.varFinset])] at hr
  · -- `2*(u÷2) + 1 = u` → `u - 2*(u÷2) = 1`
    refine Derives.orR2 ?_
    have hmem21 : eqF (addT (varT 0) (varT 1)) (addT (varT 1) (varT 0)) ∈
        basicAxiomList T.hasCmod := by simp [basicAxiomList_eq_axioms]
    have hmem_addsub : eqF (subT (addT (varT 0) (varT 1)) (varT 1)) (varT 0) ∈
        basicAxiomList T.hasCmod := by simp [basicAxiomList_eq_axioms]
    have hcomm : Derives T [eqF (addT q oneT) u] [eqF (addT oneT q) (addT q oneT)] := by
      have h0 := (Derives.basicAx (T := T) _ hmem21
        (fun | 0 => oneT | 1 => q | k' => varT k')).weakL_subset
        (Γ₂ := [eqF (addT q oneT) u]) (by simp)
      simp only [subst_eqF, subst_addT_t, subst_varT_t] at h0; exact h0
    have h1q_eq_u : Derives T [eqF (addT q oneT) u] [eqF (addT oneT q) u] :=
      Derives.eqTrans _ _ _ hcomm (Derives.of_mem List.mem_cons_self List.mem_cons_self)
    have hsub1 : Derives T [eqF (addT q oneT) u] [eqF (subT (addT oneT q) q) oneT] := by
      have h0 := (Derives.basicAx (T := T) _ hmem_addsub
        (fun | 0 => oneT | 1 => q | k' => varT k')).weakL_subset
        (Γ₂ := [eqF (addT q oneT) u]) (by simp)
      simp only [subst_eqF, subst_subT_t, subst_addT_t, subst_varT_t] at h0; exact h0
    have hr := Derives.eqRewriteR w (addT oneT q) u (eqF (subT (varT w) q) oneT) h1q_eq_u
      (by rwa [hsub_mod (addT oneT q) oneT (by simp [Term.varFinset])])
    rwa [hsub_mod u oneT (by simp [Term.varFinset])] at hr

/-- In `TACn⁰` (`n > 1`), `cmod-n(u) ≤ numeral (n - 1)` is provable for every term `u`
(`ArXiv_ICALP.tex:2820-2916`, using `esb-PIND` and axioms `N1`, `N2`). -/
theorem derives_cmod_le_pred {n : ℕ} (_hn : 1 < n) (u : L_TACn.Term ℕ) :
    Derives (tacNSpec n) [] [leF (cmodT u) (numeral (n - 1))] := by
  let A : (tacLang (tacNSpec n).hasCmod).Formula ℕ := leF (cmodT (varT 0)) (numeral (n - 1))
  have hA_esb : IsEsb (tacNSpec n) A := .le _ _
  have hsubA : ∀ s : (tacLang (tacNSpec n).hasCmod).Term ℕ,
      subst1 0 s A = leF (cmodT s) (numeral (n - 1)) := fun s => by
    change (leF (cmodT (varT 0)) (numeral (n - 1))).subst
      (fun y => if y = 0 then (s : L_TACn.Term ℕ) else Term.var y) =
      leF (cmodT (s : L_TACn.Term ℕ)) (numeral (n - 1))
    simp only [subst_leF, subst_cmodT_t, subst_varT_t, ↓reduceIte, numeral_subst]
  -- Base case: `cmod-n(0) = 0 ≤ numeral (n - 1)` from `N1`.
  have hbase : Derives (tacNSpec n) [] [subst1 0 zeroT A] := by
    rw [hsubA]
    have hN1 : Derives (tacNSpec n) [] [eqF (cmodT zeroT) zeroT] := by
      have hmem : eqF (cmodT zeroT) zeroT ∈ cmodAxioms n := by simp [cmodAxioms_eq_list]
      have h0 := Derives.cmodAx (T := tacNSpec n) rfl n rfl _ hmem Term.var
      rw [formula_subst_var] at h0; exact h0
    have hsym : Derives (tacNSpec n) [] [eqF zeroT (cmodT zeroT)] :=
      cut1 _ hN1 (Derives.eqSymm _ _)
    have h0le : Derives (tacNSpec n) [] [leF zeroT (numeral (n - 1))] :=
      derives_numeral_le (Nat.zero_le _)
    have hsub1 : ∀ s : (tacLang (tacNSpec n).hasCmod).Term ℕ,
        subst1 1 s (leF (varT 1) (numeral (n - 1))) = leF s (numeral (n - 1)) := fun s => by
      change (leF (varT 1) (numeral (n - 1))).subst _ = _
      simp only [subst_leF, numeral_subst, subst_varT_t, ite_true]
    have hr : Derives (tacNSpec n) []
        [subst1 1 (cmodT zeroT) (leF (varT 1) (numeral (n - 1)))] :=
      Derives.eqRewriteR 1 zeroT (cmodT zeroT) (leF (varT 1) (numeral (n - 1)))
        hsym (hsub1 zeroT ▸ h0le)
    exact hsub1 (cmodT zeroT) ▸ hr
  -- Induction step: `cmod-n(⌊x/2⌋) ≤ n - 1 ⇒ cmod-n(x) ≤ n - 1` from `N2` + `mod2(x) ∈ {0, 1}`.
  have hstep : Derives (tacNSpec n) [subst1 0 (div2T (varT 0)) A] [A] := by
    rw [hsubA]
    let q := cmodT (div2T (varT 0))
    let b0 : L_TACn.Term ℕ := mod2T (varT 0)
    have hN2 : Derives (tacNSpec n) [leF q (numeral (n - 1))]
        [((eqF b0 zeroT).imp (eqF (cmodT (varT 0)) q)) ⊓
          ((eqF b0 oneT).imp
            (((ltF q (numeral (n - 1))).imp (eqF (cmodT (varT 0)) (addT q oneT))) ⊓
              ((leF (numeral (n - 1)) q).imp (eqF (cmodT (varT 0)) zeroT))))] := by
      have hmem : ((eqF b0 zeroT).imp (eqF (cmodT (varT 0)) q)) ⊓
          ((eqF b0 oneT).imp
            (((ltF q (numeral (n - 1))).imp (eqF (cmodT (varT 0)) (addT q oneT))) ⊓
              ((leF (numeral (n - 1)) q).imp (eqF (cmodT (varT 0)) zeroT)))) ∈ cmodAxioms n := by
        simp [cmodAxioms_eq_list, q, b0]
      have h0 : Derives (tacNSpec n) []
          [(((eqF b0 zeroT).imp (eqF (cmodT (varT 0)) q)) ⊓
            ((eqF b0 oneT).imp
              (((ltF q (numeral (n - 1))).imp (eqF (cmodT (varT 0)) (addT q oneT))) ⊓
                ((leF (numeral (n - 1)) q).imp (eqF (cmodT (varT 0)) zeroT))))).subst Term.var] :=
        Derives.cmodAx (T := tacNSpec n) rfl n rfl _ hmem Term.var
      rw [formula_subst_var] at h0
      exact h0.weakL_subset (by simp)
    have hle_rw : ∀ {Γ : List (L_TACn.Formula ℕ)} {t₁ t₂ : L_TACn.Term ℕ},
        Derives (tacNSpec n) Γ [eqF t₁ t₂] →
        Derives (tacNSpec n) Γ [leF t₁ (numeral (n - 1))] →
        Derives (tacNSpec n) Γ [leF t₂ (numeral (n - 1))] := fun {Γ t₁ t₂} heq hle => by
      have hsub1 : ∀ s : L_TACn.Term ℕ,
          subst1 (L := L_TACn) 1 s (leF (varT 1) (numeral (n - 1))) = leF s (numeral (n - 1)) :=
        fun s => by
          change (leF (varT 1) (numeral (n - 1))).subst _ = _
          simp only [subst_leF, numeral_subst, subst_varT_t, ite_true]
      have hr : Derives (tacNSpec n) Γ
          [subst1 (L := L_TACn) 1 t₂ (leF (varT 1) (numeral (n - 1)))] :=
        Derives.eqRewriteR (T := tacNSpec n) 1 t₁ t₂ (leF (varT 1) (numeral (n - 1))) heq
          (by
            change Derives (tacNSpec n) Γ
              [subst1 (L := L_TACn) 1 t₁ (leF (varT 1) (numeral (n - 1)))]
            rw [hsub1]; exact hle)
      rwa [hsub1] at hr
    refine cut1 _ ((derives_mod2_zero_or_one (varT 0)).weakL_subset (by simp)) (Derives.orL ?_ ?_)
    · -- Case `mod2(x) = 0`: `cmod-n(x) = q ≤ n - 1`.
      have heq : Derives (tacNSpec n) [eqF b0 zeroT, leF q (numeral (n - 1))]
          [eqF q (cmodT (varT 0))] :=
        cut1 _ (Derives.mp (cut1 _ (Derives.weakL _ hN2)
          (Derives.andL (Derives.of_mem List.mem_cons_self List.mem_cons_self)))
          (Derives.of_mem List.mem_cons_self List.mem_cons_self)) (Derives.eqSymm _ _)
      exact hle_rw heq
        (Derives.of_mem (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self)
    · -- Case `mod2(x) = 1`: case split on `q = n - 1` vs `q ≠ n - 1`!
      refine cut1 (eqF q (numeral (n - 1)) ⊔ neF q (numeral (n - 1)))
        (Derives.orR (Derives.permR (List.Perm.swap _ _ _)
          (Derives.notR (Derives.of_mem List.mem_cons_self List.mem_cons_self))))
        (Derives.orL ?_ ?_)
      · -- Subcase `q = n - 1` → `n - 1 ≤ q` → `cmod-n(x) = 0 ≤ n - 1`.
        have hge : Derives (tacNSpec n)
            [eqF q (numeral (n - 1)), eqF b0 oneT, leF q (numeral (n - 1))]
            [leF (numeral (n - 1)) q] := by
          have hsub2 : ∀ s : L_TACn.Term ℕ,
              subst1 (L := L_TACn) 1 s (leF (numeral (n - 1)) (varT 1)) =
                leF (numeral (n - 1)) s := fun s => by
            change (leF (numeral (n - 1)) (varT 1)).subst _ = _
            simp only [subst_leF, numeral_subst, subst_varT_t, ite_true]
          have hsym : Derives (tacNSpec n)
              [eqF q (numeral (n - 1)), eqF b0 oneT, leF q (numeral (n - 1))]
              [eqF (numeral (n - 1)) q] :=
            cut1 _ (Derives.of_mem List.mem_cons_self List.mem_cons_self) (Derives.eqSymm _ _)
          have hr : Derives (tacNSpec n)
              [eqF q (numeral (n - 1)), eqF b0 oneT, leF q (numeral (n - 1))]
              [subst1 (L := L_TACn) 1 q (leF (numeral (n - 1)) (varT 1))] :=
            Derives.eqRewriteR (T := tacNSpec n) 1 (numeral (n - 1)) q
              (leF (numeral (n - 1)) (varT 1)) hsym
              (by
                change Derives (tacNSpec n) _
                  [subst1 (L := L_TACn) 1 (numeral (n - 1)) (leF (numeral (n - 1)) (varT 1))]
                rw [hsub2]; exact (derives_leRefl _).weakL_subset (by simp))
          rwa [hsub2] at hr
        have hc0 : Derives (tacNSpec n)
            [eqF q (numeral (n - 1)), eqF b0 oneT, leF q (numeral (n - 1))]
            [eqF zeroT (cmodT (varT 0))] := by
          have hpart : Derives (tacNSpec n)
              [eqF q (numeral (n - 1)), eqF b0 oneT, leF q (numeral (n - 1))]
              [((ltF q (numeral (n - 1))).imp (eqF (cmodT (varT 0)) (addT q oneT))) ⊓
                ((leF (numeral (n - 1)) q).imp (eqF (cmodT (varT 0)) zeroT))] :=
            Derives.mp (cut1 _ (Derives.weakL (eqF q (numeral (n - 1))) (Derives.weakL _ hN2))
              (Derives.andL (Derives.of_mem
                (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self)))
              (Derives.of_mem (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self)
          have himp : Derives (tacNSpec n)
              [eqF q (numeral (n - 1)), eqF b0 oneT, leF q (numeral (n - 1))]
              [(leF (numeral (n - 1)) q).imp (eqF (cmodT (varT 0)) zeroT)] :=
            cut1 _ hpart (Derives.andL (Derives.of_mem
              (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self))
          exact cut1 _ (Derives.mp himp hge) (Derives.eqSymm _ _)
        exact hle_rw hc0 ((derives_numeral_le (Nat.zero_le _)).weakL_subset (by simp))
      · -- Subcase `q ≠ n - 1`: `q < n - 1` → `q + 1 ≤ n - 1` (`ax4`) and `cmod-n(x) = q + 1`.
        have hlt : Derives (tacNSpec n)
            [neF q (numeral (n - 1)), eqF b0 oneT, leF q (numeral (n - 1))]
            [ltF q (numeral (n - 1))] :=
          Derives.andR (Derives.of_mem (by simp) List.mem_cons_self)
            (Derives.of_mem List.mem_cons_self List.mem_cons_self)
        have hq1_le : Derives (tacNSpec n)
            [neF q (numeral (n - 1)), eqF b0 oneT, leF q (numeral (n - 1))]
            [leF (addT q oneT) (numeral (n - 1))] := by
          have hmem4 : (leF (varT 0) (varT 1) ⊓ neF (varT 0) (varT 1)).iff
              (leF (addT (varT 0) oneT) (varT 1)) ∈ basicAxiomList true := by
                simp [basicAxiomList_eq_axioms]
          have h4 : Derives (tacNSpec n)
              [neF q (numeral (n - 1)), eqF b0 oneT, leF q (numeral (n - 1))]
              [(ltF q (numeral (n - 1))).iff (leF (addT q oneT) (numeral (n - 1)))] := by
            have h0 : Derives (tacNSpec n)
                [neF q (numeral (n - 1)), eqF b0 oneT, leF q (numeral (n - 1))]
                [((leF (varT 0) (varT 1) ⊓ neF (varT 0) (varT 1)).iff
                  (leF (addT (varT 0) oneT) (varT 1))).subst
                  (fun | 0 => q | 1 => numeral (n - 1) | k' => varT k')] :=
              (Derives.basicAx (T := tacNSpec n) _ hmem4
                (fun | 0 => q | 1 => numeral (n - 1) | k' => varT k')).weakL_subset (by simp)
            simp only [subst_iff_t, subst_inf_t, subst_leF, subst_neF_t, subst_addT_t,
              subst_oneT_t, subst_varT_t] at h0
            exact h0
          exact cut1 _ h4 (Derives.iffL1
            (Derives.permR (List.Perm.swap _ _ _) (Derives.weakR _ hlt))
            (Derives.of_mem List.mem_cons_self List.mem_cons_self))
        have hcq1 : Derives (tacNSpec n)
            [neF q (numeral (n - 1)), eqF b0 oneT, leF q (numeral (n - 1))]
            [eqF (addT q oneT) (cmodT (varT 0))] := by
          have hpart : Derives (tacNSpec n)
              [neF q (numeral (n - 1)), eqF b0 oneT, leF q (numeral (n - 1))]
              [((ltF q (numeral (n - 1))).imp (eqF (cmodT (varT 0)) (addT q oneT))) ⊓
                ((leF (numeral (n - 1)) q).imp (eqF (cmodT (varT 0)) zeroT))] :=
            Derives.mp (cut1 _ (Derives.weakL (neF q (numeral (n - 1))) (Derives.weakL _ hN2))
              (Derives.andL (Derives.of_mem
                (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self)))
              (Derives.of_mem (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self)
          have himp : Derives (tacNSpec n)
              [neF q (numeral (n - 1)), eqF b0 oneT, leF q (numeral (n - 1))]
              [(ltF q (numeral (n - 1))).imp (eqF (cmodT (varT 0)) (addT q oneT))] :=
            cut1 _ hpart
              (Derives.andL (Derives.of_mem List.mem_cons_self List.mem_cons_self))
          exact cut1 _ (Derives.mp himp hlt) (Derives.eqSymm _ _)
        exact hle_rw hcq1 hq1_le
  have hpind := Derives.esbPIND (T := tacNSpec n) (Γ := []) (Δ := []) 0 u A hA_esb
    (fun _ h => nomatch h) (fun _ h => nomatch h) hstep
  rw [hsubA u] at hpind
  exact cut1 _ hbase hpind

/-- Completeness for `TACn⁰` (`n > 1`): every function in `InAlgNODE n` is `esb`-definable in
`TACn⁰` (`ArXiv_ICALP.tex:2585-2595`). -/
theorem esbDefinable_of_inAlgNODE {n p : ℕ} (hn : 1 < n) {f : (Fin p → ℕ) → ℕ}
    (hf : InAlgNODE n f) : IsEsbDefinable (tacNSpec n) n f := by
  have hcmodBd : ∀ (hb : (tacNSpec n).hasCmod = true), ∃ B : L_TACn.Term ℕ, B.varFinset = ∅ ∧
      ∀ u : L_TACn.Term ℕ, Derives (tacNSpec n) [] [leF (Term.func (TacFunc.cmod hb) ![u]) B] :=
    fun _ => ⟨numeral (n - 1), numeral_varFinset (n - 1), derives_cmod_le_pred hn⟩
  induction hf with
  | basic hb =>
    exact esbDefinable_of_inACDL (tacN_nat_sound hn) hcmodBd (.basic hb)
  | oracle ho => exact False.elim ho
  | comp _ _ ihg ihh => exact esbDefinable_comp (tacN_nat_sound hn) hcmodBd ihg ihh
  | ode1 _ _ hode ihg ihk => exact esbDefinable_ode1 (tacN_nat_sound hn) hcmodBd ihg ihk hode
  | @extraNODE n' q f g k hS _ _ hode ihg ihk =>
    cases hS
    -- `f(x, ȳ) = addModN n (g ȳ) (cmodn n (zLow x ȳ) (zLow x ȳ))`!
    have hzLow := esbDefinable_zLow (tacN_nat_sound hn) hode.2.2.1 ihk
    have hcmod_def : IsEsbDefinable (tacNSpec n) n (fun x : Fin 1 → ℕ => cmodn n (x 0) (x 0)) :=
      esbDefinable_of_term (cmodT (varT 0))
        (fun v hv => by simp [Term.varFinset] at hv; omega)
        (fun _ => rfl)
    have haddMod_acdl : InACDL (fun a : Fin 2 → ℕ =>
        if a 0 + a 1 < n then a 0 + a 1 else a 0 + a 1 - n) := by
      convert InODEAlg.cond
        (InODEAlg.ltInd ((InODEAlg.proj 0).add (.proj 1)) (InODEAlg.const 2 n))
        ((InODEAlg.proj 0).add (.proj 1))
        (((InODEAlg.proj 0).add (.proj 1)).sub (InODEAlg.const 2 n)) using 1
      funext a
      by_cases h : a 0 + a 1 < n <;> simp [h]
    have haddMod_def : IsEsbDefinable (tacNSpec n) n (fun a : Fin 2 → ℕ =>
        if a 0 + a 1 < n then a 0 + a 1 else a 0 + a 1 - n) :=
      esbDefinable_of_inACDL (tacN_nat_sound hn) hcmodBd haddMod_acdl
    have hgLift : IsEsbDefinable (tacNSpec n) n (fun args : Fin (q + 1) → ℕ =>
        g (fun i => args i.succ)) :=
      esbDefinable_comp (tacN_nat_sound hn) hcmodBd ihg fun i =>
        esbDefinable_of_term (varT i.succ.val)
          (fun v hv => by simp [Term.varFinset] at hv; omega)
          (fun args => by simp only [Term.realize_var, i.succ.isLt, dite_true])
    have hcz : IsEsbDefinable (tacNSpec n) n (fun args : Fin (q + 1) → ℕ =>
        let z := ∑ u ∈ Finset.range (len (args 0)),
          2 ^ (len (args 0) - 1 - u) * k (consArg (alpha u) (fun i => args i.succ))
        cmodn n z z) := by
      have hc := esbDefinable_comp (tacN_nat_sound hn) hcmodBd hcmod_def
        (hs := fun _ : Fin 1 => fun args : Fin (q + 1) → ℕ =>
          ∑ u ∈ Finset.range (len (args 0)),
            2 ^ (len (args 0) - 1 - u) * k (consArg (alpha u) (fun i => args i.succ)))
        (fun _ => hzLow)
      convert hc using 1
    have hcomb := esbDefinable_comp (tacN_nat_sound hn) hcmodBd haddMod_def
      (hs := ![fun args : Fin (q + 1) → ℕ => g (fun i => args i.succ),
               fun args : Fin (q + 1) → ℕ =>
                 let z := ∑ u ∈ Finset.range (len (args 0)),
                   2 ^ (len (args 0) - 1 - u) * k (consArg (alpha u) (fun i => args i.succ))
                 cmodn n z z])
      (fun i => by
        fin_cases i
        · exact hgLift
        · exact hcz)
    convert hcomb using 1
    funext args
    have hargs : args = consArg (args 0) (fun i => args i.succ) := by
      funext j; refine Fin.cases rfl (fun _ => rfl) j
    conv_lhs => rw [hargs, isLengthNODE_closed_form hode]
    set L := len (args 0)
    set z := ∑ u ∈ Finset.range L,
      2 ^ (L - 1 - u) * k (consArg (alpha u) (fun i => args i.succ))
    have hz_lt : z < 2 ^ L := by
      have hle : z ≤ ∑ u ∈ Finset.range L, 2 ^ (L - 1 - u) :=
        Finset.sum_le_sum fun u _ => by
          have := hode.2.2.1 (consArg (alpha u) (fun i => args i.succ))
          nlinarith [Nat.pow_pos (a := 2) (n := L - 1 - u) (by omega)]
      have hrev : ∑ u ∈ Finset.range L, 2 ^ (L - 1 - u) = ∑ r ∈ Finset.range L, 2 ^ r := by
        rw [← Finset.sum_range_reflect (fun r => 2 ^ r) L]
      have hg : ∑ r ∈ Finset.range L, 2 ^ r + 1 = 2 ^ L := by
        induction L with
        | zero => simp
        | succ m ihm => rw [Finset.sum_range_succ, pow_succ]; omega
      omega
    have hz_bit : ∀ r < L, bit r z = k (consArg (alpha (L - 1 - r)) (fun i => args i.succ)) := by
      intro r hr
      have hrev : z = ∑ j ∈ Finset.range L,
          k (consArg (alpha (L - 1 - j)) (fun l => args l.succ)) * 2 ^ j := by
        have h1 := Finset.sum_range_reflect
          (fun j => k (consArg (alpha (L - 1 - j)) (fun l => args l.succ)) * 2 ^ j) L
        rw [← h1]
        refine Finset.sum_congr rfl fun u hu => ?_
        have huL : u < L := Finset.mem_range.mp hu
        have hsub : L - 1 - (L - 1 - u) = u := by omega
        rw [hsub, mul_comm]
      have htb : z.testBit r = decide (k (consArg (alpha (L - 1 - r)) (fun l => args l.succ)) =
        1) := by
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
                Finset.sum_le_sum fun u _ => by
                  have := hc u; nlinarith [Nat.pow_pos (a := 2) (n := u) (by omega)]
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
          (fun _ => hode.2.2.1 _) r hr
      have hk_le := hode.2.2.1 (consArg (alpha (L - 1 - r)) (fun l => args l.succ))
      simp only [bit, htb]
      interval_cases (k (consArg (alpha (L - 1 - r)) (fun l => args l.succ))) <;> rfl
    have hcmod_z : cmodn n z z =
        (∑ u ∈ Finset.range L, k (consArg (alpha u) (fun i => args i.succ))) % n := by
      rw [cmodn_diag]
      have hlen_le : len z ≤ L := len_le_iff_lt_two_pow.mpr hz_lt
      have hsum_eq : ∑ r ∈ Finset.range (len z), bit r z = ∑ r ∈ Finset.range L, bit r z := by
        refine Finset.sum_subset (Finset.range_mono hlen_le) fun r hr hrnot => ?_
        rw [Finset.mem_range] at hr hrnot
        exact bit_eq_zero_of_len_le (not_lt.mp hrnot)
      rw [hsum_eq]
      have hsum_rev : ∑ r ∈ Finset.range L, bit r z =
          ∑ u ∈ Finset.range L, k (consArg (alpha u) (fun i => args i.succ)) := by
        rw [Finset.sum_congr rfl fun r hr => hz_bit r (Finset.mem_range.mp hr)]
        have h1 := Finset.sum_range_reflect
          (fun u => k (consArg (alpha u) (fun i => args i.succ))) L
        exact h1
      rw [hsum_rev]
    change _ = if g (fun i => args i.succ) + cmodn n z z < n then
      g (fun i => args i.succ) + cmodn n z z else g (fun i => args i.succ) + cmodn n z z - n
    rw [hcmod_z]
    have hg_lt : g (fun i => args i.succ) < n := hode.2.1 _
    have hc_lt : (∑ u ∈ Finset.range L, k (consArg (alpha u) (fun i => args i.succ))) % n < n :=
      Nat.mod_lt _ (by omega)
    rw [Nat.add_mod, Nat.mod_eq_of_lt hg_lt]
    set Smod := (∑ u ∈ Finset.range L, k (consArg (alpha u) (fun i => args i.succ))) % n
    by_cases hsum_lt : g (fun i => args i.succ) + Smod < n
    · rw [ite_eq_left hsum_lt, Nat.mod_eq_of_lt hsum_lt]
    · rw [ite_eq_right hsum_lt]
      have hge : n ≤ g (fun i => args i.succ) + Smod := not_lt.mp hsum_lt
      have hlt2 : g (fun i => args i.succ) + Smod - n < n := by omega
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2]
  | extraNODEStar hS => cases hS
  | extraNODENonStrict hS => cases hS
  | extra0ODE hS => cases hS
  | extra0ODEGen hS => cases hS

/-- Theorem `th:TACn` (`ArXiv_ICALP.tex:2582`): for every `n > 1`, a function `f` is in `FAC⁰[n]`
iff it is `esb`-definable in `TACn⁰`. -/
theorem th_TACn {n p : ℕ} (hn : 1 < n) {f : (Fin p → ℕ) → ℕ} :
    InFAC0Mod n f ↔ IsEsbDefinable (tacNSpec n) n f :=
  ⟨fun hf => esbDefinable_of_inAlgNODE hn ((th_FACCn hn).mp hf),
   fun hf => (th_FACCn hn).mpr (esbDefinable_mem_odeAlg (tacNCompat hn) hf)⟩

/-- Theorem `th:TACt` (`ArXiv_ICALP.tex:2670`): a function `f` is in `FAC⁰[2]` iff it is
`esb`-definable in `TAC2⁰`. -/
theorem th_TACt {p : ℕ} {f : (Fin p → ℕ) → ℕ} :
    InFAC0Mod 2 f ↔ IsEsbDefinable (tacNSpec 2) 2 f :=
  th_TACn (by omega)

end

end Papers.arxiv_2605_23805
