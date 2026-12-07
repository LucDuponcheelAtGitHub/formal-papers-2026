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

public import Papers.arxiv_2605_23805.TACRuleSeq
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# History Formulas `B₂` and `B_f`, `prop:phif`, and `cor:esb` (`arXiv:2605.23805`, Sec. 4.3)

This module defines the computation-history formulas `B₂` and `B_f` (`ArXiv_ICALP.tex:3219-3263`)
and proves Corollary `esb` (`ArXiv_ICALP.tex:3282`) and Proposition `phif` (`ArXiv_ICALP.tex:3268`).

## Main results

* `cor_esb` (`esb`, `ArXiv_ICALP.tex:3282`): `BfFormula n b Ak tk` is `esb` in `TAC⁰` and `TAC⁰[n]`.
* `prop_phif` (`phif`, `ArXiv_ICALP.tex:3268`): in `ℕ`, `BfFormula n b Ak tk` holds at `(x, y, u)`
  iff `y = pindModFun n b k x` and `u = histModSeq n b k x`.
-/

namespace Papers.arxiv_2605_23805

open FirstOrder FirstOrder.Language

private theorem fv_not_h {L : FirstOrder.Language} (φ : L.Formula ℕ) :
    φ.not.freeVarFinset = φ.freeVarFinset := by
  change (φ.imp ⊥).freeVarFinset = _; simp [BoundedFormula.freeVarFinset]

private theorem fv_imp_h {L : FirstOrder.Language} (φ ψ : L.Formula ℕ) :
    (φ.imp ψ).freeVarFinset = φ.freeVarFinset ∪ ψ.freeVarFinset := rfl

private theorem fv_inf_h {L : FirstOrder.Language} (φ ψ : L.Formula ℕ) :
    (φ ⊓ ψ).freeVarFinset = φ.freeVarFinset ∪ ψ.freeVarFinset := by
  change ((φ.imp ψ.not).not).freeVarFinset = _
  rw [fv_not_h, fv_imp_h, fv_not_h]

private theorem fv_sup_h {L : FirstOrder.Language} (φ ψ : L.Formula ℕ) :
    (φ ⊔ ψ).freeVarFinset = φ.freeVarFinset ∪ ψ.freeVarFinset := by
  change (φ.not.imp ψ).freeVarFinset = _; rw [fv_imp_h, fv_not_h]

private theorem fv_iff_h {L : FirstOrder.Language} (φ ψ : L.Formula ℕ) :
    (φ.iff ψ).freeVarFinset = φ.freeVarFinset ∪ ψ.freeVarFinset := by
  change ((φ.imp ψ) ⊓ (ψ.imp φ)).freeVarFinset = _
  rw [fv_inf_h, fv_imp_h, fv_imp_h]; ext v; simp only [Finset.mem_union]; tauto

private theorem varFinsetLeft_relabel_inl_h {L : FirstOrder.Language} {t : L.Term ℕ} {v : ℕ}
    (hv : v ∈ (t.relabel (Sum.inl : ℕ → ℕ ⊕ Fin 0)).varFinsetLeft) : v ∈ t.varFinset := by
  induction t with
  | var y => simpa [Term.relabel, Term.varFinsetLeft, Term.varFinset] using hv
  | func f ts ih =>
    simp only [Term.relabel, Term.varFinsetLeft, Term.varFinset, Finset.mem_biUnion,
      Finset.mem_univ, true_and] at hv ⊢
    obtain ⟨i, hi⟩ := hv; exact ⟨i, ih i hi⟩

private theorem fv_eqF_h {b : Bool} (t u : (tacLang b).Term ℕ) :
    (eqF t u).freeVarFinset ⊆ t.varFinset ∪ u.varFinset := by
  intro v hv
  change v ∈ ((t.relabel (Sum.inl : ℕ → ℕ ⊕ Fin 0)).varFinsetLeft ∪
    (u.relabel (Sum.inl : ℕ → ℕ ⊕ Fin 0)).varFinsetLeft) at hv
  rw [Finset.mem_union] at hv ⊢
  rcases hv with h | h
  · exact Or.inl (varFinsetLeft_relabel_inl_h h)
  · exact Or.inr (varFinsetLeft_relabel_inl_h h)

private theorem fv_leF_h {b : Bool} (t u : (tacLang b).Term ℕ) :
    (leF t u).freeVarFinset ⊆ t.varFinset ∪ u.varFinset := by
  intro v hv
  simp only [leF_eq_rel, Relations.formula, Relations.boundedFormula, BoundedFormula.freeVarFinset,
    Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union] at hv ⊢
  obtain ⟨i, hi⟩ := hv
  fin_cases i
  · exact Or.inl (varFinsetLeft_relabel_inl_h hi)
  · exact Or.inr (varFinsetLeft_relabel_inl_h hi)

private theorem fv_neF_h {b : Bool} (t u : (tacLang b).Term ℕ) :
    (neF t u).freeVarFinset ⊆ t.varFinset ∪ u.varFinset := by
  change (eqF t u).not.freeVarFinset ⊆ _; rw [fv_not_h]; exact fv_eqF_h t u

private theorem fv_ltF_h {b : Bool} (t u : (tacLang b).Term ℕ) :
    (ltF t u).freeVarFinset ⊆ t.varFinset ∪ u.varFinset := by
  change (leF t u ⊓ neF t u).freeVarFinset ⊆ _; rw [fv_inf_h]
  exact Finset.union_subset (fv_leF_h t u) (fv_neF_h t u)

private theorem varFinset_varT_h {b : Bool} (x : ℕ) :
    (varT (b := b) x).varFinset = {x} := rfl

private theorem varFinset_zeroT_h {b : Bool} : (zeroT (b := b)).varFinset = ∅ := by
  simp [Term.varFinset]

private theorem varFinset_oneT_h {b : Bool} : (oneT (b := b)).varFinset = ∅ := by
  simp [Term.varFinset]

private theorem varFinset_lenT_h {b : Bool} (t : (tacLang b).Term ℕ) :
    (lenT t).varFinset = t.varFinset := by simp [Term.varFinset]

private theorem varFinset_div2T_h {b : Bool} (t : (tacLang b).Term ℕ) :
    (div2T t).varFinset = t.varFinset := by simp [Term.varFinset]

private theorem varFinset_addT_h {b : Bool} (t u : (tacLang b).Term ℕ) :
    (addT t u).varFinset = t.varFinset ∪ u.varFinset := by
  ext v; simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_union]
  constructor
  · rintro ⟨i, hi⟩; fin_cases i
    · exact Or.inl hi
    · exact Or.inr hi
  · rintro (h | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩

private theorem varFinset_subT_h {b : Bool} (t u : (tacLang b).Term ℕ) :
    (subT t u).varFinset = t.varFinset ∪ u.varFinset := by
  ext v; simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_union]
  constructor
  · rintro ⟨i, hi⟩; fin_cases i
    · exact Or.inl hi
    · exact Or.inr hi
  · rintro (h | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩

private theorem varFinset_padT_h {b : Bool} (t u : (tacLang b).Term ℕ) :
    (padT t u).varFinset = t.varFinset ∪ u.varFinset := by
  ext v; simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_union]
  constructor
  · rintro ⟨i, hi⟩; fin_cases i
    · exact Or.inl hi
    · exact Or.inr hi
  · rintro (h | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩

private theorem varFinset_mspT_h {b : Bool} (t u : (tacLang b).Term ℕ) :
    (mspT t u).varFinset = t.varFinset ∪ u.varFinset := by
  ext v; simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_union]
  constructor
  · rintro ⟨i, hi⟩; fin_cases i
    · exact Or.inl hi
    · exact Or.inr hi
  · rintro (h | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩

private theorem varFinset_mod2T_h {b : Bool} (t : (tacLang b).Term ℕ) :
    (mod2T t).varFinset = t.varFinset := by
  change (subT t (addT (div2T t) (div2T t))).varFinset = _
  rw [varFinset_subT_h, varFinset_addT_h, varFinset_div2T_h]; simp

private theorem varFinset_bitT_h {b : Bool} (i t : (tacLang b).Term ℕ) :
    (bitT i t).varFinset = t.varFinset ∪ i.varFinset := by
  change (mod2T (mspT t i)).varFinset = _
  rw [varFinset_mod2T_h, varFinset_mspT_h]

private theorem subst_varT_h {b : Bool} (x : ℕ) (σ : ℕ → (tacLang b).Term ℕ) :
    (varT x).subst σ = σ x := rfl

private theorem subst_oneT_h {b : Bool} (σ : ℕ → (tacLang b).Term ℕ) :
    (oneT (b := b)).subst σ = oneT := by
  simp only [oneT_eq_func, Term.subst]; congr 1; funext i; exact Fin.elim0 i

private theorem subst_padT_h {b : Bool} (t u : (tacLang b).Term ℕ) (σ : ℕ → (tacLang b).Term ℕ) :
    (padT t u).subst σ = padT (t.subst σ) (u.subst σ) := by
  simp only [padT_eq_func, Term.subst]; congr 1; funext i; fin_cases i <;> rfl

public section

/-- Explicit `B₂`-style history formula `B2Formula n b Ak tk` (variables `0 = x`, `1 = y`,
`2 = u`, `3 = w`) checking that `u` encodes `histModSeq n b k x` and `y = pindModFun n b k x`,
given a defining `esb`-formula `Ak` (free vars `≤ 1`) and bound `tk` (vars `< 1`) for `k`. -/
@[expose] def B2Formula (n b : ℕ) (Ak : L_TAC0.Formula ℕ) (tk : L_TAC0.Term ℕ) : L_TAC0.Formula ℕ :=
  let d := len n
  -- `jVar = 4`, `vVar = 5` (witness for `k`), `xSub = mspT (varT 0) (varT 4)`.
  let xSub : L_TAC0.Term ℕ := mspT (varT 0) (varT 4)
  let σk : ℕ → L_TAC0.Term ℕ := fun v =>
    if v = 0 then xSub else if v = 1 then varT 5 else varT v
  let kValEq (z : L_TAC0.Term ℕ) : L_TAC0.Formula ℕ :=
    bdEx 5 (tk.subst σk) (Ak.subst σk ⊓ eqF (varT 5) z)
  let stepRel (cPrev cNext : Fin n) : L_TAC0.Formula ℕ :=
    (kValEq zeroT ⊓ eqF (numeral cNext.val) (numeral cPrev.val)) ⊔
      (kValEq oneT ⊓ eqF (numeral cNext.val) (numeral ((cPrev.val + 1) % n)))
  let σk0 : ℕ → L_TAC0.Term ℕ := fun v =>
    if v = 0 then varT 0 else if v = 1 then varT 5 else varT v
  let kVal0Eq (z : L_TAC0.Term ℕ) : L_TAC0.Formula ℕ :=
    bdEx 5 (tk.subst σk0) (Ak.subst σk0 ⊓ eqF (varT 5) z)
  let finalStep (cPrev : Fin n) : L_TAC0.Formula ℕ :=
    (kVal0Eq zeroT ⊓ eqF (varT 1) (numeral cPrev.val)) ⊔
      (kVal0Eq oneT ⊓ eqF (varT 1) (numeral ((cPrev.val + 1) % n)))
  -- Bound `|u| ≤ d * |x|`, base `x = 0 → y = b ∧ u = 0`, and for `x ≠ 0`:
  -- top slot `|x| - 1` is `b`, transitions for `0 < j < |x|` follow `k(msp x j)`, and final step
  -- from slot `0` to `y` follows `k(x)`.
  ltF (varT 1) (numeral n) ⊓
    leF (lenT (varT 2)) (natMulTerm d (lenT (varT 0))) ⊓
    ((eqF (varT 0) zeroT).imp (eqF (varT 1) (numeral b) ⊓ eqF (varT 2) zeroT)) ⊓
    ((neF (varT 0) zeroT).imp
      (finOr n (fun c0 => eqF (numeral c0.val) (numeral b) ⊓
        slotIs n (varT 2) (subT (lenT (varT 0)) oneT) c0) ⊓
       finOr n (fun cLast => slotIs n (varT 2) zeroT cLast ⊓ finalStep cLast) ⊓
       bdAllLt 4 (lenT (varT 0))
         ((neF (varT 4) zeroT).imp
           (finOr n fun cPrev => finOr n fun cNext =>
             slotIs n (varT 2) (varT 4) cPrev ⊓
               slotIs n (varT 2) (subT (varT 4) oneT) cNext ⊓
               stepRel cPrev cNext))))

/-- History formula `B_f(x, y, u)` (`ArXiv_ICALP.tex:3251`, free vars `0 = x, 1 = y, 2 = u`):
`∃ w ≤ pad(1, pad(x, x)), B₁(x, w) ∧ B₂(x, y, u, w)`. -/
@[expose] def BfFormula (n b : ℕ) (Ak : L_TAC0.Formula ℕ) (tk : L_TAC0.Term ℕ) : L_TAC0.Formula ℕ :=
  bdEx 3 (padT oneT (padT (varT 0) (varT 0)))
    (subst1 1 (varT 3) B1Formula ⊓ B2Formula n b Ak tk)

/-- Corollary `esb` (`ArXiv_ICALP.tex:3282`): whenever `(Ak, tk)` `esb`-defines `k` in `TAC⁰`
(or `TAC⁰[n]`), `BfFormula n b Ak tk` is an `esb`-formula in `TAC⁰` and `TAC⁰[n]`. -/
theorem cor_esb (n b : ℕ) {Ak : L_TAC0.Formula ℕ} {tk : L_TAC0.Term ℕ}
    (hAk_esb : IsEsb tac0Spec Ak) (hAk_fv : ∀ v ∈ Ak.freeVarFinset, v ≤ 1)
    (htk_fv : ∀ v ∈ tk.varFinset, v < 1)
    (hAk_ex : Derives tac0Spec [] [allVars 1 (bdEx 1 tk Ak)])
    (hAk_uniq : Derives tac0Spec [] [allVars 1 (allVar 1 (allVar 2
      ((Ak ⊓ subst1 1 (varT 2) Ak).imp (eqF (varT 1) (varT 2)))))]) :
    IsEsb tac0Spec (BfFormula n b Ak tk) ∧ IsEsb (tac0RuleSpec n) (BfFormula n b Ak tk) := by
  have hbu_k : Derives tac0Spec [] [bdExUnique 1 tk Ak] :=
    derives_bdExUnique_of_esbDefinable hAk_fv htk_fv hAk_ex hAk_uniq
  -- Helper: `bdEx 5 (tk.subst σ) (Ak.subst σ ⊓ eqF (varT 5) z)` is `esb` when `σ 1 = varT 5`
  -- and all variables of `σ 0` are `≤ 4`.
  have hKval_esb : ∀ (σ : ℕ → L_TAC0.Term ℕ) (z : L_TAC0.Term ℕ),
      σ 1 = varT 5 → (∀ v ∈ (σ 0).varFinset, v ≤ 4) →
      IsEsb tac0Spec (bdEx 5 (tk.subst σ) (Ak.subst σ ⊓ eqF (varT 5) z)) := by
    intro σ z hσ1 hσ0
    have h50 : 5 ∉ (σ 0).varFinset := fun h => by have := hσ0 5 h; omega
    have h5t : 5 ∉ (tk.subst σ).varFinset := fun hm => by
      obtain ⟨w, hw, h5w⟩ := Finset.mem_biUnion.mp (varFinset_subst_subset tk σ hm)
      have hw0 : w = 0 := by have := htk_fv w hw; omega
      subst hw0; exact h50 h5w
    have hbuS : Derives tac0Spec [] [bdExUnique 5 (tk.subst σ) (Ak.subst σ)] := by
      have hraw := Derives.subst σ hbu_k
      have hsub_u : ∀ (u : L_TAC0.Term ℕ),
          (u.relabel (Sum.inl : ℕ → ℕ ⊕ Fin 0)).varFinsetLeft ⊆ u.varFinset := by
        intro u; induction u with
        | var w => simp [Term.relabel, Term.varFinsetLeft, Term.varFinset]
        | func f us ih =>
          intro w hw; simp only [Term.relabel, Term.varFinsetLeft, Term.varFinset,
            Finset.mem_biUnion, Finset.mem_univ, true_and] at hw ⊢
          obtain ⟨l, hl⟩ := hw; exact ⟨l, ih l hl⟩
      have h1 : (bdEx 1 tk Ak).subst σ = bdEx 5 (tk.subst σ) (Ak.subst σ) := by
        rw [bdEx_eq_exVar, exVar_subst 1 5 _ σ (fun y hy => by
          rw [Finset.mem_erase] at hy
          have hy0 : y = 0 := by
            have h2 := hy.2
            rw [fv_inf_h, Finset.mem_union] at h2
            rcases h2 with hle | hA
            · have h' := fv_leF_h _ _ hle
              simp only [varFinset_varT_h, Finset.mem_union, Finset.mem_singleton] at h'
              rcases h' with rfl | ht
              · exact absurd rfl hy.1
              · have := htk_fv y ht; omega
            · have := hAk_fv y hA; omega
          subst hy0; exact h50)]
        congr 1
        change (leF (varT 1) tk).subst _ ⊓ Ak.subst _ = _
        rw [subst_leF]
        have hteq : tk.subst (Function.update σ 1 (varT 5)) = tk.subst σ :=
          term_subst_congr fun y hy => by
            have := htk_fv y hy; simp [Function.update, show y ≠ 1 by omega]
        have hAeq : Ak.subst (Function.update σ 1 (varT 5)) = Ak.subst σ :=
          formula_subst_congr fun y _ => by
            by_cases hy : y = 1 <;> simp [Function.update, hy, hσ1]
        simp [Term.subst, Function.update, hteq, hAeq]
      set z0 := freshVar 1 tk Ak
      set z1 := freshVar 5 (tk.subst σ) (Ak.subst σ)
      have hz0_gt : 1 < z0 := freshVar_gt_var 1 tk Ak
      have hz1_gt : 5 < z1 := freshVar_gt_var 5 (tk.subst σ) (Ak.subst σ)
      have hz1_not : z1 ∉ (σ 0).varFinset := fun hm => by have := hσ0 z1 hm; omega
      have hfv_b : ∀ y ∈ (((leF (varT 1) tk ⊓ Ak) ⊓
          (leF (varT z0) tk ⊓ subst1 1 (varT z0) Ak)).imp
            (eqF (varT 1) (varT z0))).freeVarFinset, y ≤ 1 ∨ y = z0 := by
        intro y hy
        simp only [fv_imp_h, fv_inf_h, Finset.mem_union] at hy
        rcases hy with (((h | h) | (h | h)) | h)
        · have h' := fv_leF_h _ _ h
          simp only [varFinset_varT_h, Finset.mem_union, Finset.mem_singleton] at h'
          rcases h' with rfl | ht
          · omega
          · exact Or.inl (htk_fv y ht).le
        · exact Or.inl (hAk_fv y h)
        · have h' := fv_leF_h _ _ h
          simp only [varFinset_varT_h, Finset.mem_union, Finset.mem_singleton] at h'
          rcases h' with rfl | ht
          · exact Or.inr rfl
          · exact Or.inl (htk_fv y ht).le
        · obtain ⟨w, hw, hyw⟩ := Finset.mem_biUnion.mp (freeVarFinset_subst_subset Ak _ h)
          by_cases hw1 : w = 1
          · subst hw1; exact Or.inr (by simpa [Term.varFinset] using hyw)
          · have hyw' : y = w := by simpa [hw1, Term.varFinset] using hyw
            subst hyw'; exact Or.inl (hAk_fv y hw)
        · have h' := fv_eqF_h _ _ h
          simp only [varFinset_varT_h, Finset.mem_union, Finset.mem_singleton] at h'
          rcases h' with rfl | rfl
          · omega
          · exact Or.inr rfl
      have h2 : (allVar 1 (allVar z0 (((leF (varT 1) tk ⊓ Ak) ⊓
          (leF (varT z0) tk ⊓ subst1 1 (varT z0) Ak)).imp (eqF (varT 1) (varT z0))))).subst σ =
          allVar 5 (allVar z1 (((leF (varT 5) (tk.subst σ) ⊓ Ak.subst σ) ⊓
            (leF (varT z1) (tk.subst σ) ⊓ subst1 5 (varT z1) (Ak.subst σ))).imp
              (eqF (varT 5) (varT z1)))) := by
        rw [allVar_subst 1 5 _ σ (fun y hy => by
          rw [Finset.mem_erase] at hy
          have hzi := Finset.mem_erase.mp (freeVarFinset_allVar_subset z0 _ hy.2)
          have hy0 : y = 0 := by
            rcases hfv_b y hzi.2 with h1 | h2
            · omega
            · exact absurd h2 hzi.1
          subst hy0; exact h50)]
        rw [allVar_subst z0 z1 _ (Function.update σ 1 (varT 5)) (fun y hy => by
          rw [Finset.mem_erase] at hy
          have hyle : y ≤ 1 := by
            rcases hfv_b y hy.2 with h1 | h2
            · exact h1
            · exact absurd h2 hy.1
          by_cases hy1 : y = 1
          · subst hy1; simp only [Function.update_self, varFinset_varT_h, Finset.mem_singleton]
            omega
          · have hy0 : y = 0 := by omega
            subst hy0; simpa [Function.update] using hz1_not)]
        congr 2
        let σ2 := Function.update (Function.update σ 1 (varT 5)) z0 (varT z1)
        change (((leF (varT 1) tk).subst σ2 ⊓ Ak.subst σ2) ⊓
          ((leF (varT z0) tk).subst σ2 ⊓ (subst1 1 (varT z0) Ak).subst σ2)).imp
          ((eqF (varT 1) (varT z0)).subst σ2) = _
        rw [subst_leF, subst_leF, subst_eqF]
        have htk2 : tk.subst σ2 = tk.subst σ := term_subst_congr fun y hy => by
          have := htk_fv y hy; simp [σ2, Function.update, show y ≠ z0 by omega, show y ≠ 1 by omega]
        have hAk2 : Ak.subst σ2 = Ak.subst σ := formula_subst_congr fun y hy => by
          have := hAk_fv y hy
          by_cases hy1 : y = 1
          · subst hy1; simp [σ2, Function.update, show (1 : ℕ) ≠ z0 by omega, hσ1]
          · simp [σ2, Function.update, show y ≠ z0 by omega, hy1]
        have hAk2z : (subst1 1 (varT z0) Ak).subst σ2 = subst1 5 (varT z1) (Ak.subst σ) := by
          simp only [subst1, formula_subst_subst]
          refine formula_subst_congr fun y hy => ?_
          have := hAk_fv y hy
          by_cases hy1 : y = 1
          · subst hy1; simp [σ2, Term.subst, Function.update, hσ1]
          · have hy0 : y = 0 := by omega
            subst hy0
            simp only [ite_eq_right hy1, Term.subst, σ2, Function.update_of_ne (show (0 : ℕ) ≠
              z0 by omega),
              Function.update_of_ne hy1]
            exact (substTerm1_of_notMem h50).symm
        rw [htk2, hAk2, hAk2z]
        simp [σ2, Term.subst, Function.update, show (1 : ℕ) ≠ z0 by omega]
      have hbd_eq : (bdExUnique 1 tk Ak).subst σ = bdExUnique 5 (tk.subst σ) (Ak.subst σ) := by
        change (bdEx 1 tk Ak).subst σ ⊓
          (allVar 1 (allVar z0 (((leF (varT 1) tk ⊓ Ak) ⊓
            (leF (varT z0) tk ⊓ subst1 1 (varT z0) Ak)).imp
              (eqF (varT 1) (varT z0))))).subst σ = _
        rw [h1, h2]; rfl
      change Derives tac0Spec [] [(bdExUnique 1 tk Ak).subst σ] at hraw
      rwa [hbd_eq] at hraw
    exact .exUniqueEx h5t (hAk_esb.subst σ) (.equal _ _) hbuS
  have hB2_esb : IsEsb tac0Spec (B2Formula n b Ak tk) := by
    have hk_sub : ∀ z : L_TAC0.Term ℕ,
        IsEsb tac0Spec (bdEx 5 (tk.subst fun v => if v = 0 then mspT (varT 0) (varT 4)
            else if v = 1 then varT 5 else varT v)
          (Ak.subst (fun v => if v = 0 then mspT (varT 0) (varT 4)
            else if v = 1 then varT 5 else varT v) ⊓ eqF (varT 5) z)) := fun z =>
      hKval_esb _ z rfl (fun v hv => by simp [mspT_eq_func, Term.varFinset] at hv; omega)
    have hk0_sub : ∀ z : L_TAC0.Term ℕ,
        IsEsb tac0Spec (bdEx 5 (tk.subst fun v => if v = 0 then varT 0
            else if v = 1 then varT 5 else varT v)
          (Ak.subst (fun v => if v = 0 then varT 0
            else if v = 1 then varT 5 else varT v) ⊓ eqF (varT 5) z)) := fun z =>
      hKval_esb _ z rfl (fun v hv => by simp [Term.varFinset] at hv; omega)
    exact ((((IsEsb.lt _ _).and (.le _ _)).and
      ((IsEsb.equal _ _).imp ((IsEsb.equal _ _).and (IsEsb.equal _ _)))).and
      ((IsEsb.equal _ _).not.imp
        (((IsEsb.finOr fun _ => (IsEsb.equal _ _).and (slotIs_isSbf _ _ _ _).isEsb).and
          (IsEsb.finOr fun _ => (slotIs_isSbf _ _ _ _).isEsb.and
            (((hk0_sub zeroT).and (IsEsb.equal _ _)).or
              ((hk0_sub oneT).and (IsEsb.equal _ _))))).and
          (IsEsb.sbdAllLt (by simp [Term.varFinset]) ((IsEsb.equal _ _).not.imp
            (IsEsb.finOr fun _ => IsEsb.finOr fun _ =>
              (((slotIs_isSbf _ _ _ _).isEsb.and (slotIs_isSbf _ _ _ _).isEsb).and
                (((hk_sub zeroT).and (IsEsb.equal _ _)).or
                  ((hk_sub oneT).and (IsEsb.equal _ _))))))))))
  -- Derive `bdExUnique 3 (padT oneT (padT (varT 0) (varT 0))) (subst1 1 (varT 3) B1Formula)`
  -- from `prop_existsUnique_B1`!
  have hB1_uniq3 : Derives tac0Spec []
      [bdExUnique 3 (padT oneT (padT (varT 0) (varT 0))) (subst1 1 (varT 3) B1Formula)] := by
    let s : L_TAC0.Term ℕ := padT (varT 0) (varT 0)
    have h0 : Derives tac0Spec [] [bdExUnique 1 (padT oneT s) B1Formula] := by
      let φ0 : (tacLang tac0Spec.hasCmod).Formula ℕ := bdExUnique 1 (padT oneT s) B1Formula
      have hself : subst1 0 (varT (b := tac0Spec.hasCmod) 0) φ0 = φ0 := by
        have hfn : (fun y => if y = 0 then (varT (b := tac0Spec.hasCmod) 0) else varT y) =
            Term.var := by
          funext y; by_cases hy : y = 0 <;> simp [hy]
        change BoundedFormula.subst _ _ = _; rw [hfn, formula_subst_var]
      have h1 : Derives tac0Spec [allVar 0 φ0] [φ0] := by
        refine .allL (T := tac0Spec) 0 (varT (b := tac0Spec.hasCmod) 0) φ0 ?_
        rw [hself]; exact .id _
      exact .cut (allVar 0 φ0)
        (Derives.permR (List.Perm.swap _ _ _) (Derives.weakR _ prop_existsUnique_B1)) h1
    have hs_fv : ∀ v, v ∈ s.varFinset → v = 0 := fun v hv => by
      simp only [s, varFinset_padT_h, varFinset_varT_h, Finset.union_idempotent,
        Finset.mem_singleton] at hv
      exact hv
    have hpad1s_fv : ∀ v, v ∈ (padT oneT s).varFinset → v = 0 := fun v hv => by
      simp only [varFinset_padT_h, varFinset_oneT_h, Finset.empty_union] at hv
      exact hs_fv v hv
    have hB1_fv : ∀ v ∈ B1Formula.freeVarFinset, v ≤ 1 := fun v hv => by
      simp only [B1Formula_eq_formula, fv_inf_h, Finset.mem_union] at hv
      rcases hv with (hle | hne) | hall
      · have h' := fv_leF_h _ _ hle
        simp only [varFinset_varT_h, Finset.mem_union, Finset.mem_singleton] at h'
        rcases h' with rfl | h0
        · omega
        · have := hpad1s_fv v h0; omega
      · have h' := fv_neF_h _ _ hne
        simp only [varFinset_varT_h, Finset.mem_union, Finset.mem_singleton] at h'
        rcases h' with rfl | h0
        · omega
        · have := hpad1s_fv v h0; omega
      · have hsub := Finset.mem_erase.mp (freeVarFinset_allVar_subset 2 _ hall)
        have hbody := hsub.2
        simp only [fv_imp_h, fv_iff_h, fv_sup_h, fv_inf_h, Finset.mem_union] at hbody
        rcases hbody with hle | (hne | (hb | (h1 | (h2 | h3))))
        · have h' := fv_leF_h _ _ hle
          simp only [varFinset_varT_h, varFinset_lenT_h, Finset.mem_union,
            Finset.mem_singleton] at h'
          rcases h' with rfl | h0
          · exact absurd rfl hsub.1
          · have := hs_fv v h0; omega
        · have h' := fv_neF_h _ _ hne
          simp only [varFinset_varT_h, varFinset_lenT_h, Finset.mem_union,
            Finset.mem_singleton] at h'
          rcases h' with rfl | h0
          · exact absurd rfl hsub.1
          · have := hs_fv v h0; omega
        · have h' := fv_eqF_h _ _ hb
          simp only [varFinset_bitT_h, varFinset_varT_h, varFinset_oneT_h, Finset.union_empty,
            Finset.mem_union, Finset.mem_singleton] at h'
          rcases h' with rfl | rfl
          · omega
          · exact absurd rfl hsub.1
        · have h' := fv_eqF_h _ _ h1
          simp only [varFinset_mod2T_h, varFinset_varT_h, varFinset_oneT_h, Finset.union_empty,
            Finset.mem_singleton] at h'
          exact absurd h' hsub.1
        · have h' := fv_eqF_h _ _ h2
          simp only [varFinset_mod2T_h, varFinset_varT_h, varFinset_zeroT_h, Finset.union_empty,
            Finset.mem_singleton] at h'
          exact absurd h' hsub.1
        · have h' := fv_eqF_h _ _ h3
          simp only [varFinset_bitT_h, varFinset_div2T_h, varFinset_varT_h, varFinset_oneT_h,
            Finset.union_empty, Finset.mem_union, Finset.mem_singleton] at h'
          rcases h' with rfl | rfl
          · omega
          · exact absurd rfl hsub.1
    have hraw := Derives.subst (fun v => if v = 1 then varT 3 else varT v) h0
    have h1 : (bdEx 1 (padT oneT s) B1Formula).subst (fun v => if v = 1 then varT 3 else varT v) =
        bdEx 3 (padT oneT s) (subst1 1 (varT 3) B1Formula) := by
      rw [bdEx_eq_exVar, exVar_subst 1 3 _ _ (fun y hy => by
        rw [Finset.mem_erase] at hy
        have hy0 : y = 0 := by
          have h2 := hy.2
          rw [fv_inf_h, Finset.mem_union] at h2
          rcases h2 with hle | hB
          · have h' := fv_leF_h _ _ hle
            simp only [varFinset_varT_h, Finset.mem_union, Finset.mem_singleton] at h'
            rcases h' with rfl | h0
            · exact absurd rfl hy.1
            · exact hpad1s_fv y h0
          · have := hB1_fv y hB; omega
        subst hy0; simp [Term.varFinset])]
      congr 1
      change (leF (varT 1) (padT oneT s)).subst _ ⊓ B1Formula.subst _ = _
      rw [subst_leF]
      have hB1_eq : B1Formula.subst
          (Function.update (fun v => if v = 1 then varT 3 else varT v) 1 (varT 3)) =
          subst1 1 (varT 3) B1Formula :=
        formula_subst_congr fun y _ => by by_cases hy : y = 1 <;> simp [Function.update, hy]
      rw [hB1_eq]
      simp only [s, subst_padT_h, subst_oneT_h, subst_varT_h, Function.update_self,
        Function.update_of_ne (show (0 : ℕ) ≠ 1 by omega), show (0 : ℕ) ≠ 1 by omega, ↓reduceIte]
    set z0 := freshVar 1 (padT oneT s) B1Formula
    set z1 := freshVar 3 (padT oneT s) (subst1 1 (varT 3) B1Formula)
    have hz0_gt : 1 < z0 := freshVar_gt_var 1 (padT oneT s) B1Formula
    have hz1_gt : 3 < z1 := freshVar_gt_var 3 (padT oneT s) (subst1 1 (varT 3) B1Formula)
    have hfv_b : ∀ y ∈ (((leF (varT 1) (padT oneT s) ⊓ B1Formula) ⊓
        (leF (varT z0) (padT oneT s) ⊓ subst1 1 (varT z0) B1Formula)).imp
          (eqF (varT 1) (varT z0))).freeVarFinset, y ≤ 1 ∨ y = z0 := by
      intro y hy
      simp only [fv_imp_h, fv_inf_h, Finset.mem_union] at hy
      rcases hy with (((h | h) | (h | h)) | h)
      · have h' := fv_leF_h _ _ h
        simp only [varFinset_varT_h, Finset.mem_union, Finset.mem_singleton] at h'
        rcases h' with rfl | h0
        · omega
        · have := hpad1s_fv y h0; omega
      · exact Or.inl (hB1_fv y h)
      · have h' := fv_leF_h _ _ h
        simp only [varFinset_varT_h, Finset.mem_union, Finset.mem_singleton] at h'
        rcases h' with rfl | h0
        · exact Or.inr rfl
        · have := hpad1s_fv y h0; omega
      · obtain ⟨w, hw, hyw⟩ := Finset.mem_biUnion.mp (freeVarFinset_subst_subset B1Formula _ h)
        by_cases hw1 : w = 1
        · subst hw1; exact Or.inr (by simpa [Term.varFinset] using hyw)
        · have hyw' : y = w := by simpa [hw1, Term.varFinset] using hyw
          subst hyw'; exact Or.inl (hB1_fv y hw)
      · have h' := fv_eqF_h _ _ h
        simp only [varFinset_varT_h, Finset.mem_union, Finset.mem_singleton] at h'
        rcases h' with rfl | rfl
        · omega
        · exact Or.inr rfl
    have h2 : (allVar 1 (allVar z0 (((leF (varT 1) (padT oneT s) ⊓ B1Formula) ⊓
        (leF (varT z0) (padT oneT s) ⊓ subst1 1 (varT z0) B1Formula)).imp
          (eqF (varT 1) (varT z0))))).subst (fun v => if v = 1 then varT 3 else varT v) =
        allVar 3 (allVar z1 (((leF (varT 3) (padT oneT s) ⊓ subst1 1 (varT 3) B1Formula) ⊓
          (leF (varT z1) (padT oneT s) ⊓ subst1 3 (varT z1) (subst1 1 (varT 3) B1Formula))).imp
            (eqF (varT 3) (varT z1)))) := by
      rw [allVar_subst 1 3 _ _ (fun y hy => by
        rw [Finset.mem_erase] at hy
        have hzi := Finset.mem_erase.mp (freeVarFinset_allVar_subset z0 _ hy.2)
        have hy0 : y = 0 := by
          rcases hfv_b y hzi.2 with h1 | h2
          · omega
          · exact absurd h2 hzi.1
        subst hy0; simp [Term.varFinset])]
      rw [allVar_subst z0 z1 _ _ (fun y hy => by
        rw [Finset.mem_erase] at hy
        have hyle : y ≤ 1 := by
          rcases hfv_b y hy.2 with h1 | h2
          · exact h1
          · exact absurd h2 hy.1
        by_cases hy1 : y = 1
        · subst hy1; simp only [Function.update_self, varFinset_varT_h, Finset.mem_singleton]
          omega
        · have hy0 : y = 0 := by omega
          subst hy0
          simp only [Function.update_of_ne (show (0 : ℕ) ≠ 1 by omega),
            show (0 : ℕ) ≠ 1 by omega, ↓reduceIte, varFinset_varT_h, Finset.mem_singleton]
          omega)]
      congr 2
      let σ2 := Function.update (Function.update
        (fun v => if v = 1 then (varT 3 : L_TAC0.Term ℕ) else varT v) 1 (varT 3)) z0 (varT z1)
      change (((leF (varT 1) (padT oneT s)).subst σ2 ⊓ B1Formula.subst σ2) ⊓
        ((leF (varT z0) (padT oneT s)).subst σ2 ⊓ (subst1 1 (varT z0) B1Formula).subst σ2)).imp
        ((eqF (varT 1) (varT z0)).subst σ2) = _
      rw [subst_leF, subst_leF, subst_eqF]
      have hB1_2 : B1Formula.subst σ2 = subst1 1 (varT 3) B1Formula :=
        formula_subst_congr fun y hy => by
          have := hB1_fv y hy
          by_cases hy1 : y = 1
          · subst hy1; simp [σ2, Function.update, show (1 : ℕ) ≠ z0 by omega]
          · simp [σ2, Function.update, show y ≠ z0 by omega, hy1]
      have hB1_2z : (subst1 1 (varT z0) B1Formula).subst σ2 =
          subst1 3 (varT z1) (subst1 1 (varT 3) B1Formula) := by
        simp only [subst1, formula_subst_subst]
        refine formula_subst_congr fun y hy => ?_
        have := hB1_fv y hy
        by_cases hy1 : y = 1
        · subst hy1; simp [σ2, Term.subst, Function.update]
        · have hy0 : y = 0 := by omega
          subst hy0; simp [σ2, Term.subst, Function.update, show (0 : ℕ) ≠ z0 by omega]
      rw [hB1_2, hB1_2z]
      simp only [σ2, s, subst_padT_h, subst_oneT_h, subst_varT_h, Function.update_self,
        Function.update_of_ne (show (1 : ℕ) ≠ z0 by omega),
        Function.update_of_ne (show (0 : ℕ) ≠ z0 by omega),
        Function.update_of_ne (show (0 : ℕ) ≠ 1 by omega),
        show (0 : ℕ) ≠ 1 by omega, ↓reduceIte]
    have hbd_eq : (bdExUnique 1 (padT oneT s) B1Formula).subst
        (fun v => if v = 1 then varT 3 else varT v) =
        bdExUnique 3 (padT oneT s) (subst1 1 (varT 3) B1Formula) := by
      change (bdEx 1 (padT oneT s) B1Formula).subst _ ⊓
        (allVar 1 (allVar z0 (((leF (varT 1) (padT oneT s) ⊓ B1Formula) ⊓
          (leF (varT z0) (padT oneT s) ⊓ subst1 1 (varT z0) B1Formula)).imp
            (eqF (varT 1) (varT z0))))).subst _ = _
      rw [h1, h2]; rfl
    change Derives tac0Spec [] [(bdExUnique 1 (padT oneT s) B1Formula).subst
      (fun v => if v = 1 then varT 3 else varT v)] at hraw
    rwa [hbd_eq] at hraw
  have hBf_esb : IsEsb tac0Spec (BfFormula n b Ak tk) :=
    .exUniqueEx (by simp [padT_eq_func, oneT_eq_func, Term.varFinset])
      (B1Formula_isSbf.isEsb.subst1 1 (varT 3)) hB2_esb hB1_uniq3
  exact ⟨hBf_esb, (tac0Rule_esb_iff_tac0_esb n).mpr hBf_esb⟩

/-- Proposition `phif` (`ArXiv_ICALP.tex:3268`): in the standard model `ℕ`, for `n > 1`, `b < n`,
and `{0, 1}`-valued `k` defined by `(Ak, tk)` in `TAC⁰`, `BfFormula n b Ak tk` holds at
`(x, y, u)` iff `y = pindModFun n b k x` and `u = histModSeq n b k x`. -/
theorem prop_phif {n b : ℕ} (hn : 1 < n) (hb : b < n) {k : ℕ → ℕ} (hk01 : ∀ x, k x ≤ 1)
    {Ak : L_TAC0.Formula ℕ} {tk : L_TAC0.Term ℕ}
    (hAk_fv : ∀ v ∈ Ak.freeVarFinset, v ≤ 1) (htk_fv : ∀ v ∈ tk.varFinset, v < 1)
    (hAk_ex : Derives tac0Spec [] [allVars 1 (bdEx 1 tk Ak)])
    (hAk_uniq : Derives tac0Spec [] [allVars 1 (allVar 1 (allVar 2
      ((Ak ⊓ subst1 1 (varT 2) Ak).imp (eqF (varT 1) (varT 2)))))])
    (hAk_nat : ∀ x : ℕ, let _ := tac0NatStruct
      Ak.Realize (fun v => if v = 0 then x else if v = 1 then k x else 0))
    (ρ : ℕ → ℕ) :
    (let _ := tac0NatStruct; (BfFormula n b Ak tk).Realize ρ) ↔
      ρ 1 = pindModFun n b k (ρ 0) ∧ ρ 2 = histModSeq n b k (ρ 0) := by
  let _ := tacNatStruct false 0
  change (BfFormula n b Ak tk).Realize ρ ↔ _
  have hrel_le : ∀ a c : ℕ,
      @Structure.RelMap (tacLang false) ℕ (tacNatStruct false 0) 2 TacRel.le ![a, c] ↔ a ≤ c :=
    fun _ _ => Iff.rfl
  -- First establish `k`-evaluation equivalence on `ℕ` from `hAk_ex`, `hAk_uniq`, `hAk_nat`.
  have hk_spec : ∀ x v : ℕ,
      (v ≤ tk.realize (fun u => if u = 0 then x else 0) ∧
        Ak.Realize (fun u => if u = 0 then x else if u = 1 then v else 0)) ↔ v = k x := by
    intro x v
    have hle_k : k x ≤ tk.realize (fun u => if u = 0 then x else 0) := by
      obtain ⟨_, hm, hr⟩ := tac0_nat_sound hAk_ex (fun _ => 0) (fun _ h => nomatch h)
      rw [List.mem_singleton.mp hm] at hr
      change (allVars 1 (bdEx 1 tk Ak)).Realize (fun _ => 0) at hr
      rw [realize_allVars] at hr
      obtain ⟨w, hle, hAw⟩ :=
        (realize_bdEx (fun h => by have := htk_fv 1 h; omega) _).mp (hr ![x])
      obtain ⟨_, hmU, hrU⟩ := tac0_nat_sound hAk_uniq (fun _ => 0) (fun _ h => nomatch h)
      rw [List.mem_singleton.mp hmU] at hrU
      change (allVars 1 (allVar 1 (allVar 2
        ((Ak ⊓ subst1 1 (varT 2) Ak).imp (eqF (varT 1) (varT 2)))))).Realize (fun _ => 0) at hrU
      rw [realize_allVars] at hrU
      have hu := hrU ![x]; simp only [realize_allVar] at hu
      have hu' := hu w (k x)
      simp only [Formula.realize_imp, Formula.realize_inf, eqF_eq_equal, Formula.realize_equal,
        realize_subst1, Term.realize_var, Function.update_self] at hu'
      have h1 : Ak.Realize (Function.update (Function.update
          (fun u => if h : u < 1 then (![x] : Fin 1 → ℕ) ⟨u, h⟩ else 0) 1 w) 2 (k x)) :=
        (formula_realize_congr fun u hu => by
          have := hAk_fv u hu; simp [Function.update, show u ≠ 2 by omega]).mp hAw
      have h2 : Ak.Realize (Function.update (Function.update (Function.update
          (fun u => if h : u < 1 then (![x] : Fin 1 → ℕ) ⟨u, h⟩ else 0) 1 w) 2 (k x)) 1 (k x)) :=
        (formula_realize_congr fun u hu => by
          have := hAk_fv u hu
          by_cases hu0 : u = 0
          · subst hu0; simp [Function.update]
          · have hu1 : u = 1 := by omega
            subst hu1; simp [Function.update]).mp (hAk_nat x)
      have hweq : w = k x := by simpa [Function.update] using hu' ⟨h1, h2⟩
      have hteq : tk.realize (fun u => if h : u < 1 then (![x] : Fin 1 → ℕ) ⟨u, h⟩ else 0) =
          tk.realize (fun u => if u = 0 then x else 0) :=
        term_realize_congr fun u hu => by have := htk_fv u hu; simp [show u = 0 by omega]
      rw [← hteq, ← hweq]; exact hle
    constructor
    · rintro ⟨_, hAv⟩
      obtain ⟨_, hmU, hrU⟩ := tac0_nat_sound hAk_uniq (fun _ => 0) (fun _ h => nomatch h)
      rw [List.mem_singleton.mp hmU] at hrU
      change (allVars 1 (allVar 1 (allVar 2
        ((Ak ⊓ subst1 1 (varT 2) Ak).imp (eqF (varT 1) (varT 2)))))).Realize (fun _ => 0) at hrU
      rw [realize_allVars] at hrU
      have hu := hrU ![x]; simp only [realize_allVar] at hu
      have hu' := hu v (k x)
      simp only [Formula.realize_imp, Formula.realize_inf, eqF_eq_equal, Formula.realize_equal,
        realize_subst1, Term.realize_var, Function.update_self] at hu'
      have h1 : Ak.Realize (Function.update (Function.update
          (fun u => if h : u < 1 then (![x] : Fin 1 → ℕ) ⟨u, h⟩ else 0) 1 v) 2 (k x)) :=
        (formula_realize_congr fun u hu => by
          have := hAk_fv u hu
          by_cases hu0 : u = 0
          · subst hu0; simp [Function.update]
          · have hu1 : u = 1 := by omega
            subst hu1; simp [Function.update]).mp hAv
      have h2 : Ak.Realize (Function.update (Function.update (Function.update
          (fun u => if h : u < 1 then (![x] : Fin 1 → ℕ) ⟨u, h⟩ else 0) 1 v) 2 (k x)) 1 (k x)) :=
        (formula_realize_congr fun u hu => by
          have := hAk_fv u hu
          by_cases hu0 : u = 0
          · subst hu0; simp [Function.update]
          · have hu1 : u = 1 := by omega
            subst hu1; simp [Function.update]).mp (hAk_nat x)
      simpa [Function.update] using hu' ⟨h1, h2⟩
    · rintro rfl; exact ⟨hle_k, hAk_nat x⟩
  -- Helper: `pindModFun n b k x < n` and `len (histModSeq n b k x) ≤ len n * len x`
  -- and slot characterization of `histModSeq n b k x`.
  have hpind_lt : ∀ x, pindModFun n b k x < n := fun x => by
    cases x with
    | zero => simp only [pindModFun_zero]; exact hb
    | succ x => simp only [pindModFun_succ, stepModN_eq_mod]; exact Nat.mod_lt _ (by omega)
  have hhist_lt : ∀ x, histModSeq n b k x < 2 ^ (len n * len x) := fun x => by
    induction x using Nat.strong_induction_on with
    | ind x ih =>
      cases x with
      | zero => simp [len_zero]
      | succ m =>
        have hlt_half : (m + 1) / 2 < m + 1 := Nat.div_lt_self (by omega) (by omega)
        have hih := ih ((m + 1) / 2) hlt_half
        have hlen_eq : len (m + 1) = len ((m + 1) / 2) + 1 :=
          len_eq_len_div_two_add_one (by omega)
        have hval_lt : pindModFun n b k ((m + 1) / 2) < 2 ^ len n :=
          (hpind_lt _).trans (lt_two_pow_len n)
        simp only [histModSeq_succ, pad_eq_mul, hlen_eq, Nat.mul_succ, pow_add]
        rw [mul_comm (2 ^ (len n * len ((m + 1) / 2))) (2 ^ len n)]
        have h1 : histModSeq n b k ((m + 1) / 2) + 1 ≤ 2 ^ (len n * len ((m + 1) / 2)) := hih
        calc 2 ^ len n * histModSeq n b k ((m + 1) / 2) + pindModFun n b k ((m + 1) / 2)
            < 2 ^ len n * histModSeq n b k ((m + 1) / 2) + 2 ^ len n :=
              Nat.add_lt_add_left hval_lt _
          _ = 2 ^ len n * (histModSeq n b k ((m + 1) / 2) + 1) := by ring
          _ ≤ 2 ^ len n * 2 ^ (len n * len ((m + 1) / 2)) := Nat.mul_le_mul_left _ h1
  have hhist_slot : ∀ x j, j < len x →
      (histModSeq n b k x / 2 ^ (j * len n)) % 2 ^ len n =
        pindModFun n b k (msp x (j + 1)) := fun x => by
    induction x using Nat.strong_induction_on with
    | ind x ih =>
      intro j hj
      cases x with
      | zero => simp [len_zero] at hj
      | succ m =>
        have hlt_half : (m + 1) / 2 < m + 1 := Nat.div_lt_self (by omega) (by omega)
        have hval_lt : pindModFun n b k ((m + 1) / 2) < 2 ^ len n :=
          (hpind_lt _).trans (lt_two_pow_len n)
        simp only [histModSeq_succ, pad_eq_mul]
        cases j with
        | zero =>
          simp only [zero_mul, pow_zero, Nat.div_one, Nat.mul_add_mod, Nat.mod_eq_of_lt hval_lt,
            msp_eq_div, zero_add, pow_one]
        | succ j' =>
          have hlen_eq : len (m + 1) = len ((m + 1) / 2) + 1 :=
            len_eq_len_div_two_add_one (by omega)
          have hpow : 2 ^ ((j' + 1) * len n) = 2 ^ len n * 2 ^ (j' * len n) := by
            rw [Nat.succ_mul, pow_add, mul_comm]
          rw [hpow, ← Nat.div_div_eq_div_mul, Nat.mul_add_div (Nat.two_pow_pos _),
            Nat.div_eq_of_lt hval_lt, add_zero]
          have hmsp : msp ((m + 1) / 2) (j' + 1) = msp (m + 1) (j' + 2) := by
            simp only [msp_eq_div, Nat.div_div_eq_div_mul, ← pow_succ']
          rw [ih ((m + 1) / 2) hlt_half j' (by omega), hmsp]
  -- Eliminate `∃ w ≤ pad(1, pad(x, x)), B1(x, w) ∧ B2` using `B1Formula_realize_nat`!
  have h3pad : 3 ∉ (padT oneT (padT (varT 0) (varT 0)) : L_TAC0.Term ℕ).varFinset := by
    simp only [varFinset_padT_h, varFinset_oneT_h, varFinset_varT_h,
      Finset.empty_union, Finset.union_idempotent, Finset.mem_singleton]
    omega
  rw [BfFormula, realize_bdEx h3pad]
  simp only [hrel_le, Formula.realize_inf]
  have hB1_step : (∃ w, w ≤ (padT oneT (padT (varT 0) (varT 0)) : L_TAC0.Term ℕ).realize ρ ∧
      ((subst1 1 (varT 3) B1Formula).Realize (Function.update ρ 3 w) ∧
        (B2Formula n b Ak tk).Realize (Function.update ρ 3 w))) ↔
      (B2Formula n b Ak tk).Realize ρ := by
    have hB2_no3 : ∀ w, (B2Formula n b Ak tk).Realize (Function.update ρ 3 w) ↔
        (B2Formula n b Ak tk).Realize ρ := fun w =>
      formula_realize_congr fun v hv => by
        have hvne3 : v ≠ 3 := by
          intro heq; subst heq
          have hfinOr : ∀ {m} (f : Fin m → L_TAC0.Formula ℕ),
              3 ∈ (finOr m f).freeVarFinset → ∃ i, 3 ∈ (f i).freeVarFinset := by
            intro m f; induction m with
            | zero => simp [finOr, BoundedFormula.freeVarFinset]
            | succ k ihk =>
              intro h
              change 3 ∈ (finOr k (fun i => f i.castSucc) ⊔ f (Fin.last k)).freeVarFinset at h
              rw [fv_sup_h, Finset.mem_union] at h
              rcases h with h1 | h2
              · obtain ⟨i, hi⟩ := ihk _ h1; exact ⟨i.castSucc, hi⟩
              · exact ⟨Fin.last k, h2⟩
          have hslot_fv : ∀ (u j : L_TAC0.Term ℕ) (c : Fin n),
              3 ∉ u.varFinset → 3 ∉ j.varFinset → 3 ∉ (slotIs n u j c).freeVarFinset := by
            intro u j c hu hj hm
            have hfinAnd : ∀ {m} (f : Fin m → L_TAC0.Formula ℕ),
                3 ∈ (finAnd m f).freeVarFinset → ∃ r, 3 ∈ (f r).freeVarFinset := by
              intro m f; induction m with
              | zero => simp [finAnd, BoundedFormula.freeVarFinset]
              | succ k ihk =>
                intro h
                change 3 ∈ (finAnd k (fun r => f r.castSucc) ⊓ f (Fin.last k)).freeVarFinset at h
                rw [fv_inf_h, Finset.mem_union] at h
                rcases h with h1 | h2
                · obtain ⟨r, hr⟩ := ihk _ h1; exact ⟨r.castSucc, hr⟩
                · exact ⟨Fin.last k, h2⟩
            obtain ⟨r, hr⟩ := hfinAnd _ hm
            have hr' := fv_eqF_h _ _ hr
            rw [Finset.mem_union] at hr'
            rcases hr' with ha | hb
            · simp only [varFinset_bitT_h, varFinset_addT_h, numeral_varFinset, Finset.union_empty,
                Finset.mem_union] at ha
              rcases ha with h1 | h2
              · exact hu h1
              · exact hj (natMulTerm_varFinset _ _ h2)
            · split_ifs at hb
              · simp at hb
              · simp at hb
          have hk_fv : ∀ (σ : ℕ → L_TAC0.Term ℕ) (z : L_TAC0.Term ℕ),
              3 ∉ (σ 0).varFinset → σ 1 = varT 5 → 3 ∉ z.varFinset →
              3 ∉ (bdEx 5 (tk.subst σ) (Ak.subst σ ⊓ eqF (varT 5) z)).freeVarFinset := by
            intro σ z h30 hσ1 h3z hm
            have hsub := Finset.mem_erase.mp (freeVarFinset_exVar_subset 5 _ hm)
            have h2 := hsub.2
            simp only [fv_inf_h, Finset.mem_union] at h2
            rcases h2 with hle | (hA | heq)
            · have h' := fv_leF_h _ _ hle
              simp only [varFinset_varT_h, Finset.mem_union, Finset.mem_singleton] at h'
              rcases h' with h5 | ht
              · omega
              · obtain ⟨w, hw, h3w⟩ := Finset.mem_biUnion.mp (varFinset_subst_subset tk σ ht)
                have hw0 : w = 0 := by have := htk_fv w hw; omega
                subst hw0; exact h30 h3w
            · obtain ⟨w, hw, h3w⟩ := Finset.mem_biUnion.mp (freeVarFinset_subst_subset Ak σ hA)
              have hw1 := hAk_fv w hw
              by_cases hw0 : w = 0
              · subst hw0; exact h30 h3w
              · have : w = 1 := by omega
                subst this; rw [hσ1] at h3w; simp at h3w
            · have h' := fv_eqF_h _ _ heq
              simp only [varFinset_varT_h, Finset.mem_union, Finset.mem_singleton] at h'
              rcases h' with h5 | hz
              · omega
              · exact h3z hz
          simp only [B2Formula, fv_inf_h, fv_imp_h, Finset.mem_union] at hv
          rcases hv with
            ((((h1a | h1b) | h2) | (h3a | (h3b | h3c))) | (h4a | ((hor1 | hor2) | hall)))
          · have h' := fv_leF_h _ _ h1a
            simp only [varFinset_varT_h, numeral_varFinset, Finset.union_empty,
              Finset.mem_singleton] at h'
            omega
          · have h' := fv_neF_h _ _ h1b
            simp only [varFinset_varT_h, numeral_varFinset, Finset.union_empty,
              Finset.mem_singleton] at h'
            omega
          · have h' := fv_leF_h _ _ h2
            simp only [varFinset_lenT_h, varFinset_varT_h, Finset.mem_union,
              Finset.mem_singleton] at h'
            rcases h' with h2' | hm
            · omega
            · have := natMulTerm_varFinset _ _ hm
              simp at this
          · have h' := fv_eqF_h _ _ h3a
            simp only [varFinset_varT_h, varFinset_zeroT_h, Finset.union_empty,
              Finset.mem_singleton] at h'
            omega
          · have h' := fv_eqF_h _ _ h3b
            simp only [varFinset_varT_h, numeral_varFinset, Finset.union_empty,
              Finset.mem_singleton] at h'
            omega
          · have h' := fv_eqF_h _ _ h3c
            simp only [varFinset_varT_h, varFinset_zeroT_h, Finset.union_empty,
              Finset.mem_singleton] at h'
            omega
          · have h' := fv_neF_h _ _ h4a
            simp only [varFinset_varT_h, varFinset_zeroT_h, Finset.union_empty,
              Finset.mem_singleton] at h'
            omega
          · obtain ⟨c, hc⟩ := hfinOr _ hor1
            rw [fv_inf_h, Finset.mem_union] at hc
            rcases hc with heq | hsl
            · have h' := fv_eqF_h _ _ heq
              simp [numeral_varFinset] at h'
            · exact hslot_fv _ _ c (by simp) (by simp) hsl
          · obtain ⟨c, hc⟩ := hfinOr _ hor2
            rw [fv_inf_h, Finset.mem_union] at hc
            rcases hc with hsl | hst
            · exact hslot_fv _ _ c (by simp) (by simp) hsl
            · simp only [fv_sup_h, fv_inf_h, Finset.mem_union] at hst
              rcases hst with (hk0 | heq0) | (hk1 | heq1)
              · exact hk_fv _ zeroT (by simp) rfl (by simp) hk0
              · have h' := fv_eqF_h _ _ heq0
                simp only [varFinset_varT_h, numeral_varFinset, Finset.union_empty,
                  Finset.mem_singleton] at h'
                omega
              · exact hk_fv _ oneT (by simp) rfl (by simp) hk1
              · have h' := fv_eqF_h _ _ heq1
                simp only [varFinset_varT_h, numeral_varFinset, Finset.union_empty,
                  Finset.mem_singleton] at h'
                omega
          · have hsub := Finset.mem_erase.mp (freeVarFinset_allVar_subset 4 _ hall)
            have h2 := hsub.2
            simp only [fv_imp_h, Finset.mem_union] at h2
            rcases h2 with hle | (hne | (hne0 | hor))
            · have h' := fv_leF_h _ _ hle
              simp at h'
            · have h' := fv_neF_h _ _ hne
              simp at h'
            · have h' := fv_neF_h _ _ hne0
              simp at h'
            · obtain ⟨c1, hc1⟩ := hfinOr _ hor
              obtain ⟨c2, hc2⟩ := hfinOr _ hc1
              simp only [fv_inf_h, fv_sup_h, Finset.mem_union] at hc2
              rcases hc2 with (hs1 | hs2) | ((hk0 | heq0) | (hk1 | heq1))
              · exact hslot_fv _ _ c1 (by simp) (by simp) hs1
              · exact hslot_fv _ _ c2 (by simp) (by simp) hs2
              · exact hk_fv _ zeroT (by simp) rfl (by simp) hk0
              · have h' := fv_eqF_h _ _ heq0; simp [numeral_varFinset] at h'
              · exact hk_fv _ oneT (by simp) rfl (by simp) hk1
              · have h' := fv_eqF_h _ _ heq1; simp [numeral_varFinset] at h'
        simp [Function.update, hvne3]
    constructor
    · rintro ⟨w, _, _, hB2⟩; exact (hB2_no3 w).mp hB2
    · intro hB2
      refine ⟨encodeBitHist (ρ 0), ?_, ?_, (hB2_no3 _).mpr hB2⟩
      · have hlen_pad : len (pad (ρ 0) (ρ 0)) = 2 * len (ρ 0) := by
          by_cases hx : ρ 0 = 0
          · simp [hx, pad_eq_mul, len_zero]
          · simp only [pad_eq_mul]
            have hpos := len_pos_of_ne_zero hx
            have h1 : 2 ^ (2 * len (ρ 0) - 1) ≤ 2 ^ len (ρ 0) * ρ 0 := by
              calc 2 ^ (2 * len (ρ 0) - 1) = 2 ^ len (ρ 0) * 2 ^ (len (ρ 0) - 1) := by
                    rw [← pow_add]; congr 1; omega
                _ ≤ 2 ^ len (ρ 0) * ρ 0 :=
                  Nat.mul_le_mul_left _ (two_pow_len_sub_one_le (Nat.pos_of_ne_zero hx))
            have h2 : 2 ^ len (ρ 0) * ρ 0 < 2 ^ (2 * len (ρ 0)) := by
              rw [show 2 * len (ρ 0) = len (ρ 0) + len (ρ 0) by omega, pow_add]
              exact Nat.mul_lt_mul_of_pos_left (lt_two_pow_len _) (Nat.two_pow_pos _)
            have hle := len_le_iff_lt_two_pow.mpr h2
            have hge := lt_len_iff_two_pow_le.mpr h1
            omega
        rw [realize_padT_nat, realize_oneT_nat, realize_padT_nat]
        simp only [Term.realize_var]
        rw [pad_eq_mul, mul_one, hlen_pad]
        exact (encodeBitHist_lt (ρ 0)).le
      · rw [realize_subst1]
        have hB1 := (B1Formula_realize_nat (Function.update
          (Function.update ρ 3 (encodeBitHist (ρ 0))) 1 (encodeBitHist (ρ 0)))).mpr
          (by simp [Function.update])
        simpa [Term.realize_var, Function.update_self] using hB1
  rw [hB1_step]
  -- Now evaluate `B2Formula n b Ak tk` directly on `ℕ`!
  have hfinOr_nat : ∀ {m} (f : Fin m → L_TAC0.Formula ℕ) (τ : ℕ → ℕ),
      (finOr m f).Realize τ ↔ ∃ i : Fin m, (f i).Realize τ := by
    intro m f τ; induction m with
    | zero => simp [finOr, Formula.Realize]
    | succ k ih =>
      simp only [finOr, Formula.realize_sup, ih]
      exact ⟨fun h => h.elim (fun ⟨i, hi⟩ => ⟨i.castSucc, hi⟩) (fun h => ⟨Fin.last k, h⟩),
        fun ⟨i, hi⟩ => Fin.lastCases (fun h => Or.inr h) (fun j hj => Or.inl ⟨j, hj⟩) i hi⟩
  have hk_eval : ∀ (τ : ℕ → ℕ) (xT zT : L_TAC0.Term ℕ),
      5 ∉ xT.varFinset → 5 ∉ zT.varFinset →
      ((bdEx 5 (tk.subst fun v => if v = 0 then xT else if v = 1 then varT 5 else varT v)
        (Ak.subst (fun v => if v = 0 then xT else if v = 1 then varT 5 else varT v) ⊓
          eqF (varT 5) zT)).Realize τ ↔ k (xT.realize τ) = zT.realize τ) := by
    intro τ xT zT h5x h5z
    have h5t : 5 ∉ (tk.subst fun v => if v = 0 then xT else if v =
      1 then varT 5 else varT v).varFinset :=
      fun h => by
        obtain ⟨w, hw, h5w⟩ := Finset.mem_biUnion.mp (varFinset_subst_subset tk _ h)
        have hw0 : w = 0 := by have := htk_fv w hw; omega
        subst hw0; exact h5x h5w
    rw [realize_bdEx h5t]
    simp only [hrel_le, Formula.realize_inf]
    constructor
    · rintro ⟨w, hle, hA, heq⟩
      have hweq : w = zT.realize τ := by
        simp only [eqF_eq_equal, Formula.realize_equal, Term.realize_var,
          Function.update_self] at heq
        rw [heq]; exact term_realize_congr fun v hv => by
          simp [Function.update, show v ≠ 5 from fun h => h5z (h ▸ hv)]
      have h1 : w ≤ tk.realize (fun u => if u = 0 then xT.realize τ else 0) := by
        simp only [Term.realize_subst] at hle
        have hteq : tk.realize (fun u => (if u = 0 then xT else if u =
          1 then varT 5 else varT u).realize τ) =
            tk.realize (fun u => if u = 0 then xT.realize τ else 0) :=
          term_realize_congr fun u hu => by have := htk_fv u hu; simp [show u = 0 by omega]
        rwa [← hteq]
      have h2 : Ak.Realize (fun u => if u = 0 then xT.realize τ else if u = 1 then w else 0) := by
        simp only [Formula.Realize, BoundedFormula.realize_subst] at hA
        refine (formula_realize_congr ?_).mp hA
        intro u hu
        have := hAk_fv u hu
        by_cases hu0 : u = 0
        · subst hu0; simp only [↓reduceIte]
          exact term_realize_congr fun v hv => by
            simp [Function.update, show v ≠ 5 from fun h => h5x (h ▸ hv)]
        · have hu1 : u = 1 := by omega
          subst hu1; simp [Term.realize_var, Function.update]
      have hwk := (hk_spec (xT.realize τ) w).mp ⟨h1, h2⟩
      omega
    · intro heq
      refine ⟨k (xT.realize τ), ?_, ?_, ?_⟩
      · obtain ⟨hle, _⟩ := (hk_spec (xT.realize τ) (k (xT.realize τ))).mpr rfl
        simp only [Term.realize_subst]
        have hteq : tk.realize (fun u => (if u = 0 then xT else if u =
          1 then varT 5 else varT u).realize τ) =
            tk.realize (fun u => if u = 0 then xT.realize τ else 0) :=
          term_realize_congr fun u hu => by have := htk_fv u hu; simp [show u = 0 by omega]
        rwa [hteq]
      · simp only [Formula.Realize, BoundedFormula.realize_subst]
        refine (formula_realize_congr ?_).mp (hAk_nat (xT.realize τ))
        intro u hu
        have := hAk_fv u hu
        by_cases hu0 : u = 0
        · subst hu0; simp only [↓reduceIte]
          exact (term_realize_congr fun v hv => by
            simp [Function.update, show v ≠ 5 from fun h => h5x (h ▸ hv)]).symm
        · have hu1 : u = 1 := by omega
          subst hu1; simp [Term.realize_var, Function.update]
      · simp only [eqF_eq_equal, Formula.realize_equal, Term.realize_var, Function.update_self]
        rw [heq]
        exact (term_realize_congr fun v hv => by
          simp [Function.update, show v ≠ 5 from fun h => h5z (h ▸ hv)]).symm
  -- Simplify `B2Formula` realization and prove both directions.
  have hmul_nat : ∀ (d : ℕ) (t : L_TAC0.Term ℕ) (τ : ℕ → ℕ),
      (natMulTerm d t).realize τ = d * t.realize τ := fun d t τ => natMulTerm_realize d t τ
  have h4len : 4 ∉ (lenT (varT 0 : L_TAC0.Term ℕ)).varFinset := by
    simp only [varFinset_lenT_h, varFinset_varT_h, Finset.mem_singleton]; omega
  simp only [B2Formula, ltF_eq_inf, neF_eq_not, eqF_eq_equal, Formula.realize_inf,
    Formula.realize_imp,
    Formula.realize_not, Formula.realize_equal, realize_leF_nat, realize_lenT_nat,
    realize_zeroT_nat, Term.realize_var, numeral_realize_nat, hmul_nat]
  rw [realize_bdAllLt h4len]
  simp only [realize_lenT_nat, Term.realize_var, hrel_le]
  constructor
  · rintro ⟨⟨⟨⟨hy_le, hy_ne⟩, hu_len⟩, hzero⟩, hnonzero⟩
    by_cases hx0 : ρ 0 = 0
    · obtain ⟨hyb, hu0⟩ := hzero hx0
      simp [hx0, hyb, hu0]
    · obtain ⟨⟨htop, hlast⟩, hall⟩ := hnonzero hx0
      rw [hfinOr_nat] at htop hlast
      obtain ⟨c0, hc0⟩ := htop
      rw [Formula.realize_inf] at hc0
      obtain ⟨hc0_eq, hc0_slot⟩ := hc0
      simp only [Formula.realize_equal, numeral_realize_nat] at hc0_eq
      rw [slotIs_realize_nat] at hc0_slot
      simp only [realize_subT_nat, realize_lenT_nat, realize_oneT_nat, Term.realize_var] at hc0_slot
      have hLpos : 0 < len (ρ 0) := len_pos_of_ne_zero hx0
      have hslot_eq : ∀ t < len (ρ 0),
          (ρ 2 / 2 ^ ((len (ρ 0) - 1 - t) * len n)) % 2 ^ len n =
            pindModFun n b k (msp (ρ 0) (len (ρ 0) - t)) := by
        intro t
        induction t with
        | zero =>
          intro _
          have hmsp0 : msp (ρ 0) (len (ρ 0)) = 0 := by
            rw [msp_eq_div]; exact Nat.div_eq_of_lt (lt_two_pow_len _)
          rw [Nat.sub_zero, Nat.sub_zero, hc0_slot, hc0_eq, hmsp0, pindModFun_zero]
        | succ t iht =>
          intro ht
          have hj_pos : 0 < len (ρ 0) - 1 - t := by omega
          have hj_lt : len (ρ 0) - 1 - t < len (ρ 0) := by omega
          have hstep := hall (len (ρ 0) - 1 - t) ⟨hj_lt.le, hj_lt.ne⟩
          simp only [Formula.realize_imp, Formula.realize_not, Formula.realize_equal,
            realize_zeroT_nat, Term.realize_var, Function.update_self] at hstep
          have hstep' := hstep (by omega)
          rw [hfinOr_nat] at hstep'
          obtain ⟨cPrev, hcPrev⟩ := hstep'
          rw [hfinOr_nat] at hcPrev
          obtain ⟨cNext, hcNext⟩ := hcPrev
          rw [Formula.realize_inf, Formula.realize_inf] at hcNext
          obtain ⟨⟨hsPrev, hsNext⟩, hrel⟩ := hcNext
          rw [slotIs_realize_nat] at hsPrev hsNext
          simp only [realize_subT_nat, realize_oneT_nat, Term.realize_var, Function.update_self,
            Function.update_of_ne (show (2 : ℕ) ≠ 4 by omega)] at hsPrev hsNext
          have hprev_eq : cPrev.val = pindModFun n b k (msp (ρ 0) (len (ρ 0) - t)) := by
            rw [← hsPrev, iht (by omega)]
          have hsub_idx : len (ρ 0) - 1 - t - 1 = len (ρ 0) - 1 - (t + 1) := by omega
          rw [hsub_idx] at hsNext
          simp only [Formula.realize_sup, Formula.realize_inf, Formula.realize_equal,
            numeral_realize_nat] at hrel
          rw [hk_eval _ _ zeroT (by simp) (by simp),
              hk_eval _ _ oneT (by simp) (by simp)] at hrel
          simp only [realize_mspT_nat, realize_zeroT_nat, realize_oneT_nat, Term.realize_var,
            Function.update_self,
            Function.update_of_ne (show (0 : ℕ) ≠ 4 by omega)] at hrel
          have hmsp_pos : 0 < msp (ρ 0) (len (ρ 0) - 1 - t) := by
            rw [msp_eq_div]
            have hge : 2 ^ (len (ρ 0) - 1) ≤ ρ 0 := two_pow_len_sub_one_le (Nat.pos_of_ne_zero hx0)
            have hpow : 2 ^ (len (ρ 0) - 1 - t) ≤ 2 ^ (len (ρ 0) - 1) :=
              Nat.pow_le_pow_right (by omega) (by omega)
            exact Nat.div_pos (hpow.trans hge) (Nat.two_pow_pos _)
          have hmsp_div : msp (ρ 0) (len (ρ 0) - 1 - t) / 2 = msp (ρ 0) (len (ρ 0) - t) := by
            rw [msp_eq_div, msp_eq_div, Nat.div_div_eq_div_mul, ← pow_succ]; congr 2; omega
          have hpind_eq : pindModFun n b k (msp (ρ 0) (len (ρ 0) - 1 - t)) =
              stepModN n (pindModFun n b k (msp (ρ 0) (len (ρ 0) - t)))
                (k (msp (ρ 0) (len (ρ 0) - 1 - t))) := by
            obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hmsp_pos.ne'
            rw [Nat.succ_eq_add_one] at hm
            rw [hm, pindModFun_succ, ← hm, hmsp_div]
          have hcNext_val : cNext.val = pindModFun n b k (msp (ρ 0) (len (ρ 0) - 1 - t)) := by
            rw [hpind_eq, stepModN_eq_mod, ← hprev_eq]
            rcases hrel with ⟨hk0, hcn⟩ | ⟨hk1, hcn⟩
            · rw [hk0, add_zero, Nat.mod_eq_of_lt cPrev.isLt, hcn]
            · rw [hk1, hcn]
          rw [hsNext, hcNext_val]; congr 2; omega
      have hu_eq : ρ 2 = histModSeq n b k (ρ 0) := by
        apply Nat.eq_of_testBit_eq; intro r
        by_cases hr : r < len n * len (ρ 0)
        · have hdn : 0 < len n := len_pos_of_ne_zero (by omega)
          have hq : r / len n < len (ρ 0) :=
            (Nat.div_lt_iff_lt_mul hdn).mpr (by rw [mul_comm]; exact hr)
          have hrem : r % len n < len n := Nat.mod_lt r hdn
          have hsub : ∀ L q : ℕ, q < L →
              L - 1 - q < L ∧ L - 1 - (L - 1 - q) = q ∧ L - (L - 1 - q) = q + 1 := by
            intro L q h; omega
          obtain ⟨hql, hidx1, hidx2⟩ := hsub (len (ρ 0)) (r / len n) hq
          have hslot1 := hslot_eq (len (ρ 0) - 1 - r / len n) hql
          rw [hidx1, hidx2] at hslot1
          have hslot2 := hhist_slot (ρ 0) (r / len n) hq
          have htb_eq := congrArg (fun m => m.testBit (r % len n)) (hslot1.trans hslot2.symm)
          simp only [Nat.testBit_mod_two_pow, hrem, decide_true, Bool.true_and,
            Nat.testBit_div_two_pow] at htb_eq
          have hr_eq : r % len n + r / len n * len n = r := by
            rw [add_comm, mul_comm]; exact Nat.div_add_mod r (len n)
          rwa [hr_eq] at htb_eq
        · have h1 : (ρ 2).testBit r = false :=
            Nat.testBit_lt_two_pow
              ((lt_two_pow_len (ρ 2)).trans_le (Nat.pow_le_pow_right (by omega) (by omega)))
          have h2 : (histModSeq n b k (ρ 0)).testBit r = false :=
            Nat.testBit_lt_two_pow
              ((hhist_lt (ρ 0)).trans_le (Nat.pow_le_pow_right (by omega) (not_lt.mp hr)))
          rw [h1, h2]
      obtain ⟨cLast, hcLast⟩ := hlast
      rw [Formula.realize_inf] at hcLast
      obtain ⟨hsLast, hfin⟩ := hcLast
      rw [slotIs_realize_nat] at hsLast
      simp only [realize_zeroT_nat, Term.realize_var] at hsLast
      have hcLast_eq : cLast.val = pindModFun n b k (ρ 0 / 2) := by
        have h1 := hslot_eq (len (ρ 0) - 1) (by omega)
        have h2 : len (ρ 0) - 1 - (len (ρ 0) - 1) = 0 := Nat.sub_self _
        have h3 : len (ρ 0) - (len (ρ 0) - 1) = 1 := by omega
        rw [h2, h3, msp_eq_div, pow_one] at h1
        rw [← hsLast, h1]
      simp only [Formula.realize_sup, Formula.realize_inf, Formula.realize_equal,
        Term.realize_var, numeral_realize_nat] at hfin
      rw [hk_eval _ _ zeroT (by simp) (by simp),
        hk_eval _ _ oneT (by simp) (by simp)] at hfin
      simp only [realize_zeroT_nat, realize_oneT_nat, Term.realize_var] at hfin
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hx0
      rw [Nat.succ_eq_add_one] at hm
      have hy_eq : ρ 1 = pindModFun n b k (ρ 0) := by
        rw [hm, pindModFun_succ, ← hm, stepModN_eq_mod, ← hcLast_eq]
        rcases hfin with ⟨hk0, hyc⟩ | ⟨hk1, hyc⟩
        · rw [hk0, add_zero, Nat.mod_eq_of_lt cLast.isLt, hyc]
        · rw [hk1, hyc]
      exact ⟨hy_eq, hu_eq⟩
  · rintro ⟨hy_eq, hu_eq⟩
    rw [hy_eq, hu_eq]
    refine ⟨⟨⟨⟨(hpind_lt (ρ 0)).le, (hpind_lt (ρ 0)).ne⟩,
      len_le_iff_lt_two_pow.mpr (hhist_lt (ρ 0))⟩, fun hx0 => by simp [hx0,
        ]⟩,
      fun hx0 => ?_⟩
    have hLpos : 0 < len (ρ 0) := len_pos_of_ne_zero hx0
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [hfinOr_nat]
      refine ⟨⟨b, hb⟩, ?_⟩
      rw [Formula.realize_inf]
      refine ⟨by simp [Formula.realize_equal, numeral_realize_nat], ?_⟩
      rw [slotIs_realize_nat]
      simp only [realize_subT_nat, realize_lenT_nat, realize_oneT_nat, Term.realize_var]
      rw [hu_eq, hhist_slot (ρ 0) (len (ρ 0) - 1) (by omega)]
      have hmsp0 : msp (ρ 0) (len (ρ 0) - 1 + 1) = 0 := by
        rw [show len (ρ 0) - 1 + 1 = len (ρ 0) by omega, msp_eq_div]
        exact Nat.div_eq_of_lt (lt_two_pow_len _)
      rw [hmsp0, pindModFun_zero]
    · rw [hfinOr_nat]
      refine ⟨⟨pindModFun n b k (ρ 0 / 2), hpind_lt _⟩, ?_⟩
      rw [Formula.realize_inf]
      refine ⟨?_, ?_⟩
      · rw [slotIs_realize_nat]
        simp only [realize_zeroT_nat, Term.realize_var]
        rw [hu_eq]
        simpa [msp_eq_div, pow_one] using hhist_slot (ρ 0) 0 hLpos
      · simp only [Formula.realize_sup, Formula.realize_inf, Formula.realize_equal,
          Term.realize_var, numeral_realize_nat]
        rw [hk_eval _ _ zeroT (by simp) (by simp),
          hk_eval _ _ oneT (by simp) (by simp)]
        simp only [realize_zeroT_nat, realize_oneT_nat, Term.realize_var]
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hx0
        rw [Nat.succ_eq_add_one] at hm
        have hk2 := hk01 (ρ 0)
        rcases (by omega : k (ρ 0) = 0 ∨ k (ρ 0) = 1) with hk0 | hk1
        · left; refine ⟨hk0, ?_⟩
          rw [hy_eq, hm, pindModFun_succ, ← hm, stepModN_eq_mod, hk0, add_zero,
            Nat.mod_eq_of_lt (hpind_lt _)]
        · right; refine ⟨hk1, ?_⟩
          rw [hy_eq, hm, pindModFun_succ, ← hm, stepModN_eq_mod, hk1]
    · intro j hj
      have hj_lt : j < len (ρ 0) := lt_of_le_of_ne hj.1 hj.2
      simp only [Formula.realize_imp, Formula.realize_not, Formula.realize_equal,
        realize_zeroT_nat, Term.realize_var, Function.update_self]
      intro hj0
      rw [hfinOr_nat]
      refine ⟨⟨pindModFun n b k (msp (ρ 0) (j + 1)), hpind_lt _⟩, ?_⟩
      rw [hfinOr_nat]
      refine ⟨⟨pindModFun n b k (msp (ρ 0) j), hpind_lt _⟩, ?_⟩
      rw [Formula.realize_inf, Formula.realize_inf]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [slotIs_realize_nat]
        simp only [Term.realize_var, Function.update_self,
          Function.update_of_ne (show (2 : ℕ) ≠ 4 by omega)]
        rw [hu_eq]
        exact hhist_slot (ρ 0) j hj_lt
      · rw [slotIs_realize_nat]
        simp only [realize_subT_nat, realize_oneT_nat, Term.realize_var, Function.update_self,
          Function.update_of_ne (show (2 : ℕ) ≠ 4 by omega)]
        rw [hu_eq, hhist_slot (ρ 0) (j - 1) (by omega), show j - 1 + 1 = j by omega]
      · simp only [Formula.realize_sup, Formula.realize_inf, Formula.realize_equal,
          numeral_realize_nat]
        rw [hk_eval _ _ zeroT (by simp) (by simp),
            hk_eval _ _ oneT (by simp) (by simp)]
        simp only [realize_mspT_nat, realize_zeroT_nat, realize_oneT_nat, Term.realize_var,
          Function.update_self, Function.update_of_ne (show (0 : ℕ) ≠ 4 by omega)]
        have hmsp_pos : 0 < msp (ρ 0) j := by
          rw [msp_eq_div]
          have hge : 2 ^ (len (ρ 0) - 1) ≤ ρ 0 := two_pow_len_sub_one_le (Nat.pos_of_ne_zero hx0)
          have hpow : 2 ^ j ≤ 2 ^ (len (ρ 0) - 1) := Nat.pow_le_pow_right (by omega) (by omega)
          exact Nat.div_pos (hpow.trans hge) (Nat.two_pow_pos _)
        have hmsp_div : msp (ρ 0) j / 2 = msp (ρ 0) (j + 1) := by
          rw [msp_eq_div, msp_eq_div, Nat.div_div_eq_div_mul, ← pow_succ]
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hmsp_pos.ne'
        rw [Nat.succ_eq_add_one] at hm
        have hk2 := hk01 (msp (ρ 0) j)
        rcases (by omega : k (msp (ρ 0) j) = 0 ∨ k (msp (ρ 0) j) = 1) with hk0 | hk1
        · left; refine ⟨hk0, ?_⟩
          rw [hm, pindModFun_succ, ← hm, hmsp_div, stepModN_eq_mod, hk0, add_zero,
            Nat.mod_eq_of_lt (hpind_lt _)]
        · right; refine ⟨hk1, ?_⟩
          rw [hm, pindModFun_succ, ← hm, hmsp_div, stepModN_eq_mod, hk1]

end

end Papers.arxiv_2605_23805

