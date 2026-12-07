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

public import Papers.arxiv_2605_23805.EsbDefinabilityODE1
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Characterization of `FAC⁰` via the Bounded Theory `TAC⁰` (`arXiv:2605.23805`, Sec. 4.1)

This module proves closure of `IsEsbDefinable` under `ℓ-ODE₁` (`esbDefinable_ode1`,
`esbDefinable_of_inACDL`), establishes `lemma:FACTAC` and `lemma:TACFAC`, and proves Theorem
`th:TAC` (`ArXiv_ICALP.tex:2123, 2314, 2445`).

## Main results

* `esbDefinable_ode1`: closure of `esb`-definability under `ℓ-ODE₁` in any `TAC⁰`-family theory
  with bounded `cmod`.
* `esbDefinable_of_inACDL`: every `ACDL` function is `esb`-definable in any such theory.
* `lemma_FACTAC` (`lemma:FACTAC`, `ArXiv_ICALP.tex:2314`): every function in `FAC⁰` is
  `esb`-definable in `TAC⁰`.
* `lemma_TACFAC_i`, `lemma_TACFAC_ii` (`lemma:TACFAC`, `ArXiv_ICALP.tex:2445`): soundness and
  multi-formula witnessing for `TAC⁰`.
* `th_TAC` (`th:TAC`, `ArXiv_ICALP.tex:2123`): `InFAC0 f ↔ IsEsbDefinable tac0Spec 0 f`.
-/

namespace Papers.arxiv_2605_23805

open FirstOrder FirstOrder.Language

public section

section GeneralODE1

variable {T : TheorySpec} {nMod : ℕ}

/-- Closure of `IsEsbDefinable T nMod` under `ℓ-ODE₁` (`ArXiv_ICALP.tex:2374-2394`). -/
theorem esbDefinable_ode1 {p : ℕ} {f : (Fin (p + 1) → ℕ) → ℕ}
    {g : (Fin p → ℕ) → ℕ} {k : (Fin (p + 1) → ℕ) → ℕ}
    (hNatSound : ∀ {Γ Δ}, Derives T Γ Δ → ∀ ρ : ℕ → ℕ,
      let _ := tacNatStruct T.hasCmod nMod
      (∀ φ ∈ Γ, φ.Realize ρ) → ∃ ψ ∈ Δ, ψ.Realize ρ)
    (hcmodBound : ∀ (hb : T.hasCmod = true), ∃ B : (tacLang T.hasCmod).Term ℕ, B.varFinset = ∅ ∧
      ∀ u : (tacLang T.hasCmod).Term ℕ, Derives T [] [leF (Term.func (TacFunc.cmod hb) ![u]) B])
    (hg : IsEsbDefinable T nMod g) (hk : IsEsbDefinable T nMod k)
    (hf : IsLengthODE1 f g k) : IsEsbDefinable T nMod f := by
  have hzLow := esbDefinable_zLow hNatSound hf.1 hk
  have hpadAdd : IsEsbDefinable T nMod (fun a : Fin 3 → ℕ => pad (a 0) (a 1) + a 2) :=
    esbDefinable_of_term (addT (padT (varT 0) (varT 1)) (varT 2))
      (fun v hv => by simp [padT_eq_func, Term.varFinset] at hv; omega)
      (fun a => by
        simp only [realize_addT_nat, realize_padT_nat, Term.realize_var, Nat.zero_lt_succ,
          dite_true, show (1 : ℕ) < 3 by omega, show (2 : ℕ) < 3 by omega]
        rfl)
  have hgLift : IsEsbDefinable T nMod (fun args : Fin (p + 1) → ℕ => g (fun i => args i.succ)) :=
    esbDefinable_comp hNatSound hcmodBound hg fun i =>
      esbDefinable_of_term (varT i.succ.val)
        (fun v hv => by simp [Term.varFinset] at hv; omega)
        (fun args => by simp only [Term.realize_var, i.succ.isLt, dite_true])
  have hxProj : IsEsbDefinable T nMod (fun args : Fin (p + 1) → ℕ => args 0) :=
    esbDefinable_of_term (varT 0) (fun v hv => by simp [Term.varFinset] at hv; omega)
      (fun args => by simp)
  have hcomp := esbDefinable_comp hNatSound hcmodBound hpadAdd
    (hs := ![fun args : Fin (p + 1) → ℕ => g (fun i => args i.succ),
             fun args : Fin (p + 1) → ℕ => args 0,
             fun args : Fin (p + 1) → ℕ =>
               ∑ u ∈ Finset.range (len (args 0)),
                 2 ^ (len (args 0) - 1 - u) * k (consArg (alpha u) (fun i => args i.succ))])
    (fun i => by
      fin_cases i
      · exact hgLift
      · exact hxProj
      · exact hzLow)
  convert hcomp using 1
  funext args
  have hargs : args = consArg (args 0) (fun i => args i.succ) := by
    funext j; refine Fin.cases rfl (fun _ => rfl) j
  conv_lhs => rw [hargs, isLengthODE1_closed_form hf]
  simp [pad_eq_mul]

/-- Every `ACDL` function is `esb`-definable in any `ℕ`-sound `TAC⁰`-family theory with bounded
`cmod`. -/
theorem esbDefinable_of_inACDL {p : ℕ} {f : (Fin p → ℕ) → ℕ}
    (hNatSound : ∀ {Γ Δ}, Derives T Γ Δ → ∀ ρ : ℕ → ℕ,
      let _ := tacNatStruct T.hasCmod nMod
      (∀ φ ∈ Γ, φ.Realize ρ) → ∃ ψ ∈ Δ, ψ.Realize ρ)
    (hcmodBound : ∀ (hb : T.hasCmod = true), ∃ B : (tacLang T.hasCmod).Term ℕ, B.varFinset = ∅ ∧
      ∀ u : (tacLang T.hasCmod).Term ℕ, Derives T [] [leF (Term.func (TacFunc.cmod hb) ![u]) B])
    (hf : InACDL f) : IsEsbDefinable T nMod f := by
  induction hf with
  | basic hb =>
    cases hb with
    | zero q =>
      exact esbDefinable_of_term zeroT (fun _ h => by simp [Term.varFinset] at h) (fun _ => rfl)
    | one q =>
      exact esbDefinable_of_term oneT (fun _ h => by simp [Term.varFinset] at h) (fun _ => rfl)
    | proj i =>
      exact esbDefinable_of_term (varT i.val)
        (fun v hv => by simp [Term.varFinset] at hv; omega) (fun x => by simp [i.isLt])
    | add =>
      exact esbDefinable_of_term (addT (varT 0) (varT 1))
        (fun v hv => by simp [Term.varFinset] at hv; omega)
        (fun x => by
          simp only [realize_addT_nat, Term.realize_var, Nat.zero_lt_succ, dite_true,
            show (1 : ℕ) < 2 by omega]
          rfl)
    | sub =>
      exact esbDefinable_of_term (subT (varT 0) (varT 1))
        (fun v hv => by simp [Term.varFinset] at hv; omega)
        (fun x => by
          simp only [realize_subT_nat, Term.realize_var, Nat.zero_lt_succ, dite_true,
            show (1 : ℕ) < 2 by omega]
          rfl)
    | sg =>
      exact esbDefinable_of_term (sgT (varT 0))
        (fun v hv => by simp [subT_eq_func, oneT_eq_func, Term.varFinset] at hv; omega)
        (fun x => by
          simp only [sgT_eq_sub, realize_subT_nat, realize_oneT_nat, Term.realize_var,
            Nat.zero_lt_one,
            dite_true, Fin.mk_zero, sgNat_eq_ite]
          split_ifs <;> omega)
    | len =>
      exact esbDefinable_of_term (lenT (varT 0))
        (fun v hv => by simp [Term.varFinset] at hv; omega)
        (fun x => by
          simp only [realize_lenT_nat, Term.realize_var, Nat.zero_lt_one, dite_true]; rfl)
    | div2 =>
      exact esbDefinable_of_term (div2T (varT 0))
        (fun v hv => by simp [Term.varFinset] at hv; omega)
        (fun x => by
          simp only [realize_div2T_nat, Term.realize_var, Nat.zero_lt_one, dite_true]; rfl)
    | smash =>
      exact esbDefinable_of_term (smashT (varT 0) (varT 1))
        (fun v hv => by simp [Term.varFinset] at hv; omega)
        (fun x => by
          simp only [realize_smashT_nat, Term.realize_var, Nat.zero_lt_succ, dite_true,
            show (1 : ℕ) < 2 by omega]
          rfl)
    | bit =>
      exact esbDefinable_of_term (bitT (varT 0) (varT 1))
        (fun v hv => by simp [div2T_eq_func, mspT_eq_func, addT_eq_func,
          Term.varFinset] at hv; omega)
        (fun x => by
          simp only [mod2T_eq_sub, twoMulT_eq_add, realize_subT_nat, realize_addT_nat,
            realize_div2T_nat,
            realize_mspT_nat, Term.realize_var, Nat.zero_lt_succ, dite_true,
            show (1 : ℕ) < 2 by omega, Fin.mk_zero, Fin.mk_one]
          rw [bit_eq_div_mod, msp_eq_div]; omega)
  | oracle ho => exact False.elim ho
  | comp _ _ ihg ihh => exact esbDefinable_comp hNatSound hcmodBound ihg ihh
  | ode1 _ _ hode ihg ihk => exact esbDefinable_ode1 hNatSound hcmodBound ihg ihk hode
  | extraNODE hS => cases hS
  | extraNODEStar hS => cases hS
  | extraNODENonStrict hS => cases hS
  | extra0ODE hS => cases hS
  | extra0ODEGen hS => cases hS

end GeneralODE1

/-! ### Headline Section 4.1 Theorems (`lemma:FACTAC`, `lemma:TACFAC`, `th:TAC`) -/

/-- `ℕ`-soundness of `TAC⁰`. -/
theorem tac0_nat_sound {Γ Δ : List (L_TAC0.Formula ℕ)} (h : Derives tac0Spec Γ Δ) (ρ : ℕ → ℕ) :
    let _ := tac0NatStruct
    (∀ φ ∈ Γ, φ.Realize ρ) → ∃ ψ ∈ Δ, ψ.Realize ρ := by
  let _ := algNatStruct .none
  have : ℕ ⊨ universalTheory .none := nat_models_universalTheory .none
  have hred : @LHom.reduct _ _ (embedTacLang false 0 tac0Compat.cmod_mem) ℕ (algNatStruct .none) =
      (tac0NatStruct : L_TAC0.Structure ℕ) := by
    change FirstOrder.Language.Structure.mk _ _ = FirstOrder.Language.Structure.mk _ _
    congr 1
    · funext k f x; cases f <;> rfl
    · funext k r x; cases r; rfl
  change (∀ φ ∈ Γ, @Formula.Realize L_TAC0 ℕ tac0NatStruct ℕ φ ρ) →
    ∃ ψ ∈ Δ, @Formula.Realize L_TAC0 ℕ tac0NatStruct ℕ ψ ρ
  rw [← hred]
  exact derives_sound_universal tac0Compat h ℕ ρ

/-- Lemma `lemma:FACTAC` (`ArXiv_ICALP.tex:2314`): every function in `FAC⁰` is `esb`-definable in
`TAC⁰`. -/
theorem lemma_FACTAC {p : ℕ} {f : (Fin p → ℕ) → ℕ} (hf : InFAC0 f) :
    IsEsbDefinable tac0Spec 0 f :=
  esbDefinable_of_inACDL tac0_nat_sound (fun h => nomatch h) (inFAC0_iff_inACDL.mp hf)

/-- Lemma `lemma:TACFAC` part (i) (`ArXiv_ICALP.tex:2449`): every function `esb`-definable in
`TAC⁰` belongs to `FAC⁰`. -/
theorem lemma_TACFAC_i {p : ℕ} {f : (Fin p → ℕ) → ℕ} (hf : IsEsbDefinable tac0Spec 0 f) :
    InFAC0 f :=
  inFAC0_iff_inACDL.mpr (esbDefinable_mem_odeAlg tac0Compat hf)

/-- Lemma `lemma:TACFAC` part (ii) (`ArXiv_ICALP.tex:2450-2462`): multi-formula witnessing theorem
for `epΣ^b_1` sequents provable in `TAC⁰`. -/
theorem lemma_TACFAC_ii {p r m : ℕ}
    {s : Fin r → L_TAC0.Term ℕ} {A : Fin r → L_TAC0.Formula ℕ}
    {t : Fin m → L_TAC0.Term ℕ} {B : Fin m → L_TAC0.Formula ℕ}
    (hA : ∀ i, IsEsb tac0Spec (A i)) (hB : ∀ j, IsEsb tac0Spec (B j))
    (hsfv : ∀ i, ∀ v ∈ (s i).varFinset, v < p) (hAfv : ∀ i, ∀ v ∈ (A i).freeVarFinset, v ≤ p)
    (htfv : ∀ j, ∀ v ∈ (t j).varFinset, v < p) (hBfv : ∀ j, ∀ v ∈ (B j).freeVarFinset, v ≤ p)
    (hder : Derives tac0Spec (List.ofFn fun i => bdEx p (s i) (A i))
      (List.ofFn fun j => bdEx p (t j) (B j))) :
    ∃ w : Fin m → (Fin (p + r) → ℕ) → ℕ,
      (∀ j, InACDL (w j)) ∧
      ∀ (a : Fin p → ℕ) (b : Fin r → ℕ),
        let _ := tac0NatStruct
        (∀ i : Fin r,
          b i ≤ (s i).realize (fun v => if h : v < p then a ⟨v, h⟩ else 0) ∧
          (A i).Realize (fun v => if h : v < p then a ⟨v, h⟩ else if v = p then b i else 0)) →
        ∃ j : Fin m,
          w j (Fin.append a b) ≤ (t j).realize (fun v => if h : v < p then a ⟨v, h⟩ else 0) ∧
          (B j).Realize (fun v => if h : v < p then a ⟨v, h⟩
            else if v = p then w j (Fin.append a b) else 0) :=
  epSigma1b_witness_multi tac0Compat hA hB hsfv hAfv htfv hBfv hder

/-- Theorem `th:TAC` (`ArXiv_ICALP.tex:2123`): a function is in `FAC⁰` iff it is `esb`-definable
in `TAC⁰`. -/
theorem th_TAC {p : ℕ} {f : (Fin p → ℕ) → ℕ} :
    InFAC0 f ↔ IsEsbDefinable tac0Spec 0 f :=
  ⟨lemma_FACTAC, lemma_TACFAC_i⟩

end

end Papers.arxiv_2605_23805
