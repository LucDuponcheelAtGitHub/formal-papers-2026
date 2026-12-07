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

public import Papers.arxiv_2605_23805.ACDLToolkit
public import Papers.arxiv_2605_23805.Algebras
public import Papers.arxiv_2605_23805.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `1`-`BRN` Equivalence and Non-Uniform Circuit Simulation (`arXiv:2605.23805`)

This module proves the equivalence of `1`-`BRN` and `ℓ-2ODE` (Remark `remark:2ODEvs1BRN`,
`ArXiv_ICALP.tex:1219-1240`) and the simulation of non-uniform constant-depth polynomial-size
layered circuits over `{¬, ∧, ∨, MOD_n}` using circuit-description oracles (Proposition
`prop:nonUnif`, Lemma `lemma:3nonUnif`, `ArXiv_ICALP.tex:1303, 1526`).

## Main definitions

* `InAlg1BRN`: function algebra `[ℬ₀; ∘, ℓ-ODE₁, 1-BRN]`.
* `NonUnifLayeredCircuit`, `circOracle`: non-uniform layered circuit families and description
  oracles.

## Main results

* `remark_2ODEvs1BRN`: `InAlg1BRN f ↔ InAlg2ODE f`.
* `nonUnif_inODEAlg`, `prop_nonUnif`, `lemma_3nonUnif`: non-uniform layered circuit simulation.
-/

namespace Papers.arxiv_2605_23805

public section

private theorem InODEAlg.comp_consArg_nu {O} {S : ExtraSchema} {p : ℕ}
    {f : (Fin (p + 1) → ℕ) → ℕ} {g : (Fin p → ℕ) → ℕ}
    (hf : InODEAlg O S f) (hg : InODEAlg O S g) :
    InODEAlg O S (fun y => f (consArg (g y) y)) := by
  have hc := InODEAlg.comp hf
    (hs := fun idx : Fin (p + 1) => Fin.cases g (fun i y => y i) idx)
    (fun idx => Fin.cases hg (fun i => .proj i) idx)
  have heq : (fun y : Fin p → ℕ => f (consArg (g y) y)) =
      (fun x => f (fun j => Fin.cases g (fun i y => y i) j x)) := by
    funext y; congr 1; funext idx; refine Fin.cases rfl (fun _ => rfl) idx
  rw [heq]; exact hc

private theorem InODEAlg.comp_consTail {O} {S : ExtraSchema} {p : ℕ}
    {f : (Fin (p + 1) → ℕ) → ℕ} {g : (Fin (p + 1) → ℕ) → ℕ}
    (hf : InODEAlg O S f) (hg : InODEAlg O S g) :
    InODEAlg O S (fun a => f (consArg (g a) (fun i => a i.succ))) := by
  have hc := InODEAlg.comp hf
    (hs := fun idx : Fin (p + 1) => Fin.cases g (fun i a => a i.succ) idx)
    (fun idx => Fin.cases hg (fun i => .proj i.succ) idx)
  have heq : (fun a : Fin (p + 1) → ℕ => f (consArg (g a) (fun i => a i.succ))) =
      (fun x => f (fun j => Fin.cases g (fun i a => a i.succ) j x)) := by
    funext a; congr 1; funext idx; refine Fin.cases rfl (fun _ => rfl) idx
  rw [heq]; exact hc

/-! ### Equivalence of `1`-`BRN` and `ℓ-2ODE` (Remark `remark:2ODEvs1BRN`,
  `ArXiv_ICALP.tex:1219`) -/

/-- Function algebra `[ℬ₀; ∘, ℓ-ODE₁, 1-BRN]` (`ArXiv_ICALP.tex:1219`). -/
inductive InAlg1BRN : ∀ {p : ℕ}, ((Fin p → ℕ) → ℕ) → Prop
  | basic {p : ℕ} {f : (Fin p → ℕ) → ℕ} (hf : IsBasicB0 f) : InAlg1BRN f
  | comp {p q : ℕ} {g : (Fin q → ℕ) → ℕ} {hs : Fin q → (Fin p → ℕ) → ℕ}
      (hg : InAlg1BRN g) (hhs : ∀ j, InAlg1BRN (hs j)) :
      InAlg1BRN (fun x => g (fun j => hs j x))
  | ode1 {p : ℕ} {f : (Fin (p + 1) → ℕ) → ℕ} {g : (Fin p → ℕ) → ℕ}
      {k : (Fin (p + 1) → ℕ) → ℕ}
      (hg : InAlg1BRN g) (hk : InAlg1BRN k) (hf : IsLengthODE1 f g k) :
      InAlg1BRN f
  | oneBRN {p : ℕ} {f : (Fin (p + 1) → ℕ) → ℕ} {g : (Fin p → ℕ) → ℕ}
      {h₀ h₁ : (Fin (p + 2) → ℕ) → ℕ}
      (hg : InAlg1BRN g) (hh₀ : InAlg1BRN h₀) (hh₁ : InAlg1BRN h₁)
      (hf : IsKBRN 1 f g (fun a v => h₀ (consArg v a)) (fun a v => h₁ (consArg v a))) :
      InAlg1BRN f

private theorem inAlg1BRN_of_inACDL {p : ℕ} {f : (Fin p → ℕ) →
    ℕ} (hf : InACDL f) : InAlg1BRN f := by
  induction hf with
  | basic hb => exact .basic hb
  | oracle ho => exact False.elim ho
  | comp _ _ ihg ihh => exact .comp ihg ihh
  | ode1 _ _ hode ihg ihk => exact .ode1 ihg ihk hode
  | extraNODE hS => cases hS
  | extraNODEStar hS => cases hS
  | extraNODENonStrict hS => cases hS
  | extra0ODE hS => cases hS
  | extra0ODEGen hS => cases hS

/-- Remark `remark:2ODEvs1BRN` (`ArXiv_ICALP.tex:1219-1240`): `[ℬ₀; ∘, ℓ-ODE₁, 1-BRN]` and
`[ℬ₀; ∘, ℓ-ODE₁, ℓ-2ODE]` define the exact same class of functions (`FAC⁰[2]`). -/
theorem remark_2ODEvs1BRN {p : ℕ} {f : (Fin p → ℕ) → ℕ} :
    InAlg1BRN f ↔ InAlg2ODE f := by
  constructor
  · intro hf
    induction hf with
    | basic hb => exact .basic hb
    | comp _ _ ihg ihh => exact .comp ihg ihh
    | ode1 _ _ hode ihg ihk => exact .ode1 ihg ihk hode
    | @oneBRN q f g h₀ h₁ _ _ _ hbrn ihg ih0 ih1 =>
      -- Prefix trajectory `x_t = msp x (len x - t)` (`0 ≤ t ≤ len x`), transition map
      -- `T_t(v) = if bit (len x - 1 - t) x = 0 then h₀(v, x_t, y) else h₁(v, x_t, y)`.
      -- Find last reset step `r < len x` where `T_r(0) = T_r(1)` via sharply bounded minimization
      -- from the right (`d = len x - 1 - r`), then count flips after `r` via `ℓ-2ODE`!
      let xPrefix : (Fin (q + 2) → ℕ) → ℕ := fun a =>
        msp (a 1) (len (a 1) - a 0)
      have hxPrefix : InAlg2ODE xPrefix :=
        inODEAlg_msp (InODEAlg.proj 1) (((InODEAlg.proj 1).len).sub (.proj 0))
      let stepVal (v : ℕ) : (Fin (q + 2) → ℕ) → ℕ := fun a =>
        if bit (len (a 1) - 1 - a 0) (a 1) = 0 then
          sgNat (h₀ (consArg v (consArg (xPrefix a) (fun i => a i.succ.succ))))
        else
          sgNat (h₁ (consArg v (consArg (xPrefix a) (fun i => a i.succ.succ))))
      have hstepVal : ∀ v, InAlg2ODE (stepVal v) := fun v => by
        have h0c : InAlg2ODE (fun a : Fin (q + 2) → ℕ =>
            sgNat (h₀ (consArg v (consArg (xPrefix a) (fun i => a i.succ.succ))))) := by
          have hc := InODEAlg.comp ih0
            (hs := fun idx : Fin (q + 2) =>
              Fin.cases (fun _ : Fin (q + 2) → ℕ => v)
                (fun j => Fin.cases xPrefix (fun i a => a i.succ.succ) j) idx)
            (fun idx => Fin.cases (InODEAlg.const _ v)
              (fun j => Fin.cases hxPrefix (fun i => .proj i.succ.succ) j) idx)
          have h0' : InAlg2ODE (fun a : Fin (q + 2) → ℕ =>
              h₀ (consArg v (consArg (xPrefix a) (fun i => a i.succ.succ)))) := by
            convert hc using 1; funext a; congr 1; funext idx
            refine Fin.cases rfl (fun j => Fin.cases rfl (fun _ => rfl) j) idx
          exact h0'.sg
        have h1c : InAlg2ODE (fun a : Fin (q + 2) → ℕ =>
            sgNat (h₁ (consArg v (consArg (xPrefix a) (fun i => a i.succ.succ))))) := by
          have hc := InODEAlg.comp ih1
            (hs := fun idx : Fin (q + 2) =>
              Fin.cases (fun _ : Fin (q + 2) → ℕ => v)
                (fun j => Fin.cases xPrefix (fun i a => a i.succ.succ) j) idx)
            (fun idx => Fin.cases (InODEAlg.const _ v)
              (fun j => Fin.cases hxPrefix (fun i => .proj i.succ.succ) j) idx)
          have h1' : InAlg2ODE (fun a : Fin (q + 2) → ℕ =>
              h₁ (consArg v (consArg (xPrefix a) (fun i => a i.succ.succ)))) := by
            convert hc using 1; funext a; congr 1; funext idx
            refine Fin.cases rfl (fun j => Fin.cases rfl (fun _ => rfl) j) idx
          exact h1'.sg
        have hbit : InAlg2ODE (fun a : Fin (q + 2) → ℕ => bit (len (a 1) - 1 - a 0) (a 1)) :=
          ((((InODEAlg.proj 1).len).sub (.one _)).sub (.proj 0)).bit (.proj 1)
        have hc := InODEAlg.cond (InODEAlg.eqInd hbit (.zero _)) h0c h1c
        convert hc using 1
        funext a; by_cases h : bit (len (a 1) - 1 - a 0) (a 1) = 0 <;> simp [stepVal, h]
      have hstepVal_le1 : ∀ v a, stepVal v a ≤ 1 := fun v a => by
        simp only [stepVal]; split_ifs <;> exact sgNat_le_one _
      -- `isReset (t, x, y)` iff `stepVal 0 = stepVal 1`; `isFlip (t, x, y)` iff `stepVal 0 = 1 ∧
      -- stepVal 1 = 0`.
      let isReset : (Fin (q + 2) → ℕ) → ℕ := fun a =>
        if stepVal 0 a = stepVal 1 a then 1 else 0
      let isFlip : (Fin (q + 2) → ℕ) → ℕ := fun a =>
        if stepVal 0 a = 1 ∧ stepVal 1 a = 0 then 1 else 0
      have hisReset : InAlg2ODE isReset := InODEAlg.eqInd (hstepVal 0) (hstepVal 1)
      have hisFlip : InAlg2ODE isFlip := by
        have hc := (InODEAlg.eqInd (hstepVal 0) (.one _)).andBool
          (InODEAlg.eqInd (hstepVal 1) (.zero _))
        convert hc using 1
        funext a; by_cases h1 : stepVal 0 a = 1 <;> by_cases h2 : stepVal 1 a = 0 <;>
          simp [isFlip, h1, h2]
      -- Search from the end (`d = len x - 1 - t`): least `d < len x` where step `len x - 1 - d` is
      -- a reset!
      let resetFromEnd : (Fin (q + 2) → ℕ) → ℕ := fun a =>
        isReset (consArg (len (a 1) - 1 - a 0) (fun i => a i.succ))
      have hresetFromEnd : InAlg2ODE resetFromEnd :=
        hisReset.comp_consTail ((((InODEAlg.proj 1).len).sub (.one _)).sub (.proj 0))
      let hasReset : (Fin (q + 1) → ℕ) → ℕ := fun args =>
        if ∃ d < len (args 0), resetFromEnd (consArg d args) ≠ 0 then 1 else 0
      let lastResetDist : (Fin (q + 1) → ℕ) → ℕ := fun args =>
        muLt (len (args 0)) (fun d => resetFromEnd (consArg d args) ≠ 0)
      have hhasReset : InAlg2ODE hasReset := inODEAlg_exists_lt_len (.proj 0) hresetFromEnd
      have hlastDist : InAlg2ODE lastResetDist := inODEAlg_mu_lt_len (.proj 0) hresetFromEnd
      -- Start step `startIdx`: if `hasReset`, `len x - lastResetDist` (right after last reset);
      -- else `0`.
      -- Start value `startVal`: if `hasReset`, `sgNat (stepVal 0 (len x - 1 - lastResetDist, x,
      -- y))`; else `sgNat (g y)`.
      let startIdx : (Fin (q + 1) → ℕ) → ℕ := fun args =>
        if hasReset args ≠ 0 then len (args 0) - lastResetDist args else 0
      let startVal : (Fin (q + 1) → ℕ) → ℕ := fun args =>
        if hasReset args ≠ 0 then
          sgNat (stepVal 0 (consArg (len (args 0) - 1 - lastResetDist args) args))
        else sgNat (g (fun i => args i.succ))
      have hstartIdx : InAlg2ODE startIdx :=
        InODEAlg.cond hhasReset (((InODEAlg.proj 0).len).sub hlastDist) (.zero _)
      have hstartVal : InAlg2ODE startVal := by
        have hsv0 : InAlg2ODE (fun args : Fin (q + 1) → ℕ =>
            stepVal 0 (consArg (len (args 0) - 1 - lastResetDist args) args)) :=
          (hstepVal 0).comp_consArg_nu ((((InODEAlg.proj 0).len).sub (.one _)).sub hlastDist)
        exact InODEAlg.cond hhasReset hsv0.sg (InODEAlg.comp ihg (fun i => .proj i.succ)).sg
      -- Count flips at `t ∈ [startIdx, len x)` using ONE `ℓ-2ODE` (`cmodn 2`)!
      let flipStep : (Fin (q + 2) → ℕ) → ℕ := fun a =>
        if startIdx (fun i => a i.succ) ≤ len (a 0) ∧
            isFlip (consArg (len (a 0)) (fun i => a i.succ)) ≠ 0 then 1 else 0
      have hflipStep : InAlg2ODE flipStep := by
        have hif : InAlg2ODE (fun a : Fin (q + 2) → ℕ =>
            isFlip (consArg (len (a 0)) (fun i => a i.succ))) :=
          hisFlip.comp_consTail ((InODEAlg.proj 0).len)
        have h := (InODEAlg.leInd (InODEAlg.comp hstartIdx (fun i => .proj i.succ))
          ((InODEAlg.proj 0).len)).andBool hif
        convert h using 1; funext a
        by_cases h1 : startIdx (fun i => a i.succ) ≤ len (a 0) <;>
          by_cases h2 : isFlip (consArg (len (a 0)) (fun i => a i.succ)) ≠
            0 <;> simp [flipStep, h1, h2]
      let parityFn : (Fin (q + 2) → ℕ) → ℕ := fun a =>
        (startVal (fun i => a i.succ) + ∑ u ∈ Finset.range (len (a 0)),
          flipStep (consArg (alpha u) (fun i => a i.succ))) % 2
      have hparity_ode : IsLengthNODE 2 parityFn startVal flipStep := by
        refine ⟨by omega, fun args => ?_, fun a => by simp only [flipStep]; split_ifs <;> omega,
          fun args => ?_, ?_⟩
        · simp only [startVal]; split_ifs
          · exact Nat.lt_succ_of_le (sgNat_le_one _)
          · exact Nat.lt_succ_of_le (sgNat_le_one _)
        · simp only [parityFn, consArg_eq_finCons, Fin.cons_zero, Fin.cons_succ, len_zero,
          Finset.range_zero,
            Finset.sum_empty, add_zero]
          have hlt : startVal args < 2 := by
            simp only [startVal]; split_ifs
            · exact Nat.lt_succ_of_le (sgNat_le_one _)
            · exact Nat.lt_succ_of_le (sgNat_le_one _)
          exact Nat.mod_eq_of_lt hlt
        · intro x args
          change (parityFn (consArg (x + 1) args) : ℤ) = (parityFn (consArg x args) : ℤ) +
            ((len (x + 1) : ℤ) - (len x : ℤ)) * _
          rw [len_succ_sub_int]
          split_ifs with h
          · rw [one_mul]
            have hlen1 : len (x + 1) = len x + 1 := by
              rw [len_succ_eq_ite, ite_eq_left h]
            have hlt : parityFn (consArg x args) < 2 := Nat.mod_lt _ (by omega)
            have hfs1 : flipStep (consArg x args) ≤ 1 := by
              simp only [flipStep]; split_ifs <;> omega
            have hmod := nODE_step_eq_mod (by omega : 1 < 2) hlt hfs1
            rw [hmod]
            congr 1
            simp only [parityFn, consArg_eq_finCons, Fin.cons_zero, Fin.cons_succ, hlen1,
              Finset.sum_range_succ, ← add_assoc, Nat.mod_add_mod]
            rw [← h]
          · have hlen1 : len (x + 1) = len x := by
              rw [len_succ_eq_ite, ite_eq_right h]
            simp only [parityFn, consArg_eq_finCons, Fin.cons_zero, Fin.cons_succ, hlen1, zero_mul,
              add_zero]
      have hparity : InAlg2ODE parityFn := .extraNODE rfl hstartVal hflipStep hparity_ode
      have hcomp : InAlg2ODE (fun args : Fin (q + 1) → ℕ => parityFn (consArg (args 0) args)) :=
        hparity.comp_consArg_nu (.proj 0)
      -- Verify `parityFn (consArg (args 0) args) = f args` by induction on `t` along prefixes of
      -- `args 0`!
      convert hcomp using 1
      funext args
      have hargs : args = consArg (args 0) (fun i => args i.succ) := by
        funext j; refine Fin.cases rfl (fun _ => rfl) j
      set x := args 0
      set y := fun i : Fin q => args i.succ
      have hstep_recur : ∀ t < len x,
          f (consArg (msp x (len x - (t + 1))) y) =
            stepVal (f (consArg (msp x (len x - t)) y)) (consArg t args) := by
        intro t ht
        have hxpos : 0 < x := by
          by_contra h0; have : x = 0 := by omega
          rw [this, len_zero] at ht; omega
        have hpref_step : msp x (len x - (t + 1)) =
            2 * msp x (len x - t) + bit (len x - 1 - t) x := by
          simp only [msp_eq_div, bit_eq_div_mod]
          have he : len x - t = (len x - (t + 1)) + 1 := by omega
          have he2 : len x - 1 - t = len x - (t + 1) := by omega
          rw [he, he2, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
          exact (Nat.div_add_mod (x / 2 ^ (len x - (t + 1))) 2).symm
        have hstep_eq : stepVal (f (consArg (msp x (len x - t)) y)) (consArg t args) =
            if bit (len x - 1 - t) x = 0 then
              sgNat (h₀ (consArg (f (consArg (msp x (len x - t)) y)) (consArg (msp x (len x -
                t)) y)))
            else
              sgNat (h₁ (consArg (f (consArg (msp x (len x - t)) y)) (consArg (msp x (len x -
                t)) y))) := by
          simp only [stepVal, xPrefix, consArg_eq_finCons, Fin.cons_zero, Fin.cons_succ]
          rfl
        have hsg_eq : ∀ n, n ≤ 1 → sgNat n = n := fun n hn => by
          simp only [sgNat_eq_ite]; rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl <;> simp
        rw [hstep_eq, hpref_step]
        rcases bit_eq_zero_or_one (len x - 1 - t) x with hb | hb
        · rw [hb, add_zero, ite_eq_left rfl]
          have hmsp_ne : msp x (len x - t) ≠ 0 := by
            have htpos : 0 < t := by
              by_contra ht0
              have ht' : t = 0 := by omega
              rw [ht', Nat.sub_zero, bit_eq_one_iff.mpr (testBit_len_sub_one hxpos.ne')] at hb
              omega
            have hlt_len : len x - t < len x := by omega
            have hge : 2 ^ (len x - 1) ≤ x := two_pow_len_sub_one_le hxpos
            have hpow : 2 ^ (len x - t) ≤ 2 ^ (len x - 1) :=
              Nat.pow_le_pow_right (by omega) (by omega)
            simp only [msp_eq_div]; exact (Nat.div_pos (hpow.trans hge) (Nat.two_pow_pos _)).ne'
          have hrec0 := hbrn.2.2.1 (msp x (len x - t)) y hmsp_ne
          simp only [s0_eq_mul] at hrec0
          rw [← hrec0, hsg_eq _ (hbrn.1 _)]
        · rw [hb, ite_eq_right (by omega)]
          have hrec1 := hbrn.2.2.2 (msp x (len x - t)) y
          simp only [s1_eq_mul_add] at hrec1
          rw [← hrec1, hsg_eq _ (hbrn.1 _)]
      have hf_le1 : ∀ z, f (consArg z y) ≤ 1 := fun z => hbrn.1 (consArg z y)
      have hcons1 : ∀ d, consArg d args 1 = x := fun d => by
        rw [show (1 : Fin (q + 2)) = (0 : Fin (q + 1)).succ from by
          ext; simp [Nat.mod_eq_of_lt (show 1 < q + 2 by omega)]]
        rfl
      have htraj : ∀ t, startIdx args ≤ t → t ≤ len x →
          f (consArg (msp x (len x - t)) y) =
            (startVal args + ∑ u ∈ Finset.range t, flipStep (consArg (alpha u) args)) % 2 := by
        intro t ht1 ht2
        induction t with
        | zero =>
          have hst0 : startIdx args = 0 := by omega
          have hno : hasReset args = 0 := by
            by_contra hne
            simp only [startIdx, hne, ne_eq, not_false_eq_true, ↓reduceIte] at hst0
            have hex : ∃ d < len x, resetFromEnd (consArg d args) ≠ 0 := by
              simp only [hasReset] at hne
              split_ifs at hne with h
              · exact h
              · cases hne rfl
            have hlt : lastResetDist args < len x := (muLt_spec hex).1
            change len x - lastResetDist args = 0 at hst0
            omega
          have hmsp0 : msp x (len x) = 0 := by
            simp [msp_eq_div, Nat.div_eq_of_lt (lt_two_pow_len x)]
          have hgf : g y ≤ 1 := by have := hf_le1 0; rwa [hbrn.2.1 y] at this
          simp only [Nat.sub_zero, hmsp0, hbrn.2.1 y, startVal, hno, ne_eq, not_true_eq_false,
            ↓reduceIte, Finset.range_zero, Finset.sum_empty, add_zero, sgNat_eq_ite]
          change g y = (if 0 < g y then 1 else 0) % 2
          rcases (by omega : g y = 0 ∨ g y = 1) with h0 | h0 <;> simp [h0]
        | succ t ih =>
          by_cases heq : startIdx args = t + 1
          · -- At `t + 1 = startIdx args`: `hasReset ≠ 0` and `t = len x - 1 - lastResetDist`.
            have hhas : hasReset args ≠ 0 := by
              intro h0; simp [startIdx, h0] at heq
            have hex : ∃ d < len x, resetFromEnd (consArg d args) ≠ 0 := by
              simp only [hasReset] at hhas
              split_ifs at hhas with h
              · exact h
              · exact (hhas rfl).elim
            obtain ⟨hdlt, hdres, _⟩ := muLt_spec hex
            have ht_eq : t = len x - 1 - lastResetDist args := by
              simp only [startIdx, hhas, ne_eq, not_false_eq_true, ↓reduceIte] at heq
              change len x - lastResetDist args = t + 1 at heq; omega
            have hres_t : stepVal 0 (consArg t args) = stepVal 1 (consArg t args) := by
              simp only [resetFromEnd, isReset, hcons1, consArg_eq_finCons, Fin.cons_zero,
                Fin.cons_succ] at hdres
              change (if stepVal 0 (consArg (len x - 1 - lastResetDist args) args) =
                  stepVal 1 (consArg (len x - 1 - lastResetDist args) args) then 1 else 0) ≠ 0
                at hdres
              rw [← ht_eq] at hdres
              split_ifs at hdres with h
              · exact h
              · exact (hdres rfl).elim
            have hsum0 : ∑ u ∈ Finset.range (t + 1), flipStep (consArg (alpha u) args) = 0 :=
              Finset.sum_eq_zero fun u hu => by
                have hu' := Finset.mem_range.mp hu
                simp only [flipStep, consArg_eq_finCons, Fin.cons_zero, Fin.cons_succ, len_alpha]
                rw [ite_eq_right (fun h => by have : startIdx args ≤ u := h.1; omega)]
            rw [hsum0, add_zero, hstep_recur t (by omega)]
            have hprev_le := hf_le1 (msp x (len x - t))
            have hval_eq : stepVal (f (consArg (msp x (len x - t)) y)) (consArg t args) =
                stepVal 0 (consArg t args) := by
              rcases (by omega : f (consArg (msp x (len x - t)) y) = 0 ∨
                  f (consArg (msp x (len x - t)) y) = 1) with h0 | h1
              · rw [h0]
              · rw [h1, ← hres_t]
            have hval_le : stepVal 0 (consArg t args) ≤ 1 := by
              rw [← hval_eq, ← hstep_recur t (by omega)]; exact hf_le1 _
            rw [hval_eq]
            simp only [startVal, hhas, ne_eq, not_false_eq_true, ↓reduceIte, sgNat_eq_ite]
            change stepVal 0 (consArg t args) =
              (if 0 < stepVal 0 (consArg (len x - 1 - lastResetDist args) args) then 1 else 0) % 2
            rw [← ht_eq]
            rcases (by omega : stepVal 0 (consArg t args) = 0 ∨
              stepVal 0 (consArg t args) = 1) with h0 | h0 <;> simp [h0]
          · -- `startIdx args ≤ t`: step `t` is NOT a reset (either Identity or Flip)!
            have hst_le : startIdx args ≤ t := by omega
            have hnot_res : stepVal 0 (consArg t args) ≠ stepVal 1 (consArg t args) := by
              intro hres
              have hd_lt : len x - 1 - t < len x := by omega
              have hd_res : resetFromEnd (consArg (len x - 1 - t) args) ≠ 0 := by
                have hteq : len x - 1 - (len x - 1 - t) = t := by omega
                simp only [resetFromEnd, isReset, hcons1]
                change (if stepVal 0 (consArg (len x - 1 - (len x - 1 - t)) args) =
                    stepVal 1 (consArg (len x - 1 - (len x - 1 - t)) args) then 1 else 0) ≠ 0
                rw [hteq, hres]; simp
              have hex : ∃ d < len x, resetFromEnd (consArg d args) ≠ 0 := ⟨_, hd_lt, hd_res⟩
              have hhas : hasReset args ≠ 0 := by
                simp only [hasReset]
                change (if ∃ d < len x, resetFromEnd (consArg d args) ≠ 0 then 1 else 0) ≠ 0
                rw [ite_eq_left hex]; simp
              have hmin := (muLt_spec hex).2.2
              have hle_dist : lastResetDist args ≤ len x - 1 - t := by
                by_contra hgt; exact hmin (len x - 1 - t) (not_le.mp hgt) hd_res
              simp only [startIdx, hhas, ne_eq, not_false_eq_true, ↓reduceIte] at hst_le
              change len x - lastResetDist args ≤ t at hst_le
              omega
            have h01 : stepVal 0 (consArg t args) ≤ 1 ∧ stepVal 1 (consArg t args) ≤ 1 :=
              ⟨hstepVal_le1 0 _, hstepVal_le1 1 _⟩
            have hih := ih hst_le (by omega)
            rw [hstep_recur t (by omega), Finset.sum_range_succ, ← add_assoc, ← Nat.mod_add_mod]
            rw [← hih]
            have hprev_le := hf_le1 (msp x (len x - t))
            have hfs : flipStep (consArg (alpha t) args) =
                if stepVal 0 (consArg t args) = 1 ∧
                  stepVal 1 (consArg t args) = 0 then 1 else 0 := by
              simp only [flipStep, isFlip, consArg_eq_finCons, Fin.cons_zero, Fin.cons_succ,
                len_alpha, hst_le,
                true_and]
              by_cases hc : stepVal 0 (consArg t args) = 1 ∧ stepVal 1 (consArg t args) = 0 <;>
                simp [hc]
            rw [hfs]
            rcases (by omega : stepVal 0 (consArg t args) = 0 ∨
              stepVal 0 (consArg t args) = 1) with h0 | h0 <;>
              rcases (by omega : stepVal 1 (consArg t args) = 0 ∨
                stepVal 1 (consArg t args) = 1) with h1 | h1 <;>
              rcases (by omega : f (consArg (msp x (len x - t)) y) = 0 ∨
                f (consArg (msp x (len x - t)) y) = 1) with hv | hv
            · exact (hnot_res (h0.trans h1.symm)).elim
            · exact (hnot_res (h0.trans h1.symm)).elim
            · simp [h0, h1, hv]
            · simp [h0, h1, hv]
            · simp [h0, h1, hv]
            · simp [h0, h1, hv]
            · exact (hnot_res (h0.trans h1.symm)).elim
            · exact (hnot_res (h0.trans h1.symm)).elim
      have hfinal := htraj (len x) (by
        simp only [startIdx]; split_ifs with h
        · exact Nat.sub_le _ _
        · exact Nat.zero_le _) le_rfl
      rw [Nat.sub_self, msp_zero_right, ← hargs] at hfinal
      simpa [parityFn, consArg_eq_finCons] using hfinal
  · intro hf
    induction hf with
    | basic hb => exact .basic hb
    | oracle ho => exact False.elim ho
    | comp _ _ ihg ihh => exact .comp ihg ihh
    | ode1 _ _ hode ihg ihk => exact .ode1 ihg ihk hode
    | @extraNODE n' q f g k hS _ _ hode ihg ihk =>
      cases hS
      -- `f(consArg x y) = (g y + ∑_{u < len x} k(alpha u, y)) % 2`.
      -- `h₀(v, x, y) = h₁(v, x, y) = (v + k(alpha (len x), y)) % 2 = xor(v, k(alpha (len x), y))`!
      let alphaLen : (Fin (q + 2) → ℕ) → ℕ := fun a => smash 1 (a 1) - 1
      have halphaLen : InAlg1BRN alphaLen :=
        inAlg1BRN_of_inACDL (((InODEAlg.one _).smash (.proj 1)).sub (.one _))
      let kAtLen : (Fin (q + 2) → ℕ) → ℕ := fun a =>
        k (consArg (alpha (len (a 1))) (fun i => a i.succ.succ))
      have hkAtLen : InAlg1BRN kAtLen := by
        have hc := InAlg1BRN.comp ihk
          (hs := fun idx : Fin (q + 1) =>
            Fin.cases alphaLen (fun i a => a i.succ.succ) idx)
          (fun idx => Fin.cases halphaLen (fun i => .basic (.proj i.succ.succ)) idx)
        convert hc using 1; funext a; dsimp only [kAtLen]; congr 1; funext idx
        refine Fin.cases ?_ (fun _ => rfl) idx
        simp [alphaLen, alpha_eq_pow_sub]
      -- `xor(v, b)` for `v, b ∈ {0, 1}` = `(v - b) + (b - v)`!
      let hStep : (Fin (q + 2) → ℕ) → ℕ := fun a => (a 0 - kAtLen a) + (kAtLen a - a 0)
      have hhStep : InAlg1BRN hStep :=
        InAlg1BRN.comp (inAlg1BRN_of_inACDL (InODEAlg.add (.proj 0) (.proj 1)))
          (hs := ![fun a => a 0 - kAtLen a, fun a => kAtLen a - a 0])
          (fun j => Fin.cases
            (InAlg1BRN.comp (inAlg1BRN_of_inACDL (InODEAlg.sub (.proj 0) (.proj 1)))
              (hs := ![fun a => a 0, kAtLen])
              (fun i => Fin.cases (.basic (.proj 0))
                (fun i' => by rw [Subsingleton.elim i' 0]; exact hkAtLen) i))
            (fun j' => by
              rw [Subsingleton.elim j' 0]
              exact InAlg1BRN.comp (inAlg1BRN_of_inACDL (InODEAlg.sub (.proj 0) (.proj 1)))
                (hs := ![kAtLen, fun a => a 0])
                (fun i => Fin.cases hkAtLen
                  (fun i' => by rw [Subsingleton.elim i' 0]; exact .basic (.proj 0)) i)) j)
      have hbrn : IsKBRN 1 f g (fun a v => hStep (consArg v a)) (fun a v => hStep (consArg v a))
        := by
        refine ⟨fun a => by have := isLengthNODE_lt hode a; omega, hode.2.2.2.1, ?_, ?_⟩
        · intro x y hx
          rw [isLengthNODE_closed_form hode, isLengthNODE_closed_form hode, s0_eq_mul,
            len_two_mul hx,
            Finset.sum_range_succ, ← add_assoc, ← Nat.mod_add_mod]
          have h1 : (g y + ∑ u ∈ Finset.range (len x), k (consArg (alpha u) y)) % 2 ≤ 1 := by
            have := Nat.mod_lt (g y +
              ∑ u ∈ Finset.range (len x), k (consArg (alpha u) y)) (by omega : 0 < 2)
            omega
          have h2 : k (consArg (alpha (len x)) y) ≤ 1 := hode.2.2.1 _
          simp only [hStep, kAtLen, consArg_eq_finCons, Fin.cons_zero, Fin.cons_succ]
          rcases (by omega : (g y + ∑ u ∈ Finset.range (len x), k (consArg (alpha u) y)) % 2 = 0 ∨
              (g y + ∑ u ∈ Finset.range (len x), k (consArg (alpha u) y)) % 2 = 1) with hv | hv <;>
            rcases (by omega : k (consArg (alpha (len x)) y) = 0 ∨
              k (consArg (alpha (len x)) y) = 1) with hk0 | hk0 <;>
            simp [hv, hk0]
        · intro x y
          have hlen1 : len (s1 x) = len x + 1 := by
            by_cases hx : x = 0
            · subst hx; simp [s1_eq_mul_add]
            · exact len_two_mul_add_one hx
          rw [isLengthNODE_closed_form hode, isLengthNODE_closed_form hode, hlen1,
            Finset.sum_range_succ, ← add_assoc, ← Nat.mod_add_mod]
          have h1 : (g y + ∑ u ∈ Finset.range (len x), k (consArg (alpha u) y)) % 2 ≤ 1 := by
            have := Nat.mod_lt (g y +
              ∑ u ∈ Finset.range (len x), k (consArg (alpha u) y)) (by omega : 0 < 2)
            omega
          have h2 : k (consArg (alpha (len x)) y) ≤ 1 := hode.2.2.1 _
          simp only [hStep, kAtLen, consArg_eq_finCons, Fin.cons_zero, Fin.cons_succ]
          rcases (by omega : (g y + ∑ u ∈ Finset.range (len x), k (consArg (alpha u) y)) % 2 = 0 ∨
              (g y + ∑ u ∈ Finset.range (len x), k (consArg (alpha u) y)) % 2 = 1) with hv | hv <;>
            rcases (by omega : k (consArg (alpha (len x)) y) = 0 ∨
              k (consArg (alpha (len x)) y) = 1) with hk0 | hk0 <;>
            simp [hv, hk0]
      exact .oneBRN ihg hhStep hhStep hbrn
    | extraNODEStar hS => cases hS
    | extraNODENonStrict hS => cases hS
    | extra0ODE hS => cases hS
    | extra0ODEGen hS => cases hS

/-! ### Non-uniform layered circuits with description oracles (`prop:nonUnif`, `lemma:3nonUnif`) -/

/-- A non-uniform constant-depth polynomial-size layered circuit family over `{¬, ∧, ∨, MOD_n}`
taking `p` inputs of width `N` (`ArXiv_ICALP.tex:1303, 1526`). -/
structure NonUnifLayeredCircuit (n p : ℕ) where
  /-- Constant depth `d`. -/
  depth : ℕ
  /-- Width exponent `k` (`N ^ k` gates per layer). -/
  widthExp : ℕ
  /-- Output exponent `m` (`N ^ m` output bits read from layer `depth`). -/
  outExp : ℕ
  /-- `0 < outExp`. -/
  outExp_pos : 0 < outExp
  /-- `outExp ≤ widthExp`. -/
  outExp_le : outExp ≤ widthExp
  /-- Layer-0 input-bit selector: `inEdge N j u b = 1` iff gate `u` reads bit `b` of input `j`. -/
  inEdge : ℕ → Fin p → ℕ → ℕ → ℕ
  /-- Layer-0 constant-true gate indicator. -/
  constTrue : ℕ → ℕ → ℕ
  /-- Edge indicator from layer `l` gate `v` to layer `l + 1` gate `u`. -/
  edge : ℕ → Fin depth → ℕ → ℕ → ℕ
  /-- Gate type code at layer `l + 1`, gate `u`: `0 = AND`, `1 = OR`, `2 = NOT`, `3 = MOD_n`. -/
  gateType : ℕ → Fin depth → ℕ → ℕ

/-- Layer-by-layer Boolean evaluation of a `NonUnifLayeredCircuit n p` at input width `N`. -/
def NonUnifLayeredCircuit.evalLayer {n p : ℕ} (C : NonUnifLayeredCircuit n p)
    (N : ℕ) (x : Fin p → ℕ) : (l : ℕ) → l ≤ C.depth → ℕ → Bool
  | 0, _, u =>
    decide (C.constTrue N u ≠ 0 ∨
      ∃ j : Fin p, ∃ b < N, C.inEdge N j u b ≠ 0 ∧ (x j).testBit b = true)
  | l + 1, hl, u =>
    let prev := C.evalLayer N x l (Nat.le_of_succ_le hl)
    let fl : Fin C.depth := ⟨l, hl⟩
    match C.gateType N fl u with
    | 0 => decide (∀ v < N ^ C.widthExp, C.edge N fl u v ≠ 0 → prev v = true)
    | 1 => decide (∃ v < N ^ C.widthExp, C.edge N fl u v ≠ 0 ∧ prev v = true)
    | 2 => !decide (∃ v < N ^ C.widthExp, C.edge N fl u v ≠ 0 ∧ prev v = true)
    | _ => decide (((Finset.range (N ^ C.widthExp)).filter fun v =>
        C.edge N fl u v ≠ 0 ∧ prev v = true).card % n ≠ 0)

/-- Function `(Fin p → ℕ) → ℕ` computed by a `NonUnifLayeredCircuit n p` using
`N = len (2 + ∑ x_j)`. -/
def NonUnifLayeredCircuit.evalFn {n p : ℕ} (C : NonUnifLayeredCircuit n p) (x : Fin p → ℕ) : ℕ :=
  let N := len (2 + ∑ j : Fin p, x j)
  ∑ r ∈ Finset.range (N ^ C.outExp),
    (C.evalLayer N x C.depth le_rfl r).toNat * 2 ^ r

/-- The circuit-description oracle family `circ_C` of a `NonUnifLayeredCircuit n p`
(`ArXiv_ICALP.tex:1303, 1526`). -/
def circOracle {n p : ℕ} (C : NonUnifLayeredCircuit n p) : ∀ q, Set ((Fin q → ℕ) → ℕ)
  | 2 => {fun a => C.constTrue (a 0) (a 1)}
  | 3 =>
    {f | ∃ j : Fin p, f = fun a => C.inEdge (a 0) j (a 1) (a 2)} ∪
    {f | ∃ l : Fin C.depth, f = fun a => C.gateType (a 0) l (a 1)} ∪
    {f | ∃ l : Fin C.depth, f = fun a => C.edge (a 0) l (a 1) (a 2)}
  | _ => ∅

/-- Propositions `prop:nonUnif` (`n = 2`, `ArXiv_ICALP.tex:1303`), `lemma:3nonUnif` (`n = 3`,
`ArXiv_ICALP.tex:1526`), and the general `n > 1` non-uniform simulation: any function computed by
a `NonUnifLayeredCircuit n p` belongs to `[ℬ₀, circ_C; ∘, ℓ-ODE₁, ℓ-nODE]`. -/
theorem nonUnif_inODEAlg {n p : ℕ} (hn : 1 < n) (C : NonUnifLayeredCircuit n p) :
    InODEAlg (circOracle C) (.nODE n) C.evalFn := by
  let Zfn : (Fin p → ℕ) → ℕ := fun x => 2 + ∑ j : Fin p, x j
  have hZfn : InODEAlg (circOracle C) (.nODE n) Zfn := by
    have hsum : ∀ (k : ℕ) (hk : k ≤ p),
        InODEAlg (circOracle C) (.nODE n) (fun x : Fin p →
          ℕ => ∑ j : Fin k, x ⟨j.val, by omega⟩) := by
      intro k hk; induction k with
      | zero => simpa using InODEAlg.zero p
      | succ k ih =>
        have h := (ih (Nat.le_of_succ_le hk)).add (.proj ⟨k, hk⟩)
        convert h using 1; funext x; rw [Fin.sum_univ_castSucc]; rfl
    exact (InODEAlg.const p 2).add (by have h := hsum p le_rfl; convert h using 1)
  have hLayer : ∀ (l : ℕ) (hl : l ≤ C.depth),
      InODEAlg (circOracle C) (.nODE n) (fun args : Fin (p + 1) → ℕ =>
        (C.evalLayer (len (Zfn (fun i => args i.succ))) (fun i => args i.succ) l hl (args 0)).toNat)
          := by
    intro l
    induction l with
    | zero =>
      intro _
      let Nshift : (Fin (p + 1) → ℕ) → ℕ := fun a => len (Zfn (fun i => a i.succ))
      have hNshift : InODEAlg (circOracle C) (.nODE n) Nshift :=
        (InODEAlg.comp hZfn (fun i => .proj i.succ)).len
      have hct : InODEAlg (circOracle C) (.nODE n)
          (fun a : Fin (p + 1) → ℕ => C.constTrue (Nshift a) (a 0)) :=
        InODEAlg.comp2
          (.oracle (f := fun v : Fin 2 → ℕ => C.constTrue (v 0) (v 1)) (by simp [circOracle]))
          hNshift (.proj 0)
      have hin : ∀ j : Fin p, InODEAlg (circOracle C) (.nODE n)
          (fun a : Fin (p + 1) → ℕ =>
            if ∃ b < Nshift a, C.inEdge (Nshift a) j (a 0) b ≠ 0 ∧ (a j.succ).testBit b = true
            then 1 else 0) := fun j => by
        let Zshift : (Fin (p + 1) → ℕ) → ℕ := fun a => Zfn (fun i => a i.succ)
        have hZshift : InODEAlg (circOracle C) (.nODE n) Zshift :=
          InODEAlg.comp hZfn (fun i => .proj i.succ)
        have hEdge : InODEAlg (circOracle C) (.nODE n)
            (fun a : Fin (p + 2) →
              ℕ => C.inEdge (len (Zshift (fun i => a i.succ))) j (a 1) (a 0)) := by
          have ho : InODEAlg (circOracle C) (.nODE n)
              (fun v : Fin 3 → ℕ => C.inEdge (v 0) j (v 1) (v 2)) :=
            .oracle (by
              simp only [circOracle, Set.mem_union, Set.mem_ofPred_eq]
              left; left; exact ⟨j, rfl⟩)
          have hc := InODEAlg.comp ho
            (hs := ![fun a : Fin (p + 2) → ℕ => len (Zshift (fun i => a i.succ)),
                     fun a => a 1, fun a => a 0])
            (fun idx => by
              fin_cases idx
              · exact (InODEAlg.comp hZshift (fun i => .proj i.succ)).len
              · exact .proj 1
              · exact .proj 0)
          exact hc
        have hP := hEdge.andBool ((InODEAlg.proj 0).bit (.proj j.succ.succ))
        have hEx := inODEAlg_exists_lt_len hZshift hP
        convert hEx using 1; funext a
        congr 1; refine propext (exists_congr fun b => and_congr_right fun _ => ?_)
        simp only [Zshift, Nshift, consArg_eq_finCons, Fin.cons_zero, Fin.cons_succ]
        have hbt : bit b (a j.succ) ≠ 0 ↔ (a j.succ).testBit b = true := by
          simp only [bit]; cases (a j.succ).testBit b <;> simp
        rw [← hbt]
        by_cases h1 : C.inEdge (len (Zfn (fun i => a i.succ))) j (a 0) b ≠ 0 <;>
          by_cases h2 : bit b (a j.succ) ≠ 0 <;> simp [h1, h2]
      have hOrAll : ∀ (k : ℕ) (hk : k ≤ p),
          InODEAlg (circOracle C) (.nODE n) (fun a : Fin (p + 1) → ℕ =>
            if ∃ j : Fin k, ∃ b < Nshift a,
                C.inEdge (Nshift a) ⟨j.val, by omega⟩ (a 0) b ≠ 0 ∧
                (a ⟨j.val + 1, by omega⟩).testBit b = true
            then 1 else 0) := by
        intro k hk
        induction k with
        | zero => simpa using InODEAlg.zero (p + 1)
        | succ k ihk =>
          have h := (ihk (Nat.le_of_succ_le hk)).orBool (hin ⟨k, hk⟩)
          convert h using 1; funext a
          have hiff : ((if ∃ j : Fin k, ∃ b < Nshift a,
                C.inEdge (Nshift a) ⟨j.val, by omega⟩ (a 0) b ≠ 0 ∧
                (a ⟨j.val + 1, by omega⟩).testBit b = true then 1 else 0) ≠ 0 ∨
              (if ∃ b < Nshift a, C.inEdge (Nshift a) ⟨k, hk⟩ (a 0) b ≠ 0 ∧
                (a (⟨k, hk⟩ : Fin p).succ).testBit b = true then 1 else 0) ≠ 0) ↔
              ∃ j : Fin (k + 1), ∃ b < Nshift a,
                C.inEdge (Nshift a) ⟨j.val, by omega⟩ (a 0) b ≠ 0 ∧
                (a ⟨j.val + 1, by omega⟩).testBit b = true := by
            simp only [ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not]
            constructor
            · rintro (⟨j, hj⟩ | hlast)
              · exact ⟨j.castSucc, hj⟩
              · exact ⟨Fin.last k, hlast⟩
            · rintro ⟨j, hj⟩
              refine Fin.lastCases (fun hj => Or.inr hj) (fun j' hj => Or.inl ⟨j', hj⟩) j hj
          by_cases hex : ∃ j : Fin (k + 1), ∃ b < Nshift a,
              C.inEdge (Nshift a) ⟨j.val, by omega⟩ (a 0) b ≠ 0 ∧
              (a ⟨j.val + 1, by omega⟩).testBit b = true
          · rw [ite_eq_left hex, ite_eq_left (hiff.mpr hex)]
          · rw [ite_eq_right hex, ite_eq_right (mt hiff.mp hex)]
      have hTot := hct.orBool (hOrAll p le_rfl)
      convert hTot using 1; funext a
      simp only [NonUnifLayeredCircuit.evalLayer, Nshift]
      by_cases hor : C.constTrue (len (Zfn (fun i => a i.succ))) (a 0) ≠ 0 ∨
          ∃ j : Fin p, ∃ b < len (Zfn (fun i => a i.succ)),
            C.inEdge (len (Zfn (fun i => a i.succ))) j (a 0) b ≠ 0 ∧ (a j.succ).testBit b = true
      · have h1 : C.constTrue (len (Zfn (fun i => a i.succ))) (a 0) ≠ 0 ∨
            (if ∃ j : Fin p, ∃ b < len (Zfn (fun i => a i.succ)),
              C.inEdge (len (Zfn (fun i => a i.succ))) ⟨j.val, j.isLt⟩ (a 0) b ≠ 0 ∧
              (a ⟨j.val + 1, by omega⟩).testBit b = true then 1 else 0) ≠ 0 := by
          rcases hor with h | ⟨j, b, hb, he, ht⟩
          · exact Or.inl h
          · right
            rw [ite_eq_left ⟨j, b, hb, he, ht⟩]
            omega
        rw [decide_eq_true hor, ite_eq_left h1]; rfl
      · have h1 : ¬(C.constTrue (len (Zfn (fun i => a i.succ))) (a 0) ≠ 0 ∨
            (if ∃ j : Fin p, ∃ b < len (Zfn (fun i => a i.succ)),
              C.inEdge (len (Zfn (fun i => a i.succ))) ⟨j.val, j.isLt⟩ (a 0) b ≠ 0 ∧
              (a ⟨j.val + 1, by omega⟩).testBit b = true then 1 else 0) ≠ 0) := by
          push Not at hor ⊢; refine ⟨hor.1, ?_⟩
          rw [ite_eq_right (by rintro ⟨j, b, hb, he, ht⟩; exact hor.2 j b hb he ht)]
        rw [decide_eq_false hor, ite_eq_right h1]; rfl
    | succ l ih =>
      intro hl
      have hprev := ih (Nat.le_of_succ_le hl)
      let fl : Fin C.depth := ⟨l, hl⟩
      let Zs : (Fin (p + 1) → ℕ) → ℕ := fun a => Zfn (fun i => a i.succ)
      have hZs : InODEAlg (circOracle C) (.nODE n) Zs := InODEAlg.comp hZfn (fun i => .proj i.succ)
      let Wbound : (Fin (p + 1) → ℕ) → ℕ := fun a => smashPow C.widthExp (Zs a)
      have hWbound : InODEAlg (circOracle C) (.nODE n) Wbound := hZs.smashPow C.widthExp
      let Npow : (Fin (p + 1) → ℕ) → ℕ := fun a => (len (Zs a)) ^ C.widthExp
      have hNpow : InODEAlg (circOracle C) (.nODE n) Npow := by
        let Bw : (Fin (p + 1) → ℕ) → ℕ := fun a => smashPow (C.widthExp + 1) (Zs a)
        have hBw : InODEAlg (circOracle C) (.nODE n) Bw := hZs.smashPow (C.widthExp + 1)
        have hpos : ∀ a, 2 ≤ len (Zs a) := fun a => by
          have : 2 ^ 1 ≤ Zs a := by simp [Zs, Zfn]
          have := lt_len_iff_two_pow_le.mpr this; omega
        refine pow_const_inODEAlg C.widthExp hZs.len hBw
          (fun a => (Nat.le_self_pow (Nat.succ_ne_zero _) _).trans
            (pow_len_lt_len_smashPow (C.widthExp + 1) (Zs a)).le)
          (fun a => (Nat.pow_le_pow_right (by have := hpos a; omega) (Nat.le_succ _)).trans
            (pow_len_lt_len_smashPow (C.widthExp + 1) (Zs a)).le)
      -- Edge and previous-layer value at `(v, u, x)` (`Fin (p + 2) → ℕ`):
      have hEdge : InODEAlg (circOracle C) (.nODE n) (fun a : Fin (p + 2) → ℕ =>
          C.edge (len (Zs (fun i => a i.succ))) fl (a 1) (a 0)) := by
        have ho : InODEAlg (circOracle C) (.nODE n) (fun v : Fin 3 →
          ℕ => C.edge (v 0) fl (v 1) (v 2)) :=
          .oracle (by
            simp only [circOracle, Set.mem_union, Set.mem_ofPred_eq]
            right; exact ⟨fl, rfl⟩)
        have hc := InODEAlg.comp ho
          (hs := ![fun a : Fin (p + 2) → ℕ => len (Zs (fun i => a i.succ)),
                   fun a => a 1, fun a => a 0])
          (fun idx => by
            fin_cases idx
            · exact (InODEAlg.comp hZs (fun i => .proj i.succ)).len
            · exact .proj 1
            · exact .proj 0)
        exact hc
      have hPrevV : InODEAlg (circOracle C) (.nODE n) (fun a : Fin (p + 2) → ℕ =>
          (C.evalLayer (len (Zs (fun i => a i.succ))) (fun i => a i.succ.succ) l
            (Nat.le_of_succ_le hl) (a 0)).toNat) := by
        have hc := InODEAlg.comp hprev
          (hs := fun idx : Fin (p + 1) => Fin.cases (fun a : Fin (p + 2) → ℕ => a 0)
            (fun i a => a i.succ.succ) idx)
          (fun idx => Fin.cases (.proj 0) (fun i => .proj i.succ.succ) idx)
        exact hc
      have hVlt : InODEAlg (circOracle C) (.nODE n) (fun a : Fin (p + 2) → ℕ =>
          if a 0 < Npow (fun i => a i.succ) then 1 else 0) :=
        InODEAlg.ltInd (.proj 0) (InODEAlg.comp hNpow (fun i => .proj i.succ))
      -- AND branch: `∀ v < len (Wbound a), (v < Npow ∧ edge ≠ 0) → prev v = 1`.
      have hAndB := inODEAlg_forall_lt_len hWbound ((hVlt.andBool hEdge).cosg.orBool hPrevV)
      -- OR branch: `∃ v < len (Wbound a), v < Npow ∧ edge ≠ 0 ∧ prev v = 1`.
      have hOrB := inODEAlg_exists_lt_len hWbound ((hVlt.andBool hEdge).andBool hPrevV)
      -- NOT branch: `cosgNat hOrB`.
      have hNotB := hOrB.cosg
      -- MOD_n branch: `ℓ-nODE` counting `v < Npow` with `edge ≠ 0 ∧ prev v = 1`!
      let modStep : (Fin (p + 2) → ℕ) → ℕ := fun a =>
        if len (a 0) < Npow (fun i => a i.succ) ∧
            C.edge (len (Zs (fun i => a i.succ))) fl (a 1) (len (a 0)) ≠ 0 ∧
            (C.evalLayer (len (Zs (fun i => a i.succ))) (fun i => a i.succ.succ) l
              (Nat.le_of_succ_le hl) (len (a 0))).toNat ≠ 0 then 1 else 0
      have hmodStep : InODEAlg (circOracle C) (.nODE n) modStep := by
        have hSub := InODEAlg.comp ((hVlt.andBool hEdge).andBool hPrevV)
          (hs := fun idx : Fin (p + 2) => Fin.cases (fun a : Fin (p + 2) → ℕ => len (a 0))
            (fun i a => a i.succ) idx)
          (fun idx => Fin.cases ((InODEAlg.proj 0).len) (fun i => .proj i.succ) idx)
        convert hSub using 1; funext a
        have harg : (fun idx : Fin (p + 2) => Fin.cases (fun a : Fin (p + 2) → ℕ => len (a 0))
            (fun i a => a i.succ) idx a) = consArg (len (a 0)) (fun i => a i.succ) := by
          funext idx; refine Fin.cases rfl (fun _ => rfl) idx
        rw [harg]
        simp only [modStep, consArg_eq_finCons, Fin.cons_zero, Fin.cons_succ]
        by_cases h1 : len (a 0) < Npow (fun i => a i.succ) <;>
          by_cases h2 : C.edge (len (Zs (fun i => a i.succ))) fl (a 1) (len (a 0)) ≠ 0 <;>
          by_cases h3 : (C.evalLayer (len (Zs (fun i => a i.succ))) (fun i => a i.succ.succ) l
            (Nat.le_of_succ_le hl) (len (a 0))).toNat ≠ 0 <;>
          simp [h1, h2, h3]
      let modCnt : (Fin (p + 2) → ℕ) → ℕ := fun a =>
        (∑ v ∈ Finset.range (len (a 0)), modStep (consArg (alpha v) (fun i => a i.succ))) % n
      have hmod_ode : IsLengthNODE n modCnt (fun _ => 0) modStep := by
        refine ⟨hn, fun _ => Nat.zero_lt_of_lt hn,
          fun a => by simp only [modStep]; split_ifs <;> omega,
          fun a => by simp [modCnt, consArg_eq_finCons], ?_⟩
        intro x a
        change (modCnt (consArg (x + 1) a) : ℤ) = (modCnt (consArg x a) : ℤ) +
          ((len (x + 1) : ℤ) - (len x : ℤ)) * _
        rw [len_succ_sub_int]
        split_ifs with h
        · rw [one_mul]
          have hlen1 : len (x + 1) = len x + 1 := by
            rw [len_succ_eq_ite, ite_eq_left h]
          have hlt : modCnt (consArg x a) < n := Nat.mod_lt _ (by omega)
          have hms1 : modStep (consArg x a) ≤ 1 := by simp only [modStep]; split_ifs <;> omega
          have hmod := nODE_step_eq_mod hn hlt hms1
          rw [hmod]
          congr 1
          simp only [modCnt, consArg_eq_finCons, Fin.cons_zero, Fin.cons_succ, hlen1,
            Finset.sum_range_succ,
            Nat.mod_add_mod]
          rw [← h]
        · have hlen1 : len (x + 1) = len x := by
            rw [len_succ_eq_ite, ite_eq_right h]
          simp only [modCnt, consArg_eq_finCons, Fin.cons_zero, Fin.cons_succ, hlen1, zero_mul,
            add_zero]
      have hmodCnt : InODEAlg (circOracle C) (.nODE n) modCnt :=
        .extraNODE rfl (.zero _) hmodStep hmod_ode
      have hModB : InODEAlg (circOracle C) (.nODE n) (fun a : Fin (p + 1) →
        ℕ => sgNat (modCnt (consArg (Wbound a) a))) :=
        (hmodCnt.comp_consArg_nu hWbound).sg
      -- Dispatch on `gateType (len (Zs a)) fl (a 0)`!
      have hGT : InODEAlg (circOracle C) (.nODE n) (fun a : Fin (p + 1) → ℕ =>
          C.gateType (len (Zs a)) fl (a 0)) := by
        have ho : InODEAlg (circOracle C) (.nODE n) (fun v : Fin 3 →
          ℕ => C.gateType (v 0) fl (v 1)) :=
          .oracle (by
            simp only [circOracle, Set.mem_union, Set.mem_ofPred_eq]
            left; right; exact ⟨fl, rfl⟩)
        have hc := InODEAlg.comp ho
          (hs := ![fun a : Fin (p + 1) → ℕ => len (Zs a), fun a => a 0, fun _ => 0])
          (fun idx => by
            fin_cases idx
            · exact hZs.len
            · exact .proj 0
            · exact .zero _)
        exact hc
      have hComb :=
        InODEAlg.cond (InODEAlg.eqInd hGT (.zero _)) hAndB
          (InODEAlg.cond (InODEAlg.eqInd hGT (.one _)) hOrB
            (InODEAlg.cond (InODEAlg.eqInd hGT (InODEAlg.const _ 2)) hNotB hModB))
      convert hComb using 1
      funext a
      have hWgt : Npow a < len (Wbound a) := pow_len_lt_len_smashPow C.widthExp (Zs a)
      have hcons1 : ∀ u, consArg u a 1 = a 0 := fun u => by
        rw [show (1 : Fin (p + 2)) = (0 : Fin (p + 1)).succ from by
          ext; simp [Nat.mod_eq_of_lt (show 1 < p + 2 by omega)]]
        rfl
      simp only [NonUnifLayeredCircuit.evalLayer]
      match hgt : C.gateType (len (Zs a)) fl (a 0) with
      | 0 =>
        simp only [↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true, hcons1,
          Fin.cons_zero, Fin.cons_succ]
        have hiff : (∀ v < len (Wbound a),
            (if cosgNat (if (if v < Npow a then 1 else 0) ≠ 0 ∧
                C.edge (len (Zs a)) fl (a 0) v ≠ 0 then 1 else 0) ≠ 0 ∨
                (C.evalLayer (len (Zs a)) (fun i => a i.succ) l (Nat.le_of_succ_le hl) v).toNat ≠ 0
              then 1 else 0) ≠ 0) ↔
            ∀ v < Npow a, C.edge (len (Zs a)) fl (a 0) v ≠ 0 →
              C.evalLayer (len (Zs a)) (fun i => a i.succ) l (Nat.le_of_succ_le hl) v = true := by
          constructor
          · intro hall v hv hedge
            have h1 := hall v (lt_trans hv hWgt)
            simp only [hv, ↓reduceIte, hedge, ne_eq, not_false_eq_true, and_self, cosgNat_eq_sub,
              sgNat_eq_ite,
              Nat.zero_lt_one, Nat.sub_self, not_true_eq_false, false_or, ite_eq_right_iff,
              one_ne_zero, imp_false, not_not] at h1
            cases hb : C.evalLayer (len (Zs a)) (fun i => a i.succ) l (Nat.le_of_succ_le hl) v
            · simp [hb] at h1
            · rfl
          · intro hall v hv
            by_cases hvn : v < Npow a
            · by_cases hedge : C.edge (len (Zs a)) fl (a 0) v ≠ 0
              · have ht := hall v hvn hedge; simp [hvn, hedge, ht]
              · simp [hvn, hedge, cosgNat_eq_sub, sgNat_eq_ite]
            · simp [hvn, cosgNat_eq_sub, sgNat_eq_ite]
        by_cases h : ∀ v < Npow a, C.edge (len (Zs a)) fl (a 0) v ≠ 0 →
            C.evalLayer (len (Zs a)) (fun i => a i.succ) l (Nat.le_of_succ_le hl) v = true
        · rw [decide_eq_true h, ite_eq_left (hiff.mpr h)]; rfl
        · rw [decide_eq_false h, ite_eq_right (mt hiff.mp h)]; rfl
      | 1 =>
        simp only [↓reduceIte, ne_eq, one_ne_zero, not_true_eq_false,
          not_false_eq_true, hcons1, Fin.cons_zero, Fin.cons_succ]
        have hiff : (∃ v < len (Wbound a),
            (if (if (if v < Npow a then 1 else 0) ≠ 0 ∧
                C.edge (len (Zs a)) fl (a 0) v ≠ 0 then 1 else 0) ≠ 0 ∧
                (C.evalLayer (len (Zs a)) (fun i => a i.succ) l (Nat.le_of_succ_le hl) v).toNat ≠ 0
              then 1 else 0) ≠ 0) ↔
            ∃ v < Npow a, C.edge (len (Zs a)) fl (a 0) v ≠ 0 ∧
              C.evalLayer (len (Zs a)) (fun i => a i.succ) l (Nat.le_of_succ_le hl) v = true := by
          constructor
          · rintro ⟨v, _, hv⟩
            by_cases hvn : v < Npow a
            · by_cases hedge : C.edge (len (Zs a)) fl (a 0) v ≠ 0
              · simp only [hvn, hedge, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true, and_self,
                  true_and, ite_eq_right_iff, imp_false, not_not] at hv
                cases hb : C.evalLayer (len (Zs a)) (fun i => a i.succ) l (Nat.le_of_succ_le hl) v
                · simp [hb] at hv
                · exact ⟨v, hvn, hedge, hb⟩
              · simp [hvn, hedge] at hv
            · simp [hvn] at hv
          · rintro ⟨v, hvn, hedge, ht⟩
            exact ⟨v, lt_trans hvn hWgt, by simp [hvn, hedge, ht]⟩
        by_cases h : ∃ v < Npow a, C.edge (len (Zs a)) fl (a 0) v ≠ 0 ∧
            C.evalLayer (len (Zs a)) (fun i => a i.succ) l (Nat.le_of_succ_le hl) v = true
        · rw [decide_eq_true h, ite_eq_left (hiff.mpr h)]; rfl
        · rw [decide_eq_false h, ite_eq_right (mt hiff.mp h)]; rfl
      | 2 =>
        simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte, ne_eq, one_ne_zero,
          not_true_eq_false, not_false_eq_true, hcons1, Fin.cons_zero, Fin.cons_succ]
        have hiff : (∃ v < len (Wbound a),
            (if (if (if v < Npow a then 1 else 0) ≠ 0 ∧
                C.edge (len (Zs a)) fl (a 0) v ≠ 0 then 1 else 0) ≠ 0 ∧
                (C.evalLayer (len (Zs a)) (fun i => a i.succ) l (Nat.le_of_succ_le hl) v).toNat ≠ 0
              then 1 else 0) ≠ 0) ↔
            ∃ v < Npow a, C.edge (len (Zs a)) fl (a 0) v ≠ 0 ∧
              C.evalLayer (len (Zs a)) (fun i => a i.succ) l (Nat.le_of_succ_le hl) v = true := by
          constructor
          · rintro ⟨v, _, hv⟩
            by_cases hvn : v < Npow a
            · by_cases hedge : C.edge (len (Zs a)) fl (a 0) v ≠ 0
              · simp only [hvn, hedge, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true, and_self,
                  true_and, ite_eq_right_iff, imp_false, not_not] at hv
                cases hb : C.evalLayer (len (Zs a)) (fun i => a i.succ) l (Nat.le_of_succ_le hl) v
                · simp [hb] at hv
                · exact ⟨v, hvn, hedge, hb⟩
              · simp [hvn, hedge] at hv
            · simp [hvn] at hv
          · rintro ⟨v, hvn, hedge, ht⟩
            exact ⟨v, lt_trans hvn hWgt, by simp [hvn, hedge, ht]⟩
        simp only [cosgNat_eq_sub, sgNat_eq_ite]
        by_cases h : ∃ v < Npow a, C.edge (len (Zs a)) fl (a 0) v ≠ 0 ∧
            C.evalLayer (len (Zs a)) (fun i => a i.succ) l (Nat.le_of_succ_le hl) v = true
        · rw [decide_eq_true h, ite_eq_left (hiff.mpr h)]; rfl
        · rw [decide_eq_false h, ite_eq_right (mt hiff.mp h)]; rfl
      | m + 3 =>
        simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte,
          show m + 3 ≠ 1 by omega, show m + 3 ≠ 2 by omega, ne_eq, not_true_eq_false]
        have hsum : ∑ v ∈ Finset.range (len (Wbound a)), modStep (consArg (alpha v) a) =
            ((Finset.range (Npow a)).filter fun v =>
              C.edge (len (Zs a)) fl (a 0) v ≠ 0 ∧
              C.evalLayer (len (Zs a)) (fun i => a i.succ) l (Nat.le_of_succ_le hl) v =
                true).card := by
          have htrunc : ∑ v ∈ Finset.range (len (Wbound a)), modStep (consArg (alpha v) a) =
              ∑ v ∈ Finset.range (Npow a), modStep (consArg (alpha v) a) := by
            refine (Finset.sum_subset (Finset.range_mono hWgt.le) fun v _ hv => ?_).symm
            have hge : Npow a ≤ v := not_lt.mp (by simpa [Finset.mem_range] using hv)
            simp only [modStep, consArg_eq_finCons, Fin.cons_zero, Fin.cons_succ, len_alpha]
            rw [ite_eq_right (fun h => absurd h.1 (not_lt.mpr hge))]
          rw [htrunc, Finset.card_filter]
          refine Finset.sum_congr rfl fun v hv => ?_
          have hvlt := Finset.mem_range.mp hv
          simp only [modStep, consArg_eq_finCons, Fin.cons_zero, Fin.cons_succ, len_alpha, hvlt,
            true_and]
          by_cases hedge : C.edge (len (Zs a)) fl (a 0) v ≠ 0 <;>
            cases hb : C.evalLayer (len (Zs a)) (fun i => a i.succ) l (Nat.le_of_succ_le hl) v <;>
            simp [hedge]
        change (decide (((Finset.range (Npow a)).filter fun v =>
            C.edge (len (Zs a)) fl (a 0) v ≠ 0 ∧
            C.evalLayer (len (Zs a)) (fun i => a i.succ) l (Nat.le_of_succ_le hl) v =
              true).card % n ≠ 0)).toNat =
          sgNat ((∑ v ∈ Finset.range (len (Wbound a)), modStep (consArg (alpha v) a)) % n)
        rw [hsum]
        simp only [sgNat_eq_ite]
        by_cases h0 : ((Finset.range (Npow a)).filter fun v =>
            C.edge (len (Zs a)) fl (a 0) v ≠ 0 ∧
            C.evalLayer (len (Zs a)) (fun i => a i.succ) l (Nat.le_of_succ_le hl) v =
              true).card % n = 0
        · simp [h0]
        · have hpos : 0 < ((Finset.range (Npow a)).filter fun v =>
              C.edge (len (Zs a)) fl (a 0) v ≠ 0 ∧
              C.evalLayer (len (Zs a)) (fun i => a i.succ) l (Nat.le_of_succ_le hl) v =
                true).card % n :=
            Nat.pos_of_ne_zero h0
          simp [h0, hpos]
  -- Assemble all `N ^ C.outExp` output bits via `inODEAlg_bitBuild`!
  let B_out : (Fin p → ℕ) → ℕ := fun x => smashPow C.outExp (Zfn x)
  have hB_out : InODEAlg (circOracle C) (.nODE n) B_out := hZfn.smashPow C.outExp
  let NpowO : (Fin (p + 1) → ℕ) → ℕ := fun a => (len (Zfn (fun i => a i.succ))) ^ C.outExp
  have hNpowO : InODEAlg (circOracle C) (.nODE n) NpowO := by
    let Bo : (Fin (p + 1) → ℕ) → ℕ := fun a => smashPow (C.outExp + 1) (Zfn (fun i => a i.succ))
    have hBo : InODEAlg (circOracle C) (.nODE n) Bo :=
      (InODEAlg.comp hZfn (fun i => .proj i.succ)).smashPow (C.outExp + 1)
    have hpos : ∀ a : Fin (p + 1) → ℕ, 2 ≤ len (Zfn (fun i => a i.succ)) := fun a => by
      have : 2 ^ 1 ≤ Zfn (fun i => a i.succ) := by simp [Zfn]
      have := lt_len_iff_two_pow_le.mpr this; omega
    refine pow_const_inODEAlg C.outExp (InODEAlg.comp hZfn (fun i => .proj i.succ)).len hBo
      (fun a => (Nat.le_self_pow (Nat.succ_ne_zero _) _).trans
        (pow_len_lt_len_smashPow (C.outExp + 1) _).le)
      (fun a => (Nat.pow_le_pow_right (by have := hpos a; omega) (Nat.le_succ _)).trans
        (pow_len_lt_len_smashPow (C.outExp + 1) _).le)
  let P_out : (Fin (p + 1) → ℕ) → ℕ := fun a =>
    if a 0 < NpowO a then
      (C.evalLayer (len (Zfn (fun i => a i.succ))) (fun i => a i.succ) C.depth le_rfl (a 0)).toNat
    else 0
  have hP_out : InODEAlg (circOracle C) (.nODE n) P_out := by
    have hc := InODEAlg.cond (InODEAlg.ltInd (.proj 0) hNpowO) (hLayer C.depth le_rfl) (.zero _)
    convert hc using 1
    funext a; by_cases h : a 0 < NpowO a <;> simp [P_out, h]
  refine inODEAlg_bitBuild hB_out hP_out (fun x => ?_) (fun x r _ => ?_)
  · have hlt : C.evalFn x < 2 ^ ((len (Zfn x)) ^ C.outExp) := by
      simp only [NonUnifLayeredCircuit.evalFn]
      have hgen : ∀ L (b : ℕ → Bool), ∑ j ∈ Finset.range L, (b j).toNat * 2 ^ j < 2 ^ L := by
        intro L b; induction L with
        | zero => simp
        | succ L ih =>
          rw [Finset.sum_range_succ, Nat.pow_succ]
          have hmul : (b L).toNat * 2 ^ L ≤ 2 ^ L := by cases b L <;> simp
          omega
      exact hgen _ _
    exact hlt.trans_le
      (Nat.pow_le_pow_right (by omega) (pow_len_lt_len_smashPow C.outExp (Zfn x)).le)
  · simp only [NonUnifLayeredCircuit.evalFn, P_out, NpowO, consArg_eq_finCons, Fin.cons_zero,
    Fin.cons_succ]
    have hgen : ∀ L (b : ℕ → Bool) r,
        (∑ j ∈ Finset.range L, (b j).toNat * 2 ^ j).testBit r = if r < L then b r else false := by
      intro L b; induction L with
      | zero => intro r; simp
      | succ L ih =>
        intro r; rw [Finset.sum_range_succ]
        by_cases h1 : r < L
        · have hpow : 2 ^ L = (2 * 2 ^ (L - r - 1)) * 2 ^ r := by
            conv_lhs => rw [show L = (L - r - 1) + 1 + r by omega, pow_add, pow_add, pow_one,
              mul_comm (2 ^ (L - r - 1)) 2]
          have htb : (∑ j ∈ Finset.range L, (b j).toNat * 2 ^ j + (b L).toNat * 2 ^ L).testBit r =
              (∑ j ∈ Finset.range L, (b j).toNat * 2 ^ j).testBit r := by
            rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hpow,
              ← mul_assoc, Nat.add_mul_div_right _ _ (Nat.two_pow_pos r),
              mul_left_comm (b L).toNat 2, Nat.add_mul_mod_self_left]
          rw [htb, ih r, ite_eq_left h1, ite_eq_left (Nat.lt_succ_of_lt h1)]
        · by_cases heq : r = L
          · subst r
            have hlt : ∑ j ∈ Finset.range L, (b j).toNat * 2 ^ j < 2 ^ L := by
              clear ih; induction L with
              | zero => simp
              | succ L ihL =>
                rw [Finset.sum_range_succ, Nat.pow_succ]
                have hmul : (b L).toNat * 2 ^ L ≤ 2 ^ L := by cases b L <;> simp
                omega
            rw [Nat.testBit_eq_decide_div_mod_eq, Nat.add_mul_div_right _ _ (Nat.two_pow_pos L),
              Nat.div_eq_of_lt hlt, zero_add, ite_eq_left (Nat.lt_succ_self L)]
            cases b L <;> rfl
          · have hlt : ∑ j ∈ Finset.range L, (b j).toNat * 2 ^ j + (b L).toNat * 2 ^ L < 2 ^ r := by
              have h2 : ∑ j ∈ Finset.range (L + 1), (b j).toNat * 2 ^ j < 2 ^ (L + 1) := by
                clear ih; induction L + 1 with
                | zero => simp
                | succ K ihK =>
                  rw [Finset.sum_range_succ, Nat.pow_succ]
                  have hmul : (b K).toNat * 2 ^ K ≤ 2 ^ K := by cases b K <;> simp
                  omega
              rw [Finset.sum_range_succ] at h2
              exact h2.trans_le (Nat.pow_le_pow_right (by omega) (by omega))
            rw [ite_eq_right (by omega), Nat.testBit_lt_two_pow hlt]
    rw [hgen]
    by_cases hr : r < (len (Zfn x)) ^ C.outExp
    · rw [ite_eq_left hr, ite_eq_left hr]
      cases C.evalLayer (len (Zfn x)) x C.depth le_rfl r <;> rfl
    · rw [ite_eq_right hr, ite_eq_right hr]; rfl

/-- Proposition `prop:nonUnif` (`ArXiv_ICALP.tex:1303`): non-uniform layered `AC⁰[2]` circuit
families are simulated in `[ℬ₀, circ_C; ∘, ℓ-ODE₁, ℓ-2ODE]`. -/
theorem prop_nonUnif {p : ℕ} (C : NonUnifLayeredCircuit 2 p) :
    InODEAlg (circOracle C) (.nODE 2) C.evalFn :=
  nonUnif_inODEAlg (by omega) C

/-- Lemma `lemma:3nonUnif` (`ArXiv_ICALP.tex:1526`): non-uniform layered `AC⁰[3]` circuit
families are simulated in `[ℬ₀, circ_C; ∘, ℓ-ODE₁, ℓ-3ODE]`. -/
theorem lemma_3nonUnif {p : ℕ} (C : NonUnifLayeredCircuit 3 p) :
    InODEAlg (circOracle C) (.nODE 3) C.evalFn :=
  nonUnif_inODEAlg (by omega) C

end

end Papers.arxiv_2605_23805
