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

public import Papers.arxiv_2605_23805.Defs
public import Papers.arxiv_2605_23805.UniformCircuits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Programming Toolkit for `ACDL` and Discrete ODE Function Algebras (`arXiv:2605.23805`)

This module develops closure properties inside `InODEAlg O S` (and hence inside `InACDL` and every
extension `InAlg2ODE`, `InAlg3ODE`, `InAlgNODE n`, `InAlg0ODE`): Boolean operations, conditionals,
bit-reconstruction via `ℓ-ODE₁`, sharply bounded quantifiers and minimization (Remark
`remark:minimisation`), log-sized multiplication/division/remainder via `smash`, `pad`, `msp`,
evaluation of every `FO(≤, BIT)` formula on `Fin N`, and closure under `ℓ-ODE₂↑` (Proposition
`prop:ODEup`).

## Main definitions

* `smashPow`: iterated `smash` giving length bounds `len (smashPow k x) > (len x) ^ k`.

## Main results

* `inODEAlg_bitBuild`: master bit-reconstruction lemma via `ℓ-ODE₁`.
* `inODEAlg_exists_lt_len`, `inODEAlg_forall_lt_len`, `inODEAlg_mu_lt_len`: sharply bounded
  quantifiers and minimization (Remark `remark:minimisation`, `ArXiv_ICALP.tex:707-713`).
* `inACDL_mul_lt_len`, `inACDL_div_lt_len`, `inACDL_mod_lt_len`: log-sized arithmetic in `ACDL`.
* `inACDL_pad`, `inACDL_msp`: binary shifts in `ACDL`.
* `foFormula_inACDL`: every `FO(≤, BIT)` formula over `(Fin N, 0, 1, max, ≤, BIT)` is computable
  in `ACDL`.
* `inODEAlg_odeUp`: closure under `ℓ-ODE₂↑` (Proposition `prop:ODEup`, `ArXiv_ICALP.tex:790`).
-/

public section

namespace Papers.arxiv_2605_23805

open Cslib.Logic.FO.Ordered FirstOrder FirstOrder.Language

/-! ### Core `InODEAlg` / `InACDL` combinators -/

variable {O : ∀ p, Set ((Fin p → ℕ) → ℕ)} {S : ExtraSchema}

/-- Lift any unary composition `g (h x)` in `InODEAlg`. -/
theorem InODEAlg.comp1 {p : ℕ} {g : (Fin 1 → ℕ) → ℕ} {h : (Fin p → ℕ) → ℕ}
    (hg : InODEAlg O S g) (hh : InODEAlg O S h) :
    InODEAlg O S (fun x => g ![h x]) := by
  have hc := InODEAlg.comp hg (hs := fun _ : Fin 1 => h) (fun _ => hh)
  convert hc using 1
  funext x; congr 1; funext i; rw [Subsingleton.elim i 0]; rfl

/-- Lift any binary composition `g (h₀ x) (h₁ x)` in `InODEAlg`. -/
theorem InODEAlg.comp2 {p : ℕ} {g : (Fin 2 → ℕ) → ℕ} {h₀ h₁ : (Fin p → ℕ) → ℕ}
    (hg : InODEAlg O S g) (hh₀ : InODEAlg O S h₀) (hh₁ : InODEAlg O S h₁) :
    InODEAlg O S (fun x => g ![h₀ x, h₁ x]) := by
  have hc := InODEAlg.comp hg (hs := ![h₀, h₁])
    (fun j => Fin.cases hh₀ (fun j' => by rw [Subsingleton.elim j' 0]; exact hh₁) j)
  convert hc using 1
  funext x; congr 1; funext i; fin_cases i <;> rfl

/-- Constant `0` in `InODEAlg`. -/
theorem InODEAlg.zero (p : ℕ) : InODEAlg O S (fun _ : Fin p → ℕ => 0) :=
  .basic (.zero p)

/-- Constant `1` in `InODEAlg`. -/
theorem InODEAlg.one (p : ℕ) : InODEAlg O S (fun _ : Fin p → ℕ => 1) :=
  .basic (.one p)

/-- Projection `x i` in `InODEAlg`. -/
theorem InODEAlg.proj {p : ℕ} (i : Fin p) : InODEAlg O S (fun x : Fin p → ℕ => x i) :=
  .basic (.proj i)

/-- Pointwise addition in `InODEAlg`. -/
theorem InODEAlg.add {p : ℕ} {f g : (Fin p → ℕ) → ℕ}
    (hf : InODEAlg O S f) (hg : InODEAlg O S g) :
    InODEAlg O S (fun x => f x + g x) :=
  InODEAlg.comp2 (.basic .add) hf hg

/-- Pointwise truncated subtraction in `InODEAlg`. -/
theorem InODEAlg.sub {p : ℕ} {f g : (Fin p → ℕ) → ℕ}
    (hf : InODEAlg O S f) (hg : InODEAlg O S g) :
    InODEAlg O S (fun x => f x - g x) :=
  InODEAlg.comp2 (.basic .sub) hf hg

/-- Pointwise `sgNat` in `InODEAlg`. -/
theorem InODEAlg.sg {p : ℕ} {f : (Fin p → ℕ) → ℕ} (hf : InODEAlg O S f) :
    InODEAlg O S (fun x => sgNat (f x)) :=
  InODEAlg.comp1 (.basic .sg) hf

/-- Pointwise `cosgNat` in `InODEAlg`. -/
theorem InODEAlg.cosg {p : ℕ} {f : (Fin p → ℕ) → ℕ} (hf : InODEAlg O S f) :
    InODEAlg O S (fun x => cosgNat (f x)) := by
  have h := InODEAlg.sub (InODEAlg.one p) (InODEAlg.sg hf)
  simpa [cosgNat_eq_sub] using h

/-- Pointwise `len` in `InODEAlg`. -/
theorem InODEAlg.len {p : ℕ} {f : (Fin p → ℕ) → ℕ} (hf : InODEAlg O S f) :
    InODEAlg O S (fun x => len (f x)) :=
  InODEAlg.comp1 (.basic .len) hf

/-- Pointwise division by `2` in `InODEAlg`. -/
theorem InODEAlg.div2 {p : ℕ} {f : (Fin p → ℕ) → ℕ} (hf : InODEAlg O S f) :
    InODEAlg O S (fun x => f x / 2) :=
  InODEAlg.comp1 (.basic .div2) hf

/-- Pointwise `smash` in `InODEAlg`. -/
theorem InODEAlg.smash {p : ℕ} {f g : (Fin p → ℕ) → ℕ}
    (hf : InODEAlg O S f) (hg : InODEAlg O S g) :
    InODEAlg O S (fun x => smash (f x) (g x)) :=
  InODEAlg.comp2 (.basic .smash) hf hg

/-- Pointwise `bit` in `InODEAlg`. -/
theorem InODEAlg.bit {p : ℕ} {f g : (Fin p → ℕ) → ℕ}
    (hf : InODEAlg O S f) (hg : InODEAlg O S g) :
    InODEAlg O S (fun x => bit (f x) (g x)) :=
  InODEAlg.comp2 (.basic .bit) hf hg

/-- Arbitrary constant `c : ℕ` in `InODEAlg`. -/
theorem InODEAlg.const (p c : ℕ) : InODEAlg O S (fun _ : Fin p → ℕ => c) := by
  induction c with
  | zero => exact .zero p
  | succ c ih => exact ih.add (.one p)

/-- Boolean conjunction of `{0, 1}`-valued functions (`sgNat f ∧ sgNat g`) in `InODEAlg`. -/
theorem InODEAlg.andBool {p : ℕ} {f g : (Fin p → ℕ) → ℕ}
    (hf : InODEAlg O S f) (hg : InODEAlg O S g) :
    InODEAlg O S (fun x => if f x ≠ 0 ∧ g x ≠ 0 then 1 else 0) := by
  have h := (hf.sg.add hg.sg).sub (.one p)
  convert h using 1
  funext x
  simp only [sgNat_eq_ite]
  by_cases h1 : 0 < f x <;> by_cases h2 : 0 < g x <;> simp [h1, h2] <;> omega

private theorem testBit_add_two_pow_mul_of_lt {a c k i : ℕ} (hi : i < k) :
    (a + 2 ^ k * c).testBit i = a.testBit i := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  have hpow : 2 ^ k * c = 2 ^ i * (2 ^ (k - i) * c) := by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hi.le]
  rw [hpow, Nat.add_mul_div_left _ _ (Nat.two_pow_pos i)]
  obtain ⟨q, hq⟩ : 2 ∣ 2 ^ (k - i) := dvd_pow_self 2 (by omega)
  rw [hq, mul_assoc, Nat.add_mul_mod_self_left]

/-- Boolean disjunction (`sgNat f ∨ sgNat g`) in `InODEAlg`. -/
theorem InODEAlg.orBool {p : ℕ} {f g : (Fin p → ℕ) → ℕ}
    (hf : InODEAlg O S f) (hg : InODEAlg O S g) :
    InODEAlg O S (fun x => if f x ≠ 0 ∨ g x ≠ 0 then 1 else 0) := by
  have h := (hf.add hg).sg
  convert h using 1
  funext x
  simp only [sgNat_eq_ite]
  by_cases h1 : f x = 0 <;> by_cases h2 : g x = 0 <;> simp [h1, h2]

/-- Indicator of `f x ≤ g x` in `InODEAlg`. -/
theorem InODEAlg.leInd {p : ℕ} {f g : (Fin p → ℕ) → ℕ}
    (hf : InODEAlg O S f) (hg : InODEAlg O S g) :
    InODEAlg O S (fun x => if f x ≤ g x then 1 else 0) := by
  have h := (hf.sub hg).cosg
  convert h using 1
  funext x
  simp only [cosgNat_eq_sub, sgNat_eq_ite]
  split_ifs <;> omega

/-- Indicator of `f x < g x` in `InODEAlg`. -/
theorem InODEAlg.ltInd {p : ℕ} {f g : (Fin p → ℕ) → ℕ}
    (hf : InODEAlg O S f) (hg : InODEAlg O S g) :
    InODEAlg O S (fun x => if f x < g x then 1 else 0) := by
  have h := (hg.sub hf).sg
  convert h using 1
  funext x
  simp only [sgNat_eq_ite]
  split_ifs <;> omega

/-- Indicator of `f x = g x` in `InODEAlg`. -/
theorem InODEAlg.eqInd {p : ℕ} {f g : (Fin p → ℕ) → ℕ}
    (hf : InODEAlg O S f) (hg : InODEAlg O S g) :
    InODEAlg O S (fun x => if f x = g x then 1 else 0) := by
  have h := ((hf.sub hg).add (hg.sub hf)).cosg
  convert h using 1
  funext x
  simp only [cosgNat_eq_sub, sgNat_eq_ite]
  split_ifs <;> omega

/-- Bit multiplexer on `{0, 1}`-valued functions (`if c x ≠ 0 then f x else g x`). -/
theorem InODEAlg.bitMux {p : ℕ} {c f g : (Fin p → ℕ) → ℕ}
    (hc : InODEAlg O S c) (hf : InODEAlg O S f) (hg : InODEAlg O S g)
    (hf1 : ∀ x, f x ≤ 1) (hg1 : ∀ x, g x ≤ 1) :
    InODEAlg O S (fun x => if c x ≠ 0 then f x else g x) := by
  have h := ((hf.add hc.sg).sub (.one p)).add ((hg.add hc.cosg).sub (.one p))
  convert h using 1
  funext x
  have hfx := hf1 x; have hgx := hg1 x
  simp only [cosgNat_eq_sub, sgNat_eq_ite]
  split_ifs <;> omega

private def bitBuildSum {p : ℕ} (k : (Fin (p + 1) → ℕ) → ℕ) (args : Fin (p + 1) → ℕ) : ℕ :=
  ∑ u ∈ Finset.range (len (args 0)),
    2 ^ (len (args 0) - 1 - u) * k (consArg (alpha u) (fun i => args i.succ))

/-- Master bit-reconstruction lemma via `ℓ-ODE₁`: if `B, P ∈ InODEAlg O S`, `f y < 2 ^ len (B y)`,
and `(f y).testBit r = decide (P (consArg r y) ≠ 0)` for all `r < len (B y)`, then
`f ∈ InODEAlg O S`. -/
theorem inODEAlg_bitBuild {p : ℕ} {f B : (Fin p → ℕ) → ℕ}
    {P : (Fin (p + 1) → ℕ) → ℕ}
    (hB : InODEAlg O S B) (hP : InODEAlg O S P)
    (hbound : ∀ y, f y < 2 ^ len (B y))
    (hbits : ∀ y r, r < len (B y) → (f y).testBit r = decide (P (consArg r y) ≠ 0)) :
    InODEAlg O S f := by
  let BShift : (Fin (p + 1) → ℕ) → ℕ := fun args => B (fun i => args i.succ)
  have hBShift : InODEAlg O S BShift := InODEAlg.comp hB (fun i => .proj i.succ)
  let idxFn : (Fin (p + 1) → ℕ) → ℕ := fun args => (len (BShift args) - 1) - len (args 0)
  have hIdx : InODEAlg O S idxFn :=
    ((hBShift.len).sub (.one _)).sub ((InODEAlg.proj (O := O) (S := S) 0).len)
  let k : (Fin (p + 1) → ℕ) → ℕ :=
    fun args => sgNat (P (consArg (idxFn args) (fun i => args i.succ)))
  have hk : InODEAlg O S k := by
    have hPc : InODEAlg O S (fun args : Fin (p + 1) → ℕ =>
        P (consArg (idxFn args) (fun i => args i.succ))) := by
      have hc := InODEAlg.comp hP
        (hs := fun j : Fin (p + 1) => Fin.cases idxFn (fun i => fun args => args i.succ) j)
        (fun j => Fin.cases hIdx (fun i => .proj i.succ) j)
      have heq : (fun args =>
          P (fun j => Fin.cases idxFn (fun i => fun args => args i.succ) j args)) =
          (fun args => P (consArg (idxFn args) (fun i => args i.succ))) :=
        funext fun args => congrArg P (funext fun j => Fin.cases rfl (fun _ => rfl) j)
      rwa [heq] at hc
    exact hPc.sg
  have hF_ode : IsLengthODE1 (bitBuildSum k) (fun _ => 0) k := by
    refine ⟨fun args => sgNat_le_one _, fun y => by simp [bitBuildSum, consArg_eq_finCons], ?_⟩
    intro x y
    change (bitBuildSum k (consArg (x + 1) y) : ℤ) = (bitBuildSum k (consArg x y) : ℤ) +
      ((len (x + 1) : ℤ) - (len x : ℤ)) *
        ((bitBuildSum k (consArg x y) : ℤ) + (k (consArg x y) : ℤ))
    rw [len_succ_sub_int]
    split_ifs with h
    · rw [one_mul]
      have hlen1 : len (x + 1) = len x + 1 := by
        rw [len_succ_eq_ite, ite_eq_left h]
      have hF1 : bitBuildSum k (consArg (x + 1) y) =
          2 * bitBuildSum k (consArg x y) + k (consArg x y) := by
        simp only [bitBuildSum, consArg_eq_finCons, Fin.cons_zero, Fin.cons_succ, hlen1,
          Finset.sum_range_succ,
          Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
        have hkx : k (consArg (alpha (len x)) y) = k (consArg x y) := by rw [← h]
        rw [hkx, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun u hu => ?_
        have hu' := Finset.mem_range.mp hu
        have he : len x - u = (len x - 1 - u) + 1 := by omega
        rw [he, Nat.pow_succ]; ring
      rw [hF1]; push_cast; ring
    · rw [zero_mul, add_zero]
      have hlen1 : len (x + 1) = len x := by
        rw [len_succ_eq_ite, ite_eq_right h]
      simp only [bitBuildSum, consArg_eq_finCons, Fin.cons_zero, Fin.cons_succ, hlen1]
  have hF : InODEAlg O S (bitBuildSum k) := .ode1 (.zero p) hk hF_ode
  have hcomp : InODEAlg O S (fun y => bitBuildSum k (consArg (B y) y)) := by
    have hc := InODEAlg.comp hF
      (hs := fun j : Fin (p + 1) => Fin.cases B (fun i => fun y => y i) j)
      (fun j => Fin.cases hB (fun i => .proj i) j)
    have heq : (fun y => bitBuildSum k (fun j => Fin.cases B (fun i => fun y => y i) j y)) =
        (fun y => bitBuildSum k (consArg (B y) y)) :=
      funext fun y => congrArg (bitBuildSum k) (funext fun j => Fin.cases rfl (fun _ => rfl) j)
    rwa [heq] at hc
  have hf_eq : (fun y => bitBuildSum k (consArg (B y) y)) = f := by
    funext y
    apply Nat.eq_of_testBit_eq
    intro r
    simp only [bitBuildSum, consArg_eq_finCons, Fin.cons_zero, Fin.cons_succ]
    have hrev : ∑ u ∈ Finset.range (len (B y)),
        2 ^ (len (B y) - 1 - u) * k (consArg (alpha u) y) =
        ∑ j ∈ Finset.range (len (B y)), ((f y).testBit j).toNat * 2 ^ j := by
      refine Finset.sum_bij (fun u _ => len (B y) - 1 - u) ?_ ?_ ?_ ?_
      · intro u hu; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hu; omega)
      · intro u₁ hu₁ u₂ hu₂ heq
        have := Finset.mem_range.mp hu₁; have := Finset.mem_range.mp hu₂; omega
      · intro j hj
        have := Finset.mem_range.mp hj
        exact ⟨len (B y) - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
      · intro u hu
        have hu' := Finset.mem_range.mp hu
        have hlt : len (B y) - 1 - u < len (B y) := by omega
        have htb := hbits y (len (B y) - 1 - u) hlt
        have hk_eq : k (consArg (alpha u) y) = ((f y).testBit (len (B y) - 1 - u)).toNat := by
          simp only [k, idxFn, BShift, consArg_eq_finCons, Fin.cons_zero, Fin.cons_succ, len_alpha,
            htb, sgNat_eq_ite]
          by_cases hp : P (consArg (len (B y) - 1 - u) y) = 0
          · simp [hp]
          · have hpos : 0 < P (consArg (len (B y) - 1 - u) y) := Nat.pos_of_ne_zero hp
            simp [hp, hpos]
        rw [hk_eq, mul_comm]
    rw [hrev]
    have hsum_eq : ∑ j ∈ Finset.range (len (B y)), ((f y).testBit j).toNat * 2 ^ j = f y := by
      have hgen : ∀ L (a : ℕ), a < 2 ^ L →
          ∑ j ∈ Finset.range L, (a.testBit j).toNat * 2 ^ j = a := by
        intro L
        induction L with
        | zero => intro a ha; simp at ha ⊢; omega
        | succ L ih =>
          intro a ha
          rw [Finset.sum_range_succ]
          have hlt2 : a % 2 ^ L < 2 ^ L := Nat.mod_lt a (Nat.two_pow_pos L)
          have hbits_mod : ∀ j ∈ Finset.range L, (a.testBit j).toNat * 2 ^ j =
              ((a % 2 ^ L).testBit j).toNat * 2 ^ j := fun j hj => by
            rw [Nat.testBit_mod_two_pow, decide_eq_true (Finset.mem_range.mp hj), Bool.true_and]
          rw [Finset.sum_congr rfl hbits_mod, ih (a % 2 ^ L) hlt2]
          have hdiv : a / 2 ^ L = (a.testBit L).toNat := by
            have hle1 : a / 2 ^ L ≤ 1 :=
              Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by rwa [Nat.pow_succ] at ha))
            rw [Nat.testBit_eq_decide_div_mod_eq]
            have h01 : a / 2 ^ L = 0 ∨ a / 2 ^ L = 1 := by
              rcases Nat.eq_zero_or_pos (a / 2 ^ L) with h | h
              · exact Or.inl h
              · exact Or.inr (le_antisymm hle1 h)
            rcases h01 with h0 | h0 <;> simp [h0]
          have hdm := Nat.div_add_mod a (2 ^ L)
          rw [hdiv, mul_comm] at hdm
          omega
      exact hgen (len (B y)) (f y) (hbound y)
    rw [hsum_eq]
  rwa [hf_eq] at hcomp

/-- General conditional `if c y ≠ 0 then f y else g y` in `InODEAlg`. -/
theorem InODEAlg.cond {p : ℕ} {c f g : (Fin p → ℕ) → ℕ}
    (hc : InODEAlg O S c) (hf : InODEAlg O S f) (hg : InODEAlg O S g) :
    InODEAlg O S (fun y => if c y ≠ 0 then f y else g y) := by
  let B : (Fin p → ℕ) → ℕ := fun y => f y + g y
  have hB : InODEAlg O S B := hf.add hg
  let P : (Fin (p + 1) → ℕ) → ℕ := fun args =>
    if c (fun i => args i.succ) ≠ 0 then
      Papers.arxiv_2605_23805.bit (args 0) (f (fun i => args i.succ))
    else Papers.arxiv_2605_23805.bit (args 0) (g (fun i => args i.succ))
  have hP : InODEAlg O S P :=
    InODEAlg.bitMux (InODEAlg.comp hc (fun i => .proj i.succ))
      ((InODEAlg.proj (O := O) (S := S) 0).bit (InODEAlg.comp hf (fun i => .proj i.succ)))
      ((InODEAlg.proj (O := O) (S := S) 0).bit (InODEAlg.comp hg (fun i => .proj i.succ)))
      (fun _ => bit_le_one _ _) (fun _ => bit_le_one _ _)
  refine inODEAlg_bitBuild hB hP (fun y => ?_) (fun y r _ => ?_)
  · split_ifs
    · exact (lt_two_pow_len (f y)).trans_le
        (Nat.pow_le_pow_right (by omega) (len_mono (Nat.le_add_right _ _)))
    · exact (lt_two_pow_len (g y)).trans_le
        (Nat.pow_le_pow_right (by omega) (len_mono (Nat.le_add_left _ _)))
  · simp only [P, consArg_eq_finCons, Fin.cons_zero, Fin.cons_succ]
    split_ifs <;> simp [bit_eq_testBit]

/-- Sharply bounded existential quantifier `∃ u < len (B y), P (consArg u y) ≠ 0` in `InODEAlg`. -/
theorem inODEAlg_exists_lt_len {p : ℕ} {B : (Fin p → ℕ) → ℕ} {P : (Fin (p + 1) → ℕ) → ℕ}
    (hB : InODEAlg O S B) (hP : InODEAlg O S P) :
    InODEAlg O S (fun y => if ∃ u < len (B y), P (consArg u y) ≠ 0 then 1 else 0) := by
  let F : (Fin p → ℕ) → ℕ := fun y =>
    ∑ r ∈ Finset.range (len (B y)), (decide (P (consArg r y) ≠ 0)).toNat * 2 ^ r
  have hsum_lt : ∀ L (b : ℕ → Bool), ∑ j ∈ Finset.range L, (b j).toNat * 2 ^ j < 2 ^ L := by
    intro L b; induction L with
    | zero => simp
    | succ L ih =>
      rw [Finset.sum_range_succ, Nat.pow_succ]
      have h1 : (b L).toNat * 2 ^ L ≤ 2 ^ L := by cases b L <;> simp
      omega
  have hF_lt : ∀ y, F y < 2 ^ len (B y) := fun y =>
    hsum_lt (len (B y)) (fun r => decide (P (consArg r y) ≠ 0))
  have hF_bits : ∀ y r, r < len (B y) → (F y).testBit r = decide (P (consArg r y) ≠ 0) := by
    intro y r hr
    have hgen : ∀ L (b : ℕ → Bool) r,
        (∑ j ∈ Finset.range L, (b j).toNat * 2 ^ j).testBit r = if r < L then b r else false := by
      intro L b
      induction L with
      | zero => intro r; simp
      | succ L ih =>
        intro r
        rw [Finset.sum_range_succ]
        by_cases h1 : r < L
        · rw [mul_comm _ (2 ^ L), testBit_add_two_pow_mul_of_lt h1, ih r,
            ite_eq_left h1, ite_eq_left (Nat.lt_succ_of_lt h1)]
        · by_cases heq : r = L
          · rw [heq]
            have hlt := hsum_lt L b
            rw [Nat.testBit_eq_decide_div_mod_eq, Nat.add_mul_div_right _ _ (Nat.two_pow_pos L),
              Nat.div_eq_of_lt hlt, zero_add, ite_eq_left (Nat.lt_succ_self L)]
            cases b L <;> rfl
          · have hlt : ∑ j ∈ Finset.range L, (b j).toNat * 2 ^ j + (b L).toNat * 2 ^ L < 2 ^ r := by
              have h2 := hsum_lt (L + 1) b
              rw [Finset.sum_range_succ] at h2
              exact h2.trans_le (Nat.pow_le_pow_right (by omega) (by omega))
            rw [ite_eq_right (by omega), Nat.testBit_lt_two_pow hlt]
    rw [hgen, ite_eq_left hr]
  have hF : InODEAlg O S F := inODEAlg_bitBuild hB hP hF_lt hF_bits
  have hsg := hF.sg
  convert hsg using 1
  funext y
  have hpos_iff : 0 < F y ↔ ∃ u < len (B y), P (consArg u y) ≠ 0 := by
    constructor
    · intro hpos
      by_contra hall; push Not at hall
      have h0 : F y = 0 := Finset.sum_eq_zero fun u hu => by
        simp [hall u (Finset.mem_range.mp hu)]
      omega
    · rintro ⟨u, hu, hne⟩
      have hterm : 2 ^ u ≤ F y := by
        have h1 : (decide (P (consArg u y) ≠ 0)).toNat * 2 ^ u ≤ F y :=
          Finset.single_le_sum
            (f := fun r => (decide (P (consArg r y) ≠ 0)).toNat * 2 ^ r)
            (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hu)
        have h2 : (decide (P (consArg u y) ≠ 0)).toNat * 2 ^ u = 2 ^ u := by simp [hne]
        rwa [h2] at h1
      exact lt_of_lt_of_le (Nat.two_pow_pos u) hterm
  simp only [sgNat_eq_ite]
  by_cases hex : ∃ u < len (B y), P (consArg u y) ≠ 0
  · rw [ite_eq_left hex, ite_eq_left (hpos_iff.mpr hex)]
  · rw [ite_eq_right hex, ite_eq_right (mt hpos_iff.mp hex)]

/-- Sharply bounded universal quantifier `∀ u < len (B y), P (consArg u y) ≠ 0` in `InODEAlg`. -/
theorem inODEAlg_forall_lt_len {p : ℕ} {B : (Fin p → ℕ) → ℕ} {P : (Fin (p + 1) → ℕ) → ℕ}
    (hB : InODEAlg O S B) (hP : InODEAlg O S P) :
    InODEAlg O S (fun y => if ∀ u < len (B y), P (consArg u y) ≠ 0 then 1 else 0) := by
  have h := (inODEAlg_exists_lt_len hB hP.cosg).cosg
  convert h using 1
  funext y
  have hiff : (∃ u < len (B y), cosgNat (P (consArg u y)) ≠ 0) ↔
      ¬ ∀ u < len (B y), P (consArg u y) ≠ 0 := by
    push Not
    refine exists_congr fun u => and_congr_right fun _ => ?_
    simp only [cosgNat_eq_sub, sgNat_eq_ite]
    split_ifs <;> omega
  by_cases hall : ∀ u < len (B y), P (consArg u y) ≠ 0
  · have hno : ¬ ∃ u < len (B y), cosgNat (P (consArg u y)) ≠ 0 := by rwa [hiff, not_not]
    rw [ite_eq_left hall, ite_eq_right hno]; rfl
  · have hyes : ∃ u < len (B y), cosgNat (P (consArg u y)) ≠ 0 := hiff.mpr hall
    rw [ite_eq_right hall, ite_eq_left hyes]; rfl

/-- Sharply bounded minimization `μ u < len (B y), P (consArg u y) ≠ 0` (returning the least
`u < len (B y)` satisfying `P`, or `0` if none exists; Remark `remark:minimisation`,
`ArXiv_ICALP.tex:707-713`). -/
noncomputable def muLt (bound : ℕ) (P : ℕ → Prop) : ℕ := by
  classical
  exact if h : ∃ u < bound, P u then Nat.find h else 0

/-- `muLt` specification when a witness exists. -/
theorem muLt_spec {bound : ℕ} {P : ℕ → Prop} (h : ∃ u < bound, P u) :
    muLt bound P < bound ∧ P (muLt bound P) ∧ ∀ v < muLt bound P, ¬ P v := by
  classical
  simp only [muLt, h, ↓reduceDIte]
  have hs := Nat.find_spec h
  exact ⟨hs.1, hs.2, fun v hv hp => Nat.find_min h hv ⟨lt_trans hv hs.1, hp⟩⟩

/-- `muLt` uniqueness: `u = muLt bound P` when `u < bound`, `P u`, and `∀ v < u, ¬P v`. -/
theorem eq_muLt_of_least {bound u : ℕ} {P : ℕ → Prop} (hu : u < bound) (hPu : P u)
    (hmin : ∀ v < u, ¬ P v) : muLt bound P = u := by
  have hex : ∃ w < bound, P w := ⟨u, hu, hPu⟩
  obtain ⟨h1, h2, h3⟩ := muLt_spec hex
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hmin _ hlt h2
  · exact h3 _ hgt hPu

/-- `muLt` returns `0` when no witness `< bound` exists. -/
theorem muLt_eq_zero_of_not_exists {bound : ℕ} {P : ℕ → Prop} (h : ¬ ∃ u < bound, P u) :
    muLt bound P = 0 := by
  classical
  simp [muLt, h]

/-- `InODEAlg` is closed under sharply bounded minimization (Remark `remark:minimisation`). -/
theorem inODEAlg_mu_lt_len {p : ℕ} {B : (Fin p → ℕ) → ℕ} {P : (Fin (p + 1) → ℕ) → ℕ}
    (hB : InODEAlg O S B) (hP : InODEAlg O S P) :
    InODEAlg O S (fun y => muLt (len (B y)) (fun u => P (consArg u y) ≠ 0)) := by
  -- `isLeast (u, y)` holds iff `P (consArg u y) ≠ 0 ∧ ∀ v < len (B y), v < u → P (consArg v y) =
  -- 0`.
  let BShift : (Fin (p + 1) → ℕ) → ℕ := fun args => B (fun i => args i.succ)
  have hBShift : InODEAlg O S BShift := InODEAlg.comp hB (fun i => .proj i.succ)
  let noSmallerPred : (Fin (p + 2) → ℕ) → ℕ := fun args =>
    if (if args 0 < args 1 then 1 else 0) = 0 ∨ P (consArg (args 0) (fun i => args i.succ.succ)) = 0
    then 1 else 0
  have hNoSmallPred : InODEAlg O S noSmallerPred := by
    have hlt : InODEAlg O S (fun args : Fin (p + 2) → ℕ => if args 0 < args 1 then 1 else 0) :=
      InODEAlg.ltInd (InODEAlg.proj 0) (InODEAlg.proj 1)
    have hPc : InODEAlg O S (fun args : Fin (p + 2) → ℕ =>
        P (consArg (args 0) (fun i => args i.succ.succ))) := by
      have hc := InODEAlg.comp hP
        (hs := fun j : Fin (p + 1) => Fin.cases (fun a : Fin (p + 2) → ℕ => a 0)
          (fun i a => a i.succ.succ) j)
        (fun j => Fin.cases (.proj 0) (fun i => .proj i.succ.succ) j)
      convert hc using 1
      funext args; congr 1; funext j; refine Fin.cases rfl (fun _ => rfl) j
    have hor := hlt.cosg.orBool hPc.cosg
    convert hor using 1
    funext args
    simp only [noSmallerPred, cosgNat_eq_sub, sgNat_eq_ite]
    by_cases h1 : args 0 < args 1 <;>
      by_cases h2 : P (consArg (args 0) (fun i => args i.succ.succ)) = 0
    · simp [h1, h2]
    · have h2' : 0 < P (consArg (args 0) (fun i => args i.succ.succ)) := Nat.pos_of_ne_zero h2
      simp [h1, h2, h2']
    · simp [h1, h2]
    · have h2' : 0 < P (consArg (args 0) (fun i => args i.succ.succ)) := Nat.pos_of_ne_zero h2
      simp [h1, h2, h2']
  have hNoSmall := inODEAlg_forall_lt_len hBShift hNoSmallPred
  have hIsLeast := hP.andBool hNoSmall
  -- Bit `r < len (len (B y))` of `muLt` is `∃ u < len (B y), isLeast (u, y) ∧ bit r u = 1`.
  let bitPred : (Fin (p + 2) → ℕ) → ℕ := fun args =>
    if (if P (consArg (args 0) (fun i => args i.succ.succ)) ≠ 0 ∧
        (if ∀ v < len (BShift (consArg (args 0) (fun i => args i.succ.succ))),
            noSmallerPred (consArg v (consArg (args 0) (fun i => args i.succ.succ))) ≠ 0
          then 1 else 0) ≠ 0 then 1 else 0) ≠ 0 ∧
        bit (args 1) (args 0) ≠ 0
    then 1 else 0
  have hBitPred : InODEAlg O S bitPred := by
    have hL : InODEAlg O S (fun args : Fin (p + 2) → ℕ =>
        if P (consArg (args 0) (fun i => args i.succ.succ)) ≠ 0 ∧
          (if ∀ v < len (BShift (consArg (args 0) (fun i => args i.succ.succ))),
              noSmallerPred (consArg v (consArg (args 0) (fun i => args i.succ.succ))) ≠ 0
            then 1 else 0) ≠ 0 then 1 else 0) := by
      have hc := InODEAlg.comp hIsLeast
        (hs := fun j : Fin (p + 1) => Fin.cases (fun a : Fin (p + 2) → ℕ => a 0)
          (fun i a => a i.succ.succ) j)
        (fun j => Fin.cases (.proj 0) (fun i => .proj i.succ.succ) j)
      convert hc using 1
      funext args; congr 1
      have harg : (fun j : Fin (p + 1) => Fin.cases (fun a : Fin (p + 2) → ℕ => a 0)
          (fun i a => a i.succ.succ) j args) = consArg (args 0) (fun i => args i.succ.succ) := by
        funext j; refine Fin.cases rfl (fun _ => rfl) j
      rw [harg]
    exact hL.andBool ((InODEAlg.proj (O := O) (S := S) 1).bit (.proj 0))
  have hExBit := inODEAlg_exists_lt_len (InODEAlg.comp hB (fun i => .proj i.succ)) hBitPred
  refine inODEAlg_bitBuild hB.len hExBit (fun y => ?_) (fun y r _ => ?_)
  · by_cases hex : ∃ u < len (B y), P (consArg u y) ≠ 0
    · exact (muLt_spec hex).1.trans (lt_two_pow_len (len (B y)))
    · rw [muLt_eq_zero_of_not_exists hex]; exact Nat.two_pow_pos _
  · simp only [consArg_eq_finCons, Fin.cons_succ]
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    have hiff : (if ∃ u < len (B y), bitPred (consArg u (consArg r y)) ≠ 0 then 1 else 0) ≠ 0 ↔
        ∃ u < len (B y), (P (consArg u y) ≠ 0 ∧ ∀ v < u, P (consArg v y) = 0) ∧
          u.testBit r = true := by
      simp only [ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not]
      refine exists_congr fun u => and_congr_right fun hu => ?_
      simp only [bitPred, noSmallerPred, BShift, consArg_eq_finCons, Fin.cons_zero, Fin.cons_one,
        Fin.cons_succ, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not]
      have hbit : ¬ bit r u = 0 ↔ u.testBit r = true := by
        simp only [bit]; cases u.testBit r <;> simp
      rw [hbit]
      refine and_congr_left fun _ => and_congr_right fun _ => ?_
      constructor
      · intro hall v hv
        have h1 := hall v (lt_trans hv hu)
        simpa [hv] using h1
      · intro hall v hv
        by_cases hvu : v < u
        · simp [hvu, hall v hvu]
        · simp [hvu]
    rw [hiff]
    constructor
    · intro htb
      have hne0 : muLt (len (B y)) (fun u => P (consArg u y) ≠ 0) ≠ 0 := by
        intro h0; rw [h0, Nat.zero_testBit] at htb; cases htb
      have hex : ∃ u < len (B y), P (consArg u y) ≠ 0 := by
        by_contra hno; exact hne0 (muLt_eq_zero_of_not_exists hno)
      obtain ⟨h1, h2, h3⟩ := muLt_spec hex
      exact ⟨muLt (len (B y)) (fun u => P (consArg u y) ≠ 0), h1,
        ⟨h2, fun v hv => not_not.mp (h3 v hv)⟩, htb⟩
    · rintro ⟨u, hu, ⟨hPu, hmin⟩, htb⟩
      rw [eq_muLt_of_least hu hPu (fun v hv hp => hp (hmin v hv))]
      exact htb

/-! ### Log-sized arithmetic (`alpha`, `mul`, `div`, `mod`), `smashPow`, `pad`, and `msp` -/

/-- Iterated `smash`: `smashPow 0 x = 2`, `smashPow (k + 1) x = smash (smashPow k x) x`.
Satisfies `len (smashPow k x) > (len x) ^ k` for all `k` and `x`. -/
@[expose] def smashPow : ℕ → ℕ → ℕ
  | 0, _ => 2
  | k + 1, x => smash (smashPow k x) x

/-- `len (smashPow k x) > (len x) ^ k` for every `k` and `x`. -/
theorem pow_len_lt_len_smashPow (k x : ℕ) : (len x) ^ k < len (smashPow k x) := by
  induction k with
  | zero => rw [pow_zero, smashPow]; decide
  | succ k ih =>
    rw [smashPow, len_smash, pow_succ]
    have hmul : (len x) ^ k * len x ≤ len (smashPow k x) * len x :=
      Nat.mul_le_mul_right _ ih.le
    omega

/-- `smashPow k` is in `InODEAlg O S` for every fixed `k : ℕ`. -/
theorem InODEAlg.smashPow (k : ℕ) {p : ℕ} {f : (Fin p → ℕ) → ℕ} (hf : InODEAlg O S f) :
    InODEAlg O S (fun x => Papers.arxiv_2605_23805.smashPow k (f x)) := by
  induction k with
  | zero => simpa [Papers.arxiv_2605_23805.smashPow] using InODEAlg.const (O := O) (S := S) p 2
  | succ k ih => exact ih.smash hf

/-- Truncated `alpha` bounded by `len (B y)`: `alpha (min (f y) (len (B y)))` is in `InODEAlg`. -/
theorem inODEAlg_alpha_bounded {p : ℕ} {f B : (Fin p → ℕ) → ℕ}
    (hf : InODEAlg O S f) (hB : InODEAlg O S B) :
    InODEAlg O S (fun y => alpha (min (f y) (len (B y)))) := by
  refine inODEAlg_bitBuild hB
    (InODEAlg.ltInd (.proj 0) (InODEAlg.comp hf (fun i => .proj i.succ)))
    (fun y => by
      have h1 : alpha (min (f y) (len (B y))) < 2 ^ min (f y) (len (B y)) := by
        rw [alpha_eq_pow_sub]; exact Nat.sub_lt (Nat.two_pow_pos _) Nat.zero_lt_one
      exact h1.trans_le (Nat.pow_le_pow_right (by omega) (min_le_right _ _)))
    (fun y r hr => by
      simp only [Fin.cons_zero, Fin.cons_succ, testBit_alpha]
      rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
      simp only [lt_min_iff, hr, and_true, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
        not_not])

/-- Log-sized multiplication: if `f y ≤ len (B y)` and `g y ≤ len (B y)`, then `f y * g y` is in
`InODEAlg O S`. -/
theorem inODEAlg_mul_le_len {p : ℕ} {f g B : (Fin p → ℕ) → ℕ}
    (hf : InODEAlg O S f) (hg : InODEAlg O S g) (hB : InODEAlg O S B)
    (hfB : ∀ y, f y ≤ len (B y)) (hgB : ∀ y, g y ≤ len (B y)) :
    InODEAlg O S (fun y => f y * g y) := by
  have h := (((inODEAlg_alpha_bounded hf hB).smash (inODEAlg_alpha_bounded hg hB)).len).sub (.one p)
  convert h using 1
  funext y
  rw [min_eq_left (hfB y), min_eq_left (hgB y), len_smash, len_alpha, len_alpha, Nat.add_sub_cancel]

/-- Log-sized division: if `f y < len (B y)` and `0 < g y` and `g y ≤ len (B y)`, then
`f y / g y` is in `InODEAlg O S`. -/
theorem inODEAlg_div_lt_len {p : ℕ} {f g B : (Fin p → ℕ) → ℕ}
    (hf : InODEAlg O S f) (hg : InODEAlg O S g) (hB : InODEAlg O S B)
    (hfB : ∀ y, f y < len (B y)) (hgpos : ∀ y, 0 < g y) (hgB : ∀ y, g y ≤ len (B y)) :
    InODEAlg O S (fun y => f y / g y) := by
  -- `q = f y / g y` is the least `q < len (B y)` with `f y < (q + 1) * g y`!
  -- Wait: if `q < len (B y)` then `q + 1 ≤ len (B y) < len (smash 1 (B y))`!
  let B' : (Fin (p + 1) → ℕ) → ℕ := fun args => smash 1 (B (fun i => args i.succ))
  have hB' : InODEAlg O S B' := (InODEAlg.one _).smash (InODEAlg.comp hB (fun i => .proj i.succ))
  let gShift : (Fin (p + 1) → ℕ) → ℕ := fun args => g (fun i => args i.succ)
  have hgShift : InODEAlg O S gShift := InODEAlg.comp hg (fun i => .proj i.succ)
  let prodFn : (Fin (p + 1) → ℕ) → ℕ := fun args =>
    (if args 0 + 1 ≤ len (B' args) then args 0 + 1 else len (B' args)) * gShift args
  have hProd : InODEAlg O S prodFn :=
    inODEAlg_mul_le_len
      (by
        have h := InODEAlg.cond
          (InODEAlg.leInd ((InODEAlg.proj (O := O) (S := S) 0).add (.one _)) hB'.len)
          ((InODEAlg.proj (O := O) (S := S) 0).add (.one _)) hB'.len
        convert h using 1; funext args; by_cases hle : args 0 + 1 ≤ len (B' args) <;> simp [hle])
      hgShift hB'
      (fun args => by split_ifs with h <;> [exact h; exact le_rfl])
      (fun args => (hgB _).trans (by simp [B']))
  let P : (Fin (p + 1) → ℕ) → ℕ := fun args =>
    if f (fun i => args i.succ) < prodFn args then 1 else 0
  have hP : InODEAlg O S P := InODEAlg.ltInd (InODEAlg.comp hf (fun i => .proj i.succ)) hProd
  have hmu := inODEAlg_mu_lt_len hB hP
  convert hmu using 1
  funext y
  have hqlt : f y / g y < len (B y) := (Nat.div_le_self (f y) (g y)).trans_lt (hfB y)
  have hB'len : len (B' (consArg (f y / g y) y)) = len (B y) + 1 := by
    simp [B', consArg_eq_finCons]
  symm
  refine eq_muLt_of_least hqlt ?_ ?_
  · have hq1 : f y / g y + 1 ≤ len (B y) + 1 := by omega
    simp only [P, prodFn, gShift, consArg_eq_finCons, Fin.cons_zero, Fin.cons_succ, hB'len,
      ite_eq_left hq1]
    have hlt : f y < (f y / g y + 1) * g y := by
      have hdm := Nat.div_add_mod (f y) (g y)
      have hml := Nat.mod_lt (f y) (hgpos y)
      nlinarith
    change (if f y < (f y / g y + 1) * g y then 1 else 0) ≠ 0
    rw [ite_eq_left hlt]; exact Nat.one_ne_zero
  · intro v hv
    have hvB : v + 1 ≤ len (B y) + 1 := by omega
    have hB'v : len (B' (consArg v y)) = len (B y) + 1 := by
      simp [B', consArg_eq_finCons]
    simp only [P, prodFn, gShift, consArg_eq_finCons, Fin.cons_zero, Fin.cons_succ, hB'v,
      ite_eq_left hvB, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not]
    have hle : (v + 1) * g y ≤ f y := by
      have h1 : v + 1 ≤ f y / g y := hv
      have h2 : (v + 1) * g y ≤ (f y / g y) * g y := Nat.mul_le_mul_right _ h1
      have h3 := Nat.div_mul_le_self (f y) (g y)
      exact h2.trans h3
    change ¬ f y < (v + 1) * g y
    omega

/-- Log-sized remainder `f y % g y` in `InODEAlg O S` (when `f y < len (B y)` and
`0 < g y ≤ len (B y)`). -/
theorem inODEAlg_mod_lt_len {p : ℕ} {f g B : (Fin p → ℕ) → ℕ}
    (hf : InODEAlg O S f) (hg : InODEAlg O S g) (hB : InODEAlg O S B)
    (hfB : ∀ y, f y < len (B y)) (hgpos : ∀ y, 0 < g y) (hgB : ∀ y, g y ≤ len (B y)) :
    InODEAlg O S (fun y => f y % g y) := by
  have hdiv := inODEAlg_div_lt_len hf hg hB hfB hgpos hgB
  have hmul := inODEAlg_mul_le_len hdiv hg hB
    (fun y => ((Nat.div_le_self _ _).trans_lt (hfB y)).le) hgB
  have hsub := hf.sub hmul
  convert hsub using 1
  funext y
  have hdm := Nat.div_add_mod (f y) (g y)
  have hmul_comm : f y / g y * g y = g y * (f y / g y) := mul_comm _ _
  omega

/-- `pad (f y) (g y) = f y * 2 ^ len (g y)` is in `InODEAlg O S`. -/
theorem inODEAlg_pad {p : ℕ} {f g : (Fin p → ℕ) → ℕ}
    (hf : InODEAlg O S f) (hg : InODEAlg O S g) :
    InODEAlg O S (fun y => pad (f y) (g y)) := by
  -- Use `ℓ-ODE₁` directly with `g = f` and `k = 0`: `F(x, y) = 2 ^ len x * f y = f y * 2 ^ len x`!
  let F : (Fin (p + 1) → ℕ) → ℕ := fun args => pad (f (fun i => args i.succ)) (args 0)
  have hF_ode : IsLengthODE1 F f (fun _ => 0) := by
    refine ⟨fun _ => Nat.zero_le 1, fun y => by simp [F, pad_eq_mul, consArg_eq_finCons], ?_⟩
    intro x y
    change (pad (f y) (x + 1) : ℤ) = (pad (f y) x : ℤ) +
      ((len (x + 1) : ℤ) - (len x : ℤ)) * ((pad (f y) x : ℤ) + 0)
    rw [len_succ_sub_int]
    split_ifs with h
    · have hlen1 : len (x + 1) = len x + 1 := by
        rw [len_succ_eq_ite, ite_eq_left h]
      simp only [pad_eq_mul, hlen1, Nat.pow_succ]; push_cast; ring
    · have hlen1 : len (x + 1) = len x := by
        rw [len_succ_eq_ite, ite_eq_right h]
      simp only [pad_eq_mul, hlen1]; ring
  have hF : InODEAlg O S F := .ode1 hf (.zero _) hF_ode
  have hc := InODEAlg.comp hF
    (hs := fun j : Fin (p + 1) => Fin.cases g (fun i => fun y => y i) j)
    (fun j => Fin.cases hg (fun i => .proj i) j)
  convert hc using 1
  funext y
  simp [F]

/-- `msp (f y) (g y) = f y / 2 ^ g y` is in `InODEAlg O S`. -/
theorem inODEAlg_msp {p : ℕ} {f g : (Fin p → ℕ) → ℕ}
    (hf : InODEAlg O S f) (hg : InODEAlg O S g) :
    InODEAlg O S (fun y => msp (f y) (g y)) := by
  -- Bit `r < len (f y)` of `msp (f y) (g y)` is `bit (r + g y) (f y)`!
  refine inODEAlg_bitBuild hf
    (((InODEAlg.proj (O := O) (S := S) 0).add (InODEAlg.comp hg (fun i => .proj i.succ))).bit
      (InODEAlg.comp hf (fun i => .proj i.succ)))
    (fun y => (Nat.div_le_self _ _).trans_lt (lt_two_pow_len (f y)))
    (fun y r _ => by
      simp only [msp_eq_div, Fin.cons_zero, Fin.cons_succ,
        Nat.testBit_div_two_pow, bit]
      rw [add_comm]
      cases (f y).testBit (g y + r) <;> rfl)

/-! ### Every `FO(≤, BIT)` formula on `Fin N` is computable in `ACDL` -/

/-- Term evaluation for `emptyOrderedLang` on `ℕ` given universe size `N` and variable assignment
`v : α → ℕ`. -/
@[expose] def evalOrderedTerm {α : Type*} (N : ℕ) (v : α → ℕ) : emptyOrderedLang.Term α → ℕ
  | .var a => v a
  | .func (.inl e) _ => Empty.elim e
  | .func (.inr .zero) _ => 0
  | .func (.inr .one) _ => 1
  | .func (.inr .max) _ => N - 1

private theorem evalOrderedTerm_eq_realize {α : Type*} (N : ℕ) [Fact (2 ≤ N)]
    (v : α → Fin N) (t : emptyOrderedLang.Term α) :
    let _ := emptyLangStruct (Fin N)
    (t.realize v).val = evalOrderedTerm N (fun a => (v a).val) t := by
  cases t with
  | var a => rfl
  | func f ts =>
    cases f with
    | inl e => exact Empty.elim e
    | inr f' =>
      cases f' <;> rfl

private theorem evalOrderedTerm_inACDL {p m : ℕ} (t : emptyOrderedLang.Term (Fin m ⊕ Fin p)) :
    InACDL (p := 1 + m + p) (fun args =>
      evalOrderedTerm (len (args 0))
        (Sum.elim (fun i : Fin m => args ⟨1 + i.val, by omega⟩)
                  (fun j : Fin p => args ⟨1 + m + j.val, by omega⟩)) t) := by
  cases t with
  | var a =>
    cases a with
    | inl i => exact .proj ⟨1 + i.val, by omega⟩
    | inr j => exact .proj ⟨1 + m + j.val, by omega⟩
  | func f ts =>
    cases f with
    | inl e => exact Empty.elim e
    | inr f' =>
      cases f' with
      | zero => exact .zero _
      | one => exact .one _
      | max => exact ((InODEAlg.proj (O := noOracles) (S := .none) 0).len).sub (.one _)

/-- Every bounded `FO(≤, BIT)` formula `φ : emptyOrderedLang.BoundedFormula (Fin m) k` is
computable in `InACDL` (with universe size `N = len (args 0) ≥ 2`). -/
theorem foBoundedFormula_inACDL {m k : ℕ}
    (φ : emptyOrderedLang.BoundedFormula (Fin m) k) :
    ∃ F : (Fin (1 + m + k) → ℕ) → ℕ,
      InACDL F ∧
      ∀ (Z : ℕ) (hZ : 2 ≤ len Z) (v : Fin m → Fin (len Z)) (xs : Fin k → Fin (len Z)),
        let _ : Fact (2 ≤ len Z) := ⟨hZ⟩
        let _ := emptyLangStruct (Fin (len Z))
        let args : Fin (1 + m + k) → ℕ := fun idx =>
          if h0 : idx.val = 0 then Z
          else if hm : idx.val < 1 + m then (v ⟨idx.val - 1, by omega⟩).val
          else (xs ⟨idx.val - (1 + m), by omega⟩).val
        F args = @ite ℕ (φ.Realize v xs) (Classical.propDecidable _) 1 0 := by
  classical
  induction φ with
  | falsum =>
    refine ⟨fun _ => 0, .zero _, fun Z hZ v xs => by simp [BoundedFormula.Realize]⟩
  | @equal k t₁ t₂ =>
    refine ⟨fun args => if evalOrderedTerm (len (args 0))
        (Sum.elim (fun i : Fin m => args ⟨1 + i.val, by omega⟩)
                  (fun j : Fin k => args ⟨1 + m + j.val, by omega⟩)) t₁ =
      evalOrderedTerm (len (args 0))
        (Sum.elim (fun i : Fin m => args ⟨1 + i.val, by omega⟩)
                  (fun j : Fin k => args ⟨1 + m + j.val, by omega⟩)) t₂ then 1 else 0,
      InODEAlg.eqInd (evalOrderedTerm_inACDL t₁) (evalOrderedTerm_inACDL t₂),
      fun Z hZ v xs => ?_⟩
    let _ : Fact (2 ≤ len Z) := ⟨hZ⟩
    let _ := emptyLangStruct (Fin (len Z))
    have h1 := evalOrderedTerm_eq_realize (len Z) (Sum.elim v xs) t₁
    have h2 := evalOrderedTerm_eq_realize (len Z) (Sum.elim v xs) t₂
    have hsum : (fun a : Fin m ⊕ Fin k => (Sum.elim v xs a).val) =
        Sum.elim (fun i : Fin m =>
          (if h0 : (1 + i.val) = 0 then Z
           else if hm : 1 + i.val < 1 + m then (v ⟨(1 + i.val) - 1, by omega⟩).val
           else (xs ⟨(1 + i.val) - (1 + m), by omega⟩).val))
          (fun j : Fin k =>
          (if h0 : (1 + m + j.val) = 0 then Z
           else if hm : 1 + m + j.val < 1 + m then (v ⟨(1 + m + j.val) - 1, by omega⟩).val
           else (xs ⟨(1 + m + j.val) - (1 + m), by omega⟩).val)) := by
      funext a; cases a with
      | inl i => simp
      | inr j => simp
    dsimp only
    have hiff : (BoundedFormula.equal t₁ t₂).Realize v xs ↔
        evalOrderedTerm (len Z) (fun a => (Sum.elim v xs a).val) t₁ =
        evalOrderedTerm (len Z) (fun a => (Sum.elim v xs a).val) t₂ := by
      change (t₁ =' t₂).Realize v xs ↔ _
      rw [BoundedFormula.realize_bdEqual, ← Fin.val_inj, h1, h2]
    rw [hiff, hsum]
    simp only [Fin.val_zero, ↓reduceDIte]
    split_ifs <;> rfl
  | @rel k l r ts =>
    cases r with
    | inl e => exact Empty.elim e
    | inr r' =>
      cases r' with
      | le =>
        refine ⟨fun args => if evalOrderedTerm (len (args 0))
            (Sum.elim (fun i : Fin m => args ⟨1 + i.val, by omega⟩)
                      (fun j : Fin k => args ⟨1 + m + j.val, by omega⟩)) (ts 0) ≤
          evalOrderedTerm (len (args 0))
            (Sum.elim (fun i : Fin m => args ⟨1 + i.val, by omega⟩)
                      (fun j : Fin k => args ⟨1 + m + j.val, by omega⟩)) (ts 1) then 1 else 0,
          InODEAlg.leInd (evalOrderedTerm_inACDL (ts 0)) (evalOrderedTerm_inACDL (ts 1)),
          fun Z hZ v xs => ?_⟩
        let _ : Fact (2 ≤ len Z) := ⟨hZ⟩
        let _ := emptyLangStruct (Fin (len Z))
        have h0 := evalOrderedTerm_eq_realize (len Z) (Sum.elim v xs) (ts 0)
        have h1 := evalOrderedTerm_eq_realize (len Z) (Sum.elim v xs) (ts 1)
        have hsum : (fun a : Fin m ⊕ Fin k => (Sum.elim v xs a).val) =
            Sum.elim (fun i : Fin m => (v i).val) (fun j : Fin k => (xs j).val) := by
          funext a; cases a <;> rfl
        have hrel : (BoundedFormula.rel (Sum.inr NumericRelation.le) ts).Realize v xs ↔
            evalOrderedTerm (len Z) (Sum.elim (fun i => (v i).val) (fun j => (xs j).val)) (ts 0) ≤
            evalOrderedTerm (len Z) (Sum.elim (fun i => (v i).val) (fun j => (xs j).val)) (ts 1)
              := by
          change (ts 0).realize (Sum.elim v xs) ≤ (ts 1).realize (Sum.elim v xs) ↔ _
          rw [Fin.le_iff_val_le_val, h0, h1, hsum]
        dsimp only
        rw [hrel]
        have harg : (Sum.elim (fun i : Fin m =>
            (if h0 : 1 + i.val = 0 then Z
             else if hm : 1 + i.val < 1 + m then (v ⟨1 + i.val - 1, by omega⟩).val
             else (xs ⟨1 + i.val - (1 + m), by omega⟩).val))
            (fun j : Fin k =>
            (if h0 : 1 + m + j.val = 0 then Z
             else if hm : 1 + m + j.val < 1 + m then (v ⟨1 + m + j.val - 1, by omega⟩).val
             else (xs ⟨1 + m + j.val - (1 + m), by omega⟩).val))) =
            Sum.elim (fun i => (v i).val) (fun j => (xs j).val) := by
          funext a; cases a with
          | inl i => simp
          | inr j => simp
        simp only [Fin.val_zero, ↓reduceDIte, harg]
        split_ifs <;> rfl
      | bit =>
        refine ⟨fun args => bit
            (evalOrderedTerm (len (args 0))
              (Sum.elim (fun i : Fin m => args ⟨1 + i.val, by omega⟩)
                        (fun j : Fin k => args ⟨1 + m + j.val, by omega⟩)) (ts 1))
            (evalOrderedTerm (len (args 0))
              (Sum.elim (fun i : Fin m => args ⟨1 + i.val, by omega⟩)
                        (fun j : Fin k => args ⟨1 + m + j.val, by omega⟩)) (ts 0)),
          InODEAlg.bit (evalOrderedTerm_inACDL (ts 1)) (evalOrderedTerm_inACDL (ts 0)),
          fun Z hZ v xs => ?_⟩
        let _ : Fact (2 ≤ len Z) := ⟨hZ⟩
        let _ := emptyLangStruct (Fin (len Z))
        have h0 := evalOrderedTerm_eq_realize (len Z) (Sum.elim v xs) (ts 0)
        have h1 := evalOrderedTerm_eq_realize (len Z) (Sum.elim v xs) (ts 1)
        have hsum : (fun a : Fin m ⊕ Fin k => (Sum.elim v xs a).val) =
            Sum.elim (fun i : Fin m => (v i).val) (fun j : Fin k => (xs j).val) := by
          funext a; cases a <;> rfl
        have hrel : (BoundedFormula.rel (Sum.inr NumericRelation.bit) ts).Realize v xs ↔
            (evalOrderedTerm (len Z) (Sum.elim (fun i => (v i).val) (fun j => (xs j).val))
              (ts 0)).testBit
              (evalOrderedTerm (len Z) (Sum.elim (fun i => (v i).val) (fun j => (xs j).val))
                (ts 1)) = true := by
          change ((ts 0).realize (Sum.elim v xs)).val.testBit
            ((ts 1).realize (Sum.elim v xs)).val = true ↔ _
          rw [h0, h1, hsum]
        dsimp only
        rw [hrel]
        have harg : (Sum.elim (fun i : Fin m =>
            (if h0 : 1 + i.val = 0 then Z
             else if hm : 1 + i.val < 1 + m then (v ⟨1 + i.val - 1, by omega⟩).val
             else (xs ⟨1 + i.val - (1 + m), by omega⟩).val))
            (fun j : Fin k =>
            (if h0 : 1 + m + j.val = 0 then Z
             else if hm : 1 + m + j.val < 1 + m then (v ⟨1 + m + j.val - 1, by omega⟩).val
             else (xs ⟨1 + m + j.val - (1 + m), by omega⟩).val))) =
            Sum.elim (fun i => (v i).val) (fun j => (xs j).val) := by
          funext a; cases a with
          | inl i => simp
          | inr j => simp
        simp only [Fin.val_zero, ↓reduceDIte, harg, bit]
        cases (evalOrderedTerm (len Z) (Sum.elim (fun i => (v i).val) (fun j => (xs j).val))
          (ts 0)).testBit
          (evalOrderedTerm (len Z) (Sum.elim (fun i => (v i).val) (fun j => (xs j).val))
            (ts 1)) <;> simp
  | imp φ₁ φ₂ ih₁ ih₂ =>
    obtain ⟨F₁, hF₁, hev₁⟩ := ih₁
    obtain ⟨F₂, hF₂, hev₂⟩ := ih₂
    refine ⟨fun args => if cosgNat (F₁ args) ≠ 0 ∨ F₂ args ≠ 0 then 1 else 0,
      hF₁.cosg.orBool hF₂, fun Z hZ v xs => ?_⟩
    let _ : Fact (2 ≤ len Z) := ⟨hZ⟩
    let _ := emptyLangStruct (Fin (len Z))
    have h1 := hev₁ Z hZ v xs
    have h2 := hev₂ Z hZ v xs
    dsimp only at h1 h2 ⊢
    simp only [BoundedFormula.realize_imp]
    rw [h1, h2]
    by_cases hp1 : φ₁.Realize v xs <;> by_cases hp2 : φ₂.Realize v xs <;>
      simp [hp1, hp2, cosgNat_eq_sub, sgNat_eq_ite]
  | @all k φ ih =>
    obtain ⟨F, hF, hev⟩ := ih
    -- Reorder `(a, Z, v, xs)` to `(Z, v, xs, a)` for `inODEAlg_forall_lt_len`!
    let P : (Fin ((1 + m + k) + 1) → ℕ) → ℕ := fun args =>
      F (fun idx : Fin (1 + m + (k + 1)) =>
        if hlast : idx.val = 1 + m + k then args 0
        else args ⟨idx.val + 1, by omega⟩)
    have hP : InACDL P := by
      have hc := InODEAlg.comp hF
        (hs := fun idx : Fin (1 + m + (k + 1)) =>
          if hlast : idx.val = 1 + m + k then (fun a : Fin ((1 + m + k) + 1) → ℕ => a 0)
          else (fun a => a ⟨idx.val + 1, by omega⟩))
        (fun idx => by split_ifs <;> exact .proj _)
      convert hc using 1
      funext args; simp only [P]; congr 1; funext idx; split_ifs <;> rfl
    have hAll := inODEAlg_forall_lt_len (B := fun a : Fin (1 + m + k) → ℕ => a 0) (.proj 0) hP
    refine ⟨_, hAll, fun Z hZ v xs => ?_⟩
    let _ : Fact (2 ≤ len Z) := ⟨hZ⟩
    let _ := emptyLangStruct (Fin (len Z))
    dsimp only
    simp only [BoundedFormula.realize_all]
    have hPval : ∀ (a : Fin (len Z)),
        P (consArg a.val (fun idx : Fin (1 + m + k) =>
          if h0 : idx.val = 0 then Z
          else if hm : idx.val < 1 + m then (v ⟨idx.val - 1, by omega⟩).val
          else (xs ⟨idx.val - (1 + m), by omega⟩).val)) =
          if φ.Realize v (Fin.snoc xs a) then 1 else 0 := by
      intro a
      have hEq := hev Z hZ v (Fin.snoc xs a)
      dsimp only at hEq
      rw [← hEq]; simp only [P]; congr 1; funext idx
      by_cases hlast : idx.val = 1 + m + k
      · have h0 : ¬ idx.val = 0 := by omega
        have hm : ¬ idx.val < 1 + m := by omega
        have hl : (⟨idx.val - (1 + m), by omega⟩ : Fin (k + 1)) = Fin.last k := by ext; simp; omega
        simp only [h0, hm, ↓reduceDIte]
        rw [hl, Fin.snoc_last]
        simp only [hlast, ↓reduceDIte, Fin.cons_zero]
      · simp only [hlast, ↓reduceDIte, consArg_eq_finCons]
        have hsucc : (⟨idx.val + 1, by omega⟩ : Fin ((1 + m + k) + 1)) =
            Fin.succ ⟨idx.val, by omega⟩ := rfl
        rw [hsucc, Fin.cons_succ]
        by_cases h0 : idx.val = 0
        · simp [h0]
        · simp only [h0, ↓reduceDIte]
          by_cases hm : idx.val < 1 + m
          · simp [hm]
          · simp only [hm, ↓reduceDIte]
            have hlt : idx.val - (1 + m) < k := by omega
            have hsc : (⟨idx.val - (1 + m), by omega⟩ : Fin (k + 1)) =
                (⟨idx.val - (1 + m), hlt⟩ : Fin k).castSucc := by ext; simp
            rw [hsc, Fin.snoc_castSucc]
    have hiff : (∀ u < len Z, P (consArg u (fun idx : Fin (1 + m + k) =>
        if h0 : idx.val = 0 then Z
        else if hm : idx.val < 1 + m then (v ⟨idx.val - 1, by omega⟩).val
        else (xs ⟨idx.val - (1 + m), by omega⟩).val)) ≠ 0) ↔
        ∀ a : Fin (len Z), φ.Realize v (Fin.snoc xs a) := by
      constructor
      · intro hall a
        have ha := hall a.val a.isLt
        rw [hPval a] at ha
        by_contra hn; simp [hn] at ha
      · intro hall u hu
        rw [hPval ⟨u, hu⟩, ite_eq_left (hall ⟨u, hu⟩)]; omega
    simp only [Fin.val_zero, ↓reduceDIte]
    by_cases hall : ∀ a : Fin (len Z), φ.Realize v (Fin.snoc xs a)
    · rw [ite_eq_left hall, ite_eq_left (hiff.mpr hall)]
    · rw [ite_eq_right hall, ite_eq_right (mt hiff.mp hall)]

/-- Every `emptyOrderedLang.Formula (Fin r)` is computable in `InACDL`. -/
theorem foFormula_inACDL {r : ℕ} (φ : emptyOrderedLang.Formula (Fin r)) :
    ∃ F : (Fin (r + 1) → ℕ) → ℕ,
      InACDL F ∧
      ∀ (Z : ℕ) (hZ : 2 ≤ len Z) (v : Fin r → Fin (len Z)),
        let _ : Fact (2 ≤ len Z) := ⟨hZ⟩
        F (consArg Z (fun i => (v i).val)) =
          @ite ℕ (foRealize (len Z) φ v) (Classical.propDecidable _) 1 0 := by
  classical
  obtain ⟨F0, hF0, hev⟩ := foBoundedFormula_inACDL φ
  let e : Fin (1 + r + 0) ≃ Fin (r + 1) := finCongr (by omega)
  let F : (Fin (r + 1) → ℕ) → ℕ := fun a => F0 (fun idx => a (e idx))
  have hF : InACDL F := InODEAlg.comp hF0 (fun idx => .proj (e idx))
  refine ⟨F, hF, fun Z hZ v => ?_⟩
  let _ : Fact (2 ≤ len Z) := ⟨hZ⟩
  have h := hev Z hZ v Fin.elim0
  dsimp only at h
  change F0 (fun idx => consArg Z (fun i => (v i).val) (e idx)) =
    if foRealize (len Z) φ v then 1 else 0
  have harg : (fun idx : Fin (1 + r + 0) => consArg Z (fun i => (v i).val) (e idx)) =
      fun idx =>
        if h0 : idx.val = 0 then Z
        else if hm : idx.val < 1 + r then (v ⟨idx.val - 1, by omega⟩).val
        else (Fin.elim0 (α := Fin (len Z)) ⟨idx.val - (1 + r), by omega⟩).val := by
    funext idx
    have hev_val : (e idx).val = idx.val := rfl
    by_cases h0 : idx.val = 0
    · have h0' : e idx = 0 := by ext; exact h0
      rw [h0']; simp [h0]
    · have hm : idx.val < 1 + r := by omega
      have hsucc : e idx = Fin.succ ⟨idx.val - 1, by omega⟩ := by ext; simp [hev_val]; omega
      simp only [h0, hm, ↓reduceDIte, consArg_eq_finCons]
      rw [hsucc, Fin.cons_succ]
  rw [harg]
  exact h

/-! ### Closure under `ℓ-ODE₂↑` (Proposition `prop:ODEup`, `ArXiv_ICALP.tex:790`) -/

/-- Proposition `prop:ODEup` (`ArXiv_ICALP.tex:790`): every `InODEAlg O S` (in particular `ACDL`
and `FAC⁰`) is closed under `ℓ-ODE₂↑` (`IsLengthODEUp`). -/
theorem inODEAlg_odeUp {p : ℕ} {f : (Fin (p + 1) → ℕ) → ℕ}
    {g h : (Fin p → ℕ) → ℕ} {h' : (Fin (p + 1) → ℕ) → ℕ}
    (hg : InODEAlg O S g) (hh : InODEAlg O S h) (hh' : InODEAlg O S h')
    (hf : IsLengthODEUp f g h h') :
    InODEAlg O S f := by
  -- Closed form (`isLengthODEUp_closed_form`):
  -- `f(x, y) = 2^(L * len x) * g y + ∑_{u < len x} 2^(L * (len x - 1 - u)) * h'(alpha u, y)`
  -- where `L = len (h y) ≥ 1` and `h'(alpha u, y) < 2 ^ L`.
  -- Bound `f(x, y) < 2 ^ (len (g y) + L * len x) < 2 ^ len (smash (g y) (smash (h y) x))`?
  -- Wait: `len (smash (h y) x) = L * len x + 1`, so `len (pad (g y) (smash (h y) x))` or
  -- `B(x, y) = smash 1 (g y) * 2 ^ len (smash (h y) x) = pad (smash 1 (g y)) (smash (h y) x)`!
  -- Check `len (B(x, y)) = len (g y) + 1 + (L * len x + 1) > len (g y) + L * len x`!
  let gS : (Fin (p + 1) → ℕ) → ℕ := fun args => g (fun i => args i.succ)
  let hS : (Fin (p + 1) → ℕ) → ℕ := fun args => h (fun i => args i.succ)
  have hgS : InODEAlg O S gS := InODEAlg.comp hg (fun i => .proj i.succ)
  have hhS : InODEAlg O S hS := InODEAlg.comp hh (fun i => .proj i.succ)
  let Lfn : (Fin (p + 2) → ℕ) → ℕ := fun a => len (h (fun i => a i.succ.succ))
  let Mfn : (Fin (p + 2) → ℕ) → ℕ := fun a => len (a 1)
  have hLfn : InODEAlg O S Lfn := (InODEAlg.comp hh (fun i => .proj i.succ.succ)).len
  have hMfn : InODEAlg O S Mfn := (InODEAlg.proj (O := O) (S := S) 1).len
  let B0 : (Fin (p + 1) → ℕ) → ℕ := fun args =>
    pad (pad (smash 1 (gS args)) (hS args)) (smash (hS args) (args 0))
  have hB0 : InODEAlg O S B0 :=
    inODEAlg_pad (inODEAlg_pad ((InODEAlg.one _).smash hgS) hhS) (hhS.smash (.proj 0))
  have hB0_len : ∀ args,
      len (B0 args) = len (gS args) + 1 + len (hS args) + (len (hS args) * len (args 0) + 1) := by
    intro args
    simp only [B0, pad_eq_mul, smash_one_left, len_smash]
    rw [← pow_add, ← pow_add, len_two_pow]
    omega
  let B0' : (Fin (p + 2) → ℕ) → ℕ := fun a => B0 (fun i => a i.succ)
  have hB0' : InODEAlg O S B0' := InODEAlg.comp hB0 (fun i => .proj i.succ)
  have hLpos : ∀ a, 0 < Lfn a := fun a =>
    len_pos_of_ne_zero (by have := hf.1 (fun i => a i.succ.succ); omega)
  have hLle : ∀ a, Lfn a ≤ len (B0' a) := fun a => by
    have := hB0_len (fun i => a i.succ); simp only [B0', Lfn, hS] at this ⊢; omega
  have hMle : ∀ a, Mfn a ≤ len (B0' a) := fun a => by
    have h1 := hB0_len (fun i => a i.succ)
    have h2 : Mfn a ≤ Lfn a * Mfn a := Nat.le_mul_of_pos_left _ (hLpos a)
    have ha1 : (fun i : Fin (p + 1) => a i.succ) 0 = a 1 := rfl
    simp only [B0', Lfn, Mfn, hS, ha1] at h1 h2 ⊢; omega
  have hLM : InODEAlg O S (fun a => Lfn a * Mfn a) :=
    inODEAlg_mul_le_len hLfn hMfn hB0' hLle hMle
  -- Truncate `r = a 0` to `min (a 0) (len (B0' a) - 1)` so `< len (B0' a)` holds unconditionally!
  let rClamp : (Fin (p + 2) → ℕ) → ℕ := fun a =>
    if a 0 < len (B0' a) then a 0 else 0
  have hrClamp : InODEAlg O S rClamp := by
    have h := InODEAlg.cond (InODEAlg.ltInd (.proj 0) hB0'.len) (.proj 0) (.zero _)
    convert h using 1; funext a; simp only [rClamp]; split_ifs <;> simp_all
  have hrLt : ∀ a, rClamp a < len (B0' a) := fun a => by
    simp only [rClamp]; split_ifs with h
    · exact h
    · have := hB0_len (fun i => a i.succ); simp only [B0'] at this ⊢; omega
  have hQ : InODEAlg O S (fun a => rClamp a / Lfn a) :=
    inODEAlg_div_lt_len hrClamp hLfn hB0' hrLt hLpos hLle
  have hR : InODEAlg O S (fun a => rClamp a % Lfn a) :=
    inODEAlg_mod_lt_len hrClamp hLfn hB0' hrLt hLpos hLle
  let uFn : (Fin (p + 2) → ℕ) → ℕ := fun a => Mfn a - 1 - rClamp a / Lfn a
  have huFn : InODEAlg O S uFn := (hMfn.sub (.one _)).sub hQ
  -- `alpha (uFn a)` via `inODEAlg_alpha_bounded` (since `uFn a ≤ Mfn a ≤ len (B0' a)`).
  have hAlphaU : InODEAlg O S (fun a => alpha (min (uFn a) (len (B0' a)))) :=
    inODEAlg_alpha_bounded huFn hB0'
  have hh'Alpha : InODEAlg O S (fun a : Fin (p + 2) → ℕ =>
      h' (consArg (alpha (min (uFn a) (len (B0' a)))) (fun i => a i.succ.succ))) := by
    have hc := InODEAlg.comp hh'
      (hs := fun j : Fin (p + 1) =>
        Fin.cases (fun a : Fin (p + 2) → ℕ => alpha (min (uFn a) (len (B0' a))))
          (fun i a => a i.succ.succ) j)
      (fun j => Fin.cases hAlphaU (fun i => .proj i.succ.succ) j)
    convert hc using 1
    funext a; congr 1; funext j; refine Fin.cases rfl (fun _ => rfl) j
  let P : (Fin (p + 2) → ℕ) → ℕ := fun a =>
    if Lfn a * Mfn a ≤ a 0 then bit (a 0 - Lfn a * Mfn a) (g (fun i => a i.succ.succ))
    else bit (rClamp a % Lfn a)
      (h' (consArg (alpha (min (uFn a) (len (B0' a)))) (fun i => a i.succ.succ)))
  have hP : InODEAlg O S P := by
    have h := InODEAlg.cond (InODEAlg.leInd hLM (.proj 0))
      (((InODEAlg.proj (O := O) (S := S) 0).sub hLM).bit
        (InODEAlg.comp hg (fun i => .proj i.succ.succ)))
      (hR.bit hh'Alpha)
    convert h using 1; funext a; simp only [P]; split_ifs <;> simp_all
  -- Helper: testBit of `isLengthODEUp_closed_form`.
  have hUp_lt : ∀ (L M : ℕ) (hL : 0 < L) (b : ℕ → ℕ) (hb : ∀ u < M, b u < 2 ^ L),
      ∑ u ∈ Finset.range M, 2 ^ (L * (M - 1 - u)) * b u < 2 ^ (L * M) := by
    intro L M hL b hb
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, Nat.mul_succ, pow_add]
      have h1 : ∑ u ∈ Finset.range M, 2 ^ (L * (M + 1 - 1 - u)) * b u =
          2 ^ L * ∑ u ∈ Finset.range M, 2 ^ (L * (M - 1 - u)) * b u := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u hu => ?_
        have hu' := Finset.mem_range.mp hu
        have he : L + L * (M - 1 - u) = L * (M + 1 - 1 - u) := by
          have : M + 1 - 1 - u = (M - 1 - u) + 1 := by omega
          rw [this, Nat.mul_succ, add_comm]
        rw [← mul_assoc, ← pow_add, he]
      rw [h1, show M + 1 - 1 - M = 0 by omega, mul_zero, pow_zero, one_mul]
      have hih := ih (fun u hu => hb u (Nat.lt_succ_of_lt hu))
      have hlast := hb M (Nat.lt_succ_self M)
      rw [mul_comm (2 ^ (L * M)) (2 ^ L)]
      nlinarith
  have hUp_bit : ∀ (L M : ℕ) (hL : 0 < L) (b : ℕ → ℕ) (hb : ∀ u < M, b u < 2 ^ L) (r : ℕ),
      r < L * M →
      (∑ u ∈ Finset.range M, 2 ^ (L * (M - 1 - u)) * b u).testBit r =
        (b (M - 1 - r / L)).testBit (r % L) := by
    intro L M hL b hb
    induction M with
    | zero => intro r hr; simp at hr
    | succ M ih =>
      intro r hr
      rw [Finset.sum_range_succ, show M + 1 - 1 - M = 0 by omega, mul_zero, pow_zero, one_mul]
      have h1 : ∑ u ∈ Finset.range M, 2 ^ (L * (M + 1 - 1 - u)) * b u =
          2 ^ L * ∑ u ∈ Finset.range M, 2 ^ (L * (M - 1 - u)) * b u := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u hu => ?_
        have hu' := Finset.mem_range.mp hu
        have he : L + L * (M - 1 - u) = L * (M + 1 - 1 - u) := by
          have : M + 1 - 1 - u = (M - 1 - u) + 1 := by omega
          rw [this, Nat.mul_succ, add_comm]
        rw [← mul_assoc, ← pow_add, he]
      rw [h1, add_comm]
      have hlast := hb M (Nat.lt_succ_self M)
      by_cases hrL : r < L
      · rw [testBit_add_two_pow_mul_of_lt hrL, Nat.div_eq_of_lt hrL, Nat.mod_eq_of_lt hrL,
          Nat.add_sub_cancel, Nat.sub_zero]
      · have hge : L ≤ r := not_lt.mp hrL
        have hpow : 2 ^ r = 2 ^ L * 2 ^ (r - L) := by rw [← pow_add, Nat.add_sub_of_le hge]
        have hdiv : (b M + 2 ^ L * ∑ u ∈ Finset.range M, 2 ^ (L * (M - 1 - u)) * b u) / 2 ^ L =
            ∑ u ∈ Finset.range M, 2 ^ (L * (M - 1 - u)) * b u := by
          rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos L), Nat.div_eq_of_lt hlast, zero_add]
        have htb : (b M + 2 ^ L * ∑ u ∈ Finset.range M, 2 ^ (L * (M - 1 - u)) * b u).testBit r =
            (∑ u ∈ Finset.range M, 2 ^ (L * (M - 1 - u)) * b u).testBit (r - L) := by
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hpow,
            ← Nat.div_div_eq_div_mul, hdiv]
        rw [htb, ih (fun u hu => hb u (Nat.lt_succ_of_lt hu)) (r -
          L) (by rw [Nat.mul_succ] at hr; omega)]
        have hq : r / L = (r - L) / L + 1 := by
          have h1 : (r - L + L) / L = (r - L) / L + 1 := by rw [Nat.add_div_right _ hL]
          rwa [Nat.sub_add_cancel hge] at h1
        have hrem : (r - L) % L = r % L := by
          have h1 : (r - L + L) % L = (r - L) % L := Nat.add_mod_right _ _
          rw [Nat.sub_add_cancel hge] at h1; exact h1.symm
        have hqlt : (r - L) / L < M := Nat.div_lt_of_lt_mul (by rw [Nat.mul_succ] at hr; omega)
        rw [hq, hrem]; congr 2; omega
  refine inODEAlg_bitBuild hB0 hP (fun args => ?_) (fun args r hr => ?_)
  · have hargs : args = consArg (args 0) (fun i => args i.succ) := by
      funext j; refine Fin.cases rfl (fun _ => rfl) j
    rw [hargs, isLengthODEUp_closed_form hf, ← hargs]
    set L := len (h (fun i => args i.succ))
    set M := len (args 0)
    have hLpos' : 0 < L := len_pos_of_ne_zero (by have := hf.1 (fun i => args i.succ); omega)
    have hb : ∀ u < M, h' (consArg (alpha u) (fun i => args i.succ)) < 2 ^ L := fun u _ =>
      len_le_iff_lt_two_pow.mp (hf.2.1 _ _)
    have hlow := hUp_lt L M hLpos' (fun u => h' (consArg (alpha u) (fun i => args i.succ))) hb
    have hglt : g (fun i => args i.succ) + 1 ≤ 2 ^ len (g (fun i => args i.succ)) :=
      lt_two_pow_len _
    have htot : 2 ^ (L * M) * g (fun i => args i.succ) +
        ∑ u ∈ Finset.range M, 2 ^ (L * (M - 1 -
          u)) * h' (consArg (alpha u) (fun i => args i.succ)) <
        2 ^ (L * M + len (g (fun i => args i.succ))) := by
      rw [pow_add]
      have : 2 ^ (L * M) * (g (fun i => args i.succ) + 1) ≤
          2 ^ (L * M) * 2 ^ len (g (fun i => args i.succ)) := Nat.mul_le_mul_left _ hglt
      linarith
    have hexp : L * M + len (g (fun i => args i.succ)) ≤ len (B0 args) := by
      have := hB0_len args; simp only [gS, hS] at this; dsimp only [L, M]; omega
    exact htot.trans_le (Nat.pow_le_pow_right (by omega) hexp)
  · have hargs : args = consArg (args 0) (fun i => args i.succ) := by
      funext j; refine Fin.cases rfl (fun _ => rfl) j
    rw [hargs, isLengthODEUp_closed_form hf, ← hargs]
    set L := len (h (fun i => args i.succ))
    set M := len (args 0)
    have hLpos' : 0 < L := len_pos_of_ne_zero (by have := hf.1 (fun i => args i.succ); omega)
    have hb : ∀ u < M, h' (consArg (alpha u) (fun i => args i.succ)) < 2 ^ L := fun u _ =>
      len_le_iff_lt_two_pow.mp (hf.2.1 _ _)
    have hlow := hUp_lt L M hLpos' (fun u => h' (consArg (alpha u) (fun i => args i.succ))) hb
    simp only [P, Lfn, Mfn, rClamp, uFn, B0', consArg_eq_finCons, Fin.cons_zero, Fin.cons_one,
      Fin.cons_succ]
    rw [ite_eq_left hr]
    change _ = decide ((if L * M ≤ r then bit (r - L * M) (g fun i => args i.succ)
      else bit (r % L) (h' (Fin.cons (alpha (min (M - 1 - r / L) (len (B0 args))))
        fun i => args i.succ))) ≠ 0)
    have hbool : ∀ b : Bool, b = decide (b.toNat ≠ 0) := fun b => by cases b <;> decide
    by_cases hle : L * M ≤ r
    · rw [ite_eq_left hle]
      have hpow : 2 ^ r = 2 ^ (L * M) * 2 ^ (r - L * M) := by
        rw [← pow_add, Nat.add_sub_of_le hle]
      have hdiv : (2 ^ (L * M) * g (fun i => args i.succ) +
          ∑ u ∈ Finset.range M, 2 ^ (L * (M - 1 -
            u)) * h' (consArg (alpha u) (fun i => args i.succ))) /
          2 ^ (L * M) = g (fun i => args i.succ) := by
        rw [add_comm, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hlow, zero_add]
      rw [Nat.testBit_eq_decide_div_mod_eq, hpow, ← Nat.div_div_eq_div_mul, hdiv,
        ← Nat.testBit_eq_decide_div_mod_eq]
      simp only [bit]
      exact hbool _
    · rw [ite_eq_right hle]
      have hlt : r < L * M := not_le.mp hle
      rw [add_comm, testBit_add_two_pow_mul_of_lt hlt, hUp_bit L M hLpos' _ hb r hlt]
      have hule : M - 1 - r / L ≤ len (B0 args) := by
        have h1 := hMle (consArg r args)
        change M ≤ len (B0 args) at h1
        exact ((Nat.sub_le _ _).trans (Nat.sub_le _ _)).trans h1
      rw [min_eq_left hule]
      simp only [bit]
      exact hbool _

end Papers.arxiv_2605_23805
