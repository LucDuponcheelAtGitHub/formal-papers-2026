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
public import Papers.arxiv_2605_23805.CircuitClosures
public import Papers.arxiv_2605_23805.Defs
public import Papers.arxiv_2605_23805.ThresholdClosures
public import Papers.arxiv_2605_23805.UniformCircuits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Discrete ODE Characterizations of `FAC⁰`, `FAC⁰[n]`, `FACC⁰`, and `FTC⁰` (`arXiv:2605.23805`)

This module completes Section 2.2 and Section 3 of `arXiv:2605.23805`, proving the exact
characterizations of `FAC⁰`, `FAC⁰[2]`, `FAC⁰[3]`, `FAC⁰[n]`, `FACC⁰`, and `FTC⁰` by discrete
length-ODE function algebras, the equivalence of `1`-`BRN` and `ℓ-2ODE`, direct algebraic inclusion
`InAlgNODE n ⊆ InAlg0ODE`, and non-uniform layered circuit simulation with circuit-description
oracles.

## Main definitions

* `InAlg1BRN`: function algebra `[ℬ₀; ∘, ℓ-ODE₁, 1-BRN]` (`ArXiv_ICALP.tex:1219`).
* `NonUnifLayeredCircuit`, `circOracle`: non-uniform constant-depth polynomial-size layered
  circuits over `{¬, ∧, ∨, MOD_n}` and their description oracles (`ArXiv_ICALP.tex:1303, 1526`).

## Main results

* `inFAC0_iff_inACDL`: `FAC⁰ = ACDL` (`ArXiv_ICALP.tex:682`).
* `prop_ODEup`: `FAC⁰` is closed under `ℓ-ODE₂↑` (`ArXiv_ICALP.tex:790`).
* `theorem_ACCt`: `FAC⁰[2] = [ℬ₀; ∘, ℓ-ODE₁, ℓ-2ODE]` (Theorem `theorem:ACCt`).
* `remark_2ODEvs1BRN`: `[ℬ₀; ∘, ℓ-ODE₁, 1-BRN] = [ℬ₀; ∘, ℓ-ODE₁, ℓ-2ODE]`.
* `lemma_3ODE`: `FAC⁰[3] = [ℬ₀; ∘, ℓ-ODE₁, ℓ-3ODE]` (Lemma `lemma:3ODE`).
* `th_FACCn`: `FAC⁰[n] = [ℬ₀; ∘, ℓ-ODE₁, ℓ-nODE]` for all `n > 1` (Theorem `th:FACCn`).
* `cor_nODE`, `cor_nonstrict`: `FAC⁰[n]` characterizations via `ℓ-nODE*` and non-strict `ℓ-nODE`.
* `th_TC`, `cor_TC_gen`: `FTC⁰ = [ℬ₀; ∘, ℓ-ODE₁, ℓ-0ODE] = [ℬ₀; ∘, ℓ-ODE₁, gen. ℓ-0ODE]`.
* `prop_nODEzODE`, `cor_TC`: direct algebraic inclusion `InAlgNODE n ⊆ InAlg0ODE` and
  `FACC⁰ ⊆ FTC⁰`.
* `prop_nonUnif`, `lemma_3nonUnif`: non-uniform circuit simulation in
  `[ℬ₀, circ_C; ∘, ℓ-ODE₁, ℓ-nODE]`.
-/

public section

namespace Papers.arxiv_2605_23805

open Cslib Cslib.Circuits.Boolean Cslib.Logic.FO.Ordered

/-! ### Base-`N` digit decoding and master circuit simulation in `InODEAlg` -/

/-- `i`-th base-`N` digit (most significant first, matching `lexRank`) of `idx < N ^ k`. -/
def digitBaseN (k N idx : ℕ) (i : Fin k) : ℕ :=
  (idx / N ^ i.rev.val) % N

private theorem digitBaseN_lt {k N : ℕ} (hN : 0 < N) (idx : ℕ) (i : Fin k) :
    digitBaseN k N idx i < N :=
  Nat.mod_lt _ hN

private theorem lexRank_digitBaseN {k N : ℕ} (hN : 0 < N) {idx : ℕ} (hidx : idx < N ^ k) :
    lexRank (fun i : Fin k => (⟨digitBaseN k N idx i, digitBaseN_lt hN idx i⟩ : Fin N)) = idx := by
  induction k generalizing idx with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff] at hidx
    rw [lexRank_apply, hidx]; simp
  | succ k ih =>
    rw [lexRank_apply, Fin.sum_univ_castSucc]
    have hdiv_lt : idx / N < N ^ k := by
      rw [Nat.div_lt_iff_lt_mul hN, ← pow_succ]; exact hidx
    have hinit : ∑ i : Fin k, digitBaseN (k + 1) N idx i.castSucc *
        N ^ (i.castSucc : Fin (k + 1)).rev.val = (idx / N) * N := by
      have h1 : ∀ i : Fin k,
          digitBaseN (k + 1) N idx i.castSucc * N ^ (i.castSucc : Fin (k + 1)).rev.val =
          (digitBaseN k N (idx / N) i * N ^ i.rev.val) * N := fun i => by
        have hrev : (i.castSucc : Fin (k + 1)).rev.val = i.rev.val + 1 := by
          simp only [Fin.val_rev, Fin.val_castSucc]; omega
        simp only [digitBaseN, hrev, pow_succ, Nat.div_div_eq_div_mul, mul_comm N (N ^ i.rev.val)]
        ring
      rw [Finset.sum_congr rfl (fun i _ => h1 i), ← Finset.sum_mul]
      have hih := ih hdiv_lt
      rw [lexRank_apply] at hih
      rw [hih]
    rw [hinit]
    simp only [digitBaseN, Fin.rev_last, Fin.val_zero, pow_zero, Nat.div_one, mul_one]
    have := Nat.div_add_mod idx N
    linarith

theorem pow_const_inODEAlg {O : ∀ p, Set ((Fin p → ℕ) → ℕ)} {S : ExtraSchema}
    {p : ℕ} (e : ℕ) {f B : (Fin p → ℕ) → ℕ}
    (hf : InODEAlg O S f) (hB : InODEAlg O S B)
    (hfb : ∀ y, f y ≤ len (B y))
    (hpow : ∀ y, (f y) ^ e ≤ len (B y)) :
    InODEAlg O S (fun y => (f y) ^ e) := by
  induction e with
  | zero => simpa using InODEAlg.one p
  | succ e ih =>
    rcases e with _ | e
    · simpa using hf
    · have hpe : ∀ y, (f y) ^ (e + 1) ≤ len (B y) := fun y => by
        by_cases hf0 : f y = 0
        · simp [hf0]
        · have h1 : (f y) ^ (e + 1) ≤ (f y) ^ (e + 2) := by
            rw [pow_succ]; exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hf0)
          exact h1.trans (hpow y)
      have hmul := inODEAlg_mul_le_len (ih hpe) hf hB hpe hfb
      convert hmul using 1
      funext y; rw [pow_succ]

/-- The `ExtraSchema` matching each `GateBasis`. -/
def basisSchema : GateBasis → ExtraSchema
  | .ac0 => .none
  | .ac0Mod n => .nODE n
  | .tc0 => .zeroODE

/-- Validity predicate on `GateBasis` (`1 < n` for `.ac0Mod n`). -/
def GateBasis.Valid : GateBasis → Prop
  | .ac0 => True
  | .ac0Mod n => 1 < n
  | .tc0 => True

/-- Pack `(Z, x, u)` into a single `Fin (1 + p + r) → ℕ` argument vector. -/
@[expose] def packArgs {p r : ℕ} (Z : ℕ) (x : Fin p → ℕ) (u : Fin r → ℕ) : Fin (1 + p + r) → ℕ :=
  fun idx =>
    if h0 : idx.val = 0 then Z
    else if hp : idx.val < 1 + p then x ⟨idx.val - 1, by omega⟩
    else u ⟨idx.val - (1 + p), by omega⟩

/-- Shared lexicographic step-function gadget for `modN` and `maj` gates: given a `{0, 1}`-valued
evaluator `F ∈ InODEAlg noOracles S`, constructs `Fstep ∈ InODEAlg noOracles S` whose prefix sum
over `len (smashPow k Z)` equals the Hamming weight over all `k`-tuples in `Fin (len Z)`. -/
private theorem evalUniformGateExpr_lexStep {S : ExtraSchema} {p r k : ℕ}
    {F : (Fin (1 + p + (r + k)) → ℕ) → ℕ}
    (hF : InODEAlg noOracles S F) (hF1 : ∀ args, F args ≤ 1) :
    ∃ Fstep : (Fin ((1 + p + r) + 1) → ℕ) → ℕ,
      InODEAlg noOracles S Fstep ∧
      (∀ args, Fstep args ≤ 1) ∧
      ∀ (Z : ℕ) (hZ : 2 ≤ len Z) (x : Fin p → ℕ) (u : Fin r → Fin (len Z))
        (g : (Fin (r + k) → Fin (len Z)) → Bool),
        (∀ v : Fin (r + k) → Fin (len Z),
          F (packArgs Z x (fun i => (v i).val)) = (g v).toNat) →
        let _ : Fact (2 ≤ len Z) := ⟨hZ⟩
        ∑ t ∈ Finset.range (len (smashPow k Z)),
          Fstep (consArg (alpha t) (packArgs Z x (fun i => (u i).val))) =
          BitString.weight (fun idx : Fin ((len Z) ^ k) =>
            g (Fin.append u (lexEquiv.symm idx))) := by
  have hp0 : InODEAlg noOracles S (fun args : Fin ((1 + p + r) + 1) → ℕ => args 0) := .proj 0
  have hp1 : InODEAlg noOracles S (fun args : Fin ((1 + p + r) + 1) → ℕ => args 1) := .proj 1
  let Bstep : (Fin ((1 + p + r) + 1) → ℕ) → ℕ := fun args => smash 1 (smashPow (k + 1) (args 1))
  have hBstep : InODEAlg noOracles S Bstep := (InODEAlg.one _).smash (hp1.smashPow (k + 1))
  have hBlen : ∀ args, (len (args 1)) ^ (k + 1) < len (Bstep args) := fun args => by
    have h1 := pow_len_lt_len_smashPow (k + 1) (args 1)
    simp only [Bstep, len_smash, len_one, one_mul]; omega
  let Nsafe : (Fin ((1 + p + r) + 1) → ℕ) → ℕ := fun args =>
    if len (args 1) = 0 then 1 else len (args 1)
  have hNsafe : InODEAlg noOracles S Nsafe := by
    have hc := InODEAlg.cond (InODEAlg.eqInd hp1.len (.zero _)) (.one _) hp1.len
    convert hc using 1
    funext y; by_cases h : len (y 1) = 0 <;> simp [Nsafe, h]
  have hNpos : ∀ args, 0 < Nsafe args := fun args => by
    simp only [Nsafe]; split_ifs with h <;> omega
  have hNle : ∀ args, Nsafe args ≤ len (Bstep args) := fun args => by
    have h1 := hBlen args
    simp only [Nsafe]; split_ifs with h
    · omega
    · have hle : len (args 1) ≤ (len (args 1)) ^ (k + 1) := Nat.le_self_pow (Nat.succ_ne_zero k) _
      omega
  have hNpow_le : ∀ (j : ℕ), j ≤ k → ∀ args, (Nsafe args) ^ j ≤ len (Bstep args) :=
    fun j hj args => by
    have h1 := hBlen args
    simp only [Nsafe]; split_ifs with h
    · simp; omega
    · have hpos : 1 ≤ len (args 1) := Nat.pos_of_ne_zero h
      have hle : (len (args 1)) ^ j ≤ (len (args 1)) ^ (k + 1) :=
        Nat.pow_le_pow_right hpos (by omega)
      omega
  have hNk : InODEAlg noOracles S (fun args => (Nsafe args) ^ k) :=
    pow_const_inODEAlg k hNsafe hBstep hNle (hNpow_le k le_rfl)
  let idxSafe : (Fin ((1 + p + r) + 1) → ℕ) → ℕ := fun args =>
    if len (args 0) < (Nsafe args) ^ k then len (args 0) else 0
  have hidxSafe : InODEAlg noOracles S idxSafe := by
    have hc := InODEAlg.cond (InODEAlg.ltInd hp0.len hNk) hp0.len (.zero _)
    convert hc using 1
    funext y; by_cases h : len (y 0) < (Nsafe y) ^ k <;> simp [idxSafe, h]
  have hidxLt : ∀ args, idxSafe args < len (Bstep args) := fun args => by
    have h1 := hBlen args
    simp only [idxSafe]; split_ifs with h
    · have := hNpow_le k le_rfl args; omega
    · omega
  have hDigit : ∀ i : Fin k,
      InODEAlg noOracles S (fun args => digitBaseN k (Nsafe args) (idxSafe args) i) :=
    fun i => by
      have hpow_i : InODEAlg noOracles S (fun args => (Nsafe args) ^ i.rev.val) :=
        pow_const_inODEAlg i.rev.val hNsafe hBstep hNle
          (hNpow_le i.rev.val (Nat.le_of_lt i.rev.isLt))
      have hdiv := inODEAlg_div_lt_len hidxSafe hpow_i hBstep hidxLt
        (fun args => Nat.pow_pos (hNpos args)) (hNpow_le i.rev.val (Nat.le_of_lt i.rev.isLt))
      exact inODEAlg_mod_lt_len hdiv hNsafe hBstep
        (fun args => (Nat.div_le_self _ _).trans_lt (hidxLt args)) hNpos hNle
  let Fstep : (Fin ((1 + p + r) + 1) → ℕ) → ℕ := fun args =>
    if len (args 0) < (Nsafe args) ^ k then
      F (fun idx : Fin (1 + p + (r + k)) =>
        if hlo : idx.val < 1 + p + r then args ⟨idx.val + 1, by omega⟩
        else digitBaseN k (Nsafe args) (idxSafe args) ⟨idx.val - (1 + p + r), by omega⟩)
    else 0
  have hFstep : InODEAlg noOracles S Fstep := by
    have hFc : InODEAlg noOracles S (fun args : Fin ((1 + p + r) + 1) → ℕ =>
        F (fun idx : Fin (1 + p + (r + k)) =>
          if hlo : idx.val < 1 + p + r then args ⟨idx.val + 1, by omega⟩
          else digitBaseN k (Nsafe args) (idxSafe args) ⟨idx.val - (1 + p + r), by omega⟩)) := by
      have hc := InODEAlg.comp hF
        (hs := fun idx : Fin (1 + p + (r + k)) =>
          if hlo : idx.val < 1 + p + r then (fun a : Fin ((1 + p + r) + 1) → ℕ =>
            a ⟨idx.val + 1, by omega⟩)
          else (fun a => digitBaseN k (Nsafe a) (idxSafe a) ⟨idx.val - (1 + p + r), by omega⟩))
        (fun idx => by
          split_ifs with hlo
          · exact .proj _
          · exact hDigit _)
      convert hc using 1
      funext args; congr 1; funext idx; split_ifs <;> rfl
    have hc := InODEAlg.cond (InODEAlg.ltInd hp0.len hNk) hFc (.zero _)
    convert hc using 1
    funext y; by_cases h : len (y 0) < (Nsafe y) ^ k <;> simp [Fstep, h]
  have hFstep1 : ∀ args, Fstep args ≤ 1 := fun args => by
    simp only [Fstep]; split_ifs
    · exact hF1 _
    · omega
  refine ⟨Fstep, hFstep, hFstep1, fun Z hZ x u g hg => ?_⟩
  let _ : Fact (2 ≤ len Z) := ⟨hZ⟩
  have hLgt : (len Z) ^ k < len (smashPow k Z) := pow_len_lt_len_smashPow k Z
  have hcons1 : ∀ a, consArg a (packArgs Z x (fun i => (u i).val)) 1 = Z := fun a => by
    have h1 : (1 : Fin ((1 + p + r) + 1)) = (0 : Fin (1 + p + r)).succ := by
      ext; simp [Nat.mod_eq_of_lt (show 1 < (1 + p + r) + 1 by omega)]
    rw [h1, consArg_eq_finCons, Fin.cons_succ]
    simp [packArgs]
  have htrunc : ∑ t ∈ Finset.range (len (smashPow k Z)),
      Fstep (consArg (alpha t) (packArgs Z x (fun i => (u i).val))) =
      ∑ t ∈ Finset.range ((len Z) ^ k),
        Fstep (consArg (alpha t) (packArgs Z x (fun i => (u i).val))) := by
    refine (Finset.sum_subset (Finset.range_mono hLgt.le) fun t _ ht => ?_).symm
    have hge : (len Z) ^ k ≤ t := not_lt.mp (by simpa [Finset.mem_range] using ht)
    simp [Fstep, Nsafe, hcons1, consArg_eq_finCons, len_alpha, show len Z ≠
      0 by omega, not_lt.mpr hge]
  rw [htrunc, BitString.weight_eq_sum_toNat, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun idx _ => ?_
  have hNne : len Z ≠ 0 := by omega
  have hNs : Nsafe (consArg (alpha idx.val) (packArgs Z x (fun i => (u i).val))) = len Z := by
    simp [Nsafe, hcons1, hNne]
  have hid : idxSafe (consArg (alpha idx.val) (packArgs Z x (fun i => (u i).val))) = idx.val := by
    simp [idxSafe, hNs, consArg_eq_finCons, len_alpha, idx.isLt]
  have hdigits : (fun i : Fin k => (⟨digitBaseN k (len Z) idx.val i,
      digitBaseN_lt (by omega) idx.val i⟩ : Fin (len Z))) = lexEquiv.symm idx := by
    apply lexEquiv.injective; rw [Equiv.apply_symm_apply]; ext
    exact lexRank_digitBaseN (by omega) idx.isLt
  have hargEq : (fun j : Fin (1 + p + (r + k)) =>
      if hlo : j.val < 1 + p + r then
        consArg (alpha idx.val) (packArgs Z x (fun i => (u i).val)) ⟨j.val + 1, by omega⟩
      else digitBaseN k (len Z) idx.val ⟨j.val - (1 + p + r), by omega⟩) =
      packArgs Z x (fun i => (Fin.append u (lexEquiv.symm idx) i).val) := by
    funext j
    by_cases hlo : j.val < 1 + p + r
    · rw [dite_eq_left hlo]
      have hsucc : (⟨j.val + 1, by omega⟩ : Fin ((1 + p + r) + 1)) =
          (⟨j.val, by omega⟩ : Fin (1 + p + r)).succ := by ext; simp
      rw [hsucc, consArg_eq_finCons, Fin.cons_succ]
      simp only [packArgs]
      by_cases h0 : j.val = 0
      · simp [h0]
      · rw [dite_eq_right h0, dite_eq_right h0]
        by_cases hp : j.val < 1 + p
        · simp [hp]
        · rw [dite_eq_right hp, dite_eq_right hp]
          have hlt : j.val - (1 + p) < r := by omega
          have hca : (⟨j.val - (1 + p), by omega⟩ : Fin (r + k)) =
              Fin.castAdd k ⟨j.val - (1 + p), hlt⟩ := by ext; simp
          rw [hca, Fin.append_left]
    · rw [dite_eq_right hlo]
      simp only [packArgs, show j.val ≠ 0 by omega, show ¬(j.val < 1 + p) by omega, ↓reduceDIte]
      have hna : (⟨j.val - (1 + p), by omega⟩ : Fin (r + k)) =
          Fin.natAdd r ⟨j.val - (1 + p + r), by omega⟩ := by ext; simp; omega
      rw [hna, Fin.append_right, ← hdigits]
  simp only [Fstep, consArg_eq_finCons, Fin.cons_zero, len_alpha, hNs, hid, idx.isLt, ↓reduceIte]
  rw [hargEq, hg (Fin.append u (lexEquiv.symm idx))]

/-- Compose an `(p + 1)`-ary algebra function with `(g y, y)`. -/
private theorem InODEAlg.comp_consArg {O} {S : ExtraSchema} {p : ℕ}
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

/-- Helper for the `modN` case of `evalUniformGateExpr_inODEAlg`. -/
private theorem evalUniformGateExpr_modN_step {B : GateBasis} {p n r k : ℕ}
    (hBeq : B = .ac0Mod n) (hB : B.Valid) (e : UniformGateExpr B p (r + k))
    {F : (Fin (1 + p + (r + k)) → ℕ) → ℕ}
    (hF : InODEAlg noOracles (basisSchema B) F) (hF1 : ∀ args, F args ≤ 1)
    (hev : ∀ (Z : ℕ) (hZ : 2 ≤ len Z) (x : Fin p → ℕ) (u : Fin (r + k) → Fin (len Z)),
      (∀ j, x j < 2 ^ len Z) → let _ : Fact (2 ≤ len Z) := ⟨hZ⟩
      F (packArgs Z x (fun i => (u i).val)) =
        (e.eval (len Z) (fun j b => (x j).testBit b.val) u).toNat) :
    ∃ G : (Fin (1 + p + r) → ℕ) → ℕ,
      InODEAlg noOracles (basisSchema B) G ∧
      (∀ args, G args ≤ 1) ∧
      ∀ (Z : ℕ) (hZ : 2 ≤ len Z) (x : Fin p → ℕ) (u : Fin r → Fin (len Z)),
        (∀ j, x j < 2 ^ len Z) → let _ : Fact (2 ≤ len Z) := ⟨hZ⟩
        G (packArgs Z x (fun i => (u i).val)) =
          ((UniformGateExpr.modN hBeq e).eval (len Z)
            (fun j b => (x j).testBit b.val) u).toNat := by
  have hBS : basisSchema B = .nODE n := by rw [hBeq]; rfl
  have hn : 1 < n := by rw [hBeq] at hB; exact hB
  obtain ⟨Fstep, hFstep, hFstep1, hSumFn⟩ := evalUniformGateExpr_lexStep hF hF1
  let Lfn : (Fin (1 + p + r) → ℕ) → ℕ := fun y => smashPow k (y 0)
  have hLfn : InODEAlg noOracles (basisSchema B) Lfn := (InODEAlg.proj 0).smashPow k
  let Sfn : (Fin ((1 + p + r) + 1) → ℕ) → ℕ := fun args =>
    (∑ t ∈ Finset.range (len (args 0)), Fstep (consArg (alpha t) (fun i => args i.succ))) % n
  have hS_ode : IsLengthNODE n Sfn (fun _ => 0) Fstep := by
    refine ⟨hn, fun _ => Nat.zero_lt_of_lt hn, hFstep1, fun y => by simp [Sfn, consArg_eq_finCons],
      ?_⟩
    intro x y
    change (Sfn (consArg (x + 1) y) : ℤ) = (Sfn (consArg x y) : ℤ) +
      ((len (x + 1) : ℤ) - (len x : ℤ)) * _
    rw [len_succ_sub_int]
    split_ifs with h
    · rw [one_mul]
      have hlen1 : len (x + 1) = len x + 1 := by
        rw [len_succ_eq_ite, ite_eq_left h]
      have hlt : Sfn (consArg x y) < n := Nat.mod_lt _ (by omega)
      have hmod := nODE_step_eq_mod hn hlt (hFstep1 (consArg x y))
      rw [hmod]
      congr 1
      simp only [Sfn, consArg_eq_finCons, Fin.cons_zero, Fin.cons_succ, hlen1,
        Finset.sum_range_succ,
        Nat.mod_add_mod]
      rw [← h]
    · have hlen1 : len (x + 1) = len x := by
        rw [len_succ_eq_ite, ite_eq_right h]
      simp only [Sfn, consArg_eq_finCons, Fin.cons_zero, Fin.cons_succ, hlen1, zero_mul, add_zero]
  have hS : InODEAlg noOracles (basisSchema B) Sfn := .extraNODE hBS (.zero _) hFstep hS_ode
  let G : (Fin (1 + p + r) → ℕ) → ℕ := fun y => sgNat (Sfn (consArg (Lfn y) y))
  have hG : InODEAlg noOracles (basisSchema B) G := (hS.comp_consArg hLfn).sg
  refine ⟨G, hG, fun _ => sgNat_le_one _, fun Z hZ x u hx => ?_⟩
  let _ : Fact (2 ≤ len Z) := ⟨hZ⟩
  have hSum := hSumFn Z hZ x u (fun v => e.eval (len Z) (fun j b => (x j).testBit b.val) v)
    (fun v => hev Z hZ x v hx)
  have hP0 : packArgs Z x (fun i => (u i).val) 0 = Z := by simp [packArgs]
  dsimp only [G, Sfn, Lfn]
  rw [hP0]
  change sgNat ((∑ t ∈ Finset.range (len (smashPow k Z)),
      Fstep (consArg (alpha t) (packArgs Z x (fun i => (u i).val)))) % n) = _
  rw [hSum]
  let W := BitString.weight (fun idx : Fin ((len Z) ^ k) =>
    e.eval (len Z) (fun j b => (x j).testBit b.val) (Fin.append u (lexEquiv.symm idx)))
  simp only [UniformGateExpr.eval_modN, modGate, sgNat_eq_ite]
  change (if 0 < W % n then 1 else 0) = (!decide (W % n = 0)).toNat
  by_cases h0 : W % n = 0
  · simp [h0]
  · have hpos : 0 < W % n := Nat.pos_of_ne_zero h0
    simp [h0, hpos]

/-- Helper for the `maj` case of `evalUniformGateExpr_inODEAlg`. -/
private theorem evalUniformGateExpr_maj_step {B : GateBasis} {p r k : ℕ}
    (hBeq : B = .tc0) (e : UniformGateExpr B p (r + k))
    {F : (Fin (1 + p + (r + k)) → ℕ) → ℕ}
    (hF : InODEAlg noOracles (basisSchema B) F) (hF1 : ∀ args, F args ≤ 1)
    (hev : ∀ (Z : ℕ) (hZ : 2 ≤ len Z) (x : Fin p → ℕ) (u : Fin (r + k) → Fin (len Z)),
      (∀ j, x j < 2 ^ len Z) → let _ : Fact (2 ≤ len Z) := ⟨hZ⟩
      F (packArgs Z x (fun i => (u i).val)) =
        (e.eval (len Z) (fun j b => (x j).testBit b.val) u).toNat) :
    ∃ G : (Fin (1 + p + r) → ℕ) → ℕ,
      InODEAlg noOracles (basisSchema B) G ∧
      (∀ args, G args ≤ 1) ∧
      ∀ (Z : ℕ) (hZ : 2 ≤ len Z) (x : Fin p → ℕ) (u : Fin r → Fin (len Z)),
        (∀ j, x j < 2 ^ len Z) → let _ : Fact (2 ≤ len Z) := ⟨hZ⟩
        G (packArgs Z x (fun i => (u i).val)) =
          ((UniformGateExpr.maj hBeq e).eval (len Z)
            (fun j b => (x j).testBit b.val) u).toNat := by
  have hBS : basisSchema B = .zeroODE := by rw [hBeq]; rfl
  obtain ⟨Fstep, hFstep, hFstep1, hSumFn⟩ := evalUniformGateExpr_lexStep hF hF1
  let Lfn : (Fin (1 + p + r) → ℕ) → ℕ := fun y => smashPow k (y 0)
  have hLfn : InODEAlg noOracles (basisSchema B) Lfn := (InODEAlg.proj 0).smashPow k
  let Sfn : (Fin ((1 + p + r) + 1) → ℕ) → ℕ := fun args =>
    ∑ t ∈ Finset.range (len (args 0)), Fstep (consArg (alpha t) (fun i => args i.succ))
  have hS_ode : IsLength0ODE Sfn (fun _ => 0) Fstep := by
    refine ⟨fun _ => Nat.zero_le 1, hFstep1, fun y => by simp [Sfn, consArg_eq_finCons], ?_⟩
    intro x y
    change (Sfn (consArg (x + 1) y) : ℤ) = (Sfn (consArg x y) : ℤ) +
      ((len (x + 1) : ℤ) - (len x : ℤ)) * (Fstep (consArg x y) : ℤ)
    rw [len_succ_sub_int]
    split_ifs with h
    · have hlen1 : len (x + 1) = len x + 1 := by
        rw [len_succ_eq_ite, ite_eq_left h]
      simp only [Sfn, consArg_eq_finCons, Fin.cons_zero, Fin.cons_succ, hlen1,
        Finset.sum_range_succ,
        one_mul]
      push_cast; rw [← h]
    · have hlen1 : len (x + 1) = len x := by
        rw [len_succ_eq_ite, ite_eq_right h]
      simp only [Sfn, consArg_eq_finCons, Fin.cons_zero, Fin.cons_succ, hlen1, zero_mul, add_zero]
  have hS : InODEAlg noOracles (basisSchema B) Sfn := .extra0ODE hBS (.zero _) hFstep hS_ode
  let NkY : (Fin (1 + p + r) → ℕ) → ℕ := fun y => (len (y 0)) ^ k
  have hNkY : InODEAlg noOracles (basisSchema B) NkY := by
    let By : (Fin (1 + p + r) → ℕ) → ℕ := fun y => smashPow (k + 1) (y 0)
    have hBy : InODEAlg noOracles (basisSchema B) By := (InODEAlg.proj 0).smashPow (k + 1)
    refine pow_const_inODEAlg k (InODEAlg.proj 0).len hBy (fun y => ?_) (fun y => ?_)
    · have h1 := pow_len_lt_len_smashPow (k + 1) (y 0)
      by_cases h0 : len (y 0) = 0
      · simp [h0]
      · exact (Nat.le_self_pow (Nat.succ_ne_zero k) _).trans h1.le
    · have h1 := pow_len_lt_len_smashPow (k + 1) (y 0)
      by_cases h0 : len (y 0) = 0
      · rcases k with _ | k <;> simp [By, smashPow, h0]
      · exact (Nat.pow_le_pow_right (Nat.pos_of_ne_zero h0) (Nat.le_succ k)).trans h1.le
  have hScomp : InODEAlg noOracles (basisSchema B) (fun y => Sfn (consArg (Lfn y) y)) :=
    hS.comp_consArg hLfn
  let G : (Fin (1 + p + r) → ℕ) → ℕ := fun y =>
    if (NkY y + 1) / 2 ≤ Sfn (consArg (Lfn y) y) then 1 else 0
  have hG : InODEAlg noOracles (basisSchema B) G :=
    InODEAlg.leInd ((hNkY.add (.one _)).div2) hScomp
  refine ⟨G, hG, fun _ => by dsimp only [G]; split_ifs <;> omega, fun Z hZ x u hx => ?_⟩
  let _ : Fact (2 ≤ len Z) := ⟨hZ⟩
  have hSum := hSumFn Z hZ x u (fun v => e.eval (len Z) (fun j b => (x j).testBit b.val) v)
    (fun v => hev Z hZ x v hx)
  have hP0 : packArgs Z x (fun i => (u i).val) 0 = Z := by simp [packArgs]
  simp only [UniformGateExpr.eval_maj, G, Sfn, NkY, Lfn, hP0]
  change (if ((len Z) ^ k + 1) / 2 ≤ ∑ t ∈ Finset.range (len (smashPow k Z)),
      Fstep (consArg (alpha t) (packArgs Z x (fun i => (u i).val))) then 1 else 0) = _
  simp only [hSum, majority, threshold_apply]
  by_cases hge : ((len Z) ^ k + 1) / 2 ≤ BitString.weight (fun idx : Fin ((len Z) ^ k) =>
      e.eval (len Z) (fun j b => (x j).testBit b.val) (Fin.append u (lexEquiv.symm idx))) <;>
    simp [hge]

/-- Every `UniformGateExpr B p r` (for valid `B`) is evaluated inside
`InODEAlg noOracles (basisSchema B)`. -/
theorem evalUniformGateExpr_inODEAlg {B : GateBasis} (hB : B.Valid) {p r : ℕ}
    (e : UniformGateExpr B p r) :
    ∃ F : (Fin (1 + p + r) → ℕ) → ℕ,
      InODEAlg noOracles (basisSchema B) F ∧
      (∀ args, F args ≤ 1) ∧
      ∀ (Z : ℕ) (hZ : 2 ≤ len Z) (x : Fin p → ℕ) (u : Fin r → Fin (len Z)),
        (∀ j, x j < 2 ^ len Z) →
        let _ : Fact (2 ≤ len Z) := ⟨hZ⟩
        F (packArgs Z x (fun i => (u i).val)) =
          (e.eval (len Z) (fun j b => (x j).testBit b.val) u).toNat := by
  revert hB
  induction e with
  | input j =>
    intro _
    refine ⟨fun args => bit (args ⟨1 + p, by omega⟩) (args ⟨1 + j.val, by omega⟩),
      InODEAlg.bit (.proj ⟨1 + p, by omega⟩) (.proj ⟨1 + j.val, by omega⟩),
      fun _ => bit_le_one _ _, fun Z hZ x u _ => ?_⟩
    simp only [UniformGateExpr.eval_input, packArgs, bit]
    have h1 : (1 + p) ≠ 0 := by omega
    have h2 : ¬(1 + p < 1 + p) := lt_irrefl _
    have h3 : (1 + j.val) ≠ 0 := by omega
    have h4 : 1 + j.val < 1 + p := by omega
    simp only [h1, h2, h3, h4, ↓reduceDIte, Nat.sub_self, Nat.add_sub_cancel_left]
    rfl
  | @foConst r φ =>
    intro _
    obtain ⟨F, hF, hev⟩ := foFormula_inACDL φ
    let G : (Fin (1 + p + r) → ℕ) → ℕ := fun args =>
      sgNat (F (consArg (args 0) (fun i => args ⟨1 + p + i.val, by omega⟩)))
    have hG : InODEAlg noOracles (basisSchema B) G := by
      have hc : InACDL (fun args : Fin (1 + p + r) → ℕ =>
          F (consArg (args 0) (fun i => args ⟨1 + p + i.val, by omega⟩))) := by
        have h1 := InODEAlg.comp hF
          (hs := fun idx : Fin (r + 1) => Fin.cases (fun a : Fin (1 + p + r) → ℕ => a 0)
            (fun i a => a ⟨1 + p + i.val, by have := i.isLt; omega⟩) idx)
          (fun idx => Fin.cases (.proj 0)
            (fun i => InODEAlg.proj (p := 1 + p + r) ⟨1 + p + i.val, by have := i.isLt; omega⟩) idx)
        convert h1 using 1
        funext args; congr 1; funext idx; refine Fin.cases rfl (fun _ => rfl) idx
      exact InODEAlg.of_acdl hc.sg
    refine ⟨G, hG, fun _ => sgNat_le_one _, fun Z hZ x u _ => ?_⟩
    let _ : Fact (2 ≤ len Z) := ⟨hZ⟩
    have harg : consArg (packArgs Z x (fun i => (u i).val) 0)
        (fun i => packArgs Z x (fun i => (u i).val) ⟨1 + p + i.val, by omega⟩) =
        consArg Z (fun i => (u i).val) := by
      funext idx; refine Fin.cases (by simp [packArgs]) (fun i => ?_) idx
      simp [packArgs]
    simp only [UniformGateExpr.eval_foConst, G, harg, hev Z hZ u]
    classical
    by_cases hr : foRealize (len Z) φ u <;> simp [hr, sgNat_eq_ite]
  | not e ih =>
    intro hB
    obtain ⟨F, hF, hF1, hev⟩ := ih hB
    refine ⟨fun args => cosgNat (F args), hF.cosg, fun _ => cosgNat_le_one _,
      fun Z hZ x u hx => ?_⟩
    let _ : Fact (2 ≤ len Z) := ⟨hZ⟩
    dsimp only
    rw [hev Z hZ x u hx]
    simp only [UniformGateExpr.eval_not, cosgNat_eq_sub, sgNat_eq_ite]
    cases e.eval (len Z) (fun j b => (x j).testBit b.val) u <;> rfl
  | or2 e₁ e₂ ih₁ ih₂ =>
    intro hB
    obtain ⟨F₁, hF₁, _, hev₁⟩ := ih₁ hB
    obtain ⟨F₂, hF₂, _, hev₂⟩ := ih₂ hB
    refine ⟨fun args => if F₁ args ≠ 0 ∨ F₂ args ≠ 0 then 1 else 0, hF₁.orBool hF₂,
      fun _ => by dsimp only; split_ifs <;> omega, fun Z hZ x u hx => ?_⟩
    let _ : Fact (2 ≤ len Z) := ⟨hZ⟩
    dsimp only
    rw [hev₁ Z hZ x u hx, hev₂ Z hZ x u hx]
    simp only [UniformGateExpr.eval_or2]
    cases e₁.eval (len Z) (fun j b => (x j).testBit b.val) u <;>
      cases e₂.eval (len Z) (fun j b => (x j).testBit b.val) u <;> rfl
  | @and r e ih =>
    intro hB
    obtain ⟨F, hF, _, hev⟩ := ih hB
    let P : (Fin ((1 + p + r) + 1) → ℕ) → ℕ := fun args =>
      F (fun idx : Fin (1 + p + (r + 1)) =>
        if hlast : idx.val = 1 + p + r then args 0
        else args ⟨idx.val + 1, by omega⟩)
    have hP : InODEAlg noOracles (basisSchema B) P := by
      have hc := InODEAlg.comp hF
        (hs := fun idx : Fin (1 + p + (r + 1)) =>
          if hlast : idx.val = 1 + p + r then (fun a : Fin ((1 + p + r) + 1) → ℕ => a 0)
          else (fun a => a ⟨idx.val + 1, by omega⟩))
        (fun idx => by split_ifs <;> exact .proj _)
      convert hc using 1
      funext args; dsimp only [P]; congr 1; funext idx; split_ifs <;> rfl
    have hAll := inODEAlg_forall_lt_len (B := fun a : Fin (1 + p + r) → ℕ => a 0) (.proj 0) hP
    refine ⟨_, hAll, fun _ => by split_ifs <;> omega, fun Z hZ x u hx => ?_⟩
    let _ : Fact (2 ≤ len Z) := ⟨hZ⟩
    have hiff : (∀ a < len Z, P (consArg a (packArgs Z x (fun i => (u i).val))) ≠ 0) ↔
        ∀ a : Fin (len Z), e.eval (len Z) (fun j b => (x j).testBit b.val) (Fin.snoc u a) =
          true := by
      have hPack : ∀ a : Fin (len Z),
          (fun idx : Fin (1 + p + (r + 1)) =>
            if hlast : idx.val = 1 + p + r then consArg a.val (packArgs Z x (fun i => (u i).val)) 0
            else consArg a.val (packArgs Z x (fun i => (u i).val)) ⟨idx.val + 1, by omega⟩) =
          packArgs Z x (fun i => ((Fin.snoc u a : Fin (r + 1) → Fin (len Z)) i).val) := fun a => by
        funext idx
        by_cases hlast : idx.val = 1 + p + r
        · rw [dite_eq_left hlast]
          simp only [packArgs, Fin.cons_zero, hlast, show 1 + p + r ≠ 0 by omega,
            show ¬(1 + p + r < 1 + p) by omega, ↓reduceDIte, Nat.add_sub_cancel_left]
          have hlastFin : (⟨r, by omega⟩ : Fin (r + 1)) = Fin.last r := by ext; rfl
          rw [hlastFin, Fin.snoc_last]
        · rw [dite_eq_right hlast]
          have hsucc : (⟨idx.val + 1, by omega⟩ : Fin ((1 + p + r) + 1)) =
              (⟨idx.val, by omega⟩ : Fin (1 + p + r)).succ := by ext; simp
          rw [hsucc, consArg_eq_finCons, Fin.cons_succ]
          simp only [packArgs]
          by_cases h0 : idx.val = 0
          · simp [h0]
          · rw [dite_eq_right h0, dite_eq_right h0]
            by_cases hp : idx.val < 1 + p
            · simp [hp]
            · rw [dite_eq_right hp, dite_eq_right hp]
              have hlt : idx.val - (1 + p) < r := by omega
              have hsc : (⟨idx.val - (1 + p), by omega⟩ : Fin (r + 1)) =
                  (⟨idx.val - (1 + p), hlt⟩ : Fin r).castSucc := by ext; simp
              rw [hsc, Fin.snoc_castSucc]
      constructor
      · intro hall a
        have ha := hall a.val a.isLt
        simp only [P, hPack a, hev Z hZ x (Fin.snoc u a) hx] at ha
        cases hv : e.eval (len Z) (fun j b => (x j).testBit b.val) (Fin.snoc u a)
        · simp [hv] at ha
        · rfl
      · intro hall a ha
        simp only [P, hPack ⟨a, ha⟩, hev Z hZ x (Fin.snoc u ⟨a, ha⟩) hx, hall ⟨a, ha⟩]; decide
    simp only [UniformGateExpr.eval_and, packArgs, Fin.val_zero, ↓reduceDIte]
    by_cases hall : ∀ a : Fin (len Z),
        e.eval (len Z) (fun j b => (x j).testBit b.val) (Fin.snoc u a) = true
    · rw [ite_eq_left (hiff.mpr hall), decide_eq_true hall]; rfl
    · rw [ite_eq_right (mt hiff.mp hall), decide_eq_false hall]; rfl
  | @or r e ih =>
    intro hB
    obtain ⟨F, hF, _, hev⟩ := ih hB
    let P : (Fin ((1 + p + r) + 1) → ℕ) → ℕ := fun args =>
      F (fun idx : Fin (1 + p + (r + 1)) =>
        if hlast : idx.val = 1 + p + r then args 0
        else args ⟨idx.val + 1, by omega⟩)
    have hP : InODEAlg noOracles (basisSchema B) P := by
      have hc := InODEAlg.comp hF
        (hs := fun idx : Fin (1 + p + (r + 1)) =>
          if hlast : idx.val = 1 + p + r then (fun a : Fin ((1 + p + r) + 1) → ℕ => a 0)
          else (fun a => a ⟨idx.val + 1, by omega⟩))
        (fun idx => by split_ifs <;> exact .proj _)
      convert hc using 1
      funext args; dsimp only [P]; congr 1; funext idx; split_ifs <;> rfl
    have hEx := inODEAlg_exists_lt_len (B := fun a : Fin (1 + p + r) → ℕ => a 0) (.proj 0) hP
    refine ⟨_, hEx, fun _ => by split_ifs <;> omega, fun Z hZ x u hx => ?_⟩
    let _ : Fact (2 ≤ len Z) := ⟨hZ⟩
    have hiff : (∃ a < len Z, P (consArg a (packArgs Z x (fun i => (u i).val))) ≠ 0) ↔
        ∃ a : Fin (len Z), e.eval (len Z) (fun j b => (x j).testBit b.val) (Fin.snoc u a) =
          true := by
      have hPack : ∀ a : Fin (len Z),
          (fun idx : Fin (1 + p + (r + 1)) =>
            if hlast : idx.val = 1 + p + r then consArg a.val (packArgs Z x (fun i => (u i).val)) 0
            else consArg a.val (packArgs Z x (fun i => (u i).val)) ⟨idx.val + 1, by omega⟩) =
          packArgs Z x (fun i => ((Fin.snoc u a : Fin (r + 1) → Fin (len Z)) i).val) := fun a => by
        funext idx
        by_cases hlast : idx.val = 1 + p + r
        · rw [dite_eq_left hlast]
          simp only [packArgs, Fin.cons_zero, hlast, show 1 + p + r ≠ 0 by omega,
            show ¬(1 + p + r < 1 + p) by omega, ↓reduceDIte, Nat.add_sub_cancel_left]
          have hlastFin : (⟨r, by omega⟩ : Fin (r + 1)) = Fin.last r := by ext; rfl
          rw [hlastFin, Fin.snoc_last]
        · rw [dite_eq_right hlast]
          have hsucc : (⟨idx.val + 1, by omega⟩ : Fin ((1 + p + r) + 1)) =
              (⟨idx.val, by omega⟩ : Fin (1 + p + r)).succ := by ext; simp
          rw [hsucc, consArg_eq_finCons, Fin.cons_succ]
          simp only [packArgs]
          by_cases h0 : idx.val = 0
          · simp [h0]
          · rw [dite_eq_right h0, dite_eq_right h0]
            by_cases hp : idx.val < 1 + p
            · simp [hp]
            · rw [dite_eq_right hp, dite_eq_right hp]
              have hlt : idx.val - (1 + p) < r := by omega
              have hsc : (⟨idx.val - (1 + p), by omega⟩ : Fin (r + 1)) =
                  (⟨idx.val - (1 + p), hlt⟩ : Fin r).castSucc := by ext; simp
              rw [hsc, Fin.snoc_castSucc]
      constructor
      · rintro ⟨a, ha, hp⟩
        refine ⟨⟨a, ha⟩, ?_⟩
        simp only [P, hPack ⟨a, ha⟩, hev Z hZ x (Fin.snoc u ⟨a, ha⟩) hx] at hp
        cases hv : e.eval (len Z) (fun j b => (x j).testBit b.val) (Fin.snoc u ⟨a, ha⟩)
        · simp [hv] at hp
        · rfl
      · rintro ⟨a, ha⟩
        refine ⟨a.val, a.isLt, ?_⟩
        simp only [P, hPack a, hev Z hZ x (Fin.snoc u a) hx, ha]; decide
    simp only [UniformGateExpr.eval_or, packArgs, Fin.val_zero, ↓reduceDIte]
    by_cases hex : ∃ a : Fin (len Z),
        e.eval (len Z) (fun j b => (x j).testBit b.val) (Fin.snoc u a) = true
    · rw [ite_eq_left (hiff.mpr hex), decide_eq_true hex]; rfl
    · rw [ite_eq_right (mt hiff.mp hex), decide_eq_false hex]; rfl
  | @modN n r k hBeq e ih =>
    intro hB
    obtain ⟨F, hF, hF1, hev⟩ := ih hB
    exact evalUniformGateExpr_modN_step hBeq hB e hF hF1 hev
  | @maj r k hBeq e ih =>
    intro hB
    obtain ⟨F, hF, hF1, hev⟩ := ih hB
    exact evalUniformGateExpr_maj_step hBeq e hF hF1 hev
  | @relabel r s f e ih =>
    intro hB
    obtain ⟨F, hF, hF1, hev⟩ := ih hB
    let G : (Fin (1 + p + s) → ℕ) → ℕ := fun args =>
      F (fun idx : Fin (1 + p + r) =>
        if hlo : idx.val < 1 + p then args ⟨idx.val, by omega⟩
        else args ⟨1 + p + (f ⟨idx.val - (1 + p), by omega⟩).val, by omega⟩)
    have hG : InODEAlg noOracles (basisSchema B) G := by
      have hc := InODEAlg.comp hF
        (hs := fun idx : Fin (1 + p + r) =>
          if hlo : idx.val < 1 + p then (fun a : Fin (1 + p + s) → ℕ => a ⟨idx.val, by omega⟩)
          else (fun a => a ⟨1 + p + (f ⟨idx.val - (1 + p), by omega⟩).val, by omega⟩))
        (fun idx => by split_ifs <;> exact .proj _)
      convert hc using 1
      funext args; dsimp only [G]; congr 1; funext idx; split_ifs <;> rfl
    refine ⟨G, hG, fun _ => hF1 _, fun Z hZ x u hx => ?_⟩
    let _ : Fact (2 ≤ len Z) := ⟨hZ⟩
    have harg : (fun idx : Fin (1 + p + r) =>
        if hlo : idx.val < 1 + p then packArgs Z x (fun i => (u i).val) ⟨idx.val, by omega⟩
        else packArgs Z x (fun i => (u i).val)
          ⟨1 + p + (f ⟨idx.val - (1 + p), by omega⟩).val, by omega⟩) =
        packArgs Z x (fun i => (u (f i)).val) := by
      funext idx
      by_cases hlo : idx.val < 1 + p
      · rw [dite_eq_left hlo]; simp only [packArgs]
        by_cases h0 : idx.val = 0
        · simp [h0]
        · simp [h0, hlo]
      · rw [dite_eq_right hlo]
        simp only [packArgs, show idx.val ≠ 0 by omega, hlo, ↓reduceDIte,
          show 1 + p + (f ⟨idx.val - (1 + p), by omega⟩).val ≠ 0 by omega,
          show ¬(1 + p + (f ⟨idx.val - (1 + p), by omega⟩).val < 1 + p) by omega,
          Nat.add_sub_cancel_left]
    simp only [UniformGateExpr.eval_relabel, G, harg]
    exact hev Z hZ x (u ∘ f) hx

/-- Master completeness theorem: for every valid `B`,
`InUniformClass B ⊆ InODEAlg noOracles (basisSchema B)`. -/
theorem inODEAlg_of_inUniformClass {B : GateBasis} (hB : B.Valid) {p : ℕ}
    {f : (Fin p → ℕ) → ℕ} (hf : InUniformClass B f) :
    InODEAlg noOracles (basisSchema B) f := by
  obtain ⟨m, e, hm, he⟩ := hf
  obtain ⟨F, hF, _, hev⟩ := evalUniformGateExpr_inODEAlg hB e
  -- Input size envelope `Z(x) = 2 + ∑ j, x j`, so `2 ≤ len (Z x)` and `∀ j, x j < 2 ^ len (Z x)`.
  let Zfn : (Fin p → ℕ) → ℕ := fun x => 2 + ∑ j : Fin p, x j
  have hZfn : InODEAlg noOracles (basisSchema B) Zfn := by
    have hsum : ∀ (k : ℕ) (hk : k ≤ p),
        InODEAlg noOracles (basisSchema B) (fun x : Fin p →
          ℕ => ∑ j : Fin k, x ⟨j.val, by omega⟩) := by
      intro k hk
      induction k with
      | zero => simpa using InODEAlg.zero p
      | succ k ih =>
        have h := (ih (Nat.le_of_succ_le hk)).add (.proj ⟨k, hk⟩)
        convert h using 1; funext x; rw [Fin.sum_univ_castSucc]; rfl
    exact (InODEAlg.const p 2).add (by
      have h := hsum p le_rfl; convert h using 1)
  have hZge2 : ∀ x, 2 ≤ len (Zfn x) := fun x => by
    have h2 : 2 ^ 1 ≤ Zfn x := by simp [Zfn]
    have := lt_len_iff_two_pow_le.mpr h2; omega
  have hxlt : ∀ x j, x j < 2 ^ len (Zfn x) := fun x j => by
    have hle : x j ≤ ∑ i : Fin p, x i :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    have hlt : x j < Zfn x := by simp [Zfn]; omega
    exact hlt.trans (lt_two_pow_len _)
  -- Bit bound `B(x) = smashPow m (Zfn x)` (`len (B x) > (len (Zfn x)) ^ m`).
  let Bfn : (Fin p → ℕ) → ℕ := fun x => smashPow m (Zfn x)
  have hBfn : InODEAlg noOracles (basisSchema B) Bfn := hZfn.smashPow m
  -- Decode `r < (len (Zfn x)) ^ m` into `m` base-`len (Zfn x)` digits and call `F`!
  let B' : (Fin (p + 1) → ℕ) → ℕ :=
    fun args => smash 1 (smashPow (m + 1) (Zfn (fun i => args i.succ)))
  have hB' : InODEAlg noOracles (basisSchema B) B' :=
    (InODEAlg.one _).smash ((InODEAlg.comp hZfn (fun i => .proj i.succ)).smashPow (m + 1))
  let Nfn : (Fin (p + 1) → ℕ) → ℕ := fun args => len (Zfn (fun i => args i.succ))
  have hNfn : InODEAlg noOracles (basisSchema B) Nfn :=
    (InODEAlg.comp hZfn (fun i => .proj i.succ)).len
  have hB'len : ∀ args, (Nfn args) ^ (m + 1) < len (B' args) := fun args => by
    have h1 := pow_len_lt_len_smashPow (m + 1) (Zfn (fun i => args i.succ))
    simp only [B', Nfn, len_smash, len_one, one_mul]; omega
  have hNpos : ∀ args, 0 < Nfn args := fun args => by
    have := hZge2 (fun i => args i.succ); dsimp only [Nfn]; omega
  have hNle : ∀ args, Nfn args ≤ len (B' args) := fun args =>
    (Nat.le_self_pow (Nat.succ_ne_zero m) _).trans (hB'len args).le
  have hNpow_le : ∀ j ≤ m, ∀ args, (Nfn args) ^ j ≤ len (B' args) := fun j hj args =>
    (Nat.pow_le_pow_right (hNpos args) (by omega)).trans (hB'len args).le
  have hNm : InODEAlg noOracles (basisSchema B) (fun args => (Nfn args) ^ m) :=
    pow_const_inODEAlg m hNfn hB' hNle (hNpow_le m le_rfl)
  let rSafe : (Fin (p + 1) → ℕ) → ℕ := fun args => if args 0 < (Nfn args) ^ m then args 0 else 0
  have hrSafe : InODEAlg noOracles (basisSchema B) rSafe := by
    have hc := InODEAlg.cond (InODEAlg.ltInd (.proj 0) hNm) (.proj 0) (.zero _)
    convert hc using 1
    funext y; by_cases h : y 0 < (Nfn y) ^ m <;> simp [rSafe, h]
  have hrLt : ∀ args, rSafe args < len (B' args) := fun args => by
    simp only [rSafe]; split_ifs with h
    · exact lt_of_lt_of_le h (hNpow_le m le_rfl args)
    · have := hB'len args; omega
  have hDigit : ∀ i : Fin m, InODEAlg noOracles (basisSchema B)
      (fun args => digitBaseN m (Nfn args) (rSafe args) i) := fun i => by
    have hpi := pow_const_inODEAlg i.rev.val hNfn hB' hNle
      (hNpow_le i.rev.val (Nat.le_of_lt i.rev.isLt))
    have hdiv := inODEAlg_div_lt_len hrSafe hpi hB' hrLt
      (fun args => Nat.pow_pos (hNpos args)) (hNpow_le i.rev.val (Nat.le_of_lt i.rev.isLt))
    exact inODEAlg_mod_lt_len hdiv hNfn hB'
      (fun args => (Nat.div_le_self _ _).trans_lt (hrLt args)) hNpos hNle
  let P : (Fin (p + 1) → ℕ) → ℕ := fun args =>
    if args 0 < (Nfn args) ^ m then
      F (fun idx : Fin (1 + p + m) =>
        if h0 : idx.val = 0 then Zfn (fun i => args i.succ)
        else if hp : idx.val < 1 + p then args ⟨idx.val, by omega⟩
        else digitBaseN m (Nfn args) (rSafe args) ⟨idx.val - (1 + p), by omega⟩)
    else 0
  have hP : InODEAlg noOracles (basisSchema B) P := by
    have hFc : InODEAlg noOracles (basisSchema B) (fun args : Fin (p + 1) → ℕ =>
        F (fun idx : Fin (1 + p + m) =>
          if h0 : idx.val = 0 then Zfn (fun i => args i.succ)
          else if hp : idx.val < 1 + p then args ⟨idx.val, by omega⟩
          else digitBaseN m (Nfn args) (rSafe args) ⟨idx.val - (1 + p), by omega⟩)) := by
      have hc := InODEAlg.comp hF
        (hs := fun idx : Fin (1 + p + m) =>
          if h0 : idx.val = 0 then (fun a : Fin (p + 1) → ℕ => Zfn (fun i => a i.succ))
          else if hp : idx.val < 1 + p then (fun a => a ⟨idx.val, by omega⟩)
          else (fun a => digitBaseN m (Nfn a) (rSafe a) ⟨idx.val - (1 + p), by omega⟩))
        (fun idx => by
          split_ifs with h0 hp
          · exact InODEAlg.comp hZfn (fun i => .proj i.succ)
          · exact .proj _
          · exact hDigit _)
      convert hc using 1
      funext args; congr 1; funext idx; split_ifs <;> rfl
    have hc := InODEAlg.cond (InODEAlg.ltInd (.proj 0) hNm) hFc (.zero _)
    convert hc using 1
    funext y; by_cases h : y 0 < (Nfn y) ^ m <;> simp [P, h]
  refine inODEAlg_bitBuild hBfn hP (fun x => ?_) (fun x r hr => ?_)
  · have : Fact (2 ≤ len (Zfn x)) := ⟨hZge2 x⟩
    have hfx := (he (len (Zfn x)) x (hxlt x)).1
    exact hfx.trans_le (Nat.pow_le_pow_right (by omega) (pow_len_lt_len_smashPow m (Zfn x)).le)
  · have : Fact (2 ≤ len (Zfn x)) := ⟨hZge2 x⟩
    have hfx := he (len (Zfn x)) x (hxlt x)
    simp only [P, Nfn, rSafe, consArg_eq_finCons, Fin.cons_zero, Fin.cons_succ]
    by_cases hrm : r < (len (Zfn x)) ^ m
    · rw [ite_eq_left hrm, ite_eq_left hrm]
      let u : Fin m → Fin (len (Zfn x)) := fun i =>
        ⟨digitBaseN m (len (Zfn x)) r i, digitBaseN_lt (by have := hZge2 x; omega) r i⟩
      have hu_rank : lexRank u = r := lexRank_digitBaseN (by have := hZge2 x; omega) hrm
      have hpack : (fun idx : Fin (1 + p + m) =>
          if h0 : idx.val = 0 then Zfn x
          else if hp : idx.val < 1 + p then consArg r x ⟨idx.val, by omega⟩
          else digitBaseN m (len (Zfn x)) r ⟨idx.val - (1 + p), by omega⟩) =
          packArgs (Zfn x) x (fun i => (u i).val) := by
        funext idx; simp only [packArgs]
        split_ifs with h0 hp
        · rfl
        · have : (⟨idx.val, by omega⟩ : Fin (p + 1)) = (⟨idx.val - 1, by omega⟩ : Fin p).succ := by
            ext; simp; omega
          rw [this]; rfl
        · rfl
      rw [hpack, hev (Zfn x) (hZge2 x) x u (hxlt x), ← hfx.2 u, hu_rank]
      cases (f x).testBit r <;> rfl
    · rw [ite_eq_right hrm]
      have hlt : f x < 2 ^ r := hfx.1.trans_le (Nat.pow_le_pow_right (by omega) (not_lt.mp hrm))
      rw [Nat.testBit_lt_two_pow hlt]; rfl

/-! ### Headline Section 2.2 and Section 3 Characterizations -/

/-- `FAC⁰ = ACDL = [ℬ₀; ∘, ℓ-ODE₁]` (`ArXiv_ICALP.tex:682`). -/
theorem inFAC0_iff_inACDL {p : ℕ} {f : (Fin p → ℕ) → ℕ} : InFAC0 f ↔ InACDL f :=
  ⟨inODEAlg_of_inUniformClass (B := .ac0) trivial, inFAC0_of_inACDL⟩

/-- Proposition `prop:ODEup` (`ArXiv_ICALP.tex:790`): `FAC⁰` is closed under `ℓ-ODE₂↑`. -/
theorem prop_ODEup {p : ℕ} {f : (Fin (p + 1) → ℕ) → ℕ}
    {g h : (Fin p → ℕ) → ℕ} {h' : (Fin (p + 1) → ℕ) → ℕ}
    (hg : InFAC0 g) (hh : InFAC0 h) (hh' : InFAC0 h') (hf : IsLengthODEUp f g h h') :
    InFAC0 f :=
  inFAC0_iff_inACDL.mpr
    (inODEAlg_odeUp (inFAC0_iff_inACDL.mp hg) (inFAC0_iff_inACDL.mp hh)
      (inFAC0_iff_inACDL.mp hh') hf)

/-- Theorem `th:FACCn` (`ArXiv_ICALP.tex:1657`): for every `n > 1`,
`FAC⁰[n] = [ℬ₀; ∘, ℓ-ODE₁, ℓ-nODE]`. -/
theorem th_FACCn {n p : ℕ} (hn : 1 < n) {f : (Fin p → ℕ) → ℕ} :
    InFAC0Mod n f ↔ InAlgNODE n f :=
  ⟨inODEAlg_of_inUniformClass (B := .ac0Mod n) hn, inFAC0Mod_of_inAlgNODE hn⟩

/-- Theorem `theorem:ACCt` (`ArXiv_ICALP.tex:1121`): `FAC⁰[2] = [ℬ₀; ∘, ℓ-ODE₁, ℓ-2ODE]`. -/
theorem theorem_ACCt {p : ℕ} {f : (Fin p → ℕ) → ℕ} : InFAC0Mod 2 f ↔ InAlg2ODE f :=
  th_FACCn (by omega : 1 < 2)

/-- Lemma `lemma:3ODE` (`ArXiv_ICALP.tex:1516`): `FAC⁰[3] = [ℬ₀; ∘, ℓ-ODE₁, ℓ-3ODE]`. -/
theorem lemma_3ODE {p : ℕ} {f : (Fin p → ℕ) → ℕ} : InFAC0Mod 3 f ↔ InAlg3ODE f :=
  th_FACCn (by omega : 1 < 3)

/-- Corollary `cor:nODE` (`ArXiv_ICALP.tex:1768`): for every `n > 1`,
`FAC⁰[n] = [ℬ₀; ∘, ℓ-ODE₁, ℓ-nODE*]`. -/
theorem cor_nODE {n p : ℕ} (hn : 1 < n) {f : (Fin p → ℕ) → ℕ} :
    InFAC0Mod n f ↔ InAlgNODEStar n f :=
  (th_FACCn hn).trans (inAlgNODEStar_iff_inAlgNODE hn).symm

/-- Corollary (`ArXiv_ICALP.tex:1800-1802`): for every `n > 1`,
`FAC⁰[n] = [ℬ₀; ∘, ℓ-ODE₁, non-strict ℓ-nODE]`. -/
theorem cor_nonstrict {n p : ℕ} (hn : 1 < n) {f : (Fin p → ℕ) → ℕ} :
    InFAC0Mod n f ↔ InAlgNODENonStrict n f :=
  (th_FACCn hn).trans inAlgNODENonStrict_iff_inAlgNODE.symm

/-- Theorem `th:TC` (`ArXiv_ICALP.tex:1863`): `FTC⁰ = [ℬ₀; ∘, ℓ-ODE₁, ℓ-0ODE]`. -/
theorem th_TC {p : ℕ} {f : (Fin p → ℕ) → ℕ} : InFTC0 f ↔ InAlg0ODE f :=
  ⟨inODEAlg_of_inUniformClass (B := .tc0) trivial, inFTC0_of_inAlg0ODE⟩

/-- Remark `remark:ODEzgen` (`ArXiv_ICALP.tex:1963`):
`FTC⁰ = [ℬ₀; ∘, ℓ-ODE₁, generalized ℓ-0ODE]`. -/
theorem cor_TC_gen {p : ℕ} {f : (Fin p → ℕ) → ℕ} : InFTC0 f ↔ InAlg0ODEGen f := by
  constructor
  · intro hf
    have h0 : InAlg0ODE f := th_TC.mp hf
    clear hf
    induction h0 with
    | basic hb => exact .basic hb
    | oracle ho => exact False.elim ho
    | comp _ _ ihg ihh => exact .comp ihg ihh
    | ode1 _ _ hode ihg ihk => exact .ode1 ihg ihk hode
    | extra0ODE hS _ _ hode ihg ihk =>
      cases hS
      exact .extra0ODEGen rfl ihg ihk ⟨hode.2.2.1, hode.2.2.2⟩
    | extraNODE hS => cases hS
    | extraNODEStar hS => cases hS
    | extraNODENonStrict hS => cases hS
    | extra0ODEGen hS => cases hS
  · exact inFTC0_of_inAlg0ODEGen

/-- Proposition `prop:nODEzODE` (`ArXiv_ICALP.tex:1875`): direct algebraic proof that
`[ℬ₀; ∘, ℓ-ODE₁, ℓ-nODE] ⊆ [ℬ₀; ∘, ℓ-ODE₁, ℓ-0ODE]` for every `n > 1`. -/
theorem prop_nODEzODE {n p : ℕ} (hn : 1 < n) {f : (Fin p → ℕ) → ℕ}
    (hf : InAlgNODE n f) : InAlg0ODE f := by
  induction hf with
  | basic hb => exact .basic hb
  | oracle ho => exact False.elim ho
  | comp _ _ ihg ihh => exact .comp ihg ihh
  | ode1 _ _ hode ihg ihk => exact .ode1 ihg ihk hode
  | @extraNODE n' q f g k hS _ _ hode ihg ihk =>
    cases hS
    -- Compute `S(x, y) = ∑_{u < len x} k(alpha u, y)` via `ℓ-0ODE`, then `(g y + S(x, y)) % n` in
    -- `ACDL`!
    let S : (Fin (q + 1) → ℕ) → ℕ := fun args =>
      ∑ u ∈ Finset.range (len (args 0)), k (consArg (alpha u) (fun i => args i.succ))
    have hS_ode : IsLength0ODE S (fun _ => 0) k := by
      refine ⟨fun _ => Nat.zero_le 1, hode.2.2.1, fun y => by simp [S, consArg_eq_finCons], ?_⟩
      intro x y
      change (S (consArg (x + 1) y) : ℤ) = (S (consArg x y) : ℤ) +
        ((len (x + 1) : ℤ) - (len x : ℤ)) * (k (consArg x y) : ℤ)
      rw [len_succ_sub_int]
      split_ifs with h
      · have hlen1 : len (x + 1) = len x + 1 := by
          rw [len_succ_eq_ite, ite_eq_left h]
        simp only [S, consArg_eq_finCons, Fin.cons_zero, Fin.cons_succ, hlen1,
          Finset.sum_range_succ, one_mul]
        push_cast; congr 2; rw [← h]
      · have hlen1 : len (x + 1) = len x := by
          rw [len_succ_eq_ite, ite_eq_right h]
        simp only [S, consArg_eq_finCons, Fin.cons_zero, Fin.cons_succ, hlen1, zero_mul, add_zero]
    have hS : InAlg0ODE S := .extra0ODE rfl (.zero q) ihk hS_ode
    let T : (Fin (q + 1) → ℕ) → ℕ := fun args => g (fun i => args i.succ) + S args
    have hT : InAlg0ODE T := (InODEAlg.comp ihg (fun i => .proj i.succ)).add hS
    -- Bound `T args < n + len (args 0) < len (B args)` where `B args = pad (2 ^ n) (smash 1 (args
    -- 0))`.
    let B : (Fin (q + 1) → ℕ) → ℕ := fun args => pad (2 ^ n) (smash 1 (args 0))
    have hB : InAlg0ODE B :=
      inODEAlg_pad (InODEAlg.const _ (2 ^ n)) ((InODEAlg.one _).smash (.proj 0))
    have hBlen : ∀ args, len (B args) = n + 1 + (len (args 0) + 1) := fun args => by
      simp only [B, pad_eq_mul, smash_one_left, len_two_pow, ← pow_add]; omega
    have hTlt : ∀ args, T args < len (B args) := fun args => by
      have hg' : g (fun i => args i.succ) < n := hode.2.1 _
      have hSle : S args ≤ len (args 0) :=
        calc S args ≤ ∑ _u ∈ Finset.range (len (args 0)), 1 :=
          Finset.sum_le_sum fun u _ => hode.2.2.1 _
          _ = len (args 0) := by simp
      have := hBlen args
      simp only [T]; omega
    have hmod := inODEAlg_mod_lt_len hT (InODEAlg.const _ n) hB hTlt (fun _ => by omega)
      (fun args => by have := hBlen args; omega)
    convert hmod using 1
    funext args
    have hargs : args = consArg (args 0) (fun i => args i.succ) := by
      funext j; refine Fin.cases rfl (fun _ => rfl) j
    rw [hargs, isLengthNODE_closed_form hode]
    simp only [T, S, consArg_eq_finCons, Fin.cons_zero, Fin.cons_succ]
  | extraNODEStar hS => cases hS
  | extraNODENonStrict hS => cases hS
  | extra0ODE hS => cases hS
  | extra0ODEGen hS => cases hS

/-- Corollary `cor:TC` (`ArXiv_ICALP.tex:1891`): `InAlg2ODE ⊆ InAlg0ODE` and `FACC⁰ ⊆ FTC⁰`. -/
theorem cor_TC {p : ℕ} {f : (Fin p → ℕ) → ℕ} :
    (InAlg2ODE f → InAlg0ODE f) ∧ (InFACC0 f → InFTC0 f) :=
  ⟨prop_nODEzODE (by omega), fun ⟨n, hn, hf⟩ => th_TC.mpr (prop_nODEzODE hn ((th_FACCn hn).mp hf))⟩


end Papers.arxiv_2605_23805
