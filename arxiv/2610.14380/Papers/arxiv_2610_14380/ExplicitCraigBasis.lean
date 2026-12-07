module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huck Bennett, Minki Hhan, Zihan Li, and
   Noah Stephens-Davidowitz, "Lattices with Large Kissing Number from Local Density",
   arXiv:2610.14380 (2026-10-09), https://arxiv.org/abs/2610.14380. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.IntegralLattice.ReedSolomonLattice.Basic
public import Papers.arxiv_2610_14380.BinomialAsymptotics
public import Papers.arxiv_2610_14380.LpLattice

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.LinearAlgebra.Lagrange

/-!
# Explicit Integer Basis Matrices for `craigLattice` and Padded Extensions

This module defines the executable integer algorithms and explicit basis matrices underlying
Corollary 4.7 and Remark 4.8 in Bennett, Hhan, Li, and
Stephens-Davidowitz, "Lattices with Large Kissing Number from Local Density", arXiv:2610.14380
(2026-10-09), together with their full algebraic correctness proofs.
-/

public section

namespace Papers.arxiv_2610_14380

open PaperLib.ReedSolomonLattice
open scoped BigOperators Matrix
/-! ### Elementary Executable Primitives (Sqrt, Primality, Modular Inverse) -/

section Primitives

/-- Executable integer square root via unary prefix scan over `0, …, m`. -/
def natSqrtExec (m : ℕ) : ℕ :=
  (List.range (m + 1)).foldl (fun acc x ↦ if x * x ≤ m then x else acc) 0

/-- Definitional equation for `natSqrtExec`. -/
theorem natSqrtExec_def (m : ℕ) :
    natSqrtExec m =
      (List.range (m + 1)).foldl (fun acc x ↦ if x * x ≤ m then x else acc) 0 := by
  unfold natSqrtExec; rfl

private lemma foldl_natSqrtExec_eq (m k : ℕ) :
    (List.range k).foldl (fun acc x ↦ if x * x ≤ m then x else acc) 0 ≤ Nat.sqrt m ∧
      (k ≤ m + 1 → ∀ t < k, t * t ≤ m →
        t ≤ (List.range k).foldl (fun acc x ↦ if x * x ≤ m then x else acc) 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set cur := (List.range k).foldl (fun acc x ↦ if x * x ≤ m then x else acc) 0
    constructor
    · by_cases hk : k * k ≤ m
      · simp only [hk, ↓reduceIte]
        exact Nat.le_sqrt.mpr hk
      · simp only [hk, ↓reduceIte]
        exact ih.1
    · intro _ t ht htm
      by_cases htk : t < k
      · have hle := ih.2 (by omega) t htk htm
        by_cases hk : k * k ≤ m
        · simp only [hk, ↓reduceIte]; omega
        · simp only [hk, ↓reduceIte]; exact hle
      · have hteq : t = k := by omega
        subst hteq
        simp only [htm, ↓reduceIte, le_rfl]

/-- `natSqrtExec m` coincides identically with `Nat.sqrt m`. -/
theorem natSqrtExec_eq (m : ℕ) : natSqrtExec m = Nat.sqrt m := by
  unfold natSqrtExec
  have h := foldl_natSqrtExec_eq m (m + 1)
  have hsqrt_le : Nat.sqrt m ≤ m := Nat.sqrt_le_self m
  exact le_antisymm h.1 (h.2 le_rfl (Nat.sqrt m) (by omega) (Nat.sqrt_le m))

/-- Executable primality test via trial division over `2, …, x - 1`. -/
def isPrimeBool (x : ℕ) : Bool :=
  decide (2 ≤ x) && !(List.range x).any (fun d ↦ decide (2 ≤ d) && decide (x % d == 0))

/-- Definitional equation for `isPrimeBool`. -/
theorem isPrimeBool_def (x : ℕ) :
    isPrimeBool x =
      (decide (2 ≤ x) &&
        !(List.range x).any (fun d ↦ decide (2 ≤ d) && decide (x % d == 0))) := by
  unfold isPrimeBool; rfl

/-- `isPrimeBool x = true` iff `x.Prime`. -/
theorem isPrimeBool_eq_true_iff (x : ℕ) : isPrimeBool x = true ↔ x.Prime := by
  unfold isPrimeBool
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, List.mem_range,
    decide_eq_true_eq, beq_iff_eq]
  rw [Nat.prime_def_lt']
  constructor
  · rintro ⟨hx2, hd⟩
    exact ⟨hx2, fun m hm2 hmx hdvd ↦ hd m hmx ⟨hm2, Nat.mod_eq_zero_of_dvd hdvd⟩⟩
  · rintro ⟨hx2, hd⟩
    exact ⟨hx2, fun d hdx ⟨hd2, hmod⟩ ↦ hd d hd2 hdx (Nat.dvd_of_mod_eq_zero hmod)⟩

/-- Executable largest prime `≤ n` (or `0` when `n < 2`). -/
def largestPrimeLEExec (n : ℕ) : ℕ :=
  (List.range (n + 1)).foldl (fun acc x ↦ if isPrimeBool x then x else acc) 0

/-- Definitional equation for `largestPrimeLEExec`. -/
theorem largestPrimeLEExec_def (n : ℕ) :
    largestPrimeLEExec n =
      (List.range (n + 1)).foldl (fun acc x ↦ if isPrimeBool x then x else acc) 0 := by
  unfold largestPrimeLEExec; rfl

private lemma foldl_largestPrimeLEExec_spec (k : ℕ) :
    let res := (List.range k).foldl (fun acc x ↦ if isPrimeBool x then x else acc) 0
    (res = 0 ∨ res.Prime) ∧ res < max k 1 ∧
      ∀ p < k, p.Prime → p ≤ res := by
  induction k with
  | zero =>
    dsimp
    exact ⟨Or.inl rfl, Nat.zero_lt_one, fun p hp _ ↦ absurd hp (Nat.not_lt_zero p)⟩
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set cur := (List.range k).foldl (fun acc x ↦ if isPrimeBool x then x else acc) 0
    rcases ih with ⟨ih0, ih_lt, ih_max⟩
    by_cases hpk : isPrimeBool k = true
    · have hk_prime : k.Prime := (isPrimeBool_eq_true_iff k).mp hpk
      simp only [hpk, ↓reduceIte]
      exact ⟨Or.inr hk_prime, by omega, fun p hp _ ↦ by omega⟩
    · have hk_not : ¬ k.Prime := fun h ↦ hpk ((isPrimeBool_eq_true_iff k).mpr h)
      have hfalse : isPrimeBool k = false := Bool.eq_false_iff.mpr hpk
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
      refine ⟨ih0, by omega, fun p hp hpp ↦ ?_⟩
      by_cases hpk_eq : p = k
      · exact False.elim (hk_not (hpk_eq ▸ hpp))
      · exact ih_max p (by omega) hpp

/-- `largestPrimeLEExec n` equals `largestPrimeLE n` for every `n`. -/
theorem largestPrimeLEExec_eq (n : ℕ) : largestPrimeLEExec n = largestPrimeLE n := by
  unfold largestPrimeLEExec
  rcases foldl_largestPrimeLEExec_spec (n + 1) with ⟨h0p, hlt, hmax⟩
  set res := (List.range (n + 1)).foldl (fun acc x ↦ if isPrimeBool x then x else acc) 0
  by_cases hn2 : n < 2
  · have hn0 : res = 0 := by
      rcases h0p with h0 | hp
      · exact h0
      · exact False.elim (by have := hp.two_le; omega)
    rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
    · exact hn0.trans largestPrimeLE_zero.symm
    · exact hn0.trans largestPrimeLE_one.symm
  · have hlp_prime : (largestPrimeLE n).Prime := largestPrimeLE_prime (by omega)
    have hlp_le : largestPrimeLE n ≤ n := largestPrimeLE_le n
    have hres_le_lp : res ≤ largestPrimeLE n := by
      rcases h0p with h0 | hp
      · rw [h0]; exact Nat.zero_le _
      · exact le_largestPrimeLE_of_prime_le hp (by omega)
    exact le_antisymm hres_le_lp (hmax (largestPrimeLE n) (by omega) hlp_prime)

/-- Executable modular inverse of `a` modulo `q` (`0` if non-invertible). -/
def natModInv (q a : ℕ) : ℕ :=
  (List.range q).foldl (fun acc x ↦ if (a * x) % q == 1 then x else acc) 0

/-- Definitional equation for `natModInv`. -/
theorem natModInv_def (q a : ℕ) :
    natModInv q a =
      (List.range q).foldl (fun acc x ↦ if (a * x) % q == 1 then x else acc) 0 := by
  unfold natModInv; rfl

private lemma foldl_natModInv_lt {q a k : ℕ} (hq : 0 < q) (hk : k ≤ q) :
    (List.range k).foldl (fun acc x ↦ if (a * x) % q == 1 then x else acc) 0 < q := by
  induction k with
  | zero => simpa
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    split_ifs <;> [omega; exact ih (by omega)]

/-- `natModInv q a < q` whenever `0 < q`. -/
theorem natModInv_lt {q a : ℕ} (hq : 0 < q) : natModInv q a < q :=
  foldl_natModInv_lt hq le_rfl

private lemma foldl_natModInv_spec {q a k x₀ : ℕ} (hx₀ : x₀ < k)
    (hinv : (a * x₀) % q = 1) :
    (a * (List.range k).foldl (fun acc x ↦ if (a * x) % q == 1 then x else acc) 0) % q = 1 := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    by_cases hmod : (a * k) % q = 1
    · have hbeq : ((a * k) % q == 1) = true := beq_iff_eq.mpr hmod
      simp only [hbeq, ↓reduceIte]
      exact hmod
    · have hbeq : ((a * k) % q == 1) = false := beq_false_of_ne hmod
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      have hx₀k : x₀ < k := by
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hx₀) with rfl | hlt
        · exact False.elim (hmod hinv)
        · exact hlt
      exact ih hx₀k

/-- Modulo a prime `q`, when `(a : ZMod q) ≠ 0`, `natModInv q a` represents `(a : ZMod q)⁻¹`. -/
theorem natModInv_zmod {q : ℕ} (hq : q.Prime) (a : ℕ) (ha : (a : ZMod q) ≠ 0) :
    (natModInv q a : ZMod q) = (a : ZMod q)⁻¹ := by
  have : Fact q.Prime := ⟨hq⟩
  set x₀ : ℕ := ((a : ZMod q)⁻¹).val
  have hx₀_lt : x₀ < q := ZMod.val_lt _
  have hx₀_zmod : (x₀ : ZMod q) = (a : ZMod q)⁻¹ := ZMod.natCast_zmod_val _
  have hmul_zmod : ((a * x₀ : ℕ) : ZMod q) = 1 := by
    push_cast
    rw [hx₀_zmod, mul_inv_cancel₀ ha]
  have hmod1 : (a * x₀) % q = 1 := by
    have hval := congr_arg ZMod.val hmul_zmod
    rw [ZMod.val_natCast, ZMod.val_one q] at hval
    exact hval
  have hres := foldl_natModInv_spec hx₀_lt hmod1
  rw [← natModInv_def q a] at hres
  have hres_zmod : ((a * natModInv q a : ℕ) : ZMod q) = 1 := by
    rw [← ZMod.natCast_mod, hres, Nat.cast_one]
  push_cast at hres_zmod
  exact eq_inv_of_mul_eq_one_right hres_zmod

end Primitives

/-! ### Explicit Closed-Form Integer Basis for `craigLattice q k ⊔ ℤ·y` -/

section ExplicitBasis

/-- Explicit modulo-`q` Lagrange coefficient `c_{r, s} ∈ {0, …, q - 1}` for
`0 ≤ r < k - 1 ≤ s < q - 1`, encoding
`-(s + 1) * (r + 1)⁻¹ * ∏_{t < k - 1, t ≠ r} (s - t) * (r - t)⁻¹ (mod q)`. -/
def craigLagrangeCoeff (q k s r : ℕ) : ℕ :=
  let init : ℕ := ((q - (s + 1) % q) * natModInv q ((r + 1) % q)) % q
  (List.range (k - 1)).foldl
    (fun acc t ↦
      if t == r then acc
      else (acc * ((((q + s - t) % q) * natModInv q ((q + r - t) % q)) % q)) % q)
    init

private lemma foldl_craigLagrangeCoeff_lt {q s r : ℕ} (hq : 0 < q) (l : List ℕ)
    {init : ℕ} (hinit : init < q) :
    l.foldl
      (fun acc t ↦
        if t == r then acc
        else (acc * ((((q + s - t) % q) * natModInv q ((q + r - t) % q)) % q)) % q)
      init < q := by
  induction l generalizing init with
  | nil => exact hinit
  | cons t ts ih =>
    rw [List.foldl_cons]
    refine ih ?_
    split_ifs
    · exact hinit
    · exact Nat.mod_lt _ hq

/-- Bound `craigLagrangeCoeff q k s r < q` for `0 < q`. -/
theorem craigLagrangeCoeff_lt {q k s r : ℕ} (hq : 0 < q) :
    craigLagrangeCoeff q k s r < q := by
  unfold craigLagrangeCoeff
  exact foldl_craigLagrangeCoeff_lt hq _ (Nat.mod_lt _ hq)

private lemma zmod_sub_natCast_eq {q a b : ℕ} (hb : b ≤ q + a) :
    (((q + a - b) % q : ℕ) : ZMod q) = (a : ZMod q) - (b : ZMod q) := by
  rw [ZMod.natCast_mod]
  have h : (q + a - b : ℕ) + b = q + a := Nat.sub_add_cancel hb
  have hz := congr_arg (Nat.cast (R := ZMod q)) h
  push_cast at hz
  rw [ZMod.natCast_self, zero_add] at hz
  exact eq_sub_of_add_eq hz

private lemma zmod_sub_natCast_eq' {q a b : ℕ} (hb : b ≤ q + a) :
    ((q + a - b : ℕ) : ZMod q) = (a : ZMod q) - (b : ZMod q) := by
  rw [← ZMod.natCast_mod]
  exact zmod_sub_natCast_eq hb

private lemma craigLagrangeCoeff_zmod {q k s r : ℕ} (hq : q.Prime) (hr : r < k - 1)
    (hs : k - 1 ≤ s) (hsq : s < q - 1) :
    (craigLagrangeCoeff q k s r : ZMod q) =
      -((s + 1 : ℕ) : ZMod q) * ((r + 1 : ℕ) : ZMod q)⁻¹ *
        ∏ t ∈ Finset.range (k - 1),
          if t = r then (1 : ZMod q)
          else (((s : ZMod q) - (t : ZMod q)) * ((r : ZMod q) - (t : ZMod q))⁻¹) := by
  have : Fact q.Prime := ⟨hq⟩
  have hq_pos : 0 < q := hq.pos
  have hr_lt_q : r < q := by omega
  have hr1_ne : (((r + 1) % q : ℕ) : ZMod q) ≠ 0 := by
    rw [ZMod.natCast_mod, Ne, ZMod.natCast_eq_zero_iff]
    intro hdvd
    have hle : q ≤ r + 1 := Nat.le_of_dvd (by omega) hdvd
    omega
  have hinit_zmod :
      ((((q - (s + 1) % q) * natModInv q ((r + 1) % q)) % q : ℕ) : ZMod q) =
        -((s + 1 : ℕ) : ZMod q) * ((r + 1 : ℕ) : ZMod q)⁻¹ := by
    rw [ZMod.natCast_mod, Nat.cast_mul, natModInv_zmod hq _ hr1_ne]
    have hlt_q : (s + 1) % q < q := Nat.mod_lt _ hq_pos
    have hsub : ((q - (s + 1) % q : ℕ) : ZMod q) = -((s + 1 : ℕ) : ZMod q) := by
      rw [Nat.cast_sub hlt_q.le, ZMod.natCast_self, zero_sub, ZMod.natCast_mod]
    rw [hsub, ZMod.natCast_mod]
  let stepFn : ℕ → ℕ → ℕ := fun acc t ↦
    if t == r then acc
    else (acc * ((((q + s - t) % q) * natModInv q ((q + r - t) % q)) % q)) % q
  let zTerm : ℕ → ZMod q := fun t ↦
    if t = r then 1
    else (((s : ZMod q) - (t : ZMod q)) * ((r : ZMod q) - (t : ZMod q))⁻¹)
  have hfold : ∀ m ≤ k - 1, ∀ init : ℕ,
      (((List.range m).foldl stepFn init : ℕ) : ZMod q) =
        (init : ZMod q) * ∏ t ∈ Finset.range m, zTerm t := by
    intro m hm init
    induction m generalizing init with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        Finset.prod_range_succ]
      by_cases hmr : m = r
      · subst hmr
        simp only [stepFn, beq_self_eq_true, ↓reduceIte, zTerm]
        rw [ih (by omega), mul_one]
      · have hne_beq : (m == r) = false := beq_false_of_ne hmr
        have hm_lt_q : m < q := by omega
        have hden_ne : (((q + r - m) % q : ℕ) : ZMod q) ≠ 0 := by
          rw [zmod_sub_natCast_eq (by omega)]
          intro heq
          have hrm_eq : (r : ZMod q) = (m : ZMod q) := sub_eq_zero.mp heq
          have hr_mod : r % q = m % q := by
            have hv := congr_arg ZMod.val hrm_eq
            simpa only [ZMod.val_natCast] using hv
          rw [Nat.mod_eq_of_lt hr_lt_q, Nat.mod_eq_of_lt hm_lt_q] at hr_mod
          exact hmr hr_mod.symm
        have hstep_z : (stepFn ((List.range m).foldl stepFn init) m : ZMod q) =
            (((List.range m).foldl stepFn init : ℕ) : ZMod q) * zTerm m := by
          simp only [stepFn, hne_beq, Bool.false_eq_true, ↓reduceIte, zTerm, hmr,
            ZMod.natCast_mod, Nat.cast_mul, natModInv_zmod hq _ hden_ne]
          rw [zmod_sub_natCast_eq' (by omega), zmod_sub_natCast_eq' (by omega)]
        rw [hstep_z, ih (by omega), mul_assoc]
  unfold craigLagrangeCoeff
  rw [hfold (k - 1) le_rfl, hinit_zmod]

/-- Sum of `craigLagrangeCoeff q k j r` over `r < k - 1`, used for the last coordinate of
column `j` when `k - 1 ≤ j < q - 1`. -/
def craigColSumCoeff (q k j : ℕ) : ℕ :=
  (List.range (k - 1)).foldl (fun acc r ↦ acc + craigLagrangeCoeff q k j r) 0

/-- `(i, j)`-th integer entry of the explicit basis matrix for `craigLattice q k ⊔ ℤ·y`. -/
def craigExplicitEntry (q k j i : ℕ) : ℤ :=
  if j < k - 1 then
    if i == j then (q : ℤ) else if i == q - 1 then -(q : ℤ) else 0
  else if j < q - 1 then
    if i < k - 1 then (craigLagrangeCoeff q k j i : ℤ)
    else if i == j then 1
    else if i == q - 1 then -((1 : ℤ) + (craigColSumCoeff q k j : ℤ))
    else 0
  else
    if i < 2 * k then 1 else 0

/-- Explicit `q × q` integer basis matrix whose columns span `craigLattice q k ⊔ ℤ·y`. -/
def craigExplicitBasis (q k : ℕ) : Matrix (Fin q) (Fin q) ℤ :=
  Matrix.of fun i j ↦ craigExplicitEntry q k j.1 i.1

/-- Column-major flattened integer list representation of `craigExplicitBasis q k`. -/
def craigBasisList (q k : ℕ) : List ℤ :=
  (List.range q).flatMap fun j ↦ (List.range q).map fun i ↦ craigExplicitEntry q k j i

/-- Exact closed-form integer expression for `⌊(a / b : ℝ) * q^(1/4) / 2⌋₊` using integer
fourth roots (`natSqrtExec`). -/
def explicitWanK (a b q : ℕ) : ℕ :=
  natSqrtExec (natSqrtExec (a ^ 4 * q)) / (2 * b)

/-- Deterministic algorithm for Corollary 4.7 (`cor:explicit-construction`), taking `q` in unary
and emitting the flattened `q × q` integer basis matrix of `A_{q-1}^{(k)} + ℤ·y`. -/
def explicitWanCraigBasisList (a b q : ℕ) : List ℤ :=
  craigBasisList q (explicitWanK a b q)

/-- Explicit padded `n × n` integer basis matrix for Remark 4.8, embedding `craigExplicitBasis q k`
at `q = largestPrimeLEExec n`, `k = explicitWanK 1 2 q` and scaling the remaining `n - q` standard
basis vectors by `2 * q`. -/
def explicitPaddedEntry (n j i : ℕ) : ℤ :=
  let q := largestPrimeLEExec n
  let k := explicitWanK 1 2 q
  if j < q then
    if i < q then craigExplicitEntry q k j i else 0
  else
    if i == j then (2 * q : ℤ) else 0

/-- Explicit `n × n` integer basis matrix for Remark 4.8. -/
def explicitPaddedCraigBasis (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j ↦ explicitPaddedEntry n j.1 i.1

/-- Deterministic algorithm for Remark 4.8, taking `n` in unary and emitting the flattened
`n × n` integer basis matrix of the padded lattice. -/
def explicitPaddedCraigBasisList (n : ℕ) : List ℤ :=
  (List.range n).flatMap fun j ↦ (List.range n).map fun i ↦ explicitPaddedEntry n j i

/-- Definitional equation for `craigLagrangeCoeff`. -/
theorem craigLagrangeCoeff_def (q k s r : ℕ) :
    craigLagrangeCoeff q k s r =
      (List.range (k - 1)).foldl
        (fun acc t ↦ if t == r then acc else
          (acc * ((((q + s - t) % q) * natModInv q ((q + r - t) % q)) % q)) % q)
        (((q - (s + 1) % q) * natModInv q ((r + 1) % q)) % q) := by
  unfold craigLagrangeCoeff; rfl

/-- Definitional equation for `craigColSumCoeff`. -/
theorem craigColSumCoeff_def (q k j : ℕ) :
    craigColSumCoeff q k j =
      (List.range (k - 1)).foldl (fun acc r ↦ acc + craigLagrangeCoeff q k j r) 0 := by
  unfold craigColSumCoeff; rfl

/-- Definitional equation for `craigExplicitEntry`. -/
theorem craigExplicitEntry_def (q k j i : ℕ) :
    craigExplicitEntry q k j i =
      (if j < k - 1 then
        if i == j then (q : ℤ) else if i == q - 1 then -(q : ℤ) else 0
      else if j < q - 1 then
        if i < k - 1 then (craigLagrangeCoeff q k j i : ℤ)
        else if i == j then 1
        else if i == q - 1 then -((1 : ℤ) + (craigColSumCoeff q k j : ℤ))
        else 0
      else if i < 2 * k then 1 else 0) := by
  unfold craigExplicitEntry; rfl

/-- Entrywise definitional equation for `craigExplicitBasis`. -/
theorem craigExplicitBasis_apply (q k : ℕ) (i j : Fin q) :
    craigExplicitBasis q k i j = craigExplicitEntry q k j.1 i.1 := by
  unfold craigExplicitBasis; rfl

/-- Definitional equation for `craigBasisList`. -/
theorem craigBasisList_def (q k : ℕ) :
    craigBasisList q k =
      (List.range q).flatMap fun j ↦ (List.range q).map fun i ↦ craigExplicitEntry q k j i := by
  unfold craigBasisList; rfl

/-- `craigBasisList q k` is the column-major flattened list of `craigExplicitBasis q k`. -/
theorem craigBasisList_eq_flatten_cols (q k : ℕ) :
    craigBasisList q k =
      (List.finRange q).flatMap (fun j ↦ (List.finRange q).map fun i ↦
        craigExplicitBasis q k i j) := by
  have hr : (List.finRange q).map Fin.val = List.range q := by
    refine List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [craigBasisList_def, ← hr, List.flatMap_map]
  congr 1; funext j; rw [List.map_map]; simp [craigExplicitBasis_apply]

/-- Definitional equation for `explicitWanK`. -/
theorem explicitWanK_def (a b q : ℕ) :
    explicitWanK a b q = natSqrtExec (natSqrtExec (a ^ 4 * q)) / (2 * b) := by
  unfold explicitWanK; rfl

/-- Definitional equation for `explicitWanCraigBasisList`. -/
theorem explicitWanCraigBasisList_def (a b q : ℕ) :
    explicitWanCraigBasisList a b q = craigBasisList q (explicitWanK a b q) := by
  unfold explicitWanCraigBasisList; rfl

/-- Definitional equation for `explicitPaddedEntry`. -/
theorem explicitPaddedEntry_def (n j i : ℕ) :
    explicitPaddedEntry n j i =
      (let q := largestPrimeLEExec n
       let k := explicitWanK 1 2 q
       if j < q then if i < q then craigExplicitEntry q k j i else 0
       else if i == j then (2 * q : ℤ) else 0) := by
  unfold explicitPaddedEntry; rfl

/-- Entrywise definitional equation for `explicitPaddedCraigBasis`. -/
theorem explicitPaddedCraigBasis_apply (n : ℕ) (i j : Fin n) :
    explicitPaddedCraigBasis n i j = explicitPaddedEntry n j.1 i.1 := by
  unfold explicitPaddedCraigBasis; rfl

/-- Definitional equation for `explicitPaddedCraigBasisList`. -/
theorem explicitPaddedCraigBasisList_def (n : ℕ) :
    explicitPaddedCraigBasisList n =
      (List.range n).flatMap fun j ↦ (List.range n).map fun i ↦ explicitPaddedEntry n j i := by
  unfold explicitPaddedCraigBasisList; rfl

/-- `explicitPaddedCraigBasisList n` is the column-major flattened list of
`explicitPaddedCraigBasis n`. -/
theorem explicitPaddedCraigBasisList_eq_flatten_cols (n : ℕ) :
    explicitPaddedCraigBasisList n =
      (List.finRange n).flatMap (fun j ↦ (List.finRange n).map fun i ↦
        explicitPaddedCraigBasis n i j) := by
  have hr : (List.finRange n).map Fin.val = List.range n := by
    refine List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [explicitPaddedCraigBasisList_def, ← hr, List.flatMap_map]
  congr 1; funext j; rw [List.map_map]; simp [explicitPaddedCraigBasis_apply]

theorem craigBasisList_length (q k : ℕ) : (craigBasisList q k).length = q * q := by
  unfold craigBasisList
  simp [List.length_flatMap, List.map_const', List.sum_replicate, smul_eq_mul]

theorem explicitPaddedCraigBasisList_length (n : ℕ) :
    (explicitPaddedCraigBasisList n).length = n * n := by
  unfold explicitPaddedCraigBasisList
  simp [List.length_flatMap, List.map_const', List.sum_replicate, smul_eq_mul]

theorem explicitWanK_eq_floor {a b q : ℕ} (hb : 0 < b) :
    explicitWanK a b q = ⌊((a : ℝ) / (b : ℝ)) * (q : ℝ) ^ (1 / 4 : ℝ) / 2⌋₊ := by
  unfold explicitWanK
  rw [natSqrtExec_eq, natSqrtExec_eq]
  set m : ℕ := Nat.sqrt (Nat.sqrt (a ^ 4 * q))
  have hx0 : 0 ≤ (a : ℝ) * (q : ℝ) ^ (1 / 4 : ℝ) := by positivity
  have hm_eq : m = ⌊(a : ℝ) * (q : ℝ) ^ (1 / 4 : ℝ)⌋₊ := by
    rw [eq_comm, Nat.floor_eq_iff (R := ℝ) hx0]
    refine ⟨?_, ?_⟩
    · have hm4 : m ^ 4 ≤ a ^ 4 * q := by
        have hsqrt1 : m ^ 2 ≤ Nat.sqrt (a ^ 4 * q) := by simpa only [sq] using Nat.sqrt_le _
        have hsqrt2 : (Nat.sqrt (a ^ 4 * q)) ^ 2 ≤ a ^ 4 * q := by
          simpa only [sq] using Nat.sqrt_le _
        calc m ^ 4 = (m ^ 2) ^ 2 := by ring
          _ ≤ (Nat.sqrt (a ^ 4 * q)) ^ 2 := Nat.pow_le_pow_left hsqrt1 2
          _ ≤ a ^ 4 * q := hsqrt2
      have hm4_r : ((m : ℝ) ^ 4) ≤ (a : ℝ) ^ 4 * (q : ℝ) := by exact_mod_cast hm4
      have hrhs4 : ((a : ℝ) * (q : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = (a : ℝ) ^ 4 * (q : ℝ) := by
        rw [mul_pow, ← Real.rpow_natCast ((q : ℝ) ^ (1 / 4 : ℝ)) 4,
          ← Real.rpow_mul (Nat.cast_nonneg q)]
        norm_num
      have hm_le : (m : ℝ) ^ 4 ≤ ((a : ℝ) * (q : ℝ) ^ (1 / 4 : ℝ)) ^ 4 := by linarith
      exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hm_le
    · have hgt : a ^ 4 * q < (m + 1) ^ 4 := by
        have h1 : Nat.sqrt (a ^ 4 * q) < (m + 1) ^ 2 := by
          simpa only [sq] using Nat.lt_succ_sqrt _
        have h2 : a ^ 4 * q < (Nat.sqrt (a ^ 4 * q) + 1) ^ 2 := by
          simpa only [sq] using Nat.lt_succ_sqrt _
        have h3 : Nat.sqrt (a ^ 4 * q) + 1 ≤ (m + 1) ^ 2 := h1
        exact lt_of_lt_of_le h2 (by nlinarith)
      have hgt_r : (a : ℝ) ^ 4 * (q : ℝ) < ((m : ℝ) + 1) ^ 4 := by
        have hcast : ((a : ℝ) ^ 4 * (q : ℝ)) < ((m + 1 : ℕ) : ℝ) ^ 4 := by exact_mod_cast hgt
        push_cast at hcast
        exact hcast
      have hlhs4 : ((a : ℝ) * (q : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = (a : ℝ) ^ 4 * (q : ℝ) := by
        rw [mul_pow, ← Real.rpow_natCast ((q : ℝ) ^ (1 / 4 : ℝ)) 4,
          ← Real.rpow_mul (Nat.cast_nonneg q)]
        norm_num
      rw [← hlhs4] at hgt_r
      by_contra hle
      push Not at hle
      have hpow := pow_le_pow_left₀ (by positivity) hle 4
      linarith
  have hdiv_eq : ((a : ℝ) / (b : ℝ)) * (q : ℝ) ^ (1 / 4 : ℝ) / 2 =
      ((a : ℝ) * (q : ℝ) ^ (1 / 4 : ℝ)) / ((2 * b : ℕ) : ℝ) := by
    push_cast
    ring
  rw [hdiv_eq]
  have hn0 : (0 : ℝ) < ((2 * b : ℕ) : ℝ) := by positivity
  rw [eq_comm, Nat.floor_eq_iff (R := ℝ) (by positivity)]
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ hn0]
    have hfloor_le : (m : ℝ) ≤ (a : ℝ) * (q : ℝ) ^ (1 / 4 : ℝ) := by
      rw [hm_eq]; exact Nat.floor_le hx0
    calc ((m / (2 * b) : ℕ) : ℝ) * ((2 * b : ℕ) : ℝ)
        = (((m / (2 * b)) * (2 * b) : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ (m : ℝ) := by exact_mod_cast Nat.div_mul_le_self m (2 * b)
      _ ≤ (a : ℝ) * (q : ℝ) ^ (1 / 4 : ℝ) := hfloor_le
  · rw [div_lt_iff₀ hn0]
    have hdiv : m + 1 ≤ (m / (2 * b) + 1) * (2 * b) := by
      have hm := Nat.div_add_mod m (2 * b)
      have hmod := Nat.mod_lt m (by positivity : 0 < 2 * b)
      calc m + 1 ≤ (2 * b) * (m / (2 * b)) + 2 * b := by omega
        _ = (m / (2 * b) + 1) * (2 * b) := by ring
    have hlt_floor : (a : ℝ) * (q : ℝ) ^ (1 / 4 : ℝ) < ((m + 1 : ℕ) : ℝ) := by
      rw [hm_eq, Nat.cast_add, Nat.cast_one]
      exact Nat.lt_floor_add_one _
    have hdiv_r : ((m + 1 : ℕ) : ℝ) ≤ (((m / (2 * b) + 1) * (2 * b) : ℕ) : ℝ) := by
      exact_mod_cast hdiv
    calc (a : ℝ) * (q : ℝ) ^ (1 / 4 : ℝ)
        < ((m + 1 : ℕ) : ℝ) := hlt_floor
      _ ≤ (((m / (2 * b) + 1) * (2 * b) : ℕ) : ℝ) := hdiv_r
      _ = (((m / (2 * b) : ℕ) : ℝ) + 1) * ((2 * b : ℕ) : ℝ) := by push_cast; rfl

end ExplicitBasis

/-! ### Algebraic Correctness of `craigExplicitBasis` and `explicitPaddedCraigBasis` -/

section BasisProofs

private lemma sum_fin_lt_eq_fin_sub {α : Type*} [AddCommMonoid α] {q k : ℕ} (hkq : k ≤ q)
    (f : Fin q → α) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin q ↦ i.1 < k), f i) =
      ∑ r : Fin k, f ⟨r.1, lt_of_lt_of_le r.2 hkq⟩ := by
  refine Finset.sum_bij (fun (i : Fin q) hi ↦ (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin k))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Fin.ext (congr_arg (Fin.val : Fin k → ℕ) h))
    (fun r _ ↦ ⟨⟨r.1, lt_of_lt_of_le r.2 hkq⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2⟩,
      Fin.ext rfl⟩)
    (fun _ _ ↦ rfl)

private lemma craigColSumCoeff_eq (q k j : ℕ) :
    craigColSumCoeff q k j = ∑ r ∈ Finset.range (k - 1), craigLagrangeCoeff q k j r := by
  unfold craigColSumCoeff
  have hgen : ∀ n : ℕ, ∀ init : ℕ,
      (List.range n).foldl (fun acc r ↦ acc + craigLagrangeCoeff q k j r) init =
        init + ∑ r ∈ Finset.range n, craigLagrangeCoeff q k j r := by
    intro n
    induction n with
    | zero => intro init; simp
    | succ n ih =>
      intro init
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
        Finset.sum_range_succ, add_assoc]
  rw [hgen (k - 1) 0, zero_add]

private lemma sum_craigExplicitBasis_col {q k : ℕ} (hq : 2 ≤ q) (hk1 : 1 ≤ k) (h2kq : 2 * k ≤ q)
    (j : Fin q) (hj : j.1 < q - 1) :
    ∑ i : Fin q, (craigExplicitBasis q k i j) = 0 := by
  have hk_lt_q : k - 1 < q - 1 := by omega
  by_cases hjk : j.1 < k - 1
  · have hentry : ∀ i : Fin q, craigExplicitBasis q k i j =
        (if i = j then (q : ℤ) else 0) +
          if i = ⟨q - 1, by omega⟩ then -(q : ℤ) else 0 := fun i ↦ by
      rw [craigExplicitBasis_apply, craigExplicitEntry_def]
      simp only [hjk, ↓reduceIte, beq_iff_eq]
      by_cases hij : i = j
      · rw [hij]
        have hne : j.1 ≠ q - 1 := by omega
        have hneq : j ≠ ⟨q - 1, by omega⟩ := fun h ↦ hne (congr_arg Fin.val h)
        simp [hneq]
      · have hne : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
        by_cases hiq : i.1 = q - 1
        · have hieq : i = ⟨q - 1, by omega⟩ := Fin.ext hiq
          have hne_val : q - 1 ≠ j.1 := by omega
          have hne_fin : (⟨q - 1, by omega⟩ : Fin q) ≠ j := fun h ↦ hne_val (congr_arg Fin.val h)
          simp [hieq, hne_val, hne_fin]
        · have hneq : i ≠ ⟨q - 1, by omega⟩ := fun h ↦ hiq (congr_arg Fin.val h)
          simp [hij, hne, hiq, hneq]
    simp only [hentry, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  · have hsum_coeff :
        ∑ i : Fin q, (if i.1 < k - 1 then (craigLagrangeCoeff q k j.1 i.1 : ℤ) else 0) =
          (craigColSumCoeff q k j.1 : ℤ) := by
      rw [craigColSumCoeff_eq, Nat.cast_sum, ← Fin.sum_univ_eq_sum_range, ← Finset.sum_filter]
      exact sum_fin_lt_eq_fin_sub (by omega : k - 1 ≤ q) _
    have h1 : ∀ i : Fin q, craigExplicitBasis q k i j =
        (if i.1 < k - 1 then (craigLagrangeCoeff q k j.1 i.1 : ℤ) else 0) +
        (if i = j then (1 : ℤ) else 0) +
        (if i = ⟨q - 1, by omega⟩ then -((1 : ℤ) + (craigColSumCoeff q k j.1 : ℤ)) else 0) := by
      intro i
      rw [craigExplicitBasis_apply, craigExplicitEntry_def]
      simp only [hjk, hj, ↓reduceIte, beq_iff_eq]
      by_cases hik : i.1 < k - 1
      · have hij : i ≠ j := fun h ↦ hjk (h ▸ hik)
        have hiq' : i.1 ≠ q - 1 := by omega
        have hiq : i ≠ ⟨q - 1, by omega⟩ := fun h ↦ hiq' (congr_arg Fin.val h)
        simp [hik, hij, hiq]
      · by_cases hij : i = j
        · rw [hij]
          have hjq : j ≠ ⟨q - 1, by omega⟩ :=
            fun h ↦ (by omega : j.1 ≠ q - 1) (congr_arg Fin.val h)
          simp [hjk, hjq]
        · have hij' : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
          by_cases hiq' : i.1 = q - 1
          · have hiq : i = ⟨q - 1, by omega⟩ := Fin.ext hiq'
            have hlt_q1 : ¬ q - 1 < k - 1 := by omega
            have hneq_val : q - 1 ≠ j.1 := fun h ↦ hij' (hiq'.trans h)
            have hneq_fin : (⟨q - 1, by omega⟩ : Fin q) ≠ j :=
              fun h ↦ hneq_val (congr_arg Fin.val h)
            simp [hiq, hlt_q1, hneq_val, hneq_fin]
          · have hiq : i ≠ ⟨q - 1, by omega⟩ := fun h ↦ hiq' (congr_arg Fin.val h)
            simp [hik, hij, hij', hiq, hiq']
    simp only [h1, Finset.sum_add_distrib, hsum_coeff, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
    ring

private lemma lagrange_basis_eval_sum {F : Type*} [Field F] {k : ℕ} (_hk : 1 ≤ k)
    (nodes : Fin (k - 1) → F) (hnodes : Function.Injective nodes) (x : F) :
    ∀ d : ℕ, d < k - 1 →
      ∑ r : Fin (k - 1), (nodes r) ^ d *
        (∏ t ∈ Finset.univ.erase r, (x - nodes t) * (nodes r - nodes t)⁻¹) = x ^ d := by
  intro d hd
  by_cases hkr : k - 1 = 0
  · omega
  let P : Polynomial F := Polynomial.X ^ d
  have hP_deg : P.degree < (Finset.univ : Finset (Fin (k - 1))).card := by
    rw [Finset.card_fin]
    exact lt_of_le_of_lt (Polynomial.degree_X_pow_le d) (WithBot.coe_lt_coe.mpr hd)
  have hlag := (Lagrange.eq_interpolate (s := Finset.univ) (v := nodes) (f := P)
    hnodes.injOn hP_deg).symm
  have heval := congr_arg (Polynomial.eval x) hlag
  rw [Lagrange.interpolate_apply, ← Polynomial.coe_evalRingHom, map_sum] at heval
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_X_pow, P] at heval
  rw [← heval]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Lagrange.basis, Polynomial.eval_prod]
  congr 1
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  simp only [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
    Polynomial.eval_X, mul_comm]

private lemma craigExplicitBasis_col_mem_craigLattice {q k : ℕ} (hq : q.Prime)
    (hk1 : 1 ≤ k) (h2kq : 2 * k ≤ q) (j : Fin q) (hj : j.1 < q - 1) :
    (fun i : Fin q ↦ (craigExplicitBasis q k i j : ℝ)) ∈ craigLattice q k := by
  have : Fact q.Prime := ⟨hq⟩
  have hq2 : 2 ≤ q := hq.two_le
  rw [mem_craigLattice_iff]
  refine ⟨fun i ↦ craigExplicitBasis q k i j, fun _ ↦ rfl,
    sum_craigExplicitBasis_col hq2 hk1 h2kq j hj, fun d hd1 ↦ ?_⟩
  by_cases hjk : j.1 < k - 1
  · have hzero : ∀ i : Fin q, (craigExplicitBasis q k i j : ZMod q) = 0 := fun i ↦ by
      rw [craigExplicitBasis_apply, craigExplicitEntry_def]
      simp only [hjk, ↓reduceIte]
      by_cases hi1 : (i.1 == j.1) = true
      · simp [hi1]
      · by_cases hi2 : (i.1 == q - 1) = true
        · simp [hi1, hi2]
        · simp [hi1, hi2]
    simp [hzero]
  · have hq_zmod : (((q - 1 + 1 : ℕ) : ZMod q) ^ d.1) = 0 := by
      have h1 : q - 1 + 1 = q := by omega
      rw [h1, ZMod.natCast_self, zero_pow (by omega)]
    have hsplit_sum :
        (∑ i : Fin q, (((i.1 + 1 : ℕ) : ZMod q) ^ d.1) * (craigExplicitBasis q k i j : ZMod q)) =
          (((j.1 + 1 : ℕ) : ZMod q) ^ d.1) +
            ∑ r : Fin (k - 1),
              (((r.1 + 1 : ℕ) : ZMod q) ^ d.1) *
                (craigLagrangeCoeff q k j.1 r.1 : ZMod q) := by
      have h1 : ∀ i : Fin q,
          (((i.1 + 1 : ℕ) : ZMod q) ^ d.1) * (craigExplicitBasis q k i j : ZMod q) =
            (if i.1 < k - 1 then
              (((i.1 + 1 : ℕ) : ZMod q) ^ d.1) * (craigLagrangeCoeff q k j.1 i.1 : ZMod q)
            else 0) +
            (if i = j then (((j.1 + 1 : ℕ) : ZMod q) ^ d.1) else 0) +
            (if i = ⟨q - 1, by omega⟩ then
              (((q - 1 + 1 : ℕ) : ZMod q) ^ d.1) *
                (-((1 : ZMod q) + (craigColSumCoeff q k j.1 : ZMod q)))
            else 0) := by
        intro i
        rw [craigExplicitBasis_apply, craigExplicitEntry_def]
        simp only [hjk, hj, ↓reduceIte, beq_iff_eq]
        by_cases hik : i.1 < k - 1
        · have hij : i ≠ j := fun h ↦ hjk (h ▸ hik)
          have hiq' : i.1 ≠ q - 1 := by omega
          have hiq : i ≠ ⟨q - 1, by omega⟩ := fun h ↦ hiq' (congr_arg Fin.val h)
          simp [hik, hij, hiq]
        · by_cases hij : i = j
          · rw [hij]
            have hjq : j ≠ ⟨q - 1, by omega⟩ :=
              fun h ↦ (by omega : j.1 ≠ q - 1) (congr_arg Fin.val h)
            simp [hjk, hjq]
          · have hij' : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
            by_cases hiq' : i.1 = q - 1
            · have hiq : i = ⟨q - 1, by omega⟩ := Fin.ext hiq'
              have hlt_q1 : ¬ q - 1 < k - 1 := by omega
              have hneq_val : q - 1 ≠ j.1 := fun h ↦ hij' (hiq'.trans h)
              have hneq_fin : (⟨q - 1, by omega⟩ : Fin q) ≠ j :=
                fun h ↦ hneq_val (congr_arg Fin.val h)
              simp only [hiq, hlt_q1, hneq_val, hneq_fin, ↓reduceIte]
              push_cast
              ring
            · have hiq : i ≠ ⟨q - 1, by omega⟩ := fun h ↦ hiq' (congr_arg Fin.val h)
              simp [hik, hij, hij', hiq, hiq']
      simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        hq_zmod, zero_mul, add_zero]
      have hhead :
          (∑ i : Fin q, if i.1 < k - 1 then
            (((i.1 + 1 : ℕ) : ZMod q) ^ d.1) * (craigLagrangeCoeff q k j.1 i.1 : ZMod q)
          else 0) =
            ∑ r : Fin (k - 1),
              (((r.1 + 1 : ℕ) : ZMod q) ^ d.1) * (craigLagrangeCoeff q k j.1 r.1 : ZMod q) := by
        rw [← Finset.sum_filter]
        exact sum_fin_lt_eq_fin_sub (by omega : k - 1 ≤ q) _
      rw [hhead, add_comm]
    rw [hsplit_sum]
    let nodes : Fin (k - 1) → ZMod q := fun t ↦ ((t.1 + 1 : ℕ) : ZMod q)
    have hnodes : Function.Injective nodes := fun t₁ t₂ h ↦ by
      have hv := congr_arg ZMod.val h
      simp only [nodes, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : t₁.1 + 1 < q),
        Nat.mod_eq_of_lt (by omega : t₂.1 + 1 < q)] at hv
      exact Fin.ext (by omega)
    have hlag := lagrange_basis_eval_sum hk1 nodes hnodes ((j.1 + 1 : ℕ) : ZMod q) (d.1 - 1)
      (by omega)
    have hterm : ∀ r : Fin (k - 1),
        (((r.1 + 1 : ℕ) : ZMod q) ^ d.1) * (craigLagrangeCoeff q k j.1 r.1 : ZMod q) =
          -((j.1 + 1 : ℕ) : ZMod q) * ((nodes r) ^ (d.1 - 1) *
            ∏ t ∈ Finset.univ.erase r,
              (((j.1 + 1 : ℕ) : ZMod q) - nodes t) * (nodes r - nodes t)⁻¹) := by
      intro r
      rw [craigLagrangeCoeff_zmod hq r.2 (by omega) hj]
      have hr1_ne : (((r.1 + 1 : ℕ) : ZMod q)) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        intro hdvd
        have := Nat.le_of_dvd (by omega) hdvd
        omega
      have hpow_split : (((r.1 + 1 : ℕ) : ZMod q) ^ d.1) =
          (((r.1 + 1 : ℕ) : ZMod q)) * (((r.1 + 1 : ℕ) : ZMod q)) ^ (d.1 - 1) := by
        conv_lhs => rw [show d.1 = 1 + (d.1 - 1) by omega, pow_add, pow_one]
      have hprod_eq :
          (∏ t ∈ Finset.range (k - 1),
            if t = r.1 then (1 : ZMod q)
            else (((j.1 : ZMod q) - (t : ZMod q)) * ((r.1 : ZMod q) - (t : ZMod q))⁻¹)) =
            ∏ t ∈ Finset.univ.erase r,
              (((j.1 + 1 : ℕ) : ZMod q) - nodes t) * (nodes r - nodes t)⁻¹ := by
        rw [← Fin.prod_univ_eq_prod_range,
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
        simp only [↓reduceIte, one_mul]
        refine Finset.prod_congr rfl fun t ht ↦ ?_
        have htr : t ≠ r := Finset.ne_of_mem_erase ht
        simp only [Fin.val_inj, htr, ↓reduceIte, nodes]
        push_cast
        ring_nf
      rw [hprod_eq, hpow_split]
      have hcancel : (((r.1 + 1 : ℕ) : ZMod q)) * (((r.1 + 1 : ℕ) : ZMod q))⁻¹ = 1 :=
        mul_inv_cancel₀ hr1_ne
      calc
        ((r.1 + 1 : ℕ) : ZMod q) * ((r.1 + 1 : ℕ) : ZMod q) ^ (d.1 - 1) *
            (-((j.1 + 1 : ℕ) : ZMod q) * ((r.1 + 1 : ℕ) : ZMod q)⁻¹ *
              ∏ t ∈ Finset.univ.erase r,
                (((j.1 + 1 : ℕ) : ZMod q) - nodes t) * (nodes r - nodes t)⁻¹)
            = (((r.1 + 1 : ℕ) : ZMod q) * ((r.1 + 1 : ℕ) : ZMod q)⁻¹) *
                (-((j.1 + 1 : ℕ) : ZMod q) * ((nodes r) ^ (d.1 - 1) *
                  ∏ t ∈ Finset.univ.erase r,
                    (((j.1 + 1 : ℕ) : ZMod q) - nodes t) * (nodes r - nodes t)⁻¹)) := by
              simp only [nodes]; ring
        _ = -((j.1 + 1 : ℕ) : ZMod q) * ((nodes r) ^ (d.1 - 1) *
              ∏ t ∈ Finset.univ.erase r,
                (((j.1 + 1 : ℕ) : ZMod q) - nodes t) * (nodes r - nodes t)⁻¹) := by
              rw [hcancel, one_mul]
    simp_rw [hterm, ← Finset.mul_sum, hlag]
    have hpow_j : (((j.1 + 1 : ℕ) : ZMod q) ^ d.1) =
        ((j.1 + 1 : ℕ) : ZMod q) * ((j.1 + 1 : ℕ) : ZMod q) ^ (d.1 - 1) := by
      conv_lhs => rw [show d.1 = 1 + (d.1 - 1) by omega, pow_add, pow_one]
    rw [hpow_j]
    ring

private lemma craigExplicitBasis_last_col {q k : ℕ} (hq : 2 ≤ q) (h2kq : 2 * k ≤ q) :
    (fun i : Fin q ↦ (craigExplicitBasis q k i ⟨q - 1, by omega⟩ : ℝ)) =
      prefixBinaryVec q (2 * k) := by
  funext i
  rw [craigExplicitBasis_apply, craigExplicitEntry_def, prefixBinaryVec_apply]
  have h1 : ¬ q - 1 < k - 1 := by omega
  have h2 : ¬ q - 1 < q - 1 := lt_irrefl _
  simp only [h1, h2, ↓reduceIte]
  split_ifs <;> simp

private lemma dual_zero_mem_craig_mod {q k : ℕ} (hq : q.Prime) (hk1 : 1 ≤ k) (h2kq : 2 * k ≤ q)
    (v : Fin q → ℤ) (_hv_sum : ∑ i : Fin q, v i = 0)
    (hv_mod : ∀ d : Fin k, 1 ≤ d.1 →
      ∑ i : Fin q, (((i.1 + 1 : ℕ) : ZMod q) ^ d.1) * (v i : ZMod q) = 0)
    (hv_mid : ∀ s : Fin q, k - 1 ≤ s.1 → s.1 < q - 1 → v s = 0)
    (r₀ : Fin (k - 1)) :
    (q : ℤ) ∣ v ⟨r₀.1, by omega⟩ := by
  have : Fact q.Prime := ⟨hq⟩
  have hq2 : 2 ≤ q := hq.two_le
  let nodes : Fin (k - 1) → ZMod q := fun t ↦ ((t.1 + 1 : ℕ) : ZMod q)
  let Q : Polynomial (ZMod q) :=
    Polynomial.X * ∏ t ∈ Finset.univ.erase r₀, (Polynomial.X - Polynomial.C (nodes t))
  have hQ_coeff0 : Q.coeff 0 = 0 := by simp [Q]
  have hQ_deg : Q.natDegree ≤ k - 1 := by
    dsimp [Q]
    have hk2 : 2 ≤ k := by have := r₀.2; omega
    have hmul := Polynomial.natDegree_mul_le (p := Polynomial.X)
      (q := ∏ t ∈ Finset.univ.erase r₀, (Polynomial.X - Polynomial.C (nodes t)))
    have hprod := Polynomial.natDegree_prod_le (Finset.univ.erase r₀)
      (fun t ↦ Polynomial.X - Polynomial.C (nodes t))
    have hcard : (Finset.univ.erase r₀).card = k - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
      omega
    have hdeg1 : ∑ t ∈ Finset.univ.erase r₀,
        (Polynomial.X - Polynomial.C (nodes t)).natDegree ≤ k - 2 := by
      calc ∑ t ∈ Finset.univ.erase r₀, (Polynomial.X - Polynomial.C (nodes t)).natDegree
          ≤ ∑ _t ∈ Finset.univ.erase r₀, (1 : ℕ) :=
            Finset.sum_le_sum (f := fun t ↦ (Polynomial.X - Polynomial.C (nodes t)).natDegree)
              (g := fun _ ↦ 1) fun _ _ ↦ Polynomial.natDegree_X_sub_C_le _
        _ = k - 2 := by rw [Finset.sum_const, smul_eq_mul, mul_one, hcard]
    have hX : (Polynomial.X : Polynomial (ZMod q)).natDegree ≤ 1 :=
      Polynomial.natDegree_X_le
    omega
  have hsum_zero : ∑ r : Fin (k - 1), Q.eval (nodes r) * (v ⟨r.1, by omega⟩ : ZMod q) = 0 := by
    have hQ_expand : ∀ r : Fin (k - 1),
        Q.eval (nodes r) =
          ∑ d ∈ Finset.range (k - 1), Q.coeff (d + 1) * (nodes r) ^ (d + 1) := by
      intro r
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hQ_deg), Finset.sum_range_succ']
      simp [hQ_coeff0]
    simp_rw [hQ_expand, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun d hd ↦ ?_
    have hd_lt : d < k - 1 := Finset.mem_range.mp hd
    have hmul_sum :
        (∑ r : Fin (k - 1), Q.coeff (d + 1) * (nodes r) ^ (d + 1) *
          (v ⟨r.1, by omega⟩ : ZMod q)) =
          Q.coeff (d + 1) *
            ∑ r : Fin (k - 1), ((nodes r) ^ (d + 1)) * (v ⟨r.1, by omega⟩ : ZMod q) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hmul_sum]
    have hmod_d := hv_mod ⟨d + 1, by omega⟩ (by simp)
    have hcollapse :
        (∑ i : Fin q, (((i.1 + 1 : ℕ) : ZMod q) ^ (d + 1)) * (v i : ZMod q)) =
          ∑ r : Fin (k - 1), ((nodes r) ^ (d + 1)) * (v ⟨r.1, by omega⟩ : ZMod q) := by
      have hvanish : ∀ i : Fin q, ¬ (i.1 < k - 1) →
          (((i.1 + 1 : ℕ) : ZMod q) ^ (d + 1)) * (v i : ZMod q) = 0 := by
        intro i hi
        by_cases hi_q1 : i.1 < q - 1
        · rw [hv_mid i (by omega) hi_q1, Int.cast_zero, mul_zero]
        · have hi_lt := i.2
          have hi_eq : i.1 = q - 1 := by omega
          have h0 : ((i.1 + 1 : ℕ) : ZMod q) = 0 := by
            rw [hi_eq, show q - 1 + 1 = q by omega, ZMod.natCast_self]
          simp [h0]
      rw [← Finset.sum_filter_of_ne (fun i _ hne ↦ by_contra fun hi ↦ hne (hvanish i hi))]
      exact sum_fin_lt_eq_fin_sub (by omega : k - 1 ≤ q) _
    rw [← hcollapse, hmod_d, mul_zero]
  have hsingle : Q.eval (nodes r₀) * (v ⟨r₀.1, by omega⟩ : ZMod q) = 0 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r₀)] at hsum_zero
    have hrest : ∑ r ∈ Finset.univ.erase r₀,
        Q.eval (nodes r) * (v ⟨r.1, by omega⟩ : ZMod q) = 0 := by
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hne : r ≠ r₀ := Finset.ne_of_mem_erase hr
      have hprod0 : (∏ t ∈ Finset.univ.erase r₀, (nodes r - nodes t)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩) (sub_self _)
      simp [Q, Polynomial.eval_prod, hprod0]
    simpa [hrest] using hsum_zero
  have hQ_ne : Q.eval (nodes r₀) ≠ 0 := by
    simp only [Q, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_prod,
      Polynomial.eval_sub, Polynomial.eval_C, mul_ne_zero_iff]
    refine ⟨?_, Finset.prod_ne_zero_iff.mpr fun t ht ↦ ?_⟩
    · rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hdvd
      have := Nat.le_of_dvd (by omega) hdvd
      omega
    · have htr : t ≠ r₀ := Finset.ne_of_mem_erase ht
      intro hsub
      have hv := congr_arg ZMod.val (sub_eq_zero.mp hsub)
      simp only [nodes, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : r₀.1 + 1 < q),
        Nat.mod_eq_of_lt (by omega : t.1 + 1 < q)] at hv
      exact htr (Fin.ext (by omega))
  have hv_zmod : (v ⟨r₀.1, by omega⟩ : ZMod q) = 0 :=
    (mul_eq_zero.mp hsingle).resolve_left hQ_ne
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hv_zmod

/-- The columns of `craigExplicitBasis q k` span `craigLattice q k ⊔ ℤ·y` over `ℤ`. -/
theorem colLatticeSubmodule_craigExplicitBasis {q k : ℕ} (hq : q.Prime) (hk1 : 1 ≤ k)
    (h2kq : 2 * k ≤ q) :
    colLatticeSubmodule ((craigExplicitBasis q k).map Int.cast) =
      craigLattice q k ⊔ Submodule.span ℤ {prefixBinaryVec q (2 * k)} := by
  have hq2 : 2 ≤ q := hq.two_le
  have hq1_lt : q - 1 < q := by omega
  set B : Matrix (Fin q) (Fin q) ℝ := (craigExplicitBasis q k).map Int.cast
  apply le_antisymm
  · rw [colLatticeSubmodule_def, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    by_cases hj : j.1 < q - 1
    · exact Submodule.mem_sup_left (craigExplicitBasis_col_mem_craigLattice hq hk1 h2kq j hj)
    · have hjlt := j.2
      have hjeq : j = ⟨q - 1, hq1_lt⟩ :=
        Fin.ext (Nat.le_antisymm (Nat.le_pred_of_lt hjlt) (not_lt.mp hj))
      rw [hjeq]
      refine Submodule.mem_sup_right (Submodule.subset_span ?_)
      rw [Set.mem_singleton_iff]
      ext i
      exact congr_fun (craigExplicitBasis_last_col hq2 h2kq) i
  · refine sup_le ?_ ?_
    · intro x hx
      obtain ⟨v, hxv, hv_sum, hv_mod⟩ := mem_craigLattice_iff.mp hx
      let coeff_s : Fin q → ℤ := fun s ↦ if k - 1 ≤ s.1 ∧ s.1 < q - 1 then v s else 0
      let v₁ : Fin q → ℤ := fun i ↦
        v i - ∑ s : Fin q, coeff_s s * craigExplicitBasis q k i s
      have hv₁_mid : ∀ s : Fin q, k - 1 ≤ s.1 → s.1 < q - 1 → v₁ s = 0 := by
        intro s hs1 hs2
        dsimp [v₁]
        have hcol_at : ∀ t : Fin q, coeff_s t * craigExplicitBasis q k s t =
            if t = s then v s else 0 := by
          intro t
          by_cases hts : t = s
          · rw [hts]
            have hnot_lt : ¬ s.1 < k - 1 := by omega
            have hs_lt_q1 : s.1 < q - 1 := hs2
            have hs_ge : k - 1 ≤ s.1 := hs1
            dsimp [coeff_s]
            simp only [hs_ge, hs_lt_q1, hnot_lt, craigExplicitBasis_apply, craigExplicitEntry_def,
              beq_self_eq_true, ↓reduceIte, mul_one, and_self]
          · by_cases ht_mid : k - 1 ≤ t.1 ∧ t.1 < q - 1
            · have hnot_lt : ¬ t.1 < k - 1 := by omega
              have hnot_s : ¬ s.1 < k - 1 := by omega
              have hne_val : s.1 ≠ t.1 := fun heq ↦ hts (Fin.ext heq.symm)
              have hne_q1 : s.1 ≠ q - 1 := by omega
              have hbeq1 : (s.1 == t.1) = false := beq_false_of_ne hne_val
              have hbeq2 : (s.1 == q - 1) = false := beq_false_of_ne hne_q1
              dsimp [coeff_s]
              simp only [ht_mid, hts, hnot_lt, hnot_s, hbeq1, hbeq2,
                craigExplicitBasis_apply, craigExplicitEntry_def, ↓reduceIte, Bool.false_eq_true,
                mul_zero, and_self]
            · dsimp [coeff_s]
              simp only [ht_mid, hts, ↓reduceIte, zero_mul]
        simp only [hcol_at, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sub_self]
      have hv₁_mem : (fun i ↦ (v₁ i : ℝ)) ∈ craigLattice q k := by
        have hx_sub : (fun i ↦ (v₁ i : ℝ)) =
            x - ∑ s : Fin q, coeff_s s • (B.col s) := by
          funext i
          simp [v₁, hxv i, B, Matrix.col_apply, Finset.sum_apply, zsmul_eq_mul]
        rw [hx_sub]
        refine (craigLattice q k).sub_mem hx (Submodule.sum_mem _ fun s _ ↦ ?_)
        by_cases hsm : k - 1 ≤ s.1 ∧ s.1 < q - 1
        · exact (craigLattice q k).smul_mem _
            (craigExplicitBasis_col_mem_craigLattice hq hk1 h2kq s hsm.2)
        · dsimp [coeff_s]
          simp only [hsm, ↓reduceIte, zero_smul]
          exact (craigLattice q k).zero_mem
      obtain ⟨w₁, hw₁_cast, hw₁_sum, hw₁_mod⟩ := mem_craigLattice_iff.mp hv₁_mem
      have hw₁_eq : w₁ = v₁ := funext fun i ↦ Int.cast_injective (hw₁_cast i).symm
      rw [hw₁_eq] at hw₁_sum hw₁_mod
      have hdvd : ∀ r : Fin (k - 1), (q : ℤ) ∣ v₁ ⟨r.1, by omega⟩ :=
        dual_zero_mem_craig_mod hq hk1 h2kq v₁ hw₁_sum hw₁_mod hv₁_mid
      let coeff_r : Fin (k - 1) → ℤ := fun r ↦ v₁ ⟨r.1, by omega⟩ / q
      have hv_recon : ∀ i : Fin q,
          v i = (∑ s : Fin q, coeff_s s * craigExplicitBasis q k i s) +
            ∑ r : Fin (k - 1), coeff_r r * craigExplicitBasis q k i ⟨r.1, by omega⟩ := by
        let rem : Fin q → ℤ := fun i ↦
          v₁ i - ∑ r : Fin (k - 1), coeff_r r * craigExplicitBasis q k i ⟨r.1, by omega⟩
        have hrem_lt : ∀ i : Fin q, i.1 < q - 1 → rem i = 0 := by
          intro i hi_lt
          dsimp [rem]
          by_cases hik : i.1 < k - 1
          · have hsum_r :
                (∑ r : Fin (k - 1), coeff_r r * craigExplicitBasis q k i ⟨r.1, by omega⟩) =
                  coeff_r ⟨i.1, hik⟩ * (q : ℤ) := by
              have hterm_r : ∀ r : Fin (k - 1),
                  coeff_r r * craigExplicitBasis q k i ⟨r.1, by omega⟩ =
                    if r = ⟨i.1, hik⟩ then coeff_r ⟨i.1, hik⟩ * (q : ℤ) else 0 := by
                intro r
                by_cases hri : r = ⟨i.1, hik⟩
                · rw [hri]
                  simp [craigExplicitBasis_apply, craigExplicitEntry_def, hik]
                · have hne1 : i.1 ≠ r.1 := fun heq ↦ hri (Fin.ext heq.symm)
                  have hne2 : i.1 ≠ q - 1 := by omega
                  simp [hri, craigExplicitBasis_apply, craigExplicitEntry_def, r.2, hne1, hne2]
              simp only [hterm_r, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            rw [hsum_r, Int.ediv_mul_cancel (hdvd ⟨i.1, hik⟩), sub_self]
          · have hsum_r :
                (∑ r : Fin (k - 1), coeff_r r * craigExplicitBasis q k i ⟨r.1, by omega⟩) = 0 := by
              refine Finset.sum_eq_zero fun r _ ↦ ?_
              have hne1 : i.1 ≠ r.1 := by omega
              have hne2 : i.1 ≠ q - 1 := by omega
              simp [craigExplicitBasis_apply, craigExplicitEntry_def, r.2, hne1, hne2]
            rw [hsum_r, sub_zero, hv₁_mid i (by omega) hi_lt]
        have hrem_sum : ∑ i : Fin q, rem i = 0 := by
          simp_rw [rem, Finset.sum_sub_distrib, hw₁_sum, zero_sub, neg_eq_zero]
          rw [Finset.sum_comm]
          refine Finset.sum_eq_zero fun r _ ↦ ?_
          have hrlt : r.1 < k - 1 := r.2
          have hr_lt_q1 : r.1 < q - 1 := by omega
          rw [← Finset.mul_sum,
            sum_craigExplicitBasis_col hq2 hk1 h2kq ⟨r.1, by omega⟩ hr_lt_q1, mul_zero]
        have hrem_last : rem ⟨q - 1, hq1_lt⟩ = 0 := by
          have hsplit := Fin.sum_univ_castSucc (n := q - 1)
            (fun i : Fin (q - 1 + 1) ↦ rem ⟨i.1, by omega⟩)
          have hcast_eq : (∑ i : Fin (q - 1 + 1), rem ⟨i.1, by omega⟩) = ∑ i : Fin q, rem i := by
            refine Fintype.sum_equiv (finCongr (by omega)) _ _ fun _ ↦ rfl
          rw [hcast_eq, hrem_sum] at hsplit
          have hinit0 : ∑ i : Fin (q - 1), rem ⟨i.castSucc.1, by omega⟩ = 0 :=
            Finset.sum_eq_zero fun i _ ↦ hrem_lt ⟨i.1, by omega⟩ i.2
          rw [hinit0, zero_add] at hsplit
          simpa [Fin.last] using hsplit.symm
        intro i
        have hremi0 : rem i = 0 := by
          by_cases hi : i.1 < q - 1
          · exact hrem_lt i hi
          · have hilt := i.2
            have hieq : i = ⟨q - 1, hq1_lt⟩ :=
              Fin.ext (Nat.le_antisymm (Nat.le_pred_of_lt hilt) (not_lt.mp hi))
            rw [hieq]; exact hrem_last
        dsimp [rem, v₁] at hremi0
        linarith
      have hx_span : x = (∑ s : Fin q, coeff_s s • B.col s) +
          ∑ r : Fin (k - 1), coeff_r r • B.col ⟨r.1, by omega⟩ := by
        funext i
        have hcast := congr_arg (Int.cast (R := ℝ)) (hv_recon i)
        push_cast at hcast
        simpa [hxv i, B, Matrix.col_apply, Finset.sum_apply, zsmul_eq_mul] using hcast
      rw [hx_span, colLatticeSubmodule_def]
      refine Submodule.add_mem _ (Submodule.sum_mem _ fun s _ ↦ Submodule.smul_mem _ _
        (Submodule.subset_span ⟨s, rfl⟩)) (Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _
        (Submodule.subset_span ⟨⟨r.1, by omega⟩, rfl⟩))
    · rw [Submodule.span_le]
      rintro y hy
      rw [Set.mem_singleton_iff] at hy
      subst hy
      rw [colLatticeSubmodule_def]
      refine Submodule.subset_span ⟨⟨q - 1, hq1_lt⟩, ?_⟩
      ext i
      exact congr_fun (craigExplicitBasis_last_col hq2 h2kq) i

/-- The columns of `craigExplicitBasis q k` are `ℝ`-linearly independent, so it defines a
rank-`q` lattice. -/
theorem linearIndependent_craigExplicitBasis {q k : ℕ} (hq : q.Prime) (hk1 : 1 ≤ k)
    (h2kq : 2 * k ≤ q) :
    LinearIndependent ℝ
      (fun j : Fin q ↦ ((craigExplicitBasis q k).map (Int.cast : ℤ → ℝ)).col j) := by
  have hq2 : 2 ≤ q := hq.two_le
  set B : Matrix (Fin q) (Fin q) ℝ := (craigExplicitBasis q k).map Int.cast
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hg_last : g ⟨q - 1, by omega⟩ = 0 := by
    have hsum : (∑ j : Fin q, ∑ i : Fin q, g j * B i j) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply] using congr_fun hg i
    have hcol_sum : ∀ j : Fin q,
        ∑ i : Fin q, g j * B i j =
          if j.1 = q - 1 then g j * (2 * (k : ℝ)) else 0 := by
      intro j
      rw [← Finset.mul_sum]
      by_cases hj : j.1 < q - 1
      · have hjne : j.1 ≠ q - 1 := by omega
        have h0 : ∑ i : Fin q, B i j = 0 := by
          have h0_int := sum_craigExplicitBasis_col hq2 hk1 h2kq j hj
          have h0_r := congr_arg (Int.cast (R := ℝ)) h0_int
          push_cast at h0_r
          simpa [B] using h0_r
        simp [hjne, h0]
      · have hjlt := j.2
        have hjeq : j = ⟨q - 1, by omega⟩ :=
          Fin.ext (Nat.le_antisymm (Nat.le_pred_of_lt hjlt) (not_lt.mp hj))
        rw [hjeq]
        have hlast : (fun i : Fin q ↦ B i ⟨q - 1, by omega⟩) = prefixBinaryVec q (2 * k) := by
          simpa [B] using craigExplicitBasis_last_col hq2 h2kq
        have hsum_y : ∑ i : Fin q, B i ⟨q - 1, by omega⟩ = 2 * (k : ℝ) := by
          simpa [hlast] using sum_prefixBinaryVec h2kq
        simp [hsum_y]
    simp_rw [hcol_sum] at hsum
    have h1 : (∑ j : Fin q, if j.1 = q - 1 then g j * (2 * (k : ℝ)) else 0) =
        ∑ j : Fin q, if j = ⟨q - 1, by omega⟩ then g j * (2 * (k : ℝ)) else 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ by simp [Fin.ext_iff]
    rw [h1, Finset.sum_ite_eq'] at hsum
    simp only [Finset.mem_univ, ↓reduceIte] at hsum
    have hk_ne : (2 * (k : ℝ)) ≠ 0 := by positivity
    exact (mul_eq_zero.mp hsum).resolve_right hk_ne
  have hg_mid : ∀ s : Fin q, k - 1 ≤ s.1 → s.1 < q - 1 → g s = 0 := by
    intro s hs1 hs2
    have hi := congr_fun hg s
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply,
      Pi.zero_apply] at hi
    have hterm : ∀ j : Fin q, g j * B s j = if j = s then g s else 0 := by
      intro j
      by_cases hjs : j = s
      · subst hjs
        have hnot_lt : ¬ j.1 < k - 1 := by omega
        simp [B, craigExplicitBasis_apply, craigExplicitEntry_def, hnot_lt, hs2]
      · by_cases hjk : j.1 < k - 1
        · have hne1 : s.1 ≠ j.1 := by omega
          have hne2 : s.1 ≠ q - 1 := by omega
          simp [B, craigExplicitBasis_apply, craigExplicitEntry_def, hjk, hne1, hne2, hjs]
        · by_cases hjq : j.1 < q - 1
          · have hnot_lt : ¬ s.1 < k - 1 := by omega
            have hne1 : s.1 ≠ j.1 := fun heq ↦ hjs (Fin.ext heq.symm)
            have hne2 : s.1 ≠ q - 1 := by omega
            simp [B, craigExplicitBasis_apply, craigExplicitEntry_def, hjk, hjq, hnot_lt, hne1,
              hne2, hjs]
          · have hjlt := j.2
            have hjeq : j = ⟨q - 1, by omega⟩ :=
              Fin.ext (Nat.le_antisymm (Nat.le_pred_of_lt hjlt) (not_lt.mp hjq))
            have hne_s : (⟨q - 1, by omega⟩ : Fin q) ≠ s := by rw [← hjeq]; exact hjs
            rw [hjeq, hg_last, zero_mul]
            simp [hne_s]
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hi
    exact hi
  intro j
  by_cases hj_last : j.1 = q - 1
  · exact (Fin.ext hj_last : j = ⟨q - 1, by omega⟩) ▸ hg_last
  · have hjlt := j.2
    by_cases hj_mid : k - 1 ≤ j.1
    · exact hg_mid j hj_mid (by omega)
    · have hj_lt : j.1 < k - 1 := by omega
      have hi := congr_fun hg j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply,
        Pi.zero_apply] at hi
      have hterm : ∀ t : Fin q, g t * B j t = if t = j then g j * (q : ℝ) else 0 := by
        intro t
        by_cases htj : t = j
        · subst htj
          simp [B, craigExplicitBasis_apply, craigExplicitEntry_def, hj_lt]
        · by_cases htk : t.1 < k - 1
          · have hne1 : j.1 ≠ t.1 := fun heq ↦ htj (Fin.ext heq.symm)
            have hne2 : j.1 ≠ q - 1 := by omega
            simp [B, craigExplicitBasis_apply, craigExplicitEntry_def, htk, hne1, hne2, htj]
          · by_cases htq : t.1 < q - 1
            · rw [hg_mid t (by omega) htq, zero_mul]
              simp [htj]
            · have htlt := t.2
              have hteq : t = ⟨q - 1, by omega⟩ :=
                Fin.ext (Nat.le_antisymm (Nat.le_pred_of_lt htlt) (not_lt.mp htq))
              have hne_j : (⟨q - 1, by omega⟩ : Fin q) ≠ j := by rw [← hteq]; exact htj
              rw [hteq, hg_last, zero_mul]
              simp [hne_j]
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hi
      have hq_ne : (q : ℝ) ≠ 0 := by positivity
      exact (mul_eq_zero.mp hi).resolve_right hq_ne

theorem isRankLattice_craigExplicitBasis {q k : ℕ} (hq : q.Prime) (hk1 : 1 ≤ k)
    (h2kq : 2 * k ≤ q) :
    IsRankLattice q (colLatticeSubmodule ((craigExplicitBasis q k).map Int.cast)) :=
  isRankLattice_colLatticeSubmodule (linearIndependent_craigExplicitBasis hq hk1 h2kq)

private lemma sum_fin_split {α : Type*} [AddCommMonoid α] {q n : ℕ} (hqn : q ≤ n)
    (f : Fin n → α) :
    (∑ j : Fin n, f j) =
      (∑ j : Fin q, f ⟨j.1, by omega⟩) +
        ∑ j : Fin (n - q), f ⟨q + j.1, by omega⟩ := by
  rw [← Fintype.sum_equiv (finCongr (Nat.add_sub_of_le hqn))
    (fun j ↦ f (finCongr (Nat.add_sub_of_le hqn) j)) f (fun _ ↦ rfl)]
  rw [Fin.sum_univ_add]
  rfl

/-- For `n ≥ 16` with `q = largestPrimeLE n` and `k = explicitWanK 1 2 q` satisfying `1 ≤ k` and
`2 * k ≤ q`, `explicitPaddedCraigBasis n` spans a rank-`n` lattice in `ℝ^n` whose kissing number in
every `ℓ_p` norm (`p ≥ 1`) equals `kissingNumber p (craigLattice q k ⊔ ℤ·y)`. -/
theorem explicitPaddedCraigBasis_rank_and_kissingNumber {n : ℕ} (hn : 16 ≤ n)
    (hk1 : 1 ≤ explicitWanK 1 2 (largestPrimeLE n))
    (h2kq : 2 * explicitWanK 1 2 (largestPrimeLE n) ≤ largestPrimeLE n) :
    let q := largestPrimeLE n
    let k := explicitWanK 1 2 q
    let L := colLatticeSubmodule ((explicitPaddedCraigBasis n).map Int.cast)
    IsRankLattice n L ∧
      ∀ p : ℝ, 1 ≤ p →
        kissingNumber p L = kissingNumber p (craigLattice q k ⊔ Submodule.span ℤ
          {prefixBinaryVec q (2 * k)}) := by
  intro q k L
  have hqp : q.Prime := largestPrimeLE_prime (by omega)
  have hqn : q ≤ n := largestPrimeLE_le n
  have hq1 : 1 ≤ q := hqp.one_le
  have hq_exec : largestPrimeLEExec n = q := largestPrimeLEExec_eq n
  have hB_eq : (explicitPaddedCraigBasis n).map (Int.cast : ℤ → ℝ) =
      Matrix.of fun i j : Fin n ↦
        if hi : i.1 < q then
          if hj : j.1 < q then ((craigExplicitBasis q k ⟨i.1, hi⟩ ⟨j.1, hj⟩ : ℤ) : ℝ) else 0
        else if i = j then (2 * (q : ℝ)) else 0 := by
    ext i j
    rw [Matrix.map_apply, explicitPaddedCraigBasis_apply, explicitPaddedEntry_def]
    simp only [hq_exec, Matrix.of_apply]
    dsimp only [k]
    by_cases hj : j.1 < q
    · by_cases hi : i.1 < q
      · simp [hi, hj, craigExplicitBasis_apply]
      · have hij_val : i.1 ≠ j.1 := fun h ↦ hi (h ▸ hj)
        have hij : i ≠ j := fun h ↦ hij_val (congr_arg Fin.val h)
        simp [hi, hj, hij]
    · by_cases hi : i.1 < q
      · have hij_val : i.1 ≠ j.1 := fun h ↦ hj (h ▸ hi)
        have hij : i ≠ j := fun h ↦ hij_val (congr_arg Fin.val h)
        simp [hi, hj, hij_val]
      · by_cases hij : i = j
        · subst hij; simp [hi]
        · have hij_val : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
          simp [hi, hj, hij, hij_val]
  set Bq : Matrix (Fin q) (Fin q) ℝ := (craigExplicitBasis q k).map (Int.cast : ℤ → ℝ)
  set Bn : Matrix (Fin n) (Fin n) ℝ := (explicitPaddedCraigBasis n).map (Int.cast : ℤ → ℝ)
  have hBq_li : LinearIndependent ℝ (fun j : Fin q ↦ Bq.col j) :=
    linearIndependent_craigExplicitBasis hqp hk1 h2kq
  have hBn_li : LinearIndependent ℝ (fun j : Fin n ↦ Bn.col j) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hq_sub : ∀ j : Fin q, g ⟨j.1, by omega⟩ = 0 := by
      have hsum : ∑ j : Fin q, g ⟨j.1, by omega⟩ • Bq.col j = 0 := by
        funext i
        have hi := congr_fun hg ⟨i.1, by omega⟩
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply,
          Pi.zero_apply] at hi ⊢
        have hsplit : ∑ j : Fin n, g j * Bn ⟨i.1, by omega⟩ j =
            ∑ j : Fin q, g ⟨j.1, by omega⟩ * Bq i j := by
          rw [sum_fin_split hqn]
          have htail0 : ∑ j : Fin (n - q),
              g ⟨q + j.1, by omega⟩ * Bn ⟨i.1, by omega⟩ ⟨q + j.1, by omega⟩ = 0 := by
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            have hi_lt : i.1 < q := i.2
            have hj_ge : ¬ q + j.1 < q := by omega
            simp [Bn, hB_eq, hi_lt, hj_ge]
          rw [htail0, add_zero]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp [Bn, Bq, hB_eq, i.2, j.2]
        rw [← hsplit]
        exact hi
      exact Fintype.linearIndependent_iff.mp hBq_li _ hsum
    intro j
    by_cases hj : j.1 < q
    · exact hq_sub ⟨j.1, hj⟩
    · have hi := congr_fun hg j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply,
        Pi.zero_apply] at hi
      have hterm : ∀ t : Fin n, g t * Bn j t = if t = j then g j * (2 * (q : ℝ)) else 0 := by
        intro t
        by_cases htj : t = j
        · subst htj; rw [hB_eq]; simp [hj]
        · rw [hB_eq]; simp [hj, htj, Ne.symm htj]
      have hsum_eq : (∑ t : Fin n, g t * Bn j t) =
          ∑ t : Fin n, if t = j then g j * (2 * (q : ℝ)) else 0 :=
        Finset.sum_congr rfl fun t _ ↦ hterm t
      rw [hsum_eq, Finset.sum_ite_eq'] at hi
      simp only [Finset.mem_univ, ↓reduceIte] at hi
      have hq_ne : (2 * (q : ℝ)) ≠ 0 := by positivity
      exact (mul_eq_zero.mp hi).resolve_right hq_ne
  have hL_rank : IsRankLattice n L := isRankLattice_colLatticeSubmodule hBn_li
  refine ⟨hL_rank, fun p hp ↦ ?_⟩
  have hLq_eq : colLatticeSubmodule Bq = craigLattice q k ⊔ Submodule.span ℤ
      {prefixBinaryVec q (2 * k)} :=
    colLatticeSubmodule_craigExplicitBasis hqp hk1 h2kq
  rw [← hLq_eq]
  have hp0 : 0 < p := by linarith
  have hBq_rank : IsRankLattice q (colLatticeSubmodule Bq) :=
    isRankLattice_colLatticeSubmodule hBq_li
  have hmin_le : minDist p (colLatticeSubmodule Bq) ≤ (q : ℝ) := by
    have hy_mem : prefixBinaryVec q (2 * k) ∈ colLatticeSubmodule Bq := by
      rw [hLq_eq]; exact Submodule.mem_sup_right (Submodule.subset_span rfl)
    have hy0 : prefixBinaryVec q (2 * k) ≠ 0 := by
      intro h0
      have hi0 := congr_fun h0 ⟨0, hq1⟩
      have hk_pos : 0 < 2 * k := Nat.mul_pos (by decide) hk1
      simp [prefixBinaryVec_apply, hk_pos] at hi0
    have hle1 := minDist_le_lpNorm p hy_mem hy0
    have hynorm : lpNorm p (prefixBinaryVec q (2 * k)) = ((2 * k : ℕ) : ℝ) ^ (1 / p) := by
      rw [lpNorm_def]
      congr 1
      have hpow : ∀ i : Fin q, |prefixBinaryVec q (2 * k) i| ^ p = prefixBinaryVec q (2 * k) i := by
        intro i
        rcases prefixBinaryVec_zero_or_one q (2 * k) i with hi | hi
        · rw [hi, abs_zero, Real.zero_rpow hp0.ne']
        · rw [hi, abs_one, Real.one_rpow]
      simp_rw [hpow]
      rw [sum_prefixBinaryVec h2kq]
    rw [hynorm] at hle1
    have hk_one : 1 ≤ 2 * k := Nat.le_trans hk1 (Nat.le_mul_of_pos_left k (by decide))
    have h1_le : (1 : ℝ) ≤ ((2 * k : ℕ) : ℝ) := by exact_mod_cast hk_one
    have h1p : (1 / p : ℝ) ≤ 1 := div_le_one_of_le₀ hp (by positivity)
    have hrpow_le := Real.rpow_le_rpow_of_exponent_le h1_le h1p
    rw [Real.rpow_one] at hrpow_le
    have h2kq_r : ((2 * k : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast h2kq
    exact hle1.trans (hrpow_le.trans h2kq_r)
  let emb : (Fin q → ℝ) → (Fin n → ℝ) := fun x i ↦ if hi : i.1 < q then x ⟨i.1, hi⟩ else 0
  have hemb_zero : emb 0 = 0 := by funext i; dsimp [emb]; split_ifs <;> rfl
  have hemb_inj : Function.Injective emb := fun x y hxy ↦ by
    funext i
    have := congr_fun hxy ⟨i.1, by omega⟩
    simpa [emb, i.2] using this
  have hemb_norm : ∀ x : Fin q → ℝ, lpNorm p (emb x) = lpNorm p x := fun x ↦ by
    rw [lpNorm_def, lpNorm_def]
    congr 1
    rw [sum_fin_split hqn]
    have htail0 : ∑ i : Fin (n - q), |emb x ⟨q + i.1, by omega⟩| ^ p = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hi_ge : ¬ q + i.1 < q := by omega
      simp [emb, hi_ge, Real.zero_rpow hp0.ne']
    rw [htail0, add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [emb, i.2]
  have hmem_iff : ∀ w : Fin n → ℝ,
      w ∈ L ↔ (fun i : Fin q ↦ w ⟨i.1, by omega⟩) ∈ colLatticeSubmodule Bq ∧
        ∀ i : Fin n, q ≤ i.1 → ∃ z : ℤ, w i = (z : ℝ) * (2 * (q : ℝ)) := by
    intro w
    change w ∈ colLatticeSubmodule Bn ↔ _
    rw [mem_colLatticeSubmodule_iff, mem_colLatticeSubmodule_iff]
    constructor
    · rintro ⟨z, rfl⟩
      refine ⟨⟨fun j ↦ z ⟨j.1, by omega⟩, ?_⟩, fun i hi ↦ ⟨z i, ?_⟩⟩
      · funext i
        simp only [Matrix.mulVec, dotProduct]
        rw [sum_fin_split hqn]
        have htail0 : ∑ j : Fin (n - q),
            Bn ⟨i.1, by omega⟩ ⟨q + j.1, by omega⟩ *
              (z ⟨q + j.1, by omega⟩ : ℝ) = 0 := by
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          have hj_ge : ¬ q + j.1 < q := by omega
          simp [Bn, hB_eq, i.2, hj_ge]
        rw [htail0, add_zero]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [Bn, Bq, hB_eq, i.2, j.2]
      · simp only [Matrix.mulVec, dotProduct]
        have hni : ¬ i.1 < q := by omega
        have hsingle : ∀ j : Fin n,
            Bn i j * (z j : ℝ) = if j = i then (z i : ℝ) * (2 * (q : ℝ)) else 0 := by
          intro j
          by_cases hji : j = i
          · subst hji; rw [hB_eq]; simp [hni, mul_comm]
          · rw [hB_eq]; simp [hni, hji, Ne.symm hji]
        simp only [hsingle, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    · rintro ⟨⟨z₁, hz₁⟩, hz₂⟩
      choose z₂ hz₂' using hz₂
      refine ⟨fun j ↦ if hj : j.1 < q then z₁ ⟨j.1, hj⟩ else z₂ j (by omega), ?_⟩
      funext i
      simp only [Matrix.mulVec, dotProduct]
      by_cases hi : i.1 < q
      · have hsum_eq :
            (∑ j : Fin n, Bn i j *
              ((if hj : j.1 < q then z₁ ⟨j.1, hj⟩ else z₂ j (by omega) : ℤ) : ℝ)) =
              ∑ j : Fin n,
                if hj : j.1 < q then Bq ⟨i.1, hi⟩ ⟨j.1, hj⟩ * (z₁ ⟨j.1, hj⟩ : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hj : j.1 < q
          · have hBn : Bn i j = Bq ⟨i.1, hi⟩ ⟨j.1, hj⟩ := by rw [hB_eq]; simp [hi, hj, Bq]
            simp [hBn, hj]
          · have hBn : Bn i j = 0 := by rw [hB_eq]; simp [hi, hj]
            simp [hBn, hj]
        rw [hsum_eq, sum_fin_split hqn]
        have htail0 : ∑ j : Fin (n - q),
            (if hj : (⟨q + j.1, by omega⟩ : Fin n).1 < q then
              Bq ⟨i.1, hi⟩ ⟨(⟨q + j.1, by omega⟩ : Fin n).1, hj⟩ *
                (z₁ ⟨(⟨q + j.1, by omega⟩ : Fin n).1, hj⟩ : ℝ)
            else 0) = 0 := by
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          have hj_ge : ¬ (⟨q + j.1, by omega⟩ : Fin n).1 < q := by dsimp; omega
          simp [hj_ge]
        rw [htail0, add_zero]
        have hhead : (∑ j : Fin q,
            if hj : (⟨j.1, by omega⟩ : Fin n).1 < q then
              Bq ⟨i.1, hi⟩ ⟨(⟨j.1, by omega⟩ : Fin n).1, hj⟩ *
                (z₁ ⟨(⟨j.1, by omega⟩ : Fin n).1, hj⟩ : ℝ)
            else 0) = ∑ j : Fin q, Bq ⟨i.1, hi⟩ j * (z₁ j : ℝ) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp [j.2]
        rw [hhead]
        simpa [Matrix.mulVec, dotProduct] using congr_fun hz₁ ⟨i.1, hi⟩
      · have hsum_eq :
            (∑ j : Fin n, Bn i j *
              ((if hj : j.1 < q then z₁ ⟨j.1, hj⟩ else z₂ j (by omega) : ℤ) : ℝ)) =
              ∑ j : Fin n, if j = i then (z₂ i (by omega) : ℝ) * (2 * (q : ℝ)) else 0 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hji : j = i
          · subst hji
            have hBn : Bn j j = 2 * (q : ℝ) := by rw [hB_eq]; simp [hi]
            simp [hBn, hi, mul_comm]
          · have hBn : Bn i j = 0 := by rw [hB_eq]; simp [hi, Ne.symm hji]
            simp [hBn, hji]
        rw [hsum_eq, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
        exact (hz₂' i (by omega)).symm
  have hemb_mem : ∀ v ∈ colLatticeSubmodule Bq, emb v ∈ L := fun v hv ↦ by
    rw [hmem_iff]
    refine ⟨?_, fun i hi ↦ ⟨0, by simp [emb, not_lt.mpr hi]⟩⟩
    convert hv using 1
    funext i; simp [emb, i.2]
  have htail_ge : ∀ w : Fin n → ℝ,
      (∀ i : Fin n, q ≤ i.1 → ∃ z : ℤ, w i = (z : ℝ) * (2 * (q : ℝ))) →
      (∃ i : Fin n, q ≤ i.1 ∧ w i ≠ 0) → 2 * (q : ℝ) ≤ lpNorm p w := by
    rintro w hw2 ⟨i, hiq, hi0⟩
    obtain ⟨z, hz⟩ := hw2 i hiq
    have hz0 : z ≠ 0 := fun h0 ↦ hi0 (by simp [hz, h0])
    have hz1 : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hz0
    have hq0 : (0 : ℝ) < 2 * (q : ℝ) := by positivity
    have hle : 2 * (q : ℝ) ≤ |w i| := by rw [hz, abs_mul, abs_of_pos hq0]; nlinarith
    exact hle.trans (abs_apply_le_lpNorm hp0 w i)
  have hrecon : ∀ w : Fin n → ℝ, (∀ i : Fin n, q ≤ i.1 → w i = 0) →
      w = emb (fun i ↦ w ⟨i.1, by omega⟩) := fun w htail ↦ by
    funext i
    by_cases hi : i.1 < q
    · simp [emb, hi]
    · simp [emb, hi, htail i (by omega)]
  have hminL : minDist p L = minDist p (colLatticeSubmodule Bq) := by
    have hq_lt_2q : minDist p (colLatticeSubmodule Bq) < 2 * (q : ℝ) := by
      have : (0 : ℝ) < q := by positivity
      linarith
    refine minDist_eq_of_le_and_exists ?_ ?_
    · intro w hwL hw0
      obtain ⟨hw1, hw2⟩ := (hmem_iff w).mp hwL
      by_cases htail : ∃ i : Fin n, q ≤ i.1 ∧ w i ≠ 0
      · exact hq_lt_2q.le.trans (htail_ge w hw2 htail)
      · push Not at htail
        let v : Fin q → ℝ := fun i ↦ w ⟨i.1, by omega⟩
        have hwv : w = emb v := hrecon w htail
        have hv0 : v ≠ 0 := fun h0 ↦ hw0 (by rw [hwv, h0, hemb_zero])
        rw [hwv, hemb_norm v]
        exact minDist_le_lpNorm p hw1 hv0
    · obtain ⟨v, hvL, hv0, hvd⟩ := exists_mem_lpNorm_eq_minDist hp0 hBq_rank.isLattice
        (hBq_rank.ne_bot hq1)
      exact ⟨emb v, hemb_mem v hvL, fun h0 ↦ hv0 (hemb_inj (h0.trans hemb_zero.symm)),
        by rw [hemb_norm, hvd]⟩
  have hS_eq : shortestVectors p L = emb '' shortestVectors p (colLatticeSubmodule Bq) := by
    ext w
    rw [shortestVectors_def, Set.mem_image]
    constructor
    · rintro ⟨hwL, hw0, hwnorm⟩
      rw [hminL] at hwnorm
      obtain ⟨hw1, hw2⟩ := (hmem_iff w).mp hwL
      have htail : ∀ i : Fin n, q ≤ i.1 → w i = 0 := by
        by_contra h
        push Not at h
        have hq0 : (0 : ℝ) < q := by positivity
        linarith [htail_ge w hw2 h]
      let v : Fin q → ℝ := fun i ↦ w ⟨i.1, by omega⟩
      have hwv : w = emb v := hrecon w htail
      refine ⟨v, ?_, hwv.symm⟩
      rw [shortestVectors_def]
      refine ⟨hw1, fun h0 ↦ hw0 (by rw [hwv, h0, hemb_zero]), ?_⟩
      rw [← hemb_norm v, ← hwv]; exact hwnorm
    · rintro ⟨v, hvS, rfl⟩
      rw [shortestVectors_def] at hvS
      rcases hvS with ⟨hvL, hv0, hvn⟩
      exact ⟨hemb_mem v hvL, fun h0 ↦ hv0 (hemb_inj (h0.trans hemb_zero.symm)),
        by rw [hemb_norm, hminL]; exact hvn⟩
  rw [kissingNumber_def, kissingNumber_def, hS_eq, Set.ncard_image_of_injective _ hemb_inj]

end BasisProofs

end Papers.arxiv_2610_14380
