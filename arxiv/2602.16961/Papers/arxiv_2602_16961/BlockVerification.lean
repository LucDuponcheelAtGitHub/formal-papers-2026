module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Thomas, David Hidary, Arka Pal,
   "Greedy Multi-Path Block Verification for Faster Decoding in Speculative Sampling",
   arXiv:2602.16961 (v1), https://arxiv.org/abs/2602.16961. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2602_16961.VerificationDefs
public import Papers.arxiv_2602_16961.VerificationLP

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Probability.ProbabilityMassFunction.Monad
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Single-Path Block Verification

This module formalizes single-path block verification (`blockVerificationRule`,
`blockVerificationAlg`), its on-path weights, weighted residual mass, prefix acceptance
probabilities, stopping-length distribution, conditional and marginal tail-acceptance identities,
exact output distribution, unconditional validity, and on-path information restriction under
standard Lean axioms.

## Main declarations

* `bvWeightAux`, `bvWeight`, `bvWeight_empty`, `bvWeight_snoc`,
  `toReal_mul_bvWeightAux_snoc`, `arDist_mul_bvWeightAux_eq_inf'`,
  `arDist_mul_bvWeight_eq_inf'`: on-path block verification weights, one-step product identity,
  and closed-form minimum representation.
* `bvResidualMass`, `sum_toReal_mul_one_sub_bvWeightAux`, `bvPrefixAcceptProb`, `bvStopProb`,
  `sum_bvStopProb`, `sum_bvStopProb_ge`, `bvResidualPMF`, `blockVerificationRule`,
  `blockVerificationAlg`: weighted residual mass, prefix acceptance probabilities, stopping-length
  distribution, residual correction PMF, and the single-path block verification algorithm.
* `sum_arDist_mul_bvStopProb_ge`, `cond_bvStopProb_ge_eq_bvWeightAux`,
  `sum_arDist_mul_bvStopProb_eq`, `toReal_outputDist_blockVerificationRule_lt`,
  `toReal_outputDist_blockVerificationRule_lt_sub`,
  `toReal_outputDist_blockVerificationRule_last`, `validSinglePath_blockVerificationRule`,
  `isValidSinglePathAlg_blockVerificationAlg`, `informationRestrictedSingle_blockVerificationAlg`:
  the prefix acceptance tail identity, exact output distribution, unconditional validity, and
  on-path information restriction.

## Source correspondence

Formalizes single-path block verification and its unconditional validity from the background
section and the block verification optimality appendix of Thomas, Hidary, and Pal, "Greedy
Multi-Path Block Verification for Faster Decoding in Speculative Sampling" (`arXiv:2602.16961v2`).

## Formalization Notes

* **Background residual mass formula (`arXiv:2602.16961v2`, Section 2, Eq. (5)):**
  The background display writes the unnormalized residual mass without the on-path weight factor
  `w(a_{1:i} | c)` that appears in the residual distribution formula Eq. (7),
  `max(w(a_{1:i} | c) p(· | c, a_{1:i}) - q(· | c, a_{1:i}), 0)`. Here we formalize the weighted
  residual mass `bvResidualMass` consistent with Eq. (7); the companion optimality module
  `BlockVerificationOpt` supplies the explicit failure counterexample for the unweighted formula.
-/

public section

namespace Papers.arxiv_2602_16961

open scoped BigOperators ENNReal

private lemma arDist_cast_eq {V : Type*} [Fintype V] (p : List V → PMF V) (c : List V)
    {m n : ℕ} (h : m = n) (a : Fin m → V) (b : Fin n → V)
    (hab : ∀ j : Fin m, a j = b ⟨j.1, h ▸ j.2⟩) :
    arDist p c m a = arDist p c n b := by
  subst h; exact congrArg (arDist p c m) (funext hab)

private lemma list_ofFn_snoc {V : Type*} {n : ℕ} (f : Fin n → V) (y : V) :
    List.ofFn (Fin.snoc (α := fun _ ↦ V) f y) = List.ofFn f ++ [y] := by
  have hlen : (List.ofFn (Fin.snoc (α := fun _ ↦ V) f y)).length =
      (List.ofFn f ++ [y]).length := by simp
  refine List.ext_getElem hlen fun k hk1 hk2 ↦ ?_
  have hk_lt : k < n + 1 := by simpa only [List.length_ofFn] using hk1
  rw [List.getElem_append]
  simp only [List.length_ofFn, List.getElem_ofFn, List.getElem_singleton]
  split_ifs with hkn
  · have hidx : (⟨k, hk_lt⟩ : Fin (n + 1)) = Fin.castSucc ⟨k, hkn⟩ := Fin.ext rfl
    change Fin.snoc (α := fun _ ↦ V) f y ⟨k, hk_lt⟩ = f ⟨k, hkn⟩
    rw [hidx, Fin.snoc_castSucc]
  · have hkeq : k = n := by omega
    have hidx : (⟨k, hk_lt⟩ : Fin (n + 1)) = Fin.last n := Fin.ext hkeq
    change Fin.snoc (α := fun _ ↦ V) f y ⟨k, hk_lt⟩ = y
    rw [hidx, Fin.snoc_last]

private lemma filter_ge_eq_insert {n k : ℕ} (hk : k < n) :
    (Finset.univ.filter fun j : Fin n ↦ k ≤ j.1) =
      insert ⟨k, hk⟩ (Finset.univ.filter fun j : Fin n ↦ k + 1 ≤ j.1) := by
  ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  exact ⟨fun h ↦ (eq_or_lt_of_le h).imp (fun h1 ↦ Fin.ext h1.symm) id,
    fun h ↦ h.elim (fun h1 ↦ by subst h1; exact le_rfl) Nat.le_of_succ_le⟩

private lemma toReal_bind_of_fintype {α β : Type*} [Fintype α]
    (μ : PMF α) (f : α → PMF β) (b : β) :
    ((μ.bind f) b).toReal = ∑ a : α, (μ a).toReal * (f a b).toReal := by
  rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum
    fun a _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  simp_rw [ENNReal.toReal_mul]

section BVWeights

/-- Recursive on-path block verification weight `w(a_{1:k} | c)` for a token sequence
`a : Fin k → V`. When the conditional draft probability vanishes, the ratio is capped at `1`. -/
noncomputable def bvWeightAux {V : Type*}
    (p q : List V → PMF V) (c : List V) : (k : ℕ) → (Fin k → V) → ℝ
  | 0, _ => 1
  | k + 1, a =>
      if (q (c ++ List.ofFn (Fin.init a)) (a (Fin.last k))).toReal = 0 then 1
      else min 1 (bvWeightAux p q c k (Fin.init a) *
        (p (c ++ List.ofFn (Fin.init a)) (a (Fin.last k))).toReal /
        (q (c ++ List.ofFn (Fin.init a)) (a (Fin.last k))).toReal)

/-- Definitional base case for `bvWeightAux` at length `0`. -/
@[simp, grind =]
theorem bvWeightAux_zero {V : Type*} (p q : List V → PMF V) (c : List V) (a : Fin 0 → V) :
    bvWeightAux p q c 0 a = 1 := by rfl

/-- Definitional step formula for `bvWeightAux` at length `k + 1`. -/
theorem bvWeightAux_succ {V : Type*} (p q : List V → PMF V) (c : List V)
    (k : ℕ) (a : Fin (k + 1) → V) :
    bvWeightAux p q c (k + 1) a =
      if (q (c ++ List.ofFn (Fin.init a)) (a (Fin.last k))).toReal = 0 then 1
      else min 1 (bvWeightAux p q c k (Fin.init a) *
        (p (c ++ List.ofFn (Fin.init a)) (a (Fin.last k))).toReal /
        (q (c ++ List.ofFn (Fin.init a)) (a (Fin.last k))).toReal) := by rfl

/-- Step formula for `bvWeightAux` evaluated on `Fin.snoc b x`. -/
theorem bvWeightAux_snoc {V : Type*} (p q : List V → PMF V) (c : List V)
    (k : ℕ) (b : Fin k → V) (x : V) :
    bvWeightAux p q c (k + 1) (Fin.snoc b x) =
      if (q (c ++ List.ofFn b) x).toReal = 0 then 1
      else min 1 (bvWeightAux p q c k b * (p (c ++ List.ofFn b) x).toReal /
        (q (c ++ List.ofFn b) x).toReal) := by
  rw [bvWeightAux_succ]; simp

/-- Step formula for `bvWeightAux` on `Fin.snoc b x` when the conditional draft probability is
strictly positive. -/
theorem bvWeightAux_snoc_of_pos {V : Type*} (p q : List V → PMF V) (c : List V)
    (k : ℕ) (b : Fin k → V) (x : V) (hq : 0 < (q (c ++ List.ofFn b) x).toReal) :
    bvWeightAux p q c (k + 1) (Fin.snoc b x) =
      min 1 (bvWeightAux p q c k b * (p (c ++ List.ofFn b) x).toReal /
        (q (c ++ List.ofFn b) x).toReal) := by
  rw [bvWeightAux_snoc, ite_eq_right_iff.mpr fun h ↦ absurd h hq.ne']

/-- Nonnegativity of `bvWeightAux`. -/
theorem bvWeightAux_nonneg {V : Type*} (p q : List V → PMF V) (c : List V) :
    ∀ (k : ℕ) (a : Fin k → V), 0 ≤ bvWeightAux p q c k a
  | 0, _ => by simp
  | k + 1, a => by
      rw [bvWeightAux_succ]; split_ifs
      · norm_num
      · exact le_min zero_le_one (div_nonneg (mul_nonneg (bvWeightAux_nonneg p q c k _)
          ENNReal.toReal_nonneg) ENNReal.toReal_nonneg)

/-- Upper bound `bvWeightAux ≤ 1`. -/
theorem bvWeightAux_le_one {V : Type*} (p q : List V → PMF V) (c : List V) :
    ∀ (k : ℕ) (a : Fin k → V), bvWeightAux p q c k a ≤ 1
  | 0, _ => by simp
  | k + 1, a => by
      rw [bvWeightAux_succ]; split_ifs <;> [exact le_rfl; exact min_le_left _ _]

/-- Unconditional one-step product identity for `bvWeightAux`: holds even when the conditional
draft probability vanishes. -/
theorem toReal_mul_bvWeightAux_snoc {V : Type*} (p q : List V → PMF V) (c : List V)
    (k : ℕ) (b : Fin k → V) (x : V) :
    (q (c ++ List.ofFn b) x).toReal * bvWeightAux p q c (k + 1) (Fin.snoc b x) =
      min (q (c ++ List.ofFn b) x).toReal
        (bvWeightAux p q c k b * (p (c ++ List.ofFn b) x).toReal) := by
  rw [bvWeightAux_snoc]; split_ifs with hq
  · rw [hq, zero_mul]
    exact (min_eq_left (mul_nonneg (bvWeightAux_nonneg p q c k b) ENNReal.toReal_nonneg)).symm
  · have hq_pos : 0 < (q (c ++ List.ofFn b) x).toReal :=
      lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hq)
    rw [mul_min_of_nonneg _ _ hq_pos.le, mul_one, mul_div_cancel₀ _ hq]

/-- When `p = q`, every on-path block verification weight equals `1`. -/
theorem bvWeightAux_self {V : Type*} (p : List V → PMF V) (c : List V) :
    ∀ (k : ℕ) (a : Fin k → V), bvWeightAux p p c k a = 1
  | 0, _ => by rfl
  | k + 1, a => by
      rw [bvWeightAux_succ, bvWeightAux_self p c k (Fin.init a), one_mul]
      split_ifs with h <;> [rfl; rw [div_self h, min_self]]

/-- On-path block verification weight `w(u | c)` on bounded token sequences `BoundedSeq V L`. -/
noncomputable def bvWeight {V : Type*} (p q : List V → PMF V) (c : List V) {L : ℕ}
    (u : BoundedSeq V L) : ℝ := bvWeightAux p q c u.1.1 u.2

/-- Definitional formula for `bvWeight`. -/
theorem bvWeight_def {V : Type*} (p q : List V → PMF V) (c : List V) {L : ℕ}
    (u : BoundedSeq V L) : bvWeight p q c u = bvWeightAux p q c u.1.1 u.2 := by rfl

/-- The block verification weight of the empty sequence equals `1`. -/
@[simp, grind =]
theorem bvWeight_empty {V : Type*} (p q : List V → PMF V) (c : List V) (L : ℕ) :
    bvWeight p q c (emptyBoundedSeq V L) = 1 := by rfl

/-- Step recurrence for `bvWeight` on a length-`(k + 1)` sequence `Fin.snoc b x`. -/
theorem bvWeight_snoc {V : Type*} (p q : List V → PMF V) (c : List V) {L k : ℕ}
    (hk : k + 1 ≤ L) (b : Fin k → V) (x : V) :
    bvWeight p q c (⟨⟨k + 1, Nat.lt_succ_of_le hk⟩, Fin.snoc b x⟩ : BoundedSeq V L) =
      if (q (c ++ List.ofFn b) x).toReal = 0 then 1
      else min 1
        (bvWeight p q c (⟨⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩, b⟩ : BoundedSeq V L) *
          (p (c ++ List.ofFn b) x).toReal / (q (c ++ List.ofFn b) x).toReal) :=
  bvWeightAux_snoc p q c k b x

/-- Step recurrence for `bvWeight` on `Fin.snoc b x` when the conditional draft probability is
strictly positive. -/
theorem bvWeight_snoc_of_pos {V : Type*} (p q : List V → PMF V) (c : List V) {L k : ℕ}
    (hk : k + 1 ≤ L) (b : Fin k → V) (x : V) (hq : 0 < (q (c ++ List.ofFn b) x).toReal) :
    bvWeight p q c (⟨⟨k + 1, Nat.lt_succ_of_le hk⟩, Fin.snoc b x⟩ : BoundedSeq V L) =
      min 1
        (bvWeight p q c (⟨⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩, b⟩ : BoundedSeq V L) *
          (p (c ++ List.ofFn b) x).toReal / (q (c ++ List.ofFn b) x).toReal) :=
  bvWeightAux_snoc_of_pos p q c k b x hq

/-- Nonnegativity of `bvWeight`. -/
theorem bvWeight_nonneg {V : Type*} (p q : List V → PMF V) (c : List V) {L : ℕ}
    (u : BoundedSeq V L) : 0 ≤ bvWeight p q c u := bvWeightAux_nonneg p q c u.1.1 u.2

/-- Upper bound `bvWeight ≤ 1`. -/
theorem bvWeight_le_one {V : Type*} (p q : List V → PMF V) (c : List V) {L : ℕ}
    (u : BoundedSeq V L) : bvWeight p q c u ≤ 1 := bvWeightAux_le_one p q c u.1.1 u.2

/-- When `p = q`, `bvWeight` is identically `1`. -/
@[simp]
theorem bvWeight_self {V : Type*} (p : List V → PMF V) (c : List V) {L : ℕ}
    (u : BoundedSeq V L) : bvWeight p p c u = 1 := bvWeightAux_self p c u.1.1 u.2

/-- Unconditional closed-form minimum identity for `(arDist q c i a).toReal * bvWeightAux`:
the product equals the minimum over split points `0 ≤ k ≤ i` of the draft probability of the
length-`k` prefix times the target conditional probability of the remaining suffix. -/
theorem arDist_mul_bvWeightAux_eq_inf' {V : Type*} [Fintype V]
    (p q : List V → PMF V) (c : List V) :
    ∀ (i : ℕ) (a : Fin i → V),
      (arDist q c i a).toReal * bvWeightAux p q c i a =
        Finset.univ.inf' Finset.univ_nonempty (fun k : Fin (i + 1) ↦
          (arDist q c k.1 (fun j : Fin k.1 ↦ a ⟨j.1, lt_of_lt_of_le j.2 (Fin.is_le k)⟩)).toReal *
          (arDist p (c ++ List.ofFn (fun j : Fin k.1 ↦ a ⟨j.1, lt_of_lt_of_le j.2 (Fin.is_le k)⟩))
            (i - k.1) (fun j : Fin (i - k.1) ↦ a ⟨k.1 + j.1, by omega⟩)).toReal)
  | 0, a => by
      obtain rfl : a = Fin.elim0 := Subsingleton.elim a Fin.elim0
      apply le_antisymm
      · rw [Finset.le_inf'_iff]; intro k _; fin_cases k; simp
      · simp
  | i + 1, a => by
      let b : Fin i → V := Fin.init a
      let x : V := a (Fin.last i)
      have ha : a = Fin.snoc b x := (Fin.snoc_init_self a).symm
      have hq_snoc : (arDist q c (i + 1) a).toReal =
          (arDist q c i b).toReal * (q (c ++ List.ofFn b) x).toReal := by
        conv_lhs => rw [ha]
        rw [arDist_snoc, ENNReal.toReal_mul]
      have hstep : (arDist q c (i + 1) a).toReal * bvWeightAux p q c (i + 1) a =
          min (arDist q c (i + 1) a).toReal
            ((arDist q c i b).toReal * bvWeightAux p q c i b *
              (p (c ++ List.ofFn b) x).toReal) := by
        rw [hq_snoc, mul_assoc]; conv_lhs => rw [ha]
        rw [toReal_mul_bvWeightAux_snoc, mul_min_of_nonneg _ _ ENNReal.toReal_nonneg,
          ← hq_snoc, mul_assoc]
      let g : Fin (i + 2) → ℝ := fun k ↦
        (arDist q c k.1 (fun j : Fin k.1 ↦ a ⟨j.1, lt_of_lt_of_le j.2 (Fin.is_le k)⟩)).toReal *
        (arDist p (c ++ List.ofFn (fun j : Fin k.1 ↦ a ⟨j.1, lt_of_lt_of_le j.2 (Fin.is_le k)⟩))
          (i + 1 - k.1) (fun j : Fin (i + 1 - k.1) ↦ a ⟨k.1 + j.1, by omega⟩)).toReal
      let f : Fin (i + 1) → ℝ := fun k ↦
        (arDist q c k.1 (fun j : Fin k.1 ↦ b ⟨j.1, lt_of_lt_of_le j.2 (Fin.is_le k)⟩)).toReal *
        (arDist p (c ++ List.ofFn (fun j : Fin k.1 ↦ b ⟨j.1, lt_of_lt_of_le j.2 (Fin.is_le k)⟩))
          (i - k.1) (fun j : Fin (i - k.1) ↦ b ⟨k.1 + j.1, by omega⟩)).toReal
      have hih : (arDist q c i b).toReal * bvWeightAux p q c i b =
          Finset.univ.inf' Finset.univ_nonempty f := arDist_mul_bvWeightAux_eq_inf' p q c i b
      have hg_last : g (Fin.last (i + 1)) = (arDist q c (i + 1) a).toReal := by
        dsimp only [g]
        have har0 : (arDist p
            (c ++ List.ofFn (fun j : Fin (Fin.last (i + 1)).1 ↦
              a ⟨j.1, lt_of_lt_of_le j.2 (Fin.is_le (Fin.last (i + 1)))⟩))
            (i + 1 - (Fin.last (i + 1)).1)
            (fun j ↦ a ⟨(Fin.last (i + 1)).1 + j.1, by omega⟩)).toReal = 1 := by
          rw [toReal_arDist_apply]; exact Finset.prod_eq_one fun j _ ↦ absurd j.2 (by simp)
        rw [har0, mul_one]; rfl
      have hg_castSucc : ∀ k : Fin (i + 1),
          g k.castSucc = f k * (p (c ++ List.ofFn b) x).toReal := fun k ↦ by
        dsimp only [g, f]
        let pre : Fin k.1 → V := fun j ↦ b ⟨j.1, lt_of_lt_of_le j.2 (Fin.is_le k)⟩
        let suf : Fin (i - k.1) → V := fun j ↦ b ⟨k.1 + j.1, by omega⟩
        have hq_eq := arDist_cast_eq q c (Fin.val_castSucc k)
          (fun j : Fin k.castSucc.1 ↦ a ⟨j.1, lt_of_lt_of_le j.2 (Fin.is_le k.castSucc)⟩)
          pre fun _ ↦ rfl
        have hsub : i + 1 - k.castSucc.1 = (i - k.1) + 1 := by
          simp only [Fin.val_castSucc]; have := Fin.is_le k; omega
        have hcast_ar :
            arDist p (c ++ List.ofFn pre) (i + 1 - k.castSucc.1)
              (fun j : Fin (i + 1 - k.castSucc.1) ↦ a ⟨k.castSucc.1 + j.1, by omega⟩) =
            arDist p (c ++ List.ofFn pre) ((i - k.1) + 1) (Fin.snoc suf x) := by
          refine arDist_cast_eq p (c ++ List.ofFn pre) hsub _ (Fin.snoc suf x) fun j ↦ ?_
          by_cases hj : j.1 < i - k.1
          · rw [show (⟨j.1, hsub ▸ j.2⟩ : Fin ((i - k.1) + 1)) = Fin.castSucc ⟨j.1, hj⟩ from rfl,
              Fin.snoc_castSucc]; rfl
          · have h1 : (⟨j.1, hsub ▸ j.2⟩ : Fin ((i - k.1) + 1)) = Fin.last (i - k.1) :=
              Fin.ext (by simp only [Fin.val_last]; omega)
            have h2 : (⟨k.castSucc.1 + j.1, by omega⟩ : Fin (i + 1)) = Fin.last i :=
              Fin.ext (by simp only [Fin.val_castSucc, Fin.val_last]; have := Fin.is_le k; omega)
            rw [h1, Fin.snoc_last, h2]
        have hlist : List.ofFn pre ++ List.ofFn suf = List.ofFn b := by
          refine List.ext_getElem (by simp; have := Fin.is_le k; omega) fun m hm1 hm2 ↦ ?_
          simp only [List.length_append, List.length_ofFn] at hm1 hm2
          rw [List.getElem_append]; simp only [List.length_ofFn, List.getElem_ofFn]
          split_ifs <;> [rfl; exact congrArg b (Fin.ext (by dsimp; omega))]
        rw [hq_eq, show List.ofFn (fun j : Fin k.castSucc.1 ↦
            a ⟨j.1, lt_of_lt_of_le j.2 (Fin.is_le k.castSucc)⟩) = List.ofFn pre from rfl,
          hcast_ar, arDist_snoc, List.append_assoc, hlist, ENNReal.toReal_mul, mul_assoc]
      rw [hstep, hih, ← hg_last]
      change min (g (Fin.last (i + 1)))
        ((Finset.univ.inf' Finset.univ_nonempty f) * (p (c ++ List.ofFn b) x).toReal) =
        Finset.univ.inf' Finset.univ_nonempty g
      apply le_antisymm
      · rw [Finset.le_inf'_iff]; intro k _
        refine Fin.lastCases (min_le_left _ _) (fun k₀ ↦ ?_) k
        rw [hg_castSucc k₀]
        exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_right
          (Finset.inf'_le f (Finset.mem_univ k₀)) ENNReal.toReal_nonneg)
      · refine le_min (Finset.inf'_le g (Finset.mem_univ (Fin.last (i + 1)))) ?_
        obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty f
        rw [hk₀, ← hg_castSucc k₀]; exact Finset.inf'_le g (Finset.mem_univ k₀.castSucc)

/-- Unconditional closed-form minimum identity for `(arDist q c u.1.1 u.2).toReal * bvWeight`:
the product equals the minimum over split points along `u : BoundedSeq V L`. -/
theorem arDist_mul_bvWeight_eq_inf' {V : Type*} [Fintype V]
    (p q : List V → PMF V) (c : List V) {L : ℕ} (u : BoundedSeq V L) :
    (arDist q c u.1.1 u.2).toReal * bvWeight p q c u =
      Finset.univ.inf' Finset.univ_nonempty (fun k : Fin (u.1.1 + 1) ↦
        (arDist q c k.1
          (fun j : Fin k.1 ↦ u.2 ⟨j.1, lt_of_lt_of_le j.2 (Fin.is_le k)⟩)).toReal *
        (arDist p
          (c ++ List.ofFn (fun j : Fin k.1 ↦ u.2 ⟨j.1, lt_of_lt_of_le j.2 (Fin.is_le k)⟩))
          (u.1.1 - k.1) (fun j : Fin (u.1.1 - k.1) ↦ u.2 ⟨k.1 + j.1, by omega⟩)).toReal) :=
  arDist_mul_bvWeightAux_eq_inf' p q c u.1.1 u.2

end BVWeights

section BVAlgorithm

/-- Weighted residual mass `∑ x, max(w * p(x | c ++ s) - q(x | c ++ s), 0)` at prefix `s` with
on-path weight `w`. -/
noncomputable def bvResidualMass {V : Type*} [Fintype V]
    (p q : List V → PMF V) (c : List V) (w : ℝ) (s : List V) : ℝ :=
  ∑ x : V, max (w * (p (c ++ s) x).toReal - (q (c ++ s) x).toReal) 0

/-- Definitional formula for `bvResidualMass`. -/
theorem bvResidualMass_def {V : Type*} [Fintype V]
    (p q : List V → PMF V) (c : List V) (w : ℝ) (s : List V) :
    bvResidualMass p q c w s =
      ∑ x : V, max (w * (p (c ++ s) x).toReal - (q (c ++ s) x).toReal) 0 := by rfl

/-- Evaluation formula for `bvResidualMass`. -/
@[simp, grind =]
theorem bvResidualMass_apply {V : Type*} [Fintype V]
    (p q : List V → PMF V) (c : List V) (w : ℝ) (s : List V) :
    bvResidualMass p q c w s =
      ∑ x : V, max (w * (p (c ++ s) x).toReal - (q (c ++ s) x).toReal) 0 := by rfl

/-- Nonnegativity of `bvResidualMass`. -/
theorem bvResidualMass_nonneg {V : Type*} [Fintype V]
    (p q : List V → PMF V) (c : List V) (w : ℝ) (s : List V) :
    0 ≤ bvResidualMass p q c w s :=
  Finset.sum_nonneg fun _ _ ↦ le_max_right _ (0 : ℝ)

/-- One-step expected weight-deficit identity relating `bvWeightAux` at length `k + 1` to
`1 - bvWeightAux` at length `k` plus the weighted residual mass. -/
theorem sum_toReal_mul_one_sub_bvWeightAux {V : Type*} [Fintype V]
    (p q : List V → PMF V) (c : List V) (k : ℕ) (b : Fin k → V) :
    (∑ x : V, (q (c ++ List.ofFn b) x).toReal *
      (1 - bvWeightAux p q c (k + 1) (Fin.snoc b x))) =
    (1 - bvWeightAux p q c k b) +
      bvResidualMass p q c (bvWeightAux p q c k b) (List.ofFn b) := by
  have hpt : ∀ x : V,
      (q (c ++ List.ofFn b) x).toReal * (1 - bvWeightAux p q c (k + 1) (Fin.snoc b x)) =
      ((q (c ++ List.ofFn b) x).toReal -
        bvWeightAux p q c k b * (p (c ++ List.ofFn b) x).toReal) +
      max (bvWeightAux p q c k b * (p (c ++ List.ofFn b) x).toReal -
        (q (c ++ List.ofFn b) x).toReal) 0 := fun x ↦ by
    rw [mul_sub, mul_one, toReal_mul_bvWeightAux_snoc]
    rcases le_total (q (c ++ List.ofFn b) x).toReal
        (bvWeightAux p q c k b * (p (c ++ List.ofFn b) x).toReal) with hle | hle
    · rw [min_eq_left hle, max_eq_left (sub_nonneg.mpr hle)]; ring
    · rw [min_eq_right hle, max_eq_right (sub_nonpos.mpr hle)]; ring
  simp_rw [hpt]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    PMF.sum_toReal_eq_one (q (c ++ List.ofFn b)),
    PMF.sum_toReal_eq_one (p (c ++ List.ofFn b)), mul_one, ← bvResidualMass_def]

/-- Independent prefix acceptance probability `h^{block}(x_{1:i} | c)` in single-path block
verification along draft block `x : Fin L → V`. -/
noncomputable def bvPrefixAcceptProb {V : Type*} [Fintype V]
    (p q : List V → PMF V) (c : List V) {L : ℕ} (x : Fin L → V) (i : Fin (L + 1)) : ℝ :=
  if i.1 < L then
    if 1 - bvWeight p q c (pathPrefix x i) +
        bvResidualMass p q c (bvWeight p q c (pathPrefix x i))
          (List.ofFn (pathPrefix x i).2) = 0 then 1
    else
      bvResidualMass p q c (bvWeight p q c (pathPrefix x i)) (List.ofFn (pathPrefix x i).2) /
        (1 - bvWeight p q c (pathPrefix x i) +
          bvResidualMass p q c (bvWeight p q c (pathPrefix x i))
            (List.ofFn (pathPrefix x i).2))
  else
    bvWeight p q c (pathPrefix x (Fin.last L))

/-- Definitional formula for `bvPrefixAcceptProb`. -/
theorem bvPrefixAcceptProb_def {V : Type*} [Fintype V]
    (p q : List V → PMF V) (c : List V) {L : ℕ} (x : Fin L → V) (i : Fin (L + 1)) :
    bvPrefixAcceptProb p q c x i =
      if i.1 < L then
        if 1 - bvWeight p q c (pathPrefix x i) +
            bvResidualMass p q c (bvWeight p q c (pathPrefix x i))
              (List.ofFn (pathPrefix x i).2) = 0 then 1
        else
          bvResidualMass p q c (bvWeight p q c (pathPrefix x i)) (List.ofFn (pathPrefix x i).2) /
            (1 - bvWeight p q c (pathPrefix x i) +
              bvResidualMass p q c (bvWeight p q c (pathPrefix x i))
                (List.ofFn (pathPrefix x i).2))
      else
        bvWeight p q c (pathPrefix x (Fin.last L)) := by rfl

/-- At the full block length `Fin.last L`, `bvPrefixAcceptProb` equals `bvWeight`. -/
@[simp, grind =]
theorem bvPrefixAcceptProb_last {V : Type*} [Fintype V]
    (p q : List V → PMF V) (c : List V) {L : ℕ} (x : Fin L → V) :
    bvPrefixAcceptProb p q c x (Fin.last L) = bvWeight p q c (pathPrefix x (Fin.last L)) := by
  rw [bvPrefixAcceptProb_def]; simp

/-- At length `0`, the empty prefix is always accepted with probability `1`. -/
@[simp, grind =]
theorem bvPrefixAcceptProb_zero {V : Type*} [Fintype V]
    (p q : List V → PMF V) (c : List V) {L : ℕ} (x : Fin L → V) :
    bvPrefixAcceptProb p q c x 0 = 1 := by
  rw [bvPrefixAcceptProb_def]; split_ifs with hlt hzero
  · rfl
  · simp only [pathPrefix_zero, bvWeight_empty, sub_self, zero_add] at hzero ⊢
    exact div_self hzero
  · have hL0 : L = 0 := by have h0 : (0 : Fin (L + 1)).1 = 0 := rfl; omega
    subst hL0; exact bvWeight_empty p q c 0

/-- Nonnegativity of `bvPrefixAcceptProb`. -/
theorem bvPrefixAcceptProb_nonneg {V : Type*} [Fintype V]
    (p q : List V → PMF V) (c : List V) {L : ℕ} (x : Fin L → V) (i : Fin (L + 1)) :
    0 ≤ bvPrefixAcceptProb p q c x i := by
  rw [bvPrefixAcceptProb_def]; split_ifs
  · exact zero_le_one
  · exact div_nonneg (bvResidualMass_nonneg p q c _ _)
      (add_nonneg (sub_nonneg.mpr (bvWeight_le_one p q c _)) (bvResidualMass_nonneg p q c _ _))
  · exact bvWeight_nonneg p q c _

/-- Upper bound `bvPrefixAcceptProb ≤ 1`. -/
theorem bvPrefixAcceptProb_le_one {V : Type*} [Fintype V]
    (p q : List V → PMF V) (c : List V) {L : ℕ} (x : Fin L → V) (i : Fin (L + 1)) :
    bvPrefixAcceptProb p q c x i ≤ 1 := by
  rw [bvPrefixAcceptProb_def]; split_ifs with hlt hzero
  · exact le_rfl
  · have hw : 0 ≤ 1 - bvWeight p q c (pathPrefix x i) := sub_nonneg.mpr (bvWeight_le_one p q c _)
    have hr := bvResidualMass_nonneg p q c (bvWeight p q c (pathPrefix x i))
      (List.ofFn (pathPrefix x i).2)
    exact (div_le_one (lt_of_le_of_ne (add_nonneg hw hr) (Ne.symm hzero))).mpr (by linarith)
  · exact bvWeight_le_one p q c _

/-- Probability that `i : Fin (L + 1)` is the longest accepted prefix along draft block `x`. -/
noncomputable def bvStopProb {V : Type*} [Fintype V]
    (p q : List V → PMF V) (c : List V) {L : ℕ} (x : Fin L → V) (i : Fin (L + 1)) : ℝ :=
  bvPrefixAcceptProb p q c x i *
    ∏ j : Fin (L + 1) with i < j, (1 - bvPrefixAcceptProb p q c x j)

/-- Definitional formula for `bvStopProb`. -/
theorem bvStopProb_def {V : Type*} [Fintype V]
    (p q : List V → PMF V) (c : List V) {L : ℕ} (x : Fin L → V) (i : Fin (L + 1)) :
    bvStopProb p q c x i = bvPrefixAcceptProb p q c x i *
      ∏ j : Fin (L + 1) with i < j, (1 - bvPrefixAcceptProb p q c x j) := by rfl

/-- Nonnegativity of `bvStopProb`. -/
theorem bvStopProb_nonneg {V : Type*} [Fintype V]
    (p q : List V → PMF V) (c : List V) {L : ℕ} (x : Fin L → V) (i : Fin (L + 1)) :
    0 ≤ bvStopProb p q c x i :=
  mul_nonneg (bvPrefixAcceptProb_nonneg p q c x i)
    (Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr (bvPrefixAcceptProb_le_one p q c x j))

private lemma sum_longestAccepted_ge {L : ℕ} (h : Fin (L + 1) → ℝ) :
    ∀ (m k : ℕ), m = L + 1 - k → k ≤ L + 1 →
      (∑ j : Fin (L + 1) with k ≤ j.1,
        h j * ∏ r : Fin (L + 1) with j < r, (1 - h r)) =
      1 - ∏ j : Fin (L + 1) with k ≤ j.1, (1 - h j)
  | 0, k, hm, hk => by
      obtain rfl : k = L + 1 := by omega
      have hemp : (Finset.univ.filter fun j : Fin (L + 1) ↦ L + 1 ≤ j.1) = ∅ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]; exact Nat.not_le_of_lt j.2
      rw [hemp, Finset.sum_empty, Finset.prod_empty, sub_self]
  | m + 1, k, hm, hk => by
      have hk_lt : k < L + 1 := by omega
      let i₀ : Fin (L + 1) := ⟨k, hk_lt⟩
      have hnotmem : i₀ ∉ Finset.univ.filter (fun j : Fin (L + 1) ↦ k + 1 ≤ j.1) := by simp [i₀]
      have hgt : (Finset.univ.filter fun r : Fin (L + 1) ↦ i₀ < r) =
          Finset.univ.filter (fun j : Fin (L + 1) ↦ k + 1 ≤ j.1) := by
        ext r; simp [i₀, Fin.lt_def]
      rw [filter_ge_eq_insert hk_lt, Finset.sum_insert hnotmem, Finset.prod_insert hnotmem, hgt,
        sum_longestAccepted_ge h m (k + 1) (by omega) (by omega)]
      ring

/-- Tail sum identity for `bvStopProb`: the probability of stopping at length at least `i` equals
`1` minus the product of prefix rejection probabilities from `i` through `L`. -/
theorem sum_bvStopProb_ge {V : Type*} [Fintype V]
    (p q : List V → PMF V) (c : List V) {L : ℕ} (x : Fin L → V) (i : Fin (L + 1)) :
    (∑ j : Fin (L + 1) with i ≤ j, bvStopProb p q c x j) =
      1 - ∏ j : Fin (L + 1) with i ≤ j, (1 - bvPrefixAcceptProb p q c x j) :=
  sum_longestAccepted_ge (bvPrefixAcceptProb p q c x) (L + 1 - i.1) i.1 rfl (Nat.le_of_lt i.2)

/-- Total stopping probability sums to `1` along every draft block `x`. -/
theorem sum_bvStopProb {V : Type*} [Fintype V]
    (p q : List V → PMF V) (c : List V) {L : ℕ} (x : Fin L → V) :
    (∑ i : Fin (L + 1), bvStopProb p q c x i) = 1 := by
  have h0 := sum_bvStopProb_ge p q c x 0
  have huniv : (Finset.univ.filter fun j : Fin (L + 1) ↦ (0 : Fin (L + 1)) ≤ j) = Finset.univ :=
    Finset.filter_true_of_mem fun j _ ↦ Fin.zero_le j
  rw [huniv] at h0
  rw [h0, Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (L + 1)))
    (by rw [bvPrefixAcceptProb_zero, sub_self]), sub_zero]

/-- `ℝ≥0∞` normalization of `bvStopProb` for constructing the stopping-index `PMF`. -/
theorem sum_ofReal_bvStopProb {V : Type*} [Fintype V]
    (p q : List V → PMF V) (c : List V) {L : ℕ} (x : Fin L → V) :
    (∑ i : Fin (L + 1), ENNReal.ofReal (bvStopProb p q c x i)) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ bvStopProb_nonneg p q c x i),
    sum_bvStopProb, ENNReal.ofReal_one]

/-- `ℝ≥0∞` normalization of the positive weighted residual distribution. -/
theorem sum_ofReal_bvResidual {V : Type*} [Fintype V]
    (p q : List V → PMF V) (c : List V) (w : ℝ) (s : List V)
    (hr : 0 < bvResidualMass p q c w s) :
    (∑ y : V, ENNReal.ofReal
      (max (w * (p (c ++ s) y).toReal - (q (c ++ s) y).toReal) 0 /
        bvResidualMass p q c w s)) = 1 := by
  have hsum : (∑ y : V, max (w * (p (c ++ s) y).toReal - (q (c ++ s) y).toReal) 0 /
      bvResidualMass p q c w s) = 1 := by
    rw [← Finset.sum_div, ← bvResidualMass_def, div_self hr.ne']
  rw [← ENNReal.ofReal_sum_of_nonneg
    (fun y _ ↦ div_nonneg (le_max_right _ (0 : ℝ)) hr.le), hsum, ENNReal.ofReal_one]

/-- Weighted residual correction distribution `p_res^{block}(· | c ++ s)` with weight `w`,
falling back to `p (c ++ s)` when `bvResidualMass p q c w s` vanishes. -/
noncomputable def bvResidualPMF {V : Type*} [Fintype V]
    (p q : List V → PMF V) (c : List V) (w : ℝ) (s : List V) : PMF V :=
  if hr : 0 < bvResidualMass p q c w s then
    PMF.ofFintype (fun y ↦ ENNReal.ofReal
      (max (w * (p (c ++ s) y).toReal - (q (c ++ s) y).toReal) 0 / bvResidualMass p q c w s))
      (sum_ofReal_bvResidual p q c w s hr)
  else p (c ++ s)

/-- Definitional formula for `bvResidualPMF`. -/
theorem bvResidualPMF_def {V : Type*} [Fintype V]
    (p q : List V → PMF V) (c : List V) (w : ℝ) (s : List V) :
    bvResidualPMF p q c w s =
      if hr : 0 < bvResidualMass p q c w s then
        PMF.ofFintype (fun y ↦ ENNReal.ofReal
          (max (w * (p (c ++ s) y).toReal - (q (c ++ s) y).toReal) 0 / bvResidualMass p q c w s))
          (sum_ofReal_bvResidual p q c w s hr)
      else p (c ++ s) := by rfl

/-- Unconditional product identity for `bvResidualMass * (bvResidualPMF y).toReal`. -/
theorem bvResidualMass_mul_toReal_bvResidualPMF {V : Type*} [Fintype V]
    (p q : List V → PMF V) (c : List V) (w : ℝ) (s : List V) (y : V) :
    bvResidualMass p q c w s * (bvResidualPMF p q c w s y).toReal =
      max (w * (p (c ++ s) y).toReal - (q (c ++ s) y).toReal) 0 := by
  rw [bvResidualPMF_def]; split_ifs with hr
  · rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (div_nonneg (le_max_right _ (0 : ℝ)) hr.le),
      mul_div_cancel₀ _ hr.ne']
  · have hr0 : bvResidualMass p q c w s = 0 :=
      le_antisymm (not_lt.mp hr) (bvResidualMass_nonneg p q c w s)
    have hle : max (w * (p (c ++ s) y).toReal - (q (c ++ s) y).toReal) 0 ≤
        bvResidualMass p q c w s := by
      rw [bvResidualMass_def]
      exact Finset.single_le_sum
        (f := fun x ↦ max (w * (p (c ++ s) x).toReal - (q (c ++ s) x).toReal) 0)
        (fun _ _ ↦ le_max_right _ (0 : ℝ)) (Finset.mem_univ y)
    rw [hr0, zero_mul]; rw [hr0] at hle
    exact (le_antisymm hle (le_max_right _ (0 : ℝ))).symm

/-- Single-path block verification rule `blockVerificationRule p q c L`: given draft block
`x : Fin L → V`, samples stopping length `i` from `bvStopProb p q c x` and appends a correction
token from `bvResidualPMF` (when `i < L`) or directly from `p` (when `i = L`). -/
noncomputable def blockVerificationRule {V : Type*} [Fintype V]
    (p q : List V → PMF V) (c : List V) (L : ℕ) : SinglePathRule V L :=
  fun x ↦
    (PMF.ofFintype (fun i : Fin (L + 1) ↦ ENNReal.ofReal (bvStopProb p q c x i))
      (sum_ofReal_bvStopProb p q c x)).bind fun i ↦
      (if i.1 < L then
        bvResidualPMF p q c (bvWeight p q c (pathPrefix x i)) (List.ofFn (pathPrefix x i).2)
      else p (c ++ List.ofFn x)).map (mkNonempty (pathPrefix x i))

/-- Definitional formula for `blockVerificationRule`. -/
theorem blockVerificationRule_def {V : Type*} [Fintype V]
    (p q : List V → PMF V) (c : List V) (L : ℕ) (x : Fin L → V) :
    blockVerificationRule p q c L x =
      (PMF.ofFintype (fun i : Fin (L + 1) ↦ ENNReal.ofReal (bvStopProb p q c x i))
        (sum_ofReal_bvStopProb p q c x)).bind fun i ↦
        (if i.1 < L then
          bvResidualPMF p q c (bvWeight p q c (pathPrefix x i)) (List.ofFn (pathPrefix x i).2)
        else p (c ++ List.ofFn x)).map (mkNonempty (pathPrefix x i)) := by rfl

/-- Global single-path block verification algorithm. -/
noncomputable def blockVerificationAlg {V : Type*} [Fintype V] : GlobalSinglePathAlg V :=
  fun p q c L ↦ blockVerificationRule p q c L

/-- Definitional formula for `blockVerificationAlg`. -/
theorem blockVerificationAlg_def {V : Type*} [Fintype V] :
    (blockVerificationAlg : GlobalSinglePathAlg V) =
      fun p q c L ↦ blockVerificationRule p q c L := by rfl

/-- Evaluation of `blockVerificationAlg` at `(p, q, c, L)`. -/
@[simp, grind =]
theorem blockVerificationAlg_apply {V : Type*} [Fintype V]
    (p q : List V → PMF V) (c : List V) (L : ℕ) :
    blockVerificationAlg p q c L = blockVerificationRule p q c L := by rfl

end BVAlgorithm

section BVValidity

private lemma sum_prefix_step {V : Type*} [Fintype V] [DecidableEq V]
    {L i : ℕ} (hi : i < L) (a : Fin i → V) (F : (Fin L → V) → ℝ) :
    (∑ x : Fin L → V with (∀ j : Fin i, x ⟨j.1, lt_trans j.2 hi⟩ = a j), F x) =
    ∑ y : V, ∑ x : Fin L → V with
      (∀ j : Fin (i + 1),
        x ⟨j.1, lt_of_lt_of_le j.2 (Nat.succ_le_of_lt hi)⟩ =
          Fin.snoc (α := fun _ ↦ V) a y j), F x := by
  let fiber : V → Finset (Fin L → V) := fun y ↦ Finset.univ.filter fun x ↦
    ∀ j : Fin (i + 1),
      x ⟨j.1, lt_of_lt_of_le j.2 (Nat.succ_le_of_lt hi)⟩ = Fin.snoc (α := fun _ ↦ V) a y j
  have hunion :
      (Finset.univ.filter fun x : Fin L → V ↦ ∀ j : Fin i, x ⟨j.1, lt_trans j.2 hi⟩ = a j) =
      Finset.univ.biUnion fiber := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, fiber]
    refine ⟨fun hx ↦ ⟨x ⟨i, hi⟩, Fin.lastCases (by rw [Fin.snoc_last]; rfl)
      (fun r ↦ by rw [Fin.snoc_castSucc]; exact hx r)⟩,
      fun ⟨y, hx⟩ j ↦ by have h := hx j.castSucc; rwa [Fin.snoc_castSucc] at h⟩
  rw [hunion, Finset.sum_biUnion fun y₁ _ y₂ _ hne ↦ Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
    have h1 := (Finset.mem_filter.mp hx₁).2 (Fin.last i)
    have h2 := (Finset.mem_filter.mp hx₂).2 (Fin.last i)
    rw [Fin.snoc_last] at h1 h2; exact hne (h1.symm.trans h2)]

private noncomputable def tailRejProb {V : Type*} [Fintype V]
    (p q : List V → PMF V) (c : List V) {L : ℕ} (x : Fin L → V) (i : ℕ) : ℝ :=
  ∏ j : Fin (L + 1) with i ≤ j.1, (1 - bvPrefixAcceptProb p q c x j)

private lemma sum_arDist_mul_tailRej_eq {V : Type*} [Fintype V] [DecidableEq V]
    (p q : List V → PMF V) (c : List V) {L : ℕ} :
    ∀ (m i : ℕ) (hi : i ≤ L), m = L - i → ∀ (a : Fin i → V),
      (∑ x : Fin L → V with (∀ j : Fin i, x ⟨j.1, lt_of_lt_of_le j.2 hi⟩ = a j),
        (arDist q c L x).toReal * tailRejProb p q c x i) =
      (arDist q c i a).toReal * (1 - bvWeightAux p q c i a)
  | 0, i, hi, hm, a => by
      obtain rfl : i = L := by omega
      have hfilt : (Finset.univ.filter fun x : Fin i → V ↦
          ∀ j : Fin i, x ⟨j.1, lt_of_lt_of_le j.2 hi⟩ = a j) = {a} := by
        ext x; simp [funext_iff]
      have hprod : tailRejProb p q c a i = 1 - bvWeightAux p q c i a := by
        have hf : (Finset.univ.filter fun j : Fin (i + 1) ↦ i ≤ j.1) = {Fin.last i} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun h ↦ Fin.ext (by have := Fin.is_le j; simp only [Fin.val_last]; omega),
            fun h ↦ by subst h; simp⟩
        dsimp only [tailRejProb]; rw [hf, Finset.prod_singleton, bvPrefixAcceptProb_last]; rfl
      rw [hfilt, Finset.sum_singleton, hprod]
  | m + 1, i, hi, hm, a => by
      have hi_lt : i < L := by omega
      let i₀ : Fin (L + 1) := ⟨i, Nat.lt_succ_of_lt hi_lt⟩
      let w : ℝ := bvWeightAux p q c i a
      let r : ℝ := bvResidualMass p q c w (List.ofFn a)
      let h₀ : ℝ := if 1 - w + r = 0 then 1 else r / (1 - w + r)
      have hrej_step : ∀ x : Fin L → V,
          (∀ j : Fin i, x ⟨j.1, lt_of_lt_of_le j.2 hi⟩ = a j) →
          tailRejProb p q c x i = (1 - h₀) * tailRejProb p q c x (i + 1) := fun x hx ↦ by
        have hnotmem : i₀ ∉ Finset.univ.filter (fun j : Fin (L + 1) ↦ i + 1 ≤ j.1) := by
          simp [i₀]
        have hpre : pathPrefix x i₀ = ⟨i₀, a⟩ := boundedSeq_eq_iff.mpr ⟨rfl, hx⟩
        have hacc : bvPrefixAcceptProb p q c x i₀ = h₀ := by
          rw [bvPrefixAcceptProb_def, ite_eq_left hi_lt, hpre]; rfl
        dsimp only [tailRejProb]
        rw [filter_ge_eq_insert (Nat.lt_succ_of_lt hi_lt), Finset.prod_insert hnotmem, hacc]
      have hcongr :
          (∑ x : Fin L → V with (∀ j : Fin i, x ⟨j.1, lt_of_lt_of_le j.2 hi⟩ = a j),
            (arDist q c L x).toReal * tailRejProb p q c x i) =
          (1 - h₀) * ∑ x : Fin L → V with (∀ j : Fin i, x ⟨j.1, lt_trans j.2 hi_lt⟩ = a j),
            (arDist q c L x).toReal * tailRejProb p q c x (i + 1) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [hrej_step x (Finset.mem_filter.mp hx).2]; ring
      have hinner : ∀ y : V,
          (∑ x : Fin L → V with (∀ j : Fin (i + 1),
            x ⟨j.1, lt_of_lt_of_le j.2 (Nat.succ_le_of_lt hi_lt)⟩ =
              Fin.snoc (α := fun _ ↦ V) a y j),
            (arDist q c L x).toReal * tailRejProb p q c x (i + 1)) =
          (arDist q c i a).toReal * ((q (c ++ List.ofFn a) y).toReal *
            (1 - bvWeightAux p q c (i + 1) (Fin.snoc a y))) := fun y ↦ by
        rw [sum_arDist_mul_tailRej_eq p q c m (i + 1) (Nat.succ_le_of_lt hi_lt) (by omega)
          (Fin.snoc a y), arDist_snoc, ENNReal.toReal_mul, mul_assoc]
      rw [hcongr, sum_prefix_step hi_lt a]
      simp_rw [hinner, ← Finset.mul_sum, sum_toReal_mul_one_sub_bvWeightAux]
      have hmul : (1 - h₀) * (1 - w + r) = 1 - w := by
        dsimp only [h₀]; split_ifs with hzero
        · have hw : 0 ≤ 1 - w := sub_nonneg.mpr (bvWeightAux_le_one p q c i a)
          have hr := bvResidualMass_nonneg p q c w (List.ofFn a); linarith
        · have hdiv : (1 - r / (1 - w + r)) * (1 - w + r) = (1 - w + r) - r := by
            rw [sub_mul, one_mul, div_mul_cancel₀ _ hzero]
          linarith
      calc (1 - h₀) * ((arDist q c i a).toReal * ((1 - w) + r))
        _ = (arDist q c i a).toReal * ((1 - h₀) * (1 - w + r)) := by ring
        _ = (arDist q c i a).toReal * (1 - w) := by rw [hmul]

/-- Joint prefix tail-acceptance identity: summing `(arDist q c L x).toReal` times the probability
of accepting a prefix of length at least `i` over all draft blocks `x` extending `a : Fin i → V`
equals `(arDist q c i a).toReal * bvWeightAux p q c i a`. -/
theorem sum_arDist_mul_bvStopProb_ge {V : Type*} [Fintype V] [DecidableEq V]
    (p q : List V → PMF V) (c : List V) {L i : ℕ} (hi : i ≤ L) (a : Fin i → V) :
    (∑ x : Fin L → V with (∀ j : Fin i, x ⟨j.1, lt_of_lt_of_le j.2 hi⟩ = a j),
      (arDist q c L x).toReal * ∑ k : Fin (L + 1) with i ≤ k.1, bvStopProb p q c x k) =
    (arDist q c i a).toReal * bvWeightAux p q c i a := by
  have hrew : ∀ x : Fin L → V,
      (arDist q c L x).toReal * (∑ k : Fin (L + 1) with i ≤ k.1, bvStopProb p q c x k) =
      (arDist q c L x).toReal - (arDist q c L x).toReal * tailRejProb p q c x i := fun x ↦ by
    have hge := sum_bvStopProb_ge p q c x ⟨i, Nat.lt_succ_of_le hi⟩
    have hf : (Finset.univ.filter fun k : Fin (L + 1) ↦ i ≤ k.1) =
        Finset.univ.filter fun k : Fin (L + 1) ↦
          (⟨i, Nat.lt_succ_of_le hi⟩ : Fin (L + 1)) ≤ k := rfl
    rw [hf, hge]; dsimp only [tailRejProb]; rw [← hf]; ring
  simp_rw [hrew]
  rw [Finset.sum_sub_distrib, sum_toReal_arDist_prefix q c hi a,
    sum_arDist_mul_tailRej_eq p q c (L - i) i hi rfl a]
  ring

/-- Conditional prefix tail-acceptance identity: whenever `0 < (arDist q c i a).toReal`, the
conditional probability of accepting at least `i` tokens given `X_{1:i} = a` equals
`bvWeightAux p q c i a`. -/
theorem cond_bvStopProb_ge_eq_bvWeightAux {V : Type*} [Fintype V] [DecidableEq V]
    (p q : List V → PMF V) (c : List V) {L i : ℕ} (hi : i ≤ L) (a : Fin i → V)
    (hq : 0 < (arDist q c i a).toReal) :
    (∑ x : Fin L → V with (∀ j : Fin i, x ⟨j.1, lt_of_lt_of_le j.2 hi⟩ = a j),
      (arDist q c L x).toReal * ∑ k : Fin (L + 1) with i ≤ k.1, bvStopProb p q c x k) /
      (arDist q c i a).toReal =
    bvWeightAux p q c i a := by
  rw [sum_arDist_mul_bvStopProb_ge p q c hi a, mul_div_cancel_left₀ _ hq.ne']

/-- Exact marginal stopping probability at a proper prefix `a : Fin i → V` (`i < L`). -/
theorem sum_arDist_mul_bvStopProb_eq {V : Type*} [Fintype V] [DecidableEq V]
    (p q : List V → PMF V) (c : List V) {L i : ℕ} (hi : i < L) (a : Fin i → V) :
    (∑ x : Fin L → V with (∀ j : Fin i, x ⟨j.1, lt_trans j.2 hi⟩ = a j),
      (arDist q c L x).toReal * bvStopProb p q c x ⟨i, Nat.lt_succ_of_lt hi⟩) =
    (arDist q c i a).toReal * bvResidualMass p q c (bvWeightAux p q c i a) (List.ofFn a) := by
  have hsplit : ∀ x : Fin L → V,
      bvStopProb p q c x ⟨i, Nat.lt_succ_of_lt hi⟩ =
        (∑ k : Fin (L + 1) with i ≤ k.1, bvStopProb p q c x k) -
        (∑ k : Fin (L + 1) with i + 1 ≤ k.1, bvStopProb p q c x k) := fun x ↦ by
    have hnotmem : (⟨i, Nat.lt_succ_of_lt hi⟩ : Fin (L + 1)) ∉
        Finset.univ.filter (fun k : Fin (L + 1) ↦ i + 1 ≤ k.1) := by simp
    rw [filter_ge_eq_insert (Nat.lt_succ_of_lt hi), Finset.sum_insert hnotmem]; ring
  have hnext : ∀ y : V,
      (∑ x : Fin L → V with (∀ j : Fin (i + 1),
        x ⟨j.1, lt_of_lt_of_le j.2 (Nat.succ_le_of_lt hi)⟩ = Fin.snoc (α := fun _ ↦ V) a y j),
        (arDist q c L x).toReal * ∑ k : Fin (L + 1) with i + 1 ≤ k.1, bvStopProb p q c x k) =
      (arDist q c i a).toReal *
        ((q (c ++ List.ofFn a) y).toReal * bvWeightAux p q c (i + 1) (Fin.snoc a y)) := fun y ↦ by
    rw [sum_arDist_mul_bvStopProb_ge p q c (Nat.succ_le_of_lt hi) (Fin.snoc a y),
      arDist_snoc, ENNReal.toReal_mul, mul_assoc]
  simp_rw [hsplit, mul_sub]
  rw [Finset.sum_sub_distrib, sum_arDist_mul_bvStopProb_ge p q c hi.le a, sum_prefix_step hi a]
  simp_rw [hnext, ← Finset.mul_sum]
  have hdef := sum_toReal_mul_one_sub_bvWeightAux p q c i a
  have hsum_q : (∑ y : V, (q (c ++ List.ofFn a) y).toReal *
      (1 - bvWeightAux p q c (i + 1) (Fin.snoc a y))) =
      1 - ∑ y : V, (q (c ++ List.ofFn a) y).toReal *
        bvWeightAux p q c (i + 1) (Fin.snoc a y) := by
    simp_rw [mul_sub, mul_one]; rw [Finset.sum_sub_distrib, PMF.sum_toReal_eq_one]
  rw [hsum_q] at hdef
  have hdiff : bvWeightAux p q c i a -
      (∑ y : V, (q (c ++ List.ofFn a) y).toReal * bvWeightAux p q c (i + 1) (Fin.snoc a y)) =
      bvResidualMass p q c (bvWeightAux p q c i a) (List.ofFn a) := by linarith
  rw [← mul_sub, hdiff]

private lemma toReal_blockVerificationRule_mkNonempty {V : Type*} [Fintype V] [DecidableEq V]
    (p q : List V → PMF V) (c : List V) (L : ℕ)
    (x : Fin L → V) (b : BoundedSeq V L) (y : V) :
    (blockVerificationRule p q c L x (mkNonempty b y)).toReal =
      if ∀ j : Fin b.1.1, x ⟨j.1, lt_of_lt_of_le j.2 (Fin.is_le b.1)⟩ = b.2 j then
        bvStopProb p q c x b.1 *
          ((if b.1.1 < L then bvResidualPMF p q c (bvWeight p q c b) (List.ofFn b.2)
            else p (c ++ List.ofFn b.2)) y).toReal
      else 0 := by
  let ν : Fin (L + 1) → PMF V := fun i ↦
    if i.1 < L then
      bvResidualPMF p q c (bvWeight p q c (pathPrefix x i)) (List.ofFn (pathPrefix x i).2)
    else p (c ++ List.ofFn x)
  rw [blockVerificationRule_def, toReal_bind_of_fintype]
  have hmap : ∀ i : Fin (L + 1),
      (PMF.ofFintype (fun j ↦ ENNReal.ofReal (bvStopProb p q c x j))
        (sum_ofReal_bvStopProb p q c x) i).toReal *
      (((ν i).map (mkNonempty (pathPrefix x i))) (mkNonempty b y)).toReal =
      if pathPrefix x i = b then bvStopProb p q c x i * (ν i y).toReal else 0 := fun i ↦ by
    rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (bvStopProb_nonneg p q c x i)]
    have hmap_enn :
        ((ν i).map (mkNonempty (pathPrefix x i))) (mkNonempty b y) =
          if pathPrefix x i = b then ν i y else 0 := by
      rw [PMF.map_apply, tsum_fintype]
      by_cases hbi : pathPrefix x i = b
      · rw [ite_eq_left hbi, Finset.sum_eq_single y]
        · exact ite_eq_left (congrArg (fun w ↦ mkNonempty w y) hbi.symm)
        · intro y' _ hy'; exact ite_eq_right fun h ↦ hy' (mkNonempty_inj.mp h).2.symm
        · intro hm; exact absurd (Finset.mem_univ y) hm
      · rw [ite_eq_right hbi]
        exact Finset.sum_eq_zero fun y' _ ↦ ite_eq_right fun h ↦ hbi (mkNonempty_inj.mp h).1.symm
    rw [hmap_enn]; by_cases hbi : pathPrefix x i = b
    · rw [ite_eq_left hbi, ite_eq_left hbi]
    · rw [ite_eq_right hbi, ite_eq_right hbi, ENNReal.toReal_zero, mul_zero]
  rw [Finset.sum_congr rfl fun i _ ↦ hmap i]
  rw [Finset.sum_eq_single b.1]
  · have hpref_iff : pathPrefix x b.1 = b ↔
        ∀ j : Fin b.1.1, x ⟨j.1, lt_of_lt_of_le j.2 (Fin.is_le b.1)⟩ = b.2 j := by
      rw [boundedSeq_eq_iff]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨rfl, h⟩⟩
    by_cases hpref : pathPrefix x b.1 = b
    · rw [ite_eq_left hpref, ite_eq_left (hpref_iff.mp hpref)]
      congr 2; dsimp only [ν]; split_ifs
      · rw [hpref]
      · have hlen : b.1.1 = L := by have := Fin.is_le b.1; omega
        have hlist : List.ofFn x = List.ofFn b.2 := List.ext_getElem (by simp [hlen])
          fun m _ hm2 ↦ by
            have hm' : m < b.1.1 := by simpa only [List.length_ofFn] using hm2
            simp only [List.getElem_ofFn]
            exact hpref_iff.mp hpref ⟨m, hm'⟩
        rw [hlist]
    · rw [ite_eq_right hpref, ite_eq_right fun h ↦ hpref (hpref_iff.mpr h)]
  · intro i _ hi; exact ite_eq_right fun h ↦ hi (congrArg Sigma.fst h)
  · intro hm; exact absurd (Finset.mem_univ b.1) hm

/-- Exact marginal output probability of `blockVerificationRule` at `mkNonempty b y` when
`b.1.1 < L`. -/
theorem toReal_outputDist_blockVerificationRule_lt {V : Type*} [Fintype V]
    (p q : List V → PMF V) (c : List V) {L : ℕ} (b : BoundedSeq V L) (hb : b.1.1 < L) (y : V) :
    (outputDist q c L 1 (singlePathEquivMultiPathOne V L (blockVerificationRule p q c L))
      (mkNonempty b y)).toReal =
    (arDist q c b.1.1 b.2).toReal *
      max (bvWeight p q c b * (p (c ++ List.ofFn b.2) y).toReal -
        (q (c ++ List.ofFn b.2) y).toReal) 0 := by
  classical
  rw [outputDist_singlePathEquivMultiPathOne, toReal_bind_of_fintype]
  simp_rw [toReal_blockVerificationRule_mkNonempty, ite_eq_left hb]
  have hpull :
      (∑ x : Fin L → V, (arDist q c L x).toReal *
        if ∀ j : Fin b.1.1, x ⟨j.1, lt_of_lt_of_le j.2 (Fin.is_le b.1)⟩ = b.2 j then
          bvStopProb p q c x b.1 *
            (bvResidualPMF p q c (bvWeight p q c b) (List.ofFn b.2) y).toReal
        else 0) =
      (∑ x : Fin L → V with (∀ j : Fin b.1.1, x ⟨j.1, lt_trans j.2 hb⟩ = b.2 j),
        (arDist q c L x).toReal * bvStopProb p q c x ⟨b.1.1, Nat.lt_succ_of_lt hb⟩) *
        (bvResidualPMF p q c (bvWeight p q c b) (List.ofFn b.2) y).toReal := by
    rw [Finset.sum_mul, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ ↦ ?_; split_ifs <;> ring
  rw [hpull, sum_arDist_mul_bvStopProb_eq p q c hb b.2, mul_assoc, ← bvWeight_def,
    bvResidualMass_mul_toReal_bvResidualPMF]

/-- Telescoping difference form of the marginal output probability of `blockVerificationRule` when
`b.1.1 < L`. -/
theorem toReal_outputDist_blockVerificationRule_lt_sub {V : Type*} [Fintype V]
    (p q : List V → PMF V) (c : List V) {L : ℕ} (b : BoundedSeq V L) (hb : b.1.1 < L) (y : V) :
    (outputDist q c L 1 (singlePathEquivMultiPathOne V L (blockVerificationRule p q c L))
      (mkNonempty b y)).toReal =
    (arDist q c b.1.1 b.2).toReal * bvWeight p q c b * (p (c ++ List.ofFn b.2) y).toReal -
      (arDist q c (b.1.1 + 1) (Fin.snoc b.2 y)).toReal *
        bvWeightAux p q c (b.1.1 + 1) (Fin.snoc b.2 y) := by
  rw [toReal_outputDist_blockVerificationRule_lt p q c b hb y]
  have hmax : max (bvWeight p q c b * (p (c ++ List.ofFn b.2) y).toReal -
      (q (c ++ List.ofFn b.2) y).toReal) 0 =
      bvWeight p q c b * (p (c ++ List.ofFn b.2) y).toReal -
        (q (c ++ List.ofFn b.2) y).toReal *
          bvWeightAux p q c (b.1.1 + 1) (Fin.snoc b.2 y) := by
    rw [bvWeight_def, toReal_mul_bvWeightAux_snoc]
    rcases le_total (q (c ++ List.ofFn b.2) y).toReal
        (bvWeightAux p q c b.1.1 b.2 * (p (c ++ List.ofFn b.2) y).toReal) with hle | hle
    · rw [min_eq_left hle, max_eq_left (sub_nonneg.mpr hle)]
    · rw [min_eq_right hle, max_eq_right (sub_nonpos.mpr hle), sub_self]
  rw [hmax, mul_sub, arDist_snoc, ENNReal.toReal_mul]; ring

/-- Exact marginal output probability of `blockVerificationRule` at `mkNonempty b y` when
`b.1.1 = L` (full draft acceptance). -/
theorem toReal_outputDist_blockVerificationRule_last {V : Type*} [Fintype V]
    (p q : List V → PMF V) (c : List V) {L : ℕ} (b : BoundedSeq V L) (hb : b.1.1 = L) (y : V) :
    (outputDist q c L 1 (singlePathEquivMultiPathOne V L (blockVerificationRule p q c L))
      (mkNonempty b y)).toReal =
    (arDist q c b.1.1 b.2).toReal * bvWeight p q c b * (p (c ++ List.ofFn b.2) y).toReal := by
  classical
  have hnotlt : ¬ b.1.1 < L := by omega
  rw [outputDist_singlePathEquivMultiPathOne, toReal_bind_of_fintype]
  simp_rw [toReal_blockVerificationRule_mkNonempty, ite_eq_right hnotlt]
  have hstop_last : ∀ x : Fin L → V,
      bvStopProb p q c x b.1 = ∑ k : Fin (L + 1) with b.1.1 ≤ k.1, bvStopProb p q c x k :=
    fun x ↦ by
      have hf : (Finset.univ.filter fun k : Fin (L + 1) ↦ b.1.1 ≤ k.1) = {b.1} := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h ↦ Fin.ext (by have := Fin.is_le k; omega), fun h ↦ by subst h; exact le_rfl⟩
      rw [hf, Finset.sum_singleton]
  have hpull :
      (∑ x : Fin L → V, (arDist q c L x).toReal *
        if ∀ j : Fin b.1.1, x ⟨j.1, lt_of_lt_of_le j.2 (Fin.is_le b.1)⟩ = b.2 j then
          bvStopProb p q c x b.1 * (p (c ++ List.ofFn b.2) y).toReal
        else 0) =
      (∑ x : Fin L → V with
          (∀ j : Fin b.1.1, x ⟨j.1, lt_of_lt_of_le j.2 (Fin.is_le b.1)⟩ = b.2 j),
        (arDist q c L x).toReal * ∑ k : Fin (L + 1) with b.1.1 ≤ k.1, bvStopProb p q c x k) *
        (p (c ++ List.ofFn b.2) y).toReal := by
    rw [Finset.sum_mul, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [← hstop_last x]; split_ifs <;> ring
  rw [hpull, sum_arDist_mul_bvStopProb_ge p q c (Fin.is_le b.1) b.2, ← bvWeight_def]

private lemma toReal_arDist_cons {V : Type*} [Fintype V]
    (p : List V → PMF V) (c' : List V) (n : ℕ) (z : Fin (n + 1) → V) :
    (arDist p c' (n + 1) z).toReal =
      (p c' (z 0)).toReal * (arDist p (c' ++ [z 0]) n (Fin.tail z)).toReal := by
  rw [toReal_arDist_apply, Fin.prod_univ_succ, prefixList_zero, List.append_nil,
    toReal_arDist_apply]
  congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hpref : prefixList z j.succ = [z 0] ++ prefixList (Fin.tail z) j := by
    refine List.ext_getElem (by simp [prefixList_def]) fun k hk1 hk2 ↦ ?_
    cases k with
    | zero => simp [prefixList_def]
    | succ k => simp [prefixList_def, Fin.tail]
  rw [hpref, List.append_assoc]; rfl

/-- **Unconditional validity of single-path block verification.** Holds for arbitrary next-token
distributions `p` and `q`, context `c`, and draft horizon `L` with no support assumptions. -/
theorem validSinglePath_blockVerificationRule {V : Type*} [Fintype V]
    (p q : List V → PMF V) (c : List V) (L : ℕ) :
    ValidSinglePath p q c L (blockVerificationRule p q c L) := by
  rw [validSinglePath_iff]
  refine ⟨(singlePrefixMatching_iff _).mpr fun x u hu ↦ ?_, ?_⟩
  · rw [blockVerificationRule_def, PMF.mem_support_bind_iff] at hu
    obtain ⟨i, _, hui⟩ := hu; rw [PMF.mem_support_map_iff] at hui
    obtain ⟨y, _, rfl⟩ := hui; rw [initNonempty_mkNonempty, pathPrefix_le_pathPrefix_iff]
    exact Fin.le_last i
  · rw [← outputDist_singlePathEquivMultiPathOne]; ext a
    rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ a) (PMF.apply_ne_top _ a),
      bind_extendNonempty_apply, ENNReal.toReal_sum
        fun i _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
    simp_rw [ENNReal.toReal_mul]
    let φ := singlePathEquivMultiPathOne V L (blockVerificationRule p q c L)
    let T : ℕ → ℝ := fun m ↦
      if hm : m ≤ L then
        let pre : Fin m → V := fun j ↦ a ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_succ_of_le hm)⟩
        let suf : Fin (L + 1 - m) → V := fun j ↦ a ⟨m + j.1, by omega⟩
        (arDist q c m pre).toReal * bvWeightAux p q c m pre *
          (arDist p (c ++ List.ofFn pre) (L + 1 - m) suf).toReal
      else 0
    have hterm : ∀ i : Fin (L + 1),
        (outputDist q c L 1 φ (fullPathPrefixNonempty a i)).toReal *
          (arDist p (c ++ List.ofFn (fullPathPrefixNonempty a i).2) (L - i.1)
            (fullPathSuffix a i)).toReal =
        T i.1 - T (i.1 + 1) := fun i ↦ by
      let pre_i : Fin i.1 → V := fun j ↦ a ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_of_lt i.2)⟩
      let b : BoundedSeq V L := ⟨i, pre_i⟩
      let y : V := a ⟨i.1, i.2⟩
      have hfp_snd : ∀ j : Fin (i.1 + 1),
          (fullPathPrefixNonempty a i).2 j = Fin.snoc (α := fun _ ↦ V) pre_i y j := fun j ↦ by
        rw [fullPathPrefixNonempty_snd]
        by_cases hj : j.1 < i.1
        · rw [show j = Fin.castSucc ⟨j.1, hj⟩ from rfl, Fin.snoc_castSucc]; rfl
        · have hj_eq : j = Fin.last i.1 := Fin.ext (by simp only [Fin.val_last]; omega)
          rw [hj_eq, Fin.snoc_last]; exact congrArg a (Fin.ext (by simp))
      have hfp : fullPathPrefixNonempty a i = mkNonempty b y :=
        nonemptySeq_eq_iff.mpr ⟨rfl, hfp_snd⟩
      have hTi : T i.1 = (arDist q c b.1.1 b.2).toReal * bvWeight p q c b *
          (arDist p (c ++ List.ofFn b.2) (L + 1 - i.1)
            (fun j ↦ a ⟨i.1 + j.1, by omega⟩)).toReal := by
        dsimp only [T]; rw [dite_eq_left (Fin.is_le i)]; rfl
      have hcons : (arDist p (c ++ List.ofFn b.2) (L + 1 - i.1)
            (fun j ↦ a ⟨i.1 + j.1, by omega⟩)).toReal =
          (p (c ++ List.ofFn b.2) y).toReal *
            (arDist p (c ++ List.ofFn (fullPathPrefixNonempty a i).2) (L - i.1)
              (fullPathSuffix a i)).toReal := by
        have hsub : L + 1 - i.1 = (L - i.1) + 1 := by have := i.2; omega
        let z : Fin ((L - i.1) + 1) → V := fun j ↦ a ⟨i.1 + j.1, by omega⟩
        have hz_eq := arDist_cast_eq p (c ++ List.ofFn b.2) hsub
          (fun j ↦ a ⟨i.1 + j.1, by omega⟩) z fun _ ↦ rfl
        have hfp_list_snoc :
            List.ofFn (fullPathPrefixNonempty a i).2 = List.ofFn b.2 ++ [y] := by
          rw [hfp]; exact list_ofFn_snoc b.2 y
        have hlist : (c ++ List.ofFn b.2) ++ [z 0] =
            c ++ List.ofFn (fullPathPrefixNonempty a i).2 := by
          rw [List.append_assoc, hfp_list_snoc]; rfl
        have htail : Fin.tail z = fullPathSuffix a i := by
          ext j; simp only [Fin.tail, z, fullPathSuffix_apply]
          exact congrArg a (Fin.ext (by dsimp; omega))
        rw [hz_eq, toReal_arDist_cons, hlist, htail]; rfl
      rcases lt_or_eq_of_le (Fin.is_le i) with hlt | heq
      · have hsnoc_eq : (fun j : Fin (i.1 + 1) ↦
            a ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_succ_of_le (Nat.succ_le_of_lt hlt))⟩) =
            Fin.snoc b.2 y := funext hfp_snd
        have hTsucc : T (i.1 + 1) =
            (arDist q c (b.1.1 + 1) (Fin.snoc b.2 y)).toReal *
              bvWeightAux p q c (b.1.1 + 1) (Fin.snoc b.2 y) *
              (arDist p (c ++ List.ofFn (fullPathPrefixNonempty a i).2) (L - i.1)
                (fullPathSuffix a i)).toReal := by
          dsimp only [T]; rw [dite_eq_left (Nat.succ_le_of_lt hlt)]
          have hfp_list : List.ofFn (fun j : Fin (i.1 + 1) ↦
              a ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_succ_of_le (Nat.succ_le_of_lt hlt))⟩) =
              List.ofFn (fullPathPrefixNonempty a i).2 := rfl
          rw [hfp_list, hsnoc_eq,
            arDist_cast_eq p (c ++ List.ofFn (fullPathPrefixNonempty a i).2)
              (by omega : L + 1 - (i.1 + 1) = L - i.1)
              (fun j ↦ a ⟨i.1 + 1 + j.1, by omega⟩) (fullPathSuffix a i) (fun _ ↦ rfl)]
        have hout := toReal_outputDist_blockVerificationRule_lt_sub p q c b hlt y
        rw [← hfp] at hout; rw [hout, hTi, hcons, hTsucc]; ring
      · have hTsucc : T (i.1 + 1) = 0 := by dsimp only [T]; exact dite_eq_right (by omega)
        have har0 : (arDist p (c ++ List.ofFn (fullPathPrefixNonempty a i).2) (L - i.1)
            (fullPathSuffix a i)).toReal = 1 := by
          rw [toReal_arDist_apply]; exact Finset.prod_eq_one fun j _ ↦ absurd j.2 (by omega)
        have hout := toReal_outputDist_blockVerificationRule_last p q c b heq y
        rw [← hfp] at hout; rw [hout, hTi, hcons, har0, hTsucc]; ring
    have hsum_term :
        (∑ i : Fin (L + 1),
          (outputDist q c L 1 φ (fullPathPrefixNonempty a i)).toReal *
            (arDist p (c ++ List.ofFn (fullPathPrefixNonempty a i).2) (L - i.1)
              (fullPathSuffix a i)).toReal) =
        ∑ i : Fin (L + 1), (T i.1 - T (i.1 + 1)) :=
      Finset.sum_congr rfl fun i _ ↦ hterm i
    have hT0 : T 0 = (arDist p c (L + 1) a).toReal := by
      dsimp only [T]; rw [dite_eq_left (Nat.zero_le L)]
      have hpre0 : (fun j : Fin 0 ↦ a ⟨j.1, lt_of_lt_of_le j.2 (Nat.zero_le (L + 1))⟩) =
          Fin.elim0 := Subsingleton.elim _ _
      have hsuf0 : arDist p (c ++ []) (L + 1 - 0) (fun j ↦ a ⟨0 + j.1, by omega⟩) =
          arDist p c (L + 1) a := by
        rw [List.append_nil]
        exact arDist_cast_eq p c (Nat.sub_zero (L + 1)) _ a fun j ↦
          congrArg a (Fin.ext (Nat.zero_add j.1))
      have hof0 : List.ofFn (Fin.elim0 : Fin 0 → V) = [] := rfl
      rw [hpre0, arDist_zero, PMF.pure_apply_self, ENNReal.toReal_one, bvWeightAux_zero,
        hof0, hsuf0, one_mul, one_mul]
    have hTL1 : T (L + 1) = 0 := by dsimp only [T]; exact dite_eq_right (by omega)
    rw [hsum_term, Fin.sum_univ_eq_sum_range (fun m ↦ T m - T (m + 1)),
      Finset.sum_range_sub' T (L + 1), hT0, hTL1, sub_zero]

/-- `blockVerificationAlg` is a globally valid single-path verification algorithm. -/
theorem isValidSinglePathAlg_blockVerificationAlg {V : Type*} [Fintype V] :
    IsValidSinglePathAlg (blockVerificationAlg : GlobalSinglePathAlg V) := by
  rw [isValidSinglePathAlg_iff]; intro p q c L
  rw [blockVerificationAlg_apply]; exact validSinglePath_blockVerificationRule p q c L

/-- `blockVerificationAlg` is information-restricted: its output distribution on draft `x` depends
only on the next-token distributions of `p` and `q` along the prefixes of `x`. -/
theorem informationRestrictedSingle_blockVerificationAlg {V : Type*} [Fintype V] :
    InformationRestrictedSingle (blockVerificationAlg : GlobalSinglePathAlg V) := by
  rw [informationRestrictedSingle_iff]
  intro p p' q q' c L x hp hq
  have hw_eq : ∀ (k : ℕ) (hk : k ≤ L),
      bvWeightAux p q c k (fun j : Fin k ↦ x ⟨j.1, lt_of_lt_of_le j.2 hk⟩) =
        bvWeightAux p' q' c k (fun j : Fin k ↦ x ⟨j.1, lt_of_lt_of_le j.2 hk⟩) := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih =>
        intro hk
        let i_k : Fin (L + 1) := ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩
        have hinit : Fin.init (fun j : Fin (k + 1) ↦ x ⟨j.1, lt_of_lt_of_le j.2 hk⟩) =
            fun j : Fin k ↦ x ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_of_succ_le hk)⟩ := rfl
        have hlist : List.ofFn (fun j : Fin k ↦
            x ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_of_succ_le hk)⟩) =
            List.ofFn (pathPrefix x i_k).2 := rfl
        rw [bvWeightAux_succ, bvWeightAux_succ, hinit, ih (Nat.le_of_succ_le hk),
          hlist, hp i_k, hq i_k]
  have hbw : ∀ i : Fin (L + 1),
      bvWeight p q c (pathPrefix x i) = bvWeight p' q' c (pathPrefix x i) :=
    fun i ↦ hw_eq i.1 (Fin.is_le i)
  have hres_mass : ∀ (i : Fin (L + 1)) (w : ℝ),
      bvResidualMass p q c w (List.ofFn (pathPrefix x i).2) =
        bvResidualMass p' q' c w (List.ofFn (pathPrefix x i).2) := fun i w ↦ by
    simp only [bvResidualMass_apply, hp i, hq i]
  have hres_pmf : ∀ (i : Fin (L + 1)) (w : ℝ),
      bvResidualPMF p q c w (List.ofFn (pathPrefix x i).2) =
        bvResidualPMF p' q' c w (List.ofFn (pathPrefix x i).2) := fun i w ↦ by
    ext y; rw [bvResidualPMF_def, bvResidualPMF_def]; simp only [hres_mass i w]
    split_ifs <;> simp only [PMF.ofFintype_apply, hp i, hq i]
  have hacc : ∀ i : Fin (L + 1),
      bvPrefixAcceptProb p q c x i = bvPrefixAcceptProb p' q' c x i := fun i ↦ by
    rw [bvPrefixAcceptProb_def, bvPrefixAcceptProb_def, hbw i, hres_mass i, hbw (Fin.last L)]
  have hstop : ∀ i : Fin (L + 1),
      bvStopProb p q c x i = bvStopProb p' q' c x i := fun i ↦ by
    rw [bvStopProb_def, bvStopProb_def]; simp_rw [hacc]
  have hplast : p (c ++ List.ofFn x) = p' (c ++ List.ofFn x) := by
    have hlast := hp (Fin.last L)
    rwa [show List.ofFn (pathPrefix x (Fin.last L)).2 = List.ofFn x from rfl] at hlast
  rw [blockVerificationAlg_apply, blockVerificationAlg_apply,
    blockVerificationRule_def, blockVerificationRule_def]
  congr 1
  · ext i; simp only [PMF.ofFintype_apply, hstop i]
  · funext i; split_ifs <;> [rw [hbw i, hres_pmf i]; rw [hplast]]

end BVValidity

end Papers.arxiv_2602_16961
