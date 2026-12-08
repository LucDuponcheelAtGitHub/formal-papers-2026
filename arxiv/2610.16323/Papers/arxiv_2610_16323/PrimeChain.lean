module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremy Tan, "A Lean formalisation of the
   disproof of Ramaekers's conjecture", arXiv:2610.16323 (v1), https://arxiv.org/abs/2610.16323v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode, Section 5). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2610_16323.Prerequisites.NumberTheory.UnitEquation.NConjecture.Subsum
public import Mathlib.Data.Nat.Prime.Infinite

import Mathlib.RingTheory.Int.Basic

/-!
# Prime Chains and Zero-Sum Chain Tuples

This module formalizes Section 3.2 of Jeremy Tan, *A Lean formalisation of
the disproof of Ramaekers's conjecture* (`arXiv:2610.16323v1`), constructing strictly more-than-
doubling prime sequences (`Papers.arxiv_2610_16323.primeChain`) and proving that the associated
zero-sum $(n + 2)$-tuples (`Papers.arxiv_2610_16323.seqChainTup`,
`Papers.arxiv_2610_16323.chainTup`) satisfy the strong subsum condition
(`DiophantineQuality.StrongSSC`) by inductive subsum-block contraction.

## Main declarations

* `Papers.arxiv_2610_16323.primeChain`, `Papers.arxiv_2610_16323.primeChain_zero`,
  `Papers.arxiv_2610_16323.primeChain_succ`: computable prime chain starting strictly above a
  seed `s` with each subsequent prime strictly exceeding twice its predecessor.
* `Papers.arxiv_2610_16323.prime_primeChain`, `Papers.arxiv_2610_16323.strictMono_primeChain`,
  `Papers.arxiv_2610_16323.lt_primeChain`, `Papers.arxiv_2610_16323.odd_primeChain`,
  `Papers.arxiv_2610_16323.coprime_primeChain`, `Papers.arxiv_2610_16323.isCoprime_primeChain`:
  primality, strict monotonicity, lower bounds, parity for `2 ≤ s`, and pairwise coprimality.
* `Papers.arxiv_2610_16323.add_sum_lt_of_two_mul_lt`,
  `Papers.arxiv_2610_16323.add_sum_primeChain_lt`: inductive partial-sum dominance
  `m + ∑_{i < n} p_i < p_n` for sequences with `m ≤ s < p_0` and `2 p_i < p_{i+1}`.
* `Papers.arxiv_2610_16323.seqChainTup`, `Papers.arxiv_2610_16323.strongSSC_seqChainTup`,
  `Papers.arxiv_2610_16323.chainTup`, `Papers.arxiv_2610_16323.strongSSC_chainTup`: zero-sum
  $(n + 2)$-tuples `(p_0, ..., p_{n-1}, m, -(m + ∑_{i < n} p_i))` and their strong subsum property
  for `0 < m ≤ s`.

## Source correspondence

* Section 3.2 (`\label{primechain}`, lines 302–342 of `main.tex`,
  `arXiv:2610.16323v1`):
  * Definition of `primeChain` (lines 306–311): `Papers.arxiv_2610_16323.primeChain`,
    `Papers.arxiv_2610_16323.primeChain_zero`, `Papers.arxiv_2610_16323.primeChain_succ`,
    `Papers.arxiv_2610_16323.prime_primeChain`, `Papers.arxiv_2610_16323.lt_primeChain_zero`,
    `Papers.arxiv_2610_16323.two_mul_lt_primeChain_succ`,
    `Papers.arxiv_2610_16323.strictMono_primeChain`, `Papers.arxiv_2610_16323.lt_primeChain`,
    `Papers.arxiv_2610_16323.primeChain_pos`, `Papers.arxiv_2610_16323.odd_primeChain`,
    `Papers.arxiv_2610_16323.coprime_primeChain`,
    `Papers.arxiv_2610_16323.isCoprime_primeChain`.
  * Definition of `chainTup` (lines 315–320): `Papers.arxiv_2610_16323.seqChainTup`,
    `Papers.arxiv_2610_16323.chainTup`, `Papers.arxiv_2610_16323.sum_seqChainTup`,
    `Papers.arxiv_2610_16323.sum_chainTup`.
  * Lemma `strongSSC_chainTup` and partial-sum inequality (lines 322–339):
    `Papers.arxiv_2610_16323.add_sum_lt_of_two_mul_lt`,
    `Papers.arxiv_2610_16323.add_sum_primeChain_lt`,
    `Papers.arxiv_2610_16323.strongSSC_seqChainTup`,
    `Papers.arxiv_2610_16323.strongSSC_chainTup`.

## Formalization Notes

None.
-/

public section

open DiophantineQuality

namespace Papers.arxiv_2610_16323

/-! ### 1. Super-Doubling Prime Chains -/

/-- `primeChain s` is the lexicographically earliest sequence of prime numbers satisfying
`s < primeChain s 0` and `2 * primeChain s n < primeChain s (n + 1)` for all `n : ℕ`. -/
def primeChain (s : ℕ) : ℕ → ℕ
  | 0 => Nat.find (Nat.exists_infinite_primes (s + 1))
  | n + 1 => Nat.find (Nat.exists_infinite_primes (2 * primeChain s n + 1))

/-- Base value of `Papers.arxiv_2610_16323.primeChain` at index `0`. -/
@[simp]
theorem primeChain_zero (s : ℕ) :
    primeChain s 0 = Nat.find (Nat.exists_infinite_primes (s + 1)) := by
  rfl

/-- Step value of `Papers.arxiv_2610_16323.primeChain` at index `n + 1`. -/
@[simp]
theorem primeChain_succ (s n : ℕ) :
    primeChain s (n + 1) = Nat.find (Nat.exists_infinite_primes (2 * primeChain s n + 1)) := by
  rfl

/-- Every entry of `Papers.arxiv_2610_16323.primeChain s` is prime. -/
theorem prime_primeChain (s i : ℕ) : (primeChain s i).Prime := by
  cases i with
  | zero => exact (Nat.find_spec (Nat.exists_infinite_primes (s + 1))).2
  | succ n => exact (Nat.find_spec (Nat.exists_infinite_primes (2 * primeChain s n + 1))).2

/-- The initial prime `primeChain s 0` is strictly greater than `s`. -/
theorem lt_primeChain_zero (s : ℕ) : s < primeChain s 0 :=
  Nat.lt_of_succ_le (Nat.find_spec (Nat.exists_infinite_primes (s + 1))).1

/-- Each subsequent prime in `primeChain s` strictly exceeds twice the preceding prime. -/
theorem two_mul_lt_primeChain_succ (s i : ℕ) :
    2 * primeChain s i < primeChain s (i + 1) :=
  Nat.lt_of_succ_le (Nat.find_spec (Nat.exists_infinite_primes (2 * primeChain s i + 1))).1

/-- Every entry of `primeChain s` is strictly positive. -/
theorem primeChain_pos (s i : ℕ) : 0 < primeChain s i :=
  (prime_primeChain s i).pos

/-- The sequence `primeChain s` is strictly increasing. -/
theorem strictMono_primeChain (s : ℕ) : StrictMono (primeChain s) :=
  strictMono_nat_of_lt_succ fun i ↦ by
    have hpos := primeChain_pos s i
    have hstep := two_mul_lt_primeChain_succ s i
    omega

/-- Every entry of `primeChain s` is strictly greater than the seed `s`. -/
theorem lt_primeChain (s i : ℕ) : s < primeChain s i :=
  lt_of_lt_of_le (lt_primeChain_zero s) ((strictMono_primeChain s).monotone (Nat.zero_le i))

/-- When the seed satisfies `2 ≤ s`, every prime in `primeChain s` is odd. -/
theorem odd_primeChain {s : ℕ} (hs : 2 ≤ s) (i : ℕ) : Odd (primeChain s i) := by
  have hgt := lt_primeChain s i
  exact (prime_primeChain s i).odd_of_ne_two (by omega)

/-- Distinct entries of `primeChain s` are coprime natural numbers. -/
theorem coprime_primeChain {s i j : ℕ} (hij : i ≠ j) :
    (primeChain s i).Coprime (primeChain s j) :=
  (Nat.coprime_primes (prime_primeChain s i) (prime_primeChain s j)).mpr
    ((strictMono_primeChain s).injective.ne hij)

/-- Distinct entries of `primeChain s`, cast to `ℤ`, are coprime in `ℤ`. -/
theorem isCoprime_primeChain {s i j : ℕ} (hij : i ≠ j) :
    IsCoprime (primeChain s i : ℤ) (primeChain s j : ℤ) :=
  (coprime_primeChain hij).isCoprime

/-- If `m ≤ s < p 0` and `2 * p i < p (i + 1)` for all `i < n`, then `m + ∑ i < n, p i < p n`. -/
theorem add_sum_lt_of_two_mul_lt {m s n : ℕ} {p : ℕ → ℕ} (hms : m ≤ s) (hp0 : s < p 0)
    (hp : ∀ i < n, 2 * p i < p (i + 1)) :
    m + ∑ i ∈ Finset.range n, p i < p n := by
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, add_zero]
    omega
  | succ k ih =>
    have hprev := ih fun i hi ↦ hp i (Nat.lt_succ_of_lt hi)
    have hstep := hp k (Nat.lt_succ_self k)
    rw [Finset.sum_range_succ]
    omega

/-- For `m ≤ s` and any `n : ℕ`, `m` plus the sum of the first `n` primes of `primeChain s` is
strictly smaller than `primeChain s n`. -/
theorem add_sum_primeChain_lt {s m : ℕ} (hms : m ≤ s) (n : ℕ) :
    m + ∑ i ∈ Finset.range n, primeChain s i < primeChain s n :=
  add_sum_lt_of_two_mul_lt hms (lt_primeChain_zero s) fun i _ ↦ two_mul_lt_primeChain_succ s i

/-! ### 2. Zero-Sum Chain Tuples and Strong Subsum Property -/

/-- General zero-sum $(n + 2)$-tuple `(p 0, ..., p (n - 1), m, -(m + ∑ k < n, p k))` attached to a
sequence `p : ℕ → ℕ` and positive integer `m`. -/
def seqChainTup (p : ℕ → ℕ) (n m : ℕ) (i : Fin (n + 2)) : ℤ :=
  i.addCases (fun j ↦ (p j.1 : ℤ)) fun
    | 0 => m
    | 1 => -((m : ℤ) + ∑ k ∈ Finset.range n, (p k : ℤ))

/-- Definitional unfolding of `Papers.arxiv_2610_16323.seqChainTup`. -/
theorem seqChainTup_def (p : ℕ → ℕ) (n m : ℕ) (i : Fin (n + 2)) :
    seqChainTup p n m i =
      i.addCases (fun j ↦ (p j.1 : ℤ)) fun
        | 0 => m
        | 1 => -((m : ℤ) + ∑ k ∈ Finset.range n, (p k : ℤ)) := by
  rfl

@[simp]
theorem seqChainTup_castAdd (p : ℕ → ℕ) (n m : ℕ) (j : Fin n) :
    seqChainTup p n m (Fin.castAdd 2 j) = (p j.1 : ℤ) := by
  simp [seqChainTup_def]

@[simp]
theorem seqChainTup_natAdd_zero (p : ℕ → ℕ) (n m : ℕ) :
    seqChainTup p n m (Fin.natAdd n 0) = m := by
  simp [seqChainTup_def]

@[simp]
theorem seqChainTup_natAdd_one (p : ℕ → ℕ) (n m : ℕ) :
    seqChainTup p n m (Fin.natAdd n 1) = -((m : ℤ) + ∑ k ∈ Finset.range n, (p k : ℤ)) := by
  simp [seqChainTup_def]

/-- The entries of `seqChainTup p n m` sum to `0`. -/
@[simp]
theorem sum_seqChainTup (p : ℕ → ℕ) (n m : ℕ) :
    ∑ i, seqChainTup p n m i = 0 := by
  rw [Fin.sum_univ_add, Fin.sum_univ_two]
  simp only [seqChainTup_castAdd, seqChainTup_natAdd_zero, seqChainTup_natAdd_one]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ (p k : ℤ)) n]
  ring

/-- If `0 < m ≤ s` and `p` satisfies `s < p 0` (when `0 < n`) and `2 * p i < p (i + 1)` for all
`i + 1 < n`, then the $(n + 2)$-tuple `seqChainTup p n m` satisfies the strong subsum condition. -/
theorem strongSSC_seqChainTup {n m s : ℕ} {p : ℕ → ℕ} (hm : 0 < m) (hms : m ≤ s)
    (hp0 : 0 < n → s < p 0) (hp : ∀ i, i + 1 < n → 2 * p i < p (i + 1)) :
    StrongSSC (seqChainTup p n m) := by
  induction n with
  | zero =>
    let e : Fin 2 ≃ Fin (0 + 2) := finCongr (Nat.zero_add 2).symm
    have hcomp : seqChainTup p 0 m ∘ e = ![(m : ℤ), -(m : ℤ)] := by
      ext i
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
      · change seqChainTup p 0 m (Fin.natAdd 0 0) = (m : ℤ)
        rw [seqChainTup_natAdd_zero]
      · change seqChainTup p 0 m (Fin.natAdd 0 1) = -(m : ℤ)
        rw [seqChainTup_natAdd_one]
        simp
    rw [← strongSSC_comp_equiv_iff e, hcomp]
    exact strongSSC_pair_neg (Int.natCast_ne_zero.mpr hm.ne')
  | succ k ih =>
    let head : Fin (k + 1) → ℤ := Fin.snoc (fun j : Fin k ↦ (p j.1 : ℤ)) (m : ℤ)
    let tail : Fin 2 → ℤ :=
      ![(p k : ℤ), -((m : ℤ) + ∑ j ∈ Finset.range (k + 1), (p j : ℤ))]
    let u : Fin ((k + 1) + 2) := Fin.castAdd 2 (Fin.last k)
    let v : Fin ((k + 1) + 2) := Fin.natAdd (k + 1) 0
    let e : Fin ((k + 1) + 2) ≃ Fin ((k + 1) + 2) := Equiv.swap u v
    have hcomp : seqChainTup p (k + 1) m ∘ e = Fin.addCases head tail := by
      ext idx
      refine Fin.addCases (fun i ↦ ?_) (fun r ↦ ?_) idx
      · refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · change seqChainTup p (k + 1) m (e u) = Fin.addCases head tail u
          simp [e, u, v, head]
        · have hju : Fin.castAdd 2 j.castSucc ≠ u := by
            intro h
            have hv := congrArg Fin.val h
            simp only [u, Fin.val_castAdd, Fin.val_castSucc, Fin.val_last] at hv
            exact j.isLt.ne hv
          have hjv : Fin.castAdd 2 j.castSucc ≠ v := by
            intro h
            have hv := congrArg Fin.val h
            simp only [v, Fin.val_castAdd, Fin.val_castSucc, Fin.val_natAdd] at hv
            omega
          simp [Function.comp_apply, e, Equiv.swap_apply_of_ne_of_ne hju hjv, head]
      · rcases Fin.exists_fin_two.mp ⟨r, rfl⟩ with rfl | rfl
        · change seqChainTup p (k + 1) m (e v) = Fin.addCases head tail v
          simp [e, u, v, tail]
        · have h1u : Fin.natAdd (k + 1) (1 : Fin 2) ≠ u := by
            intro h
            have hv := congrArg Fin.val h
            simp only [u, Fin.val_natAdd, Fin.val_castAdd, Fin.val_last] at hv
            omega
          have h1v : Fin.natAdd (k + 1) (1 : Fin 2) ≠ v := by
            intro h
            have hv := congrArg Fin.val h
            simp only [v, Fin.val_natAdd] at hv
            omega
          simp [Function.comp_apply, e, Equiv.swap_apply_of_ne_of_ne h1u h1v, tail]
    have hhead_sum : ∑ i : Fin (k + 1), (head i).natAbs = m + ∑ j ∈ Finset.range k, p j := by
      rw [Fin.sum_univ_castSucc]
      simp only [head, Fin.snoc_castSucc, Fin.snoc_last, Int.natAbs_natCast]
      rw [Fin.sum_univ_eq_sum_range p k, add_comm]
    have hdom : m + ∑ j ∈ Finset.range k, p j < p k :=
      add_sum_lt_of_two_mul_lt hms (hp0 (Nat.succ_pos k))
        (fun i hi ↦ hp i (Nat.add_lt_add_right hi 1))
    have hblock : IsSubsumBlock (Fin.addCases head tail)
        (Finset.univ.map (Fin.natAddEmb (k + 1))) := by
      refine IsSubsumBlock.pair_of_sum_natAbs_lt ?_ ?_ ?_
      · rw [hhead_sum, Int.natAbs_natCast]
        exact hdom
      · rw [hhead_sum, Int.natAbs_neg]
        have hcast : ((m : ℤ) + ∑ j ∈ Finset.range (k + 1), (p j : ℤ)) =
            ((m + ∑ j ∈ Finset.range (k + 1), p j : ℕ) : ℤ) := by
          push_cast
          rfl
        rw [hcast, Int.natAbs_natCast, Finset.sum_range_succ]
        omega
      · have hnonneg : (0 : ℤ) ≤ (p k : ℤ) * ((m : ℤ) + ∑ j ∈ Finset.range (k + 1), (p j : ℤ)) :=
          mul_nonneg (Nat.cast_nonneg _)
            (add_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _))
        linarith
    have hsnoc : Fin.snoc head (∑ r : Fin 2, tail r) = seqChainTup p k m := by
      have htail_sum : ∑ r : Fin 2, tail r = -((m : ℤ) + ∑ j ∈ Finset.range k, (p j : ℤ)) := by
        simp only [tail, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, Finset.sum_range_succ]
        ring
      rw [htail_sum]
      ext idx
      refine Fin.addCases (m := k) (n := 2) (fun j ↦ ?_) (fun r ↦ ?_) idx
      · have hj : Fin.castAdd 2 j = j.castSucc.castSucc := by
          ext
          rfl
        rw [seqChainTup_castAdd, hj, Fin.snoc_castSucc]
        simp [head]
      · rcases Fin.exists_fin_two.mp ⟨r, rfl⟩ with rfl | rfl
        · have h0 : Fin.natAdd k (0 : Fin 2) = (Fin.last k).castSucc := by
            ext
            simp
          rw [seqChainTup_natAdd_zero, h0, Fin.snoc_castSucc]
          simp [head]
        · have h1 : Fin.natAdd k (1 : Fin 2) = Fin.last (k + 1) := by
            ext
            simp
          rw [seqChainTup_natAdd_one, h1, Fin.snoc_last]
    have hprev : StrongSSC (seqChainTup p k m) :=
      ih (fun _ ↦ hp0 (Nat.succ_pos k)) (fun i hi ↦ hp i (Nat.lt_succ_of_lt hi))
    rw [← strongSSC_comp_equiv_iff e, hcomp]
    apply strongSSC_addCases_of_isSubsumBlock hblock
    rwa [hsnoc]

/-- Zero-sum $(n + 2)$-tuple built from the first `n` primes of `primeChain s`, `m`, and
`-(m + ∑ k < n, primeChain s k)`. -/
def chainTup (n m s : ℕ) (i : Fin (n + 2)) : ℤ :=
  i.addCases (fun j ↦ (primeChain s j.1 : ℤ)) fun
    | 0 => m
    | 1 => -((m : ℤ) + ∑ k ∈ Finset.range n, (primeChain s k : ℤ))

/-- Definitional unfolding of `Papers.arxiv_2610_16323.chainTup`. -/
theorem chainTup_def (n m s : ℕ) (i : Fin (n + 2)) :
    chainTup n m s i =
      i.addCases (fun j ↦ (primeChain s j.1 : ℤ)) fun
        | 0 => m
        | 1 => -((m : ℤ) + ∑ k ∈ Finset.range n, (primeChain s k : ℤ)) := by
  rfl

/-- `chainTup n m s` specializes `seqChainTup` to `primeChain s`. -/
theorem chainTup_eq_seqChainTup (n m s : ℕ) :
    chainTup n m s = seqChainTup (primeChain s) n m := by
  rfl

@[simp]
theorem chainTup_castAdd (n m s : ℕ) (j : Fin n) :
    chainTup n m s (Fin.castAdd 2 j) = (primeChain s j.1 : ℤ) := by
  simp [chainTup_eq_seqChainTup]

@[simp]
theorem chainTup_natAdd_zero (n m s : ℕ) :
    chainTup n m s (Fin.natAdd n 0) = m := by
  simp [chainTup_eq_seqChainTup]

@[simp]
theorem chainTup_natAdd_one (n m s : ℕ) :
    chainTup n m s (Fin.natAdd n 1) = -((m : ℤ) + ∑ k ∈ Finset.range n, (primeChain s k : ℤ)) := by
  simp [chainTup_eq_seqChainTup]

/-- The entries of `chainTup n m s` sum to `0`. -/
@[simp]
theorem sum_chainTup (n m s : ℕ) :
    ∑ i, chainTup n m s i = 0 := by
  simp [chainTup_eq_seqChainTup]

/-- Whenever `0 < m ≤ s`, the $(n + 2)$-tuple `chainTup n m s` satisfies the strong subsum
condition. -/
theorem strongSSC_chainTup {n m s : ℕ} (hm : 0 < m) (hms : m ≤ s) :
    StrongSSC (chainTup n m s) := by
  rw [chainTup_eq_seqChainTup]
  exact strongSSC_seqChainTup hm hms (fun _ ↦ lt_primeChain_zero s)
    (fun i _ ↦ two_mul_lt_primeChain_succ s i)

end Papers.arxiv_2610_16323
