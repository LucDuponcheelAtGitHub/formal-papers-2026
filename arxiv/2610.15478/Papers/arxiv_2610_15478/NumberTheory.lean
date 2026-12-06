module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarah Dépernet, Engel Lefaucheux,
   "Execution-Time Opacity in (Controllable) Timed Automata is Hard", arXiv:2610.15478,
   https://arxiv.org/abs/2610.15478, DOI: https://doi.org/10.4204/EPTCS.454.7. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Order.Interval.Finset.Nat

/-!
# Elementary LCM and Prime Bounds

Self-contained elementary number-theoretic bounds used in both Theorem 1 (`coNEXP`-hardness via
CRT prime moduli) and Theorem 2 (`EXPSPACE`-hardness via the countdown gadget `B_♯` whose private
durations lie at multiples of `lcm(1, ..., N - 1) * N`, `ET-opacity.tex:1954-1972`):

* `lcmRange n = lcm(1, ..., n)`.
* `centralBinom_primePow_le`: every prime-power factor of `Nat.choose (2 * m) m` is at most `2 * m`.
* `choose_dvd_lcmRange`: `Nat.choose (2 * m) m ∣ lcmRange (2 * m)` for all `m ≥ 1`.
* `two_pow_le_lcmRange`: `2 ^ m ≤ lcmRange (2 * m)` for all `m ≥ 1`.
* `nth_prime_le_quadratic`: `Nat.nth Nat.Prime k ≤ 8 * (k + 3) ^ 2` for all `k : ℕ`.
-/

open scoped BigOperators

public section

namespace Papers.arxiv_2610_15478

/-- Least common multiple `lcm(1, ..., n)` of the first `n` positive integers. -/
@[expose] def lcmRange (n : ℕ) : ℕ :=
  (Finset.Icc 1 n).lcm id

theorem dvd_lcmRange {k n : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) : k ∣ lcmRange n :=
  Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hk1, hkn⟩)

theorem lcmRange_pos (n : ℕ) : 0 < lcmRange n := by
  by_contra h0
  have heq : lcmRange n = 0 := Nat.eq_zero_of_le_zero (not_lt.mp h0)
  rw [lcmRange, Finset.lcm_eq_zero_iff] at heq
  rcases heq with ⟨k, hk, hk0⟩
  simp only [Finset.mem_Icc, id_eq] at hk hk0
  omega

/-- Every prime-power factor `p ^ v_p(C(2m, m))` of the central binomial coefficient is at most
`2 * m`. -/
theorem centralBinom_primePow_le {m p : ℕ} (hm : 1 ≤ m) (hp : p.Prime) :
    p ^ (Nat.choose (2 * m) m).factorization p ≤ 2 * m := by
  have hlog := Nat.factorization_add_factorization_choose_le_log (p := p) (n := 2 * m) (k := m)
    (by omega)
  exact (Nat.pow_le_pow_right hp.pos (Nat.le_trans (Nat.le_add_left _ _) hlog)).trans
    (Nat.pow_log_le_self p (by omega))

/-- The central binomial coefficient `C(2m, m)` divides `lcm(1, ..., 2m)` for all `m ≥ 1`. -/
theorem choose_dvd_lcmRange {m : ℕ} (hm : 1 ≤ m) :
    Nat.choose (2 * m) m ∣ lcmRange (2 * m) := by
  have hpos : 0 < Nat.choose (2 * m) m := Nat.choose_pos (by omega)
  rw [← Nat.factorization_le_iff_dvd hpos.ne' (lcmRange_pos (2 * m)).ne']
  intro p
  by_cases hp : p.Prime
  · have hle : p ^ (Nat.choose (2 * m) m).factorization p ≤ 2 * m :=
      centralBinom_primePow_le hm hp
    have hdvd : p ^ (Nat.choose (2 * m) m).factorization p ∣ lcmRange (2 * m) :=
      dvd_lcmRange (Nat.one_le_pow _ _ hp.pos) hle
    exact (hp.pow_dvd_iff_le_factorization (lcmRange_pos (2 * m)).ne').mp hdvd
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- Elementary exponential lower bound on the central binomial coefficient: `2 ^ m ≤ C(2m, m)`. -/
theorem two_pow_le_centralBinom (m : ℕ) : 2 ^ m ≤ Nat.choose (2 * m) m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep : 2 * Nat.choose (2 * m) m ≤ Nat.choose (2 * (m + 1)) (m + 1) := by
      have hrec : (m + 1) * Nat.choose (2 * m + 2) (m + 1) =
          (2 * m + 2) * Nat.choose (2 * m + 1) m := by
        simpa [Nat.mul_comm] using (Nat.add_one_mul_choose_eq (2 * m + 1) m).symm
      have hge : Nat.choose (2 * m) m ≤ Nat.choose (2 * m + 1) m := by
        cases m with
        | zero => simp
        | succ k =>
          rw [Nat.choose_succ_succ]
          exact Nat.le_add_left _ _
      have hmul : (m + 1) * (2 * Nat.choose (2 * m) m) ≤
          (m + 1) * Nat.choose (2 * (m + 1)) (m + 1) := by
        calc
          (m + 1) * (2 * Nat.choose (2 * m) m)
              = (2 * m + 2) * Nat.choose (2 * m) m := by ring
          _ ≤ (2 * m + 2) * Nat.choose (2 * m + 1) m := Nat.mul_le_mul_left _ hge
          _ = (m + 1) * Nat.choose (2 * (m + 1)) (m + 1) := by
                simpa [Nat.mul_add] using hrec.symm
      exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos m)
    calc
      2 ^ (m + 1) = 2 * 2 ^ m := by ring
      _ ≤ 2 * Nat.choose (2 * m) m := Nat.mul_le_mul_left 2 ih
      _ ≤ Nat.choose (2 * (m + 1)) (m + 1) := hstep

/-- Elementary exponential lower bound on `lcm(1, ..., 2m)`: `2 ^ m ≤ lcmRange (2 * m)` for
all `m ≥ 1`. -/
theorem two_pow_le_lcmRange {m : ℕ} (hm : 1 ≤ m) : 2 ^ m ≤ lcmRange (2 * m) :=
  (two_pow_le_centralBinom m).trans
    (Nat.le_of_dvd (lcmRange_pos (2 * m)) (choose_dvd_lcmRange hm))

/-- Elementary upper bound `C(2m, m) ≤ (2m) ^ π(2m)` via prime-power factorization. -/
private theorem centralBinom_le_pow_card_primes {m : ℕ} (hm : 1 ≤ m) :
    Nat.choose (2 * m) m ≤
      (2 * m) ^ ((Finset.Icc 1 (2 * m)).filter Nat.Prime).card := by
  have hpos : 0 < Nat.choose (2 * m) m := Nat.choose_pos (by omega)
  let P := (Finset.Icc 1 (2 * m)).filter Nat.Prime
  have hsub : (Nat.choose (2 * m) m).primeFactors ⊆ P := by
    intro p hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hdvd : p ∣ Nat.choose (2 * m) m := Nat.dvd_of_mem_primeFactors hp
    have hpow := centralBinom_primePow_le hm hprime
    have hv : 1 ≤ (Nat.choose (2 * m) m).factorization p :=
      hprime.factorization_pos_of_dvd hpos.ne' hdvd
    have hp_le : p ≤ 2 * m :=
      (by simpa using Nat.pow_le_pow_right hprime.pos hv : p ≤ _).trans hpow
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hprime.one_lt.le, hp_le⟩, hprime⟩
  calc
    Nat.choose (2 * m) m
        = ∏ p ∈ (Nat.choose (2 * m) m).primeFactors,
            p ^ (Nat.choose (2 * m) m).factorization p :=
          (Nat.prod_primeFactors_pow_factorization hpos.ne')
    _ ≤ ∏ p ∈ P, p ^ (Nat.choose (2 * m) m).factorization p :=
          Finset.prod_le_prod_of_subset_of_one_le hsub fun p hp _ ↦
            Nat.one_le_pow _ _ (Finset.mem_filter.mp hp).2.pos
    _ ≤ ∏ _p ∈ P, (2 * m) :=
          Finset.prod_le_prod fun p hp ↦
            centralBinom_primePow_le hm (Finset.mem_filter.mp hp).2
    _ = (2 * m) ^ P.card := by simp

private theorem eight_mul_sq_le_two_pow_four_mul (t : ℕ) (ht : 3 ≤ t) :
    8 * t ^ 2 ≤ 2 ^ (4 * t) := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases ht3 : t < 3
    · have : t = 2 := by omega
      subst this; norm_num
    · have ih' := ih (by omega)
      have hsq : (t + 1) ^ 2 ≤ 16 * t ^ 2 := by nlinarith
      calc
        8 * (t + 1) ^ 2 ≤ 16 * (8 * t ^ 2) := by omega
        _ ≤ 16 * 2 ^ (4 * t) := Nat.mul_le_mul_left 16 ih'
        _ = 2 ^ (4 * (t + 1)) := by rw [Nat.mul_add, pow_add]; norm_num; ring

/-- Elementary quadratic upper bound on the `k`-th prime: `Nat.nth Nat.Prime k ≤ 8 * (k + 3) ^ 2`.
Used to bound bit-lengths of CRT prime moduli in Theorem 1. -/
theorem nth_prime_le_quadratic (k : ℕ) : Nat.nth Nat.Prime k ≤ 8 * (k + 3) ^ 2 := by
  let t := k + 3
  let m := 4 * t ^ 2
  have hm : 1 ≤ m := by
    have ht : 1 ≤ t := by omega
    have hsq : 1 ≤ t ^ 2 := Nat.one_le_pow 2 t ht
    dsimp only [m]; omega
  let P := (Finset.Icc 1 (2 * m)).filter Nat.Prime
  have hcard : k < P.card := by
    by_contra hle
    have hle' : P.card ≤ k := not_lt.mp hle
    have h1 : 2 ^ m ≤ (2 * m) ^ P.card :=
      (two_pow_le_centralBinom m).trans (centralBinom_le_pow_card_primes hm)
    have h2 : (2 * m) ^ P.card ≤ (2 * m) ^ k :=
      Nat.pow_le_pow_right (by omega) hle'
    have h3 : 2 * m ≤ 2 ^ (4 * t) := by
      have : 2 * m = 8 * t ^ 2 := by dsimp only [m]; ring
      rw [this]
      exact eight_mul_sq_le_two_pow_four_mul t (by omega)
    have h4 : (2 * m) ^ k ≤ 2 ^ (4 * t * k) := by
      calc
        (2 * m) ^ k ≤ (2 ^ (4 * t)) ^ k := Nat.pow_le_pow_left h3 k
        _ = 2 ^ (4 * t * k) := (pow_mul 2 (4 * t) k).symm
    have h5 : 2 ^ (4 * t * k) < 2 ^ m := by
      apply Nat.pow_lt_pow_right (by norm_num)
      have : 4 * t * k < 4 * t * t := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      have hm_eq : m = 4 * t * t := by dsimp only [m]; ring
      omega
    omega
  have hcount : k < Nat.count Nat.Prime (2 * m + 1) := by
    have hsub : P ⊆ (Finset.range (2 * m + 1)).filter Nat.Prime := by
      intro p hp
      simp only [P, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hp ⊢
      exact ⟨by omega, hp.2⟩
    have hle := Finset.card_le_card hsub
    rw [Nat.count_eq_card_filter_range]
    exact lt_of_lt_of_le hcard hle
  have hlt : Nat.nth Nat.Prime k < 2 * m + 1 :=
    (Nat.nth_lt_of_lt_count hcount)
  have h2m : 2 * m = 8 * (k + 3) ^ 2 := by dsimp only [m, t]; ring
  omega

end Papers.arxiv_2610_15478
