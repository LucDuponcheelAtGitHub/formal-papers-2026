module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremy Schlitt, "Multiplication Tables for
   Integers with Restricted Prime Factors", arXiv:2603.19212v2, https://arxiv.org/abs/2603.19212.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.MaxPrimeFac
public import Papers.arxiv_2603_19212.Defs
public import Papers.arxiv_2603_19212.MultiplicativeBounds

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Chebyshev
import Papers.arxiv_2603_19212.Propinquity
import Papers.arxiv_2603_19212.SieveCount
import Papers.arxiv_2603_19212.UpperBoundHelpers

/-!
# Upper Bound Reduction to Divisor Propinquity Sums (Lemmas 4.2, 4.3, and eq. (4.1))

Formalization under standard Lean axioms of Lemma 4.2, Lemma 4.3, and equation (4.1) of Jeremy
Schlitt,
*Multiplication tables for integers with restricted prime factors* (`arXiv:2603.19212v2`).

## Main declarations

- `Papers.arxiv_2603_19212.exists_divisorCountIn_upper_weighted` (Lemma 4.2)
- `Papers.arxiv_2603_19212.exists_weighted_propinquity_sum_le` (Lemma 4.3)
- `Papers.arxiv_2603_19212.exists_divisorCountIn_upper_propinquity` (eq. (4.1))

## Source correspondence

`MTP_arxiv_v1.tex` (`arXiv:2603.19212v2`, Section 4):
- `\label{lem UB 1}`: `exists_divisorCountIn_upper_weighted`
- `\label{lem UB 3}`: `exists_weighted_propinquity_sum_le`
- `\label{UB eq H to L}`: `exists_divisorCountIn_upper_propinquity`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_19212

open Finset

/-! ### Private Auxiliary Lemmas for Lemma 4.2 -/

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β]
    {s : Finset α} {t : α → Finset β} {f : β → ℝ} (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hu : ∑ b ∈ t a ∪ s.biUnion t, f b ≤
        ∑ b ∈ t a, f b + ∑ b ∈ s.biUnion t, f b := by
      have h := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
      have hnn : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b := Finset.sum_nonneg fun b _ ↦ hf b
      linarith
    linarith

private lemma mem_cfilter {α : Type*} {s : Finset α} {p : α → Prop} {a : α} :
    a ∈ @Finset.filter α p (Classical.decPred _) s ↔ a ∈ s ∧ p a := by
  classical exact Finset.mem_filter

private lemma sq_le_of_le_sqrt {x y : ℝ} (hy : 0 < y) (hy_sq : y ≤ Real.sqrt x) : y ^ 2 ≤ x := by
  have hx0 : 0 ≤ x := by
    by_contra hneg; push Not at hneg
    rw [Real.sqrt_eq_zero_of_nonpos hneg.le] at hy_sq; linarith
  have hsq := pow_le_pow_left₀ hy.le hy_sq 2
  rwa [Real.sq_sqrt hx0] at hsq

private lemma large_triples_log_sum_le {Q : Set ℕ} {δ κ c x y x₁ y₁ : ℝ}
    (hQ : HasPrimeDensity Q δ κ) (hc0 : 0 < c) (hcδ : c ≤ δ)
    (hy_ge_4 : 4 ≤ y) (hy_log : 40 * max 4 (Real.exp (100 * κ / c)) ≤ Real.log y)
    (hx_ge_y2 : y ^ 2 ≤ x) (hx₁_pos : 0 < x₁) (hx₁_hi : x₁ ≤ x)
    (hy₁_lo : y ^ ((9 : ℝ) / 10) ≤ y₁) (hy₁_hi : y₁ ≤ y) (hy₁_pos : 0 < y₁) :
    let P2yQ := @Finset.filter ℕ (· ∈ restrictedInts Q) (Classical.decPred _)
      (smoothSquarefreeFinset (2 * y))
    let Sp : ℕ → Finset ℕ := fun a ↦ @Finset.filter ℕ (fun p ↦
      p ∈ Q ∧ a.maxPrimeFac < p ∧
        ∃ d ∈ a.divisors, y₁ ≤ (d : ℝ) * (p : ℝ) ∧ (d : ℝ) * (p : ℝ) ≤ 2 * y₁)
      (Classical.decPred _) (Icc 1 ⌊2 * y₁⌋₊)
    let Sb : ℕ → Finset ℕ := fun p ↦ @Finset.filter ℕ (fun b ↦
      b ∈ restrictedInts Q ∧ Squarefree b ∧ ∀ r ∈ b.primeFactors, p < r)
      (Classical.decPred _) (Icc 1 ⌊x₁⌋₊)
    let T : Finset (((ℕ × ℕ) × ℕ) × ℕ) :=
      P2yQ.biUnion fun a ↦ (Sp a).biUnion fun p ↦ (Sb p).biUnion fun b ↦
        (Nat.primesLE ⌊x₁ / ((a : ℝ) * (p : ℝ) * (b : ℝ))⌋₊).image fun q ↦ (((a, p), b), q)
    ∑ t ∈ T, Real.log (t.2 : ℝ) ≤
      16 * Real.log 4 * Real.exp 1 * x₁ * (Real.log x) ^ δ *
        ∑ a ∈ P2yQ, divisorPropinquity a /
          ((a : ℝ) *
            (Real.log (y ^ ((3 : ℝ) / 20) / (a : ℝ) + (a.maxPrimeFac : ℝ))) ^ (1 + δ)) := by
  classical
  intro P2yQ Sp Sb T
  have hy0 : 0 < y := by linarith
  have hx0 : 0 < x := by nlinarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by nlinarith)
  have hnn : ∀ t : ((ℕ × ℕ) × ℕ) × ℕ, 0 ≤ Real.log (t.2 : ℝ) := fun t ↦
    Real.log_natCast_nonneg _
  have hstep1 : ∑ t ∈ T, Real.log (t.2 : ℝ) ≤
      ∑ a ∈ P2yQ, ∑ p ∈ Sp a, ∑ b ∈ Sb p,
        ∑ q ∈ Nat.primesLE ⌊x₁ / ((a : ℝ) * (p : ℝ) * (b : ℝ))⌋₊, Real.log (q : ℝ) := by
    refine (sum_biUnion_le_of_nonneg hnn).trans (Finset.sum_le_sum fun a _ ↦
      (sum_biUnion_le_of_nonneg hnn).trans (Finset.sum_le_sum fun p _ ↦
        (sum_biUnion_le_of_nonneg hnn).trans (Finset.sum_le_sum fun b _ ↦
          Finset.sum_image_le_of_nonneg fun _ _ ↦ Real.log_natCast_nonneg _)))
  have hstep2 : ∑ a ∈ P2yQ, ∑ p ∈ Sp a, ∑ b ∈ Sb p,
        ∑ q ∈ Nat.primesLE ⌊x₁ / ((a : ℝ) * (p : ℝ) * (b : ℝ))⌋₊, Real.log (q : ℝ) ≤
      Real.log 4 * x₁ * ∑ a ∈ P2yQ, (1 / (a : ℝ)) *
        ∑ p ∈ Sp a, (1 / (p : ℝ)) * ∑ b ∈ Sb p, (1 : ℝ) / (b : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ ↦ ?_
    calc ∑ q ∈ Nat.primesLE ⌊x₁ / ((a : ℝ) * (p : ℝ) * (b : ℝ))⌋₊, Real.log (q : ℝ)
        = Chebyshev.theta (x₁ / ((a : ℝ) * (p : ℝ) * (b : ℝ))) :=
          (Chebyshev.theta_eq_sum_primesLE _).symm
      _ ≤ Real.log 4 * (x₁ / ((a : ℝ) * (p : ℝ) * (b : ℝ))) :=
          Chebyshev.theta_le_log4_mul_x (by positivity)
      _ = Real.log 4 * x₁ * (1 / (a : ℝ) * (1 / (p : ℝ) * (1 / (b : ℝ)))) := by ring
  have hstep3 : ∑ a ∈ P2yQ, (1 / (a : ℝ)) *
        ∑ p ∈ Sp a, (1 / (p : ℝ)) * ∑ b ∈ Sb p, (1 : ℝ) / (b : ℝ) ≤
      Real.exp 1 * (Real.log x) ^ δ *
        ∑ a ∈ P2yQ, (1 / (a : ℝ)) *
          ∑ p ∈ Sp a, (1 : ℝ) / ((p : ℝ) * (Real.log (p : ℝ)) ^ δ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a ha ↦ ?_
    have haP := (mem_cfilter.mp ha).1
    have ha' := mem_smoothSquarefreeFinset_iff.mp haP
    have ha0 : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha'.1
    rw [show Real.exp 1 * (Real.log x) ^ δ * ((1 / (a : ℝ)) *
          ∑ p ∈ Sp a, (1 : ℝ) / ((p : ℝ) * (Real.log (p : ℝ)) ^ δ)) =
        (1 / (a : ℝ)) * ∑ p ∈ Sp a,
          (1 / (p : ℝ)) * (Real.exp 1 * ((Real.log x) ^ δ / (Real.log (p : ℝ)) ^ δ)) by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ by ring]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p hp ↦ ?_) (by positivity)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have ⟨hpI, _, hp_gt, d, hd, hlo, _⟩ := mem_cfilter.mp hp
    have hA₀_le : max 4 (Real.exp (100 * κ / c)) ≤
        max (y ^ ((3 : ℝ) / 20) / (a : ℝ)) (a.maxPrimeFac : ℝ) := by
      linarith [log_y_div_40_le_max (by linarith : (1 : ℝ) ≤ y) haP]
    have hp_ge_A₀ :
        max (y ^ ((3 : ℝ) / 20) / (a : ℝ)) (a.maxPrimeFac : ℝ) ≤ (p : ℝ) := by
      have hda : (d : ℝ) ≤ (a : ℝ) :=
        Nat.cast_le.mpr (Nat.le_of_dvd ha'.1 (Nat.dvd_of_mem_divisors hd))
      have hy320_le : y ^ ((3 : ℝ) / 20) ≤ y₁ :=
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)).trans hy₁_lo
      refine max_le ?_ (Nat.cast_le.mpr hp_gt.le)
      rw [div_le_iff₀ ha0]
      calc y ^ ((3 : ℝ) / 20) ≤ y₁ := hy320_le
        _ ≤ (d : ℝ) * (p : ℝ) := hlo
        _ ≤ (a : ℝ) * (p : ℝ) := mul_le_mul_of_nonneg_right hda (Nat.cast_nonneg p)
        _ = (p : ℝ) * (a : ℝ) := mul_comm _ _
    have hp_ge4 : 4 ≤ (p : ℝ) := ((le_max_left _ _).trans hA₀_le).trans hp_ge_A₀
    have hlogp : 100 * κ / c ≤ Real.log (p : ℝ) := by
      calc 100 * κ / c = Real.log (Real.exp (100 * κ / c)) := (Real.log_exp _).symm
        _ ≤ Real.log (p : ℝ) :=
            Real.log_le_log (Real.exp_pos _) (((le_max_right _ _).trans hA₀_le).trans hp_ge_A₀)
    have hp_le_x : (p : ℝ) ≤ x := by
      have h1 : (p : ℝ) ≤ 2 * y₁ :=
        (Nat.cast_le.mpr (Finset.mem_Icc.mp hpI).2).trans (Nat.floor_le (by positivity))
      nlinarith
    exact sum_inv_squarefree_large_primes_le hQ hc0 hcδ hx₁_pos.le hx₁_hi (by linarith)
      (by linarith) hp_le_x hlogp (Sb p) fun b hb ↦ by
        have ⟨hbI, hbQ, hbsq, hbpf⟩ := mem_cfilter.mp hb
        exact ⟨hbQ, hbsq, (Nat.cast_le.mpr (Finset.mem_Icc.mp hbI).2).trans
          (Nat.floor_le hx₁_pos.le), hbpf⟩
  have hstep4 : ∑ a ∈ P2yQ, (1 / (a : ℝ)) *
        ∑ p ∈ Sp a, (1 : ℝ) / ((p : ℝ) * (Real.log (p : ℝ)) ^ δ) ≤
      16 * ∑ a ∈ P2yQ, divisorPropinquity a /
        ((a : ℝ) *
          (Real.log (y ^ ((3 : ℝ) / 20) / (a : ℝ) + (a.maxPrimeFac : ℝ))) ^ (1 + δ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a ha ↦ ?_
    have hy320_le : y ^ ((3 : ℝ) / 20) ≤ y₁ :=
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)).trans hy₁_lo
    have hsp := sum_inv_mul_log_rpow_primes_le hQ hc0 hcδ (by linarith) hy_log hy320_le hy₁_pos
      (mem_cfilter.mp ha).1 (Sp a) fun p hp ↦ (mem_cfilter.mp hp).2
    exact (mul_le_mul_of_nonneg_left hsp (by positivity)).trans_eq (by ring)
  calc ∑ t ∈ T, Real.log (t.2 : ℝ)
      ≤ Real.log 4 * x₁ * (Real.exp 1 * (Real.log x) ^ δ *
          (16 * ∑ a ∈ P2yQ, divisorPropinquity a /
            ((a : ℝ) *
              (Real.log (y ^ ((3 : ℝ) / 20) / (a : ℝ) + (a.maxPrimeFac : ℝ))) ^ (1 + δ)))) :=
        hstep1.trans (hstep2.trans (mul_le_mul_of_nonneg_left
          (hstep3.trans (mul_le_mul_of_nonneg_left hstep4 (by positivity))) (by positivity)))
    _ = _ := by ring

private lemma squarefree_factor_decomp {Q : Set ℕ} {x₁ y y₁ : ℝ} {n m₁ : ℕ}
    (hx₁_pos : 0 < x₁) (hy₁_ge2 : 2 ≤ y₁) (hy₁_hi : y₁ ≤ y)
    (hnI : n ∈ Icc 1 ⌊x₁⌋₊) (hnQ : n ∈ restrictedInts Q) (hnsqf : Squarefree n)
    (hm₁_dvd : m₁ ∣ n) (hm₁_lo : y₁ < (m₁ : ℝ)) (hm₁_hi : (m₁ : ℝ) ≤ 2 * y₁) :
    let p := m₁.maxPrimeFac
    let a := ∏ r ∈ n.primeFactors.filter (· < p), r
    let b := ∏ r ∈ n.primeFactors.filter (p < ·), r
    n = a * p * b ∧
      a ∈ @Finset.filter ℕ (· ∈ restrictedInts Q) (Classical.decPred _)
        (smoothSquarefreeFinset (2 * y)) ∧
      p ∈ @Finset.filter ℕ (fun p ↦
        p ∈ Q ∧ a.maxPrimeFac < p ∧
          ∃ d ∈ a.divisors, y₁ ≤ (d : ℝ) * (p : ℝ) ∧ (d : ℝ) * (p : ℝ) ≤ 2 * y₁)
        (Classical.decPred _) (Icc 1 ⌊2 * y₁⌋₊) ∧
      b ∈ @Finset.filter ℕ (fun b ↦
        b ∈ restrictedInts Q ∧ Squarefree b ∧ ∀ r ∈ b.primeFactors, p < r)
        (Classical.decPred _) (Icc 1 ⌊x₁⌋₊) ∧
      (m₁ / p) ∣ a ∧ p ∣ m₁ ∧ m₁ * (n / m₁) = n := by
  intro p a b
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hnI).1
  have hn_le : (n : ℝ) ≤ x₁ :=
    (Nat.cast_le.mpr (Finset.mem_Icc.mp hnI).2).trans (Nat.floor_le hx₁_pos.le)
  have hm₁_ge2 : 2 ≤ m₁ := by
    have : (2 : ℝ) < (m₁ : ℝ) := lt_of_le_of_lt hy₁_ge2 hm₁_lo
    exact_mod_cast this.le
  have hp_mem_m₁ : p ∈ m₁.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_maxPrimeFac_of_one_lt (by omega),
      Nat.maxPrimeFac_dvd, by omega⟩
  have hp_P : p.Prime := Nat.prime_of_mem_primeFactors hp_mem_m₁
  have hp_dvd_m₁ : p ∣ m₁ := Nat.dvd_of_mem_primeFactors hp_mem_m₁
  have hp_mem_n : p ∈ n.primeFactors := Nat.primeFactors_mono hm₁_dvd (by omega) hp_mem_m₁
  have hsplit_pf : n.primeFactors =
      (n.primeFactors.filter (· < p) ∪ {p}) ∪ n.primeFactors.filter (p < ·) := by
    ext r; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · intro hr
      rcases lt_trichotomy r p with h1 | rfl | h2
      · exact Or.inl (Or.inl ⟨hr, h1⟩)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr ⟨hr, h2⟩
    · rintro ((⟨hr, _⟩ | rfl) | ⟨hr, _⟩) <;> assumption
  have hd1 : Disjoint (n.primeFactors.filter (· < p)) {p} :=
    Finset.disjoint_singleton_right.mpr fun h ↦ lt_irrefl _ (Finset.mem_filter.mp h).2
  have hd2 : Disjoint (n.primeFactors.filter (· < p) ∪ {p}) (n.primeFactors.filter (p < ·)) :=
    Finset.disjoint_left.mpr fun r h1 h2 ↦ by
      have hr2 := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h1 with h1a | h1b
      · exact lt_asymm (Finset.mem_filter.mp h1a).2 hr2
      · rw [Finset.mem_singleton.mp h1b] at hr2; exact lt_irrefl _ hr2
  have hneq : n = a * p * b := by
    conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hnsqf, hsplit_pf]
    rw [Finset.prod_union hd2, Finset.prod_union hd1, Finset.prod_singleton]
  have ha_dvd : a ∣ n := ⟨p * b, by rw [← mul_assoc]; exact hneq⟩
  have hb_dvd : b ∣ n := ⟨a * p, by rw [mul_comm]; exact hneq⟩
  have ha_pf : a.primeFactors = n.primeFactors.filter (· < p) :=
    Nat.primeFactors_prod fun r hr ↦ Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1
  have hb_pf : b.primeFactors = n.primeFactors.filter (p < ·) :=
    Nat.primeFactors_prod fun r hr ↦ Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1
  have hp_le_2y₁ : (p : ℝ) ≤ 2 * y₁ :=
    (Nat.cast_le.mpr (Nat.le_of_dvd (by omega) hp_dvd_m₁)).trans hm₁_hi
  have ha_pos : 1 ≤ a :=
    Nat.pos_of_ne_zero (by intro h; rw [h, zero_mul, zero_mul] at hneq; omega)
  have ha_P2yQ : a ∈ @Finset.filter ℕ (· ∈ restrictedInts Q) (Classical.decPred _)
      (smoothSquarefreeFinset (2 * y)) := by
    refine mem_cfilter.mpr ⟨mem_smoothSquarefreeFinset_iff.mpr
      ⟨ha_pos, hnsqf.squarefree_of_dvd ha_dvd, fun r hr ↦ ?_⟩,
      mem_restrictedInts_of_dvd ha_dvd hnQ⟩
    rw [ha_pf] at hr
    have h1 : (r : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr (Finset.mem_filter.mp hr).2.le
    linarith
  have hmax_a : a.maxPrimeFac < p := by
    by_cases ha1 : a ≤ 1
    · have : a = 1 := by omega
      rw [this, Nat.maxPrimeFac_one]; exact hp_P.one_lt
    · have hmem : a.maxPrimeFac ∈ a.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨Nat.prime_maxPrimeFac_of_one_lt (by omega),
          Nat.maxPrimeFac_dvd, by omega⟩
      rw [ha_pf] at hmem; exact (Finset.mem_filter.mp hmem).2
  have hd_dvd_a : m₁ / p ∣ a := by
    have hm₁_sqf : Squarefree m₁ := hnsqf.squarefree_of_dvd hm₁_dvd
    have hd_sqf : Squarefree (m₁ / p) := hm₁_sqf.squarefree_of_dvd (Nat.div_dvd_of_dvd hp_dvd_m₁)
    rw [← Nat.prod_primeFactors_of_squarefree hd_sqf]
    refine Finset.prod_dvd_prod_of_subset _ _ id fun r hr ↦ ?_
    have hr_m₁ : r ∈ m₁.primeFactors :=
      Nat.primeFactors_mono (Nat.div_dvd_of_dvd hp_dvd_m₁) (by omega) hr
    have hr_n : r ∈ n.primeFactors := Nat.primeFactors_mono hm₁_dvd (by omega) hr_m₁
    have hr_le : r ≤ p := Nat.le_maxPrimeFac (by omega) (Nat.prime_of_mem_primeFactors hr_m₁)
      (Nat.dvd_of_mem_primeFactors hr_m₁)
    have hr_ne : r ≠ p := by
      rintro rfl
      have hsq_dvd : p * p ∣ m₁ := by
        have := Nat.dvd_of_mem_primeFactors hr
        rw [← Nat.mul_div_cancel' hp_dvd_m₁]
        exact mul_dvd_mul_left p this
      exact hp_P.not_isUnit (hm₁_sqf p hsq_dvd)
    exact Finset.mem_filter.mpr ⟨hr_n, lt_of_le_of_ne hr_le hr_ne⟩
  have hdiv_cast : ((m₁ / p : ℕ) : ℝ) * (p : ℝ) = (m₁ : ℝ) := by
    exact_mod_cast Nat.div_mul_cancel hp_dvd_m₁
  have hp_Sp : p ∈ @Finset.filter ℕ (fun p ↦
      p ∈ Q ∧ a.maxPrimeFac < p ∧
        ∃ d ∈ a.divisors, y₁ ≤ (d : ℝ) * (p : ℝ) ∧ (d : ℝ) * (p : ℝ) ≤ 2 * y₁)
      (Classical.decPred _) (Icc 1 ⌊2 * y₁⌋₊) :=
    mem_cfilter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_P.pos, Nat.le_floor hp_le_2y₁⟩,
      (mem_restrictedInts_iff.mp hnQ).2 p hp_mem_n, hmax_a,
      m₁ / p, Nat.mem_divisors.mpr ⟨hd_dvd_a, by omega⟩,
      by rw [hdiv_cast]; exact hm₁_lo.le, by rw [hdiv_cast]; exact hm₁_hi⟩
  have hb_Sb : b ∈ @Finset.filter ℕ (fun b ↦
      b ∈ restrictedInts Q ∧ Squarefree b ∧ ∀ r ∈ b.primeFactors, p < r)
      (Classical.decPred _) (Icc 1 ⌊x₁⌋₊) := by
    have hb_pos : 1 ≤ b := Nat.pos_of_ne_zero (by intro h; rw [h, mul_zero] at hneq; omega)
    have hb_le : (b : ℝ) ≤ x₁ := (Nat.cast_le.mpr (Nat.le_of_dvd hn1 hb_dvd)).trans hn_le
    exact mem_cfilter.mpr ⟨Finset.mem_Icc.mpr ⟨hb_pos, Nat.le_floor hb_le⟩,
      mem_restrictedInts_of_dvd hb_dvd hnQ, hnsqf.squarefree_of_dvd hb_dvd, fun r hr ↦ by
        rw [hb_pf] at hr; exact (Finset.mem_filter.mp hr).2⟩
  exact ⟨hneq, ha_P2yQ, hp_Sp, hb_Sb, hd_dvd_a, hp_dvd_m₁, Nat.mul_div_cancel' hm₁_dvd⟩

private lemma large_squarefree_card_le {Q : Set ℕ} {δ κ c x y x₁ y₁ : ℝ}
    (hQ : HasPrimeDensity Q δ κ) (hc0 : 0 < c) (hcδ : c ≤ δ)
    (hy_ge_4 : 4 ≤ y) (hy_log : 40 * max 4 (Real.exp (100 * κ / c)) ≤ Real.log y)
    (hy_log_100 : 100 ≤ Real.log y) (hx_ge_y2 : y ^ 2 ≤ x)
    (hx₁_lo : x / y ^ ((1 : ℝ) / 10) ≤ x₁) (hx₁_hi : x₁ ≤ x) (hx₁_pos : 0 < x₁)
    (hy₁_lo : y ^ ((9 : ℝ) / 10) ≤ y₁) (hy₁_hi : y₁ ≤ y) (hy₁_ge2 : 2 ≤ y₁)
    (S_large : Finset ℕ)
    (hS_large : ∀ n ∈ S_large, n ∈ Icc 1 ⌊x₁⌋₊ ∧ n ∈ restrictedInts Q ∧ Squarefree n ∧
      x₁ / y ^ ((1 : ℝ) / 10) < (n : ℝ) ∧
      ∃ d : ℕ, d ∣ n ∧ y₁ < (d : ℝ) ∧ (d : ℝ) ≤ 2 * y₁) :
    (S_large.card : ℝ) ≤
      96 * Real.log 4 * Real.exp 1 *
        (∑ a ∈ @Finset.filter ℕ (· ∈ restrictedInts Q) (Classical.decPred _)
            (smoothSquarefreeFinset (2 * y)),
          divisorPropinquity a /
            ((a : ℝ) *
              (Real.log (y ^ ((3 : ℝ) / 20) / (a : ℝ) + (a.maxPrimeFac : ℝ))) ^ (1 + δ))) *
        (x₁ / (Real.log x) ^ (1 - δ)) := by
  classical
  have hy0 : 0 < y := by linarith
  have hx0 : 0 < x := by nlinarith
  have hy₁_pos : 0 < y₁ := by linarith
  have hlogx_ge_2logy : 2 * Real.log y ≤ Real.log x := by
    calc 2 * Real.log y = Real.log (y ^ 2) := by rw [Real.log_pow]; norm_num
      _ ≤ Real.log x := Real.log_le_log (by positivity) hx_ge_y2
  have hlogx_pos : 0 < Real.log x := by linarith
  let P2yQ := @Finset.filter ℕ (· ∈ restrictedInts Q) (Classical.decPred _)
    (smoothSquarefreeFinset (2 * y))
  let Sp : ℕ → Finset ℕ := fun a ↦ @Finset.filter ℕ (fun p ↦
    p ∈ Q ∧ a.maxPrimeFac < p ∧
      ∃ d ∈ a.divisors, y₁ ≤ (d : ℝ) * (p : ℝ) ∧ (d : ℝ) * (p : ℝ) ≤ 2 * y₁)
    (Classical.decPred _) (Icc 1 ⌊2 * y₁⌋₊)
  let Sb : ℕ → Finset ℕ := fun p ↦ @Finset.filter ℕ (fun b ↦
    b ∈ restrictedInts Q ∧ Squarefree b ∧ ∀ r ∈ b.primeFactors, p < r)
    (Classical.decPred _) (Icc 1 ⌊x₁⌋₊)
  let T : Finset (((ℕ × ℕ) × ℕ) × ℕ) :=
    P2yQ.biUnion fun a ↦ (Sp a).biUnion fun p ↦ (Sb p).biUnion fun b ↦
      (Nat.primesLE ⌊x₁ / ((a : ℝ) * (p : ℝ) * (b : ℝ))⌋₊).image fun q ↦ (((a, p), b), q)
  have hT_sum := large_triples_log_sum_le hQ hc0 hcδ hy_ge_4 hy_log hx_ge_y2 hx₁_pos hx₁_hi
    hy₁_lo hy₁_hi hy₁_pos
  let m₁ : ℕ → ℕ := fun n ↦
    if h : ∃ d : ℕ, d ∣ n ∧ y₁ < (d : ℝ) ∧ (d : ℝ) ≤ 2 * y₁ then Classical.choose h else 1
  let m₂ : ℕ → ℕ := fun n ↦ n / m₁ n
  have hm₁_spec : ∀ n ∈ S_large, m₁ n ∣ n ∧ y₁ < (m₁ n : ℝ) ∧ (m₁ n : ℝ) ≤ 2 * y₁ := by
    intro n hn
    have h := (hS_large n hn).2.2.2.2
    simpa only [m₁, h, ↓reduceDIte] using Classical.choose_spec h
  let p_of (n : ℕ) : ℕ := (m₁ n).maxPrimeFac
  let a_of (n : ℕ) : ℕ := ∏ r ∈ n.primeFactors.filter (· < p_of n), r
  let b_of (n : ℕ) : ℕ := ∏ r ∈ n.primeFactors.filter (p_of n < ·), r
  have hnab : ∀ n ∈ S_large, n = a_of n * p_of n * b_of n ∧
      a_of n ∈ P2yQ ∧ p_of n ∈ Sp (a_of n) ∧ b_of n ∈ Sb (p_of n) ∧
      (m₁ n / p_of n) ∣ a_of n ∧ p_of n ∣ m₁ n ∧ m₁ n * m₂ n = n := by
    intro n hn
    obtain ⟨hnI, hnQ, hnsqf, _, _⟩ := hS_large n hn
    obtain ⟨hm₁_dvd, hm₁_lo, hm₁_hi⟩ := hm₁_spec n hn
    exact squarefree_factor_decomp hx₁_pos hy₁_ge2 hy₁_hi hnI hnQ hnsqf hm₁_dvd hm₁_lo hm₁_hi
  let P_pairs := S_large.biUnion fun n ↦ (m₂ n).primeFactors.image fun q ↦ (n, q)
  have hlb_pairs : ((1 / 3 : ℝ) * Real.log x) * (S_large.card : ℝ) ≤
      ∑ nq ∈ P_pairs, Real.log (nq.2 : ℝ) := by
    have hdisj : Set.PairwiseDisjoint (S_large : Set ℕ)
        fun n ↦ (m₂ n).primeFactors.image fun q ↦ (n, q) := by
      intro n₁ _ n₂ _ hne
      refine Finset.disjoint_left.mpr fun z h1 h2 ↦ ?_
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨_, _, h2'⟩ := Finset.mem_image.mp h2
      exact hne (Prod.mk.inj h2').1.symm
    rw [Finset.sum_biUnion hdisj]
    calc ((1 / 3 : ℝ) * Real.log x) * (S_large.card : ℝ)
        = ∑ _n ∈ S_large, (1 / 3 : ℝ) * Real.log x := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ n ∈ S_large, ∑ q ∈ (m₂ n).primeFactors, Real.log (q : ℝ) := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          obtain ⟨_, _, hnsqf, hn_gt, _⟩ := hS_large n hn
          obtain ⟨hm₁_dvd, hm₁_lo, hm₁_hi⟩ := hm₁_spec n hn
          have hm₂_sqf : Squarefree (m₂ n) := hnsqf.squarefree_of_dvd (Nat.div_dvd_of_dvd hm₁_dvd)
          have hlog_m₂ : Real.log (m₂ n : ℝ) = ∑ q ∈ (m₂ n).primeFactors, Real.log (q : ℝ) := by
            rw [← Real.log_prod fun q hq ↦ Nat.cast_ne_zero.mpr
              (Nat.prime_of_mem_primeFactors hq).ne_zero, ← Nat.cast_prod,
              Nat.prod_primeFactors_of_squarefree hm₂_sqf]
          rw [← hlog_m₂]
          have hm₁_pos : (0 : ℝ) < (m₁ n : ℝ) := by linarith
          have hm₂_eq : (m₂ n : ℝ) = (n : ℝ) / (m₁ n : ℝ) := by
            rw [eq_div_iff hm₁_pos.ne']
            exact_mod_cast Nat.div_mul_cancel hm₁_dvd
          have hm₂_gt : (1 / 2 : ℝ) * x ^ ((2 : ℝ) / 5) ≤ (m₂ n : ℝ) := by
            have h1 : x / (2 * y ^ ((6 : ℝ) / 5)) ≤ (m₂ n : ℝ) := by
              rw [hm₂_eq]
              have hy65 : y ^ ((1 : ℝ) / 10 + (1 : ℝ) / 10) * (2 * y) =
                  2 * y ^ ((6 : ℝ) / 5) := by
                calc y ^ ((1 : ℝ) / 10 + (1 : ℝ) / 10) * (2 * y)
                    = 2 * (y ^ ((1 : ℝ) / 10 + (1 : ℝ) / 10) * y) := by ring
                  _ = 2 * y ^ ((6 : ℝ) / 5) := by
                      rw [← Real.rpow_add_one hy0.ne']; norm_num
              calc x / (2 * y ^ ((6 : ℝ) / 5))
                  = (x / y ^ ((1 : ℝ) / 10) / y ^ ((1 : ℝ) / 10)) / (2 * y) := by
                    rw [div_div, div_div, ← mul_assoc, ← Real.rpow_add hy0, hy65]
                _ ≤ (x₁ / y ^ ((1 : ℝ) / 10)) / (2 * y) :=
                    div_le_div_of_nonneg_right
                      (div_le_div_of_nonneg_right hx₁_lo (by positivity)) (by positivity)
                _ ≤ (n : ℝ) / (2 * y) := div_le_div_of_nonneg_right hn_gt.le (by positivity)
                _ ≤ (n : ℝ) / (m₁ n : ℝ) :=
                    div_le_div_of_nonneg_left (by positivity) hm₁_pos (by linarith)
            have h2 : y ^ ((6 : ℝ) / 5) ≤ x ^ ((3 : ℝ) / 5) := by
              calc y ^ ((6 : ℝ) / 5) = (y ^ (2 : ℝ)) ^ ((3 : ℝ) / 5) := by
                    rw [← Real.rpow_mul hy0.le]; norm_num
                _ ≤ x ^ ((3 : ℝ) / 5) := by
                    refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
                    simpa [Real.rpow_two] using hx_ge_y2
            calc (1 / 2 : ℝ) * x ^ ((2 : ℝ) / 5)
                = (1 / 2 : ℝ) * (x / x ^ ((3 : ℝ) / 5)) := by
                  rw [show ((2 : ℝ) / 5) = 1 - 3 / 5 by norm_num,
                    Real.rpow_sub hx0, Real.rpow_one]
              _ = x / (2 * x ^ ((3 : ℝ) / 5)) := by ring
              _ ≤ x / (2 * y ^ ((6 : ℝ) / 5)) := by gcongr
              _ ≤ (m₂ n : ℝ) := h1
          have hlog_ge := Real.log_le_log (by positivity) hm₂_gt
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hx0,
            show Real.log (1 / 2 : ℝ) = -Real.log 2 by rw [one_div, Real.log_inv]] at hlog_ge
          linarith [Real.log_two_lt_d9]
      _ = ∑ n ∈ S_large, ∑ nq ∈ (m₂ n).primeFactors.image (fun q ↦ (n, q)),
            Real.log (nq.2 : ℝ) := by
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [Finset.sum_image (fun q₁ _ q₂ _ h ↦ (Prod.mk.inj h).2)]
  -- Split `P_pairs` into `p_of n < q` and `¬ p_of n < q`, injecting each into `T`.
  let P₁ := P_pairs.filter fun nq ↦ p_of nq.1 < nq.2
  let P₂ := P_pairs.filter fun nq ↦ ¬ p_of nq.1 < nq.2
  have hP₁_le : ∑ nq ∈ P₁, Real.log (nq.2 : ℝ) ≤ ∑ t ∈ T, Real.log (t.2 : ℝ) := by
    let f₁ : ℕ × ℕ → ((ℕ × ℕ) × ℕ) × ℕ := fun nq ↦
      (((a_of nq.1, p_of nq.1), b_of nq.1 / nq.2), nq.2)
    have hq_b : ∀ n q, (n, q) ∈ P₁ →
        n ∈ S_large ∧ q.Prime ∧ q ∣ b_of n ∧ a_of n * p_of n * (b_of n / q) * q = n := by
      intro n q hnq
      have ⟨hP, hpq⟩ := Finset.mem_filter.mp hnq
      obtain ⟨n', hn', hqim⟩ := Finset.mem_biUnion.mp hP
      obtain ⟨q', hq', heq⟩ := Finset.mem_image.mp hqim
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq.symm
      obtain ⟨hneq, _, _, _, _, _, _⟩ := hnab n hn'
      have hnI := (hS_large n hn').1
      have hqP : q.Prime := Nat.prime_of_mem_primeFactors hq'
      have hq_dvd_n : q ∣ n :=
        (Nat.dvd_of_mem_primeFactors hq').trans (Nat.div_dvd_of_dvd (hm₁_spec n hn').1)
      have hq_mem_n : q ∈ n.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hqP, hq_dvd_n, by have := (Finset.mem_Icc.mp hnI).1; omega⟩
      have hq_dvd_b : q ∣ b_of n :=
        Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨hq_mem_n, hpq⟩)
      refine ⟨hn', hqP, hq_dvd_b, ?_⟩
      rw [mul_assoc, mul_assoc, Nat.div_mul_cancel hq_dvd_b, ← mul_assoc, ← hneq]
    have hmem : ∀ nq ∈ P₁, f₁ nq ∈ T := by
      intro ⟨n, q⟩ hnq
      obtain ⟨hn', hqP, hq_dvd_b, hmul_eq⟩ := hq_b n q hnq
      obtain ⟨_, haP, hpSp, hbSb, _, _, _⟩ := hnab n hn'
      have hn_le : (n : ℝ) ≤ x₁ :=
        (Nat.cast_le.mpr (Finset.mem_Icc.mp (hS_large n hn').1).2).trans (Nat.floor_le hx₁_pos.le)
      have hb'_Sb : b_of n / q ∈ Sb (p_of n) := by
        have ⟨hbI, hbQ, hbsqf, hbpf⟩ := mem_cfilter.mp hbSb
        have hb_pos : 1 ≤ b_of n := (Finset.mem_Icc.mp hbI).1
        have hb'_pos : 1 ≤ b_of n / q := Nat.div_pos (Nat.le_of_dvd hb_pos hq_dvd_b) hqP.pos
        exact mem_cfilter.mpr ⟨Finset.mem_Icc.mpr ⟨hb'_pos, (Nat.div_le_self _ _).trans
          (Finset.mem_Icc.mp hbI).2⟩, mem_restrictedInts_of_dvd (Nat.div_dvd_of_dvd hq_dvd_b) hbQ,
          hbsqf.squarefree_of_dvd (Nat.div_dvd_of_dvd hq_dvd_b), fun r hr ↦
            hbpf r (Nat.primeFactors_mono (Nat.div_dvd_of_dvd hq_dvd_b) (by omega) hr)⟩
      have hq_le : (q : ℝ) ≤ x₁ / ((a_of n : ℝ) * (p_of n : ℝ) * ((b_of n / q : ℕ) : ℝ)) := by
        have hpos : (0 : ℝ) < (a_of n : ℝ) * (p_of n : ℝ) * ((b_of n / q : ℕ) : ℝ) := by
          have ha1 : 1 ≤ a_of n := (mem_restrictedInts_iff.mp (mem_cfilter.mp haP).2).1
          have hp1 : 1 ≤ p_of n := (Finset.mem_Icc.mp (mem_cfilter.mp hpSp).1).1
          have hb1 : 1 ≤ b_of n / q := (Finset.mem_Icc.mp (mem_cfilter.mp hb'_Sb).1).1
          positivity
        rw [le_div_iff₀ hpos]
        have hcast :
            (q : ℝ) * ((a_of n : ℝ) * (p_of n : ℝ) * ((b_of n / q : ℕ) : ℝ)) = (n : ℝ) := by
          calc (q : ℝ) * ((a_of n : ℝ) * (p_of n : ℝ) * ((b_of n / q : ℕ) : ℝ))
              = ((a_of n * p_of n * (b_of n / q) * q : ℕ) : ℝ) := by push_cast; ring
            _ = (n : ℝ) := by exact_mod_cast hmul_eq
        linarith
      exact Finset.mem_biUnion.mpr ⟨a_of n, haP, Finset.mem_biUnion.mpr ⟨p_of n, hpSp,
        Finset.mem_biUnion.mpr ⟨b_of n / q, hb'_Sb, Finset.mem_image.mpr
          ⟨q, Nat.mem_primesLE.mpr ⟨Nat.le_floor hq_le, hqP⟩, rfl⟩⟩⟩⟩
    have hinj : Set.InjOn f₁ (P₁ : Set (ℕ × ℕ)) := by
      intro ⟨n₁, q₁⟩ h₁ ⟨n₂, q₂⟩ h₂ heq
      have hq_eq : q₁ = q₂ := congrArg Prod.snd heq
      have h1' := congrArg Prod.fst heq
      have hb_eq : b_of n₁ / q₁ = b_of n₂ / q₂ := congrArg Prod.snd h1'
      have ha_eq : a_of n₁ = a_of n₂ := congrArg (Prod.fst ∘ Prod.fst) h1'
      have hp_eq : p_of n₁ = p_of n₂ := congrArg (Prod.snd ∘ Prod.fst) h1'
      have hn_eq : n₁ = n₂ := by
        rw [← (hq_b n₁ q₁ h₁).2.2.2, ← (hq_b n₂ q₂ h₂).2.2.2, ha_eq, hp_eq, hb_eq, hq_eq]
      exact Prod.ext hn_eq hq_eq
    calc ∑ nq ∈ P₁, Real.log (nq.2 : ℝ)
        = ∑ t ∈ P₁.image f₁, Real.log (t.2 : ℝ) :=
          (Finset.sum_image (f := fun t : ((ℕ × ℕ) × ℕ) × ℕ ↦ Real.log (t.2 : ℝ)) hinj).symm
      _ ≤ ∑ t ∈ T, Real.log (t.2 : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmem)
            fun _ _ _ ↦ Real.log_natCast_nonneg _
  have hP₂_le : ∑ nq ∈ P₂, Real.log (nq.2 : ℝ) ≤ ∑ t ∈ T, Real.log (t.2 : ℝ) := by
    let f₂ : ℕ × ℕ → ((ℕ × ℕ) × ℕ) × ℕ := fun nq ↦
      (((a_of nq.1 / nq.2, p_of nq.1), b_of nq.1), nq.2)
    have hq_dvd_a : ∀ n q, (n, q) ∈ P₂ → q ∣ a_of n ∧ ¬ q ∣ m₁ n ∧ n ∈ S_large ∧ q.Prime := by
      intro n q hnq
      have ⟨hP, hnotlt⟩ := Finset.mem_filter.mp hnq
      obtain ⟨n', hn', hqim⟩ := Finset.mem_biUnion.mp hP
      obtain ⟨q', hq', heq⟩ := Finset.mem_image.mp hqim
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq.symm
      obtain ⟨_, _, _, _, _, hp_dvd_m₁, hm12⟩ := hnab n hn'
      obtain ⟨hnI, _, hnsqf, _, _⟩ := hS_large n hn'
      have hqP := Nat.prime_of_mem_primeFactors hq'
      have hq_dvd_m₂ := Nat.dvd_of_mem_primeFactors hq'
      have hq_ndvd_m₁ : ¬ q ∣ m₁ n := fun h ↦
        hqP.not_isUnit (hnsqf q (by rw [← hm12]; exact mul_dvd_mul h hq_dvd_m₂))
      have hq_ne_p : q ≠ p_of n := fun h ↦ hq_ndvd_m₁ (h ▸ hp_dvd_m₁)
      have hq_lt_p : q < p_of n := by dsimp only at hnotlt; omega
      have hq_mem_n : q ∈ n.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hqP, hq_dvd_m₂.trans ⟨m₁ n, by rw [mul_comm, hm12]⟩,
          by have := (Finset.mem_Icc.mp hnI).1; omega⟩
      exact ⟨Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨hq_mem_n, hq_lt_p⟩),
        hq_ndvd_m₁, hn', hqP⟩
    have hmem : ∀ nq ∈ P₂, f₂ nq ∈ T := by
      intro ⟨n, q⟩ hnq
      obtain ⟨hq_a, hq_nm₁, hn', hqP⟩ := hq_dvd_a n q hnq
      obtain ⟨hneq, haP, hpSp, hbSb, hd_dvd_a, hp_dvd_m₁, _⟩ := hnab n hn'
      have haP' := (mem_cfilter.mp haP).1
      have haQ := (mem_cfilter.mp haP).2
      have ha1 : 1 ≤ a_of n := (mem_smoothSquarefreeFinset_iff.mp haP').1
      have ha'_pos : 1 ≤ a_of n / q := Nat.div_pos (Nat.le_of_dvd ha1 hq_a) hqP.pos
      have ha'_dvd : a_of n / q ∣ a_of n := Nat.div_dvd_of_dvd hq_a
      have ha'_P2yQ : a_of n / q ∈ P2yQ := by
        have ha_sm := mem_smoothSquarefreeFinset_iff.mp haP'
        exact mem_cfilter.mpr ⟨mem_smoothSquarefreeFinset_iff.mpr
          ⟨ha'_pos, ha_sm.2.1.squarefree_of_dvd ha'_dvd, fun r hr ↦
            ha_sm.2.2 r (Nat.primeFactors_mono ha'_dvd (by omega) hr)⟩,
          mem_restrictedInts_of_dvd ha'_dvd haQ⟩
      have hd_dvd_a' : m₁ n / p_of n ∣ a_of n / q := by
        have hndvd : ¬ q ∣ m₁ n / p_of n := fun h ↦
          hq_nm₁ (h.trans (Nat.div_dvd_of_dvd hp_dvd_m₁))
        have hcop : Nat.Coprime (m₁ n / p_of n) q := (hqP.coprime_iff_not_dvd.mpr hndvd).symm
        have h1 : m₁ n / p_of n ∣ (a_of n / q) * q := by rwa [Nat.div_mul_cancel hq_a]
        exact hcop.dvd_of_dvd_mul_right h1
      have hp_Sp' : p_of n ∈ Sp (a_of n / q) := by
        have ⟨hpI, hpQ, hmax_a, _, _, _, _⟩ := mem_cfilter.mp hpSp
        have hmax_a' : (a_of n / q).maxPrimeFac < p_of n := by
          have hle : (a_of n / q).maxPrimeFac ≤ (a_of n).maxPrimeFac := by
            obtain ⟨c, hc⟩ := ha'_dvd
            have hne : a_of n ≠ 0 := by omega
            have hc0 : c ≠ 0 := by intro h; rw [h, mul_zero] at hc; exact hne hc
            have ha'0 : a_of n / q ≠ 0 := by omega
            calc (a_of n / q).maxPrimeFac
                ≤ max (a_of n / q).maxPrimeFac c.maxPrimeFac := le_max_left _ _
              _ = ((a_of n / q) * c).maxPrimeFac := (Nat.maxPrimeFac_mul ha'0 hc0).symm
              _ = (a_of n).maxPrimeFac := by rw [← hc]
          exact lt_of_le_of_lt hle hmax_a
        have hdiv_cast : ((m₁ n / p_of n : ℕ) : ℝ) * (p_of n : ℝ) = (m₁ n : ℝ) := by
          exact_mod_cast Nat.div_mul_cancel hp_dvd_m₁
        exact mem_cfilter.mpr ⟨hpI, hpQ, hmax_a', m₁ n / p_of n,
          Nat.mem_divisors.mpr ⟨hd_dvd_a', by omega⟩,
          by rw [hdiv_cast]; exact (hm₁_spec n hn').2.1.le,
          by rw [hdiv_cast]; exact (hm₁_spec n hn').2.2⟩
      have hq_le :
          (q : ℝ) ≤ x₁ / (((a_of n / q : ℕ) : ℝ) * (p_of n : ℝ) * (b_of n : ℝ)) := by
        have hn_le : (n : ℝ) ≤ x₁ :=
          (Nat.cast_le.mpr (Finset.mem_Icc.mp (hS_large n hn').1).2).trans
            (Nat.floor_le hx₁_pos.le)
        have hpos : (0 : ℝ) < ((a_of n / q : ℕ) : ℝ) * (p_of n : ℝ) * (b_of n : ℝ) := by
          have hp1 : 1 ≤ p_of n := (Finset.mem_Icc.mp (mem_cfilter.mp hpSp).1).1
          have hb1 : 1 ≤ b_of n := (Finset.mem_Icc.mp (mem_cfilter.mp hbSb).1).1
          positivity
        rw [le_div_iff₀ hpos]
        have hmul_eq : (a_of n / q) * p_of n * b_of n * q = n := by
          calc (a_of n / q) * p_of n * b_of n * q
              = ((a_of n / q) * q) * p_of n * b_of n := by ring
            _ = a_of n * p_of n * b_of n := by rw [Nat.div_mul_cancel hq_a]
            _ = n := hneq.symm
        have hcast : (q : ℝ) * (((a_of n / q : ℕ) : ℝ) * (p_of n : ℝ) * (b_of n : ℝ)) =
            (n : ℝ) := by
          calc (q : ℝ) * (((a_of n / q : ℕ) : ℝ) * (p_of n : ℝ) * (b_of n : ℝ))
              = (((a_of n / q) * p_of n * b_of n * q : ℕ) : ℝ) := by push_cast; ring
            _ = (n : ℝ) := by exact_mod_cast hmul_eq
        linarith
      exact Finset.mem_biUnion.mpr ⟨a_of n / q, ha'_P2yQ, Finset.mem_biUnion.mpr ⟨p_of n, hp_Sp',
        Finset.mem_biUnion.mpr ⟨b_of n, hbSb, Finset.mem_image.mpr
          ⟨q, Nat.mem_primesLE.mpr ⟨Nat.le_floor hq_le, hqP⟩, rfl⟩⟩⟩⟩
    have hinj : Set.InjOn f₂ (P₂ : Set (ℕ × ℕ)) := by
      intro ⟨n₁, q₁⟩ h₁ ⟨n₂, q₂⟩ h₂ heq
      have hq_eq : q₁ = q₂ := congrArg Prod.snd heq
      have h1' := congrArg Prod.fst heq
      have hb_eq : b_of n₁ = b_of n₂ := congrArg Prod.snd h1'
      have ha_eq : a_of n₁ / q₁ = a_of n₂ / q₂ := congrArg (Prod.fst ∘ Prod.fst) h1'
      have hp_eq : p_of n₁ = p_of n₂ := congrArg (Prod.snd ∘ Prod.fst) h1'
      have hdiv : ∀ n q, (n, q) ∈ P₂ → (a_of n / q) * p_of n * b_of n * q = n := by
        intro n q hnq
        obtain ⟨hq_a, _, hn', _⟩ := hq_dvd_a n q hnq
        obtain ⟨hneq, _, _, _, _, _, _⟩ := hnab n hn'
        calc (a_of n / q) * p_of n * b_of n * q
            = ((a_of n / q) * q) * p_of n * b_of n := by ring
          _ = a_of n * p_of n * b_of n := by rw [Nat.div_mul_cancel hq_a]
          _ = n := hneq.symm
      have hn_eq : n₁ = n₂ := by
        rw [← hdiv n₁ q₁ h₁, ← hdiv n₂ q₂ h₂, ha_eq, hp_eq, hb_eq, hq_eq]
      exact Prod.ext hn_eq hq_eq
    calc ∑ nq ∈ P₂, Real.log (nq.2 : ℝ)
        = ∑ t ∈ P₂.image f₂, Real.log (t.2 : ℝ) :=
          (Finset.sum_image (f := fun t : ((ℕ × ℕ) × ℕ) × ℕ ↦ Real.log (t.2 : ℝ)) hinj).symm
      _ ≤ ∑ t ∈ T, Real.log (t.2 : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmem)
            fun _ _ _ ↦ Real.log_natCast_nonneg _
  have htotal : ((1 / 3 : ℝ) * Real.log x) * (S_large.card : ℝ) ≤
      2 * ∑ t ∈ T, Real.log (t.2 : ℝ) := by
    have hsplit_P : ∑ nq ∈ P_pairs, Real.log (nq.2 : ℝ) =
        ∑ nq ∈ P₁, Real.log (nq.2 : ℝ) + ∑ nq ∈ P₂, Real.log (nq.2 : ℝ) :=
      (Finset.sum_filter_add_sum_filter_not P_pairs (fun nq ↦ p_of nq.1 < nq.2) _).symm
    linarith
  have hdiv : (S_large.card : ℝ) ≤ (6 / Real.log x) * ∑ t ∈ T, Real.log (t.2 : ℝ) := by
    have h3 : (0 : ℝ) < (1 / 3 : ℝ) * Real.log x := by positivity
    calc (S_large.card : ℝ) ≤ (2 * ∑ t ∈ T, Real.log (t.2 : ℝ)) / ((1 / 3 : ℝ) * Real.log x) :=
          (le_div_iff₀' h3).mpr htotal
      _ = (6 / Real.log x) * ∑ t ∈ T, Real.log (t.2 : ℝ) := by ring
  have hrpow_div : (Real.log x) ^ δ / Real.log x = 1 / (Real.log x) ^ (1 - δ) := by
    rw [Real.rpow_sub hlogx_pos, Real.rpow_one, one_div_div]
  calc (S_large.card : ℝ)
      ≤ (6 / Real.log x) * (16 * Real.log 4 * Real.exp 1 * x₁ * (Real.log x) ^ δ *
          ∑ a ∈ P2yQ, divisorPropinquity a /
            ((a : ℝ) *
              (Real.log (y ^ ((3 : ℝ) / 20) / (a : ℝ) + (a.maxPrimeFac : ℝ))) ^ (1 + δ))) :=
        hdiv.trans (mul_le_mul_of_nonneg_left hT_sum (by positivity))
    _ = 96 * Real.log 4 * Real.exp 1 *
          (∑ a ∈ P2yQ, divisorPropinquity a /
            ((a : ℝ) *
              (Real.log (y ^ ((3 : ℝ) / 20) / (a : ℝ) + (a.maxPrimeFac : ℝ))) ^ (1 + δ))) *
          (x₁ * ((Real.log x) ^ δ / Real.log x)) := by ring
    _ = 96 * Real.log 4 * Real.exp 1 *
          (∑ a ∈ P2yQ, divisorPropinquity a /
            ((a : ℝ) *
              (Real.log (y ^ ((3 : ℝ) / 20) / (a : ℝ) + (a.maxPrimeFac : ℝ))) ^ (1 + δ))) *
          (x₁ / (Real.log x) ^ (1 - δ)) := by
        rw [hrpow_div]; ring

/-- Core bound for `squarefreeDivisorCountIn Q x₁ y₁ (2 * y₁)` when `x₁ ∈ [x / y^(1/10), x]` and
`y₁ ∈ [y^(9/10), y]`. -/
private lemma squarefreeDivisorCountIn_upper_weighted {Q : Set ℕ} {δ κ c y₀ C_sieve x y x₁ y₁ : ℝ}
    (hQ : HasPrimeDensity Q δ κ) (hc0 : 0 < c) (hcδ : c ≤ δ)
    (hy₀_gt : Real.exp (Real.exp 1) < y₀)
    (hsieve : ∀ N : ℝ, y₀ < N →
      (restrictedIntsCount Q N : ℝ) ≤ C_sieve * (N / (Real.log N) ^ (1 - δ)))
    (hC_sieve : 0 < C_sieve)
    (hy_gt : y₀ < y) (hy_log : 40 * max 4 (Real.exp (100 * κ / c)) ≤ Real.log y)
    (hy_log_100 : 100 ≤ Real.log y) (hy_sq : y ≤ Real.sqrt x)
    (hx₁_lo : x / y ^ ((1 : ℝ) / 10) ≤ x₁) (hx₁_hi : x₁ ≤ x)
    (hy₁_lo : y ^ ((9 : ℝ) / 10) ≤ y₁) (hy₁_hi : y₁ ≤ y) :
    (squarefreeDivisorCountIn Q x₁ y₁ (2 * y₁) : ℝ) ≤
      (96 * Real.log 4 * Real.exp 1 *
          ∑ a ∈ @Finset.filter ℕ (· ∈ restrictedInts Q) (Classical.decPred _)
              (smoothSquarefreeFinset (2 * y)),
            divisorPropinquity a /
              ((a : ℝ) *
                (Real.log (y ^ ((3 : ℝ) / 20) / (a : ℝ) + (a.maxPrimeFac : ℝ))) ^ (1 + δ)) +
        2 * C_sieve / y ^ ((1 : ℝ) / 10)) *
      (x₁ / (Real.log x) ^ (1 - δ)) := by
  classical
  have hy_ge_4 : 4 ≤ y := by
    have : (4 : ℝ) ≤ Real.exp 100 := by
      calc (4 : ℝ) ≤ 100 + 1 := by norm_num
        _ ≤ Real.exp 100 := Real.add_one_le_exp 100
    have : Real.exp 100 ≤ y := by
      have hy0 : 0 < y := lt_trans (Real.exp_pos _) (hy₀_gt.trans hy_gt)
      simpa [Real.exp_log hy0] using Real.exp_le_exp.mpr hy_log_100
    linarith
  have hy0 : 0 < y := by linarith
  have hx_ge_y2 : y ^ 2 ≤ x := sq_le_of_le_sqrt hy0 hy_sq
  have hx0 : 0 < x := by nlinarith
  have hlogx_ge_2logy : 2 * Real.log y ≤ Real.log x := by
    calc 2 * Real.log y = Real.log (y ^ 2) := by rw [Real.log_pow]; norm_num
      _ ≤ Real.log x := Real.log_le_log (by positivity) hx_ge_y2
  have hlogx_pos : 0 < Real.log x := by linarith
  have hy_rpow_le_x : ∀ r : ℝ, 0 ≤ r → y ^ r ≤ x ^ (r / 2) := by
    intro r hr
    calc y ^ r = (y ^ (2 : ℝ)) ^ (r / 2) := by rw [← Real.rpow_mul hy0.le]; ring_nf
      _ ≤ x ^ (r / 2) := by
          refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
          simpa [Real.rpow_two] using hx_ge_y2
  have hx₁_ge_pos : 0 < x₁ := lt_of_lt_of_le (div_pos hx0 (Real.rpow_pos_of_pos hy0 _)) hx₁_lo
  have hy₁_ge2 : 2 ≤ y₁ := by
    have h1 : (2 : ℝ) ≤ y ^ ((9 : ℝ) / 10) := by
      rw [Real.rpow_def_of_pos hy0]
      linarith [Real.add_one_le_exp (Real.log y * ((9 : ℝ) / 10))]
    linarith
  let S_all := (Icc 1 ⌊x₁⌋₊).filter fun n ↦
    n ∈ restrictedInts Q ∧ Squarefree n ∧ ∃ d : ℕ, d ∣ n ∧ y₁ < (d : ℝ) ∧ (d : ℝ) ≤ 2 * y₁
  have hcard_eq : squarefreeDivisorCountIn Q x₁ y₁ (2 * y₁) = S_all.card := by
    rw [squarefreeDivisorCountIn_def, ← Set.ncard_coe_finset]; congr 1; ext n
    simp only [S_all, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨fun ⟨hnQ, hsq, hnx, hd⟩ ↦
        ⟨⟨(mem_restrictedInts_iff.mp hnQ).1, Nat.le_floor hnx⟩, hnQ, hsq, hd⟩,
      fun ⟨⟨_, hfl⟩, hnQ, hsq, hd⟩ ↦
        ⟨hnQ, hsq, (Nat.cast_le.mpr hfl).trans (Nat.floor_le hx₁_ge_pos.le), hd⟩⟩
  let thresh := x₁ / y ^ ((1 : ℝ) / 10)
  let S_small := S_all.filter fun n : ℕ ↦ (n : ℝ) ≤ thresh
  let S_large := S_all.filter fun n : ℕ ↦ ¬ (n : ℝ) ≤ thresh
  have hsplit_card : (S_all.card : ℝ) = (S_small.card : ℝ) + (S_large.card : ℝ) := by
    exact_mod_cast (Finset.card_filter_add_card_filter_not
      (s := S_all) (p := fun n : ℕ ↦ (n : ℝ) ≤ thresh)).symm
  -- Part 1: Small `n ≤ x₁ / y^(1/10)`.
  have hsmall_bound : (S_small.card : ℝ) ≤
      (2 * C_sieve / y ^ ((1 : ℝ) / 10)) * (x₁ / (Real.log x) ^ (1 - δ)) := by
    have hthresh_ge_x910 : x ^ ((9 : ℝ) / 10) ≤ thresh := by
      have h1 : x / y ^ ((1 : ℝ) / 5) ≤ thresh := by
        calc x / y ^ ((1 : ℝ) / 5) = (x / y ^ ((1 : ℝ) / 10)) / y ^ ((1 : ℝ) / 10) := by
              rw [div_div, ← Real.rpow_add hy0]; norm_num
          _ ≤ thresh := div_le_div_of_nonneg_right hx₁_lo (by positivity)
      have h2 : y ^ ((1 : ℝ) / 5) ≤ x ^ ((1 : ℝ) / 10) := by
        rw [show ((1 : ℝ) / 10) = ((1 : ℝ) / 5) / 2 by norm_num]
        exact hy_rpow_le_x (1 / 5) (by norm_num)
      calc x ^ ((9 : ℝ) / 10) = x / x ^ ((1 : ℝ) / 10) := by
            rw [show ((9 : ℝ) / 10) = 1 - 1 / 10 by norm_num, Real.rpow_sub hx0, Real.rpow_one]
        _ ≤ x / y ^ ((1 : ℝ) / 5) := div_le_div_of_nonneg_left hx0.le (by positivity) h2
        _ ≤ thresh := h1
    have hthresh_gt_y₀ : y₀ < thresh := by
      have hy_le : y ≤ x ^ ((9 : ℝ) / 10) := by
        calc y = y ^ (1 : ℝ) := (Real.rpow_one y).symm
          _ ≤ y ^ ((9 : ℝ) / 5) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          _ ≤ x ^ ((9 : ℝ) / 10) := by
              rw [show ((9 : ℝ) / 10) = ((9 : ℝ) / 5) / 2 by norm_num]
              exact hy_rpow_le_x (9 / 5) (by norm_num)
      linarith
    have hcard_le : S_small.card ≤ restrictedIntsCount Q thresh := by
      rw [restrictedIntsCount_def, ← Set.ncard_coe_finset]
      refine Set.ncard_le_ncard (fun n hn ↦ ?_) ?_
      · have ⟨h1, h2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hn)
        exact ⟨(Finset.mem_filter.mp h1).2.1, h2⟩
      · refine Set.Finite.subset ((Icc 1 ⌊thresh⌋₊ : Finset ℕ).finite_toSet)
          fun n ⟨hnQ, hnt⟩ ↦ Finset.mem_coe.mpr (Finset.mem_Icc.mpr
            ⟨(mem_restrictedInts_iff.mp hnQ).1, Nat.le_floor hnt⟩)
    have hlog_thresh : (1 / 2 : ℝ) * Real.log x ≤ Real.log thresh := by
      have h1 := Real.log_le_log (Real.rpow_pos_of_pos hx0 _) hthresh_ge_x910
      rw [Real.log_rpow hx0] at h1; linarith
    have hrpow_thresh : (1 / 2 : ℝ) * (Real.log x) ^ (1 - δ) ≤ (Real.log thresh) ^ (1 - δ) := by
      have h1 := Real.rpow_le_rpow (by positivity) hlog_thresh (by linarith [hQ.2.2.1] : 0 ≤ 1 - δ)
      rw [Real.mul_rpow (by norm_num) hlogx_pos.le] at h1
      have hhalf : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ (1 - δ) := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge (by norm_num)
          (by norm_num) (by linarith [hQ.2.1] : 1 - δ ≤ 1)
      exact (mul_le_mul_of_nonneg_right hhalf (Real.rpow_nonneg hlogx_pos.le _)).trans h1
    calc (S_small.card : ℝ)
        ≤ (restrictedIntsCount Q thresh : ℝ) := Nat.cast_le.mpr hcard_le
      _ ≤ C_sieve * (thresh / (Real.log thresh) ^ (1 - δ)) := hsieve thresh hthresh_gt_y₀
      _ ≤ C_sieve * (thresh / ((1 / 2 : ℝ) * (Real.log x) ^ (1 - δ))) := by gcongr
      _ = (2 * C_sieve / y ^ ((1 : ℝ) / 10)) * (x₁ / (Real.log x) ^ (1 - δ)) := by
          simp only [thresh]; ring
  -- Part 2: Large `n ∈ (x₁ / y^(1/10), x₁]`.
  have hlarge_bound := large_squarefree_card_le hQ hc0 hcδ hy_ge_4 hy_log hy_log_100 hx_ge_y2
    hx₁_lo hx₁_hi hx₁_ge_pos hy₁_lo hy₁_hi hy₁_ge2 S_large fun n hn ↦ by
      have ⟨h1, h2⟩ := Finset.mem_filter.mp hn
      have ⟨hI, hQ', hsq, hd⟩ := Finset.mem_filter.mp h1
      exact ⟨hI, hQ', hsq, lt_of_not_ge h2, hd⟩
  rw [hcard_eq, hsplit_card]
  linarith

private lemma weighted_propinquity_sum_ge {Q : Set ℕ} {δ κ y : ℝ}
    (hQ : HasPrimeDensity Q δ κ) (hy_log_4e6 : 4000000 ≤ Real.log y) (hy_ge4 : 4 ≤ y) :
    1 / y ^ ((1 : ℝ) / 40) ≤
      ∑ a ∈ @Finset.filter ℕ (· ∈ restrictedInts Q) (Classical.decPred _)
          (smoothSquarefreeFinset (2 * y)),
        divisorPropinquity a /
          ((a : ℝ) *
            (Real.log (y ^ ((3 : ℝ) / 20) / (a : ℝ) + (a.maxPrimeFac : ℝ))) ^ (1 + δ)) := by
  classical
  have hy0 : 0 < y := by linarith
  have h1mem : 1 ∈ @Finset.filter ℕ (· ∈ restrictedInts Q) (Classical.decPred _)
      (smoothSquarefreeFinset (2 * y)) :=
    Finset.mem_filter.mpr ⟨mem_smoothSquarefreeFinset_iff.mpr
      ⟨le_rfl, squarefree_one, fun p hp ↦ by simp at hp⟩, one_mem_restrictedInts Q⟩
  have hterm_nn : ∀ a ∈ @Finset.filter ℕ (· ∈ restrictedInts Q) (Classical.decPred _)
        (smoothSquarefreeFinset (2 * y)),
      0 ≤ divisorPropinquity a /
        ((a : ℝ) *
          (Real.log (y ^ ((3 : ℝ) / 20) / (a : ℝ) + (a.maxPrimeFac : ℝ))) ^ (1 + δ)) := by
    intro a ha
    have ha1 : 1 ≤ a := (mem_smoothSquarefreeFinset_iff.mp (Finset.mem_filter.mp ha).1).1
    have harg : (1 : ℝ) ≤ y ^ ((3 : ℝ) / 20) / (a : ℝ) + (a.maxPrimeFac : ℝ) := by
      have : (1 : ℝ) ≤ (a.maxPrimeFac : ℝ) :=
        Nat.one_le_cast.mpr (Nat.one_le_maxPrimeFac_iff.mpr ha1)
      have : 0 ≤ y ^ ((3 : ℝ) / 20) / (a : ℝ) := by positivity
      linarith
    exact div_nonneg (divisorPropinquity_nonneg a)
      (mul_nonneg (Nat.cast_nonneg a) (Real.rpow_nonneg (Real.log_nonneg harg) _))
  have h1le := Finset.single_le_sum hterm_nn h1mem
  simp only [divisorPropinquity_one, Nat.cast_one, div_one, Nat.maxPrimeFac_one, one_mul] at h1le
  have harg_le : y ^ ((3 : ℝ) / 20) + 1 ≤ y ^ 2 := by
    have h1 : y ^ ((3 : ℝ) / 20) ≤ y := by
      simpa [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ y)
          (by norm_num : ((3 : ℝ) / 20) ≤ 1)
    nlinarith
  have hlog_le : Real.log (y ^ ((3 : ℝ) / 20) + 1) ≤ 2 * Real.log y := by
    calc Real.log (y ^ ((3 : ℝ) / 20) + 1) ≤ Real.log (y ^ 2) :=
          Real.log_le_log (by positivity) harg_le
      _ = 2 * Real.log y := by rw [Real.log_pow]; norm_num
  have hlog_ge1 : 1 ≤ Real.log (y ^ ((3 : ℝ) / 20) + 1) := by
    have : Real.exp 1 ≤ y ^ ((3 : ℝ) / 20) + 1 := by
      rw [Real.rpow_def_of_pos hy0]
      have : Real.exp 1 ≤ Real.exp (Real.log y * ((3 : ℝ) / 20)) :=
        Real.exp_le_exp.mpr (by linarith)
      linarith
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) this
  have hrpow_le : (Real.log (y ^ ((3 : ℝ) / 20) + 1)) ^ (1 + δ) ≤ 4 * (Real.log y) ^ 2 := by
    calc (Real.log (y ^ ((3 : ℝ) / 20) + 1)) ^ (1 + δ)
        ≤ (Real.log (y ^ ((3 : ℝ) / 20) + 1)) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hlog_ge1 (by linarith [hQ.2.2.1])
      _ = (Real.log (y ^ ((3 : ℝ) / 20) + 1)) ^ 2 := Real.rpow_two _
      _ ≤ (2 * Real.log y) ^ 2 := pow_le_pow_left₀ (by linarith) hlog_le 2
      _ = 4 * (Real.log y) ^ 2 := by ring
  have hy40_ge : 4 * (Real.log y) ^ 2 / Real.log 2 ≤ y ^ ((1 : ℝ) / 40) := by
    have hexp3 := Real.pow_div_factorial_le_exp (Real.log y * ((1 : ℝ) / 40)) (by positivity) 3
    rw [← Real.rpow_def_of_pos hy0] at hexp3
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h1 : 4 * (Real.log y) ^ 2 / Real.log 2 ≤ 8 * (Real.log y) ^ 2 := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    have h2 : 8 * (Real.log y) ^ 2 ≤ (Real.log y * ((1 : ℝ) / 40)) ^ 3 / (Nat.factorial 3 : ℝ) := by
      norm_num [Nat.factorial]
      nlinarith [sq_nonneg (Real.log y)]
    linarith
  have h1_bound :
      1 / y ^ ((1 : ℝ) / 40) ≤ Real.log 2 / (Real.log (y ^ ((3 : ℝ) / 20) + 1)) ^ (1 + δ) := by
    calc 1 / y ^ ((1 : ℝ) / 40)
        ≤ 1 / (4 * (Real.log y) ^ 2 / Real.log 2) :=
          one_div_le_one_div_of_le (by positivity) hy40_ge
      _ = Real.log 2 / (4 * (Real.log y) ^ 2) := by rw [one_div_div]
      _ ≤ Real.log 2 / (Real.log (y ^ ((3 : ℝ) / 20) + 1)) ^ (1 + δ) :=
          div_le_div_of_nonneg_left (Real.log_pos one_lt_two).le (by positivity) hrpow_le
  exact h1_bound.trans h1le

private lemma divisorCount_H1_le {Q : Set ℕ} {δ κ c y_s C_sieve C_sf x y : ℝ}
    (hQ : HasPrimeDensity Q δ κ) (hc0 : 0 < c) (hcδ : c ≤ δ)
    (hy_s : Real.exp (Real.exp 1) < y_s) (hC_sieve : 0 < C_sieve)
    (hsieve : ∀ N : ℝ, y_s < N →
      (restrictedIntsCount Q N : ℝ) ≤ C_sieve * (N / (Real.log N) ^ (1 - δ)))
    (hsf_sum : ∀ M : ℕ, ∑ m ∈ @Finset.filter ℕ isSquarefull (Classical.decPred _) (Icc 1 M),
      (m.divisors.card : ℝ) / (m : ℝ) ≤ C_sf)
    (hy_gt_ys : y_s < y) (hy_log_40 : 40 * max 4 (Real.exp (100 * κ / c)) ≤ Real.log y)
    (hy_log_100 : 100 ≤ Real.log y) (hy_ge4 : 4 ≤ y) (hy_sq : y ≤ Real.sqrt x)
    (H₁ : Finset ℕ)
    (hH₁ : ∀ n ∈ H₁, n ∈ Icc 1 ⌊x⌋₊ ∧ n ∈ restrictedInts Q ∧
      (squarefullPart n : ℝ) ≤ y ^ ((1 : ℝ) / 10) ∧
      ∃ d : ℕ, d ∣ n ∧ y < (d : ℝ) ∧ (d : ℝ) ≤ 2 * y) :
    (H₁.card : ℝ) ≤
      (C_sf * (96 * Real.log 4 * Real.exp 1) *
          (∑ a ∈ @Finset.filter ℕ (· ∈ restrictedInts Q) (Classical.decPred _)
              (smoothSquarefreeFinset (2 * y)),
            divisorPropinquity a /
              ((a : ℝ) *
                (Real.log (y ^ ((3 : ℝ) / 20) / (a : ℝ) + (a.maxPrimeFac : ℝ))) ^ (1 + δ))) +
        2 * C_sf * C_sieve / y ^ ((1 : ℝ) / 10)) *
      (x / (Real.log x) ^ (1 - δ)) := by
  classical
  have hy0 : 0 < y := by linarith
  have hx_ge_y2 : y ^ 2 ≤ x := sq_le_of_le_sqrt hy0 hy_sq
  have hx0 : 0 < x := by nlinarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by nlinarith)
  let C_L : ℝ := 96 * Real.log 4 * Real.exp 1
  let W : ℝ := ∑ a ∈ @Finset.filter ℕ (· ∈ restrictedInts Q) (Classical.decPred _)
      (smoothSquarefreeFinset (2 * y)),
    divisorPropinquity a /
      ((a : ℝ) * (Real.log (y ^ ((3 : ℝ) / 20) / (a : ℝ) + (a.maxPrimeFac : ℝ))) ^ (1 + δ))
  let M₁ := @Finset.filter ℕ isSquarefull (Classical.decPred _) (Icc 1 ⌊y ^ ((1 : ℝ) / 10)⌋₊)
  have hcover : H₁ ⊆ M₁.biUnion fun m ↦ m.divisors.biUnion fun g ↦
      ((Icc 1 ⌊x / (m : ℝ)⌋₊).filter fun n' ↦
        n' ∈ restrictedInts Q ∧ Squarefree n' ∧
          ∃ d' : ℕ, d' ∣ n' ∧ y / (g : ℝ) < (d' : ℝ) ∧ (d' : ℝ) ≤ 2 * (y / (g : ℝ))).image
        (· * m) := by
    intro n hn
    obtain ⟨hI, hnQ, hms, d, hd_dvd, hd_lo, hd_hi⟩ := hH₁ n hn
    obtain ⟨n', hneq, hsqf, hsqfull, hcop⟩ :=
      nat_split_squarefree_squarefullPart (Finset.mem_Icc.mp hI).1
    have hn'Q : n' ∈ restrictedInts Q := mem_restrictedInts_of_dvd ⟨squarefullPart n, hneq⟩ hnQ
    let m := squarefullPart n
    have hm1_nat : 1 ≤ m := (isSquarefull_iff.mp hsqfull).1
    have hm_mem : m ∈ M₁ :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1_nat, Nat.le_floor hms⟩, hsqfull⟩
    let g := Nat.gcd d m
    let d' := Nat.gcd d n'
    have hg_dvd : g ∣ m := Nat.gcd_dvd_right d m
    have hd'_dvd : d' ∣ n' := Nat.gcd_dvd_right d n'
    have hd_eq : d = d' * g := by
      have hcop_d : d'.Coprime g :=
        (hcop.coprime_dvd_left hd'_dvd).coprime_dvd_right hg_dvd
      have h1 : d' * g ∣ d :=
        hcop_d.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left d n') (Nat.gcd_dvd_left d m)
      have h2 : d ∣ d' * g := by
        have ha' : d ∣ d' * m := by
          have := Nat.dvd_gcd (dvd_mul_right d m) (hneq ▸ hd_dvd)
          rwa [Nat.gcd_mul_right] at this
        have := Nat.dvd_gcd (dvd_mul_left d d') ha'
        rwa [Nat.gcd_mul_left] at this
      exact Nat.dvd_antisymm h2 h1
    have hd_pos : 1 ≤ d := by
      have : (0 : ℝ) < (d : ℝ) := lt_trans hy0 hd_lo; exact_mod_cast this
    have hg_pos : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr (Nat.gcd_pos_of_pos_left m hd_pos)
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1_nat
    have hn'_le : (n' : ℝ) ≤ x / (m : ℝ) := by
      rw [le_div_iff₀ hm_pos]
      have : (n : ℝ) ≤ x :=
        (Nat.cast_le.mpr (Finset.mem_Icc.mp hI).2).trans (Nat.floor_le hx0.le)
      rw [hneq, Nat.cast_mul] at this; exact this
    refine Finset.mem_biUnion.mpr ⟨m, hm_mem, Finset.mem_biUnion.mpr
      ⟨g, Nat.mem_divisors.mpr ⟨hg_dvd, by omega⟩,
        Finset.mem_image.mpr ⟨n', Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨(mem_restrictedInts_iff.mp hn'Q).1, Nat.le_floor hn'_le⟩,
            hn'Q, hsqf, d', hd'_dvd, ?_, ?_⟩, hneq.symm⟩⟩⟩
    · rw [div_lt_iff₀ hg_pos]; rw [hd_eq, Nat.cast_mul] at hd_lo; exact hd_lo
    · rw [mul_div_assoc', le_div_iff₀ hg_pos]; rw [hd_eq, Nat.cast_mul] at hd_hi; exact hd_hi
  have hcard_sum : (H₁.card : ℝ) ≤
      ∑ m ∈ M₁, ∑ g ∈ m.divisors,
        (squarefreeDivisorCountIn Q (x / (m : ℝ)) (y / (g : ℝ)) (2 * (y / (g : ℝ))) : ℝ) := by
    have hnat : H₁.card ≤ ∑ m ∈ M₁, ∑ g ∈ m.divisors,
        squarefreeDivisorCountIn Q (x / (m : ℝ)) (y / (g : ℝ)) (2 * (y / (g : ℝ))) := by
      refine (Finset.card_le_card hcover).trans ((Finset.card_biUnion_le).trans
        (Finset.sum_le_sum fun m hm ↦ (Finset.card_biUnion_le).trans
          (Finset.sum_le_sum fun g _ ↦ Finset.card_image_le.trans ?_)))
      rw [squarefreeDivisorCountIn_def, ← Set.ncard_coe_finset]
      refine le_of_eq (congrArg Set.ncard ?_)
      ext n'
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
      have hm0 : (0 : ℝ) < (m : ℝ) :=
        Nat.cast_pos.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
      exact ⟨fun ⟨⟨_, hfl⟩, h1, h2, h3⟩ ↦ ⟨h1, h2,
          (Nat.cast_le.mpr hfl).trans (Nat.floor_le (div_nonneg hx0.le hm0.le)), h3⟩,
        fun ⟨h1, h2, hle, h3⟩ ↦ ⟨⟨(mem_restrictedInts_iff.mp h1).1, Nat.le_floor hle⟩, h1, h2, h3⟩⟩
    exact_mod_cast hnat
  have hW_nn : 0 ≤ W := Finset.sum_nonneg fun a ha ↦ by
    have ha1 : 1 ≤ a := (mem_smoothSquarefreeFinset_iff.mp (Finset.mem_filter.mp ha).1).1
    have harg : (1 : ℝ) ≤ y ^ ((3 : ℝ) / 20) / (a : ℝ) + (a.maxPrimeFac : ℝ) := by
      have : (1 : ℝ) ≤ (a.maxPrimeFac : ℝ) :=
        Nat.one_le_cast.mpr (Nat.one_le_maxPrimeFac_iff.mpr ha1)
      have : 0 ≤ y ^ ((3 : ℝ) / 20) / (a : ℝ) := by positivity
      linarith
    exact div_nonneg (divisorPropinquity_nonneg a)
      (mul_nonneg (Nat.cast_nonneg a) (Real.rpow_nonneg (Real.log_nonneg harg) _))
  calc (H₁.card : ℝ)
      ≤ ∑ m ∈ M₁, ∑ _g ∈ m.divisors,
          (C_L * W + 2 * C_sieve / y ^ ((1 : ℝ) / 10)) *
            ((x / (m : ℝ)) / (Real.log x) ^ (1 - δ)) := by
        refine hcard_sum.trans (Finset.sum_le_sum fun m hm ↦ Finset.sum_le_sum fun g hg ↦ ?_)
        have ⟨hmI, hmsqf⟩ := Finset.mem_filter.mp hm
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hmI).1
        have hm_le : (m : ℝ) ≤ y ^ ((1 : ℝ) / 10) :=
          (Nat.cast_le.mpr (Finset.mem_Icc.mp hmI).2).trans (Nat.floor_le (by positivity))
        have hg1 : (1 : ℝ) ≤ (g : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_mem_divisors hg)
        have hg_le : (g : ℝ) ≤ (m : ℝ) :=
          Nat.cast_le.mpr (Nat.le_of_dvd (isSquarefull_iff.mp hmsqf).1 (Nat.dvd_of_mem_divisors hg))
        have hy1_lo : y ^ ((9 : ℝ) / 10) ≤ y / (g : ℝ) := by
          calc y ^ ((9 : ℝ) / 10) = y / y ^ ((1 : ℝ) / 10) := by
                rw [show ((9 : ℝ) / 10) = 1 - 1 / 10 by norm_num, Real.rpow_sub hy0, Real.rpow_one]
            _ ≤ y / (g : ℝ) := div_le_div_of_nonneg_left hy0.le (by linarith) (hg_le.trans hm_le)
        exact squarefreeDivisorCountIn_upper_weighted hQ hc0 hcδ hy_s hsieve hC_sieve hy_gt_ys
          hy_log_40 hy_log_100 hy_sq (div_le_div_of_nonneg_left hx0.le (by linarith) hm_le)
          (div_le_self hx0.le hm1) hy1_lo (div_le_self hy0.le hg1)
    _ = (C_L * W + 2 * C_sieve / y ^ ((1 : ℝ) / 10)) * (x / (Real.log x) ^ (1 - δ)) *
          ∑ m ∈ M₁, (m.divisors.card : ℝ) / (m : ℝ) := by
        simp_rw [Finset.sum_const, nsmul_eq_mul]
        conv_rhs => rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ by ring
    _ ≤ (C_L * W + 2 * C_sieve / y ^ ((1 : ℝ) / 10)) * (x / (Real.log x) ^ (1 - δ)) * C_sf := by
        refine mul_le_mul_of_nonneg_left (hsf_sum ⌊y ^ ((1 : ℝ) / 10)⌋₊) ?_
        have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
        have hCL_nn : 0 ≤ C_L := by positivity
        positivity
    _ = (C_sf * C_L * W + 2 * C_sf * C_sieve / y ^ ((1 : ℝ) / 10)) *
          (x / (Real.log x) ^ (1 - δ)) := by ring

private lemma divisorCount_H2_le {Q : Set ℕ} {δ κ y_s C_sieve x y : ℝ}
    (hQ : HasPrimeDensity Q δ κ) (hC_sieve : 0 < C_sieve)
    (hsieve : ∀ N : ℝ, y_s < N →
      (restrictedIntsCount Q N : ℝ) ≤ C_sieve * (N / (Real.log N) ^ (1 - δ)))
    (hy_gt_ys : y_s < y) (hy_ge4 : 4 ≤ y) (hy_sq : y ≤ Real.sqrt x)
    (H₂ : Finset ℕ)
    (hH₂ : ∀ n ∈ H₂, n ∈ Icc 1 ⌊x⌋₊ ∧ n ∈ restrictedInts Q ∧
      y ^ ((1 : ℝ) / 10) < (squarefullPart n : ℝ) ∧ (squarefullPart n : ℝ) ≤ Real.sqrt x) :
    (H₂.card : ℝ) ≤ (16 * C_sieve / y ^ ((1 : ℝ) / 40)) * (x / (Real.log x) ^ (1 - δ)) := by
  classical
  have hy0 : 0 < y := by linarith
  have hx_ge_y2 : y ^ 2 ≤ x := sq_le_of_le_sqrt hy0 hy_sq
  have hx0 : 0 < x := by nlinarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by nlinarith)
  let M₂ := (Icc 1 ⌊x⌋₊).filter fun m ↦
    isSquarefull m ∧ y ^ ((1 : ℝ) / 10) < (m : ℝ) ∧ (m : ℝ) ≤ Real.sqrt x
  have hcover : H₂ ⊆ M₂.biUnion fun m ↦
      ((Icc 1 ⌊x / (m : ℝ)⌋₊).filter (· ∈ restrictedInts Q)).image (· * m) := by
    intro n hn
    obtain ⟨hI, hnQ, hm_lo, hm_hi⟩ := hH₂ n hn
    obtain ⟨n', hneq, _, hsqfull, _⟩ :=
      nat_split_squarefree_squarefullPart (Finset.mem_Icc.mp hI).1
    have hn'Q : n' ∈ restrictedInts Q := mem_restrictedInts_of_dvd ⟨squarefullPart n, hneq⟩ hnQ
    have hm1_nat : 1 ≤ squarefullPart n := (isSquarefull_iff.mp hsqfull).1
    have hm_le_n : squarefullPart n ≤ n :=
      Nat.le_of_dvd (Finset.mem_Icc.mp hI).1 ⟨n', by rw [mul_comm]; exact hneq⟩
    have hm_mem : squarefullPart n ∈ M₂ :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1_nat, hm_le_n.trans (Finset.mem_Icc.mp hI).2⟩,
        hsqfull, hm_lo, hm_hi⟩
    have hm_pos : (0 : ℝ) < (squarefullPart n : ℝ) := Nat.cast_pos.mpr hm1_nat
    have hn'_le : (n' : ℝ) ≤ x / (squarefullPart n : ℝ) := by
      rw [le_div_iff₀ hm_pos]
      have : (n : ℝ) ≤ x :=
        (Nat.cast_le.mpr (Finset.mem_Icc.mp hI).2).trans (Nat.floor_le hx0.le)
      rw [hneq, Nat.cast_mul] at this; exact this
    exact Finset.mem_biUnion.mpr ⟨squarefullPart n, hm_mem, Finset.mem_image.mpr
      ⟨n', Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨(mem_restrictedInts_iff.mp hn'Q).1, Nat.le_floor hn'_le⟩, hn'Q⟩, hneq.symm⟩⟩
  have hcard_sum : (H₂.card : ℝ) ≤ ∑ m ∈ M₂, (restrictedIntsCount Q (x / (m : ℝ)) : ℝ) := by
    have hnat : H₂.card ≤ ∑ m ∈ M₂, restrictedIntsCount Q (x / (m : ℝ)) := by
      refine (Finset.card_le_card hcover).trans ((Finset.card_biUnion_le).trans
        (Finset.sum_le_sum fun m hm ↦ Finset.card_image_le.trans ?_))
      rw [restrictedIntsCount_def, ← Set.ncard_coe_finset]
      refine le_of_eq (congrArg Set.ncard ?_)
      ext n'
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
      have hm0 : (0 : ℝ) < (m : ℝ) :=
        Nat.cast_pos.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
      exact ⟨fun ⟨⟨_, hfl⟩, h1⟩ ↦ ⟨h1, (Nat.cast_le.mpr hfl).trans
          (Nat.floor_le (div_nonneg hx0.le hm0.le))⟩,
        fun ⟨h1, hle⟩ ↦ ⟨⟨(mem_restrictedInts_iff.mp h1).1, Nat.le_floor hle⟩, h1⟩⟩
    exact_mod_cast hnat
  have htail : ∑ m ∈ M₂, (1 : ℝ) / (m : ℝ) ≤ 8 / y ^ ((1 : ℝ) / 40) := by
    have hsub : M₂ ⊆ @Finset.filter ℕ (fun m ↦ isSquarefull m ∧ y ^ ((1 : ℝ) / 10) < (m : ℝ))
        (Classical.decPred _) (Icc 1 ⌊x⌋₊) := fun m hm ↦ by
      have ⟨h1, h2, h3, _⟩ := Finset.mem_filter.mp hm
      simp only [Finset.mem_filter]
      exact ⟨h1, h2, h3⟩
    calc ∑ m ∈ M₂, (1 : ℝ) / (m : ℝ)
        ≤ ∑ m ∈ @Finset.filter ℕ (fun m ↦ isSquarefull m ∧ y ^ ((1 : ℝ) / 10) < (m : ℝ))
            (Classical.decPred _) (Icc 1 ⌊x⌋₊), (1 : ℝ) / (m : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      _ ≤ 8 / (y ^ ((1 : ℝ) / 10)) ^ ((1 : ℝ) / 4) :=
          sum_inv_squarefull_tail_le (Real.one_le_rpow (by linarith) (by norm_num)) ⌊x⌋₊
      _ = 8 / y ^ ((1 : ℝ) / 40) := by rw [← Real.rpow_mul hy0.le]; norm_num
  calc (H₂.card : ℝ)
      ≤ ∑ m ∈ M₂, (2 * C_sieve * (x / (Real.log x) ^ (1 - δ))) * ((1 : ℝ) / (m : ℝ)) := by
        refine hcard_sum.trans (Finset.sum_le_sum fun m hm ↦ ?_)
        have ⟨hmI, _, _, hm_hi⟩ := Finset.mem_filter.mp hm
        have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hmI).1
        have hxm_ge_sq : Real.sqrt x ≤ x / (m : ℝ) := by
          rw [le_div_iff₀ hm0]
          calc Real.sqrt x * (m : ℝ) ≤ Real.sqrt x * Real.sqrt x :=
                mul_le_mul_of_nonneg_left hm_hi (Real.sqrt_nonneg x)
            _ = x := Real.mul_self_sqrt hx0.le
        have hxm_gt : y_s < x / (m : ℝ) := lt_of_lt_of_le hy_gt_ys (hy_sq.trans hxm_ge_sq)
        have hlog_ge : (1 / 2 : ℝ) * Real.log x ≤ Real.log (x / (m : ℝ)) := by
          have h1 := Real.log_le_log (Real.sqrt_pos.mpr hx0) hxm_ge_sq
          rw [Real.log_sqrt hx0.le] at h1; linarith
        have hrpow_ge : (1 / 2 : ℝ) * (Real.log x) ^ (1 - δ) ≤
            (Real.log (x / (m : ℝ))) ^ (1 - δ) := by
          have h1 := Real.rpow_le_rpow (by positivity) hlog_ge (by linarith [hQ.2.2.1] : 0 ≤ 1 - δ)
          rw [Real.mul_rpow (by norm_num) hlogx_pos.le] at h1
          have hhalf : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ (1 - δ) := by
            simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge (by norm_num)
              (by norm_num) (by linarith [hQ.2.1] : 1 - δ ≤ 1)
          exact (mul_le_mul_of_nonneg_right hhalf (Real.rpow_nonneg hlogx_pos.le _)).trans h1
        calc (restrictedIntsCount Q (x / (m : ℝ)) : ℝ)
            ≤ C_sieve * ((x / (m : ℝ)) / (Real.log (x / (m : ℝ))) ^ (1 - δ)) := hsieve _ hxm_gt
          _ ≤ C_sieve * ((x / (m : ℝ)) / ((1 / 2 : ℝ) * (Real.log x) ^ (1 - δ))) := by gcongr
          _ = (2 * C_sieve * (x / (Real.log x) ^ (1 - δ))) * ((1 : ℝ) / (m : ℝ)) := by ring
    _ = (2 * C_sieve * (x / (Real.log x) ^ (1 - δ))) * ∑ m ∈ M₂, (1 : ℝ) / (m : ℝ) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (2 * C_sieve * (x / (Real.log x) ^ (1 - δ))) * (8 / y ^ ((1 : ℝ) / 40)) := by gcongr
    _ = (16 * C_sieve / y ^ ((1 : ℝ) / 40)) * (x / (Real.log x) ^ (1 - δ)) := by ring

private lemma divisorCount_H3_le {Q : Set ℕ} {δ κ x y : ℝ}
    (hQ : HasPrimeDensity Q δ κ) (hy_ge4 : 4 ≤ y) (hy_sq : y ≤ Real.sqrt x)
    (H₃ : Finset ℕ)
    (hH₃ : ∀ n ∈ H₃, n ∈ Icc 1 ⌊x⌋₊ ∧ n ∈ restrictedInts Q ∧
      Real.sqrt x < (squarefullPart n : ℝ)) :
    (H₃.card : ℝ) ≤ (128 / y ^ ((1 : ℝ) / 40)) * (x / (Real.log x) ^ (1 - δ)) := by
  classical
  have hy0 : 0 < y := by linarith
  have hx_ge_y2 : y ^ 2 ≤ x := sq_le_of_le_sqrt hy0 hy_sq
  have hx0 : 0 < x := by nlinarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by nlinarith)
  let M₃ := @Finset.filter ℕ (fun m ↦ isSquarefull m ∧ Real.sqrt x < (m : ℝ))
    (Classical.decPred _) (Icc 1 ⌊x⌋₊)
  have hcover : H₃ ⊆ M₃.biUnion fun m ↦ (Icc 1 ⌊x / (m : ℝ)⌋₊).image (· * m) := by
    intro n hn
    obtain ⟨hI, hnQ, hm_lo⟩ := hH₃ n hn
    obtain ⟨n', hneq, _, hsqfull, _⟩ :=
      nat_split_squarefree_squarefullPart (Finset.mem_Icc.mp hI).1
    have hn'Q : n' ∈ restrictedInts Q := mem_restrictedInts_of_dvd ⟨squarefullPart n, hneq⟩ hnQ
    have hm1_nat : 1 ≤ squarefullPart n := (isSquarefull_iff.mp hsqfull).1
    have hm_le_n : squarefullPart n ≤ n :=
      Nat.le_of_dvd (Finset.mem_Icc.mp hI).1 ⟨n', by rw [mul_comm]; exact hneq⟩
    have hm_mem : squarefullPart n ∈ M₃ := by
      simp only [M₃, Finset.mem_filter]
      exact ⟨Finset.mem_Icc.mpr ⟨hm1_nat, hm_le_n.trans (Finset.mem_Icc.mp hI).2⟩, hsqfull, hm_lo⟩
    have hm_pos : (0 : ℝ) < (squarefullPart n : ℝ) := Nat.cast_pos.mpr hm1_nat
    have hn'_le : (n' : ℝ) ≤ x / (squarefullPart n : ℝ) := by
      rw [le_div_iff₀ hm_pos]
      have : (n : ℝ) ≤ x :=
        (Nat.cast_le.mpr (Finset.mem_Icc.mp hI).2).trans (Nat.floor_le hx0.le)
      rw [hneq, Nat.cast_mul] at this; exact this
    exact Finset.mem_biUnion.mpr ⟨squarefullPart n, hm_mem, Finset.mem_image.mpr
      ⟨n', Finset.mem_Icc.mpr ⟨(mem_restrictedInts_iff.mp hn'Q).1, Nat.le_floor hn'_le⟩,
        hneq.symm⟩⟩
  have hcard_sum : (H₃.card : ℝ) ≤ x * ∑ m ∈ M₃, (1 : ℝ) / (m : ℝ) := by
    have hnat : H₃.card ≤ ∑ m ∈ M₃, ⌊x / (m : ℝ)⌋₊ :=
      (Finset.card_le_card hcover).trans ((Finset.card_biUnion_le).trans
        (Finset.sum_le_sum fun m _ ↦ Finset.card_image_le.trans (by simp)))
    calc (H₃.card : ℝ)
        ≤ ∑ m ∈ M₃, (⌊x / (m : ℝ)⌋₊ : ℝ) := by exact_mod_cast hnat
      _ ≤ ∑ m ∈ M₃, x / (m : ℝ) := Finset.sum_le_sum fun m _ ↦ Nat.floor_le (by positivity)
      _ = x * ∑ m ∈ M₃, (1 : ℝ) / (m : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ by ring
  have htail : ∑ m ∈ M₃, (1 : ℝ) / (m : ℝ) ≤ 8 / x ^ ((1 : ℝ) / 8) := by
    have hsq1 : (1 : ℝ) ≤ Real.sqrt x := by
      simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ x by nlinarith)
    calc ∑ m ∈ M₃, (1 : ℝ) / (m : ℝ)
        ≤ 8 / (Real.sqrt x) ^ ((1 : ℝ) / 4) := sum_inv_squarefull_tail_le hsq1 ⌊x⌋₊
      _ = 8 / x ^ ((1 : ℝ) / 8) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx0.le]; norm_num
  have hx18_ge : (1 / 16 : ℝ) * (Real.log x) ^ (1 - δ) * y ^ ((1 : ℝ) / 40) ≤
      x ^ ((1 : ℝ) / 8) := by
    have h1 : (1 / 16 : ℝ) * (Real.log x) ^ (1 - δ) ≤ x ^ ((1 : ℝ) / 16) := by
      have hlogx_ge1 : 1 ≤ Real.log x := by
        have h16 : (16 : ℝ) ≤ x := by nlinarith
        have he : Real.exp 1 ≤ x := by
          have : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
          linarith
        simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) he
      have hrp : (Real.log x) ^ (1 - δ) ≤ Real.log x := by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le hlogx_ge1 (by linarith [hQ.2.1] : 1 - δ ≤ 1)
      have hexp : (1 / 16 : ℝ) * Real.log x ≤ x ^ ((1 : ℝ) / 16) := by
        rw [Real.rpow_def_of_pos hx0]
        linarith [Real.add_one_le_exp (Real.log x * ((1 : ℝ) / 16))]
      linarith
    have h2 : y ^ ((1 : ℝ) / 40) ≤ x ^ ((1 : ℝ) / 16) := by
      calc y ^ ((1 : ℝ) / 40) ≤ y ^ ((1 : ℝ) / 8) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = (y ^ (2 : ℝ)) ^ ((1 : ℝ) / 16) := by rw [← Real.rpow_mul hy0.le]; norm_num
        _ ≤ x ^ ((1 : ℝ) / 16) := by
            refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
            simpa [Real.rpow_two] using hx_ge_y2
    calc (1 / 16 : ℝ) * (Real.log x) ^ (1 - δ) * y ^ ((1 : ℝ) / 40)
        ≤ x ^ ((1 : ℝ) / 16) * x ^ ((1 : ℝ) / 16) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = x ^ ((1 : ℝ) / 8) := by rw [← Real.rpow_add hx0]; norm_num
  calc (H₃.card : ℝ)
      ≤ x * (8 / x ^ ((1 : ℝ) / 8)) := hcard_sum.trans (mul_le_mul_of_nonneg_left htail hx0.le)
    _ ≤ x * (8 / ((1 / 16 : ℝ) * (Real.log x) ^ (1 - δ) * y ^ ((1 : ℝ) / 40))) := by gcongr
    _ = (128 / y ^ ((1 : ℝ) / 40)) * (x / (Real.log x) ^ (1 - δ)) := by ring

/-! ### Main Theorems: Lemmas 4.2, 4.3, and Equation (4.1) -/

/-- **Lemma 4.2**: upper bound on `H_Q(x, y, 2y)` in terms of the weighted
divisor propinquity sum over smooth squarefree integers `a ∈ P(2y) ∩ S_Q`. -/
theorem exists_divisorCountIn_upper_weighted {c κ : ℝ}
    (hc0 : 0 < c) (hc1 : c ≤ 1 / 10) (hκ : 2 ≤ κ) :
    ∃ y₀ C : ℝ, Real.exp (Real.exp 1) < y₀ ∧ 0 < C ∧
      ∀ {Q : Set ℕ} {δ : ℝ}, HasPrimeDensity Q δ κ → c ≤ δ →
        ∀ {x y : ℝ}, y₀ < y → y ≤ Real.sqrt x →
          (divisorCountIn Q x y (2 * y) : ℝ) ≤
            C * (x / (Real.log x) ^ (1 - δ)) *
              ∑ a ∈ @Finset.filter ℕ (· ∈ restrictedInts Q) (Classical.decPred _)
                  (smoothSquarefreeFinset (2 * y)),
                divisorPropinquity a /
                  ((a : ℝ) *
                    (Real.log (y ^ ((3 : ℝ) / 20) / (a : ℝ) +
                      (a.maxPrimeFac : ℝ))) ^ (1 + δ)) := by
  classical
  obtain ⟨y_s, _, C_sieve, hy_s, _, hC_sieve, hsieve_all⟩ := restrictedIntsCount_asymp hc0 hc1 hκ
  obtain ⟨C_sf, hC_sf, hsf_sum⟩ := exists_sum_card_divisors_div_squarefull_le
  let L₀ : ℝ := max 4000000 (40 * max 4 (Real.exp (100 * κ / c)))
  let y₀ : ℝ := max (max (Real.exp (Real.exp 1) + 1) (y_s + 1)) (Real.exp L₀)
  let C_L : ℝ := 96 * Real.log 4 * Real.exp 1
  let C : ℝ := C_sf * C_L + 2 * C_sf * C_sieve + 16 * C_sieve + 128
  have hy₀_gt : Real.exp (Real.exp 1) < y₀ := by
    have : Real.exp (Real.exp 1) + 1 ≤ y₀ := (le_max_left _ _).trans (le_max_left _ _)
    linarith
  have hC_pos : 0 < C := by
    have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
    have : 0 < C_L := by positivity
    positivity
  refine ⟨y₀, C, hy₀_gt, hC_pos, fun {Q} {δ} hQ hcδ {x y} hy hy_sq ↦ ?_⟩
  have hy_gt_ys : y_s < y := by
    have : y_s + 1 ≤ y₀ := (le_max_right _ _).trans (le_max_left _ _)
    linarith
  have hlogy_ge_L₀ : L₀ ≤ Real.log y := by
    have h1 : Real.exp L₀ ≤ y := (le_max_right _ _).trans hy.le
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) h1
  have hy_log_40 : 40 * max 4 (Real.exp (100 * κ / c)) ≤ Real.log y :=
    (le_max_right _ _).trans hlogy_ge_L₀
  have hy_log_4e6 : 4000000 ≤ Real.log y := (le_max_left _ _).trans hlogy_ge_L₀
  have hy_ge4 : 4 ≤ y := by
    have : (4 : ℝ) ≤ Real.exp 4000000 := by linarith [Real.add_one_le_exp (4000000 : ℝ)]
    have hy0 : 0 < y := lt_trans (Real.exp_pos _) (hy₀_gt.trans hy)
    have : Real.exp 4000000 ≤ y := by
      simpa [Real.exp_log hy0] using Real.exp_le_exp.mpr hy_log_4e6
    linarith
  have hy0 : 0 < y := by linarith
  have hx_ge_y2 : y ^ 2 ≤ x := sq_le_of_le_sqrt hy0 hy_sq
  have hx0 : 0 < x := by nlinarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by nlinarith)
  let W : ℝ := ∑ a ∈ @Finset.filter ℕ (· ∈ restrictedInts Q) (Classical.decPred _)
      (smoothSquarefreeFinset (2 * y)),
    divisorPropinquity a /
      ((a : ℝ) * (Real.log (y ^ ((3 : ℝ) / 20) / (a : ℝ) + (a.maxPrimeFac : ℝ))) ^ (1 + δ))
  have hW_ge : 1 / y ^ ((1 : ℝ) / 40) ≤ W :=
    weighted_propinquity_sum_ge hQ hy_log_4e6 hy_ge4
  let Hset := (Icc 1 ⌊x⌋₊).filter fun n ↦
    n ∈ restrictedInts Q ∧ ∃ d : ℕ, d ∣ n ∧ y < (d : ℝ) ∧ (d : ℝ) ≤ 2 * y
  have hH_eq : divisorCountIn Q x y (2 * y) = Hset.card := by
    rw [divisorCountIn_def, ← Set.ncard_coe_finset]; congr 1; ext n
    simp only [Hset, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨fun ⟨hnQ, hnx, hd⟩ ↦ ⟨⟨(mem_restrictedInts_iff.mp hnQ).1, Nat.le_floor hnx⟩, hnQ, hd⟩,
      fun ⟨⟨_, hfl⟩, hnQ, hd⟩ ↦ ⟨hnQ, (Nat.cast_le.mpr hfl).trans (Nat.floor_le hx0.le), hd⟩⟩
  let H₁ := Hset.filter fun n ↦ (squarefullPart n : ℝ) ≤ y ^ ((1 : ℝ) / 10)
  let H₂ := Hset.filter fun n ↦
    y ^ ((1 : ℝ) / 10) < (squarefullPart n : ℝ) ∧ (squarefullPart n : ℝ) ≤ Real.sqrt x
  let H₃ := Hset.filter fun n ↦ Real.sqrt x < (squarefullPart n : ℝ)
  have hH_sub : Hset ⊆ (H₁ ∪ H₂) ∪ H₃ := by
    intro n hn
    simp only [H₁, H₂, H₃, Finset.mem_union, Finset.mem_filter]
    rcases le_or_gt (squarefullPart n : ℝ) (y ^ ((1 : ℝ) / 10)) with h1 | h1
    · exact Or.inl (Or.inl ⟨hn, h1⟩)
    · rcases le_or_gt (squarefullPart n : ℝ) (Real.sqrt x) with h2 | h2
      · exact Or.inl (Or.inr ⟨hn, h1, h2⟩)
      · exact Or.inr ⟨hn, h2⟩
  have hH_card_le : (Hset.card : ℝ) ≤ (H₁.card : ℝ) + (H₂.card : ℝ) + (H₃.card : ℝ) := by
    have h := (Finset.card_le_card hH_sub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    exact_mod_cast h
  have hH₁_bound : (H₁.card : ℝ) ≤
      (C_sf * C_L * W + 2 * C_sf * C_sieve / y ^ ((1 : ℝ) / 10)) *
        (x / (Real.log x) ^ (1 - δ)) :=
    divisorCount_H1_le hQ hc0 hcδ hy_s hC_sieve (fun N hN ↦ (hsieve_all hQ hcδ hN).2) hsf_sum
      hy_gt_ys hy_log_40 (by linarith) hy_ge4 hy_sq H₁ fun n hn ↦ by
        have ⟨h1, h2⟩ := Finset.mem_filter.mp hn
        have ⟨hI, hQ', hd⟩ := Finset.mem_filter.mp h1
        exact ⟨hI, hQ', h2, hd⟩
  have hH₂_bound : (H₂.card : ℝ) ≤
      (16 * C_sieve / y ^ ((1 : ℝ) / 40)) * (x / (Real.log x) ^ (1 - δ)) :=
    divisorCount_H2_le hQ hC_sieve (fun N hN ↦ (hsieve_all hQ hcδ hN).2) hy_gt_ys hy_ge4 hy_sq H₂
      fun n hn ↦ by
        have ⟨h1, h2, h3⟩ := Finset.mem_filter.mp hn
        have ⟨hI, hQ', _⟩ := Finset.mem_filter.mp h1
        exact ⟨hI, hQ', h2, h3⟩
  have hH₃_bound : (H₃.card : ℝ) ≤
      (128 / y ^ ((1 : ℝ) / 40)) * (x / (Real.log x) ^ (1 - δ)) :=
    divisorCount_H3_le hQ hy_ge4 hy_sq H₃ fun n hn ↦ by
      have ⟨h1, h2⟩ := Finset.mem_filter.mp hn
      have ⟨hI, hQ', _⟩ := Finset.mem_filter.mp h1
      exact ⟨hI, hQ', h2⟩
  have hy10_le_40 : 1 / y ^ ((1 : ℝ) / 10) ≤ 1 / y ^ ((1 : ℝ) / 40) :=
    one_div_le_one_div_of_le (by positivity)
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
  have h10_le_W : 1 / y ^ ((1 : ℝ) / 10) ≤ W := hy10_le_40.trans hW_ge
  have hfrac_nn : 0 ≤ x / (Real.log x) ^ (1 - δ) := by positivity
  rw [hH_eq]
  calc (Hset.card : ℝ)
      ≤ (C_sf * C_L * W + 2 * C_sf * C_sieve / y ^ ((1 : ℝ) / 10)) *
          (x / (Real.log x) ^ (1 - δ)) +
        (16 * C_sieve / y ^ ((1 : ℝ) / 40)) * (x / (Real.log x) ^ (1 - δ)) +
        (128 / y ^ ((1 : ℝ) / 40)) * (x / (Real.log x) ^ (1 - δ)) := by linarith
    _ = (C_sf * C_L * W + 2 * C_sf * C_sieve * (1 / y ^ ((1 : ℝ) / 10)) +
          (16 * C_sieve + 128) * (1 / y ^ ((1 : ℝ) / 40))) * (x / (Real.log x) ^ (1 - δ)) := by
        ring
    _ ≤ (C_sf * C_L * W + 2 * C_sf * C_sieve * W + (16 * C_sieve + 128) * W) *
          (x / (Real.log x) ^ (1 - δ)) := by
        refine mul_le_mul_of_nonneg_right ?_ hfrac_nn
        have h1 : 2 * C_sf * C_sieve * (1 / y ^ ((1 : ℝ) / 10)) ≤ 2 * C_sf * C_sieve * W :=
          mul_le_mul_of_nonneg_left h10_le_W (by positivity)
        have h2 : (16 * C_sieve + 128) * (1 / y ^ ((1 : ℝ) / 40)) ≤
            (16 * C_sieve + 128) * W :=
          mul_le_mul_of_nonneg_left hW_ge (by positivity)
        linarith
    _ = C * (x / (Real.log x) ^ (1 - δ)) * W := by simp only [C]; ring

/-- **Lemma 4.3**: there exist absolute constants `y₀ > exp (exp 1)` and
`C > 0` such that uniformly over all prime sets `Q` satisfying `HasPrimeDensity Q δ κ` and all
`y > y₀`, the weighted propinquity sum is bounded by
`(C / (log y)^(1 + δ)) ∑_{a ∈ P(2y) ∩ S_Q} L(a) / a`. -/
theorem exists_weighted_propinquity_sum_le :
    ∃ y₀ C : ℝ, Real.exp (Real.exp 1) < y₀ ∧ 0 < C ∧
      ∀ {Q : Set ℕ} {δ κ : ℝ}, HasPrimeDensity Q δ κ →
        ∀ {y : ℝ}, y₀ < y →
          ∑ a ∈ @Finset.filter ℕ (· ∈ restrictedInts Q) (Classical.decPred _)
              (smoothSquarefreeFinset (2 * y)),
            divisorPropinquity a /
              ((a : ℝ) *
                (Real.log (y ^ ((3 : ℝ) / 20) / (a : ℝ) + (a.maxPrimeFac : ℝ))) ^ (1 + δ)) ≤
          (C / (Real.log y) ^ (1 + δ)) *
            ∑ a ∈ @Finset.filter ℕ (· ∈ restrictedInts Q) (Classical.decPred _)
                (smoothSquarefreeFinset (2 * y)),
              divisorPropinquity a / (a : ℝ) := by
  classical
  obtain ⟨C₀, hC₀, hKouk⟩ := sum_smoothSquarefree_div_log_pow_le
    (Cf := 2) (h := 2) (ε := (3 : ℝ) / 20) two_pos (by norm_num) (by norm_num)
  let y₀ : ℝ := max (Real.exp (Real.exp 1) + 1) (Real.exp 160)
  have hy₀_gt : Real.exp (Real.exp 1) < y₀ := lt_of_lt_of_le (lt_add_one _) (le_max_left _ _)
  refine ⟨y₀, 16 * C₀, hy₀_gt, by positivity, fun {Q} {δ κ} hQ {y} hy ↦ ?_⟩
  have hexp160_le : Real.exp 160 ≤ y := (le_max_right _ _).trans hy.le
  have hlogy_ge : 160 ≤ Real.log y := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hexp160_le
  have hy_ge4 : 4 ≤ y := by linarith [Real.add_one_le_exp (160 : ℝ)]
  have hy0 : 0 < y := by linarith
  have hlogy_pos : 0 < Real.log y := by linarith
  let f : ℕ → ℝ := fun a ↦ if a ∈ restrictedInts Q then divisorPropinquity a else 0
  have hf_nn : ∀ n, 0 ≤ f n := fun n ↦ by
    dsimp only [f]; split_ifs
    · exact divisorPropinquity_nonneg n
    · exact le_rfl
  have hf_mul : ∀ a p : ℕ, p.Prime → Nat.Coprime a p → f (a * p) ≤ 2 * f a := by
    intro a p hp hcop
    dsimp only [f]
    split_ifs with h1 h2
    · calc divisorPropinquity (a * p)
          ≤ (p.divisors.card : ℝ) * divisorPropinquity a := divisorPropinquity_mul_le hcop
        _ = 2 * divisorPropinquity a := by
            rw [hp.divisors, Finset.card_pair hp.one_lt.ne]; norm_num
    · exact absurd (mem_restrictedInts_of_dvd (dvd_mul_right a p) h1) h2
    · exact mul_nonneg two_pos.le (divisorPropinquity_nonneg a)
    · norm_num
  have hmain := hKouk hf_nn hf_mul (by linarith : (3 / 2 : ℝ) ≤ y)
  have hrewrite : ∀ (g : ℕ → ℝ),
      ∑ a ∈ @Finset.filter ℕ (· ∈ restrictedInts Q) (Classical.decPred _)
          (smoothSquarefreeFinset (2 * y)), divisorPropinquity a / g a =
      ∑ a ∈ smoothSquarefreeFinset (2 * y), f a / g a := fun g ↦ by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    dsimp only [f]; by_cases h : a ∈ restrictedInts Q <;> simp only [h, ↓reduceIte, zero_div]
  rw [hrewrite, hrewrite]
  have hpointwise :
      ∑ a ∈ smoothSquarefreeFinset (2 * y),
        f a / ((a : ℝ) *
          (Real.log (y ^ ((3 : ℝ) / 20) / (a : ℝ) + (a.maxPrimeFac : ℝ))) ^ (1 + δ)) ≤
      (16 * (Real.log y) ^ 2 / (Real.log y) ^ (1 + δ)) *
        ∑ a ∈ smoothSquarefreeFinset (2 * y),
          f a / ((a : ℝ) *
            (Real.log ((a.maxPrimeFac : ℝ) +
              (2 * y) ^ ((3 : ℝ) / 20) / (a : ℝ))) ^ (2 : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a ha ↦ ?_
    have ha' := mem_smoothSquarefreeFinset_iff.mp ha
    have ha0 : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha'.1
    let U := y ^ ((3 : ℝ) / 20) / (a : ℝ) + (a.maxPrimeFac : ℝ)
    let V := (a.maxPrimeFac : ℝ) + (2 * y) ^ ((3 : ℝ) / 20) / (a : ℝ)
    have hU_ge4 : 4 ≤ U := by
      have h1 := log_y_div_40_le_max (by linarith) ha
      have h2 : max (y ^ ((3 : ℝ) / 20) / (a : ℝ)) (a.maxPrimeFac : ℝ) ≤ U :=
        max_le (by linarith [Nat.cast_nonneg (α := ℝ) a.maxPrimeFac])
          (by linarith [show (0 : ℝ) ≤ y ^ ((3 : ℝ) / 20) / (a : ℝ) by positivity])
      linarith
    have hUV : U ≤ V := by
      have h1 : y ^ ((3 : ℝ) / 20) ≤ (2 * y) ^ ((3 : ℝ) / 20) :=
        Real.rpow_le_rpow hy0.le (by linarith) (by norm_num)
      simp only [U, V]; linarith [div_le_div_of_nonneg_right h1 ha0.le]
    have hV_pos : 0 < V := by linarith
    have hV_le_2U : V ≤ 2 * U := by
      have h2pow : (2 : ℝ) ^ ((3 : ℝ) / 20) ≤ 2 := by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
            (by norm_num : ((3 : ℝ) / 20) ≤ 1)
      have h2y : (2 * y) ^ ((3 : ℝ) / 20) ≤ 2 * y ^ ((3 : ℝ) / 20) := by
        rw [Real.mul_rpow two_pos.le hy0.le]; exact mul_le_mul_of_nonneg_right h2pow (by positivity)
      have hdiv := (div_le_div_of_nonneg_right h2y ha0.le).trans_eq (mul_div_assoc _ _ _)
      simp only [U, V]; linarith [Nat.cast_nonneg (α := ℝ) a.maxPrimeFac]
    have hD1_pos : 0 < Real.log U := Real.log_pos (by linarith)
    have hD2_pos : 0 < Real.log V := Real.log_pos (by linarith)
    have hD2_le_2D1 : Real.log V ≤ 2 * Real.log U := by
      calc Real.log V ≤ Real.log (U ^ 2) := Real.log_le_log hV_pos (by nlinarith)
        _ = 2 * Real.log U := by rw [Real.log_pow]; norm_num
    have hD2_le_2logy : Real.log V ≤ 2 * Real.log y := by
      have hmp_le : (a.maxPrimeFac : ℝ) ≤ 2 * y := by
        by_cases ha1 : a ≤ 1
        · rw [le_antisymm ha1 ha'.1, Nat.maxPrimeFac_one]; norm_num; linarith
        · exact ha'.2.2 a.maxPrimeFac (Nat.mem_primeFactors.mpr
            ⟨Nat.prime_maxPrimeFac_of_one_lt (lt_of_not_ge ha1), Nat.maxPrimeFac_dvd,
              Nat.pos_iff_ne_zero.mp ha'.1⟩)
      have hpow_le : (2 * y) ^ ((3 : ℝ) / 20) / (a : ℝ) ≤ 2 * y := by
        calc (2 * y) ^ ((3 : ℝ) / 20) / (a : ℝ)
            ≤ (2 * y) ^ ((3 : ℝ) / 20) := div_le_self (by positivity) (Nat.one_le_cast.mpr ha'.1)
          _ ≤ (2 * y) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          _ = 2 * y := Real.rpow_one _
      calc Real.log V ≤ Real.log (y ^ 2) := Real.log_le_log hV_pos (by simp only [V]; nlinarith)
        _ = 2 * Real.log y := by rw [Real.log_pow]; norm_num
    have hinv_step1 : 1 / (Real.log U) ^ (1 + δ) ≤ 4 / (Real.log V) ^ (1 + δ) := by
      rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hD1_pos _) (Real.rpow_pos_of_pos hD2_pos _)]
      have h1 := Real.rpow_le_rpow hD2_pos.le hD2_le_2D1 (by linarith [hQ.2.1] : 0 ≤ 1 + δ)
      rw [Real.mul_rpow two_pos.le hD1_pos.le] at h1
      have h2 : (2 : ℝ) ^ (1 + δ) ≤ 4 :=
        (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith [hQ.2.2.1] : 1 + δ ≤ 2)).trans_eq
          (by norm_num)
      nlinarith [Real.rpow_nonneg hD1_pos.le (1 + δ)]
    have hinv_step2 : 1 / (Real.log V) ^ (1 + δ) ≤
        (4 * (Real.log y) ^ 2 / (Real.log y) ^ (1 + δ)) * (1 / (Real.log V) ^ (2 : ℝ)) := by
      have hpow_le := Real.rpow_le_rpow_of_exponent_le ((one_le_div hD2_pos).mpr hD2_le_2logy)
        (by linarith [hQ.2.2.1] : 1 + δ ≤ 2)
      rw [Real.div_rpow (by positivity) hD2_pos.le,
        Real.div_rpow (by positivity) hD2_pos.le] at hpow_le
      have h2logy : (Real.log y) ^ (1 + δ) ≤ (2 * Real.log y) ^ (1 + δ) :=
        Real.rpow_le_rpow hlogy_pos.le (by linarith) (by linarith [hQ.2.1])
      calc 1 / (Real.log V) ^ (1 + δ)
          = ((2 * Real.log y) ^ (1 + δ) / (Real.log V) ^ (1 + δ)) /
              (2 * Real.log y) ^ (1 + δ) := by
            field_simp [(Real.rpow_pos_of_pos (by positivity : 0 < 2 * Real.log y) _).ne']
        _ ≤ ((2 * Real.log y) ^ (2 : ℝ) / (Real.log V) ^ (2 : ℝ)) / (Real.log y) ^ (1 + δ) := by
            gcongr
        _ = (4 * (Real.log y) ^ 2 / (Real.log y) ^ (1 + δ)) * (1 / (Real.log V) ^ (2 : ℝ)) := by
            rw [Real.rpow_two (2 * Real.log y)]; ring
    have hinv_comb : 1 / (Real.log U) ^ (1 + δ) ≤
        (16 * (Real.log y) ^ 2 / (Real.log y) ^ (1 + δ)) * (1 / (Real.log V) ^ (2 : ℝ)) := by
      have h0 : 1 / (Real.log U) ^ (1 + δ) ≤ 4 * (1 / (Real.log V) ^ (1 + δ)) :=
        hinv_step1.trans_eq (by ring)
      have h1 : 4 * (1 / (Real.log V) ^ (1 + δ)) ≤
          4 * ((4 * (Real.log y) ^ 2 / (Real.log y) ^ (1 + δ)) * (1 / (Real.log V) ^ (2 : ℝ))) :=
        mul_le_mul_of_nonneg_left hinv_step2 (by norm_num)
      exact (h0.trans h1).trans_eq (by ring)
    calc f a / ((a : ℝ) * (Real.log U) ^ (1 + δ))
        = (f a / (a : ℝ)) * (1 / (Real.log U) ^ (1 + δ)) := by ring
      _ ≤ (f a / (a : ℝ)) *
            ((16 * (Real.log y) ^ 2 / (Real.log y) ^ (1 + δ)) * (1 / (Real.log V) ^ (2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hinv_comb (div_nonneg (hf_nn a) ha0.le)
      _ = (16 * (Real.log y) ^ 2 / (Real.log y) ^ (1 + δ)) *
            (f a / ((a : ℝ) * (Real.log V) ^ (2 : ℝ))) := by ring
  calc ∑ a ∈ smoothSquarefreeFinset (2 * y),
        f a / ((a : ℝ) *
          (Real.log (y ^ ((3 : ℝ) / 20) / (a : ℝ) + (a.maxPrimeFac : ℝ))) ^ (1 + δ))
      ≤ (16 * (Real.log y) ^ 2 / (Real.log y) ^ (1 + δ)) *
          ((C₀ / (Real.log y) ^ (2 : ℝ)) * ∑ a ∈ smoothSquarefreeFinset (2 * y), f a / (a : ℝ)) :=
        hpointwise.trans (mul_le_mul_of_nonneg_left hmain (by positivity))
    _ = ((16 * C₀) / (Real.log y) ^ (1 + δ)) *
          ∑ a ∈ smoothSquarefreeFinset (2 * y), f a / (a : ℝ) := by
        rw [Real.rpow_two (Real.log y)]
        field_simp [hlogy_pos.ne']

/-- **Equation (4.1)**: upper bound on `H_Q(x, y, 2y)` in terms of the
unweighted divisor propinquity sum `∑_{a ∈ P(2y) ∩ S_Q} L(a) / a`. -/
theorem exists_divisorCountIn_upper_propinquity {c κ : ℝ}
    (hc0 : 0 < c) (hc1 : c ≤ 1 / 10) (hκ : 2 ≤ κ) :
    ∃ y₀ C : ℝ, Real.exp (Real.exp 1) < y₀ ∧ 0 < C ∧
      ∀ {Q : Set ℕ} {δ : ℝ}, HasPrimeDensity Q δ κ → c ≤ δ →
        ∀ {x y : ℝ}, y₀ < y → y ≤ Real.sqrt x →
          (divisorCountIn Q x y (2 * y) : ℝ) ≤
            C * (x / ((Real.log x) ^ (1 - δ) * (Real.log y) ^ (1 + δ))) *
              ∑ a ∈ @Finset.filter ℕ (· ∈ restrictedInts Q) (Classical.decPred _)
                  (smoothSquarefreeFinset (2 * y)),
                divisorPropinquity a / (a : ℝ) := by
  obtain ⟨y₁, C₁, hy₁, hC₁, hlem42⟩ := exists_divisorCountIn_upper_weighted hc0 hc1 hκ
  obtain ⟨y₂, C₂, _, hC₂, hlem43⟩ := exists_weighted_propinquity_sum_le
  refine ⟨max y₁ y₂, C₁ * C₂, hy₁.trans_le (le_max_left _ _), mul_pos hC₁ hC₂,
    fun {Q} {δ} hQ hcδ {x y} hy hy_sq ↦ ?_⟩
  have hy_gt1 : y₁ < y := (le_max_left _ _).trans_lt hy
  have hy_gt2 : y₂ < y := (le_max_right _ _).trans_lt hy
  have hy0 : 0 < y := lt_trans (Real.exp_pos _) (hy₁.trans hy_gt1)
  have hx_ge : y ^ 2 ≤ x := sq_le_of_le_sqrt hy0 hy_sq
  have hy1 : 1 ≤ y := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)])
    ((Real.add_one_le_exp (Real.exp 1)).trans (hy₁.trans hy_gt1).le)
  have hx0 : 0 ≤ x := by nlinarith
  have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg (by nlinarith)
  calc (divisorCountIn Q x y (2 * y) : ℝ)
      ≤ C₁ * (x / (Real.log x) ^ (1 - δ)) *
          ∑ a ∈ @Finset.filter ℕ (· ∈ restrictedInts Q) (Classical.decPred _)
              (smoothSquarefreeFinset (2 * y)),
            divisorPropinquity a /
              ((a : ℝ) *
                (Real.log (y ^ ((3 : ℝ) / 20) / (a : ℝ) + (a.maxPrimeFac : ℝ))) ^ (1 + δ)) :=
        hlem42 hQ hcδ hy_gt1 hy_sq
    _ ≤ C₁ * (x / (Real.log x) ^ (1 - δ)) *
          ((C₂ / (Real.log y) ^ (1 + δ)) *
            ∑ a ∈ @Finset.filter ℕ (· ∈ restrictedInts Q) (Classical.decPred _)
                (smoothSquarefreeFinset (2 * y)),
              divisorPropinquity a / (a : ℝ)) :=
        mul_le_mul_of_nonneg_left (hlem43 hQ hy_gt2) (by positivity)
    _ = (C₁ * C₂) * (x / ((Real.log x) ^ (1 - δ) * (Real.log y) ^ (1 + δ))) *
          ∑ a ∈ @Finset.filter ℕ (· ∈ restrictedInts Q) (Classical.decPred _)
              (smoothSquarefreeFinset (2 * y)),
            divisorPropinquity a / (a : ℝ) := by ring

end Papers.arxiv_2603_19212
