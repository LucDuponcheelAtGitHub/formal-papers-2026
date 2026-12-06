module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qijun Gu, Minh Quang Nguyên, "An explicit
   power-saving bound for Sárközy's Theorem on shifted primes, assuming GRH",
   arXiv:2609.14471v4, https://arxiv.org/abs/2609.14471. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import PaperLib.NumberTheory.Sieve.SelbergMultiplicative
public import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient
public import Papers.arxiv_2609_14471.Defs

import PaperLib.NumberTheory.Analytic.FareyArcs.Basic
import Mathlib.Data.Nat.Squarefree
import Papers.arxiv_2609_14471.Appendix

/-!
# Section 4 Minor Arc Bound for $\widehat{gw}$ (`arXiv:2609.14471v4`)

This module formalizes Section 4 and Proposition 2.2 of
Qijun Gu and Minh Quang Nguyễn's conditional power-saving bound for Sárközy's theorem on shifted
primes (`arXiv:2609.14471v4`, `conditional_paper_v4.tex`, lines 234–239 and 601–668) under
standard Lean axioms:

- An $L^\infty$ bound `abs_sieveLambda_le` for Heath-Brown's sieve weights $\lambda_X(d)$, proved
  from Euler's product `Nat.div_totient_eq_prod_primeFactors`, Mertens's prime reciprocal bound
  `Nat.sum_primesLE_inv_le`, and the harmonic bound `Nat.sum_Icc_inv_le_log_add_one`.
- Bounds for `Nat.tauThree` and the restricted $3$-fold divisor function `tauThreePrime`, bounded
  by $\tau(d)^2$ and $C_{\varepsilon/2}^2 d^\varepsilon$ via
  `Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow`.
- A shifted-progression Fejér exponential sum bound `norm_sum_Icc_fejerWeight_modEq_le` via
  Abel summation and `CircleMethod.norm_sum_Ioc_stdExp_le_expSumCap`.
- Proposition 2.2 (`minorArc_proofG_fejerWeight_bound` and
  `minorArc_proofG_fejerWeight_bound_of_scale`), combining the $n = 1$ boundary estimate, the CRT
  congruence decomposition on $2 \le n \le N$ via `crtTripleSet` and `crtLcmSol_spec`,
  Dirichlet approximation `exists_rat_approx_of_mem_minorArcs_real`, and the repaired divisor
  minimum sum bound `sum_min_repaired`.
-/

@[expose] public section

namespace Papers.arxiv_2609_14471

open scoped BigOperators

/-! ### Uniform $L^\infty$ bound on Heath-Brown's sieve weights $\lambda_X$ -/

/-- Upper bound $d / \varphi(d) \le e^{12}(1 + \log d)^2$ for every positive integer $d \ge 1$,
obtained from Euler's prime-factor product and Mertens's prime reciprocal estimate. -/
theorem div_totient_le_exp_log {d : ℕ} (hd : 1 ≤ d) :
    (d : ℝ) / (d.totient : ℝ) ≤ Real.exp 12 * (1 + Real.log (d : ℝ)) ^ 2 := by
  rcases eq_or_lt_of_le hd with rfl | hd2
  · simp only [Nat.cast_one, Nat.totient_one, div_one, Real.log_one, add_zero, one_pow, mul_one]
    exact Real.one_le_exp (by norm_num)
  · have hd0 : d ≠ 0 := by omega
    rw [Nat.div_totient_eq_prod_primeFactors hd0]
    have hprod : ∏ p ∈ d.primeFactors, (p : ℝ) / ((p : ℝ) - 1) ≤
        ∏ p ∈ d.primeFactors, Real.exp (2 * (p : ℝ)⁻¹) := by
      refine Finset.prod_le_prod₀ (fun p hp ↦ ?_) (fun p hp ↦ ?_)
      · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
        have hp1 : 0 < (p : ℝ) - 1 := by linarith
        positivity
      · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
        have hp_pos : (0 : ℝ) < p := by linarith
        have hp1 : 0 < (p : ℝ) - 1 := by linarith
        have hsplit : (p : ℝ) / ((p : ℝ) - 1) = 1 / ((p : ℝ) - 1) + 1 := by
          field_simp [hp1.ne']; ring
        rw [hsplit]
        refine (Real.add_one_le_exp (1 / ((p : ℝ) - 1))).trans (Real.exp_le_exp.mpr ?_)
        rw [inv_eq_one_div, mul_one_div, div_le_div_iff₀ hp1 hp_pos]
        linarith
    have hexp_prod : ∏ p ∈ d.primeFactors, Real.exp (2 * (p : ℝ)⁻¹) =
        Real.exp (2 * ∑ p ∈ d.primeFactors, (p : ℝ)⁻¹) := by
      rw [← Real.exp_sum, Finset.mul_sum]
    have hsub : d.primeFactors ⊆ Nat.primesLE d := by
      intro p hp
      rw [Nat.mem_primesLE]
      exact ⟨Nat.le_of_dvd hd (Nat.dvd_of_mem_primeFactors hp), Nat.prime_of_mem_primeFactors hp⟩
    have hsum_le : ∑ p ∈ d.primeFactors, (p : ℝ)⁻¹ ≤ ∑ p ∈ Nat.primesLE d, (p : ℝ)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    have hmert := Nat.sum_primesLE_inv_le (by omega : 2 ≤ d)
    have hlogd_pos : 0 < Real.log (d : ℝ) := Real.log_pos (by exact_mod_cast hd2)
    have hloglog : Real.log (Real.log (d : ℝ)) ≤ Real.log (1 + Real.log (d : ℝ)) :=
      Real.log_le_log hlogd_pos (by linarith)
    have harg : 2 * ∑ p ∈ d.primeFactors, (p : ℝ)⁻¹ ≤ 12 + 2 * Real.log (1 + Real.log (d : ℝ)) := by
      linarith
    have h1log_pos : 0 < 1 + Real.log (d : ℝ) := by linarith
    have hexp_eq : Real.exp (12 + 2 * Real.log (1 + Real.log (d : ℝ))) =
        Real.exp 12 * (1 + Real.log (d : ℝ)) ^ 2 := by
      rw [Real.exp_add, show (2 : ℝ) * Real.log (1 + Real.log (d : ℝ)) =
          ((2 : ℕ) : ℝ) * Real.log (1 + Real.log (d : ℝ)) by norm_num,
        ← Real.log_pow, Real.exp_log (pow_pos h1log_pos 2)]
    exact (hprod.trans_eq hexp_prod).trans ((Real.exp_le_exp.mpr harg).trans_eq hexp_eq)

/-- Logarithmic bound on the totient-reciprocal squarefree sum: for every $Y \ge 1$,
$\sum_{1 \le \ell \le Y} \frac{\mu(\ell)^2}{\varphi(\ell)} \le e^{12}(1 + \log Y)^3$. -/
theorem sum_moebius_sq_div_totient_le {Y : ℝ} (hY : 1 ≤ Y) :
    ∑ ℓ ∈ Finset.Icc 1 ⌊Y⌋₊, (ArithmeticFunction.moebius ℓ : ℝ) ^ 2 / (ℓ.totient : ℝ) ≤
      Real.exp 12 * (1 + Real.log Y) ^ 3 := by
  have hM1 : 1 ≤ ⌊Y⌋₊ := Nat.floor_pos.mpr hY
  have hMY : (⌊Y⌋₊ : ℝ) ≤ Y := Nat.floor_le (by linarith)
  have hlogY_nn : 0 ≤ Real.log Y := Real.log_nonneg hY
  have hterm : ∀ ℓ ∈ Finset.Icc 1 ⌊Y⌋₊,
      (ArithmeticFunction.moebius ℓ : ℝ) ^ 2 / (ℓ.totient : ℝ) ≤
        Real.exp 12 * (1 + Real.log Y) ^ 2 * (ℓ : ℝ)⁻¹ := by
    intro ℓ hℓ
    have hℓ_mem := Finset.mem_Icc.mp hℓ
    have hℓ_pos : (0 : ℝ) < ℓ := Nat.cast_pos.mpr hℓ_mem.1
    have htot_pos : (0 : ℝ) < ℓ.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hℓ_mem.1)
    have hℓ_le_Y : (ℓ : ℝ) ≤ Y := (Nat.cast_le.mpr hℓ_mem.2).trans hMY
    have hmu : (ArithmeticFunction.moebius ℓ : ℝ) ^ 2 ≤ 1 := by
      rcases ArithmeticFunction.moebius_eq_or ℓ with h | h | h <;> simp [h]
    have hlog_le : 1 + Real.log (ℓ : ℝ) ≤ 1 + Real.log Y := by
      linarith [Real.log_le_log hℓ_pos hℓ_le_Y]
    have hlog_nn : 0 ≤ 1 + Real.log (ℓ : ℝ) := add_nonneg zero_le_one (Real.log_natCast_nonneg ℓ)
    have hdiv_tot : (ℓ : ℝ) / (ℓ.totient : ℝ) ≤ Real.exp 12 * (1 + Real.log Y) ^ 2 :=
      (div_totient_le_exp_log hℓ_mem.1).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog_nn hlog_le 2) (Real.exp_pos 12).le)
    calc
      (ArithmeticFunction.moebius ℓ : ℝ) ^ 2 / (ℓ.totient : ℝ)
        ≤ 1 / (ℓ.totient : ℝ) := div_le_div_of_nonneg_right hmu htot_pos.le
      _ = ((ℓ : ℝ) / (ℓ.totient : ℝ)) * (ℓ : ℝ)⁻¹ := by field_simp [hℓ_pos.ne', htot_pos.ne']
      _ ≤ (Real.exp 12 * (1 + Real.log Y) ^ 2) * (ℓ : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right hdiv_tot (by positivity)
  have hlog_M : Real.log (⌊Y⌋₊ : ℝ) + 1 ≤ 1 + Real.log Y := by
    have hM_pos : (0 : ℝ) < ⌊Y⌋₊ := Nat.cast_pos.mpr hM1
    linarith [Real.log_le_log hM_pos hMY]
  calc
    ∑ ℓ ∈ Finset.Icc 1 ⌊Y⌋₊, (ArithmeticFunction.moebius ℓ : ℝ) ^ 2 / (ℓ.totient : ℝ)
      ≤ ∑ ℓ ∈ Finset.Icc 1 ⌊Y⌋₊, Real.exp 12 * (1 + Real.log Y) ^ 2 * (ℓ : ℝ)⁻¹ :=
        Finset.sum_le_sum hterm
    _ = Real.exp 12 * (1 + Real.log Y) ^ 2 * ∑ ℓ ∈ Finset.Icc 1 ⌊Y⌋₊, (ℓ : ℝ)⁻¹ := by
        rw [← Finset.mul_sum]
    _ ≤ Real.exp 12 * (1 + Real.log Y) ^ 2 * (Real.log (⌊Y⌋₊ : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (Nat.sum_Icc_inv_le_log_add_one hM1) (by positivity)
    _ ≤ Real.exp 12 * (1 + Real.log Y) ^ 2 * (1 + Real.log Y) :=
        mul_le_mul_of_nonneg_left hlog_M (by positivity)
    _ = Real.exp 12 * (1 + Real.log Y) ^ 3 := by ring

/-- Uniform $L^\infty$ bound on Heath-Brown's sieve weights: for every $X \ge 1$ and
$d \in \mathbb{N}$, $|\lambda_X(d)| \le e^{24}(1 + \log X)^5$. -/
theorem abs_sieveLambda_le {X : ℝ} (hX : 1 ≤ X) (d : ℕ) :
    |sieveLambda X d| ≤ Real.exp 24 * (1 + Real.log X) ^ 5 := by
  have hlogX_nn : 0 ≤ Real.log X := Real.log_nonneg hX
  by_cases h0 : sieveLambda X d = 0
  · rw [h0, abs_zero]; positivity
  · obtain ⟨hd1, hdX, _⟩ := sieveLambda_support h0
    have hd0 : d ≠ 0 := by omega
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
    have hd_le_X : (d : ℝ) ≤ X := (Nat.cast_le.mpr hdX).trans (Nat.floor_le (by linarith))
    have hXd1 : 1 ≤ X / d := (one_le_div hd_pos).mpr hd_le_X
    have hsum_nn : 0 ≤ ∑ ℓ ∈ (Finset.Icc 1 ⌊X⌋₊).filter (d ∣ ·),
        (ArithmeticFunction.moebius ℓ : ℝ) ^ 2 / (ℓ.totient : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    have hmu_le : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
      rcases ArithmeticFunction.moebius_eq_or d with h | h | h <;> simp [h]
    have hfilt_eq : (Finset.Icc 1 ⌊X⌋₊).filter (d ∣ ·) =
        (Finset.Icc 1 (⌊X⌋₊ / d)).image (d * ·) := by
      ext ℓ
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
      constructor
      · rintro ⟨⟨hℓ1, hℓX⟩, ⟨m, rfl⟩⟩
        have hm1 : 1 ≤ m := by
          rcases eq_or_ne m 0 with rfl | hm0
          · simp at hℓ1
          · omega
        exact ⟨m, ⟨hm1, (Nat.le_div_iff_mul_le hd1).mpr (mul_comm d m ▸ hℓX)⟩, rfl⟩
      · rintro ⟨m, ⟨hm1, hmX⟩, rfl⟩
        exact ⟨⟨Nat.mul_pos hd1 hm1, mul_comm d m ▸ (Nat.le_div_iff_mul_le hd1).mp hmX⟩,
          dvd_mul_right d m⟩
    have hdiv_le : ⌊X⌋₊ / d ≤ ⌊X / d⌋₊ := by
      refine Nat.le_floor ((le_div_iff₀' hd_pos).mpr ?_)
      have hnat : ((d * (⌊X⌋₊ / d) : ℕ) : ℝ) ≤ (⌊X⌋₊ : ℝ) :=
        Nat.cast_le.mpr (Nat.mul_div_le ⌊X⌋₊ d)
      push_cast at hnat
      exact hnat.trans (Nat.floor_le (by linarith))
    have hterm_le : ∀ m : ℕ,
        (ArithmeticFunction.moebius (d * m) : ℝ) ^ 2 / ((d * m).totient : ℝ) ≤
          (d.totient : ℝ)⁻¹ * ((ArithmeticFunction.moebius m : ℝ) ^ 2 / (m.totient : ℝ)) := by
      intro m
      by_cases hsq : Squarefree (d * m)
      · have hcop : d.Coprime m := Nat.coprime_of_squarefree_mul hsq
        have hmu_dm : (ArithmeticFunction.moebius (d * m) : ℝ) ^ 2 = 1 := by
          exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hsq
        have hmu_m : (ArithmeticFunction.moebius m : ℝ) ^ 2 = 1 := by
          exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hsq.of_mul_right
        rw [Nat.totient_mul hcop, Nat.cast_mul, hmu_dm, hmu_m]
        ring_nf; rfl
      · have hmu0 : ArithmeticFunction.moebius (d * m) = 0 :=
          ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq
        simp only [hmu0, Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          zero_div]
        positivity
    have habs_le : |sieveLambda X d| ≤ ((d : ℝ) / (d.totient : ℝ)) *
        ∑ m ∈ Finset.Icc 1 ⌊X / d⌋₊,
          (ArithmeticFunction.moebius m : ℝ) ^ 2 / (m.totient : ℝ) := by
      rw [sieveLambda_eq_mu_mul_sum_sq, ite_eq_right_iff.mpr (fun h ↦ False.elim (hd0 h)),
        abs_mul, abs_mul, abs_of_nonneg hd_pos.le, abs_of_nonneg hsum_nn]
      calc
        (d : ℝ) * |(ArithmeticFunction.moebius d : ℝ)| *
            ∑ ℓ ∈ (Finset.Icc 1 ⌊X⌋₊).filter (d ∣ ·),
              (ArithmeticFunction.moebius ℓ : ℝ) ^ 2 / (ℓ.totient : ℝ)
          ≤ (d : ℝ) * 1 * ∑ m ∈ Finset.Icc 1 (⌊X⌋₊ / d),
              (ArithmeticFunction.moebius (d * m) : ℝ) ^ 2 / ((d * m).totient : ℝ) := by
            gcongr
            rw [hfilt_eq, Finset.sum_image (fun _ _ _ _ h ↦ mul_left_cancel₀ hd0 h)]
        _ ≤ (d : ℝ) * ∑ m ∈ Finset.Icc 1 (⌊X⌋₊ / d),
              (d.totient : ℝ)⁻¹ * ((ArithmeticFunction.moebius m : ℝ) ^ 2 / (m.totient : ℝ)) := by
            rw [mul_one]
            exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ hterm_le m) hd_pos.le
        _ = ((d : ℝ) / (d.totient : ℝ)) * ∑ m ∈ Finset.Icc 1 (⌊X⌋₊ / d),
              (ArithmeticFunction.moebius m : ℝ) ^ 2 / (m.totient : ℝ) := by
            rw [← Finset.mul_sum]; ring
        _ ≤ ((d : ℝ) / (d.totient : ℝ)) * ∑ m ∈ Finset.Icc 1 ⌊X / d⌋₊,
              (ArithmeticFunction.moebius m : ℝ) ^ 2 / (m.totient : ℝ) := by gcongr
    have hlog_d : 1 + Real.log (d : ℝ) ≤ 1 + Real.log X := by
      linarith [Real.log_le_log hd_pos hd_le_X]
    have hXd_le_X : X / d ≤ X := div_le_self (by linarith) (by exact_mod_cast hd1)
    have hlog_Xd : 1 + Real.log (X / d) ≤ 1 + Real.log X := by
      linarith [Real.log_le_log (by linarith : 0 < X / d) hXd_le_X]
    have hlog_Xd_nn : 0 ≤ 1 + Real.log (X / d) := add_nonneg zero_le_one (Real.log_nonneg hXd1)
    have hpow2 : (1 + Real.log (d : ℝ)) ^ 2 ≤ (1 + Real.log X) ^ 2 :=
      pow_le_pow_left₀ (add_nonneg zero_le_one (Real.log_natCast_nonneg d)) hlog_d 2
    have hpow3 : (1 + Real.log (X / d)) ^ 3 ≤ (1 + Real.log X) ^ 3 :=
      pow_le_pow_left₀ hlog_Xd_nn hlog_Xd 3
    calc
      |sieveLambda X d|
        ≤ ((d : ℝ) / (d.totient : ℝ)) * ∑ m ∈ Finset.Icc 1 ⌊X / d⌋₊,
            (ArithmeticFunction.moebius m : ℝ) ^ 2 / (m.totient : ℝ) := habs_le
      _ ≤ (Real.exp 12 * (1 + Real.log (d : ℝ)) ^ 2) *
            (Real.exp 12 * (1 + Real.log (X / d)) ^ 3) :=
          mul_le_mul (div_totient_le_exp_log hd1) (sum_moebius_sq_div_totient_le hXd1)
            (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
      _ ≤ (Real.exp 12 * (1 + Real.log X) ^ 2) * (Real.exp 12 * (1 + Real.log X) ^ 3) := by
          gcongr
      _ = Real.exp 24 * (1 + Real.log X) ^ 5 := by
          rw [show (Real.exp 12 * (1 + Real.log X) ^ 2) * (Real.exp 12 * (1 + Real.log X) ^ 3) =
              (Real.exp 12 * Real.exp 12) * (1 + Real.log X) ^ 5 by ring, ← Real.exp_add]
          norm_num

/-! ### Divisor counts $\tau_3(d)$ and $\tau'_3(d)$ -/

private lemma nat_tauThree_le_card_divisors_sq (d : ℕ) : Nat.tauThree d ≤ d.divisors.card ^ 2 := by
  rw [Nat.tauThree_eq_sum_divisors_card]
  calc
    ∑ a ∈ d.divisors, a.divisors.card
      ≤ ∑ _a ∈ d.divisors, d.divisors.card := Finset.sum_le_sum fun a ha ↦
          Finset.card_le_card (Nat.divisors_subset_of_dvd (Nat.mem_divisors.mp ha).2
            (Nat.dvd_of_mem_divisors ha))
    _ = d.divisors.card ^ 2 := by rw [Finset.sum_const, smul_eq_mul, sq]

private lemma nat_tauThree_le_rpow {ε : ℝ} (hε : 0 < ε) (d : ℕ) :
    (Nat.tauThree d : ℝ) ≤ (Nat.divisorRpowBoundConst (ε / 2)) ^ 2 * (d : ℝ) ^ ε := by
  have h1 : (Nat.tauThree d : ℝ) ≤ (d.divisors.card : ℝ) ^ 2 := by
    exact_mod_cast nat_tauThree_le_card_divisors_sq d
  have h2 := Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow (half_pos hε) d
  have h3 : (d.divisors.card : ℝ) ^ 2 ≤
      (Nat.divisorRpowBoundConst (ε / 2) * (d : ℝ) ^ (ε / 2)) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) h2 2
  have hrpow : ((d : ℝ) ^ (ε / 2)) ^ 2 = (d : ℝ) ^ ε := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg d)]
    congr 1; norm_num
  exact h1.trans (h3.trans_eq (by rw [mul_pow, hrpow]))

/-- Pointwise domination $\rho_T(d) \le \tau_3(d)$ for all $T \in \mathbb{R}$ and
$d \in \mathbb{N}$. -/
theorem tripleDivisorRho_le_tauThree (T : ℝ) (d : ℕ) :
    tripleDivisorRho T d ≤ Nat.tauThree d := by
  by_cases hd0 : d = 0
  · subst hd0; simp
  · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
    rw [tripleDivisorRho_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (hd0 h)),
      Nat.tauThree_eq_card_triples hd_pos]
    refine Finset.card_le_card_of_injOn (fun p ↦ p) (fun p hp ↦ ?_)
      (fun _ _ _ _ heq ↦ heq)
    rw [Finset.mem_coe, Finset.mem_filter] at hp ⊢
    exact ⟨Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr
        ⟨⟨p.2.1 * p.2.2, by rw [← hp.2]; ring⟩, hd0⟩,
      Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr
          ⟨⟨p.1 * p.2.2, by rw [← hp.2]; ring⟩, hd0⟩,
        Nat.mem_divisors.mpr ⟨⟨p.1 * p.2.1, by rw [← hp.2]; ring⟩, hd0⟩⟩⟩, hp.2⟩

/-- Sub-polynomial bound on $\rho_T(d)$ for every $\varepsilon > 0$. -/
theorem tripleDivisorRho_le_rpow {ε : ℝ} (hε : 0 < ε) (T : ℝ) (d : ℕ) :
    (tripleDivisorRho T d : ℝ) ≤ (Nat.divisorRpowBoundConst (ε / 2)) ^ 2 * (d : ℝ) ^ ε :=
  (by exact_mod_cast tripleDivisorRho_le_tauThree T d :
    (tripleDivisorRho T d : ℝ) ≤ Nat.tauThree d).trans (nat_tauThree_le_rpow hε d)

/-- Restricted $3$-fold divisor count
$\tau'_3(d) = \#\{(d_1, d_2, d_3) \in \mathcal{G} : d_1 d_2 d_3 = d\}$. -/
noncomputable def tauThreePrime (R Q T : ℝ) (d : ℕ) : ℕ :=
  ((crtTripleSet R Q T).filter (fun p ↦ p.1 * p.2.1 * p.2.2 = d)).card

/-- Definitional expansion of `tauThreePrime`. -/
theorem tauThreePrime_def (R Q T : ℝ) (d : ℕ) :
    tauThreePrime R Q T d = ((crtTripleSet R Q T).filter (fun p ↦ p.1 * p.2.1 * p.2.2 = d)).card :=
  rfl

@[simp, grind =]
theorem tauThreePrime_zero (R Q T : ℝ) : tauThreePrime R Q T 0 = 0 := by
  rw [tauThreePrime_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro p hp
  rw [Finset.mem_filter, mem_crtTripleSet_iff] at hp
  have hpos : 0 < p.1 * p.2.1 * p.2.2 := Nat.mul_pos (Nat.mul_pos hp.1.1 hp.1.2.2.1) hp.1.2.2.2.2.1
  omega

/-- Pointwise domination $\tau'_3(d) \le \tau_3(d)$. -/
theorem tauThreePrime_le_tauThree (R Q T : ℝ) (d : ℕ) :
    tauThreePrime R Q T d ≤ Nat.tauThree d := by
  by_cases hd0 : d = 0
  · subst hd0; simp
  · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
    rw [tauThreePrime_def, Nat.tauThree_eq_card_triples hd_pos]
    refine Finset.card_le_card_of_injOn (fun p ↦ p) (fun p hp ↦ ?_)
      (fun _ _ _ _ heq ↦ heq)
    rw [Finset.mem_coe, Finset.mem_filter] at hp ⊢
    exact ⟨Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr
        ⟨⟨p.2.1 * p.2.2, by rw [← hp.2]; ring⟩, hd0⟩,
      Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr
          ⟨⟨p.1 * p.2.2, by rw [← hp.2]; ring⟩, hd0⟩,
        Nat.mem_divisors.mpr ⟨⟨p.1 * p.2.1, by rw [← hp.2]; ring⟩, hd0⟩⟩⟩, hp.2⟩

/-- Sub-polynomial bound on $\tau'_3(d)$ for every $\varepsilon > 0$. -/
theorem tauThreePrime_le_rpow {ε : ℝ} (hε : 0 < ε) (R Q T : ℝ) (d : ℕ) :
    (tauThreePrime R Q T d : ℝ) ≤ (Nat.divisorRpowBoundConst (ε / 2)) ^ 2 * (d : ℝ) ^ ε :=
  (by exact_mod_cast tauThreePrime_le_tauThree R Q T d :
    (tauThreePrime R Q T d : ℝ) ≤ Nat.tauThree d).trans (nat_tauThree_le_rpow hε d)

/-! ### Shifted-progression Fejér exponential sum bound -/

private lemma expSumCap_add_one_le (Y β : ℝ) :
    Real.expSumCap (Y + 1) β ≤ Real.expSumCap Y β + 1 := by
  by_cases h0 : Real.distInt β = 0
  · simp [Real.expSumCap_of_distInt_eq_zero h0]
  · have hpos : 0 < Real.distInt β := lt_of_le_of_ne (Real.distInt_nonneg β) (Ne.symm h0)
    rw [Real.expSumCap_of_distInt_pos hpos, Real.expSumCap_of_distInt_pos hpos]
    rcases le_total Y (Real.distInt β)⁻¹ with h | h
    · rw [min_eq_left h]; exact min_le_left _ _
    · rw [min_eq_right h]; exact (min_le_right _ _).trans (by linarith)

private lemma sum_Icc_sub_succ (a : ℕ → ℝ) (k K : ℕ) (hkK : k ≤ K) :
    ∑ j ∈ Finset.Icc k K, (a j - a (j + 1)) = a k - a (K + 1) := by
  induction K, hkK using Nat.le_induction with
  | base => simp
  | succ K hkK ih =>
    have hIcc : Finset.Icc k (K + 1) = insert (K + 1) (Finset.Icc k K) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih]
    ring

/-- Shifted-progression Fejér exponential sum bound via Abel summation: for $N \ge 1$,
$d \ge 1$, $r < d$, and $\alpha \in \mathbb{R}$,
$\bigl\|\sum_{\substack{2 \le n \le N \\ n \equiv r \pmod d}} w(n)\,e(n\alpha)\bigr\|
\le \kappa(N/d, d\alpha) + 1$. -/
theorem norm_sum_Icc_fejerWeight_modEq_le {N d r : ℕ} (hN : 1 ≤ N) (hd : 1 ≤ d) (hr : r < d)
    (α : ℝ) :
    ‖∑ n ∈ (Finset.Icc 2 (N : ℤ)).filter (fun n ↦ n ≡ (r : ℤ) [ZMOD d]),
        (fejerWeight N n : ℂ) * CircleMethod.stdExp (n * α)‖ ≤
      Real.expSumCap ((N : ℝ) / d) ((d : ℝ) * α) + 1 := by
  let Snat : Finset ℕ := (Finset.range (N + 1)).filter (fun k ↦ 2 ≤ r + d * k ∧ r + d * k ≤ N)
  have hbij :
      ∑ n ∈ (Finset.Icc 2 (N : ℤ)).filter (fun n ↦ n ≡ (r : ℤ) [ZMOD d]),
          (fejerWeight N n : ℂ) * CircleMethod.stdExp (n * α) =
        ∑ k ∈ Snat, (fejerWeight N ((r + d * k : ℕ) : ℤ) : ℂ) *
          CircleMethod.stdExp (((r + d * k : ℕ) : ℝ) * α) := by
    symm
    refine Finset.sum_nbij (fun k ↦ ((r + d * k : ℕ) : ℤ)) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_filter] at hk
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨by omega, by omega⟩, Int.modEq_iff_dvd.mpr ⟨-(k : ℤ), by push_cast; ring⟩⟩
    · intro k₁ _ k₂ _ h
      have hnat : r + d * k₁ = r + d * k₂ := Int.ofNat.inj h
      exact mul_left_cancel₀ (by omega : d ≠ 0) (Nat.add_left_cancel hnat)
    · intro n hn
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn
      rcases hn with ⟨⟨hn2, hnN⟩, hmod⟩
      have hdvd : (d : ℤ) ∣ n - (r : ℤ) := by
        simpa [neg_sub] using dvd_neg.mpr (Int.modEq_iff_dvd.mp hmod)
      rcases hdvd with ⟨kZ, hkZ⟩
      have hk_nn : 0 ≤ kZ := by
        by_contra! hk_neg
        have hk_le : kZ ≤ -1 := by omega
        have hn_lt : n < 0 := by nlinarith [show (r : ℤ) < d by exact_mod_cast hr]
        omega
      set k : ℕ := kZ.toNat
      have hk_eq : (k : ℤ) = kZ := Int.toNat_of_nonneg hk_nn
      have hn_eq : ((r + d * k : ℕ) : ℤ) = n := by push_cast; rw [hk_eq]; linarith
      have hk_mem : k ∈ Snat := by
        rw [Finset.mem_filter, Finset.mem_range]
        have hlo : 2 ≤ r + d * k := by omega
        have hhi : r + d * k ≤ N := by omega
        have hkn : k ≤ d * k := Nat.le_mul_of_pos_left k hd
        exact ⟨by omega, hlo, hhi⟩
      exact ⟨k, Finset.mem_coe.mpr hk_mem, hn_eq⟩
    · intro k _; push_cast; rfl
  rw [hbij]
  by_cases hSne : Snat.Nonempty
  · set k₀ : ℕ := Snat.min' hSne
    set K : ℕ := Snat.max' hSne
    have hk₀_mem := Finset.mem_filter.mp (Snat.min'_mem hSne)
    have hK_mem := Finset.mem_filter.mp (Snat.max'_mem hSne)
    have hk₀K : k₀ ≤ K := Snat.min'_le _ (Snat.max'_mem hSne)
    have hSnat_eq : Snat = Finset.Icc k₀ K := by
      ext k
      rw [Finset.mem_Icc]
      constructor
      · intro hk; exact ⟨Snat.min'_le _ hk, Snat.le_max' k hk⟩
      · rintro ⟨hk1, hk2⟩
        rw [Finset.mem_filter, Finset.mem_range]
        have hlo : 2 ≤ r + d * k :=
          hk₀_mem.2.1.trans (Nat.add_le_add_left (Nat.mul_le_mul_left d hk1) r)
        have hhi : r + d * k ≤ N :=
          (Nat.add_le_add_left (Nat.mul_le_mul_left d hk2) r).trans hK_mem.2.2
        have hkn : k ≤ d * k := Nat.le_mul_of_pos_left k hd
        exact ⟨by omega, hlo, hhi⟩
    let a : ℕ → ℝ := fun k ↦ if k ≤ K then fejerWeight N ((r + d * k : ℕ) : ℤ) else 0
    have ha_eq : ∀ k ∈ Finset.Icc k₀ K, a k = fejerWeight N ((r + d * k : ℕ) : ℤ) :=
      fun k hk ↦ ite_eq_left_iff.mpr fun h ↦ False.elim (h (Finset.mem_Icc.mp hk).2)
    have ha_top : a (K + 1) = 0 := ite_eq_right_iff.mpr fun h ↦ False.elim (by omega)
    have ha_nn : ∀ k, 0 ≤ a k := fun k ↦ by
      dsimp only [a]; split_ifs <;> [exact fejerWeight_nonneg N _; exact le_rfl]
    have ha_le1 : ∀ k, a k ≤ 1 := fun k ↦ by
      dsimp only [a]; split_ifs <;> [exact fejerWeight_le_one N _; exact zero_le_one]
    have ha_anti : ∀ j ∈ Finset.Icc k₀ K, 0 ≤ a j - a (j + 1) := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      rcases eq_or_lt_of_le hj.2 with rfl | hjK
      · rw [ha_top, sub_zero]; exact ha_nn _
      · have hj1K : j + 1 ≤ K := by omega
        have hj_lo_n : 2 ≤ r + d * j :=
          hk₀_mem.2.1.trans (Nat.add_le_add_left (Nat.mul_le_mul_left d hj.1) r)
        have hj_hi_n : r + d * j ≤ N :=
          (Nat.add_le_add_left (Nat.mul_le_mul_left d hj.2) r).trans hK_mem.2.2
        have hj1_lo_n : 2 ≤ r + d * (j + 1) :=
          hj_lo_n.trans (Nat.add_le_add_left (Nat.mul_le_mul_left d (Nat.le_succ j)) r)
        have hj1_hi_n : r + d * (j + 1) ≤ N :=
          (Nat.add_le_add_left (Nat.mul_le_mul_left d hj1K) r).trans hK_mem.2.2
        rw [ha_eq j (Finset.mem_Icc.mpr hj), ha_eq (j + 1) (Finset.mem_Icc.mpr ⟨by omega, hj1K⟩),
          fejerWeight_of_mem (by omega) (by exact_mod_cast hj_hi_n),
          fejerWeight_of_mem (by omega) (by exact_mod_cast hj1_hi_n)]
        have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
        have hle_R : (((r + d * j : ℕ) : ℤ) : ℝ) ≤ (((r + d * (j + 1) : ℕ) : ℤ) : ℝ) := by
          exact_mod_cast Nat.add_le_add_left (Nat.mul_le_mul_left d (Nat.le_succ j)) r
        linarith [div_le_div_of_nonneg_right hle_R hN_pos.le]
    let f : ℕ → ℂ := fun k ↦ CircleMethod.stdExp (((r + d * k : ℕ) : ℝ) * α)
    have habel :
        ∑ k ∈ Finset.Icc k₀ K, (a k : ℂ) * f k =
          ∑ j ∈ Finset.Icc k₀ K, ((a j - a (j + 1) : ℝ) : ℂ) * ∑ k ∈ Finset.Icc k₀ j, f k := by
      have h1 : ∀ k ∈ Finset.Icc k₀ K,
          (a k : ℂ) * f k = (∑ j ∈ Finset.Icc k K, ((a j - a (j + 1) : ℝ) : ℂ)) * f k := by
        intro k hk
        have hsub := sum_Icc_sub_succ a k K (Finset.mem_Icc.mp hk).2
        rw [ha_top, sub_zero] at hsub
        rw [← Complex.ofReal_sum, hsub]
      calc
        ∑ k ∈ Finset.Icc k₀ K, (a k : ℂ) * f k
          = ∑ k ∈ Finset.Icc k₀ K,
              (∑ j ∈ Finset.Icc k K, ((a j - a (j + 1) : ℝ) : ℂ)) * f k :=
            Finset.sum_congr rfl h1
        _ = ∑ k ∈ Finset.Icc k₀ K, ∑ j ∈ Finset.Icc k₀ K,
              if k ≤ j then ((a j - a (j + 1) : ℝ) : ℂ) * f k else 0 := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            rw [Finset.mem_Icc] at hk
            rw [Finset.sum_mul, ← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ ↦ rfl
            ext j; simp only [Finset.mem_Icc, Finset.mem_filter]; omega
        _ = ∑ j ∈ Finset.Icc k₀ K, ∑ k ∈ Finset.Icc k₀ K,
              if k ≤ j then ((a j - a (j + 1) : ℝ) : ℂ) * f k else 0 := Finset.sum_comm
        _ = ∑ j ∈ Finset.Icc k₀ K,
              ((a j - a (j + 1) : ℝ) : ℂ) * ∑ k ∈ Finset.Icc k₀ j, f k := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            rw [Finset.mem_Icc] at hj
            rw [← Finset.sum_filter, Finset.mul_sum]
            refine Finset.sum_congr ?_ fun _ _ ↦ rfl
            ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    have hK_bound : ((K + 1 - k₀ : ℕ) : ℝ) ≤ (N : ℝ) / d + 1 := by
      have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
      have hdK : d * (K - k₀) ≤ N :=
        calc d * (K - k₀) ≤ d * K := Nat.mul_le_mul_left d (Nat.sub_le K k₀)
          _ ≤ r + d * K := Nat.le_add_left _ _
          _ ≤ N := hK_mem.2.2
      have hsub_R : ((K - k₀ : ℕ) : ℝ) ≤ (N : ℝ) / d :=
        (le_div_iff₀' hd_pos).mpr (by exact_mod_cast hdK)
      have hcast : ((K + 1 - k₀ : ℕ) : ℝ) = ((K - k₀ : ℕ) : ℝ) + 1 := by
        exact_mod_cast (by omega : K + 1 - k₀ = (K - k₀) + 1)
      linarith
    have hinner : ∀ j ∈ Finset.Icc k₀ K,
        ‖∑ k ∈ Finset.Icc k₀ j, f k‖ ≤ Real.expSumCap ((N : ℝ) / d) ((d : ℝ) * α) + 1 := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      have hfac : ∑ k ∈ Finset.Icc k₀ j, f k = CircleMethod.stdExp ((r : ℝ) * α) *
          ∑ k ∈ Finset.Icc k₀ j, CircleMethod.stdExp ((k : ℝ) * ((d : ℝ) * α)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp only [f]; push_cast
        rw [show ((r : ℝ) + (d : ℝ) * k) * α = (r : ℝ) * α + (k : ℝ) * ((d : ℝ) * α) by ring,
          CircleMethod.stdExp_add]
      have hIoc : ∑ k ∈ Finset.Icc k₀ j, CircleMethod.stdExp ((k : ℝ) * ((d : ℝ) * α)) =
          ∑ z ∈ Finset.Ioc ((k₀ : ℤ) - 1) (j : ℤ),
            CircleMethod.stdExp ((z : ℝ) * ((d : ℝ) * α)) := by
        refine Finset.sum_nbij (Nat.cast : ℕ → ℤ) ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_Ioc]; omega
        · exact fun _ _ _ _ h ↦ Int.ofNat.inj h
        · intro z hz
          rw [Set.mem_image]
          rw [Finset.mem_coe, Finset.mem_Ioc] at hz
          exact ⟨z.toNat, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
            Int.toNat_of_nonneg (by omega)⟩
        · intro k _; simp
      rw [hfac, norm_mul, CircleMethod.norm_stdExp, one_mul, hIoc]
      have hcap := CircleMethod.norm_sum_Ioc_stdExp_le_expSumCap (by omega : (k₀ : ℤ) - 1 ≤ j)
        ((d : ℝ) * α)
      have hdiff_le : (((j : ℤ) - ((k₀ : ℤ) - 1) : ℤ) : ℝ) ≤ (N : ℝ) / d + 1 := by
        have hnat : ((j : ℤ) - ((k₀ : ℤ) - 1) : ℤ) = ((j + 1 - k₀ : ℕ) : ℤ) := by omega
        rw [hnat, Int.cast_natCast]
        have hle : ((j + 1 - k₀ : ℕ) : ℝ) ≤ ((K + 1 - k₀ : ℕ) : ℝ) := by
          exact_mod_cast (by omega : j + 1 - k₀ ≤ K + 1 - k₀)
        exact hle.trans hK_bound
      exact hcap.trans ((Real.expSumCap_mono_left hdiff_le _).trans (expSumCap_add_one_le _ _))
    have hcongr :
        ∑ k ∈ Snat, (fejerWeight N ((r + d * k : ℕ) : ℤ) : ℂ) *
            CircleMethod.stdExp (((r + d * k : ℕ) : ℝ) * α) =
          ∑ k ∈ Finset.Icc k₀ K, (a k : ℂ) * f k := by
      rw [hSnat_eq]
      exact Finset.sum_congr rfl fun k hk ↦ by rw [ha_eq k hk]
    have hcap_nn : 0 ≤ Real.expSumCap ((N : ℝ) / d) ((d : ℝ) * α) + 1 := by
      linarith [Real.expSumCap_nonneg (by positivity : 0 ≤ (N : ℝ) / d) ((d : ℝ) * α)]
    rw [hcongr, habel]
    calc
      ‖∑ j ∈ Finset.Icc k₀ K, ((a j - a (j + 1) : ℝ) : ℂ) * ∑ k ∈ Finset.Icc k₀ j, f k‖
        ≤ ∑ j ∈ Finset.Icc k₀ K,
            ‖((a j - a (j + 1) : ℝ) : ℂ) * ∑ k ∈ Finset.Icc k₀ j, f k‖ := norm_sum_le _ _
      _ = ∑ j ∈ Finset.Icc k₀ K, (a j - a (j + 1)) * ‖∑ k ∈ Finset.Icc k₀ j, f k‖ := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ha_anti j hj)]
      _ ≤ ∑ j ∈ Finset.Icc k₀ K,
            (a j - a (j + 1)) * (Real.expSumCap ((N : ℝ) / d) ((d : ℝ) * α) + 1) :=
          Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (hinner j hj) (ha_anti j hj)
      _ = (∑ j ∈ Finset.Icc k₀ K, (a j - a (j + 1))) *
            (Real.expSumCap ((N : ℝ) / d) ((d : ℝ) * α) + 1) := (Finset.sum_mul _ _ _).symm
      _ = a k₀ * (Real.expSumCap ((N : ℝ) / d) ((d : ℝ) * α) + 1) := by
          rw [sum_Icc_sub_succ a k₀ K hk₀K, ha_top, sub_zero]
      _ ≤ 1 * (Real.expSumCap ((N : ℝ) / d) ((d : ℝ) * α) + 1) :=
          mul_le_mul_of_nonneg_right (ha_le1 k₀) hcap_nn
      _ = Real.expSumCap ((N : ℝ) / d) ((d : ℝ) * α) + 1 := one_mul _
  · rw [Finset.not_nonempty_iff_eq_empty.mp hSne, Finset.sum_empty, norm_zero]
    linarith [Real.expSumCap_nonneg (by positivity : 0 ≤ (N : ℝ) / d) ((d : ℝ) * α)]

/-! ### Section 4 decomposition and Proposition 2.2 -/

private lemma norm_proofG_fejerWeight_one_le {N : ℕ} {R Q T : ℝ} (hN : 1 ≤ N)
    (hR : 0 ≤ R) (hQ : 1 ≤ Q) (α : ℝ) :
    ‖(proofG N R Q T 1 * fejerWeight N 1 : ℂ) * CircleMethod.stdExp (((1 : ℤ) : ℝ) * α)‖ ≤
      2 * Real.exp 24 * (1 + Real.log Q) ^ 5 * R := by
  have hN1 : (1 : ℤ) ≤ N := by exact_mod_cast hN
  have hlamR0 : |heathBrownLambda R 0| ≤ R := by
    rw [heathBrownLambda_def]
    calc
      |∑ ℓ ∈ Finset.Icc 1 ⌊R⌋₊, (ArithmeticFunction.moebius ℓ : ℝ) / (ℓ.totient : ℝ) *
          (ZMod.intRamanujanSum ℓ 0 : ℝ)|
        ≤ ∑ ℓ ∈ Finset.Icc 1 ⌊R⌋₊, |(ArithmeticFunction.moebius ℓ : ℝ) / (ℓ.totient : ℝ) *
            (ZMod.intRamanujanSum ℓ 0 : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ℓ ∈ Finset.Icc 1 ⌊R⌋₊, (1 : ℝ) := by
          refine Finset.sum_le_sum fun ℓ hℓ ↦ ?_
          have hℓ1 : 1 ≤ ℓ := (Finset.mem_Icc.mp hℓ).1
          have htot_ne : (ℓ.totient : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hℓ1).ne'
          rw [ZMod.intRamanujanSum_zero_right, Int.cast_natCast, div_mul_cancel₀ _ htot_ne]
          rcases ArithmeticFunction.moebius_eq_or ℓ with h | h | h <;> simp [h]
      _ = (⌊R⌋₊ : ℝ) := by simp
      _ ≤ R := Nat.floor_le hR
  have htau1 : (tauFourT T 1 : ℝ) ≤ 1 := by
    rw [tauFourT_eq_sum_divisors_tripleDivisorRho, Nat.divisors_one, Finset.sum_singleton]
    have hle : tripleDivisorRho T 1 ≤ 1 :=
      (tripleDivisorRho_le_tauThree T 1).trans
        ((nat_tauThree_le_card_divisors_sq 1).trans (by simp))
    exact_mod_cast hle
  have hlamQ2 : |heathBrownLambda Q 2| ≤ 2 * Real.exp 24 * (1 + Real.log Q) ^ 5 := by
    rw [heathBrownLambda_eq_sum_divisors_sieveLambda Q (by norm_num : (2 : ℤ) ≠ 0)]
    calc
      |∑ d ∈ (2 : ℕ).divisors, sieveLambda Q d|
        ≤ ∑ d ∈ (2 : ℕ).divisors, |sieveLambda Q d| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _d ∈ (2 : ℕ).divisors, Real.exp 24 * (1 + Real.log Q) ^ 5 :=
          Finset.sum_le_sum fun d _ ↦ abs_sieveLambda_le hQ d
      _ = 2 * Real.exp 24 * (1 + Real.log Q) ^ 5 := by
          have hc : (2 : ℕ).divisors.card = 2 := by decide
          rw [Finset.sum_const, hc, nsmul_eq_mul]; norm_num; ring
  have hw1 : |fejerWeight N 1| ≤ 1 :=
    abs_le.mpr ⟨by linarith [fejerWeight_nonneg N 1], fejerWeight_le_one N 1⟩
  rw [norm_mul, CircleMethod.norm_stdExp, mul_one, ← Complex.ofReal_mul, Complex.norm_real,
    Real.norm_eq_abs, proofG_of_mem R Q T le_rfl hN1, Int.natAbs_one,
    show (1 : ℤ) - 1 = 0 by ring, show (1 : ℤ) + 1 = 2 by ring, abs_mul, abs_mul, abs_mul]
  have htau_abs : |(tauFourT T 1 : ℝ)| ≤ 1 := by rwa [abs_of_nonneg (Nat.cast_nonneg _)]
  have hlogQ_nn : 0 ≤ 1 + Real.log Q := add_nonneg zero_le_one (Real.log_nonneg hQ)
  calc
    |heathBrownLambda R 0| * |(tauFourT T 1 : ℝ)| * |heathBrownLambda Q 2| * |fejerWeight N 1|
      ≤ R * 1 * (2 * Real.exp 24 * (1 + Real.log Q) ^ 5) * 1 := by gcongr
    _ = 2 * Real.exp 24 * (1 + Real.log Q) ^ 5 * R := by ring

private lemma dvd_iff_modEq_one {d : ℕ} {n : ℤ} : (d : ℤ) ∣ n - 1 ↔ n ≡ 1 [ZMOD d] := by
  rw [Int.modEq_iff_dvd, ← dvd_neg, neg_sub]

private lemma dvd_iff_modEq_neg_one {d : ℕ} {n : ℤ} : (d : ℤ) ∣ n + 1 ↔ n ≡ -1 [ZMOD d] := by
  rw [Int.modEq_iff_dvd, show (-1 : ℤ) - n = -(n + 1) by ring, dvd_neg]

private lemma dvd_iff_modEq_zero {d : ℕ} {n : ℤ} : (d : ℤ) ∣ n ↔ n ≡ 0 [ZMOD d] := by
  rw [Int.modEq_iff_dvd, zero_sub, dvd_neg]

private lemma heathBrownLambda_eq_sum_Icc_ite {X : ℝ} {m n c : ℤ} (hm : m ≠ 0)
    (hiff : ∀ d : ℕ, (d : ℤ) ∣ m ↔ n ≡ c [ZMOD d]) :
    heathBrownLambda X m =
      ∑ d ∈ Finset.Icc 1 ⌊X⌋₊, if n ≡ c [ZMOD d] then sieveLambda X d else 0 := by
  rw [heathBrownLambda_eq_sum_divisors_sieveLambda X hm, ← Finset.sum_filter]
  symm
  refine Finset.sum_subset (fun d hd ↦ ?_) (fun d hd hnot ↦ ?_)
  · rw [Finset.mem_filter] at hd
    exact Nat.mem_divisors.mpr
      ⟨Int.ofNat_dvd_left.mp ((hiff d).mpr hd.2), Int.natAbs_ne_zero.mpr hm⟩
  · rw [Finset.mem_filter, Finset.mem_Icc, not_and] at hnot
    rw [Nat.mem_divisors] at hd
    by_contra hne
    obtain ⟨h1, h2, _⟩ := sieveLambda_support hne
    exact hnot ⟨h1, h2⟩ ((hiff d).mp (Int.ofNat_dvd_left.mpr hd.1))

private lemma sum_Icc_two_proofG_fejerWeight_eq {N : ℕ} {R Q T : ℝ} (hT : 0 ≤ T) (α : ℝ) :
    ∑ n ∈ Finset.Icc 2 (N : ℤ), (proofG N R Q T n * fejerWeight N n : ℂ) *
        CircleMethod.stdExp (n * α) =
      ∑ p ∈ crtTripleSet R Q T,
        ((sieveLambda R p.1 * sieveLambda Q p.2.1 * (tripleDivisorRho T p.2.2 : ℝ) : ℝ) : ℂ) *
          ∑ n ∈ (Finset.Icc 2 (N : ℤ)).filter
              (fun n ↦ n ≡ 1 [ZMOD p.1] ∧ n ≡ -1 [ZMOD p.2.1] ∧ n ≡ 0 [ZMOD p.2.2]),
            (fejerWeight N n : ℂ) * CircleMethod.stdExp (n * α) := by
  let B := Finset.Icc 1 ⌊R⌋₊ ×ˢ (Finset.Icc 1 ⌊Q⌋₊ ×ˢ Finset.Icc 1 ⌊8 * T ^ 3⌋₊)
  have hpoint : ∀ n ∈ Finset.Icc 2 (N : ℤ),
      proofG N R Q T n = ∑ p ∈ crtTripleSet R Q T,
        if n ≡ 1 [ZMOD p.1] ∧ n ≡ -1 [ZMOD p.2.1] ∧ n ≡ 0 [ZMOD p.2.2] then
          sieveLambda R p.1 * sieveLambda Q p.2.1 * (tripleDivisorRho T p.2.2 : ℝ)
        else 0 := by
    intro n hn
    have hn_mem := Finset.mem_Icc.mp hn
    have hn1 : 1 ≤ n := by omega
    have hm1 : n - 1 ≠ 0 := by omega
    have hp1 : n + 1 ≠ 0 := by omega
    have hna0 : n.natAbs ≠ 0 := by omega
    have hR_sum := heathBrownLambda_eq_sum_Icc_ite (X := R) hm1 (fun _ ↦ dvd_iff_modEq_one)
    have hQ_sum := heathBrownLambda_eq_sum_Icc_ite (X := Q) hp1 (fun _ ↦ dvd_iff_modEq_neg_one)
    have hT_sum : (tauFourT T n.natAbs : ℝ) = ∑ d₃ ∈ Finset.Icc 1 ⌊8 * T ^ 3⌋₊,
        if n ≡ 0 [ZMOD d₃] then (tripleDivisorRho T d₃ : ℝ) else 0 := by
      rw [tauFourT_eq_sum_divisors_tripleDivisorRho T n.natAbs, Nat.cast_sum, ← Finset.sum_filter]
      symm
      refine Finset.sum_subset (fun d₃ hd₃ ↦ ?_) (fun d₃ hd₃ hnot ↦ ?_)
      · rw [Finset.mem_filter] at hd₃
        exact Nat.mem_divisors.mpr ⟨Int.ofNat_dvd_left.mp (dvd_iff_modEq_zero.mpr hd₃.2), hna0⟩
      · rw [Finset.mem_filter, Finset.mem_Icc, not_and] at hnot
        rw [Nat.mem_divisors] at hd₃
        by_contra hne
        have hne_nat : tripleDivisorRho T d₃ ≠ 0 := fun hz ↦ hne (by simp [hz])
        obtain ⟨h1, h2, _⟩ := tripleDivisorRho_support hT hne_nat
        exact hnot ⟨h1, h2⟩ (dvd_iff_modEq_zero.mp (Int.ofNat_dvd_left.mpr hd₃.1))
    rw [proofG_of_mem R Q T hn1 hn_mem.2, mul_right_comm, hR_sum, hQ_sum, hT_sum]
    have h23 :
        (∑ d₂ ∈ Finset.Icc 1 ⌊Q⌋₊, if n ≡ -1 [ZMOD d₂] then sieveLambda Q d₂ else 0) *
            (∑ d₃ ∈ Finset.Icc 1 ⌊8 * T ^ 3⌋₊,
              if n ≡ 0 [ZMOD d₃] then (tripleDivisorRho T d₃ : ℝ) else 0) =
          ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊ ×ˢ Finset.Icc 1 ⌊8 * T ^ 3⌋₊,
            (if n ≡ -1 [ZMOD q.1] then sieveLambda Q q.1 else 0) *
              (if n ≡ 0 [ZMOD q.2] then (tripleDivisorRho T q.2 : ℝ) else 0) := by
      rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]; rw [← Finset.sum_product']
    have hmul_box :
        (∑ d₁ ∈ Finset.Icc 1 ⌊R⌋₊, if n ≡ 1 [ZMOD d₁] then sieveLambda R d₁ else 0) *
            (∑ d₂ ∈ Finset.Icc 1 ⌊Q⌋₊, if n ≡ -1 [ZMOD d₂] then sieveLambda Q d₂ else 0) *
            (∑ d₃ ∈ Finset.Icc 1 ⌊8 * T ^ 3⌋₊,
              if n ≡ 0 [ZMOD d₃] then (tripleDivisorRho T d₃ : ℝ) else 0) =
          ∑ p ∈ B,
            if n ≡ 1 [ZMOD p.1] ∧ n ≡ -1 [ZMOD p.2.1] ∧ n ≡ 0 [ZMOD p.2.2] then
              sieveLambda R p.1 * sieveLambda Q p.2.1 * (tripleDivisorRho T p.2.2 : ℝ)
            else 0 := by
      rw [mul_assoc, h23, Finset.sum_mul]; simp_rw [Finset.mul_sum]; rw [← Finset.sum_product']
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases h1 : n ≡ 1 [ZMOD p.1] <;> by_cases h2 : n ≡ -1 [ZMOD p.2.1] <;>
        by_cases h3 : n ≡ 0 [ZMOD p.2.2] <;> simp [h1, h2, h3, mul_assoc]
    rw [hmul_box]
    symm
    refine Finset.sum_subset (fun p hp ↦ ?_) (fun p hp hnot ↦ ?_)
    · rcases p with ⟨d₁, d₂, d₃⟩
      rw [mem_crtTripleSet_iff] at hp
      exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hp.1, hp.2.1⟩,
        Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hp.2.2.1, hp.2.2.2.1⟩,
          Finset.mem_Icc.mpr ⟨hp.2.2.2.2.1, hp.2.2.2.2.2.1⟩⟩⟩
    · rw [ite_eq_right_iff]
      rintro ⟨h1, h2, h3⟩
      exfalso
      apply hnot
      rcases p with ⟨d₁, d₂, d₃⟩
      have hB := Finset.mem_product.mp hp
      have hB1 := Finset.mem_Icc.mp hB.1
      have hB2 := Finset.mem_product.mp hB.2
      have hB21 := Finset.mem_Icc.mp hB2.1
      have hB22 := Finset.mem_Icc.mp hB2.2
      rw [mem_crtTripleSet_iff]
      refine ⟨hB1.1, hB1.2, hB21.1, hB21.2, hB22.1, hB22.2, ?_, ?_, ?_⟩
      · have hd1 := (Int.ofNat_dvd.mpr (Nat.gcd_dvd_left d₁ d₃)).trans (dvd_iff_modEq_one.mpr h1)
        have hd3 := (Int.ofNat_dvd.mpr (Nat.gcd_dvd_right d₁ d₃)).trans (dvd_iff_modEq_zero.mpr h3)
        exact Nat.eq_one_of_dvd_one (Int.ofNat_dvd.mp (by simpa using dvd_sub hd3 hd1))
      · have hd2 := (Int.ofNat_dvd.mpr (Nat.gcd_dvd_left d₂ d₃)).trans
          (dvd_iff_modEq_neg_one.mpr h2)
        have hd3 := (Int.ofNat_dvd.mpr (Nat.gcd_dvd_right d₂ d₃)).trans (dvd_iff_modEq_zero.mpr h3)
        exact Nat.eq_one_of_dvd_one (Int.ofNat_dvd.mp (by simpa using dvd_sub hd2 hd3))
      · have hd1 := (Int.ofNat_dvd.mpr (Nat.gcd_dvd_left d₁ d₂)).trans (dvd_iff_modEq_one.mpr h1)
        have hd2 := (Int.ofNat_dvd.mpr (Nat.gcd_dvd_right d₁ d₂)).trans
          (dvd_iff_modEq_neg_one.mpr h2)
        exact Int.ofNat_dvd.mp (by simpa [show (n + 1) - (n - 1) = 2 by ring] using dvd_sub hd2 hd1)
  calc
    ∑ n ∈ Finset.Icc 2 (N : ℤ),
        (proofG N R Q T n * fejerWeight N n : ℂ) * CircleMethod.stdExp (n * α)
      = ∑ n ∈ Finset.Icc 2 (N : ℤ), ∑ p ∈ crtTripleSet R Q T,
          if n ≡ 1 [ZMOD p.1] ∧ n ≡ -1 [ZMOD p.2.1] ∧ n ≡ 0 [ZMOD p.2.2] then
            ((sieveLambda R p.1 * sieveLambda Q p.2.1 * (tripleDivisorRho T p.2.2 : ℝ) : ℝ) : ℂ) *
              ((fejerWeight N n : ℂ) * CircleMethod.stdExp (n * α))
          else 0 := by
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        rw [hpoint n hn, Complex.ofReal_sum, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        split_ifs
        · push_cast; ring
        · simp
    _ = ∑ p ∈ crtTripleSet R Q T,
          ((sieveLambda R p.1 * sieveLambda Q p.2.1 * (tripleDivisorRho T p.2.2 : ℝ) : ℝ) : ℂ) *
            ∑ n ∈ (Finset.Icc 2 (N : ℤ)).filter
                (fun n ↦ n ≡ 1 [ZMOD p.1] ∧ n ≡ -1 [ZMOD p.2.1] ∧ n ≡ 0 [ZMOD p.2.2]),
              (fejerWeight N n : ℂ) * CircleMethod.stdExp (n * α) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.mul_sum, ← Finset.sum_filter]

private lemma norm_sum_fejerWeight_crt_le {N : ℕ} (hN : 1 ≤ N) {R Q T : ℝ}
    {d₁ d₂ d₃ : ℕ} (hp : (d₁, d₂, d₃) ∈ crtTripleSet R Q T) (α : ℝ) :
    ‖∑ n ∈ (Finset.Icc 2 (N : ℤ)).filter
        (fun n ↦ n ≡ 1 [ZMOD d₁] ∧ n ≡ -1 [ZMOD d₂] ∧ n ≡ 0 [ZMOD d₃]),
        (fejerWeight N n : ℂ) * CircleMethod.stdExp (n * α)‖ ≤
      2 * (Real.expSumCap ((N : ℝ) / ((d₁ * d₂ * d₃ : ℕ) : ℝ))
        (((d₁ * d₂ * d₃ : ℕ) : ℝ) * α) + 1) := by
  rw [mem_crtTripleSet_iff] at hp
  rcases hp with ⟨hd₁, _, hd₂, _, hd₃, _, h13, h23, h12⟩
  set g : ℕ := Nat.gcd d₁ d₂
  set D : ℕ := Nat.lcm d₁ (Nat.lcm d₂ d₃)
  set d : ℕ := d₁ * d₂ * d₃
  have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left d₂ hd₁
  have hg_le2 : g ≤ 2 := Nat.le_of_dvd (by decide) h12
  have hd_eq : d = g * D := by
    dsimp [d, g, D]
    rw [Nat.Coprime.lcm_eq_mul h23]
    have hgcd_eq : Nat.gcd d₁ (d₂ * d₃) = Nat.gcd d₁ d₂ := h13.symm.gcd_mul_right_cancel_right d₂
    have hlcm := Nat.gcd_mul_lcm d₁ (d₂ * d₃)
    rw [hgcd_eq] at hlcm
    linarith
  have hD_pos : 1 ≤ D := by
    have hd_pos : 0 < d := Nat.mul_pos (Nat.mul_pos hd₁ hd₂) hd₃
    rw [hd_eq] at hd_pos
    exact Nat.pos_of_mul_pos_left hd_pos
  have hd_pos : 1 ≤ d := by rw [hd_eq]; exact Nat.mul_pos hg_pos hD_pos
  obtain ⟨hr0_lt, hr0_iff⟩ := crtLcmSol_spec hd₁ hd₂ hd₃ h13 h23 h12
  set r₀ : ℕ := crtLcmSol d₁ d₂ d₃
  have hsplit :
      (Finset.Icc 2 (N : ℤ)).filter
          (fun n ↦ n ≡ 1 [ZMOD d₁] ∧ n ≡ -1 [ZMOD d₂] ∧ n ≡ 0 [ZMOD d₃]) =
        (Finset.range g).biUnion fun j ↦
          (Finset.Icc 2 (N : ℤ)).filter (fun n ↦ n ≡ ((r₀ + j * D : ℕ) : ℤ) [ZMOD d]) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range]
    constructor
    · rintro ⟨hn, hcongr⟩
      have hmodD : n ≡ (r₀ : ℤ) [ZMOD D] := (hr0_iff n).mp hcongr
      rcases Int.modEq_iff_dvd.mp hmodD with ⟨m, hm⟩
      set k : ℤ := -m
      set jZ : ℤ := k % (g : ℤ)
      set q : ℤ := k / (g : ℤ)
      have hgZ_pos : (0 : ℤ) < g := by exact_mod_cast hg_pos
      have hjZ_nn : 0 ≤ jZ := Int.emod_nonneg k hgZ_pos.ne'
      have hjZ_lt : jZ < g := Int.emod_lt_of_pos k hgZ_pos
      set j : ℕ := jZ.toNat
      have hj_eq : (j : ℤ) = jZ := Int.toNat_of_nonneg hjZ_nn
      have hdiv_g := Int.mul_ediv_add_emod k (g : ℤ)
      have hn_mod_d : n ≡ ((r₀ + j * D : ℕ) : ℤ) [ZMOD d] := by
        rw [Int.modEq_iff_dvd]
        refine ⟨-q, ?_⟩
        rw [hd_eq]; push_cast
        have hk_eq : k = (g : ℤ) * q + (j : ℤ) := by rw [hj_eq]; exact hdiv_g.symm
        nlinarith
      exact ⟨j, by omega, hn, hn_mod_d⟩
    · rintro ⟨j, _, hn, hn_mod_d⟩
      refine ⟨hn, (hr0_iff n).mpr ?_⟩
      have hdvdD : (D : ℤ) ∣ (d : ℤ) := by exact_mod_cast (hd_eq ▸ dvd_mul_left D g)
      have h1 : n ≡ ((r₀ + j * D : ℕ) : ℤ) [ZMOD D] := hn_mod_d.of_dvd hdvdD
      have h2 : ((r₀ + j * D : ℕ) : ℤ) ≡ (r₀ : ℤ) [ZMOD D] :=
        Int.modEq_iff_dvd.mpr ⟨-(j : ℤ), by push_cast; ring⟩
      exact h1.trans h2
  have hdisj : (Finset.range g : Set ℕ).PairwiseDisjoint fun j ↦
      (Finset.Icc 2 (N : ℤ)).filter (fun n ↦ n ≡ ((r₀ + j * D : ℕ) : ℤ) [ZMOD d]) := by
    intro j₁ hj₁ j₂ hj₂ hne
    rw [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro n hn₁ hn₂
    rw [Finset.mem_filter] at hn₁ hn₂
    have h12 : ((r₀ + j₁ * D : ℕ) : ℤ) ≡ ((r₀ + j₂ * D : ℕ) : ℤ) [ZMOD d] :=
      hn₁.2.symm.trans hn₂.2
    have hdvd : (d : ℤ) ∣ (((j₂ : ℤ) - j₁) * D) := by
      have h := Int.modEq_iff_dvd.mp h12
      convert h using 1
      push_cast; ring
    have hdvd_g : (g : ℤ) ∣ (j₂ : ℤ) - j₁ := by
      rcases hdvd with ⟨q, hq⟩
      have hD_ne : (D : ℤ) ≠ 0 := by exact_mod_cast (by omega : D ≠ 0)
      have : ((j₂ : ℤ) - j₁) * D = ((g : ℤ) * q) * D := by
        rw [hd_eq, Nat.cast_mul] at hq; linarith
      exact ⟨q, mul_right_cancel₀ hD_ne this⟩
    have hg_nat : g ∣ ((j₂ : ℤ) - j₁).natAbs := Int.ofNat_dvd.mp (Int.dvd_natAbs.mpr hdvd_g)
    have hzero : ((j₂ : ℤ) - j₁).natAbs = 0 := Nat.eq_zero_of_dvd_of_lt hg_nat (by omega)
    exact hne (by omega)
  rw [hsplit, Finset.sum_biUnion hdisj]
  have hr_lt : ∀ j ∈ Finset.range g, r₀ + j * D < d := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [hd_eq]
    nlinarith [show r₀ + 1 ≤ D from hr0_lt, show j + 1 ≤ g from hj]
  have hcap_nn : 0 ≤ Real.expSumCap ((N : ℝ) / d) ((d : ℝ) * α) + 1 := by
    linarith [Real.expSumCap_nonneg (by positivity : 0 ≤ (N : ℝ) / d) ((d : ℝ) * α)]
  calc
    ‖∑ j ∈ Finset.range g,
        ∑ n ∈ (Finset.Icc 2 (N : ℤ)).filter (fun n ↦ n ≡ ((r₀ + j * D : ℕ) : ℤ) [ZMOD d]),
          (fejerWeight N n : ℂ) * CircleMethod.stdExp (n * α)‖
      ≤ ∑ j ∈ Finset.range g,
          ‖∑ n ∈ (Finset.Icc 2 (N : ℤ)).filter (fun n ↦ n ≡ ((r₀ + j * D : ℕ) : ℤ) [ZMOD d]),
            (fejerWeight N n : ℂ) * CircleMethod.stdExp (n * α)‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.range g, (Real.expSumCap ((N : ℝ) / d) ((d : ℝ) * α) + 1) :=
        Finset.sum_le_sum fun j hj ↦ norm_sum_Icc_fejerWeight_modEq_le hN hd_pos (hr_lt j hj) α
    _ = (g : ℝ) * (Real.expSumCap ((N : ℝ) / d) ((d : ℝ) * α) + 1) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ 2 * (Real.expSumCap ((N : ℝ) / d) ((d : ℝ) * α) + 1) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hg_le2) hcap_nn

/-- Minor-arc bound on $\widehat{gw}$:
for every $\varepsilon > 0$ there exists $C > 0$ such that for all integers $N \ge 2$,
parameters $R, Q, T \ge 1$ with $Q \le N$, and $\alpha \in \mathfrak{m}(Q)$,
$\|\widehat{gw}(\alpha)\| \le C \max(1, R Q T^3)^\varepsilon (1 + \log(2 N R Q T))^{11}
(N / Q + R Q T^3)$. -/
theorem minorArc_proofG_fejerWeight_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (R Q T α : ℝ), 2 ≤ N → 1 ≤ R → 1 ≤ Q → 1 ≤ T → Q ≤ (N : ℝ) →
      α ∈ minorArcs N Q →
      ‖CircleMethod.trigPoly (fun n ↦ (proofG N R Q T n * fejerWeight N n : ℂ)) 0 N α‖ ≤
        C * (max 1 (R * Q * T ^ 3)) ^ ε * (1 + Real.log (2 * (N : ℝ) * R * Q * T)) ^ 11 *
          ((N : ℝ) / Q + R * Q * T ^ 3) := by
  let C₀ : ℝ := (Nat.divisorRpowBoundConst (ε / 2 / 2)) ^ 2
  have hC₀_pos : 0 < C₀ :=
    sq_pos_of_pos (Nat.divisorRpowBoundConst_pos (half_pos (half_pos hε)))
  let C : ℝ := 8208 * Real.exp 48 * C₀ ^ 2 * (8 : ℝ) ^ ε + 2 * Real.exp 24
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun N R Q T α hN hR hQ hT hQN hα ↦ ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hT0 : 0 ≤ T := by linarith
  have hT3_ge1 : 1 ≤ T ^ 3 := one_le_pow₀ hT
  have hRQT_ge1 : 1 ≤ R * Q * T ^ 3 :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hR hQ) hT3_ge1
  have hmax_eq : max 1 (R * Q * T ^ 3) = R * Q * T ^ 3 := max_eq_right hRQT_ge1
  have hmax_rpow_ge1 : 1 ≤ (max 1 (R * Q * T ^ 3)) ^ ε :=
    Real.one_le_rpow (le_max_left 1 _) hε.le
  let L : ℝ := 1 + Real.log (2 * (N : ℝ) * R * Q * T)
  have hN_ge2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have h2N_ge1 : (1 : ℝ) ≤ 2 * N := by linarith
  have hR_le : R ≤ 2 * (N : ℝ) * R * Q * T :=
    (le_mul_of_one_le_right (by linarith)
      (one_le_mul_of_one_le_of_one_le h2N_ge1 (one_le_mul_of_one_le_of_one_le hQ hT))).trans_eq
      (by ring)
  have hQ_le : Q ≤ 2 * (N : ℝ) * R * Q * T :=
    (le_mul_of_one_le_right (by linarith)
      (one_le_mul_of_one_le_of_one_le h2N_ge1 (one_le_mul_of_one_le_of_one_le hR hT))).trans_eq
      (by ring)
  have h2NRQT_ge1 : 1 ≤ 2 * (N : ℝ) * R * Q * T := hR.trans hR_le
  have hL_ge1 : 1 ≤ L := by dsimp [L]; linarith [Real.log_nonneg h2NRQT_ge1]
  have hlogR_le : 1 + Real.log R ≤ L := by dsimp [L]; linarith [Real.log_le_log (by linarith) hR_le]
  have hlogQ_le : 1 + Real.log Q ≤ L := by dsimp [L]; linarith [Real.log_le_log (by linarith) hQ_le]
  have hlogR_nn : 0 ≤ 1 + Real.log R := by linarith [Real.log_nonneg hR]
  have hlogQ_nn : 0 ≤ 1 + Real.log Q := by linarith [Real.log_nonneg hQ]
  have hIcc_split : Finset.Icc (1 : ℤ) (N : ℤ) = insert 1 (Finset.Icc 2 (N : ℤ)) := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hhat_split :
      CircleMethod.trigPoly (fun n ↦ (proofG N R Q T n * fejerWeight N n : ℂ)) 0 N α =
        (proofG N R Q T 1 * fejerWeight N 1 : ℂ) * CircleMethod.stdExp (((1 : ℤ) : ℝ) * α) +
          ∑ n ∈ Finset.Icc 2 (N : ℤ),
            (proofG N R Q T n * fejerWeight N n : ℂ) * CircleMethod.stdExp (n * α) := by
    rw [CircleMethod.trigPoly_def, Ioc_zero_eq_Icc_one, hIcc_split,
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
  have hterm1 :
      ‖(proofG N R Q T 1 * fejerWeight N 1 : ℂ) * CircleMethod.stdExp (((1 : ℤ) : ℝ) * α)‖ ≤
        2 * Real.exp 24 * L ^ 11 * (R * Q * T ^ 3) := by
    have h1 := norm_proofG_fejerWeight_one_le (R := R) (Q := Q) (T := T) hN1 (by linarith) hQ α
    have hpow11 : (1 + Real.log Q) ^ 5 ≤ L ^ 11 :=
      (pow_le_pow_left₀ hlogQ_nn hlogQ_le 5).trans (pow_le_pow_right₀ hL_ge1 (by decide))
    have hR_le_RQT : R ≤ R * Q * T ^ 3 :=
      (le_mul_of_one_le_right (by linarith) (one_le_mul_of_one_le_of_one_le hQ hT3_ge1)).trans_eq
        (by ring)
    exact h1.trans (by gcongr)
  let X : ℝ := 8 * R * Q * T ^ 3
  have hX_ge1 : 1 ≤ X := by dsimp [X]; linarith
  have hmaps : ∀ p ∈ crtTripleSet R Q T, p.1 * p.2.1 * p.2.2 ∈ Finset.Icc 1 ⌊X⌋₊ := by
    intro p hp
    rcases p with ⟨d₁, d₂, d₃⟩
    rw [mem_crtTripleSet_iff] at hp
    rw [Finset.mem_Icc]
    refine ⟨Nat.mul_pos (Nat.mul_pos hp.1 hp.2.2.1) hp.2.2.2.2.1, Nat.le_floor ?_⟩
    have hd₁_le : (d₁ : ℝ) ≤ R := (Nat.cast_le.mpr hp.2.1).trans (Nat.floor_le (by linarith))
    have hd₂_le : (d₂ : ℝ) ≤ Q :=
      (Nat.cast_le.mpr hp.2.2.2.1).trans (Nat.floor_le (by linarith))
    have hd₃_le : (d₃ : ℝ) ≤ 8 * T ^ 3 :=
      (Nat.cast_le.mpr hp.2.2.2.2.2.1).trans (Nat.floor_le (by positivity))
    push_cast
    have h12 : (d₁ : ℝ) * d₂ ≤ R * Q := mul_le_mul hd₁_le hd₂_le (Nat.cast_nonneg _) (by linarith)
    exact (mul_le_mul h12 hd₃_le (Nat.cast_nonneg _) (by positivity)).trans_eq (by dsimp [X]; ring)
  let M : ℝ := 2 * Real.exp 48 * C₀ ^ 2 * (8 : ℝ) ^ ε * (max 1 (R * Q * T ^ 3)) ^ ε * L ^ 10
  have hM_nn : 0 ≤ M := by positivity
  have htriple :
      ‖∑ n ∈ Finset.Icc 2 (N : ℤ),
          (proofG N R Q T n * fejerWeight N n : ℂ) * CircleMethod.stdExp (n * α)‖ ≤
        M * ∑ d ∈ Finset.Icc 1 ⌊X⌋₊, (Real.expSumCap ((N : ℝ) / d) ((d : ℝ) * α) + 1) := by
    rw [sum_Icc_two_proofG_fejerWeight_eq hT0 α]
    have hpt_p : ∀ p ∈ crtTripleSet R Q T,
        ‖((sieveLambda R p.1 * sieveLambda Q p.2.1 * (tripleDivisorRho T p.2.2 : ℝ) : ℝ) : ℂ) *
            ∑ n ∈ (Finset.Icc 2 (N : ℤ)).filter
                (fun n ↦ n ≡ 1 [ZMOD p.1] ∧ n ≡ -1 [ZMOD p.2.1] ∧ n ≡ 0 [ZMOD p.2.2]),
              (fejerWeight N n : ℂ) * CircleMethod.stdExp (n * α)‖ ≤
          (2 * Real.exp 48 * C₀ * (1 + Real.log R) ^ 5 * (1 + Real.log Q) ^ 5 *
              ((p.1 * p.2.1 * p.2.2 : ℕ) : ℝ) ^ (ε / 2)) *
            (Real.expSumCap ((N : ℝ) / ((p.1 * p.2.1 * p.2.2 : ℕ) : ℝ))
              (((p.1 * p.2.1 * p.2.2 : ℕ) : ℝ) * α) + 1) := by
      intro p hp
      have hp' := hp
      rcases p with ⟨d₁, d₂, d₃⟩
      rw [mem_crtTripleSet_iff] at hp'
      have hd₃_le : (d₃ : ℝ) ≤ ((d₁ * d₂ * d₃ : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_mul_of_pos_left d₃ (Nat.mul_pos hp'.1 hp'.2.2.1)
      have hrho_d : (tripleDivisorRho T d₃ : ℝ) ≤ C₀ * ((d₁ * d₂ * d₃ : ℕ) : ℝ) ^ (ε / 2) :=
        (tripleDivisorRho_le_rpow (half_pos hε) T d₃).trans (by dsimp [C₀]; gcongr)
      have hcoeff_le :
          |sieveLambda R d₁| * |sieveLambda Q d₂| * (tripleDivisorRho T d₃ : ℝ) ≤
            Real.exp 48 * C₀ * (1 + Real.log R) ^ 5 * (1 + Real.log Q) ^ 5 *
              ((d₁ * d₂ * d₃ : ℕ) : ℝ) ^ (ε / 2) := by
        have hlamR := abs_sieveLambda_le hR d₁
        have hlamQ := abs_sieveLambda_le hQ d₂
        have hexp48 : Real.exp 24 * Real.exp 24 = Real.exp 48 := by
          rw [← Real.exp_add]; norm_num
        calc
          |sieveLambda R d₁| * |sieveLambda Q d₂| * (tripleDivisorRho T d₃ : ℝ)
            ≤ (Real.exp 24 * (1 + Real.log R) ^ 5) * (Real.exp 24 * (1 + Real.log Q) ^ 5) *
                (C₀ * ((d₁ * d₂ * d₃ : ℕ) : ℝ) ^ (ε / 2)) := by gcongr
          _ = Real.exp 48 * C₀ * (1 + Real.log R) ^ 5 * (1 + Real.log Q) ^ 5 *
                ((d₁ * d₂ * d₃ : ℕ) : ℝ) ^ (ε / 2) := by rw [← hexp48]; ring
      have hnorm_coeff :
          ‖((sieveLambda R d₁ * sieveLambda Q d₂ * (tripleDivisorRho T d₃ : ℝ) : ℝ) : ℂ)‖ =
            |sieveLambda R d₁| * |sieveLambda Q d₂| * (tripleDivisorRho T d₃ : ℝ) := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul]
        congr 1
        exact abs_of_nonneg (Nat.cast_nonneg _)
      rw [norm_mul, hnorm_coeff]
      exact (mul_le_mul hcoeff_le (norm_sum_fejerWeight_crt_le hN1 hp α) (norm_nonneg _)
        (by positivity)).trans_eq (by ring)
    refine (norm_sum_le _ _).trans ?_
    calc
      ∑ p ∈ crtTripleSet R Q T,
          ‖((sieveLambda R p.1 * sieveLambda Q p.2.1 *
              (tripleDivisorRho T p.2.2 : ℝ) : ℝ) : ℂ) *
            ∑ n ∈ (Finset.Icc 2 (N : ℤ)).filter
                (fun n ↦ n ≡ 1 [ZMOD p.1] ∧ n ≡ -1 [ZMOD p.2.1] ∧ n ≡ 0 [ZMOD p.2.2]),
              (fejerWeight N n : ℂ) * CircleMethod.stdExp (n * α)‖
        ≤ ∑ p ∈ crtTripleSet R Q T,
            (2 * Real.exp 48 * C₀ * (1 + Real.log R) ^ 5 * (1 + Real.log Q) ^ 5 *
                ((p.1 * p.2.1 * p.2.2 : ℕ) : ℝ) ^ (ε / 2)) *
              (Real.expSumCap ((N : ℝ) / ((p.1 * p.2.1 * p.2.2 : ℕ) : ℝ))
                (((p.1 * p.2.1 * p.2.2 : ℕ) : ℝ) * α) + 1) := Finset.sum_le_sum hpt_p
      _ ≤ ∑ d ∈ Finset.Icc 1 ⌊X⌋₊,
            (tauThreePrime R Q T d : ℝ) *
              (2 * Real.exp 48 * C₀ * (1 + Real.log R) ^ 5 * (1 + Real.log Q) ^ 5 *
                  (d : ℝ) ^ (ε / 2)) *
                (Real.expSumCap ((N : ℝ) / d) ((d : ℝ) * α) + 1) := by
            rw [← Finset.sum_fiberwise_of_maps_to hmaps]
            refine Finset.sum_le_sum fun d _ ↦ le_of_eq ?_
            trans ∑ _p ∈ (crtTripleSet R Q T).filter (fun p ↦ p.1 * p.2.1 * p.2.2 = d),
                (2 * Real.exp 48 * C₀ * (1 + Real.log R) ^ 5 * (1 + Real.log Q) ^ 5 *
                  (d : ℝ) ^ (ε / 2)) * (Real.expSumCap ((N : ℝ) / d) ((d : ℝ) * α) + 1)
            · exact Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]
            · rw [Finset.sum_const, nsmul_eq_mul, tauThreePrime_def]; ring
      _ ≤ ∑ d ∈ Finset.Icc 1 ⌊X⌋₊, M * (Real.expSumCap ((N : ℝ) / d) ((d : ℝ) * α) + 1) := by
            refine Finset.sum_le_sum fun d hd ↦ ?_
            have hd_mem := Finset.mem_Icc.mp hd
            have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd_mem.1
            have hd_le_X : (d : ℝ) ≤ X :=
              (Nat.cast_le.mpr hd_mem.2).trans (Nat.floor_le (by positivity))
            have hcap_nn : 0 ≤ Real.expSumCap ((N : ℝ) / d) ((d : ℝ) * α) + 1 := by
              linarith [Real.expSumCap_nonneg (by positivity : 0 ≤ (N : ℝ) / d) ((d : ℝ) * α)]
            have htau' : (tauThreePrime R Q T d : ℝ) ≤ C₀ * (d : ℝ) ^ (ε / 2) :=
              tauThreePrime_le_rpow (half_pos hε) R Q T d
            have hrpow_add : (d : ℝ) ^ (ε / 2) * (d : ℝ) ^ (ε / 2) = (d : ℝ) ^ ε := by
              rw [← Real.rpow_add hd_pos, add_halves]
            have hd_rpow : (d : ℝ) ^ ε ≤ (8 : ℝ) ^ ε * (max 1 (R * Q * T ^ 3)) ^ ε := by
              calc (d : ℝ) ^ ε ≤ X ^ ε := Real.rpow_le_rpow hd_pos.le hd_le_X hε.le
                _ = (8 : ℝ) ^ ε * (max 1 (R * Q * T ^ 3)) ^ ε := by
                    dsimp [X]
                    rw [show 8 * R * Q * T ^ 3 = 8 * (R * Q * T ^ 3) by ring,
                      Real.mul_rpow (by norm_num) (by positivity), hmax_eq]
            have hlogs : (1 + Real.log R) ^ 5 * (1 + Real.log Q) ^ 5 ≤ L ^ 10 :=
              (mul_le_mul (pow_le_pow_left₀ hlogR_nn hlogR_le 5)
                (pow_le_pow_left₀ hlogQ_nn hlogQ_le 5) (by positivity) (by positivity)).trans_eq
                (by ring)
            refine mul_le_mul_of_nonneg_right ?_ hcap_nn
            calc
              (tauThreePrime R Q T d : ℝ) *
                  (2 * Real.exp 48 * C₀ * (1 + Real.log R) ^ 5 * (1 + Real.log Q) ^ 5 *
                      (d : ℝ) ^ (ε / 2))
                ≤ (C₀ * (d : ℝ) ^ (ε / 2)) *
                    (2 * Real.exp 48 * C₀ * (1 + Real.log R) ^ 5 * (1 + Real.log Q) ^ 5 *
                        (d : ℝ) ^ (ε / 2)) := by gcongr
              _ = 2 * Real.exp 48 * C₀ ^ 2 * ((d : ℝ) ^ (ε / 2) * (d : ℝ) ^ (ε / 2)) *
                    ((1 + Real.log R) ^ 5 * (1 + Real.log Q) ^ 5) := by ring
              _ ≤ 2 * Real.exp 48 * C₀ ^ 2 * ((8 : ℝ) ^ ε * (max 1 (R * Q * T ^ 3)) ^ ε) *
                    L ^ 10 := by rw [hrpow_add]; gcongr
              _ = M := by dsimp [M]; ring
      _ = M * ∑ d ∈ Finset.Icc 1 ⌊X⌋₊, (Real.expSumCap ((N : ℝ) / d) ((d : ℝ) * α) + 1) :=
            (Finset.mul_sum _ _ _).symm
  obtain ⟨q, a, hcop, hQq, hqNQ, happrox⟩ :=
    exists_rat_approx_of_mem_minorArcs_real (by linarith) hQN hα
  have hq_nat : 1 ≤ q := by
    have : (1 : ℝ) < (q : ℝ) := by linarith
    exact Nat.one_le_of_lt (Nat.cast_lt.mp (by exact_mod_cast this))
  have hmin := sum_min_repaired hq_nat hcop happrox hX_ge1
    (show (1 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN1)
  have hNq_le : (N : ℝ) / (q : ℝ) ≤ (N : ℝ) / Q :=
    div_le_div_of_nonneg_left (by positivity) (by linarith) hQq.le
  have h2Xq_le : 2 * X * (q : ℝ) ≤ (2 * (N : ℝ) * R * Q * T) ^ 4 := by
    have hqN : (q : ℝ) ≤ (N : ℝ) := hqNQ.trans (div_le_self (by positivity) hQ)
    have hT3_le : T ^ 3 ≤ T ^ 4 := pow_le_pow_right₀ hT (by decide)
    have hNRQ3 : 1 ≤ (N : ℝ) ^ 3 * R ^ 3 * Q ^ 3 := by
      have h1 : (1 : ℝ) ≤ (N : ℝ) * (R * Q) :=
        one_le_mul_of_one_le_of_one_le (by exact_mod_cast hN1)
          (one_le_mul_of_one_le_of_one_le hR hQ)
      exact (one_le_pow₀ h1 : (1 : ℝ) ≤ ((N : ℝ) * (R * Q)) ^ 3).trans_eq (by ring)
    calc
      2 * X * (q : ℝ) = 16 * R * Q * T ^ 3 * (q : ℝ) := by dsimp [X]; ring
      _ ≤ 16 * R * Q * T ^ 3 * (N : ℝ) := by gcongr
      _ ≤ 16 * R * Q * T ^ 4 * (N : ℝ) := by gcongr
      _ ≤ 16 * R * Q * T ^ 4 * (N : ℝ) * ((N : ℝ) ^ 3 * R ^ 3 * Q ^ 3) :=
          le_mul_of_one_le_right (by positivity) hNRQ3
      _ = (2 * (N : ℝ) * R * Q * T) ^ 4 := by ring
  have hlog_2Xq : Real.log (2 * X * (q : ℝ)) ≤ 4 * L := by
    have hle : Real.log (2 * X * (q : ℝ)) ≤ Real.log ((2 * (N : ℝ) * R * Q * T) ^ 4) :=
      Real.log_le_log (by positivity) h2Xq_le
    rw [Real.log_pow] at hle; push_cast at hle
    dsimp [L]; linarith [Real.log_nonneg h2NRQT_ge1]
  have hsum_expCap :
      ∑ d ∈ Finset.Icc 1 ⌊X⌋₊, Real.expSumCap ((N : ℝ) / d) ((d : ℝ) * α) ≤
        4096 * L * ((N : ℝ) / Q + R * Q * T ^ 3) := by
    have hcomb : (N : ℝ) / (q : ℝ) + X + (q : ℝ) ≤ 8 * ((N : ℝ) / Q + R * Q * T ^ 3) := by
      dsimp [X]; linarith
    have h2Xq_ge1 : 1 ≤ 2 * X * (q : ℝ) :=
      one_le_mul_of_one_le_of_one_le (by linarith) (by exact_mod_cast hq_nat)
    calc
      ∑ d ∈ Finset.Icc 1 ⌊X⌋₊, Real.expSumCap ((N : ℝ) / d) ((d : ℝ) * α)
        ≤ 128 * ((N : ℝ) / (q : ℝ) + X + (q : ℝ)) * Real.log (2 * X * (q : ℝ)) := hmin
      _ ≤ 128 * (8 * ((N : ℝ) / Q + R * Q * T ^ 3)) * (4 * L) :=
          mul_le_mul (by gcongr) hlog_2Xq (Real.log_nonneg h2Xq_ge1) (by positivity)
      _ = 4096 * L * ((N : ℝ) / Q + R * Q * T ^ 3) := by ring
  have hsum_one : ∑ _d ∈ Finset.Icc 1 ⌊X⌋₊, (1 : ℝ) ≤ 8 * L * ((N : ℝ) / Q + R * Q * T ^ 3) := by
    have hfl : (⌊X⌋₊ : ℝ) ≤ 8 * R * Q * T ^ 3 := Nat.floor_le (by positivity)
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
    calc (⌊X⌋₊ : ℝ) ≤ 8 * (R * Q * T ^ 3) := by linarith
      _ ≤ 8 * 1 * ((N : ℝ) / Q + R * Q * T ^ 3) := by linarith [show 0 ≤ (N : ℝ) / Q by positivity]
      _ ≤ 8 * L * ((N : ℝ) / Q + R * Q * T ^ 3) := by gcongr
  have hsum_comb :
      ∑ d ∈ Finset.Icc 1 ⌊X⌋₊, (Real.expSumCap ((N : ℝ) / d) ((d : ℝ) * α) + 1) ≤
        4104 * L * ((N : ℝ) / Q + R * Q * T ^ 3) := by
    rw [Finset.sum_add_distrib]; linarith
  have hmain_2 :
      ‖∑ n ∈ Finset.Icc 2 (N : ℤ),
          (proofG N R Q T n * fejerWeight N n : ℂ) * CircleMethod.stdExp (n * α)‖ ≤
        8208 * Real.exp 48 * C₀ ^ 2 * (8 : ℝ) ^ ε *
          (max 1 (R * Q * T ^ 3)) ^ ε * L ^ 11 * ((N : ℝ) / Q + R * Q * T ^ 3) :=
    calc
      ‖∑ n ∈ Finset.Icc 2 (N : ℤ),
          (proofG N R Q T n * fejerWeight N n : ℂ) * CircleMethod.stdExp (n * α)‖
        ≤ M * (4104 * L * ((N : ℝ) / Q + R * Q * T ^ 3)) :=
          htriple.trans (mul_le_mul_of_nonneg_left hsum_comb hM_nn)
      _ = 8208 * Real.exp 48 * C₀ ^ 2 * (8 : ℝ) ^ ε *
            (max 1 (R * Q * T ^ 3)) ^ ε * L ^ 11 * ((N : ℝ) / Q + R * Q * T ^ 3) := by
          dsimp [M]; ring
  have hterm1' :
      ‖(proofG N R Q T 1 * fejerWeight N 1 : ℂ) * CircleMethod.stdExp (((1 : ℤ) : ℝ) * α)‖ ≤
        2 * Real.exp 24 * (max 1 (R * Q * T ^ 3)) ^ ε * L ^ 11 * ((N : ℝ) / Q + R * Q * T ^ 3) := by
    have h2 : R * Q * T ^ 3 ≤ (N : ℝ) / Q + R * Q * T ^ 3 := by
      linarith [show 0 ≤ (N : ℝ) / Q by positivity]
    calc
      ‖(proofG N R Q T 1 * fejerWeight N 1 : ℂ) * CircleMethod.stdExp (((1 : ℤ) : ℝ) * α)‖
        ≤ 2 * Real.exp 24 * 1 * L ^ 11 * (R * Q * T ^ 3) := by simpa only [mul_one] using hterm1
      _ ≤ 2 * Real.exp 24 * (max 1 (R * Q * T ^ 3)) ^ ε * L ^ 11 *
            ((N : ℝ) / Q + R * Q * T ^ 3) := by gcongr
  rw [hhat_split]
  refine (norm_add_le _ _).trans ((add_le_add hterm1' hmain_2).trans_eq ?_)
  dsimp [C]; ring

/-- Scale-specialized minor-arc bound on $\widehat{gw}$:
under the additional scale hypothesis $R Q^2 T^3 \le N$, the error term $R Q T^3$ is absorbed
into $N / Q$ and $\log(2 N R Q T) \le 2 \log(2 N)$, yielding
$\|\widehat{gw}(\alpha)\| \le C' \max(1, R Q T^3)^\varepsilon (1 + \log(2 N))^{11} (N / Q)$. -/
theorem minorArc_proofG_fejerWeight_bound_of_scale {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (R Q T α : ℝ), 2 ≤ N → 1 ≤ R → 1 ≤ Q → 1 ≤ T → Q ≤ (N : ℝ) →
      R * Q ^ 2 * T ^ 3 ≤ (N : ℝ) → α ∈ minorArcs N Q →
      ‖CircleMethod.trigPoly (fun n ↦ (proofG N R Q T n * fejerWeight N n : ℂ)) 0 N α‖ ≤
        C * (max 1 (R * Q * T ^ 3)) ^ ε * (1 + Real.log (2 * (N : ℝ))) ^ 11 *
          ((N : ℝ) / Q) := by
  obtain ⟨C, hC_pos, hbound⟩ := minorArc_proofG_fejerWeight_bound hε
  refine ⟨2 ^ 12 * C, by positivity, fun N R Q T α hN hR hQ hT hQN hscale hα ↦ ?_⟩
  have hQ_pos : 0 < Q := by linarith
  have hN_ge2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hRQT_le_NQ : R * Q * T ^ 3 ≤ (N : ℝ) / Q := by
    rw [le_div_iff₀ hQ_pos]
    linarith [show R * Q * T ^ 3 * Q = R * Q ^ 2 * T ^ 3 by ring]
  have hQ2 : Q ≤ Q ^ 2 := (le_mul_of_one_le_right (by linarith) hQ).trans_eq (sq Q).symm
  have hT3 : T ≤ T ^ 3 :=
    (le_mul_of_one_le_right (by linarith) (one_le_pow₀ hT : 1 ≤ T ^ 2)).trans_eq (by ring)
  have hRQT_le_N : R * Q * T ≤ (N : ℝ) := by
    calc R * Q * T ≤ R * Q ^ 2 * T := by gcongr
      _ ≤ R * Q ^ 2 * T ^ 3 := by gcongr
      _ ≤ (N : ℝ) := hscale
  have hprod_le : 2 * (N : ℝ) * R * Q * T ≤ (2 * (N : ℝ)) ^ 2 := by
    calc 2 * (N : ℝ) * R * Q * T = 2 * (N : ℝ) * (R * Q * T) := by ring
      _ ≤ 2 * (N : ℝ) * (2 * (N : ℝ)) :=
          mul_le_mul_of_nonneg_left (hRQT_le_N.trans (by linarith)) (by positivity)
      _ = (2 * (N : ℝ)) ^ 2 := by ring
  have h2NRQT_ge1 : 1 ≤ 2 * (N : ℝ) * R * Q * T :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith) hR) hQ) hT
  have hlog2N_nn : 0 ≤ 1 + Real.log (2 * (N : ℝ)) :=
    add_nonneg zero_le_one (Real.log_nonneg (by linarith))
  have hlog_le : 1 + Real.log (2 * (N : ℝ) * R * Q * T) ≤ 2 * (1 + Real.log (2 * (N : ℝ))) := by
    have h1 := Real.log_le_log (by positivity : 0 < 2 * (N : ℝ) * R * Q * T) hprod_le
    rw [Real.log_pow] at h1; push_cast at h1; linarith
  have hpow11 : (1 + Real.log (2 * (N : ℝ) * R * Q * T)) ^ 11 ≤
      2 ^ 11 * (1 + Real.log (2 * (N : ℝ))) ^ 11 :=
    (pow_le_pow_left₀ (add_nonneg zero_le_one (Real.log_nonneg h2NRQT_ge1)) hlog_le 11).trans_eq
      (by ring)
  calc
    ‖CircleMethod.trigPoly (fun n ↦ (proofG N R Q T n * fejerWeight N n : ℂ)) 0 N α‖
      ≤ C * (max 1 (R * Q * T ^ 3)) ^ ε * (1 + Real.log (2 * (N : ℝ) * R * Q * T)) ^ 11 *
          ((N : ℝ) / Q + R * Q * T ^ 3) := hbound N R Q T α hN hR hQ hT hQN hα
    _ ≤ C * (max 1 (R * Q * T ^ 3)) ^ ε * (2 ^ 11 * (1 + Real.log (2 * (N : ℝ))) ^ 11) *
          (2 * ((N : ℝ) / Q)) := by gcongr; linarith
    _ = (2 ^ 12 * C) * (max 1 (R * Q * T ^ 3)) ^ ε * (1 + Real.log (2 * (N : ℝ))) ^ 11 *
          ((N : ℝ) / Q) := by ring

end Papers.arxiv_2609_14471

end
