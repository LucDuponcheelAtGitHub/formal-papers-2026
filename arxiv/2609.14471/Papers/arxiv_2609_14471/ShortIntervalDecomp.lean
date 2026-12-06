module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qijun Gu, Minh Quang Nguyên, "An explicit
   power-saving bound for Sárközy's Theorem on shifted primes, assuming GRH",
   arXiv:2609.14471, https://arxiv.org/abs/2609.14471. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import Papers.arxiv_2609_14471.ShortIntervalExpSum
public import Papers.arxiv_2609_14471.ShortIntervalMultSum
public import Papers.arxiv_2609_14471.ShortIntervalReduction

import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Squarefree
import Papers.arxiv_2609_14471.CoeffBounds
import Papers.arxiv_2609_14471.CoeffDefs
import Papers.arxiv_2609_14471.CoeffErrOne
import Papers.arxiv_2609_14471.CoeffEuler
import Papers.arxiv_2609_14471.CoprimeHarmonic

/-!
# Short-Interval Main-Term Bounds

This module completes the proof of Proposition 5.3 of Qijun Gu and
Minh Quang Nguyễn's conditional power-saving bound for Sárközy's theorem on shifted primes
(`arXiv:2609.14471v4`, `conditional_paper_v4.tex`, lines 775–784 and 1405–1434) under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2609_14471.shortIntervalMainHTwoZero_eq_zero_of_four_dvd`,
  `Papers.arxiv_2609_14471.shortIntervalMainHTwoZero_eq_of_odd`,
  `Papers.arxiv_2609_14471.shortIntervalMainHTwoZero_eq_of_two_mul_odd`,
  `Papers.arxiv_2609_14471.shortIntervalMainHZero_eq_mul_of_coprime`:
  Exact case formulas relating $H_0^{(2)}(q, a)$ and $H_0(q, a)$ to $H_0^{(1)}(q, a)$.
- `Papers.arxiv_2609_14471.shortIntervalMainHZero_lower_bound`,
  `Papers.arxiv_2609_14471.shortIntervalMainHZero_pos`,
  `Papers.arxiv_2609_14471.shortIntervalMainHZero_le_rpow`:
  Upper and lower bounds $q^{-1} \ll H_0(q, a) \ll_\varepsilon q^{-1 + \varepsilon}$.
- `Papers.arxiv_2609_14471.shortIntervalMainH_eq_HOne_add_HTwo`,
  `Papers.arxiv_2609_14471.norm_shortIntervalMainH_sub_mainHZero_le`,
  `Papers.arxiv_2609_14471.norm_shortIntervalMainH_sub_mainHZero_le_of_le`:
  Proposition 5.3, giving
  $\|H(q, a) - H_0(q, a)\| \ll_{\theta,\varepsilon} N^\varepsilon (Q^{-\theta} + T^{-\theta})$.

## Source correspondence

- `conditional_paper_v4.tex`, Section 5 (lines 775–784) and
  Section 6C (lines 1405–1434): Proposition 5.3.

## Formalization Notes

- On line 1430 of `conditional_paper_v4.tex`, the proof of Proposition 5.3 uses the missing-constant
  bound $\Theta_\ell(p) \le \ell^2$, which fails at $\ell = 1, p = 2$ ($\Theta_1(2) = 7$). Using
  $\Theta_\ell(p) \le 7 \ell^2$ (`localFactorTheta_le`) preserves the bound
  $H_0(q, a) \ll_\varepsilon q^{-1 + \varepsilon}$ (`shortIntervalMainHZero_le_rpow`).
- The bound in `norm_shortIntervalMainH_sub_mainHZero_le` relies on the repaired $q^\varepsilon$
  form of Proposition 6.11 (`abs_coeffSErrTwo_le_of_le`, `abs_coeffSErrTwoTwo_le_of_le`).
-/

public section

namespace Papers.arxiv_2609_14471

open scoped BigOperators

/-! ### Exact case formulas and upper/lower bounds for $H_0(q, a)$ -/

private lemma stdExp_int_div_two (a : ℤ) :
    CircleMethod.stdExp ((a : ℝ) / 2) = if Even a then (1 : ℂ) else (-1 : ℂ) := by
  by_cases ha : Even a
  · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h ha))]
    obtain ⟨k, rfl⟩ := ha
    have harg : ((k + k : ℤ) : ℝ) / 2 = ((k : ℤ) : ℝ) := by push_cast; ring
    rw [harg, CircleMethod.stdExp_intCast]
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (ha h))]
    obtain ⟨k, rfl⟩ := Int.not_even_iff_odd.mp ha
    have harg : ((2 * k + 1 : ℤ) : ℝ) / 2 = (1 / 2 : ℝ) + ((k : ℤ) : ℝ) := by push_cast; ring
    rw [harg, CircleMethod.stdExp_add_intCast, CircleMethod.stdExp_def]
    have hpi : (2 : ℂ) * Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ) = Real.pi * Complex.I := by
      push_cast; ring
    rw [hpi, Complex.exp_pi_mul_I]

private lemma stdExp_int_div_two_re_eq_cos (a : ℤ) :
    (CircleMethod.stdExp ((a : ℝ) / 2)).re = Real.cos (Real.pi * (a : ℝ)) := by
  rw [CircleMethod.stdExp_def]
  have harg : (2 : ℂ) * Real.pi * Complex.I * (((a : ℝ) / 2 : ℝ) : ℂ) =
      ((Real.pi * (a : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [harg, Complex.exp_ofReal_mul_I_re]

private lemma localFreeFactor_two_eq {q : ℕ} (hq2 : 2 ∣ q) (hq4 : ¬4 ∣ q) (a : ℤ) :
    localFreeFactor q 2 a = 7 - (CircleMethod.stdExp ((a : ℝ) / 2)).re := by
  have hm_odd : Odd (q / 2) := by
    rcases hq2 with ⟨m, rfl⟩
    rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2), ← Nat.not_even_iff_odd, even_iff_two_dvd]
    exact fun h2m ↦ hq4 (mul_dvd_mul_left 2 h2m)
  have hmod1 : Nat.modInvNat (q / 2) 2 = 1 := by
    have hcop : (q / 2).Coprime 2 :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr hm_odd.not_two_dvd_nat).symm
    have hm_inv := Nat.mul_modInvNat_modEq_one hcop
    have : NeZero 2 := ⟨by decide⟩
    have hlt : Nat.modInvNat (q / 2) 2 < 2 := Nat.modInvNat_lt (q / 2)
    rcases (by omega : Nat.modInvNat (q / 2) 2 = 0 ∨ Nat.modInvNat (q / 2) 2 = 1) with h0 | h1
    · rw [h0] at hm_inv
      have h2_dvd : 2 ∣ 1 := by simpa using hm_inv.symm.dvd
      exact absurd h2_dvd (by decide)
    · exact h1
  rw [localFreeFactor_def, hmod1, Nat.cast_one, mul_one]
  have hnum : (3 * ((2 : ℕ) : ℝ) ^ 2 - 3 * ((2 : ℕ) : ℝ) + 1) / (((2 : ℕ) : ℝ) - 1) ^ 2 = 7 := by
    norm_num
  have htwo : 2 * ((((2 : ℕ) : ℝ) - 1) / ((2 : ℕ) : ℝ)) = 1 := by norm_num
  have hpi : 2 * Real.pi * (a : ℝ) / ((2 : ℕ) : ℝ) = Real.pi * (a : ℝ) := by
    push_cast; ring
  rw [hnum, htwo, one_mul, hpi, ← stdExp_int_div_two_re_eq_cos]

/-- Exact vanishing $H_0^{(2)}(q, a) = 0$ when $4 \mid q$. -/
theorem shortIntervalMainHTwoZero_eq_zero_of_four_dvd {q : ℕ} (hq4 : 4 ∣ q) (a : ℤ) :
    shortIntervalMainHTwoZero q a = 0 := by
  rw [shortIntervalMainHTwoZero_def, ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inr hq4) h)]

/-- Exact relation $H_0^{(2)}(q, a) = \frac{1}{14} H_0^{(1)}(q, a)$ when $q$ is odd. -/
theorem shortIntervalMainHTwoZero_eq_of_odd {q : ℕ} (hq : Odd q) (a : ℤ) :
    shortIntervalMainHTwoZero q a = (1 / 14 : ℝ) * shortIntervalMainHOneZero q a := by
  have hq0 : q ≠ 0 := by rintro rfl; exact (by decide : ¬Odd 0) hq
  have hq4 : ¬4 ∣ q := fun h ↦ hq.not_two_dvd_nat (dvd_trans (by decide : 2 ∣ 4) h)
  rw [shortIntervalMainHTwoZero_def,
    ite_eq_right_iff.mpr (fun h ↦ by rcases h with rfl | h4 <;> contradiction),
    ite_eq_left_iff.mpr (fun h ↦ False.elim (h hq))]

/-- Exact relation $H_0^{(2)}(q, a) = \frac{e_2(a)}{2(7 - e_2(a))} H_0^{(1)}(q, a)$ when
$\nu_2(q) = 1$ (`2 ∣ q` and `¬4 ∣ q`). -/
theorem shortIntervalMainHTwoZero_eq_of_two_mul_odd {q : ℕ} (hq2 : 2 ∣ q) (hq4 : ¬4 ∣ q) (a : ℤ) :
    shortIntervalMainHTwoZero q a =
      ((CircleMethod.stdExp ((a : ℝ) / 2)).re /
          (2 * (7 - (CircleMethod.stdExp ((a : ℝ) / 2)).re))) *
        shortIntervalMainHOneZero q a := by
  have hq0 : q ≠ 0 := by intro h0; subst h0; exact hq4 (dvd_zero 4)
  have hodd_q : ¬Odd q := by rw [← Nat.not_even_iff_odd, not_not]; exact even_iff_two_dvd.mpr hq2
  let m := q / 2
  have hqm : q = 2 * m := (Nat.mul_div_cancel' hq2).symm
  have hm_odd : Odd m := by
    rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
    intro h2m
    exact hq4 (hqm ▸ mul_dvd_mul_left 2 h2m)
  have hm0 : m ≠ 0 := by rcases hm_odd with ⟨k, hk⟩; omega
  have h2not_m : ¬2 ∣ m := hm_odd.not_two_dvd_nat
  have h2nmem_m : 2 ∉ m.primeFactors := fun h ↦ h2not_m (Nat.dvd_of_mem_primeFactors h)
  have hpf_q : q.primeFactors = insert 2 m.primeFactors := by
    rw [hqm, Nat.primeFactors_mul (by decide) hm0, Nat.Prime.primeFactors Nat.prime_two,
      Finset.singleton_union]
  have hfac2 : q.factorization 2 = 1 := by
    rw [hqm, Nat.factorization_mul (by decide) hm0, Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_two,
      Nat.factorization_eq_zero_of_not_dvd h2not_m, add_zero]
  have hfac_m : ∀ p ∈ m.primeFactors, q.factorization p = m.factorization p := fun p hp ↦ by
    have hp2 : p ≠ 2 := fun h ↦ h2nmem_m (h ▸ hp)
    rw [hqm, Nat.factorization_mul (by decide) hm0, Finsupp.add_apply,
      Nat.Prime.factorization Nat.prime_two, Finsupp.single_eq_of_ne hp2, zero_add]
  have hfull_flt : q.primeFactors.filter (fun p ↦ 2 ≤ q.factorization p) =
      m.primeFactors.filter (fun p ↦ 2 ≤ m.factorization p) := by
    ext p
    simp only [hpf_q, Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hp, h2⟩
      · rw [hfac2] at h2; omega
      · exact ⟨hp, hfac_m p hp ▸ h2⟩
    · rintro ⟨hp, h2⟩
      exact ⟨Or.inr hp, (hfac_m p hp).symm ▸ h2⟩
  have hfree_flt : q.primeFactors.filter (fun p ↦ q.factorization p = 1) =
      insert 2 (m.primeFactors.filter (fun p ↦ m.factorization p = 1)) := by
    ext p
    simp only [hpf_q, Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hp, h1⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hp, hfac_m p hp ▸ h1⟩
    · rintro (rfl | ⟨hp, h1⟩)
      · exact ⟨Or.inl rfl, hfac2⟩
      · exact ⟨Or.inr hp, (hfac_m p hp).symm ▸ h1⟩
  have hprod_full :
      ∏ p ∈ q.primeFactors.filter (fun p ↦ 2 ≤ q.factorization p),
        localFactorTheta (q.factorization p) p =
      ∏ p ∈ m.primeFactors.filter (fun p ↦ 2 ≤ m.factorization p),
        localFactorTheta (m.factorization p) p := by
    rw [hfull_flt]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    rw [hfac_m p (Finset.mem_filter.mp hp).1]
  have h2_nmem_free : 2 ∉ m.primeFactors.filter (fun p ↦ m.factorization p = 1) :=
    fun h ↦ h2nmem_m (Finset.mem_filter.mp h).1
  have hprod_free :
      ∏ p ∈ q.primeFactors.filter (fun p ↦ q.factorization p = 1), localFreeFactor q p a =
      localFreeFactor q 2 a *
        ∏ p ∈ m.primeFactors.filter (fun p ↦ m.factorization p = 1), localFreeFactor q p a := by
    rw [hfree_flt, Finset.prod_insert h2_nmem_free]
  have hC_rel : eulerConstC q = (2 / 7 : ℝ) * eulerConstC m :=
    hqm ▸ eulerConstC_two_mul_of_odd hm_odd
  have he2_ne : 7 - (CircleMethod.stdExp ((a : ℝ) / 2)).re ≠ 0 := by
    rw [stdExp_int_div_two]; split_ifs <;> norm_num
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
  have hq_cast : (q : ℝ) = 2 * (m : ℝ) := by exact_mod_cast hqm
  rw [shortIntervalMainHTwoZero_def,
    ite_eq_right_iff.mpr (fun h ↦ by rcases h with rfl | h4 <;> contradiction),
    ite_eq_right_iff.mpr (fun h ↦ False.elim (hodd_q h)),
    shortIntervalMainHOneZero_def,
    ite_eq_right_iff.mpr (fun h ↦ False.elim (hq0 h))]
  change (CircleMethod.stdExp ((a : ℝ) / 2)).re * (eulerConstC m / (14 * (m : ℝ))) * _ * _ = _
  rw [hprod_full, hprod_free, hC_rel, localFreeFactor_two_eq hq2 hq4 a, hq_cast]
  field_simp [he2_ne, hm_ne]
  ring

private lemma one_le_localFreeFactor {q p : ℕ} (hp : p.Prime) (a : ℤ) :
    1 ≤ localFreeFactor q p a := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp_pos : (0 : ℝ) < p := by linarith
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  rw [localFreeFactor_def]
  have hcos : Real.cos (2 * Real.pi * (a : ℝ) * (Nat.modInvNat (q / p) p : ℝ) / (p : ℝ)) ≤ 1 :=
    Real.cos_le_one _
  have hmul_cos : 2 * (((p : ℝ) - 1) / (p : ℝ)) *
      Real.cos (2 * Real.pi * (a : ℝ) * (Nat.modInvNat (q / p) p : ℝ) / (p : ℝ)) ≤
      2 * (((p : ℝ) - 1) / (p : ℝ)) :=
    mul_le_of_le_one_right (by positivity) hcos
  have hdiff_nn : 0 ≤ (3 * (p : ℝ) ^ 2 - 3 * (p : ℝ) + 1) / ((p : ℝ) - 1) ^ 2 -
      2 * (((p : ℝ) - 1) / (p : ℝ)) - 1 := by
    have hnum : 0 ≤ 5 * (p : ℝ) ^ 2 - 6 * (p : ℝ) + 2 := by nlinarith
    have hid : (3 * (p : ℝ) ^ 2 - 3 * (p : ℝ) + 1) / ((p : ℝ) - 1) ^ 2 -
        2 * (((p : ℝ) - 1) / (p : ℝ)) - 1 =
        (5 * (p : ℝ) ^ 2 - 6 * (p : ℝ) + 2) / ((p : ℝ) * ((p : ℝ) - 1) ^ 2) := by
      field_simp [hp_pos.ne', hp1_pos.ne']
      ring
    rw [hid]
    exact div_nonneg hnum (by positivity)
  linarith

private lemma localFreeFactor_le_eight {q p : ℕ} (hp : p.Prime) (a : ℤ) :
    localFreeFactor q p a ≤ 8 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp_pos : (0 : ℝ) < p := by linarith
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  rw [localFreeFactor_def]
  have hcos : -1 ≤ Real.cos (2 * Real.pi * (a : ℝ) * (Nat.modInvNat (q / p) p : ℝ) / (p : ℝ)) :=
    Real.neg_one_le_cos _
  have hmul_cos : -(2 * (((p : ℝ) - 1) / (p : ℝ))) ≤ 2 * (((p : ℝ) - 1) / (p : ℝ)) *
      Real.cos (2 * Real.pi * (a : ℝ) * (Nat.modInvNat (q / p) p : ℝ) / (p : ℝ)) := by
    nlinarith [show (0 : ℝ) ≤ 2 * (((p : ℝ) - 1) / (p : ℝ)) by positivity]
  have hdiff_nn : 0 ≤ 8 - ((3 * (p : ℝ) ^ 2 - 3 * (p : ℝ) + 1) / ((p : ℝ) - 1) ^ 2 +
      2 * (((p : ℝ) - 1) / (p : ℝ))) := by
    have hq_quad : 0 ≤ 3 * (p : ℝ) ^ 2 - (p : ℝ) - 1 := by nlinarith
    have hnum : 0 ≤ ((p : ℝ) - 2) * (3 * (p : ℝ) ^ 2 - (p : ℝ) - 1) :=
      mul_nonneg (by linarith) hq_quad
    have hid : 8 - ((3 * (p : ℝ) ^ 2 - 3 * (p : ℝ) + 1) / ((p : ℝ) - 1) ^ 2 +
        2 * (((p : ℝ) - 1) / (p : ℝ))) =
        (((p : ℝ) - 2) * (3 * (p : ℝ) ^ 2 - (p : ℝ) - 1)) /
          ((p : ℝ) * ((p : ℝ) - 1) ^ 2) := by
      field_simp [hp_pos.ne', hp1_pos.ne']
      ring
    rw [hid]
    exact div_nonneg hnum (by positivity)
  linarith

private lemma shortIntervalMainHOneZero_lower {q : ℕ} (hq : 1 ≤ q) (a : ℤ) :
    (Real.log 2) ^ 3 / (q : ℝ) ≤ shortIntervalMainHOneZero q a := by
  have hq0 : q ≠ 0 := by omega
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  rw [shortIntervalMainHOneZero_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (hq0 h))]
  have hprod1 : 1 ≤ ∏ p ∈ q.primeFactors.filter (fun p ↦ 2 ≤ q.factorization p),
      localFactorTheta (q.factorization p) p := by
    have hle : ∏ _p ∈ q.primeFactors.filter (fun p ↦ 2 ≤ q.factorization p), (1 : ℝ) ≤
        ∏ p ∈ q.primeFactors.filter (fun p ↦ 2 ≤ q.factorization p),
          localFactorTheta (q.factorization p) p := by
      refine Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one) (fun p hp ↦ ?_)
      have hp_mem := Finset.mem_filter.mp hp
      have hp_pr := Nat.prime_of_mem_primeFactors hp_mem.1
      have h2 : 2 ≤ q.factorization p := hp_mem.2
      exact (by norm_num : (1 : ℝ) ≤ 3).trans (three_le_localFactorTheta (by omega) hp_pr.two_le)
    simpa using hle
  have hprod2 : 1 ≤ ∏ p ∈ q.primeFactors.filter (fun p ↦ q.factorization p = 1),
      localFreeFactor q p a := by
    have hle : ∏ _p ∈ q.primeFactors.filter (fun p ↦ q.factorization p = 1), (1 : ℝ) ≤
        ∏ p ∈ q.primeFactors.filter (fun p ↦ q.factorization p = 1),
          localFreeFactor q p a :=
      Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one) fun p hp ↦
        one_le_localFreeFactor (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1) a
    simpa using hle
  have hC_lo : (Real.log 2) ^ 3 / (q : ℝ) ≤ eulerConstC q / (q : ℝ) :=
    div_le_div_of_nonneg_right (eulerConstC_ge_log_two_cube q) hq_pos.le
  have hprod1_ge : eulerConstC q / (q : ℝ) ≤ (eulerConstC q / (q : ℝ)) *
      ∏ p ∈ q.primeFactors.filter (fun p ↦ 2 ≤ q.factorization p),
        localFactorTheta (q.factorization p) p :=
    le_mul_of_one_le_right (div_nonneg (eulerConstC_pos q).le hq_pos.le) hprod1
  exact hC_lo.trans (hprod1_ge.trans (le_mul_of_one_le_right
    (mul_nonneg (div_nonneg (eulerConstC_pos q).le hq_pos.le) (by linarith)) hprod2))

/-- Exact factor formula for $H_0(q, a)$ when $\gcd(a, q) = 1$ (Proposition 5.3 proof, lines
1411–1417): $H_0(q, a) = c_q H_0^{(1)}(q, a)$ where $c_q = \frac{15}{14}$ for $\nu_2(q) = 0$,
$\frac{15}{16}$ for $\nu_2(q) = 1$, and $1$ for $\nu_2(q) \ge 2$. -/
theorem shortIntervalMainHZero_eq_mul_of_coprime {q : ℕ} {a : ℤ}
    (hcop : Int.gcd a q = 1) :
    shortIntervalMainHZero q a =
      (if 4 ∣ q then (1 : ℝ) else if Odd q then (15 / 14 : ℝ) else (15 / 16 : ℝ)) *
        shortIntervalMainHOneZero q a := by
  rw [shortIntervalMainHZero_def]
  by_cases h4 : 4 ∣ q
  · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h h4)), one_mul,
      shortIntervalMainHTwoZero_eq_zero_of_four_dvd h4, add_zero]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h4)]
    by_cases hodd : Odd q
    · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hodd)),
        shortIntervalMainHTwoZero_eq_of_odd hodd]
      ring
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hodd)]
      have h2 : 2 ∣ q := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hodd)
      have hnot_even_a : ¬Even a := by
        intro ha
        have h2a : (2 : ℤ) ∣ a := even_iff_two_dvd.mp ha
        have h2q : (2 : ℤ) ∣ (q : ℤ) := by exact_mod_cast h2
        have h2g : 2 ∣ Int.gcd a q := Int.dvd_gcd h2a h2q
        rw [hcop] at h2g
        exact absurd h2g (by decide)
      have hre : (CircleMethod.stdExp ((a : ℝ) / 2)).re = -1 := by
        rw [stdExp_int_div_two, ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot_even_a h))]
        norm_num
      rw [shortIntervalMainHTwoZero_eq_of_two_mul_odd h2 h4 a, hre]
      ring

/-- Unconditional lower bound $H_0(q, a) \ge \frac{15}{16} \frac{(\log 2)^3}{q}$ for every
$q \ge 1$ and $a \in \mathbb{Z}$. -/
theorem shortIntervalMainHZero_lower_bound {q : ℕ} (hq : 1 ≤ q) (a : ℤ) :
    (15 / 16 : ℝ) * (Real.log 2) ^ 3 / (q : ℝ) ≤ shortIntervalMainHZero q a := by
  have h1_lo := shortIntervalMainHOneZero_lower hq a
  have h1_nn : 0 ≤ shortIntervalMainHOneZero q a := by
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    have hlog := pow_nonneg (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)) 3
    exact (div_nonneg hlog hq_pos.le).trans h1_lo
  have hratio : (15 / 16 : ℝ) * shortIntervalMainHOneZero q a ≤ shortIntervalMainHZero q a := by
    rw [shortIntervalMainHZero_def]
    by_cases h4 : 4 ∣ q
    · rw [shortIntervalMainHTwoZero_eq_zero_of_four_dvd h4, add_zero]
      linarith
    · by_cases hodd : Odd q
      · rw [shortIntervalMainHTwoZero_eq_of_odd hodd]
        linarith
      · have h2 : 2 ∣ q := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hodd)
        rw [shortIntervalMainHTwoZero_eq_of_two_mul_odd h2 h4 a, stdExp_int_div_two]
        split_ifs
        · norm_num; linarith
        · norm_num; linarith
  have hmul : (15 / 16 : ℝ) * ((Real.log 2) ^ 3 / (q : ℝ)) ≤
      (15 / 16 : ℝ) * shortIntervalMainHOneZero q a :=
    mul_le_mul_of_nonneg_left h1_lo (by positivity)
  linarith [show (15 / 16 : ℝ) * (Real.log 2) ^ 3 / (q : ℝ) =
    (15 / 16 : ℝ) * ((Real.log 2) ^ 3 / (q : ℝ)) by ring]

/-- Strict positivity $0 < H_0(q, a)$ for every $q \ge 1$ and $a \in \mathbb{Z}$. -/
theorem shortIntervalMainHZero_pos {q : ℕ} (hq : 1 ≤ q) (a : ℤ) :
    0 < shortIntervalMainHZero q a := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hlog : 0 < (Real.log 2) ^ 3 := pow_pos (Real.log_pos one_lt_two) 3
  exact lt_of_lt_of_le (by positivity) (shortIntervalMainHZero_lower_bound hq a)

/-- Sub-polynomial upper bound $H_0(q, a) \ll_\varepsilon q^{-1 + \varepsilon}$ for every
$\varepsilon > 0$, $q \ge 1$, and $a \in \mathbb{Z}$. -/
theorem shortIntervalMainHZero_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ}, 1 ≤ q → ∀ (a : ℤ),
      shortIntervalMainHZero q a ≤ C * (q : ℝ) ^ (-1 + ε) := by
  have hε5 : 0 < ε / 5 := by linarith
  let C_div := Nat.divisorRpowBoundConst (ε / 5)
  have hCdiv_pos : 0 < C_div := Nat.divisorRpowBoundConst_pos hε5
  have hC1_pos : 0 < eulerConstC 1 := eulerConstC_pos 1
  refine ⟨2 * eulerConstC 1 * C_div ^ 5, by positivity, fun {q} hq a ↦ ?_⟩
  have hq0 : q ≠ 0 := by omega
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  let Sfull := q.primeFactors.filter (fun p ↦ 2 ≤ q.factorization p)
  let Sfree := q.primeFactors.filter (fun p ↦ q.factorization p = 1)
  have hdisj : Disjoint Sfull Sfree := by
    rw [Finset.disjoint_filter]; intro p _ h1 h2; omega
  have hunion : Sfull ∪ Sfree = q.primeFactors := by
    ext p; simp only [Sfull, Sfree, Finset.mem_union, Finset.mem_filter, Nat.mem_primeFactors]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      have hpos : 0 < q.factorization p := h.1.factorization_pos_of_dvd hq0 h.2.1
      rcases (by omega : 2 ≤ q.factorization p ∨ q.factorization p = 1) with h2 | h1
      · exact Or.inl ⟨h, h2⟩
      · exact Or.inr ⟨h, h1⟩
  have hprod_full : ∏ p ∈ Sfull, localFactorTheta (q.factorization p) p ≤
      ∏ p ∈ Sfull, ((8 : ℝ) * ((q.factorization p + 1 : ℕ) : ℝ) ^ 2) := by
    refine Finset.prod_le_prod₀ (fun p hp ↦ ?_) (fun p hp ↦ ?_)
    · have hp' := Finset.mem_filter.mp hp
      have hp_pr := Nat.prime_of_mem_primeFactors hp'.1
      have h2 : 2 ≤ q.factorization p := hp'.2
      exact (by norm_num : (0 : ℝ) ≤ 3).trans (three_le_localFactorTheta (by omega) hp_pr.two_le)
    · have hp' := Finset.mem_filter.mp hp
      have hp_pr := Nat.prime_of_mem_primeFactors hp'.1
      have h2 : 2 ≤ q.factorization p := hp'.2
      have hle7 := localFactorTheta_le (by omega : 1 ≤ q.factorization p) hp_pr.two_le
      have hsq : ((q.factorization p : ℝ) ^ 2) ≤ ((q.factorization p + 1 : ℕ) : ℝ) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (by norm_cast; omega) 2
      nlinarith
  have hprod_free : ∏ p ∈ Sfree, localFreeFactor q p a ≤
      ∏ p ∈ Sfree, ((8 : ℝ) * ((q.factorization p + 1 : ℕ) : ℝ) ^ 2) := by
    refine Finset.prod_le_prod₀ (fun p hp ↦ ?_) (fun p hp ↦ ?_)
    · have hp_pr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
      exact zero_le_one.trans (one_le_localFreeFactor hp_pr a)
    · have hp_pr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
      have h8 := localFreeFactor_le_eight (q := q) hp_pr a
      have hge1 : (1 : ℝ) ≤ ((q.factorization p + 1 : ℕ) : ℝ) ^ 2 := by
        push_cast; nlinarith [show (0 : ℝ) ≤ q.factorization p by positivity]
      nlinarith
  have hprod1_nn : 0 ≤ ∏ p ∈ Sfull, localFactorTheta (q.factorization p) p := by
    refine Finset.prod_nonneg fun p hp ↦ ?_
    have hp' := Finset.mem_filter.mp hp
    have h2 : 2 ≤ q.factorization p := hp'.2
    exact (by norm_num : (0 : ℝ) ≤ 3).trans
      (three_le_localFactorTheta (by omega) (Nat.prime_of_mem_primeFactors hp'.1).two_le)
  have hprod2_nn : 0 ≤ ∏ p ∈ Sfree, localFreeFactor q p a :=
    Finset.prod_nonneg fun p hp ↦ zero_le_one.trans
      (one_le_localFreeFactor (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1) a)
  have htau_eq : (q.divisors.card : ℝ) =
      ∏ p ∈ q.primeFactors, ((q.factorization p + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.card_divisors hq0
  have h2_le_tau : ((2 : ℝ) ^ q.primeFactors.card) ≤ (q.divisors.card : ℝ) := by
    exact_mod_cast Nat.two_pow_card_primeFactors_le_card_divisors hq0
  have hprod_all :
      (∏ p ∈ Sfull, localFactorTheta (q.factorization p) p) *
        (∏ p ∈ Sfree, localFreeFactor q p a) ≤ (q.divisors.card : ℝ) ^ 5 := by
    calc (∏ p ∈ Sfull, localFactorTheta (q.factorization p) p) *
          (∏ p ∈ Sfree, localFreeFactor q p a)
        ≤ (∏ p ∈ Sfull, ((8 : ℝ) * ((q.factorization p + 1 : ℕ) : ℝ) ^ 2)) *
            (∏ p ∈ Sfree, ((8 : ℝ) * ((q.factorization p + 1 : ℕ) : ℝ) ^ 2)) :=
          mul_le_mul hprod_full hprod_free hprod2_nn (Finset.prod_nonneg fun _ _ ↦ by positivity)
      _ = ∏ p ∈ q.primeFactors, ((8 : ℝ) * ((q.factorization p + 1 : ℕ) : ℝ) ^ 2) := by
          rw [← Finset.prod_union hdisj, hunion]
      _ = (8 : ℝ) ^ q.primeFactors.card *
            (∏ p ∈ q.primeFactors, ((q.factorization p + 1 : ℕ) : ℝ)) ^ 2 := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, ← Finset.prod_pow]
      _ = ((2 : ℝ) ^ q.primeFactors.card) ^ 3 * (q.divisors.card : ℝ) ^ 2 := by
          rw [htau_eq, show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, ← pow_mul, mul_comm 3, pow_mul]
      _ ≤ (q.divisors.card : ℝ) ^ 3 * (q.divisors.card : ℝ) ^ 2 := by gcongr
      _ = (q.divisors.card : ℝ) ^ 5 := by ring
  have hdiv_rpow : (q.divisors.card : ℝ) ^ 5 ≤ C_div ^ 5 * (q : ℝ) ^ ε := by
    have hbd := Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow hε5 q
    calc (q.divisors.card : ℝ) ^ 5
        ≤ (C_div * (q : ℝ) ^ (ε / 5)) ^ 5 := pow_le_pow_left₀ (Nat.cast_nonneg _) hbd 5
      _ = C_div ^ 5 * ((q : ℝ) ^ (ε / 5)) ^ (5 : ℕ) := by rw [mul_pow]
      _ = C_div ^ 5 * (q : ℝ) ^ ε := by
          rw [← Real.rpow_natCast ((q : ℝ) ^ (ε / 5)) 5, ← Real.rpow_mul hq_pos.le]
          congr 2; push_cast; ring
  have h1_le : shortIntervalMainHOneZero q a ≤
      eulerConstC 1 * C_div ^ 5 * (q : ℝ) ^ (-1 + ε) := by
    rw [shortIntervalMainHOneZero_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (hq0 h))]
    have hC_le := div_le_div_of_nonneg_right (eulerConstC_le_one_apply q) hq_pos.le
    calc (eulerConstC q / (q : ℝ)) * (∏ p ∈ Sfull, localFactorTheta (q.factorization p) p) *
          (∏ p ∈ Sfree, localFreeFactor q p a)
        = (eulerConstC q / (q : ℝ)) * ((∏ p ∈ Sfull, localFactorTheta (q.factorization p) p) *
            (∏ p ∈ Sfree, localFreeFactor q p a)) := by ring
      _ ≤ (eulerConstC 1 / (q : ℝ)) * (q.divisors.card : ℝ) ^ 5 :=
          mul_le_mul hC_le hprod_all (mul_nonneg hprod1_nn hprod2_nn) (by positivity)
      _ ≤ (eulerConstC 1 / (q : ℝ)) * (C_div ^ 5 * (q : ℝ) ^ ε) := by gcongr
      _ = eulerConstC 1 * C_div ^ 5 * ((q : ℝ) ^ (-1 : ℝ) * (q : ℝ) ^ ε) := by
          rw [Real.rpow_neg_one]; ring
      _ = eulerConstC 1 * C_div ^ 5 * (q : ℝ) ^ (-1 + ε) := by rw [← Real.rpow_add hq_pos]
  have h1_nn : 0 ≤ shortIntervalMainHOneZero q a := by
    rw [shortIntervalMainHOneZero_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (hq0 h))]
    exact mul_nonneg (mul_nonneg (div_nonneg (eulerConstC_pos q).le hq_pos.le) hprod1_nn) hprod2_nn
  have htot_le : shortIntervalMainHZero q a ≤ 2 * shortIntervalMainHOneZero q a := by
    rw [shortIntervalMainHZero_def]
    by_cases h4 : 4 ∣ q
    · rw [shortIntervalMainHTwoZero_eq_zero_of_four_dvd h4]; linarith
    · by_cases hodd : Odd q
      · rw [shortIntervalMainHTwoZero_eq_of_odd hodd]; linarith
      · have h2 : 2 ∣ q := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hodd)
        rw [shortIntervalMainHTwoZero_eq_of_two_mul_odd h2 h4 a, stdExp_int_div_two]
        split_ifs <;> [norm_num; norm_num] <;> linarith
  exact htot_le.trans ((mul_le_mul_of_nonneg_left h1_le zero_le_two).trans_eq (by ring))

/-! ### Decomposition $H(q, a) = H_0(q, a) + \mathcal{E}$ -/

/-- Exact decomposition $H(q, a) = H^{(1)}(q, a) + H^{(2)}(q, a)$ for all parameters. -/
theorem shortIntervalMainH_eq_HOne_add_HTwo (R Q T : ℝ) (q : ℕ) (a : ℤ) :
    shortIntervalMainH R Q T q a =
      shortIntervalMainHOne R Q T q a + shortIntervalMainHTwo R Q T q a :=
  (shortIntervalMainH_def R Q T q a).trans (shortIntervalMainHOne_add_two R Q T q a).symm

private lemma norm_mainHOne_sub_mainHOneZero_le {θ ε C₀ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hε : 0 < ε) (hC₀ : 0 < C₀) :
    ∃ (K : ℕ) (C : ℝ), 0 < C ∧ ∀ {R Q T : ℝ}, 1 ≤ R → 1 ≤ Q → Q ≤ C₀ * R → 1 ≤ T →
      ∀ {q : ℕ}, 1 ≤ q → ∀ (a : ℤ),
        ‖shortIntervalMainHOne R Q T q a - (shortIntervalMainHOneZero q a : ℂ)‖ ≤
          C * (q : ℝ) ^ ε *
            (Q ^ (-θ) + (1 + Real.log R) ^ K * (1 + Real.log Q) ^ K * T ^ (-θ)) := by
  obtain ⟨K, C₁, hC₁, hE1⟩ := abs_coeffSErrOne_le hθ0 hθ1 (half_pos hε)
  obtain ⟨C₂, hC₂, hE2⟩ := abs_coeffSErrTwo_le_of_le hθ0 hθ1 (half_pos hε) hC₀
  have hε6 : 0 < ε / 6 := by linarith
  let C_div := Nat.divisorRpowBoundConst (ε / 6)
  have hCdiv_pos : 0 < C_div := Nat.divisorRpowBoundConst_pos hε6
  refine ⟨K, C_div ^ 3 * (C₁ + C₂), by positivity,
    fun {R Q T} hR hQ hQR hT {q} hq a ↦ ?_⟩
  have hq0 : q ≠ 0 := by omega
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  let mainSum : ℂ := ∑ t ∈ natReducedTripleSet q,
    (coeffSMainOne t.1 t.2.1 t.2.2 : ℂ) *
      CircleMethod.stdExp ((a : ℝ) * (Nat.modInvNat (t.2.1 * t.2.2) t.1 : ℝ) / (t.1 : ℝ)) *
      CircleMethod.stdExp (-(a : ℝ) * (Nat.modInvNat (t.1 * t.2.2) t.2.1 : ℝ) / (t.2.1 : ℝ))
  have hmain_eq : mainSum = (shortIntervalMainHOneZero q a : ℂ) := by
    have hterm : ∀ t ∈ natReducedTripleSet q,
        (coeffSMainOne t.1 t.2.1 t.2.2 : ℂ) *
          CircleMethod.stdExp ((a : ℝ) * (Nat.modInvNat (t.2.1 * t.2.2) t.1 : ℝ) / (t.1 : ℝ)) *
          CircleMethod.stdExp (-(a : ℝ) * (Nat.modInvNat (t.1 * t.2.2) t.2.1 : ℝ) / (t.2.1 : ℝ)) =
        ((eulerConstC q : ℝ) : ℂ) *
          (CircleMethod.stdExp ((a : ℝ) * (Nat.modInvNat (t.2.1 * t.2.2) t.1 : ℝ) / (t.1 : ℝ)) *
            CircleMethod.stdExp (-(a : ℝ) * (Nat.modInvNat (t.1 * t.2.2) t.2.1 : ℝ) / (t.2.1 : ℝ)) *
            ((multFuncH (t.1 * t.2.1) * multFuncK t.2.2 : ℝ) : ℂ)) := by
      intro t ht
      have hpos := mem_natReducedTripleSet_props hq ht
      have ht' := Finset.mem_filter.mp (natReducedTripleSet_def q ▸ ht)
      have hprod := (mem_natTripleMulSet_iff hq).mp ht'.1
      rcases ht'.2 with ⟨_, hc12, hc23, hc13⟩
      rw [coeffSMainOne_eq hpos.1 hpos.2.1 hpos.2.2.1 hpos.2.2.2.1 hpos.2.2.2.2 hc12 hc23 hc13,
        hprod]
      push_cast; ring
    dsimp only [mainSum]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_reducedTriple_exp_mainTerm_eq hq a,
      shortIntervalMainHOneZero_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (hq0 h))]
    push_cast; ring
  have hsub : shortIntervalMainHOne R Q T q a - (shortIntervalMainHOneZero q a : ℂ) =
      ∑ t ∈ natReducedTripleSet q,
        ((coeffSErrOne R Q T t.1 t.2.1 t.2.2 + coeffSErrTwo R Q t.1 t.2.1 t.2.2 : ℝ) : ℂ) *
          CircleMethod.stdExp ((a : ℝ) * (Nat.modInvNat (t.2.1 * t.2.2) t.1 : ℝ) / (t.1 : ℝ)) *
          CircleMethod.stdExp (-(a : ℝ) * (Nat.modInvNat (t.1 * t.2.2) t.2.1 : ℝ) / (t.2.1 : ℝ))
            := by
    rw [shortIntervalMainHOne_eq_reduced_sum R Q T hq a, ← hmain_eq]
    dsimp only [mainSum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have hpos := mem_natReducedTripleSet_props hq ht
    rw [coeffSOne_eq_add_err hR hQ T hpos.1 hpos.2.1 t.2.2]
    push_cast; ring
  have hcard : ((natReducedTripleSet q).card : ℝ) ≤ C_div ^ 3 * (q : ℝ) ^ (ε / 2) := by
    have hsub_box : natReducedTripleSet q ⊆ q.divisors ×ˢ (q.divisors ×ˢ q.divisors) := by
      intro t ht
      exact Finset.mem_filter.mp (Finset.mem_filter.mp ht).1 |>.1
    have hnat : (natReducedTripleSet q).card ≤ q.divisors.card ^ 3 := by
      calc (natReducedTripleSet q).card
          ≤ (q.divisors ×ˢ (q.divisors ×ˢ q.divisors)).card := Finset.card_le_card hsub_box
        _ = q.divisors.card ^ 3 := by simp only [Finset.card_product]; ring
    have hbd := Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow hε6 q
    calc ((natReducedTripleSet q).card : ℝ)
        ≤ (q.divisors.card : ℝ) ^ 3 := by exact_mod_cast hnat
      _ ≤ (C_div * (q : ℝ) ^ (ε / 6)) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hbd 3
      _ = C_div ^ 3 * ((q : ℝ) ^ (ε / 6)) ^ (3 : ℕ) := by rw [mul_pow]
      _ = C_div ^ 3 * (q : ℝ) ^ (ε / 2) := by
          rw [← Real.rpow_natCast ((q : ℝ) ^ (ε / 6)) 3, ← Real.rpow_mul hq_pos.le]
          congr 2; push_cast; ring
  have hterm_bd : ∀ t ∈ natReducedTripleSet q,
      ‖((coeffSErrOne R Q T t.1 t.2.1 t.2.2 + coeffSErrTwo R Q t.1 t.2.1 t.2.2 : ℝ) : ℂ) *
          CircleMethod.stdExp ((a : ℝ) * (Nat.modInvNat (t.2.1 * t.2.2) t.1 : ℝ) / (t.1 : ℝ)) *
          CircleMethod.stdExp (-(a : ℝ) * (Nat.modInvNat (t.1 * t.2.2) t.2.1 : ℝ) / (t.2.1 : ℝ))‖ ≤
        (q : ℝ) ^ (ε / 2) *
          (C₂ * Q ^ (-θ) + C₁ * (1 + Real.log R) ^ K * (1 + Real.log Q) ^ K * T ^ (-θ)) := by
    intro t ht
    rw [norm_mul, norm_mul, CircleMethod.norm_stdExp, CircleMethod.norm_stdExp,
      mul_one, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have ht' := Finset.mem_filter.mp (natReducedTripleSet_def q ▸ ht)
    have hprod := (mem_natTripleMulSet_iff hq).mp ht'.1
    rcases ht'.2 with ⟨_, hc12, hc23, hc13⟩
    have hpos := mem_natReducedTripleSet_props hq ht
    have hq3_le : (t.2.2 : ℝ) ≤ (q : ℝ) := by
      exact_mod_cast hprod ▸ Nat.le_mul_of_pos_left t.2.2 (Nat.mul_pos hpos.1 hpos.2.1)
    have h1 := hE1 hR hQ hT hpos.1 hpos.2.1 hpos.2.2.1
    have h1_le : |coeffSErrOne R Q T t.1 t.2.1 t.2.2| ≤
        C₁ * (q : ℝ) ^ (ε / 2) * (1 + Real.log R) ^ K * (1 + Real.log Q) ^ K * T ^ (-θ) := by
      have hq3_rpow : (t.2.2 : ℝ) ^ (ε / 2) ≤ (q : ℝ) ^ (ε / 2) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hq3_le (by positivity)
      have hlogR_nn : 0 ≤ 1 + Real.log R := add_nonneg zero_le_one (Real.log_nonneg hR)
      have hlogQ_nn : 0 ≤ 1 + Real.log Q := add_nonneg zero_le_one (Real.log_nonneg hQ)
      calc |coeffSErrOne R Q T t.1 t.2.1 t.2.2|
          ≤ C₁ * T ^ (-θ) * (t.2.2 : ℝ) ^ (ε / 2) *
              (1 + Real.log R) ^ K * (1 + Real.log Q) ^ K := h1
        _ ≤ C₁ * T ^ (-θ) * (q : ℝ) ^ (ε / 2) *
              (1 + Real.log R) ^ K * (1 + Real.log Q) ^ K := by gcongr
        _ = C₁ * (q : ℝ) ^ (ε / 2) * (1 + Real.log R) ^ K * (1 + Real.log Q) ^ K *
              T ^ (-θ) := by ring
    have h2 := hE2 R Q (by linarith) (by linarith) hQR hpos.1 hpos.2.1 hpos.2.2.1
      hpos.2.2.2.1 hpos.2.2.2.2 hc12 hc23 hc13
    rw [hprod] at h2
    have hq_th_div : (q : ℝ) ^ θ / (q : ℝ) ≤ 1 := by
      rw [div_le_one hq_pos]
      calc (q : ℝ) ^ θ ≤ (q : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hq) hθ1.le
        _ = (q : ℝ) := Real.rpow_one _
    have h2_le : |coeffSErrTwo R Q t.1 t.2.1 t.2.2| ≤ C₂ * (q : ℝ) ^ (ε / 2) * Q ^ (-θ) := by
      calc |coeffSErrTwo R Q t.1 t.2.1 t.2.2|
          ≤ C₂ * ((q : ℝ) ^ (ε / 2) / (q : ℝ)) * ((q : ℝ) / Q) ^ θ := h2
        _ = C₂ * (q : ℝ) ^ (ε / 2) * ((q : ℝ) ^ θ / (q : ℝ)) * Q ^ (-θ) := by
            rw [Real.div_rpow hq_pos.le (by linarith : 0 ≤ Q), Real.rpow_neg (by linarith : 0 ≤ Q)]
            ring
        _ ≤ C₂ * (q : ℝ) ^ (ε / 2) * 1 * Q ^ (-θ) := by gcongr
        _ = C₂ * (q : ℝ) ^ (ε / 2) * Q ^ (-θ) := by ring
    exact (abs_add_le _ _).trans (by linarith)
  rw [hsub]
  have hsum_bd := (norm_sum_le _ _).trans (Finset.sum_le_sum hterm_bd)
  rw [Finset.sum_const, nsmul_eq_mul] at hsum_bd
  have hrhs_nn : 0 ≤ (q : ℝ) ^ (ε / 2) *
      (C₂ * Q ^ (-θ) + C₁ * (1 + Real.log R) ^ K * (1 + Real.log Q) ^ K * T ^ (-θ)) := by
    have hlogR : 0 ≤ 1 + Real.log R := add_nonneg zero_le_one (Real.log_nonneg hR)
    have hlogQ : 0 ≤ 1 + Real.log Q := add_nonneg zero_le_one (Real.log_nonneg hQ)
    positivity
  have hq_eps : (q : ℝ) ^ (ε / 2) * (q : ℝ) ^ (ε / 2) = (q : ℝ) ^ ε := by
    rw [← Real.rpow_add hq_pos, add_halves]
  have h1_le : C_div ^ 3 * C₁ ≤ C_div ^ 3 * (C₁ + C₂) := by
    have := hC₂.le; nlinarith [pow_nonneg hCdiv_pos.le 3]
  have h2_le : C_div ^ 3 * C₂ ≤ C_div ^ 3 * (C₁ + C₂) := by
    have := hC₁.le; nlinarith [pow_nonneg hCdiv_pos.le 3]
  calc ‖∑ t ∈ natReducedTripleSet q, _‖
      ≤ ((natReducedTripleSet q).card : ℝ) * ((q : ℝ) ^ (ε / 2) *
          (C₂ * Q ^ (-θ) + C₁ * (1 + Real.log R) ^ K * (1 + Real.log Q) ^ K * T ^ (-θ))) :=
        hsum_bd
    _ ≤ (C_div ^ 3 * (q : ℝ) ^ (ε / 2)) * ((q : ℝ) ^ (ε / 2) *
          (C₂ * Q ^ (-θ) + C₁ * (1 + Real.log R) ^ K * (1 + Real.log Q) ^ K * T ^ (-θ))) :=
        mul_le_mul_of_nonneg_right hcard hrhs_nn
    _ = (q : ℝ) ^ ε * (C_div ^ 3 * C₂ * Q ^ (-θ) +
          C_div ^ 3 * C₁ * (1 + Real.log R) ^ K * (1 + Real.log Q) ^ K * T ^ (-θ)) := by
        rw [← hq_eps]; ring
    _ ≤ C_div ^ 3 * (C₁ + C₂) * (q : ℝ) ^ ε *
          (Q ^ (-θ) + (1 + Real.log R) ^ K * (1 + Real.log Q) ^ K * T ^ (-θ)) := by
        have hq_nn : 0 ≤ (q : ℝ) ^ ε := Real.rpow_nonneg hq_pos.le _
        have hQ_nn : 0 ≤ Q ^ (-θ) := Real.rpow_nonneg (by linarith) _
        have hT_nn : 0 ≤ T ^ (-θ) := Real.rpow_nonneg (by linarith) _
        have hlogR : 0 ≤ 1 + Real.log R := add_nonneg zero_le_one (Real.log_nonneg hR)
        have hlogQ : 0 ≤ 1 + Real.log Q := add_nonneg zero_le_one (Real.log_nonneg hQ)
        nlinarith [mul_le_mul_of_nonneg_right h2_le hQ_nn,
          mul_le_mul_of_nonneg_right h1_le
            (mul_nonneg (mul_nonneg (pow_nonneg hlogR K) (pow_nonneg hlogQ K)) hT_nn)]

private lemma norm_mainHTwo_sub_mainHTwoZero_le {θ ε C₀ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hε : 0 < ε) (hC₀ : 0 < C₀) :
    ∃ (K : ℕ) (C : ℝ), 0 < C ∧ ∀ {R Q T : ℝ}, 1 ≤ R → 1 ≤ Q → Q ≤ C₀ * R → 1 ≤ T →
      ∀ {q : ℕ}, 1 ≤ q → ∀ (a : ℤ),
        ‖shortIntervalMainHTwo R Q T q a - (shortIntervalMainHTwoZero q a : ℂ)‖ ≤
          C * (q : ℝ) ^ ε *
            (Q ^ (-θ) + (1 + Real.log R) ^ K * (1 + Real.log Q) ^ K * T ^ (-θ)) := by
  obtain ⟨K, C₁, hC₁, hE1⟩ := abs_coeffSErrOneTwo_le hθ0 hθ1 (half_pos hε)
  obtain ⟨C₂, hC₂, hE2⟩ := abs_coeffSErrTwoTwo_le_of_le hθ0 hθ1 (half_pos hε) hC₀
  have hε6 : 0 < ε / 6 := by linarith
  let C_div := Nat.divisorRpowBoundConst (ε / 6)
  have hCdiv_pos : 0 < C_div := Nat.divisorRpowBoundConst_pos hε6
  refine ⟨K, C_div ^ 3 * (C₁ + C₂), by positivity,
    fun {R Q T} hR hQ hQR hT {q} hq a ↦ ?_⟩
  have hlogR_nn : 0 ≤ 1 + Real.log R := add_nonneg zero_le_one (Real.log_nonneg hR)
  have hlogQ_nn : 0 ≤ 1 + Real.log Q := add_nonneg zero_le_one (Real.log_nonneg hQ)
  have hQ_nn : 0 ≤ Q ^ (-θ) := Real.rpow_nonneg (by linarith) _
  have hT_nn : 0 ≤ T ^ (-θ) := Real.rpow_nonneg (by linarith) _
  have hcard_le : ∀ {k : ℕ}, 1 ≤ k →
      ((natReducedTripleSet k).card : ℝ) ≤ C_div ^ 3 * (k : ℝ) ^ (ε / 2) := fun {k} hk ↦ by
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hsub_box : natReducedTripleSet k ⊆ k.divisors ×ˢ (k.divisors ×ˢ k.divisors) := by
      intro t ht; exact Finset.mem_filter.mp (Finset.mem_filter.mp ht).1 |>.1
    have hnat : (natReducedTripleSet k).card ≤ k.divisors.card ^ 3 := by
      calc (natReducedTripleSet k).card
          ≤ (k.divisors ×ˢ (k.divisors ×ˢ k.divisors)).card := Finset.card_le_card hsub_box
        _ = k.divisors.card ^ 3 := by simp only [Finset.card_product]; ring
    have hbd := Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow hε6 k
    calc ((natReducedTripleSet k).card : ℝ)
        ≤ (k.divisors.card : ℝ) ^ 3 := by exact_mod_cast hnat
      _ ≤ (C_div * (k : ℝ) ^ (ε / 6)) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hbd 3
      _ = C_div ^ 3 * ((k : ℝ) ^ (ε / 6)) ^ (3 : ℕ) := by rw [mul_pow]
      _ = C_div ^ 3 * (k : ℝ) ^ (ε / 2) := by
          rw [← Real.rpow_natCast ((k : ℝ) ^ (ε / 6)) 3, ← Real.rpow_mul hk_pos.le]
          congr 2; push_cast; ring
  have herr_sum : ∀ {k : ℕ} (hk : Odd k) (g : ℕ × ℕ × ℕ → ℂ),
      (∀ t ∈ natReducedTripleSet k, ‖g t‖ = 1) →
      ‖∑ t ∈ natReducedTripleSet k,
          ((coeffSErrOneTwo R Q T t.1 t.2.1 t.2.2 +
              coeffSErrTwoTwo R Q t.1 t.2.1 t.2.2 : ℝ) : ℂ) * g t‖ ≤
        C_div ^ 3 * (C₁ + C₂) * (k : ℝ) ^ ε *
          (Q ^ (-θ) + (1 + Real.log R) ^ K * (1 + Real.log Q) ^ K * T ^ (-θ)) := by
    intro k hk g hg
    have hk1 : 1 ≤ k := by rcases hk with ⟨n, rfl⟩; omega
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
    have hterm : ∀ t ∈ natReducedTripleSet k,
        ‖((coeffSErrOneTwo R Q T t.1 t.2.1 t.2.2 +
              coeffSErrTwoTwo R Q t.1 t.2.1 t.2.2 : ℝ) : ℂ) * g t‖ ≤
          (k : ℝ) ^ (ε / 2) *
            (C₂ * Q ^ (-θ) + C₁ * (1 + Real.log R) ^ K * (1 + Real.log Q) ^ K * T ^ (-θ)) := by
      intro t ht
      rw [norm_mul, hg t ht, mul_one, Complex.norm_real, Real.norm_eq_abs]
      have ht' := Finset.mem_filter.mp (natReducedTripleSet_def k ▸ ht)
      have hprod := (mem_natTripleMulSet_iff hk1).mp ht'.1
      rcases ht'.2 with ⟨_, hc12, hc23, hc13⟩
      have hpos := mem_natReducedTripleSet_props hk1 ht
      have hodd_prod : Odd (t.1 * t.2.1 * t.2.2) := hprod.symm ▸ hk
      have hodd1 : Odd t.1 := Odd.of_dvd_nat hodd_prod (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      have hodd2 : Odd t.2.1 := Odd.of_dvd_nat hodd_prod (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
      have hodd3 : Odd t.2.2 := Odd.of_dvd_nat hodd_prod (dvd_mul_left _ _)
      have hk3_le : (t.2.2 : ℝ) ≤ (k : ℝ) := by
        exact_mod_cast hprod ▸ Nat.le_mul_of_pos_left t.2.2 (Nat.mul_pos hpos.1 hpos.2.1)
      have h1 := hE1 hR hQ hT hpos.1 hpos.2.1 hpos.2.2.1
      have h1_le : |coeffSErrOneTwo R Q T t.1 t.2.1 t.2.2| ≤
          C₁ * (k : ℝ) ^ (ε / 2) * (1 + Real.log R) ^ K * (1 + Real.log Q) ^ K * T ^ (-θ) := by
        have hk3_rpow : (t.2.2 : ℝ) ^ (ε / 2) ≤ (k : ℝ) ^ (ε / 2) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hk3_le (by positivity)
        calc |coeffSErrOneTwo R Q T t.1 t.2.1 t.2.2|
            ≤ C₁ * T ^ (-θ) * (t.2.2 : ℝ) ^ (ε / 2) *
                (1 + Real.log R) ^ K * (1 + Real.log Q) ^ K := h1
          _ ≤ C₁ * T ^ (-θ) * (k : ℝ) ^ (ε / 2) *
                (1 + Real.log R) ^ K * (1 + Real.log Q) ^ K := by gcongr
          _ = C₁ * (k : ℝ) ^ (ε / 2) * (1 + Real.log R) ^ K * (1 + Real.log Q) ^ K *
                T ^ (-θ) := by ring
      have h2 := hE2 R Q (by linarith) (by linarith) hQR hpos.1 hpos.2.1 hpos.2.2.1
        hpos.2.2.2.1 hpos.2.2.2.2 hodd1 hodd2 hodd3 hc12 hc23 hc13
      rw [hprod] at h2
      have hk_th_div : (k : ℝ) ^ θ / (k : ℝ) ≤ 1 := by
        rw [div_le_one hk_pos]
        calc (k : ℝ) ^ θ ≤ (k : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hk1) hθ1.le
          _ = (k : ℝ) := Real.rpow_one _
      have h2_le : |coeffSErrTwoTwo R Q t.1 t.2.1 t.2.2| ≤ C₂ * (k : ℝ) ^ (ε / 2) * Q ^ (-θ) := by
        calc |coeffSErrTwoTwo R Q t.1 t.2.1 t.2.2|
            ≤ C₂ * ((k : ℝ) ^ (ε / 2) / (k : ℝ)) * ((k : ℝ) / Q) ^ θ := h2
          _ = C₂ * (k : ℝ) ^ (ε / 2) * ((k : ℝ) ^ θ / (k : ℝ)) * Q ^ (-θ) := by
              rw [Real.div_rpow hk_pos.le (by linarith : 0 ≤ Q),
                Real.rpow_neg (by linarith : 0 ≤ Q)]
              ring
          _ ≤ C₂ * (k : ℝ) ^ (ε / 2) * 1 * Q ^ (-θ) := by gcongr
          _ = C₂ * (k : ℝ) ^ (ε / 2) * Q ^ (-θ) := by ring
      exact (abs_add_le _ _).trans (by linarith)
    have hsum_bd := (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
    rw [Finset.sum_const, nsmul_eq_mul] at hsum_bd
    have hrhs_nn : 0 ≤ (k : ℝ) ^ (ε / 2) *
        (C₂ * Q ^ (-θ) + C₁ * (1 + Real.log R) ^ K * (1 + Real.log Q) ^ K * T ^ (-θ)) := by
      positivity
    have hk_eps : (k : ℝ) ^ (ε / 2) * (k : ℝ) ^ (ε / 2) = (k : ℝ) ^ ε := by
      rw [← Real.rpow_add hk_pos, add_halves]
    have h1_le : C_div ^ 3 * C₁ ≤ C_div ^ 3 * (C₁ + C₂) := by
      have := hC₂.le; nlinarith [pow_nonneg hCdiv_pos.le 3]
    have h2_le : C_div ^ 3 * C₂ ≤ C_div ^ 3 * (C₁ + C₂) := by
      have := hC₁.le; nlinarith [pow_nonneg hCdiv_pos.le 3]
    calc ‖∑ t ∈ natReducedTripleSet k, _‖
        ≤ ((natReducedTripleSet k).card : ℝ) * ((k : ℝ) ^ (ε / 2) *
            (C₂ * Q ^ (-θ) + C₁ * (1 + Real.log R) ^ K * (1 + Real.log Q) ^ K * T ^ (-θ))) :=
          hsum_bd
      _ ≤ (C_div ^ 3 * (k : ℝ) ^ (ε / 2)) * ((k : ℝ) ^ (ε / 2) *
            (C₂ * Q ^ (-θ) + C₁ * (1 + Real.log R) ^ K * (1 + Real.log Q) ^ K * T ^ (-θ))) :=
          mul_le_mul_of_nonneg_right (hcard_le hk1) hrhs_nn
      _ = (k : ℝ) ^ ε * (C_div ^ 3 * C₂ * Q ^ (-θ) +
            C_div ^ 3 * C₁ * (1 + Real.log R) ^ K * (1 + Real.log Q) ^ K * T ^ (-θ)) := by
          rw [← hk_eps]; ring
      _ ≤ C_div ^ 3 * (C₁ + C₂) * (k : ℝ) ^ ε *
            (Q ^ (-θ) + (1 + Real.log R) ^ K * (1 + Real.log Q) ^ K * T ^ (-θ)) := by
          have hk_nn : 0 ≤ (k : ℝ) ^ ε := Real.rpow_nonneg hk_pos.le _
          nlinarith [mul_le_mul_of_nonneg_right h2_le hQ_nn,
            mul_le_mul_of_nonneg_right h1_le
              (mul_nonneg (mul_nonneg (pow_nonneg hlogR_nn K) (pow_nonneg hlogQ_nn K)) hT_nn)]
  by_cases h4 : 4 ∣ q
  · rw [shortIntervalMainHTwo_eq_zero_of_four_dvd R Q T h4 a,
      shortIntervalMainHTwoZero_eq_zero_of_four_dvd h4 a, Complex.ofReal_zero, sub_self, norm_zero]
    positivity
  · by_cases hodd : Odd q
    · have hq0 : q ≠ 0 := by omega
      let main2Sum : ℂ := ∑ t ∈ natReducedTripleSet q,
        (coeffSMainTwo t.1 t.2.1 t.2.2 : ℂ) *
          CircleMethod.stdExp ((a : ℝ) * (Nat.modInvNat (t.2.1 * t.2.2) t.1 : ℝ) / (t.1 : ℝ)) *
          CircleMethod.stdExp (-(a : ℝ) * (Nat.modInvNat (t.1 * t.2.2) t.2.1 : ℝ) / (t.2.1 : ℝ))
      have hmain2_eq : main2Sum = (shortIntervalMainHTwoZero q a : ℂ) := by
        have hterm : ∀ t ∈ natReducedTripleSet q,
            (coeffSMainTwo t.1 t.2.1 t.2.2 : ℂ) *
              CircleMethod.stdExp ((a : ℝ) * (Nat.modInvNat (t.2.1 * t.2.2) t.1 : ℝ) / (t.1 : ℝ)) *
              CircleMethod.stdExp (-(a : ℝ) * (Nat.modInvNat (t.1 * t.2.2) t.2.1 : ℝ) /
                (t.2.1 : ℝ)) =
            (((1 / 14 : ℝ) * eulerConstC q : ℝ) : ℂ) *
              (CircleMethod.stdExp ((a : ℝ) * (Nat.modInvNat (t.2.1 * t.2.2) t.1 : ℝ) / (t.1 : ℝ)) *
                CircleMethod.stdExp (-(a : ℝ) * (Nat.modInvNat (t.1 * t.2.2) t.2.1 : ℝ) /
                  (t.2.1 : ℝ)) *
                ((multFuncH (t.1 * t.2.1) * multFuncK t.2.2 : ℝ) : ℂ)) := by
          intro t ht
          have ht' := Finset.mem_filter.mp (natReducedTripleSet_def q ▸ ht)
          have hprod := (mem_natTripleMulSet_iff hq).mp ht'.1
          rcases ht'.2 with ⟨_, hc12, hc23, hc13⟩
          have hpos := mem_natReducedTripleSet_props hq ht
          have hodd_p : Odd (t.1 * t.2.1 * t.2.2) := hprod.symm ▸ hodd
          have ho1 : Odd t.1 := Odd.of_dvd_nat hodd_p (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
          have ho2 : Odd t.2.1 := Odd.of_dvd_nat hodd_p (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
          have ho3 : Odd t.2.2 := Odd.of_dvd_nat hodd_p (dvd_mul_left _ _)
          rw [coeffSMainTwo_eq hpos.1 hpos.2.1 hpos.2.2.1 hpos.2.2.2.1 hpos.2.2.2.2
              ho1 ho2 ho3 hc12 hc23 hc13,
            coeffSMainOne_eq hpos.1 hpos.2.1 hpos.2.2.1 hpos.2.2.2.1 hpos.2.2.2.2
              hc12 hc23 hc13, hprod]
          push_cast; ring
        dsimp only [main2Sum]
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_reducedTriple_exp_mainTerm_eq hq a,
          shortIntervalMainHTwoZero_eq_of_odd hodd, shortIntervalMainHOneZero_def,
          ite_eq_right_iff.mpr (fun h ↦ False.elim (hq0 h))]
        push_cast; ring
      have hsub : shortIntervalMainHTwo R Q T q a - (shortIntervalMainHTwoZero q a : ℂ) =
          ∑ t ∈ natReducedTripleSet q,
            ((coeffSErrOneTwo R Q T t.1 t.2.1 t.2.2 +
                coeffSErrTwoTwo R Q t.1 t.2.1 t.2.2 : ℝ) : ℂ) *
              (CircleMethod.stdExp ((a : ℝ) * (Nat.modInvNat (t.2.1 * t.2.2) t.1 : ℝ) / (t.1 : ℝ)) *
                CircleMethod.stdExp (-(a : ℝ) * (Nat.modInvNat (t.1 * t.2.2) t.2.1 : ℝ) /
                  (t.2.1 : ℝ))) := by
        rw [shortIntervalMainHTwo_eq_reduced_sum_of_odd R Q T hodd a, ← hmain2_eq]
        dsimp only [main2Sum]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        have ht' := Finset.mem_filter.mp (natReducedTripleSet_def q ▸ ht)
        have hprod := (mem_natTripleMulSet_iff hq).mp ht'.1
        have hodd_p : Odd (t.1 * t.2.1 * t.2.2) := hprod.symm ▸ hodd
        have ho1 : Odd t.1 := Odd.of_dvd_nat hodd_p (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
        have ho2 : Odd t.2.1 := Odd.of_dvd_nat hodd_p (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
        have ho3 : Odd t.2.2 := Odd.of_dvd_nat hodd_p (dvd_mul_left _ _)
        rw [coeffSTwo_eq_add_err hR hQ T ho1 ho2 ho3]
        push_cast; ring
      rw [hsub]
      exact herr_sum hodd
        (fun t ↦
          CircleMethod.stdExp ((a : ℝ) * (Nat.modInvNat (t.2.1 * t.2.2) t.1 : ℝ) / (t.1 : ℝ)) *
          CircleMethod.stdExp
            (-(a : ℝ) * (Nat.modInvNat (t.1 * t.2.2) t.2.1 : ℝ) / (t.2.1 : ℝ)))
        (fun t _ ↦ by rw [norm_mul, CircleMethod.norm_stdExp, CircleMethod.norm_stdExp, mul_one])
    · have h2 : 2 ∣ q := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hodd)
      let m := q / 2
      have hqm : 2 * m = q := Nat.mul_div_cancel' h2
      have hm_odd : Odd m := by
        rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
        exact fun h2m ↦ h4 (hqm ▸ mul_dvd_mul_left 2 h2m)
      have hm1 : 1 ≤ m := by rcases hm_odd with ⟨k, hk⟩; omega
      have hq0 : q ≠ 0 := by omega
      let main2Sum : ℂ := CircleMethod.stdExp ((a : ℝ) / 2) *
        ∑ t ∈ natReducedTripleSet m,
          (coeffSMainTwo t.1 t.2.1 t.2.2 : ℂ) *
            CircleMethod.stdExp
              ((a : ℝ) * (Nat.modInvNat (2 * t.2.1 * t.2.2) t.1 : ℝ) / (t.1 : ℝ)) *
            CircleMethod.stdExp
              (-(a : ℝ) * (Nat.modInvNat (2 * t.1 * t.2.2) t.2.1 : ℝ) / (t.2.1 : ℝ))
      have hmain2_eq : main2Sum = (shortIntervalMainHTwoZero q a : ℂ) := by
        have hterm : ∀ t ∈ natReducedTripleSet m,
            (coeffSMainTwo t.1 t.2.1 t.2.2 : ℂ) *
              CircleMethod.stdExp
                ((a : ℝ) * (Nat.modInvNat (2 * t.2.1 * t.2.2) t.1 : ℝ) / (t.1 : ℝ)) *
              CircleMethod.stdExp
                (-(a : ℝ) * (Nat.modInvNat (2 * t.1 * t.2.2) t.2.1 : ℝ) / (t.2.1 : ℝ)) =
            (((1 / 14 : ℝ) * eulerConstC m : ℝ) : ℂ) *
              (CircleMethod.stdExp
                  ((a : ℝ) * (Nat.modInvNat (2 * t.2.1 * t.2.2) t.1 : ℝ) / (t.1 : ℝ)) *
                CircleMethod.stdExp
                  (-(a : ℝ) * (Nat.modInvNat (2 * t.1 * t.2.2) t.2.1 : ℝ) / (t.2.1 : ℝ)) *
                ((multFuncH (t.1 * t.2.1) * multFuncK t.2.2 : ℝ) : ℂ)) := by
          intro t ht
          have ht' := Finset.mem_filter.mp (natReducedTripleSet_def m ▸ ht)
          have hprod := (mem_natTripleMulSet_iff hm1).mp ht'.1
          rcases ht'.2 with ⟨_, hc12, hc23, hc13⟩
          have hpos := mem_natReducedTripleSet_props hm1 ht
          have hodd_p : Odd (t.1 * t.2.1 * t.2.2) := hprod.symm ▸ hm_odd
          have ho1 : Odd t.1 := Odd.of_dvd_nat hodd_p (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
          have ho2 : Odd t.2.1 := Odd.of_dvd_nat hodd_p (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
          have ho3 : Odd t.2.2 := Odd.of_dvd_nat hodd_p (dvd_mul_left _ _)
          rw [coeffSMainTwo_eq hpos.1 hpos.2.1 hpos.2.2.1 hpos.2.2.2.1 hpos.2.2.2.2
              ho1 ho2 ho3 hc12 hc23 hc13,
            coeffSMainOne_eq hpos.1 hpos.2.1 hpos.2.2.1 hpos.2.2.2.1 hpos.2.2.2.2
              hc12 hc23 hc13, hprod]
          push_cast; ring
        have he2_real : CircleMethod.stdExp ((a : ℝ) / 2) =
            ((CircleMethod.stdExp ((a : ℝ) / 2)).re : ℂ) := by
          rw [stdExp_int_div_two]
          split_ifs <;> simp
        have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        calc main2Sum
            = CircleMethod.stdExp ((a : ℝ) / 2) *
                (((1 / 14 : ℝ) * eulerConstC m : ℝ) : ℂ) *
                (((1 / (m : ℝ) : ℝ) *
                  (∏ p ∈ m.primeFactors.filter (fun p ↦ 2 ≤ m.factorization p),
                    localFactorTheta (m.factorization p) p) *
                  (∏ p ∈ m.primeFactors.filter (fun p ↦ m.factorization p = 1),
                    localFreeFactor (2 * m) p a) : ℝ) : ℂ) := by
              dsimp only [main2Sum]
              rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
                sum_reducedTriple_exp_mainTerm_two_mul_odd_eq hm_odd a]
              ring
          _ = (((CircleMethod.stdExp ((a : ℝ) / 2)).re * (eulerConstC m / (14 * (m : ℝ))) *
                (∏ p ∈ m.primeFactors.filter (fun p ↦ 2 ≤ m.factorization p),
                  localFactorTheta (m.factorization p) p) *
                (∏ p ∈ m.primeFactors.filter (fun p ↦ m.factorization p = 1),
                  localFreeFactor q p a) : ℝ) : ℂ) := by
              rw [he2_real, hqm, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
              congr 1
              simp only [Complex.ofReal_re]
              field_simp [hm_ne]
          _ = (shortIntervalMainHTwoZero q a : ℂ) := by
              rw [shortIntervalMainHTwoZero_def,
                ite_eq_right_iff.mpr (fun h ↦ by rcases h with rfl | h4' <;> contradiction),
                ite_eq_right_iff.mpr (fun h ↦ False.elim (hodd h))]
      have hsub : shortIntervalMainHTwo R Q T q a - (shortIntervalMainHTwoZero q a : ℂ) =
          CircleMethod.stdExp ((a : ℝ) / 2) *
            ∑ t ∈ natReducedTripleSet m,
              ((coeffSErrOneTwo R Q T t.1 t.2.1 t.2.2 +
                  coeffSErrTwoTwo R Q t.1 t.2.1 t.2.2 : ℝ) : ℂ) *
                (CircleMethod.stdExp
                    ((a : ℝ) * (Nat.modInvNat (2 * t.2.1 * t.2.2) t.1 : ℝ) / (t.1 : ℝ)) *
                  CircleMethod.stdExp
                    (-(a : ℝ) * (Nat.modInvNat (2 * t.1 * t.2.2) t.2.1 : ℝ) / (t.2.1 : ℝ))) := by
        rw [← hqm, shortIntervalMainHTwo_eq_reduced_sum_of_two_mul_odd R Q T hm_odd a]
        rw [hqm, ← hmain2_eq]
        dsimp only [main2Sum]
        rw [← mul_sub, ← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        have ht' := Finset.mem_filter.mp (natReducedTripleSet_def m ▸ ht)
        have hprod := (mem_natTripleMulSet_iff hm1).mp ht'.1
        have hodd_p : Odd (t.1 * t.2.1 * t.2.2) := hprod.symm ▸ hm_odd
        have ho1 : Odd t.1 := Odd.of_dvd_nat hodd_p (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
        have ho2 : Odd t.2.1 := Odd.of_dvd_nat hodd_p (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
        have ho3 : Odd t.2.2 := Odd.of_dvd_nat hodd_p (dvd_mul_left _ _)
        rw [coeffSTwo_eq_add_err hR hQ T ho1 ho2 ho3]
        push_cast; ring
      rw [hsub, norm_mul, CircleMethod.norm_stdExp, one_mul]
      have hm_le_q : (m : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : m ≤ q)
      have hm_rpow : (m : ℝ) ^ ε ≤ (q : ℝ) ^ ε :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hm_le_q hε.le
      refine (herr_sum hm_odd
        (fun t ↦
          CircleMethod.stdExp ((a : ℝ) * (Nat.modInvNat (2 * t.2.1 * t.2.2) t.1 : ℝ) / (t.1 : ℝ)) *
          CircleMethod.stdExp
            (-(a : ℝ) * (Nat.modInvNat (2 * t.1 * t.2.2) t.2.1 : ℝ) / (t.2.1 : ℝ)))
        (fun t _ ↦ by
          rw [norm_mul, CircleMethod.norm_stdExp, CircleMethod.norm_stdExp, mul_one])).trans ?_
      gcongr

/-- General error bound in Proposition 5.3 with explicit logarithmic
factors in $R$ and $Q$: for any $0 < \theta < 1$, $\varepsilon > 0$, $C_0 > 0$, there exist $K$ and
$C > 0$ such that for $R, Q \ge 1$ with $Q \le C_0 R$, $T \ge 1$, $q \ge 1$, and $a \in \mathbb{Z}$,
$\|H(q, a) - H_0(q, a)\| \le C q^\varepsilon \left(Q^{-\theta} +
(1 + \log R)^K (1 + \log Q)^K T^{-\theta}\right)$. -/
theorem norm_shortIntervalMainH_sub_mainHZero_le {θ ε C₀ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hε : 0 < ε) (hC₀ : 0 < C₀) :
    ∃ (K : ℕ) (C : ℝ), 0 < C ∧ ∀ {R Q T : ℝ}, 1 ≤ R → 1 ≤ Q → Q ≤ C₀ * R → 1 ≤ T →
      ∀ {q : ℕ}, 1 ≤ q → ∀ (a : ℤ),
        ‖shortIntervalMainH R Q T q a - (shortIntervalMainHZero q a : ℂ)‖ ≤
          C * (q : ℝ) ^ ε *
            (Q ^ (-θ) + (1 + Real.log R) ^ K * (1 + Real.log Q) ^ K * T ^ (-θ)) := by
  obtain ⟨K₁, C₁, hC₁, hbd1⟩ := norm_mainHOne_sub_mainHOneZero_le hθ0 hθ1 hε hC₀
  obtain ⟨K₂, C₂, hC₂, hbd2⟩ := norm_mainHTwo_sub_mainHTwoZero_le hθ0 hθ1 hε hC₀
  refine ⟨max K₁ K₂, C₁ + C₂, by positivity,
    fun {R Q T} hR hQ hQR hT {q} hq a ↦ ?_⟩
  have hq_nn : 0 ≤ (q : ℝ) ^ ε := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hQ_nn : 0 ≤ Q ^ (-θ) := Real.rpow_nonneg (by linarith) _
  have hT_nn : 0 ≤ T ^ (-θ) := Real.rpow_nonneg (by linarith) _
  have hlogR1 : 1 ≤ 1 + Real.log R := by linarith [Real.log_nonneg hR]
  have hlogQ1 : 1 ≤ 1 + Real.log Q := by linarith [Real.log_nonneg hQ]
  have hK1_le : (1 + Real.log R) ^ K₁ * (1 + Real.log Q) ^ K₁ ≤
      (1 + Real.log R) ^ max K₁ K₂ * (1 + Real.log Q) ^ max K₁ K₂ :=
    mul_le_mul (pow_le_pow_right₀ hlogR1 (le_max_left K₁ K₂))
      (pow_le_pow_right₀ hlogQ1 (le_max_left K₁ K₂)) (by positivity) (by positivity)
  have hK2_le : (1 + Real.log R) ^ K₂ * (1 + Real.log Q) ^ K₂ ≤
      (1 + Real.log R) ^ max K₁ K₂ * (1 + Real.log Q) ^ max K₁ K₂ :=
    mul_le_mul (pow_le_pow_right₀ hlogR1 (le_max_right K₁ K₂))
      (pow_le_pow_right₀ hlogQ1 (le_max_right K₁ K₂)) (by positivity) (by positivity)
  have htri : ‖shortIntervalMainH R Q T q a - (shortIntervalMainHZero q a : ℂ)‖ ≤
      ‖shortIntervalMainHOne R Q T q a - (shortIntervalMainHOneZero q a : ℂ)‖ +
        ‖shortIntervalMainHTwo R Q T q a - (shortIntervalMainHTwoZero q a : ℂ)‖ := by
    rw [shortIntervalMainH_eq_HOne_add_HTwo, shortIntervalMainHZero_def, Complex.ofReal_add,
      show (shortIntervalMainHOne R Q T q a + shortIntervalMainHTwo R Q T q a) -
          ((shortIntervalMainHOneZero q a : ℂ) + (shortIntervalMainHTwoZero q a : ℂ)) =
        (shortIntervalMainHOne R Q T q a - (shortIntervalMainHOneZero q a : ℂ)) +
          (shortIntervalMainHTwo R Q T q a - (shortIntervalMainHTwoZero q a : ℂ)) by ring]
    exact norm_add_le _ _
  have hb1 := (hbd1 hR hQ hQR hT hq a).trans (by gcongr :
    C₁ * (q : ℝ) ^ ε * (Q ^ (-θ) + (1 + Real.log R) ^ K₁ * (1 + Real.log Q) ^ K₁ * T ^ (-θ)) ≤
      C₁ * (q : ℝ) ^ ε *
        (Q ^ (-θ) + (1 + Real.log R) ^ max K₁ K₂ * (1 + Real.log Q) ^ max K₁ K₂ * T ^ (-θ)))
  have hb2 := (hbd2 hR hQ hQR hT hq a).trans (by gcongr :
    C₂ * (q : ℝ) ^ ε * (Q ^ (-θ) + (1 + Real.log R) ^ K₂ * (1 + Real.log Q) ^ K₂ * T ^ (-θ)) ≤
      C₂ * (q : ℝ) ^ ε *
        (Q ^ (-θ) + (1 + Real.log R) ^ max K₁ K₂ * (1 + Real.log Q) ^ max K₁ K₂ * T ^ (-θ)))
  exact htri.trans ((add_le_add hb1 hb2).trans_eq (by ring))

/-- Scale-specialized error bound in Proposition 5.3:
for any $0 < \theta < 1$, $\varepsilon > 0$, $C_0 > 0$, there exists $C > 0$ such that
whenever $1 \le R, Q, q \le N$ with $Q \le C_0 R$, $1 \le T$, and $a \in \mathbb{Z}$,
$\|H(q, a) - H_0(q, a)\| \le C N^\varepsilon (Q^{-\theta} + T^{-\theta})$. -/
theorem norm_shortIntervalMainH_sub_mainHZero_le_of_le {θ ε C₀ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hε : 0 < ε) (hC₀ : 0 < C₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ}, 1 ≤ N → ∀ {R Q T : ℝ},
      1 ≤ R → R ≤ (N : ℝ) → 1 ≤ Q → Q ≤ (N : ℝ) → Q ≤ C₀ * R → 1 ≤ T →
      ∀ {q : ℕ}, 1 ≤ q → (q : ℝ) ≤ (N : ℝ) → ∀ (a : ℤ),
        ‖shortIntervalMainH R Q T q a - (shortIntervalMainHZero q a : ℂ)‖ ≤
          C * (N : ℝ) ^ ε * (Q ^ (-θ) + T ^ (-θ)) := by
  obtain ⟨K, C₁, hC₁, hbd⟩ := norm_shortIntervalMainH_sub_mainHZero_le hθ0 hθ1 (half_pos hε) hC₀
  let C_log : ℝ := (1 + ((2 * K : ℕ) + 1 : ℝ) / (ε / 2)) ^ (2 * K)
  have hClog_base : 1 ≤ 1 + ((2 * K : ℕ) + 1 : ℝ) / (ε / 2) := by
    have hdiv_nn : (0 : ℝ) ≤ ((2 * K : ℕ) + 1 : ℝ) / (ε / 2) := by positivity
    linarith
  have hClog_ge1 : 1 ≤ C_log := one_le_pow₀ hClog_base
  refine ⟨C₁ * C_log, by positivity,
    fun {N} hN {R Q T} hR hRN hQ hQN hQR hT {q} hq hqN a ↦ ?_⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hlog := prod_one_add_log_pow_le_rpow K (half_pos hε) hR hRN hQ hQN
  have hq_rpow : (q : ℝ) ^ (ε / 2) ≤ (N : ℝ) ^ (ε / 2) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) hqN (by positivity)
  have hN_eps2_ge1 : 1 ≤ (N : ℝ) ^ (ε / 2) :=
    Real.one_le_rpow (by exact_mod_cast hN) (by positivity)
  have hQ_nn : 0 ≤ Q ^ (-θ) := Real.rpow_nonneg (by linarith) _
  have hT_nn : 0 ≤ T ^ (-θ) := Real.rpow_nonneg (by linarith) _
  have h1 : C₁ * (q : ℝ) ^ (ε / 2) * Q ^ (-θ) ≤ C₁ * C_log * (N : ℝ) ^ ε * Q ^ (-θ) := by
    have hq_le_N_eps : (q : ℝ) ^ (ε / 2) ≤ (N : ℝ) ^ ε := by
      have heps_eq : (N : ℝ) ^ ε = (N : ℝ) ^ (ε / 2) * (N : ℝ) ^ (ε / 2) := by
        rw [← Real.rpow_add hN_pos, add_halves]
      rw [heps_eq]
      exact hq_rpow.trans (le_mul_of_one_le_right (by positivity) hN_eps2_ge1)
    have hq_log : (q : ℝ) ^ (ε / 2) ≤ C_log * (N : ℝ) ^ ε :=
      hq_le_N_eps.trans (le_mul_of_one_le_left (by positivity) hClog_ge1)
    calc C₁ * (q : ℝ) ^ (ε / 2) * Q ^ (-θ)
        ≤ C₁ * (C_log * (N : ℝ) ^ ε) * Q ^ (-θ) := by gcongr
      _ = C₁ * C_log * (N : ℝ) ^ ε * Q ^ (-θ) := by ring
  have h2 : C₁ * (q : ℝ) ^ (ε / 2) * ((1 + Real.log R) ^ K * (1 + Real.log Q) ^ K * T ^ (-θ)) ≤
      C₁ * C_log * (N : ℝ) ^ ε * T ^ (-θ) := by
    have hN_eps : (q : ℝ) ^ (ε / 2) * ((1 + Real.log R) ^ K * (1 + Real.log Q) ^ K) ≤
        C_log * (N : ℝ) ^ ε := by
      have heps_eq : (N : ℝ) ^ ε = (N : ℝ) ^ (ε / 2) * (N : ℝ) ^ (ε / 2) := by
        rw [← Real.rpow_add hN_pos, add_halves]
      have hlogR_nn : 0 ≤ 1 + Real.log R := add_nonneg zero_le_one (Real.log_nonneg hR)
      have hlogQ_nn : 0 ≤ 1 + Real.log Q := add_nonneg zero_le_one (Real.log_nonneg hQ)
      calc (q : ℝ) ^ (ε / 2) * ((1 + Real.log R) ^ K * (1 + Real.log Q) ^ K)
          ≤ (N : ℝ) ^ (ε / 2) * (C_log * (N : ℝ) ^ (ε / 2)) :=
            mul_le_mul hq_rpow hlog
              (mul_nonneg (pow_nonneg hlogR_nn K) (pow_nonneg hlogQ_nn K)) (by positivity)
        _ = C_log * ((N : ℝ) ^ (ε / 2) * (N : ℝ) ^ (ε / 2)) := by ring
        _ = C_log * (N : ℝ) ^ ε := by rw [heps_eq]
    calc C₁ * (q : ℝ) ^ (ε / 2) * ((1 + Real.log R) ^ K * (1 + Real.log Q) ^ K * T ^ (-θ))
        = C₁ * ((q : ℝ) ^ (ε / 2) * ((1 + Real.log R) ^ K * (1 + Real.log Q) ^ K)) * T ^ (-θ) := by
          ring
      _ ≤ C₁ * (C_log * (N : ℝ) ^ ε) * T ^ (-θ) := by gcongr
      _ = C₁ * C_log * (N : ℝ) ^ ε * T ^ (-θ) := by ring
  refine (hbd hR hQ hQR hT hq a).trans ?_
  calc C₁ * (q : ℝ) ^ (ε / 2) *
        (Q ^ (-θ) + (1 + Real.log R) ^ K * (1 + Real.log Q) ^ K * T ^ (-θ))
      = C₁ * (q : ℝ) ^ (ε / 2) * Q ^ (-θ) +
          C₁ * (q : ℝ) ^ (ε / 2) *
            ((1 + Real.log R) ^ K * (1 + Real.log Q) ^ K * T ^ (-θ)) := by ring
    _ ≤ C₁ * C_log * (N : ℝ) ^ ε * Q ^ (-θ) + C₁ * C_log * (N : ℝ) ^ ε * T ^ (-θ) :=
        add_le_add h1 h2
    _ = C₁ * C_log * (N : ℝ) ^ ε * (Q ^ (-θ) + T ^ (-θ)) := by ring

end Papers.arxiv_2609_14471

end
