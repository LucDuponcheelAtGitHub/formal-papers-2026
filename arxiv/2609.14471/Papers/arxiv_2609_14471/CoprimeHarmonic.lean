module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qijun Gu, Minh Quang Nguyên, "An explicit
   power-saving bound for Sárközy's Theorem on shifted primes, assuming GRH",
   arXiv:2609.14471v2, https://arxiv.org/abs/2609.14471. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Papers.arxiv_2609_14471.Defs

import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient
import Mathlib.Data.Nat.Squarefree

/-!
# Sieve Divisor Sums, Coprime Harmonic Sums, and Local Euler Factors for `arXiv:2609.14471v2`

This module formalizes the sieve-weight divisor identities, the truncated
coprime harmonic sum $L_X(d)$, the
triple-divisor reciprocal sum $\gamma(\kappa)$, the local Euler factors $\Xi_\ell(p)$ and
$\Theta_\ell(p)$, and the multiplicative product approximant $\widetilde{\gamma}(\kappa)$ from
Section 6 of `conditional_paper_v4.tex`.

## Main declarations

- `Papers.arxiv_2609_14471.sum_sieveLambda_div_eq`,
  `Papers.arxiv_2609_14471.sum_sieveLambda_two_mul_div_eq`:
  Exact divisor sums of $\lambda_X(d)/d$ and $\lambda_X(2d)/(2d)$.
- `Papers.arxiv_2609_14471.coprimeHarmonicSum`,
  `Papers.arxiv_2609_14471.coprimeHarmonicSum_sub_abs_le`,
  `Papers.arxiv_2609_14471.coprimeHarmonicSum_approx`:
  Truncated harmonic sum $L_X(d) = \sum_{X \le n \le 2X,\, (n,d)=1} 1/n$ and asymptotic
  $L_X(d) = \frac{\varphi(d)}{d} \log 2 + O(\min(1, \tau(d)/X))$.
- `Papers.arxiv_2609_14471.gammaSum`,
  `Papers.arxiv_2609_14471.localFactorXi`,
  `Papers.arxiv_2609_14471.gammaApprox`,
  `Papers.arxiv_2609_14471.localFactorTheta`:
  The triple-divisor sum $\gamma(\kappa)$, local Euler factors $\Xi_\ell(p)$ and $\Theta_\ell(p)$,
  and product approximant $\widetilde{\gamma}(\kappa)$, together with $\Xi_0(p) = 1$,
  $\Xi_1(p) = 1 - (1 - 1/p)^3$, $\Xi_1(2) = 7/8$, $3 \le \Theta_\ell(p) \le 7 \ell^2$,
  $\Theta_1(2) = 7$, and
  $\widetilde{\gamma}(\kappa) - \widetilde{\gamma}(2\kappa) = \frac{1}{8}\widetilde{\gamma}(\kappa)$
  for odd $\kappa$.

## Source correspondence

- `conditional_paper_v4.tex`, Section 6 (lines 964–1025, 1430).

## Formalization Notes

- In the proof of Proposition 5.1 (line 1430 of `conditional_paper_v4.tex`), the upper bound
  $\Theta_\ell(p) \le \ell^2$ omits a constant factor since $\Theta_1(2) = 7 > 1^2$
  (`localFactorTheta_one_two_eq_seven`); the sharp constant bound is $\Theta_\ell(p) \le 7 \ell^2$
  for all $\ell \ge 1$ and $p \ge 2$ (`localFactorTheta_le`).
-/

public section

namespace Papers.arxiv_2609_14471

open scoped BigOperators

/-! ### Sieve-weight sums (Lemma 6.2) -/

private lemma sum_divisors_moebius_div_eq {k : ℕ} :
    (∑ d ∈ k.divisors, (ArithmeticFunction.moebius (k / d) : ℝ)) =
      if k = 1 then 1 else 0 := by
  have hcast : (∑ d ∈ k.divisors, (ArithmeticFunction.moebius (k / d) : ℝ)) =
      ((∑ d ∈ k.divisors, ArithmeticFunction.moebius (k / d) : ℤ) : ℝ) := by
    push_cast; rfl
  rw [hcast, Nat.sum_div_divisors k ArithmeticFunction.moebius,
    ← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.moebius_mul_coe_zeta,
    ArithmeticFunction.one_apply]
  split_ifs <;> norm_num

/-- Floor-indexed divisor sum of $\lambda_X(d)/d$: for $\ell \ge 1$ and $X \in \mathbb{R}$,
$\sum_{1 \le d \le \lfloor X \rfloor_+,\, \ell \mid d} \frac{\lambda_X(d)}{d}
  = \frac{\mu(\ell)}{\varphi(\ell)} \mathbf{1}_{\ell \le \lfloor X \rfloor_+}$. -/
theorem sum_sieveLambda_div_eq_floor {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (X : ℝ) :
    ∑ d ∈ (Finset.Icc 1 ⌊X⌋₊).filter (ℓ ∣ ·), sieveLambda X d / (d : ℝ) =
      if ℓ ≤ ⌊X⌋₊ then (ArithmeticFunction.moebius ℓ : ℝ) / (ℓ.totient : ℝ) else 0 := by
  have hexpand :
      ∑ d ∈ (Finset.Icc 1 ⌊X⌋₊).filter (ℓ ∣ ·), sieveLambda X d / (d : ℝ) =
        ∑ d ∈ Finset.Icc 1 ⌊X⌋₊, ∑ k ∈ Finset.Icc 1 ⌊X⌋₊,
          if ℓ ∣ d ∧ d ∣ k then
            (ArithmeticFunction.moebius k : ℝ) / (k.totient : ℝ) *
              (ArithmeticFunction.moebius (k / d) : ℝ)
          else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd_ne : d ≠ 0 := by have := (Finset.mem_Icc.mp hd).1; omega
    split_ifs with hℓd
    · rw [sieveLambda_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (hd_ne h)),
        mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hd_ne), Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hdk : d ∣ k <;> simp [hℓd, hdk]
    · exact (Finset.sum_eq_zero fun k _ ↦
        ite_eq_right_iff.mpr fun h ↦ False.elim (hℓd h.1)).symm
  rw [hexpand, Finset.sum_comm]
  have hinner : ∀ k ∈ Finset.Icc 1 ⌊X⌋₊,
      (∑ d ∈ Finset.Icc 1 ⌊X⌋₊,
        if ℓ ∣ d ∧ d ∣ k then
          (ArithmeticFunction.moebius k : ℝ) / (k.totient : ℝ) *
            (ArithmeticFunction.moebius (k / d) : ℝ)
        else 0) =
      if k = ℓ then (ArithmeticFunction.moebius ℓ : ℝ) / (ℓ.totient : ℝ) else 0 := by
    intro k hk
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkX⟩
    by_cases hℓk : ℓ ∣ k
    · obtain ⟨k', rfl⟩ := hℓk
      have hk'1 : 1 ≤ k' := Nat.pos_of_mul_pos_left hk1
      have hflt : (Finset.Icc 1 ⌊X⌋₊).filter (fun d ↦ ℓ ∣ d ∧ d ∣ ℓ * k') =
          k'.divisors.image (ℓ * ·) := by
        ext d
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Nat.mem_divisors]
        constructor
        · rintro ⟨_, ⟨d', rfl⟩, hdk⟩
          exact ⟨d', ⟨(Nat.mul_dvd_mul_iff_left hℓ).mp hdk, by omega⟩, rfl⟩
        · rintro ⟨d', ⟨hd'k', _⟩, rfl⟩
          exact ⟨⟨Nat.mul_pos hℓ (Nat.pos_of_dvd_of_pos hd'k' hk'1),
            (Nat.mul_le_mul_left ℓ (Nat.le_of_dvd hk'1 hd'k')).trans hkX⟩,
            dvd_mul_right ℓ d', mul_dvd_mul_left ℓ hd'k'⟩
      have hbij :
          (∑ d ∈ Finset.Icc 1 ⌊X⌋₊,
            if ℓ ∣ d ∧ d ∣ ℓ * k' then
              (ArithmeticFunction.moebius (ℓ * k') : ℝ) / ((ℓ * k').totient : ℝ) *
                (ArithmeticFunction.moebius (ℓ * k' / d) : ℝ)
            else 0) =
          (ArithmeticFunction.moebius (ℓ * k') : ℝ) / ((ℓ * k').totient : ℝ) *
            ∑ d' ∈ k'.divisors, (ArithmeticFunction.moebius (k' / d') : ℝ) := by
        rw [← Finset.sum_filter, hflt,
          Finset.sum_image (fun _ _ _ _ h ↦ Nat.mul_left_cancel hℓ h), Finset.mul_sum]
        refine Finset.sum_congr rfl fun d' _ ↦ ?_
        rw [Nat.mul_div_mul_left _ _ hℓ]
      rw [hbij, sum_divisors_moebius_div_eq]
      have hkeq : k' = 1 ↔ ℓ * k' = ℓ := ⟨fun h ↦ by rw [h, mul_one],
        fun h ↦ Nat.mul_left_cancel hℓ (h.trans (mul_one ℓ).symm)⟩
      by_cases hk' : k' = 1
      · subst hk'; simp
      · have hne : ℓ * k' ≠ ℓ := mt hkeq.mpr hk'
        simp [hk', hne]
    · have hk_ne : k ≠ ℓ := fun h ↦ hℓk (h ▸ dvd_refl ℓ)
      simp only [hk_ne, ↓reduceIte]
      exact Finset.sum_eq_zero fun d _ ↦
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hℓk (dvd_trans h.1 h.2)))
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
  simp only [Finset.mem_Icc]
  split_ifs with h1 h2 h3
  · rfl
  · exact absurd h1.2 h2
  · exact absurd ⟨hℓ, h3⟩ h1
  · rfl

/-- Exact divisor sum of $\lambda_X(d)/d$: for $\ell \ge 1$ and $X \ge 1$,
$\sum_{1 \le d \le X,\, \ell \mid d} \frac{\lambda_X(d)}{d}
  = \frac{\mu(\ell)}{\varphi(\ell)} \mathbf{1}_{\ell \le X}$. -/
theorem sum_sieveLambda_div_eq {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {X : ℝ} (hX : 1 ≤ X) :
    ∑ d ∈ (Finset.Icc 1 ⌊X⌋₊).filter (ℓ ∣ ·), sieveLambda X d / (d : ℝ) =
      if (ℓ : ℝ) ≤ X then (ArithmeticFunction.moebius ℓ : ℝ) / (ℓ.totient : ℝ) else 0 := by
  rw [sum_sieveLambda_div_eq_floor hℓ X]
  have hiff : ℓ ≤ ⌊X⌋₊ ↔ (ℓ : ℝ) ≤ X := Nat.le_floor_iff (by linarith : 0 ≤ X)
  by_cases h : (ℓ : ℝ) ≤ X <;> simp [hiff, h]

/-- Exact even-argument divisor sum of $\lambda_X(2d)/(2d)$: for $\ell \ge 1$ and $X \ge 1$,
$\sum_{1 \le d \le X/2,\, \ell \mid d} \frac{\lambda_X(2d)}{2d}
  = -\frac{\mu(\ell)}{\varphi(\ell)} \mathbf{1}_{2\ell \le X,\, \mathrm{Odd}(\ell)}$. -/
theorem sum_sieveLambda_two_mul_div_eq {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {X : ℝ} (hX : 1 ≤ X) :
    ∑ d ∈ (Finset.Icc 1 ⌊X / 2⌋₊).filter (ℓ ∣ ·),
        sieveLambda X (2 * d) / ((2 * d : ℕ) : ℝ) =
      if 2 * (ℓ : ℝ) ≤ X ∧ Odd ℓ then
        -((ArithmeticFunction.moebius ℓ : ℝ) / (ℓ.totient : ℝ))
      else 0 := by
  have hX0 : 0 ≤ X := by linarith
  have hX2_0 : 0 ≤ X / 2 := by linarith
  have hflt : (Finset.Icc 1 ⌊X⌋₊).filter (2 * ℓ ∣ ·) =
      ((Finset.Icc 1 ⌊X / 2⌋₊).filter (ℓ ∣ ·)).image (2 * ·) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hm1, hmX⟩, q, rfl⟩
      have hle : ((2 * (ℓ * q) : ℕ) : ℝ) ≤ X := by
        simpa [mul_assoc] using (Nat.cast_le.mpr hmX).trans (Nat.floor_le hX0)
      have hq0 : q ≠ 0 := by rintro rfl; simp at hm1
      refine ⟨ℓ * q, ⟨⟨Nat.mul_pos hℓ (Nat.pos_of_ne_zero hq0), (Nat.le_floor_iff hX2_0).mpr ?_⟩,
        dvd_mul_right ℓ q⟩, by ring⟩
      push_cast at hle ⊢; linarith
    · rintro ⟨d, ⟨⟨hd1, hdX⟩, hℓd⟩, rfl⟩
      have hd_le : (d : ℝ) ≤ X / 2 := (Nat.cast_le.mpr hdX).trans (Nat.floor_le hX2_0)
      have h2d_le : ((2 * d : ℕ) : ℝ) ≤ X := by push_cast; linarith
      exact ⟨⟨by omega, (Nat.le_floor_iff hX0).mpr h2d_le⟩, mul_dvd_mul_left 2 hℓd⟩
  have hbij :
      (∑ d ∈ (Finset.Icc 1 ⌊X / 2⌋₊).filter (ℓ ∣ ·),
          sieveLambda X (2 * d) / ((2 * d : ℕ) : ℝ)) =
        ∑ m ∈ (Finset.Icc 1 ⌊X⌋₊).filter (2 * ℓ ∣ ·), sieveLambda X m / (m : ℝ) := by
    rw [hflt, Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
  rw [hbij, sum_sieveLambda_div_eq (by omega : 1 ≤ 2 * ℓ) hX]
  have hcast : ((2 * ℓ : ℕ) : ℝ) = 2 * (ℓ : ℝ) := by push_cast; rfl
  rw [hcast]
  by_cases hodd : Odd ℓ
  · have hcop : Nat.Coprime 2 ℓ := Nat.prime_two.coprime_iff_not_dvd.mpr hodd.not_two_dvd_nat
    have hmu : ArithmeticFunction.moebius (2 * ℓ) = -ArithmeticFunction.moebius ℓ := by
      rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
        ArithmeticFunction.moebius_apply_prime Nat.prime_two]; ring
    have htot : (2 * ℓ).totient = ℓ.totient := Nat.totient_two_mul_of_odd hodd
    by_cases h1 : 2 * (ℓ : ℝ) ≤ X
    · simp only [h1, hodd, and_self, ↓reduceIte, hmu, htot]
      push_cast; ring
    · simp [h1, hodd]
  · have hnsq : ¬Squarefree (2 * ℓ) := by
      intro hsq
      obtain ⟨k, rfl⟩ := (Nat.not_odd_iff_even.mp hodd).two_dvd
      have hu := Nat.isUnit_iff.mp (hsq 2 ⟨k, by ring⟩)
      omega
    have hmu0 : ArithmeticFunction.moebius (2 * ℓ) = 0 :=
      ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq
    simp [hodd, hmu0]

/-- Floor-indexed companion to `sum_sieveLambda_two_mul_div_eq`: for $\ell \ge 1$ and $X \ge 1$,
$\sum_{1 \le d \le X/2,\, \ell \mid d} \frac{\lambda_X(2d)}{2d}
  = -\frac{\mu(\ell)}{\varphi(\ell)}
    \mathbf{1}_{\ell \le \lfloor X/2 \rfloor_+,\, \mathrm{Odd}(\ell)}$. -/
theorem sum_sieveLambda_two_mul_div_eq_floor {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {X : ℝ} (hX : 1 ≤ X) :
    ∑ d ∈ (Finset.Icc 1 ⌊X / 2⌋₊).filter (ℓ ∣ ·),
        sieveLambda X (2 * d) / ((2 * d : ℕ) : ℝ) =
      if ℓ ≤ ⌊X / 2⌋₊ ∧ Odd ℓ then
        -((ArithmeticFunction.moebius ℓ : ℝ) / (ℓ.totient : ℝ))
      else 0 := by
  rw [sum_sieveLambda_two_mul_div_eq hℓ hX]
  have hiff : ℓ ≤ ⌊X / 2⌋₊ ↔ 2 * (ℓ : ℝ) ≤ X := by
    rw [Nat.le_floor_iff (by linarith : 0 ≤ X / 2)]
    constructor <;> intro h <;> linarith
  by_cases h : 2 * (ℓ : ℝ) ≤ X <;> simp [hiff, h]

/-! ### Truncated harmonic sum -/

/-- The truncated harmonic sum with coprimality condition
$L_X(d) := \sum_{X \le n \le 2X,\, (n, d) = 1} \frac{1}{n}$. -/
@[expose] noncomputable def coprimeHarmonicSum (X : ℝ) (d : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Icc (max 1 ⌈X⌉₊) ⌊2 * X⌋₊).filter (Nat.Coprime · d), (n : ℝ)⁻¹

/-- Definitional expansion of `coprimeHarmonicSum`. -/
theorem coprimeHarmonicSum_def (X : ℝ) (d : ℕ) :
    coprimeHarmonicSum X d =
      ∑ n ∈ (Finset.Icc (max 1 ⌈X⌉₊) ⌊2 * X⌋₊).filter (Nat.Coprime · d), (n : ℝ)⁻¹ :=
  rfl

/-- Nonnegativity of `coprimeHarmonicSum`. -/
theorem coprimeHarmonicSum_nonneg (X : ℝ) (d : ℕ) : 0 ≤ coprimeHarmonicSum X d :=
  Finset.sum_nonneg fun _ _ ↦ by positivity

/-- Trivial uniform upper bound $L_X(d) \le 2$ for all $X \in \mathbb{R}$ and $d \in \mathbb{N}$. -/
theorem coprimeHarmonicSum_le_two (X : ℝ) (d : ℕ) : coprimeHarmonicSum X d ≤ 2 := by
  have hsub : coprimeHarmonicSum X d ≤
      ∑ n ∈ Finset.Icc (max 1 ⌈X⌉₊) ⌊2 * X⌋₊, (n : ℝ)⁻¹ := by
    rw [coprimeHarmonicSum_def]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by
      positivity
  refine hsub.trans ?_
  by_cases hX1 : X < 1
  · have hfl : ⌊2 * X⌋₊ ≤ 1 := by
      by_cases h2X : 0 ≤ 2 * X
      · have hlt : ⌊2 * X⌋₊ < 2 := (Nat.floor_lt h2X).mpr (by push_cast; linarith)
        omega
      · rw [Nat.floor_of_nonpos (le_of_not_ge h2X)]; omega
    have hcard : (Finset.Icc (max 1 ⌈X⌉₊) ⌊2 * X⌋₊).card ≤ 1 := by
      rw [Nat.card_Icc]; have := le_max_left 1 ⌈X⌉₊; omega
    calc ∑ n ∈ Finset.Icc (max 1 ⌈X⌉₊) ⌊2 * X⌋₊, (n : ℝ)⁻¹
        ≤ ∑ _n ∈ Finset.Icc (max 1 ⌈X⌉₊) ⌊2 * X⌋₊, (1 : ℝ) := Finset.sum_le_sum fun n hn ↦
          inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr (le_trans (le_max_left _ _)
            (Finset.mem_Icc.mp hn).1))
      _ = (Finset.Icc (max 1 ⌈X⌉₊) ⌊2 * X⌋₊).card := by simp
      _ ≤ 2 := by exact_mod_cast hcard.trans (by decide)
  · push Not at hX1
    have hX_pos : 0 < X := by linarith
    rw [max_eq_right (Nat.one_le_ceil_iff.mpr hX_pos)]
    have hcard_le : ((Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊).card : ℝ) ≤ X + 1 := by
      rw [Nat.card_Icc]
      by_cases hne : ⌈X⌉₊ ≤ ⌊2 * X⌋₊ + 1
      · rw [Nat.cast_sub hne, Nat.cast_add, Nat.cast_one]
        linarith [Nat.floor_le (by linarith : 0 ≤ 2 * X), Nat.le_ceil X]
      · have h0 : ⌊2 * X⌋₊ + 1 - ⌈X⌉₊ = 0 := by omega
        rw [h0, Nat.cast_zero]; linarith
    calc ∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊, (n : ℝ)⁻¹
        ≤ ∑ _n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊, X⁻¹ := Finset.sum_le_sum fun n hn ↦ by
          have hn_ge : X ≤ (n : ℝ) :=
            (Nat.le_ceil X).trans (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).1)
          exact (inv_le_inv₀ (lt_of_lt_of_le hX_pos hn_ge) hX_pos).mpr hn_ge
      _ = ((Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊).card : ℝ) * X⁻¹ := by simp
      _ ≤ (X + 1) * X⁻¹ := mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = 1 + X⁻¹ := by field_simp [hX_pos.ne']
      _ ≤ 2 := by linarith [inv_le_one_of_one_le₀ hX1]

private lemma sum_Icc_sub {A B : ℕ} (hAB : A ≤ B) (g : ℕ → ℝ) :
    ∑ n ∈ Finset.Icc A B, (g (n + 1) - g n) = g (B + 1) - g A := by
  induction B, hAB using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hIcc : Finset.Icc A (k + 1) = insert (k + 1) (Finset.Icc A k) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), ih]; ring

/-- Integral-comparison estimate for the uncoprime truncated harmonic sum: for every $Y > 0$,
$\left|\sum_{Y \le n \le 2Y} \frac{1}{n} - \log 2\right| \le \frac{6}{Y}$. -/
theorem sum_Icc_inv_sub_log_two_abs_le {Y : ℝ} (hY : 0 < Y) :
    |∑ n ∈ Finset.Icc (max 1 ⌈Y⌉₊) ⌊2 * Y⌋₊, (n : ℝ)⁻¹ - Real.log 2| ≤ 6 / Y := by
  rw [max_eq_right (Nat.one_le_ceil_iff.mpr hY)]
  set A : ℕ := ⌈Y⌉₊
  set B : ℕ := ⌊2 * Y⌋₊
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog2_le1 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
  by_cases hY2 : Y < 2
  · have hB_le3 : B ≤ 3 := by
      have : B < 4 := (Nat.floor_lt (by linarith)).mpr (by push_cast; linarith)
      omega
    have hS_nn : 0 ≤ ∑ n ∈ Finset.Icc A B, (n : ℝ)⁻¹ :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    have hS_le3 : ∑ n ∈ Finset.Icc A B, (n : ℝ)⁻¹ ≤ 3 := by
      have hcard : (Finset.Icc A B).card ≤ 3 := by
        have hA1 : 1 ≤ A := Nat.one_le_ceil_iff.mpr hY
        rw [Nat.card_Icc]; omega
      calc ∑ n ∈ Finset.Icc A B, (n : ℝ)⁻¹
          ≤ ∑ _n ∈ Finset.Icc A B, (1 : ℝ) := Finset.sum_le_sum fun n hn ↦
            inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr (le_trans (Nat.one_le_ceil_iff.mpr hY)
              (Finset.mem_Icc.mp hn).1))
        _ = ((Finset.Icc A B).card : ℝ) := by simp
        _ ≤ 3 := by exact_mod_cast hcard
    calc |∑ n ∈ Finset.Icc A B, (n : ℝ)⁻¹ - Real.log 2|
        ≤ 3 := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
      _ ≤ 6 / Y := (le_div_iff₀ hY).mpr (by linarith)
  · push Not at hY2
    have hA_le : Y ≤ (A : ℝ) := Nat.le_ceil Y
    have hA_lt : (A : ℝ) < Y + 1 := Nat.ceil_lt_add_one (by linarith)
    have hB_le : (B : ℝ) ≤ 2 * Y := Nat.floor_le (by linarith)
    have hB_lt : 2 * Y < (B : ℝ) + 1 := Nat.lt_floor_add_one (2 * Y)
    have hA2 : 2 ≤ A := by exact_mod_cast (by linarith : (2 : ℝ) ≤ A)
    have hAB : A ≤ B := by
      have hlt : (A : ℝ) < ((B + 1 : ℕ) : ℝ) := by push_cast; linarith
      have : A < B + 1 := Nat.cast_lt.mp hlt
      omega
    have hA_sub1_cast : ((A - 1 : ℕ) : ℝ) = (A : ℝ) - 1 := by
      exact_mod_cast Nat.cast_sub (by omega : 1 ≤ A)
    have hA_sub1_pos : (0 : ℝ) < ((A - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < A - 1)
    have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
    have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (by omega : 0 < A)
    have hB1_pos : (0 : ℝ) < ((B + 1 : ℕ) : ℝ) := by positivity
    have hS_ge : Real.log ((B + 1 : ℕ) : ℝ) - Real.log (A : ℝ) ≤
        ∑ n ∈ Finset.Icc A B, (n : ℝ)⁻¹ := by
      rw [← sum_Icc_sub hAB (fun n ↦ Real.log (n : ℝ))]
      refine Finset.sum_le_sum fun n hn ↦ ?_
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp hn).1; omega)
      have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hlog := Real.log_le_sub_one_of_pos (div_pos hn1_pos hn_pos)
      rw [Real.log_div hn1_pos.ne' hn_pos.ne'] at hlog
      have hdiv : ((n + 1 : ℕ) : ℝ) / (n : ℝ) - 1 = (n : ℝ)⁻¹ := by
        push_cast; field_simp [hn_pos.ne']; ring
      linarith
    have hS_le : ∑ n ∈ Finset.Icc A B, (n : ℝ)⁻¹ ≤
        Real.log (B : ℝ) - Real.log ((A - 1 : ℕ) : ℝ) := by
      have hsub := sum_Icc_sub hAB (fun n ↦ Real.log ((n - 1 : ℕ) : ℝ))
      simp only [Nat.add_sub_cancel] at hsub
      rw [← hsub]
      refine Finset.sum_le_sum fun n hn ↦ ?_
      have hn2 : 2 ≤ n := le_trans hA2 (Finset.mem_Icc.mp hn).1
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlog := Real.log_le_sub_one_of_pos (div_pos hn1_pos hn_pos)
      rw [Real.log_div hn1_pos.ne' hn_pos.ne'] at hlog
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        exact_mod_cast Nat.cast_sub (by omega : 1 ≤ n)
      have hdiv : ((n - 1 : ℕ) : ℝ) / (n : ℝ) - 1 = -((n : ℝ)⁻¹) := by
        rw [hcast]; field_simp [hn_pos.ne']; ring
      linarith
    have hupper : ∑ n ∈ Finset.Icc A B, (n : ℝ)⁻¹ - Real.log 2 ≤ 6 / Y := by
      have hd_pos : 0 < 2 * ((A - 1 : ℕ) : ℝ) := by positivity
      have hlog_eq : Real.log (B : ℝ) - Real.log ((A - 1 : ℕ) : ℝ) - Real.log 2 =
          Real.log ((B : ℝ) / (2 * ((A - 1 : ℕ) : ℝ))) := by
        rw [Real.log_div hB_pos.ne' hd_pos.ne', Real.log_mul two_ne_zero hA_sub1_pos.ne']; ring
      have hlog_bd := Real.log_le_sub_one_of_pos (div_pos hB_pos hd_pos)
      have hnum_le : (B : ℝ) - 2 * ((A - 1 : ℕ) : ℝ) ≤ 2 := by rw [hA_sub1_cast]; linarith
      have hfrac : (B : ℝ) / (2 * ((A - 1 : ℕ) : ℝ)) - 1 =
          ((B : ℝ) - 2 * ((A - 1 : ℕ) : ℝ)) / (2 * ((A - 1 : ℕ) : ℝ)) := by
        field_simp [hd_pos.ne']
      have hle_div : ((B : ℝ) - 2 * ((A - 1 : ℕ) : ℝ)) / (2 * ((A - 1 : ℕ) : ℝ)) ≤ 2 / Y :=
        (div_le_div_of_nonneg_right hnum_le hd_pos.le).trans
          (div_le_div_of_nonneg_left (by norm_num) hY (by linarith))
      linarith [show (2 : ℝ) / Y ≤ 6 / Y from div_le_div_of_nonneg_right (by norm_num) hY.le]
    have hlower : Real.log 2 - ∑ n ∈ Finset.Icc A B, (n : ℝ)⁻¹ ≤ 6 / Y := by
      have hn_pos : 0 < 2 * (A : ℝ) := by positivity
      have hlog_eq : Real.log 2 - (Real.log ((B + 1 : ℕ) : ℝ) - Real.log (A : ℝ)) =
          Real.log ((2 * (A : ℝ)) / ((B + 1 : ℕ) : ℝ)) := by
        rw [Real.log_div hn_pos.ne' hB1_pos.ne', Real.log_mul two_ne_zero hA_pos.ne']; ring
      have hlog_bd := Real.log_le_sub_one_of_pos (div_pos hn_pos hB1_pos)
      have hnum_le : 2 * (A : ℝ) - ((B + 1 : ℕ) : ℝ) ≤ 2 := by push_cast; linarith
      have hfrac : (2 * (A : ℝ)) / ((B + 1 : ℕ) : ℝ) - 1 =
          (2 * (A : ℝ) - ((B + 1 : ℕ) : ℝ)) / ((B + 1 : ℕ) : ℝ) := by
        field_simp [hB1_pos.ne']
      have hB1_ge : Y ≤ ((B + 1 : ℕ) : ℝ) := by push_cast; linarith
      have hle_div : (2 * (A : ℝ) - ((B + 1 : ℕ) : ℝ)) / ((B + 1 : ℕ) : ℝ) ≤ 2 / Y :=
        (div_le_div_of_nonneg_right hnum_le hB1_pos.le).trans
          (div_le_div_of_nonneg_left (by norm_num) hY hB1_ge)
      linarith [show (2 : ℝ) / Y ≤ 6 / Y from div_le_div_of_nonneg_right (by norm_num) hY.le]
    exact abs_sub_le_iff.mpr ⟨hupper, hlower⟩

private lemma sum_divisors_moebius_div_self_eq {d : ℕ} (hd : d ≠ 0) :
    ∑ e ∈ d.divisors, (ArithmeticFunction.moebius e : ℝ) / (e : ℝ) =
      (d.totient : ℝ) / (d : ℝ) := by
  let invArith : ArithmeticFunction ℝ := ⟨fun n ↦ if n = 0 then 0 else (n : ℝ)⁻¹, rfl⟩
  have hmult : invArith.IsMultiplicative := by
    refine ⟨by simp [invArith], fun {a b} _ ↦ ?_⟩
    by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [invArith, ha, hb, mul_comm]
  have hprod :=
    ArithmeticFunction.IsMultiplicative.prodPrimeFactors_one_sub (R := ℝ) invArith hmult hd
  have hsum_eq : ∑ e ∈ d.divisors, (ArithmeticFunction.moebius e : ℝ) * invArith e =
      ∑ e ∈ d.divisors, (ArithmeticFunction.moebius e : ℝ) / (e : ℝ) := by
    refine Finset.sum_congr rfl fun e he ↦ ?_
    simp [invArith, (Nat.pos_of_mem_divisors he).ne', div_eq_mul_inv]
  have htot : (d.totient : ℝ) / (d : ℝ) = ∏ p ∈ d.primeFactors, (1 - invArith p) := by
    have hinv := congrArg Inv.inv (Nat.div_totient_eq_prod_primeFactors hd)
    rw [inv_div, ← Finset.prod_inv_distrib] at hinv
    rw [hinv]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hp_rne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
    have hp1_ne : (p : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ p := by exact_mod_cast hp_prime.two_le
      linarith
    simp [invArith, hp_prime.ne_zero]; field_simp [hp_rne, hp1_ne]
  rw [← hsum_eq, ← hprod, htot]

/-- Explicit constant bound for the truncated coprime harmonic sum: for every $d \ge 1$ and
$X > 0$,
$\left|L_X(d) - \frac{\varphi(d)}{d}\log 2\right| \le 6 \min\!\left(1, \frac{\tau(d)}{X}\right)$.
-/
theorem coprimeHarmonicSum_sub_abs_le {d : ℕ} (hd : 1 ≤ d) {X : ℝ} (hX : 0 < X) :
    |coprimeHarmonicSum X d - ((d.totient : ℝ) / (d : ℝ)) * Real.log 2| ≤
      6 * min 1 ((d.divisors.card : ℝ) / X) := by
  have hd_ne : d ≠ 0 := by omega
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog2_le1 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
  have htriv : |coprimeHarmonicSum X d - ((d.totient : ℝ) / (d : ℝ)) * Real.log 2| ≤ 6 := by
    have hL0 := coprimeHarmonicSum_nonneg X d
    have hL2 := coprimeHarmonicSum_le_two X d
    have htot_le : (d.totient : ℝ) / (d : ℝ) ≤ 1 :=
      (div_le_one (Nat.cast_pos.mpr hd)).mpr (by exact_mod_cast d.totient_le)
    have hM0 : 0 ≤ ((d.totient : ℝ) / (d : ℝ)) * Real.log 2 := by positivity
    have hM1 : ((d.totient : ℝ) / (d : ℝ)) * Real.log 2 ≤ 1 :=
      (mul_le_mul htot_le hlog2_le1 hlog2_nn zero_le_one).trans_eq (one_mul 1)
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hcop_ind : ∀ n : ℕ, 1 ≤ n →
      (if n.Coprime d then (1 : ℝ) else 0) =
        ∑ e ∈ d.divisors, if e ∣ n then (ArithmeticFunction.moebius e : ℝ) else 0 := by
    intro n hn
    have hg_pos : 1 ≤ n.gcd d := Nat.gcd_pos_of_pos_left d hn
    rw [← Finset.sum_filter]
    have hflt : d.divisors.filter (· ∣ n) = (n.gcd d).divisors := by
      ext e
      simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
      exact ⟨fun ⟨⟨hed, _⟩, hen⟩ ↦ ⟨⟨hen, hed⟩, by omega⟩,
        fun ⟨⟨hen, hed⟩, _⟩ ↦ ⟨⟨hed, hd_ne⟩, hen⟩⟩
    have hcast : (∑ e ∈ (n.gcd d).divisors, (ArithmeticFunction.moebius e : ℝ)) =
        ((∑ e ∈ (n.gcd d).divisors, ArithmeticFunction.moebius e : ℤ) : ℝ) := by
      push_cast; rfl
    rw [hflt, hcast, ← ArithmeticFunction.coe_mul_zeta_apply,
      ArithmeticFunction.moebius_mul_coe_zeta, ArithmeticFunction.one_apply]
    change (if n.Coprime d then (1 : ℝ) else 0) = _
    split_ifs <;> simp_all [Nat.Coprime]
  have hmob : coprimeHarmonicSum X d =
      ∑ e ∈ d.divisors, ((ArithmeticFunction.moebius e : ℝ) / (e : ℝ)) *
        ∑ m ∈ Finset.Icc (max 1 ⌈X / (e : ℝ)⌉₊) ⌊2 * (X / (e : ℝ))⌋₊, (m : ℝ)⁻¹ := by
    rw [coprimeHarmonicSum_def, Finset.sum_filter]
    calc ∑ n ∈ Finset.Icc (max 1 ⌈X⌉₊) ⌊2 * X⌋₊, (if n.Coprime d then (n : ℝ)⁻¹ else 0)
        = ∑ n ∈ Finset.Icc (max 1 ⌈X⌉₊) ⌊2 * X⌋₊,
            (∑ e ∈ d.divisors, if e ∣ n then (ArithmeticFunction.moebius e : ℝ) else 0) *
              (n : ℝ)⁻¹ := by
          refine Finset.sum_congr rfl fun n hn ↦ ?_
          rw [← hcop_ind n (le_trans (le_max_left _ _) (Finset.mem_Icc.mp hn).1)]
          split_ifs <;> simp
      _ = ∑ e ∈ d.divisors, ∑ n ∈ Finset.Icc (max 1 ⌈X⌉₊) ⌊2 * X⌋₊,
            (if e ∣ n then (ArithmeticFunction.moebius e : ℝ) * (n : ℝ)⁻¹ else 0) := by
          simp_rw [Finset.sum_mul, ite_mul, zero_mul]
          exact Finset.sum_comm
      _ = ∑ e ∈ d.divisors, ((ArithmeticFunction.moebius e : ℝ) / (e : ℝ)) *
            ∑ m ∈ Finset.Icc (max 1 ⌈X / (e : ℝ)⌉₊) ⌊2 * (X / (e : ℝ))⌋₊, (m : ℝ)⁻¹ := by
          refine Finset.sum_congr rfl fun e he ↦ ?_
          have he1 : 1 ≤ e := Nat.pos_of_mem_divisors he
          have he_pos : (0 : ℝ) < e := Nat.cast_pos.mpr he1
          have hXe_pos : 0 < X / (e : ℝ) := div_pos hX he_pos
          have himg : (Finset.Icc (max 1 ⌈X⌉₊) ⌊2 * X⌋₊).filter (e ∣ ·) =
              (Finset.Icc (max 1 ⌈X / (e : ℝ)⌉₊) ⌊2 * (X / (e : ℝ))⌋₊).image (e * ·) := by
            ext n
            simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image,
              max_eq_right (Nat.one_le_ceil_iff.mpr hX),
              max_eq_right (Nat.one_le_ceil_iff.mpr hXe_pos)]
            constructor
            · rintro ⟨⟨hn1, hn2⟩, m, rfl⟩
              have hlo : X ≤ (e : ℝ) * m := by
                have := (Nat.le_ceil X).trans (Nat.cast_le.mpr hn1)
                push_cast at this; exact this
              have hhi : (e : ℝ) * m ≤ 2 * X := by
                have := (Nat.cast_le.mpr hn2).trans (Nat.floor_le (by linarith))
                push_cast at this; exact this
              have h1 : X / (e : ℝ) ≤ m := (div_le_iff₀ he_pos).mpr (by linarith)
              have h2 : (m : ℝ) ≤ 2 * (X / (e : ℝ)) := by
                rw [← mul_div_assoc]; exact (le_div_iff₀ he_pos).mpr (by linarith)
              exact ⟨m, ⟨Nat.ceil_le.mpr h1, (Nat.le_floor_iff (by positivity)).mpr h2⟩, rfl⟩
            · rintro ⟨m, ⟨hm1, hm2⟩, rfl⟩
              have hlo : X / (e : ℝ) ≤ m := (Nat.le_ceil _).trans (Nat.cast_le.mpr hm1)
              have hhi : (m : ℝ) ≤ 2 * (X / (e : ℝ)) :=
                (Nat.cast_le.mpr hm2).trans (Nat.floor_le (by positivity))
              refine ⟨⟨Nat.ceil_le.mpr ?_, (Nat.le_floor_iff (by linarith)).mpr ?_⟩,
                dvd_mul_right e m⟩
              · push_cast; linarith [(div_le_iff₀ he_pos).mp hlo]
              · push_cast; linarith [(le_div_iff₀ he_pos).mp (by linarith : (m : ℝ) / 2 ≤ X / e)]
          rw [← Finset.sum_filter, himg,
            Finset.sum_image (fun _ _ _ _ h ↦ Nat.mul_left_cancel he1 h)]
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [div_eq_mul_inv]; push_cast; ring
  have hmain : ((d.totient : ℝ) / (d : ℝ)) * Real.log 2 =
      ∑ e ∈ d.divisors, ((ArithmeticFunction.moebius e : ℝ) / (e : ℝ)) * Real.log 2 := by
    rw [← Finset.sum_mul, sum_divisors_moebius_div_self_eq hd_ne]
  have hdiv_bd : |coprimeHarmonicSum X d - ((d.totient : ℝ) / (d : ℝ)) * Real.log 2| ≤
      6 * ((d.divisors.card : ℝ) / X) := by
    rw [hmob, hmain, ← Finset.sum_sub_distrib]
    simp_rw [← mul_sub]
    calc |∑ e ∈ d.divisors, ((ArithmeticFunction.moebius e : ℝ) / (e : ℝ)) *
            (∑ m ∈ Finset.Icc (max 1 ⌈X / (e : ℝ)⌉₊) ⌊2 * (X / (e : ℝ))⌋₊, (m : ℝ)⁻¹ -
              Real.log 2)|
        ≤ ∑ e ∈ d.divisors, |((ArithmeticFunction.moebius e : ℝ) / (e : ℝ)) *
            (∑ m ∈ Finset.Icc (max 1 ⌈X / (e : ℝ)⌉₊) ⌊2 * (X / (e : ℝ))⌋₊, (m : ℝ)⁻¹ -
              Real.log 2)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _e ∈ d.divisors, (6 / X) := by
          refine Finset.sum_le_sum fun e he ↦ ?_
          have he_pos : (0 : ℝ) < e := Nat.cast_pos.mpr (Nat.pos_of_mem_divisors he)
          have hmu : |(ArithmeticFunction.moebius e : ℝ)| ≤ 1 := by
            rcases ArithmeticFunction.moebius_eq_or e with h | h | h <;> simp [h]
          have hinv_le : |(ArithmeticFunction.moebius e : ℝ) / (e : ℝ)| ≤ (e : ℝ)⁻¹ := by
            rw [abs_div, abs_of_pos he_pos, div_eq_mul_inv]
            exact mul_le_of_le_one_left (by positivity) hmu
          rw [abs_mul]
          calc |(ArithmeticFunction.moebius e : ℝ) / (e : ℝ)| *
                |∑ m ∈ Finset.Icc (max 1 ⌈X / (e : ℝ)⌉₊) ⌊2 * (X / (e : ℝ))⌋₊, (m : ℝ)⁻¹ -
                  Real.log 2|
              ≤ (e : ℝ)⁻¹ * (6 / (X / (e : ℝ))) :=
                mul_le_mul hinv_le (sum_Icc_inv_sub_log_two_abs_le (div_pos hX he_pos))
                  (abs_nonneg _) (by positivity)
            _ = 6 / X := by field_simp [he_pos.ne', hX.ne']
      _ = 6 * ((d.divisors.card : ℝ) / X) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 6), mul_one]
  exact le_min htriv hdiv_bd

/-- Truncated coprime harmonic sum approximation: there exists a universal constant $C > 0$ such
that for all $d \ge 1$ and $X > 0$,
$\left|L_X(d) - \frac{\varphi(d)}{d}\log 2\right| \le C \min\!\left(1, \frac{\tau(d)}{X}\right)$.
-/
theorem coprimeHarmonicSum_approx :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ), 1 ≤ d → ∀ (X : ℝ), 0 < X →
      |coprimeHarmonicSum X d - ((d.totient : ℝ) / (d : ℝ)) * Real.log 2| ≤
        C * min 1 ((d.divisors.card : ℝ) / X) :=
  ⟨6, by norm_num, fun _ hd _ hX ↦ coprimeHarmonicSum_sub_abs_le hd hX⟩

/-! ### Local Euler factors $\Xi_\ell(p)$, $\Theta_\ell(p)$, $\gamma(\kappa)$,
and $\widetilde{\gamma}(\kappa)$ -/

/-- The triple-divisor reciprocal sum
$\gamma(\kappa) = \sum_{1 \le d \le 8 T^3,\, \kappa \mid d} \frac{\rho_T(d)}{d}$. -/
@[expose] noncomputable def gammaSum (T : ℝ) (κ : ℕ) : ℝ :=
  ∑ d ∈ (Finset.Icc 1 ⌊8 * T ^ 3⌋₊).filter (κ ∣ ·), (tripleDivisorRho T d : ℝ) / (d : ℝ)

/-- Definitional expansion of `gammaSum`. -/
theorem gammaSum_def (T : ℝ) (κ : ℕ) :
    gammaSum T κ =
      ∑ d ∈ (Finset.Icc 1 ⌊8 * T ^ 3⌋₊).filter (κ ∣ ·),
        (tripleDivisorRho T d : ℝ) / (d : ℝ) :=
  rfl

/-- Nonnegativity of `gammaSum`. -/
theorem gammaSum_nonneg (T : ℝ) (κ : ℕ) : 0 ≤ gammaSum T κ :=
  Finset.sum_nonneg fun _ _ ↦ by positivity

/-- The local Euler factor
$\Xi_\ell(p) := \frac{1}{p^{\ell+2}} \left[\binom{\ell+2}{2}(p-1)^2 + (\ell+2)(p-1) + 1\right]$.
-/
@[expose] noncomputable def localFactorXi (ℓ p : ℕ) : ℝ :=
  (((ℓ + 2).choose 2 : ℝ) * ((p : ℝ) - 1) ^ 2 +
    ((ℓ + 2 : ℕ) : ℝ) * ((p : ℝ) - 1) + 1) / (p : ℝ) ^ (ℓ + 2)

/-- Definitional expansion of `localFactorXi`. -/
theorem localFactorXi_def (ℓ p : ℕ) :
    localFactorXi ℓ p =
      (((ℓ + 2).choose 2 : ℝ) * ((p : ℝ) - 1) ^ 2 +
        ((ℓ + 2 : ℕ) : ℝ) * ((p : ℝ) - 1) + 1) / (p : ℝ) ^ (ℓ + 2) :=
  rfl

/-- At $\ell = 0$, $\Xi_0(p) = 1$ for every $p \ne 0$. -/
@[simp]
theorem localFactorXi_zero (p : ℕ) (hp : p ≠ 0) : localFactorXi 0 p = 1 := by
  have hp_rne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  rw [localFactorXi_def]
  norm_num [Nat.choose_two_right]
  field_simp [hp_rne]
  ring

/-- At $\ell = 1$, $\Xi_1(p) = 1 - (1 - 1/p)^3$ for every $p \ne 0$. -/
theorem localFactorXi_one (p : ℕ) (hp : p ≠ 0) :
    localFactorXi 1 p = 1 - (1 - 1 / (p : ℝ)) ^ 3 := by
  have hp_rne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  rw [localFactorXi_def]
  norm_num [Nat.choose_two_right]
  field_simp [hp_rne]
  ring

/-- Evaluation $\Xi_1(2) = 7/8$. -/
@[simp]
theorem localFactorXi_one_two : localFactorXi 1 2 = 7 / 8 := by
  rw [localFactorXi_one 2 (by decide)]
  norm_num

/-- Nonnegativity of `localFactorXi` for all $\ell, p \in \mathbb{N}$. -/
theorem localFactorXi_nonneg (ℓ p : ℕ) : 0 ≤ localFactorXi ℓ p := by
  rw [localFactorXi_def]
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  · have hp1 : (0 : ℝ) ≤ (p : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hp
      linarith
    positivity

/-- Upper bound $\Xi_\ell(p) \le 1$ for all $\ell, p \in \mathbb{N}$. -/
theorem localFactorXi_le_one (ℓ p : ℕ) : localFactorXi ℓ p ≤ 1 := by
  rw [localFactorXi_def]
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  · have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp)
    have hpow_pos : (0 : ℝ) < (p : ℝ) ^ (ℓ + 2) := pow_pos hp_pos (ℓ + 2)
    rw [div_le_one hpow_pos]
    have hp_eq : (p : ℕ) = (p - 1) + 1 := (Nat.sub_add_cancel (Nat.pos_of_ne_zero hp)).symm
    have hbinom : p ^ (ℓ + 2) =
        ∑ j ∈ Finset.range (ℓ + 3), (p - 1) ^ j * 1 ^ (ℓ + 2 - j) * (ℓ + 2).choose j := by
      conv_lhs => rw [hp_eq, add_pow]
      simp only [Nat.cast_id]
    have hsub : ({0, 1, 2} : Finset ℕ) ⊆ Finset.range (ℓ + 3) := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rw [Finset.mem_range]
      omega
    have hsum_nat := Finset.sum_le_sum_of_subset (f := fun j ↦
      (p - 1) ^ j * 1 ^ (ℓ + 2 - j) * (ℓ + 2).choose j) hsub
    have h012 :
        ∑ j ∈ ({0, 1, 2} : Finset ℕ),
            (p - 1) ^ j * 1 ^ (ℓ + 2 - j) * (ℓ + 2).choose j =
          (ℓ + 2).choose 2 * (p - 1) ^ 2 + (ℓ + 2) * (p - 1) + 1 := by
      have h0 : (0 : ℕ) ∉ ({1, 2} : Finset ℕ) := by decide
      have h1 : (1 : ℕ) ∉ ({2} : Finset ℕ) := by decide
      rw [Finset.sum_insert h0, Finset.sum_insert h1, Finset.sum_singleton]
      simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, pow_one,
        Nat.choose_one_right]
      ring
    have hnat_le : (ℓ + 2).choose 2 * (p - 1) ^ 2 + (ℓ + 2) * (p - 1) + 1 ≤ p ^ (ℓ + 2) := by
      linarith [hbinom, hsum_nat, h012]
    have hreal_le := (Nat.cast_le (α := ℝ)).mpr hnat_le
    have hsub_cast : (((p - 1 : ℕ) : ℝ)) = (p : ℝ) - 1 := by
      exact_mod_cast Nat.cast_sub (Nat.pos_of_ne_zero hp)
    push_cast at hreal_le ⊢
    rw [hsub_cast] at hreal_le
    exact hreal_le

/-- The multiplicative Euler-product approximant
$\widetilde{\gamma}(\kappa) := (\log 2)^3 \prod_{p \mid \kappa} \Xi_{\nu_p(\kappa)}(p)$
(defined to be $0$ at $\kappa = 0$). -/
@[expose] noncomputable def gammaApprox (κ : ℕ) : ℝ :=
  if κ = 0 then 0
  else (Real.log 2) ^ 3 * ∏ p ∈ κ.primeFactors, localFactorXi (κ.factorization p) p

/-- Definitional expansion of `gammaApprox`. -/
theorem gammaApprox_def (κ : ℕ) :
    gammaApprox κ =
      if κ = 0 then 0
      else (Real.log 2) ^ 3 * ∏ p ∈ κ.primeFactors, localFactorXi (κ.factorization p) p :=
  rfl

/-- Evaluation `gammaApprox 0 = 0`. -/
@[simp]
theorem gammaApprox_zero : gammaApprox 0 = 0 :=
  ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl))

/-- Evaluation $\widetilde{\gamma}(1) = (\log 2)^3$. -/
@[simp]
theorem gammaApprox_one : gammaApprox 1 = (Real.log 2) ^ 3 := by
  rw [gammaApprox_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (one_ne_zero h))]
  simp

/-- Nonnegativity of `gammaApprox`. -/
theorem gammaApprox_nonneg (κ : ℕ) : 0 ≤ gammaApprox κ := by
  rw [gammaApprox_def]
  split_ifs with hκ
  · exact le_rfl
  · have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    exact mul_nonneg (pow_nonneg hlog2 3)
      (Finset.prod_nonneg fun p _ ↦ localFactorXi_nonneg _ p)

/-- Monotone bound $\widetilde{\gamma}(\kappa) \le \widetilde{\gamma}(1)$ for all
$\kappa \in \mathbb{N}$. -/
theorem gammaApprox_le_gammaApprox_one (κ : ℕ) : gammaApprox κ ≤ gammaApprox 1 := by
  rw [gammaApprox_one, gammaApprox_def]
  split_ifs with hκ
  · have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    positivity
  · have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hprod_le : ∏ p ∈ κ.primeFactors, localFactorXi (κ.factorization p) p ≤ 1 := by
      induction κ.primeFactors using Finset.induction_on with
      | empty => simp
      | @insert p s hp ih =>
        rw [Finset.prod_insert hp]
        nlinarith [localFactorXi_nonneg (κ.factorization p) p,
          localFactorXi_le_one (κ.factorization p) p,
          Finset.prod_nonneg (s := s) fun q _ ↦ localFactorXi_nonneg (κ.factorization q) q]
    exact mul_le_of_le_one_right (pow_nonneg hlog2 3) hprod_le

/-- Odd-multiplier identity $\widetilde{\gamma}(\kappa) - \widetilde{\gamma}(2\kappa)
= \frac{1}{8}\widetilde{\gamma}(\kappa)$ for odd $\kappa$. -/
theorem gammaApprox_two_mul_of_odd {κ : ℕ} (hκ : Odd κ) :
    gammaApprox κ - gammaApprox (2 * κ) = (1 / 8) * gammaApprox κ := by
  have hκ0 : κ ≠ 0 := by
    rintro rfl
    exact (by decide : ¬Odd 0) hκ
  have h2κ0 : 2 * κ ≠ 0 := by omega
  have h2_not_dvd : ¬2 ∣ κ := hκ.not_two_dvd_nat
  have h2_nmem : 2 ∉ κ.primeFactors := fun h ↦ h2_not_dvd (Nat.dvd_of_mem_primeFactors h)
  have hpf : (2 * κ).primeFactors = insert 2 κ.primeFactors := by
    rw [Nat.primeFactors_mul (by decide) hκ0, Nat.Prime.primeFactors Nat.prime_two,
      Finset.singleton_union]
  have hfac2 : (2 * κ).factorization 2 = 1 := by
    rw [Nat.factorization_mul (by decide) hκ0, Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_two,
      Nat.factorization_eq_zero_of_not_dvd h2_not_dvd, add_zero]
  have hprod_eq :
      ∏ p ∈ (2 * κ).primeFactors, localFactorXi ((2 * κ).factorization p) p =
        (7 / 8 : ℝ) * ∏ p ∈ κ.primeFactors, localFactorXi (κ.factorization p) p := by
    rw [hpf, Finset.prod_insert h2_nmem, hfac2, localFactorXi_one_two]
    congr 1
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hp2 : p ≠ 2 := fun h ↦ h2_nmem (h ▸ hp)
    rw [Nat.factorization_mul (by decide) hκ0, Finsupp.add_apply,
      Nat.Prime.factorization Nat.prime_two, Finsupp.single_eq_of_ne hp2, zero_add]
  have h2κ_eq : gammaApprox (2 * κ) = (7 / 8 : ℝ) * gammaApprox κ := by
    rw [gammaApprox_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (h2κ0 h)),
      gammaApprox_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (hκ0 h)), hprod_eq]
    ring
  rw [h2κ_eq]
  ring

/-- The local Euler factor
$\Theta_\ell(p) := \binom{\ell+2}{2} + \frac{\ell+2}{p-1} + \frac{1}{(p-1)^2}$. -/
@[expose] noncomputable def localFactorTheta (ℓ p : ℕ) : ℝ :=
  ((ℓ + 2).choose 2 : ℝ) + ((ℓ + 2 : ℕ) : ℝ) / ((p : ℝ) - 1) + 1 / ((p : ℝ) - 1) ^ 2

/-- Definitional expansion of `localFactorTheta`. -/
theorem localFactorTheta_def (ℓ p : ℕ) :
    localFactorTheta ℓ p =
      ((ℓ + 2).choose 2 : ℝ) + ((ℓ + 2 : ℕ) : ℝ) / ((p : ℝ) - 1) + 1 / ((p : ℝ) - 1) ^ 2 :=
  rfl

/-- Explicit evaluation $\Theta_1(2) = 7 > 1^2$, showing that an upper bound on $\Theta_\ell(p)$
in terms of $\ell^2$ requires a constant factor (such as $7$ in `localFactorTheta_le`). -/
@[simp]
theorem localFactorTheta_one_two_eq_seven : localFactorTheta 1 2 = 7 := by
  rw [localFactorTheta_def]
  norm_num

/-- Relationship $\Theta_\ell(p) = \frac{p^{\ell+2}}{(p-1)^2} \Xi_\ell(p)$ for $p \ge 2$. -/
theorem localFactorTheta_eq_mul_localFactorXi (ℓ : ℕ) {p : ℕ} (hp : 2 ≤ p) :
    localFactorTheta ℓ p = (p : ℝ) ^ (ℓ + 2) / ((p : ℝ) - 1) ^ 2 * localFactorXi ℓ p := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp_ne : (p : ℝ) ≠ 0 := by linarith
  have hp1_ne : (p : ℝ) - 1 ≠ 0 := by linarith
  rw [localFactorTheta_def, localFactorXi_def]
  field_simp [hp_ne, hp1_ne]

/-- Lower bound $3 \le \Theta_\ell(p)$ for $\ell \ge 1$ and $p \ge 2$. -/
theorem three_le_localFactorTheta {ℓ p : ℕ} (hℓ : 1 ≤ ℓ) (hp : 2 ≤ p) :
    3 ≤ localFactorTheta ℓ p := by
  rw [localFactorTheta_def]
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  have hch : 3 ≤ (ℓ + 2).choose 2 := by
    have h3 : 3 ≤ ℓ + 2 := by omega
    simpa using Nat.choose_le_choose 2 h3
  have hch_r : (3 : ℝ) ≤ ((ℓ + 2).choose 2 : ℝ) := by exact_mod_cast hch
  have hrem : 0 ≤ ((ℓ + 2 : ℕ) : ℝ) / ((p : ℝ) - 1) + 1 / ((p : ℝ) - 1) ^ 2 := by positivity
  linarith

/-- Quadratic upper bound $\Theta_\ell(p) \le 7 \ell^2$ for $\ell \ge 1$ and $p \ge 2$. -/
theorem localFactorTheta_le {ℓ p : ℕ} (hℓ : 1 ≤ ℓ) (hp : 2 ≤ p) :
    localFactorTheta ℓ p ≤ 7 * (ℓ : ℝ) ^ 2 := by
  rw [localFactorTheta_def]
  have hp1 : (1 : ℝ) ≤ (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  have hinv1 : ((ℓ + 2 : ℕ) : ℝ) / ((p : ℝ) - 1) ≤ (ℓ + 2 : ℝ) := by
    calc ((ℓ + 2 : ℕ) : ℝ) / ((p : ℝ) - 1)
        ≤ ((ℓ + 2 : ℕ) : ℝ) / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one hp1
      _ = (ℓ + 2 : ℝ) := by push_cast; ring
  have hinv2 : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 := by
    have hsq1 : (1 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := one_le_pow₀ hp1
    exact (div_le_one (by positivity)).mpr hsq1
  have hch : ((ℓ + 2).choose 2 : ℝ) = ((ℓ : ℝ) + 2) * ((ℓ : ℝ) + 1) / 2 := by
    rw [Nat.choose_two_right, show ℓ + 2 - 1 = ℓ + 1 by omega]
    have heven : Even ((ℓ + 2) * (ℓ + 1)) := by
      rcases Nat.even_or_odd ℓ with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨(k + 1) * (2 * k + 1), by ring⟩
      · exact ⟨(2 * k + 3) * (k + 1), by ring⟩
    obtain ⟨m, hm⟩ := heven
    have hdiv : (ℓ + 2) * (ℓ + 1) / 2 = m := by omega
    rw [hdiv]
    have hcast : ((ℓ + 2) * (ℓ + 1) : ℝ) = 2 * (m : ℝ) := by exact_mod_cast hm.trans (by ring)
    linarith
  have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have hℓ_le_sq : (ℓ : ℝ) ≤ (ℓ : ℝ) ^ 2 := by nlinarith
  have h1_le_sq : 1 ≤ (ℓ : ℝ) ^ 2 := by nlinarith
  linarith

end Papers.arxiv_2609_14471

end
